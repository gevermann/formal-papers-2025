module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.ParetoStructure

/-!
# Reverse-Tail Flattening Transformation (Subroutine 4)

This module formalizes Subroutine 4 of the Pareto cut transformation algorithm and its correctness
proof from Hassaan Khalid and Bradley Sturt, *Assortment Optimization and the Sample Average
Approximation* (`arXiv:2510.00850v1`), under standard Lean axioms:

1. **Operator and basic properties**: post-threshold revenue set `tailRevSet` and maximum
   `tailMaxRev`, cap `subroutine4Cap` ($\hat{r}$), truncation `subroutine4`
   ($\delta'_\ell = \min\{\delta_\ell, \hat{r}\}$), prefix preservation up to `thresholdIdx`,
   fixed-point behavior under `PropReverse`, feasibility, and `PropForward` preservation.
2. **Threshold-cap regime (`tailMaxRev ≤ δ (thresholdIdx)`)**: threshold monotonicity and piecewise
   formula (`subroutine4_case1_thresholdIdx_and_apply`), strict decrease at the last coordinate
   (`subroutine4_case1_last_lt`), `IsParetoStructured`, and `DominatesChainCut`.
3. **Tail-revenue-cap regime (`δ (thresholdIdx) < tailMaxRev`)**: split-index set
   `subroutine4SplitSet` and index `subroutine4SplitIdx` ($\bar{L}$), bounds
   `subroutine4_case2_splitIdx_bounds`, piecewise formula `subroutine4_case2_apply`, strict
   decrease `subroutine4_case2_last_lt`, `IsParetoStructured`, and `DominatesChainCut`.
4. **Main guarantee**: `prop_subroutine_4` establishing feasibility, `IsParetoStructured`,
   fixed-point equivalence with `PropReverse`, and cut dominance whenever `subroutine4 r σk δ ≠ δ`.

## Main declarations

* `Papers.arxiv_2510_00850.tailRevSet`, `Papers.arxiv_2510_00850.tailMaxRev`,
  `Papers.arxiv_2510_00850.subroutine4Cap`, `Papers.arxiv_2510_00850.subroutine4`.
* `Papers.arxiv_2510_00850.subroutine4_eq_of_le_thresholdIdx`,
  `Papers.arxiv_2510_00850.subroutine4_eq_self_of_propReverse`,
  `Papers.arxiv_2510_00850.subroutine4_mem_chainDualFeasible`,
  `Papers.arxiv_2510_00850.propForward_subroutine4`.
* `Papers.arxiv_2510_00850.subroutine4_case1_thresholdIdx_and_apply`,
  `Papers.arxiv_2510_00850.subroutine4_case1_last_lt`.
* `Papers.arxiv_2510_00850.subroutine4SplitSet`, `Papers.arxiv_2510_00850.subroutine4SplitIdx`,
  `Papers.arxiv_2510_00850.thresholdIdx_lt_last_of_lt_tailMaxRev`,
  `Papers.arxiv_2510_00850.subroutine4_case2_splitIdx_bounds`,
  `Papers.arxiv_2510_00850.subroutine4_case2_apply`,
  `Papers.arxiv_2510_00850.subroutine4_case2_last_lt`,
  `Papers.arxiv_2510_00850.prop_subroutine_4`.

## Source correspondence

* `\label{alg:transformation_algorithm}` (Subroutine 4),
  `\label{appx:proof:subroutine:4:property_2}`: `tailRevSet`, `tailMaxRev`, `subroutine4Cap`,
  `subroutine4`, `subroutine4_eq_of_le_thresholdIdx`, `subroutine4_eq_self_of_propReverse`,
  `subroutine4_mem_chainDualFeasible`, `propForward_subroutine4`, `prop_subroutine_4`.
* `\label{appx:proof:subroutine:4:case1}`,
  `\label{lem:subroutine:4:case1:delta_L_k_so_so_big}`:
  `subroutine4_case1_thresholdIdx_and_apply`, `subroutine4_case1_last_lt`.
* `\label{appx:proof:subroutine:4:case2}`,
  `\label{lem:subroutine:4:case2:delta_L_k_so_so_big}`: `subroutine4SplitSet`,
  `subroutine4SplitIdx`, `thresholdIdx_lt_last_of_lt_tailMaxRev`,
  `subroutine4_case2_splitIdx_bounds`, `subroutine4_case2_apply`, `subroutine4_case2_last_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset

/-! ### 1. Subroutine 4 Operator, Prefix Preservation, and Basic Properties -/

/-- Set of considered product revenues `r (prefProduct σk ℓ)` at prefix indices strictly above
`thresholdIdx r σk δ`. -/
noncomputable def tailRevSet {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Finset ℝ := by
  classical
  exact (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ thresholdIdx r σk δ < ℓ).image
    fun ℓ ↦ r (prefProduct σk ℓ)

lemma tailRevSet_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    tailRevSet r σk δ =
      @Finset.image _ _ (Classical.decEq ℝ) (fun ℓ ↦ r (prefProduct σk ℓ))
        (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ thresholdIdx r σk δ < ℓ) := by
  classical rfl

@[simp, grind =]
lemma mem_tailRevSet_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} {v : ℝ} :
    v ∈ tailRevSet r σk δ ↔
      ∃ ℓ : Fin (numPreferred σk + 1), thresholdIdx r σk δ < ℓ ∧ r (prefProduct σk ℓ) = v := by
  classical simp [tailRevSet]

/-- `tailRevSet r σk δ` is nonempty iff `thresholdIdx r σk δ < Fin.last (numPreferred σk)`. -/
theorem tailRevSet_nonempty_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    (tailRevSet r σk δ).Nonempty ↔ thresholdIdx r σk δ < Fin.last (numPreferred σk) := by
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hlt ↦ ⟨_, mem_tailRevSet_iff.mpr ⟨Fin.last _, hlt, rfl⟩⟩⟩
  obtain ⟨ℓ, hlt, _⟩ := mem_tailRevSet_iff.mp hv
  exact hlt.trans_le (Fin.le_last ℓ)

/-- Maximum considered product revenue strictly above `thresholdIdx r σk δ`
($\max_{\ell > T_k(\delta)} r_{i_{k,\ell}}$), equal to `0` when the post-threshold index set is
empty (`thresholdIdx r σk δ = Fin.last (numPreferred σk)`). -/
noncomputable def tailMaxRev {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : ℝ :=
  if h : (tailRevSet r σk δ).Nonempty then (tailRevSet r σk δ).max' h else 0

lemma tailMaxRev_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    tailMaxRev r σk δ =
      if h : (tailRevSet r σk δ).Nonempty then (tailRevSet r σk δ).max' h else 0 := rfl

/-- Every index `ℓ` strictly above `thresholdIdx r σk δ` has revenue bounded above by
`tailMaxRev r σk δ`. -/
theorem le_tailMaxRev {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (numPreferred σk + 1)}
    (hlt : thresholdIdx r σk δ < ℓ) :
    r (prefProduct σk ℓ) ≤ tailMaxRev r σk δ := by
  have hmem : r (prefProduct σk ℓ) ∈ tailRevSet r σk δ := mem_tailRevSet_iff.mpr ⟨ℓ, hlt, rfl⟩
  have hne : (tailRevSet r σk δ).Nonempty := ⟨_, hmem⟩
  simp only [tailMaxRev_def, hne, ↓reduceDIte]
  exact le_max' _ _ hmem

/-- Whenever `thresholdIdx r σk δ < Fin.last (numPreferred σk)`, `tailMaxRev r σk δ` is attained at
some prefix index `ℓHat` strictly above `thresholdIdx r σk δ`. -/
theorem exists_gt_thresholdIdx_eq_tailMaxRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ)
    (hlt : thresholdIdx r σk δ < Fin.last (numPreferred σk)) :
    ∃ ℓHat : Fin (numPreferred σk + 1),
      thresholdIdx r σk δ < ℓHat ∧ r (prefProduct σk ℓHat) = tailMaxRev r σk δ := by
  have hne : (tailRevSet r σk δ).Nonempty := tailRevSet_nonempty_iff.mpr hlt
  have hmem : tailMaxRev r σk δ ∈ tailRevSet r σk δ := by
    simp only [tailMaxRev_def, hne, ↓reduceDIte]
    exact max'_mem _ hne
  exact mem_tailRevSet_iff.mp hmem

/-- Under `IsAssortmentRevenue r`, `tailMaxRev r σk δ` is always nonnegative. -/
theorem tailMaxRev_nonneg {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ) :
    0 ≤ tailMaxRev r σk δ := by
  by_cases hne : (tailRevSet r σk δ).Nonempty
  · calc (0 : ℝ) = r (prefProduct σk (Fin.last (numPreferred σk))) := by
          rw [prefProduct_last, hr.last_eq_zero]
      _ ≤ tailMaxRev r σk δ := le_tailMaxRev r σk δ (tailRevSet_nonempty_iff.mp hne)
  · simp [tailMaxRev_def, hne]

/-- Reverse-flattening cap $\hat{r} = \max\{\delta_{T_k(\delta)}, \mathrm{tailMaxRev}(r, \sigma_k,
\delta)\}$ used by Subroutine 4. -/
noncomputable def subroutine4Cap {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : ℝ :=
  max (δ (thresholdIdx r σk δ)) (tailMaxRev r σk δ)

lemma subroutine4Cap_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine4Cap r σk δ = max (δ (thresholdIdx r σk δ)) (tailMaxRev r σk δ) := rfl

/-- Reverse-tail flattening operator (`Subroutine 4`): truncates each coordinate `δ ℓ` at
`subroutine4Cap r σk δ` via `min (δ ℓ) (subroutine4Cap r σk δ)`. -/
noncomputable def subroutine4 {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Fin (numPreferred σk + 1) → ℝ :=
  fun ℓ ↦ min (δ ℓ) (subroutine4Cap r σk δ)

lemma subroutine4_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine4 r σk δ = fun ℓ ↦ min (δ ℓ) (subroutine4Cap r σk δ) := rfl

@[simp, grind =]
lemma subroutine4_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) :
    subroutine4 r σk δ ℓ = min (δ ℓ) (subroutine4Cap r σk δ) := rfl

/-- For every feasible chain vector `δ ∈ ChainDualFeasible r σk` and every prefix index
`ℓ ≤ thresholdIdx r σk δ`, `subroutine4` leaves `δ ℓ` unchanged. -/
theorem subroutine4_eq_of_le_thresholdIdx {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) {ℓ : Fin (numPreferred σk + 1)}
    (hℓ : ℓ ≤ thresholdIdx r σk δ) :
    subroutine4 r σk δ ℓ = δ ℓ := by
  rw [subroutine4_apply, subroutine4Cap_def]
  exact min_eq_left ((hδ.2.1 hℓ).trans (le_max_left _ _))

/-- Whenever a feasible chain vector `δ ∈ ChainDualFeasible r σk` already satisfies `PropReverse`,
`subroutine4` returns `δ` unchanged. -/
theorem subroutine4_eq_self_of_propReverse {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hrev : PropReverse r σk δ) :
    subroutine4 r σk δ = δ := by
  ext ℓ
  rcases le_or_gt ℓ (thresholdIdx r σk δ) with hle | hgt
  · exact subroutine4_eq_of_le_thresholdIdx hδ hle
  · have hEqℓ : δ ℓ = δ (thresholdIdx r σk δ) :=
      (propReverse_iff.mp hrev ℓ hgt.le).trans (propReverse_iff.mp hrev _ le_rfl).symm
    rw [subroutine4_apply, subroutine4Cap_def, hEqℓ]
    exact min_eq_left (le_max_left _ _)

/-- `subroutine4` maps `ChainDualFeasible r σk` into itself. -/
theorem subroutine4_mem_chainDualFeasible {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) :
    subroutine4 r σk δ ∈ ChainDualFeasible r σk :=
  ⟨by rw [subroutine4_eq_of_le_thresholdIdx hδ (Fin.zero_le _)]; exact hδ.1,
    fun _ _ hle ↦ min_le_min_right _ (hδ.2.1 hle), (min_le_left _ _).trans hδ.2.2⟩

/-- `subroutine4` preserves the forward-cap property `PropForward` on `ChainDualFeasible r σk`. -/
theorem propForward_subroutine4 {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (h2 : PropForward r σk δ) :
    PropForward r σk (subroutine4 r σk δ) := by
  rw [propForward_iff, subroutine4_eq_of_le_thresholdIdx hδ (Fin.zero_le _)]
  exact propForward_iff.mp h2

/-! ### 2. Private Telescoping, Piecewise Tail, and Strict-Dominance Helpers -/

private lemma fin_succ_le_of_castSucc_lt {M : ℕ} {ℓ : Fin M} {b : Fin (M + 1)}
    (h : ℓ.castSucc < b) : ℓ.succ ≤ b :=
  Fin.le_def.mpr (by simpa [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] using h)

private lemma last_lt_of_piecewise {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) {M : Fin (numPreferred σk + 1)} {c : ℝ}
    (happly : ∀ ℓ, subroutine4 r σk δ ℓ = if ℓ ≤ M then δ ℓ else c)
    (hne : subroutine4 r σk δ ≠ δ) :
    subroutine4 r σk δ (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)) := by
  obtain ⟨ℓStar, hℓStar_ne⟩ := Function.ne_iff.mp hne
  have hgt : M < ℓStar := by
    by_contra hnot
    have heq := happly ℓStar
    rw [ite_eq_left_iff.mpr (absurd (not_lt.mp hnot))] at heq
    exact hℓStar_ne heq
  have hlast_gt : M < Fin.last (numPreferred σk) := hgt.trans_le (Fin.le_last ℓStar)
  have hEq1 : subroutine4 r σk δ (Fin.last (numPreferred σk)) = c := by
    rw [happly, ite_eq_right_iff.mpr (absurd · (not_le_of_gt hlast_gt))]
  have hEq2 : subroutine4 r σk δ ℓStar = c := by
    rw [happly, ite_eq_right_iff.mpr (absurd · (not_le_of_gt hgt))]
  calc subroutine4 r σk δ (Fin.last (numPreferred σk))
      = subroutine4 r σk δ ℓStar := hEq1.trans hEq2.symm
    _ < δ ℓStar := lt_of_le_of_ne (min_le_left _ _) hℓStar_ne
    _ ≤ δ (Fin.last (numPreferred σk)) := hδ.2.1 (Fin.le_last ℓStar)

private lemma sum_filter_lt_succ_sub_castSucc {M : ℕ} (d : Fin (M + 1) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ M),
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin M ↦ ℓ.val < m), (d ℓ.succ - d ℓ.castSucc)) =
        d ⟨m, Nat.lt_succ_of_le hm⟩ - d 0
  | 0, _ => by
    rw [show (univ.filter fun ℓ : Fin M ↦ ℓ.val < 0) = ∅ by simp, sum_empty]
    exact (sub_self (d 0)).symm
  | m + 1, hm => by
    let ℓm : Fin M := ⟨m, hm⟩
    have hsplit : (univ.filter fun ℓ : Fin M ↦ ℓ.val < m + 1) =
        insert ℓm (univ.filter fun ℓ : Fin M ↦ ℓ.val < m) := by
      ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ℓm]; omega
    rw [hsplit, sum_insert (by simp [ℓm]),
      sum_filter_lt_succ_sub_castSucc d m (Nat.le_of_succ_le hm)]
    change (d ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
      d ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) + _ = _
    ring

private lemma sum_filter_ge_succ_sub_mul_le {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N)
    (m : ℕ) (hm : m ≤ numPreferred σk) :
    (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ m ≤ ℓ.val),
        (δ ℓ.succ - δ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) ≤
      δ (Fin.last (numPreferred σk)) - δ ⟨m, Nat.lt_succ_of_le hm⟩ := by
  have hle_sum :
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ m ≤ ℓ.val),
          (δ ℓ.succ - δ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) ≤
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ m ≤ ℓ.val),
          (δ ℓ.succ - δ ℓ.castSucc) :=
    sum_le_sum fun ℓ _ ↦ by
      nlinarith [sub_nonneg.mpr (hδ.2.1 ℓ.castSucc_lt_succ.le),
        (hx.1 (prefProduct σk ℓ.castSucc)).2]
  have hpart := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (numPreferred σk))))
    (p := fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < m) (f := fun ℓ ↦ δ ℓ.succ - δ ℓ.castSucc)
  have hnot_eq : (univ.filter fun ℓ : Fin (numPreferred σk) ↦ ¬ ℓ.val < m) =
      univ.filter fun ℓ : Fin (numPreferred σk) ↦ m ≤ ℓ.val := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, not_lt]
  have huniv_eq : (∑ ℓ : Fin (numPreferred σk), (δ ℓ.succ - δ ℓ.castSucc)) =
      δ (Fin.last (numPreferred σk)) - δ 0 := by
    have h := sum_filter_lt_succ_sub_castSucc δ (numPreferred σk) le_rfl
    rwa [filter_true_of_mem fun ℓ _ ↦ ℓ.isLt] at h
  rw [hnot_eq, sum_filter_lt_succ_sub_castSucc δ m hm, huniv_eq] at hpart
  linarith

private lemma sum_fin_split_at {M : ℕ} (K : Fin M) (f : Fin M → ℝ) :
    ∑ ℓ : Fin M, f ℓ =
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin M ↦ ℓ.val < K.val), f ℓ) + f K +
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin M ↦ K.val + 1 ≤ ℓ.val), f ℓ := by
  have hpart := (sum_filter_add_sum_filter_not (s := (univ : Finset (Fin M)))
    (p := fun ℓ : Fin M ↦ ℓ.val < K.val) (f := f)).symm
  have hge : (univ.filter fun ℓ : Fin M ↦ ¬ ℓ.val < K.val) =
      insert K (univ.filter fun ℓ : Fin M ↦ K.val + 1 ≤ ℓ.val) := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, not_lt, mem_insert, Fin.ext_iff]; omega
  rw [hpart, hge, sum_insert (by simp)]
  ring

private lemma chainDualObj_le_of_piecewise_cap {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (K : Fin (numPreferred σk)) (c : ℝ)
    (happly : ∀ ℓ, subroutine4 r σk δ ℓ = if ℓ ≤ K.castSucc then δ ℓ else c)
    (hc_le_succ : c ≤ δ K.succ)
    (hr_le_c : ∀ ℓ : Fin (numPreferred σk), K.castSucc < ℓ.castSucc →
      r (prefProduct σk ℓ.castSucc) ≤ c)
    (hr_le_δ : ∀ ℓ : Fin (numPreferred σk), K.castSucc < ℓ.castSucc →
      r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    chainDualObj r σk x (subroutine4 r σk δ) ≤ chainDualObj r σk x δ := by
  have hlast_lhs : subroutine4 r σk δ (Fin.last (numPreferred σk)) = c := by
    rw [happly, ite_eq_right_iff.mpr (absurd · (not_le_of_gt (Fin.castSucc_lt_last K)))]
  rw [chainDualObj_def, chainDualObj_def, sum_fin_split_at K, sum_fin_split_at K]
  have hpref_eq :
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < K.val),
          (max 0 (r (prefProduct σk ℓ.castSucc) - subroutine4 r σk δ ℓ.castSucc) -
            (subroutine4 r σk δ ℓ.succ - subroutine4 r σk δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc)) =
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < K.val),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
            (δ ℓ.succ - δ ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) := by
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have hlt : ℓ.castSucc < K.castSucc := Fin.castSucc_lt_castSucc_iff.mpr
      (by simp only [mem_filter, mem_univ, true_and] at hℓ; exact hℓ)
    rw [happly ℓ.castSucc, ite_eq_left_iff.mpr (absurd hlt.le),
      happly ℓ.succ, ite_eq_left_iff.mpr (absurd (fin_succ_le_of_castSucc_lt hlt))]
  have hK_lhs : subroutine4 r σk δ K.castSucc = δ K.castSucc := by
    rw [happly, ite_eq_left_iff.mpr (absurd le_rfl)]
  have hK_succ_lhs : subroutine4 r σk δ K.succ = c := by
    rw [happly, ite_eq_right_iff.mpr (absurd · (not_le_of_gt K.castSucc_lt_succ))]
  have htail_lhs :
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ K.val + 1 ≤ ℓ.val),
          (max 0 (r (prefProduct σk ℓ.castSucc) - subroutine4 r σk δ ℓ.castSucc) -
            (subroutine4 r σk δ ℓ.succ - subroutine4 r σk δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc)) = 0 := by
    refine sum_eq_zero fun ℓ hℓ ↦ ?_
    have hgt : K.castSucc < ℓ.castSucc := Fin.castSucc_lt_castSucc_iff.mpr
      (by simp only [mem_filter, mem_univ, true_and] at hℓ; omega)
    rw [happly ℓ.castSucc, ite_eq_right_iff.mpr (absurd · (not_le_of_gt hgt)),
      happly ℓ.succ, ite_eq_right_iff.mpr (absurd · (not_le_of_gt (hgt.trans ℓ.castSucc_lt_succ))),
      sub_self, sub_zero, max_eq_left (sub_nonpos.mpr (hr_le_c ℓ hgt)), zero_mul]
  have htail_rhs :
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ K.val + 1 ≤ ℓ.val),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
            (δ ℓ.succ - δ ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc)) =
        -∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ K.val + 1 ≤ ℓ.val),
          (δ ℓ.succ - δ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have hgt : K.castSucc < ℓ.castSucc := Fin.castSucc_lt_castSucc_iff.mpr
      (by simp only [mem_filter, mem_univ, true_and] at hℓ; omega)
    rw [max_eq_left (sub_nonpos.mpr (hr_le_δ ℓ hgt)), zero_sub, neg_mul]
  have htel :
      (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ K.val + 1 ≤ ℓ.val),
          (δ ℓ.succ - δ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) ≤
        δ (Fin.last (numPreferred σk)) - δ K.succ :=
    sum_filter_ge_succ_sub_mul_le hδ hx (K.val + 1) (Nat.succ_le_of_lt K.isLt)
  rw [hlast_lhs, hpref_eq, hK_lhs, hK_succ_lhs, htail_lhs, htail_rhs]
  nlinarith [(hx.1 (prefProduct σk K.castSucc)).2]

private lemma exists_relaxedAssortment_chainDualObj_lt_of_last_lt {N : ℕ}
    (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {δ₁ δ₂ : Fin (numPreferred σk + 1) → ℝ}
    (hlt : δ₁ (Fin.last (numPreferred σk)) < δ₂ (Fin.last (numPreferred σk))) :
    ∃ xBar ∈ RelaxedAssortment N, chainDualObj r σk xBar δ₁ < chainDualObj r σk xBar δ₂ := by
  let xBar : Fin (N + 1) → ℝ := assortmentIndicator {Fin.last N}
  have hxBar : xBar ∈ RelaxedAssortment N :=
    binaryAssortment_subset_relaxedAssortment N
      (assortmentIndicator_mem_binaryAssortment_iff.mpr (mem_singleton_self _))
  have hobj : ∀ d : Fin (numPreferred σk + 1) → ℝ,
      chainDualObj r σk xBar d = d (Fin.last (numPreferred σk)) := fun d ↦ by
    rw [chainDualObj_def]
    have hzero : ∑ ℓ : Fin (numPreferred σk),
        (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
          xBar (prefProduct σk ℓ.castSucc) = 0 :=
      sum_eq_zero fun ℓ _ ↦ by simp [xBar, prefProduct_castSucc_ne_last σk ℓ]
    rw [hzero, add_zero]
  exact ⟨xBar, hxBar, by rw [hobj δ₁, hobj δ₂]; exact hlt⟩

/-! ### 3. Threshold-Cap Regime (`tailMaxRev ≤ δ (thresholdIdx)`) -/

/-- When `tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ)`, `subroutine4` does not decrease
`thresholdIdx` and equals `δ ℓ` up to `thresholdIdx r σk δ` and `δ (thresholdIdx r σk δ)` strictly
above `thresholdIdx r σk δ`. -/
theorem subroutine4_case1_thresholdIdx_and_apply {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase1 : tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ)) :
    thresholdIdx r σk δ ≤ thresholdIdx r σk (subroutine4 r σk δ) ∧
      ∀ ℓ : Fin (numPreferred σk + 1),
        subroutine4 r σk δ ℓ =
          if ℓ ≤ thresholdIdx r σk δ then δ ℓ else δ (thresholdIdx r σk δ) := by
  have happly : ∀ ℓ : Fin (numPreferred σk + 1),
      subroutine4 r σk δ ℓ =
        if ℓ ≤ thresholdIdx r σk δ then δ ℓ else δ (thresholdIdx r σk δ) := fun ℓ ↦ by
    split_ifs with hle
    · exact subroutine4_eq_of_le_thresholdIdx hδ hle
    · rw [subroutine4_apply, subroutine4Cap_def, max_eq_left hcase1]
      exact min_eq_right (hδ.2.1 (not_le.mp hle).le)
  refine ⟨le_thresholdIdx_of_le_prefRev r σk ?_, happly⟩
  rw [subroutine4_eq_of_le_thresholdIdx hδ le_rfl]
  exact thresholdIdx_le_prefRev r σk hδ

/-- When `tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ)` and `subroutine4 r σk δ ≠ δ`, the last
coordinate strictly decreases under `subroutine4`. -/
theorem subroutine4_case1_last_lt {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase1 : tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ))
    (hne : subroutine4 r σk δ ≠ δ) :
    subroutine4 r σk δ (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)) :=
  last_lt_of_piecewise hδ (subroutine4_case1_thresholdIdx_and_apply hδ hcase1).2 hne

private lemma case1_isParetoStructured {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (h1 : PropNotSpecial r σk δ)
    (h2 : PropForward r σk δ) (h3 : PropGap r σk δ)
    (hcase1 : tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ)) :
    IsParetoStructured r σk (subroutine4 r σk δ) := by
  obtain ⟨hthresh, happly⟩ := subroutine4_case1_thresholdIdx_and_apply hδ hcase1
  have hconst : ∀ m : Fin (numPreferred σk + 1),
      thresholdIdx r σk δ ≤ m → subroutine4 r σk δ m = δ (thresholdIdx r σk δ) := fun m hm ↦ by
    rw [happly]; split_ifs with hle <;> [exact congrArg δ (le_antisymm hle hm); rfl]
  rw [isParetoStructured_iff]
  refine ⟨propNotSpecial_iff.mpr ((propNotSpecial_iff.mp h1).trans_le hthresh),
    propForward_subroutine4 hδ h2, propGap_iff.mpr fun ℓ hpos hlt ↦ ?_,
    propReverse_iff.mpr fun ℓ hℓ ↦ ?_⟩
  · rcases lt_or_ge ℓ.castSucc (thresholdIdx r σk δ) with hltL | hgeL
    · have h0 := subroutine4_eq_of_le_thresholdIdx hδ hltL.le
      rw [h0, subroutine4_eq_of_le_thresholdIdx hδ (fin_succ_le_of_castSucc_lt hltL)]
      exact propGap_iff.mp h3 ℓ hpos (h0 ▸ hlt)
    · rw [hconst ℓ.castSucc hgeL, hconst ℓ.succ (hgeL.trans ℓ.castSucc_lt_succ.le)]
  · rw [hconst ℓ (hthresh.trans hℓ), hconst (Fin.last _) (Fin.le_last _)]

private lemma case1_chainDualObj_le {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase1 : tailMaxRev r σk δ ≤ δ (thresholdIdx r σk δ))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    chainDualObj r σk x (subroutine4 r σk δ) ≤ chainDualObj r σk x δ := by
  by_cases hlast : thresholdIdx r σk δ = Fin.last (numPreferred σk)
  · rw [show subroutine4 r σk δ = δ from funext fun ℓ ↦
      subroutine4_eq_of_le_thresholdIdx hδ (by rw [hlast]; exact Fin.le_last ℓ)]
  · have hL_val : (thresholdIdx r σk δ).val < numPreferred σk := by
      simpa [Fin.lt_def] using lt_of_le_of_ne (Fin.le_last _) hlast
    let K : Fin (numPreferred σk) := ⟨(thresholdIdx r σk δ).val, hL_val⟩
    have hK_cast : K.castSucc = thresholdIdx r σk δ := Fin.ext rfl
    refine chainDualObj_le_of_piecewise_cap hδ K (δ (thresholdIdx r σk δ))
      (fun ℓ ↦ hK_cast.symm ▸ (subroutine4_case1_thresholdIdx_and_apply hδ hcase1).2 ℓ)
      (by rw [← hK_cast]; exact hδ.2.1 K.castSucc_lt_succ.le)
      (fun ℓ hgt ↦ (le_tailMaxRev r σk δ (hK_cast ▸ hgt)).trans hcase1)
      (fun ℓ hgt ↦ (lt_of_thresholdIdx_lt r σk (hK_cast ▸ hgt)).le) hx

/-! ### 4. Tail-Revenue-Cap Regime (`δ (thresholdIdx) < tailMaxRev`) -/

/-- Set of prefix indices `ℓ` where `δ ℓ ≤ tailMaxRev r σk δ`. -/
noncomputable def subroutine4SplitSet {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ) :
    Finset (Fin (numPreferred σk + 1)) := by
  classical exact univ.filter fun ℓ ↦ δ ℓ ≤ tailMaxRev r σk δ

lemma subroutine4SplitSet_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine4SplitSet r σk δ =
      @Finset.filter _ (fun ℓ ↦ δ ℓ ≤ tailMaxRev r σk δ) (Classical.decPred _) univ := by
  classical rfl

@[simp, grind =]
lemma mem_subroutine4SplitSet_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} {ℓ : Fin (numPreferred σk + 1)} :
    ℓ ∈ subroutine4SplitSet r σk δ ↔ δ ℓ ≤ tailMaxRev r σk δ := by
  classical simp [subroutine4SplitSet]

/-- Split index $\bar{L} = \max\{\ell : \delta_\ell \le \mathrm{tailMaxRev}(r, \sigma_k, \delta)\}$
in the tail-revenue-cap regime (defaulting to `0` when the filter is empty). -/
noncomputable def subroutine4SplitIdx {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ) :
    Fin (numPreferred σk + 1) :=
  if h : (subroutine4SplitSet r σk δ).Nonempty then (subroutine4SplitSet r σk δ).max' h else 0

lemma subroutine4SplitIdx_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine4SplitIdx r σk δ =
      if h : (subroutine4SplitSet r σk δ).Nonempty then (subroutine4SplitSet r σk δ).max' h
      else 0 := rfl

/-- When `δ ∈ ChainDualFeasible r σk` and `δ (thresholdIdx r σk δ) < tailMaxRev r σk δ`, the
post-threshold index set is nonempty (`thresholdIdx r σk δ < Fin.last (numPreferred σk)`). -/
theorem thresholdIdx_lt_last_of_lt_tailMaxRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ) :
    thresholdIdx r σk δ < Fin.last (numPreferred σk) := by
  rw [← tailRevSet_nonempty_iff]
  by_contra hempty
  simp only [tailMaxRev_def, hempty, ↓reduceDIte] at hcase2
  exact not_lt_of_ge (ChainDualFeasible.nonneg hδ _) hcase2

private lemma splitIdx_le_tailMaxRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ) :
    δ (subroutine4SplitIdx r σk δ) ≤ tailMaxRev r σk δ := by
  have hne : (subroutine4SplitSet r σk δ).Nonempty :=
    ⟨thresholdIdx r σk δ, mem_subroutine4SplitSet_iff.mpr hcase2.le⟩
  have hmem : subroutine4SplitIdx r σk δ ∈ subroutine4SplitSet r σk δ := by
    simp only [subroutine4SplitIdx_def, hne, ↓reduceDIte]; exact max'_mem _ hne
  exact mem_subroutine4SplitSet_iff.mp hmem

private lemma le_splitIdx_of_le_tailMaxRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    {ℓ : Fin (numPreferred σk + 1)} (hℓ : δ ℓ ≤ tailMaxRev r σk δ) :
    ℓ ≤ subroutine4SplitIdx r σk δ := by
  have hne : (subroutine4SplitSet r σk δ).Nonempty := ⟨ℓ, mem_subroutine4SplitSet_iff.mpr hℓ⟩
  simp only [subroutine4SplitIdx_def, hne, ↓reduceDIte]
  exact le_max' _ _ (mem_subroutine4SplitSet_iff.mpr hℓ)

private lemma tailMaxRev_lt_of_splitIdx_lt {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    {ℓ : Fin (numPreferred σk + 1)} (hlt : subroutine4SplitIdx r σk δ < ℓ) :
    tailMaxRev r σk δ < δ ℓ := by
  by_contra! hle
  exact not_le_of_gt hlt (le_splitIdx_of_le_tailMaxRev hle)

/-- When `δ (thresholdIdx r σk δ) < tailMaxRev r σk δ`, the split index `subroutine4SplitIdx r σk δ`
lies above `thresholdIdx r σk δ` and strictly below `thresholdIdx r σk (subroutine4 r σk δ)`. -/
theorem subroutine4_case2_splitIdx_bounds {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ) :
    thresholdIdx r σk δ ≤ subroutine4SplitIdx r σk δ ∧
      subroutine4SplitIdx r σk δ < thresholdIdx r σk (subroutine4 r σk δ) := by
  refine ⟨le_splitIdx_of_le_tailMaxRev hcase2.le, ?_⟩
  obtain ⟨ℓHat, hL_lt_Hat, hrHat⟩ := exists_gt_thresholdIdx_eq_tailMaxRev r σk δ
    (thresholdIdx_lt_last_of_lt_tailMaxRev hδ hcase2)
  have hBar_lt_Hat : subroutine4SplitIdx r σk δ < ℓHat := by
    by_contra! hge
    linarith [lt_of_thresholdIdx_lt r σk hL_lt_Hat, hδ.2.1 hge,
      show δ (subroutine4SplitIdx r σk δ) ≤ r (prefProduct σk ℓHat) from
        hrHat ▸ splitIdx_le_tailMaxRev hcase2]
  refine hBar_lt_Hat.trans_le (le_thresholdIdx_of_le_prefRev r σk ?_)
  rw [subroutine4_apply, subroutine4Cap_def, max_eq_right hcase2.le, ← hrHat]
  exact min_le_right _ _

/-- Piecewise formula for `subroutine4` when `δ (thresholdIdx r σk δ) < tailMaxRev r σk δ`:
`δ ℓ` up to `subroutine4SplitIdx r σk δ`, and `tailMaxRev r σk δ` strictly above
`subroutine4SplitIdx r σk δ`. -/
theorem subroutine4_case2_apply {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ)
    (ℓ : Fin (numPreferred σk + 1)) :
    subroutine4 r σk δ ℓ =
      if ℓ ≤ subroutine4SplitIdx r σk δ then δ ℓ else tailMaxRev r σk δ := by
  rw [subroutine4_apply, subroutine4Cap_def, max_eq_right hcase2.le]
  split_ifs with hle
  · exact min_eq_left ((hδ.2.1 hle).trans (splitIdx_le_tailMaxRev hcase2))
  · exact min_eq_right (tailMaxRev_lt_of_splitIdx_lt (not_le.mp hle)).le

/-- When `δ (thresholdIdx r σk δ) < tailMaxRev r σk δ` and `subroutine4 r σk δ ≠ δ`, the last
coordinate strictly decreases under `subroutine4`. -/
theorem subroutine4_case2_last_lt {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ)
    (hne : subroutine4 r σk δ ≠ δ) :
    subroutine4 r σk δ (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)) :=
  last_lt_of_piecewise hδ (subroutine4_case2_apply hδ hcase2) hne

private lemma case2_prefRev_splitIdx_le {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (h1 : PropNotSpecial r σk δ) (h3 : PropGap r σk δ)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ) :
    r (prefProduct σk (subroutine4SplitIdx r σk δ)) ≤ δ (subroutine4SplitIdx r σk δ) := by
  obtain ⟨hL_le_Bar, hBar_lt_T'⟩ := subroutine4_case2_splitIdx_bounds hδ hcase2
  have hBar_val : (subroutine4SplitIdx r σk δ).val < numPreferred σk := by
    simpa [Fin.lt_def] using hBar_lt_T'.trans_le (Fin.le_last _)
  let K : Fin (numPreferred σk) := ⟨(subroutine4SplitIdx r σk δ).val, hBar_val⟩
  have hK_cast : K.castSucc = subroutine4SplitIdx r σk δ := Fin.ext rfl
  have hK_pos : 0 < K.val := Nat.pos_of_ne_zero fun h0 ↦
    ((propNotSpecial_iff.mp h1).trans_le hL_le_Bar).ne' (Fin.ext h0)
  have hlt_succ : δ K.castSucc < δ K.succ := by
    rw [hK_cast]
    exact (splitIdx_le_tailMaxRev hcase2).trans_lt
      (tailMaxRev_lt_of_splitIdx_lt (hK_cast ▸ K.castSucc_lt_succ))
  by_contra! hgt_rev
  rw [← hK_cast] at hgt_rev
  exact hlt_succ.ne (propGap_iff.mp h3 K hK_pos hgt_rev)

private lemma case2_isParetoStructured {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (h1 : PropNotSpecial r σk δ)
    (h2 : PropForward r σk δ) (h3 : PropGap r σk δ)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ) :
    IsParetoStructured r σk (subroutine4 r σk δ) := by
  obtain ⟨hL_le_Bar, hBar_lt_T'⟩ := subroutine4_case2_splitIdx_bounds hδ hcase2
  rw [isParetoStructured_iff]
  refine ⟨propNotSpecial_iff.mpr (((propNotSpecial_iff.mp h1).trans_le hL_le_Bar).trans hBar_lt_T'),
    propForward_subroutine4 hδ h2, propGap_iff.mpr fun ℓ hpos hlt ↦ ?_,
    propReverse_iff.mpr fun ℓ hℓ ↦ ?_⟩
  · rcases lt_trichotomy ℓ.castSucc (subroutine4SplitIdx r σk δ) with hltBar | heqBar | hgtBar
    · have h0 : subroutine4 r σk δ ℓ.castSucc = δ ℓ.castSucc := by
        rw [subroutine4_case2_apply hδ hcase2, ite_eq_left_iff.mpr (absurd hltBar.le)]
      have h1' : subroutine4 r σk δ ℓ.succ = δ ℓ.succ := by
        rw [subroutine4_case2_apply hδ hcase2,
          ite_eq_left_iff.mpr (absurd (fin_succ_le_of_castSucc_lt hltBar))]
      rw [h0, h1']
      exact propGap_iff.mp h3 ℓ hpos (h0 ▸ hlt)
    · have h0 : subroutine4 r σk δ ℓ.castSucc = δ (subroutine4SplitIdx r σk δ) := by
        rw [heqBar, subroutine4_case2_apply hδ hcase2, ite_eq_left_iff.mpr (absurd le_rfl)]
      rw [h0, heqBar] at hlt
      exact absurd hlt (not_lt_of_ge (case2_prefRev_splitIdx_le hδ h1 h3 hcase2))
    · rw [subroutine4_case2_apply hδ hcase2 ℓ.castSucc,
        ite_eq_right_iff.mpr (absurd · (not_le_of_gt hgtBar)),
        subroutine4_case2_apply hδ hcase2 ℓ.succ,
        ite_eq_right_iff.mpr (absurd · (not_le_of_gt (hgtBar.trans ℓ.castSucc_lt_succ)))]
  · rw [subroutine4_case2_apply hδ hcase2 ℓ,
      ite_eq_right_iff.mpr (absurd · (not_le_of_gt (hBar_lt_T'.trans_le hℓ))),
      subroutine4_case2_apply hδ hcase2 (Fin.last _),
      ite_eq_right_iff.mpr (absurd · (not_le_of_gt (hBar_lt_T'.trans_le (Fin.le_last _))))]

private lemma case2_chainDualObj_le {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk)
    (hcase2 : δ (thresholdIdx r σk δ) < tailMaxRev r σk δ)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    chainDualObj r σk x (subroutine4 r σk δ) ≤ chainDualObj r σk x δ := by
  obtain ⟨hL_le_Bar, hBar_lt_T'⟩ := subroutine4_case2_splitIdx_bounds hδ hcase2
  have hBar_val : (subroutine4SplitIdx r σk δ).val < numPreferred σk := by
    simpa [Fin.lt_def] using hBar_lt_T'.trans_le (Fin.le_last _)
  let K : Fin (numPreferred σk) := ⟨(subroutine4SplitIdx r σk δ).val, hBar_val⟩
  have hK_cast : K.castSucc = subroutine4SplitIdx r σk δ := Fin.ext rfl
  refine chainDualObj_le_of_piecewise_cap hδ K (tailMaxRev r σk δ)
    (fun ℓ ↦ hK_cast.symm ▸ subroutine4_case2_apply hδ hcase2 ℓ)
    (tailMaxRev_lt_of_splitIdx_lt (hK_cast ▸ K.castSucc_lt_succ)).le
    (fun ℓ hgt ↦ le_tailMaxRev r σk δ (hL_le_Bar.trans_lt (hK_cast ▸ hgt)))
    (fun ℓ hgt ↦ (lt_of_thresholdIdx_lt r σk (hL_le_Bar.trans_lt (hK_cast ▸ hgt))).le) hx

/-! ### 5. Main Correctness Guarantee for Subroutine 4 -/

/-- Main correctness guarantee for Subroutine 4: given any `δ ∈ ChainDualFeasible r σk` satisfying
`PropNotSpecial`, `PropForward`, and `PropGap`, the output `δ' := subroutine4 r σk δ` lies in
`ChainDualFeasible r σk`, satisfies all four properties in `IsParetoStructured`, equals `δ` if and
only if `δ` already satisfies `PropReverse`, and dominates `δ` (`DominatesChainCut r σk δ' δ`)
whenever `δ' ≠ δ`. -/
theorem prop_subroutine_4 {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (h1 : PropNotSpecial r σk δ)
    (h2 : PropForward r σk δ) (h3 : PropGap r σk δ) :
    let δ' := subroutine4 r σk δ
    δ' ∈ ChainDualFeasible r σk ∧
      IsParetoStructured r σk δ' ∧
      (δ' = δ ↔ PropReverse r σk δ) ∧
      (δ' ≠ δ → DominatesChainCut r σk δ' δ) := by
  intro δ'
  have hfeas : δ' ∈ ChainDualFeasible r σk := subroutine4_mem_chainDualFeasible hδ
  have hstruct : IsParetoStructured r σk δ' := by
    rcases le_or_gt (tailMaxRev r σk δ) (δ (thresholdIdx r σk δ)) with hcase1 | hcase2
    · exact case1_isParetoStructured hδ h1 h2 h3 hcase1
    · exact case2_isParetoStructured hδ h1 h2 h3 hcase2
  have hiff : δ' = δ ↔ PropReverse r σk δ :=
    ⟨fun heq ↦ heq ▸ (isParetoStructured_iff.mp hstruct).2.2.2,
      subroutine4_eq_self_of_propReverse hδ⟩
  refine ⟨hfeas, hstruct, hiff, fun hne ↦ dominatesChainCut_iff.mpr ?_⟩
  rcases le_or_gt (tailMaxRev r σk δ) (δ (thresholdIdx r σk δ)) with hcase1 | hcase2
  · exact ⟨fun x hx ↦ case1_chainDualObj_le hδ hcase1 hx,
      exists_relaxedAssortment_chainDualObj_lt_of_last_lt r σk
        (subroutine4_case1_last_lt hδ hcase1 hne)⟩
  · exact ⟨fun x hx ↦ case2_chainDualObj_le hδ hcase2 hx,
      exists_relaxedAssortment_chainDualObj_lt_of_last_lt r σk
        (subroutine4_case2_last_lt hδ hcase2 hne)⟩

end Papers.arxiv_2510_00850
