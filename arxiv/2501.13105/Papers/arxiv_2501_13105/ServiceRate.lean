module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, V. Lalitha, "On
   the Service Rate Region of Reed-Muller Codes", arXiv:2501.13105,
   https://arxiv.org/abs/2501.13105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2501_13105.ProblemStatement

import Papers.arxiv_2501_13105.RecoveryEnumeration

/-!
# Service Rate Region of Binary Reed–Muller Codes

Formalization of Section V (Service Rate of Reed–Muller Codes) and Figure 4 of `RM-TIT.tex`:
axis-intercept equality, the maximal achievable simplex $\mathcal{A}$ and its inclusion in
$\mathcal{S}(\mathbf{G}_{\mathrm{RM}(r,m)}, \boldsymbol{1})$, exact closed-form maximal
achievable demands $\lambda_j^{\max}$ (`thm:maximal_achievable_simplex`), order monotonicity and
global rate bounds (`rm:increasing_rate`), exactness of $\mathcal{A}$ for $\mathrm{RM}(1, 2)$,
tight same-order aggregate rate bounds (`thm:sum_bound_same_order`), bounded-order sum bounds
(`thm:total_sum_bound`), the enclosing simplex $\Omega$ with factor-$2$ approximation
(`corollary:enclosing_simplex`), and a non-degenerate joint interior witness on $\mathrm{RM}(2, 4)$.

## Main declarations

* `Papers.arxiv_2501_13105.axisIntercept_rmGenMatrix_eq_coordMaxDemand`,
  `Papers.arxiv_2501_13105.one_le_coordMaxDemand_rmGenMatrix`: equality of axis intercept and
  coordinate maximum demand and unconditional lower bound $1 \le \lambda_j^{\max}$ for all
  $r, m \in \mathbb{N}$.
* `Papers.arxiv_2501_13105.maximalAchievableSimplex`,
  `Papers.arxiv_2501_13105.maximalAchievableSimplex_def`,
  `Papers.arxiv_2501_13105.convex_maximalAchievableSimplex`,
  `Papers.arxiv_2501_13105.zero_mem_maximalAchievableSimplex`,
  `Papers.arxiv_2501_13105.piSingle_coordMaxDemand_mem_maximalAchievableSimplex`,
  `Papers.arxiv_2501_13105.mem_maximalAchievableSimplex_iff`,
  `Papers.arxiv_2501_13105.mem_maximalAchievableSimplex_iff_convexCombination`,
  `Papers.arxiv_2501_13105.maximalAchievableSimplex_subset_serviceRateRegion`: maximal achievable
  simplex $\mathcal{A}$, hyperplane and Rockafellar convex-combination characterizations, and
  inclusion $\mathcal{A} \subseteq \mathcal{S}(\mathbf{G}_{\mathrm{RM}(r,m)}, \boldsymbol{1})$.
* `Papers.arxiv_2501_13105.qBinom_step_ratio`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_two_pow`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_qBinom`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq`: Gaussian $q$-binomial ratio
  simplification and closed-form maximal achievable demand
  $\lambda_j^{\max} = 1 + \binom{m-\ell}{r-\ell+1}_2 / \binom{m-\ell-1}{r-\ell}_2
  = 1 + (2^m - 2^\ell) / (2^{r+1} - 2^\ell)$ for $r + 1 \le m$.
* `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_of_order_eq`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_mono`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_strictMono`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_mono_of_le`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_bounds`,
  `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_of_order_eq`,
  `Papers.arxiv_2501_13105.rmOneTwo_maximalAchievableSimplex_eq_serviceRateRegion`: order
  invariance, order and index monotonicity (strict when $r + 1 < m$), global range
  $[1 + 2^{m-r-1}, 2^{m-r}]$ matching $d_{\mathrm{RM}(r,m)}$ at order $r$, and exactness of
  $\mathcal{A}$ for $\mathrm{RM}(1, 2)$.
* `Papers.arxiv_2501_13105.sum_sameOrder_le_and_tight`: tight upper bound
  $\sum_{j : \mathrm{ord}(j) = \ell} d_j \le \lambda_i^{\max}$ across objects of order $\ell$.
* `Papers.arxiv_2501_13105.sum_order_le_of_mem_serviceRateRegion`: upper bound
  $\sum_{j : \mathrm{ord}(j) \le \ell} d_j \le 1 + (2^m - 1) / (2^{r+1} - 2^\ell)$.
* `Papers.arxiv_2501_13105.enclosingSimplex`, `Papers.arxiv_2501_13105.enclosingSimplex_def`,
  `Papers.arxiv_2501_13105.mem_enclosingSimplex_iff`,
  `Papers.arxiv_2501_13105.convex_enclosingSimplex`,
  `Papers.arxiv_2501_13105.serviceRateRegion_subset_enclosingSimplex`,
  `Papers.arxiv_2501_13105.enclosingSimplex_ratio_lt_two`: outer simplex $\Omega$, sandwich
  $\mathcal{A} \subseteq \mathcal{S} \subseteq \Omega$, and strict factor-$2$ ratio bound.
* `Papers.arxiv_2501_13105.rmTwoFour_serviceRate_witness`: concrete $\mathrm{RM}(2, 4)$ coordinate
  maximum values ($22/7 < 10/3 < 4$) and strictly positive interior vector in
  $\mathcal{A} \cap \mathcal{S} \cap \Omega$.

## Source correspondence

* `RM-TIT.tex` (Section V):
  - Axis-intercept equality: `Papers.arxiv_2501_13105.axisIntercept_rmGenMatrix_eq_coordMaxDemand`.
  - Maximal achievable simplex $\mathcal{A}$: `Papers.arxiv_2501_13105.maximalAchievableSimplex`,
    `Papers.arxiv_2501_13105.convex_maximalAchievableSimplex`,
    `Papers.arxiv_2501_13105.mem_maximalAchievableSimplex_iff`,
    `Papers.arxiv_2501_13105.mem_maximalAchievableSimplex_iff_convexCombination`,
    `Papers.arxiv_2501_13105.maximalAchievableSimplex_subset_serviceRateRegion`.
  - Theorem 7: `Papers.arxiv_2501_13105.qBinom_step_ratio`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_two_pow`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_qBinom`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq`.
  - Increasing-rate remark: `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_eq_of_order_eq`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_mono`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_strictMono`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_mono_of_le`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_bounds`,
    `Papers.arxiv_2501_13105.coordMaxDemand_rmGenMatrix_of_order_eq`.
  - Figure 4: `Papers.arxiv_2501_13105.rmOneTwo_maximalAchievableSimplex_eq_serviceRateRegion`.
  - Theorem 8: `Papers.arxiv_2501_13105.sum_sameOrder_le_and_tight`.
  - Theorem 9: `Papers.arxiv_2501_13105.sum_order_le_of_mem_serviceRateRegion`.
  - Corollary 2: `Papers.arxiv_2501_13105.enclosingSimplex`,
    `Papers.arxiv_2501_13105.serviceRateRegion_subset_enclosingSimplex`,
    `Papers.arxiv_2501_13105.enclosingSimplex_ratio_lt_two`.
-/

@[expose] public section

open Finset Matrix TauCeti
open scoped BigOperators

namespace Papers.arxiv_2501_13105

/-! ### 1. Axis intercepts, maximal achievable simplex, and positivity -/

section MaximalSimplex

/-- For the binary Reed–Muller generator matrix `rmGenMatrix r m` and any message symbol `j`, the
axis intercept equals the coordinatewise maximum feasible demand. -/
theorem axisIntercept_rmGenMatrix_eq_coordMaxDemand (r m : ℕ) (j : Fin (rmDim r m)) :
    axisIntercept (rmGenMatrix r m) j = coordMaxDemand (rmGenMatrix r m) j :=
  axisIntercept_eq_coordMaxDemand (rmGenMatrix r m) j

private lemma piSingle_one_mem_serviceRateRegion_rmGenMatrix (r m : ℕ) (j : Fin (rmDim r m)) :
    Pi.single j (1 : ℝ) ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) := by
  classical
  obtain ⟨R, _, hmin⟩ :=
    exists_subset_isMinimalRecoverySet (rmSmallestRecoverySet_isRecoverySet r m j)
  let e₀ : RecoveryEdge (rmGenMatrix r m) := ⟨(j, R), hmin⟩
  let w : RecoveryEdge (rmGenMatrix r m) → ℝ := fun e ↦ if e = e₀ then 1 else 0
  refine ⟨w, fun e ↦ by dsimp [w]; split_ifs <;> norm_num, ?_, fun l ↦ ?_⟩
  · ext i
    rw [serviceRateVec_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      calc ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ e.1.1 = i)
            (Classical.decPred _) (recoveryHypergraph (rmGenMatrix r m)).edges, w e
          = w e₀ := Finset.sum_eq_single e₀
            (fun e _ hne ↦ by dsimp [w]; rw [ite_eq_right hne])
            (fun hnot ↦ False.elim <| hnot <|
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨mem_recoveryHypergraph_edges _ e₀, rfl⟩)
        _ = 1 := by simp [w]
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he_i : e.1.1 = i := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2
      have hne : e ≠ e₀ := fun h ↦ hij (he_i.symm.trans (congrArg (fun x ↦ x.1.1) h))
      dsimp [w]
      rw [ite_eq_right hne]
  · by_cases hl : l ∈ R
    · calc ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ l ∈ e.1.2)
              (Classical.decPred _) (recoveryHypergraph (rmGenMatrix r m)).edges, w e
          = w e₀ := Finset.sum_eq_single e₀
            (fun e _ hne ↦ by dsimp [w]; rw [ite_eq_right hne])
            (fun hnot ↦ False.elim <| hnot <|
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨mem_recoveryHypergraph_edges _ e₀, hl⟩)
        _ = 1 := by simp [w]
        _ ≤ 1 := le_rfl
    · have hz : ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ l ∈ e.1.2)
          (Classical.decPred _) (recoveryHypergraph (rmGenMatrix r m)).edges, w e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hel : l ∈ e.1.2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2
          have hne : e ≠ e₀ := fun h ↦ by subst h; exact hl hel
          dsimp [w]
          rw [ite_eq_right hne]
      rw [hz]
      exact zero_le_one

/-- Unconditionally for all `r, m : ℕ` and `j : Fin (rmDim r m)`, the maximal achievable demand
for object `j` is at least `1`. -/
theorem one_le_coordMaxDemand_rmGenMatrix (r m : ℕ) (j : Fin (rmDim r m)) :
    1 ≤ coordMaxDemand (rmGenMatrix r m) j := by
  have hmem := piSingle_one_mem_serviceRateRegion_rmGenMatrix r m j
  simpa using le_coordMaxDemand_of_mem_serviceRateRegion hmem j

/-- The maximal achievable simplex $\mathcal{A}$ of $\mathrm{RM}(r, m)$, defined as the convex
hull of `0` together with the axis-intercept vertices
`Pi.single j (coordMaxDemand (rmGenMatrix r m) j)`. -/
noncomputable def maximalAchievableSimplex (r m : ℕ) : Set (Fin (rmDim r m) → ℝ) :=
  convexHull ℝ
    (insert 0 (Set.range fun j : Fin (rmDim r m) ↦
      Pi.single j (coordMaxDemand (rmGenMatrix r m) j)))

/-- Definitional formula for `Papers.arxiv_2501_13105.maximalAchievableSimplex`. -/
theorem maximalAchievableSimplex_def (r m : ℕ) :
    maximalAchievableSimplex r m =
      convexHull ℝ
        (insert 0 (Set.range fun j : Fin (rmDim r m) ↦
          Pi.single j (coordMaxDemand (rmGenMatrix r m) j))) := (rfl)

/-- The maximal achievable simplex `maximalAchievableSimplex r m` is convex over `ℝ`. -/
theorem convex_maximalAchievableSimplex (r m : ℕ) :
    Convex ℝ (maximalAchievableSimplex r m) := by
  rw [maximalAchievableSimplex_def]
  exact convex_convexHull ℝ _

/-- The origin `0` belongs to `maximalAchievableSimplex r m`. -/
theorem zero_mem_maximalAchievableSimplex (r m : ℕ) :
    (0 : Fin (rmDim r m) → ℝ) ∈ maximalAchievableSimplex r m := by
  rw [maximalAchievableSimplex_def]
  exact subset_convexHull ℝ _ (Set.mem_insert _ _)

/-- Every axis vertex `Pi.single j (coordMaxDemand (rmGenMatrix r m) j)` belongs to
`maximalAchievableSimplex r m`. -/
theorem piSingle_coordMaxDemand_mem_maximalAchievableSimplex (r m : ℕ) (j : Fin (rmDim r m)) :
    Pi.single j (coordMaxDemand (rmGenMatrix r m) j) ∈ maximalAchievableSimplex r m := by
  rw [maximalAchievableSimplex_def]
  exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_range_self j))

private lemma exists_simplex_convexCombination {r m : ℕ} {d : Fin (rmDim r m) → ℝ}
    (hd0 : ∀ j, 0 ≤ d j)
    (hsum : ∑ j, d j / coordMaxDemand (rmGenMatrix r m) j ≤ 1) :
    ∃ (γ : Fin (rmDim r m + 1) → ℝ) (v : Fin (rmDim r m + 1) → Fin (rmDim r m) → ℝ),
      (∀ i, 0 ≤ γ i) ∧ ∑ i, γ i = 1 ∧
      (∀ i, v i ∈ insert (0 : Fin (rmDim r m) → ℝ)
        (Set.range fun j : Fin (rmDim r m) ↦ Pi.single j (coordMaxDemand (rmGenMatrix r m) j))) ∧
      ∑ i, γ i • v i = d := by
  let c : Fin (rmDim r m) → ℝ := coordMaxDemand (rmGenMatrix r m)
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_coordMaxDemand_rmGenMatrix r m j)
  let γ : Fin (rmDim r m + 1) → ℝ := Fin.cases (1 - ∑ j, d j / c j) (fun j ↦ d j / c j)
  let v : Fin (rmDim r m + 1) → Fin (rmDim r m) → ℝ :=
    Fin.cases 0 (fun j ↦ Pi.single j (c j))
  refine ⟨γ, v, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases (sub_nonneg.mpr hsum) (fun j ↦ div_nonneg (hd0 j) (hc_pos j).le) i
  · rw [Fin.sum_univ_succ]
    simp [γ]
  · intro i
    refine Fin.cases (Set.mem_insert _ _) (fun j ↦ Set.mem_insert_of_mem _ (Set.mem_range_self j)) i
  · rw [Fin.sum_univ_succ]
    have h0 : γ 0 • v 0 = 0 := by simp [v]
    have htail : ∑ j : Fin (rmDim r m), γ j.succ • v j.succ =
        ∑ j : Fin (rmDim r m), Pi.single j (d j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [γ, v, Fin.cases_succ]
      ext k
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
      split_ifs with hk
      · subst hk
        exact div_mul_cancel₀ _ (hc_pos k).ne'
      · exact mul_zero _
    rw [h0, zero_add, htail]
    ext k
    rw [Finset.sum_apply]
    simp [Pi.single_apply]

/-- Membership characterization of `Papers.arxiv_2501_13105.maximalAchievableSimplex`: `d` lies in
`maximalAchievableSimplex r m` iff `d` is coordinatewise nonnegative and
`∑ j, d j / coordMaxDemand (rmGenMatrix r m) j ≤ 1`. -/
@[simp, grind =]
theorem mem_maximalAchievableSimplex_iff {r m : ℕ} {d : Fin (rmDim r m) → ℝ} :
    d ∈ maximalAchievableSimplex r m ↔
      (∀ j, 0 ≤ d j) ∧ ∑ j, d j / coordMaxDemand (rmGenMatrix r m) j ≤ 1 := by
  let c : Fin (rmDim r m) → ℝ := coordMaxDemand (rmGenMatrix r m)
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_coordMaxDemand_rmGenMatrix r m j)
  constructor
  · intro hd
    let T : Set (Fin (rmDim r m) → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j / c j ≤ 1}
    have hconv : Convex ℝ T := by
      rintro x ⟨hx0, hxs⟩ y ⟨hy0, hys⟩ a b ha hb hab
      refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)), ?_⟩
      calc ∑ j, (a * x j + b * y j) / c j
          = a * (∑ j, x j / c j) + b * (∑ j, y j / c j) := by
            simp_rw [add_div, Finset.sum_add_distrib, mul_div_assoc, Finset.mul_sum]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
        _ = 1 := by linarith
    have hsub : insert (0 : Fin (rmDim r m) → ℝ)
        (Set.range fun j : Fin (rmDim r m) ↦ Pi.single j (c j)) ⊆ T := by
      rintro x (rfl | ⟨j, rfl⟩)
      · exact ⟨fun _ ↦ le_rfl, by simp⟩
      · refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only
          rw [Pi.single_apply]
          split_ifs
          · exact (hc_pos j).le
          · exact le_rfl
        · dsimp only
          rw [Finset.sum_eq_single j]
          · rw [Pi.single_eq_same, div_self (hc_pos j).ne']
          · intro i _ hne
            rw [Pi.single_eq_of_ne hne, zero_div]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ j))
    rw [maximalAchievableSimplex_def] at hd
    exact convexHull_min hsub hconv hd
  · rintro ⟨hd0, hsum⟩
    obtain ⟨γ, v, hγ0, hγ1, hv, hcomb⟩ := exists_simplex_convexCombination hd0 hsum
    rw [maximalAchievableSimplex_def]
    exact mem_convexHull_of_exists_fintype γ v hγ0 hγ1 hv hcomb

/-- Explicit finite convex-combination characterization of `maximalAchievableSimplex r m`. -/
theorem mem_maximalAchievableSimplex_iff_convexCombination {r m : ℕ} {d : Fin (rmDim r m) → ℝ} :
    d ∈ maximalAchievableSimplex r m ↔
      ∃ (p : ℕ) (γ : Fin p → ℝ) (v : Fin p → Fin (rmDim r m) → ℝ),
        (∀ i, 0 ≤ γ i) ∧ ∑ i, γ i = 1 ∧
        (∀ i, v i ∈ insert (0 : Fin (rmDim r m) → ℝ)
          (Set.range fun j : Fin (rmDim r m) ↦
            Pi.single j (coordMaxDemand (rmGenMatrix r m) j))) ∧
        ∑ i, γ i • v i = d := by
  constructor
  · intro hd
    obtain ⟨hd0, hsum⟩ := mem_maximalAchievableSimplex_iff.mp hd
    obtain ⟨γ, v, hγ0, hγ1, hv, hcomb⟩ := exists_simplex_convexCombination hd0 hsum
    exact ⟨rmDim r m + 1, γ, v, hγ0, hγ1, hv, hcomb⟩
  · rintro ⟨p, γ, v, hγ0, hγ1, hv, hcomb⟩
    rw [maximalAchievableSimplex_def]
    exact mem_convexHull_of_exists_fintype γ v hγ0 hγ1 hv hcomb

/-- The maximal achievable simplex is always contained in the unit-capacity service rate region:
`maximalAchievableSimplex r m ⊆ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1)`. -/
theorem maximalAchievableSimplex_subset_serviceRateRegion (r m : ℕ) :
    maximalAchievableSimplex r m ⊆ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) := by
  rw [maximalAchievableSimplex_def]
  refine convexHull_min ?_ (convex_serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1))
  rintro x (rfl | ⟨j, rfl⟩)
  · exact zero_mem_serviceRateRegion (rmGenMatrix r m) fun _ ↦ zero_le_one
  · exact piSingle_coordMaxDemand_mem_serviceRateRegion (rmGenMatrix r m) j

end MaximalSimplex

/-! ### 2. Closed-form maximal achievable demand (`thm:maximal_achievable_simplex`) -/

section MaximalAchievableDemand

private lemma cast_qBinom_two (n k : ℕ) :
    ((qBinom (2 : ℕ) n k : ℕ) : ℝ) = qBinom (2 : ℝ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) 2 n k

/-- Ratio of adjacent binary Gaussian binomial coefficients for `r + 1 ≤ m` and `ℓ ≤ r`:
$\binom{m - \ell}{r - \ell + 1}_2 / \binom{m - \ell - 1}{r - \ell}_2
= (2^m - 2^\ell) / (2^{r + 1} - 2^\ell)$. -/
theorem qBinom_step_ratio {r m ℓ : ℕ} (hrm : r + 1 ≤ m) (hℓr : ℓ ≤ r) :
    (qBinom 2 (m - ℓ) (r - ℓ + 1) : ℝ) / (qBinom 2 (m - ℓ - 1) (r - ℓ) : ℝ) =
      ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
  rw [← cast_qBinom_two (m - ℓ) (r - ℓ + 1), ← cast_qBinom_two (m - ℓ - 1) (r - ℓ)]
  let N' : ℕ := m - ℓ - 1
  let K : ℕ := r - ℓ
  have hN : m - ℓ = N' + 1 := by omega
  have hK_le : K ≤ N' := by omega
  have hpos_den : (0 : ℝ) < ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos 2 hK_le)
  have hpow1_lt : (1 : ℕ) < 2 ^ (K + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow2_le : 1 ≤ 2 ^ (N' - K) := Nat.one_le_pow (N' - K) 2 (by omega)
  have hpowℓ_lt : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ < r + 1)
  have h1 : ((qBinom (2 : ℕ) (N' + 1) (K + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (K + 1) * ((qBinom (2 : ℕ) N' (K + 1) : ℕ) : ℝ) +
        ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) (qBinom_succ_succ 2 N' K)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
  have h2 : ((qBinom (2 : ℕ) N' (K + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) - 1) =
      ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (N' - K) - 1) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) (qBinom_mul_pow_sub_one 2 N' K)
    simpa only [Nat.cast_mul, Nat.cast_sub (le_of_lt hpow1_lt), Nat.cast_sub hpow2_le,
      Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hnat
  have hsub_ne : (2 : ℝ) ^ (K + 1) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hpow1_lt
    linarith
  have hden_ne : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ ≠ 0 := sub_ne_zero.mpr hpowℓ_lt.ne'
  have hexp_N : (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (N' - K) = (2 : ℝ) ^ (N' + 1) := by
    rw [← pow_add, show K + 1 + (N' - K) = N' + 1 by omega]
  have hexp_m : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (N' + 1) = (2 : ℝ) ^ m := by
    rw [← pow_add, show ℓ + (N' + 1) = m by omega]
  have hexp_r : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (r + 1) := by
    rw [← pow_add, show ℓ + (K + 1) = r + 1 by omega]
  have hmul : ((qBinom (2 : ℕ) (m - ℓ) (r - ℓ + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) - 1) =
      ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (N' + 1) - 1) := by
    rw [hN]
    calc ((qBinom (2 : ℕ) (N' + 1) (K + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) - 1)
        = ((2 : ℝ) ^ (K + 1) * ((qBinom (2 : ℕ) N' (K + 1) : ℕ) : ℝ) +
              ((qBinom (2 : ℕ) N' K : ℕ) : ℝ)) * ((2 : ℝ) ^ (K + 1) - 1) := by rw [h1]
      _ = (2 : ℝ) ^ (K + 1) * (((qBinom (2 : ℕ) N' (K + 1) : ℕ) : ℝ) *
              ((2 : ℝ) ^ (K + 1) - 1)) +
            ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) - 1) := by ring
      _ = (2 : ℝ) ^ (K + 1) * (((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (N' - K) - 1)) +
            ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) - 1) := by rw [h2]
      _ = ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ (N' - K) - 1) := by
            ring
      _ = ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) * ((2 : ℝ) ^ (N' + 1) - 1) := by rw [hexp_N]
  have hstep : ((qBinom (2 : ℕ) (m - ℓ) (r - ℓ + 1) : ℕ) : ℝ) / ((qBinom (2 : ℕ) N' K : ℕ) : ℝ) =
      ((2 : ℝ) ^ (N' + 1) - 1) / ((2 : ℝ) ^ (K + 1) - 1) := by
    rw [div_eq_div_iff hpos_den.ne' hsub_ne]
    linarith [hmul]
  rw [show m - ℓ - 1 = N' from rfl, show r - ℓ = K from rfl, hstep,
    div_eq_div_iff hsub_ne hden_ne]
  calc ((2 : ℝ) ^ (N' + 1) - 1) * ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)
      = ((2 : ℝ) ^ (N' + 1) - 1) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (K + 1) - (2 : ℝ) ^ ℓ) := by
        rw [hexp_r]
    _ = ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (N' + 1) - (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ (K + 1) - 1) := by
        ring
    _ = ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ (K + 1) - 1) := by rw [hexp_m]

private lemma coordMaxDemand_rmGenMatrix_le_two_pow {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    coordMaxDemand (rmGenMatrix r m) j ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ rmObjectOrder r m j) /
        ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ rmObjectOrder r m j) := by
  classical
  let ℓ : ℕ := rmObjectOrder r m j
  let S : Finset (Fin (2 ^ m)) := rmSmallestRecoverySet r m j
  have hℓr : ℓ ≤ r := rmObjectOrder_le r m j
  have hℓm : ℓ ≤ m := hℓr.trans (Nat.le_of_succ_le hrm)
  have h0S : (0 : Fin (2 ^ m)) ∈ S := zero_mem_rmSmallestRecoverySet r m j
  have hScard : #S = 2 ^ ℓ := card_rmSmallestRecoverySet r m j
  have hpow_r : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ < r + 1)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ := sub_pos.mpr hpow_r
  let y : Fin (2 ^ m) → ℝ :=
    fun p ↦ if p = 0 then 1 else if p ∈ S then 0 else 1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)
  have hy0 : ∀ p, 0 ≤ y p := fun p ↦ by
    dsimp [y]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg zero_le_one hden_pos.le
  let H' := inducedRecoveryHypergraph (rmGenMatrix r m) {j}
  have hy_cover : H'.IsFracVertexCover y := by
    refine ⟨fun p _ ↦ hy0 p, fun e he ↦ ?_⟩
    have he_mem : e ∈ (inducedRecoveryHypergraph (rmGenMatrix r m) {j}).edges := he
    have he_j : e.1.1 = j := by simpa using mem_inducedRecoveryHypergraph_edges_iff.mp he_mem
    dsimp only [H']
    rw [inducedRecoveryHypergraph_def,
      MultiHypergraph.induceEdges_inc_of_mem (by rwa [← inducedRecoveryHypergraph_def]),
      recoveryHypergraph_inc]
    let R : Finset (Fin (2 ^ m)) := e.1.2
    have hR_sum : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 := (he_j ▸ e.2).sum_col_eq
    by_cases hRS : R = S
    · change 1 ≤ ∑ p ∈ R, y p
      rw [hRS]
      calc (1 : ℝ) = y 0 := by simp [y]
        _ ≤ ∑ p ∈ S, y p := Finset.single_le_sum (fun p _ ↦ hy0 p) h0S
    · have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hR_sum hRS).2.1
      have hpow_sub : 2 ^ ℓ ≤ 2 ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (hℓr.trans (Nat.le_succ r))
      have hge_real : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ ≤ (#(R \ S) : ℝ) := by
        have hnat : ((2 ^ (r + 1) - 2 ^ ℓ : ℕ) : ℝ) ≤ (#(R \ S) : ℝ) := by exact_mod_cast hge
        rwa [Nat.cast_sub hpow_sub, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hnat
      have hval_diff : ∀ p ∈ R \ S, y p = 1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := fun p hp ↦ by
        have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
        have hp0 : p ≠ 0 := fun h ↦ hpS (h ▸ h0S)
        simp [y, hp0, hpS]
      calc (1 : ℝ)
          = ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) * (1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) := by
            rw [mul_one_div, div_self hden_pos.ne']
        _ ≤ (#(R \ S) : ℝ) * (1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) :=
            mul_le_mul_of_nonneg_right hge_real (div_nonneg zero_le_one hden_pos.le)
        _ = ∑ p ∈ R \ S, y p := by
            rw [Finset.sum_congr rfl hval_diff, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ R, y p :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ hy0 p
  have hy_sz : H'.vertexCoverSize y ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
    have hle_univ : H'.vertexCoverSize y ≤ ∑ p : Fin (2 ^ m), y p := by
      rw [MultiHypergraph.vertexCoverSize_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        ((recoveryHypergraph (rmGenMatrix r m)).isSubhypergraph_induceEdges _).1
        fun p _ _ ↦ hy0 p
    have hsplit : ∑ p : Fin (2 ^ m), y p =
        (∑ p ∈ (Finset.univ : Finset (Fin (2 ^ m))) \ S, y p) + ∑ p ∈ S, y p :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    have hsum_S : ∑ p ∈ S, y p = 1 := by
      rw [← Finset.add_sum_erase S y h0S]
      have htail : ∑ p ∈ S.erase 0, y p = 0 := Finset.sum_eq_zero fun p hp ↦ by
        simp [y, (Finset.mem_erase.mp hp).1, Finset.mem_of_mem_erase hp]
      rw [htail, add_zero]
      simp [y]
    have hsum_out : ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ m))) \ S, y p =
        ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
      have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ m))) \ S, y p =
          ∑ _p ∈ (Finset.univ : Finset (Fin (2 ^ m))) \ S,
            1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
          have hp0 : p ≠ 0 := fun h ↦ hpS (h ▸ h0S)
          simp [y, hp0, hpS]
      have hcard_out : #((Finset.univ : Finset (Fin (2 ^ m))) \ S) = 2 ^ m - 2 ^ ℓ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]
      have hpow_m : 2 ^ ℓ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hℓm
      rw [hcongr, Finset.sum_const, hcard_out, nsmul_eq_mul, Nat.cast_sub hpow_m]
      push_cast
      rw [mul_one_div]
    rw [hsplit, hsum_S, hsum_out, add_comm] at hle_univ
    exact hle_univ
  obtain ⟨d, hd, hdj⟩ := exists_mem_serviceRateRegion_eval_eq_coordMaxDemand (rmGenMatrix r m) j
  have hsum := sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion {j} hd
  rw [Finset.sum_singleton, hdj] at hsum
  exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cover).trans hy_sz)

private lemma qBinom_le_coordMaxDemand_rmGenMatrix {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    1 + (qBinom 2 (m - rmObjectOrder r m j) (r - rmObjectOrder r m j + 1) : ℝ) /
        (qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j) : ℝ) ≤
      coordMaxDemand (rmGenMatrix r m) j := by
  classical
  let ℓ : ℕ := rmObjectOrder r m j
  let S : Finset (Fin (2 ^ m)) := rmSmallestRecoverySet r m j
  have hℓr : ℓ ≤ r := rmObjectOrder_le r m j
  have hpos_den : 0 < qBinom 2 (m - ℓ - 1) (r - ℓ) := Nat.qBinom_pos 2 (by omega)
  let denom : ℝ := ((qBinom (2 : ℕ) (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := Nat.cast_pos.mpr hpos_den
  let eS : RecoveryEdge (rmGenMatrix r m) :=
    ⟨(j, S), rmSmallestRecoverySet_isMinimalRecoverySet hrm j⟩
  let T : Finset (RecoveryEdge (rmGenMatrix r m)) :=
    Finset.univ.filter fun e ↦ e.1.1 = j ∧ e.1.2 ≠ S ∧ #e.1.2 = 2 ^ (r + 1) - 2 ^ ℓ
  have heS_not_T : eS ∉ T := by simp [T, eS]
  let w : RecoveryEdge (rmGenMatrix r m) → ℝ :=
    fun e ↦ if e = eS then 1 else if e ∈ T then 1 / denom else 0
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦ by
    dsimp [w]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg zero_le_one hdenom_pos.le
    · exact le_rfl
  have hsum_split : ∀ (P : RecoveryEdge (rmGenMatrix r m) → Prop) [DecidablePred P],
      ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) P (Classical.decPred _)
          (recoveryHypergraph (rmGenMatrix r m)).edges, w e =
        (if P eS then 1 else 0) + (#(T.filter P) : ℝ) / denom := by
    intro P dP
    let s := @Finset.filter (RecoveryEdge (rmGenMatrix r m)) P (Classical.decPred _)
      (recoveryHypergraph (rmGenMatrix r m)).edges
    have hw_split : ∀ e : RecoveryEdge (rmGenMatrix r m),
        w e = (if e = eS then (1 : ℝ) else 0) + (if e ∈ T then 1 / denom else 0) := fun e ↦ by
      dsimp [w]
      split_ifs with he1 he2
      · exact False.elim (heS_not_T (he1 ▸ he2))
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
    have hsum1 : ∑ e ∈ s, (if e = eS then (1 : ℝ) else 0) = if P eS then 1 else 0 := by
      rw [Finset.sum_ite_eq']
      have heS_mem : eS ∈ s ↔ P eS := by
        simp [s, (@Finset.mem_filter _ _ (Classical.decPred _) _ _),
          mem_recoveryHypergraph_edges]
      by_cases hP : P eS <;> simp [hP, heS_mem]
    have hsum2 : ∑ e ∈ s, (if e ∈ T then 1 / denom else 0) = (#(T.filter P) : ℝ) / denom := by
      have hfilt : s.filter (· ∈ T) = T.filter P := by
        ext e
        simp only [s, Finset.mem_filter, (@Finset.mem_filter _ _ (Classical.decPred _) _ _),
          mem_recoveryHypergraph_edges, true_and]
        tauto
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    calc ∑ e ∈ s, w e
        = ∑ e ∈ s, ((if e = eS then (1 : ℝ) else 0) + (if e ∈ T then 1 / denom else 0)) :=
          Finset.sum_congr rfl fun e _ ↦ hw_split e
      _ = (∑ e ∈ s, if e = eS then (1 : ℝ) else 0) +
            (∑ e ∈ s, if e ∈ T then 1 / denom else 0) := Finset.sum_add_distrib
      _ = (if P eS then 1 else 0) + (#(T.filter P) : ℝ) / denom := by rw [hsum1, hsum2]
  have hw_cap : ∀ l : Fin (2 ^ m),
      ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ l ∈ e.1.2)
          (Classical.decPred _) (recoveryHypergraph (rmGenMatrix r m)).edges, w e ≤ 1 := by
    intro l
    rw [hsum_split (fun e ↦ l ∈ e.1.2)]
    by_cases hlS : l ∈ S
    · have hemp : T.filter (fun e ↦ l ∈ e.1.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heT, hel⟩
        rcases (Finset.mem_filter.mp heT).2 with ⟨hej, hene, hecard⟩
        have hdisj := disjoint_rmSmallestRecoverySet_of_sum_col_eq_of_ne_card hrm
          (hej ▸ e.2).sum_col_eq hene (by simpa [ℓ] using hecard)
        exact Finset.disjoint_left.mp hdisj hel hlS
      simp [eS, hlS, hemp]
    · have hnot_eS : ¬ l ∈ eS.1.2 := hlS
      let e_cov : {e : RecoveryEdge (rmGenMatrix r m) // e ∈ T.filter (fun e ↦ l ∈ e.1.2)} ≃
          {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
            R ≠ S ∧ #R = 2 ^ (r + 1) - 2 ^ ℓ ∧ l ∈ R} :=
        { toFun := fun e ↦
            have he := Finset.mem_filter.mp e.2
            have heT := (Finset.mem_filter.mp he.1).2
            ⟨e.1.1.2, heT.1 ▸ e.1.2, heT.2.1, heT.2.2, he.2⟩
          invFun := fun R ↦ ⟨⟨(j, R.1), R.2.1⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, R.2.2.1, R.2.2.2.1⟩, R.2.2.2.2⟩⟩
          left_inv := fun e ↦ by
            have heT := (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).2
            exact Subtype.ext (Subtype.ext (Prod.ext heT.1.symm rfl))
          right_inv := fun _ ↦ rfl }
      have hcard_l : #(T.filter (fun e ↦ l ∈ e.1.2)) = qBinom 2 (m - ℓ - 1) (r - ℓ) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e_cov]
        exact (recoverySetCount_ne_smallest hrm j).2.2 l hlS
      rw [ite_eq_right hnot_eS, zero_add, hcard_l]
      change denom / denom ≤ 1
      rw [div_self hdenom_pos.ne']
  have hmem_reg : serviceRateVec (rmGenMatrix r m) w ∈
      serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) := ⟨w, hw0, rfl, hw_cap⟩
  have hrate_j : serviceRateVec (rmGenMatrix r m) w j =
      1 + (qBinom 2 (m - ℓ) (r - ℓ + 1) : ℝ) / (qBinom 2 (m - ℓ - 1) (r - ℓ) : ℝ) := by
    rw [serviceRateVec_apply, hsum_split (fun e ↦ e.1.1 = j)]
    have hfilt_T : T.filter (fun e ↦ e.1.1 = j) = T :=
      Finset.filter_eq_self.mpr fun e heT ↦ (Finset.mem_filter.mp heT).2.1
    let e_all : {e : RecoveryEdge (rmGenMatrix r m) // e ∈ T} ≃
        {R : Finset (Fin (2 ^ m)) // IsMinimalRecoverySet (rmGenMatrix r m) j R ∧
          R ≠ S ∧ #R = 2 ^ (r + 1) - 2 ^ ℓ} :=
      { toFun := fun e ↦
          have heT := (Finset.mem_filter.mp e.2).2
          ⟨e.1.1.2, heT.1 ▸ e.1.2, heT.2.1, heT.2.2⟩
        invFun := fun R ↦ ⟨⟨(j, R.1), R.2.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, R.2.2.1, R.2.2.2⟩⟩
        left_inv := fun e ↦ by
          have heT := (Finset.mem_filter.mp e.2).2
          exact Subtype.ext (Subtype.ext (Prod.ext heT.1.symm rfl))
        right_inv := fun _ ↦ rfl }
    have hcard_T : #T = qBinom 2 (m - ℓ) (r - ℓ + 1) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e_all,
        show r - ℓ + 1 = r + 1 - ℓ by omega]
      exact (recoverySetCount_ne_smallest hrm j).1
    rw [ite_eq_left (rfl : eS.1.1 = j), hfilt_T, hcard_T]
    dsimp only [denom]
    rw [cast_qBinom_two (m - ℓ) (r - ℓ + 1), cast_qBinom_two (m - ℓ - 1) (r - ℓ)]
  exact hrate_j ▸ le_coordMaxDemand_of_mem_serviceRateRegion hmem_reg j

/-- Closed-form two-power formula for the maximal achievable demand
(`thm:maximal_achievable_simplex`) when `r + 1 ≤ m`:
$\lambda_j^{\max} = 1 + (2^m - 2^\ell) / (2^{r + 1} - 2^\ell)$ where
$\ell = \mathrm{rmObjectOrder}\, r\, m\, j$. -/
theorem coordMaxDemand_rmGenMatrix_eq_two_pow {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    coordMaxDemand (rmGenMatrix r m) j =
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ rmObjectOrder r m j) /
        ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ rmObjectOrder r m j) := by
  have hup := coordMaxDemand_rmGenMatrix_le_two_pow hrm j
  have hlo := qBinom_le_coordMaxDemand_rmGenMatrix hrm j
  rw [qBinom_step_ratio hrm (rmObjectOrder_le r m j)] at hlo
  exact le_antisymm hup hlo

/-- Closed-form Gaussian $q$-binomial formula for the maximal achievable demand
(`thm:maximal_achievable_simplex`) when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_eq_qBinom {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    coordMaxDemand (rmGenMatrix r m) j =
      1 + (qBinom 2 (m - rmObjectOrder r m j) (r - rmObjectOrder r m j + 1) : ℝ) /
        (qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j) : ℝ) := by
  rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm j,
    qBinom_step_ratio hrm (rmObjectOrder_le r m j)]

/-- Combined characterization of the maximal achievable demand and axis intercept
(`thm:maximal_achievable_simplex`) when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_eq {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m)) :
    coordMaxDemand (rmGenMatrix r m) j =
        1 + (qBinom 2 (m - rmObjectOrder r m j) (r - rmObjectOrder r m j + 1) : ℝ) /
          (qBinom 2 (m - rmObjectOrder r m j - 1) (r - rmObjectOrder r m j) : ℝ) ∧
      coordMaxDemand (rmGenMatrix r m) j =
        1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ rmObjectOrder r m j) /
          ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ rmObjectOrder r m j) ∧
      axisIntercept (rmGenMatrix r m) j = coordMaxDemand (rmGenMatrix r m) j :=
  ⟨coordMaxDemand_rmGenMatrix_eq_qBinom hrm j, coordMaxDemand_rmGenMatrix_eq_two_pow hrm j,
    axisIntercept_rmGenMatrix_eq_coordMaxDemand r m j⟩

end MaximalAchievableDemand

/-! ### 3. Order monotonicity, global rate bounds, and RM(1, 2) exactness (`rm:increasing_rate`) -/

section MonotonicityAndBounds

/-- Objects of equal degree order have equal maximal achievable demand when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_eq_of_order_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {i j : Fin (rmDim r m)} (hij : rmObjectOrder r m i = rmObjectOrder r m j) :
    coordMaxDemand (rmGenMatrix r m) i = coordMaxDemand (rmGenMatrix r m) j := by
  rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm i, coordMaxDemand_rmGenMatrix_eq_two_pow hrm j, hij]

private lemma order_formula_mono {r m ℓ₁ ℓ₂ : ℕ} (hrm : r + 1 ≤ m) (h12 : ℓ₁ ≤ ℓ₂)
    (h2r : ℓ₂ ≤ r) :
    1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ₁) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₁) ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ₂) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₂) := by
  have hd1 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₁ := by
    have : (2 : ℝ) ^ ℓ₁ < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ₁ < r + 1)
    linarith
  have hd2 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₂ := by
    have : (2 : ℝ) ^ ℓ₂ < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ₂ < r + 1)
    linarith
  have hle_pows : (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ ℓ₂ := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) h12
  have hle_m : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hrm
  rw [add_le_add_iff_left, div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- Maximal achievable demand is monotone in `rmObjectOrder r m j` when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_mono {r m : ℕ} (hrm : r + 1 ≤ m)
    {i j : Fin (rmDim r m)} (hij : rmObjectOrder r m i ≤ rmObjectOrder r m j) :
    coordMaxDemand (rmGenMatrix r m) i ≤ coordMaxDemand (rmGenMatrix r m) j := by
  rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm i, coordMaxDemand_rmGenMatrix_eq_two_pow hrm j]
  exact order_formula_mono hrm hij (rmObjectOrder_le r m j)

/-- Maximal achievable demand is strictly increasing in `rmObjectOrder r m j` whenever
`r + 1 < m`. -/
theorem coordMaxDemand_rmGenMatrix_strictMono {r m : ℕ} (hrm : r + 1 < m)
    {i j : Fin (rmDim r m)} (hij : rmObjectOrder r m i < rmObjectOrder r m j) :
    coordMaxDemand (rmGenMatrix r m) i < coordMaxDemand (rmGenMatrix r m) j := by
  let ℓ₁ := rmObjectOrder r m i
  let ℓ₂ := rmObjectOrder r m j
  have h2r : ℓ₂ ≤ r := rmObjectOrder_le r m j
  have hd1 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₁ := by
    have : (2 : ℝ) ^ ℓ₁ < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ₁ < r + 1)
    linarith
  have hd2 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ₂ := by
    have : (2 : ℝ) ^ ℓ₂ < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ₂ < r + 1)
    linarith
  have hlt_pows : (2 : ℝ) ^ ℓ₁ < (2 : ℝ) ^ ℓ₂ := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) hij
  have hlt_m : (2 : ℝ) ^ (r + 1) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) hrm
  rw [coordMaxDemand_rmGenMatrix_eq_two_pow (Nat.le_of_lt hrm) i,
    coordMaxDemand_rmGenMatrix_eq_two_pow (Nat.le_of_lt hrm) j,
    add_lt_add_iff_left, div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- Maximal achievable demand is monotone in the canonical object index `j : Fin (rmDim r m)`
when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_mono_of_le {r m : ℕ} (hrm : r + 1 ≤ m)
    {i j : Fin (rmDim r m)} (hij : i ≤ j) :
    coordMaxDemand (rmGenMatrix r m) i ≤ coordMaxDemand (rmGenMatrix r m) j := by
  apply coordMaxDemand_rmGenMatrix_mono hrm
  rw [rmObjectOrder_def, rmObjectOrder_def]
  exact rmRowSubset_card_mono hij

/-- Global bounds `1 + 2 ^ (m - r - 1) ≤ coordMaxDemand (rmGenMatrix r m) j ≤ 2 ^ (m - r)` for
every `j : Fin (rmDim r m)` when `r + 1 ≤ m`. -/
theorem coordMaxDemand_rmGenMatrix_bounds {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    1 + (2 : ℝ) ^ (m - r - 1) ≤ coordMaxDemand (rmGenMatrix r m) j ∧
      coordMaxDemand (rmGenMatrix r m) j ≤ (2 : ℝ) ^ (m - r) := by
  have hlo_ord : 1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ (0 : ℕ)) /
      ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ (0 : ℕ)) ≤ coordMaxDemand (rmGenMatrix r m) j := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm j]
    exact order_formula_mono hrm (Nat.zero_le _) (rmObjectOrder_le r m j)
  have hhi_ord : coordMaxDemand (rmGenMatrix r m) j ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ r) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ r) := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm j]
    exact order_formula_mono hrm (rmObjectOrder_le r m j) le_rfl
  have hden0 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (Nat.succ_pos r)
    linarith
  have hlo_alg : 1 + (2 : ℝ) ^ (m - r - 1) ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ (0 : ℕ)) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ (0 : ℕ)) := by
    rw [pow_zero, add_le_add_iff_left, le_div_iff₀ hden0]
    have hmul : (2 : ℝ) ^ (m - r - 1) * (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ m := by
      rw [← pow_add, show m - r - 1 + (r + 1) = m by omega]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - r - 1) := by
      exact_mod_cast Nat.one_le_pow (m - r - 1) 2 (by omega)
    nlinarith
  have hhi_alg : 1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ r) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ r) =
      (2 : ℝ) ^ (m - r) := by
    have hpowr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hden_eq : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ r = (2 : ℝ) ^ r := by rw [pow_succ']; ring
    have hmul : (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ m := by
      rw [← pow_add, show m - r + r = m by omega]
    rw [hden_eq]
    field_simp [hpowr_pos.ne']
    linarith [hmul]
  exact ⟨hlo_alg.trans hlo_ord, hhi_ord.trans_eq hhi_alg⟩

/-- For an order-`r` message symbol (`rmObjectOrder r m j = r`) with `r + 1 ≤ m`, the maximal
achievable demand equals `2 ^ (m - r)`, i.e., the minimum Hamming distance of $\mathrm{RM}(r, m)$.
-/
theorem coordMaxDemand_rmGenMatrix_of_order_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r) :
    coordMaxDemand (rmGenMatrix r m) j = (2 : ℝ) ^ (m - r) ∧
      (2 : ℝ) ^ (m - r) =
        (Set.hammingMinDist
          (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) : ℝ) ∧
      (2 : ℝ) ^ (m - r) =
        (Set.hammingMinDist
          (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) :
            Set (Fin (2 ^ m) → ZMod 2)) : ℝ) := by
  have hpow_r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hden_eq : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ r = (2 : ℝ) ^ r := by rw [pow_succ']; ring
  have hmul : (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ m := by
    rw [← pow_add, show m - r + r = m by omega]
  have hval : coordMaxDemand (rmGenMatrix r m) j = (2 : ℝ) ^ (m - r) := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm j, hord, hden_eq]
    field_simp [hpow_r.ne']
    linarith [hmul]
  have hdist1 : Set.hammingMinDist
      (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) :=
    hammingMinDist_reedMullerCode_zmod_two (Nat.le_of_succ_le hrm)
  have hdist2 : Set.hammingMinDist
      (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) :
        Set (Fin (2 ^ m) → ZMod 2)) = 2 ^ (m - r) :=
    hammingMinDist_reindex_reedMullerCode_zmod_two (Nat.le_of_succ_le hrm)
  exact ⟨hval, by exact_mod_cast hdist1.symm, by exact_mod_cast hdist2.symm⟩

/-- Exactness of the maximal achievable simplex for $\mathrm{RM}(1, 2)$ (Figure 4):
`maximalAchievableSimplex 1 2 = serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1)`. -/
theorem rmOneTwo_maximalAchievableSimplex_eq_serviceRateRegion :
    maximalAchievableSimplex 1 2 = serviceRateRegion (rmGenMatrix 1 2) (fun _ ↦ 1) := by
  refine Set.Subset.antisymm (maximalAchievableSimplex_subset_serviceRateRegion 1 2) ?_
  intro d hd
  obtain ⟨hd0, hsum⟩ := rmOneTwo_mem_serviceRateRegion_iff.mp hd
  have hc2 : ∀ j : Fin (rmDim 1 2), coordMaxDemand (rmGenMatrix 1 2) j = 2 := fun j ↦ by
    have hb := coordMaxDemand_rmGenMatrix_bounds (r := 1) (m := 2) (by omega) j
    norm_num at hb
    linarith
  rw [mem_maximalAchievableSimplex_iff]
  refine ⟨hd0, ?_⟩
  simp_rw [hc2]
  rw [← Finset.sum_div]
  linarith

end MonotonicityAndBounds

/-! ### 4. Same-order and bounded-order sum bounds (`thm:sum_bound_same_order`,
`thm:total_sum_bound`) -/

section SumBounds

private lemma sum_sameOrder_le {r m : ℕ} (hrm : r + 1 ≤ m) {ℓ : ℕ} (hℓr : ℓ ≤ r)
    {d : Fin (rmDim r m) → ℝ} (hd : d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1)) :
    (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) ≤
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
  classical
  obtain ⟨w, hw0, rfl, hwc⟩ := (mem_serviceRateRegion_iff).mp hd
  let edges := (recoveryHypergraph (rmGenMatrix r m)).edges
  let Eℓ := edges.filter fun e ↦ rmObjectOrder r m e.1.1 = ℓ
  let E_small := Eℓ.filter fun e ↦ e.1.2 = rmSmallestRecoverySet r m e.1.1
  let E_other := Eℓ.filter fun e ↦ e.1.2 ≠ rmSmallestRecoverySet r m e.1.1
  have hsum_d :
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ,
        serviceRateVec (rmGenMatrix r m) w j) = ∑ e ∈ Eℓ, w e := by
    have h1 : ∀ j : Fin (rmDim r m),
        serviceRateVec (rmGenMatrix r m) w j = ∑ e ∈ edges with e.1.1 = j, w e := fun j ↦ by
      rw [serviceRateVec_apply]
      exact Finset.sum_congr (by ext e; simp [edges, mem_recoveryHypergraph_edges]) fun _ _ ↦ rfl
    simp_rw [h1]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr (Finset.ext fun e ↦ ?_) fun _ _ ↦ rfl
      simp [Eℓ, edges, mem_recoveryHypergraph_edges]
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact hne (he1.2.symm.trans he2.2)
  let A : ℝ := ∑ e ∈ E_small, w e
  let B : ℝ := ∑ e ∈ E_other, w e
  have hsplit : ∑ e ∈ Eℓ, w e = A + B :=
    (Finset.sum_filter_add_sum_filter_not Eℓ (fun e ↦ e.1.2 = rmSmallestRecoverySet r m e.1.1)
      w).symm
  have hA_le : A ≤ 1 := by
    have hsub : E_small ⊆ @Finset.filter (RecoveryEdge (rmGenMatrix r m))
        (fun e ↦ (0 : Fin (2 ^ m)) ∈ e.1.2) (Classical.decPred _) edges := fun e he ↦ by
      have he1 := Finset.mem_filter.mp he
      have heℓ := Finset.mem_filter.mp he1.1
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨heℓ.1, ?_⟩
      rw [he1.2]
      exact zero_mem_rmSmallestRecoverySet r m e.1.1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hw0 e).trans (hwc 0)
  have hcap_sum : ∑ p : Fin (2 ^ m),
      ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ p ∈ e.1.2)
        (Classical.decPred _) edges, w e ≤ (2 : ℝ) ^ m := by
    calc ∑ p : Fin (2 ^ m),
          ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ p ∈ e.1.2)
            (Classical.decPred _) edges, w e
        ≤ ∑ _p : Fin (2 ^ m), (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hwc p
      _ = (2 : ℝ) ^ m := by simp
  have hswap : ∑ p : Fin (2 ^ m),
      ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ p ∈ e.1.2)
        (Classical.decPred _) edges, w e =
      ∑ e ∈ edges, (#e.1.2 : ℝ) * w e := by
    have hL : ∀ p : Fin (2 ^ m),
        ∑ e ∈ @Finset.filter (RecoveryEdge (rmGenMatrix r m)) (fun e ↦ p ∈ e.1.2)
          (Classical.decPred _) edges, w e =
        ∑ e ∈ edges, if p ∈ e.1.2 then w e else 0 := fun p ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext e; simp [@Finset.mem_filter _ _ (Classical.decPred _)])
        fun _ _ ↦ rfl
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfilt : (Finset.univ : Finset (Fin (2 ^ m))).filter (· ∈ e.1.2) = e.1.2 := by
      ext p; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  have hEℓ_le : ∑ e ∈ Eℓ, (#e.1.2 : ℝ) * w e ≤ (2 : ℝ) ^ m := by
    have hsub : Eℓ ⊆ edges := Finset.filter_subset _ _
    have hnn : ∀ e ∈ edges, e ∉ Eℓ → 0 ≤ (#e.1.2 : ℝ) * w e := fun e _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hw0 e)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans (hswap.symm ▸ hcap_sum)
  have hsplit_cap : ∑ e ∈ Eℓ, (#e.1.2 : ℝ) * w e =
      (∑ e ∈ E_small, (#e.1.2 : ℝ) * w e) + (∑ e ∈ E_other, (#e.1.2 : ℝ) * w e) :=
    (Finset.sum_filter_add_sum_filter_not Eℓ (fun e ↦ e.1.2 = rmSmallestRecoverySet r m e.1.1)
      (fun e ↦ (#e.1.2 : ℝ) * w e)).symm
  have hsmall_cap : ∑ e ∈ E_small, (#e.1.2 : ℝ) * w e = (2 : ℝ) ^ ℓ * A := by
    have hcongr : ∑ e ∈ E_small, (#e.1.2 : ℝ) * w e = ∑ e ∈ E_small, (2 : ℝ) ^ ℓ * w e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he1 := Finset.mem_filter.mp he
      have heℓ := (Finset.mem_filter.mp he1.1).2
      rw [he1.2, card_rmSmallestRecoverySet, heℓ]
      push_cast
      rfl
    rw [hcongr, ← Finset.mul_sum]
  have hpow_sub : 2 ^ ℓ ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right (by omega) (hℓr.trans (Nat.le_succ r))
  have hother_cap : ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) * B ≤
      ∑ e ∈ E_other, (#e.1.2 : ℝ) * w e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have he1 := Finset.mem_filter.mp he
    have heℓ := (Finset.mem_filter.mp he1.1).2
    have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm e.2.sum_col_eq he1.2).2.2.1
    rw [heℓ] at hge
    have hge_real : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ ≤ (#e.1.2 : ℝ) := by
      have hnat : ((2 ^ (r + 1) - 2 ^ ℓ : ℕ) : ℝ) ≤ (#e.1.2 : ℝ) := by exact_mod_cast hge
      rwa [Nat.cast_sub hpow_sub, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hnat
    exact mul_le_mul_of_nonneg_right hge_real (hw0 e)
  have hcap_AB : (2 : ℝ) ^ ℓ * A + ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) * B ≤ (2 : ℝ) ^ m := by
    linarith [hEℓ_le, hsplit_cap, hsmall_cap, hother_cap]
  have h2ℓ : (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : ℓ + 1 ≤ r + 1)
  have hdiff_nonneg : 0 ≤ (2 : ℝ) ^ (r + 1) - 2 * (2 : ℝ) ^ ℓ := by
    rw [pow_succ'] at h2ℓ; linarith
  have hA_mul : ((2 : ℝ) ^ (r + 1) - 2 * (2 : ℝ) ^ ℓ) * A ≤
      (2 : ℝ) ^ (r + 1) - 2 * (2 : ℝ) ^ ℓ :=
    mul_le_of_le_one_right hdiff_nonneg hA_le
  have hpos_den : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ := by
    have : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ < r + 1)
    linarith
  have hcomb : (A + B - 1) * ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) ≤ (2 : ℝ) ^ m - (2 : ℝ) ^ ℓ := by
    linarith [hcap_AB, hA_mul]
  rw [hsum_d, hsplit, ← sub_le_iff_le_add', le_div_iff₀ hpos_den]
  exact hcomb

/-- Tight upper bound on the aggregate demand for all objects of the same order `ℓ ≤ r` when
`r + 1 ≤ m` (`thm:sum_bound_same_order`). -/
theorem sum_sameOrder_le_and_tight {r m : ℕ} (hrm : r + 1 ≤ m) {ℓ : ℕ} (hℓr : ℓ ≤ r) :
    (∀ d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1),
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) =
        (∑ j : Fin (rmDim r m) with rmOrderStart m ℓ ≤ j.1 ∧ j.1 < rmOrderEnd m ℓ, d j) ∧
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) ≤
        1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) ∧
    (∀ i : Fin (rmDim r m), rmObjectOrder r m i = ℓ →
      1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) =
        coordMaxDemand (rmGenMatrix r m) i) ∧
    (∃ d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1),
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) =
        1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) := by
  classical
  have hrange_eq : ∀ d : Fin (rmDim r m) → ℝ,
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) =
        (∑ j : Fin (rmDim r m) with rmOrderStart m ℓ ≤ j.1 ∧ j.1 < rmOrderEnd m ℓ, d j) := by
    intro d
    refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact rmObjectOrder_eq_iff hℓr j
  have htight : ∃ d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1),
      (∑ j : Fin (rmDim r m) with rmObjectOrder r m j = ℓ, d j) =
        1 + ((2 : ℝ) ^ m - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
    have hℓm : ℓ ≤ m := hℓr.trans (Nat.le_of_succ_le hrm)
    have hch : 0 < m.choose ℓ := Nat.choose_pos hℓm
    have hlt_dim : rmOrderStart m ℓ < rmDim r m := by
      have h1 := rmOrderEnd_eq_add_choose m ℓ
      have h2 := rmOrderEnd_le_rmDim (r := r) (m := m) hℓr
      omega
    let i₀ : Fin (rmDim r m) := ⟨rmOrderStart m ℓ, hlt_dim⟩
    have hi₀_ord : rmObjectOrder r m i₀ = ℓ := by
      rw [rmObjectOrder_eq_iff hℓr]
      refine ⟨le_rfl, ?_⟩
      dsimp [i₀]
      rw [rmOrderEnd_eq_add_choose]
      omega
    refine ⟨Pi.single i₀ (coordMaxDemand (rmGenMatrix r m) i₀),
      piSingle_coordMaxDemand_mem_serviceRateRegion (rmGenMatrix r m) i₀, ?_⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun j : Fin (rmDim r m) ↦ rmObjectOrder r m j = ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_ord⟩
    rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ Pi.single_eq_of_ne hne _)
      (fun hnot ↦ False.elim (hnot hi₀_mem)), Pi.single_eq_same,
      coordMaxDemand_rmGenMatrix_eq_two_pow hrm i₀, hi₀_ord]
  refine ⟨fun d hd ↦ ⟨hrange_eq d, sum_sameOrder_le hrm hℓr hd⟩, fun i hi ↦ ?_, htight⟩
  rw [coordMaxDemand_rmGenMatrix_eq_two_pow hrm i, hi]

/-- Upper bound on the total service rate of all data objects of order at most `ℓ ≤ r` when
`r + 1 ≤ m` (`thm:total_sum_bound`):
$\sum_{j : \mathrm{ord}(j) \le \ell} d_j \le 1 + (2^m - 1) / (2^{r + 1} - 2^\ell)$. -/
theorem sum_order_le_of_mem_serviceRateRegion {r m : ℕ} (hrm : r + 1 ≤ m) {ℓ : ℕ} (hℓr : ℓ ≤ r)
    {d : Fin (rmDim r m) → ℝ} (hd : d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1)) :
    (∑ j : Fin (rmDim r m) with rmObjectOrder r m j ≤ ℓ, d j) ≤
        1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) ∧
      (∑ j : Fin (rmDim r m) with j.1 < rmOrderEnd m ℓ, d j) ≤
        1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
  classical
  let I : Finset (Fin (rmDim r m)) :=
    Finset.univ.filter fun j : Fin (rmDim r m) ↦ rmObjectOrder r m j ≤ ℓ
  have hpow_r : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ < r + 1)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ := sub_pos.mpr hpow_r
  let y : Fin (2 ^ m) → ℝ := fun p ↦ if p = 0 then 1 else 1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)
  have hy0 : ∀ p, 0 ≤ y p := fun p ↦ by
    dsimp [y]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg zero_le_one hden_pos.le
  let H' := inducedRecoveryHypergraph (rmGenMatrix r m) I
  have hy_cover : H'.IsFracVertexCover y := by
    refine ⟨fun p _ ↦ hy0 p, fun e he ↦ ?_⟩
    have he_mem : e ∈ (inducedRecoveryHypergraph (rmGenMatrix r m) I).edges := he
    have he_I : e.1.1 ∈ I := mem_inducedRecoveryHypergraph_edges_iff.mp he_mem
    have hord : rmObjectOrder r m e.1.1 ≤ ℓ := (Finset.mem_filter.mp he_I).2
    dsimp only [H']
    rw [inducedRecoveryHypergraph_def,
      MultiHypergraph.induceEdges_inc_of_mem (by rwa [← inducedRecoveryHypergraph_def]),
      recoveryHypergraph_inc]
    let R : Finset (Fin (2 ^ m)) := e.1.2
    by_cases h0R : (0 : Fin (2 ^ m)) ∈ R
    · calc (1 : ℝ) = y 0 := by simp [y]
        _ ≤ ∑ p ∈ R, y p := Finset.single_le_sum (fun p _ ↦ hy0 p) h0R
    · have hnsub : ¬ rmSmallestRecoverySet r m e.1.1 ⊆ R := fun hsub ↦
        h0R (hsub (zero_mem_rmSmallestRecoverySet r m e.1.1))
      have hge := (card_sdiff_ge_of_isRecoverySet_not_subset hrm e.2.isRecoverySet hnsub).2
      have hpow_le : 2 ^ rmObjectOrder r m e.1.1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hord
      have hpow_le_r : 2 ^ ℓ ≤ 2 ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (hℓr.trans (Nat.le_succ r))
      have hge' : 2 ^ (r + 1) - 2 ^ ℓ ≤ #R :=
        (Nat.sub_le_sub_left hpow_le (2 ^ (r + 1))).trans hge
      have hge_real : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ ≤ (#R : ℝ) := by
        have hnat : ((2 ^ (r + 1) - 2 ^ ℓ : ℕ) : ℝ) ≤ (#R : ℝ) := by exact_mod_cast hge'
        rwa [Nat.cast_sub hpow_le_r, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hnat
      have hcongr : ∑ p ∈ R, y p = ∑ _p ∈ R, 1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp0 : p ≠ 0 := fun h ↦ h0R (h ▸ hp)
          simp [y, hp0]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      calc (1 : ℝ)
          = ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) * (1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) := by
            rw [mul_one_div, div_self hden_pos.ne']
        _ ≤ (#R : ℝ) * (1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ)) :=
            mul_le_mul_of_nonneg_right hge_real (div_nonneg zero_le_one hden_pos.le)
  have hy_sz : H'.vertexCoverSize y ≤
      1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
    have hle_univ : H'.vertexCoverSize y ≤ ∑ p : Fin (2 ^ m), y p := by
      rw [MultiHypergraph.vertexCoverSize_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        ((recoveryHypergraph (rmGenMatrix r m)).isSubhypergraph_induceEdges _).1
        fun p _ _ ↦ hy0 p
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ (0 : Fin (2 ^ m)))] at hle_univ
    have htail : ∑ p ∈ Finset.univ.erase (0 : Fin (2 ^ m)), y p =
        ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) := by
      have hcongr : ∑ p ∈ Finset.univ.erase (0 : Fin (2 ^ m)), y p =
          ∑ _p ∈ Finset.univ.erase (0 : Fin (2 ^ m)),
            1 / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) :=
        Finset.sum_congr rfl fun p hp ↦ by simp [y, (Finset.mem_erase.mp hp).1]
      have hpos_m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hpos_m]
      push_cast
      rw [mul_one_div]
    have h0 : y 0 = 1 := by simp [y]
    linarith [hle_univ, h0, htail]
  have hsum_I : ∑ j ∈ I, d j ≤ 1 + ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ ℓ) :=
    (sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion I hd).trans
      ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cover).trans hy_sz)
  have hI_eq : I = Finset.univ.filter (fun j : Fin (rmDim r m) ↦ j.1 < rmOrderEnd m ℓ) := by
    ext j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact rmObjectOrder_le_iff hℓr j
  exact ⟨hsum_I, hI_eq ▸ hsum_I⟩

end SumBounds

/-! ### 5. Enclosing simplex and factor-of-2 approximation (`corollary:enclosing_simplex`) -/

section EnclosingSimplex

/-- The enclosing simplex $\Omega := \{d \ge 0 \mid \sum_j d_j \le 1 + 2^{m - r}\}$
(`corollary:enclosing_simplex`). -/
def enclosingSimplex (r m : ℕ) : Set (Fin (rmDim r m) → ℝ) :=
  {d | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1 + (2 : ℝ) ^ (m - r)}

/-- Definitional formula for `Papers.arxiv_2501_13105.enclosingSimplex`. -/
theorem enclosingSimplex_def (r m : ℕ) :
    enclosingSimplex r m = {d | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1 + (2 : ℝ) ^ (m - r)} := (rfl)

/-- Membership characterization of `Papers.arxiv_2501_13105.enclosingSimplex`. -/
@[simp, grind =]
theorem mem_enclosingSimplex_iff {r m : ℕ} {d : Fin (rmDim r m) → ℝ} :
    d ∈ enclosingSimplex r m ↔ (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1 + (2 : ℝ) ^ (m - r) := Iff.rfl

/-- `enclosingSimplex r m` is convex over `ℝ`. -/
theorem convex_enclosingSimplex (r m : ℕ) : Convex ℝ (enclosingSimplex r m) := by
  rintro x ⟨hx0, hxs⟩ y ⟨hy0, hys⟩ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)), ?_⟩
  calc ∑ j, (a * x j + b * y j)
      = a * (∑ j, x j) + b * (∑ j, y j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * (1 + (2 : ℝ) ^ (m - r)) + b * (1 + (2 : ℝ) ^ (m - r)) :=
        add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
    _ = (a + b) * (1 + (2 : ℝ) ^ (m - r)) := by ring
    _ = 1 + (2 : ℝ) ^ (m - r) := by rw [hab, one_mul]

/-- Enclosing-simplex inclusion (`corollary:enclosing_simplex`): for `r + 1 ≤ m`, every feasible
demand vector satisfies `∑ j, d j ≤ 1 + (2 ^ m - 1) / 2 ^ r < 1 + 2 ^ (m - r)`, hence
`maximalAchievableSimplex r m ⊆ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) ⊆
enclosingSimplex r m`. -/
theorem serviceRateRegion_subset_enclosingSimplex {r m : ℕ} (hrm : r + 1 ≤ m) :
    (∀ d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1),
      ∑ j, d j ≤ 1 + ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ r ∧
        1 + ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ r < 1 + (2 : ℝ) ^ (m - r) ∧
        ∑ j, d j < 1 + (2 : ℝ) ^ (m - r)) ∧
      serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) ⊆ enclosingSimplex r m ∧
      (maximalAchievableSimplex r m ⊆ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) ∧
        serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) ⊆ enclosingSimplex r m) := by
  have hpow_r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hden_eq : (2 : ℝ) ^ (r + 1) - (2 : ℝ) ^ r = (2 : ℝ) ^ r := by rw [pow_succ']; ring
  have hlt : 1 + ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ r < 1 + (2 : ℝ) ^ (m - r) := by
    rw [add_lt_add_iff_left, div_lt_iff₀ hpow_r]
    have hmul : (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ m := by
      rw [← pow_add, show m - r + r = m by omega]
    linarith [hmul]
  have hbound : ∀ d ∈ serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1),
      ∑ j, d j ≤ 1 + ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ r := by
    intro d hd
    have hsum := (sum_order_le_of_mem_serviceRateRegion hrm (ℓ := r) le_rfl hd).1
    have hfilt : (Finset.univ.filter fun j : Fin (rmDim r m) ↦ rmObjectOrder r m j ≤ r) =
        Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ rmObjectOrder_le r m j
    rw [hfilt, hden_eq] at hsum
    exact hsum
  have hsub : serviceRateRegion (rmGenMatrix r m) (fun _ ↦ 1) ⊆ enclosingSimplex r m := by
    intro d hd
    exact ⟨fun j ↦ nonneg_of_mem_serviceRateRegion hd j,
      ((hbound d hd).trans hlt.le)⟩
  exact ⟨fun d hd ↦ ⟨hbound d hd, hlt, (hbound d hd).trans_lt hlt⟩, hsub,
    ⟨maximalAchievableSimplex_subset_serviceRateRegion r m, hsub⟩⟩

/-- Factor-of-2 simplex comparison (`corollary:enclosing_simplex`): for `r + 1 ≤ m` and every
object `j : Fin (rmDim r m)`, the ratio `(1 + 2 ^ (m - r)) / coordMaxDemand (rmGenMatrix r m) j`
is strictly less than `2`. -/
theorem enclosingSimplex_ratio_lt_two {r m : ℕ} (hrm : r + 1 ≤ m) (j : Fin (rmDim r m)) :
    (1 + (2 : ℝ) ^ (m - r)) / (2 : ℝ) ^ (m - r) ≤
        (1 + (2 : ℝ) ^ (m - r)) / coordMaxDemand (rmGenMatrix r m) j ∧
      (1 + (2 : ℝ) ^ (m - r)) / coordMaxDemand (rmGenMatrix r m) j ≤
        (1 + (2 : ℝ) ^ (m - r)) / (1 + (2 : ℝ) ^ (m - r - 1)) ∧
      (1 + (2 : ℝ) ^ (m - r)) / (1 + (2 : ℝ) ^ (m - r - 1)) < 2 := by
  have hb := coordMaxDemand_rmGenMatrix_bounds hrm j
  have hnum_nonneg : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (m - r) := by positivity
  have hlo_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (m - r - 1) := by positivity
  have hc_pos : (0 : ℝ) < coordMaxDemand (rmGenMatrix r m) j := lt_of_lt_of_le hlo_pos hb.1
  have hlt2 : (1 + (2 : ℝ) ^ (m - r)) / (1 + (2 : ℝ) ^ (m - r - 1)) < 2 := by
    rw [div_lt_iff₀ hlo_pos]
    have hexp : (2 : ℝ) ^ (m - r) = 2 * (2 : ℝ) ^ (m - r - 1) := by
      rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
    linarith [hexp]
  exact ⟨div_le_div_of_nonneg_left hnum_nonneg hc_pos hb.2,
    div_le_div_of_nonneg_left hnum_nonneg hlo_pos hb.1, hlt2⟩

end EnclosingSimplex

/-! ### 6. Non-degenerate joint intended-domain witness on `RM(2, 4)` -/

section ConcreteWitnesses

/-- Concrete non-degenerate intended-domain witness on $\mathrm{RM}(2, 4)$ ($r = 2, m = 4$):
exact maximal achievable demands at order $0$ ($22/7$), order $1$ ($10/3$), and order $2$ ($4$),
strict rate separation across orders, and an explicit strictly positive interior rate vector
`d₀ j := (1 / 12) * coordMaxDemand (rmGenMatrix 2 4) j` lying simultaneously in
`maximalAchievableSimplex 2 4`, `serviceRateRegion (rmGenMatrix 2 4) (fun _ ↦ 1)`, and
`enclosingSimplex 2 4` with strict sum `< 5`. -/
theorem rmTwoFour_serviceRate_witness :
    let j₀ : Fin (rmDim 2 4) := 0
    let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
    let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
    let d₀ : Fin (rmDim 2 4) → ℝ := fun j ↦ (1 / 12 : ℝ) * coordMaxDemand (rmGenMatrix 2 4) j
    coordMaxDemand (rmGenMatrix 2 4) j₀ = 22 / 7 ∧
      coordMaxDemand (rmGenMatrix 2 4) j₄ = 10 / 3 ∧
      coordMaxDemand (rmGenMatrix 2 4) j₁₀ = 4 ∧
      coordMaxDemand (rmGenMatrix 2 4) j₀ < coordMaxDemand (rmGenMatrix 2 4) j₄ ∧
      coordMaxDemand (rmGenMatrix 2 4) j₄ < coordMaxDemand (rmGenMatrix 2 4) j₁₀ ∧
      (∀ j, 0 < d₀ j) ∧
      d₀ ∈ maximalAchievableSimplex 2 4 ∧
      d₀ ∈ serviceRateRegion (rmGenMatrix 2 4) (fun _ ↦ 1) ∧
      d₀ ∈ enclosingSimplex 2 4 ∧
      ∑ j, d₀ j < 5 := by
  let j₀ : Fin (rmDim 2 4) := 0
  let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
  let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
  have hord0 : rmObjectOrder 2 4 j₀ = 0 := by
    rw [rmObjectOrder_def, show j₀ = ⟨0, rmDim_pos 2 4⟩ from rfl, rmRowSubset_zero]
    simp
  have hc0 : coordMaxDemand (rmGenMatrix 2 4) j₀ = 22 / 7 := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow (r := 2) (m := 4) (by omega) j₀, hord0]
    norm_num
  have hc4 : coordMaxDemand (rmGenMatrix 2 4) j₄ = 10 / 3 := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow (r := 2) (m := 4) (by omega) j₄,
      rmObjectOrder_two_four_four]
    norm_num
  have hc10 : coordMaxDemand (rmGenMatrix 2 4) j₁₀ = 4 := by
    rw [coordMaxDemand_rmGenMatrix_eq_two_pow (r := 2) (m := 4) (by omega) j₁₀,
      rmObjectOrder_two_four_ten]
    norm_num
  let d₀ : Fin (rmDim 2 4) → ℝ := fun j ↦ (1 / 12 : ℝ) * coordMaxDemand (rmGenMatrix 2 4) j
  have hc_pos : ∀ j : Fin (rmDim 2 4), 0 < coordMaxDemand (rmGenMatrix 2 4) j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_coordMaxDemand_rmGenMatrix 2 4 j)
  have hd0_pos : ∀ j : Fin (rmDim 2 4), 0 < d₀ j := fun j ↦
    mul_pos (by norm_num) (hc_pos j)
  have hd0_simplex : d₀ ∈ maximalAchievableSimplex 2 4 := by
    rw [mem_maximalAchievableSimplex_iff]
    refine ⟨fun j ↦ (hd0_pos j).le, ?_⟩
    have hcongr : ∑ j : Fin (rmDim 2 4), d₀ j / coordMaxDemand (rmGenMatrix 2 4) j =
        ∑ _j : Fin (rmDim 2 4), (1 / 12 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [d₀]
      rw [mul_div_assoc, div_self (hc_pos j).ne', mul_one]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rmDim_two_four]
    norm_num
  have hd0_reg : d₀ ∈ serviceRateRegion (rmGenMatrix 2 4) (fun _ ↦ 1) :=
    maximalAchievableSimplex_subset_serviceRateRegion 2 4 hd0_simplex
  have hsub := serviceRateRegion_subset_enclosingSimplex (r := 2) (m := 4) (by omega)
  have hd0_enc : d₀ ∈ enclosingSimplex 2 4 := hsub.2.1 hd0_reg
  have hsum_lt : ∑ j, d₀ j < 5 := by
    have hlt := (hsub.1 d₀ hd0_reg).2.2
    norm_num at hlt
    exact hlt
  refine ⟨hc0, hc4, hc10, ?_, ?_, hd0_pos, hd0_simplex, hd0_reg, hd0_enc, hsum_lt⟩
  · rw [hc0, hc4]; norm_num
  · rw [hc4, hc10]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2501_13105
