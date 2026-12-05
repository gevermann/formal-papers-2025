module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.DownStepDistance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ollivier–Ricci Curvature Lower Bounds for Basis Exchange Walks

This module formalizes Section 3.2 (Corollary 3.2 and Theorem 3.1) of Isabel Detherage,
*"Curvature of basis exchange walks"* (`arXiv:2509.18510`), together with the general disproof of
the minimum phrasing in Definition 2.6, under standard Lean axioms:
1. Corollary 3.2 (`J`-sum lower bounds): `le_pairOllivierRicci_of_jsum`,
   `coe_le_ollivierRicci_of_forall_adj_jsum`, and `ollivierRicci_ge_jsum`.
2. Theorem 3.1: `ollivierRicci_ge_of_gt_rank_add_one`
   (`M.rank + 1 < M.E.ncard`), `ollivierRicci_ge_of_eq_rank_add_one` (`M.E.ncard = M.rank + 1`),
   and `ollivierRicci_eq_top_of_eq_rank` (`M.E.ncard = M.rank`).
3. Definition 2.6 erratum disproof: `exists_kappa_isGreatest_wasserstein_contraction_of_adj`,
   `not_exists_isLeast_wasserstein_contraction_of_adj`, and
   `not_exists_isLeast_wasserstein_contraction`.

## Source correspondence

In `arXiv:2509.18510`:
- Section 3.2, Theorem 3.1: `ollivierRicci_ge_of_gt_rank_add_one`,
  `ollivierRicci_ge_of_eq_rank_add_one`, `ollivierRicci_eq_top_of_eq_rank`.
- Section 3.2, Corollary 3.2: `le_pairOllivierRicci_of_jsum`,
  `coe_le_ollivierRicci_of_forall_adj_jsum`, `ollivierRicci_ge_jsum`.
- Section 2.2, Definition 2.6: `exists_kappa_isGreatest_wasserstein_contraction_of_adj`,
  `not_exists_isLeast_wasserstein_contraction_of_adj`,
  `not_exists_isLeast_wasserstein_contraction`.

## Formalization Notes

In `arXiv:2509.18510`, Section 2.2, Definition 2.6 defines Ollivier–Ricci curvature as the
*minimum* `κ` such that `W₁(P(S, ·), P(T, ·)) ≤ (1 - κ) · d(S, T)` for all states `S, T`.
Because decreasing `κ` increases `1 - κ`, the set of valid contraction constants is downward-closed
and unbounded below, so it admits no least element (`not_exists_isLeast_wasserstein_contraction`
and `not_exists_isLeast_wasserstein_contraction_of_adj`) and instead attains a greatest element
whenever an edge exists (`exists_kappa_isGreatest_wasserstein_contraction_of_adj`).
-/

public section

namespace Papers.arxiv_2509_18510

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section CurvatureLowerBounds

variable {α : Type*}

/-- **Corollary 3.2 (Pairwise `J`-sum lower bound)**: for adjacent bases `S ~ T` in a finite
positive-rank matroid `M`, `pairOllivierRicci` is at least the `J`-sum formula. -/
theorem le_pairOllivierRicci_of_jsum (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
      (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) ≤
      ProbabilityTheory.Kernel.pairOllivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T := by
  obtain ⟨s, t, _, _, _, _, _, hs, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hW := isDiscreteCoupling_downStepWeight hrk hadj
  have hle := ProbabilityTheory.Kernel.le_pairOllivierRicci_of_adj_of_weight
    (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) hadj hW
    (fun u v _ ↦ Matroid.BasisSet.basisExchangeGraph_reachable M u v)
  have hsum := sum_downStepWeight_mul_dist_le hrk hs ht
  have hsub := sub_le_sub_left hsum 1
  have halg : -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
      (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) =
      1 - (1 - 1 / (M.rank : ℝ) + ((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) -
        (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
          (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
            max ((M.upNeighbors S.val u).ncard : ℝ)
              ((M.upNeighbors T.val u).ncard : ℝ)) := by
    ring
  exact halg ▸ hsub.trans hle

/-- **Corollary 3.2 (Universal `J`-sum lower bound)**: any real `c` bounded above by the `J`-sum
expression on all adjacent bases `S ~ T` is a lower bound on global Ollivier–Ricci curvature. -/
theorem coe_le_ollivierRicci_of_forall_adj_jsum (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (c : ℝ)
    (hc : ∀ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T →
      c ≤ -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
        (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
          (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
            max ((M.upNeighbors S.val u).ncard : ℝ)
              ((M.upNeighbors T.val u).ncard : ℝ)) :
    (c : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  rw [coe_le_ollivierRicci_basisExchangeWalk_iff_forall_adj]
  exact fun S T hadj ↦ (hc S T hadj).trans (le_pairOllivierRicci_of_jsum M hrk hadj)

/-- **Corollary 3.2 (Global `sInf` form)**: the global Ollivier–Ricci curvature of the basis
exchange walk is bounded below by the infimum of the `J`-sum expression over adjacent bases. -/
theorem ollivierRicci_ge_jsum (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    sInf { r : WithTop ℝ | ∃ S T : M.BasisSet,
      (Matroid.BasisSet.basisExchangeGraph M).Adj S T ∧
        r = ((-((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
          (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
            (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
              max ((M.upNeighbors S.val u).ncard : ℝ)
                ((M.upNeighbors T.val u).ncard : ℝ) : ℝ) :
            WithTop ℝ) } ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  rw [ollivierRicci_basisExchangeWalk_eq_sInf_adj]
  by_cases hadj : ∃ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T
  · obtain ⟨S₀, T₀, hadj₀⟩ := hadj
    refine le_csInf ⟨_, S₀, T₀, hadj₀, rfl⟩ ?_
    rintro r ⟨S, T, hST, rfl⟩
    refine le_trans (csInf_le ?_ ?_)
      (WithTop.coe_le_coe.mpr (le_pairOllivierRicci_of_jsum M hrk hST))
    · refine (Set.finite_range (fun p : M.BasisSet × M.BasisSet ↦
        ((-((exchangeJ M p.1 p.2).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
          (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M p.1 p.2,
            (2 + ((M.upNeighbors p.1.val u ∩ M.upNeighbors p.2.val u).ncard : ℝ)) /
              max ((M.upNeighbors p.1.val u).ncard : ℝ)
                ((M.upNeighbors p.2.val u).ncard : ℝ) : ℝ) :
            WithTop ℝ))).subset ?_ |>.bddBelow
      rintro _ ⟨A, B, _, rfl⟩; exact ⟨(A, B), rfl⟩
    · exact ⟨S, T, hST, rfl⟩
  · have hempty : { r : WithTop ℝ | ∃ S T : M.BasisSet,
        (Matroid.BasisSet.basisExchangeGraph M).Adj S T ∧
          r = (ProbabilityTheory.Kernel.pairOllivierRicci
            (Matroid.BasisSet.basisExchangeGraph M)
            (M.basisExchangeWalk hrk) S T : WithTop ℝ) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, T, hST, _⟩; exact hadj ⟨S, T, hST⟩
    rw [hempty]; simp

private lemma three_le_two_add_ncard_inter {M : Matroid α} [M.Finite] {S T : M.BasisSet}
    {u : α} (hu : u ∈ S.val ∩ T.val) :
    (3 : ℝ) ≤ 2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ) := by
  have hpos : 0 < (M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard :=
    (Set.ncard_pos ((M.finite_upNeighbors S.val u).inter_of_left _)).mpr
      ⟨u, Matroid.mem_upNeighbors_self S.isBase hu.1, Matroid.mem_upNeighbors_self T.isBase hu.2⟩
  have : (1 : ℝ) ≤ (M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard := by exact_mod_cast hpos
  linarith

/-- **Theorem 3.1 (`|E(M)| > M.rank + 1`)**: for any finite matroid `M` of positive rank `k > 0`
over a ground set of size `n > k + 1`, the Ollivier–Ricci curvature of the basis exchange walk
satisfies `κ ≥ -1 + 2 / k + 3 * (k - 1) / (k * (n - k + 1))`. -/
theorem ollivierRicci_ge_of_gt_rank_add_one (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (hn : M.rank + 1 < M.E.ncard) :
    ((-1 + 2 / (M.rank : ℝ) +
      3 * ((M.rank : ℝ) - 1) / ((M.rank : ℝ) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1)) : ℝ) :
      WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  classical
  refine coe_le_ollivierRicci_of_forall_adj_jsum M hrk _ fun S T hadj ↦ ?_
  obtain ⟨s, _, hsS, hsT, _, _, _, _, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
  have hn_pos : (0 : ℝ) < (M.E.ncard : ℝ) - (M.rank : ℝ) + 1 := by
    have : (M.rank : ℝ) + 1 < M.E.ncard := by exact_mod_cast hn
    linarith
  have hterm : ∀ u ∈ exchangeJFinset M S T,
      3 / ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1) ≤
        (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
    intro u hu
    obtain ⟨hu_inter, _⟩ := (mem_exchangeJ_of_sdiff ht).mp (mem_exchangeJFinset.mp hu)
    have hmax_pos : (0 : ℝ) < max ((M.upNeighbors S.val u).ncard : ℝ)
        ((M.upNeighbors T.val u).ncard : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos S.isBase hu_inter.1))
        (le_max_left _ _)
    have hle : ∀ B : M.BasisSet, u ∈ B.val →
        ((M.upNeighbors B.val u).ncard : ℝ) ≤ (M.E.ncard : ℝ) - (M.rank : ℝ) + 1 :=
      fun B huB ↦ by
        have hrkE : M.rank ≤ M.E.ncard := by omega
        have h1 : ((M.upNeighbors B.val u).ncard : ℝ) ≤ ((M.E.ncard - M.rank + 1 : ℕ) : ℝ) := by
          exact_mod_cast Matroid.ncard_upNeighbors_le B.isBase huB
        rwa [Nat.cast_add, Nat.cast_sub hrkE, Nat.cast_one] at h1
    exact div_le_div₀ (by positivity) (three_le_two_add_ncard_inter hu_inter) hmax_pos
      (max_le (hle S hu_inter.1) (hle T hu_inter.2))
  have hsum_le : ((exchangeJ M S T).ncard : ℝ) * (3 / ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1)) ≤
      ∑ u ∈ exchangeJFinset M S T,
        (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
    rw [← card_exchangeJFinset, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  have hJ_le : ((exchangeJ M S T).ncard : ℝ) ≤ (M.rank : ℝ) - 1 := by
    have hsub : exchangeJFinset M S T ⊆ S.toFinset.erase s := fun u hu ↦ by
      have hu_inter := ((mem_exchangeJ_of_sdiff ht).mp (mem_exchangeJFinset.mp hu)).1
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hsT (by subst h; exact hu_inter.2), S.mem_toFinset.mpr hu_inter.1⟩
    have hnat : (exchangeJ M S T).ncard ≤ M.rank - 1 := by
      have := Finset.card_le_card hsub
      rwa [card_exchangeJFinset, Finset.card_erase_of_mem (S.mem_toFinset.mpr hsS),
        S.card_toFinset] at this
    have : ((exchangeJ M S T).ncard : ℝ) ≤ ((M.rank - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hrk, Nat.cast_one] at this
  have hfactor_nonpos : 3 / ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1) - 1 ≤ 0 := by
    have : (M.rank : ℝ) + 2 ≤ M.E.ncard := by exact_mod_cast hn
    rw [sub_nonpos, div_le_one hn_pos]; linarith
  have hmul1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hJ_le hfactor_nonpos)
    (show (0 : ℝ) ≤ 1 / (M.rank : ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (M.rank : ℝ) by positivity)
  have hdiv : -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) =
      -(1 / (M.rank : ℝ)) * (exchangeJ M S T).ncard := by ring
  have halg : -1 + 2 / (M.rank : ℝ) +
      3 * ((M.rank : ℝ) - 1) / ((M.rank : ℝ) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1)) =
      1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) *
        (((M.rank : ℝ) - 1) * (3 / ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1) - 1)) := by
    field_simp; ring
  rw [hdiv]; linarith

/-- **Theorem 3.1 (`|E(M)| = M.rank + 1`)**: when `M.E.ncard = M.rank + 1` and `0 < M.rank`,
the global Ollivier–Ricci curvature of the basis exchange walk satisfies `κ ≥ 1 / M.rank`. -/
theorem ollivierRicci_ge_of_eq_rank_add_one (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (hn : M.E.ncard = M.rank + 1) :
    ((1 / (M.rank : ℝ) : ℝ) : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  refine coe_le_ollivierRicci_of_forall_adj_jsum M hrk _ fun S T hadj ↦ ?_
  obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
  have hterm : ∀ u ∈ exchangeJFinset M S T,
      (1 : ℝ) ≤ (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
        max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
    intro u hu
    obtain ⟨hu_inter, _⟩ := (mem_exchangeJ_of_sdiff ht).mp (mem_exchangeJFinset.mp hu)
    have hnum := three_le_two_add_ncard_inter hu_inter
    have hmax_pos : (0 : ℝ) < max ((M.upNeighbors S.val u).ncard : ℝ)
        ((M.upNeighbors T.val u).ncard : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos S.isBase hu_inter.1))
        (le_max_left _ _)
    have hmax_le : max ((M.upNeighbors S.val u).ncard : ℝ)
        ((M.upNeighbors T.val u).ncard : ℝ) ≤ 2 := max_le
      (by exact_mod_cast (by have := Matroid.ncard_upNeighbors_le S.isBase hu_inter.1; omega :
        (M.upNeighbors S.val u).ncard ≤ 2))
      (by exact_mod_cast (by have := Matroid.ncard_upNeighbors_le T.isBase hu_inter.2; omega :
        (M.upNeighbors T.val u).ncard ≤ 2))
    rw [le_div_iff₀ hmax_pos]; linarith
  have hsum_ge : ((exchangeJ M S T).ncard : ℝ) ≤
      ∑ u ∈ exchangeJFinset M S T,
        (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
    have h1 := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, card_exchangeJFinset] at h1
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / (M.rank : ℝ) by positivity)
  have hdiv : -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) =
      -(1 / (M.rank : ℝ)) * (exchangeJ M S T).ncard := by ring
  rw [hdiv]; linarith

/-- **Theorem 3.1 (`|E(M)| = M.rank`)**: when `M.E.ncard = M.rank` and `0 < M.rank`, every base
equals `M.E`, so `M.BasisSet` is a `Subsingleton` and `ollivierRicci = ⊤`. -/
theorem ollivierRicci_eq_top_of_eq_rank (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (hn : M.E.ncard = M.rank) :
    ProbabilityTheory.Kernel.ollivierRicci
      (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) = ⊤ := by
  have hsub : Subsingleton M.BasisSet := ⟨fun S T ↦ Matroid.BasisSet.ext ?_⟩
  · exact ProbabilityTheory.Kernel.ollivierRicci_eq_top_of_subsingleton
      (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk)
  · have hS : S.val = M.E := Set.eq_of_subset_of_ncard_le S.subset_ground
      (by rw [S.ncard_eq_rank, hn]) M.ground_finite
    have hT : T.val = M.E := Set.eq_of_subset_of_ncard_le T.subset_ground
      (by rw [T.ncard_eq_rank, hn]) M.ground_finite
    exact hS.trans hT.symm

end CurvatureLowerBounds

section Definition26Erratum

variable {α : Type*}

/-- **Definition 2.6 sharp statement (greatest element)**: whenever `M` is a finite positive-rank
matroid admitting at least one adjacent pair of bases, `ollivierRicci` equals a finite real `κ₀`
that is the *greatest* (`IsGreatest`) Wasserstein contraction constant `c` and admits *no* least
element (`¬ ∃ κ_min, IsLeast ... κ_min`). -/
theorem exists_kappa_isGreatest_wasserstein_contraction_of_adj (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank)
    (hadj : ∃ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    ∃ κ₀ : ℝ,
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) = (κ₀ : WithTop ℝ) ∧
      IsGreatest { c : ℝ | ∀ S T : M.BasisSet,
        (Matroid.BasisSet.basisExchangeGraph M).Reachable S T →
          (ProbabilityTheory.Kernel.wassersteinGraphEDist
            (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
            (1 - c) * ((Matroid.BasisSet.basisExchangeGraph M).dist S T : ℝ) } κ₀ ∧
      ¬ ∃ κ_min : ℝ, IsLeast { c : ℝ | ∀ S T : M.BasisSet,
        (Matroid.BasisSet.basisExchangeGraph M).Reachable S T →
          (ProbabilityTheory.Kernel.wassersteinGraphEDist
            (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
            (1 - c) * ((Matroid.BasisSet.basisExchangeGraph M).dist S T : ℝ) } κ_min := by
  obtain ⟨κ₀, hκ₀, hgreatest, hnotbdd⟩ :=
    ProbabilityTheory.Kernel.isGreatest_setOf_forall_wasserstein_of_adj
      (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk)
      (fun u v _ ↦ Matroid.BasisSet.basisExchangeGraph_reachable M u v) hadj
  exact ⟨κ₀, hκ₀, hgreatest, fun ⟨κ_min, hleast⟩ ↦ hnotbdd ⟨κ_min, hleast.2⟩⟩

/-- **Definition 2.6 erratum disproof (adjacent-pairs formulation)**: for any finite positive-rank
matroid `M` with at least one adjacent pair of bases, there is no least `κ_min : ℝ` satisfying the
adjacent-edge Wasserstein contraction inequality of Definition 2.6. -/
theorem not_exists_isLeast_wasserstein_contraction_of_adj (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank)
    (hadj : ∃ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    ¬ ∃ κ_min : ℝ, IsLeast { c : ℝ | ∀ S T : M.BasisSet,
      (Matroid.BasisSet.basisExchangeGraph M).Adj S T →
        (ProbabilityTheory.Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
          (1 - c) * 1 } κ_min := by
  obtain ⟨_, _, _, hnot⟩ := exists_kappa_isGreatest_wasserstein_contraction_of_adj M hrk hadj
  have hiff : ∀ c : ℝ,
      (∀ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T →
        (ProbabilityTheory.Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
          (1 - c) * 1) ↔
      (∀ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Reachable S T →
        (ProbabilityTheory.Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
          (1 - c) * ((Matroid.BasisSet.basisExchangeGraph M).dist S T : ℝ)) := fun c ↦ by
    simp only [mul_one]
    rw [← ProbabilityTheory.Kernel.coe_le_ollivierRicci_iff_forall_wasserstein,
      coe_le_ollivierRicci_basisExchangeWalk_iff_forall_adj]
    refine forall₃_congr fun S T hST ↦ ?_
    rw [pairOllivierRicci_basisExchangeWalk_of_adj M hrk hST]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact fun ⟨κ_min, hleast⟩ ↦
    hnot ⟨κ_min, (hiff κ_min).mp hleast.1, fun c hc ↦ hleast.2 ((hiff c).mpr hc)⟩

/-- **Definition 2.6 erratum disproof (unconditional all-pairs formulation)**: for every finite
positive-rank matroid `M` (with or without edges), the set of global Wasserstein contraction
constants `c : ℝ` satisfying `W₁(P(S, ·), P(T, ·)) ≤ (1 - c) · d(S, T)` for all reachable `S, T`
has no least element. -/
theorem not_exists_isLeast_wasserstein_contraction (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) :
    ¬ ∃ κ_min : ℝ, IsLeast { c : ℝ | ∀ S T : M.BasisSet,
      (Matroid.BasisSet.basisExchangeGraph M).Reachable S T →
        (ProbabilityTheory.Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) S T).toReal ≤
          (1 - c) * ((Matroid.BasisSet.basisExchangeGraph M).dist S T : ℝ) } κ_min := by
  by_cases hadj : ∃ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T
  · obtain ⟨_, _, _, hnot⟩ := exists_kappa_isGreatest_wasserstein_contraction_of_adj M hrk hadj
    exact hnot
  · rintro ⟨κ_min, hleast⟩
    have hST : ∀ S T : M.BasisSet,
        (Matroid.BasisSet.basisExchangeGraph M).Reachable S T → S = T := by
      intro S T ⟨w⟩
      cases w with
      | nil => rfl
      | @cons _ U _ hadjSU _ => exact (hadj ⟨S, U, hadjSU⟩).elim
    have hle : κ_min ≤ κ_min - 1 :=
      hleast.2 (show _ from fun S T hreach ↦ by rw [hST S T hreach]; simp)
    linarith

end Definition26Erratum

end Papers.arxiv_2509_18510
