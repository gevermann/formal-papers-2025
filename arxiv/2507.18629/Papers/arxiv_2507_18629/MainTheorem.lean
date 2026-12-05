module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.AvoidingTrees
public import Papers.arxiv_2507_18629.SpreadCoreReduction

/-!
# Main Extremal Theorems for $t$-Intersecting Families of Spanning Trees

This module completes the formalization of Pitchayut Saengrungkongka, *"On $t$-intersecting
Families of Spanning Trees"* (`arXiv:2507.18629v1`, Section 1 and Section 6), under standard Lean
axioms:

1. **Unified almost-matching extremal completion** (`card_le_of_almost_matching`): combines the
   three Section 6 avoiding-tree arguments (`AvoidingTrees` Cases 1–3) with the sharp `12`-star-like
   tree count (`StarLikeTrees.card_isTree_isStarLike_twelve_explicit_le`) to close
   `#𝒜 ≤ 2^t * n^(n - t - 2)` for `2 ≤ t`, `2^19 ≤ n`, and `192 * t ≤ n`.
2. **Unconditional `t = 1` bound**:
   `card_le_two_mul_pow_add_card_sub_two_of_one_intersecting` (and its `ℕ` form
   `card_le_two_mul_pow_add_sub_two_of_one_intersecting_nat`) proves `#𝒜 ≤ 2 n^(n - 3) + n - 2`
   for every `1`-intersecting family of spanning trees on `n ≥ 2 ^ 19` vertices via
   `small_t_spread_reduction`.
3. **Main linear-regime theorem**:
   `exists_const_card_le_of_tIntersecting`, `exists_const_card_le_of_tIntersecting_nat`, and
   `exists_const_card_le_of_tIntersecting_fin` prove that there exists `c > 0` such that for all
   `2 ≤ t ≤ c * n`, every `t`-intersecting family of spanning trees on `n` vertices has size at
   most `2^t * n^(n - t - 2)`.
4. **Tightness and joint non-vacuity witnesses**: `exists_tIntersecting_card_eq_two_pow_mul_pow`,
   `exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two`,
   `exists_tight_tIntersecting_fin_of_const`, and
   `exists_tight_oneIntersecting_fin_two_pow_nineteen`.

## Main declarations

- `Papers.arxiv_2507_18629.card_le_two_mul_pow_add_card_sub_two_of_one_intersecting`,
  `Papers.arxiv_2507_18629.card_le_two_mul_pow_add_sub_two_of_one_intersecting_nat`
- `Papers.arxiv_2507_18629.exists_const_card_le_of_tIntersecting`,
  `Papers.arxiv_2507_18629.exists_const_card_le_of_tIntersecting_nat`,
  `Papers.arxiv_2507_18629.exists_const_card_le_of_tIntersecting_fin`
- `Papers.arxiv_2507_18629.exists_tIntersecting_card_eq_two_pow_mul_pow`,
  `Papers.arxiv_2507_18629.exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two`,
  `Papers.arxiv_2507_18629.exists_tight_tIntersecting_fin_of_const`,
  `Papers.arxiv_2507_18629.exists_tight_oneIntersecting_fin_two_pow_nineteen`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`):

- `\label{thm:main}` (lines 80–88) & Section 6 (`\label{sec:main_proof}`, lines 917–1031):
  `exists_const_card_le_of_tIntersecting`, `exists_const_card_le_of_tIntersecting_nat`,
  `exists_const_card_le_of_tIntersecting_fin`.
- Section 1 `thm:main` tightness example (lines 93–96):
  `exists_tIntersecting_card_eq_two_pow_mul_pow`.
- Section 1 `thm:original` tightness example (lines 102–107):
  `exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two`.
- `\label{thm:original}` (lines 110–115):
  `card_le_two_mul_pow_add_card_sub_two_of_one_intersecting`,
  `card_le_two_mul_pow_add_sub_two_of_one_intersecting_nat`.

## Formalization Notes

None (Section 6 proof adaptations are documented in `AvoidingTrees.lean`).
-/

public section

namespace Papers.arxiv_2507_18629

open Finset SimpleGraph

/-! ### 1. Unified Almost-Matching Extremal Completion (Section 6 Cases 1–3) -/

section AlmostMatching

private lemma starLike_twelve_card_le_pow_sub {n t k : ℕ} (hn : 2 ^ 19 ≤ n) (h192t : 192 * t ≤ n)
    (hk : k ≤ 40) :
    ((5 / 4 : ℝ) ^ n * (4 : ℝ) ^ ((n : ℝ) / 24)) * (n : ℝ) ^ ((n : ℝ) - (n : ℝ) / 24) ≤
      (n : ℝ) ^ (n - t - k : ℕ) := by
  let nr : ℝ := n
  have hn_pos : 0 < nr := show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (2 : ℝ) ^ (19 : ℕ) ≤ nr :=
    show (2 : ℝ) ^ (19 : ℕ) ≤ (n : ℝ) by exact_mod_cast hn
  have hn_ge1 : 1 ≤ nr := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hbase_num : ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hfac_eq :
      (5 / 4 : ℝ) ^ n * (4 : ℝ) ^ (nr / 24) = ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) ^ (nr / 24) := by
    rw [← Real.rpow_natCast (5 / 4 : ℝ) n, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (5 / 4 : ℝ) 24, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hstep1 : ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) ^ (nr / 24) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (nr / 24) :=
    Real.rpow_le_rpow (by positivity) hbase_num.le (by positivity)
  have hstep2 : ((2 : ℝ) ^ (10 : ℕ)) ^ (nr / 24) =
      ((2 : ℝ) ^ (19 : ℕ)) ^ ((10 / 19 : ℝ) * (nr / 24)) := by
    rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_natCast (2 : ℝ) 19,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hstep3 : ((2 : ℝ) ^ (19 : ℕ)) ^ ((10 / 19 : ℝ) * (nr / 24)) ≤
      nr ^ ((10 / 19 : ℝ) * (nr / 24)) :=
    Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hcomb : (5 / 4 : ℝ) ^ n * (4 : ℝ) ^ (nr / 24) ≤ nr ^ ((10 / 19 : ℝ) * (nr / 24)) :=
    hfac_eq ▸ hstep1.trans (hstep2 ▸ hstep3)
  have hexp_nat : 456 * (t + k) ≤ 9 * n := by
    have h1 : 3648 * t ≤ 19 * n := by omega
    have h2 : 3648 * k ≤ 53 * n := by
      have hn52 : 524288 ≤ n := by exact_mod_cast (by omega : 2 ^ 19 ≤ n)
      nlinarith
    omega
  have hexp_real : (10 / 19 : ℝ) * (nr / 24) + (nr - nr / 24) ≤ (n - t - k : ℕ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - t), Nat.cast_sub (by omega : t ≤ n)]
    have h456 : 456 * ((t : ℝ) + (k : ℝ)) ≤ 9 * nr := by
      change 456 * ((t : ℝ) + (k : ℝ)) ≤ 9 * (n : ℝ)
      exact_mod_cast hexp_nat
    linarith
  calc ((5 / 4 : ℝ) ^ n * (4 : ℝ) ^ (nr / 24)) * nr ^ (nr - nr / 24)
      ≤ nr ^ ((10 / 19 : ℝ) * (nr / 24)) * nr ^ (nr - nr / 24) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = nr ^ ((10 / 19 : ℝ) * (nr / 24) + (nr - nr / 24)) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ nr ^ ((n - t - k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_real
    _ = nr ^ (n - t - k : ℕ) := Real.rpow_natCast nr _

private lemma card_le_of_almost_matching {V : Type*} [Fintype V] {t : ℕ}
    {F : SimpleGraph V} {𝒜 : Finset (SimpleGraph V)}
    (hV : 2 ^ 19 ≤ Fintype.card V) (ht2 : 2 ≤ t) (h192t : 192 * t ≤ Fintype.card V)
    (hF : IsMatchingGraph t F)
    (h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard)
    (hrem : ∀ [DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T)],
      (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) ≤
        (1 / 1000 : ℝ) * (2 : ℝ) ^ t *
          (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2)) :
    (#𝒜 : ℝ) ≤
      (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let _ : DecidableEq (SimpleGraph V) := Classical.decEq _
  let _ : DecidablePred (fun T : SimpleGraph V ↦ F ≤ T) := Classical.decPred _
  let _ : DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T) := Classical.decPred _
  set 𝒜' := 𝒜.filter (fun T ↦ ¬ F ≤ T)
  have hTnF := card_spanningTrees_containing_of_isMatchingGraph hF
  have hbase := card_le_ncard_spanningTrees_sub_sdiff_add_filter_not h𝒜_tree (F := F)
  have hrem' := @hrem _
  by_cases hnot_starLike : ∃ T₀ ∈ 𝒜', ¬ IsStarLike 12 T₀
  · obtain ⟨T₀, hT₀', hT₀_not⟩ := hnot_starLike
    obtain ⟨hT₀𝒜, hT₀_notF⟩ := Finset.mem_filter.mp hT₀'
    have hV900 : 900 ≤ Fintype.card V := le_trans (by norm_num) hV
    have hdiff := card_filter_avoiding_trees_ge_of_not_isStarLike hV900 hF
      (h𝒜_tree T₀ hT₀𝒜).isAcyclic hT₀_not
    have hsdiff := card_filter_spanningTrees_sdiff_ge_of_tIntersecting hF.2.1 hT₀𝒜 hT₀_notF h𝒜_int
    have hdiff_real : (0.01 : ℝ) * ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) ≤
        ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
      have h1 : (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℝ) =
          ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
        exact_mod_cast card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T)
      have h2 : (((spanningTreeFinset V).filter (fun T ↦
          F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) ≤
          ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
        exact_mod_cast hsdiff
      linarith
    have hnn : (0 : ℝ) ≤
        (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
      positivity
    linarith
  · push Not at hnot_starLike
    by_cases hnot_star : ∃ T₀ ∈ 𝒜', ¬ T₀.IsStar
    · obtain ⟨T₀, hT₀', hT₀_not⟩ := hnot_star
      obtain ⟨hT₀𝒜, hT₀_notF⟩ := Finset.mem_filter.mp hT₀'
      have hsub_sl :
          (𝒜' : Set (SimpleGraph V)) ⊆ {T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T} :=
        fun T hT ↦ ⟨h𝒜_tree T (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).1,
          hnot_starLike T (Finset.mem_coe.mp hT)⟩
      have h𝒜'_sl : (#𝒜' : ℝ) ≤ ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hsub_sl (Set.toFinite _)
      have hV4 : 4 ≤ Fintype.card V := le_trans (by norm_num) hV
      have h𝒜'_pow : (#𝒜' : ℝ) ≤
          (Fintype.card V : ℝ) ^ (Fintype.card V - t - 40 : ℕ) :=
        h𝒜'_sl.trans ((card_isTree_isStarLike_twelve_explicit_le hV4).trans
          (starLike_twelve_card_le_pow_sub hV h192t le_rfl))
      have hdiff := card_filter_avoiding_trees_ge_of_isStarLike_not_isStar_large hV hF
        (h𝒜_tree T₀ hT₀𝒜).isAcyclic (hnot_starLike T₀ hT₀') hT₀_not
      have hsdiff : (((spanningTreeFinset V).filter (fun T ↦
          F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) ≤
          ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
        exact_mod_cast card_filter_spanningTrees_sdiff_ge_of_tIntersecting hF.2.1 hT₀𝒜 hT₀_notF
          h𝒜_int
      linarith
    · push Not at hnot_star
      have h𝒜'_le1 : 𝒜'.card ≤ 1 := by
        by_contra! hgt1
        obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp hgt1
        have hinter := h𝒜_int S₁ (Finset.mem_filter.mp hS₁).1 S₂ (Finset.mem_filter.mp hS₂).1
        have hle1 := ncard_inter_edgeSet_le_one_of_isStar (hnot_star S₁ hS₁) (hnot_star S₂ hS₂) hne
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h𝒜'_le1 with h0 | h1
      · have hzero : (#𝒜' : ℝ) = 0 := by exact_mod_cast h0
        have hsdiff_nn : (0 : ℝ) ≤
            ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by positivity
        linarith
      · obtain ⟨S, hSeq⟩ := Finset.card_eq_one.mp h1
        have hS' : S ∈ 𝒜' := by rw [hSeq]; exact Finset.mem_singleton_self S
        have hS𝒜 : S ∈ 𝒜 := (Finset.mem_filter.mp hS').1
        have hS_star : S.IsStar := hnot_star S hS'
        have htwo := two_le_card_filter_spanningTrees_containing_inter_lt_of_isStar
          ht2 (by omega : 3 ≤ Fintype.card V - t) hF hS_star
        have hsdiff : 2 ≤ (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card :=
          htwo.trans (card_filter_spanningTrees_sdiff_ge_of_inter_lt hS𝒜 h𝒜_int)
        have hsdiff_r :
            (2 : ℝ) ≤ ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
          exact_mod_cast hsdiff
        have h𝒜'_r : (#𝒜' : ℝ) = 1 := by exact_mod_cast h1
        linarith

end AlmostMatching

/-! ### 2. Unconditional `1`-Intersecting Bound -/

section OneIntersecting

private lemma pow_small_t_one_bound {m : ℕ} (hm : 19 ≤ m) :
    96 * (106 * (m + 1)) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 19 ≤ k
    · have ihk := ih hk; rw [pow_succ']; omega
    · have hk18 : k = 18 := by omega
      subst hk18; norm_num

/-- **`\label{thm:original}`** (`\cite[Thm.~1.5]{trees}`): if `2 ^ 19 ≤ Fintype.card V` and `𝒜`
is a `1`-intersecting family of spanning trees on `V`, then `#𝒜 ≤ 2 * |V| ^ (|V| - 3) + |V| - 2`. -/
theorem card_le_two_mul_pow_add_card_sub_two_of_one_intersecting {V : Type*} [Fintype V]
    {𝒜 : Finset (SimpleGraph V)} (hV : 2 ^ 19 ≤ Fintype.card V)
    (h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, 1 ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) :
    (#𝒜 : ℝ) ≤
      2 * (Fintype.card V : ℝ) ^ (Fintype.card V - 3) + ((Fintype.card V : ℝ) - 2) := by
  classical
  set n : ℕ := Fintype.card V
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm_ge : 19 ≤ Nat.log 2 n := by
    have hlog := Nat.log_mono_right (b := 2) hV
    rwa [Nat.log_pow one_lt_two] at hlog
  have hq : 96 * ((1 + 105) * (Nat.log 2 n + 1)) ≤ n :=
    (pow_small_t_one_bound hm_ge).trans (Nat.pow_log_le_self 2 (by omega))
  rcases small_t_spread_reduction hV le_rfl hq h𝒜_tree h𝒜_int with hcard | ⟨F, hF, hrem⟩
  · have hexp : ((Fintype.card V : ℤ) - ((1 : ℕ) : ℤ) - 2) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [pow_one, hexp, zpow_natCast] at hcard
    have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    linarith
  · let _ : DecidableEq (SimpleGraph V) := Classical.decEq _
    let _ : DecidablePred (fun T : SimpleGraph V ↦ F ≤ T) := Classical.decPred _
    let _ : DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T) := Classical.decPred _
    set 𝒜' := 𝒜.filter (fun T ↦ ¬ F ≤ T)
    have hTnF := card_spanningTrees_containing_of_isMatchingGraph hF
    have hexp : ((Fintype.card V : ℤ) - ((1 : ℕ) : ℤ) - 2) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [pow_one, hexp, zpow_natCast] at hTnF
    have hbase := card_le_ncard_spanningTrees_sub_sdiff_add_filter_not h𝒜_tree (F := F)
    have hrem' := @hrem _
    by_cases hnot_starLike : ∃ T₀ ∈ 𝒜', ¬ IsStarLike 12 T₀
    · obtain ⟨T₀, hT₀', hT₀_not⟩ := hnot_starLike
      obtain ⟨hT₀𝒜, hT₀_notF⟩ := Finset.mem_filter.mp hT₀'
      have hdiff := card_filter_avoiding_trees_ge_of_not_isStarLike (le_trans (by norm_num) hV)
        hF (h𝒜_tree T₀ hT₀𝒜).isAcyclic hT₀_not
      have hsdiff := card_filter_spanningTrees_sdiff_ge_of_tIntersecting hF.2.1 hT₀𝒜 hT₀_notF
        h𝒜_int
      have hdiff_real : (0.01 : ℝ) * (2 * (n : ℝ) ^ (n - 3)) ≤
          ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
        have h1 : (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℝ) =
            2 * (n : ℝ) ^ (n - 3) := by
          rw [← hTnF]
          exact_mod_cast card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T)
        have h2 : (((spanningTreeFinset V).filter (fun T ↦
            F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) ≤
            ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
          exact_mod_cast hsdiff
        linarith
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have hhalf_le : (1 / 2 : ℝ) * (n : ℝ) ^ (n - 1 - 107 : ℕ) ≤
          (0.01 : ℝ) * (2 * (n : ℝ) ^ (n - 3)) := by
        have hn_ge25 : (25 : ℝ) ≤ (n : ℝ) ^ 105 :=
          (by norm_num : (25 : ℝ) ≤ 524288 ^ 1).trans
            ((pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 105)).trans
              (pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast (by omega : 524288 ≤ n)) 105))
        have hmul : (n : ℝ) ^ (n - 1 - 107 : ℕ) * (25 : ℝ) ≤ (n : ℝ) ^ (n - 3) := by
          calc (n : ℝ) ^ (n - 1 - 107 : ℕ) * (25 : ℝ)
              ≤ (n : ℝ) ^ (n - 1 - 107 : ℕ) * (n : ℝ) ^ 105 :=
                mul_le_mul_of_nonneg_left hn_ge25 (by positivity)
            _ = (n : ℝ) ^ (n - 3) := by
                rw [← pow_add, show (n - 1 - 107) + 105 = n - 3 by omega]
        linarith
      linarith
    · push Not at hnot_starLike
      by_cases hnot_star : ∃ T₀ ∈ 𝒜', ¬ T₀.IsStar
      · obtain ⟨T₀, hT₀', hT₀_not⟩ := hnot_star
        obtain ⟨hT₀𝒜, hT₀_notF⟩ := Finset.mem_filter.mp hT₀'
        have hsub_sl :
            (𝒜' : Set (SimpleGraph V)) ⊆ {T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T} :=
          fun T hT ↦ ⟨h𝒜_tree T (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).1,
            hnot_starLike T (Finset.mem_coe.mp hT)⟩
        have h𝒜'_pow : (#𝒜' : ℝ) ≤ (n : ℝ) ^ (n - 101 : ℕ) :=
          (by rw [← Set.ncard_coe_finset]
              exact_mod_cast Set.ncard_le_ncard hsub_sl (Set.toFinite _) :
            (#𝒜' : ℝ) ≤ ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ)).trans
            (card_isTree_isStarLike_twelve_le hV)
        have hdiff := card_filter_avoiding_trees_ge_of_isStarLike_not_isStar_large hV hF
          (h𝒜_tree T₀ hT₀𝒜).isAcyclic (hnot_starLike T₀ hT₀') hT₀_not
        have hsdiff : (((spanningTreeFinset V).filter (fun T ↦
            F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) ≤
            ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by
          exact_mod_cast card_filter_spanningTrees_sdiff_ge_of_tIntersecting hF.2.1 hT₀𝒜 hT₀_notF
            h𝒜_int
        have hpow_le : (n : ℝ) ^ (n - 101 : ℕ) ≤ (n : ℝ) ^ (n - 1 - 40 : ℕ) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        linarith
      · push Not at hnot_star
        obtain ⟨e, heF⟩ := Set.ncard_pos (Set.toFinite F.edgeSet) |>.mp (by rw [hF.2.1]; omega)
        have he_diag : ¬ e.IsDiag := F.not_isDiag_of_mem_edgeSet heF
        have hF_eq : F.edgeSet = {e} := by
          refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr heF) ?_
            (Set.toFinite F.edgeSet)).symm
          rw [Set.ncard_singleton, hF.2.1]
        have h𝒜'_sub :
            (𝒜' : Set (SimpleGraph V)) ⊆ {T : SimpleGraph V | T.IsStar ∧ e ∉ T.edgeSet} := by
          intro T hT
          obtain ⟨_, hnotF⟩ := Finset.mem_filter.mp hT
          refine ⟨hnot_star T hT, fun heT ↦ hnotF ?_⟩
          intro u v huv
          have hmem : s(u, v) ∈ F.edgeSet := huv
          rw [hF_eq, Set.mem_singleton_iff] at hmem
          exact (SimpleGraph.mem_edgeSet (G := T)).mp (hmem ▸ heT)
        have h𝒜'_le : (#𝒜' : ℝ) ≤ (n : ℝ) - 2 := by
          have h1 : 𝒜'.card ≤ {T : SimpleGraph V | T.IsStar ∧ e ∉ T.edgeSet}.ncard := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard h𝒜'_sub (Set.toFinite _)
          have h2 : 𝒜'.card ≤ n - 2 := h1.trans (ncard_setOf_isStar_notMem_edgeSet_le he_diag)
          have h2' : (#𝒜' : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h2
          rwa [Nat.cast_sub (by omega : 2 ≤ n)] at h2'
        have hsdiff_nn : (0 : ℝ) ≤
            ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) := by positivity
        linarith

/-- **`\label{thm:original}` (`ℕ` form)**: for `2 ^ 19 ≤ Fintype.card V` and any
`1`-intersecting family `𝒜` of spanning trees on `V`, `#𝒜 ≤ 2 * |V| ^ (|V| - 3) + (|V| - 2)`. -/
theorem card_le_two_mul_pow_add_sub_two_of_one_intersecting_nat {V : Type*} [Fintype V]
    {𝒜 : Finset (SimpleGraph V)} (hV : 2 ^ 19 ≤ Fintype.card V)
    (h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, 1 ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) :
    #𝒜 ≤ 2 * Fintype.card V ^ (Fintype.card V - 3) + (Fintype.card V - 2) := by
  have hreal := card_le_two_mul_pow_add_card_sub_two_of_one_intersecting hV h𝒜_tree h𝒜_int
  have hcast : ((2 * Fintype.card V ^ (Fintype.card V - 3) + (Fintype.card V - 2) : ℕ) : ℝ) =
      2 * (Fintype.card V : ℝ) ^ (Fintype.card V - 3) + ((Fintype.card V : ℝ) - 2) := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ Fintype.card V)]; ring
  exact_mod_cast hreal.trans_eq hcast.symm

end OneIntersecting

/-! ### 3. Main Linear-Regime Theorem -/

section MainTheorem

/-- **`\label{thm:main}`** (polymorphic vertex type, `ℝ` bound): there exists an absolute constant
`c > 0` such that for every finite vertex type `V` and integer `t` with `2 ≤ t ≤ c * |V|`, any
`t`-intersecting family `𝒜` of spanning trees on `V` has cardinality at most
`2 ^ t * |V| ^ (|V| - t - 2)`. -/
theorem exists_const_card_le_of_tIntersecting :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] {t : ℕ} {𝒜 : Finset (SimpleGraph V)},
        2 ≤ t → (t : ℝ) ≤ c * (Fintype.card V : ℝ) →
        (∀ T ∈ 𝒜, T.IsTree) →
        (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) →
        (#𝒜 : ℝ) ≤
          (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  obtain ⟨n₀, hlrg⟩ := large_t_spread_reduction
  obtain ⟨N₀, hN₀_ge, hreg⟩ := exists_nat_log_lt_rpow_regime
  set M : ℕ := max n₀ N₀
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (hN₀_ge.trans (le_max_right n₀ N₀))
  refine ⟨1 / (max 192 M : ℝ), by positivity, fun {V} _ {t} {𝒜} ht2 htc h𝒜_tree h𝒜_int ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hc_M : (t : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
    have h1 : 1 / (max 192 M : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hM_pos) (by exact_mod_cast le_max_right 192 M)
    have h2 : (t : ℝ) ≤ (1 / (M : ℝ)) * (n : ℝ) :=
      htc.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
    rwa [one_div_mul_eq_div] at h2
  have hc_192 : (t : ℝ) ≤ (n : ℝ) / 192 := by
    have h1 : 1 / (max 192 M : ℝ) ≤ 1 / (192 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le_max_left 192 M)
    have h2 : (t : ℝ) ≤ (1 / (192 : ℝ)) * (n : ℝ) :=
      htc.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
    rwa [one_div_mul_eq_div] at h2
  have h192t : 192 * t ≤ n := by
    have h : (192 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by linarith [(le_div_iff₀ (by norm_num)).mp hc_192]
    exact_mod_cast h
  have hMt : M * t ≤ n := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h : (M : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      have := (le_div_iff₀ hM_pos_r).mp hc_M
      linarith
    exact_mod_cast h
  have hn_M : M ≤ n := (Nat.le_mul_of_pos_right M (by omega : 0 < t)).trans hMt
  have hn_n₀ : n₀ ≤ n := (le_max_left n₀ N₀).trans hn_M
  have hn_N₀ : N₀ ≤ n := (le_max_right n₀ N₀).trans hn_M
  have hn_20 : 2 ^ 20 ≤ n := hN₀_ge.trans hn_N₀
  have hn_19 : 2 ^ 19 ≤ n := (Nat.pow_le_pow_right (by norm_num) (by decide : 19 ≤ 20)).trans hn_20
  by_cases hthresh : t ≤ n / (200 * (Nat.log 2 n + 1))
  · have hq := (hreg n hn_N₀ t).1 hthresh
    rcases small_t_spread_reduction hn_19 (by omega) hq h𝒜_tree h𝒜_int with hcard | ⟨F, hF, hrem⟩
    · exact hcard
    · refine card_le_of_almost_matching hn_19 ht2 h192t hF h𝒜_tree h𝒜_int fun {_} ↦ ?_
      refine (@hrem _).trans ?_
      have hfac : (1 / 2 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ t * (n : ℝ) ^ 105 := by
        have h2t_ge : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht2
        have hn105 : (500 : ℝ) ≤ (n : ℝ) ^ 105 :=
          (by norm_num : (500 : ℝ) ≤ 524288 ^ 1).trans
            ((pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 105)).trans
              (pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast (by omega : 524288 ≤ n)) 105))
        nlinarith
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (n - t - 107 : ℕ)
          ≤ ((1 / 1000 : ℝ) * (2 : ℝ) ^ t * (n : ℝ) ^ 105) * (n : ℝ) ^ (n - t - 107 : ℕ) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ t * ((n : ℝ) ^ 105 * (n : ℝ) ^ (n - t - 107 : ℕ)) := by
            ring
        _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ t * (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by
            rw [← pow_add, show 105 + (n - t - 107) = n - t - 2 by omega,
              show (n : ℤ) - (t : ℤ) - 2 = ((n - t - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  · push Not at hthresh
    have hrpow := (hreg n hn_N₀ t).2 hthresh
    rcases hlrg hn_n₀ h192t hrpow h𝒜_tree h𝒜_int with hcard | ⟨F, hF, hrem⟩
    · exact hcard
    · exact card_le_of_almost_matching hn_19 ht2 h192t hF h𝒜_tree h𝒜_int hrem

/-- **`\label{thm:main}`** (`ℕ` cardinality form on any finite vertex type `V`). -/
theorem exists_const_card_le_of_tIntersecting_nat :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] {t : ℕ} {𝒜 : Finset (SimpleGraph V)},
        2 ≤ t → (t : ℝ) ≤ c * (Fintype.card V : ℝ) →
        (∀ T ∈ 𝒜, T.IsTree) →
        (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) →
        #𝒜 ≤ 2 ^ t * Fintype.card V ^ (Fintype.card V - t - 2) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_const_card_le_of_tIntersecting
  refine ⟨min c (1 / 4), lt_min hc_pos (by norm_num),
    fun {V} _ {t} {𝒜} ht2 htc h𝒜_tree h𝒜_int ↦ ?_⟩
  have htc_c : (t : ℝ) ≤ c * (Fintype.card V : ℝ) :=
    htc.trans (mul_le_mul_of_nonneg_right (min_le_left c (1 / 4)) (Nat.cast_nonneg _))
  have htc_4 : (t : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ) :=
    htc.trans (mul_le_mul_of_nonneg_right (min_le_right c (1 / 4)) (Nat.cast_nonneg _))
  have h4t : 4 * t ≤ Fintype.card V := by
    exact_mod_cast (by linarith : 4 * (t : ℝ) ≤ Fintype.card V)
  have hbound := hc ht2 htc_c h𝒜_tree h𝒜_int
  have hexp :
      (Fintype.card V : ℤ) - (t : ℤ) - 2 = ((Fintype.card V - t - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast] at hbound
  exact_mod_cast hbound

/-- **`\label{thm:main}`** (concrete `Fin n` vertex type form matching the TeX quantifier order). -/
theorem exists_const_card_le_of_tIntersecting_fin :
    ∃ c : ℝ, 0 < c ∧
      ∀ {t n : ℕ} {𝒜 : Finset (SimpleGraph (Fin n))},
        2 ≤ t → (t : ℝ) ≤ c * (n : ℝ) →
        (∀ T ∈ 𝒜, T.IsTree) →
        (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) →
        #𝒜 ≤ 2 ^ t * n ^ (n - t - 2) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_const_card_le_of_tIntersecting_nat
  refine ⟨c, hc_pos, fun {t} {n} {𝒜} ht2 htc h𝒜_tree h𝒜_int ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    hc (V := Fin n) ht2 (by simpa only [Fintype.card_fin] using htc) h𝒜_tree h𝒜_int

end MainTheorem

/-! ### 4. Tightness Examples and Joint Non-Vacuity Witnesses -/

section Tightness

/-- **Tightness of `\label{thm:main}`** (Section 1, lines 93–96): whenever `2 * t ≤ Fintype.card V`
and `V` is nonempty, the family of spanning trees containing a fixed `t`-matching is nonempty,
`t`-intersecting, and has cardinality `2^t * |V|^(|V| - t - 2)`. -/
theorem exists_tIntersecting_card_eq_two_pow_mul_pow {V : Type*} [Fintype V] [Nonempty V]
    {t : ℕ} (ht : 2 * t ≤ Fintype.card V) :
    ∃ 𝒜 : Finset (SimpleGraph V),
      𝒜.Nonempty ∧
      (∀ T ∈ 𝒜, T.IsTree) ∧
      (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) ∧
      (#𝒜 : ℝ) =
        (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_isMatchingGraph_card_eq (V := V) ht
  let 𝒜 : Finset (SimpleGraph V) := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  obtain ⟨T₀, hT₀_mem, hFT₀⟩ := exists_mem_spanningTreeFinset_of_isAcyclic hF.1
  have h𝒜_ne : 𝒜.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨hT₀_mem, hFT₀⟩⟩
  have h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree := fun T hT ↦
    mem_spanningTreeFinset.mp (Finset.mem_filter.mp hT).1
  have h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard := fun T₁ hT₁ T₂ hT₂ ↦ by
    have hsub : F.edgeSet ⊆ T₁.edgeSet ∩ T₂.edgeSet :=
      Set.subset_inter (edgeSet_mono (Finset.mem_filter.mp hT₁).2)
        (edgeSet_mono (Finset.mem_filter.mp hT₂).2)
    simpa only [hF.2.1] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have h𝒜_card : (#𝒜 : ℝ) =
      (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
    rw [← hcard]
    exact_mod_cast card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T)
  exact ⟨𝒜, h𝒜_ne, h𝒜_tree, h𝒜_int, h𝒜_card⟩

/-- **Tightness of `\label{thm:original}`** (Section 1, lines 102–107): whenever
`3 ≤ Fintype.card V`, the union of all stars and all spanning trees containing a fixed edge `e`
is nonempty, `1`-intersecting, and has cardinality `2 * |V|^(|V| - 3) + (|V| - 2)`. -/
theorem exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    ∃ 𝒜 : Finset (SimpleGraph V),
      𝒜.Nonempty ∧
      (∀ T ∈ 𝒜, T.IsTree) ∧
      (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, 1 ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) ∧
      #𝒜 = 2 * Fintype.card V ^ (Fintype.card V - 3) + (Fintype.card V - 2) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨F, hF⟩ := exists_isMatchingGraph_of_two_mul_le (V := V) (t := 1) (by omega)
  obtain ⟨e, heF⟩ := Set.ncard_pos (Set.toFinite F.edgeSet) |>.mp (by rw [hF.2.1]; omega)
  have hF_eq : F.edgeSet = {e} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr heF) ?_
      (Set.toFinite F.edgeSet)).symm
    rw [Set.ncard_singleton, hF.2.1]
  have hF_le_iff : ∀ T : SimpleGraph V, F ≤ T ↔ e ∈ T.edgeSet := fun T ↦ by
    refine ⟨fun h ↦ edgeSet_mono h heF, fun heT u v huv ↦ ?_⟩
    have hmem : s(u, v) ∈ F.edgeSet := huv
    rw [hF_eq, Set.mem_singleton_iff] at hmem
    exact (SimpleGraph.mem_edgeSet (G := T)).mp (hmem ▸ heT)
  rcases e with ⟨u, v⟩
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using F.not_isDiag_of_mem_edgeSet heF
  let 𝒜₁ : Finset (SimpleGraph V) := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  let 𝒜₂ : Finset (SimpleGraph V) :=
    (spanningTreeFinset V).filter (fun T ↦ T.IsStar ∧ ¬ F ≤ T)
  let 𝒜 : Finset (SimpleGraph V) := 𝒜₁ ∪ 𝒜₂
  have hstar_inter : ∀ {r : V} {T : SimpleGraph V}, T.IsTree →
      1 ≤ ((starGraph r).edgeSet ∩ T.edgeSet).ncard := fun {r} {T} hT ↦ by
    obtain ⟨w, hw⟩ := Set.ncard_pos (Set.toFinite (T.neighborSet r)) |>.mp
      (hT.pos_ncard_neighborSet r)
    have hmem : s(r, w) ∈ (starGraph r).edgeSet ∩ T.edgeSet :=
      ⟨starGraph_center_adj hw.ne, hw⟩
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(r, w), hmem⟩
  have h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree := fun T hT ↦ by
    rcases Finset.mem_union.mp hT with h1 | h2
    · exact mem_spanningTreeFinset.mp (Finset.mem_filter.mp h1).1
    · exact mem_spanningTreeFinset.mp (Finset.mem_filter.mp h2).1
  have h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, 1 ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard := fun T₁ hT₁ T₂ hT₂ ↦ by
    rcases Finset.mem_union.mp hT₁ with h1a | h1b <;> rcases Finset.mem_union.mp hT₂ with h2a | h2b
    · have hsub : F.edgeSet ⊆ T₁.edgeSet ∩ T₂.edgeSet :=
        Set.subset_inter (edgeSet_mono (Finset.mem_filter.mp h1a).2)
          (edgeSet_mono (Finset.mem_filter.mp h2a).2)
      simpa only [hF.2.1] using Set.ncard_le_ncard hsub (Set.toFinite _)
    · obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp (Finset.mem_filter.mp h2b).2.1
      rw [Set.inter_comm]
      exact hstar_inter (h𝒜_tree T₁ hT₁)
    · obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp (Finset.mem_filter.mp h1b).2.1
      exact hstar_inter (h𝒜_tree T₂ hT₂)
    · obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp (Finset.mem_filter.mp h1b).2.1
      exact hstar_inter (h𝒜_tree T₂ hT₂)
  have hdisj : Disjoint 𝒜₁ 𝒜₂ := Finset.disjoint_left.mpr fun T h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hcard₁ : 𝒜₁.card = 2 * Fintype.card V ^ (Fintype.card V - 3) := by
    rw [show 𝒜₁.card = {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard from
        card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T),
      card_spanningTrees_containing_nat_of_isMatchingGraph (by omega) hF, pow_one,
      show Fintype.card V - 1 - 2 = Fintype.card V - 3 by omega]
  let R : Finset V := Finset.univ.filter (fun r ↦ r ≠ u ∧ r ≠ v)
  have h𝒜₂_eq : 𝒜₂ = R.image SimpleGraph.starGraph := by
    ext T
    simp only [𝒜₂, R, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_spanningTreeFinset, hF_le_iff]
    constructor
    · rintro ⟨_, hstar, hnot⟩
      obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp hstar
      refine ⟨r, ⟨?_, ?_⟩, rfl⟩
      · rintro rfl; exact hnot (starGraph_center_adj huv)
      · rintro rfl; exact hnot (starGraph_center_adj' huv.symm)
    · rintro ⟨r, ⟨hru, hrv⟩, rfl⟩
      refine ⟨isTree_starGraph r, SimpleGraph.isStar_starGraph r, fun hmem ↦ ?_⟩
      rw [SimpleGraph.mem_edgeSet, starGraph_adj] at hmem
      rcases hmem.2 with rfl | rfl <;> [exact hru rfl; exact hrv rfl]
  have hstar_inj : Function.Injective (SimpleGraph.starGraph : V → SimpleGraph V) := by
    intro r₁ r₂ hEq
    by_contra hne
    obtain ⟨w, _, hw⟩ := Finset.not_subset.mp fun
        (hsub : Finset.univ ⊆ ({r₁, r₂} : Finset V)) ↦ by
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at hle; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hadj : (starGraph r₁).Adj r₁ w := starGraph_center_adj (Ne.symm hw.1)
    rw [hEq, starGraph_adj] at hadj
    rcases hadj.2 with h1 | h2
    · exact hne h1
    · exact hw.2 h2
  have hcard₂ : 𝒜₂.card = Fintype.card V - 2 := by
    rw [h𝒜₂_eq, Finset.card_image_of_injective _ hstar_inj]
    have hR_eq : R = Finset.univ \ ({u, v} : Finset V) := by
      ext r; simp [R, not_or]
    rw [hR_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair huv]
  have h𝒜_card : #𝒜 = 2 * Fintype.card V ^ (Fintype.card V - 3) + (Fintype.card V - 2) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]
  have h𝒜_ne : 𝒜.Nonempty := Finset.card_pos.mp (by rw [h𝒜_card]; omega)
  exact ⟨𝒜, h𝒜_ne, h𝒜_tree, h𝒜_int, h𝒜_card⟩

/-- **Joint non-vacuity and tightness check for `\label{thm:main}`**: for every `c > 0`, there
exist `n`, `t`, and a nonempty `t`-intersecting spanning-tree family on `Fin n` satisfying all
hypotheses of `exists_const_card_le_of_tIntersecting_fin` and achieving exact equality
`#𝒜 = 2 ^ t * n ^ (n - t - 2)`. -/
theorem exists_tight_tIntersecting_fin_of_const {c : ℝ} (hc : 0 < c) :
    ∃ (n t : ℕ) (𝒜 : Finset (SimpleGraph (Fin n))),
      𝒜.Nonempty ∧ 2 ≤ t ∧ (t : ℝ) ≤ c * (n : ℝ) ∧
      (∀ T ∈ 𝒜, T.IsTree) ∧
      (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) ∧
      (#𝒜 : ℝ) = (2 : ℝ) ^ t * (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by
  let n : ℕ := max 4 ⌈2 / c⌉₊
  have _ : Nonempty (Fin n) := ⟨⟨0, by dsimp only [n]; omega⟩⟩
  have hn_ceil : (2 / c : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈2 / c⌉₊)
  have htc : (2 : ℝ) ≤ c * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_ceil hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  obtain ⟨𝒜, hne, htree, hint, hcard⟩ := exists_tIntersecting_card_eq_two_pow_mul_pow
    (V := Fin n) (t := 2) (by simp only [Fintype.card_fin, n]; omega)
  exact ⟨n, 2, 𝒜, hne, le_rfl, by simpa using htc, htree, hint,
    by simpa only [Fintype.card_fin] using hcard⟩

/-- **Joint non-vacuity and tightness check for `\label{thm:original}`**: on `Fin (2 ^ 19)`, there
exists a nonempty `1`-intersecting spanning-tree family satisfying `2 ^ 19 ≤ Fintype.card` and
achieving `#𝒜 = 2 * (2 ^ 19) ^ (2 ^ 19 - 3) + (2 ^ 19 - 2)`. -/
theorem exists_tight_oneIntersecting_fin_two_pow_nineteen :
    ∃ 𝒜 : Finset (SimpleGraph (Fin (2 ^ 19))),
      𝒜.Nonempty ∧
      2 ^ 19 ≤ Fintype.card (Fin (2 ^ 19)) ∧
      (∀ T ∈ 𝒜, T.IsTree) ∧
      (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, 1 ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) ∧
      #𝒜 =
        2 * Fintype.card (Fin (2 ^ 19)) ^ (Fintype.card (Fin (2 ^ 19)) - 3) +
          (Fintype.card (Fin (2 ^ 19)) - 2) := by
  have hV : 3 ≤ Fintype.card (Fin (2 ^ 19)) := by rw [Fintype.card_fin]; norm_num
  obtain ⟨𝒜, hne, htree, hint, hcard⟩ :=
    exists_oneIntersecting_card_eq_two_mul_pow_add_sub_two (V := Fin (2 ^ 19)) hV
  exact ⟨𝒜, hne, by rw [Fintype.card_fin], htree, hint, hcard⟩

end Tightness

end Papers.arxiv_2507_18629
