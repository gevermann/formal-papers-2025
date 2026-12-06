module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.UnrootedDefs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Papers.arxiv_2508_21749.Bounds
import Papers.arxiv_2508_21749.UnrootedTreeEquiv
import Papers.arxiv_2508_21749.UnrootedReduction
import Papers.arxiv_2508_21749.UnrootedNetworks
import Papers.arxiv_2508_21749.UnrootedSpanningTrees
import Papers.arxiv_2508_21749.RootedLowerBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Unrooted Network Reticulation Lower Bound and Corollaries

Formalizes the sharp repair of Observation 13 (`obs:u-num-trees`, `obs_u_num_trees`),
pair-counting Corollary 16 (`cor:u-num-net-tree-pairs`, `cor_u_num_net_tree_pairs`,
`cor_u_num_net_tree_pairs_one`), Theorem 17 (`thm:u-r-bound`, `minUnrootedRetic`,
`minUnrootedRetic_isLeast`, `thm_u_r_bound`, `thm_u_r_bound_exists`, `thm_u_r_bound_isBigO`,
`thm_u_r_bound_lower_isBigO`), and Corollaries 18–20 (`cor:sub-root-log-trees-unrooted` /
`cor_sub_root_log_trees_unrooted`, `cor:sublog-trees-unrooted` / `cor_sublog_trees_unrooted`,
`cor:log-trees-unrooted` / `cor_log_trees_unrooted`) from Section 4
(`main.tex:984-996, 1161-1253`, `arXiv:2508.21749v3`).
-/

public section

open Finset Function Filter
open scoped Nat Asymptotics Topology

namespace Papers.arxiv_2508_21749

/-! ### 1. Counting Sets of `t` Unrooted Trees and Displaying Pairs -/

section UnrootedPairsAndSets

/-- Sharp repair of Observation 13 (`obs:u-num-trees`, `main.tex:984-996`): for `n ≥ 6` and
`1 ≤ t ≤ (2 * n - 5)‼`, the number of `t`-element sets of unrooted trees on `n` leaves is
`((2n - 5)‼).choose t ≥ ((2n - 5)‼ / t)^t > ((n - 1) / 2)^(t * (n - 1)) / t^t`. -/
theorem obs_u_num_trees {n t : ℕ} (hn : 6 ≤ n) (ht : 1 ≤ t) (ht_le : t ≤ (2 * n - 5)‼) : by
    classical
    exact let S := {Tset : Finset (UnrootedTree n) // Tset.card = t}
      Fintype.card S = Nat.choose ((2 * n - 5)‼) t ∧
        ((2 * n - 5 : ℕ)‼ : ℝ) ^ t / (t : ℝ) ^ t ≤ (Fintype.card S : ℝ) ∧
        (((n : ℝ) - 1) / 2) ^ (t * (n - 1)) / (t : ℝ) ^ t < (Fintype.card S : ℝ) := by
  classical
  have hcard : Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} =
      Nat.choose ((2 * n - 5)‼) t := by rw [Fintype.card_finset_len, card_unrootedTree (by omega)]
  have hpow : ((2 * n - 5 : ℕ)‼ : ℝ) ^ t / (t : ℝ) ^ t ≤
      (Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} : ℝ) := by
    rw [hcard, ← div_pow]; exact nat_choose_ge_div_pow ht ht_le
  have hdb : (((n : ℝ) - 1) / 2) ^ (n - 1) < ((2 * n - 5 : ℕ)‼ : ℝ) := by
    have h := lem_double_fac_bound (n := n - 1) (by omega)
    rw [show 2 * (n - 1) - 3 = 2 * n - 5 by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  have hpow_lt : ((((n : ℝ) - 1) / 2) ^ (n - 1)) ^ t < ((2 * n - 5 : ℕ)‼ : ℝ) ^ t :=
    pow_lt_pow_left₀ hdb
      (pow_nonneg (by linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn]) _) (by omega)
  refine ⟨hcard, hpow, ?_⟩
  rw [mul_comm t (n - 1), pow_mul]
  exact (div_lt_div_of_pos_right hpow_lt (by positivity)).trans_le hpow

/-- Corollary 16 (`cor:u-num-net-tree-pairs`, `main.tex:1161-1175`, sharp `r ≥ 2` repair): for
`n, t ≥ 1` and `r ≥ 2`, the number of pairs `(N, T)` with `N ∈ 𝒩^u_{n,r}` displaying all `t` trees
in `T` is at most `2^((t + 2) * (n + 3r - 3)) * n! * (r - 2)!`. -/
theorem cor_u_num_net_tree_pairs {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r) : by
    classical
    exact Fintype.card {p : LeafConnectingNetwork n r × Finset (UnrootedTree n) //
      p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} ≤
      2 ^ ((t + 2) * (n + 3 * r - 3)) * n ! * (r - 2)! := by
  classical
  let M := {p : LeafConnectingNetwork n r × Finset (UnrootedTree n) //
    p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T}
  let Sig := (N : LeafConnectingNetwork n r) ×
    Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)
  let f : M → Sig := fun ⟨⟨N, S⟩, hc, hd⟩ ↦ ⟨N, ⟨S, Finset.mem_powersetCard.mpr
    ⟨fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ T, hd T hT⟩, hc⟩⟩⟩
  have hf_inj : Function.Injective f := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ heq ↦ by
    obtain rfl : _ = _ := congrArg Sigma.fst heq
    obtain rfl : _ = _ := congrArg (fun x : Sig ↦ x.2.1) heq; rfl
  let B := 2 ^ (n + 3 * r - 3)
  have hterm : ∀ N : LeafConnectingNetwork n r,
      (Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)).card ≤
        B ^ t := fun N ↦ by
    have hprop := prop_u_num_trees_per_net (by omega) N.toUnrootedNetwork
    have hdisp_le : (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card ≤ B := by
      have h1 : (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card =
          #{T : UnrootedTree n | N.toUnrootedNetwork.Displays T} := by
        congr 1; ext T; simp [LeafConnectingNetwork.displays_def]
      rw [h1]; exact hprop.1.trans hprop.2
    rw [Finset.card_powersetCard, ← Nat.sub_add_cancel ht, pow_succ]
    calc (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card.choose (t - 1 + 1)
        ≤ B.choose (t - 1 + 1) := Nat.choose_le_choose _ hdisp_le
      _ ≤ B.choose (t - 1 + 1) * (t - 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = B.choose (t - 1) * (B - (t - 1)) := Nat.choose_succ_right_eq _ _
      _ ≤ B ^ (t - 1) * B := Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.sub_le _ _)
  have hpow_eq : (2 ^ (n + 3 * r - 3)) ^ t * 2 ^ (2 * n + 6 * r - 6) =
      2 ^ ((t + 2) * (n + 3 * r - 3)) := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [show 2 * n + 6 * r - 6 = 2 * (n + 3 * r - 3) by omega]; ring
  calc Fintype.card M ≤ Fintype.card Sig := Fintype.card_le_of_injective f hf_inj
    _ = ∑ N : LeafConnectingNetwork n r,
        (Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)).card :=
      by dsimp only [Sig]; rw [Fintype.card_sigma]; simp_rw [Fintype.card_coe]
    _ ≤ ∑ _N : LeafConnectingNetwork n r, B ^ t := Finset.sum_le_sum fun N _ ↦ hterm N
    _ = Fintype.card (LeafConnectingNetwork n r) * B ^ t := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (n ! * (r - 2)! * 2 ^ (2 * n + 6 * r - 6)) * B ^ t := by
      gcongr; exact card_leafConnectingNetwork_le hn hr
    _ = 2 ^ ((t + 2) * (n + 3 * r - 3)) * n ! * (r - 2)! := by
      calc (n ! * (r - 2)! * 2 ^ (2 * n + 6 * r - 6)) * B ^ t
          = (B ^ t * 2 ^ (2 * n + 6 * r - 6)) * n ! * (r - 2)! := by ring
        _ = 2 ^ ((t + 2) * (n + 3 * r - 3)) * n ! * (r - 2)! := by rw [hpow_eq]

/-- Companion to `cor:u-num-net-tree-pairs` for `n, t ≥ 1` and `r = 1` without `(-1)!`:
at most `2 ^ ((t + 2) * n) * n !` pairs `(N, T)`. -/
theorem cor_u_num_net_tree_pairs_one {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) : by
    classical
    exact Fintype.card {p : LeafConnectingNetwork n 1 × Finset (UnrootedTree n) //
      p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} ≤ 2 ^ ((t + 2) * n) * n ! := by
  classical
  let M := {p : LeafConnectingNetwork n 1 × Finset (UnrootedTree n) //
    p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T}
  let Sig := (N : LeafConnectingNetwork n 1) ×
    Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)
  let f : M → Sig := fun ⟨⟨N, S⟩, hc, hd⟩ ↦ ⟨N, ⟨S, Finset.mem_powersetCard.mpr
    ⟨fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ T, hd T hT⟩, hc⟩⟩⟩
  have hf_inj : Function.Injective f := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ heq ↦ by
    obtain rfl : _ = _ := congrArg Sigma.fst heq
    obtain rfl : _ = _ := congrArg (fun x : Sig ↦ x.2.1) heq; rfl
  let B := 2 ^ n
  have hterm : ∀ N : LeafConnectingNetwork n 1,
      (Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)).card ≤
        B ^ t := fun N ↦ by
    have hprop := prop_u_num_trees_per_net (by omega) N.toUnrootedNetwork
    rw [show n + 3 * 1 - 3 = n by omega] at hprop
    have hdisp_le : (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card ≤ B := by
      have h1 : (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card =
          #{T : UnrootedTree n | N.toUnrootedNetwork.Displays T} := by
        congr 1; ext T; simp [LeafConnectingNetwork.displays_def]
      rw [h1]; exact hprop.1.trans hprop.2
    rw [Finset.card_powersetCard, ← Nat.sub_add_cancel ht, pow_succ]
    calc (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T).card.choose (t - 1 + 1)
        ≤ B.choose (t - 1 + 1) := Nat.choose_le_choose _ hdisp_le
      _ ≤ B.choose (t - 1 + 1) * (t - 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = B.choose (t - 1) * (B - (t - 1)) := Nat.choose_succ_right_eq _ _
      _ ≤ B ^ (t - 1) * B := Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.sub_le _ _)
  calc Fintype.card M ≤ Fintype.card Sig := Fintype.card_le_of_injective f hf_inj
    _ = ∑ N : LeafConnectingNetwork n 1,
        (Finset.powersetCard t (Finset.univ.filter fun T : UnrootedTree n ↦ N.Displays T)).card :=
      by dsimp only [Sig]; rw [Fintype.card_sigma]; simp_rw [Fintype.card_coe]
    _ ≤ ∑ _N : LeafConnectingNetwork n 1, B ^ t := Finset.sum_le_sum fun N _ ↦ hterm N
    _ = Fintype.card (LeafConnectingNetwork n 1) * B ^ t := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (n ! * 2 ^ (2 * n)) * B ^ t := by
      gcongr; exact card_leafConnectingNetwork_one_le hn
    _ = 2 ^ ((t + 2) * n) * n ! := by
      dsimp only [B]; rw [← pow_mul, mul_assoc (n !), ← pow_add, mul_comm (n !)]
      congr 2; ring

end UnrootedPairsAndSets

/-! ### 2. Lower Bound on Minimum Unrooted Reticulation Number and Corollaries -/

section UnrootedLowerBound

/-- Smallest integer `r` such that every `t`-element set of unrooted trees on `n` leaves is
displayed by some unrooted binary network with `r` reticulations. -/
noncomputable def minUnrootedRetic (n t : ℕ) : ℕ := by
  classical exact sInf {r : ℕ | ∀ S : Finset (UnrootedTree n), S.card = t →
    ∃ N : UnrootedNetwork n r, ∀ T ∈ S, N.Displays T}

theorem minUnrootedRetic_spec {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t)
    (S : Finset (UnrootedTree n)) (hS : S.card = t) :
    ∃ N : UnrootedNetwork n (minUnrootedRetic n t), ∀ T ∈ S, N.Displays T := by
  classical exact (Nat.sInf_mem (s := {r : ℕ | ∀ S : Finset (UnrootedTree n), S.card = t →
    ∃ N : UnrootedNetwork n r, ∀ T ∈ S, N.Displays T})
    ⟨(t - 1) * n, fun _ hS' ↦ trivialUnrootedNetwork_exists hn ht _ hS'.le⟩) S hS

theorem minUnrootedRetic_le {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    minUnrootedRetic n t ≤ (t - 1) * n := by
  classical exact Nat.sInf_le fun _ hS ↦ trivialUnrootedNetwork_exists hn ht _ hS.le

/-- `minUnrootedRetic n t` is the least integer `r` such that every `t`-element set of unrooted
trees on `n` leaves is displayed by some unrooted binary network with `r` reticulations
(`n ≥ 3, t ≥ 1`). -/
theorem minUnrootedRetic_isLeast {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) :
    IsLeast {r : ℕ | ∀ S : Finset (UnrootedTree n), S.card = t →
      ∃ N : UnrootedNetwork n r, ∀ T ∈ S, N.Displays T} (minUnrootedRetic n t) := by
  classical
  exact ⟨fun S hS ↦ minUnrootedRetic_spec hn ht S hS, fun _ hr ↦ Nat.sInf_le hr⟩

/-- Existential characterization of `minUnrootedRetic n t` when `t ≤ (2 * n - 5)‼` (`n ≥ 3`):
there exists a `t`-element set `S` of unrooted trees that no network with fewer than
`minUnrootedRetic n t` reticulations displays. -/
theorem exists_treeSet_ge_minUnrootedRetic {n t : ℕ} (hn : 3 ≤ n)
    (ht_le : t ≤ (2 * n - 5)‼) : ∃ S : Finset (UnrootedTree n), S.card = t ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) → minUnrootedRetic n t ≤ r := by
  classical
  by_cases hr0 : minUnrootedRetic n t = 0
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_univ, card_unrootedTree (by omega)]; exact ht_le :
        t ≤ (Finset.univ : Finset (UnrootedTree n)).card)
    exact ⟨S, hS, fun r _ _ ↦ hr0 ▸ Nat.zero_le r⟩
  · have hnot := Nat.notMem_of_lt_sInf (by omega : minUnrootedRetic n t - 1 < minUnrootedRetic n t)
    simp only [Set.mem_ofPred_eq, not_forall, not_exists] at hnot
    obtain ⟨S, hS, hno⟩ := hnot; refine ⟨S, hS, fun r N hdisp ↦ by_contra fun hlt_r ↦ ?_⟩
    obtain ⟨N', hN'⟩ := UnrootedNetwork.exists_le_retic_displays hn
      (by omega : r ≤ minUnrootedRetic n t - 1) N
    exact (hno N').elim fun _ hT ↦ hT.2 (hN' _ (hdisp _ hT.1))

private lemma factorial_sub_two_mul_pow_lt {r : ℕ} (hr : 2 ≤ r) :
    ((r - 2)! : ℝ) * (2 : ℝ) ^ (6 * r - 6) < (r : ℝ) ^ r * (2 : ℝ) ^ (5 * r) := by
  rcases (by omega : 8 ≤ r ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      hr8 | rfl | rfl | rfl | rfl | rfl | rfl
  · have hpow_lt : ((r - 2)! : ℝ) < ((r : ℝ) / 2) ^ r := (lem_fac_bound (by omega)).2.trans
      ((pow_lt_pow_left₀ (by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : r - 2 < r)])
        (by positivity) (by omega)).trans_le (pow_le_pow_right₀
          (by linarith [show (8 : ℝ) ≤ r by exact_mod_cast hr8]) (by omega : r - 2 ≤ r)))
    rw [div_pow, lt_div_iff₀ (by positivity)] at hpow_lt
    rw [show 6 * r - 6 = r + (5 * r - 6) by omega, pow_add, ← mul_assoc]
    exact mul_lt_mul'' hpow_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
      (by positivity) (by positivity)
  all_goals norm_num [Nat.factorial]

/-- Theorem 17 (`thm:u-r-bound`, `main.tex:1181-1222`): for all `n ≥ 6` and `t ≥ 1`,
`minUnrootedRetic n t` exceeds
`((t - 1)n lg n - t(8n + lg n + lg t - 1)) / (lg n + 3t + lg t)`,
and the gap from `(t - 1)n` is at most `14 * n * t^2 / (lg n + t)`. -/
theorem thm_u_r_bound {n t : ℕ} (hn : 6 ≤ n) (ht : 1 ≤ t) :
    ((minUnrootedRetic n t : ℝ) >
      ((t - 1 : ℝ) * n * Real.logb 2 n -
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t)) ∧
    (((t - 1 : ℝ) * n -
      ((t - 1 : ℝ) * n * Real.logb 2 n -
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t)) ≤
      14 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogt_nn : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht)
  have hden1_pos : 0 < Real.logb 2 n + t := by positivity
  have hden_pos : 0 < Real.logb 2 n + 3 * t + Real.logb 2 t := by positivity
  refine ⟨?_, ?_⟩
  · by_cases ht1 : t = 1
    · subst ht1
      have : (6 : ℝ) ≤ n := by exact_mod_cast hn
      exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by simp; linarith) hden_pos) (Nat.cast_nonneg _)
    · by_cases htle : (2 * n - 5)‼ < t
      · have hdb : (((n : ℝ) - 1) / 2) ^ (n - 1) < ((2 * n - 5 : ℕ)‼ : ℝ) := by
          have h := lem_double_fac_bound (n := n - 1) (by omega)
          rw [show 2 * (n - 1) - 3 = 2 * n - 5 by omega, Nat.cast_sub (by omega),
            Nat.cast_one] at h
          exact h
        have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
          (hdb.trans (Nat.cast_lt.mpr htle))
        rw [Real.logb_pow, Real.logb_div hn1_pos.ne' (by norm_num),
          Real.logb_self_eq_one (by norm_num), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one] at hlog_pow
        have hdiff := mul_logb2_diff_lt_two (by omega : 2 ≤ n)
        have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn
        have hnum_neg : ((t : ℝ) - 1) * n * Real.logb 2 n -
            t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1) < 0 := by
          have hlt_nlog : (n : ℝ) * Real.logb 2 n < 8 * n + Real.logb 2 n + Real.logb 2 t - 1 := by
            linarith
          have hmul := mul_lt_mul_of_pos_left hlt_nlog ht_pos
          have h1 : ((t : ℝ) - 1) * n * Real.logb 2 n ≤ (t : ℝ) * (n * Real.logb 2 n) := by
            nlinarith [mul_pos hn_pos hlogn_pos]
          linarith
        exact lt_of_lt_of_le (div_neg_of_neg_of_pos hnum_neg hden_pos) (Nat.cast_nonneg _)
      · have htle' : t ≤ (2 * n - 5)‼ := by omega
        have ht2 : 2 ≤ t := by omega
        let r := minUnrootedRetic n t
        have hr_ge1 : 1 ≤ r := by_contra fun hr0 ↦ by
          classical
          obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (by
            rw [Finset.card_univ, card_unrootedTree (by omega)]; exact htle' :
            t ≤ (Finset.univ : Finset (UnrootedTree n)).card)
          obtain ⟨N, hN⟩ := minUnrootedRetic_spec (by omega) ht S hS
          have hprop := prop_u_num_trees_per_net (by omega) N
          have h2 := (Finset.card_le_card fun T hT ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ T, hN T hT⟩).trans hprop.1
          have hr0' : minUnrootedRetic n t = 0 := by omega
          rw [hS, hr0', mul_zero, add_zero, Nat.choose_zero_right] at h2; omega
        have hr_le : r ≤ (t - 1) * n := minUnrootedRetic_le (by omega) ht
        have hr_lt_tn : r < t * n :=
          lt_of_le_of_lt hr_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
        have hmain_lt : (((n : ℝ) - 1) / 2) ^ (t * (n - 1)) / (t : ℝ) ^ t <
            (n : ℝ) ^ n * (r : ℝ) ^ r *
              (2 : ℝ) ^ (t * (n + 3 * r - 3) + n + 5 * r) := by
          have h2n_eq : ((n : ℝ) / 2) ^ n * (2 : ℝ) ^ (2 * n) = (n : ℝ) ^ n * (2 : ℝ) ^ n := by
            rw [div_pow, show (2 * n : ℕ) = n + n by omega, pow_add]; field_simp
          have hlt1 : (n ! : ℝ) * (2 : ℝ) ^ (2 * n) < (n : ℝ) ^ n * (2 : ℝ) ^ n := by
            have := (lem_fac_bound hn).2; rw [← h2n_eq]; gcongr
          rcases (by omega : r = 1 ∨ 2 ≤ r) with hr1 | hr2
          · have hcard1 : Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} ≤
                by classical exact Fintype.card {p : LeafConnectingNetwork n 1 ×
                  Finset (UnrootedTree n) // p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} := by
              classical
              refine Fintype.card_le_of_injective
                (fun S ↦
                  let h1 : ∃ N : UnrootedNetwork n 1, ∀ T ∈ S.1, N.Displays T :=
                    hr1 ▸ (minUnrootedRetic_spec (by omega) ht S.1 S.2 :
                      ∃ N : UnrootedNetwork n r, ∀ T ∈ S.1, N.Displays T)
                  let h2 := exists_leafConnecting_displays_of_unrootedNetwork (by omega) S.1
                    h1.choose h1.choose_spec
                  ⟨(h2.choose, S.1), S.2, h2.choose_spec⟩)
                fun _ _ heq ↦ Subtype.ext (congrArg (·.1.2) heq)
            have hmain1 : (((n : ℝ) - 1) / 2) ^ (t * (n - 1)) / (t : ℝ) ^ t <
                (2 : ℝ) ^ ((t + 2) * n) * (n ! : ℝ) :=
              (obs_u_num_trees hn ht htle').2.2.trans_le <| (Nat.cast_le.mpr hcard1).trans <|
                by exact_mod_cast cor_u_num_net_tree_pairs_one (by omega : 1 ≤ n) ht
            have hrhs1 : (2 : ℝ) ^ ((t + 2) * n) * (n ! : ℝ) <
                (n : ℝ) ^ n * (r : ℝ) ^ r *
                  (2 : ℝ) ^ (t * (n + 3 * r - 3) + n + 5 * r) := by
              rw [hr1, Nat.cast_one, one_pow, mul_one, show n + 3 * 1 - 3 = n by omega,
                show (t + 2) * n = t * n + 2 * n by ring, pow_add, mul_assoc]
              have hlt' : (2 : ℝ) ^ (t * n) * ((2 : ℝ) ^ (2 * n) * (n ! : ℝ)) <
                  (2 : ℝ) ^ (t * n) * ((n : ℝ) ^ n * (2 : ℝ) ^ n) :=
                mul_lt_mul_of_pos_left (by rw [mul_comm]; exact hlt1) (by positivity)
              have hle_pow : (2 : ℝ) ^ (t * n) * ((n : ℝ) ^ n * (2 : ℝ) ^ n) ≤
                  (n : ℝ) ^ n * (2 : ℝ) ^ (t * n + n + 5 * 1) := by
                rw [pow_add, pow_add]
                have : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * 1) := by norm_num
                calc (2 : ℝ) ^ (t * n) * ((n : ℝ) ^ n * (2 : ℝ) ^ n)
                    = (n : ℝ) ^ n * ((2 : ℝ) ^ (t * n) * (2 : ℝ) ^ n) * 1 := by ring
                  _ ≤ (n : ℝ) ^ n * ((2 : ℝ) ^ (t * n) * (2 : ℝ) ^ n) * (2 : ℝ) ^ (5 * 1) := by
                      gcongr
                  _ = _ := by ring
              exact hlt'.trans_le hle_pow
            exact hmain1.trans hrhs1
          · have hcard_SM : Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} ≤
                by classical exact Fintype.card {p : LeafConnectingNetwork n r ×
                  Finset (UnrootedTree n) // p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} := by
              classical
              refine Fintype.card_le_of_injective
                (fun S ↦
                  let h1 := minUnrootedRetic_spec (by omega) ht S.1 S.2
                  let h2 := exists_leafConnecting_displays_of_unrootedNetwork (by omega) S.1
                    h1.choose h1.choose_spec
                  ⟨(h2.choose, S.1), S.2, h2.choose_spec⟩)
                fun _ _ heq ↦ Subtype.ext (congrArg (·.1.2) heq)
            have hmain : (((n : ℝ) - 1) / 2) ^ (t * (n - 1)) / (t : ℝ) ^ t <
                (2 : ℝ) ^ ((t + 2) * (n + 3 * r - 3)) * (n ! : ℝ) * ((r - 2)! : ℝ) :=
              (obs_u_num_trees hn ht htle').2.2.trans_le <| (Nat.cast_le.mpr hcard_SM).trans <|
                by exact_mod_cast cor_u_num_net_tree_pairs (by omega : 1 ≤ n) ht hr2
            have hrhs_lt : (2 : ℝ) ^ ((t + 2) * (n + 3 * r - 3)) * (n ! : ℝ) * ((r - 2)! : ℝ) <
                (n : ℝ) ^ n * (r : ℝ) ^ r *
                  (2 : ℝ) ^ (t * (n + 3 * r - 3) + n + 5 * r) := by
              have hexp_split : (t + 2) * (n + 3 * r - 3) =
                  t * (n + 3 * r - 3) + (2 * n + (6 * r - 6)) := by
                rw [add_mul, show 2 * (n + 3 * r - 3) = 2 * n + (6 * r - 6) by omega]
              rw [hexp_split, pow_add, pow_add,
                show (2 : ℝ) ^ (t * (n + 3 * r - 3)) * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (6 * r - 6)) *
                  (n ! : ℝ) * ((r - 2)! : ℝ) = (2 : ℝ) ^ (t * (n + 3 * r - 3)) *
                  (((n ! : ℝ) * (2 : ℝ) ^ (2 * n)) * (((r - 2)! : ℝ) * (2 : ℝ) ^ (6 * r - 6)))
                  by ring]
              exact (mul_lt_mul_of_pos_left (mul_lt_mul'' hlt1 (factorial_sub_two_mul_pow_lt hr2)
                (by positivity) (by positivity)) (by positivity)).trans_eq
                (by rw [pow_add, pow_add]; ring)
            exact hmain.trans hrhs_lt
        have hlog_cmp :=
          Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hmain_lt
        have hr_pos : (0 : ℝ) < r := by positivity
        rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_div hn1_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)] at hlog_cmp
        push_cast at hlog_cmp
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 3 ≤ n + 3 * r),
          Nat.cast_one] at hlog_cmp
        push_cast at hlog_cmp
        have hlogr_lt : Real.logb 2 r < Real.logb 2 t + Real.logb 2 n := by
          rw [← Real.logb_mul ht_pos.ne' hn_pos.ne']
          exact Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hr_lt_tn)
        have hdiff_t : (t : ℝ) * (((n : ℝ) - 1) * (Real.logb 2 n - Real.logb 2 ((n : ℝ) - 1))) <
            2 * (t : ℝ) := by
          have := mul_lt_mul_of_pos_left (mul_logb2_diff_lt_two (by omega : 2 ≤ n)) ht_pos
          linarith
        have hr_le_real : (r : ℝ) ≤ ((t : ℝ) - 1) * n := by
          have : (r : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * n := by exact_mod_cast hr_le
          rwa [Nat.cast_sub ht, Nat.cast_one] at this
        have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn
        have ht1r : (1 : ℝ) ≤ t := by exact_mod_cast ht
        have := mul_lt_mul_of_pos_left hlogr_lt hr_pos
        exact (div_lt_iff₀ hden_pos).mpr (by nlinarith)
  · have hlogt_le : Real.logb 2 t ≤ t := logb2_le_self (by exact_mod_cast ht)
    have hlogn_le : Real.logb 2 n ≤ n := logb2_le_self (by exact_mod_cast (by omega : 1 ≤ n))
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have ht_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    rw [show ((t : ℝ) - 1) * n - ((t - 1 : ℝ) * n * Real.logb 2 n -
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t) =
      (((t : ℝ) - 1) * n * (3 * t + Real.logb 2 t) +
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t) by field_simp; ring]
    have h1 : ((t : ℝ) - 1) * n * (3 * t + Real.logb 2 t) ≤ (t : ℝ) * n * (3 * t + t) := by
      gcongr; linarith
    have h2 : (t : ℝ) * (8 * n + Real.logb 2 n + Real.logb 2 t - 1) ≤
        8 * (n : ℝ) * (t : ℝ) ^ 2 + (n : ℝ) * (t : ℝ) ^ 2 + (n : ℝ) * (t : ℝ) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right (by linarith) hden_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden1_pos (by linarith))

/-- Existential form of Theorem 17 (`thm:u-r-bound`, `main.tex:1181-1222`): for all `n ≥ 6` and
`1 ≤ t ≤ (2 * n - 5)‼`, there exists a `t`-element set of unrooted trees on `n` leaves whose
displaying networks all have strictly more than
`((t - 1)n lg n - t(8n + lg n + lg t - 1)) / (lg n + 3t + lg t)` reticulations. -/
theorem thm_u_r_bound_exists {n t : ℕ} (hn : 6 ≤ n) (ht : 1 ≤ t) (ht_le : t ≤ (2 * n - 5)‼) :
    ∃ S : Finset (UnrootedTree n), S.card = t ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((t - 1 : ℝ) * n * Real.logb 2 n -
            t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
          (Real.logb 2 n + 3 * t + Real.logb 2 t) < r := by
  obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minUnrootedRetic (by omega) ht_le
  refine ⟨S, hS, fun r N hdisp ↦ ?_⟩
  exact (thm_u_r_bound hn ht).1.trans_le (Nat.cast_le.mpr (hmin r N hdisp))

/-- Asymptotic `O(n * t^2 / (lg n + t))` error bound in Theorem 17 (`thm:u-r-bound`,
`main.tex:1190, 1219`). -/
theorem thm_u_r_bound_isBigO :
    (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - 1) * p.1 - (minUnrootedRetic p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 / (Real.logb 2 p.1 + p.2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨14, ((eventually_ge_atTop 6).prod_mk (eventually_ge_atTop 1)).mono fun ⟨n, t⟩ ⟨hn, ht⟩ ↦
      ?_⟩
  dsimp only at hn ht ⊢; have hrb := thm_u_r_bound hn ht
  have hdiff_nn : 0 ≤ ((t : ℝ) - 1) * n - minUnrootedRetic n t := by
    have : (minUnrootedRetic n t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * n := by
      exact_mod_cast minUnrootedRetic_le (by omega) ht
    rw [Nat.cast_sub ht, Nat.cast_one] at this; linarith
  have hlogn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (by positivity),
    show 14 * ((n : ℝ) * (t : ℝ) ^ 2 / (Real.logb 2 n + t)) =
      14 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t) by ring]
  linarith [hrb.1, hrb.2]

/-- Asymptotic `∈ (t - 1)n - O(n * t^2 / (lg n + t))` membership of the explicit lower-bound
expression in Theorem 17 (`thm:u-r-bound`, `main.tex:1190`). -/
theorem thm_u_r_bound_lower_isBigO :
    (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - 1) * p.1 -
      (((p.2 : ℝ) - 1) * p.1 * Real.logb 2 p.1 -
          p.2 * (8 * p.1 + Real.logb 2 p.1 + Real.logb 2 p.2 - 1)) /
        (Real.logb 2 p.1 + 3 * p.2 + Real.logb 2 p.2)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 / (Real.logb 2 p.1 + p.2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨14, ((eventually_ge_atTop 6).prod_mk (eventually_ge_atTop 1)).mono fun ⟨n, t⟩ ⟨hn, ht⟩ ↦
      ?_⟩
  dsimp only at hn ht ⊢
  have hlogn : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogt : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht)
  have hden : 0 < Real.logb 2 n + 3 * t + Real.logb 2 t := by positivity
  have hdiff_nn : 0 ≤ ((t : ℝ) - 1) * n -
      (((t : ℝ) - 1) * n * Real.logb 2 n -
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t) := by
    rw [show ((t : ℝ) - 1) * n - ((t - 1 : ℝ) * n * Real.logb 2 n -
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t) =
      (((t : ℝ) - 1) * n * (3 * t + Real.logb 2 t) +
          t * (8 * n + Real.logb 2 n + Real.logb 2 t - 1)) /
        (Real.logb 2 n + 3 * t + Real.logb 2 t) by field_simp; ring]
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hterm : 0 ≤ 8 * (n : ℝ) + Real.logb 2 n + Real.logb 2 t - 1 := by linarith
    positivity
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (by positivity),
    show 14 * ((n : ℝ) * (t : ℝ) ^ 2 / (Real.logb 2 n + t)) =
      14 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t) by ring]
  exact (thm_u_r_bound hn ht).2

private lemma tendsto_logb2_atTop_u : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop := by
  simpa only [Real.logb, Function.comp_def] using
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num))

private lemma eventually_le_double_fac_unrooted {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n) :
    ∀ᶠ n in atTop, t n ≤ (2 * n - 5)‼ := by
  filter_upwards [ht.bound zero_lt_one, eventually_ge_atTop 6] with n hn_bd hn6
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn] at hn_bd
  have hlt_pow : n < 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 2)
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega
  have hn_lt : (n : ℝ) < (((n : ℝ) - 1) / 2) ^ (n - 1) :=
    (by exact_mod_cast hlt_pow : (n : ℝ) < (2 : ℝ) ^ (n - 1)).trans_le
      (pow_le_pow_left₀ (by norm_num)
        (by linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn6]) (n - 1))
  have hdb : (((n : ℝ) - 1) / 2) ^ (n - 1) < ((2 * n - 5 : ℕ)‼ : ℝ) := by
    have h := lem_double_fac_bound (n := n - 1) (by omega)
    rw [show 2 * (n - 1) - 3 = 2 * n - 5 by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  exact_mod_cast (hn_bd.trans (logb2_le_self (by exact_mod_cast (by omega : 1 ≤ n))) |>.trans
    (hn_lt.trans hdb).le)

private noncomputable def unrootedErr (t : ℕ → ℕ) (n : ℕ) : ℝ :=
  if 1 ≤ t n then 14 * ((n : ℝ) * (t n : ℝ) ^ 2) / (Real.logb 2 n + t n) else 0

private lemma unrootedErr_le {t : ℕ → ℕ} {n : ℕ} (ht1 : 1 ≤ t n) (hlog : 0 < Real.logb 2 n) :
    0 ≤ unrootedErr t n ∧
      unrootedErr t n ≤ 14 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := by
  dsimp [unrootedErr]; rw [ite_eq_left ht1]
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) hlog
    (by linarith [show (0 : ℝ) ≤ t n from Nat.cast_nonneg _])⟩

private lemma eventually_display_sub_err_unrooted {t : ℕ → ℕ}
    (ht_le_df : ∀ᶠ n in atTop, t n ≤ (2 * n - 5)‼) :
    ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((t n : ℝ) - 1) * n - unrootedErr t n ≤ r := by
  filter_upwards [eventually_ge_atTop 6, ht_le_df] with n hn6 htle
  by_cases ht1 : 1 ≤ t n
  · obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minUnrootedRetic (by omega) htle
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩; have hrb := thm_u_r_bound hn6 ht1
    have hle_r : (minUnrootedRetic n (t n) : ℝ) ≤ r := by exact_mod_cast hmin r N hdisp
    dsimp only [unrootedErr]; rw [ite_eq_left ht1]; linarith [hrb.1, hrb.2]
  · have ht0 : t n = 0 := by omega
    refine ⟨∅, by simp [ht0], fun r _ _ ↦ ?_⟩; simp [unrootedErr, ht0]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]

/-- Corollary 18 (`cor:sub-root-log-trees-unrooted`, `main.tex:1227-1231`): if `t = o(√(lg n))`,
there exists a sequence of unrooted tree sets of size `t n` requiring `(t n - 1) * n - o(n)`
reticulations. -/
theorem cor_sub_root_log_trees_unrooted {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.sqrt (Real.logb 2 n)) :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
        ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((t n : ℝ) - 1) * n - err n ≤ r := by
  have ht_log : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n := by
    rw [Asymptotics.isLittleO_iff] at ht ⊢; intro c hc
    filter_upwards [ht hc, tendsto_logb2_atTop_u.eventually_ge_atTop 1] with n hn hlog1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    exact hn.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) hc.le)
  refine ⟨unrootedErr t, ?_,
    eventually_display_sub_err_unrooted (eventually_le_double_fac_unrooted ht_log)⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ht.bound (Real.sqrt_pos.mpr (by positivity : 0 < c / 14)),
    tendsto_logb2_atTop_u.eventually_gt_atTop 0] with n htn hlog_pos
  by_cases ht1 : 1 ≤ t n
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) htn 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hlog_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsq
    obtain ⟨herr_nn, herr_ub⟩ := unrootedErr_le ht1 hlog_pos
    rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc unrootedErr t n ≤ 14 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := herr_ub
      _ ≤ 14 * ((n : ℝ) * (c / 14 * Real.logb 2 n)) / Real.logb 2 n := by gcongr
      _ = c * (n : ℝ) := by field_simp
  · dsimp only [unrootedErr]; rw [ite_eq_right ht1, norm_zero]; positivity

/-- Corollary 19 (`cor:sublog-trees-unrooted`, `main.tex:1235-1239`): if `t = o(lg n)`, there
exists a sequence of unrooted tree sets of size `t n` requiring `(t n - 1) * n - o(t n * n)`
reticulations. -/
theorem cor_sublog_trees_unrooted {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n) :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (t n : ℝ) * n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
        ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((t n : ℝ) - 1) * n - err n ≤ r := by
  refine ⟨unrootedErr t, ?_,
    eventually_display_sub_err_unrooted (eventually_le_double_fac_unrooted ht)⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ht.bound (by positivity : 0 < c / 14),
    tendsto_logb2_atTop_u.eventually_gt_atTop 0] with n htn hlog_pos
  by_cases ht1 : 1 ≤ t n
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos.le] at htn
    obtain ⟨herr_nn, herr_ub⟩ := unrootedErr_le ht1 hlog_pos
    rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (by positivity)]
    calc unrootedErr t n ≤ 14 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := herr_ub
      _ = 14 * (n : ℝ) * ((t n : ℝ) * (t n : ℝ)) / Real.logb 2 n := by ring
      _ ≤ 14 * (n : ℝ) * ((t n : ℝ) * (c / 14 * Real.logb 2 n)) / Real.logb 2 n := by gcongr
      _ = c * ((t n : ℝ) * n) := by field_simp
  · dsimp only [unrootedErr]; rw [ite_eq_right ht1, norm_zero]; positivity

/-- Corollary 20 (`cor:log-trees-unrooted`, `main.tex:1243-1253`): for any constant `c > 0` and
`t n = ⌊c * lg n⌋₊`, unrooted tree sets of size `t n` require
`> ((c lg n - 1) n lg n - O(n lg n)) / ((3c + 1) lg n + o(lg n))` reticulations, hence
`> (c / (3c + 1) - ε) * n * lg n` eventually, with `c / (3c + 1) → 1 / 3`. -/
theorem cor_log_trees_unrooted {c : ℝ} (hc : 0 < c) :
    let t : ℕ → ℕ := fun n ↦ ⌊c * Real.logb 2 n⌋₊
    (∃ (numErr denErr : ℕ → ℝ),
      numErr =O[atTop] (fun n ↦ (n : ℝ) * Real.logb 2 n) ∧
      denErr =o[atTop] (fun n ↦ Real.logb 2 n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
        ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
            ((3 * c + 1) * Real.logb 2 n + denErr n) < r) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        (c / (3 * c + 1) - ε) * n * Real.logb 2 n < r) ∧
    Tendsto (fun c' : ℝ ↦ c' / (3 * c' + 1)) atTop (𝓝 (1 / 3)) := by
  intro t
  have ht_le_real : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ c * Real.logb 2 n :=
    (tendsto_logb2_atTop_u.eventually_ge_atTop 0).mono fun _ hn ↦ Nat.floor_le (mul_nonneg hc.le hn)
  have ht_gt_real : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 n - 1 < (t n : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.sub_one_lt_floor _
  have ht_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ t n :=
    (tendsto_logb2_atTop_u.eventually_ge_atTop (1 / c)).mono fun _ hn ↦
      Nat.le_floor (by rw [Nat.cast_one]; exact (div_le_iff₀' hc).mp hn)
  have ht_le_df : ∀ᶠ n : ℕ in atTop, t n ≤ (2 * n - 5)‼ := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
    filter_upwards [ht_le_real, eventually_ge_atTop (max 6 (N + 3))] with n ht_bd hn_ge
    have hn6 : 6 ≤ n := (le_max_left 6 _).trans hn_ge
    have hnN : N + 3 ≤ n := (le_max_right _ (N + 3)).trans hn_ge
    have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    have hpow_le : c < (((n : ℝ) - 1) / 2) ^ (n - 3) :=
      (hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : N ≤ n - 3))).trans_le
        (pow_le_pow_left₀ (by norm_num) (by linarith) (n - 3))
    have hn_sq : (n : ℝ) < (((n : ℝ) - 1) / 2) ^ 2 := by nlinarith
    have hpow_n : c * n < (((n : ℝ) - 1) / 2) ^ (n - 1) := by
      calc c * n < (((n : ℝ) - 1) / 2) ^ (n - 3) * (((n : ℝ) - 1) / 2) ^ 2 :=
            mul_lt_mul'' hpow_le hn_sq (by positivity) (by positivity)
        _ = (((n : ℝ) - 1) / 2) ^ (n - 1) := by
            rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
    have hdb : (((n : ℝ) - 1) / 2) ^ (n - 1) < ((2 * n - 5 : ℕ)‼ : ℝ) := by
      have h := lem_double_fac_bound (n := n - 1) (by omega)
      rw [show 2 * (n - 1) - 3 = 2 * n - 5 by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
      exact h
    exact_mod_cast (ht_bd.trans (mul_le_mul_of_nonneg_left
      (logb2_le_self (by exact_mod_cast (by omega : 1 ≤ n))) hc.le)).trans
      (hpow_n.trans hdb).le
  let numErr : ℕ → ℝ :=
    fun n ↦ (1 + 8 * c) * n * Real.logb 2 n + (t n : ℝ) * (Real.logb 2 n + Real.logb 2 (t n))
  let denErr : ℕ → ℝ := fun n ↦ Real.logb 2 (t n)
  have hden_o : denErr =o[atTop] (fun n ↦ Real.logb 2 n) := by
    have hco : (fun n : ℕ ↦ Real.log (c * Real.logb 2 n)) =o[atTop] fun n ↦ c * Real.logb 2 n :=
      Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_logb2_atTop_u.const_mul_atTop hc)
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hco.bound (by positivity : 0 < ε * Real.log 2 / c),
      tendsto_logb2_atTop_u.eventually_ge_atTop (max 1 (1 / c)), ht_le_real, ht_ge1]
      with n hlo hlog_big htle ht1
    have hlog1 : 1 ≤ Real.logb 2 n := (le_max_left _ _).trans hlog_big
    have hclog1 : 1 ≤ c * Real.logb 2 n := (div_le_iff₀' hc).mp ((le_max_right _ _).trans hlog_big)
    rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)),
      Real.norm_of_nonneg (by linarith)]
    rw [Real.norm_of_nonneg (Real.log_nonneg hclog1), Real.norm_of_nonneg (by linarith)] at hlo
    calc denErr n ≤ Real.log (c * Real.logb 2 n) / Real.log 2 :=
          div_le_div_of_nonneg_right (Real.log_le_log (by positivity) htle) hlog2.le
      _ ≤ ((ε * Real.log 2 / c) * (c * Real.logb 2 n)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlo hlog2.le
      _ = ε * Real.logb 2 n := by field_simp
  have hnum_O : numErr =O[atTop] (fun n ↦ (n : ℝ) * Real.logb 2 n) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1 + 9 * c + c ^ 2, ?_⟩
    filter_upwards [ht_le_real, ht_ge1, eventually_ge_atTop 1,
      tendsto_logb2_atTop_u.eventually_ge_atTop 1] with n htle ht1 hn1 hlog1
    have hlogt_nn : 0 ≤ Real.logb 2 (t n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    have hlt_n : (t n : ℝ) * Real.logb 2 n ≤ c * n * Real.logb 2 n := calc
      (t n : ℝ) * Real.logb 2 n ≤ (c * Real.logb 2 n) * Real.logb 2 n := by gcongr
      _ = c * Real.logb 2 n * Real.logb 2 n := by ring
      _ ≤ c * n * Real.logb 2 n := by gcongr; exact logb2_le_self (by exact_mod_cast hn1)
    have hlt_t : (t n : ℝ) * Real.logb 2 (t n : ℝ) ≤ c ^ 2 * n * Real.logb 2 n := calc
      (t n : ℝ) * Real.logb 2 (t n : ℝ) ≤ (t n : ℝ) * (t n : ℝ) := by
          gcongr; exact logb2_le_self (by exact_mod_cast ht1)
      _ ≤ (c * Real.logb 2 n) * (c * Real.logb 2 n) := by gcongr
      _ = c ^ 2 * Real.logb 2 n * Real.logb 2 n := by ring
      _ ≤ c ^ 2 * n * Real.logb 2 n := by gcongr; exact logb2_le_self (by exact_mod_cast hn1)
    rw [Real.norm_of_nonneg (by dsimp only [numErr]; positivity),
      Real.norm_of_nonneg (by positivity)]
    dsimp only [numErr]; linarith
  have hquot : ∀ᶠ n : ℕ in atTop, ∃ S : Finset (UnrootedTree n), S.card = t n ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
          ((3 * c + 1) * Real.logb 2 n + denErr n) < r := by
    filter_upwards [eventually_ge_atTop 6, ht_ge1, ht_le_real, ht_gt_real, ht_le_df,
      tendsto_logb2_atTop_u.eventually_ge_atTop 1] with n hn6 ht1 htle htgt htle_df hlog1
    obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minUnrootedRetic (by omega) htle_df
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩; have hrb := (thm_u_r_bound hn6 ht1).1
    have hle_r : (minUnrootedRetic n (t n) : ℝ) ≤ r := by exact_mod_cast hmin r N hdisp
    have hnum_le : (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n ≤
        ((t n : ℝ) - 1) * n * Real.logb 2 n -
          t n * (8 * n + Real.logb 2 n + Real.logb 2 (t n) - 1) := by
      have h1 : (c * Real.logb 2 n - 2) * n * Real.logb 2 n ≤
          ((t n : ℝ) - 1) * n * Real.logb 2 n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (by linarith)
      have h2 : 8 * (t n : ℝ) * n ≤ 8 * c * n * Real.logb 2 n := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; nlinarith
      have h3 : (0 : ℝ) ≤ t n := Nat.cast_nonneg _
      dsimp only [numErr]; linarith
    have hden_le : Real.logb 2 n + 3 * t n + Real.logb 2 (t n) ≤
        (3 * c + 1) * Real.logb 2 n + denErr n := by dsimp only [denErr]; linarith
    have hlogt_nn : 0 ≤ Real.logb 2 (t n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    have hden1 : 0 < Real.logb 2 n + 3 * t n + Real.logb 2 (t n) := by positivity
    have hden2 : 0 < (3 * c + 1) * Real.logb 2 n + denErr n := lt_of_lt_of_le hden1 hden_le
    by_cases hnum_pos : 0 ≤ (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n
    · have := div_le_div_of_nonneg_left hnum_pos hden1 hden_le
      have := div_le_div_of_nonneg_right hnum_le hden1.le; linarith [hrb, hle_r]
    · exact (div_neg_of_neg_of_pos (lt_of_not_ge hnum_pos) hden2).trans_le (Nat.cast_nonneg r)
  refine ⟨⟨numErr, denErr, hnum_O, hden_o, hquot⟩, ?_, ?_⟩
  · intro ε hε; let δ : ℝ := ε * (3 * c + 1) / 2; have hδ : 0 < δ := by positivity
    obtain ⟨C₀, hC_bd⟩ := hnum_O.bound; let C : ℝ := max C₀ 0
    have hC_bd' : ∀ᶠ n in atTop, ‖numErr n‖ ≤ C * ‖(n : ℝ) * Real.logb 2 n‖ :=
      hC_bd.mono fun _ hn ↦ hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    filter_upwards [hquot, hC_bd', hden_o.bound hδ,
      tendsto_logb2_atTop_u.eventually_ge_atTop (max 1 (max ((1 + C) / δ) ((1 + C) / c))),
      ht_ge1] with n ⟨S, hS, hS_disp⟩ hnum_bd hden_bd hlog_big ht1
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩
    have hlog1 : 1 ≤ Real.logb 2 n := (le_max_left _ _).trans hlog_big
    have hCδ : 1 + C ≤ δ * Real.logb 2 n :=
      (div_le_iff₀' hδ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hlog_big))
    have hCc : 1 + C ≤ c * Real.logb 2 n :=
      (div_le_iff₀' hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_big))
    have hden_nn : 0 ≤ denErr n := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    rw [Real.norm_of_nonneg hden_nn, Real.norm_of_nonneg (by linarith)] at hden_bd
    have hden_pos : 0 < (3 * c + 1) * Real.logb 2 n + denErr n := by positivity
    have hnum_le : numErr n ≤ C * ((n : ℝ) * Real.logb 2 n) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))] at hnum_bd
      exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hnum_bd)
    have hlhs_le : (c / (3 * c + 1) - ε) * n * Real.logb 2 n ≤
        ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
          ((3 * c + 1) * Real.logb 2 n + denErr n) := by
      rw [le_div_iff₀ hden_pos]
      by_cases hneg : c / (3 * c + 1) - ε ≤ 0
      · have h1 : (c / (3 * c + 1) - ε) * (n : ℝ) * Real.logb 2 n *
            ((3 * c + 1) * Real.logb 2 n + denErr n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg
            (Nat.cast_nonneg _)) (by linarith)) hden_pos.le
        have h2 : 0 ≤ (c * Real.logb 2 n - (1 + C)) * (n : ℝ) * Real.logb 2 n :=
          mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
        linarith
      · push Not at hneg
        have hlt1 : c / (3 * c + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hcc : c / (3 * c + 1) * (3 * c + 1) = c := div_mul_cancel₀ c (by linarith)
        have hcoeff : (c / (3 * c + 1) - ε) * (3 * c + 1 + δ) ≤ c - δ := by
          have : (c / (3 * c + 1) - ε) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
          have h2d : ε * (3 * c + 1) = 2 * δ := by dsimp [δ]; ring
          nlinarith
        calc ((c / (3 * c + 1) - ε) * n * Real.logb 2 n) *
              ((3 * c + 1) * Real.logb 2 n + denErr n)
            ≤ ((c / (3 * c + 1) - ε) * n * Real.logb 2 n) * ((3 * c + 1 + δ) * Real.logb 2 n) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (mul_nonneg hneg.le (Nat.cast_nonneg _)) (by linarith))
          _ = ((c / (3 * c + 1) - ε) * (3 * c + 1 + δ)) * ((n : ℝ) * (Real.logb 2 n) ^ 2) := by ring
          _ ≤ (c - δ) * ((n : ℝ) * (Real.logb 2 n) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (c * Real.logb 2 n - δ * Real.logb 2 n) * (n : ℝ) * Real.logb 2 n := by ring
          _ ≤ (c * Real.logb 2 n - (1 + C)) * (n : ℝ) * Real.logb 2 n := by gcongr
          _ ≤ (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n := by linarith
    exact hlhs_le.trans_lt (hS_disp r N hdisp)
  · have hlim : Tendsto (fun c' : ℝ ↦ 1 / (3 * (3 * c' + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_id.const_mul_atTop (by norm_num)).atTop_add
          tendsto_const_nhds).const_mul_atTop (by norm_num))
    have heq : (fun c' : ℝ ↦ c' / (3 * c' + 1)) =ᶠ[atTop]
        (fun c' : ℝ ↦ 1 / 3 - 1 / (3 * (3 * c' + 1))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c' hc'; field_simp; ring
    exact Tendsto.congr' heq.symm (by simpa using tendsto_const_nhds.sub hlim)

end UnrootedLowerBound

end Papers.arxiv_2508_21749
