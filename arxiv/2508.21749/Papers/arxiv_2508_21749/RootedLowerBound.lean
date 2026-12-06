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

public import Papers.arxiv_2508_21749.RootedDefs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Papers.arxiv_2508_21749.Bounds
import Papers.arxiv_2508_21749.RootedAugment
import Papers.arxiv_2508_21749.RootedTreeEquiv
import Papers.arxiv_2508_21749.RootedNetworks
import Papers.arxiv_2508_21749.RootedSwitching
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Rooted Network Reticulation Lower Bound and Corollaries

Formalizes the sharp repair of Observation 8 (`obs:num-trees`, `obs_num_trees`), Theorem 9
(`thm:r-bound`, `minRootedRetic`, `minRootedRetic_isLeast`, `thm_r_bound`, `thm_r_bound_exists`,
`thm_r_bound_isBigO`, `thm_r_bound_lower_isBigO`), and Corollaries 10–12 (`cor:t-const` /
`cor_t_const`, `cor:t-below-log` / `cor_t_below_log`, `cor:t-log` / `cor_t_log`) from Section 3
(`main.tex:873-961`, `arXiv:2508.21749v3`).
-/

public section

open Finset Function Filter
open scoped Nat Asymptotics Topology

namespace Papers.arxiv_2508_21749

/-! ### 3. Counting Sets of `t` Rooted Trees (`obs:num-trees`) -/

section NumTreeSets

/-- Elementary binomial lower bound: `((M : ℝ) / k) ^ k ≤ (M.choose k : ℝ)` for `1 ≤ k ≤ M`. -/
theorem nat_choose_ge_div_pow {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    ((M : ℝ) / k) ^ k ≤ (M.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ i ∈ Finset.range k, (M * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (M - i)) :=
    Finset.prod_le_prod fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [Nat.mul_sub, Nat.mul_sub, mul_comm M k]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkM) (k * M)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_self, mul_one] at hprod
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k), mul_comm]
  exact_mod_cast Nat.le_of_mul_le_mul_right
    (hprod.trans_eq (by ring) : M ^ k * k ! ≤ k ^ k * M.choose k * k !) (Nat.factorial_pos k)

/-- Sharp repair of Observation 8 (`obs:num-trees`, `main.tex:873-885`): for `n ≥ 5` and
`1 ≤ t ≤ (2 * n - 3)‼`, the number of `t`-element sets of rooted trees on `n` leaves is
`((2n - 3)‼).choose t ≥ ((2n - 3)‼ / t)^t > (n / 2)^(t * n) / t^t`. -/
theorem obs_num_trees {n t : ℕ} (hn : 5 ≤ n) (ht : 1 ≤ t) (ht_le : t ≤ (2 * n - 3)‼) : by
    classical
    exact let S := {Tset : Finset (RootedTree n) // Tset.card = t}
      Fintype.card S = Nat.choose ((2 * n - 3)‼) t ∧
        ((2 * n - 3 : ℕ)‼ : ℝ) ^ t / (t : ℝ) ^ t ≤ (Fintype.card S : ℝ) ∧
        ((n : ℝ) / 2) ^ (t * n) / (t : ℝ) ^ t < (Fintype.card S : ℝ) := by
  classical
  have hcard : Fintype.card {Tset : Finset (RootedTree n) // Tset.card = t} =
      Nat.choose ((2 * n - 3)‼) t := by rw [Fintype.card_finset_len, card_rootedTree (by omega)]
  have hpow : ((2 * n - 3 : ℕ)‼ : ℝ) ^ t / (t : ℝ) ^ t ≤
      (Fintype.card {Tset : Finset (RootedTree n) // Tset.card = t} : ℝ) := by
    rw [hcard, ← div_pow]; exact nat_choose_ge_div_pow ht ht_le
  have hpow_lt : (((n : ℝ) / 2) ^ n) ^ t < ((2 * n - 3 : ℕ)‼ : ℝ) ^ t :=
    pow_lt_pow_left₀ (lem_double_fac_bound hn) (by positivity) (by omega)
  refine ⟨hcard, hpow, ?_⟩
  rw [mul_comm t n, pow_mul]
  exact (div_lt_div_of_pos_right hpow_lt (by positivity)).trans_le hpow

end NumTreeSets

/-! ### 4. Lower Bound on Minimum Reticulation Number and Corollaries -/

section LowerBound

/-- Smallest integer `r` such that every `t`-element set of rooted trees on `n` leaves is displayed
by some rooted binary network with `r` reticulations. -/
noncomputable def minRootedRetic (n t : ℕ) : ℕ := by
  classical exact sInf {r : ℕ | ∀ S : Finset (RootedTree n), S.card = t →
    ∃ N : RootedNetwork n r, ∀ T ∈ S, N.Displays T}

theorem minRootedRetic_spec {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (S : Finset (RootedTree n)) (hS : S.card = t) :
    ∃ N : RootedNetwork n (minRootedRetic n t), ∀ T ∈ S, N.Displays T := by
  classical exact (Nat.sInf_mem (s := {r : ℕ | ∀ S : Finset (RootedTree n), S.card = t →
    ∃ N : RootedNetwork n r, ∀ T ∈ S, N.Displays T})
    ⟨(t - 1) * n, fun _ hS' ↦ trivialRootedNetwork_exists hn ht _ hS'.le⟩) S hS

theorem minRootedRetic_le {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    minRootedRetic n t ≤ (t - 1) * n := by
  classical exact Nat.sInf_le fun _ hS ↦ trivialRootedNetwork_exists hn ht _ hS.le

/-- `minRootedRetic n t` is the least integer `r` such that every `t`-element set of rooted trees
on `n` leaves is displayed by some rooted binary network with `r` reticulations (`n ≥ 2, t ≥ 1`). -/
theorem minRootedRetic_isLeast {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    IsLeast {r : ℕ | ∀ S : Finset (RootedTree n), S.card = t →
      ∃ N : RootedNetwork n r, ∀ T ∈ S, N.Displays T} (minRootedRetic n t) := by
  classical
  exact ⟨fun S hS ↦ minRootedRetic_spec hn ht S hS, fun _ hr ↦ Nat.sInf_le hr⟩

/-- Existential characterization of `minRootedRetic n t` when `t ≤ (2 * n - 3)‼` (`n ≥ 2`):
there exists a `t`-element set `S` of rooted trees that no network with fewer than
`minRootedRetic n t` reticulations displays. -/
theorem exists_treeSet_ge_minRootedRetic {n t : ℕ} (hn : 2 ≤ n)
    (ht_le : t ≤ (2 * n - 3)‼) : ∃ S : Finset (RootedTree n), S.card = t ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) → minRootedRetic n t ≤ r := by
  classical
  by_cases hr0 : minRootedRetic n t = 0
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_univ, card_rootedTree (by omega)]; exact ht_le :
        t ≤ (Finset.univ : Finset (RootedTree n)).card)
    exact ⟨S, hS, fun r _ _ ↦ hr0 ▸ Nat.zero_le r⟩
  · have hnot := Nat.notMem_of_lt_sInf (by omega : minRootedRetic n t - 1 < minRootedRetic n t)
    simp only [Set.mem_ofPred_eq, not_forall, not_exists] at hnot
    obtain ⟨S, hS, hno⟩ := hnot; refine ⟨S, hS, fun r N hdisp ↦ by_contra fun hlt_r ↦ ?_⟩
    obtain ⟨N', hN'⟩ :=
      RootedNetwork.exists_le_retic_displays hn (by omega : r ≤ minRootedRetic n t - 1) N S hdisp
    exact (hno N').elim fun _ hT ↦ hT.2 (hN' _ hT.1)

private lemma factorial_pred_mul_pow_lt {r : ℕ} (hr : 1 ≤ r) :
    ((r - 1)! : ℝ) * (2 : ℝ) ^ (6 * r - 3) < (r : ℝ) ^ r * (2 : ℝ) ^ (5 * r) := by
  rcases (by omega : 7 ≤ r ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      hr7 | rfl | rfl | rfl | rfl | rfl | rfl
  · have hpow_lt : ((r - 1)! : ℝ) < ((r : ℝ) / 2) ^ r := (lem_fac_bound (by omega)).2.trans
      ((pow_lt_pow_left₀ (by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : r - 1 < r)])
        (by positivity) (by omega)).trans_le (pow_le_pow_right₀
          (by linarith [show (7 : ℝ) ≤ r by exact_mod_cast hr7]) (by omega : r - 1 ≤ r)))
    rw [div_pow, lt_div_iff₀ (by positivity)] at hpow_lt
    rw [show 6 * r - 3 = r + (5 * r - 3) by omega, pow_add, ← mul_assoc]
    exact mul_lt_mul'' hpow_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
      (by positivity) (by positivity)
  all_goals norm_num [Nat.factorial]

/-- Theorem 9 (`thm:r-bound`, `main.tex:889-933`): for all `n ≥ 6` and `t ≥ 1`, `minRootedRetic n t`
exceeds `((t - 1)n lg n - 6tn - t lg t) / (lg n + t + lg t)`, and the gap from `(t - 1)n` is at
most `9 * n * t^2 / (lg n + t)`. -/
theorem thm_r_bound {n t : ℕ} (hn : 6 ≤ n) (ht : 1 ≤ t) :
    ((minRootedRetic n t : ℝ) >
      ((t - 1 : ℝ) * n * Real.logb 2 n - 6 * t * n - t * Real.logb 2 t) /
        (Real.logb 2 n + t + Real.logb 2 t)) ∧
    (((t - 1 : ℝ) * n -
      ((t - 1 : ℝ) * n * Real.logb 2 n - 6 * t * n - t * Real.logb 2 t) /
        (Real.logb 2 n + t + Real.logb 2 t)) ≤
      9 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogt_nn : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht)
  have hden1_pos : 0 < Real.logb 2 n + t := by positivity
  have hden_pos : 0 < Real.logb 2 n + t + Real.logb 2 t := by positivity
  refine ⟨?_, ?_⟩
  · by_cases ht1 : t = 1
    · subst ht1
      exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by simp; linarith) hden_pos) (Nat.cast_nonneg _)
    · by_cases htle : (2 * n - 3)‼ < t
      · have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
          ((lem_double_fac_bound (by omega)).trans (Nat.cast_lt.mpr htle))
        rw [Real.logb_pow, Real.logb_div hn_pos.ne' (by norm_num),
          Real.logb_self_eq_one (by norm_num)] at hlog_pow
        have := mul_lt_mul_of_pos_left hlog_pow ht_pos
        have := mul_pos hn_pos hlogn_pos; have := mul_pos ht_pos hn_pos
        exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by linarith) hden_pos) (Nat.cast_nonneg _)
      · have htle' : t ≤ (2 * n - 3)‼ := by omega
        have ht2 : 2 ≤ t := by omega
        let r := minRootedRetic n t
        have hr_ge1 : 1 ≤ r := by_contra fun hr0 ↦ by
          classical
          obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (by
            rw [Finset.card_univ, card_rootedTree (by omega)]; exact htle' :
            t ≤ (Finset.univ : Finset (RootedTree n)).card)
          obtain ⟨N, hN⟩ := minRootedRetic_spec (by omega) ht S hS
          have h2 := (Finset.card_le_card fun T hT ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ T, hN T hT⟩).trans (card_trees_displayed_le_two_pow N)
          have hr0' : minRootedRetic n t = 0 := by omega
          rw [hS, hr0', pow_zero] at h2; omega
        have hr_le : r ≤ (t - 1) * n := minRootedRetic_le (by omega) ht
        have hr_lt_tn : r < t * n :=
          lt_of_le_of_lt hr_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
        have hcard_SM : Fintype.card {Tset : Finset (RootedTree n) // Tset.card = t} ≤
            by classical exact Fintype.card {p : RootedNetwork n r × Finset (RootedTree n) //
              p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} := by
          classical
          exact Fintype.card_le_of_injective
            (fun S ↦ let h := minRootedRetic_spec (by omega) ht S.1 S.2
              ⟨(h.choose, S.1), S.2, h.choose_spec⟩)
            fun _ _ heq ↦ Subtype.ext (congrArg (·.1.2) heq)
        have hmain : ((n : ℝ) / 2) ^ (t * n) / (t : ℝ) ^ t <
            (2 : ℝ) ^ (r * t) * (n ! : ℝ) * ((r - 1)! : ℝ) * (2 : ℝ) ^ (2 * n + 6 * r - 3) :=
          (obs_num_trees (by omega) ht htle').2.2.trans_le <| (Nat.cast_le.mpr hcard_SM).trans <|
            by exact_mod_cast cor_num_net_tree_pairs (by omega : 1 ≤ n) ht hr_ge1
        have h2n_eq : ((n : ℝ) / 2) ^ n * (2 : ℝ) ^ (2 * n) = (n : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [div_pow, show (2 * n : ℕ) = n + n by omega, pow_add]; field_simp
        have hrhs_lt : (2 : ℝ) ^ (r * t) * (n ! : ℝ) * ((r - 1)! : ℝ) *
            (2 : ℝ) ^ (2 * n + 6 * r - 3) <
            (n : ℝ) ^ n * (r : ℝ) ^ r * (2 : ℝ) ^ (r * t + n + 5 * r) := by
          have hlt1 : (n ! : ℝ) * (2 : ℝ) ^ (2 * n) < (n : ℝ) ^ n * (2 : ℝ) ^ n := by
            have := (lem_fac_bound hn).2; rw [← h2n_eq]; gcongr
          rw [show (2 : ℝ) ^ (r * t) * (n ! : ℝ) * ((r - 1)! : ℝ) * (2 : ℝ) ^ (2 * n + 6 * r - 3) =
              (2 : ℝ) ^ (r * t) * (((n ! : ℝ) * (2 : ℝ) ^ (2 * n)) *
                (((r - 1)! : ℝ) * (2 : ℝ) ^ (6 * r - 3))) from by
              rw [show 2 * n + 6 * r - 3 = 2 * n + (6 * r - 3) by omega, pow_add]; ring]
          exact (mul_lt_mul_of_pos_left (mul_lt_mul'' hlt1 (factorial_pred_mul_pow_lt hr_ge1)
            (by positivity) (by positivity)) (by positivity)).trans_eq
            (by rw [pow_add, pow_add]; ring)
        have hlog_cmp :=
          Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) (hmain.trans hrhs_lt)
        have hr_pos : (0 : ℝ) < r := by positivity
        rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_div hn_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)] at hlog_cmp
        push_cast at hlog_cmp
        have hlogr_lt : Real.logb 2 r < Real.logb 2 t + Real.logb 2 n := by
          rw [← Real.logb_mul ht_pos.ne' hn_pos.ne']
          exact Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hr_lt_tn)
        have h5rn : (n : ℝ) + 5 * r < 5 * (t : ℝ) * n := by
          have : (r : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * n := by exact_mod_cast hr_le
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at this; linarith
        have := mul_lt_mul_of_pos_left hlogr_lt hr_pos
        exact (div_lt_iff₀ hden_pos).mpr (by linarith)
  · have hlogt_le : Real.logb 2 t ≤ t := logb2_le_self (by exact_mod_cast ht)
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    rw [show ((t : ℝ) - 1) * n - ((t - 1 : ℝ) * n * Real.logb 2 n - 6 * t * n -
        t * Real.logb 2 t) / (Real.logb 2 n + t + Real.logb 2 t) =
      (((t : ℝ) - 1) * n * (t + Real.logb 2 t) + 6 * t * n + t * Real.logb 2 t) /
        (Real.logb 2 n + t + Real.logb 2 t) by field_simp; ring]
    have h1 : ((t : ℝ) - 1) * n * (t + Real.logb 2 t) ≤ (t : ℝ) * n * (t + t) := by gcongr; linarith
    have h2 : 6 * (t : ℝ) * n ≤ 6 * (n : ℝ) * (t : ℝ) ^ 2 := by nlinarith
    have h3 : (t : ℝ) * Real.logb 2 t ≤ (n : ℝ) * (t : ℝ) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right (by linarith) hden_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden1_pos (by linarith))

/-- Existential form of Theorem 9 (`thm:r-bound`, `main.tex:889-933`): for all `n ≥ 6` and
`1 ≤ t ≤ (2 * n - 3)‼`, there exists a `t`-element set of rooted trees on `n` leaves whose
displaying networks all have strictly more than
`((t - 1)n lg n - 6tn - t lg t) / (lg n + t + lg t)` reticulations. -/
theorem thm_r_bound_exists {n t : ℕ} (hn : 6 ≤ n) (ht : 1 ≤ t) (ht_le : t ≤ (2 * n - 3)‼) :
    ∃ S : Finset (RootedTree n), S.card = t ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((t - 1 : ℝ) * n * Real.logb 2 n - 6 * t * n - t * Real.logb 2 t) /
          (Real.logb 2 n + t + Real.logb 2 t) < r := by
  obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minRootedRetic (by omega) ht_le
  refine ⟨S, hS, fun r N hdisp ↦ ?_⟩
  exact (thm_r_bound hn ht).1.trans_le (Nat.cast_le.mpr (hmin r N hdisp))

/-- Asymptotic `O(n * t^2 / (lg n + t))` error bound in Theorem 9 (`thm:r-bound`,
`main.tex:897, 930`). -/
theorem thm_r_bound_isBigO :
    (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - 1) * p.1 - (minRootedRetic p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 / (Real.logb 2 p.1 + p.2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9, ((eventually_ge_atTop 6).prod_mk (eventually_ge_atTop 1)).mono fun ⟨n, t⟩ ⟨hn, ht⟩ ↦
      ?_⟩
  dsimp only at hn ht ⊢; have hrb := thm_r_bound hn ht
  have hdiff_nn : 0 ≤ ((t : ℝ) - 1) * n - minRootedRetic n t := by
    have : (minRootedRetic n t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * n := by
      exact_mod_cast minRootedRetic_le (by omega) ht
    rw [Nat.cast_sub ht, Nat.cast_one] at this; linarith
  have hlogn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (by positivity),
    show 9 * ((n : ℝ) * (t : ℝ) ^ 2 / (Real.logb 2 n + t)) =
      9 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t) by ring]
  linarith [hrb.1, hrb.2]

/-- Asymptotic `∈ (t - 1)n - O(n * t^2 / (lg n + t))` membership of the explicit lower-bound
expression in Theorem 9 (`thm:r-bound`, `main.tex:897`). -/
theorem thm_r_bound_lower_isBigO :
    (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - 1) * p.1 -
      (((p.2 : ℝ) - 1) * p.1 * Real.logb 2 p.1 - 6 * p.2 * p.1 - p.2 * Real.logb 2 p.2) /
        (Real.logb 2 p.1 + p.2 + Real.logb 2 p.2)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ 2 / (Real.logb 2 p.1 + p.2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9, ((eventually_ge_atTop 6).prod_mk (eventually_ge_atTop 1)).mono fun ⟨n, t⟩ ⟨hn, ht⟩ ↦
      ?_⟩
  dsimp only at hn ht ⊢
  have hlogn : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogt : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht)
  have hden : 0 < Real.logb 2 n + t + Real.logb 2 t := by positivity
  have hdiff_nn : 0 ≤ ((t : ℝ) - 1) * n -
      (((t : ℝ) - 1) * n * Real.logb 2 n - 6 * t * n - t * Real.logb 2 t) /
        (Real.logb 2 n + t + Real.logb 2 t) := by
    rw [show ((t : ℝ) - 1) * n - ((t - 1 : ℝ) * n * Real.logb 2 n - 6 * t * n -
        t * Real.logb 2 t) / (Real.logb 2 n + t + Real.logb 2 t) =
      (((t : ℝ) - 1) * n * (t + Real.logb 2 t) + 6 * t * n + t * Real.logb 2 t) /
        (Real.logb 2 n + t + Real.logb 2 t) by field_simp; ring]
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    positivity
  rw [Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (by positivity),
    show 9 * ((n : ℝ) * (t : ℝ) ^ 2 / (Real.logb 2 n + t)) =
      9 * ((n : ℝ) * (t : ℝ) ^ 2) / (Real.logb 2 n + t) by ring]
  exact (thm_r_bound hn ht).2

private lemma tendsto_logb2_atTop : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop := by
  simpa only [Real.logb, Function.comp_def] using
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num))

private lemma eventually_le_double_fac {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n) :
    ∀ᶠ n in atTop, t n ≤ (2 * n - 3)‼ := by
  filter_upwards [ht.bound zero_lt_one, eventually_ge_atTop 5] with n hn_bd hn5
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn] at hn_bd
  have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hn_lt : (n : ℝ) < ((n : ℝ) / 2) ^ n := (Nat.cast_lt.mpr Nat.lt_two_pow_self).trans_le
    (by exact_mod_cast pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ n / 2) n)
  exact_mod_cast (hn_bd.trans (logb2_le_self (by exact_mod_cast (by omega : 1 ≤ n))) |>.trans
    (hn_lt.trans (lem_double_fac_bound hn5)).le)

private noncomputable def rootedErr (t : ℕ → ℕ) (n : ℕ) : ℝ :=
  if 1 ≤ t n then 9 * ((n : ℝ) * (t n : ℝ) ^ 2) / (Real.logb 2 n + t n) else 0

private lemma rootedErr_le {t : ℕ → ℕ} {n : ℕ} (ht1 : 1 ≤ t n) (hlog : 0 < Real.logb 2 n) :
    0 ≤ rootedErr t n ∧ rootedErr t n ≤ 9 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := by
  dsimp [rootedErr]; rw [ite_eq_left ht1]
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) hlog
    (by linarith [show (0 : ℝ) ≤ t n from Nat.cast_nonneg _])⟩

private lemma eventually_display_sub_err {t : ℕ → ℕ}
    (ht_le_df : ∀ᶠ n in atTop, t n ≤ (2 * n - 3)‼) :
    ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((t n : ℝ) - 1) * n - rootedErr t n ≤ r := by
  filter_upwards [eventually_ge_atTop 6, ht_le_df] with n hn6 htle
  by_cases ht1 : 1 ≤ t n
  · obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minRootedRetic (by omega) htle
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩; have hrb := thm_r_bound hn6 ht1
    have hle_r : (minRootedRetic n (t n) : ℝ) ≤ r := by exact_mod_cast hmin r N hdisp
    dsimp only [rootedErr]; rw [ite_eq_left ht1]; linarith [hrb.1, hrb.2]
  · have ht0 : t n = 0 := by omega
    refine ⟨∅, by simp [ht0], fun r _ _ ↦ ?_⟩; simp [rootedErr, ht0]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]

/-- Corollary 10 (`cor:t-const`, `main.tex:936-940`): if `t = o(√(lg n))`, there exists a
sequence of tree sets of size `t n` requiring `(t n - 1) * n - o(n)` reticulations. -/
theorem cor_t_const {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.sqrt (Real.logb 2 n)) :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
        ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((t n : ℝ) - 1) * n - err n ≤ r := by
  have ht_log : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n := by
    rw [Asymptotics.isLittleO_iff] at ht ⊢; intro c hc
    filter_upwards [ht hc, tendsto_logb2_atTop.eventually_ge_atTop 1] with n hn hlog1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    exact hn.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) hc.le)
  refine ⟨rootedErr t, ?_, eventually_display_sub_err (eventually_le_double_fac ht_log)⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ht.bound (Real.sqrt_pos.mpr (by positivity : 0 < c / 9)),
    tendsto_logb2_atTop.eventually_gt_atTop 0] with n htn hlog_pos
  by_cases ht1 : 1 ≤ t n
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) htn 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hlog_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hsq
    obtain ⟨herr_nn, herr_ub⟩ := rootedErr_le ht1 hlog_pos
    rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc rootedErr t n ≤ 9 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := herr_ub
      _ ≤ 9 * ((n : ℝ) * (c / 9 * Real.logb 2 n)) / Real.logb 2 n := by gcongr
      _ = c * (n : ℝ) := by field_simp
  · dsimp only [rootedErr]; rw [ite_eq_right ht1, norm_zero]; positivity

/-- Corollary 11 (`cor:t-below-log`, `main.tex:944-948`): if `t = o(lg n)`, there exists a
sequence of tree sets of size `t n` requiring `(t n - 1) * n - o(t n * n)` reticulations. -/
theorem cor_t_below_log {t : ℕ → ℕ}
    (ht : (fun n ↦ (t n : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n) :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (t n : ℝ) * n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
        ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((t n : ℝ) - 1) * n - err n ≤ r := by
  refine ⟨rootedErr t, ?_, eventually_display_sub_err (eventually_le_double_fac ht)⟩
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ht.bound (by positivity : 0 < c / 9),
    tendsto_logb2_atTop.eventually_gt_atTop 0] with n htn hlog_pos
  by_cases ht1 : 1 ≤ t n
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos.le] at htn
    obtain ⟨herr_nn, herr_ub⟩ := rootedErr_le ht1 hlog_pos
    rw [Real.norm_of_nonneg herr_nn, Real.norm_of_nonneg (by positivity)]
    calc rootedErr t n ≤ 9 * ((n : ℝ) * (t n : ℝ) ^ 2) / Real.logb 2 n := herr_ub
      _ = 9 * (n : ℝ) * ((t n : ℝ) * (t n : ℝ)) / Real.logb 2 n := by ring
      _ ≤ 9 * (n : ℝ) * ((t n : ℝ) * (c / 9 * Real.logb 2 n)) / Real.logb 2 n := by gcongr
      _ = c * ((t n : ℝ) * n) := by field_simp
  · dsimp only [rootedErr]; rw [ite_eq_right ht1, norm_zero]; positivity

/-- Corollary 12 (`cor:t-log`, `main.tex:952-961`): for any constant `c > 0` and
`t n = ⌊c * lg n⌋₊`, tree sets of size `t n` require
`> ((c lg n - 1) n lg n - O(n lg n)) / ((c + 1) lg n + o(lg n))` reticulations, hence
`> (c / (c + 1) - ε) * n * lg n` eventually, with `c / (c + 1) → 1`. -/
theorem cor_t_log {c : ℝ} (hc : 0 < c) :
    let t : ℕ → ℕ := fun n ↦ ⌊c * Real.logb 2 n⌋₊
    (∃ (numErr denErr : ℕ → ℝ),
      numErr =O[atTop] (fun n ↦ (n : ℝ) * Real.logb 2 n) ∧
      denErr =o[atTop] (fun n ↦ Real.logb 2 n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
        ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
            ((c + 1) * Real.logb 2 n + denErr n) < r) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        (c / (c + 1) - ε) * n * Real.logb 2 n < r) ∧
    Tendsto (fun c' : ℝ ↦ c' / (c' + 1)) atTop (𝓝 1) := by
  intro t
  have ht_le_real : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ c * Real.logb 2 n :=
    (tendsto_logb2_atTop.eventually_ge_atTop 0).mono fun _ hn ↦ Nat.floor_le (mul_nonneg hc.le hn)
  have ht_gt_real : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 n - 1 < (t n : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.sub_one_lt_floor _
  have ht_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ t n := (tendsto_logb2_atTop.eventually_ge_atTop (1 / c)).mono
    fun _ hn ↦ Nat.le_floor (by rw [Nat.cast_one]; exact (div_le_iff₀' hc).mp hn)
  have ht_le_df : ∀ᶠ n : ℕ in atTop, t n ≤ (2 * n - 3)‼ := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
    filter_upwards [ht_le_real, eventually_ge_atTop (max 5 (N + 2))] with n ht_bd hn_ge
    have hn5 : 5 ≤ n := (le_max_left 5 _).trans hn_ge
    have hnN : N + 2 ≤ n := (le_max_right _ (N + 2)).trans hn_ge
    have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    have hpow_le : c < (2 : ℝ) ^ (n - 2) := hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpow_n : c * n < ((n : ℝ) / 2) ^ n := calc
      c * n < (2 : ℝ) ^ (n - 2) * n := mul_lt_mul_of_pos_right hpow_le (by positivity)
      _ = ((n : ℝ) / 2) * (2 : ℝ) ^ (n - 1) := by
          rw [show n - 1 = n - 2 + 1 by omega, pow_succ']; ring
      _ ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2) ^ (n - 1) := by gcongr; linarith
      _ = ((n : ℝ) / 2) ^ n := by rw [← pow_succ' _ (n - 1), Nat.sub_add_cancel (by omega)]
    exact_mod_cast (ht_bd.trans (mul_le_mul_of_nonneg_left
      (logb2_le_self (by exact_mod_cast (by omega : 1 ≤ n))) hc.le)).trans
      (hpow_n.trans (lem_double_fac_bound hn5)).le
  let numErr : ℕ → ℝ := fun n ↦ (1 + 6 * c) * n * Real.logb 2 n + (t n : ℝ) * Real.logb 2 (t n)
  let denErr : ℕ → ℝ := fun n ↦ Real.logb 2 (t n)
  have hden_o : denErr =o[atTop] (fun n ↦ Real.logb 2 n) := by
    have hco : (fun n : ℕ ↦ Real.log (c * Real.logb 2 n)) =o[atTop] fun n ↦ c * Real.logb 2 n :=
      Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_logb2_atTop.const_mul_atTop hc)
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hco.bound (by positivity : 0 < ε * Real.log 2 / c),
      tendsto_logb2_atTop.eventually_ge_atTop (max 1 (1 / c)), ht_le_real, ht_ge1]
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
    rw [Asymptotics.isBigO_iff]; refine ⟨1 + 6 * c + c ^ 2, ?_⟩
    filter_upwards [ht_le_real, ht_ge1, eventually_ge_atTop 1,
      tendsto_logb2_atTop.eventually_ge_atTop 1] with n htle ht1 hn1 hlog1
    have hlogt_nn : 0 ≤ Real.logb 2 (t n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    have hlt_t : (t n : ℝ) * Real.logb 2 (t n : ℝ) ≤ c ^ 2 * n * Real.logb 2 n := calc
      (t n : ℝ) * Real.logb 2 (t n : ℝ) ≤ (t n : ℝ) * (t n : ℝ) := by
          gcongr; exact logb2_le_self (by exact_mod_cast ht1)
      _ ≤ (c * Real.logb 2 n) * (c * Real.logb 2 n) := by gcongr
      _ = c ^ 2 * Real.logb 2 n * Real.logb 2 n := by ring
      _ ≤ c ^ 2 * n * Real.logb 2 n := by gcongr; exact logb2_le_self (by exact_mod_cast hn1)
    rw [Real.norm_of_nonneg (by dsimp only [numErr]; positivity),
      Real.norm_of_nonneg (by positivity)]
    dsimp only [numErr]; linarith
  have hquot : ∀ᶠ n : ℕ in atTop, ∃ S : Finset (RootedTree n), S.card = t n ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
          ((c + 1) * Real.logb 2 n + denErr n) < r := by
    filter_upwards [eventually_ge_atTop 6, ht_ge1, ht_le_real, ht_gt_real, ht_le_df,
      tendsto_logb2_atTop.eventually_ge_atTop 1] with n hn6 ht1 htle htgt htle_df hlog1
    obtain ⟨S, hS, hmin⟩ := exists_treeSet_ge_minRootedRetic (by omega) htle_df
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩; have hrb := (thm_r_bound hn6 ht1).1
    have hle_r : (minRootedRetic n (t n) : ℝ) ≤ r := by exact_mod_cast hmin r N hdisp
    have hnum_le : (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n ≤
        ((t n : ℝ) - 1) * n * Real.logb 2 n - 6 * t n * n - t n * Real.logb 2 (t n) := by
      have h1 : (c * Real.logb 2 n - 2) * n * Real.logb 2 n ≤
          ((t n : ℝ) - 1) * n * Real.logb 2 n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (by linarith)
      have h2 : 6 * (t n : ℝ) * n ≤ 6 * c * n * Real.logb 2 n := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; nlinarith
      dsimp only [numErr]; linarith
    have hden_le : Real.logb 2 n + t n + Real.logb 2 (t n) ≤
        (c + 1) * Real.logb 2 n + denErr n := by dsimp only [denErr]; linarith
    have hlogt_nn : 0 ≤ Real.logb 2 (t n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    have hden1 : 0 < Real.logb 2 n + t n + Real.logb 2 (t n) := by positivity
    have hden2 : 0 < (c + 1) * Real.logb 2 n + denErr n := lt_of_lt_of_le hden1 hden_le
    by_cases hnum_pos : 0 ≤ (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n
    · have := div_le_div_of_nonneg_left hnum_pos hden1 hden_le
      have := div_le_div_of_nonneg_right hnum_le hden1.le; linarith [hrb, hle_r]
    · exact (div_neg_of_neg_of_pos (lt_of_not_ge hnum_pos) hden2).trans_le (Nat.cast_nonneg r)
  refine ⟨⟨numErr, denErr, hnum_O, hden_o, hquot⟩, ?_, ?_⟩
  · intro ε hε; let δ : ℝ := ε * (c + 1) / 2; have hδ : 0 < δ := by positivity
    obtain ⟨C₀, hC_bd⟩ := hnum_O.bound; let C : ℝ := max C₀ 0
    have hC_bd' : ∀ᶠ n in atTop, ‖numErr n‖ ≤ C * ‖(n : ℝ) * Real.logb 2 n‖ :=
      hC_bd.mono fun _ hn ↦ hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    filter_upwards [hquot, hC_bd', hden_o.bound hδ,
      tendsto_logb2_atTop.eventually_ge_atTop (max 1 (max ((1 + C) / δ) ((1 + C) / c))), ht_ge1]
      with n ⟨S, hS, hS_disp⟩ hnum_bd hden_bd hlog_big ht1
    refine ⟨S, hS, fun r N hdisp ↦ ?_⟩
    have hlog1 : 1 ≤ Real.logb 2 n := (le_max_left _ _).trans hlog_big
    have hCδ : 1 + C ≤ δ * Real.logb 2 n :=
      (div_le_iff₀' hδ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hlog_big))
    have hCc : 1 + C ≤ c * Real.logb 2 n :=
      (div_le_iff₀' hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_big))
    have hden_nn : 0 ≤ denErr n := Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    rw [Real.norm_of_nonneg hden_nn, Real.norm_of_nonneg (by linarith)] at hden_bd
    have hden_pos : 0 < (c + 1) * Real.logb 2 n + denErr n := by positivity
    have hnum_le : numErr n ≤ C * ((n : ℝ) * Real.logb 2 n) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))] at hnum_bd
      exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hnum_bd)
    have hlhs_le : (c / (c + 1) - ε) * n * Real.logb 2 n ≤
        ((c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n) /
          ((c + 1) * Real.logb 2 n + denErr n) := by
      rw [le_div_iff₀ hden_pos]
      by_cases hneg : c / (c + 1) - ε ≤ 0
      · have h1 : (c / (c + 1) - ε) * (n : ℝ) * Real.logb 2 n *
            ((c + 1) * Real.logb 2 n + denErr n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg
            (Nat.cast_nonneg _)) (by linarith)) hden_pos.le
        have h2 : 0 ≤ (c * Real.logb 2 n - (1 + C)) * (n : ℝ) * Real.logb 2 n :=
          mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
        linarith
      · push Not at hneg
        have hlt1 : c / (c + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hcc : c / (c + 1) * (c + 1) = c := div_mul_cancel₀ c (by linarith)
        have hcoeff : (c / (c + 1) - ε) * (c + 1 + δ) ≤ c - δ := by
          have : (c / (c + 1) - ε) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
          have h2d : ε * (c + 1) = 2 * δ := by dsimp [δ]; ring
          nlinarith
        calc ((c / (c + 1) - ε) * n * Real.logb 2 n) * ((c + 1) * Real.logb 2 n + denErr n)
            ≤ ((c / (c + 1) - ε) * n * Real.logb 2 n) * ((c + 1 + δ) * Real.logb 2 n) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (mul_nonneg hneg.le (Nat.cast_nonneg _)) (by linarith))
          _ = ((c / (c + 1) - ε) * (c + 1 + δ)) * ((n : ℝ) * (Real.logb 2 n) ^ 2) := by ring
          _ ≤ (c - δ) * ((n : ℝ) * (Real.logb 2 n) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (c * Real.logb 2 n - δ * Real.logb 2 n) * (n : ℝ) * Real.logb 2 n := by ring
          _ ≤ (c * Real.logb 2 n - (1 + C)) * (n : ℝ) * Real.logb 2 n := by gcongr
          _ ≤ (c * Real.logb 2 n - 1) * n * Real.logb 2 n - numErr n := by linarith
    exact hlhs_le.trans_lt (hS_disp r N hdisp)
  · have hlim : Tendsto (fun c' : ℝ ↦ 1 / (c' + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have heq : (fun c' : ℝ ↦ c' / (c' + 1)) =ᶠ[atTop] (fun c' : ℝ ↦ 1 - 1 / (c' + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c' hc'; field_simp; ring
    exact Tendsto.congr' heq.symm (by simpa using tendsto_const_nhds.sub hlim)

end LowerBound

end Papers.arxiv_2508_21749
