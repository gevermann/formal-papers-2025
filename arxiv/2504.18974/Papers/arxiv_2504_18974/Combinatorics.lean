module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2504_18974.Shuffle
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Analysis and Multi-Round Strategy Optimality for SONNI

This module proves the combinatorial and probabilistic core of **Theorem 1**
(`theorem:silverplatter`, Section 4.4, `main.tex:516-522`) of Luke Sperling and Sandeep S.
Kulkarni, *SONNI: Secure Oblivious Neural Network Inference* (`arXiv:2504.18974`):

- Exact single-round undetected smuggling probability when tampering with `s` distinct slots out of
  `d + m` total slots (`d` client slots and `m` uniformly shuffled verification slots):
  $$\Pr[T \cap S = \emptyset] = \frac{\binom{d}{s}}{\binom{d+m}{s}}
    = \frac{\binom{d+m-s}{m}}{\binom{d+m}{m}}
    = \prod_{j=0}^{s-1} \frac{d - j}{d + m - j},$$
  connected directly to `TauCeti.Probability.hypergeometricWeight (d + m) m s 0`.
- Step-ratio decay $\frac{d - j}{d + m - j} \le \frac{d}{d + m}$ (with strict inequality for
  $j \ge 1, m > 0$, matching `main.tex:521`), yielding the single-round bound
  $\frac{\binom{d}{s}}{\binom{d+m}{s}} \le \left(\frac{d}{d + m}\right)^s$.
- Exact optimality of stealing one scalar parameter per round over **all** fixed schedules and
  **all** adaptive randomized multi-round strategies: any strategy stealing at least `k` scalar
  parameters across up to `R` independent rounds without hitting a verification slot succeeds with
  probability at most $\left(\frac{d}{d + m}\right)^k$, and the 1-slot-per-round strategy achieves
  equality $\left(\frac{d}{d + m}\right)^k$ whenever `k ≤ R`.

## Main definitions

- `Papers.arxiv_2504_18974.oneRoundSuccessProb`: exact single-round undetected probability
  `(d.choose s : ℝ) / ((d + m).choose s : ℝ)`.
- `Papers.arxiv_2504_18974.AdaptiveSmugglingStrategy`: general adaptive randomized multi-round
  slot-selection strategy for a colluding server.
- `Papers.arxiv_2504_18974.adaptiveSmugglingGame`: multi-round ideal-FHE/ideal-hash smuggling
  game (`Cslib.Crypto.Game`).
- `Papers.arxiv_2504_18974.singleSlotStrategy`: the optimal 1-parameter-per-round strategy.

## Main results

- `Papers.arxiv_2504_18974.prob_disjoint_uniformCheckSubset`: exact probability under
  `uniformCheckSubset d m` that a tampered set `T` misses all `m` verification slots.
- `Papers.arxiv_2504_18974.oneRoundSuccessProb_eq_hypergeometricWeight`: exact equivalence with
  `TauCeti.Probability.hypergeometricWeight (d + m) m s 0`.
- `Papers.arxiv_2504_18974.second_slot_ratio_lt`: strict decay
  `(d - 1) / (d + m - 1) < d / (d + m)`.
- `Papers.arxiv_2504_18974.oneRoundSuccessProb_le_pow`: single-round bound `≤ (d / (d + m)) ^ s`.
- `Papers.arxiv_2504_18974.multiRound_fixed_le_pow`: fixed-schedule multi-round optimality.
- `Papers.arxiv_2504_18974.adaptiveSmugglingGame_succProbability_le`: full adaptive randomized
  multi-round upper bound `≤ (d / (d + m)) ^ k`.
- `Papers.arxiv_2504_18974.singleSlotStrategy_succProbability_eq`: exact tightness
  `= (d / (d + m)) ^ k`.
-/

public section

namespace Papers.arxiv_2504_18974

open Cslib.Crypto
open Cslib.Probability

/-! ### Exact Single-Round Probability and Hypergeometric Equivalence -/

/-- Exact single-round probability that tampering with `s` distinct slots out of `d + m` slots
avoids all `m` uniformly random verification slots: `C(d, s) / C(d + m, s)`. -/
noncomputable def oneRoundSuccessProb (d m s : ℕ) : ℝ :=
  (d.choose s : ℝ) / ((d + m).choose s : ℝ)

@[simp]
theorem oneRoundSuccessProb_zero (d m : ℕ) : oneRoundSuccessProb d m 0 = 1 := by
  simp [oneRoundSuccessProb]

/-- Single-slot tampering succeeds with probability `d / (d + m)` (`main.tex:521`). -/
theorem oneRoundSuccessProb_one (d m : ℕ) :
    oneRoundSuccessProb d m 1 = (d : ℝ) / (d + m : ℝ) := by
  simp [oneRoundSuccessProb]

/-- Tampering with more than `d` slots in a single round always hits a verification slot. -/
theorem oneRoundSuccessProb_of_gt {d m s : ℕ} (h : d < s) :
    oneRoundSuccessProb d m s = 0 := by
  simp [oneRoundSuccessProb, Nat.choose_eq_zero_of_lt h]

/-- Nonnegativity of `oneRoundSuccessProb`. -/
theorem oneRoundSuccessProb_nonneg (d m s : ℕ) : 0 ≤ oneRoundSuccessProb d m s := by
  unfold oneRoundSuccessProb
  positivity

/-- Symmetry identity: `C(d + m - s, m) / C(d + m, m) = C(d, s) / C(d + m, s)` for all
`s ≤ d + m`. -/
theorem choose_sub_div_choose_eq {d m s : ℕ} (hs_tot : s ≤ d + m) :
    ((d + m - s).choose m : ℝ) / ((d + m).choose m : ℝ) = oneRoundSuccessProb d m s := by
  unfold oneRoundSuccessProb
  by_cases hsd : s ≤ d
  · have hm_pos : (0 : ℝ) < ((d + m).choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m d))
    have hs_pos : (0 : ℝ) < ((d + m).choose s : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hs_tot)
    rw [div_eq_div_iff hm_pos.ne' hs_pos.ne']
    norm_cast
    have hmul := Nat.choose_mul (n := d + m) (k := d) (s := s) hsd
    have hsym1 : (d + m).choose d = (d + m).choose m := by
      have := Nat.choose_symm_add (a := d) (b := m)
      simpa [add_comm] using this
    have hsym2 : (d + m - s).choose (d - s) = (d + m - s).choose m := by
      have hsub : d + m - s = (d - s) + m := by omega
      rw [hsub]
      have := Nat.choose_symm_add (a := d - s) (b := m)
      simpa [add_comm] using this
    rw [hsym1, hsym2] at hmul
    linarith
  · have hlt_d : d < s := Nat.lt_of_not_ge hsd
    have hlt_m : d + m - s < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt_m, Nat.choose_eq_zero_of_lt hlt_d]
    simp

/-- Exact count of `m`-element verification slot subsets disjoint from a fixed tampered set `T`. -/
theorem card_disjoint_checkSubset {d m : ℕ} (T : Finset (Fin (d + m))) :
    (Finset.univ.filter (fun S : CheckSubset d m ↦ Disjoint T S.1)).card =
      (d + m - T.card).choose m := by
  let e : {S : CheckSubset d m // Disjoint T S.1} ≃
      Finset.powersetCard m (Tᶜ : Finset (Fin (d + m))) :=
    { toFun := fun ⟨S, hdisj⟩ ↦
        ⟨S.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj, S.2⟩⟩
      invFun := fun ⟨U, hU⟩ ↦
        ⟨⟨U, (Finset.mem_powersetCard.mp hU).2⟩,
          Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powersetCard.mp hU).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun S : CheckSubset d m ↦ Disjoint T S.1)).card =
      Fintype.card {S : CheckSubset d m // Disjoint T S.1} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin]

/-- Exact probability under `uniformCheckSubset d m` that tampering with a fixed slot subset `T`
misses all `m` verification slots. -/
theorem prob_disjoint_uniformCheckSubset {d m : ℕ} (T : Finset (Fin (d + m))) :
    ((uniformCheckSubset d m).toOuterMeasure {S : CheckSubset d m | Disjoint T S.1}).toReal =
      oneRoundSuccessProb d m T.card := by
  have hle : T.card ≤ d + m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ T
  rw [uniformCheckSubset_toOuterMeasure_toReal, ← choose_sub_div_choose_eq hle]
  congr 1
  exact congrArg Nat.cast (card_disjoint_checkSubset T)

/-- Direct connection to `TauCeti.Probability.hypergeometricWeight`: the single-round undetected
smuggling probability equals the hypergeometric probability of drawing `0` verification slots
among `s` tampered slots from a population of `d + m` slots containing `m` verification slots. -/
theorem oneRoundSuccessProb_eq_hypergeometricWeight {d m s : ℕ} :
    (TauCeti.Probability.hypergeometricWeight (d + m) m s 0).toReal =
      oneRoundSuccessProb d m s := by
  rw [TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le s)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, oneRoundSuccessProb]

/-! ### Descending-Product Representation and Step-Ratio Decay -/

/-- Descending-product representation of the single-round probability (`main.tex:521`):
`C(d, s) / C(d + m, s) = ∏ j < s, (d - j) / (d + m - j)` for `s ≤ d`. -/
theorem oneRoundSuccessProb_eq_prod {d m s : ℕ} (hs : s ≤ d) :
    oneRoundSuccessProb d m s =
      ∏ j ∈ Finset.range s, ((d - j : ℕ) : ℝ) / ((d + m - j : ℕ) : ℝ) := by
  induction s with
  | zero =>
    simp [oneRoundSuccessProb]
  | succ k ih =>
    have hk : k ≤ d := Nat.le_of_succ_le hs
    rw [Finset.prod_range_succ, ← ih hk]
    unfold oneRoundSuccessProb
    have hd_succ : ((d.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((d.choose k : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq d k
    have hdm_succ : (((d + m).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (((d + m).choose k : ℕ) : ℝ) * ((d + m - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (d + m) k
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hck_ne : (((d + m).choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hck1_ne : (((d + m).choose (k + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsub_ne : ((d + m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_div_comm, div_eq_div_iff hck1_ne (mul_ne_zero hck_ne hsub_ne)]
    have hmul :
        ((d.choose (k + 1) : ℝ) * (((d + m).choose k : ℝ) * ((d + m - k : ℕ) : ℝ))) *
            ((k + 1 : ℕ) : ℝ) =
          (((d.choose k : ℝ) * ((d - k : ℕ) : ℝ)) * ((d + m).choose (k + 1) : ℝ)) *
            ((k + 1 : ℕ) : ℝ) := by
      calc
        ((d.choose (k + 1) : ℝ) * (((d + m).choose k : ℝ) * ((d + m - k : ℕ) : ℝ))) *
            ((k + 1 : ℕ) : ℝ)
          = ((d.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (((d + m).choose k : ℝ) * ((d + m - k : ℕ) : ℝ)) := by ring
        _ = ((d.choose k : ℝ) * ((d - k : ℕ) : ℝ)) *
              (((d + m).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by rw [hd_succ, hdm_succ]
        _ = (((d.choose k : ℝ) * ((d - k : ℕ) : ℝ)) * ((d + m).choose (k + 1) : ℝ)) *
              ((k + 1 : ℕ) : ℝ) := by ring
    exact mul_right_cancel₀ hk1_ne hmul

/-- Each subsequent slot stolen in the same ciphertext has conditional survival probability at most
`d / (d + m)`. -/
theorem step_ratio_le {d m j : ℕ} (hj : j ≤ d) (hpos : 0 < d + m) :
    ((d - j : ℕ) : ℝ) / ((d + m - j : ℕ) : ℝ) ≤ (d : ℝ) / (d + m : ℝ) := by
  by_cases hjd : j = d
  · subst hjd
    simp only [Nat.sub_self, Nat.cast_zero, zero_div]
    positivity
  · have hden1 : (0 : ℝ) < ((d + m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden2 : (0 : ℝ) < (d + m : ℝ) := by exact_mod_cast hpos
    rw [div_le_div_iff₀ hden1 hden2]
    have hcast1 : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj
    have hcast2 : ((d + m - j : ℕ) : ℝ) = (d : ℝ) + (m : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hcast1, hcast2]
    have hjm : (0 : ℝ) ≤ (j : ℝ) * (m : ℝ) := by positivity
    nlinarith

/-- Strict decay for every additional slot stolen in the same ciphertext when `m > 0`
(`main.tex:521`). -/
theorem step_ratio_lt {d m j : ℕ} (hj_pos : 0 < j) (hj : j ≤ d) (hm : 0 < m) :
    ((d - j : ℕ) : ℝ) / ((d + m - j : ℕ) : ℝ) < (d : ℝ) / (d + m : ℝ) := by
  have hden1 : (0 : ℝ) < ((d + m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden2 : (0 : ℝ) < (d + m : ℝ) := by exact_mod_cast (show 0 < d + m by omega)
  rw [div_lt_div_iff₀ hden1 hden2]
  have hcast1 : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj
  have hcast2 : ((d + m - j : ℕ) : ℝ) = (d : ℝ) + (m : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  rw [hcast1, hcast2]
  have hjm : (0 : ℝ) < (j : ℝ) * (m : ℝ) := by positivity
  nlinarith

/-- Exact inequality cited in the proof of Theorem 1 (`main.tex:521`): stealing a second value in
the same ciphertext has conditional probability `(d - 1) / (d + m - 1) < d / (d + m)`. -/
theorem second_slot_ratio_lt {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ((d - 1 : ℕ) : ℝ) / ((d + m - 1 : ℕ) : ℝ) < (d : ℝ) / (d + m : ℝ) :=
  step_ratio_lt Nat.zero_lt_one hd hm

/-- Single-round upper bound: tampering with `s` slots in one round succeeds with probability at
most `(d / (d + m)) ^ s`. -/
theorem oneRoundSuccessProb_le_pow {d m : ℕ} (s : ℕ) (hpos : 0 < d + m) :
    oneRoundSuccessProb d m s ≤ ((d : ℝ) / (d + m : ℝ)) ^ s := by
  by_cases hs : s ≤ d
  · rw [oneRoundSuccessProb_eq_prod hs]
    have hconst : ((d : ℝ) / (d + m : ℝ)) ^ s =
        ∏ _j ∈ Finset.range s, ((d : ℝ) / (d + m : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
    exact step_ratio_le (le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hs) hpos
  · rw [oneRoundSuccessProb_of_gt (Nat.lt_of_not_ge hs)]
    positivity

/-- Strict single-round suboptimality: stealing `s ≥ 2` slots in a single ciphertext has strictly
lower success probability than stealing `s` parameters across `s` independent rounds whenever
`s ≤ d` and `0 < m`. -/
theorem oneRoundSuccessProb_lt_pow {d m s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ d) (hm : 0 < m) :
    oneRoundSuccessProb d m s < ((d : ℝ) / (d + m : ℝ)) ^ s := by
  have hpos : 0 < d + m := by omega
  rw [oneRoundSuccessProb_eq_prod hsd]
  have hconst : ((d : ℝ) / (d + m : ℝ)) ^ s =
      ∏ _j ∈ Finset.range s, ((d : ℝ) / (d + m : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  have hsplit : Finset.range s = insert 1 ((Finset.range s).erase 1) := by
    symm
    exact Finset.insert_erase (Finset.mem_range.mpr (by omega))
  rw [hsplit, Finset.prod_insert (Finset.notMem_erase 1 _),
    Finset.prod_insert (Finset.notMem_erase 1 _)]
  have hlt1 : ((d - 1 : ℕ) : ℝ) / ((d + m - 1 : ℕ) : ℝ) < (d : ℝ) / (d + m : ℝ) :=
    second_slot_ratio_lt (by omega) hm
  have hrest_le :
      ∏ j ∈ (Finset.range s).erase 1, ((d - j : ℕ) : ℝ) / ((d + m - j : ℕ) : ℝ) ≤
        ∏ _j ∈ (Finset.range s).erase 1, ((d : ℝ) / (d + m : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
    have hjlt : j < s := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    exact step_ratio_le (le_trans hjlt.le hsd) hpos
  have hrest_pos :
      0 < ∏ _j ∈ (Finset.range s).erase 1, ((d : ℝ) / (d + m : ℝ)) := by
    refine Finset.prod_pos (fun _ _ ↦ ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdm_pos : (0 : ℝ) < (d + m : ℝ) := by exact_mod_cast hpos
    exact div_pos hd_pos hdm_pos
  have h1_nonneg : 0 ≤ ((d - 1 : ℕ) : ℝ) / ((d + m - 1 : ℕ) : ℝ) := by positivity
  calc
    (((d - 1 : ℕ) : ℝ) / ((d + m - 1 : ℕ) : ℝ)) *
        ∏ j ∈ (Finset.range s).erase 1, ((d - j : ℕ) : ℝ) / ((d + m - j : ℕ) : ℝ)
      ≤ (((d - 1 : ℕ) : ℝ) / ((d + m - 1 : ℕ) : ℝ)) *
          ∏ _j ∈ (Finset.range s).erase 1, ((d : ℝ) / (d + m : ℝ)) :=
        mul_le_mul_of_nonneg_left hrest_le h1_nonneg
    _ < ((d : ℝ) / (d + m : ℝ)) *
          ∏ _j ∈ (Finset.range s).erase 1, ((d : ℝ) / (d + m : ℝ)) :=
        mul_lt_mul_of_pos_right hlt1 hrest_pos

/-! ### Fixed-Schedule Multi-Round Optimality -/

/-- **Fixed-schedule multi-round optimality**: for any sequence of per-round tampering counts
`sched : List ℕ` stealing at least `k` parameters in total (`k ≤ sched.sum`), the product of
independent single-round survival probabilities is at most `(d / (d + m)) ^ k`. -/
theorem multiRound_fixed_le_pow {d m k : ℕ} (sched : List ℕ) (hsum : k ≤ sched.sum)
    (hpos : 0 < d + m) :
    (sched.map (oneRoundSuccessProb d m)).prod ≤ ((d : ℝ) / (d + m : ℝ)) ^ k := by
  have hp_nonneg : (0 : ℝ) ≤ (d : ℝ) / (d + m : ℝ) := by positivity
  have hp_le_one : (d : ℝ) / (d + m : ℝ) ≤ 1 := by
    have hdm_pos : (0 : ℝ) < (d + m : ℝ) := by exact_mod_cast hpos
    rw [div_le_one hdm_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hprod : (sched.map (oneRoundSuccessProb d m)).prod ≤
      ((d : ℝ) / (d + m : ℝ)) ^ sched.sum := by
    clear hsum
    induction sched with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact mul_le_mul (oneRoundSuccessProb_le_pow s hpos) ih
        (List.prod_nonneg (by
          intro r hr
          rw [List.mem_map] at hr
          rcases hr with ⟨t, _, rfl⟩
          exact oneRoundSuccessProb_nonneg d m t))
        (pow_nonneg hp_nonneg s)
  exact le_trans hprod (pow_le_pow_of_le_one hp_nonneg hp_le_one hsum)

/-- Stealing exactly `1` parameter per round for `k` rounds achieves exact survival probability
`(d / (d + m)) ^ k`. -/
theorem multiRound_singleSlot_eq_pow (d m k : ℕ) :
    ((List.replicate k 1).map (oneRoundSuccessProb d m)).prod =
      ((d : ℝ) / (d + m : ℝ)) ^ k := by
  simp [oneRoundSuccessProb_one]

/-! ### Adaptive Randomized Multi-Round Optimality -/

/-- A general adaptive, randomized multi-round slot-smuggling strategy with internal state `State`.
In each round, given the current state, `choose` samples a tampered slot subset `T` together with a
state-update function `next` (which may even inspect the round's secret verification subset `S`
after surviving the round). -/
structure AdaptiveSmugglingStrategy (d m : ℕ) (State : Type*) where
  /-- Randomized choice of tampered slot subset `T` and post-round state transition. -/
  choose : State → PMF (Finset (Fin (d + m)) × (CheckSubset d m → State))

/-- Multi-round ideal-FHE/ideal-hash Silver Platter smuggling game (`Cslib.Crypto.Game`):
with at most `rounds` remaining transactions and `rem` remaining scalar parameters needed, the
adversary wins (`true`) as soon as `rem = 0`, loses (`false`) if it runs out of rounds or if any
tampered slot intersects the freshly sampled uniform verification subset `S`. -/
noncomputable def adaptiveSmugglingGame (d m : ℕ) {State : Type*}
    (strat : AdaptiveSmugglingStrategy d m State) : ℕ → ℕ → State → Game
  | _, 0, _ => PMF.pure true
  | 0, _ + 1, _ => PMF.pure false
  | rounds + 1, rem + 1, st =>
      (strat.choose st).bind fun act ↦
        (uniformCheckSubset d m).bind fun S ↦
          if Disjoint act.1 S.1 then
            adaptiveSmugglingGame d m strat rounds (rem + 1 - act.1.card) (act.2 S)
          else
            PMF.pure false

@[simp]
theorem adaptiveSmugglingGame_zero_rem (d m : ℕ) {State : Type*}
    (strat : AdaptiveSmugglingStrategy d m State) (rounds : ℕ) (st : State) :
    adaptiveSmugglingGame d m strat rounds 0 st = PMF.pure true := by
  cases rounds <;> rfl

@[simp]
theorem adaptiveSmugglingGame_zero_rounds (d m : ℕ) {State : Type*}
    (strat : AdaptiveSmugglingStrategy d m State) (rem : ℕ) (st : State) :
    adaptiveSmugglingGame d m strat 0 (rem + 1) st = PMF.pure false := by
  rfl

/-- Unfolding equation for one active round of `adaptiveSmugglingGame`. -/
theorem adaptiveSmugglingGame_succ_succ (d m : ℕ) {State : Type*}
    (strat : AdaptiveSmugglingStrategy d m State) (rounds rem : ℕ) (st : State) :
    adaptiveSmugglingGame d m strat (rounds + 1) (rem + 1) st =
      (strat.choose st).bind fun act ↦
        (uniformCheckSubset d m).bind fun S ↦
          if Disjoint act.1 S.1 then
            adaptiveSmugglingGame d m strat rounds (rem + 1 - act.1.card) (act.2 S)
          else
            PMF.pure false := by
  rfl

/-- **Adaptive Multi-Round Optimality (Theorem 1 Combinatorial Core, `main.tex:521`)**:
For **any** adaptive randomized multi-round strategy `strat`, any horizon `rounds`, and any target
number `k` of stolen parameters (with `0 < d + m`), the probability of stealing at least `k`
scalar parameters without ever hitting a verification slot is at most `(d / (d + m)) ^ k`. -/
theorem adaptiveSmugglingGame_succProbability_le {d m : ℕ} (hpos : 0 < d + m) {State : Type*}
    (strat : AdaptiveSmugglingStrategy d m State) (rounds k : ℕ) (st : State) :
    (Game.succProbability (adaptiveSmugglingGame d m strat rounds k st) : ℝ) ≤
      ((d : ℝ) / (d + m : ℝ)) ^ k := by
  have hp_nonneg : (0 : ℝ) ≤ (d : ℝ) / (d + m : ℝ) := by positivity
  have hp_le_one : (d : ℝ) / (d + m : ℝ) ≤ 1 := by
    have hdm_pos : (0 : ℝ) < (d + m : ℝ) := by exact_mod_cast hpos
    rw [div_le_one hdm_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  induction rounds generalizing k st with
  | zero =>
    cases k with
    | zero =>
      simp [adaptiveSmugglingGame, Game.coe_succProbability]
    | succ k' =>
      simp only [adaptiveSmugglingGame, Game.coe_succProbability, PMF.pure_apply]
      simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
      positivity
  | succ r ih =>
    cases k with
    | zero =>
      simp [adaptiveSmugglingGame, Game.coe_succProbability]
    | succ k' =>
      let target : ℝ := ((d : ℝ) / (d + m : ℝ)) ^ (k' + 1)
      have htarget_nonneg : 0 ≤ target := by positivity
      have hstep :
          (adaptiveSmugglingGame d m strat (r + 1) (k' + 1) st) true ≤ ENNReal.ofReal target := by
        simp only [adaptiveSmugglingGame]
        refine Cslib.Probability.PMF.bind_apply_le_on_support (strat.choose st) (fun act _ ↦ ?_)
        let rem' := k' + 1 - act.1.card
        let bound : ℝ := ((d : ℝ) / (d + m : ℝ)) ^ rem'
        have hbound_nonneg : 0 ≤ bound := by positivity
        have hinner :
            ((uniformCheckSubset d m).bind fun S ↦
              if Disjoint act.1 S.1 then
                adaptiveSmugglingGame d m strat r rem' (act.2 S)
              else
                PMF.pure false) true ≤
            ((uniformCheckSubset d m).toOuterMeasure {S : CheckSubset d m | Disjoint act.1 S.1}) *
              ENNReal.ofReal bound := by
          rw [PMF.bind_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            ← ENNReal.tsum_mul_right]
          refine tsum_le_tsum (fun S ↦ ?_)
          by_cases hdisj : Disjoint act.1 S.1
          · simp only [hdisj, ↓reduceIte, Set.indicator_of_mem (show S ∈ {S : CheckSubset d m |
              Disjoint act.1 S.1} from hdisj), Pi.one_apply, mul_one]
            have hih_real := ih rem' (act.2 S)
            have hih_enn :
                (adaptiveSmugglingGame d m strat r rem' (act.2 S)) true ≤ ENNReal.ofReal bound := by
              rw [Game.coe_succProbability] at hih_real
              have hne_top : (adaptiveSmugglingGame d m strat r rem' (act.2 S)) true ≠ ⊤ :=
                ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
              exact (ENNReal.le_ofReal_iff_toReal_le hne_top hbound_nonneg).mpr hih_real
            exact mul_le_mul_right hih_enn _
          · simp only [hdisj, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, zero_le]
        have hmul_le :
            ((uniformCheckSubset d m).toOuterMeasure {S : CheckSubset d m | Disjoint act.1 S.1}) *
              ENNReal.ofReal bound ≤ ENNReal.ofReal target := by
          have hmeas_ne_top :
              (uniformCheckSubset d m).toOuterMeasure {S : CheckSubset d m | Disjoint act.1 S.1} ≠
                ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
          have hreal_bound :
              ((uniformCheckSubset d m).toOuterMeasure
                {S : CheckSubset d m | Disjoint act.1 S.1}).toReal * bound ≤ target := by
            rw [prob_disjoint_uniformCheckSubset]
            have h1 := oneRoundSuccessProb_le_pow (d := d) (m := m) act.1.card hpos
            have h2 :
                ((d : ℝ) / (d + m : ℝ)) ^ act.1.card * ((d : ℝ) / (d + m : ℝ)) ^ rem' ≤ target := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one hp_nonneg hp_le_one (by omega)
            exact le_trans (mul_le_mul_of_nonneg_right h1 hbound_nonneg) h2
          have hprod_eq :
              ((uniformCheckSubset d m).toOuterMeasure
                  {S : CheckSubset d m | Disjoint act.1 S.1}) * ENNReal.ofReal bound =
                ENNReal.ofReal
                  (((uniformCheckSubset d m).toOuterMeasure
                    {S : CheckSubset d m | Disjoint act.1 S.1}).toReal * bound) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hmeas_ne_top]
          rw [hprod_eq]
          exact ENNReal.ofReal_le_ofReal hreal_bound
        exact le_trans hinner hmul_le
      rw [Game.coe_succProbability]
      have hne_top :
          (adaptiveSmugglingGame d m strat (r + 1) (k' + 1) st) true ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
      exact (ENNReal.le_ofReal_iff_toReal_le hne_top htarget_nonneg).mp hstep

/-- The canonical 1-parameter-per-round strategy (`main.tex:521`): in every round, tamper with a
single fixed slot `{⟨0, hpos⟩}`. -/
noncomputable def singleSlotStrategy (d m : ℕ) (hpos : 0 < d + m) :
    AdaptiveSmugglingStrategy d m Unit where
  choose _ := PMF.pure ({⟨0, hpos⟩}, fun _ ↦ ())

@[simp]
theorem singleSlotStrategy_choose (d m : ℕ) (hpos : 0 < d + m) (u : Unit) :
    (singleSlotStrategy d m hpos).choose u = PMF.pure ({⟨0, hpos⟩}, fun _ ↦ ()) := by
  rfl

/-- **Exact Tightness of the 1-Parameter-Per-Round Strategy (`main.tex:521`)**: whenever
`k ≤ rounds` and `0 < d + m`, `singleSlotStrategy` achieves survival probability equal to
`(d / (d + m)) ^ k`. -/
theorem singleSlotStrategy_succProbability_eq {d m : ℕ} (hpos : 0 < d + m) (rounds k : ℕ)
    (hk : k ≤ rounds) :
    (Game.succProbability (adaptiveSmugglingGame d m (singleSlotStrategy d m hpos) rounds k ()) :
        ℝ) = ((d : ℝ) / (d + m : ℝ)) ^ k := by
  induction k generalizing rounds with
  | zero =>
    simp [Game.coe_succProbability]
  | succ k' ih =>
    cases rounds with
    | zero => omega
    | succ r =>
      have hkr : k' ≤ r := Nat.le_of_succ_le_succ hk
      have hsub : k' + 1 - ({⟨0, hpos⟩} : Finset (Fin (d + m))).card = k' := by simp
      have hgame_apply :
          (adaptiveSmugglingGame d m (singleSlotStrategy d m hpos) (r + 1) (k' + 1) ()) true =
            ((uniformCheckSubset d m).toOuterMeasure
              {S : CheckSubset d m | Disjoint ({⟨0, hpos⟩} : Finset (Fin (d + m))) S.1}) *
              (adaptiveSmugglingGame d m (singleSlotStrategy d m hpos) r k' ()) true := by
        simp only [adaptiveSmugglingGame, singleSlotStrategy, PMF.pure_bind, hsub]
        rw [PMF.bind_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          ← ENNReal.tsum_mul_right]
        congr 1
        funext S
        by_cases hmem : (⟨0, hpos⟩ : Fin (d + m)) ∈ S.1
        · simp [hmem]
        · simp [hmem]
      rw [Game.coe_succProbability, hgame_apply, ENNReal.toReal_mul,
        prob_disjoint_uniformCheckSubset, Finset.card_singleton, oneRoundSuccessProb_one,
        ← Game.coe_succProbability, ih r hkr, pow_succ']

end Papers.arxiv_2504_18974
