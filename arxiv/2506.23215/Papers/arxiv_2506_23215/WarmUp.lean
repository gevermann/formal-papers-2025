module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2506_23215.BasicTools
public import Papers.arxiv_2506_23215.ForestUtils
public import Papers.arxiv_2506_23215.MainScheme
public import Papers.arxiv_2506_23215.SubsetLabels

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Warm-Up Recursive Scheme with `Õ(|U|^{1 - 1 / 2^{f - 1}})`-Bit Labels

This module formalizes Appendix A (`sect:warm-up`, `main.tex:696-765`) of `arXiv:2506.23215`:
1. The tree high-degree fact (`main.tex:703-706`), restated in real-division form from
   `ForestUtils.tree_high_degree_count_mul_le`.
2. The recursive degree-classification labeling scheme (`alg : simple label`, `main.tex:725-738`)
   with its two-case query algorithm (`one-high-deg` and `all-low-deg`, `main.tex:747-765`),
   hardened with a 1-bit single-fault cut flag and an `O(k log n)`-bit `∅`-separation label so
   that it works unconditionally on all (possibly disconnected) graphs and recursive subgraphs
   `G - D`.
3. Solution of the square-root label-length recurrence (`main.tex:741-745`) yielding
   `O(|U|^{1 - 1 / 2^{f - 1}} · (st.maxLen + stAux.maxLen + f log n))` bits with a universal
   constant independent of `f`, `n`, and `|U|`.

## Main definitions

- `warmUpBound`: explicit recursive bit-length upper bound `b_k` (`main.tex:742-745`).
- `warmUpLabel`: recursive vertex label `L_k(x, G - D)` (`alg : simple label`, `main.tex:725-738`).
- `warmUpQuery`: recursive two-case query decoder (`main.tex:747-765`).

## Main results

- `appendix_tree_high_degree_fact`: real-division form of the Appendix A Fact (`main.tex:703-706`).
- `warmUpBound_le`: recurrence solution `b_k ≤ 5290000 · |U|^{1 - 1 / 2^{k - 1}} · W`.
- `thm_warmUp_steiner_labels`: full Appendix A warm-up `f`-FT Steiner connectivity labeling scheme
  of `O(|U|^{1 - 1 / 2^{f - 1}} · (st.maxLen + stAux.maxLen + f log n))` bits.
- `witness_warmUp_cycle5`: unconditional non-vacuity witness instantiating
  `thm_warmUp_steiner_labels` on `cycleGraph 5`.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

/-! ### Appendix A Tree High-Degree Fact (`main.tex:703-706`) -/

section TreeFact

/-- Appendix A Fact (`main.tex:703-706`): for `r ≥ 3`, any tree `T` on at least `2` vertices with
`ℓ` leaves has at most `(ℓ - 2) / (r - 2)` vertices of degree at least `r`. -/
theorem appendix_tree_high_degree_fact {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    {r : ℕ} (hr : 3 ≤ r) :
    ((Finset.univ.filter fun v : V ↦ r ≤ T.degree v).card : ℝ) ≤
      (((Finset.univ.filter fun v : V ↦ T.degree v = 1).card : ℝ) - 2) / ((r : ℝ) - 2) := by
  classical
  have hmul := tree_high_degree_count_mul_le T hT hcard hr
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmul_r : ((r - 2 : ℕ) : ℝ) *
      ((Finset.univ.filter fun v : V ↦ r ≤ T.degree v).card : ℝ) + 2 ≤
      ((Finset.univ.filter fun v : V ↦ T.degree v = 1).card : ℝ) := by
    exact_mod_cast hmul
  rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at hmul_r
  rw [le_div_iff₀ hr2_pos]
  linarith

end TreeFact

/-! ### Recursive Length Bound and Threshold (`main.tex:741-745`) -/

section WarmUpRecurrence

/-- Base word size `W = Mst + Mtr + f * (Nat.log 2 n + 1) + 1`. -/
def warmUpWord (n f Mst Mtr : ℕ) : ℕ :=
  Mst + Mtr + f * (Nat.log 2 n + 1) + 1

/-- Degree threshold `r = ⌈√(Bprev * uCard / W)⌉ + 2` balancing the low-degree and recursive
high-degree terms (`main.tex:743-744`). -/
noncomputable def warmUpThreshold (uCard Bprev W : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt ((Bprev : ℝ) * (uCard : ℝ) / (W : ℝ))) + 2

/-- Recursive bit-length upper bound `b_k` (`main.tex:742-745`) for depth `k` on graphs of size
`n`, terminal count `uCard`, top-level fault bound `f`, and `s`-`t` / terminal-reach label lengths
`Mst`, `Mtr`. -/
noncomputable def warmUpBound (n uCard f Mst Mtr : ℕ) : ℕ → ℕ
  | 0 => 80 * warmUpWord n f Mst Mtr
  | 1 => 80 * warmUpWord n f Mst Mtr
  | k + 2 =>
    let W := warmUpWord n f Mst Mtr
    let Bprev := warmUpBound n uCard f Mst Mtr (k + 1)
    let r := warmUpThreshold uCard Bprev W
    let bMax := uCard / (r - 2)
    let Mstar := ellStarMaxLen n Mst Mtr
    let Msub := 5 + 2 * Nat.log 2 (3 * (k + 2)) + 3 * (k + 2) * (Nat.log 2 n + 6)
    let Mrec := bitWidth n + Bprev + 2 * Nat.log 2 (bitWidth n) + 3
    let p4Bound := 2 * Nat.log 2 bMax + 3 + bMax * (Mrec + 2 * Nat.log 2 Mrec + 3)
    let p5Bound := 1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3)
    let Pmax := max W (max Mstar (max Msub (max p4Bound p5Bound)))
    2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3)

private theorem warmUpWord_le_warmUpBound (n uCard f Mst Mtr : ℕ) :
    ∀ k, warmUpWord n f Mst Mtr ≤ warmUpBound n uCard f Mst Mtr k
  | 0 => by unfold warmUpBound; omega
  | 1 => by unfold warmUpBound; omega
  | k + 2 => by
    unfold warmUpBound
    dsimp only
    have h1 : ∀ a b c : ℕ, a ≤ 2 * Nat.log 2 5 + 3 + 5 * (max a b + 2 * c + 3) := fun a b c ↦ by
      have := le_max_left a b
      omega
    exact h1 _ _ _

/-- Closed-form solution of the square-root recurrence (`main.tex:743-745`): for all `1 ≤ k ≤ f`
and `uCard ≥ 1`, `warmUpBound n uCard f Mst Mtr k ≤ 5290000 * uCard ^ (1 - 1 / 2^(k - 1)) * W`. -/
theorem warmUpBound_le {n uCard f Mst Mtr : ℕ} (hu : 1 ≤ uCard) :
    ∀ k, 1 ≤ k → k ≤ f →
      (warmUpBound n uCard f Mst Mtr k : ℝ) ≤
        5290000 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k - 1)) *
          (warmUpWord n f Mst Mtr : ℝ) := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ _
      unfold warmUpBound
      simp only [Nat.sub_self, pow_zero, div_one, sub_self, Real.rpow_zero, mul_one, Nat.cast_mul,
        Nat.cast_ofNat]
      have hW : (0 : ℝ) ≤ (warmUpWord n f Mst Mtr : ℝ) := by positivity
      linarith
    | succ k =>
      intro _ hkf
      have hk1_ge : 1 ≤ k + 1 := by omega
      have hk1_le : k + 1 ≤ f := by omega
      have hih := ih hk1_ge hk1_le
      set W := warmUpWord n f Mst Mtr
      set Bprev := warmUpBound n uCard f Mst Mtr (k + 1)
      set r := warmUpThreshold uCard Bprev W
      set bMax := uCard / (r - 2)
      set Mstar := ellStarMaxLen n Mst Mtr
      set Msub := 5 + 2 * Nat.log 2 (3 * (k + 2)) + 3 * (k + 2) * (Nat.log 2 n + 6)
      set Mrec := bitWidth n + Bprev + 2 * Nat.log 2 (bitWidth n) + 3
      set p4Bound := 2 * Nat.log 2 bMax + 3 + bMax * (Mrec + 2 * Nat.log 2 Mrec + 3)
      set p5Bound := 1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3)
      set Pmax := max W (max Mstar (max Msub (max p4Bound p5Bound)))
      have hW_ge1 : 1 ≤ W := by unfold W warmUpWord; omega
      have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
      have hW_ge1_r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge1
      have hu_pos : (0 : ℝ) < (uCard : ℝ) := by exact_mod_cast (by omega : 0 < uCard)
      have hu_ge1 : (1 : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast hu
      have hBprev_geW : W ≤ Bprev := warmUpWord_le_warmUpBound n uCard f Mst Mtr (k + 1)
      have hBprev_geW_r : (W : ℝ) ≤ (Bprev : ℝ) := by exact_mod_cast hBprev_geW
      have hBprev_pos : (0 : ℝ) < (Bprev : ℝ) := by linarith
      set S : ℝ := Real.sqrt ((Bprev : ℝ) * (uCard : ℝ) / (W : ℝ))
      have hS_sq : S ^ 2 = (Bprev : ℝ) * (uCard : ℝ) / (W : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hS_ge1 : (1 : ℝ) ≤ S := by
        have h1 : (1 : ℝ) ≤ (Bprev : ℝ) * (uCard : ℝ) / (W : ℝ) := by
          rw [le_div_iff₀ hW_pos]
          nlinarith
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ S := Real.sqrt_le_sqrt h1
      have hS_pos : (0 : ℝ) < S := by linarith
      set SW : ℝ := S * (W : ℝ)
      have hSW_sq : SW ^ 2 = (W : ℝ) * (uCard : ℝ) * (Bprev : ℝ) := by
        simp only [SW, mul_pow, hS_sq]
        field_simp [ne_of_gt hW_pos]
      have hSW_eq_sqrt : SW = Real.sqrt ((W : ℝ) * (uCard : ℝ) * (Bprev : ℝ)) := by
        rw [← hSW_sq, Real.sqrt_sq (by positivity)]
      have hSW_geW : (W : ℝ) ≤ SW := by
        simp only [SW]
        nlinarith
      -- Bounds on `r` and `bMax`.
      have hr_ge : S ≤ ((r - 2 : ℕ) : ℝ) := by
        have hsub : r - 2 = Nat.ceil S := by simp [r, warmUpThreshold, S]
        rw [hsub]
        exact Nat.le_ceil S
      have hr_le : (r : ℝ) ≤ 4 * S := by
        have hlt : (Nat.ceil S : ℝ) < S + 1 := Nat.ceil_lt_add_one (le_of_lt hS_pos)
        have hrc : (r : ℝ) = (Nat.ceil S : ℝ) + 2 := by simp [r, warmUpThreshold, S]
        linarith
      have hbMax_le : (bMax : ℝ) ≤ (uCard : ℝ) / S := by
        have hr2_pos : 0 < r - 2 := by
          have : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := lt_of_lt_of_le hS_pos hr_ge
          exact_mod_cast this
        have hnat : bMax * (r - 2) ≤ uCard := Nat.div_mul_le_self uCard (r - 2)
        have hreal : (bMax : ℝ) * ((r - 2 : ℕ) : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast hnat
        have h1 : (bMax : ℝ) * S ≤ (uCard : ℝ) :=
          (mul_le_mul_of_nonneg_left hr_ge (by positivity)).trans hreal
        exact (le_div_iff₀ hS_pos).mpr h1
      have hbMax_Bprev : (bMax : ℝ) * (Bprev : ℝ) ≤ SW := by
        have h1 : (bMax : ℝ) * (Bprev : ℝ) ≤ ((uCard : ℝ) / S) * (Bprev : ℝ) :=
          mul_le_mul_of_nonneg_right hbMax_le (by positivity)
        have h2 : ((uCard : ℝ) / S) * (Bprev : ℝ) = SW := by
          have hmul : ((uCard : ℝ) / S) * (Bprev : ℝ) * S = SW * S := by
            have hS_ne : S ≠ 0 := ne_of_gt hS_pos
            calc ((uCard : ℝ) / S) * (Bprev : ℝ) * S
                = (uCard : ℝ) * (Bprev : ℝ) := by field_simp [hS_ne]
              _ = S ^ 2 * (W : ℝ) := by
                  rw [hS_sq]
                  field_simp [ne_of_gt hW_pos]
              _ = SW * S := by simp only [SW]; ring
          exact mul_right_cancel₀ (ne_of_gt hS_pos) hmul
        linarith
      -- Linear bounds on `Mstar`, `Msub`, `Mrec`.
      have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
      have hbw_leW : bitWidth n ≤ W := by
        have h1 : bitWidth n ≤ f * (Nat.log 2 n + 1) := by
          rw [hbw]
          exact Nat.le_mul_of_pos_left _ (by omega)
        unfold W warmUpWord
        omega
      have hMstar_le : Mstar ≤ 10 * W := by
        have h1 : Nat.log 2 (bitWidth n) ≤ bitWidth n := log_two_le_self _
        have h2 : Nat.log 2 Mst ≤ Mst := log_two_le_self _
        have h3 : bitWidth n ≤ Mst + Mtr + f * (Nat.log 2 n + 1) + 1 := by
          simpa [W, warmUpWord] using hbw_leW
        unfold Mstar W warmUpWord
        rw [ellStarMaxLen_eq]
        omega
      have hMsub_le : Msub ≤ 30 * W := by
        have h1 : Nat.log 2 (3 * (k + 2)) ≤ 3 * (k + 2) := log_two_le_self _
        have h2 : k + 2 ≤ f := hkf
        have h3 : k + 2 ≤ f * (Nat.log 2 n + 1) :=
          h2.trans (Nat.le_mul_of_pos_right f (by omega))
        have h4 : (k + 2) * (Nat.log 2 n + 1) ≤ f * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_right _ h2
        have h5 : 3 * (k + 2) * (Nat.log 2 n + 6) =
            3 * ((k + 2) * (Nat.log 2 n + 1)) + 15 * (k + 2) := by ring
        unfold Msub W warmUpWord
        omega
      have hMrec_le : Mrec ≤ 7 * Bprev := by
        have h1 : Nat.log 2 (bitWidth n) ≤ bitWidth n := log_two_le_self _
        unfold Mrec
        omega
      have hMstar_r : (Mstar : ℝ) ≤ 10 * (W : ℝ) := by exact_mod_cast hMstar_le
      have hMsub_r : (Msub : ℝ) ≤ 30 * (W : ℝ) := by exact_mod_cast hMsub_le
      have hMrec_r : (Mrec : ℝ) ≤ 7 * (Bprev : ℝ) := by exact_mod_cast hMrec_le
      have hlog_r : ∀ m : ℕ, (Nat.log 2 m : ℝ) ≤ (m : ℝ) := fun m ↦ by
        exact_mod_cast log_two_le_self m
      have hp4_le : (p4Bound : ℝ) ≤ 150 * SW := by
        unfold p4Bound
        push_cast
        have hlb := hlog_r bMax
        have hlm := hlog_r Mrec
        have h1 : (Mrec : ℝ) + 2 * (Nat.log 2 Mrec : ℝ) + 3 ≤ 24 * (Bprev : ℝ) := by linarith
        have h2 : (bMax : ℝ) * ((Mrec : ℝ) + 2 * (Nat.log 2 Mrec : ℝ) + 3) ≤
            (bMax : ℝ) * (24 * (Bprev : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : (bMax : ℝ) ≤ (bMax : ℝ) * (Bprev : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        nlinarith
      have hp5_le : (p5Bound : ℝ) ≤ 150 * SW := by
        unfold p5Bound
        push_cast
        have hlr := hlog_r r
        have hlm := hlog_r Mstar
        have h1 : (Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3 ≤ 33 * (W : ℝ) := by linarith
        have h2 : (r : ℝ) * ((Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3) ≤
            (4 * S) * (33 * (W : ℝ)) :=
          mul_le_mul hr_le h1 (by positivity) (by positivity)
        have h3 : (r : ℝ) ≤ 4 * SW := by
          simp only [SW]
          nlinarith
        simp only [SW] at h2 ⊢
        nlinarith
      have hPmax_le : (Pmax : ℝ) ≤ 150 * SW := by
        simp only [Pmax, Nat.cast_max]
        refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith)
          (max_le hp4_le hp5_le)))
      have houter : (warmUpBound n uCard f Mst Mtr (k + 2) : ℝ) ≤ 15 * (Pmax : ℝ) + 30 := by
        have hdef : warmUpBound n uCard f Mst Mtr (k + 2) =
            2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3) := rfl
        rw [hdef]
        have hlP := log_two_le_self Pmax
        have hl5 := log_two_le_self 5
        have hnat : 2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3) ≤
            15 * Pmax + 30 := by omega
        exact_mod_cast hnat
      have hstep_sqrt : (warmUpBound n uCard f Mst Mtr (k + 2) : ℝ) ≤ 2300 * SW := by
        linarith
      -- Substitute the induction hypothesis into `SW = √(W * uCard * Bprev)`.
      have hSW_bound : SW ≤ 2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ) := by
        rw [hSW_eq_sqrt]
        have hrad : (W : ℝ) * (uCard : ℝ) * (Bprev : ℝ) ≤
            (2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ)) ^ 2 := by
          have hpow_sq : ((uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1))) ^ 2 =
              (uCard : ℝ) * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) := by
            rw [← Real.rpow_natCast ((uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1))) 2,
              ← Real.rpow_mul (le_of_lt hu_pos), ← Real.rpow_one_add' (le_of_lt hu_pos)]
            · congr 1
              rw [Nat.cast_ofNat, pow_succ]
              have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [h2k]
              ring
            · have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_two_pow
              have hinv : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2k
              linarith
          have hmul_ih : (W : ℝ) * (uCard : ℝ) * (Bprev : ℝ) ≤
              (W : ℝ) * (uCard : ℝ) *
                (5290000 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) * (W : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa [Bprev, W] using hih
          have hrhs_eq :
              (2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ)) ^ 2 =
                (W : ℝ) * (uCard : ℝ) *
                  (5290000 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) * (W : ℝ)) := by
            have : (2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ)) ^ 2 =
                5290000 * ((uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1))) ^ 2 * (W : ℝ) ^ 2 := by ring
            rw [this, hpow_sq]
            ring
          linarith
        calc Real.sqrt ((W : ℝ) * (uCard : ℝ) * (Bprev : ℝ))
            ≤ Real.sqrt ((2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt hrad
          _ = 2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ) :=
                Real.sqrt_sq (by positivity)
      have hfinal : 2300 * SW ≤
          5290000 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hSW_bound (by norm_num : (0 : ℝ) ≤ 2300)
        calc 2300 * SW
            ≤ 2300 * (2300 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ)) := hmul
          _ = 5290000 * (uCard : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)) * (W : ℝ) := by ring
      have hsub_eq : (k + 2) - 1 = k + 1 := by omega
      rw [hsub_eq]
      exact hstep_sqrt.trans hfinal

end WarmUpRecurrence

/-! ### Recursive Warm-Up Labeling and Query Algorithms (`main.tex:725-765`) -/

section WarmUpAlgorithm

variable {n : ℕ}

/-- Classical boolean decision helper avoiding `open scoped Classical in`. -/
private noncomputable def decProp (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem decProp_eq_true (p : Prop) : decProp p = true ↔ p := by
  unfold decProp
  exact ⟨@of_decide_eq_true p (Classical.propDecidable p),
    @decide_eq_true p (Classical.propDecidable p)⟩

/-- Canonical choice of a pruned Steiner forest for `(deleteVertsGraph G D, U \ D)`. -/
private noncomputable def warmUpForest (G : SimpleGraph (Fin n)) (U D : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  Classical.choose (exists_pruned_steinerForest (deleteVertsGraph G D) (U \ D))

private noncomputable local instance instDecidableRelWarmUpForest (G : SimpleGraph (Fin n))
    (U D : Finset (Fin n)) : DecidableRel (warmUpForest G U D).Adj :=
  Classical.decRel _

private theorem warmUpForest_spec (G : SimpleGraph (Fin n)) (U D : Finset (Fin n)) :
    IsPrunedSteinerForest (deleteVertsGraph G D) (U \ D) (warmUpForest G U D) := by
  obtain ⟨instT, hspec⟩ :=
    Classical.choose_spec (exists_pruned_steinerForest (deleteVertsGraph G D) (U \ D))
  have heq : instT = instDecidableRelWarmUpForest G U D := Subsingleton.elim _ _
  subst heq
  exact hspec

/-- High-degree vertices `B` of `warmUpForest G U D` with degree at least `r`. -/
private noncomputable def warmUpHighDeg (G : SimpleGraph (Fin n)) (U D : Finset (Fin n))
    (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ r ≤ (warmUpForest G U D).degree v

/-- Recursive entry encoding `(y.val, L_{k-1}(x, G - (D ∪ {y})))`. -/
private def encodeRecEntry (n : ℕ) (y : Fin n) (subLb : List Bool) : List Bool :=
  encodePair (encodeNatFixed (bitWidth n) y.val) subLb

/-- Decoder for a single recursive `(y.val, subLb)` entry. -/
private def decodeRecEntry (bs : List Bool) : Option (ℕ × List Bool) :=
  match decodePair bs with
  | some (yBits, subLb) => some (decodeNatFixed yBits, subLb)
  | none => none

private theorem decodeRecEntry_encodeRecEntry (y : Fin n) (subLb : List Bool) :
    decodeRecEntry (encodeRecEntry n y subLb) = some (y.val, subLb) := by
  unfold decodeRecEntry encodeRecEntry
  rw [decodePair_encodePair]
  dsimp only
  rw [decodeNatFixed_encodeNatFixed (lt_trans y.isLt (lt_two_pow_bitWidth n))]

/-- Recursive vertex labeling algorithm `alg : simple label` (`main.tex:725-738`): constructs
`L_k(x, G - D)` given top-level `st`, `tr`, and top-level fault budget `f`. -/
noncomputable def warmUpLabel (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) :
    ℕ → Finset (Fin n) → Fin n → List Bool
  | 0, _, _ => []
  | 1, D, x =>
    let p1 := ellStar n st tr x
    let p2 := [decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x})]
    encodeBitList [p1, p2]
  | k + 2, D, x =>
    let H := deleteVertsGraph G D
    let UH := U \ D
    let T := warmUpForest G U D
    let W := warmUpWord n f st.maxLen tr.maxLen
    let Bprev := warmUpBound n U.card f st.maxLen tr.maxLen (k + 1)
    let r := warmUpThreshold U.card Bprev W
    let B := warmUpHighDeg G U D r
    let p1 := ellStar n st tr x
    let p2 := [decProp (IsSteinerCut H UH {x})]
    let p3 := @subsetLabel n H (Classical.decRel _) UH ∅ (k + 2)
    let p4 := encodeBitList ((B.erase x).toList.map fun y ↦
      encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x))
    let p5 :=
      if x ∈ B then
        [true]
      else
        false :: encodeBitList ((T.neighborFinset x).toList.map (ellStar n st tr))
    encodeBitList [p1, p2, p3, p4, p5]

/-- Unpack a base-case (`k = 1`) warm-up label. -/
private def unpackWarmUp1 (lb : List Bool) : Option (List Bool × List Bool) :=
  match decodeBitList lb with
  | some ([p1, p2], []) => some (p1, p2)
  | _ => none

/-- Unpack a recursive (`k ≥ 2`) warm-up label. -/
private def unpackWarmUpRec (lb : List Bool) :
    Option (List Bool × List Bool × List Bool × List Bool × List Bool) :=
  match decodeBitList lb with
  | some ([p1, p2, p3, p4, p5], []) => some (p1, p2, p3, p4, p5)
  | _ => none

/-- Extract the top-level `ℓ*` component from a warm-up label of depth `k`. -/
private def extractWarmUpEllStar : ℕ → List Bool → Option (List Bool)
  | 1, lb => (unpackWarmUp1 lb).map Prod.fst
  | _ + 2, lb => (unpackWarmUpRec lb).map Prod.fst
  | 0, _ => none

/-- Lookup the recursive sub-label for high-degree vertex `yVal` inside `p4`. -/
private def lookupRecLabel (yVal : ℕ) (p4 : List Bool) : Option (List Bool) :=
  match decodeBitList p4 with
  | some (entries, []) =>
    entries.findSome? fun e ↦
      match decodeRecEntry e with
      | some (v, subLb) => if v = yVal then some subLb else none
      | none => none
  | _ => none

/-- Extract the list of `T`-neighbor `ℓ*`-labels from `p5` (when `x ∉ B`). -/
private def extractWarmUpNeighbors (p5 : List Bool) : List (List Bool) :=
  match p5 with
  | false :: rest =>
    match decodeBitList rest with
    | some (xs, []) => xs
    | _ => []
  | _ => []

/-- Recursive two-case query decoder (`main.tex:747-765`) at depth `k`, using the top-level
fault set `Fids` and its `s`-`t` / terminal-reach label multisets `Fst`, `Ftr`. -/
noncomputable def warmUpQueryAux (n : ℕ)
    (stQuery : List Bool → List Bool → Multiset (List Bool) → Bool)
    (trQuery : List Bool → Multiset (List Bool) → Bool)
    (Fids : Finset (Fin n)) (Fst Ftr : Multiset (List Bool)) :
    ℕ → Multiset (List Bool) → Bool
  | 0, _ => false
  | 1, mf =>
    decProp (∃ lb ∈ mf, ∃ p1, unpackWarmUp1 lb = some (p1, [true]))
  | k + 2, mf =>
    let FremIds : Finset (Fin n) := Finset.univ.filter fun v ↦
      decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5, unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
        (decodeEllStar p1).map Prod.fst = some v.val) = true
    if FremIds.card ≤ 1 then
      decProp (∃ lb ∈ mf, ∃ p1 p3 p4 p5, unpackWarmUpRec lb = some (p1, [true], p3, p4, p5))
    else
      let Bhit : Finset (Fin n) := Finset.univ.filter fun y ↦
        decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4, unpackWarmUpRec lb = some (p1, p2, p3, p4, [true]) ∧
          (decodeEllStar p1).map Prod.fst = some y.val) = true
      if hB : Bhit.Nonempty then
        -- Case `one-high-deg` (`main.tex:750-751`): recurse on `G - {y}` with `k + 1`.
        let y := Bhit.min' hB
        let mf' := mf.filterMap fun lb ↦
          match unpackWarmUpRec lb with
          | some (_, _, _, p4, _) => lookupRecLabel y.val p4
          | none => none
        warmUpQueryAux n stQuery trQuery Fids Fst Ftr (k + 1) mf'
      else
        -- Case `all-low-deg` (`main.tex:753-757`): check `∅`-separation, else test `T`-neighbors.
        let sep0 : Bool := decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
          unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧ subsetQuery n p3 FremIds = true)
        if sep0 then
          true
        else
          let inW (lSt lTr : List Bool) : Prop :=
            ∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5, unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
              ∃ bs ∈ extractWarmUpNeighbors p5, ∃ w : Fin n,
                w ∉ Fids ∧ decodeEllStar bs = some (w.val, lSt, lTr) ∧ trQuery lTr Ftr = true
          decProp (∃ lSt₁ lTr₁, inW lSt₁ lTr₁ ∧ ∃ lSt₂ lTr₂, inW lSt₂ lTr₂ ∧
            stQuery lSt₁ lSt₂ Fst = false)

/-- Top-level query decoder for the Appendix A warm-up labeling scheme (`main.tex:747-765`). -/
noncomputable def warmUpQuery (n f : ℕ)
    (stQuery : List Bool → List Bool → Multiset (List Bool) → Bool)
    (trQuery : List Bool → Multiset (List Bool) → Bool)
    (mf : Multiset (List Bool)) : Bool := by
  classical
  let Fids : Finset (Fin n) := Finset.univ.filter fun v ↦
    ∃ lb ∈ mf, ∃ p1, extractWarmUpEllStar f lb = some p1 ∧
      (decodeEllStar p1).map Prod.fst = some v.val
  let Fst : Multiset (List Bool) := mf.filterMap fun lb ↦
    match extractWarmUpEllStar f lb with
    | some p1 => (decodeEllStar p1).map fun t ↦ t.2.1
    | none => none
  let Ftr : Multiset (List Bool) := mf.filterMap fun lb ↦
    match extractWarmUpEllStar f lb with
    | some p1 => (decodeEllStar p1).map fun t ↦ t.2.2
    | none => none
  exact warmUpQueryAux n stQuery trQuery Fids Fst Ftr f mf

/-! ### Correctness and Length Proofs for the Warm-Up Scheme -/

/-- Helper: deleting `F_rem` from `G - D` is equivalent to deleting `D ∪ F_rem` from `G`. -/
private theorem reachableAvoid_deleteVertsGraph_iff (G : SimpleGraph (Fin n))
    (D F : Finset (Fin n)) {u v : Fin n} (huD : u ∉ D) :
    ReachableAvoid (deleteVertsGraph G D) F u v ↔ ReachableAvoid G (D ∪ F) u v := by
  constructor
  · intro h
    obtain ⟨p, hpF⟩ := reachableAvoid_iff.mp h
    clear h
    induction p with
    | @nil a =>
      exact ReachableAvoid.refl fun hmem ↦ by
        rcases Finset.mem_union.mp hmem with haD | haF
        · exact huD haD
        · exact hpF a (by simp) haF
    | @cons a b c hab rest ih =>
      obtain ⟨haD, hbD, habG⟩ := (deleteVertsGraph_adj G D a b).mp hab
      have ha_not : a ∉ D ∪ F := fun h ↦ by
        rcases Finset.mem_union.mp h with hD | hF
        · exact haD hD
        · exact hpF a (by simp) hF
      have hb_not : b ∉ D ∪ F := fun h ↦ by
        rcases Finset.mem_union.mp h with hD | hF
        · exact hbD hD
        · exact hpF b (by simp) hF
      exact (ReachableAvoid.of_adj habG ha_not hb_not).trans
        (ih hbD fun z hz ↦ hpF z (by simp [hz]))
  · intro h
    obtain ⟨p, hpDF⟩ := reachableAvoid_iff.mp h
    clear h
    induction p with
    | @nil a =>
      exact ReachableAvoid.refl fun haF ↦ hpDF a (by simp) (Finset.mem_union_right D haF)
    | @cons a b c hab rest ih =>
      have haD : a ∉ D := fun h ↦ hpDF a (by simp) (Finset.mem_union_left F h)
      have hbD : b ∉ D := fun h ↦ hpDF b (by simp) (Finset.mem_union_left F h)
      have haF : a ∉ F := fun h ↦ hpDF a (by simp) (Finset.mem_union_right D h)
      have hbF : b ∉ F := fun h ↦ hpDF b (by simp) (Finset.mem_union_right D h)
      have hab' : (deleteVertsGraph G D).Adj a b :=
        (deleteVertsGraph_adj G D a b).mpr ⟨haD, hbD, hab⟩
      exact (ReachableAvoid.of_adj hab' haF hbF).trans
        (ih hbD fun z hz ↦ hpDF z (by simp [hz]))

/-- Helper: moving a faulty vertex `y ∈ F_rem` into the deleted set `D` preserves `IsSteinerCut`. -/
private theorem isSteinerCut_insert_erase_iff (G : SimpleGraph (Fin n))
    (U D F : Finset (Fin n)) {y : Fin n} (hyF : y ∈ F) :
    IsSteinerCut (deleteVertsGraph G (insert y D)) (U \ insert y D) (F.erase y) ↔
      IsSteinerCut (deleteVertsGraph G D) (U \ D) F := by
  classical
  have hunion : insert y D ∪ F.erase y = D ∪ F := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hzy : z = y
    · subst hzy; simp [hyF]
    · simp [hzy]
  rw [isSteinerCut_iff, separates_iff, isSteinerCut_iff, separates_iff]
  constructor
  · rintro ⟨u₁, hu₁, hu₁F, u₂, hu₂, hu₂F, hnr⟩
    obtain ⟨hu₁U, hu₁yD⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu₂U, hu₂yD⟩ := Finset.mem_sdiff.mp hu₂
    have hu₁ne : u₁ ≠ y := fun h ↦ hu₁yD (h ▸ Finset.mem_insert_self y D)
    have hu₂ne : u₂ ≠ y := fun h ↦ hu₂yD (h ▸ Finset.mem_insert_self y D)
    have hu₁D : u₁ ∉ D := fun h ↦ hu₁yD (Finset.mem_insert_of_mem h)
    have hu₂D : u₂ ∉ D := fun h ↦ hu₂yD (Finset.mem_insert_of_mem h)
    have hu₁notF : u₁ ∉ F := fun h ↦ hu₁F (Finset.mem_erase.mpr ⟨hu₁ne, h⟩)
    have hu₂notF : u₂ ∉ F := fun h ↦ hu₂F (Finset.mem_erase.mpr ⟨hu₂ne, h⟩)
    refine ⟨u₁, Finset.mem_sdiff.mpr ⟨hu₁U, hu₁D⟩, hu₁notF,
      u₂, Finset.mem_sdiff.mpr ⟨hu₂U, hu₂D⟩, hu₂notF, fun hr ↦ ?_⟩
    apply hnr
    rw [reachableAvoid_deleteVertsGraph_iff G (insert y D) (F.erase y) hu₁yD, hunion]
    exact (reachableAvoid_deleteVertsGraph_iff G D F hu₁D).mp hr
  · rintro ⟨u₁, hu₁, hu₁F, u₂, hu₂, hu₂F, hnr⟩
    obtain ⟨hu₁U, hu₁D⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu₂U, hu₂D⟩ := Finset.mem_sdiff.mp hu₂
    have hu₁ne : u₁ ≠ y := fun h ↦ hu₁F (h ▸ hyF)
    have hu₂ne : u₂ ≠ y := fun h ↦ hu₂F (h ▸ hyF)
    have hu₁yD : u₁ ∉ insert y D := by simp [hu₁ne, hu₁D]
    have hu₂yD : u₂ ∉ insert y D := by simp [hu₂ne, hu₂D]
    refine ⟨u₁, Finset.mem_sdiff.mpr ⟨hu₁U, hu₁yD⟩, fun h ↦ hu₁F (Finset.mem_of_mem_erase h),
      u₂, Finset.mem_sdiff.mpr ⟨hu₂U, hu₂yD⟩, fun h ↦ hu₂F (Finset.mem_of_mem_erase h), fun hr ↦ ?_⟩
    apply hnr
    rw [reachableAvoid_deleteVertsGraph_iff G D F hu₁D, ← hunion]
    exact (reachableAvoid_deleteVertsGraph_iff G (insert y D) (F.erase y) hu₁yD).mp hr

/-- First edge hitting `F` along a `T`-walk starting at `u ∉ F`. -/
private theorem exists_first_hit_edge {T : SimpleGraph (Fin n)} {F : Finset (Fin n)}
    {u v : Fin n} (p : T.Walk u v) (hu : u ∉ F) (hhit : ∃ z ∈ p.support, z ∈ F) :
    ∃ w x : Fin n, ReachableAvoid T F u w ∧ x ∈ F ∧ T.Adj w x := by
  classical
  induction p with
  | @nil a =>
    obtain ⟨z, hz, hzF⟩ := hhit
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hu (hz ▸ hzF)).elim
  | @cons a b c hab rest ih =>
    by_cases hbF : b ∈ F
    · exact ⟨a, b, ReachableAvoid.refl hu, hbF, hab⟩
    · have hhit' : ∃ z ∈ rest.support, z ∈ F := by
        obtain ⟨z, hz, hzF⟩ := hhit
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact (hu hzF).elim
        · exact ⟨z, hzr, hzF⟩
      obtain ⟨w, x, hbw, hxF, hwx⟩ := ih hbF hhit'
      exact ⟨w, x, (ReachableAvoid.of_adj hab hu hbF).trans hbw, hxF, hwx⟩

/-- Helper: `lookupRecLabel` finds the exact recursive label for `y ∈ B.erase x` and returns
`none` for `y ∉ B.erase x`. -/
private theorem lookupRecLabel_encodeBitList (B : Finset (Fin n)) (x y : Fin n)
    (fLb : Fin n → List Bool) :
    lookupRecLabel y.val
        (encodeBitList ((B.erase x).toList.map fun z ↦ encodeRecEntry n z (fLb z))) =
      if y ∈ B.erase x then some (fLb y) else none := by
  unfold lookupRecLabel
  have hdec := decodeBitList_encodeBitList_append
    ((B.erase x).toList.map fun z ↦ encodeRecEntry n z (fLb z)) []
  rw [List.append_nil] at hdec
  rw [hdec]
  dsimp only
  have haux : ∀ (l : List (Fin n)),
      (l.map fun z ↦ encodeRecEntry n z (fLb z)).findSome?
        (fun e ↦ match decodeRecEntry e with
          | some (v, subLb) => if v = y.val then some subLb else none
          | none => none) =
      if y ∈ l then some (fLb y) else none := by
    intro l
    induction l with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.findSome?_cons, decodeRecEntry_encodeRecEntry, List.mem_cons]
      by_cases hzy : z = y
      · subst hzy
        simp
      · have hval : z.val ≠ y.val := fun h ↦ hzy (Fin.ext h)
        have hyz : y ≠ z := Ne.symm hzy
        simp only [hval, ↓reduceIte, hyz, false_or]
        exact ih
  rw [haux]
  simp

/-- Unpacking lemma for `warmUpLabel` at `k = 1`. -/
private theorem unpackWarmUp1_warmUpLabel (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (D : Finset (Fin n)) (x : Fin n) :
    unpackWarmUp1 (warmUpLabel G U f st tr 1 D x) =
      some (ellStar n st tr x, [decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x})]) := by
  unfold unpackWarmUp1 warmUpLabel
  have hdec := decodeBitList_encodeBitList_append
    [ellStar n st tr x, [decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x})]] []
  rw [List.append_nil] at hdec
  convert congrArg (fun o ↦ match o with
    | some ([p1, p2], []) => some (p1, p2)
    | _ => none) hdec

/-- Unpacking lemma for `warmUpLabel` at `k + 2`. -/
private theorem unpackWarmUpRec_warmUpLabel (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (k : ℕ) (D : Finset (Fin n)) (x : Fin n) :
    let H := deleteVertsGraph G D
    let UH := U \ D
    let T := warmUpForest G U D
    let W := warmUpWord n f st.maxLen tr.maxLen
    let Bprev := warmUpBound n U.card f st.maxLen tr.maxLen (k + 1)
    let r := warmUpThreshold U.card Bprev W
    let B := warmUpHighDeg G U D r
    unpackWarmUpRec (warmUpLabel G U f st tr (k + 2) D x) =
      some (ellStar n st tr x,
        [decProp (IsSteinerCut H UH {x})],
        @subsetLabel n H (Classical.decRel _) UH ∅ (k + 2),
        encodeBitList ((B.erase x).toList.map fun y ↦
          encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x)),
        if x ∈ B then [true] else
          false :: encodeBitList ((T.neighborFinset x).toList.map (ellStar n st tr))) := by
  dsimp only
  rw [warmUpLabel]
  unfold unpackWarmUpRec
  have hdec := decodeBitList_encodeBitList_append
    [ellStar n st tr x,
      [decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x})],
      @subsetLabel n (deleteVertsGraph G D) (Classical.decRel _) (U \ D) ∅ (k + 2),
      encodeBitList (((warmUpHighDeg G U D (warmUpThreshold U.card
        (warmUpBound n U.card f st.maxLen tr.maxLen (k + 1))
        (warmUpWord n f st.maxLen tr.maxLen))).erase x).toList.map fun y ↦
        encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x)),
      if x ∈ warmUpHighDeg G U D (warmUpThreshold U.card
        (warmUpBound n U.card f st.maxLen tr.maxLen (k + 1))
        (warmUpWord n f st.maxLen tr.maxLen)) then [true] else
        false :: encodeBitList (((warmUpForest G U D).neighborFinset x).toList.map
          (ellStar n st tr))] []
  rw [List.append_nil] at hdec
  convert congrArg (fun o ↦ match o with
    | some ([p1, p2, p3, p4, p5], []) => some (p1, p2, p3, p4, p5)
    | _ => none) hdec

/-- Inductive correctness invariant for `warmUpQueryAux` (`main.tex:747-765`). -/
theorem warmUpQueryAux_correct (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (D F : Finset (Fin n)),
      Disjoint D F → F.Nonempty → F.card ≤ k → D.card + k ≤ f →
      (warmUpQueryAux n st.query tr.query (D ∪ F) ((D ∪ F).val.map st.label)
          ((D ∪ F).val.map tr.label) k (F.val.map (warmUpLabel G U f st tr k D)) = true ↔
        IsSteinerCut (deleteVertsGraph G D) (U \ D) F) := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case `k = 1`: `F` is a singleton `{x}`.
      intro _ D F _ hFne hFcard _
      classical
      have hcard1 : F.card = 1 := le_antisymm hFcard (Finset.card_pos.mpr hFne)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      unfold warmUpQueryAux
      simp only [decProp_eq_true, Multiset.mem_map, Finset.mem_val, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨z, rfl, rfl⟩, p1, hup⟩
        rw [unpackWarmUp1_warmUpLabel] at hup
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hup
        exact (decProp_eq_true _).mp hup.2
      · intro hcut
        refine ⟨warmUpLabel G U f st tr 1 D x, ⟨x, rfl, rfl⟩, ellStar n st tr x, ?_⟩
        rw [unpackWarmUp1_warmUpLabel]
        simp [(decProp_eq_true _).mpr hcut]
    | succ k =>
      -- Inductive step `k + 2`.
      intro _ D F hdisj hFne hFcard hDkf
      classical
      set H := deleteVertsGraph G D
      set UH := U \ D
      set T := warmUpForest G U D
      set W := warmUpWord n f st.maxLen tr.maxLen
      set Bprev := warmUpBound n U.card f st.maxLen tr.maxLen (k + 1)
      set r := warmUpThreshold U.card Bprev W
      set B := warmUpHighDeg G U D r
      set mf := F.val.map (warmUpLabel G U f st tr (k + 2) D)
      have hB_eq : warmUpHighDeg G U D (warmUpThreshold U.card
          (warmUpBound n U.card f st.maxLen tr.maxLen (k + 1))
          (warmUpWord n f st.maxLen tr.maxLen)) = B := rfl
      have hFids : (Finset.univ.filter fun v : Fin n ↦
          decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5, unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
            (decodeEllStar p1).map Prod.fst = some v.val) = true) = F := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true, mf,
          Multiset.mem_map]
        constructor
        · rintro ⟨_, ⟨x, hxF, rfl⟩, p1, p2, p3, p4, p5, hup, hdec⟩
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
          dsimp only at hup'
          rw [hup'] at hup
          cases hup
          rw [decodeEllStar_ellStar] at hdec
          simp only [Option.map_some, Option.some.injEq] at hdec
          exact Fin.ext hdec ▸ hxF
        · intro hvF
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D v
          dsimp only at hup'
          refine ⟨warmUpLabel G U f st tr (k + 2) D v, ⟨v, hvF, rfl⟩, _, _, _, _, _, hup', ?_⟩
          rw [decodeEllStar_ellStar]
          rfl
      have hBhit : (Finset.univ.filter fun y : Fin n ↦
          decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4, unpackWarmUpRec lb = some (p1, p2, p3, p4, [true]) ∧
            (decodeEllStar p1).map Prod.fst = some y.val) = true) = F ∩ B := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decProp_eq_true, Finset.mem_inter,
          mf, Multiset.mem_map]
        constructor
        · rintro ⟨_, ⟨x, hxF, rfl⟩, p1, p2, p3, p4, hup, hdec⟩
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
          dsimp only at hup'
          rw [hB_eq] at hup'
          rw [hup'] at hup
          by_cases hxB : x ∈ B
          · simp only [hxB, ↓reduceIte] at hup
            cases hup
            rw [decodeEllStar_ellStar] at hdec
            simp only [Option.map_some, Option.some.injEq] at hdec
            exact Fin.ext hdec ▸ ⟨hxF, hxB⟩
          · simp only [hxB, ↓reduceIte] at hup
            cases hup
        · rintro ⟨hyF, hyB⟩
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D y
          dsimp only at hup'
          rw [hB_eq] at hup'
          simp only [hyB, ↓reduceIte] at hup'
          refine ⟨warmUpLabel G U f st tr (k + 2) D y, ⟨y, hyF, rfl⟩, _, _, _, _, hup', ?_⟩
          rw [decodeEllStar_ellStar]
          rfl
      unfold warmUpQueryAux
      dsimp only
      rw [hFids]
      by_cases hcard1 : F.card ≤ 1
      · -- Singleton `F = {x}`: answered directly by the 1-bit flag `p2`.
        simp only [hcard1, ↓reduceIte, decProp_eq_true]
        have hEq1 : F.card = 1 := le_antisymm hcard1 (Finset.card_pos.mpr hFne)
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hEq1
        constructor
        · rintro ⟨_, hlb, p1, p3, p4, p5, hup⟩
          rw [Multiset.mem_map] at hlb
          obtain ⟨z, hz, rfl⟩ := hlb
          have hzx : z = x := Finset.mem_singleton.mp hz
          subst hzx
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D z
          dsimp only at hup'
          rw [hup'] at hup
          simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hup
          exact (decProp_eq_true _).mp hup.2.1
        · intro hcut
          have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
          dsimp only at hup'
          have hcut' : decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x}) = true :=
            (decProp_eq_true _).mpr hcut
          rw [hcut'] at hup'
          exact ⟨warmUpLabel G U f st tr (k + 2) D x,
            Multiset.mem_map_of_mem _ (Finset.mem_singleton_self x), _, _, _, _, hup'⟩
      · -- `F.card ≥ 2`: split into `one-high-deg` (`(F ∩ B).Nonempty`) and `all-low-deg`.
        simp only [hcard1, ↓reduceIte]
        rw [hBhit]
        by_cases hBne : (F ∩ B).Nonempty
        · -- Case `one-high-deg` (`main.tex:750-751`).
          simp only [hBne, ↓reduceDIte]
          let y := (F ∩ B).min' hBne
          have hyFB : y ∈ F ∩ B := Finset.min'_mem (F ∩ B) hBne
          obtain ⟨hyF, hyB⟩ := Finset.mem_inter.mp hyFB
          have hyD : y ∉ D := Finset.disjoint_right.mp hdisj hyF
          have hmf' : (mf.filterMap fun lb ↦
              match unpackWarmUpRec lb with
              | some (_, _, _, p4, _) => lookupRecLabel y.val p4
              | none => none) =
              (F.erase y).val.map (warmUpLabel G U f st tr (k + 1) (insert y D)) := by
            simp only [mf, Multiset.filterMap_map, Function.comp_def]
            have hfn : (fun x : Fin n ↦
                match unpackWarmUpRec (warmUpLabel G U f st tr (k + 2) D x) with
                | some (_, _, _, p4, _) => lookupRecLabel y.val p4
                | none => none) =
                fun x ↦ if x ≠ y then some (warmUpLabel G U f st tr (k + 1) (insert y D) x)
                  else none := by
              funext x
              have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
              dsimp only at hup'
              rw [hB_eq] at hup'
              rw [hup']
              dsimp only
              rw [lookupRecLabel_encodeBitList]
              by_cases hxy : x = y
              · subst hxy; simp
              · have hyex : y ∈ B.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hyB⟩
                simp [hxy, hyex]
            rw [hfn]
            have hy_not : y ∉ F.erase y := Finset.notMem_erase y F
            have herase : F.val = y ::ₘ (F.erase y).val := by
              have h1 := Finset.insert_erase hyF
              conv_lhs => rw [← h1]
              exact Finset.insert_val_of_notMem hy_not
            rw [herase, Multiset.filterMap_cons]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_none,
              Option.getD_none, zero_add]
            have hfm_congr : ∀ {s : Multiset (Fin n)} {g₁ g₂ : Fin n → Option (List Bool)},
                (∀ x ∈ s, g₁ x = g₂ x) → s.filterMap g₁ = s.filterMap g₂ := by
              intro s g₁ g₂ hfg
              induction s using Multiset.induction with
              | empty => rfl
              | cons a t iht =>
                simp only [Multiset.filterMap_cons,
                  hfg a (Multiset.mem_cons_self a t),
                  iht fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx)]
            have hcongr : Multiset.filterMap
                (fun x ↦ if x ≠ y then some (warmUpLabel G U f st tr (k + 1) (insert y D) x)
                  else none) (F.erase y).val =
                Multiset.filterMap
                  (fun x ↦ some (warmUpLabel G U f st tr (k + 1) (insert y D) x))
                  (F.erase y).val := by
              apply hfm_congr
              intro x hx
              have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
              simp [hxy]
            rw [hcongr]
            exact (Multiset.filterMap_map _ some _).symm.trans (Multiset.filterMap_some _)
          rw [hmf']
          have hunion : insert y D ∪ F.erase y = D ∪ F := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hzy : z = y
            · subst hzy; simp [hyF]
            · simp [hzy]
          have hdisj' : Disjoint (insert y D) (F.erase y) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            obtain ⟨hzy, hzF⟩ := Finset.mem_erase.mp hz2
            rcases Finset.mem_insert.mp hz1 with rfl | hzD
            · exact hzy rfl
            · exact Finset.disjoint_left.mp hdisj hzD hzF
          have hFne' : (F.erase y).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hyF]
            omega
          have hFcard' : (F.erase y).card ≤ k + 1 := by
            rw [Finset.card_erase_of_mem hyF]
            omega
          have hDkf' : (insert y D).card + (k + 1) ≤ f := by
            rw [Finset.card_insert_of_notMem hyD]
            omega
          rw [← hunion, ih (by omega) (insert y D) (F.erase y) hdisj' hFne' hFcard' hDkf']
          exact isSteinerCut_insert_erase_iff G U D F hyF
        · -- Case `all-low-deg` (`main.tex:753-765`).
          simp only [hBne, ↓reduceDIte]
          have hFB_empty : F ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
          have hDF_card : (D ∪ F).card ≤ f := by
            rw [Finset.card_union_of_disjoint hdisj]
            omega
          -- First check `sep0`: `Separates H ∅ (UH \ F)`.
          have hsep0 : (decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
              unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
                subsetQuery n p3 F = true) = true) ↔ Separates H ∅ (UH \ F) := by
            rw [decProp_eq_true]
            constructor
            · rintro ⟨_, hlb, p1, p2, p3, p4, p5, hup, hq⟩
              rw [Multiset.mem_map] at hlb
              obtain ⟨x, _, rfl⟩ := hlb
              have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
              dsimp only at hup'
              rw [hup'] at hup
              cases hup
              exact (@subsetQuery_subsetLabel_iff n H (Classical.decRel _) UH ∅ (k + 2) F
                hFcard).mp hq
            · intro hsep
              obtain ⟨x, hxF⟩ := hFne
              have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
              dsimp only at hup'
              refine ⟨warmUpLabel G U f st tr (k + 2) D x, Multiset.mem_map_of_mem _ hxF,
                _, _, _, _, _, hup',
                (@subsetQuery_subsetLabel_iff n H (Classical.decRel _) UH ∅ (k + 2) F
                  hFcard).mpr hsep⟩
          by_cases h0 : Separates H ∅ (UH \ F)
          · have h0t : decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
                unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
                  subsetQuery n p3 F = true) = true := hsep0.mpr h0
            rw [h0t]
            simp only [↓reduceIte, true_iff]
            rw [isSteinerCut_iff, separates_iff]
            rw [separates_iff] at h0
            obtain ⟨u₁, hu₁, _, u₂, hu₂, _, hnr⟩ := h0
            obtain ⟨hu₁U, hu₁F⟩ := Finset.mem_sdiff.mp hu₁
            obtain ⟨hu₂U, hu₂F⟩ := Finset.mem_sdiff.mp hu₂
            exact ⟨u₁, hu₁U, hu₁F, u₂, hu₂U, hu₂F,
              fun hr ↦ hnr (hr.anti_faults (Finset.empty_subset F))⟩
          · have h0f : decProp (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
                unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
                  subsetQuery n p3 F = true) = false :=
              Bool.eq_false_iff.mpr fun ht ↦ h0 (hsep0.mp ht)
            rw [h0f]
            simp only [Bool.false_eq_true, ↓reduceIte, decProp_eq_true]
            -- Characterize `inW`: `T`-neighbors of `F` outside `D ∪ F` reaching `U`.
            have hTspec := isPrunedSteinerForest_iff.mp (warmUpForest_spec G U D)
            have hTsf := isSteinerForest_iff.mp hTspec.1
            have hTH : T ≤ H := hTsf.1
            have hinW_iff : ∀ lSt lTr : List Bool,
                (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
                  unpackWarmUpRec lb = some (p1, p2, p3, p4, p5) ∧
                  ∃ bs ∈ extractWarmUpNeighbors p5, ∃ w : Fin n,
                    w ∉ D ∪ F ∧ decodeEllStar bs = some (w.val, lSt, lTr) ∧
                    tr.query lTr ((D ∪ F).val.map tr.label) = true) ↔
                ∃ w : Fin n, w ∉ D ∪ F ∧ (∃ x ∈ F, T.Adj x w) ∧
                  (∃ u ∈ U, ReachableAvoid G (D ∪ F) w u) ∧
                  lSt = st.label w ∧ lTr = tr.label w := by
              intro lSt lTr
              constructor
              · rintro ⟨_, hlb, p1, p2, p3, p4, p5, hup, bs, hbs, w, hwDF, hdec, htrq⟩
                rw [Multiset.mem_map] at hlb
                obtain ⟨x, hxF, rfl⟩ := hlb
                have hxB : x ∉ B := fun h ↦ by
                  have : x ∈ F ∩ B := Finset.mem_inter.mpr ⟨hxF, h⟩
                  rw [hFB_empty] at this
                  exact Finset.notMem_empty x this
                have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
                dsimp only at hup'
                rw [hB_eq] at hup'
                simp only [hxB, ↓reduceIte] at hup'
                rw [hup'] at hup
                cases hup
                unfold extractWarmUpNeighbors at hbs
                have hdecN := decodeBitList_encodeBitList_append
                  ((T.neighborFinset x).toList.map (ellStar n st tr)) []
                rw [List.append_nil] at hdecN
                dsimp only at hbs
                rw [hdecN] at hbs
                dsimp only at hbs
                rw [List.mem_map] at hbs
                obtain ⟨z, hz, rfl⟩ := hbs
                rw [decodeEllStar_ellStar] at hdec
                simp only [Option.some.injEq, Prod.mk.injEq] at hdec
                obtain ⟨hzw, rfl, rfl⟩ := hdec
                have hzeq : z = w := Fin.ext hzw
                subst hzeq
                have hxw : T.Adj x z := (T.mem_neighborFinset x z).mp (Finset.mem_toList.mp hz)
                have hzU := (tr.correct (D ∪ F) hDF_card z hwDF).mp htrq
                exact ⟨z, hwDF, ⟨x, hxF, hxw⟩, hzU, rfl, rfl⟩
              · rintro ⟨w, hwDF, ⟨x, hxF, hxw⟩, hwU, rfl, rfl⟩
                have hxB : x ∉ B := fun h ↦ by
                  have : x ∈ F ∩ B := Finset.mem_inter.mpr ⟨hxF, h⟩
                  rw [hFB_empty] at this
                  exact Finset.notMem_empty x this
                have hup' := unpackWarmUpRec_warmUpLabel G U f st tr k D x
                dsimp only at hup'
                rw [hB_eq] at hup'
                simp only [hxB, ↓reduceIte] at hup'
                refine ⟨warmUpLabel G U f st tr (k + 2) D x, Multiset.mem_map_of_mem _ hxF,
                  _, _, _, _, _, hup', ellStar n st tr w, ?_, w, hwDF,
                  decodeEllStar_ellStar st tr w, (tr.correct (D ∪ F) hDF_card w hwDF).mpr hwU⟩
                unfold extractWarmUpNeighbors
                have hdecN := decodeBitList_encodeBitList_append
                  ((T.neighborFinset x).toList.map (ellStar n st tr)) []
                rw [List.append_nil] at hdecN
                dsimp only
                rw [hdecN]
                exact List.mem_map.mpr
                  ⟨w, Finset.mem_toList.mpr ((T.mem_neighborFinset x w).mpr hxw), rfl⟩
            constructor
            · -- Soundness (`main.tex:759`).
              rintro ⟨lSt₁, lTr₁, h1, lSt₂, lTr₂, h2, hstf⟩
              obtain ⟨w₁, hw₁DF, _, ⟨u₁, hu₁U, hw₁u₁⟩, rfl, rfl⟩ := (hinW_iff lSt₁ lTr₁).mp h1
              obtain ⟨w₂, hw₂DF, _, ⟨u₂, hu₂U, hw₂u₂⟩, rfl, rfl⟩ := (hinW_iff lSt₂ lTr₂).mp h2
              have hnr_w : ¬ ReachableAvoid G (D ∪ F) w₁ w₂ := fun hr ↦ by
                have ht := (st.correct (D ∪ F) hDF_card w₁ w₂ hw₁DF hw₂DF).mpr hr
                rw [ht] at hstf
                exact Bool.noConfusion hstf
              have hu₁DF := hw₁u₁.not_mem_right
              have hu₂DF := hw₂u₂.not_mem_right
              have hu₁D : u₁ ∉ D := fun h ↦ hu₁DF (Finset.mem_union_left F h)
              have hu₂D : u₂ ∉ D := fun h ↦ hu₂DF (Finset.mem_union_left F h)
              have hu₁F : u₁ ∉ F := fun h ↦ hu₁DF (Finset.mem_union_right D h)
              have hu₂F : u₂ ∉ F := fun h ↦ hu₂DF (Finset.mem_union_right D h)
              rw [isSteinerCut_iff, separates_iff]
              refine ⟨u₁, Finset.mem_sdiff.mpr ⟨hu₁U, hu₁D⟩, hu₁F,
                u₂, Finset.mem_sdiff.mpr ⟨hu₂U, hu₂D⟩, hu₂F, fun hr ↦ ?_⟩
              have hrG := (reachableAvoid_deleteVertsGraph_iff G D F hu₁D).mp hr
              exact hnr_w ((hw₁u₁.trans hrG).trans hw₂u₂.symm)
            · -- Completeness (`main.tex:760-764`).
              intro hcut
              rw [isSteinerCut_iff, separates_iff] at hcut
              obtain ⟨u₁, hu₁UH, hu₁F, u₂, hu₂UH, hu₂F, hnr⟩ := hcut
              have hu₁D : u₁ ∉ D := (Finset.mem_sdiff.mp hu₁UH).2
              have hu₁U : u₁ ∈ U := (Finset.mem_sdiff.mp hu₁UH).1
              have hu₂D : u₂ ∉ D := (Finset.mem_sdiff.mp hu₂UH).2
              have hu₂U : u₂ ∈ U := (Finset.mem_sdiff.mp hu₂UH).1
              -- Since `¬ Separates H ∅ (UH \ F)`, `u₁` and `u₂` are connected in `H`, hence in `T`.
              have hHreach : H.Reachable u₁ u₂ := by
                by_contra hnr0
                apply h0
                rw [separates_iff]
                refine ⟨u₁, Finset.mem_sdiff.mpr ⟨hu₁UH, hu₁F⟩, Finset.notMem_empty u₁,
                  u₂, Finset.mem_sdiff.mpr ⟨hu₂UH, hu₂F⟩, Finset.notMem_empty u₂, fun hr ↦ ?_⟩
                obtain ⟨q, _⟩ := reachableAvoid_iff.mp hr
                exact hnr0 ⟨q⟩
              have hTreach : T.Reachable u₁ u₂ := hTsf.2.2 u₁ hu₁UH u₂ hu₂UH hHreach
              obtain ⟨p⟩ := hTreach
              have hhit : ∃ z ∈ p.support, z ∈ F := by
                by_contra hno
                push Not at hno
                exact hnr ((reachableAvoid_iff.mpr ⟨p, hno⟩).mono_graph hTH)
              have hhit_rev : ∃ z ∈ p.reverse.support, z ∈ F := by
                obtain ⟨z, hz, hzF⟩ := hhit
                exact ⟨z, by simpa [Walk.support_reverse] using hz, hzF⟩
              obtain ⟨w₁, x₁, hu₁w₁_T, hx₁F, hw₁x₁⟩ := exists_first_hit_edge p hu₁F hhit
              obtain ⟨w₂, x₂, hu₂w₂_T, hx₂F, hw₂x₂⟩ := exists_first_hit_edge p.reverse hu₂F hhit_rev
              have hw₁D : w₁ ∉ D := ((deleteVertsGraph_adj G D w₁ x₁).mp (hTH hw₁x₁)).1
              have hw₂D : w₂ ∉ D := ((deleteVertsGraph_adj G D w₂ x₂).mp (hTH hw₂x₂)).1
              have hw₁DF : w₁ ∉ D ∪ F := by
                simp only [Finset.mem_union, not_or]
                exact ⟨hw₁D, hu₁w₁_T.not_mem_right⟩
              have hw₂DF : w₂ ∉ D ∪ F := by
                simp only [Finset.mem_union, not_or]
                exact ⟨hw₂D, hu₂w₂_T.not_mem_right⟩
              have hw₁u₁_G : ReachableAvoid G (D ∪ F) w₁ u₁ :=
                ((reachableAvoid_deleteVertsGraph_iff G D F hu₁D).mp
                  (hu₁w₁_T.mono_graph hTH)).symm
              have hw₂u₂_G : ReachableAvoid G (D ∪ F) w₂ u₂ :=
                ((reachableAvoid_deleteVertsGraph_iff G D F hu₂D).mp
                  (hu₂w₂_T.mono_graph hTH)).symm
              have hnr_w : ¬ ReachableAvoid G (D ∪ F) w₁ w₂ := fun hr ↦ by
                have hu₁u₂_G := (hw₁u₁_G.symm.trans hr).trans hw₂u₂_G
                exact hnr ((reachableAvoid_deleteVertsGraph_iff G D F hu₁D).mpr hu₁u₂_G)
              refine ⟨st.label w₁, tr.label w₁,
                (hinW_iff _ _).mpr ⟨w₁, hw₁DF, ⟨x₁, hx₁F, hw₁x₁.symm⟩, ⟨u₁, hu₁U, hw₁u₁_G⟩,
                  rfl, rfl⟩,
                st.label w₂, tr.label w₂,
                (hinW_iff _ _).mpr ⟨w₂, hw₂DF, ⟨x₂, hx₂F, hw₂x₂.symm⟩, ⟨u₂, hu₂U, hw₂u₂_G⟩,
                  rfl, rfl⟩,
                Bool.eq_false_iff.mpr fun ht ↦
                  hnr_w ((st.correct (D ∪ F) hDF_card w₁ w₂ hw₁DF hw₂DF).mp ht)⟩

/-- Bit-length bound for `warmUpLabel` at every recursion depth `1 ≤ k ≤ f` when `U.Nonempty`. -/
theorem length_warmUpLabel_le (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (hU : U.Nonempty)
    {f : ℕ} (hf : 1 ≤ f)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (D : Finset (Fin n)) (x : Fin n),
      (warmUpLabel G U f st tr k D x).length ≤ warmUpBound n U.card f st.maxLen tr.maxLen k := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ D x
      classical
      unfold warmUpLabel warmUpBound
      dsimp only
      set W := warmUpWord n f st.maxLen tr.maxLen
      set Mstar := ellStarMaxLen n st.maxLen tr.maxLen
      have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
      have hbw_le : bitWidth n ≤ W := by
        have h1 : bitWidth n ≤ f * (Nat.log 2 n + 1) := by
          rw [hbw]
          exact Nat.le_mul_of_pos_left _ (by omega)
        unfold W warmUpWord
        omega
      have hMstar_le : Mstar ≤ 10 * W := by
        have h1 := log_two_le_self (bitWidth n)
        have h2 := log_two_le_self st.maxLen
        have h3 : bitWidth n ≤ st.maxLen + tr.maxLen + f * (Nat.log 2 n + 1) + 1 := by
          simpa [W, warmUpWord] using hbw_le
        unfold Mstar W warmUpWord
        rw [ellStarMaxLen_eq]
        omega
      have hp1 : (ellStar n st tr x).length ≤ 10 * W :=
        (length_ellStar_le st tr x).trans hMstar_le
      have hW_ge1 : 1 ≤ W := by unfold W warmUpWord; omega
      have houter := length_encodeBitList_le
        [ellStar n st tr x, [decProp (IsSteinerCut (deleteVertsGraph G D) (U \ D) {x})]] (10 * W)
        (fun bs hbs ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
          rcases hbs with rfl | rfl
          · exact hp1
          · simp; omega)
      have hl11 : Nat.log 2 (1 + 1) = 1 := by decide
      have hlW := log_two_le_self (10 * W)
      simp only [List.length_cons, List.length_nil, Nat.zero_add, hl11] at houter
      omega
    | succ k =>
      intro _ D x
      classical
      set H := deleteVertsGraph G D
      set UH := U \ D
      set T := warmUpForest G U D
      set W := warmUpWord n f st.maxLen tr.maxLen
      set Bprev := warmUpBound n U.card f st.maxLen tr.maxLen (k + 1)
      set r := warmUpThreshold U.card Bprev W
      set bMax := U.card / (r - 2)
      set B := warmUpHighDeg G U D r
      set Mstar := ellStarMaxLen n st.maxLen tr.maxLen
      set Msub := 5 + 2 * Nat.log 2 (3 * (k + 2)) + 3 * (k + 2) * (Nat.log 2 n + 6)
      set Mrec := bitWidth n + Bprev + 2 * Nat.log 2 (bitWidth n) + 3
      set p4Bound := 2 * Nat.log 2 bMax + 3 + bMax * (Mrec + 2 * Nat.log 2 Mrec + 3)
      set p5Bound := 1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3)
      set Pmax := max W (max Mstar (max Msub (max p4Bound p5Bound)))
      have hW_ge1 : 1 ≤ W := by unfold W warmUpWord; omega
      have hu1 : 1 ≤ U.card := Finset.card_pos.mpr hU
      have hBprev_geW : W ≤ Bprev :=
        warmUpWord_le_warmUpBound n U.card f st.maxLen tr.maxLen (k + 1)
      -- Show `3 ≤ r`, hence `(r - 2) * B.card ≤ U.card`, hence `B.card ≤ bMax`.
      have hr3 : 3 ≤ r := by
        have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
        have hS1 : (1 : ℝ) ≤ Real.sqrt ((Bprev : ℝ) * (U.card : ℝ) / (W : ℝ)) := by
          have hrad : (1 : ℝ) ≤ (Bprev : ℝ) * (U.card : ℝ) / (W : ℝ) := by
            rw [le_div_iff₀ hW_pos]
            have h1 : (W : ℝ) ≤ (Bprev : ℝ) := by exact_mod_cast hBprev_geW
            have h2 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hu1
            nlinarith
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((Bprev : ℝ) * (U.card : ℝ) / (W : ℝ)) := Real.sqrt_le_sqrt hrad
        have hc1 : 1 ≤ Nat.ceil (Real.sqrt ((Bprev : ℝ) * (U.card : ℝ) / (W : ℝ))) :=
          Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
            have hle := Nat.le_ceil (Real.sqrt ((Bprev : ℝ) * (U.card : ℝ) / (W : ℝ)))
            rw [h0, Nat.cast_zero] at hle
            linarith
        unfold r warmUpThreshold
        omega
      have hB_le : B.card ≤ bMax := by
        have hTspec := isPrunedSteinerForest_iff.mp (warmUpForest_spec G U D)
        have hTsf := isSteinerForest_iff.mp hTspec.1
        have hB_deg : ∀ b ∈ B, r ≤ T.degree b := fun b hb ↦ by
          have hb' : b ∈ Finset.univ.filter fun v : Fin n ↦ r ≤ T.degree v := by
            simpa [B, warmUpHighDeg, T] using hb
          exact (Finset.mem_filter.mp hb').2
        have hmul := (pruned_forest_high_degree_bounds T hTsf.2.1 U B hr3
          (fun v hv ↦ Finset.sdiff_subset (hTspec.2 v hv)) hB_deg hU).1
        have hmul' : B.card * (r - 2) ≤ U.card := by
          rw [mul_comm]
          exact le_of_lt hmul
        exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 2)).mpr hmul'
      -- Bound each of the 5 parts by `Pmax`.
      let p1 := ellStar n st tr x
      let p2 := [decProp (IsSteinerCut H UH {x})]
      let p3 := @subsetLabel n H (Classical.decRel _) UH ∅ (k + 2)
      let p4 := encodeBitList ((B.erase x).toList.map fun y ↦
        encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x))
      let p5 := if x ∈ B then [true] else
        false :: encodeBitList ((T.neighborFinset x).toList.map (ellStar n st tr))
      have hp1 : p1.length ≤ Pmax :=
        (length_ellStar_le st tr x).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hp2 : p2.length ≤ Pmax := by
        have : p2.length = 1 := rfl
        exact (by omega : p2.length ≤ W).trans (le_max_left _ _)
      have hp3 : p3.length ≤ Pmax :=
        (@length_subsetLabel_le n H (Classical.decRel _) UH ∅ (k + 2)).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hp4 : p4.length ≤ Pmax := by
        have hbl := length_encodeBitList_le
          ((B.erase x).toList.map fun y ↦
            encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x)) Mrec
          (fun bs hbs ↦ by
            rw [List.mem_map] at hbs
            obtain ⟨y, _, rfl⟩ := hbs
            unfold encodeRecEntry Mrec
            rw [length_encodePair, length_encodeNatFixed]
            have hrec := ih (by omega) (insert y D) x
            omega)
        have hlen : ((B.erase x).toList.map fun y ↦
            encodeRecEntry n y (warmUpLabel G U f st tr (k + 1) (insert y D) x)).length =
            (B.erase x).card := by simp
        rw [hlen] at hbl
        have her_le : (B.erase x).card ≤ bMax :=
          (Finset.card_erase_le).trans hB_le
        have hlogB : Nat.log 2 (B.erase x).card ≤ Nat.log 2 bMax := Nat.log_mono_right her_le
        have hmulB : (B.erase x).card * (Mrec + 2 * Nat.log 2 Mrec + 3) ≤
            bMax * (Mrec + 2 * Nat.log 2 Mrec + 3) := Nat.mul_le_mul_right _ her_le
        have hle4 : p4.length ≤ p4Bound := by
          dsimp only [p4, p4Bound]
          omega
        exact hle4.trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hp5 : p5.length ≤ Pmax := by
        have hle5 : p5.length ≤ p5Bound := by
          dsimp only [p5]
          split_ifs with hxB
          · simp only [List.length_singleton, p5Bound]
            omega
          · have hdeg_lt : T.degree x < r := by
              by_contra hge
              push Not at hge
              exact hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩)
            have hbl := length_encodeBitList_le
              ((T.neighborFinset x).toList.map (ellStar n st tr)) Mstar
              (fun bs hbs ↦ by
                rw [List.mem_map] at hbs
                obtain ⟨y, _, rfl⟩ := hbs
                exact length_ellStar_le st tr y)
            have hlen : ((T.neighborFinset x).toList.map (ellStar n st tr)).length =
                T.degree x := by
              simp [SimpleGraph.card_neighborFinset_eq_degree]
            rw [hlen] at hbl
            have hlogd : Nat.log 2 (T.degree x) ≤ Nat.log 2 r :=
              Nat.log_mono_right (le_of_lt hdeg_lt)
            have hmuld : T.degree x * (Mstar + 2 * Nat.log 2 Mstar + 3) ≤
                r * (Mstar + 2 * Nat.log 2 Mstar + 3) :=
              Nat.mul_le_mul_right _ (le_of_lt hdeg_lt)
            simp only [List.length_cons, p5Bound]
            omega
        exact hle5.trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have houter := length_encodeBitList_le [p1, p2, p3, p4, p5] Pmax (fun bs hbs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
        rcases hbs with rfl | rfl | rfl | rfl | rfl
        · exact hp1
        · exact hp2
        · exact hp3
        · exact hp4
        · exact hp5)
      have hdef_lbl : warmUpLabel G U f st tr (k + 2) D x =
          encodeBitList [p1, p2, p3, p4, p5] := rfl
      have hdef_bnd : warmUpBound n U.card f st.maxLen tr.maxLen (k + 2) =
          2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3) := rfl
      rw [hdef_lbl, hdef_bnd]
      simpa using houter

/-- Top-level correctness of `warmUpQuery` on `warmUpLabel G U f st tr f ∅` (`main.tex:747-765`). -/
theorem warmUpQuery_correct (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) {f : ℕ} (hf : 1 ≤ f)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (F : Finset (Fin n)) (hFne : F.Nonempty) (hFcard : F.card ≤ f) :
    warmUpQuery n f st.query tr.query (F.val.map (warmUpLabel G U f st tr f ∅)) = true ↔
      IsSteinerCut G U F := by
  classical
  have hextract : ∀ x : Fin n,
      extractWarmUpEllStar f (warmUpLabel G U f st tr f ∅ x) = some (ellStar n st tr x) := by
    intro x
    match f, hf with
    | 1, _ =>
      unfold extractWarmUpEllStar
      dsimp only
      rw [unpackWarmUp1_warmUpLabel]
      rfl
    | k + 2, _ =>
      unfold extractWarmUpEllStar
      dsimp only
      have hup := unpackWarmUpRec_warmUpLabel G U (k + 2) st tr k ∅ x
      dsimp only at hup
      rw [hup]
      rfl
  set mf := F.val.map (warmUpLabel G U f st tr f ∅)
  have hFids : (Finset.univ.filter fun v : Fin n ↦
      ∃ lb ∈ mf, ∃ p1, extractWarmUpEllStar f lb = some p1 ∧
        (decodeEllStar p1).map Prod.fst = some v.val) = F := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mf, Multiset.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hxF, rfl⟩, p1, hex, hdec⟩
      rw [hextract x] at hex
      cases hex
      rw [decodeEllStar_ellStar] at hdec
      simp only [Option.map_some, Option.some.injEq] at hdec
      exact Fin.ext hdec ▸ hxF
    · intro hvF
      refine ⟨warmUpLabel G U f st tr f ∅ v, ⟨v, hvF, rfl⟩, ellStar n st tr v, hextract v, ?_⟩
      rw [decodeEllStar_ellStar]
      rfl
  have hFst : (mf.filterMap fun lb ↦
      match extractWarmUpEllStar f lb with
      | some p1 => (decodeEllStar p1).map fun t ↦ t.2.1
      | none => none) = F.val.map st.label := by
    simp only [mf, Multiset.filterMap_map, Function.comp_def]
    have hfn : (fun x : Fin n ↦
        match extractWarmUpEllStar f (warmUpLabel G U f st tr f ∅ x) with
        | some p1 => (decodeEllStar p1).map fun t ↦ t.2.1
        | none => none) = fun x ↦ some (st.label x) := by
      funext x
      rw [hextract x]
      dsimp only
      rw [decodeEllStar_ellStar]
      rfl
    rw [hfn]
    exact (Multiset.filterMap_map st.label some F.val).symm.trans (Multiset.filterMap_some _)
  have hFtr : (mf.filterMap fun lb ↦
      match extractWarmUpEllStar f lb with
      | some p1 => (decodeEllStar p1).map fun t ↦ t.2.2
      | none => none) = F.val.map tr.label := by
    simp only [mf, Multiset.filterMap_map, Function.comp_def]
    have hfn : (fun x : Fin n ↦
        match extractWarmUpEllStar f (warmUpLabel G U f st tr f ∅ x) with
        | some p1 => (decodeEllStar p1).map fun t ↦ t.2.2
        | none => none) = fun x ↦ some (tr.label x) := by
      funext x
      rw [hextract x]
      dsimp only
      rw [decodeEllStar_ellStar]
      rfl
    rw [hfn]
    exact (Multiset.filterMap_map tr.label some F.val).symm.trans (Multiset.filterMap_some _)
  unfold warmUpQuery
  dsimp only
  rw [hFids, hFst, hFtr]
  have haux := warmUpQueryAux_correct G U f st tr f hf ∅ F (Finset.disjoint_empty_left F)
    hFne hFcard (by simp)
  have hdel : deleteVertsGraph G ∅ = G := by
    ext u v
    simp [deleteVertsGraph_adj]
  simpa [hdel] using haux

/-- Appendix A main theorem (`sect:warm-up`, `main.tex:696-765`): for every `n`-vertex graph `G`,
nonempty terminal set `U`, and fault tolerance `f ≥ 1`, given any `f`-FT `s`-`t` connectivity
labeling schemes `st` for `G` and `stAux` for `auxTerminalGraph G U`, the recursive warm-up
scheme produces an `f`-FT Steiner connectivity labeling scheme for `(G, U)` with maximum label
length `O(|U|^{1 - 1 / 2^{f - 1}} · (st.maxLen + stAux.maxLen + f log n))` bits. -/
theorem thm_warmUp_steiner_labels (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hU : U.Nonempty) {f : ℕ} (hf : 1 ≤ f)
    (st : STConnLabelingScheme G f)
    (stAux : STConnLabelingScheme (auxTerminalGraph G U) f) :
    ∃ scheme : SteinerConnLabelingScheme G U f,
      (scheme.maxLen : ℝ) ≤
        5290000 * (U.card : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (f - 1)) *
          ((st.maxLen + (2 * stAux.maxLen + 2 * Nat.log 2 stAux.maxLen + 3) +
            f * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) := by
  let tr := terminalReachSchemeOfST G U f stAux
  let scheme : SteinerConnLabelingScheme G U f :=
    { label := warmUpLabel G U f st tr f ∅
      query := warmUpQuery n f st.query tr.query
      maxLen := warmUpBound n U.card f st.maxLen tr.maxLen f
      label_length_le := length_warmUpLabel_le G U hU hf st tr f hf ∅
      correct := warmUpQuery_correct G U hf st tr }
  refine ⟨scheme, ?_⟩
  have hlen := warmUpBound_le (n := n) (uCard := U.card) (f := f) (Mst := st.maxLen)
    (Mtr := tr.maxLen) (Finset.card_pos.mpr hU) f hf le_rfl
  dsimp only [scheme, warmUpWord, tr] at hlen ⊢
  rw [terminalReachSchemeOfST_maxLen] at hlen ⊢
  exact hlen

/-! ### Unconditional Non-Vacuity Witness on `cycleGraph 5` -/

/-- Unconditional non-vacuity witness instantiating `thm_warmUp_steiner_labels` on `cycleGraph 5`
with `U = {0, 2, 4}` and `f = 2`, exhibiting both a Steiner cut `{1, 3}` and a non-cut `{1, 2}`. -/
theorem witness_warmUp_cycle5 :
    ∃ scheme : SteinerConnLabelingScheme (SimpleGraph.cycleGraph 5) ({0, 2, 4} : Finset (Fin 5)) 2,
      scheme.query (({1, 3} : Finset (Fin 5)).val.map scheme.label) = true ∧
      scheme.query (({1, 2} : Finset (Fin 5)).val.map scheme.label) = false := by
  classical
  let G := SimpleGraph.cycleGraph 5
  let U : Finset (Fin 5) := {0, 2, 4}
  have hU : U.Nonempty := ⟨0, by simp [U]⟩
  obtain ⟨scheme, _⟩ := thm_warmUp_steiner_labels G U hU (by omega : 1 ≤ 2)
    (trivialSTConnScheme G 2) (trivialAuxSTConnScheme G U 2)
  refine ⟨scheme, ?_, ?_⟩
  · rw [scheme.correct {1, 3} ⟨1, by simp⟩ (by decide)]
    rw [isSteinerCut_iff, separates_iff]
    refine ⟨0, by simp [U], by decide, 2, by simp [U], by decide, fun hr ↦ ?_⟩
    obtain ⟨p, hp⟩ := reachableAvoid_iff.mp hr
    have hinv : ∀ {a d : Fin 5} (q : G.Walk a d),
        (∀ z ∈ q.support, z ∉ ({1, 3} : Finset (Fin 5))) →
        (a = 0 ∨ a = 4) → (d = 0 ∨ d = 4) := by
      intro a d q
      induction q with
      | nil => intro _ ha; exact ha
      | @cons x y z hxy _ ih =>
        intro hq hx
        have hy_not : y ∉ ({1, 3} : Finset (Fin 5)) := hq y (by simp)
        have hstep : y = 0 ∨ y = 4 := by
          have hxy' : (x - y : Fin 5) = 1 ∨ (y - x : Fin 5) = 1 :=
            SimpleGraph.cycleGraph_adj.mp hxy
          rcases hx with rfl | rfl <;> fin_cases y
          · left; rfl
          · exact (hy_not (by decide)).elim
          · exfalso; revert hxy'; decide
          · exact (hy_not (by decide)).elim
          · right; rfl
          · left; rfl
          · exact (hy_not (by decide)).elim
          · exfalso; revert hxy'; decide
          · exact (hy_not (by decide)).elim
          · right; rfl
        exact ih (fun z hz ↦ hq z (by simp [hz])) hstep
    have h2 := hinv p hp (Or.inl rfl)
    rcases h2 with h | h <;> exact absurd h (by decide)
  · rw [Bool.eq_false_iff]
    intro ht
    have hcut := (scheme.correct {1, 2} ⟨1, by simp⟩ (by decide)).mp ht
    rw [isSteinerCut_iff, separates_iff] at hcut
    obtain ⟨u₁, hu₁U, hu₁F, u₂, hu₂U, hu₂F, hnr⟩ := hcut
    have hu₁04 : u₁ = 0 ∨ u₁ = 4 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu₁U
      rcases hu₁U with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hu₁F (by simp)).elim
      · exact Or.inr rfl
    have hu₂04 : u₂ = 0 ∨ u₂ = 4 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu₂U
      rcases hu₂U with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hu₂F (by simp)).elim
      · exact Or.inr rfl
    have h04 : G.Adj 0 4 := SimpleGraph.cycleGraph_adj.mpr (by decide)
    have hreach : ReachableAvoid G {1, 2} u₁ u₂ := by
      rcases hu₁04 with rfl | rfl <;> rcases hu₂04 with rfl | rfl
      · exact ReachableAvoid.refl (by decide)
      · exact ReachableAvoid.of_adj h04 (by decide) (by decide)
      · exact ReachableAvoid.of_adj h04.symm (by decide) (by decide)
      · exact ReachableAvoid.refl (by decide)
    exact hnr hreach

end WarmUpAlgorithm

end Papers.arxiv_2506_23215

end
