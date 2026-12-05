module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "Communication complexity
   of pointer chasing via the fixed-set lemma", arXiv:2507.08919,
   https://arxiv.org/abs/2507.08919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2507_08919.FixedSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Round elimination and communication lower bounds for pointer chasing

This module formalizes the main theorem and corollaries of Emanuele Viola, *Communication
complexity of pointer chasing via the fixed-set lemma* (`arXiv:2507.08919`,
`pointer-chasing-fixed-set.tex:68-129`), together with the bridge to unrestricted deterministic
bit protocols `Cslib.Communication.Protocol`.

## Main results

* `Papers.arxiv_2507_08919.no_alternatingProtocol_pointerChasingFrom`: master round-elimination
  theorem with two-sided density budgets (`firstNeed`, `secondNeed`) and arbitrary starting
  pointer `p₀`, allowing empty rounds (`t = 0`).
* `Papers.arxiv_2507_08919.no_roundProtocol_pointerChasing`: **Theorem 1**
  (`pointer-chasing-fixed-set.tex:74-88`): no `k`-round protocol with non-empty rounds and
  communication at most `s` computes `k`-pointer-chasing on sets `A, B ⊆ [n]^n` fixed on
  `F_A, F_B` with unfixed densities at least `2 ^ (2 * s - n / 4 + |F|)` and `A[0]` alive.
* `Papers.arxiv_2507_08919.comm_gt_div_eight_of_computes`: `n / 8` lower bound on `A = B = [n]^n`
  for any `k` (`pointer-chasing-fixed-set.tex:68-70`).
* `Papers.arxiv_2507_08919.AlternatingProtocol.exists_ofProtocol`: simulation of any
  `Cslib.Communication.Protocol` of depth at most `k` by a `k`-round `AlternatingProtocol` of no
  greater communication.
* `Papers.arxiv_2507_08919.depth_gt_div_eight_of_run_eq_pointerChasing`,
  `Papers.arxiv_2507_08919.div_eight_lt_ecomplexityFun_pointerChasing`: unrestricted-round
  `n / 8` lower bound for `k = n / 8` (`pointer-chasing-fixed-set.tex:70-71`).
* `Papers.arxiv_2507_08919.nonvacuity_fullSpace_hypotheses`,
  `Papers.arxiv_2507_08919.nonvacuity_fixedRound_witness`: joint non-vacuity witnesses on
  intended-domain inputs and protocols.
-/

public section

namespace Papers.arxiv_2507_08919

open Cslib.Communication

/-! ### Master round-elimination theorem -/

private theorem two_rpow_le_of_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem le_zero_of_two_rpow_le_one {x : ℝ} (h : (2 : ℝ) ^ x ≤ 1) : x ≤ 0 := by
  have h1 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (0 : ℝ) := by simpa only [Real.rpow_zero] using h
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).mp h1

private theorem unfixedDensity_filter_ge_half {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → Fin n)} {F_A : Finset (Fin n)} {p₀ i : Fin n}
    (hfixA : IsFixedOn A F_A) (haliveA : IsAlive A p₀)
    (hcard : (A.card : ℝ) / (2 * (n : ℝ)) ≤ ((A.filter (fun a ↦ a p₀ = i)).card : ℝ)) :
    unfixedDensity A F_A / 2 ≤
      unfixedDensity (A.filter (fun a ↦ a p₀ = i)) (insert p₀ F_A) := by
  have hp₀_not : p₀ ∉ F_A := not_mem_of_isAlive (by simpa only [Fintype.card_fin] using hn)
    hfixA haliveA
  have hcard_ins : (insert p₀ F_A).card = F_A.card + 1 := Finset.card_insert_of_notMem hp₀_not
  have hcard_lt : F_A.card < n := by
    calc F_A.card < (insert p₀ F_A).card := by rw [hcard_ins]; omega
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hpow : (n : ℝ) ^ (n - F_A.card) = (n : ℝ) * (n : ℝ) ^ (n - (insert p₀ F_A).card) := by
    rw [hcard_ins, ← pow_succ']
    congr 1
    omega
  rw [unfixedDensity_eq, unfixedDensity_eq, Fintype.card_fin, hpow]
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ (n - (insert p₀ F_A).card) := by positivity
  have hmul : (A.card : ℝ) ≤ 2 * (n : ℝ) * ((A.filter (fun a ↦ a p₀ = i)).card : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hcard
    linarith
  rw [div_div, div_le_div_iff₀ (by positivity) hden_pos]
  nlinarith

/-- **Master round-elimination theorem**: for any balanced output bit `f` on `Fin n` (`n ≥ 2`),
any `k`-round protocol `P` (allowing empty `0`-bit rounds), and any starting coordinate `p₀`,
there are no sets `A, B ⊆ (Fin n → Fin n)` and fixed coordinate sets `F_A, F_B ⊆ Fin n` such that
`P` computes `pointerChasingFrom f p₀ k` on `A × B`, `A` is fixed on `F_A`, `B` is fixed on `F_B`,
`unfixedDensity A F_A ≥ 2 ^ (P.secondNeed - n / 4 + |F_A|)`,
`unfixedDensity B F_B ≥ 2 ^ (P.firstNeed - n / 4 + |F_B|)`, and `A[p₀]` is alive. -/
theorem no_alternatingProtocol_pointerChasingFrom {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (p₀ : Fin n) (A B : Finset (Fin n → Fin n)) (F_A F_B : Finset (Fin n))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, P.run b a = pointerChasingFrom f p₀ k a b)
    (hfixA : IsFixedOn A F_A) (hfixB : IsFixedOn B F_B)
    (hdensA : (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ)) ≤
        unfixedDensity A F_A)
    (hdensB : (2 : ℝ) ^ ((P.firstNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤
        unfixedDensity B F_B)
    (haliveA : IsAlive A p₀) : False := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  induction k generalizing p₀ A B F_A F_B with
  | zero =>
    have hB_pos : 0 < unfixedDensity B F_B :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hdensB
    obtain ⟨b, hb⟩ := nonempty_of_unfixedDensity_pos hB_pos
    obtain ⟨a, ha, hne⟩ := exists_ne_of_isAlive_of_isBalancedBit hn0 hbal haliveA (P b)
    have hEq := hcomp a ha b hb
    rw [AlternatingProtocol.run_zero, pointerChasingFrom_zero] at hEq
    exact hne hEq.symm
  | succ k ih =>
    -- Step 1: Fix Alice's most likely message leaf `(d, q)` and corresponding subset `B₀ ⊆ B`.
    let msg : BitTree (Fin n → Fin n)
        (AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k) := P
    obtain ⟨d, q, B₀, hleaf, hB₀_sub, heval, hcardB₀⟩ := msg.exists_leaf_subset_card_ge B
    have hd_le : d + q.secondNeed ≤ P.firstNeed := by
      rw [AlternatingProtocol.firstNeed_succ]
      exact hleaf.add_le_maxDepthAdd AlternatingProtocol.secondNeed
    have hB₀_dens :
        (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤
          unfixedDensity B₀ F_B := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hden_pos : (0 : ℝ) < (n : ℝ) ^ (n - F_B.card) := by positivity
      have hB_le : unfixedDensity B F_B ≤ (2 : ℝ) ^ d * unfixedDensity B₀ F_B := by
        rw [unfixedDensity_eq, unfixedDensity_eq, Fintype.card_fin, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        exact_mod_cast hcardB₀
      have hexp : (2 : ℝ) ^ d *
          (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤
          (2 : ℝ) ^ ((P.firstNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos]
        refine two_rpow_le_of_le ?_
        have hd_leR : (d : ℝ) + (q.secondNeed : ℝ) ≤ (P.firstNeed : ℝ) := by exact_mod_cast hd_le
        linarith
      have hmul_le : (2 : ℝ) ^ d *
          (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤
          (2 : ℝ) ^ d * unfixedDensity B₀ F_B :=
        hexp.trans (hdensB.trans hB_le)
      exact le_of_mul_le_mul_left hmul_le hpow_pos
    have hB₀_ne : B₀.Nonempty :=
      nonempty_of_unfixedDensity_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hB₀_dens)
    have hfixB₀ : IsFixedOn B₀ F_B := hfixB.mono hB₀_sub Finset.Subset.rfl
    -- Step 2: Apply the fixed-set lemma to `(B₀, F_B)` to obtain `(B', F_B')`.
    obtain ⟨B', F_B', hB'_sub, _, hFB_sub, hfixB', hB'_alive, hB'_grow⟩ :=
      exists_fixedSet_all_alive B₀ F_B hB₀_ne hfixB₀
    have hFB_card_le : F_B.card ≤ F_B'.card := Finset.card_le_card hFB_sub
    have hB'_dens :
        (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B'.card : ℝ)) ≤
          unfixedDensity B' F_B' := by
      have hstep : (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B'.card : ℝ)) =
          (2 : ℝ) ^ (F_B'.card - F_B.card) *
            (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (F_B'.card - F_B.card), ← Real.rpow_add two_pos]
        congr 1
        rw [Nat.cast_sub hFB_card_le]
        ring
      rw [hstep]
      exact (mul_le_mul_of_nonneg_left hB₀_dens (by positivity)).trans hB'_grow
    have hFB'_le : (F_B'.card : ℝ) ≤ (n : ℝ) / 4 := by
      have hle1 : (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + (F_B'.card : ℝ)) ≤ 1 :=
        hB'_dens.trans (unfixedDensity_le_one hfixB')
      have hle0 := le_zero_of_two_rpow_le_one hle1
      linarith [Nat.cast_nonneg (α := ℝ) q.secondNeed]
    -- Step 3: Pick an alive pointer `B'[i]` (`i ∉ F_B'`) with `ℙ_{a ∈ A}[a[p₀] = i] ≥ 1 / (2n)`.
    obtain ⟨i, hi_not, hcardA'⟩ := exists_alive_fiber_card_ge hn0 haliveA hFB'_le
    let A' := A.filter (fun a ↦ a p₀ = i)
    let F_A' := insert p₀ F_A
    have hfixA' : IsFixedOn A' F_A' := hfixA.insert_filter p₀ i
    have hA'_ne : A'.Nonempty := by
      have : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr haliveA.nonempty.card_pos
      have hpos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hcardA'
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    -- Step 4: Conclude directly when `k = 0`, or invoke the induction hypothesis when `k ≥ 1`.
    cases k with
    | zero =>
      obtain ⟨a, ha⟩ := hA'_ne
      obtain ⟨b, hb, hne⟩ :=
        exists_ne_of_isAlive_of_isBalancedBit hn0 hbal (hB'_alive i hi_not) (q a)
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hap₀ : a p₀ = i := (Finset.mem_filter.mp ha).2
      have hbB₀ : b ∈ B₀ := hB'_sub hb
      have hEq := hcomp a haA b (hB₀_sub hbB₀)
      rw [AlternatingProtocol.run_succ, heval b hbB₀, AlternatingProtocol.run_zero,
        pointerChasingFrom_succ, hap₀, pointerChasingFrom_zero] at hEq
      exact hne hEq.symm
    | succ k' =>
      have hq_le : 2 + q.firstNeed ≤ P.secondNeed := by
        rw [AlternatingProtocol.secondNeed_succ_succ]
        exact hleaf.le_maxWith (fun q' ↦ 2 + q'.firstNeed)
      have hp₀_not : p₀ ∉ F_A :=
        not_mem_of_isAlive (by simpa only [Fintype.card_fin] using hn) hfixA haliveA
      have hFA'_card : F_A'.card = F_A.card + 1 := Finset.card_insert_of_notMem hp₀_not
      have hA'_dens :
          (2 : ℝ) ^ ((q.firstNeed : ℝ) - (n : ℝ) / 4 + (F_A'.card : ℝ)) ≤
            unfixedDensity A' F_A' := by
        have hhalf := unfixedDensity_filter_ge_half hn hfixA haliveA hcardA'
        have hexp :
            (2 : ℝ) ^ ((q.firstNeed : ℝ) - (n : ℝ) / 4 + (F_A'.card : ℝ)) ≤
              (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ)) / 2 := by
          have hdiv :
              (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ)) / 2 =
              (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ) - 1) := by
            rw [Real.rpow_sub two_pos, Real.rpow_one]
          rw [hdiv]
          refine two_rpow_le_of_le ?_
          have hq_leR : 2 + (q.firstNeed : ℝ) ≤ (P.secondNeed : ℝ) := by exact_mod_cast hq_le
          have hFA'_cardR : (F_A'.card : ℝ) = (F_A.card : ℝ) + 1 := by exact_mod_cast hFA'_card
          linarith
        exact hexp.trans ((div_le_div_of_nonneg_right hdensA (by norm_num)).trans hhalf)
      refine ih q i B' A' F_B' F_A' ?_ hfixB' hfixA' hB'_dens hA'_dens (hB'_alive i hi_not)
      intro b hb a ha
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hap₀ : a p₀ = i := (Finset.mem_filter.mp ha).2
      have hbB₀ : b ∈ B₀ := hB'_sub hb
      have hEq := hcomp a haA b (hB₀_sub hbB₀)
      rw [AlternatingProtocol.run_succ, heval b hbB₀, pointerChasingFrom_succ, hap₀] at hEq
      exact hEq

/-! ### Theorem 1 and `n / 8` corollaries -/

/-- **Theorem 1** (`pointer-chasing-fixed-set.tex:74-88`): for even `n > 0` (any balanced output
bit `f`), there is no `k`-round protocol `P` with non-empty rounds and total communication at most
`s`, sets `A, B ⊆ [n]^n`, and fixed sets `F_A, F_B ⊆ [n]` such that:
(0) `P` computes `k`-pointer-chasing on `A × B`,
(1) `F_A` is fixed in `A` and `F_B` is fixed in `B`,
(2) `unfixedDensity A F_A ≥ 2 ^ (2 * s - n / 4 + |F_A|)` and similarly for `B`,
(3) `A[0]` is alive. -/
theorem no_roundProtocol_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k s : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hne : P.NonEmptyRounds) (hcomm : P.comm ≤ s)
    (A B : Finset (Fin n → Fin n)) (F_A F_B : Finset (Fin n))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, P.run b a = pointerChasing f (by omega) k a b)
    (hfixA : IsFixedOn A F_A) (hfixB : IsFixedOn B F_B)
    (hdensA : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ)) ≤ unfixedDensity A F_A)
    (hdensB : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤ unfixedDensity B F_B)
    (haliveA : IsAlive A ⟨0, by omega⟩) : False := by
  have h1 : (P.firstNeed : ℝ) ≤ (2 * s : ℝ) := by
    have := (P.firstNeed_le_two_mul_comm hne).trans (Nat.mul_le_mul_left 2 hcomm)
    exact_mod_cast this
  have h2 : (P.secondNeed : ℝ) ≤ (2 * s : ℝ) := by
    have := (P.secondNeed_le_two_mul_comm hne).trans (Nat.mul_le_mul_left 2 hcomm)
    exact_mod_cast this
  refine no_alternatingProtocol_pointerChasingFrom hn hbal P ⟨0, by omega⟩ A B F_A F_B
    (fun a ha b hb ↦ by simpa only [pointerChasing_eq_from] using hcomp a ha b hb)
    hfixA hfixB ?_ ?_ haliveA
  · exact (two_rpow_le_of_le (by linarith)).trans hdensA
  · exact (two_rpow_le_of_le (by linarith)).trans hdensB

/-- **Theorem 1 specialized to `firstBit`** (least-significant bit) for any even `n > 0`. -/
theorem no_roundProtocol_pointerChasing_firstBit {n : ℕ} (hn : 0 < n) (heven : Even n)
    {k s : ℕ} (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hne : P.NonEmptyRounds) (hcomm : P.comm ≤ s)
    (A B : Finset (Fin n → Fin n)) (F_A F_B : Finset (Fin n))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, P.run b a = pointerChasing firstBit hn k a b)
    (hfixA : IsFixedOn A F_A) (hfixB : IsFixedOn B F_B)
    (hdensA : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + (F_A.card : ℝ)) ≤ unfixedDensity A F_A)
    (hdensB : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + (F_B.card : ℝ)) ≤ unfixedDensity B F_B)
    (haliveA : IsAlive A ⟨0, hn⟩) : False := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  exact no_roundProtocol_pointerChasing hn2 (isBalancedBit_firstBit heven) P hne hcomm
    A B F_A F_B hcomp hfixA hfixB hdensA hdensB haliveA

/-- **`n / 8` lower bound for any `k`-round protocol** (`pointer-chasing-fixed-set.tex:68-70`):
taking `A = B = [n]^n` and `F_A = F_B = ∅` in Theorem 1, any `k`-round protocol with non-empty
rounds computing `k`-pointer-chasing on all inputs communicates strictly more than `n / 8` bits. -/
theorem comm_gt_div_eight_of_computes {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hne : P.NonEmptyRounds)
    (hcomp : ∀ a b : Fin n → Fin n, P.run b a = pointerChasing f (by omega) k a b) :
    (n : ℝ) / 8 < (P.comm : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hle
  push Not at hle
  have hdens : (2 : ℝ) ^ ((2 * P.comm : ℝ) - (n : ℝ) / 4 + ((∅ : Finset (Fin n)).card : ℝ)) ≤
      unfixedDensity (Finset.univ : Finset (Fin n → Fin n)) ∅ := by
    rw [unfixedDensity_univ_empty, Finset.card_empty, Nat.cast_zero, add_zero]
    calc (2 : ℝ) ^ ((2 * (P.comm : ℝ)) - (n : ℝ) / 4)
        ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_le_of_le (by linarith)
      _ = 1 := Real.rpow_zero 2
  exact no_roundProtocol_pointerChasing hn hbal P hne le_rfl Finset.univ Finset.univ ∅ ∅
    (fun a _ b _ ↦ hcomp a b) (isFixedOn_empty _) (isFixedOn_empty _) hdens hdens
    (isAlive_univ (α := Fin n) (by simpa only [Fintype.card_fin] using hn) (⟨0, by omega⟩ : Fin n))

/-- **Stronger lower bound allowing empty rounds**: for any `k`-round protocol `P` (even allowing
`0`-bit rounds) computing `k`-pointer-chasing on all inputs, `n / 4 < P.comm + k`.
In particular, when `k ≤ n / 8`, `n / 8 < P.comm`. -/
theorem comm_add_rounds_gt_div_four_of_computes {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hcomp : ∀ a b : Fin n → Fin n, P.run b a = pointerChasing f (by omega) k a b) :
    (n : ℝ) / 4 < (P.comm : ℝ) + (k : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hle
  push Not at hle
  have h1 : (P.firstNeed : ℝ) ≤ (n : ℝ) / 4 := by
    have hf : (P.firstNeed : ℝ) ≤ (P.comm : ℝ) + (k : ℝ) := by
      have := P.firstNeed_le_comm_add
      have hsub : k - 1 ≤ k := Nat.sub_le k 1
      exact_mod_cast this.trans (Nat.add_le_add_left hsub P.comm)
    linarith
  have h2 : (P.secondNeed : ℝ) ≤ (n : ℝ) / 4 := by
    have hs : (P.secondNeed : ℝ) ≤ (P.comm : ℝ) + (k : ℝ) := by
      exact_mod_cast P.secondNeed_le_comm_add
    linarith
  have hdensA : (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + ((∅ : Finset (Fin n)).card : ℝ)) ≤
      unfixedDensity (Finset.univ : Finset (Fin n → Fin n)) ∅ := by
    rw [unfixedDensity_univ_empty, Finset.card_empty, Nat.cast_zero, add_zero]
    calc (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4)
        ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_le_of_le (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hdensB : (2 : ℝ) ^ ((P.firstNeed : ℝ) - (n : ℝ) / 4 + ((∅ : Finset (Fin n)).card : ℝ)) ≤
      unfixedDensity (Finset.univ : Finset (Fin n → Fin n)) ∅ := by
    rw [unfixedDensity_univ_empty, Finset.card_empty, Nat.cast_zero, add_zero]
    calc (2 : ℝ) ^ ((P.firstNeed : ℝ) - (n : ℝ) / 4)
        ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_le_of_le (by linarith)
      _ = 1 := Real.rpow_zero 2
  exact no_alternatingProtocol_pointerChasingFrom hn hbal P ⟨0, by omega⟩
    Finset.univ Finset.univ ∅ ∅
    (fun a _ b _ ↦ by simpa only [pointerChasing_eq_from] using hcomp a b)
    (isFixedOn_empty _) (isFixedOn_empty _) hdensA hdensB
    (isAlive_univ (α := Fin n) (by simpa only [Fintype.card_fin] using hn) (⟨0, by omega⟩ : Fin n))

/-! ### Simulation of unrestricted `Cslib.Communication.Protocol` and `k = n / 8` lower bound -/

universe u w

/-- Whether a `Cslib.Communication.Protocol` does not begin with a Bob move. -/
def NotStartsWithBob {X Y Z : Type*} : Protocol X Y Z → Prop
  | .bob _ _ _ => False
  | _ => True

private def ofProtocolStep {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u},
      (p : Protocol X' Y' Z) → NotStartsWithBob p → p.depth ≤ k + 1 →
      AlternatingProtocol X' Y' Z k) :
    (p : Protocol X Y Z) → p.depth ≤ k + 1 → BitTree X (AlternatingProtocol Y X Z k)
  | .output z, _ => .leaf (rec (Protocol.output z) trivial (Nat.zero_le _))
  | .bob s p₀ p₁, hp =>
      .leaf (rec (Protocol.bob s p₀ p₁).swap trivial (by simpa only [Protocol.depth_swap] using hp))
  | .alice s p₀ p₁, hp =>
      .branch s
        (ofProtocolStep k rec p₀ (by simp only [Protocol.depth_alice] at hp; omega))
        (ofProtocolStep k rec p₁ (by simp only [Protocol.depth_alice] at hp; omega))

private theorem eval_ofProtocolStep_run {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u},
      (p : Protocol X' Y' Z) → NotStartsWithBob p → p.depth ≤ k + 1 →
      AlternatingProtocol X' Y' Z k)
    (hrec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z) (hnb : NotStartsWithBob p)
      (hp : p.depth ≤ k + 1) (x : X') (y : Y'), (rec p hnb hp).run x y = p.run x y) :
    ∀ (p : Protocol X Y Z) (hp : p.depth ≤ k + 1) (x : X) (y : Y),
      ((ofProtocolStep k rec p hp).eval x).run y x = p.run x y
  | .output z, _, x, y => by
    simp only [ofProtocolStep, BitTree.eval_leaf]
    exact hrec (Protocol.output z) trivial (Nat.zero_le _) y x
  | .bob s p₀ p₁, hp, x, y => by
    simp only [ofProtocolStep, BitTree.eval_leaf]
    rw [hrec (Protocol.bob s p₀ p₁).swap trivial _ y x, Protocol.run_swap]
  | .alice s p₀ p₁, hp, x, y => by
    simp only [ofProtocolStep, BitTree.eval_branch, Protocol.run_alice]
    cases s x
    · exact eval_ofProtocolStep_run k rec hrec p₀ _ x y
    · exact eval_ofProtocolStep_run k rec hrec p₁ _ x y

private theorem maxDepthAdd_ofProtocolStep_le {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u},
      (p : Protocol X' Y' Z) → NotStartsWithBob p → p.depth ≤ k + 1 →
      AlternatingProtocol X' Y' Z k)
    (hrec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z) (hnb : NotStartsWithBob p)
      (hp : p.depth ≤ k + 1), (rec p hnb hp).comm ≤ p.depth) :
    ∀ (p : Protocol X Y Z) (hp : p.depth ≤ k + 1),
      (ofProtocolStep k rec p hp).maxDepthAdd AlternatingProtocol.comm ≤ p.depth
  | .output z, _ => by
    simp only [ofProtocolStep, BitTree.maxDepthAdd_leaf]
    simpa only [Protocol.depth_output] using hrec (Protocol.output z) trivial (Nat.zero_le _)
  | .bob s p₀ p₁, hp => by
    simp only [ofProtocolStep, BitTree.maxDepthAdd_leaf]
    simpa only [Protocol.depth_swap] using
      hrec (Protocol.bob s p₀ p₁).swap trivial (by simpa only [Protocol.depth_swap] using hp)
  | .alice s p₀ p₁, hp => by
    simp only [ofProtocolStep, BitTree.maxDepthAdd_branch, Protocol.depth_alice]
    have h₀ := maxDepthAdd_ofProtocolStep_le k rec hrec p₀
      (by simp only [Protocol.depth_alice] at hp; omega)
    have h₁ := maxDepthAdd_ofProtocolStep_le k rec hrec p₁
      (by simp only [Protocol.depth_alice] at hp; omega)
    omega

/-- Simulate a `Cslib.Communication.Protocol` `p` not starting with Bob, of depth at most `k + 1`,
as a `k`-round `AlternatingProtocol` (allowing empty rounds) with identical output and
communication at most `p.depth`. -/
def AlternatingProtocol.ofProtocol {Z : Type w} :
    (k : ℕ) → {X Y : Type u} → (p : Protocol X Y Z) → NotStartsWithBob p → p.depth ≤ k + 1 →
      AlternatingProtocol X Y Z k
  | 0, _, _, .output z, _, _ => AlternatingProtocol.output (fun _ ↦ z)
  | 0, _, _, .alice s (.output z₀) (.output z₁), _, _ =>
      AlternatingProtocol.output (fun x ↦ cond (s x) z₁ z₀)
  | 0, _, _, .alice _ (.alice _ _ _) _, _, hd =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.bob _ _ _) _, _, hd =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .alice _ (.output _) (.alice _ _ _), _, hd =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.output _) (.bob _ _ _), _, hd =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .bob _ _ _, hnb, _ => absurd hnb id
  | k + 1, _, _, .output z, _, _ =>
      AlternatingProtocol.round (.leaf (ofProtocol k (.output z) trivial (Nat.zero_le _)))
  | k + 1, _, _, .bob _ _ _, hnb, _ => absurd hnb id
  | k + 1, _, _, .alice s p₀ p₁, _, hd =>
      AlternatingProtocol.round (.branch s
        (ofProtocolStep k (fun p hnb hp ↦ ofProtocol k p hnb hp) p₀
          (by simp only [Protocol.depth_alice] at hd; omega))
        (ofProtocolStep k (fun p hnb hp ↦ ofProtocol k p hnb hp) p₁
          (by simp only [Protocol.depth_alice] at hd; omega)))

theorem AlternatingProtocol.run_ofProtocol {Z : Type w} :
    ∀ (k : ℕ) {X Y : Type u} (p : Protocol X Y Z) (hnb : NotStartsWithBob p)
      (hd : p.depth ≤ k + 1) (x : X) (y : Y),
      (ofProtocol k p hnb hd).run x y = p.run x y
  | 0, _, _, .output z, _, _, _, _ => by simp only [ofProtocol, run_output, Protocol.run_output]
  | 0, _, _, .alice s (.output z₀) (.output z₁), _, _, x, _ => by
      simp only [ofProtocol, run_output, Protocol.run_alice, Protocol.run_output]
  | 0, _, _, .alice _ (.alice _ _ _) _, _, hd, _, _ =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.bob _ _ _) _, _, hd, _, _ =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .alice _ (.output _) (.alice _ _ _), _, hd, _, _ =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.output _) (.bob _ _ _), _, hd, _, _ =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .bob _ _ _, hnb, _, _, _ => absurd hnb id
  | k + 1, _, _, .output z, _, _, x, y => by
      simp only [ofProtocol, run_round, BitTree.eval_leaf]
      exact run_ofProtocol k (Protocol.output z) trivial (Nat.zero_le _) y x
  | k + 1, _, _, .bob _ _ _, hnb, _, _, _ => absurd hnb id
  | k + 1, _, _, .alice s p₀ p₁, _, hd, x, y => by
      simp only [ofProtocol, run_round, BitTree.eval_branch, Protocol.run_alice]
      cases s x
      · exact eval_ofProtocolStep_run k (fun p hnb hp ↦ ofProtocol k p hnb hp)
          (fun p hnb hp x' y' ↦ run_ofProtocol k p hnb hp x' y') p₀ _ x y
      · exact eval_ofProtocolStep_run k (fun p hnb hp ↦ ofProtocol k p hnb hp)
          (fun p hnb hp x' y' ↦ run_ofProtocol k p hnb hp x' y') p₁ _ x y

theorem AlternatingProtocol.comm_ofProtocol_le {Z : Type w} :
    ∀ (k : ℕ) {X Y : Type u} (p : Protocol X Y Z) (hnb : NotStartsWithBob p)
      (hd : p.depth ≤ k + 1),
      (ofProtocol k p hnb hd).comm ≤ p.depth
  | 0, _, _, .output _, _, _ => by
      simp only [ofProtocol, comm_output, Protocol.depth_output, le_rfl]
  | 0, _, _, .alice _ (.output _) (.output _), _, _ => by
      simp only [ofProtocol, comm_output, Nat.zero_le]
  | 0, _, _, .alice _ (.alice _ _ _) _, _, hd =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.bob _ _ _) _, _, hd =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .alice _ (.output _) (.alice _ _ _), _, hd =>
      absurd hd (by simp only [Protocol.depth_alice]; omega)
  | 0, _, _, .alice _ (.output _) (.bob _ _ _), _, hd =>
      absurd hd (by simp only [Protocol.depth_alice, Protocol.depth_bob]; omega)
  | 0, _, _, .bob _ _ _, hnb, _ => absurd hnb id
  | k + 1, _, _, .output z, _, _ => by
      simp only [ofProtocol, comm_round, BitTree.maxDepthAdd_leaf]
      simpa only [Protocol.depth_output] using
        comm_ofProtocol_le k (Protocol.output z) trivial (Nat.zero_le _)
  | k + 1, _, _, .bob _ _ _, hnb, _ => absurd hnb id
  | k + 1, _, _, .alice s p₀ p₁, _, hd => by
      simp only [ofProtocol, comm_round, BitTree.maxDepthAdd_branch, Protocol.depth_alice]
      have h₀ := maxDepthAdd_ofProtocolStep_le k (fun p hnb hp ↦ ofProtocol k p hnb hp)
        (fun p hnb hp ↦ comm_ofProtocol_le k p hnb hp) p₀
        (by simp only [Protocol.depth_alice] at hd; omega)
      have h₁ := maxDepthAdd_ofProtocolStep_le k (fun p hnb hp ↦ ofProtocol k p hnb hp)
        (fun p hnb hp ↦ comm_ofProtocol_le k p hnb hp) p₁
        (by simp only [Protocol.depth_alice] at hd; omega)
      omega

/-- Any deterministic bit protocol `p : Cslib.Communication.Protocol X Y Z` of depth at most `k`
(regardless of who speaks first or how many rounds it uses) is simulated by a `k`-round
`AlternatingProtocol` of total communication at most `p.depth`. -/
theorem AlternatingProtocol.exists_ofProtocol {X Y : Type u} {Z : Type w} (k : ℕ)
    (p : Protocol X Y Z) (hd : p.depth ≤ k) :
    ∃ P : AlternatingProtocol X Y Z k,
      P.comm ≤ p.depth ∧ ∀ x y, P.run x y = p.run x y := by
  cases p with
  | output z =>
    exact ⟨ofProtocol k (.output z) trivial (Nat.zero_le _),
      comm_ofProtocol_le k (.output z) trivial _,
      fun x y ↦ run_ofProtocol k (.output z) trivial _ x y⟩
  | alice s p₀ p₁ =>
    exact ⟨ofProtocol k (.alice s p₀ p₁) trivial (by omega),
      comm_ofProtocol_le k (.alice s p₀ p₁) trivial _,
      fun x y ↦ run_ofProtocol k (.alice s p₀ p₁) trivial _ x y⟩
  | bob s p₀ p₁ =>
    cases k with
    | zero =>
      simp only [Protocol.depth_bob] at hd
      omega
    | succ k' =>
      have hsw : (Protocol.bob s p₀ p₁ : Protocol X Y Z).swap.depth ≤ k' + 1 := by
        simpa only [Protocol.depth_swap] using hd
      refine ⟨AlternatingProtocol.round
        (.leaf (ofProtocol k' (Protocol.bob s p₀ p₁).swap trivial hsw)), ?_, fun x y ↦ ?_⟩
      · simpa only [comm_round, BitTree.maxDepthAdd_leaf, Protocol.depth_swap] using
          comm_ofProtocol_le k' (Protocol.bob s p₀ p₁).swap trivial hsw
      · simpa only [run_round, BitTree.eval_leaf, Protocol.run_swap] using
          run_ofProtocol k' (Protocol.bob s p₀ p₁).swap trivial hsw y x

/-- **Unrestricted-round `n / 8` lower bound for `(n / 8)`-pointer chasing**
(`pointer-chasing-fixed-set.tex:70-71`): any deterministic bit protocol
`p : Cslib.Communication.Protocol` (regardless of the number of rounds or first speaker)
computing `(n / 8)`-pointer chasing on all inputs has depth strictly greater than `n / 8`. -/
theorem depth_gt_div_eight_of_run_eq_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f)
    {p : Protocol (Fin n → Fin n) (Fin n → Fin n) Bool}
    (hp : ∀ a b : Fin n → Fin n, p.run b a = pointerChasing f (by omega) (n / 8) a b) :
    n / 8 < p.depth := by
  by_contra hle
  push Not at hle
  obtain ⟨P, hcomm, hrun⟩ := AlternatingProtocol.exists_ofProtocol (n / 8) p hle
  have hgt := comm_add_rounds_gt_div_four_of_computes hn hbal P (fun a b ↦ by rw [hrun, hp])
  have hnat : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
  have hbound : (P.comm : ℝ) + ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
    have hc : (P.comm : ℝ) ≤ ((n / 8 : ℕ) : ℝ) := by exact_mod_cast hcomm.trans hle
    have h8 : 8 * ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-- Real-valued version of `depth_gt_div_eight_of_run_eq_pointerChasing`: `(n : ℝ) / 8 < p.depth`
for every even `n ≥ 2` and every deterministic protocol computing `(n / 8)`-pointer chasing. -/
theorem real_div_eight_lt_depth_of_run_eq_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f)
    {p : Protocol (Fin n → Fin n) (Fin n → Fin n) Bool}
    (hp : ∀ a b : Fin n → Fin n, p.run b a = pointerChasing f (by omega) (n / 8) a b) :
    (n : ℝ) / 8 < (p.depth : ℝ) := by
  have hlt : n / 8 + 1 ≤ p.depth := depth_gt_div_eight_of_run_eq_pointerChasing hn hbal hp
  have hdiv : n < 8 * (n / 8 + 1) := by omega
  have hdivR : (n : ℝ) < 8 * ((n / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hltR : ((n / 8 + 1 : ℕ) : ℝ) ≤ (p.depth : ℝ) := by exact_mod_cast hlt
  linarith

/-- **Communication complexity lower bound on `Cslib.Communication.Protocol.ecomplexityFun`**:
for every even `n ≥ 2` and balanced bit `f`, the unrestricted deterministic communication
complexity of `(n / 8)`-pointer chasing exceeds `n / 8`. -/
theorem div_eight_lt_ecomplexityFun_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) :
    ((n / 8 : ℕ) : ℕ∞) <
      Protocol.ecomplexityFun (fun b a : Fin n → Fin n ↦ pointerChasing f (by omega) (n / 8) a b)
    := by
  have hle : ((n / 8 + 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexityFun
        (fun b a : Fin n → Fin n ↦ pointerChasing f (by omega) (n / 8) a b) := by
    rw [Protocol.le_ecomplexityFun_iff]
    intro p hp
    have hlt := depth_gt_div_eight_of_run_eq_pointerChasing hn hbal
      (fun a b ↦ congrFun (congrFun hp b) a)
    exact_mod_cast hlt
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (n / 8)) hle

/-! ### Non-vacuity and sharpness witnesses -/

/-- Joint non-vacuity witness for conditions (1)–(3) of Theorem 1 on every even `n ≥ 2` with
`s = n / 8`, `A = B = [n]^n`, and `F_A = F_B = ∅`. -/
theorem nonvacuity_fullSpace_hypotheses {n : ℕ} (hn : 0 < n) (heven : Even n) :
    IsBalancedBit (firstBit (n := n)) ∧
    IsFixedOn (Finset.univ : Finset (Fin n → Fin n)) ∅ ∧
    (2 : ℝ) ^ ((2 * ((n / 8 : ℕ) : ℝ)) - (n : ℝ) / 4 + ((∅ : Finset (Fin n)).card : ℝ)) ≤
      unfixedDensity (Finset.univ : Finset (Fin n → Fin n)) ∅ ∧
    IsAlive (Finset.univ : Finset (Fin n → Fin n)) ⟨0, hn⟩ := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨isBalancedBit_firstBit heven, isFixedOn_empty _, ?_,
    isAlive_univ (α := Fin n) (by simpa only [Fintype.card_fin] using hn2) (⟨0, hn⟩ : Fin n)⟩
  rw [unfixedDensity_univ_empty, Finset.card_empty, Nat.cast_zero, add_zero]
  have h8 : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
  have h8R : 8 * ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8
  calc (2 : ℝ) ^ ((2 * ((n / 8 : ℕ) : ℝ)) - (n : ℝ) / 4)
      ≤ (2 : ℝ) ^ (0 : ℝ) := two_rpow_le_of_le (by linarith)
    _ = 1 := Real.rpow_zero 2

/-- Non-vacuity witness showing `AlternatingProtocol` with `NonEmptyRounds` is inhabited for
`n = 8`, `k = 1`, `s = 1` (a `1`-round protocol sending `1` bit via `fixedRound`). -/
theorem nonvacuity_fixedRound_witness :
    ∃ P : AlternatingProtocol (Fin 8 → Fin 8) (Fin 8 → Fin 8) Bool 1,
      P.NonEmptyRounds ∧ P.comm = 1 := by
  refine ⟨AlternatingProtocol.fixedRound 1
    (fun b _ ↦ firstBit (b 0))
    (fun m ↦ AlternatingProtocol.output (fun a ↦ m 0 && firstBit (a 0))), ?_, ?_⟩
  · exact AlternatingProtocol.nonEmptyRounds_fixedRound (by omega) _ _
      (fun _ ↦ AlternatingProtocol.nonEmptyRounds_output _)
  · exact AlternatingProtocol.comm_fixedRound_const _ _
      (fun _ ↦ AlternatingProtocol.comm_output _)

end Papers.arxiv_2507_08919
