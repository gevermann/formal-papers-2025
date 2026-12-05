module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Papers.toc_v021a009.CommutativeRand
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.IntervalProg
public import Papers.toc_v021a009.LongRange
public import Papers.toc_v021a009.SmallZeros
public import Papers.toc_v021a009.TwoZeros
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Greedy Column Ordering (Lemma 3.6, Part B)

This module proves Part B (the deterministic `O(n log^4 n)`-time greedy column-partitioning
algorithm producing an `O(n + z)`-wire regular circuit) of Lemma 3.6 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing, Vol. 21,
Article 9, 2025, `doi:10.4086/toc.2025.v021a009`).
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits Cslib.Algorithms.Lean

/-! ## Log-Cube and Padding Bounds -/

/-- Auxiliary log-cube bound: `(max 1 (Nat.log 2 n))^3 ≤ 4 * n` for all `n ≥ 1`. -/
theorem max_log_cube_le (n : ℕ) (hn : 1 ≤ n) : (max 1 (Nat.log 2 n)) ^ 3 ≤ 4 * n := by
  have hpow : ∀ k : ℕ, k ^ 3 ≤ 4 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k ≤ 5
      · interval_cases k <;> norm_num
      · have hk6 : 6 ≤ k := by omega
        have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
          have hk2 : 6 * k ^ 2 ≤ k ^ 3 := by nlinarith
          nlinarith
        calc
          (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
          _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 1) := by ring
  by_cases h0 : Nat.log 2 n = 0
  · simp [h0]; omega
  · have hmax : max 1 (Nat.log 2 n) = Nat.log 2 n := max_eq_right (by omega)
    rw [hmax]
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc
      (Nat.log 2 n) ^ 3 ≤ 4 * 2 ^ Nat.log 2 n := hpow (Nat.log 2 n)
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 h2

/-- Padding `t ≤ n * max 1 (Nat.log 2 n)` increases `max 1 (Nat.log 2 ·)` by at most a factor of
`3`. -/
theorem padded_log_le {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n * max 1 (Nat.log 2 n)) :
    max 1 (Nat.log 2 t) ≤ 3 * max 1 (Nat.log 2 n) := by
  set L := max 1 (Nat.log 2 n)
  have hLpos : 1 ≤ L := le_max_left 1 _
  have hLn : L ≤ n := by
    by_cases h0 : Nat.log 2 n = 0
    · simp [L, h0, hn]
    · have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      have : L = Nat.log 2 n := max_eq_right (by omega)
      omega
  have ht2 : t ≤ n * n := ht.trans (Nat.mul_le_mul_left n hLn)
  have hn_lt : n < 2 ^ (L + 1) := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : Nat.log 2 n + 1 ≤ L + 1 := Nat.add_le_add_right (le_max_right 1 _) 1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have ht_lt : t < 2 ^ (2 * L + 2) := by
    calc
      t ≤ n * n := ht2
      _ < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul'' hn_lt hn_lt
      _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
  have hlog : Nat.log 2 t ≤ 2 * L + 1 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have h := Nat.log_lt_of_lt_pow ht0 ht_lt
      omega
  omega

/-! ## Timed Greedy Column-Ordering Loop -/

/-- Scan `rem` for the first column `c` that has `B i c = true` for every `i ∈ R`, returning
`some (c, rest)` if found or `none` otherwise, charging `(R.length + 1)` ticks per column
inspected. -/
def findCompatibleCol {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool) (R : List (Fin m)) :
    List (Fin t) → TimeM ℕ (Option (Fin t × List (Fin t)))
  | [] => pure none
  | c :: cs => do
    TimeM.tick (R.length + 1)
    if R.all (fun i ↦ B i c) then
      pure (some (c, cs))
    else
      match ← findCompatibleCol B R cs with
      | none => pure none
      | some (c', rest) => pure (some (c', c :: rest))

private theorem findCompatibleCol_spec {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool)
    (R : List (Fin m)) :
    ∀ rem : List (Fin t),
      ((findCompatibleCol B R rem).ret = none →
        (∀ c ∈ rem, ∃ i ∈ R, B i c = false) ∧
        (findCompatibleCol B R rem).time = rem.length * (R.length + 1)) ∧
      (∀ c rest, (findCompatibleCol B R rem).ret = some (c, rest) →
        (∀ i ∈ R, B i c = true) ∧
        rem.Perm (c :: rest) ∧
        (findCompatibleCol B R rem).time ≤
          ((rem.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).length + 1) * (R.length + 1)) := by
  intro rem
  induction rem with
  | nil =>
    constructor
    · intro _; exact ⟨fun _ h ↦ (by cases h), by simp [findCompatibleCol]⟩
    · intro _ _ h; simp [findCompatibleCol] at h
  | cons c cs ih =>
    by_cases hgood : R.all (fun i ↦ B i c) = true
    · have hret : (findCompatibleCol B R (c :: cs)).ret = some (c, cs) := by
        simp [findCompatibleCol, hgood]
      have htime : (findCompatibleCol B R (c :: cs)).time = R.length + 1 := by
        simp [findCompatibleCol, hgood]
      constructor
      · intro h; rw [hret] at h; cases h
      · intro c' rest h
        rw [hret] at h
        have hp : (c, cs) = (c', rest) := Option.some.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        refine ⟨fun i hi ↦ List.all_eq_true.mp hgood i hi, List.Perm.refl _, ?_⟩
        rw [htime]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · have hbad : ∃ i ∈ R, B i c = false := by
        have hfalse : R.all (fun i ↦ B i c) = false := Bool.eq_false_iff.mpr hgood
        rw [List.all_eq_false] at hfalse
        obtain ⟨i, hi, hbi⟩ := hfalse
        exact ⟨i, hi, Bool.eq_false_iff.mpr hbi⟩
      have hdec : decide (∃ i ∈ R, B i c = false) = true := decide_eq_true hbad
      cases hrec : (findCompatibleCol B R cs).ret with
      | none =>
        have hret : (findCompatibleCol B R (c :: cs)).ret = none := by
          simp [findCompatibleCol, hgood, hrec]
        have htime : (findCompatibleCol B R (c :: cs)).time =
            (R.length + 1) + (findCompatibleCol B R cs).time := by
          simp [findCompatibleCol, hgood, hrec]
        obtain ⟨hcs_bad, hcs_time⟩ := ih.1 hrec
        constructor
        · intro _
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hbad
            · exact hcs_bad x hx'
          · rw [htime, hcs_time, List.length_cons, Nat.succ_mul]
            omega
        · intro _ _ h; rw [hret] at h; cases h
      | some p =>
        rcases p with ⟨c', rest⟩
        have hret : (findCompatibleCol B R (c :: cs)).ret = some (c', c :: rest) := by
          simp [findCompatibleCol, hgood, hrec]
        have htime : (findCompatibleCol B R (c :: cs)).time =
            (R.length + 1) + (findCompatibleCol B R cs).time := by
          simp [findCompatibleCol, hgood, hrec]
        obtain ⟨hc', hperm, hcs_time⟩ := ih.2 c' rest hrec
        constructor
        · intro h; rw [hret] at h; cases h
        · intro c'' rest' h
          rw [hret] at h
          have hp : (c', c :: rest) = (c'', rest') := Option.some.inj h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          refine ⟨hc', (hperm.cons c).trans (List.Perm.swap c' c rest), ?_⟩
          rw [htime]
          simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
          have : ((cs.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).length + 1 + 1) *
              (R.length + 1) =
            (R.length + 1) +
              ((cs.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).length + 1) *
                (R.length + 1) := by ring
          omega

/-- Deterministic greedy column-partitioning loop for Lemma 3.6.
Maintains `pickedRev` (chosen prefix in reverse order), remaining zero-columns `remZ`, and
remaining all-one columns `remO`, returning `(P, Q)` where `P` has no two same-row zeroes within
distance `W` and `Q.length ≤ W^2`. -/
def greedyLoop {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool)
    (colZeroes : Fin t → List (Fin m)) (W : ℕ) :
    ℕ → List (Fin t) → List (Fin t) → List (Fin t) → TimeM ℕ (List (Fin t) × List (Fin t))
  | 0, pickedRev, remZ, remO => pure (pickedRev.reverse ++ remO, remZ)
  | fuel + 1, pickedRev, remZ, remO => do
    let winCols := pickedRev.take W
    TimeM.tick (2 * W + 1)
    let winZeroSum := (winCols.map fun c ↦ (colZeroes c).length).sum
    if W < winZeroSum then
      match remO with
      | [] => pure (pickedRev.reverse, remZ)
      | c :: remO' => greedyLoop B colZeroes W fuel (c :: pickedRev) remZ remO'
    else
      let R := winCols.flatMap colZeroes
      TimeM.tick (W + R.length)
      match ← findCompatibleCol B R remZ with
      | none => pure (pickedRev.reverse ++ remO, remZ)
      | some (c, remZ') => greedyLoop B colZeroes W fuel (c :: pickedRev) remZ' remO

/-- No two zeroes in the same row of `B` appear at distance `≤ W` in column list `P`. -/
@[expose] def NoCloseZeroes {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool) (W : ℕ)
    (P : List (Fin t)) : Prop :=
  ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
    a < b → b - a ≤ W → ∀ i : Fin m, ¬ (B i P[a] = false ∧ B i P[b] = false)

private theorem noCloseZeroes_append_ones {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool)
    (W : ℕ) (P O : List (Fin t)) (hP : NoCloseZeroes B W P)
    (hO : ∀ c ∈ O, ∀ i : Fin m, B i c = true) :
    NoCloseZeroes B W (P ++ O) := by
  intro a b ha hb hab hdist i ⟨h1, h2⟩
  by_cases hbP : b < P.length
  · have haP : a < P.length := by omega
    rw [List.getElem_append_left haP] at h1
    rw [List.getElem_append_left hbP] at h2
    exact hP a b haP hbP hab hdist i ⟨h1, h2⟩
  · have hmem : (P ++ O)[b] ∈ O := by
      rw [List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    have ht := hO _ hmem i
    rw [ht] at h2
    cases h2

private theorem sum_take_le_rev_append {α : Type} (l : List α) (x : α) (f : α → ℕ)
    (k : ℕ) (hk : k ≤ l.length) :
    (((x :: l).reverse).take k).map f = (l.reverse.take k).map f := by
  rw [List.reverse_cons, List.take_append_of_le_length (by simpa using hk)]

private theorem greedyLoop_spec {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool)
    (colZeroes : Fin t → List (Fin m)) (W : ℕ) (hW : 1 ≤ W)
    (hcz_mem : ∀ c i, i ∈ colZeroes c ↔ B i c = false)
    (hcz_nd : ∀ c, (colZeroes c).Nodup)
    (hrow_le : ∀ i, rowZeroCount B i ≤ W)
    (hz_le : zeroCount B ≤ t) :
    ∀ (fuel : ℕ) (pickedRev remZ remO : List (Fin t)),
      remZ.length + remO.length ≤ fuel →
      (pickedRev ++ remZ ++ remO).Perm (List.finRange t) →
      (∀ c ∈ remZ, 1 ≤ (colZeroes c).length) →
      (∀ c ∈ remO, ∀ i : Fin m, B i c = true) →
      (∀ k ≤ pickedRev.length,
        k ≤ ((pickedRev.reverse.take k).map fun c ↦ (colZeroes c).length).sum) →
      NoCloseZeroes B W pickedRev.reverse →
      let res := greedyLoop B colZeroes W fuel pickedRev remZ remO
      (res.ret.1 ++ res.ret.2).Perm (List.finRange t) ∧
      NoCloseZeroes B W res.ret.1 ∧
      res.ret.2.length ≤ W ^ 2 ∧
      res.time ≤ (remZ.length + remO.length + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pickedRev remZ remO hfuel hperm _ _ _ hnc
    have hZ0 : remZ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hO0 : remO = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hZ0 hO0
    simp only [greedyLoop, TimeM.ret_pure, TimeM.time_pure, List.append_nil, List.length_nil]
    refine ⟨?_, hnc, Nat.zero_le _, Nat.zero_le _⟩
    exact (List.reverse_perm pickedRev).trans (by simpa using hperm)
  | succ fuel ih =>
    intro pickedRev remZ remO hfuel hperm hZ hO hsurplus hnc
    let P := pickedRev.reverse
    have hPlen : P.length = pickedRev.length := List.length_reverse
    let winCols := pickedRev.take W
    let winZeroSum := (winCols.map fun c ↦ (colZeroes c).length).sum
    have hperm_P : (P ++ remZ ++ remO).Perm (List.finRange t) := by
      have h1 : (P ++ remZ).Perm (pickedRev ++ remZ) :=
        (List.reverse_perm pickedRev).append_right remZ
      exact (h1.append_right remO).trans hperm
    have htot_len : P.length + remZ.length + remO.length = t := by
      have h1 := hperm_P.length_eq
      simp only [List.length_append, List.length_finRange] at h1
      exact h1
    have hnodup_all : (P ++ remZ ++ remO).Nodup := hperm_P.nodup_iff.mpr (List.nodup_finRange t)
    have hnodup_Z : remZ.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnodup_all).1).2.1
    have hwin_perm : winCols.Perm (P.drop (P.length - W)) := by
      have hrev : (P.drop (P.length - W)).reverse = pickedRev.take W := by
        dsimp only [P]
        rw [List.reverse_drop, List.reverse_reverse, List.length_reverse]
        by_cases hleW : W ≤ pickedRev.length
        · have hsub : pickedRev.length - (pickedRev.length - W) = W := by omega
          rw [hsub]
        · have hsub : pickedRev.length - (pickedRev.length - W) = pickedRev.length := by omega
          rw [hsub, List.take_length, List.take_of_length_le (by omega)]
      change (pickedRev.take W).Perm (P.drop (P.length - W))
      rw [← hrev]
      exact List.reverse_perm _
    have hwin_sum_eq :
        winZeroSum = ((P.drop (P.length - W)).map fun c ↦ (colZeroes c).length).sum :=
      (hwin_perm.map _).sum_eq
    have hstep_cost : 2 * W + 1 + (W + W) + (W ^ 2 + 1) * (W + 1) ≤
        2 * W ^ 3 + 7 * W ^ 2 + 1 := by
      have h1 : W ≤ W ^ 2 := by nlinarith
      have h2 : W ^ 2 ≤ W ^ 3 := by nlinarith
      nlinarith
    by_cases hbig : W < winZeroSum
    · have hP_surplus : P.length + 1 ≤ (P.map fun c ↦ (colZeroes c).length).sum := by
        have hsplit : P = P.take (P.length - W) ++ P.drop (P.length - W) :=
          (List.take_append_drop _ _).symm
        have hsum_split : (P.map fun c ↦ (colZeroes c).length).sum =
            ((P.take (P.length - W)).map fun c ↦ (colZeroes c).length).sum +
              ((P.drop (P.length - W)).map fun c ↦ (colZeroes c).length).sum := by
          conv_lhs => rw [hsplit]
          rw [List.map_append, List.sum_append]
        rw [hsum_split, ← hwin_sum_eq]
        by_cases hleW : P.length ≤ W
        · omega
        · have hpre := hsurplus (P.length - W) (by omega)
          change P.length - W ≤ ((P.take (P.length - W)).map fun c ↦ (colZeroes c).length).sum
            at hpre
          omega
      have hsum_all_zeroes :
          ((P ++ remZ ++ remO).map fun c ↦ (colZeroes c).length).sum = zeroCount B := by
        have h1 : ((P ++ remZ ++ remO).map fun c ↦ (colZeroes c).length).sum =
            ((List.finRange t).map fun c ↦ (colZeroes c).length).sum :=
          (hperm_P.map _).sum_eq
        rw [h1]
        have hcol_card : ∀ c : Fin t,
            (colZeroes c).length = (Finset.univ.filter fun i : Fin m ↦ B i c = false).card := by
          intro c
          rw [← List.toFinset_card_of_nodup (hcz_nd c)]
          congr 1; ext i; simp [hcz_mem]
        have hsum_fr : ∀ f : Fin t → ℕ, ((List.finRange t).map f).sum = ∑ c : Fin t, f c := by
          intro f
          rw [← List.sum_toFinset _ (List.nodup_finRange t)]
          have htf : (List.finRange t).toFinset = Finset.univ := by ext c; simp
          rw [htf]
        rw [hsum_fr]
        simp_rw [hcol_card, Finset.card_filter]
        rw [Finset.sum_comm, zeroCount_eq_sum_rowZeroCount]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rowZeroCount_eq, Finset.card_filter]
      have hZ_ge : remZ.length ≤ (remZ.map fun c ↦ (colZeroes c).length).sum := by
        have : ∀ l : List (Fin t), (∀ c ∈ l, 1 ≤ (colZeroes c).length) →
            l.length ≤ (l.map fun c ↦ (colZeroes c).length).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a s ihs =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 := hl a List.mem_cons_self
            have h2 := ihs fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
            omega
        exact this remZ hZ
      have hremO_ne : remO ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at htot_len
        rw [hnil, List.append_nil, List.map_append, List.sum_append] at hsum_all_zeroes
        omega
      rcases remO with _ | ⟨c, remO'⟩
      · exact absurd rfl hremO_ne
      · have hstep_eq : greedyLoop B colZeroes W (fuel + 1) pickedRev remZ (c :: remO') =
            (do TimeM.tick (2 * W + 1)
                greedyLoop B colZeroes W fuel (c :: pickedRev) remZ remO') := by
          simp only [greedyLoop, winCols, winZeroSum, hbig, ↓reduceIte]
        have hperm' : ((c :: pickedRev) ++ remZ ++ remO').Perm (List.finRange t) := by
          have hswap : ((c :: pickedRev) ++ remZ ++ remO').Perm
              (pickedRev ++ remZ ++ (c :: remO')) := by
            simp only [List.cons_append]
            exact List.perm_middle.symm
          exact hswap.trans hperm
        have hsurplus' : ∀ k ≤ (c :: pickedRev).length,
            k ≤ (((c :: pickedRev).reverse.take k).map fun x ↦ (colZeroes x).length).sum := by
          intro k hk
          by_cases hkle : k ≤ pickedRev.length
          · rw [sum_take_le_rev_append pickedRev c _ k hkle]
            exact hsurplus k hkle
          · have hkeq : k = pickedRev.length + 1 := by simp only [List.length_cons] at hk; omega
            subst hkeq
            rw [List.take_of_length_le (by simp), List.reverse_cons, List.map_append,
              List.sum_append]
            change pickedRev.length + 1 ≤ (P.map fun x ↦ (colZeroes x).length).sum + _
            omega
        have hnc' : NoCloseZeroes B W (c :: pickedRev).reverse := by
          rw [List.reverse_cons]
          exact noCloseZeroes_append_ones B W P [c] hnc fun x hx i ↦ by
            simp only [List.mem_singleton] at hx
            rw [hx]
            exact hO c List.mem_cons_self i
        obtain ⟨hp, hnc_out, hq_out, ht_out⟩ := ih (c :: pickedRev) remZ remO'
          (by simp only [List.length_cons] at hfuel ⊢; omega)
          hperm' hZ (fun x hx ↦ hO x (List.mem_cons_of_mem c hx)) hsurplus' hnc'
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [hstep_eq, TimeM.ret_bind] using hp
        · simpa only [hstep_eq, TimeM.ret_bind] using hnc_out
        · simpa only [hstep_eq, TimeM.ret_bind] using hq_out
        · simp only [hstep_eq, TimeM.time_bind, TimeM.time_tick, List.length_cons]
          have : 2 * W + 1 ≤ 2 * W ^ 3 + 7 * W ^ 2 + 1 := by nlinarith
          have : (remZ.length + (remO'.length + 1) + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) =
              (2 * W ^ 3 + 7 * W ^ 2 + 1) +
                (remZ.length + remO'.length + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) := by ring
          omega
    · have hwin_le : winZeroSum ≤ W := by omega
      let R := winCols.flatMap colZeroes
      have hRlen : R.length = winZeroSum := by
        dsimp only [R, winZeroSum]
        induction winCols with
        | nil => simp
        | cons a s ihs => simp [List.flatMap_cons, List.length_append, ihs]
      have hR_le_W : R.length ≤ W := hRlen ▸ hwin_le
      have hforb_le :
          (remZ.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).length ≤ W ^ 2 := by
        classical
        let Fset : Finset (Fin t) :=
          (remZ.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).toFinset
        have hndF : (remZ.filter fun x ↦ decide (∃ i ∈ R, B i x = false)).Nodup :=
          hnodup_Z.filter _
        rw [← List.toFinset_card_of_nodup hndF]
        have hsub : Fset ⊆ R.toFinset.biUnion fun i ↦ Finset.univ.filter fun x ↦ B i x = false := by
          intro x hx
          simp only [Fset, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
          obtain ⟨i, hi, hbi⟩ := hx.2
          rw [Finset.mem_biUnion]
          exact ⟨i, List.mem_toFinset.mpr hi, by simp [hbi]⟩
        calc
          Fset.card ≤ (R.toFinset.biUnion fun i ↦
              Finset.univ.filter fun x ↦ B i x = false).card := Finset.card_le_card hsub
          _ ≤ ∑ i ∈ R.toFinset, (Finset.univ.filter fun x ↦ B i x = false).card :=
              Finset.card_biUnion_le
          _ = ∑ i ∈ R.toFinset, rowZeroCount B i :=
              Finset.sum_congr rfl fun i _ ↦ (rowZeroCount_eq B i).symm
          _ ≤ ∑ _ ∈ R.toFinset, W := Finset.sum_le_sum fun i _ ↦ hrow_le i
          _ = R.toFinset.card * W := by simp
          _ ≤ R.length * W := Nat.mul_le_mul_right W (List.toFinset_card_le R)
          _ ≤ W * W := Nat.mul_le_mul_right W hR_le_W
          _ = W ^ 2 := (sq W).symm
      have hfind := findCompatibleCol_spec B R remZ
      cases hfc : (findCompatibleCol B R remZ).ret with
      | none =>
        obtain ⟨hremZ_bad, hfc_time⟩ := hfind.1 hfc
        have hremZ_le : remZ.length ≤ W ^ 2 := by
          have hfeq : (remZ.filter fun x ↦ decide (∃ i ∈ R, B i x = false)) = remZ := by
            rw [List.filter_eq_self]
            intro c hc
            exact decide_eq_true (hremZ_bad c hc)
          rwa [hfeq] at hforb_le
        have hret : (greedyLoop B colZeroes W (fuel + 1) pickedRev remZ remO).ret =
            (P ++ remO, remZ) := by
          simp only [greedyLoop, winCols, winZeroSum, hbig, ↓reduceIte, R, TimeM.ret_bind, hfc,
            TimeM.ret_pure, P]
        have htime : (greedyLoop B colZeroes W (fuel + 1) pickedRev remZ remO).time =
            (2 * W + 1) + (W + R.length) + (findCompatibleCol B R remZ).time := by
          simp only [greedyLoop, winCols, winZeroSum, hbig, ↓reduceIte, R, TimeM.time_bind,
            TimeM.time_tick, hfc, TimeM.time_pure, add_zero, add_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hret]
          have hswap : (P ++ remO ++ remZ).Perm (P ++ remZ ++ remO) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left P List.perm_append_comm
          exact hswap.trans hperm_P
        · rw [hret]
          exact noCloseZeroes_append_ones B W P remO hnc hO
        · rw [hret]; exact hremZ_le
        · rw [htime, hfc_time]
          have h1 : remZ.length * (R.length + 1) ≤ (W ^ 2 + 1) * (W + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (2 * W + 1) + (W + R.length) + remZ.length * (R.length + 1) ≤
              2 * W ^ 3 + 7 * W ^ 2 + 1 := by omega
          have h3 : 1 * (2 * W ^ 3 + 7 * W ^ 2 + 1) ≤
              (remZ.length + remO.length + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      | some pair =>
        rcases pair with ⟨c, remZ'⟩
        obtain ⟨hc_good, hpermZ, hfc_time⟩ := hfind.2 c remZ' hfc
        have hret_eq : (greedyLoop B colZeroes W (fuel + 1) pickedRev remZ remO).ret =
            (greedyLoop B colZeroes W fuel (c :: pickedRev) remZ' remO).ret := by
          simp only [greedyLoop, winCols, winZeroSum, hbig, ↓reduceIte, R, TimeM.ret_bind, hfc]
        have htime_eq : (greedyLoop B colZeroes W (fuel + 1) pickedRev remZ remO).time =
            (2 * W + 1) + (W + R.length) + (findCompatibleCol B R remZ).time +
              (greedyLoop B colZeroes W fuel (c :: pickedRev) remZ' remO).time := by
          simp only [greedyLoop, winCols, winZeroSum, hbig, ↓reduceIte, R, TimeM.time_bind,
            TimeM.time_tick, hfc, add_assoc]
        have hlenZ : remZ.length = remZ'.length + 1 := by simpa using hpermZ.length_eq
        have hperm' : ((c :: pickedRev) ++ remZ' ++ remO).Perm (List.finRange t) := by
          have h1 : ((c :: pickedRev) ++ remZ').Perm (pickedRev ++ (c :: remZ')) := by
            simp only [List.cons_append]
            exact List.perm_middle.symm
          have h2 : (pickedRev ++ (c :: remZ')).Perm (pickedRev ++ remZ) :=
            List.Perm.append_left pickedRev hpermZ.symm
          exact ((h1.trans h2).append_right remO).trans hperm
        have hc_in_Z : c ∈ remZ := hpermZ.symm.subset List.mem_cons_self
        have hZ' : ∀ x ∈ remZ', 1 ≤ (colZeroes x).length := fun x hx ↦
          hZ x (hpermZ.symm.subset (List.mem_cons_of_mem c hx))
        have hsurplus' : ∀ k ≤ (c :: pickedRev).length,
            k ≤ (((c :: pickedRev).reverse.take k).map fun x ↦ (colZeroes x).length).sum := by
          intro k hk
          by_cases hkle : k ≤ pickedRev.length
          · rw [sum_take_le_rev_append pickedRev c _ k hkle]
            exact hsurplus k hkle
          · have hkeq : k = pickedRev.length + 1 := by simp only [List.length_cons] at hk; omega
            subst hkeq
            rw [List.take_of_length_le (by simp), List.reverse_cons, List.map_append,
              List.sum_append, List.map_singleton, List.sum_singleton]
            have hpre := hsurplus pickedRev.length (le_refl _)
            rw [List.take_of_length_le (by simp)] at hpre
            have hc1 := hZ c hc_in_Z
            omega
        have hnc' : NoCloseZeroes B W (c :: pickedRev).reverse := by
          rw [List.reverse_cons]
          intro a b ha hb hab hdist i ⟨h1, h2⟩
          have hlen_app : (P ++ [c]).length = P.length + 1 := by simp
          have ha' : a < P.length + 1 := hlen_app ▸ ha
          have hb' : b < P.length + 1 := hlen_app ▸ hb
          by_cases hbP : b < P.length
          · have haP : a < P.length := by omega
            rw [List.getElem_append_left haP] at h1
            rw [List.getElem_append_left hbP] at h2
            exact hnc a b haP hbP hab hdist i ⟨h1, h2⟩
          · have hbeq : b = P.length := by omega
            have haP : a < P.length := by omega
            rw [List.getElem_append_left haP] at h1
            have hb_el : (P ++ [c])[b] = c := by
              rw [List.getElem_append_right (by omega)]
              have : b - P.length = 0 := by omega
              simp [this]
            rw [hb_el] at h2
            have ha_in_drop : P[a] ∈ P.drop (P.length - W) := by
              have hidx : a - (P.length - W) < (P.drop (P.length - W)).length := by
                rw [List.length_drop]; omega
              have hge : P.length - W ≤ a := by omega
              have hget : (P.drop (P.length - W))[a - (P.length - W)]'hidx = P[a] := by
                rw [List.getElem_drop]
                congr 1; omega
              rw [← hget]
              exact List.getElem_mem hidx
            have ha_in_win : P[a] ∈ winCols := hwin_perm.symm.subset ha_in_drop
            have hi_in_R : i ∈ R := List.mem_flatMap.mpr ⟨P[a], ha_in_win, (hcz_mem _ _).mpr h1⟩
            have htrue := hc_good i hi_in_R
            rw [htrue] at h2
            cases h2
        obtain ⟨hp, hnc_out, hq_out, ht_out⟩ := ih (c :: pickedRev) remZ' remO
          (by omega) hperm' hZ' hO hsurplus' hnc'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rwa [hret_eq]
        · rwa [hret_eq]
        · rwa [hret_eq]
        · rw [htime_eq]
          have h1 : (findCompatibleCol B R remZ).time ≤ (W ^ 2 + 1) * (W + 1) :=
            hfc_time.trans (Nat.mul_le_mul (Nat.add_le_add_right hforb_le 1)
              (Nat.add_le_add_right hR_le_W 1))
          have h2 : (2 * W + 1) + (W + R.length) + (findCompatibleCol B R remZ).time ≤
              2 * W ^ 3 + 7 * W ^ 2 + 1 := by omega
          have h3 : (remZ.length + remO.length + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) =
              (2 * W ^ 3 + 7 * W ^ 2 + 1) +
                (remZ'.length + remO.length + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) := by
            rw [hlenZ]; ring
          omega

/-! ## Long-Range Plus Prefix/Suffix Circuit for `NoCloseZeroes` Submatrices -/

/-- Build an `IntervalProg k` extending `longRangeBuild k` with all full-block prefixes and
suffixes, using `≤ 8 * k` gates and `≤ 8 * k` ticks. Every prefix, suffix, or range of length
`≥ max 1 (Nat.log 2 k)` is answerable in `≤ 4` wires. -/
noncomputable def longRangeWithPS (k : ℕ) : TimeM ℕ (IntervalProg k) := do
  let ip ← longRangeBuild k
  if hk : 0 < k then
    let pRes ← IntervalProg.buildPrefixes ⟨0, hk⟩ (k - 1) (by dsimp only; omega) ip
    let sRes ← IntervalProg.buildSuffixes ⟨k - 1, by omega⟩ (k - 1) (by dsimp only; omega) pRes.prog
    pure sRes.prog
  else
    pure ip

theorem longRangeWithPS_size (k : ℕ) : (longRangeWithPS k).ret.size ≤ 8 * k := by
  dsimp only [longRangeWithPS]
  split_ifs with hk
  · simp only [TimeM.ret_bind, TimeM.ret_pure, IntervalProg.buildSuffixes_size,
      IntervalProg.buildPrefixes_size]
    have h1 := longRangeBuild_size k
    omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    have h1 := longRangeBuild_size k
    omega

theorem longRangeWithPS_time (k : ℕ) : (longRangeWithPS k).time ≤ 8 * k := by
  dsimp only [longRangeWithPS]
  split_ifs with hk
  · simp only [TimeM.time_bind, TimeM.time_pure, IntervalProg.buildSuffixes_time,
      IntervalProg.buildPrefixes_time, add_zero]
    have h1 := longRangeBuild_time k
    omega
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have h1 := longRangeBuild_time k
    omega

theorem longRangeWithPS_answerable_noClose {m k W : ℕ} (M : Matrix (Fin m) (Fin k) Bool)
    (hW : max 1 (Nat.log 2 k) ≤ W)
    (hnc : ∀ (a b : Fin k), a < b → b.val - a.val ≤ W → ∀ i, ¬ (M i a = false ∧ M i b = false))
    (i : Fin m) {q : Range k} (hq : q ∈ rowRanges M i) :
    (longRangeWithPS k).ret.AnswerableInThreeGates q := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact q.left.elim0)
  let ip0 := (longRangeBuild k).ret
  let pRes := (IntervalProg.buildPrefixes ⟨0, hk⟩ (k - 1) (by dsimp only; omega) ip0).ret
  let sRes := (IntervalProg.buildSuffixes ⟨k - 1, by omega⟩ (k - 1)
    (by dsimp only; omega) pRes.prog).ret
  have hret : (longRangeWithPS k).ret = sRes.prog := by
    simp only [longRangeWithPS, hk, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, ip0, pRes, sRes]
  rw [hret]
  have hextP : ip0.Extends pRes.prog :=
    IntervalProg.buildPrefixes_extends ⟨0, hk⟩ (k - 1) (by dsimp only; omega) ip0
  have hextS : pRes.prog.Extends sRes.prog :=
    IntervalProg.buildSuffixes_extends ⟨k - 1, by omega⟩ (k - 1) (by dsimp only; omega) pRes.prog
  have hhas_to_ans : ∀ {ip : IntervalProg k} (q' : Range k),
      ip.HasRange q' → ip.AnswerableInThreeGates q' := by
    intro ip q' ⟨w, hw⟩
    refine ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ by simp [hw], ?_⟩
    change listProd [(ip.wireRange w).word] _ = q'.word
    rw [listProd_singleton, hw]
  by_cases hl0 : q.left.val = 0
  · have hqeq : q = ⟨⟨0, hk⟩, q.right, Nat.zero_le _⟩ := by
      ext
      · exact hl0
      · rfl
    have hhas := IntervalProg.buildPrefixes_hasRange ⟨0, hk⟩ (k - 1) (by dsimp only; omega)
      ip0 q.right (Nat.zero_le _) (by dsimp only; have := q.right.isLt; omega)
    rw [hqeq]
    exact hhas_to_ans _ (hhas.mono hextS)
  · by_cases hrk : q.right.val + 1 = k
    · have hqeq : q = ⟨q.left, ⟨k - 1, by omega⟩, by change q.left.val ≤ k - 1; omega⟩ := by
        ext
        · rfl
        · change q.right.val = k - 1; omega
      have hhas := IntervalProg.buildSuffixes_hasRange ⟨k - 1, by omega⟩ (k - 1)
        (by dsimp only; omega) pRes.prog q.left (by dsimp only; omega)
        (by change q.left.val ≤ k - 1; omega)
      rw [hqeq]
      exact hhas_to_ans _ hhas
    · have hlt0 : 0 < q.left.val := by omega
      have hrl : q.right.val + 1 < k := by have := q.right.isLt; omega
      have hspec := mem_rowRanges_spec M i hq
      have hzl := hspec.2.1 hlt0
      have hzr := hspec.2.2 hrl
      have hqlen : W ≤ q.length := by
        by_contra hltW
        have hleW : (q.right.val + 1) - (q.left.val - 1) ≤ W := by
          have := Range.length_eq q
          have := q.le
          omega
        exact hnc ⟨q.left.val - 1, by omega⟩ ⟨q.right.val + 1, hrl⟩
          (by change q.left.val - 1 < q.right.val + 1; have := q.le; omega)
          hleW i ⟨hzl, hzr⟩
      obtain ⟨ws, hne, hlen, hpath, hword⟩ :=
        longRangeBuild_answerable k q (hW.trans hqlen)
      obtain ⟨f, hf⟩ := IntervalProg.extends_trans hextP hextS
      refine ⟨ws.map f, by simpa using hne, by simpa using hlen, fun j ↦ ?_, ?_⟩
      · rw [List.map_map]
        have hcong : (ws.map fun w ↦
            if (sRes.prog.wireRange (f w)).left ≤ j ∧ j ≤ (sRes.prog.wireRange (f w)).right
              then 1 else 0) =
            (ws.map fun w ↦
              if (ip0.wireRange w).left ≤ j ∧ j ≤ (ip0.wireRange w).right then 1 else 0) :=
          List.map_congr_left fun w _ ↦ by rw [hf w]
        exact (congrArg List.sum hcong).trans (hpath j)
      · have hcong : (ws.map f).map (fun w ↦ (sRes.prog.wireRange w).word) =
            ws.map (fun w ↦ (ip0.wireRange w).word) := by
          rw [List.map_map]
          exact List.map_congr_left fun w _ ↦ by simp [hf w]
        have hlp : ∀ {l₁ l₂ : List (FreeSemigroup (Fin k))} (h : l₁ = l₂) (h₁ : l₁ ≠ [])
            (h₂ : l₂ ≠ []), listProd l₁ h₁ = listProd l₂ h₂ := by rintro _ _ rfl _ _; rfl
        exact (hlp hcong _ _).trans hword

/-- Construct a `RegularDAGOpt` for a matrix with `NoCloseZeroes` using `longRangeWithPS`. -/
theorem regularDAGOpt_of_noClose {m k W : ℕ} (M : Matrix (Fin m) (Fin k) Bool)
    (hW : max 1 (Nat.log 2 k) ≤ W)
    (hnc : ∀ (a b : Fin k), a < b → b.val - a.val ≤ W → ∀ i, ¬ (M i a = false ∧ M i b = false)) :
    ∃ C : RegularDAGOpt k m,
      C.IsRegularFor M ∧
      C.wireSize ≤ 16 * k + 4 * (zeroCount M + m) := by
  classical
  let ip := (longRangeWithPS k).ret
  have hrow_ans : ∀ (i : Fin m) (q : Range k),
      ∃ ws : List (Wire k ip.size),
        ws.length ≤ 4 ∧
        (q ∈ rowRanges M i → ∀ j : Fin k,
          (ws.map fun w ↦
            if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
          if q.left ≤ j ∧ j ≤ q.right then 1 else 0) := by
    intro i q
    by_cases hq : q ∈ rowRanges M i
    · obtain ⟨ws, _, hlen, hpath, _⟩ := longRangeWithPS_answerable_noClose M hW hnc i hq
      exact ⟨ws, hlen, fun _ ↦ hpath⟩
    · exact ⟨[], by simp, fun h ↦ absurd h hq⟩
  choose wOf hw_len hw_path using hrow_ans
  let outWires : Fin m → List (Wire k ip.size) := fun i ↦ (rowRanges M i).flatMap (wOf i)
  refine ⟨RegularDAGOpt.ofIntervalProg ip outWires, ?_, ?_⟩
  · intro i j
    rw [RegularDAGOpt.outPathCount_ofIntervalProg]
    dsimp only [outWires]
    rw [List.map_flatMap, sum_flatMap_nat]
    have h1 : ((rowRanges M i).map fun q ↦
        ((wOf i q).map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum).sum =
        ((rowRanges M i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      congr 1; exact List.map_congr_left fun q hq ↦ hw_path i q hq j
    rw [h1, sum_rowRanges_indicator]
  · rw [RegularDAGOpt.wireSize_ofIntervalProg]
    have hs : ip.size ≤ 8 * k := longRangeWithPS_size k
    have hrow : ∀ i : Fin m, (outWires i).length ≤ 4 * (rowZeroCount M i + 1) := by
      intro i
      have hf : ∀ qs : List (Range k), (qs.flatMap (wOf i)).length ≤ 4 * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hw_len i q
          omega
      have h1 := hf (rowRanges M i)
      have h2 := length_rowRanges_le M i
      change ((rowRanges M i).flatMap (wOf i)).length ≤ 4 * (rowZeroCount M i + 1)
      omega
    have hsum : ∑ i : Fin m, (outWires i).length ≤ 4 * (zeroCount M + m) := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ i : Fin m, 4 * (rowZeroCount M i + 1) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 4 * ((∑ i : Fin m, rowZeroCount M i) + m) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
        _ = 4 * (zeroCount M + m) := by rw [zeroCount_eq_sum_rowZeroCount]
    omega

/-! ## Deterministic `O(n log^4 n)` Algorithm for Lemma 3.6 -/

/-- Build column zero lists from a sparse zero list in `t + zeroes.length` ticks. -/
def buildColZeroes {m n t : ℕ} (hle : n ≤ t) (zeroes : List (Fin m × Fin n)) :
    TimeM ℕ (Fin t → List (Fin m)) := do
  TimeM.tick t
  let rec go (acc : Fin t → List (Fin m)) : List (Fin m × Fin n) → TimeM ℕ (Fin t → List (Fin m))
    | [] => pure acc
    | (i, j) :: rest => do
      TimeM.tick 1
      let c : Fin t := ⟨j.val, by omega⟩
      go (Function.update acc c (i :: acc c)) rest
  go (fun _ ↦ []) zeroes

private theorem buildColZeroes_go_spec {m n t : ℕ} (hle : n ≤ t) :
    ∀ (zeroes : List (Fin m × Fin n)) (acc : Fin t → List (Fin m)),
      (buildColZeroes.go hle acc zeroes).time = zeroes.length ∧
      ∀ (c : Fin t) (i : Fin m),
        (i ∈ (buildColZeroes.go hle acc zeroes).ret c ↔
          i ∈ acc c ∨ ∃ j : Fin n, j.val = c.val ∧ (i, j) ∈ zeroes) ∧
        ((∀ c', (acc c').Nodup) →
         (∀ (i' : Fin m) (j' : Fin n), (i', j') ∈ zeroes → i' ∉ acc ⟨j'.val, by omega⟩) →
         zeroes.Nodup → ((buildColZeroes.go hle acc zeroes).ret c).Nodup) := by
  intro zeroes
  induction zeroes with
  | nil =>
    intro acc
    refine ⟨by simp [buildColZeroes.go], fun c i ↦
      ⟨by simp [buildColZeroes.go], fun hnd _ _ ↦ hnd c⟩⟩
  | cons p rest ih =>
    rcases p with ⟨i₀, j₀⟩
    intro acc
    let c₀ : Fin t := ⟨j₀.val, by omega⟩
    let acc' := Function.update acc c₀ (i₀ :: acc c₀)
    have hrec := ih acc'
    refine ⟨?_, fun c i ↦ ⟨?_, ?_⟩⟩
    · simp only [buildColZeroes.go, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have := hrec.1
      dsimp only [acc', c₀] at this
      omega
    · have hmem := (hrec.2 c i).1
      simp only [buildColZeroes.go, TimeM.ret_bind]
      rw [hmem]
      by_cases hc : c = c₀
      · subst hc
        simp only [acc', Function.update_self, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨j, hj, hmem'⟩)
          · exact Or.inr ⟨j₀, rfl, Or.inl rfl⟩
          · exact Or.inl ha
          · exact Or.inr ⟨j, hj, Or.inr hmem'⟩
        · rintro (ha | ⟨j, hj, hmem'⟩)
          · exact Or.inl (Or.inr ha)
          · rcases hmem' with heq | hmem'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨j, hj, hmem'⟩
      · simp only [acc', Function.update_of_ne hc, List.mem_cons]
        constructor
        · rintro (ha | ⟨j, hj, hmem'⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨j, hj, Or.inr hmem'⟩
        · rintro (ha | ⟨j, hj, hmem'⟩)
          · exact Or.inl ha
          · rcases hmem' with heq | hmem'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exfalso; exact hc (Fin.ext hj.symm)
            · exact Or.inr ⟨j, hj, hmem'⟩
    · intro hnd hdisj hndZ
      rw [List.nodup_cons] at hndZ
      simp only [buildColZeroes.go, TimeM.ret_bind]
      refine (hrec.2 c i).2 ?_ ?_ hndZ.2
      · intro c'
        by_cases h : c' = c₀
        · subst h
          simp only [acc', Function.update_self, List.nodup_cons]
          exact ⟨hdisj i₀ j₀ List.mem_cons_self, hnd c₀⟩
        · simp only [acc', Function.update_of_ne h]
          exact hnd c'
      · intro i' j' hmem'
        by_cases h : (⟨j'.val, by omega⟩ : Fin t) = c₀
        · rw [h]
          simp only [acc', Function.update_self, List.mem_cons, not_or]
          refine ⟨fun hi' ↦ ?_, ?_⟩
          · subst hi'
            have hj' : j' = j₀ := Fin.ext (by simpa [c₀] using congrArg Fin.val h)
            subst hj'
            exact hndZ.1 hmem'
          · have h1 := hdisj i' j' (List.mem_cons_of_mem _ hmem')
            rwa [h] at h1
        · simp only [acc', Function.update_of_ne h]
          exact hdisj i' j' (List.mem_cons_of_mem _ hmem')

private theorem perm_filter_append_filter_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter fun x ↦ !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

/-- Helper combining the `NoCloseZeroes` circuit on `P` and Alon–Schieber circuit on `Q`, then
restricting back to the first `n` columns. -/
private noncomputable def buildFromSplit {m n t W : ℕ} (hn : 0 < n) (hle : n ≤ t)
    (B : Matrix (Fin m) (Fin t) Bool) (P Q : List (Fin t))
    (hgood : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
      max 1 (Nat.log 2 P.length) ≤ W) : RegularDAGOpt n m :=
  have hlen : P.length + Q.length = t := by
    have := hgood.1.length_eq
    simp only [List.length_append, List.length_finRange] at this
    exact this
  let eSplit : Fin t ≃ Fin P.length ⊕ Fin Q.length :=
    (finCongr hlen.symm).trans finSumFinEquiv.symm
  let σ_fun : Fin t → Fin t := fun idx ↦
    (P ++ Q)[idx.val]'(by rw [List.length_append, hlen]; exact idx.isLt)
  have hbij : Function.Bijective σ_fun := by
    have hnod : (P ++ Q).Nodup := hgood.1.nodup_iff.mpr (List.nodup_finRange t)
    have hinj : Function.Injective σ_fun := by
      intro a b hab
      have h1 : (⟨a.val, by rw [List.length_append, hlen]; exact a.isLt⟩ : Fin (P ++ Q).length) =
          ⟨b.val, by rw [List.length_append, hlen]; exact b.isLt⟩ :=
        List.nodup_iff_injective_getElem.mp hnod hab
      exact Fin.ext (Fin.mk.inj h1)
    exact Finite.injective_iff_bijective.mp hinj
  let σ : Equiv.Perm (Fin t) := Equiv.ofBijective σ_fun hbij
  let BP : Matrix (Fin m) (Fin P.length) Bool := fun i a ↦ B i (σ (eSplit.symm (.inl a)))
  let BQ : Matrix (Fin m) (Fin Q.length) Bool := fun i b ↦ B i (σ (eSplit.symm (.inr b)))
  have hBP_nc : ∀ (a b : Fin P.length), a < b → b.val - a.val ≤ W →
      ∀ i, ¬ (BP i a = false ∧ BP i b = false) := by
    intro a b hab hdist i
    have hσa : σ (eSplit.symm (.inl a)) = P[a.val]'a.isLt := by
      change (P ++ Q)[(finCongr hlen (finSumFinEquiv (.inl a))).val]'_ = P[a.val]'a.isLt
      simp only [finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd]
      exact List.getElem_append_left a.isLt
    have hσb : σ (eSplit.symm (.inl b)) = P[b.val]'b.isLt := by
      change (P ++ Q)[(finCongr hlen (finSumFinEquiv (.inl b))).val]'_ = P[b.val]'b.isLt
      simp only [finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd]
      exact List.getElem_append_left b.isLt
    dsimp only [BP]; rw [hσa, hσb]
    exact hgood.2.1 a.val b.val a.isLt b.isLt hab hdist i
  let _ := hle
  let CP := Classical.choose (regularDAGOpt_of_noClose BP hgood.2.2 hBP_nc)
  let CQ := Classical.choose (alonSchieberMatrixOpt BQ)
  ((RegularDAGOpt.colUnion eSplit CP CQ).permuteInputs σ).restrictCols hn

private theorem buildFromSplit_spec {m n t W : ℕ} (hn : 0 < n) (hle : n ≤ t)
    (B : Matrix (Fin m) (Fin t) Bool) (P Q : List (Fin t))
    (hgood : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
      max 1 (Nat.log 2 P.length) ≤ W) :
    (buildFromSplit hn hle B P Q hgood).IsRegularFor (fun i j ↦ B i ⟨j.val, by omega⟩) ∧
    (buildFromSplit hn hle B P Q hgood).wireSize ≤
      16 * P.length + 2 * Q.length * Nat.clog 2 Q.length + 6 * (zeroCount B + m) := by
  dsimp only [buildFromSplit]
  set hlen : P.length + Q.length = t := by
    have := hgood.1.length_eq
    simp only [List.length_append, List.length_finRange] at this
    exact this
  set eSplit : Fin t ≃ Fin P.length ⊕ Fin Q.length :=
    (finCongr hlen.symm).trans finSumFinEquiv.symm
  set σ_fun : Fin t → Fin t := fun idx ↦
    (P ++ Q)[idx.val]'(by rw [List.length_append, hlen]; exact idx.isLt)
  set hbij : Function.Bijective σ_fun := by
    have hnod : (P ++ Q).Nodup := hgood.1.nodup_iff.mpr (List.nodup_finRange t)
    have hinj : Function.Injective σ_fun := by
      intro a b hab
      have h1 : (⟨a.val, by rw [List.length_append, hlen]; exact a.isLt⟩ : Fin (P ++ Q).length) =
          ⟨b.val, by rw [List.length_append, hlen]; exact b.isLt⟩ :=
        List.nodup_iff_injective_getElem.mp hnod hab
      exact Fin.ext (Fin.mk.inj h1)
    exact Finite.injective_iff_bijective.mp hinj
  set σ : Equiv.Perm (Fin t) := Equiv.ofBijective σ_fun hbij
  set BP : Matrix (Fin m) (Fin P.length) Bool := fun i a ↦ B i (σ (eSplit.symm (.inl a)))
  set BQ : Matrix (Fin m) (Fin Q.length) Bool := fun i b ↦ B i (σ (eSplit.symm (.inr b)))
  have hBP_nc : ∀ (a b : Fin P.length), a < b → b.val - a.val ≤ W →
      ∀ i, ¬ (BP i a = false ∧ BP i b = false) := by
    intro a b hab hdist i
    have hσa : σ (eSplit.symm (.inl a)) = P[a.val]'a.isLt := by
      change (P ++ Q)[(finCongr hlen (finSumFinEquiv (.inl a))).val]'_ = P[a.val]'a.isLt
      simp only [finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd]
      exact List.getElem_append_left a.isLt
    have hσb : σ (eSplit.symm (.inl b)) = P[b.val]'b.isLt := by
      change (P ++ Q)[(finCongr hlen (finSumFinEquiv (.inl b))).val]'_ = P[b.val]'b.isLt
      simp only [finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd]
      exact List.getElem_append_left b.isLt
    dsimp only [BP]; rw [hσa, hσb]
    exact hgood.2.1 a.val b.val a.isLt b.isLt hab hdist i
  have hz_split : zeroCount BP + zeroCount BQ = zeroCount B := by
    classical
    simp only [zeroCount_eq_sum_rowZeroCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowZeroCount_eq, rowZeroCount_eq, rowZeroCount_eq]
    let eTot : Fin P.length ⊕ Fin Q.length ≃ Fin t := eSplit.symm.trans σ
    have h1 : (Finset.univ.filter fun a : Fin P.length ↦ BP i a = false).card +
        (Finset.univ.filter fun b : Fin Q.length ↦ BQ i b = false).card =
        (Finset.univ.filter fun x : Fin P.length ⊕ Fin Q.length ↦
          B i (eTot x) = false).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
      rfl
    rw [h1]
    refine Finset.card_bij (fun x _ ↦ eTot x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x₁ _ x₂ _ h; exact eTot.injective h
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨eTot.symm c, ?_, Equiv.apply_symm_apply eTot c⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hc.2⟩
  have hCP := Classical.choose_spec (regularDAGOpt_of_noClose BP hgood.2.2 hBP_nc)
  have hCQ := Classical.choose_spec (alonSchieberMatrixOpt BQ)
  let CP := Classical.choose (regularDAGOpt_of_noClose BP hgood.2.2 hBP_nc)
  let CQ := Classical.choose (alonSchieberMatrixOpt BQ)
  constructor
  · have hcol : (RegularDAGOpt.colUnion eSplit CP CQ).IsRegularFor (B.submatrix id σ) :=
      RegularDAGOpt.isRegularFor_colUnion eSplit (B.submatrix id σ) CP CQ hCP.1 hCQ.1
    have hperm_reg : ((RegularDAGOpt.colUnion eSplit CP CQ).permuteInputs σ).IsRegularFor B :=
      RegularDAGOpt.isRegularFor_permuteInputs σ B _ hcol
    exact RegularDAGOpt.isRegularFor_restrictCols hn hle B _ hperm_reg
  · have h1 := RegularDAGOpt.wireSize_restrictCols hn
      ((RegularDAGOpt.colUnion eSplit CP CQ).permuteInputs σ)
    rw [RegularDAGOpt.wireSize_permuteInputs, RegularDAGOpt.wireSize_colUnion] at h1
    have h2 : CP.wireSize ≤ 16 * P.length + 4 * (zeroCount BP + m) := hCP.2
    have h3 : CQ.wireSize ≤ 2 * Q.length * Nat.clog 2 Q.length + 2 * (zeroCount BQ + m) := hCQ.2
    exact le_trans h1 (by omega)

/-- Deterministic `TimeM ℕ` algorithm for Lemma 3.6: given `A : Matrix (Fin m) (Fin n) Bool`
(`m ≤ n`, `∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n)`) and its deduplicated sparse zero list
`zeroes`, runs in `O(n log^4 n)` time and constructs a regular circuit `C : RegularDAGOpt n m` of
linear wire size `O(n + z)`. -/
noncomputable def lemma36DetBuild {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (zeroes : List (Fin m × Fin n)) : TimeM ℕ (RegularDAGOpt n m) := by
  classical
  exact if hn : 0 < n then
    let t := max n zeroes.length
    have hle : n ≤ t := le_max_left n _
    let B : Matrix (Fin m) (Fin t) Bool := fun i c ↦
      if h : c.val < n then A i ⟨c.val, h⟩ else true
    let W := max 1 (Nat.log 2 t)
    do
      let colZeroes ← buildColZeroes hle zeroes
      let remZ := (List.finRange t).filter fun c ↦ !(colZeroes c).isEmpty
      let remO := (List.finRange t).filter fun c ↦ (colZeroes c).isEmpty
      TimeM.tick (2 * t)
      let (P, Q) ← greedyLoop B colZeroes W t [] remZ remO
      TimeM.tick (8 * P.length + 4 * (zeroes.length + m))
      TimeM.tick (2 * Q.length * Nat.clog 2 Q.length + 2 * (zeroes.length + m))
      if hgood : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
          max 1 (Nat.log 2 P.length) ≤ W then
        pure (buildFromSplit hn hle B P Q hgood)
      else
        pure (RegularDAGOpt.allZero n m)
  else
    pure (RegularDAGOpt.allZero n m)

/-- **Lemma 3.6 (Part B — deterministic `O(n log^4 n)` algorithm and `O(n + z)` circuit)**:
given `A : Matrix (Fin m) (Fin n) Bool` (`m ≤ n`, at most `L = max 1 (Nat.log 2 n)` zeroes per
row) and its deduplicated sparse zero list `zeroes`, `lemma36DetBuild A zeroes` runs in `TimeM ℕ`
time `O(n * L^4)` and returns a regular circuit `C : RegularDAGOpt n m` for `A` of linear wire size
`≤ 464 * n + 22 * zeroCount A + 6 * m`. -/
theorem lemma_3_6_det {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hm : m ≤ n) (hrow : ∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n))
    (zeroes : List (Fin m × Fin n)) (hnd : zeroes.Nodup)
    (hzeroes : ∀ i j, (i, j) ∈ zeroes ↔ A i j = false) :
    let res := lemma36DetBuild A zeroes
    let L := max 1 (Nat.log 2 n)
    res.ret.IsRegularFor A ∧
    res.ret.wireSize ≤ 464 * n + 22 * zeroCount A + 6 * m ∧
    res.time ≤ 500 * n * L ^ 4 + 1200 * n := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  have hLpos : 1 ≤ L := le_max_left 1 _
  have hz_len : zeroes.length = zeroCount A := by
    rw [← List.toFinset_card_of_nodup hnd, zeroCount_eq_sum_rowZeroCount]
    have hcard : zeroes.toFinset.card =
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = false).card := by
      congr 1; ext ⟨i, j⟩; simp [hzeroes]
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowZeroCount_eq, Finset.card_filter]
  by_cases hn : 0 < n
  · set t := max n zeroes.length
    have hle : n ≤ t := le_max_left n _
    let B : Matrix (Fin m) (Fin t) Bool := fun i c ↦
      if h : c.val < n then A i ⟨c.val, h⟩ else true
    set W := max 1 (Nat.log 2 t)
    have hWpos : 1 ≤ W := le_max_left 1 _
    have hz_le_nL : zeroCount A ≤ n * L := by
      rw [zeroCount_eq_sum_rowZeroCount]
      calc
        ∑ i : Fin m, rowZeroCount A i ≤ ∑ _ : Fin m, L := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = m * L := by simp
        _ ≤ n * L := Nat.mul_le_mul_right L hm
    have ht_le_nL : t ≤ n * L := max_le (Nat.le_mul_of_pos_right n hLpos) (hz_len ▸ hz_le_nL)
    have hW_le_3L : W ≤ 3 * L := padded_log_le hn ht_le_nL
    have hL3_le : L ^ 3 ≤ 4 * n := max_log_cube_le n hn
    have hrowB : ∀ i, rowZeroCount B i = rowZeroCount A i := by
      intro i
      rw [rowZeroCount_eq, rowZeroCount_eq]
      refine Finset.card_bij (fun c hc ↦ ⟨c.val, ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hc
        by_contra hge; simp [hge] at hc
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hc ⊢
        split_ifs at hc with h
        exact hc
      · intro c₁ _ c₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, j.isLt, ↓reduceDIte]
        exact (Finset.mem_filter.mp hj).2
    have hzB_eq : zeroCount B = zeroCount A := by
      rw [zeroCount_eq_sum_rowZeroCount, zeroCount_eq_sum_rowZeroCount]
      exact Finset.sum_congr rfl fun i _ ↦ hrowB i
    have hrowB_le_W : ∀ i, rowZeroCount B i ≤ W := by
      intro i
      rw [hrowB i]
      exact (hrow i).trans (max_le_max_left 1 (Nat.log_mono_right hle))
    have hzB_le_t : zeroCount B ≤ t := by
      rw [hzB_eq, ← hz_len]; exact le_max_right n _
    let colZeroes := (buildColZeroes hle zeroes).ret
    have hcz_spec := buildColZeroes_go_spec hle zeroes (fun _ ↦ [])
    have hcz_mem : ∀ c i, i ∈ colZeroes c ↔ B i c = false := by
      intro c i
      have h1 := (hcz_spec.2 c i).1
      change i ∈ (buildColZeroes.go hle (fun _ ↦ []) zeroes).ret c ↔ B i c = false
      rw [h1]
      simp only [List.not_mem_nil, false_or, B]
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte]
        constructor
        · rintro ⟨j, hj, hmem⟩
          have : (⟨c.val, hc⟩ : Fin n) = j := Fin.ext hj.symm
          rw [this]; exact (hzeroes i j).mp hmem
        · intro hbi
          exact ⟨⟨c.val, hc⟩, rfl, (hzeroes i ⟨c.val, hc⟩).mpr hbi⟩
      · simp only [hc, ↓reduceDIte, Bool.true_eq_false, iff_false, not_exists, not_and]
        intro j hj _; omega
    have hcz_nd : ∀ c, (colZeroes c).Nodup := by
      intro c
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hnil : colZeroes c = [] := by
          cases h : colZeroes c with
          | nil => rfl
          | cons i _ => exact i.elim0
        rw [hnil]; exact List.nodup_nil
      · exact (hcz_spec.2 c ⟨0, hmpos⟩).2 (fun _ ↦ List.nodup_nil)
          (fun _ _ _ ↦ List.not_mem_nil) hnd
    let remZ := (List.finRange t).filter fun c ↦ !(colZeroes c).isEmpty
    let remO := (List.finRange t).filter fun c ↦ (colZeroes c).isEmpty
    have hperm_init : ([] ++ remZ ++ remO).Perm (List.finRange t) := by
      simp only [List.nil_append, remZ, remO]
      have hpart := perm_filter_append_filter_not (List.finRange t)
        (fun c ↦ !(colZeroes c).isEmpty)
      have hnot : (List.finRange t).filter (fun c ↦ !(!(colZeroes c).isEmpty)) =
          (List.finRange t).filter (fun c ↦ (colZeroes c).isEmpty) := by
        congr 1; funext c; simp
      rwa [hnot] at hpart
    have hlen_init : remZ.length + remO.length = t := by
      have := hperm_init.length_eq
      simp only [List.nil_append, List.length_append, List.length_finRange] at this
      exact this
    have hZ_init : ∀ c ∈ remZ, 1 ≤ (colZeroes c).length := by
      intro c hc
      simp only [remZ, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hc
      exact List.length_pos_of_ne_nil hc
    have hO_init : ∀ c ∈ remO, ∀ i : Fin m, B i c = true := by
      intro c hc i
      simp only [remO, List.mem_filter, List.mem_finRange, true_and, List.isEmpty_iff] at hc
      by_contra hne
      have hf : B i c = false := Bool.eq_false_iff.mpr hne
      have hm := (hcz_mem c i).mpr hf
      rw [hc] at hm; cases hm
    have hgr := greedyLoop_spec B colZeroes W hWpos hcz_mem hcz_nd hrowB_le_W hzB_le_t
      t [] remZ remO (by omega) hperm_init hZ_init hO_init
      (fun k hk ↦ by simp only [List.length_nil] at hk; omega)
      (fun a _ ha _ _ _ _ ↦ by simp at ha)
    let gRes := greedyLoop B colZeroes W t [] remZ remO
    let P := gRes.ret.1
    let Q := gRes.ret.2
    have hPQ_perm : (P ++ Q).Perm (List.finRange t) := hgr.1
    have hP_nc : NoCloseZeroes B W P := hgr.2.1
    have hQ_len : Q.length ≤ W ^ 2 := hgr.2.2.1
    have hg_time : gRes.time ≤ (t + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) := by
      have := hgr.2.2.2
      rwa [hlen_init] at this
    have hPQ_len : P.length + Q.length = t := by
      have := hPQ_perm.length_eq
      simp only [List.length_append, List.length_finRange] at this
      exact this
    have hP_log : max 1 (Nat.log 2 P.length) ≤ W :=
      max_le_max_left 1 (Nat.log_mono_right (by omega))
    have hgood : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
        max 1 (Nat.log 2 P.length) ≤ W := ⟨hPQ_perm, hP_nc, hP_log⟩
    have hQ_clog : Nat.clog 2 Q.length ≤ 2 * W := by
      have h1 : Q.length ≤ 2 ^ (2 * W) := by
        have hW2 : W ≤ 2 ^ W := le_of_lt Nat.lt_two_pow_self
        calc
          Q.length ≤ W ^ 2 := hQ_len
          _ = W * W := sq W
          _ ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul hW2 hW2
          _ = 2 ^ (2 * W) := by rw [← pow_add]; congr 1; omega
      exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1
    have hQ_term : 2 * Q.length * Nat.clog 2 Q.length ≤ 432 * n := by
      have hW3 : W ^ 3 ≤ 108 * n := by
        calc
          W ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left hW_le_3L 3
          _ = 27 * L ^ 3 := by ring
          _ ≤ 27 * (4 * n) := Nat.mul_le_mul_left 27 hL3_le
          _ = 108 * n := by ring
      calc
        2 * Q.length * Nat.clog 2 Q.length ≤ 2 * W ^ 2 * (2 * W) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ_len) hQ_clog
        _ = 4 * W ^ 3 := by ring
        _ ≤ 4 * (108 * n) := Nat.mul_le_mul_left 4 hW3
        _ = 432 * n := by ring
    have hret_eq : (lemma36DetBuild A zeroes).ret = buildFromSplit hn hle B P Q hgood := by
      simp only [lemma36DetBuild, hn, ↓reduceDIte, TimeM.ret_bind]
      change ((if h : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
          max 1 (Nat.log 2 P.length) ≤ W then pure (buildFromSplit hn hle B P Q h)
        else pure (RegularDAGOpt.allZero n m)) : TimeM ℕ (RegularDAGOpt n m)).ret =
        buildFromSplit hn hle B P Q hgood
      split_ifs
      rfl
    have hsplit_spec := buildFromSplit_spec hn hle B P Q hgood
    refine ⟨?_, ?_, ?_⟩
    · rw [hret_eq]
      intro i j
      have h := hsplit_spec.1 i j
      simpa [B, j.isLt] using h
    · rw [hret_eq]
      have h1 := hsplit_spec.2
      have ht_le : t ≤ n + zeroCount A := by rw [← hz_len]; exact max_le (by omega) (by omega)
      omega
    · have htime_eq : (lemma36DetBuild A zeroes).time =
          (t + zeroes.length) + 2 * t + gRes.time +
            (8 * P.length + 4 * (zeroes.length + m)) +
            (2 * Q.length * Nat.clog 2 Q.length + 2 * (zeroes.length + m)) := by
        simp only [lemma36DetBuild, hn, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick,
          buildColZeroes]
        change t + (buildColZeroes.go hle (fun _ ↦ []) zeroes).time + (2 * t + (gRes.time +
          (8 * P.length + 4 * (zeroes.length + m) +
            (2 * Q.length * Nat.clog 2 Q.length + 2 * (zeroes.length + m) +
              ((if h : (P ++ Q).Perm (List.finRange t) ∧ NoCloseZeroes B W P ∧
                max 1 (Nat.log 2 P.length) ≤ W then pure (buildFromSplit hn hle B P Q h)
              else pure (RegularDAGOpt.allZero n m)) : TimeM ℕ (RegularDAGOpt n m)).time)))) = _
        rw [hcz_spec.1]
        split_ifs
        simp only [TimeM.time_pure, add_zero]
        omega
      rw [htime_eq]
      have hW3_le : W ^ 3 ≤ 27 * L ^ 3 := by
        calc
          W ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left hW_le_3L 3
          _ = 27 * L ^ 3 := by ring
      have hW2_le : W ^ 2 ≤ 9 * L ^ 3 := by
        calc
          W ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hW_le_3L 2
          _ = 9 * L ^ 2 := by ring
          _ ≤ 9 * L ^ 3 := by nlinarith
      have hpoly : 2 * W ^ 3 + 7 * W ^ 2 + 1 ≤ 118 * L ^ 3 := by
        have h1L : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
        omega
      have ht1 : t + 1 ≤ 2 * (n * L) := by
        have : 1 ≤ n * L := Nat.mul_pos hn hLpos
        omega
      have hg_bound : gRes.time ≤ 236 * (n * L ^ 4) := by
        calc
          gRes.time ≤ (t + 1) * (2 * W ^ 3 + 7 * W ^ 2 + 1) := hg_time
          _ ≤ (2 * (n * L)) * (118 * L ^ 3) := Nat.mul_le_mul ht1 hpoly
          _ = 236 * (n * L ^ 4) := by ring
      have hnL_le : n * L ≤ n * L ^ 4 := by
        have : L ≤ L ^ 4 := by
          have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L this
            _ = L ^ 4 := by ring
        exact Nat.mul_le_mul_left n this
      have hPlen_le : P.length ≤ n * L := by omega
      have hzl_le : zeroes.length ≤ n * L := hz_len ▸ hz_le_nL
      have hmul500 : 500 * n * L ^ 4 = 500 * (n * L ^ 4) := by ring
      rw [hmul500]
      omega
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [lemma36DetBuild, Nat.lt_irrefl, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨fun _ j ↦ j.elim0, ?_, Nat.zero_le _⟩
    rw [RegularDAGOpt.wireSize_allZero]
    exact Nat.zero_le _

end Papers.toc_v021a009
