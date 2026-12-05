module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.SmoothPrimeFactors

/-!
# Linear-Time Fisher–Yates Subset Sampling for Randomized DDF

This module provides `fisherYatesSampleProg`, an algorithmic building block for Theorem 4.8 and
Theorem 4.9 of Chris Umans and Siki Wang, `arXiv:2511.10851`, proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.fisherYatesSampleProg`: swap-with-last partial Fisher–Yates subset
  sampler running in `O(|R| + c' * (k + bitLen |R|) ^ 2)` bit operations (using `O(1)`-cost
  `.listGetD` and `.listSet` operations).
* `Papers.arxiv_2511_10851.fisherYatesSample_prob_transfer`,
  `Papers.arxiv_2511_10851.fisherYatesSample_alg_prob_ge_one_eighth`: fair-coin probability
  transfer and integer-parameter degree-extraction lower bound `≥ 1 / 8`.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators List

universe u

section FisherYatesSampler

/-- One step of swap-with-last partial Fisher–Yates without-replacement sampling on state
`((arr, m), (chosen, remCoins))`. -/
def fisherYatesStep (k : ℕ)
    (st : (List ℕ × ℕ) × (List ℕ × List Bool)) :
    (List ℕ × ℕ) × (List ℕ × List Bool) :=
  let arr := st.1.1
  let m := st.1.2
  let chosen := st.2.1
  let remCoins := st.2.2
  if m = 0 then st
  else
    let idx := bitsToNat (remCoins.take k) % m
    let m' := m - 1
    let picked := arr.getD idx 0
    let last := arr.getD m' 0
    ((arr.set idx last, m'), (picked :: chosen, remCoins.drop k))

/-- Swap-with-last partial Fisher–Yates subset sampler drawing `min c' R.length` elements without
replacement from `R` using `k`-bit blocks from `coins`. -/
def fisherYatesSample (R : List ℕ) (c' k : ℕ) (coins : List Bool) : List ℕ :=
  (Computability.natIterVal c' ((R, R.length), ([], coins))
    (fun _ st ↦ fisherYatesStep k st)).2.1

theorem fisherYatesSample_def (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    fisherYatesSample R c' k coins =
      (Computability.natIterVal c' ((R, R.length), ([], coins))
        (fun _ st ↦ fisherYatesStep k st)).2.1 := by rfl

private lemma fisherYatesStep_zero (k : ℕ)
    (st : (List ℕ × ℕ) × (List ℕ × List Bool)) (h : st.1.2 = 0) :
    fisherYatesStep k st = st := by
  simp [fisherYatesStep, h]

private lemma fisherYatesStep_ne_zero (k : ℕ)
    (st : (List ℕ × ℕ) × (List ℕ × List Bool)) (h : st.1.2 ≠ 0) :
    fisherYatesStep k st =
      ((st.1.1.set (bitsToNat (st.2.2.take k) % st.1.2) (st.1.1.getD (st.1.2 - 1) 0),
        st.1.2 - 1),
       (st.1.1.getD (bitsToNat (st.2.2.take k) % st.1.2) 0 :: st.2.1,
        st.2.2.drop k)) := by
  simp [fisherYatesStep, h]

private def fyBitsToNatExpr {V : Computability.ValTy → Type u}
    (bs : V (.list .bool)) : Computability.AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦
  .letBind (.natLit 1) fun one ↦
  .listFoldl bs z fun acc b ↦
    .letBind (.natAdd acc acc) fun twice ↦
    .ite b (.natAdd twice one) (.var twice)

private def fisherYatesStepExpr {V : Computability.ValTy → Type u}
    (k z one : V .nat)
    (st : V (.prod (.prod (.list .nat) .nat) (.prod (.list .nat) (.list .bool)))) :
    Computability.AlgExpr V
      (.prod (.prod (.list .nat) .nat) (.prod (.list .nat) (.list .bool))) :=
  .letBind (.fst st) fun am ↦
  .letBind (.fst am) fun arr ↦
  .letBind (.snd am) fun m ↦
  .letBind (.snd st) fun cc ↦
  .letBind (.fst cc) fun chosen ↦
  .letBind (.snd cc) fun remCoins ↦
  .letBind (.natEq m z) fun isZero ↦
  .ite isZero (.var st)
    (.letBind (.listTake k remCoins) fun chunk ↦
     .letBind (fyBitsToNatExpr chunk) fun val ↦
     .letBind (.natMod val m) fun idx ↦
     .letBind (.natSub m one) fun m' ↦
     .letBind (.listGetD arr idx z) fun picked ↦
     .letBind (.listGetD arr m' z) fun last ↦
     .letBind (.listSet arr idx last) fun arr' ↦
     .letBind (.cons picked chosen) fun chosen' ↦
     .letBind (.listDrop k remCoins) fun remCoins' ↦
     .letBind (.pair arr' m') fun am' ↦
     .letBind (.pair chosen' remCoins') fun cc' ↦
     .pair am' cc')

/-- Structured `AlgProg` computing `fisherYatesSample R c' k coins` in
`O(|R| + c' * (k + bitLen |R|) ^ 2)` dynamic bit operations. -/
def fisherYatesSampleProg :
    Computability.AlgProg.{u}
      (.prod (.list .nat) (.prod (.prod .nat .nat) (.list .bool))) (.list .nat) where
  expr inp :=
    .letBind (.fst inp) fun R ↦
    .letBind (.snd inp) fun rest ↦
    .letBind (.fst rest) fun ck ↦
    .letBind (.fst ck) fun c' ↦
    .letBind (.snd ck) fun k ↦
    .letBind (.snd rest) fun coins ↦
    .letBind (.listLength R) fun rLen ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natLit 1) fun one ↦
    .letBind .nil fun empNat ↦
    .letBind (.pair R rLen) fun am0 ↦
    .letBind (.pair empNat coins) fun cc0 ↦
    .letBind (.pair am0 cc0) fun st0 ↦
    .letBind (.natIter c' st0 fun _ st ↦ fisherYatesStepExpr k z one st) fun stFin ↦
    .letBind (.snd stFin) fun ccFin ↦
    .fst ccFin

private lemma evalExpr_bitsToNatExpr_fy (F : Type u) [Field F] (bs : List (ULift.{u} Bool)) :
    Computability.evalExpr F (fyBitsToNatExpr bs) = ULift.up (bitsToNat (bs.map ULift.down)) := by
  suffices hfold : ∀ (xs : List (ULift.{u} Bool)) (a : ℕ),
      xs.foldl
        (fun (acc : ULift.{u} ℕ) (b : ULift.{u} Bool) ↦
          if b.down = true then ULift.up (acc.down + acc.down + 1)
          else ULift.up (acc.down + acc.down))
        (ULift.up a) =
        ULift.up ((xs.map ULift.down).foldl (fun acc b ↦ 2 * acc + cond b 1 0) a) by
    simpa [fyBitsToNatExpr, bitsToNat_def] using hfold bs 0
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons b tl ih =>
    intro a; simp only [List.foldl_cons, List.map_cons]
    cases b.down <;> simp [two_mul, ih]

private lemma bitCostExpr_bitsToNatExpr_le_fy (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    (bs : List (ULift.{u} Bool)) {k : ℕ} (hlen : bs.length ≤ k) :
    Computability.bitCostExpr F mc (fyBitsToNatExpr bs) ≤ 3 * (k + 2) ^ 2 := by
  suffices hfold : ∀ (xs : List (ULift.{u} Bool)) (init : ℕ),
      (init + 1) * 2 ^ xs.length ≤ 2 ^ k →
        Computability.listFoldlCost xs (ULift.up init)
          (fun acc b ↦
            if b.down = true then ULift.up (acc.down + acc.down + 1)
            else ULift.up (acc.down + acc.down))
          (fun acc b ↦
            Computability.bitLen acc.down +
              (1 + if b.down = true then
                max (Computability.bitLen (acc.down + acc.down)) 1
              else 0)) ≤
          1 + xs.length * (2 * k + 5) by
    have h0 := hfold bs 0 (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen)
    have hgoal : 1 + (1 + (1 + bs.length * (2 * k + 5))) ≤ 3 * (k + 2) ^ 2 := by nlinarith
    simpa [fyBitsToNatExpr] using
      le_trans (Nat.add_le_add_left (Nat.add_le_add_left h0 1) 1) hgoal
  intro xs; induction xs with
  | nil => intro _ _; simp
  | cons b tl ih =>
    intro init hbound
    rw [List.length_cons, pow_succ] at hbound
    have hpow_pos : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ 2 (by decide)
    have h2init : (init + 1) * 2 ≤ 2 ^ k := by nlinarith
    have hbl1 : Computability.bitLen init ≤ k + 1 := by
      rcases Nat.eq_zero_or_pos init with rfl | hp
      · simp
      · exact bitLen_le_of_lt_two_pow (by omega) (lt_of_lt_of_le (by omega : init < 2 ^ k)
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
    have hbl2 : Computability.bitLen (init + init) ≤ k + 1 := by
      rcases Nat.eq_zero_or_pos (init + init) with h0 | hp
      · rw [h0]; simp
      · exact bitLen_le_of_lt_two_pow (by omega) (lt_of_lt_of_le (by omega : init + init < 2 ^ k)
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
    let next : ℕ := if b.down = true then init + init + 1 else init + init
    have hnext_bound : (next + 1) * 2 ^ tl.length ≤ 2 ^ k := by
      have : next + 1 ≤ (init + 1) * 2 := by dsimp [next]; split_ifs <;> omega
      nlinarith
    have hrec := ih next hnext_bound
    have hnext_eq :
        (if b.down = true then (ULift.up (init + init + 1) : ULift.{u} ℕ)
         else ULift.up (init + init)) = ULift.up next := by
      dsimp [next]; split_ifs <;> rfl
    rw [listFoldlCost_cons, List.length_cons, hnext_eq]
    have hstep :
        Computability.bitLen init +
          (1 + if b.down = true then max (Computability.bitLen (init + init)) 1 else 0) ≤
          2 * k + 4 := by
      split_ifs <;> omega
    calc (1 + (Computability.bitLen init + _)) + Computability.listFoldlCost tl (ULift.up next) _ _
        ≤ (1 + (2 * k + 4)) + (1 + tl.length * (2 * k + 5)) :=
          Nat.add_le_add (Nat.add_le_add_left hstep 1) hrec
      _ = 1 + (tl.length + 1) * (2 * k + 5) := by ring

private lemma map_down_map_up_bool (xs : List Bool) :
    (xs.map (ULift.up.{u})).map ULift.down = xs := by
  induction xs with
  | nil => rfl
  | cons b _ ih => exact congrArg (b :: ·) ih

/-- Exact evaluation and linear-in-`|R|` bit-cost bound for `fisherYatesSampleProg`. -/
theorem fisherYatesSampleProg_spec (F : Type u) [Field F] (mc : ℕ → ℕ → ℕ)
    (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    fisherYatesSampleProg.eval F (R, ((c', k), coins)) = fisherYatesSample R c' k coins ∧
      fisherYatesSampleProg.bitCost F mc (R, ((c', k), coins)) ≤
        R.length + 25 + 32 * (c' + 1) * (k + Computability.bitLen (R.length + 2) + 2) ^ 2 := by
  set U := k + Computability.bitLen (R.length + 2) + 2
  have hU2 : 2 ≤ U := by omega
  have hU_sq : 4 ≤ U ^ 2 := Nat.pow_le_pow_left hU2 2
  have hU_le_sq : U ≤ U ^ 2 := Nat.le_self_pow (by decide) U
  let liftSt : (List ℕ × ℕ) × (List ℕ × List Bool) →
      (List (ULift.{u} ℕ) × ULift.{u} ℕ) × (List (ULift.{u} ℕ) × List (ULift.{u} Bool)) :=
    fun s ↦ ((s.1.1.map ULift.up, ULift.up s.1.2), (s.2.1.map ULift.up, s.2.2.map ULift.up))
  have hstep : ∀ s : (List ℕ × ℕ) × (List ℕ × List Bool), s.1.2 ≤ R.length →
      Computability.evalExpr F (fisherYatesStepExpr (ULift.up k) (ULift.up 0) (ULift.up 1)
          (liftSt s)) = liftSt (fisherYatesStep k s) ∧
      Computability.bitCostExpr F mc (fisherYatesStepExpr (ULift.up k) (ULift.up 0) (ULift.up 1)
          (liftSt s)) ≤ 31 * U ^ 2 := by
    intro s hm_le
    dsimp only [fisherYatesStepExpr, liftSt]
    by_cases hm0 : s.1.2 = 0
    · refine ⟨?_, ?_⟩
      · rw [fisherYatesStep_zero k s hm0]
        simp [hm0]
      · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natEq,
          bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_natEq, hm0, decide_true,
          ↓reduceIte, bitCostExpr_var, Computability.bitLen_zero, max_self]
        linarith
    · refine ⟨?_, ?_⟩
      · rw [fisherYatesStep_ne_zero k s hm0]
        simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natEq,
          show decide (s.1.2 = 0) = false by simp [hm0], evalExpr_ite, Bool.false_eq_true,
          ↓reduceIte, evalExpr_listTake, ← List.map_take, evalExpr_bitsToNatExpr_fy,
          map_down_map_up_bool, evalExpr_natMod, evalExpr_natSub, evalExpr_listGetD,
          evalExpr_listSet, evalExpr_cons, evalExpr_listDrop, evalExpr_pair]
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.map_set, List.map_drop]
      · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natEq,
          bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_natEq,
          show decide (s.1.2 = 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte,
          bitCostExpr_listTake, evalExpr_listTake, ← List.map_take,
          evalExpr_bitsToNatExpr_fy, map_down_map_up_bool,
          bitCostExpr_natMod, bitCostExpr_natSub, bitCostExpr_listGetD, bitCostExpr_listSet,
          bitCostExpr_cons, bitCostExpr_listDrop, bitCostExpr_pair, evalExpr_natMod,
          evalExpr_natSub, evalExpr_listGetD, evalExpr_listSet, evalExpr_cons, evalExpr_listDrop,
          List.length_map, Computability.bitLen_zero, Computability.bitLen_one]
        have hbn_c := bitCostExpr_bitsToNatExpr_le_fy F mc ((s.2.2.take k).map ULift.up) (k := k)
          (by rw [List.length_map]; exact List.length_take_le k s.2.2)
        set val := bitsToNat (s.2.2.take k)
        have hval_lt : val < 2 ^ k := lt_of_lt_of_le (bitsToNat_lt_two_pow _)
          (Nat.pow_le_pow_right (by decide) (List.length_take_le k s.2.2))
        have hbl_val : Computability.bitLen val ≤ k + 1 := by
          rcases Nat.eq_zero_or_pos val with h0 | hp
          · rw [h0]; simp
          · exact bitLen_le_of_lt_two_pow (by omega)
              (lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
        have hbl_m : Computability.bitLen s.1.2 ≤ Computability.bitLen (R.length + 2) :=
          Computability.bitLen_mono (by omega)
        have hfi_mod : Computability.fastIntOpCost val s.1.2 ≤ 4 * U ^ 2 := by
          rw [Computability.fastIntOpCost_def]
          have hmU : max (Computability.bitLen val) (Computability.bitLen s.1.2) ≤ U :=
            max_le (by omega) (by omega)
          calc _ ≤ U * (Computability.bitLen U) ^ 2 :=
                Nat.mul_le_mul hmU (Nat.pow_le_pow_left (Computability.bitLen_mono hmU) 2)
            _ ≤ U * (4 * U) := Nat.mul_le_mul_left U (sq_bitLen_le_four_mul (by omega))
            _ = 4 * U ^ 2 := by ring
        have hmin1 : min k s.2.2.length ≤ U := (min_le_left _ _).trans (by omega)
        have hmax_m : max (Computability.bitLen s.1.2) 1 ≤ U := max_le (by omega) (by omega)
        have hk2_U : (k + 2) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
        linarith
  let stSeq : ℕ → (List ℕ × ℕ) × (List ℕ × List Bool) := fun j ↦
    Computability.natIterVal j ((R, R.length), ([], coins)) (fun _ s ↦ fisherYatesStep k s)
  have hm_inv : ∀ j, (stSeq j).1.2 ≤ R.length := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change (fisherYatesStep k (stSeq j)).1.2 ≤ R.length
      by_cases h0 : (stSeq j).1.2 = 0
      · rw [fisherYatesStep_zero k _ h0]; exact ih
      · rw [fisherYatesStep_ne_zero k _ h0]; dsimp only; omega
  have hit := Computability.natIter_invariant_and_bitCost_le
    (s := .prod (.prod (.list .nat) .nat) (.prod (.list .nat) (.list .bool)))
    F mc c' (31 * U ^ 2)
    (liftSt (stSeq 0))
    (fun _ st ↦ fisherYatesStepExpr (ULift.up k) (ULift.up 0) (ULift.up 1) st)
    (fun j st ↦ st = liftSt (stSeq j)) rfl
    (fun j _ st hst ↦ by
      subst hst
      obtain ⟨he, hc⟩ := hstep (stSeq j) (hm_inv j)
      exact ⟨he, hc⟩)
  have hto : Computability.AlgType.toSem (R := F)
      (t := .prod (.list .nat) (.prod (.prod .nat .nat) (.list .bool)))
      (R, ((c', k), coins)) =
      (R.map ULift.up, ((ULift.up c', ULift.up k), coins.map ULift.up)) := rfl
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, hto]; dsimp only [fisherYatesSampleProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listLength, List.length_map,
      evalExpr_natLit, evalExpr_nil, evalExpr_pair]
    change (Computability.AlgType.toSem (R := F) (t := .list .nat)).symm
      (Computability.evalExpr F
        (.natIter (s := .prod (.prod (.list .nat) .nat) (.prod (.list .nat) (.list .bool)))
          (ULift.up c') (liftSt (stSeq 0))
          fun _ st ↦ fisherYatesStepExpr (ULift.up k) (ULift.up 0) (ULift.up 1) st)).2.1 = _
    rw [hit.1]
    dsimp only [liftSt, stSeq]
    rw [Computability.AlgType.toSem_list, Computability.listMapEquiv_symm_apply]
    simp [fisherYatesSample, Function.comp_def]
  · rw [algProg_bitCost_eq, hto]; dsimp only [fisherYatesSampleProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listLength,
      bitCostExpr_natLit, bitCostExpr_nil, bitCostExpr_pair, evalExpr_fst, evalExpr_snd,
      evalExpr_listLength, List.length_map, evalExpr_natLit, evalExpr_nil, evalExpr_pair,
      Computability.bitLen_zero, Computability.bitLen_one]
    have hc_it := hit.2
    have hst0 : stSeq 0 = ((R, R.length), ([], coins)) := rfl
    rw [hst0] at hc_it
    dsimp only [liftSt] at hc_it
    simp only [List.map_nil] at hc_it
    have hc_mul : 1 + c' * (1 + 31 * U ^ 2) ≤ 32 * (c' + 1) * U ^ 2 := by nlinarith
    linarith

-- Combinatorial & distributional properties of `fisherYatesSample`

private lemma natIterVal_const_add {α : Type*} (a b : ℕ) (init : α) (g : α → α) :
    Computability.natIterVal (a + b) init (fun _ x ↦ g x) =
      Computability.natIterVal b (Computability.natIterVal a init (fun _ x ↦ g x))
        (fun _ x ↦ g x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change g (Computability.natIterVal (a + b) init (fun _ x ↦ g x)) =
      g (Computability.natIterVal b _ (fun _ x ↦ g x))
    rw [ih]

private lemma natIterVal_const_succ_fy {α : Type*} (n : ℕ) (init : α) (g : α → α) :
    Computability.natIterVal (n + 1) init (fun _ x ↦ g x) =
      Computability.natIterVal n (g init) (fun _ x ↦ g x) := by
  simpa [Nat.one_add] using natIterVal_const_add 1 n init g

private lemma take_set_of_lt {α : Type*} (xs : List α) {i k : ℕ} (hik : i < k) (v : α) :
    (xs.set i v).take k = (xs.take k).set i v := by
  induction xs generalizing i k with
  | nil => simp
  | cons a tl ih =>
    rcases k with _ | k
    · omega
    · rcases i with _ | i
      · simp
      · simp [ih (Nat.lt_of_succ_lt_succ hik)]

private lemma take_set_self {α : Type*} (xs : List α) (k : ℕ) (v : α) :
    (xs.set k v).take k = xs.take k := by
  induction xs generalizing k with
  | nil => simp
  | cons a tl ih =>
    rcases k with _ | k
    · simp
    · simp [ih k]

private lemma perm_eraseIdx_append_singleton {α : Type*} (xs : List α) (z : α) {i : ℕ}
    (hi : i < xs.length) :
    ((xs ++ [z]).eraseIdx i).Perm (xs.set i z) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases i with _ | i
    · simp only [List.cons_append, List.eraseIdx_zero, List.set_cons_zero]
      exact List.perm_append_singleton z tl
    · simp only [List.cons_append, List.eraseIdx_cons_succ, List.set_cons_succ]
      exact (ih (Nat.lt_of_succ_lt_succ hi)).cons a

private lemma take_set_last_perm_eraseIdx (arr : List ℕ) {m idx : ℕ}
    (hm : m ≤ arr.length) (hidx : idx < m) :
    ((arr.set idx (arr.getD (m - 1) 0)).take (m - 1)).Perm ((arr.take m).eraseIdx idx) := by
  have hm1_lt : m - 1 < arr.length := by omega
  let last := arr[m - 1]'hm1_lt
  have hlast_eq : arr.getD (m - 1) 0 = last := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1_lt]
    rfl
  have hL_split : arr.take m = arr.take (m - 1) ++ [last] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.take_succ_eq_append_getElem hm1_lt]
  have hlen1 : (arr.take (m - 1)).length = m - 1 := List.length_take_of_le (by omega)
  rw [hlast_eq]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt | rfl
  · rw [take_set_of_lt arr hlt, hL_split]
    exact (perm_eraseIdx_append_singleton (arr.take (m - 1)) last (by omega)).symm
  · rw [take_set_self arr (m - 1), hL_split, List.eraseIdx_append_of_length_le hlen1.le,
      hlen1, Nat.sub_self, List.eraseIdx_zero, List.tail_cons, List.append_nil]

private lemma perm_getElem_cons_eraseIdx_fy {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.Perm (L[i] :: L.eraseIdx i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases i with _ | j
    · exact List.Perm.refl _
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa [List.eraseIdx_cons_succ] using (ih hi).cons a |>.trans (List.Perm.swap _ _ _)

private lemma fisherYates_iter_perm_and_append (k : ℕ) :
    ∀ (t : ℕ) (arr : List ℕ) (m : ℕ) (chosen : List ℕ) (coins : List Bool),
      m ≤ arr.length →
      let fin := Computability.natIterVal t ((arr, m), (chosen, coins))
        (fun _ st ↦ fisherYatesStep k st)
      fin.1.2 = m - min t m ∧
        fin.1.2 ≤ fin.1.1.length ∧
        (fin.1.1.take fin.1.2 ++ fin.2.1).Perm (arr.take m ++ chosen) ∧
        ∃ extra : List ℕ, extra.length = min t m ∧ fin.2.1 = extra ++ chosen := by
  intro t
  induction t with
  | zero =>
    intro arr m chosen coins hm
    exact ⟨by simp, hm, List.Perm.refl _, [], by simp, rfl⟩
  | succ t ih =>
    intro arr m chosen coins hm
    rw [natIterVal_const_succ_fy]
    by_cases hm0 : m = 0
    · subst hm0
      rw [fisherYatesStep_zero k _ rfl]
      have h0 : ∀ n c, Computability.natIterVal n ((arr, 0), (chosen, c))
          (fun _ st ↦ fisherYatesStep k st) = ((arr, 0), (chosen, c)) := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro c
          rw [natIterVal_const_succ_fy, fisherYatesStep_zero k _ rfl]
          exact ihn c
      rw [h0 t coins]
      exact ⟨by simp, hm, List.Perm.refl _, [], by simp, rfl⟩
    · rw [fisherYatesStep_ne_zero k _ hm0]
      dsimp only
      set idx := bitsToNat (coins.take k) % m
      have hidx : idx < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
      have hm'_le : m - 1 ≤ (arr.set idx (arr.getD (m - 1) 0)).length := by simp; omega
      obtain ⟨hfin_m, hfin_le, hfin_perm, extra, hex_len, hex_eq⟩ :=
        ih (arr.set idx (arr.getD (m - 1) 0)) (m - 1) (arr.getD idx 0 :: chosen) (coins.drop k)
          hm'_le
      refine ⟨by omega, hfin_le, hfin_perm.trans ?_, extra ++ [arr.getD idx 0],
        by simp [hex_len]; omega,
        by rw [hex_eq, List.append_assoc]; rfl⟩
      have hp1 := take_set_last_perm_eraseIdx arr hm hidx
      have hget : arr.getD idx 0 =
        (arr.take m)[idx]'(by rw [List.length_take_of_le hm]; exact hidx) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp [List.getElem_take]
      rw [hget]
      calc ((arr.set idx (arr.getD (m - 1) 0)).take (m - 1) ++
            ((arr.take m)[idx]'(by rw [List.length_take_of_le hm]; exact hidx) :: chosen))
          ~ ((arr.take m).eraseIdx idx ++
              ((arr.take m)[idx]'(by rw [List.length_take_of_le hm]; exact hidx) :: chosen)) :=
            hp1.append_right _
        _ ~ (((arr.take m)[idx]'(by rw [List.length_take_of_le hm]; exact hidx) ::
              (arr.take m).eraseIdx idx) ++ chosen) := by
            simp
        _ ~ (arr.take m ++ chosen) :=
            (perm_getElem_cons_eraseIdx_fy (arr.take m)
              (by rw [List.length_take_of_le hm]; exact hidx)).symm.append_right chosen

/-- Every output of `fisherYatesSample R c' k coins` is a sub-multiset (`List.Subperm`) of `R`. -/
theorem fisherYatesSample_subperm (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (fisherYatesSample R c' k coins).Subperm R := by
  obtain ⟨_, _, hperm, _⟩ := fisherYates_iter_perm_and_append k c' R R.length [] coins le_rfl
  rw [List.take_length, List.append_nil] at hperm
  exact (List.sublist_append_right _ _).subperm.trans hperm.subperm

/-- The product of `fisherYatesSample R c' k coins` divides `R.prod`. -/
theorem prod_fisherYatesSample_dvd (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (fisherYatesSample R c' k coins).prod ∣ R.prod := by
  obtain ⟨_, _, hperm, _⟩ := fisherYates_iter_perm_and_append k c' R R.length [] coins le_rfl
  rw [List.take_length, List.append_nil] at hperm
  rw [← hperm.prod_eq, List.prod_append]
  exact dvd_mul_left _ _

/-- `fisherYatesSample R c' k coins` has exact length `min c' R.length`. -/
@[simp]
theorem length_fisherYatesSample (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    (fisherYatesSample R c' k coins).length = min c' R.length := by
  obtain ⟨_, _, _, extra, hlen, heq⟩ :=
    fisherYates_iter_perm_and_append k c' R R.length [] coins le_rfl
  rw [fisherYatesSample_def, heq, List.append_nil, hlen]

/-- Monotonicity of sampled subset products in `c'`: for `c₁ ≤ c₂`,
`(fisherYatesSample R c₁ k coins).prod` divides `(fisherYatesSample R c₂ k coins).prod`. -/
theorem prod_fisherYatesSample_dvd_of_le (R : List ℕ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (k : ℕ) (coins : List Bool) :
    (fisherYatesSample R c₁ k coins).prod ∣ (fisherYatesSample R c₂ k coins).prod := by
  rw [fisherYatesSample_def, fisherYatesSample_def, show c₂ = c₁ + (c₂ - c₁) by omega,
    natIterVal_const_add]
  set st1 := Computability.natIterVal c₁ ((R, R.length), ([],
    coins)) (fun _ st ↦ fisherYatesStep k st)
  have hm1 : st1.1.2 ≤ st1.1.1.length :=
    (fisherYates_iter_perm_and_append k c₁ R R.length [] coins le_rfl).2.1
  obtain ⟨_, _, _, extra, _, heq⟩ :=
    fisherYates_iter_perm_and_append k (c₂ - c₁) st1.1.1 st1.1.2 st1.2.1 st1.2.2 hm1
  rw [heq, List.prod_append]
  exact dvd_mul_left _ _

/-- `fisherYatesSample R c' k coins` depends only on the first `c' * k` bits of `coins`. -/
theorem fisherYatesSample_eq_take (R : List ℕ) (c' k : ℕ) (coins : List Bool) :
    fisherYatesSample R c' k coins = fisherYatesSample R c' k (coins.take (c' * k)) := by
  suffices haux : ∀ (t : ℕ) (am : List ℕ × ℕ) (chosen : List ℕ) (cs : List Bool),
      (Computability.natIterVal t (am, (chosen, cs)) (fun _ st ↦ fisherYatesStep k st)).2.1 =
      (Computability.natIterVal t (am, (chosen, cs.take (t * k)))
        (fun _ st ↦ fisherYatesStep k st)).2.1 from
    haux c' (R, R.length) [] coins
  intro t; induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro am chosen cs
    rw [natIterVal_const_succ_fy, natIterVal_const_succ_fy]
    by_cases hm0 : am.2 = 0
    · rw [fisherYatesStep_zero k _ hm0, fisherYatesStep_zero k _ hm0]
      have h0 : ∀ n cs', (Computability.natIterVal n (am, (chosen, cs'))
          (fun _ st ↦ fisherYatesStep k st)).2.1 = chosen := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro cs'
          rw [natIterVal_const_succ_fy, fisherYatesStep_zero k _ hm0]
          exact ihn cs'
      rw [h0 t cs, h0 t (cs.take ((t + 1) * k))]
    · rw [fisherYatesStep_ne_zero k _ hm0, fisherYatesStep_ne_zero k _ hm0]
      dsimp only
      have htake1 : (cs.take ((t + 1) * k)).take k = cs.take k := by
        rw [List.take_take, min_eq_left (by nlinarith)]
      have hdrop1 : (cs.take ((t + 1) * k)).drop k = (cs.drop k).take (t * k) := by
        rw [List.drop_take, show (t + 1) * k - k = t * k by rw [Nat.succ_mul, Nat.add_sub_cancel]]
      rw [htake1, hdrop1]
      exact ih _ _ (cs.drop k)

-- Permutation invariance of `subsetProd` good-subset cardinality and Fisher–Yates counting bound

private lemma exists_finEquiv_of_perm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₂[(e i).val] = L₁[i.val] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun j ↦ (e j).succ)
      invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
      left_inv := fun i ↦ by refine Fin.cases rfl (fun j ↦ ?_) i; simp
      right_inv := fun i ↦ by refine Fin.cases rfl (fun j ↦ ?_) i; simp }, ?_⟩
    intro i; refine Fin.cases rfl (fun j ↦ ?_) i
    simp only [Fin.val_succ, List.getElem_cons_succ]
    exact he j
  | swap x y l =>
    refine ⟨{
      toFun := fun i ↦
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else ⟨i.val, by have := i.isLt; simp at this ⊢; omega⟩
      invFun := fun i ↦
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else ⟨i.val, by have := i.isLt; simp at this ⊢; omega⟩
      left_inv := fun i ↦ by rcases i with ⟨_ | _ | n, hi⟩ <;> rfl
      right_inv := fun i ↦ by rcases i with ⟨_ | _ | n, hi⟩ <;> rfl }, ?_⟩
    intro i
    rcases i with ⟨_ | _ | n, hi⟩ <;> rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma card_powersetCard_subsetProd_of_perm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂)
    (c' : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (((Finset.univ : Finset (Fin L₁.length)).powersetCard c').filter
        fun S ↦ Q (subsetProd L₁ S)).card =
      (((Finset.univ : Finset (Fin L₂.length)).powersetCard c').filter
        fun S ↦ Q (subsetProd L₂ S)).card := by
  obtain ⟨e, he⟩ := exists_finEquiv_of_perm hp
  have hprod : ∀ S : Finset (Fin L₁.length),
      subsetProd L₂ (S.map e.toEmbedding) = subsetProd L₁ S := by
    intro S; rw [subsetProd_def, subsetProd_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ he i
  refine Finset.card_bij (fun S _ ↦ S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSc, hQ⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_map, (Finset.mem_powersetCard.mp hSc).2]
    · rwa [hprod S]
  · intro S₁ _ S₂ _ h; exact Finset.map_inj.mp h
  · intro T hT
    obtain ⟨hTc, hQ⟩ := Finset.mem_filter.mp hT
    let S := T.map e.symm.toEmbedding
    have hST : S.map e.toEmbedding = T := by
      ext x; simp [S]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      hST⟩
    · simp [S, (Finset.mem_powersetCard.mp hTc).2]
    · rwa [← hprod S, hST]

private def liftEraseEmb_fy {L : List ℕ} (idx : Fin L.length) :
    Fin (L.eraseIdx idx.val).length ↪ Fin L.length where
  toFun j :=
    ⟨if j.val < idx.val then j.val else j.val + 1, by
      have hj : j.val < L.length - 1 := List.length_eraseIdx_of_lt idx.isLt ▸ j.isLt
      have := idx.isLt; split_ifs <;> omega⟩
  inj' j₁ j₂ h := by
    have hv := congrArg Fin.val h; dsimp only at hv; ext; split_ifs at hv <;> omega

private lemma liftEraseEmb_fy_val {L : List ℕ} (idx : Fin L.length)
    (j : Fin (L.eraseIdx idx.val).length) :
    (liftEraseEmb_fy idx j).val = if j.val < idx.val then j.val else j.val + 1 := rfl

private lemma list_getElem_eq_of_eq {α : Type*} (xs : List α) {i₁ i₂ : ℕ}
    {h₁ : i₁ < xs.length} {h₂ : i₂ < xs.length} (h : i₁ = i₂) :
    xs[i₁]'h₁ = xs[i₂]'h₂ := by subst h; rfl

private lemma sum_subsetGoodCount_eraseIdx_fy (L : List ℕ) {s : ℕ} (hs : s + 1 ≤ L.length)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ idx : Fin L.length,
        (((Finset.univ : Finset (Fin (L.eraseIdx idx.val).length)).powersetCard s).filter
          fun S' ↦ Q (subsetProd (L.eraseIdx idx.val) S' * L[idx.val])).card) =
      (s + 1) *
        (((Finset.univ : Finset (Fin L.length)).powersetCard (s + 1)).filter
          fun S ↦ Q (subsetProd L S)).card := by
  let Pairs := (Finset.univ : Finset (Fin L.length)).sigma fun idx ↦
    (((Finset.univ : Finset (Fin (L.eraseIdx idx.val).length)).powersetCard s).filter
      fun S' ↦ Q (subsetProd (L.eraseIdx idx.val) S' * L[idx.val]))
  let GoodS := (((Finset.univ : Finset (Fin L.length)).powersetCard (s + 1)).filter
    fun S ↦ Q (subsetProd L S))
  let Pointed := GoodS.sigma fun S ↦ S
  have hPairs : Pairs.card = _ := Finset.card_sigma _ _
  have hPointed : Pointed.card = (s + 1) * GoodS.card := by
    rw [Finset.card_sigma]
    have hconst : ∀ S ∈ GoodS, S.card = s + 1 := fun S hS ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotMem : ∀ (idx : Fin L.length) (T : Finset (Fin (L.eraseIdx idx.val).length)),
      idx ∉ T.map (liftEraseEmb_fy idx) := by
    intro idx T; simp only [Finset.mem_map, not_exists, not_and]
    intro j _ h; have hv := congrArg Fin.val h; rw [liftEraseEmb_fy_val] at hv
    split_ifs at hv <;> omega
  have hprod_ins : ∀ (idx : Fin L.length) (T : Finset (Fin (L.eraseIdx idx.val).length)),
      subsetProd L (insert idx (T.map (liftEraseEmb_fy idx))) =
        subsetProd (L.eraseIdx idx.val) T * L[idx.val] := by
    intro idx T
    rw [subsetProd_def, subsetProd_def, Finset.prod_insert (hnotMem idx T), Finset.prod_map,
      mul_comm]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [List.getElem_eraseIdx]
    split_ifs with hj
    · exact list_getElem_eq_of_eq L (by simp [liftEraseEmb_fy_val, hj])
    · exact list_getElem_eq_of_eq L (by simp [liftEraseEmb_fy_val, hj])
  rw [← hPairs, ← hPointed]
  refine Finset.card_bij (fun p _ ↦ ⟨insert p.1 (p.2.map (liftEraseEmb_fy p.1)), p.1⟩) ?_ ?_ ?_
  · rintro ⟨idx, S'⟩ hp
    obtain ⟨_, hS'⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hS'_card, hQ⟩ := Finset.mem_filter.mp hS'
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, (hprod_ins idx S').symm ▸ hQ⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (hnotMem idx S'), Finset.card_map,
      (Finset.mem_powersetCard.mp hS'_card).2]
  · rintro ⟨idx₁, S₁⟩ _ ⟨idx₂, S₂⟩ _ heq
    obtain ⟨hS_eq, hidx_heq⟩ := Sigma.mk.inj_iff.mp heq
    have hidx : idx₁ = idx₂ := eq_of_heq hidx_heq
    subst hidx
    have herase := congrArg (fun X ↦ X.erase idx₁) hS_eq
    rw [Finset.erase_insert (hnotMem idx₁ S₁), Finset.erase_insert (hnotMem idx₁ S₂),
      Finset.map_inj] at herase
    exact Sigma.ext rfl (heq_of_eq herase)
  · rintro ⟨S, idx⟩ hp
    obtain ⟨hS_good, hidx_mem⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hS_card, hQ⟩ := Finset.mem_filter.mp hS_good
    have hcardS : S.card = s + 1 := (Finset.mem_powersetCard.mp hS_card).2
    let S' : Finset (Fin (L.eraseIdx idx.val).length) :=
      Finset.univ.filter fun j ↦ liftEraseEmb_fy idx j ∈ S.erase idx
    have hmap_eq : S'.map (liftEraseEmb_fy idx) = S.erase idx := by
      ext x; simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ?_⟩
      have hx_ne : x.val ≠ idx.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
      have := x.isLt; have := idx.isLt
      let j : Fin (L.eraseIdx idx.val).length :=
        ⟨if x.val < idx.val then x.val else x.val - 1, by
          rw [List.length_eraseIdx_of_lt idx.isLt]; split_ifs <;> omega⟩
      have hjx : liftEraseEmb_fy idx j = x := by
        ext; rw [liftEraseEmb_fy_val]; dsimp only [j]; split_ifs <;> omega
      exact ⟨j, hjx.symm ▸ hx, hjx⟩
    have hins : insert idx (S'.map (liftEraseEmb_fy idx)) = S := by
      rw [hmap_eq, Finset.insert_erase hidx_mem]
    have hcardS' : S'.card = s := by
      have := congrArg Finset.card hmap_eq
      rw [Finset.card_map, Finset.card_erase_of_mem hidx_mem, hcardS] at this; omega
    refine ⟨⟨idx, S'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ idx, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS'⟩, ?_⟩⟩,
      Sigma.ext hins (HEq.refl idx)⟩
    rw [← hprod_ins idx S', hins]; exact hQ

private def splitBoolVecEquiv (a b : ℕ) :
    ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a + b) → Bool) where
  toFun fg i :=
    if hi : i.val < a then fg.1 ⟨i.val, hi⟩
    else fg.2 ⟨i.val - a, by have := i.isLt; omega⟩
  invFun h :=
    (fun i ↦ h ⟨i.val, by have := i.isLt; omega⟩,
     fun j ↦ h ⟨a + j.val, by have := j.isLt; omega⟩)
  left_inv := by
    rintro ⟨f, g⟩; ext i
    · simp [i.isLt]
    · simp [show ¬ (a + i.val < a) by omega]
  right_inv := by
    intro h; ext i; dsimp only; split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

private lemma take_ofFn_splitBoolVecEquiv (a b : ℕ) (fg : (Fin a → Bool) × (Fin b → Bool)) :
    (List.ofFn (splitBoolVecEquiv a b fg)).take a = List.ofFn fg.1 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hia : i < a := by simpa using hi₂
  simp [splitBoolVecEquiv, hia]

private lemma drop_ofFn_splitBoolVecEquiv (a b : ℕ) (fg : (Fin a → Bool) × (Fin b → Bool)) :
    (List.ofFn (splitBoolVecEquiv a b fg)).drop a = List.ofFn fg.2 := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp [splitBoolVecEquiv, show ¬ (a + j < a) by omega]

private lemma bitsToNat_ofFn_inj_fy (k : ℕ) :
    Function.Injective (fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f)) := by
  induction k with
  | zero => intro _ _ _; exact funext fun i ↦ Fin.elim0 i
  | succ k ih =>
    intro f₁ f₂ heq
    dsimp only at heq
    rw [List.ofFn_succ, List.ofFn_succ, bitsToNat_cons, bitsToNat_cons, List.length_ofFn,
      List.length_ofFn] at heq
    have hlt₁ : bitsToNat (List.ofFn fun i : Fin k ↦ f₁ i.succ) < 2 ^ k := by
      simpa using bitsToNat_lt_two_pow (List.ofFn fun i : Fin k ↦ f₁ i.succ)
    have hlt₂ : bitsToNat (List.ofFn fun i : Fin k ↦ f₂ i.succ) < 2 ^ k := by
      simpa using bitsToNat_lt_two_pow (List.ofFn fun i : Fin k ↦ f₂ i.succ)
    have h0 : f₁ 0 = f₂ 0 := by
      cases h1 : f₁ 0 <;> cases h2 : f₂ 0 <;> simp [h1, h2] at heq ⊢ <;> omega
    have htl : (fun i : Fin k ↦ f₁ i.succ) = (fun i : Fin k ↦ f₂ i.succ) :=
      ih (by rw [h0] at heq; exact Nat.add_left_cancel heq)
    ext i; exact Fin.cases h0 (fun j ↦ congrFun htl j) i

private lemma card_coins_mod_eq_ge_fy (k : ℕ) {c : ℕ} (hc : 0 < c) (r : Fin c) :
    2 ^ k / c ≤
      (Finset.univ.filter fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f) % c = r.val).card := by
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    Equiv.ofBijective
      (fun f ↦ ⟨bitsToNat (List.ofFn f), by simpa using bitsToNat_lt_two_pow (List.ofFn f)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun f₁ f₂ h ↦ bitsToNat_ofFn_inj_fy k (congrArg Fin.val h), by simp⟩)
  have hbij :
      (Finset.univ.filter fun f : Fin k → Bool ↦ bitsToNat (List.ofFn f) % c = r.val).card =
        (Finset.univ.filter fun v : Fin (2 ^ k) ↦ v.val % c = r.val).card := by
    refine Finset.card_bij (fun f _ ↦ e f)
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun v hv ↦ ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩)
    change (e (e.symm v)).val % c = r.val
    rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2
  rw [hbij]
  let emb : ℕ → Fin (2 ^ k) := fun q ↦
    if hq : c * q + r.val < 2 ^ k then ⟨c * q + r.val, hq⟩ else ⟨0, Nat.two_pow_pos k⟩
  have hsub : (Finset.range (2 ^ k / c)).image emb ⊆
      Finset.univ.filter fun v : Fin (2 ^ k) ↦ v.val % c = r.val := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hq_lt : q < 2 ^ k / c := Finset.mem_range.mp hq
    have hlt : c * q + r.val < 2 ^ k := by nlinarith [Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    simp [emb, hlt, Nat.mod_eq_of_lt r.isLt]
  have hinj : Set.InjOn emb (Finset.range (2 ^ k / c)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hlt₁ : c * q₁ + r.val < 2 ^ k := by
      nlinarith [Finset.mem_range.mp hq₁, Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    have hlt₂ : c * q₂ + r.val < 2 ^ k := by
      nlinarith [Finset.mem_range.mp hq₂, Nat.div_mul_le_self (2 ^ k) c, r.isLt]
    have hv := congrArg Fin.val heq
    simp only [emb, hlt₁, hlt₂, ↓reduceDIte] at hv; nlinarith
  calc 2 ^ k / c = (Finset.range (2 ^ k / c)).card := (Finset.card_range _).symm
    _ = ((Finset.range (2 ^ k / c)).image emb).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma fy_iter_chosen_append (k : ℕ) :
    ∀ (t : ℕ) (am : List ℕ × ℕ) (chosen : List ℕ) (cs : List Bool),
      (Computability.natIterVal t (am, (chosen, cs)) (fun _ st ↦ fisherYatesStep k st)).2.1 =
        (Computability.natIterVal t (am, ([], cs)) (fun _ st ↦ fisherYatesStep k st)).2.1 ++
          chosen := by
  intro t; induction t with
  | zero => intro _ _ _; simp
  | succ t ih =>
    intro am chosen cs
    rw [natIterVal_const_succ_fy, natIterVal_const_succ_fy]
    by_cases hm0 : am.2 = 0
    · rw [fisherYatesStep_zero k _ hm0, fisherYatesStep_zero k _ hm0]
      have h0 : ∀ n ch, (Computability.natIterVal n (am, (ch, cs))
          (fun _ st ↦ fisherYatesStep k st)).2.1 = ch := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro ch
          rw [natIterVal_const_succ_fy, fisherYatesStep_zero k _ hm0]
          exact ihn ch
      rw [h0 t chosen, h0 t []]; simp
    · rw [fisherYatesStep_ne_zero k _ hm0, fisherYatesStep_ne_zero k _ hm0]
      dsimp only
      rw [ih (am.1.set (bitsToNat (cs.take k) % am.2) (am.1.getD (am.2 - 1) 0), am.2 - 1)
            (am.1.getD (bitsToNat (cs.take k) % am.2) 0 :: chosen) (cs.drop k),
          ih (am.1.set (bitsToNat (cs.take k) % am.2) (am.1.getD (am.2 - 1) 0), am.2 - 1)
            [am.1.getD (bitsToNat (cs.take k) % am.2) 0] (cs.drop k)]
      simp [List.append_assoc]

private lemma fy_coinGoodCount_ge (c' k : ℕ) :
    ∀ (arr : List ℕ) (m : ℕ), m ≤ arr.length → c' ≤ m →
      ∀ (Q : ℕ → Prop) [DecidablePred Q],
      let L := arr.take m
      (∏ j ∈ Finset.range c', (2 ^ k / (m - j))) * Nat.factorial c' *
          (((Finset.univ : Finset (Fin L.length)).powersetCard c').filter
            fun S ↦ Q (subsetProd L S)).card ≤
        (Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
          Q (Computability.natIterVal c' ((arr, m), ([], List.ofFn coins))
            (fun _ st ↦ fisherYatesStep k st)).2.1.prod).card := by
  induction c' with
  | zero =>
    intro arr m _ _ Q _ L
    simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, mul_one, one_mul,
      Nat.zero_mul, Finset.powersetCard_zero]
    by_cases hQ : Q 1
    · refine Nat.le_trans (m := 1) ((Finset.card_filter_le _ _).trans (by simp)) ?_
      exact Finset.card_pos.mpr ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
    · convert Nat.zero_le _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS; rw [Finset.mem_singleton.mp hS, subsetProd_empty]; exact hQ
  | succ s ih =>
    intro arr m hm hc' Q _ L
    have hm_pos : 0 < m := by omega
    have hL_len : L.length = m := List.length_take_of_le hm
    have hmul_eq : (s + 1) * k = k + s * k := by ring
    have hcard_split :
        (Finset.univ.filter fun coins : Fin ((s + 1) * k) → Bool ↦
          Q (Computability.natIterVal (s + 1) ((arr, m), ([], List.ofFn coins))
            (fun _ st ↦ fisherYatesStep k st)).2.1.prod).card =
        (Finset.univ.filter fun ht : (Fin k → Bool) × (Fin (s * k) → Bool) ↦
          Q (Computability.natIterVal (s + 1)
            ((arr, m), ([], List.ofFn (splitBoolVecEquiv k (s * k) ht)))
            (fun _ st ↦ fisherYatesStep k st)).2.1.prod).card := by
      refine Finset.card_bij
        (fun coins _ ↦ (splitBoolVecEquiv k (s * k)).symm (coins ∘ (finCongr hmul_eq).symm))
        ?_ ?_ ?_
      · intro coins hc
        have hofFn : List.ofFn (splitBoolVecEquiv k (s * k)
            ((splitBoolVecEquiv k (s * k)).symm (coins ∘ (finCongr hmul_eq).symm))) =
            List.ofFn coins := by
          rw [(splitBoolVecEquiv k (s * k)).apply_symm_apply]
          exact List.ext_getElem (by simp [hmul_eq]) fun i _ _ ↦ by simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hofFn]
        exact (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ h
        have h1 := congrArg (splitBoolVecEquiv k (s * k)) h
        simp only [Equiv.apply_symm_apply] at h1
        ext i
        have hi := congrFun h1 (finCongr hmul_eq i)
        simpa using hi
      · intro ht hht
        let coins : Fin ((s + 1) * k) → Bool :=
          splitBoolVecEquiv k (s * k) ht ∘ finCongr hmul_eq
        have hofFn : List.ofFn coins = List.ofFn (splitBoolVecEquiv k (s * k) ht) :=
          List.ext_getElem (by simp [hmul_eq]) fun i _ _ ↦ by simp [coins]
        refine ⟨coins, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [hofFn] using (Finset.mem_filter.mp hht).2
        · have : coins ∘ (finCongr hmul_eq).symm = splitBoolVecEquiv k (s * k) ht := by
            ext i; simp [coins]
          rw [this, Equiv.symm_apply_apply]
    rw [hcard_split]
    let S_all := Finset.univ.filter fun ht : (Fin k → Bool) × (Fin (s * k) → Bool) ↦
      Q (Computability.natIterVal (s + 1)
        ((arr, m), ([], List.ofFn (splitBoolVecEquiv k (s * k) ht)))
        (fun _ st ↦ fisherYatesStep k st)).2.1.prod
    have hpart : S_all.card =
        ∑ idx : Fin m,
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % m = idx.val).card *
          (Finset.univ.filter fun t : Fin (s * k) → Bool ↦
            Q ((Computability.natIterVal s
              ((arr.set idx.val (arr.getD (m - 1) 0), m - 1), ([], List.ofFn t))
              (fun _ st ↦ fisherYatesStep k st)).2.1.prod *
              (L[idx.val]'(by omega)))).card := by
      have hfib : S_all.card = ∑ idx : Fin m,
          (S_all.filter fun ht ↦ bitsToNat (List.ofFn ht.1) % m = idx.val).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ht; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
            true_and]
          exact ⟨fun hmem ↦ ⟨⟨_, Nat.mod_lt _ hm_pos⟩, hmem, rfl⟩, fun ⟨_, hmem, _⟩ ↦ hmem⟩
        · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun ht h₁ h₂ ↦ hij ?_
          ext; exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
      rw [hfib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hget : arr.getD idx.val 0 = L[idx.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idx.isLt.trans_le hm)]
        simp [L, List.getElem_take]
      have heq_set : (S_all.filter fun ht ↦ bitsToNat (List.ofFn ht.1) % m = idx.val) =
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % m = idx.val) ×ˢ
          (Finset.univ.filter fun t : Fin (s * k) → Bool ↦
            Q ((Computability.natIterVal s
              ((arr.set idx.val (arr.getD (m - 1) 0), m - 1), ([], List.ofFn t))
              (fun _ st ↦ fisherYatesStep k st)).2.1.prod *
              (L[idx.val]'(by omega)))) := by
        ext ⟨h, t⟩
        simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        rw [natIterVal_const_succ_fy, fisherYatesStep_ne_zero k _ (show m ≠ 0 by omega)]
        dsimp only
        rw [take_ofFn_splitBoolVecEquiv, drop_ofFn_splitBoolVecEquiv,
          fy_iter_chosen_append, List.prod_append, List.prod_singleton]
        exact ⟨fun ⟨hQ, hmod⟩ ↦ ⟨hmod, by rwa [hmod, hget] at hQ⟩,
          fun ⟨hmod, hQ⟩ ↦ ⟨by rwa [hmod, hget], hmod⟩⟩
      rw [heq_set, Finset.card_product]
    change _ ≤ S_all.card
    rw [hpart]
    have hstep_sum :
        ∑ idx : Fin m,
          (2 ^ k / m) *
            ((∏ j ∈ Finset.range s, (2 ^ k / (m - 1 - j))) * Nat.factorial s *
              (((Finset.univ : Finset (Fin (L.eraseIdx idx.val).length)).powersetCard s).filter
                fun S' ↦ Q (subsetProd (L.eraseIdx idx.val) S' *
                  (L[idx.val]'(by omega)))).card) ≤
        ∑ idx : Fin m,
          (Finset.univ.filter fun h : Fin k → Bool ↦
            bitsToNat (List.ofFn h) % m = idx.val).card *
          (Finset.univ.filter fun t : Fin (s * k) → Bool ↦
            Q ((Computability.natIterVal s
              ((arr.set idx.val (arr.getD (m - 1) 0), m - 1), ([], List.ofFn t))
              (fun _ st ↦ fisherYatesStep k st)).2.1.prod *
              (L[idx.val]'(by omega)))).card := by
      refine Finset.sum_le_sum fun idx _ ↦ Nat.mul_le_mul (card_coins_mod_eq_ge_fy k hm_pos idx) ?_
      have hm'_le : m - 1 ≤ (arr.set idx.val (arr.getD (m - 1) 0)).length := by simp; omega
      have hih := ih (arr.set idx.val (arr.getD (m - 1) 0)) (m - 1) hm'_le (by omega)
        (fun P' ↦ Q (P' * (L[idx.val]'(by omega))))
      have hperm := take_set_last_perm_eraseIdx arr hm idx.isLt
      have hcard_perm := card_powersetCard_subsetProd_of_perm hperm s
        (fun P' ↦ Q (P' * (L[idx.val]'(by omega))))
      dsimp only at hcard_perm hih
      rwa [hcard_perm] at hih
    have hsum_idx :
        (∑ idx : Fin m,
          (((Finset.univ : Finset (Fin (L.eraseIdx idx.val).length)).powersetCard s).filter
            fun S' ↦ Q (subsetProd (L.eraseIdx idx.val) S' * (L[idx.val]'(by omega)))).card) =
        (s + 1) *
          (((Finset.univ : Finset (Fin L.length)).powersetCard (s + 1)).filter
            fun S ↦ Q (subsetProd L S)).card := by
      rw [← sum_subsetGoodCount_eraseIdx_fy L (by omega) Q]
      refine Finset.sum_bij (fun idx _ ↦ ⟨idx.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_idx] at hstep_sum
    have hprod_succ :
        (2 ^ k / m) * (∏ j ∈ Finset.range s, (2 ^ k / (m - 1 - j))) =
          ∏ j ∈ Finset.range (s + 1), (2 ^ k / (m - j)) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ by rw [Nat.sub_sub, add_comm]
    have hlhs :
        (∏ j ∈ Finset.range (s + 1), (2 ^ k / (m - j))) * Nat.factorial (s + 1) *
          (((Finset.univ : Finset (Fin L.length)).powersetCard (s + 1)).filter
            fun S ↦ Q (subsetProd L S)).card =
        (2 ^ k / m) *
          ((∏ j ∈ Finset.range s, (2 ^ k / (m - 1 - j))) * Nat.factorial s *
            ((s + 1) * (((Finset.univ : Finset (Fin L.length)).powersetCard (s + 1)).filter
              fun S ↦ Q (subsetProd L S)).card)) := by
      rw [← hprod_succ, Nat.factorial_succ]; ring
    exact hlhs ▸ hstep_sum

private lemma prod_range_sub_eq_choose_mul_fact_fy (c c' : ℕ) (hc' : c' ≤ c) :
    ∏ j ∈ Finset.range c', (c - j) = Nat.choose c c' * Nat.factorial c' := by
  induction c' generalizing c with
  | zero => simp
  | succ m ih =>
    rcases c with _ | c₀; · omega
    rw [Finset.prod_range_succ', Nat.sub_zero,
      show (∏ j ∈ Finset.range m, (c₀ + 1 - (j + 1))) = ∏ j ∈ Finset.range m, (c₀ - j) from
        Finset.prod_congr rfl fun j _ ↦ Nat.succ_sub_succ_eq_sub c₀ j,
      ih c₀ (by omega)]
    calc c₀.choose m * m.factorial * (c₀ + 1) = ((c₀ + 1) * c₀.choose m) * m.factorial := by ring
      _ = ((c₀ + 1).choose (m + 1) * (m + 1)) * m.factorial := by rw [Nat.add_one_mul_choose_eq]
      _ = (c₀ + 1).choose (m + 1) * (m + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- Fair-coin probability transfer lower bound for `fisherYatesSample`: for `c' ≤ R.length` and
`(R.length : ℝ) ≤ (2 : ℝ) ^ k`, the fair-coin success probability of `fisherYatesSample R c' k` is
at least `(1 - c' * |R| / 2 ^ k)` times the uniform `c'`-subset success probability. -/
theorem fisherYatesSample_prob_transfer (R : List ℕ) {c' k : ℕ} (hc' : c' ≤ R.length)
    (hk_ge : (R.length : ℝ) ≤ (2 : ℝ) ^ k) (Q : ℕ → Prop) [DecidablePred Q] :
    let Ω := Finset.powersetCard c' (Finset.univ : Finset (Fin R.length))
    (1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k) *
        (((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) / (Ω.card : ℝ)) ≤
      ((Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
        Q (fisherYatesSample R c' k (List.ofFn coins)).prod).card : ℝ) /
        (2 : ℝ) ^ (c' * k) := by
  intro Ω
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hcount_nat := fy_coinGoodCount_ge c' k R R.length le_rfl hc' Q
  rw [List.take_length] at hcount_nat
  have hcount : ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
      (Nat.factorial c' : ℝ) * ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) ≤
      ((Finset.univ.filter fun coins : Fin (c' * k) → Bool ↦
        Q (fisherYatesSample R c' k (List.ofFn coins)).prod).card : ℝ) := by
    exact_mod_cast hcount_nat
  have hprod_ge :
      (1 - (R.length : ℝ) / (2 : ℝ) ^ k) ^ c' * ((2 : ℝ) ^ k) ^ c' ≤
        ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
          (∏ j ∈ Finset.range c', ((R.length - j : ℕ) : ℝ)) := by
    have hbase_nn : 0 ≤ (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one h2k_pos).mpr hk_ge)) h2k_pos.le
    suffices hind : ∀ t ≤ R.length,
        ((1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k) ^ t ≤
          ∏ j ∈ Finset.range t,
            (((2 ^ k / (R.length - j) : ℕ) : ℝ) * ((R.length - j : ℕ) : ℝ)) by
      have ht := hind c' hc'
      rwa [mul_pow, Finset.prod_mul_distrib, ← Nat.cast_prod] at ht
    intro t; induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht_le
      rw [pow_succ, Finset.prod_range_succ]
      set m := R.length - t
      have hm_le : m ≤ R.length := Nat.sub_le R.length t
      have hdiv_mod : (2 ^ k / m) * m + 2 ^ k % m = 2 ^ k := by
        rw [mul_comm]; exact Nat.div_add_mod (2 ^ k) m
      have hmod_lt : 2 ^ k % m < R.length := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm_le
      have hreal : (2 : ℝ) ^ k ≤ ((2 ^ k / m : ℕ) : ℝ) * (m : ℝ) + (R.length : ℝ) := by
        exact_mod_cast (show 2 ^ k ≤ (2 ^ k / m) * m + R.length by omega)
      have hfac : (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k ≤
          ((2 ^ k / m : ℕ) : ℝ) * (m : ℝ) := by
        have heq : (1 - (R.length : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
            (2 : ℝ) ^ k - (R.length : ℝ) := by field_simp [h2k_pos.ne']
        linarith
      exact mul_le_mul (iht (by omega)) hfac hbase_nn
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hchoose_prod : (∏ j ∈ Finset.range c', ((R.length - j : ℕ) : ℝ)) =
      (Ω.card : ℝ) * (Nat.factorial c' : ℝ) := by
    have := prod_range_sub_eq_choose_mul_fact_fy R.length c' hc'
    have hΩ : Ω.card = Nat.choose R.length c' := by simp [Ω]
    rw [hΩ]; exact_mod_cast this
  have hbern : 1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k ≤
      (1 - (R.length : ℝ) / (2 : ℝ) ^ k) ^ c' := by
    have hb0 : 0 ≤ (R.length : ℝ) / (2 : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) h2k_pos.le
    have hb1 : (R.length : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one h2k_pos).mpr hk_ge
    have h := one_add_mul_le_pow (a := -((R.length : ℝ) / (2 : ℝ) ^ k)) (by linarith) c'
    rw [show 1 + (c' : ℝ) * -((R.length : ℝ) / (2 : ℝ) ^ k) =
      1 - (c' : ℝ) * (R.length : ℝ) / (2 : ℝ) ^ k by ring,
      show 1 + -((R.length : ℝ) / (2 : ℝ) ^ k) = 1 - (R.length : ℝ) / (2 : ℝ) ^ k by ring] at h
    exact h
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    have : 0 < Ω.card := by
      rw [Finset.card_powersetCard, Finset.card_fin]; exact Nat.choose_pos hc'
    exact_mod_cast this
  have h2ck_pos : (0 : ℝ) < (2 : ℝ) ^ (c' * k) := pow_pos (by norm_num) _
  rw [show ((2 : ℝ) ^ k) ^ c' = (2 : ℝ) ^ (c' * k) by rw [← pow_mul, mul_comm],
    hchoose_prod] at hprod_ge
  have h1 := le_trans (mul_le_mul_of_nonneg_right hbern h2ck_pos.le) hprod_ge
  have h2 := mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (α := ℝ) (Ω.filter fun S ↦ Q (subsetProd R S)).card)
  have h3 := mul_le_mul_of_nonneg_left hcount hΩ_pos.le
  rw [mul_div_assoc', div_le_div_iff₀ hΩ_pos h2ck_pos]
  linarith [show ((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
      ((Ω.card : ℝ) * (Nat.factorial c' : ℝ)) *
      ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ) =
      (Ω.card : ℝ) * (((∏ j ∈ Finset.range c', (2 ^ k / (R.length - j)) : ℕ) : ℝ) *
        (Nat.factorial c' : ℝ) * ((Ω.filter fun S ↦ Q (subsetProd R S)).card : ℝ)) by ring]

-- Integer subset-size bound `⌈shrinkProbParam n₀ * c⌉₊ ≤ c - c / (4 * bitLen n₀)`

private lemma shrinkProbParam_le_one_sub_inv_two_bitLen {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    let L₀ := Computability.bitLen n₀
    shrinkProbParam n₀ ≤ 1 - 1 / (2 * (L₀ : ℝ)) := by
  intro L₀
  have hL2 : 2 ≤ L₀ :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono hn₀
  have hL_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (by omega : 0 < L₀)
  have hlog_pos : 0 < Real.logb 2 (n₀ : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n₀ by omega))
  have hlog_le : Real.logb 2 (n₀ : ℝ) ≤ (L₀ : ℝ) := by
    have hlt : (n₀ : ℝ) < (2 : ℝ) ^ L₀ := by exact_mod_cast bitLen_lt_two_pow n₀
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt.le
    rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hle
  have hstep1 : shrinkProbParam n₀ ≤ ((1 : ℝ) / 2) ^ (1 / (L₀ : ℝ)) := by
    rw [shrinkProbParam_def]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_div_le_one_div_of_le hlog_pos hlog_le)
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (L₀ : ℝ))) ^ L₀ := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (L₀ : ℝ))))
      (by
        have : 1 / (2 * (L₀ : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ L₀ by exact_mod_cast hL2]
        linarith) L₀
    have hEq : 1 + (L₀ : ℝ) * -(1 / (2 * (L₀ : ℝ))) = 1 / 2 := by
      field_simp [hL_pos.ne']; ring
    rw [hEq, show 1 + -(1 / (2 * (L₀ : ℝ))) = 1 - 1 / (2 * (L₀ : ℝ)) by ring] at h
    exact h
  have hbase_nn : 0 ≤ 1 - 1 / (2 * (L₀ : ℝ)) := by
    have : 1 / (2 * (L₀ : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ L₀ by exact_mod_cast hL2]
    linarith
  have hstep2 : ((1 : ℝ) / 2) ^ (1 / (L₀ : ℝ)) ≤ 1 - 1 / (2 * (L₀ : ℝ)) := by
    calc ((1 : ℝ) / 2) ^ (1 / (L₀ : ℝ))
        ≤ ((1 - 1 / (2 * (L₀ : ℝ))) ^ L₀) ^ (1 / (L₀ : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hbern (by positivity)
      _ = (1 - 1 / (2 * (L₀ : ℝ))) ^ ((L₀ : ℝ) * (1 / (L₀ : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
      _ = 1 - 1 / (2 * (L₀ : ℝ)) := by
          rw [mul_one_div_cancel hL_pos.ne', Real.rpow_one]
  exact hstep1.trans hstep2

/-- Integer-parameter Fisher–Yates degree-extraction bound: for `2 ≤ n₀`,
`L₀ = bitLen n₀`, `16 * L₀ ^ 2 ≤ S.length`, `c'_alg = S.length - S.length / (4 * L₀)`, any
`k ≥ 2 * bitLen S.length + 4`, and any coin-block length `m_coins ≥ c'_alg * k`, at least a
`1 / 8` fraction of fair-coin vectors `coins : Fin m_coins → Bool` yield
`u.natDegree ≤ 8 * (monicGcd (X ^ (|F| ^ S'.prod) - X) u).natDegree`. -/
theorem fisherYatesSample_alg_prob_ge_one_eighth {F : Type*} [Field F] [Fintype F]
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {S : List ℕ} (hS_prime : ∀ r ∈ S, r.Prime)
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u) (hu_deg : u.natDegree ≤ n₀)
    (hu_dvd : ∀ p : F[X], Irreducible p → p ∣ u → p.natDegree ∣ S.prod)
    (hS_len : 16 * (Computability.bitLen n₀) ^ 2 ≤ S.length)
    {k m_coins : ℕ} (hk : 2 * Computability.bitLen S.length + 4 ≤ k)
    (hm_coins : (S.length - S.length / (4 * Computability.bitLen n₀)) * k ≤ m_coins) :
    let L₀ := Computability.bitLen n₀
    let c'_alg := S.length - S.length / (4 * L₀)
    1 / 8 ≤
      ((Finset.univ.filter fun coins : Fin m_coins → Bool ↦
        u.natDegree ≤
          8 * (Computability.monicGcd
            (X ^ (Fintype.card F ^ (fisherYatesSample S c'_alg k (List.ofFn coins)).prod) - X)
            u).natDegree).card : ℝ) /
        (2 : ℝ) ^ m_coins := by
  classical
  intro L₀ c'_alg
  have hL2 : 2 ≤ L₀ :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono hn₀
  have hL_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (by omega : 0 < L₀)
  set c'_ceil := ⌈shrinkProbParam n₀ * (S.length : ℝ)⌉₊
  have hc_ceil_le_alg : c'_ceil ≤ c'_alg := by
    have hp_ub := shrinkProbParam_le_one_sub_inv_two_bitLen hn₀
    have hdiv_le : ((S.length / (4 * L₀) : ℕ) : ℝ) ≤ (S.length : ℝ) / (4 * (L₀ : ℝ)) := by
      simpa [Nat.cast_mul] using Nat.cast_div_le (m := S.length) (n := 4 * L₀)
    have hS_ge : 8 * (L₀ : ℝ) ≤ (S.length : ℝ) := by
      have : 8 * L₀ ≤ 16 * L₀ ^ 2 := by nlinarith
      exact_mod_cast this.trans hS_len
    have hcalg_r : (c'_alg : ℝ) = (S.length : ℝ) - ((S.length / (4 * L₀) : ℕ) : ℝ) := by
      dsimp only [c'_alg]; rw [Nat.cast_sub (Nat.div_le_self _ _)]
    refine Nat.ceil_le.mpr ?_
    rw [hcalg_r]
    have h1 : shrinkProbParam n₀ * (S.length : ℝ) ≤
        (1 - 1 / (2 * (L₀ : ℝ))) * (S.length : ℝ) :=
      mul_le_mul_of_nonneg_right hp_ub (Nat.cast_nonneg _)
    have h2 : (1 - 1 / (2 * (L₀ : ℝ))) * (S.length : ℝ) =
        (S.length : ℝ) - (S.length : ℝ) / (2 * (L₀ : ℝ)) := by ring
    have h3 : (S.length : ℝ) / (4 * (L₀ : ℝ)) ≤ (S.length : ℝ) / (2 * (L₀ : ℝ)) := by
      have : (S.length : ℝ) / (2 * (L₀ : ℝ)) = 2 * ((S.length : ℝ) / (4 * (L₀ : ℝ))) := by
        field_simp [hL_pos.ne']; ring
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) S.length) (by positivity : (0 : ℝ) ≤ 4 * L₀)]
    linarith
  have hc_ceil_le_S : c'_ceil ≤ S.length := hc_ceil_le_alg.trans (Nat.sub_le _ _)
  have hlog_le : Real.logb 2 (n₀ : ℝ) ≤ (L₀ : ℝ) := by
    have hlt : (n₀ : ℝ) < (2 : ℝ) ^ L₀ := by exact_mod_cast bitLen_lt_two_pow n₀
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt.le
    rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hle
  have h4log_le : 4 * (Real.logb 2 (n₀ : ℝ)) ^ 2 ≤ (S.length : ℝ) := by
    have hlog0 : 0 ≤ Real.logb 2 (n₀ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n₀))
    have hsq : (Real.logb 2 (n₀ : ℝ)) ^ 2 ≤ (L₀ : ℝ) ^ 2 := sq_le_sq' (by linarith) hlog_le
    have hS_r : 16 * (L₀ : ℝ) ^ 2 ≤ (S.length : ℝ) := by exact_mod_cast hS_len
    linarith
  have h16S2 : 16 * S.length ^ 2 ≤ 2 ^ k := by
    have hlt : S.length < 2 ^ Computability.bitLen S.length := bitLen_lt_two_pow S.length
    calc 16 * S.length ^ 2 ≤ 16 * (2 ^ Computability.bitLen S.length) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hlt.le 2)
      _ = 2 ^ (2 * Computability.bitLen S.length + 4) := by
          rw [pow_add, mul_comm 2 _, pow_mul]; ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h16S2_r : 16 * (S.length : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast h16S2
  have hk_ge : (S.length : ℝ) ≤ (2 : ℝ) ^ k := by
    have : (1 : ℝ) ≤ S.length := by exact_mod_cast (by nlinarith : 1 ≤ S.length)
    nlinarith
  let Q : ℕ → Prop := fun P' ↦
    (u.natDegree : ℝ) / 8 ≤
      ((Computability.monicGcd (X ^ (Fintype.card F ^ P') - X) u).natDegree : ℝ)
  have htrans := fisherYatesSample_prob_transfer S hc_ceil_le_S hk_ge Q
  obtain ⟨_, h7⟩ := shrink_R_recursive_step_one_seventh hn₀ hS_prime rfl hu_mon hu_sq
    hu_deg hu_dvd h4log_le
  have hfactor : 15 / 16 ≤ 1 - (c'_ceil : ℝ) * (S.length : ℝ) / (2 : ℝ) ^ k := by
    have hc_r : (c'_ceil : ℝ) ≤ S.length := by exact_mod_cast hc_ceil_le_S
    have hmul : (c'_ceil : ℝ) * (S.length : ℝ) ≤ (S.length : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S.length]
    have hdiv : (c'_ceil : ℝ) * (S.length : ℝ) / (2 : ℝ) ^ k ≤ 1 / 16 := by
      rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)]; linarith
    linarith
  have hprob_ceil : (1 / 8 : ℝ) ≤
      ((Finset.univ.filter fun c1 : Fin (c'_ceil * k) → Bool ↦
        Q (fisherYatesSample S c'_ceil k (List.ofFn c1)).prod).card : ℝ) /
        (2 : ℝ) ^ (c'_ceil * k) :=
    (le_trans (by norm_num : (1 / 8 : ℝ) ≤ (15 / 16 : ℝ) * (1 / 7 : ℝ))
      (mul_le_mul hfactor h7 (by norm_num) (by linarith))).trans htrans
  -- Monotonicity of `Q` under divisibility `P₁ ∣ P₂`
  have hQ_mono : ∀ {P₁ P₂ : ℕ}, P₁ ∣ P₂ → Q P₁ →
      u.natDegree ≤ 8 * (Computability.monicGcd (X ^ (Fintype.card F ^ P₂) - X) u).natDegree := by
    intro P₁ P₂ hdvd hQ1
    have hdvd_gcd :
        Computability.monicGcd (X ^ (Fintype.card F ^ P₁) - X) u ∣
          Computability.monicGcd (X ^ (Fintype.card F ^ P₂) - X) u := by
      rw [monicGcd_X_pow_card_pow_sub_X hu_mon hu_sq P₁,
        monicGcd_X_pow_card_pow_sub_X hu_mon hu_sq P₂,
        ← prod_monicIrreducibleDivisors (monic_dvdDegFactor u P₁) (squarefree_dvdDegFactor u P₁)]
      refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
      · intro p hp q hq hpq
        have hpm := mem_monicIrreducibleDivisors_iff.mp hp
        have hqm := mem_monicIrreducibleDivisors_iff.mp hq
        exact hpm.2.1.coprime_iff_not_dvd.mpr fun hd ↦ hpq
          (Polynomial.eq_of_monic_of_associated hpm.2.2.1 hqm.2.2.1
            (hpm.2.1.associated_of_dvd hqm.2.1 hd))
      · obtain ⟨_, hp_irr, _, hp_d1⟩ := mem_monicIrreducibleDivisors_iff.mp hp
        rw [irreducible_dvd_dvdDegFactor_iff hu_mon.ne_zero hp_irr] at hp_d1 ⊢
        exact ⟨hp_d1.1, hp_d1.2.trans hdvd⟩
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_gcd
      (Computability.monic_monicGcd (Or.inr hu_mon.ne_zero)).ne_zero
    have hQ1' : (u.natDegree : ℝ) ≤
        8 * ((Computability.monicGcd (X ^ (Fintype.card F ^ P₁) - X) u).natDegree : ℝ) := by
      dsimp only [Q] at hQ1; linarith
    have hdeg_r : ((Computability.monicGcd (X ^ (Fintype.card F ^ P₁) - X) u).natDegree : ℝ) ≤
        ((Computability.monicGcd (X ^ (Fintype.card F ^ P₂) - X) u).natDegree : ℝ) := by
      exact_mod_cast hdeg_le
    have h8 : (u.natDegree : ℝ) ≤
        ((8 * (Computability.monicGcd (X ^ (Fintype.card F ^ P₂) - X) u).natDegree : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h8
  -- Lift from `Fin (c'_ceil * k) → Bool` to `Fin m_coins → Bool`
  have hm_ge : c'_ceil * k ≤ m_coins :=
    (Nat.mul_le_mul_right k hc_ceil_le_alg).trans hm_coins
  set rem := m_coins - c'_ceil * k
  have hadd_m : c'_ceil * k + rem = m_coins := by omega
  let eqvM : ((Fin (c'_ceil * k) → Bool) × (Fin rem → Bool)) ≃ (Fin m_coins → Bool) :=
    (splitBoolVecEquiv (c'_ceil * k) rem).trans
      (Equiv.arrowCongr (finCongr hadd_m) (Equiv.refl Bool))
  let G1 := Finset.univ.filter fun c1 : Fin (c'_ceil * k) → Bool ↦
    Q (fisherYatesSample S c'_ceil k (List.ofFn c1)).prod
  have hcard_prod : G1.card * 2 ^ rem ≤
      (Finset.univ.filter fun coins : Fin m_coins → Bool ↦
        u.natDegree ≤
          8 * (Computability.monicGcd
            (X ^ (Fintype.card F ^ (fisherYatesSample S c'_alg k (List.ofFn coins)).prod) - X)
            u).natDegree).card := by
    have hprod_eq : G1.card * 2 ^ rem = (G1 ×ˢ (Finset.univ : Finset (Fin rem → Bool))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    rw [hprod_eq]
    refine Finset.card_le_card_of_injOn (fun p ↦ eqvM p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ eqvM.injective h)
    obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
    have hQ1 : Q (fisherYatesSample S c'_ceil k (List.ofFn p.1)).prod :=
      (Finset.mem_filter.mp hp1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hofFn : List.ofFn (eqvM p) = List.ofFn (splitBoolVecEquiv (c'_ceil * k) rem p) :=
      List.ext_getElem (by simp [hadd_m]) fun i _ _ ↦ by simp [eqvM]
    have htake : (List.ofFn (eqvM p)).take (c'_ceil * k) = List.ofFn p.1 := by
      rw [hofFn, take_ofFn_splitBoolVecEquiv]
    have hdvd : (fisherYatesSample S c'_ceil k (List.ofFn p.1)).prod ∣
        (fisherYatesSample S c'_alg k (List.ofFn (eqvM p))).prod := by
      rw [← htake, ← fisherYatesSample_eq_take]
      exact prod_fisherYatesSample_dvd_of_le S hc_ceil_le_alg k _
    exact hQ_mono hdvd hQ1
  have hpow_split : (2 : ℝ) ^ m_coins = (2 : ℝ) ^ (c'_ceil * k) * (2 : ℝ) ^ rem := by
    rw [← pow_add, hadd_m]
  have h2rem_pos : (0 : ℝ) < (2 : ℝ) ^ rem := pow_pos (by norm_num) rem
  calc (1 / 8 : ℝ)
      ≤ (G1.card : ℝ) / (2 : ℝ) ^ (c'_ceil * k) := hprob_ceil
    _ = ((G1.card : ℝ) * (2 : ℝ) ^ rem) / ((2 : ℝ) ^ (c'_ceil * k) * (2 : ℝ) ^ rem) := by
        rw [mul_div_mul_right _ _ h2rem_pos.ne']
    _ ≤ _ := by
        rw [← hpow_split]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_prod

end FisherYatesSampler

end Papers.arxiv_2511_10851
