module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.KlivansServedioPTFBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klivans–Servedio Decision-Tree PTF Soundness

This module proves `cnf_ptf_tree_sound`: the greedy decision-tree construction of Klivans and
Servedio (2004) yields a degree-`≤ cnfPtfDegree n s = O(√(n log s))` integer multilinear
polynomial threshold function for any `s`-clause CNF on `n` Boolean variables, unconditionally
under standard Lean axioms.

## Main results

* `Papers.arxiv_2503_17114.cnf_ptf_tree_sound`: exact sign representation of any `s`-clause CNF
  on `n` variables by an integer polynomial of degree `≤ cnfPtfDegree n s`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib.Logic.PL Finset

private theorem bernoulli_rat {x : ℚ} (hx : 0 ≤ x) (q : ℕ) :
    1 + (q : ℚ) * x ≤ (1 + x) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (q : ℚ) * x) * (1 + x) ≤ (1 + x) ^ q * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    have hsq : 0 ≤ (q : ℚ) * x * x := by positivity
    linarith

private theorem ptf_left_vanish {n s : ℕ} (cur : CNF ℕ)
    (hc : ∀ c ∈ cur, c.Nodup ∧ (∀ l ∈ c, l.1 < n) ∧ (∀ l ∈ c, (l.1, !l.2) ∉ c))
    (hpow : (cur.filter (fun c => cnfPtfWidth n s < c.length)).length *
        (2 * n) ^ cnfPtfLeftDepth n s ≤
      s * (2 * n - cnfPtfWidth n s) ^ cnfPtfLeftDepth n s) :
    (cur.filter (fun c => cnfPtfWidth n s < c.length)).length = 0 := by
  set t := cnfPtfWidth n s
  set L := cnfPtfLeftDepth n s
  by_cases hnt : n ≤ t
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hcmem
    simp only [decide_eq_true_eq, not_lt]
    obtain ⟨hnodup, hltn, hno_comp⟩ := hc c hcmem
    have hinj : (c.map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on hnodup]
      intro a ha b hb hab
      cases ha2 : a.2 <;> cases hb2 : b.2
      · exact Prod.ext hab (ha2.trans hb2.symm)
      · exfalso
        exact hno_comp a ha
          (by convert hb using 1; exact Prod.ext hab (by simp [ha2, hb2]))
      · exfalso
        exact hno_comp a ha
          (by convert hb using 1; exact Prod.ext hab (by simp [ha2, hb2]))
      · exact Prod.ext hab (ha2.trans hb2.symm)
    have hsub : (c.map Prod.fst).toFinset ⊆ Finset.range n := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_range.mpr (hltn l hl)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hinj, List.length_map, Finset.card_range] at hcard
    exact hcard.trans hnt
  · have ht_pos : 1 ≤ t := by
      dsimp only [t]; rw [cnfPtfWidth_eq_ite]
      split_ifs <;> omega
    have hL_eq : L = ((2 * n + t - 1) / t) * (Nat.log 2 (max 1 s) + 1) := by
      dsimp only [L]; rw [cnfPtfLeftDepth_eq_ite]
      split_ifs with h
      · exact absurd h hnt
      · rfl
    set q := (2 * n + t - 1) / t
    set lg := Nat.log 2 (max 1 s) + 1
    have hqt : 2 * n ≤ q * t := by
      have hdiv : 2 * n + t - 1 < q * t + t :=
        Nat.lt_div_mul_add (a := 2 * n + t - 1) (b := t) (by omega)
      omega
    have hbern : 2 * (2 * n - t) ^ q ≤ (2 * n) ^ q := by
      have h2nt : 0 < 2 * n - t := by omega
      have hq_rat : (2 : ℚ) ≤ ((2 * n : ℚ) / (2 * n - t : ℚ)) ^ q := by
        have hpos : (0 : ℚ) < (2 * n : ℚ) - t := by
          have : (0 : ℚ) < (2 * n - t : ℕ) := by exact_mod_cast h2nt
          rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at this
        have hrew : (2 * n : ℚ) / (2 * n - t : ℚ) = 1 + (t : ℚ) / (2 * n - t : ℚ) := by
          have hne : (2 * n - t : ℚ) ≠ 0 := hpos.ne'
          field_simp [hne]; ring
        rw [hrew]
        have hnonneg : (0 : ℚ) ≤ (t : ℚ) / (2 * n - t : ℚ) := by positivity
        have h1 := bernoulli_rat hnonneg q
        have h2 : (1 : ℚ) ≤ q * ((t : ℚ) / (2 * n - t : ℚ)) := by
          rw [← mul_div_assoc, one_le_div hpos]
          have hqtQ : (2 * n : ℚ) ≤ (q : ℚ) * t := by exact_mod_cast hqt
          have htQ : (0 : ℚ) ≤ t := Nat.cast_nonneg _
          linarith
        linarith
      have hpos_pow : (0 : ℚ) < ((2 * n - t : ℕ) : ℚ) ^ q := by positivity
      have hcast : ((2 * n - t : ℕ) : ℚ) = (2 * n : ℚ) - t := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [div_pow, ← hcast, le_div_iff₀ hpos_pow] at hq_rat
      exact_mod_cast hq_rat
    have hpow2 : 2 ^ lg * (2 * n - t) ^ L ≤ (2 * n) ^ L := by
      rw [hL_eq, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hbern lg
    have hlt2 : s < 2 ^ lg := by
      have h1 : max 1 s < 2 ^ lg := Nat.lt_pow_succ_log_self (by omega) _
      exact lt_of_le_of_lt (le_max_right 1 s) h1
    by_contra hne0
    have hwpos : 1 ≤ (cur.filter (fun c => t < c.length)).length := Nat.pos_of_ne_zero hne0
    have h2nt_pos : 0 < (2 * n - t) ^ L := Nat.pow_pos (by omega)
    have h1 : 2 ^ lg * (2 * n - t) ^ L ≤
        (cur.filter (fun c => t < c.length)).length * (2 * n) ^ L :=
      hpow2.trans (Nat.le_mul_of_pos_left _ hwpos)
    have h2 : 2 ^ lg * (2 * n - t) ^ L ≤ s * (2 * n - t) ^ L := h1.trans hpow
    have h3 : 2 ^ lg ≤ s := Nat.le_of_mul_le_mul_right h2 h2nt_pos
    omega

private theorem ptf_restrict_clean {n : ℕ} (cur : CNF ℕ) (lit : Literal ℕ) (val : Bool)
    (hc : ∀ c ∈ cur, c.Nodup ∧ (∀ l ∈ c, l.1 < n) ∧ (∀ l ∈ c, (l.1, !l.2) ∉ c)) :
    ∀ c ∈ restrictCNF lit val cur, c.Nodup ∧ (∀ l ∈ c, l.1 < n) ∧
      (∀ l ∈ c, (l.1, !l.2) ∉ c) ∧ (∀ l ∈ c, l.1 ≠ lit.1) := by
  intro c hcmem
  obtain ⟨c₀, hc₀f, rfl⟩ := List.mem_map.mp hcmem
  rcases List.mem_filter.mp hc₀f with ⟨hc₀, hnsat⟩
  obtain ⟨hnodup, hltn, hcomp⟩ := hc c₀ hc₀
  refine ⟨hnodup.filter _, fun l hl => hltn l (List.mem_filter.mp hl).1,
    fun l hl h2 => hcomp l (List.mem_filter.mp hl).1 (List.mem_filter.mp h2).1,
    fun l hl heq => ?_⟩
  rcases List.mem_filter.mp hl with ⟨hlc₀, hlne⟩
  simp only [bne_iff_ne, ne_eq] at hlne
  have hnotmem : (if val = true then lit else (lit.1, !lit.2)) ∉ c₀ := by
    intro hm
    have := List.contains_iff_mem.mpr hm
    simp only [this, Bool.not_true, Bool.false_eq_true] at hnsat
  cases hval : val
  · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hlne hnotmem
    cases h1 : l.2 <;> cases h2 : lit.2
    · exact hlne (Prod.ext heq (h1.trans h2.symm))
    · exact hnotmem (by convert hlc₀ using 1; exact Prod.ext heq.symm (by simp [h1, h2]))
    · exact hnotmem (by convert hlc₀ using 1; exact Prod.ext heq.symm (by simp [h1, h2]))
    · exact hlne (Prod.ext heq (h1.trans h2.symm))
  · simp only [hval, ↓reduceIte] at hlne hnotmem
    cases h1 : l.2 <;> cases h2 : lit.2
    · exact hnotmem (by convert hlc₀ using 1; exact Prod.ext heq.symm (by simp [h1, h2]))
    · exact hlne (Prod.ext heq (by simp [h1, h2]))
    · exact hlne (Prod.ext heq (by simp [h1, h2]))
    · exact hnotmem (by convert hlc₀ using 1; exact Prod.ext heq.symm (by simp [h1, h2]))

private theorem ptf_wide_right_le (t : ℕ) (lit : Literal ℕ) (cur : CNF ℕ) :
    ((restrictCNF lit false cur).filter (fun c => t < c.length)).length ≤
      (cur.filter (fun c => t < c.length)).length := by
  rw [restrictCNF_eq_map_filter]; dsimp only
  have h1 : ∀ ls : List (Clause ℕ),
      ((ls.map fun c => c.filter (· != lit)).filter (fun c => t < c.length)).length ≤
        (ls.filter (fun c => t < c.length)).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.filter_cons]
      have hle : (c.filter (· != lit)).length ≤ c.length := List.length_filter_le ..
      by_cases h1 : t < (c.filter (· != lit)).length
      · have h2 : t < c.length := lt_of_lt_of_le h1 hle
        simp [h1, h2]; omega
      · by_cases h2 : t < c.length <;> simp [h1, h2] <;> omega
  have h2 : ∀ ls : List (Clause ℕ),
      ((ls.filter (fun c => !c.contains (lit.1, !lit.2))).filter
        (fun c => t < c.length)).length ≤ (ls.filter (fun c => t < c.length)).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons c cs ih =>
      simp only [List.filter_cons]
      split_ifs <;> simp_all
      omega
  exact (h1 _).trans (h2 cur)

private theorem ptf_wide_left_diff (t : ℕ) (lit : Literal ℕ) (cur : CNF ℕ) :
    ((restrictCNF lit true cur).filter (fun c => t < c.length)).length +
      ((cur.filter (fun c => t < c.length)).filter (fun c => c.contains lit)).length ≤
      (cur.filter (fun c => t < c.length)).length := by
  rw [restrictCNF_eq_map_filter]; dsimp only
  simp only [↓reduceIte]
  induction cur with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    by_cases hcont : c.contains lit = true
    · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : t < c.length
      · simp only [hlt, decide_true, ↓reduceIte, List.filter_cons, hcont, List.length_cons]
        omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hcontf : c.contains lit = false := Bool.eq_false_of_not_eq_true hcont
      simp only [hcontf, Bool.not_false, ↓reduceIte, List.map_cons, List.filter_cons]
      have hle : (c.filter (· != (lit.1, !lit.2))).length ≤ c.length := List.length_filter_le ..
      by_cases hlt1 : t < (c.filter (· != (lit.1, !lit.2))).length
      · have hlt2 : t < c.length := lt_of_lt_of_le hlt1 hle
        simp only [hlt1, hlt2, decide_true, ↓reduceIte, List.filter_cons, hcontf,
          Bool.false_eq_true, List.length_cons]
        omega
      · by_cases hlt2 : t < c.length
        · simp only [hlt1, hlt2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons, hcontf, List.length_cons]
          omega
        · simp only [hlt1, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega

private theorem ptf_width_le_n (n s : ℕ) : cnfPtfWidth n s ≤ n := by
  rw [cnfPtfWidth_eq_ite]
  split_ifs with hcond
  · exact le_rfl
  · have hlg_lt : 2 * (Nat.log 2 (max 1 s) + 1) < n := Nat.lt_of_not_ge hcond
    have hsq : Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1)) ≤ n := by
      have h1 : Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1)) *
          Nat.sqrt (2 * n * (Nat.log 2 (max 1 s) + 1)) ≤
          2 * n * (Nat.log 2 (max 1 s) + 1) := Nat.sqrt_le _
      nlinarith
    exact max_le (by omega) hsq

private theorem ptf_pascal (v r : ℕ) (hr : 1 ≤ r) :
    ptfMonomialCount v (r - 1) + ptfMonomialCount v r = ptfMonomialCount (v + 1) r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, ptfMonomialCount_eq_sum, ptfMonomialCount_eq_sum,
    ptfMonomialCount_eq_sum,
    Finset.sum_range_succ' (fun k => v.choose k) (r' + 1),
    Finset.sum_range_succ' (fun k => (v + 1).choose k) (r' + 1),
    Nat.choose_zero_right, Nat.choose_zero_right]
  have hsum : ∑ k ∈ Finset.range (r' + 1), (v + 1).choose (k + 1) =
      ∑ k ∈ Finset.range (r' + 1), (v.choose k + v.choose (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_comm]
  rw [hsum, Finset.sum_add_distrib]
  omega

private theorem one_le_ptfMonomialCount (v r : ℕ) : 1 ≤ ptfMonomialCount v r := by
  rw [ptfMonomialCount_eq_sum, Finset.sum_range_succ', Nat.choose_zero_right]
  omega

/-- Inductive DFS invariant for `ptfTreeStep`. -/
private theorem ptf_dfs_invariant (n s : ℕ) (hs1 : 1 ≤ s) :
    ∀ (v r : ℕ) (avail : Finset ℕ) (leftLits : List (Literal ℕ)) (cur : CNF ℕ),
      avail ⊆ Finset.range n →
      avail.card ≤ v →
      leftLits.length + r = cnfPtfLeftDepth n s →
      (∀ c ∈ cur, c.Nodup ∧ (∀ l ∈ c, l.1 ∈ avail) ∧ (∀ l ∈ c, (l.1, !l.2) ∉ c)) →
      cur.length ≤ s →
      (cur.filter (fun c => cnfPtfWidth n s < c.length)).length * (2 * n) ^ leftLits.length ≤
        s * (2 * n - cnfPtfWidth n s) ^ leftLits.length →
      (∀ l ∈ leftLits, l.1 < n ∧ l.1 ∉ avail) →
      (leftLits.map Prod.fst).Nodup →
      ∃ (steps : ℕ) (emitted : List (List (Literal ℕ) × CNF ℕ)),
        1 ≤ emitted.length ∧
        emitted.length ≤ ptfMonomialCount v r ∧
        steps ≤ 2 * emitted.length - 1 ∧
        (∀ rest acc, (ptfTreeStep n (cnfPtfWidth n s))^[steps] ((leftLits, cur) :: rest, acc) =
          (rest, acc ++ emitted)) ∧
        (∀ lf ∈ emitted,
          lf.1.length ≤ cnfPtfLeftDepth n s ∧
          lf.2.length ≤ s ∧
          (∀ l ∈ lf.1, l.1 < n) ∧
          (∀ c ∈ lf.2, c.length ≤ cnfPtfWidth n s ∧ ∀ l ∈ c, l.1 < n)) ∧
        (∀ x : Fin n → Bool,
          let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
          (leftLits.all (Literal.eval x') = false →
            ∀ lf ∈ emitted, evalProdLin x' lf.1 [] = 0) ∧
          (leftLits.all (Literal.eval x') = true →
            ∃ j < emitted.length,
              (∀ i < j, evalProdLin x' (emitted.getD i ([], [])).1 [] = 0) ∧
              evalProdLin x' (emitted.getD j ([], [])).1 [] = 1 ∧
              (cur.eval x' = true →
                ((emitted.getD j ([], [])).2.map fun c =>
                  evalProdLin x' (emitted.getD j ([], [])).1 c).sum = 0) ∧
              (cur.eval x' = false →
                1 ≤ ((emitted.getD j ([], [])).2.map fun c =>
                  evalProdLin x' (emitted.getD j ([], [])).1 c).sum))) := by
  set t := cnfPtfWidth n s
  set L := cnfPtfLeftDepth n s
  intro v
  induction v with
  | zero =>
    intro r avail leftLits cur hav_sub hav_card hLr hcur hcur_len _ hleft_disj _
    have hav_empty : avail = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hav_card)
    have hall_nil : ∀ c ∈ cur, c = [] := by
      intro c hc
      cases c with
      | nil => rfl
      | cons l ls =>
        have := (hcur _ hc).2.1 l (List.mem_cons_self ..)
        rw [hav_empty] at this
        cases this
    have hnowide : cur.any (fun c => t < c.length) = false := by
      rw [List.any_eq_false]
      intro c hc
      rw [hall_nil c hc]; simp
    refine ⟨1, [if cur.any List.isEmpty then (leftLits, [[]]) else (leftLits, cur)],
      by simp, one_le_ptfMonomialCount 0 r, by simp, fun rest acc => ?_, fun lf hlf => ?_,
      fun x => ?_⟩
    · simp only [Function.iterate_one, ptfTreeStep_cons]
      split_ifs with hemp hwd
      · rfl
      · simp [hnowide] at hwd
      · rfl
    · simp only [List.mem_singleton] at hlf
      subst hlf
      split_ifs with hemp
      · exact ⟨by dsimp only; omega, hs1, fun l hl => (hleft_disj l hl).1,
          fun c hc => by
            simp only [List.mem_singleton] at hc; subst hc
            exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩
      · exact ⟨by dsimp only; omega, hcur_len, fun l hl => (hleft_disj l hl).1,
          fun c hc => by
            rw [hall_nil c hc]; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩
    · intro x'
      refine ⟨fun hfalse lf hlf => ?_, fun htrue => ?_⟩
      · simp only [List.mem_singleton] at hlf; subst hlf
        have hlf1 : (if cur.any List.isEmpty then (leftLits, [[]]) else (leftLits, cur)).1 =
            leftLits := by split_ifs <;> rfl
        rw [hlf1]; simp [evalProdLin_eq_ite, hfalse]
      · refine ⟨0, by simp, fun _ hi => by omega, ?_, ?_, ?_⟩
        · have hlf1 : (if cur.any List.isEmpty then (leftLits, [[]]) else (leftLits, cur)).1 =
              leftLits := by split_ifs <;> rfl
          rw [List.getD_cons_zero, hlf1]
          simp [evalProdLin_eq_ite, htrue]
        · intro hcur_t
          have hne_emp : cur.any List.isEmpty = false := by
            rw [List.any_eq_false]
            intro c hc
            have := (CNF.eval_eq_true_iff x' cur).mp hcur_t c hc
            rw [hall_nil c hc] at this
            simp at this
          simp only [hne_emp, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero]
          have hcur_nil : cur = [] := by
            cases h : cur with
            | nil => rfl
            | cons c cs =>
              have hmem : c ∈ cur := by rw [h]; exact List.mem_cons_self ..
              have hc := hall_nil c hmem
              rw [h, hc] at hcur_t
              simp at hcur_t
          simp [hcur_nil]
        · intro hcur_f
          have hemp : cur.any List.isEmpty = true := by
            rw [List.any_eq_true]
            cases h : cur with
            | nil => simp [h] at hcur_f
            | cons c cs =>
              have hmem : c ∈ cur := by rw [h]; exact List.mem_cons_self ..
              exact ⟨c, List.mem_cons_self .., by rw [hall_nil c hmem]; rfl⟩
          simp [hemp, evalProdLin_eq_ite, htrue]
  | succ v ihv =>
    intro r avail leftLits cur hav_sub hav_card hLr hcur hcur_len hpow hleft_disj hleft_nodup
    by_cases hemp : cur.any List.isEmpty
    · refine ⟨1, [(leftLits, [[]])], by simp, one_le_ptfMonomialCount (v + 1) r,
        by simp, fun rest acc => by simp [ptfTreeStep_cons, hemp],
        fun lf hlf => by
          simp only [List.mem_singleton] at hlf; subst hlf
          exact ⟨by dsimp only; omega, hs1, fun l hl => (hleft_disj l hl).1,
            fun c hc => by
              simp only [List.mem_singleton] at hc; subst hc
              exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩,
        fun x => ?_⟩
      intro x'
      refine ⟨fun hfalse lf hlf => by
          simp only [List.mem_singleton] at hlf; subst hlf; simp [evalProdLin_eq_ite, hfalse],
        fun htrue => ⟨0, by simp, fun _ hi => by omega, by simp [evalProdLin_eq_ite, htrue],
          fun hcur_t => by
            rw [List.any_eq_true] at hemp
            obtain ⟨c, hc, hnil⟩ := hemp
            have hct := (CNF.eval_eq_true_iff x' cur).mp hcur_t c hc
            rw [List.isEmpty_iff.mp hnil] at hct
            simp at hct,
          fun _ => by simp [evalProdLin_eq_ite, htrue]⟩⟩
    · by_cases hwide : cur.any (fun c => t < c.length)
      · have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hLeq : leftLits.length = L := by omega
          rw [hLeq] at hpow
          have h0 := ptf_left_vanish cur
            (fun c hc => ⟨(hcur c hc).1,
              fun l hl => Finset.mem_range.mp (hav_sub ((hcur c hc).2.1 l hl)),
              (hcur c hc).2.2⟩) hpow
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
          rw [List.any_eq_true] at hwide
          obtain ⟨c, hc, hct⟩ := hwide
          exact h0 c hc hct
        let lit := bestWideLiteral n t cur
        have hwide_pos : 0 < (cur.filter (fun c => t < c.length)).length := by
          rw [List.any_eq_true] at hwide
          obtain ⟨c, hc, hct⟩ := hwide
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hc, hct⟩)
        have hpig := bestWideLiteral_pigeonhole (n := n) (t := t)
          (fun c hc => ⟨(hcur c hc).1,
            fun l hl => Finset.mem_range.mp (hav_sub ((hcur c hc).2.1 l hl))⟩)
        dsimp only at hpig
        have hlit_cnt : 0 < ((cur.filter (fun c => t < c.length)).filter
            (fun c => c.contains lit)).length := by
          by_contra h0
          have h0' : ((cur.filter (fun c => t < c.length)).filter
              (fun c => c.contains lit)).length = 0 := by omega
          rw [h0', Nat.mul_zero] at hpig
          have : 0 < (cur.filter (fun c => t < c.length)).length * (t + 1) :=
            Nat.mul_pos hwide_pos (Nat.succ_pos t)
          omega
        obtain ⟨cw, hcw⟩ := List.exists_mem_of_length_pos hlit_cnt
        rcases List.mem_filter.mp hcw with ⟨hcw1, hlit_in_cw⟩
        have hlit_av : lit.1 ∈ avail :=
          (hcur cw (List.mem_filter.mp hcw1).1).2.1 lit (List.contains_iff_mem.mp hlit_in_cw)
        let avail' := avail.erase lit.1
        have hav'_sub : avail' ⊆ Finset.range n := (Finset.erase_subset _ _).trans hav_sub
        have hav'_card : avail'.card ≤ v := by
          rw [Finset.card_erase_of_mem hlit_av]; omega
        have hchild_clean : ∀ val, ∀ c ∈ restrictCNF lit val cur,
            c.Nodup ∧ (∀ l ∈ c, l.1 ∈ avail') ∧ (∀ l ∈ c, (l.1, !l.2) ∉ c) := by
          intro val c hcmem
          have hrc := ptf_restrict_clean cur lit val
            (fun d hd => ⟨(hcur d hd).1,
              fun l hl => Finset.mem_range.mp (hav_sub ((hcur d hd).2.1 l hl)),
              (hcur d hd).2.2⟩) c hcmem
          obtain ⟨c₀, hc₀f, rfl⟩ := List.mem_map.mp hcmem
          have hc₀ := (List.mem_filter.mp hc₀f).1
          exact ⟨hrc.1, fun l hl => Finset.mem_erase.mpr
              ⟨hrc.2.2.2 l hl, (hcur c₀ hc₀).2.1 l (List.mem_filter.mp hl).1⟩,
            hrc.2.2.1⟩
        have hwide_right := ptf_wide_right_le t lit cur
        have hwide_left :
            ((restrictCNF lit true cur).filter (fun c => t < c.length)).length * (2 * n) ≤
            (cur.filter (fun c => t < c.length)).length * (2 * n - t) := by
          have hle_diff := ptf_wide_left_diff t lit cur
          have hnt : t ≤ 2 * n := (ptf_width_le_n n s).trans (by omega)
          set wL := ((restrictCNF lit true cur).filter (fun c => t < c.length)).length
          set wC := ((cur.filter (fun c => t < c.length)).filter (fun c => c.contains lit)).length
          set w := (cur.filter (fun c => t < c.length)).length
          have hmul : wL * (2 * n) + wC * (2 * n) ≤ w * (2 * n) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hle_diff
          have hsub : w * (2 * n) = w * (2 * n - t) + w * t := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hnt]
          have hpig' : w * (t + 1) ≤ wC * (2 * n) := by rw [Nat.mul_comm wC]; exact hpig
          have hwt : w * t ≤ w * (t + 1) := Nat.mul_le_mul_left w (Nat.le_succ t)
          omega
        have hpow_left : ((restrictCNF lit true cur).filter (fun c => t < c.length)).length *
            (2 * n) ^ (leftLits ++ [lit]).length ≤
            s * (2 * n - t) ^ (leftLits ++ [lit]).length := by
          simp only [List.length_append, List.length_singleton, pow_succ]
          calc ((restrictCNF lit true cur).filter (fun c => t < c.length)).length *
                ((2 * n) ^ leftLits.length * (2 * n))
              = (((restrictCNF lit true cur).filter (fun c => t < c.length)).length * (2 * n)) *
                  (2 * n) ^ leftLits.length := by ring
            _ ≤ ((cur.filter (fun c => t < c.length)).length * (2 * n - t)) *
                  (2 * n) ^ leftLits.length := Nat.mul_le_mul_right _ hwide_left
            _ = ((cur.filter (fun c => t < c.length)).length * (2 * n) ^ leftLits.length) *
                  (2 * n - t) := by ring
            _ ≤ (s * (2 * n - t) ^ leftLits.length) * (2 * n - t) :=
                  Nat.mul_le_mul_right _ hpow
            _ = s * ((2 * n - t) ^ leftLits.length * (2 * n - t)) := by ring
        have hpow_right : ((restrictCNF lit false cur).filter (fun c => t < c.length)).length *
            (2 * n) ^ leftLits.length ≤ s * (2 * n - t) ^ leftLits.length :=
          (Nat.mul_le_mul_right _ hwide_right).trans hpow
        obtain ⟨sL, emL, hemL_pos, hemL_le, hsL_le, hrunL, hmetaL, hevalL⟩ :=
          ihv (r - 1) avail' (leftLits ++ [lit]) (restrictCNF lit true cur)
            hav'_sub hav'_card (by simp; omega) (hchild_clean true)
            ((List.length_map ..).trans_le ((List.length_filter_le ..).trans hcur_len))
            hpow_left
            (fun l hl => by
              rcases List.mem_append.mp hl with hl1 | hl2
              · exact ⟨(hleft_disj l hl1).1,
                  fun h => (hleft_disj l hl1).2 (Finset.erase_subset _ _ h)⟩
              · simp only [List.mem_singleton] at hl2; subst hl2
                exact ⟨Finset.mem_range.mp (hav_sub hlit_av), Finset.notMem_erase _ _⟩)
            (by
              rw [List.map_append, List.map_singleton, List.nodup_append]
              refine ⟨hleft_nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
              simp only [List.mem_singleton] at hb; subst hb; subst heq
              obtain ⟨l, hl, hle⟩ := List.mem_map.mp ha
              exact (hleft_disj l hl).2 (hle ▸ hlit_av))
        obtain ⟨sR, emR, hemR_pos, hemR_le, hsR_le, hrunR, hmetaR, hevalR⟩ :=
          ihv r avail' leftLits (restrictCNF lit false cur)
            hav'_sub hav'_card hLr (hchild_clean false)
            ((List.length_map ..).trans_le ((List.length_filter_le ..).trans hcur_len))
            hpow_right
            (fun l hl => ⟨(hleft_disj l hl).1,
              fun h => (hleft_disj l hl).2 (Finset.erase_subset _ _ h)⟩)
            hleft_nodup
        have hpascal := ptf_pascal v r hr_pos
        refine ⟨1 + sL + sR, emL ++ emR, by simp; omega,
          by rw [List.length_append, ← hpascal]; omega,
          by rw [List.length_append]; omega,
          fun rest acc => ?_,
          fun lf hlf => by
            rcases List.mem_append.mp hlf with h | h
            · exact hmetaL lf h
            · exact hmetaR lf h,
          fun x => ?_⟩
        · rw [show 1 + sL + sR = sR + (sL + 1) by omega, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one]
          simp only [ptfTreeStep_cons, hemp, Bool.false_eq_true, ↓reduceIte, hwide]
          rw [hrunL, hrunR, List.append_assoc]
        · intro x'
          refine ⟨fun hfalse lf hlf => ?_, fun htrue => ?_⟩
          · rcases List.mem_append.mp hlf with h | h
            · exact (hevalL x).1 (by
                change (leftLits ++ [lit]).all (Literal.eval x') = false
                simp only [List.all_append, hfalse, Bool.false_and]) lf h
            · exact (hevalR x).1 hfalse lf h
          · cases hlitx : Literal.eval x' lit
            · have hallL_zero : ∀ lf ∈ emL, evalProdLin x' lf.1 [] = 0 :=
                (hevalL x).1 (by
                  change (leftLits ++ [lit]).all (Literal.eval x') = false
                  simp only [List.all_append, List.all_cons, List.all_nil, hlitx,
                    Bool.false_and, Bool.and_false])
              obtain ⟨jR, hjRlt, hjRprev, hjR1, hjRt, hjRf⟩ := (hevalR x).2 htrue
              have hcur_eq : (restrictCNF lit false cur).eval x' = cur.eval x' :=
                eval_restrictCNF x' lit false cur hlitx
              refine ⟨emL.length + jR, by rw [List.length_append]; omega,
                fun i hi => ?_, ?_, ?_, ?_⟩
              · by_cases hiL : i < emL.length
                · rw [List.getD_append _ _ _ _ hiL]
                  exact hallL_zero _ (List.getD_eq_getElem _ _ hiL ▸ List.getElem_mem hiL)
                · rw [List.getD_append_right _ _ _ _ (not_lt.mp hiL)]
                  exact hjRprev (i - emL.length) (by omega)
              · rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hjR1
              · intro hct
                rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hjRt (hcur_eq.trans hct)
              · intro hcf
                rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact hjRf (hcur_eq.trans hcf)
            · have hleft_true : (leftLits ++ [lit]).all (Literal.eval x') = true := by
                simp [List.all_append, htrue, hlitx]
              obtain ⟨jL, hjLlt, hjLprev, hjL1, hjLt, hjLf⟩ := (hevalL x).2 hleft_true
              have hcur_eq : (restrictCNF lit true cur).eval x' = cur.eval x' :=
                eval_restrictCNF x' lit true cur hlitx
              refine ⟨jL, by rw [List.length_append]; omega, fun i hi => ?_, ?_, ?_, ?_⟩
              · rw [List.getD_append _ _ _ _ (hi.trans hjLlt)]
                exact hjLprev i hi
              · rw [List.getD_append _ _ _ _ hjLlt]
                exact hjL1
              · intro hct
                rw [List.getD_append _ _ _ _ hjLlt]
                exact hjLt (hcur_eq.trans hct)
              · intro hcf
                rw [List.getD_append _ _ _ _ hjLlt]
                exact hjLf (hcur_eq.trans hcf)
      · refine ⟨1, [(leftLits, cur)], by simp, one_le_ptfMonomialCount (v + 1) r,
          by simp, fun rest acc => by simp [ptfTreeStep_cons, hemp, hwide],
          fun lf hlf => by
            simp only [List.mem_singleton] at hlf; subst hlf
            refine ⟨by dsimp only; omega, hcur_len, fun l hl => (hleft_disj l hl).1, fun c hc => ?_⟩
            have hle : c.length ≤ t := by
              by_contra hgt
              apply hwide
              rw [List.any_eq_true]
              exact ⟨c, hc, decide_eq_true (not_le.mp hgt)⟩
            exact ⟨hle, fun l hl => Finset.mem_range.mp (hav_sub ((hcur c hc).2.1 l hl))⟩,
          fun x => ?_⟩
        intro x'
        refine ⟨fun hfalse lf hlf => by
            simp only [List.mem_singleton] at hlf; subst hlf; simp [evalProdLin_eq_ite, hfalse],
          fun htrue => ⟨0, by simp, fun _ hi => by omega, by simp [evalProdLin_eq_ite, htrue],
            fun hcur_t => ?_, fun hcur_f => ?_⟩⟩
        · simp only [List.getD_cons_zero]
          have hall0 : ∀ c ∈ cur, evalProdLin x' leftLits c = 0 := by
            intro c hc
            have hct := (CNF.eval_eq_true_iff x' cur).mp hcur_t c hc
            obtain ⟨l, hl, hxl⟩ := (Clause.eval_eq_true_iff x' c).mp hct
            have hnot : ¬ c.all (fun l => !Literal.eval x' l) = true := by
              simp only [List.all_eq_true, Bool.not_eq_true', not_forall]
              exact ⟨l, hl, by simp [Literal.eval, hxl]⟩
            simp [evalProdLin_eq_ite, hnot]
          have : cur.map (fun c => evalProdLin x' leftLits c) = List.replicate cur.length 0 :=
            List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy; exact hall0 c hc⟩
          rw [this]; simp
        · simp only [List.getD_cons_zero]
          have hnotall : ¬ cur.eval x' = true := by simp [hcur_f]
          rw [CNF.eval_eq_true_iff] at hnotall
          push Not at hnotall
          obtain ⟨c, hc, hcf⟩ := hnotall
          have hcf' : c.all (fun l => !Literal.eval x' l) = true := by
            rw [List.all_eq_true]
            intro l hl
            by_contra hlt
            apply hcf
            rw [Clause.eval_eq_true_iff]
            exact ⟨l, hl, by
              have htrue' : Literal.eval x' l = true := by
                cases hv : Literal.eval x' l
                · exact absurd (by simp [hv]) hlt
                · rfl
              simpa [Literal.eval] using htrue'⟩
          have hev1 : evalProdLin x' leftLits c = 1 := by simp [evalProdLin_eq_ite, htrue, hcf']
          have hnonneg : ∀ y ∈ cur.map (fun d => evalProdLin x' leftLits d), (0 : ℤ) ≤ y := by
            intro y hy
            obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
            rw [evalProdLin_eq_ite]; split_ifs <;> omega
          have hmem1 : (1 : ℤ) ∈ cur.map (fun d => evalProdLin x' leftLits d) :=
            List.mem_map.mpr ⟨c, hc, hev1⟩
          exact List.single_le_sum hnonneg 1 hmem1

/-- **Klivans–Servedio PTF soundness**: For any CNF `φ` with at most `s` clauses (`1 ≤ s`) on `n`
variables, running `buildPtfLeaves` with `fuel ≥ 2 * ptfMonomialCount n (cnfPtfLeftDepth n s)`
emits at most `ptfMonomialCount n (cnfPtfLeftDepth n s)` leaves whose degree-`≤ cnfPtfDegree n s`
integer multilinear polynomial strictly sign-represents `φ`. -/
theorem cnf_ptf_tree_sound {n s fuel : ℕ} {φ : CNF ℕ}
    (hs : φ.length ≤ s) (hs1 : 1 ≤ s)
    (hfuel : 2 * ptfMonomialCount n (cnfPtfLeftDepth n s) ≤ fuel) :
    let t := cnfPtfWidth n s
    let d := cnfPtfDegree n s
    let leaves := buildPtfLeaves n t fuel φ
    leaves.length ≤ ptfMonomialCount n (cnfPtfLeftDepth n s) ∧
    (∀ x : Fin n → Bool,
      let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
      let val := ((allSubsetsUpTo n d).map fun S =>
        ptfMonomialCoeff s leaves S * evalMonomial x' S).sum
      (φ.eval x' = true → 0 < val) ∧ (φ.eval x' = false → val < 0)) := by
  set t := cnfPtfWidth n s
  set L := cnfPtfLeftDepth n s
  set d := cnfPtfDegree n s
  have hclean_nodup : ∀ c ∈ cleanCNF n φ, c.Nodup ∧ (∀ l ∈ c, l.1 < n) ∧
      (∀ l ∈ c, (l.1, !l.2) ∉ c) := by
    intro c hc
    obtain ⟨c₀, -, hc₀⟩ := List.mem_filterMap.mp hc
    have := cleanClause_eval n (fun _ => false) c₀
    dsimp only at this
    rw [hc₀] at this
    exact this.2
  have hclean_len : (cleanCNF n φ).length ≤ s := (List.length_filterMap_le ..).trans hs
  obtain ⟨steps, emitted, hem_pos, hem_le, hsteps_le, hrun, hmeta, heval⟩ :=
    ptf_dfs_invariant n s hs1 n L (Finset.range n) [] (cleanCNF n φ) Finset.Subset.rfl
      (by simp) (by simp [L])
      (fun c hc => ⟨(hclean_nodup c hc).1,
        fun l hl => Finset.mem_range.mpr ((hclean_nodup c hc).2.1 l hl),
        (hclean_nodup c hc).2.2⟩)
      hclean_len (by simp [hclean_len.trans' (List.length_filter_le ..)])
      (fun _ h => by cases h) List.nodup_nil
  have hfixed : ∀ k acc, (ptfTreeStep n t)^[k] ([], acc) = ([], acc) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro acc; rw [Function.iterate_succ_apply, ptfTreeStep_nil]; exact ih acc
  have hleaves_eq : buildPtfLeaves n t fuel φ = emitted := by
    have hle : steps ≤ fuel := hsteps_le.trans (by omega)
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hle
    rw [buildPtfLeaves_eq_iterate]
    rw [hrem, Nat.add_comm, Function.iterate_add_apply, hrun [] [], List.nil_append, hfixed]
  dsimp only
  rw [hleaves_eq]
  refine ⟨hem_le, fun x => ?_⟩
  let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
  set val : ℤ := ((allSubsetsUpTo n d).map fun S =>
    ptfMonomialCoeff s emitted S * evalMonomial x' S).sum
  set base : ℤ := ((2 * s + 2 : ℕ) : ℤ)
  set K := emitted.length
  have hval_eq : val =
      ((List.range K).map fun j =>
        let lf := emitted.getD j ([], [])
        (base ^ (K - 1 - j)) *
          (evalProdLin x' lf.1 [] -
            2 * (lf.2.map fun c => evalProdLin x' lf.1 c).sum)).sum := by
    have hdeg_le : ∀ (pos neg : List (Literal ℕ)),
        pos.length ≤ L → neg.length ≤ t →
        (∀ l ∈ pos ++ neg, l.1 < n) →
        ((pos ++ neg).map Prod.fst).toFinset.card ≤ d := by
      intro pos neg hp hn hlt
      have h1 : ((pos ++ neg).map Prod.fst).toFinset.card ≤ n := by
        have hsub : ((pos ++ neg).map Prod.fst).toFinset ⊆ Finset.range n := by
          intro v hv
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          exact Finset.mem_range.mpr (hlt l hl)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
      have h2 : ((pos ++ neg).map Prod.fst).toFinset.card ≤ L + t := by
        calc ((pos ++ neg).map Prod.fst).toFinset.card
            ≤ ((pos ++ neg).map Prod.fst).length := List.toFinset_card_le _
          _ = pos.length + neg.length := by simp
          _ ≤ L + t := by omega
      exact le_min h1 h2
    have hswap_sum : ∀ {α β : Type} (la : List α) (lb : List β) (f : α → β → ℤ),
        (la.map fun a => (lb.map fun b => f a b).sum).sum =
        (lb.map fun b => (la.map fun a => f a b).sum).sum := by
      intro α β la
      induction la with
      | nil => intro lb f; simp
      | cons a as iha =>
        intro lb f
        simp only [List.map_cons, List.sum_cons, iha lb f]
        clear iha
        induction lb with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, ← ihb]
          ring
    have hmul_sum : ∀ {α : Type} (l : List α) (f : α → ℤ) (c : ℤ),
        (l.map fun a => f a * c).sum = (l.map f).sum * c := by
      intro α l f c
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_mul : ∀ {α : Type} (l : List α) (c : ℤ) (f : α → ℤ),
        (l.map fun a => c * f a).sum = c * (l.map f).sum := by
      intro α l c f
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_sub : ∀ {α : Type} (l : List α) (f g : α → ℤ),
        (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
      intro α l f g
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    dsimp only [val]; simp_rw [ptfMonomialCoeff_eq_sum]
    have h1 : ((allSubsetsUpTo n d).map fun S =>
          ((List.range K).map fun j =>
            let lf := emitted.getD j ([], [])
            (base ^ (K - 1 - j)) *
              (prodLinCoeff S lf.1 [] -
                2 * (lf.2.map fun c => prodLinCoeff S lf.1 c).sum)).sum *
          evalMonomial x' S).sum =
        ((allSubsetsUpTo n d).map fun S =>
          ((List.range K).map fun j =>
            let lf := emitted.getD j ([], [])
            (base ^ (K - 1 - j)) *
              (prodLinCoeff S lf.1 [] * evalMonomial x' S -
                2 * (lf.2.map fun c => prodLinCoeff S lf.1 c *
                  evalMonomial x' S).sum)).sum).sum := by
      congr 1; apply List.map_congr_left; intro S _
      rw [← hmul_sum]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only; rw [hmul_sum]; ring
    rw [h1, hswap_sum]
    congr 1; apply List.map_congr_left; intro j hj
    have hjlt : j < K := List.mem_range.mp hj
    have hlf_mem : emitted.getD j ([], []) ∈ emitted :=
      List.getD_eq_getElem _ _ hjlt ▸ List.getElem_mem hjlt
    obtain ⟨hL1, -, hlt1, hcl2⟩ := hmeta _ hlf_mem
    rw [hsum_mul, hsum_sub, hsum_mul, hswap_sum]
    rw [sum_prodLinCoeff_mul_evalMonomial x' _ [] (by simpa using hlt1)
      (hdeg_le _ [] hL1 (Nat.zero_le _) (by simpa using hlt1))]
    congr 2
    congr 1
    congr 1
    apply List.map_congr_left; intro c hc
    obtain ⟨hct, hclt⟩ := hcl2 c hc
    exact sum_prodLinCoeff_mul_evalMonomial x' _ c
      (fun l hl => (List.mem_append.mp hl).elim (hlt1 l) (hclt l))
      (hdeg_le _ c hL1 hct fun l hl => (List.mem_append.mp hl).elim (hlt1 l) (hclt l))
  obtain ⟨j₀, hj₀lt, hj₀prev, hj₀1, hj₀t, hj₀f⟩ := (heval x).2 rfl
  have hterm_bound : ∀ j < K,
      let lf := emitted.getD j ([], [])
      |evalProdLin x' lf.1 [] - 2 * (lf.2.map fun c => evalProdLin x' lf.1 c).sum| ≤
        (2 * s + 1 : ℤ) := by
    intro j hj
    have hlf_mem : emitted.getD j ([], []) ∈ emitted :=
      List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj
    obtain ⟨-, hlen2, -, -⟩ := hmeta _ hlf_mem
    have hq : 0 ≤ evalProdLin x' (emitted.getD j ([], [])).1 [] ∧
        evalProdLin x' (emitted.getD j ([], [])).1 [] ≤ 1 := by
      rw [evalProdLin_eq_ite]; split_ifs <;> omega
    have hcsum_nonneg : 0 ≤ ((emitted.getD j ([], [])).2.map fun c =>
        evalProdLin x' (emitted.getD j ([], [])).1 c).sum := by
      have : ∀ l : List (Clause ℕ), 0 ≤ (l.map fun c =>
          evalProdLin x' (emitted.getD j ([], [])).1 c).sum := by
        intro l; induction l with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          have : 0 ≤ evalProdLin x' (emitted.getD j ([], [])).1 c := by
            rw [evalProdLin_eq_ite]; split_ifs <;> omega
          omega
      exact this _
    have hcsum_le : ((emitted.getD j ([], [])).2.map fun c =>
        evalProdLin x' (emitted.getD j ([], [])).1 c).sum ≤ s := by
      have : ∀ l : List (Clause ℕ), (l.map fun c =>
          evalProdLin x' (emitted.getD j ([], [])).1 c).sum ≤ l.length := by
        intro l; induction l with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have : evalProdLin x' (emitted.getD j ([], [])).1 c ≤ 1 := by
            rw [evalProdLin_eq_ite]; split_ifs <;> omega
          omega
      exact (this _).trans (by exact_mod_cast hlen2)
    rw [abs_le]; omega
  let f (j : ℕ) : ℤ :=
    let lf := emitted.getD j ([], [])
    (base ^ (K - 1 - j)) *
      (evalProdLin x' lf.1 [] - 2 * (lf.2.map fun c => evalProdLin x' lf.1 c).sum)
  have hprev0 : ∀ j < j₀, f j = 0 := by
    intro j hj
    have h0 : evalProdLin x' (emitted.getD j ([], [])).1 [] = 0 := hj₀prev j hj
    have hlf0 : ∀ c, evalProdLin x' (emitted.getD j ([], [])).1 c = 0 := by
      intro c
      have hnot : ¬ (emitted.getD j ([], [])).1.all (Literal.eval x') = true := by
        intro ht
        simp only [evalProdLin_eq_ite, ht, List.all_nil, Bool.and_self, ↓reduceIte] at h0
        omega
      have hnotf : (emitted.getD j ([], [])).1.all (Literal.eval x') = false :=
        Bool.eq_false_of_not_eq_true hnot
      simp only [evalProdLin_eq_ite, hnotf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hsum0 : ((emitted.getD j ([], [])).2.map fun c =>
        evalProdLin x' (emitted.getD j ([], [])).1 c).sum = 0 := by
      have : ∀ l : List (Clause ℕ), (l.map fun c =>
          evalProdLin x' (emitted.getD j ([], [])).1 c).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons c cs ih => simp only [List.map_cons, List.sum_cons, hlf0 c, ih, add_zero]
      exact this _
    dsimp only [f]
    rw [h0, hsum0]
    ring
  have hsplit_range : ((List.range K).map f).sum =
      f j₀ + ((List.range (K - 1 - j₀)).map fun r => f (j₀ + 1 + r)).sum := by
    have hrange_eq : List.range K =
        List.range j₀ ++ [j₀] ++ (List.range (K - 1 - j₀)).map (fun r => j₀ + 1 + r) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      rw [List.getElem_range]
      by_cases h1 : i < j₀
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : i = j₀
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
          simp; omega
    have hpref0 : ((List.range j₀).map f).sum = 0 := by
      have : (List.range j₀).map f = List.replicate j₀ 0 :=
        List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact hprev0 j (List.mem_range.mp hj)⟩
      rw [this]; simp
    rw [hrange_eq, List.map_append, List.map_append, List.sum_append, List.sum_append,
      hpref0, zero_add, List.map_singleton, List.sum_singleton, List.map_map]
    rfl
  have htail_bound : |((List.range (K - 1 - j₀)).map fun r => f (j₀ + 1 + r)).sum| ≤
      base ^ (K - 1 - j₀) - 1 := by
    have hgeom : ∀ m : ℕ, ((List.range m).map fun r => (2 * s + 1 : ℤ) * base ^ r).sum =
        base ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih]
        have hbase : base = (2 * s + 1 : ℤ) + 1 := by dsimp only [base]; push_cast; ring
        rw [pow_succ, hbase]; ring
    have hle_abs : |((List.range (K - 1 - j₀)).map fun r => f (j₀ + 1 + r)).sum| ≤
        ((List.range (K - 1 - j₀)).map fun r =>
          (2 * s + 1 : ℤ) * base ^ (K - 1 - (j₀ + 1 + r))).sum := by
      have hgen : ∀ (l : List ℕ) (g h : ℕ → ℤ), (∀ a ∈ l, |g a| ≤ h a) →
          |(l.map g).sum| ≤ (l.map h).sum := by
        intro l g h hgh
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (abs_add_le _ _).trans (add_le_add (hgh a (List.mem_cons_self ..))
            (ih fun b hb => hgh b (List.mem_cons_of_mem _ hb)))
      refine hgen _ _ _ fun r hr => ?_
      have hrlt : r < K - 1 - j₀ := List.mem_range.mp hr
      have hbp : (0 : ℤ) ≤ base ^ (K - 1 - (j₀ + 1 + r)) := by positivity
      dsimp only [f]
      rw [abs_mul, abs_of_nonneg hbp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm_bound (j₀ + 1 + r) (by omega)) hbp
    have hrev : ((List.range (K - 1 - j₀)).map fun r =>
          (2 * s + 1 : ℤ) * base ^ (K - 1 - (j₀ + 1 + r))).sum =
        ((List.range (K - 1 - j₀)).map fun r => (2 * s + 1 : ℤ) * base ^ r).sum := by
      let m := K - 1 - j₀
      have h1 : (List.range m).map (fun r => (2 * s + 1 : ℤ) * base ^ (K - 1 - (j₀ + 1 + r))) =
          ((List.range m).map (fun r => (2 * s + 1 : ℤ) * base ^ r)).reverse := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
          List.length_range]
        congr 2
        omega
      rw [h1, List.sum_reverse]
    rw [hrev, hgeom] at hle_abs
    exact hle_abs
  rw [hval_eq, hsplit_range]
  have hclean_eval : (cleanCNF n φ).eval x' = φ.eval x' := eval_cleanCNF n x φ
  rw [abs_le] at htail_bound
  have hbp : (1 : ℤ) ≤ base ^ (K - 1 - j₀) := one_le_pow₀ (by dsimp only [base]; omega)
  constructor
  · intro hφt
    have h0 : ((emitted.getD j₀ ([], [])).2.map fun c =>
        evalProdLin x' (emitted.getD j₀ ([], [])).1 c).sum = 0 :=
      hj₀t (hclean_eval.trans hφt)
    have hf0 : f j₀ = base ^ (K - 1 - j₀) := by
      dsimp only [f]; rw [hj₀1, h0]; ring
    linarith
  · intro hφf
    have h1 : 1 ≤ ((emitted.getD j₀ ([], [])).2.map fun c =>
        evalProdLin x' (emitted.getD j₀ ([], [])).1 c).sum :=
      hj₀f (hclean_eval.trans hφf)
    have hf0 : f j₀ ≤ -(base ^ (K - 1 - j₀)) := by
      dsimp only [f]; rw [hj₀1]
      nlinarith
    linarith

end Papers.arxiv_2503_17114
