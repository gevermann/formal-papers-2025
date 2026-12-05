module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.LogBFS
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buhrman–Hitchcock OR-Disjunction & Greedy Halving Combinatorics

This module provides the SAT OR-disjunction reduction, injectivity, polynomial padding, and greedy
halving / instance-compression combinatorics used in **Theorem 5**:
1. `orCNF` and `orCNF_padded`: embeds a list of CNF formulas into a single padded CNF formula of
   fixed polynomial length `bh08PadLen m` satisfying `orCNF m xs ∈ SAT ↔ ∃ i < m, xs[i] ∈ SAT`,
   injectively when `1 ≤ m` and each input has encoding length `≤ m`.
2. `computableInPolyTime_orCNF_padded`: polynomial-time computation of `orCNF_padded`.
3. `bh08_halving_step` and `bh08_greedy_cover`: if fewer than `2^B` tuples fall in the hard set at
   length `bh08PadLen m`, greedy halving produces `≤ m + 1` short `SAT`-consistent programs covering
   all but `≤ 1` element of `UNSAT_m`.
4. Fixed-width `QCMA/poly` advice and witness encoding/decoding helpers.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Turing.MultiTapeTM Finset

/-! ### Section 1: Disjoint Variable Relocation & `orCNF` -/

/-- Selector variable `selVar i ≥ 1` (shifted away from `0` reserved for `padCNFTo`). -/
@[expose] def selVar (i : ℕ) : ℕ := Nat.pair 0 (i + 1) + 1

/-- Branch-relocated variable `shiftVar i u ≥ 1` (disjoint from `0` and all `selVar j`). -/
@[expose] def shiftVar (i u : ℕ) : ℕ := Nat.pair (i + 1) u + 1

private lemma selVar_ne_zero (i : ℕ) : selVar i ≠ 0 := by simp [selVar]
private lemma shiftVar_ne_zero (i u : ℕ) : shiftVar i u ≠ 0 := by simp [shiftVar]

private lemma selVar_inj {i j : ℕ} (h : selVar i = selVar j) : i = j := by
  unfold selVar at h
  have hp : Nat.pair 0 (i + 1) = Nat.pair 0 (j + 1) := by omega
  have hu := congrArg Nat.unpair hp
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
  omega

private lemma shiftVar_inj {i j u v : ℕ} (h : shiftVar i u = shiftVar j v) : i = j ∧ u = v := by
  unfold shiftVar at h
  have hp : Nat.pair (i + 1) u = Nat.pair (j + 1) v := by omega
  have hu := congrArg Nat.unpair hp
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
  exact ⟨by omega, hu.2⟩

private lemma selVar_ne_shiftVar (i j u : ℕ) : selVar i ≠ shiftVar j u := by
  intro h
  unfold selVar shiftVar at h
  have hp : Nat.pair 0 (i + 1) = Nat.pair (j + 1) u := by omega
  have hu := congrArg (fun z => (Nat.unpair z).1) hp
  simp only [Nat.unpair_pair] at hu
  omega

/-- Selector clause requiring at least one `selVar i` (`i < m`) to be `true`. -/
@[expose] def selClause (m : ℕ) : Clause ℕ :=
  (List.range m).map fun i => (selVar i, true)

/-- Branch clauses guarding every clause of `φ` with negated selector literal `(selVar i, false)`
and relocating `φ`'s variables via `shiftVar i`. -/
@[expose] def branchClauses (i : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.map fun c => (selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2)

/-- Disjunction of the first `m` CNF formulas of `xs`. -/
@[expose] def orCNF (m : ℕ) (xs : List (CNF ℕ)) : CNF ℕ :=
  selClause m :: (List.range m).flatMap fun i => branchClauses i (xs.getD i [])

theorem mem_SAT_orCNF_iff {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m) :
    orCNF m xs ∈ SAT ↔ ∃ i : Fin m, xs[i.1] ∈ SAT := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [orCNF, CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff,
      selClause, List.mem_map, List.mem_range] at hσ
    obtain ⟨⟨l, ⟨i, hi, rfl⟩, hl_t⟩, hbr⟩ := hσ
    have hl_true : σ (selVar i) = true := by simpa [Literal.eval] using hl_t
    refine ⟨⟨i, hi⟩, ⟨fun u => σ (shiftVar i u), ?_⟩⟩
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    have hcm : ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2)) ∈
        (List.range m).flatMap fun j => branchClauses j (xs.getD j []) := by
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨c, ?_, rfl⟩⟩
      rwa [List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]
    have hev := (List.all_eq_true.mp hbr) _ hcm
    simp only [Clause.eval_cons, Literal.eval, hl_true] at hev
    have hev' : Clause.eval σ (c.map fun l => (shiftVar i l.1, l.2)) = true := by
      simpa using hev
    rw [Clause.eval_eq_true_iff] at hev' ⊢
    obtain ⟨l', hl'm, hl'v⟩ := hev'
    obtain ⟨l₀, hl₀m, rfl⟩ := List.mem_map.mp hl'm
    exact ⟨l₀, hl₀m, by simpa [Literal.eval] using hl'v⟩
  · rintro ⟨⟨i, hi⟩, ⟨τ, hτ⟩⟩
    let σ : ℕ → Bool := fun v =>
      if v = selVar i then true
      else if (Nat.unpair (v - 1)).1 = i + 1 then τ (Nat.unpair (v - 1)).2
      else false
    have hσ_sel : ∀ j, σ (selVar j) = decide (j = i) := fun j => by
      by_cases hji : j = i
      · subst hji; simp [σ]
      · have hne : selVar j ≠ selVar i := fun h => hji (selVar_inj h)
        have hup : (Nat.unpair (selVar j - 1)).1 = 0 := by simp [selVar]
        simp [σ, hne, hup, hji]
    have hσ_shift : ∀ u, σ (shiftVar i u) = τ u := fun u => by
      have hne : shiftVar i u ≠ selVar i := (selVar_ne_shiftVar i i u).symm
      dsimp only [σ]
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      simp [shiftVar]
    refine ⟨σ, ?_⟩
    simp only [orCNF, CNF.eval_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Clause.eval_eq_true_iff]
      refine ⟨(selVar i, true), List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
      simp [hσ_sel i]
    · rw [CNF.eval, List.all_eq_true]
      intro c hc
      obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcj
      by_cases hji : j = i
      · subst hji
        have hc₀' : c₀ ∈ xs[j] := by rwa [List.getD_eq_getElem _ _ (hlen.symm ▸ hi)] at hc₀
        have hev := List.all_eq_true.mp hτ c₀ hc₀'
        rw [Clause.eval_eq_true_iff] at hev ⊢
        obtain ⟨l, hlm, hlv⟩ := hev
        refine ⟨(shiftVar j l.1, l.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hlm, rfl⟩),
          ?_⟩
        simpa [Literal.eval, hσ_shift l.1] using hlv
      · rw [Clause.eval_cons]
        simp [Literal.eval, hσ_sel j, hji]

theorem mem_UNSAT_orCNF_iff {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m) :
    orCNF m xs ∈ UNSAT ↔ ∀ i : Fin m, xs[i.1] ∈ UNSAT := by
  simp only [mem_UNSAT, ← mem_SAT, mem_SAT_orCNF_iff hlen, not_exists]

/-! ### Section 2: Polynomial Size Bound, Padding, and Injectivity of `orCNF` -/

/-- Canonical polynomial padding length for `m`-ary OR-disjunction of `m`-bit CNF formulas. -/
@[expose] def bh08PadLen (m : ℕ) : ℕ := 128 * (m + 1) ^ 4 + 512

/-- Padded OR-disjunction CNF of length `bh08PadLen m`. -/
@[expose] def orCNF_padded (m : ℕ) (xs : List (CNF ℕ)) : CNF ℕ :=
  padCNFTo (orCNF m xs) (bh08PadLen m)

private lemma nat_size_le_of_lt_two_pow {a b : ℕ} (h : a < 2 ^ b) : a.size ≤ b :=
  Nat.size_le.mpr h

private lemma lt_two_pow_size (a : ℕ) : a < 2 ^ a.size := Nat.lt_size_self a

private lemma nat_pair_le_max_add_sq (a b : ℕ) : Nat.pair a b ≤ (max a b + 1) ^ 2 := by
  rw [Nat.pair]
  split_ifs with h
  · have h1 : b ≤ max a b := le_max_right _ _
    have h2 : a ≤ max a b := le_max_left _ _
    nlinarith
  · have h1 : a ≤ max a b := le_max_left _ _
    have h2 : b ≤ max a b := le_max_right _ _
    nlinarith

private lemma mem_vars_length_encNat_le {φ : CNF ℕ} {c : Clause ℕ} {l : Literal ℕ}
    (hc : c ∈ φ) (hl : l ∈ c) : (encNat l.1).length ≤ (encCNF φ).length := by
  have h1 : (encNat l.1).length ≤ (encPair encNat encBool l).length := by
    rw [length_encPair]
    omega
  have h2 : (encPair encNat encBool l).length ≤ (encList (encPair encNat encBool) c).length := by
    have hs := sum_length_le_length_encList (encPair encNat encBool) c
    have hm : (encPair encNat encBool l).length ≤
        (c.map fun a => (encPair encNat encBool a).length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨l, hl, rfl⟩)
    exact hm.trans hs
  have h3 : (encList (encPair encNat encBool) c).length ≤ (encCNF φ).length := by
    have hs := sum_length_le_length_encList (encList (encPair encNat encBool)) φ
    have hm : (encList (encPair encNat encBool) c).length ≤
        (φ.map fun a => (encList (encPair encNat encBool) a).length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact hm.trans hs
  exact h1.trans (h2.trans h3)

private lemma encClause_sum_le_of_bound (c : Clause ℕ) (B : ℕ)
    (hB : ∀ l ∈ c, (encNat l.1).length ≤ B) :
    (encList (encPair encNat encBool) c).length ≤ c.length * (4 * B + 7) := by
  rw [length_encList]
  calc (c.map fun a => 2 * (encPair encNat encBool a).length + 1).sum
      ≤ (c.map fun _ => 4 * B + 7).sum := by
        refine List.sum_le_sum fun l hl => ?_
        have hlen := hB l hl
        rw [length_encPair]
        have hbool : (encBool l.2).length = 1 := by simp [encBool_apply]
        omega
    _ = c.length * (4 * B + 7) := by simp

private lemma length_encCNF_orCNF_le {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m)
    (hxs : ∀ x ∈ xs, (encCNF x).length ≤ m) :
    (encCNF (orCNF m xs)).length + 231 ≤ bh08PadLen m := by
  have hvar_bound : ∀ i < m, ∀ c ∈ xs.getD i [], ∀ l ∈ c,
      (encNat (shiftVar i l.1)).length ≤ 2 * m + 3 := by
    intro i hi c hc l hl
    have hxi : xs.getD i [] = xs[i]'(hlen.symm ▸ hi) := List.getD_eq_getElem _ _ (hlen.symm ▸ hi)
    rw [hxi] at hc
    have hxm : (encCNF (xs[i]'(hlen.symm ▸ hi))).length ≤ m := hxs _ (List.getElem_mem _)
    have hl_le : (encNat l.1).length ≤ m := (mem_vars_length_encNat_le hc hl).trans hxm
    have hl_lt : l.1 < 2 ^ m := by
      have hsz : l.1.size ≤ m := by simpa [encNat_apply, Nat.size_eq_bits_len] using hl_le
      exact (lt_two_pow_size l.1).trans_le (Nat.pow_le_pow_right two_pos hsz)
    have hi_lt : i + 1 < 2 ^ m := by
      have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
      omega
    have hmax : max (i + 1) l.1 + 1 ≤ 2 ^ m := by omega
    have hp : Nat.pair (i + 1) l.1 + 1 < 2 ^ (2 * m + 3) := by
      have h1 := nat_pair_le_max_add_sq (i + 1) l.1
      have h2 : (max (i + 1) l.1 + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hmax 2
      have h3 : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h4 : 2 ^ (2 * m + 3) = 8 * 2 ^ (2 * m) := by rw [Nat.pow_add]; ring
      have h5 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ two_pos
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact nat_size_le_of_lt_two_pow hp
  have hsel_bound : ∀ i < m, (encNat (selVar i)).length ≤ 2 * m + 3 := by
    intro i hi
    have hi_lt : i + 1 < 2 ^ m := by have := Nat.lt_two_pow_self (n := m); omega
    have hmax : max 0 (i + 1) + 1 ≤ 2 ^ m := by omega
    have hp : Nat.pair 0 (i + 1) + 1 < 2 ^ (2 * m + 3) := by
      have h1 := nat_pair_le_max_add_sq 0 (i + 1)
      have h2 : (max 0 (i + 1) + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hmax 2
      have h3 : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h4 : 2 ^ (2 * m + 3) = 8 * 2 ^ (2 * m) := by rw [Nat.pow_add]; ring
      have h5 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ two_pos
      omega
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact nat_size_le_of_lt_two_pow hp
  let B := 2 * m + 3
  have hselC_len : (encList (encPair encNat encBool) (selClause m)).length ≤
      m * (4 * B + 7) := by
    have hlen_sc : (selClause m).length = m := by simp [selClause]
    calc (encList (encPair encNat encBool) (selClause m)).length
        ≤ (selClause m).length * (4 * B + 7) := by
          refine encClause_sum_le_of_bound _ B fun l hl => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
          exact hsel_bound i (List.mem_range.mp hi)
      _ = m * (4 * B + 7) := by rw [hlen_sc]
  have hbr_len : ∀ i < m, (encCNF (branchClauses i (xs.getD i []))).length ≤
      (2 * m + 1) * (8 * B + 15) := by
    intro i hi
    have hxi : xs.getD i [] = xs[i]'(hlen.symm ▸ hi) := List.getD_eq_getElem _ _ (hlen.symm ▸ hi)
    have hxm : (encCNF (xs.getD i [])).length ≤ m := by rw [hxi]; exact hxs _ (List.getElem_mem _)
    have hc_cnt : (xs.getD i []).length ≤ m :=
      (length_le_length_encList _ _).trans hxm
    have hvars_cnt : (xs.getD i []).vars.length ≤ m :=
      (SAT.length_vars_le _).trans hxm
    have hmap_sum : (encCNF (branchClauses i (xs.getD i []))).length =
        ((xs.getD i []).map fun c =>
          2 * (encList (encPair encNat encBool)
            ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2))).length + 1).sum := by
      dsimp only [encCNF, branchClauses]
      rw [length_encList, List.map_map]
      rfl
    rw [hmap_sum]
    have hterm : ∀ c ∈ xs.getD i [],
        2 * (encList (encPair encNat encBool)
          ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2))).length + 1 ≤
          2 * ((c.length + 1) * (4 * B + 7)) + 1 := fun c hc => by
      have hcb : (encList (encPair encNat encBool)
          ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2))).length ≤
          (c.length + 1) * (4 * B + 7) := by
        have hlen_m : ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2)).length =
            c.length + 1 := by simp
        rw [← hlen_m]
        refine encClause_sum_le_of_bound _ B fun l' hl' => ?_
        rcases List.mem_cons.mp hl' with rfl | hl'm
        · exact hsel_bound i hi
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'm
          exact hvar_bound i hi c hc l hl
      omega
    have hsum1 : ((xs.getD i []).map fun c =>
        2 * (encList (encPair encNat encBool)
          ((selVar i, false) :: c.map fun l => (shiftVar i l.1, l.2))).length + 1).sum ≤
        ((xs.getD i []).map fun c => (c.length + 1) * (8 * B + 15)).sum := by
      refine List.sum_le_sum fun c hc => ?_
      have ht := hterm c hc
      nlinarith
    have hsum2 : ((xs.getD i []).map fun c => (c.length + 1) * (8 * B + 15)).sum =
        (((xs.getD i []).map List.length).sum + (xs.getD i []).length) * (8 * B + 15) := by
      have hadd : ∀ l : CNF ℕ,
          (l.map fun c => (c.length + 1) * (8 * B + 15)).sum =
            ((l.map List.length).sum + l.length) * (8 * B + 15) := fun l => by
        induction l with
        | nil => simp
        | cons c l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      exact hadd (xs.getD i [])
    have hvars_eq : ((xs.getD i []).map List.length).sum = (xs.getD i []).vars.length :=
      (CNF.length_vars (xs.getD i [])).symm
    calc ((xs.getD i []).map fun c => _).sum
        ≤ ((xs.getD i []).map fun c => (c.length + 1) * (8 * B + 15)).sum := hsum1
      _ = ((xs.getD i []).vars.length + (xs.getD i []).length) * (8 * B + 15) := by
          rw [hsum2, hvars_eq]
      _ ≤ (m + m) * (8 * B + 15) := by gcongr
      _ ≤ (2 * m + 1) * (8 * B + 15) := by nlinarith
  have hflat : (encCNF ((List.range m).flatMap fun i =>
      branchClauses i (xs.getD i []))).length ≤ m * ((2 * m + 1) * (8 * B + 15)) := by
    have hcat : ∀ l : List ℕ, (∀ i ∈ l, i < m) →
        (encCNF (l.flatMap fun i => branchClauses i (xs.getD i []))).length ≤
          l.length * ((2 * m + 1) * (8 * B + 15)) := fun l hl => by
      induction l with
      | nil => simp [encCNF]
      | cons a l ih =>
        have ha := hbr_len a (hl a List.mem_cons_self)
        have hl' := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
        have hlen_app : (encCNF ((a :: l).flatMap fun i => branchClauses i (xs.getD i []))).length =
            (encCNF (branchClauses a (xs.getD a []))).length +
              (encCNF (l.flatMap fun i => branchClauses i (xs.getD i []))).length := by
          dsimp only [encCNF]
          conv_lhs => rw [List.flatMap_cons, length_encList, List.map_append, List.sum_append]
          conv_rhs => rw [length_encList, length_encList]
        rw [hlen_app, List.length_cons, Nat.succ_mul]
        omega
    have hr := hcat (List.range m) fun i hi => List.mem_range.mp hi
    simpa [List.length_range] using hr
  have hor_eq : (encCNF (orCNF m xs)).length =
      2 * (encList (encPair encNat encBool) (selClause m)).length + 1 +
        (encCNF ((List.range m).flatMap fun i => branchClauses i (xs.getD i []))).length := by
    dsimp only [orCNF, encCNF]
    rw [length_encList, List.map_cons, List.sum_cons]
    change 2 * (encList (encPair encNat encBool) (selClause m)).length + 1 +
      ((List.flatMap (fun i => branchClauses i (xs.getD i [])) (List.range m)).map fun a =>
        2 * (encList (encPair encNat encBool) a).length + 1).sum = _
    rw [← length_encList]
  rw [hor_eq]
  have hm_lt : m ≤ m + 1 := Nat.le_succ m
  have h4B : 4 * B + 7 ≤ 19 * (m + 1) := by dsimp [B]; omega
  have h8B : 8 * B + 15 ≤ 39 * (m + 1) := by dsimp [B]; omega
  have h1 : 2 * (encList (encPair encNat encBool) (selClause m)).length + 1 ≤
      38 * (m + 1) ^ 2 + 1 := by
    calc 2 * (encList (encPair encNat encBool) (selClause m)).length + 1
        ≤ 2 * (m * (4 * B + 7)) + 1 := by gcongr
      _ ≤ 2 * ((m + 1) * (19 * (m + 1))) + 1 := by gcongr
      _ = 38 * (m + 1) ^ 2 + 1 := by ring
  have h2 : m * ((2 * m + 1) * (8 * B + 15)) ≤ 78 * (m + 1) ^ 3 := by
    have h2m : 2 * m + 1 ≤ 2 * (m + 1) := by omega
    calc m * ((2 * m + 1) * (8 * B + 15))
        ≤ (m + 1) * (2 * (m + 1) * (39 * (m + 1))) := by gcongr
      _ = 78 * (m + 1) ^ 3 := by ring
  have h3 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
  have h4 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
  dsimp only [bh08PadLen]
  nlinarith

theorem length_encCNF_orCNF_padded {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m)
    (hxs : ∀ x ∈ xs, (encCNF x).length ≤ m) :
    (encCNF (orCNF_padded m xs)).length = bh08PadLen m :=
  length_encCNF_padCNFTo (length_encCNF_orCNF_le hlen hxs)

theorem mem_SAT_orCNF_padded_iff {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m) :
    orCNF_padded m xs ∈ SAT ↔ ∃ i : Fin m, xs[i.1] ∈ SAT :=
  (mem_SAT_padCNFTo_iff ..).trans (mem_SAT_orCNF_iff hlen)

theorem mem_UNSAT_orCNF_padded_iff {m : ℕ} {xs : List (CNF ℕ)} (hlen : xs.length = m) :
    orCNF_padded m xs ∈ UNSAT ↔ ∀ i : Fin m, xs[i.1] ∈ UNSAT := by
  simp only [mem_UNSAT, ← mem_SAT, mem_SAT_orCNF_padded_iff hlen, not_exists]

private def stripZeroClauses (ψ : CNF ℕ) : CNF ℕ :=
  ψ.filter fun c => c.all fun l => decide (l.1 ≠ 0)

private lemma stripZeroClauses_tautClause_append (k : ℕ) (m : ℕ) (ψ : CNF ℕ) :
    stripZeroClauses (List.replicate k tautClause ++ tautClauseExt m :: ψ) =
      stripZeroClauses ψ := by
  have h0_taut : (tautClause.all fun l => decide (l.1 ≠ 0)) = false := by decide
  have h0_ext : ((tautClauseExt m).all fun l => decide (l.1 ≠ 0)) = false := by
    refine List.all_eq_false.mpr ⟨(0, true), ?_, by decide⟩
    simp [tautClauseExt_eq, tautClause_eq]
  induction k with
  | zero =>
    dsimp only [stripZeroClauses]
    rw [List.replicate_zero, List.nil_append, List.filter_cons, h0_ext]
    rfl
  | succ k ih =>
    dsimp only [stripZeroClauses] at ih ⊢
    rw [List.replicate_succ, List.cons_append, List.filter_cons, h0_taut]
    exact ih

private lemma stripZeroClauses_orCNF (m : ℕ) (xs : List (CNF ℕ)) :
    stripZeroClauses (orCNF m xs) = orCNF m xs := by
  refine List.filter_eq_self.mpr fun c hc => ?_
  rw [List.all_eq_true]
  intro l hl
  rw [decide_eq_true_eq]
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact selVar_ne_zero i
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hci
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact selVar_ne_zero i
    · obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl'
      exact shiftVar_ne_zero i l₀.1

private def extractBranch (i : ℕ) (ψ : CNF ℕ) : CNF ℕ :=
  ψ.tail.filterMap fun c =>
    match c with
    | (v, false) :: rest =>
      if v = selVar i then some (rest.map fun l => ((Nat.unpair (l.1 - 1)).2, l.2)) else none
    | _ => none

private lemma extractBranch_orCNF {m : ℕ} {xs : List (CNF ℕ)} {i : ℕ} (hi : i < m)
    (hlen : xs.length = m) :
    extractBranch i (orCNF m xs) = xs[i]'(hlen.symm ▸ hi) := by
  have hfilt : ((List.range m).flatMap fun j => branchClauses j (xs.getD j [])).filterMap (fun c =>
      match c with
      | (v, false) :: rest =>
        if v = selVar i then some (rest.map fun l => ((Nat.unpair (l.1 - 1)).2, l.2)) else none
      | _ => none) = xs.getD i [] := by
    have hgen : ∀ l : List ℕ, l.Nodup →
        (l.flatMap fun j => branchClauses j (xs.getD j [])).filterMap (fun c =>
          match c with
          | (v, false) :: rest =>
            if v = selVar i then some (rest.map fun l => ((Nat.unpair (l.1 - 1)).2, l.2)) else none
          | _ => none) = if i ∈ l then xs.getD i [] else [] := fun l hl => by
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨ha_nmem, hl_nd⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons, List.filterMap_append, ih hl_nd]
        have hbr : (branchClauses a (xs.getD a [])).filterMap (fun c =>
            match c with
            | (v, false) :: rest =>
              if v = selVar i then some (rest.map fun l => ((Nat.unpair (l.1 - 1)).2, l.2))
              else none
            | _ => none) = if a = i then xs.getD a [] else [] := by
          by_cases hai : a = i
          · subst hai
            simp only [↓reduceIte, branchClauses]
            induction (xs.getD a []) with
            | nil => simp
            | cons c cs ihc =>
              simp only [List.map_cons, List.filterMap_cons, ↓reduceIte, ihc, List.cons.injEq,
                and_true]
              ext ⟨u, b⟩ <;> simp [shiftVar]
          · have hne : selVar a ≠ selVar i := fun h => hai (selVar_inj h)
            simp only [hai, ↓reduceIte, branchClauses]
            induction (xs.getD a []) with
            | nil => simp
            | cons c cs ihc =>
              simp only [List.map_cons, List.filterMap_cons, hne, ↓reduceIte, ihc]
        rw [hbr]
        by_cases hai : a = i
        · subst hai; simp [ha_nmem]
        · have : (i ∈ a :: l) ↔ i ∈ l := by simp [List.mem_cons, Ne.symm hai]
          simp [hai, this]
    have hm := hgen (List.range m) List.nodup_range
    simpa [List.mem_range, hi] using hm
  dsimp only [extractBranch, orCNF, List.tail_cons]
  rw [hfilt, List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]

theorem orCNF_padded_inj {m : ℕ} {xs₁ xs₂ : List (CNF ℕ)}
    (hlen₁ : xs₁.length = m) (hlen₂ : xs₂.length = m)
    (hb₁ : ∀ x ∈ xs₁, (encCNF x).length ≤ m)
    (hb₂ : ∀ x ∈ xs₂, (encCNF x).length ≤ m)
    (heq : orCNF_padded m xs₁ = orCNF_padded m xs₂) : xs₁ = xs₂ := by
  have hs₁ : stripZeroClauses (orCNF_padded m xs₁) = orCNF m xs₁ := by
    unfold orCNF_padded; rw [padCNFTo_eq]
    simp only [length_encCNF_orCNF_le hlen₁ hb₁, ↓reduceIte, stripZeroClauses_tautClause_append,
      stripZeroClauses_orCNF]
  have hs₂ : stripZeroClauses (orCNF_padded m xs₂) = orCNF m xs₂ := by
    unfold orCNF_padded; rw [padCNFTo_eq]
    simp only [length_encCNF_orCNF_le hlen₂ hb₂, ↓reduceIte, stripZeroClauses_tautClause_append,
      stripZeroClauses_orCNF]
  have hor_eq : orCNF m xs₁ = orCNF m xs₂ :=
    hs₁.symm.trans ((congrArg stripZeroClauses heq).trans hs₂)
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ => ?_
  have him : i < m := hlen₁ ▸ hi₁
  have h1 := extractBranch_orCNF him hlen₁
  have h2 := extractBranch_orCNF him hlen₂
  rw [hor_eq] at h1
  exact h1.symm.trans h2

/-! ### Section 3: Polynomial-Time Computability of `orCNF_padded` -/

private theorem computableInPolyTime_selVar :
    ComputableInPolyTime selVar encUnary encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_pair' (.const 0)
      (ComputableInPolyTime.unary_to_binary.comp (.unary_add' .id' (.const 1)))) (.const 1)

private theorem computableInPolyTime_shiftVar :
    ComputableInPolyTime (fun q : ℕ × ℕ => shiftVar q.1 q.2)
      (encPair encUnary encNat) encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_pair'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.fst encUnary encNat).unary_add' (.const 1)))
      (.snd encUnary encNat)) (.const 1)

private theorem computableInPolyTime_branchClause :
    ComputableInPolyTime
      (fun r : (ℕ × CNF ℕ) × Clause ℕ =>
        (selVar r.1.1, false) :: r.2.map fun l => (shiftVar r.1.1 l.1, l.2))
      (encPair (encPair encUnary encCNF) (encList (encPair encNat encBool)))
      (encList (encPair encNat encBool)) := by
  let encQC := encPair (encPair encUnary encCNF) (encList (encPair encNat encBool))
  have hi : ComputableInPolyTime (fun r : (ℕ × CNF ℕ) × Clause ℕ => r.1.1) encQC encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hc : ComputableInPolyTime (fun r : (ℕ × CNF ℕ) × Clause ℕ => r.2)
      encQC (encList (encPair encNat encBool)) := .snd _ _
  have hhd : ComputableInPolyTime (fun r : (ℕ × CNF ℕ) × Clause ℕ => (selVar r.1.1, false))
      encQC (encPair encNat encBool) :=
    (computableInPolyTime_selVar.comp hi).prod (.const false)
  have htl : ComputableInPolyTime
      (fun r : (ℕ × CNF ℕ) × Clause ℕ => r.2.map fun l => (shiftVar r.1.1 l.1, l.2))
      encQC (encList (encPair encNat encBool)) := by
    have hr : ComputableInPolyTime (fun s : ((ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => s.1.1.1)
        (encPair encQC (encPair encNat encBool)) encUnary :=
      hi.comp (.fst _ _)
    have hl1 : ComputableInPolyTime (fun s : ((ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => s.2.1)
        (encPair encQC (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hl2 : ComputableInPolyTime (fun s : ((ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => s.2.2)
        (encPair encQC (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    exact ComputableInPolyTime.mapWithInput
      (f := fun (r : (ℕ × CNF ℕ) × Clause ℕ) (l : Literal ℕ) => (shiftVar r.1.1 l.1, l.2))
      hc ((computableInPolyTime_shiftVar.comp (hr.prod hl1)).prod hl2)
  exact hhd.cons' htl

private theorem computableInPolyTime_branchClauses :
    ComputableInPolyTime (fun q : ℕ × CNF ℕ => branchClauses q.1 q.2)
      (encPair encUnary encCNF) encCNF :=
  (ComputableInPolyTime.mapWithInput (.snd _ _) computableInPolyTime_branchClause).of_enc_eq
    fun _ => rfl

theorem computableInPolyTime_orCNF_padded :
    ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => orCNF_padded p.1 p.2)
      (encPair encUnary (encList encCNF)) encCNF := by
  let encP := encPair encUnary (encList encCNF)
  have hm : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => p.1) encP encUnary := .fst _ _
  have hxs : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => p.2) encP (encList encCNF) :=
    .snd _ _
  have hselClause : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => selClause p.1) encP
      (encList (encPair encNat encBool)) := by
    refine (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_).of_enc_eq
      fun _ => rfl
    have hi : ComputableInPolyTime (fun q : (ℕ × List (CNF ℕ)) × ℕ => q.2)
        (encPair encP encUnary) encUnary := .snd _ _
    exact (computableInPolyTime_selVar.comp hi).prod (.const true)
  have hflat : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) =>
        (List.range p.1).flatMap fun i => branchClauses i (p.2.getD i []))
      encP encCNF := by
    have qp : ComputableInPolyTime (fun q : (ℕ × List (CNF ℕ)) × ℕ => q.1)
        (encPair encP encUnary) encP := .fst _ _
    have qi : ComputableInPolyTime (fun q : (ℕ × List (CNF ℕ)) × ℕ => q.2)
        (encPair encP encUnary) encUnary := .snd _ _
    have hget := ComputableInPolyTime.listGetDWithInput (hxs.comp qp) qi []
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × List (CNF ℕ)) × ℕ => branchClauses q.2 (q.1.2.getD q.2 []))
        (encPair encP encUnary) encCNF :=
      computableInPolyTime_branchClauses.comp (qi.prod hget)
    exact (ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp hm) hstep).of_enc_eq fun _ => rfl
  have hor : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => orCNF p.1 p.2) encP encCNF :=
    (hselClause.cons' hflat).of_enc_eq fun _ => rfl
  have hpadLen : ComputableInPolyTime (fun p : ℕ × List (CNF ℕ) => bh08PadLen p.1) encP encUnary :=
    ((ComputableInPolyTime.const 128).unary_mul'
      ((ComputableInPolyTime.unary_pow 4).comp (hm.unary_add' (.const 1)))).unary_add' (.const 512)
  exact computableInPolyTime_padCNFTo hor hpadLen

/-! ### Section 4: Greedy Halving Combinatorics (`bh08_halving_step` & `bh08_greedy_cover`) -/

/-- **BH08 Greedy Halving Lemma**: if `2 ≤ R.card`, `B + 4 ≤ m`, every `φ ∈ R` has encoding
length `≤ m`, and fewer than `2^B` of the `m`-tuples `vec : Fin m → R` map via `orCNF_padded` to
hard instances outside `B`, then there exists a single program `P ∈ allEnumBitsLe B` witnessing a
subset `T ⊆ R` with `(R \ T).card ≤ R.card / 2` such that `P` is `SAT`-consistent and every
`φ ∈ T` appears in some `m`-tuple over `R` whose `orCNF_padded` disjunction is decided by `P`. -/
theorem bh08_halving_step {m B : ℕ} (hm : B + 4 ≤ m)
    (R : Finset (CNF ℕ)) (hR_card : 2 ≤ R.card)
    (hR_len : ∀ φ ∈ R, (encCNF φ).length ≤ m)
    {t : ℕ → ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : Finset (List Bool))
    (hH_sub : ∀ φ : CNF ℕ, (encCNF φ).length = bh08PadLen m → encCNF φ ∉ H →
      QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ B)
    (hH_card : H.card < 2 ^ B) :
    ∃ P ∈ allEnumBitsLe B, ∃ T ⊆ R, (R \ T).card ≤ R.card / 2 ∧
      QuantumLConsistent (encCNF '' SAT) t ε₀ P ∧
      ∀ φ ∈ T, ∃ vec : Fin m → CNF ℕ, (∀ i, vec i ∈ R) ∧ (∃ i, vec i = φ) ∧
        QuantumDecides t ε₀ P (encCNF (orCNF_padded m (List.ofFn vec))) := by
  classical
  let _ := hε₀
  let fn : (Fin m → ↥R) → List Bool := fun vec =>
    encCNF (orCNF_padded m (List.ofFn fun i => (vec i : CNF ℕ)))
  have hfn_bound : ∀ vec : Fin m → ↥R,
      ∀ x ∈ List.ofFn (fun i => (vec i : CNF ℕ)), (encCNF x).length ≤ m := by
    intro vec x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_ofFn]
    exact hR_len _ (vec ⟨i, by simpa [List.length_ofFn] using hi⟩).2
  have hfn_inj : Function.Injective fn := by
    intro v₁ v₂ heq
    have hc := encCNF.injective heq
    have hlist :=
      orCNF_padded_inj List.length_ofFn List.length_ofFn (hfn_bound v₁) (hfn_bound v₂) hc
    funext i
    apply Subtype.ext
    have hget := congrArg (fun l : List (CNF ℕ) => l.getD i.1 []) hlist
    have h1 : (List.ofFn (fun j => (v₁ j : CNF ℕ))).getD i.1 [] = (v₁ i : CNF ℕ) := by
      rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]
    have h2 : (List.ofFn (fun j => (v₂ j : CNF ℕ))).getD i.1 [] = (v₂ i : CNF ℕ) := by
      rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]
    exact h1.symm.trans (hget.trans h2)
  let bad := (Finset.univ : Finset (Fin m → ↥R)).filter fun vec => fn vec ∈ H
  let good := (Finset.univ : Finset (Fin m → ↥R)).filter fun vec => fn vec ∉ H
  have hbad_lt : bad.card < 2 ^ B := by
    rw [← Finset.card_image_of_injective bad hfn_inj]
    refine (Finset.card_le_card fun x hx => ?_).trans_lt hH_card
    obtain ⟨vec, hvec, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hvec).2
  have hsplit : bad.card + good.card = R.card ^ m := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → ↥R))) (p := fun vec => fn vec ∈ H)
    have hu : (Finset.univ : Finset (Fin m → ↥R)).card = R.card ^ m := by
      simp [Fintype.card_coe]
    exact hs.trans hu
  let C_fn : List Bool → Finset (Fin m → ↥R) := fun P =>
    good.filter fun vec =>
      QuantumLConsistent (encCNF '' SAT) t ε₀ P ∧ QuantumDecides t ε₀ P (fn vec)
  have hcov : good ⊆ (allEnumBitsLe B).toFinset.biUnion C_fn := by
    intro vec hvec
    have hnin : fn vec ∉ H := (Finset.mem_filter.mp hvec).2
    have hlen_fn : (fn vec).length = bh08PadLen m :=
      length_encCNF_orCNF_padded List.length_ofFn (hfn_bound vec)
    have hq := hH_sub _ hlen_fn hnin
    obtain ⟨P, hPlen, hcons, hdec⟩ := QicTimeBoundedWithGap_le_natCast_iff.mp hq
    exact Finset.mem_biUnion.mpr ⟨P, List.mem_toFinset.mpr (mem_allEnumBitsLe.mpr hPlen),
      Finset.mem_filter.mpr ⟨hvec, hcons, hdec⟩⟩
  have hgood_sum : good.card ≤ ∑ P ∈ (allEnumBitsLe B).toFinset, (C_fn P).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hex_P : ∃ P ∈ (allEnumBitsLe B).toFinset, R.card ^ m < 2 ^ m * (C_fn P).card := by
    by_contra hnone
    push Not at hnone
    have hsum_scaled : 2 ^ m * good.card ≤ 2 ^ (B + 1) * R.card ^ m := by
      calc 2 ^ m * good.card
          ≤ 2 ^ m * ∑ P ∈ (allEnumBitsLe B).toFinset, (C_fn P).card :=
            Nat.mul_le_mul_left _ hgood_sum
        _ = ∑ P ∈ (allEnumBitsLe B).toFinset, 2 ^ m * (C_fn P).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _P ∈ (allEnumBitsLe B).toFinset, R.card ^ m :=
            Finset.sum_le_sum fun P hP => hnone P hP
        _ = (allEnumBitsLe B).toFinset.card * R.card ^ m := by simp
        _ ≤ (allEnumBitsLe B).length * R.card ^ m :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le _)
        _ ≤ 2 ^ (B + 1) * R.card ^ m :=
            Nat.mul_le_mul_right _ (length_allEnumBitsLe_le B)
    have hm2B : 16 * 2 ^ B ≤ 2 ^ m := by
      have hpow : 16 * 2 ^ B = 2 ^ (B + 4) := by rw [Nat.pow_add]; ring
      exact hpow ▸ Nat.pow_le_pow_right two_pos hm
    have hmR : 2 ^ m ≤ R.card ^ m := Nat.pow_le_pow_left hR_card m
    have h8Bp1 : 8 * 2 ^ (B + 1) ≤ 2 ^ m := by
      have hpow : 8 * 2 ^ (B + 1) = 2 ^ (B + 4) := by
        calc 8 * 2 ^ (B + 1) = 2 ^ 3 * 2 ^ (B + 1) := by norm_num
          _ = 2 ^ (3 + (B + 1)) := (Nat.pow_add 2 3 (B + 1)).symm
          _ = 2 ^ (B + 4) := by ring_nf
      exact hpow ▸ Nat.pow_le_pow_right two_pos hm
    have hbound1 : 16 * (2 ^ m * 2 ^ B) ≤ 2 ^ m * R.card ^ m := by
      calc 16 * (2 ^ m * 2 ^ B) = 2 ^ m * (16 * 2 ^ B) := by ring
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ hm2B
        _ ≤ 2 ^ m * R.card ^ m := Nat.mul_le_mul_left _ hmR
    have hbound2 : 8 * (2 ^ m * good.card) ≤ 2 ^ m * R.card ^ m := by
      calc 8 * (2 ^ m * good.card) ≤ 8 * (2 ^ (B + 1) * R.card ^ m) :=
            Nat.mul_le_mul_left _ hsum_scaled
        _ = (8 * 2 ^ (B + 1)) * R.card ^ m := by ring
        _ ≤ 2 ^ m * R.card ^ m := Nat.mul_le_mul_right _ h8Bp1
    have hstrict : R.card ^ m < 2 ^ B + good.card := by omega
    have hmul_strict : 16 * (2 ^ m * R.card ^ m) <
        16 * (2 ^ m * 2 ^ B) + 16 * (2 ^ m * good.card) := by
      have h1 := Nat.mul_lt_mul_of_pos_left hstrict
        (by positivity : 0 < 16 * 2 ^ m)
      calc 16 * (2 ^ m * R.card ^ m) = 16 * 2 ^ m * R.card ^ m := by ring
        _ < 16 * 2 ^ m * (2 ^ B + good.card) := h1
        _ = 16 * (2 ^ m * 2 ^ B) + 16 * (2 ^ m * good.card) := by ring
    have hpos_mR : 0 < 2 ^ m * R.card ^ m :=
      Nat.mul_pos (Nat.pow_pos two_pos) (Nat.pow_pos (by omega))
    omega
  obtain ⟨P, hP_mem, hCP_lt⟩ := hex_P
  have hCP_pos : 0 < (C_fn P).card := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    simp [h0] at hCP_lt
  obtain ⟨vec₀, hvec₀⟩ := Finset.card_pos.mp hCP_pos
  have hP_cons : QuantumLConsistent (encCNF '' SAT) t ε₀ P := (Finset.mem_filter.mp hvec₀).2.1
  let T := R.filter fun φ => ∃ vec ∈ C_fn P, ∃ i : Fin m, (vec i : CNF ℕ) = φ
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  let emb : ↥(C_fn P) → (Fin m → ↥T) := fun vec i =>
    ⟨(vec.1 i : CNF ℕ), Finset.mem_filter.mpr ⟨(vec.1 i).2, vec.1, vec.2, i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ heq
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun f : Fin m → ↥T => (f i : CNF ℕ)) heq
  have hCP_le_T : (C_fn P).card ≤ T.card ^ m := by
    have hc := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_coe, Fintype.card_fun] using hc
  have hpow_lt : R.card ^ m < (2 * T.card) ^ m := by
    rw [Nat.mul_pow]
    exact lt_of_lt_of_le hCP_lt (Nat.mul_le_mul_left _ hCP_le_T)
  have hR_lt_2T : R.card < 2 * T.card := by
    by_contra hle
    exact (Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) m)) hpow_lt
  have hcard_sdiff : (R \ T).card = R.card - T.card := by
    rw [Finset.card_sdiff_of_subset hT_sub]
  refine ⟨P, List.mem_toFinset.mp hP_mem, T, hT_sub, by omega, hP_cons, fun φ hφ => ?_⟩
  obtain ⟨_, vec, hvec, i, hi⟩ := Finset.mem_filter.mp hφ
  refine ⟨fun j => (vec j : CNF ℕ), fun j => (vec j).2, ⟨i, hi⟩, ?_⟩
  exact (Finset.mem_filter.mp hvec).2.2

private theorem bh08_greedy_cover_aux {m B : ℕ} (hm : B + 4 ≤ m)
    {t : ℕ → ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : Finset (List Bool))
    (hH_sub : ∀ φ : CNF ℕ, (encCNF φ).length = bh08PadLen m → encCNF φ ∉ H →
      QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ B)
    (hH_card : H.card < 2 ^ B) :
    ∀ k : ℕ, ∀ R : Finset (CNF ℕ), R.card < 2 ^ k → (∀ φ ∈ R, (encCNF φ).length ≤ m) →
      ∃ (progs : List (List Bool)) (leftover : Option (CNF ℕ)),
        progs.length ≤ k ∧
        (∀ P ∈ progs, P ∈ allEnumBitsLe B ∧ QuantumLConsistent (encCNF '' SAT) t ε₀ P) ∧
        (∀ φ, leftover = some φ → φ ∈ R ∧ (encCNF φ).length ≤ m) ∧
        ∀ φ ∈ R, leftover = some φ ∨
          ∃ P ∈ progs, ∃ vec : Fin m → CNF ℕ,
            (∀ i, vec i ∈ R) ∧ (∃ i, vec i = φ) ∧
            QuantumDecides t ε₀ P (encCNF (orCNF_padded m (List.ofFn vec))) := by
  intro k
  induction k with
  | zero =>
    intro R hR _
    have h0 : R.card = 0 := by simpa using hR
    have hRe : R = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨[], none, le_rfl, ?_, ?_, ?_⟩
    · simp
    · intro _ h; simp at h
    · intro φ hφ; subst hRe; simp at hφ
  | succ k ih =>
    intro R hR hR_len
    by_cases h2 : 2 ≤ R.card
    · obtain ⟨P, hPm, T, _, hsdiff, hcons, hT_cov⟩ :=
        bh08_halving_step hm R h2 hR_len hε₀ H hH_sub hH_card
      have hsdiff_lt : (R \ T).card < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hsdiff_len : ∀ φ ∈ R \ T, (encCNF φ).length ≤ m := fun φ hφ =>
        hR_len φ (Finset.mem_sdiff.mp hφ).1
      obtain ⟨progs, leftover, hlen, hprogs, hleft, hcov⟩ := ih (R \ T) hsdiff_lt hsdiff_len
      refine ⟨P :: progs, leftover, by simp [hlen], fun Q hQ => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
      · rcases List.mem_cons.mp hQ with rfl | hQm
        · exact ⟨hPm, hcons⟩
        · exact hprogs Q hQm
      · have := hleft φ hφ
        exact ⟨(Finset.mem_sdiff.mp this.1).1, this.2⟩
      · by_cases hφT : φ ∈ T
        · right
          obtain ⟨vec, hvecR, hi, hdec⟩ := hT_cov φ hφT
          exact ⟨P, List.mem_cons_self, vec, hvecR, hi, hdec⟩
        · have hφ_sdiff : φ ∈ R \ T := Finset.mem_sdiff.mpr ⟨hφ, hφT⟩
          rcases hcov φ hφ_sdiff with hL | ⟨Q, hQm, vec, hvecS, hi, hdec⟩
          · exact Or.inl hL
          · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQm, vec,
              fun i => (Finset.mem_sdiff.mp (hvecS i)).1, hi, hdec⟩
    · by_cases hc0 : R.card = 0
      · have hRe : R = ∅ := Finset.card_eq_zero.mp hc0
        refine ⟨[], none, Nat.zero_le _, ?_, ?_, ?_⟩
        · simp
        · intro _ h; simp at h
        · intro φ hφ; subst hRe; simp at hφ
      · have hc1 : R.card = 1 := by omega
        obtain ⟨φ₀, hR0⟩ := Finset.card_eq_one.mp hc1
        refine ⟨[], some φ₀, Nat.zero_le _, by simp, ?_, ?_⟩
        · intro φ h
          cases h
          have hmem : φ₀ ∈ R := by rw [hR0]; exact Finset.mem_singleton_self φ₀
          exact ⟨hmem, hR_len φ₀ hmem⟩
        · intro φ hφ
          left
          rw [hR0, Finset.mem_singleton] at hφ
          exact congrArg some hφ.symm

private lemma length_allEnumBitsLe_lt (B : ℕ) : (allEnumBitsLe B).length < 2 ^ (B + 1) := by
  induction B with
  | zero => simp [allEnumBitsLe_eq, Cslib.BitString.enumList]
  | succ B ih =>
    have hsp : allEnumBitsLe (B + 1) = allEnumBitsLe B ++ Cslib.BitString.enumList (B + 1) := by
      simp [allEnumBitsLe_eq, List.range_succ, List.flatMap_append]
    rw [hsp, List.length_append, Cslib.BitString.length_enumList]
    have hpow : 2 ^ (B + 1 + 1) = 2 ^ (B + 1) + 2 ^ (B + 1) := by
      rw [Nat.pow_succ]; ring
    omega

/-- **BH08 Full Greedy Cover**: if fewer than `2^B` of the `m`-tuples over `UNSAT_m` map to hard
instances outside `B` at length `bh08PadLen m` (`B + 4 ≤ m`), then at most `m + 1` short
`SAT`-consistent programs `P ∈ allEnumBitsLe B` plus at most one leftover `φ_last ∈ UNSAT_m` cover
every `φ ∈ UNSAT` of encoding length `m`. -/
theorem bh08_greedy_cover {m B : ℕ} (hm : B + 4 ≤ m)
    {t : ℕ → ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (H : Finset (List Bool))
    (hH_sub : ∀ φ : CNF ℕ, (encCNF φ).length = bh08PadLen m → encCNF φ ∉ H →
      QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ B)
    (hH_card : H.card < 2 ^ B) :
    ∃ (progs : List (List Bool)) (leftover : Option (CNF ℕ)),
      progs.length ≤ m + 1 ∧
      (∀ P ∈ progs, P ∈ allEnumBitsLe B ∧ QuantumLConsistent (encCNF '' SAT) t ε₀ P) ∧
      (∀ φ, leftover = some φ → φ ∈ UNSAT ∧ (encCNF φ).length = m) ∧
      ∀ φ : CNF ℕ, φ ∈ UNSAT → (encCNF φ).length = m →
        leftover = some φ ∨
          ∃ P ∈ progs, ∃ vec : Fin m → CNF ℕ,
            (∀ i, vec i ∈ UNSAT ∧ (encCNF (vec i)).length = m) ∧
            (∃ i, vec i = φ) ∧
            QuantumDecides t ε₀ P (encCNF (orCNF_padded m (List.ofFn vec))) := by
  classical
  let W : Finset (List Bool) :=
    (allEnumBitsLe m).toFinset.filter fun x =>
      encCNF (cnfDecoder.decode x) = x ∧ cnfDecoder.decode x ∈ UNSAT ∧ x.length = m
  let R : Finset (CNF ℕ) := W.image cnfDecoder.decode
  have hW_card : R.card < 2 ^ (m + 1) := by
    have h1 : R.card ≤ W.card := Finset.card_image_le
    have h2 : W.card ≤ (allEnumBitsLe m).toFinset.card := Finset.card_filter_le _ _
    have h3 : (allEnumBitsLe m).toFinset.card ≤ (allEnumBitsLe m).length := List.toFinset_card_le _
    have h4 : (allEnumBitsLe m).length < 2 ^ (m + 1) := length_allEnumBitsLe_lt m
    omega
  have hR_spec : ∀ φ ∈ R, φ ∈ UNSAT ∧ (encCNF φ).length = m := by
    intro φ hφ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hφ
    obtain ⟨_, hdec, hunsat, hlen⟩ := Finset.mem_filter.mp hx
    exact ⟨hunsat, by rw [hdec, hlen]⟩
  obtain ⟨progs, leftover, hlen, hprogs, hleft, hcov⟩ :=
    bh08_greedy_cover_aux hm hε₀ H hH_sub hH_card (m + 1) R hW_card
      (fun φ hφ => (hR_spec φ hφ).2.le)
  refine ⟨progs, leftover, hlen, hprogs, fun φ hL => hR_spec φ (hleft φ hL).1, fun φ hφ hφlen => ?_⟩
  have hxW : encCNF φ ∈ W := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_allEnumBitsLe.mpr hφlen.le), ?_⟩
    rw [cnfDecoder.decode_enc]
    exact ⟨rfl, hφ, hφlen⟩
  have hφR : φ ∈ R := Finset.mem_image.mpr ⟨encCNF φ, hxW, cnfDecoder.decode_enc φ⟩
  rcases hcov φ hφR with hL | ⟨P, hPm, vec, hvecR, hi, hdec⟩
  · exact Or.inl hL
  · exact Or.inr ⟨P, hPm, vec, fun i => hR_spec _ (hvecR i), hi, hdec⟩

/-! ### Section 5: Fixed-Width `QCMA/poly` Advice and Witness Helpers -/

/-- Computable advice length formula `2 m² + 4 m + 2 = (1 + m) + (m + 1) * (2 m + 1)`. -/
@[expose] def bh08QVal (m : ℕ) : ℕ := 2 * m ^ 2 + 4 * m + 2

/-- Computable witness length formula `m² + 2 m + 1 = (m + 1) + m + m * m`. -/
@[expose] def bh08PVal (m : ℕ) : ℕ := m ^ 2 + 2 * m + 1

/-- Advice length polynomial `q(m) = 2 m² + 4 m + 2`. -/
@[expose] noncomputable def bh08Q : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2

/-- Witness length polynomial `p(m) = m² + 2 m + 1`. -/
@[expose] noncomputable def bh08P : Polynomial ℕ :=
  Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1

@[simp] theorem bh08Q_eval (m : ℕ) : bh08Q.eval m = bh08QVal m := by
  simp [bh08Q, bh08QVal]

@[simp] theorem bh08P_eval (m : ℕ) : bh08P.eval m = bh08PVal m := by
  simp [bh08P, bh08PVal]

/-- Total bitstring length `m + bh08QVal m + bh08PVal m = 3 m² + 7 m + 3` seen by the `QCMA/poly`
verifier. -/
@[expose] def bh08TotalLen (m : ℕ) : ℕ := m + bh08QVal m + bh08PVal m

theorem bh08TotalLen_eq (m : ℕ) : bh08TotalLen m = 3 * m ^ 2 + 7 * m + 3 := by
  simp [bh08TotalLen, bh08QVal, bh08PVal]; ring

theorem bh08TotalLen_strictMono : StrictMono bh08TotalLen :=
  strictMono_nat_of_lt_succ fun m => by simp only [bh08TotalLen_eq]; nlinarith

theorem le_bh08TotalLen (m : ℕ) : m ≤ bh08TotalLen m := by
  rw [bh08TotalLen_eq]; nlinarith

/-- Recover `m` uniquely from total input length `N = bh08TotalLen m`. -/
@[expose] def bh08MOfTotal (N : ℕ) : ℕ :=
  ((List.range (N + 1)).filter fun m => decide (bh08TotalLen m = N)).headD 0

theorem bh08MOfTotal_eq (m : ℕ) : bh08MOfTotal (bh08TotalLen m) = m := by
  have hm_lt : m < bh08TotalLen m + 1 := Nat.lt_succ_of_le (le_bh08TotalLen m)
  set xs := (List.range (bh08TotalLen m + 1)).filter
    fun k => decide (bh08TotalLen k = bh08TotalLen m)
  have hmem : ∀ k, k ∈ xs ↔ k = m := fun k => by
    simp only [xs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => bh08TotalLen_strictMono.injective h.2, fun h => by subst h; exact ⟨hm_lt, rfl⟩⟩
  have hnd : xs.Nodup := List.nodup_range.filter _
  have hxs : xs = [m] := by
    cases h : xs with
    | nil => exact absurd ((hmem m).mpr rfl) (by simp [h])
    | cons a l =>
      have ha : a = m := (hmem a).mp (by simp [h])
      rcases ha with rfl
      have hl : l = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb
        have hbm : b = a := (hmem b).mp (by simp [h, hb])
        rw [h] at hnd
        exact (List.nodup_cons.mp hnd).1 (hbm ▸ hb)
      rcases hl with rfl
      rfl
  dsimp only [bh08MOfTotal]
  change xs.headD 0 = m
  rw [hxs]
  rfl

theorem computableInPolyTime_bh08TotalLen :
    ComputableInPolyTime bh08TotalLen encUnary encUnary := by
  have hq : ComputableInPolyTime (fun m : ℕ => 3 * m ^ 2 + 7 * m + 3) encUnary encUnary :=
    (((ComputableInPolyTime.const 3).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp .id')).unary_add'
      ((ComputableInPolyTime.const 7).unary_mul' .id')).unary_add' (.const 3)
  exact hq.of_enc_eq fun m => by rw [bh08TotalLen_eq]

theorem computableInPolyTime_bh08MOfTotal :
    ComputableInPolyTime bh08MOfTotal encUnary encUnary := by
  let encP := encPair encUnary encUnary
  have hrng : ComputableInPolyTime (fun N : ℕ => List.range (N + 1)) encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp (.unary_add' .id' (.const 1))
  have hfilt : ComputableInPolyTime
      (fun N : ℕ => (List.range (N + 1)).filter fun m => decide (bh08TotalLen m = N))
      encUnary (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    have hN : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary := .fst _ _
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary := .snd _ _
    exact (computableInPolyTime_bh08TotalLen.comp hm).decide_eq' hN
  exact (ComputableInPolyTime.headD 0).comp hfilt

/-- Fixed-width bit encoding of a slot storing either a program `P` of length `≤ m` (tagged by
`bitSelector (m + 1) P.length`) or an inactive slot (`replicate (m + 1) true`). Length is
`2 * m + 1`. -/
@[expose] def bh08SlotBits (m : ℕ) : Option (List Bool) → List Bool
  | some P => bitSelector (m + 1) P.length ++ (P ++ List.replicate (m - P.length) false)
  | none => List.replicate (m + 1) true ++ List.replicate m false

theorem length_bh08SlotBits {m : ℕ} (o : Option (List Bool))
    (ho : ∀ P, o = some P → P.length ≤ m) :
    (bh08SlotBits m o).length = 2 * m + 1 := by
  cases o with
  | none => simp [bh08SlotBits]; omega
  | some P =>
    have hle := ho P rfl
    simp [bh08SlotBits, length_bitSelector (Nat.le_trans hle (Nat.le_succ m))]
    omega

/-- Fixed-width advice string of length `bh08QVal m = (1 + m) + (m + 1) * (2 * m + 1)`. -/
@[expose] def bh08EncodeAdv (m : ℕ) (progs : List (List Bool))
    (leftover : Option (CNF ℕ)) : List Bool :=
  let leftBlock := match leftover with
    | some φ => true :: (encCNF φ ++ List.replicate (m - (encCNF φ).length) false)
    | none => false :: List.replicate m false
  let slots := (List.range (m + 1)).flatMap fun i =>
    bh08SlotBits m (progs[i]?)
  leftBlock ++ slots

theorem length_bh08EncodeAdv {m : ℕ} {progs : List (List Bool)} {leftover : Option (CNF ℕ)}
    (hp : ∀ P ∈ progs, P.length ≤ m)
    (hL : ∀ φ, leftover = some φ → (encCNF φ).length ≤ m) :
    (bh08EncodeAdv m progs leftover).length = bh08QVal m := by
  have hleft : (match leftover with
      | some φ => true :: (encCNF φ ++ List.replicate (m - (encCNF φ).length) false)
      | none => false :: List.replicate m false).length = 1 + m := by
    cases leftover with
    | none => simp; omega
    | some φ =>
      have hle := hL φ rfl
      simp; omega
  have hslots : ((List.range (m + 1)).flatMap fun i => bh08SlotBits m (progs[i]?)).length =
      (m + 1) * (2 * m + 1) := by
    rw [List.length_flatMap]
    have hmap : ((List.range (m + 1)).map fun i => (bh08SlotBits m (progs[i]?)).length) =
        List.replicate (m + 1) (2 * m + 1) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      refine length_bh08SlotBits _ fun P hP => hp P ?_
      exact List.mem_of_getElem? hP
    rw [hmap, List.sum_replicate, smul_eq_mul]
  dsimp only [bh08EncodeAdv]
  rw [List.length_append, hleft, hslots, bh08QVal]
  ring

/-- Fixed-width witness encoding `(i, j, vec)` of length `bh08PVal m = (m + 1) + m + m * m`. -/
@[expose] def bh08EncodeWitness (m i j : ℕ) (vec : Fin m → CNF ℕ) : List Bool :=
  bitSelector (m + 1) i ++ bitSelector m j ++
    ((List.range m).flatMap fun r =>
      if hr : r < m then encCNF (vec ⟨r, hr⟩) else [])

theorem length_bh08EncodeWitness {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) {vec : Fin m → CNF ℕ}
    (hvec : ∀ r, (encCNF (vec r)).length = m) :
    (bh08EncodeWitness m i j vec).length = bh08PVal m := by
  have hflat : ((List.range m).flatMap fun r =>
      if hr : r < m then encCNF (vec ⟨r, hr⟩) else []).length = m * m := by
    rw [List.length_flatMap]
    have hmap : ((List.range m).map fun r =>
        (if hr : r < m then encCNF (vec ⟨r, hr⟩) else []).length) =
        List.replicate m m := by
      refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
      have hrm : r < m := by simpa using hr₁
      simp [hrm, hvec]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  dsimp only [bh08EncodeWitness]
  rw [List.length_append, List.length_append,
    length_bitSelector (Nat.le_trans hi (Nat.le_succ m)), length_bitSelector hj,
    hflat, bh08PVal, Nat.succ_eq_add_one]
  ring

/-- Extract the `(x, advBits, wBits)` segments of an input `z = x ++ adv ++ w` of length
`bh08TotalLen m`. -/
@[expose] def bh08LeftFlag (z : List Bool) (m : ℕ) : Bool :=
  z.getD m false

/-- Candidate left bitstring extracted from advice word. -/
@[expose] def bh08LeftWord (z : List Bool) (m : ℕ) : List Bool :=
  (z.drop (m + 1)).take m

/-- Witness index selecting one of the `m + 1` candidate programs. -/
@[expose] def bh08WitI (z : List Bool) (m : ℕ) : ℕ :=
  ((z.drop (m + bh08QVal m)).take (m + 1)).count true

/-- Witness index selecting the formula chunk inside the `m`-way OR. -/
@[expose] def bh08WitJ (z : List Bool) (m : ℕ) : ℕ :=
  ((z.drop (m + bh08QVal m + (m + 1))).take m).count true

/-- Length of the `i`-th program stored in advice. -/
@[expose] def bh08SlotLen (z : List Bool) (m i : ℕ) : ℕ :=
  ((z.drop (m + (1 + m) + i * (2 * m + 1))).take (m + 1)).count true

/-- Program bits stored in the `i`-th advice slot. -/
@[expose] def bh08SlotProg (z : List Bool) (m i P_len : ℕ) : List Bool :=
  (z.drop (m + (1 + m) + i * (2 * m + 1) + (m + 1))).take P_len

/-- The `r`-th `m`-bit CNF chunk extracted from the classical witness. -/
@[expose] def bh08Chunk (z : List Bool) (m r : ℕ) : List Bool :=
  (z.drop (m + bh08QVal m + (m + 1) + m + r * m)).take m

/-- Check that every witness chunk decodes canonically as a length-`m` CNF. -/
@[expose] def bh08ChunksValid (z : List Bool) (m : ℕ) : Bool :=
  (List.range m).all fun r =>
    decide (encCNF (cnfDecoder.decode (bh08Chunk z m r)) = bh08Chunk z m r)

/-- Predicate checking that the BH08 greedy-cover witness branch is valid for `z`. -/
@[expose] def bh08BranchActive (z : List Bool) (m : ℕ) : Bool :=
  let i := bh08WitI z m
  let j := bh08WitJ z m
  let P_len := bh08SlotLen z m i
  decide (i ≤ m ∧ P_len ≤ m ∧ j < m) &&
    bh08ChunksValid z m &&
    decide (bh08Chunk z m j = z.take m)

/-- Padded `m`-way OR CNF formed from all witness chunks of `z`. -/
@[expose] def bh08BranchOrCNF (z : List Bool) (m : ℕ) : CNF ℕ :=
  orCNF_padded m ((List.range m).map fun r => cnfDecoder.decode (bh08Chunk z m r))

theorem computableInPolyTime_bh08QVal :
    ComputableInPolyTime bh08QVal encUnary encUnary :=
  ((((ComputableInPolyTime.const 2).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp .id')).unary_add'
    ((ComputableInPolyTime.const 4).unary_mul' .id')).unary_add' (.const 2)).of_enc_eq
    fun _ => rfl

theorem computableInPolyTime_bh08SlotLen :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => bh08SlotLen p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encUnary) encUnary := by
  let encZ := encPair (encPair encBits encUnary) encUnary
  have hz : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) encZ encBits :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hm : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) encZ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hi : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) encZ encUnary := .snd _ _
  have hoff : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => p.1.2 + (1 + p.1.2) + p.2 * (2 * p.1.2 + 1))
      encZ encUnary :=
    (hm.unary_add' ((ComputableInPolyTime.const 1).unary_add' hm)).unary_add'
      (hi.unary_mul' (((ComputableInPolyTime.const 2).unary_mul' hm).unary_add' (.const 1)))
  have htake := (hz.bitsDropWithInput hoff).bitsTakeWithInput (hm.unary_add' (.const 1))
  exact ComputableInPolyTime.bitsCountWithInput htake (.const true)

theorem computableInPolyTime_bh08Chunk :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => bh08Chunk p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encUnary) encBits := by
  let encZ := encPair (encPair encBits encUnary) encUnary
  have hz : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) encZ encBits :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hm : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) encZ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hr : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) encZ encUnary := .snd _ _
  have hQ : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => bh08QVal p.1.2)
      encZ encUnary := computableInPolyTime_bh08QVal.comp hm
  have hoff : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ =>
        p.1.2 + bh08QVal p.1.2 + (p.1.2 + 1) + p.1.2 + p.2 * p.1.2)
      encZ encUnary :=
    (((hm.unary_add' hQ).unary_add' (hm.unary_add' (.const 1))).unary_add' hm).unary_add'
      (hr.unary_mul' hm)
  exact (hz.bitsDropWithInput hoff).bitsTakeWithInput hm

theorem computableInPolyTime_bh08LeftFlag :
    ComputableInPolyTime (fun p : List Bool × ℕ => bh08LeftFlag p.1 p.2)
      (encPair encBits encUnary) encBool :=
  ComputableInPolyTime.bitsGetDWithInput (.fst _ _) (.snd _ _) false

theorem computableInPolyTime_bh08LeftWord :
    ComputableInPolyTime (fun p : List Bool × ℕ => bh08LeftWord p.1 p.2)
      (encPair encBits encUnary) encBits :=
  ((ComputableInPolyTime.fst encBits encUnary).bitsDropWithInput
    ((ComputableInPolyTime.snd encBits encUnary).unary_add' (.const 1))).bitsTakeWithInput
    (.snd encBits encUnary)

theorem computableInPolyTime_bh08BranchActive :
    ComputableInPolyTime (fun p : List Bool × ℕ => bh08BranchActive p.1 p.2)
      (encPair encBits encUnary) encBool := by
  let encP := encPair encBits encUnary
  have hz : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encP encBits := .fst _ _
  have hm : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encP encUnary := .snd _ _
  have hQ : ComputableInPolyTime (fun p : List Bool × ℕ => bh08QVal p.2) encP encUnary :=
    computableInPolyTime_bh08QVal.comp hm
  have hi : ComputableInPolyTime (fun p : List Bool × ℕ => bh08WitI p.1 p.2) encP encUnary :=
    ComputableInPolyTime.bitsCountWithInput
      ((hz.bitsDropWithInput (hm.unary_add' hQ)).bitsTakeWithInput (hm.unary_add' (.const 1)))
      (.const true)
  have hj_drop : ComputableInPolyTime (fun p : List Bool × ℕ =>
      p.1.drop (p.2 + bh08QVal p.2 + (p.2 + 1))) encP encBits :=
    hz.bitsDropWithInput ((hm.unary_add' hQ).unary_add' (hm.unary_add' (.const 1)))
  have hj : ComputableInPolyTime (fun p : List Bool × ℕ => bh08WitJ p.1 p.2) encP encUnary :=
    ComputableInPolyTime.bitsCountWithInput (hj_drop.bitsTakeWithInput hm) (.const true)
  have hPlen : ComputableInPolyTime
      (fun p : List Bool × ℕ => bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2)) encP encUnary :=
    computableInPolyTime_bh08SlotLen.comp (ComputableInPolyTime.id'.prod hi)
  have hb1 : ComputableInPolyTime (fun p : List Bool × ℕ =>
      decide (bh08WitI p.1 p.2 ≤ p.2 ∧ bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2) ≤ p.2 ∧
        bh08WitJ p.1 p.2 < p.2)) encP encBool := by
    have hle1 : ComputableInPolyTime (fun p : List Bool × ℕ => decide (bh08WitI p.1 p.2 ≤ p.2))
        encP encBool := ComputableInPolyTime.unary_le.comp (hi.prod hm)
    have hle2 : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide (bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2) ≤ p.2))
        encP encBool := ComputableInPolyTime.unary_le.comp (hPlen.prod hm)
    have hlt3 : ComputableInPolyTime (fun p : List Bool × ℕ => decide (bh08WitJ p.1 p.2 < p.2))
        encP encBool := ComputableInPolyTime.unary_lt.comp (hj.prod hm)
    exact (ComputableInPolyTime.bool_and.comp
      (hle1.prod (ComputableInPolyTime.bool_and.comp (hle2.prod hlt3)))).of_enc_eq fun p => by
      simp [Bool.decide_and]
  have hchunks : ComputableInPolyTime (fun p : List Bool × ℕ => bh08ChunksValid p.1 p.2)
      encP encBool := by
    refine (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hm) ?_).of_enc_eq
      fun _ => rfl
    have hc := computableInPolyTime_bh08Chunk
    have hdec := ComputableInPolyTime.encoding_comp (cnfDecoder.computableInPolyTime.comp hc)
    exact hdec.decide_eq' hc
  have heq : ComputableInPolyTime (fun p : List Bool × ℕ =>
      decide (bh08Chunk p.1 p.2 (bh08WitJ p.1 p.2) = p.1.take p.2)) encP encBool :=
    (computableInPolyTime_bh08Chunk.comp (ComputableInPolyTime.id'.prod hj)).decide_eq'
      (hz.bitsTakeWithInput hm)
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hb1.prod hchunks)).prod heq)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_bh08BranchProgAndOrCNF :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
        (bh08SlotProg p.1 p.2 (bh08WitI p.1 p.2) (bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2)),
          encCNF (bh08BranchOrCNF p.1 p.2)))
      (encPair encBits encUnary) (encPair encBits encBits) := by
  let encP := encPair encBits encUnary
  have hz : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encP encBits := .fst _ _
  have hm : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encP encUnary := .snd _ _
  have hQ : ComputableInPolyTime (fun p : List Bool × ℕ => bh08QVal p.2) encP encUnary :=
    computableInPolyTime_bh08QVal.comp hm
  have hi : ComputableInPolyTime (fun p : List Bool × ℕ => bh08WitI p.1 p.2) encP encUnary :=
    ComputableInPolyTime.bitsCountWithInput
      ((hz.bitsDropWithInput (hm.unary_add' hQ)).bitsTakeWithInput (hm.unary_add' (.const 1)))
      (.const true)
  have hPlen : ComputableInPolyTime
      (fun p : List Bool × ℕ => bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2)) encP encUnary :=
    computableInPolyTime_bh08SlotLen.comp (ComputableInPolyTime.id'.prod hi)
  have hoff : ComputableInPolyTime (fun p : List Bool × ℕ =>
      p.2 + (1 + p.2) + bh08WitI p.1 p.2 * (2 * p.2 + 1) + (p.2 + 1)) encP encUnary :=
    ((hm.unary_add' ((ComputableInPolyTime.const 1).unary_add' hm)).unary_add'
      (hi.unary_mul' (((ComputableInPolyTime.const 2).unary_mul' hm).unary_add' (.const 1))))
      |>.unary_add' (hm.unary_add' (.const 1))
  have hP : ComputableInPolyTime (fun p : List Bool × ℕ =>
      bh08SlotProg p.1 p.2 (bh08WitI p.1 p.2) (bh08SlotLen p.1 p.2 (bh08WitI p.1 p.2)))
      encP encBits := (hz.bitsDropWithInput hoff).bitsTakeWithInput hPlen
  have hxs : ComputableInPolyTime (fun p : List Bool × ℕ =>
      (List.range p.2).map fun r => cnfDecoder.decode (bh08Chunk p.1 p.2 r))
      encP (encList encCNF) := by
    refine (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_).of_enc_eq
      fun _ => rfl
    exact cnfDecoder.computableInPolyTime.comp computableInPolyTime_bh08Chunk
  have hor := ComputableInPolyTime.encoding_comp
    (computableInPolyTime_orCNF_padded.comp (hm.prod hxs))
  exact hP.prod hor

/-- Equation lemma for `bh08PadLen`. -/
theorem bh08PadLen_eq (m : ℕ) : bh08PadLen m = 128 * (m + 1) ^ 4 + 512 := rfl

/-- Equation lemma for `bh08QVal`. -/
theorem bh08QVal_eq (m : ℕ) : bh08QVal m = 2 * m ^ 2 + 4 * m + 2 := rfl

/-- Sum equation lemma for `bh08TotalLen`. -/
theorem bh08TotalLen_eq_sum (m : ℕ) : bh08TotalLen m = m + bh08QVal m + bh08PVal m := rfl

/-- Equation lemma for `bh08SlotBits` (`some` case). -/
theorem bh08SlotBits_some (m : ℕ) (P : List Bool) :
    bh08SlotBits m (some P) =
      bitSelector (m + 1) P.length ++ (P ++ List.replicate (m - P.length) false) := rfl

/-- Equation lemma for `bh08SlotBits` (`none` case). -/
theorem bh08SlotBits_none (m : ℕ) :
    bh08SlotBits m none = List.replicate (m + 1) true ++ List.replicate m false := rfl

/-- Equation lemma for `bh08EncodeAdv`. -/
theorem bh08EncodeAdv_eq (m : ℕ) (progs : List (List Bool)) (leftover : Option (CNF ℕ)) :
    bh08EncodeAdv m progs leftover =
      (match leftover with
        | some φ => true :: (encCNF φ ++ List.replicate (m - (encCNF φ).length) false)
        | none => false :: List.replicate m false) ++
        ((List.range (m + 1)).flatMap fun i => bh08SlotBits m (progs[i]?)) := rfl

/-- Equation lemma for `bh08EncodeWitness`. -/
theorem bh08EncodeWitness_eq (m i j : ℕ) (vec : Fin m → CNF ℕ) :
    bh08EncodeWitness m i j vec =
      bitSelector (m + 1) i ++ bitSelector m j ++
        ((List.range m).flatMap fun r => if hr : r < m then encCNF (vec ⟨r, hr⟩) else []) := rfl

/-- Equation lemma for `bh08LeftFlag`. -/
theorem bh08LeftFlag_eq (z : List Bool) (m : ℕ) : bh08LeftFlag z m = z.getD m false := rfl

/-- Equation lemma for `bh08LeftWord`. -/
theorem bh08LeftWord_eq (z : List Bool) (m : ℕ) :
    bh08LeftWord z m = (z.drop (m + 1)).take m := rfl

/-- Equation lemma for `bh08WitI`. -/
theorem bh08WitI_eq (z : List Bool) (m : ℕ) :
    bh08WitI z m = ((z.drop (m + bh08QVal m)).take (m + 1)).count true := rfl

/-- Equation lemma for `bh08WitJ`. -/
theorem bh08WitJ_eq (z : List Bool) (m : ℕ) :
    bh08WitJ z m = ((z.drop (m + bh08QVal m + (m + 1))).take m).count true := rfl

/-- Equation lemma for `bh08SlotLen`. -/
theorem bh08SlotLen_eq (z : List Bool) (m i : ℕ) :
    bh08SlotLen z m i = ((z.drop (m + (1 + m) + i * (2 * m + 1))).take (m + 1)).count true :=
  rfl

/-- Equation lemma for `bh08SlotProg`. -/
theorem bh08SlotProg_eq (z : List Bool) (m i P_len : ℕ) :
    bh08SlotProg z m i P_len =
      (z.drop (m + (1 + m) + i * (2 * m + 1) + (m + 1))).take P_len := rfl

/-- Equation lemma for `bh08Chunk`. -/
theorem bh08Chunk_eq (z : List Bool) (m r : ℕ) :
    bh08Chunk z m r = (z.drop (m + bh08QVal m + (m + 1) + m + r * m)).take m := rfl

/-- Equation lemma for `bh08ChunksValid`. -/
theorem bh08ChunksValid_eq (z : List Bool) (m : ℕ) :
    bh08ChunksValid z m =
      (List.range m).all fun r =>
        decide (encCNF (cnfDecoder.decode (bh08Chunk z m r)) = bh08Chunk z m r) := rfl

/-- Equation lemma for `bh08BranchActive`. -/
theorem bh08BranchActive_eq (z : List Bool) (m : ℕ) :
    bh08BranchActive z m =
      let i := bh08WitI z m
      let j := bh08WitJ z m
      let P_len := bh08SlotLen z m i
      decide (i ≤ m ∧ P_len ≤ m ∧ j < m) && bh08ChunksValid z m &&
        decide (bh08Chunk z m j = z.take m) := rfl

/-- Equation lemma for `bh08BranchOrCNF`. -/
theorem bh08BranchOrCNF_eq (z : List Bool) (m : ℕ) :
    bh08BranchOrCNF z m =
      orCNF_padded m ((List.range m).map fun r => cnfDecoder.decode (bh08Chunk z m r)) := rfl

end Papers.arxiv_2510_01953

