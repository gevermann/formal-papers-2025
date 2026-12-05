/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.ModIPPoly
public import Papers.arxiv_2501_04859.ConfigILP
public import Papers.arxiv_2501_04859.ConfigILPPoly
public import Papers.arxiv_2501_04859.MultiwaySolver
public import Papers.arxiv_2501_04859.MakespanCheck
public import Papers.arxiv_2501_04859.Makespan
public import Papers.arxiv_2501_04859.MakespanPoly
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ETH-Tight Multi-Tape Turing-Machine FPT Complexity Theorems (`arXiv:2501.04859`)

This module unpads the polynomial-time solvers via `ComputableInPolyTime.exists_computableInO_pad`
and establishes the headline multi-tape Turing-machine complexity theorems of Lars Rohwedder's paper
*"ETH-Tight FPT Algorithm for Makespan Minimization on Uniform Machines"*:

## Main definitions

* `Papers.arxiv_2501_04859.schedPadExp`: shared unary padding exponent bounding configuration
  enumeration and Multi-Choice ILP state space.
* `Papers.arxiv_2501_04859.solveRawMultiway`: unpadded Multiway Partitioning solver.
* `Papers.arxiv_2501_04859.solveRawHighMult`: unpadded High-Multiplicity Makespan solver.
* `Papers.arxiv_2501_04859.solveRawUniform`: unpadded Uniform-Machine Makespan solver.

## Main results

* `Papers.arxiv_2501_04859.theorem_modIP_polyTime` (**Theorem 5**, `main.tex:363-372`):
  polynomial-time construction of a Multiway Partitioning solution from a `mod-IP(a)` solution.
* `Papers.arxiv_2501_04859.theorem_modIP_high_mult_polyTime` (**Section 5**, `main.tex:630-635`):
  polynomial-time bulk `O(md)` Phase I–II–III multiplicity transformation.
* `Papers.arxiv_2501_04859.theorem_multiway_partition_fpt` (**Section 4**, `main.tex:545-596`):
  `p_max^{O(d)} * |enc|^{O(1)}` and `Cslib.Complexity.ComputableInFPTTime` solver for Multiway
  Partitioning.
* `Papers.arxiv_2501_04859.theorem_makespan_high_mult_fpt` (**Section 5**, `main.tex:612-635`):
  `p_max^{O(d)} * |enc|^{O(1)}` and `Cslib.Complexity.ComputableInFPTTime` solver for
  High-Multiplicity Makespan Minimization on Uniform Machines.
* `Papers.arxiv_2501_04859.theorem_makespan_uniform_fpt` (**Theorem 1**, `main.tex:161-164`):
  ETH-tight `p_max^{O(d)} * |enc|^{O(1)}` and `Cslib.Complexity.ComputableInFPTTime` solver for
  Makespan Minimization on Uniform Machines.
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Shared Padding Exponent and Arithmetic Bounds -/

private theorem le_two_pow_size (n : ℕ) : n ≤ 2 ^ n.size :=
  Nat.le_of_lt (Nat.size_le.mp le_rfl)

private theorem two_pow_size_le_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hpos : 0 < n.size := by
    by_contra h0
    have hz : n.size = 0 := by omega
    have hlt : n < 2 ^ n.size := Nat.size_le.mp le_rfl
    rw [hz] at hlt
    omega
  have hlt_sub : n.size - 1 < n.size := by omega
  have hle : 2 ^ (n.size - 1) ≤ n := by
    by_contra hgt
    push Not at hgt
    have : n.size ≤ n.size - 1 := Nat.size_le.mpr hgt
    omega
  calc 2 ^ n.size = 2 ^ (n.size - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
    _ = 2 * 2 ^ (n.size - 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hle

/-- Shared unary padding exponent for Multiway Partitioning and Uniform-Machine Makespan solvers.
Capping `d` by `min d (pMax + 1)` ensures `2 ^ schedPadExp d pMax m` stays `pMax^{O(d)} * poly(m)`
on every raw input while matching exact `d` on every valid instance (`d ≤ pMax`). -/
@[expose]
def schedPadExp (d pMax m : ℕ) : ℕ :=
  let dEff := min d (pMax + 1)
  (dEff + 2) * (8 * (dEff + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + dEff + 2) + 1).size +
    (m + 2 * (dEff + 2) * m * pMax ^ 4 + 1).size

/-- `schedPadExp` is polynomial-time into unary given unary `(d, m)` and binary `pMax`. -/
theorem computableInPolyTime_schedPadExp :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => schedPadExp p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encNat).comp (fst _ _)
  have hpMax : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd encUnary encNat).comp (fst _ _)
  have hmU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hmB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat :=
    unary_to_binary.comp hmU
  have hdEffU := binary_min_unary' hd (binary_add' hpMax (const 1))
  have hdEff2U := unary_add' hdEffU (const 2)
  have hdEff2B := unary_to_binary.comp hdEff2U
  have hp4 := binary_pow' hpMax (const 4)
  have hW := binary_add'
    (binary_mul.comp
      ((binary_mul.comp ((binary_mul.comp ((const 8).prod hdEff2B)).prod hp4)).prod
        (binary_add' (binary_add' hp4 hpMax) hdEff2B)))
    (const 1)
  have hT1 := binary_add'
    (binary_add' hmB
      (binary_mul.comp
        ((binary_mul.comp ((binary_mul.comp ((const 2).prod hdEff2B)).prod hmB)).prod hp4)))
    (const 1)
  exact (unary_add' (unary_mul' hdEff2U (binary_size.comp hW))
    (binary_size.comp hT1)).of_enc_eq fun ⟨⟨d, pMax⟩, m⟩ => congrArg encUnary (by
      unfold schedPadExp
      dsimp only [Function.comp_def]
      rfl)

private theorem schedPadExp_bounds {d pMax m : ℕ} (hd : d ≤ pMax) :
    let pad := 2 ^ schedPadExp d pMax m
    (pMax ^ 4) ^ (d + 1) ≤ pad ∧
    (8 * (d + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + d + 2) + 1) ^ (d + 2) ≤ pad ∧
    m + 2 * (d + 2) * m * pMax ^ 4 ≤ pad := by
  intro pad
  have hmin : min d (pMax + 1) = d := Nat.min_eq_left (hd.trans (Nat.le_succ pMax))
  set W := 8 * (d + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + d + 2) + 1
  set T := m + 2 * (d + 2) * m * pMax ^ 4
  have hpad_eq : pad = (2 ^ W.size) ^ (d + 2) * 2 ^ (T + 1).size := by
    dsimp only [pad, schedPadExp]
    rw [hmin, pow_add, mul_comm (d + 2) W.size, pow_mul]
  have hW_le : W ^ (d + 2) ≤ pad := by
    rw [hpad_eq]
    exact (Nat.pow_le_pow_left (le_two_pow_size W) (d + 2)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hcfg_le : (pMax ^ 4) ^ (d + 1) ≤ pad := by
    have hbase : pMax ^ 4 ≤ W := by
      have h1 : 1 ≤ 8 * (d + 2) := by omega
      have h2 : 1 ≤ pMax ^ 4 + pMax + d + 2 := by omega
      have h3 : pMax ^ 4 ≤ 8 * (d + 2) * pMax ^ 4 := Nat.le_mul_of_pos_left _ h1
      have h4 : 8 * (d + 2) * pMax ^ 4 ≤ 8 * (d + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + d + 2) :=
        Nat.le_mul_of_pos_right _ h2
      omega
    have hW1 : 1 ≤ W := by dsimp [W]; omega
    exact ((Nat.pow_le_pow_left hbase (d + 1)).trans
      (Nat.pow_le_pow_right hW1 (Nat.le_succ (d + 1)))).trans hW_le
  have hT_le : T ≤ pad := by
    rw [hpad_eq]
    have h1 : T ≤ 2 ^ (T + 1).size := (Nat.le_succ T).trans (le_two_pow_size (T + 1))
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos _)))
  exact ⟨hcfg_le, hW_le, hT_le⟩

private theorem two_pow_mul_schedPadExp_le (D d pMax m : ℕ) :
    2 ^ (D * schedPadExp d pMax m) ≤
      (pMax + 2) ^ (26 * D * (min d (pMax + 1) + 2)) * (m + 1) ^ D := by
  set dEff := min d (pMax + 1)
  set P := pMax + 2
  set W := 8 * (dEff + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + dEff + 2) + 1
  set T := m + 2 * (dEff + 2) * m * pMax ^ 4
  have hP2 : 2 ≤ P := by dsimp [P]; omega
  have hP1 : 1 ≤ P := by omega
  have hpMax_le : pMax ≤ P := by dsimp [P]; omega
  have hdEff_le : dEff ≤ pMax + 1 := Nat.min_le_right _ _
  have hdEff2_le : dEff + 2 ≤ P ^ 2 := by
    have h1 : dEff + 2 ≤ 2 * P := by dsimp [P]; omega
    have h2 : 2 * P ≤ P * P := Nat.mul_le_mul_right P hP2
    have h3 : P * P = P ^ 2 := by ring
    omega
  have hp4_le : pMax ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hpMax_le 4
  have h8_le : 8 ≤ P ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hP2 3)
  have hsum_le : pMax ^ 4 + pMax + dEff + 2 ≤ P ^ 6 := by
    have hP4_ge : P ≤ P ^ 4 := le_self_pow₀ hP1 (by omega)
    have h3P : pMax + dEff + 2 ≤ 3 * P := by dsimp [P]; omega
    have h4P4 : pMax ^ 4 + pMax + dEff + 2 ≤ 4 * P ^ 4 := by nlinarith
    have h4_le : 4 ≤ P ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hP2 2)
    have hmul : 4 * P ^ 4 ≤ P ^ 2 * P ^ 4 := Nat.mul_le_mul_right _ h4_le
    have hpow : P ^ 2 * P ^ 4 = P ^ 6 := by ring
    omega
  have h2W_le : 2 * W ≤ P ^ 17 := by
    have hprod1 : 8 * (dEff + 2) ≤ P ^ 3 * P ^ 2 := Nat.mul_le_mul h8_le hdEff2_le
    have hprod2 : 8 * (dEff + 2) * pMax ^ 4 ≤ P ^ 3 * P ^ 2 * P ^ 4 :=
      Nat.mul_le_mul hprod1 hp4_le
    have hprod3 : 8 * (dEff + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + dEff + 2) ≤
        P ^ 3 * P ^ 2 * P ^ 4 * P ^ 6 :=
      Nat.mul_le_mul hprod2 hsum_le
    have hpow15 : P ^ 3 * P ^ 2 * P ^ 4 * P ^ 6 = P ^ 15 := by ring
    have hP15_pos : 1 ≤ P ^ 15 := Nat.one_le_pow _ _ hP1
    have h4_le : 4 ≤ P ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hP2 2)
    have hmul : 4 * P ^ 15 ≤ P ^ 2 * P ^ 15 := Nat.mul_le_mul_right _ h4_le
    have hpow17 : P ^ 2 * P ^ 15 = P ^ 17 := by ring
    have hWeq : 2 * W = 2 * (8 * (dEff + 2) * pMax ^ 4 * (pMax ^ 4 + pMax + dEff + 2)) + 2 := by
      dsimp [W]; ring
    nlinarith
  have h2T_le : 2 * (T + 1) ≤ P ^ 9 * (m + 1) := by
    have hprod : (dEff + 2) * pMax ^ 4 ≤ P ^ 2 * P ^ 4 := Nat.mul_le_mul hdEff2_le hp4_le
    have hpow6 : P ^ 2 * P ^ 4 = P ^ 6 := by ring
    have hP6_pos : 1 ≤ P ^ 6 := Nat.one_le_pow _ _ hP1
    have hTeq : T + 1 ≤ (1 + 2 * (dEff + 2) * pMax ^ 4) * (m + 1) := by
      dsimp [T]
      have hring : (1 + 2 * (dEff + 2) * pMax ^ 4) * (m + 1) =
          m + 2 * (dEff + 2) * m * pMax ^ 4 + 1 + 2 * (dEff + 2) * pMax ^ 4 := by ring
      omega
    have hfac : 2 * (1 + 2 * (dEff + 2) * pMax ^ 4) ≤ 6 * P ^ 6 := by nlinarith
    have h6_le : 6 ≤ P ^ 3 := (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hP2 3)
    have h6P : 6 * P ^ 6 ≤ P ^ 3 * P ^ 6 := Nat.mul_le_mul_right _ h6_le
    have hpow9 : P ^ 3 * P ^ 6 = P ^ 9 := by ring
    nlinarith
  have hsplit : 2 ^ (D * schedPadExp d pMax m) =
      (2 ^ W.size) ^ (D * (dEff + 2)) * (2 ^ (T + 1).size) ^ D := by
    dsimp only [schedPadExp]
    rw [Nat.mul_add, pow_add]
    congr 1
    · have : D * ((dEff + 2) * W.size) = W.size * (D * (dEff + 2)) := by ring
      rw [this, pow_mul]
    · rw [mul_comm D (T + 1).size, pow_mul]
  rw [hsplit]
  have hpart1 : (2 ^ W.size) ^ (D * (dEff + 2)) ≤ P ^ (17 * D * (dEff + 2)) := by
    have h1 := two_pow_size_le_two_mul (show 0 < W by dsimp [W]; omega)
    calc (2 ^ W.size) ^ (D * (dEff + 2))
        ≤ (2 * W) ^ (D * (dEff + 2)) := Nat.pow_le_pow_left h1 _
      _ ≤ (P ^ 17) ^ (D * (dEff + 2)) := Nat.pow_le_pow_left h2W_le _
      _ = P ^ (17 * D * (dEff + 2)) := by rw [← pow_mul]; ring_nf
  have hpart2 : (2 ^ (T + 1).size) ^ D ≤ P ^ (9 * D) * (m + 1) ^ D := by
    have h1 := two_pow_size_le_two_mul (Nat.succ_pos T)
    calc (2 ^ (T + 1).size) ^ D
        ≤ (2 * (T + 1)) ^ D := Nat.pow_le_pow_left h1 _
      _ ≤ (P ^ 9 * (m + 1)) ^ D := Nat.pow_le_pow_left h2T_le _
      _ = P ^ (9 * D) * (m + 1) ^ D := by rw [Nat.mul_pow, ← pow_mul]
  have hcomb : P ^ (17 * D * (dEff + 2)) * P ^ (9 * D) ≤ P ^ (26 * D * (dEff + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hP1 (by nlinarith)
  calc (2 ^ W.size) ^ (D * (dEff + 2)) * (2 ^ (T + 1).size) ^ D
      ≤ P ^ (17 * D * (dEff + 2)) * (P ^ (9 * D) * (m + 1) ^ D) := Nat.mul_le_mul hpart1 hpart2
    _ = (P ^ (17 * D * (dEff + 2)) * P ^ (9 * D)) * (m + 1) ^ D := by ring
    _ ≤ P ^ (26 * D * (dEff + 2)) * (m + 1) ^ D := Nat.mul_le_mul_right _ hcomb

private theorem list_foldl_max_le {l : List ℕ} {a M : ℕ} (ha : a ≤ M) (hl : ∀ x ∈ l, x ≤ M) :
    l.foldl max a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl x (by simp))) fun y hy => hl y (by simp [hy])

private theorem le_list_foldl_max_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  have hinit : ∀ (r : List ℕ) (b : ℕ), b ≤ r.foldl max b := by
    intro r; induction r with
    | nil => intro b; exact le_rfl
    | cons y t ih => intro b; simp only [List.foldl_cons]; exact (le_max_left b y).trans (ih _)
  induction l generalizing a with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a x).trans (hinit rest (max a x))
    · exact ih hmem

private theorem listOfFn_foldl_max_eq_sup {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).foldl max 0 = Finset.univ.sup f := by
  refine le_antisymm ?_ ?_
  · refine list_foldl_max_le (Nat.zero_le _) fun x hx => ?_
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    exact Finset.le_sup (f := f) (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    exact le_list_foldl_max_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-! ### 2. Theorem 5 (`main.tex:363-372`) & Section 5 Bulk `O(md)` Phase I–II–III -/

private theorem rawModIPMatrixToPartition_of_all_small (ps Ts : List ℕ) (pMax ka : ℕ)
    (mat : List (List ℕ)) (hlen : mat.length = Ts.length)
    (hsmall : ∀ i < Ts.length, Ts.getD i 0 < pMax ^ 4) :
    rawModIPMatrixToPartition ps Ts pMax ka mat = mat := by
  have hm1 : rawPhase1Matrix ps Ts pMax ka mat = mat := by
    rw [rawPhase1Matrix_eq_map]
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    have hi : i < Ts.length := by omega
    simp only [List.getElem_map, List.getElem_range, hsmall i hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have hone : ∀ (a k qty : ℕ) (cur : List (List ℕ)), cur.length = Ts.length →
      rawPhase2OneType ps Ts pMax a k qty cur = cur := by
    intro a k qty cur hcur
    rw [rawPhase2OneType_eq_foldl]
    let step : (ℕ × List (List ℕ)) → ℕ → (ℕ × List (List ℕ)) := fun st i =>
      let row := cur.getD i []
      let Ti := Ts.getD i 0
      if Ti < pMax ^ 4 then (st.1, st.2 ++ [row])
      else
        let load := dotNat ps row
        let take := min st.1 ((Ti - load) / (a * ps.getD k 1))
        (st.1 - take, st.2 ++ [listAddAt row k (a * take)])
    have hinv : ∀ r ≤ Ts.length, ((List.range r).foldl step (qty, [])).2 = cur.take r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr_lt : r < Ts.length := Nat.lt_of_succ_le hr
        have hr_cur : r < cur.length := hcur ▸ hr_lt
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [step]
        simp only [hsmall r hr_lt, ↓reduceIte]
        rw [ih (Nat.le_of_lt hr_lt), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_cur,
          Option.getD_some]
        exact (List.take_succ_eq_append_getElem hr_cur).symm
    have hfin := hinv Ts.length le_rfl
    have htake : cur.take Ts.length = cur := by rw [← hcur, List.take_length]
    rw [htake] at hfin
    exact hfin
  have hm2 : ∀ bundles, rawPhase2Matrix ps Ts pMax ka mat bundles = mat := by
    intro bundles
    rw [rawPhase2Matrix_eq_foldl]
    have hgen : ∀ l : List ℕ,
        l.foldl (fun cur k => if k == ka then cur
          else rawPhase2OneType ps Ts pMax (ps.getD ka 1) k (bundles.getD k 0) cur) mat = mat := by
      intro l
      induction l with
      | nil => rfl
      | cons k rest ih =>
        simp only [List.foldl_cons]
        cases hk : (k == ka)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hone _ _ _ mat hlen]
          exact ih
        · simp only [↓reduceIte]; exact ih
    exact hgen (List.range ps.length)
  have hm3 : rawPhase3Matrix ps Ts pMax ka mat = mat := by
    rw [rawPhase3Matrix_eq_map]
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    have hi : i < Ts.length := by omega
    simp only [List.getElem_map, List.getElem_range, hsmall i hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [rawModIPMatrixToPartition_eq_phases, hm1, hm2, hm3]

/-- **Theorem 5 (`main.tex:363-372`, multi-tape TM polynomial time + exact soundness)**:
`rawModIPToPartition` runs in deterministic multi-tape Turing-machine polynomial time on
`RawModIPInput` (`encRawModIP`) and, given any `MultiwayPartitionInstance` `I` and feasible
`mod-IP(a)` solution `σ` (`I.IsModIPSolution a σ`), outputs a valid job-to-machine assignment
satisfying `I.IsFeasiblePartition`. -/
theorem theorem_modIP_polyTime :
    ComputableInPolyTime rawModIPToPartition encRawModIP (encList encNat) ∧
    (∀ (I : MultiwayPartitionInstance) (a : ℕ) (σ : Fin I.n → Fin I.m),
      I.IsModIPSolution a σ →
      let σL := rawModIPToPartition (I.toRaw, (a, List.ofFn fun j => (σ j).val))
      σL.length = I.n ∧
      ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
        I.IsFeasiblePartition (fun j => ⟨σL.getD j.val 0, hlt j⟩)) := by
  refine ⟨computableInPolyTime_rawModIPToPartition, fun I a σ hσ => ?_⟩
  let psL := List.ofFn I.p
  let TsL := List.ofFn I.T
  let σL0 := List.ofFn fun j : Fin I.n => (σ j).val
  let ds := rawDistinctSizes psL
  obtain ⟨hds_nd, hds_mem⟩ := rawDistinctSizes_spec psL
  have hpMax_eq : psL.foldl max 0 = I.pMax := by
    rw [I.pMax_eq]; exact listOfFn_foldl_max_eq_sup I.p
  let pD : Fin ds.length → ℕ := fun k => ds[k.val]
  have hpD_ofFn : List.ofFn pD = ds :=
    List.ext_getElem (by simp) fun k h1 h2 => by simp [pD]
  have hpD_pos : ∀ k : Fin ds.length, 0 < pD k := fun k => by
    have hmem : pD k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]; exact I.hp j
  have hpD_le : ∀ k : Fin ds.length, pD k ≤ I.pMax := fun k => by
    have hmem : pD k ∈ psL := (hds_mem _).mp (List.getElem_mem k.isLt)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    rw [← hj]; exact I.le_pMax j
  have hds_toFinset : ds.toFinset = I.distinctSizes := by
    ext v; rw [List.mem_toFinset, hds_mem, I.mem_distinctSizes]; exact List.mem_ofFn
  have hds_len : ds.length = I.numDistinct := by
    rw [← I.card_distinctSizes, ← hds_toFinset, List.toFinset_card_of_nodup hds_nd]
  have hds_le_pMax : ds.length ≤ I.pMax := hds_len ▸ I.numDistinct_le_pMax
  let x : Fin I.m → Fin ds.length → ℕ := fun i k =>
    (Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pD k).card
  have hmat_eq :
      ((List.range TsL.length).map fun i =>
        (List.range ds.length).map fun k =>
          ((List.range psL.length).filter fun j =>
            (σL0.getD j 0 == i) && (psL.getD j 0 == ds.getD k 0)).length) =
      List.ofFn fun i : Fin I.m => List.ofFn fun k : Fin ds.length => x i k := by
    refine List.ext_getElem (by simp [TsL]) fun i h1 h2 => ?_
    have hi : i < I.m := by simpa [TsL] using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    have hk : k < ds.length := by simpa using hk1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, x]
    have hfilt_card : ∀ {r : ℕ} (P : Fin r → Bool),
        ((List.range r).filter fun j => if h : j < r then P ⟨j, h⟩ else false).length =
          (Finset.univ.filter fun j : Fin r => P j = true).card := by
      intro r P
      have hrange : List.range r = (List.finRange r).map Fin.val :=
        List.ext_getElem (by simp) fun t h1' h2' => by simp
      rw [hrange, List.filter_map, List.length_map]
      have hcomp :
          ((fun j => if h : j < r then P ⟨j, h⟩ else false) ∘ Fin.val) = P := by
        funext j; simp [j.isLt]
      rw [hcomp]
      have hcard : ∀ (l : List (Fin r)), l.Nodup →
          (l.filter fun j => P j).length = (l.toFinset.filter fun j => P j = true).card := by
        intro l hnd
        induction l with
        | nil => simp
        | cons u rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
          have hnot : u ∉ rest.toFinset.filter fun j => P j = true := by
            simp [hnd.1]
          cases hPu : P u
          · simp [ih hnd.2]
          · simp [Finset.card_insert_of_notMem hnot, ih hnd.2]
      have h0 := hcard (List.finRange r) (List.nodup_finRange r)
      have hfin : (List.finRange r).toFinset = Finset.univ := by ext u; simp
      rw [hfin] at h0
      exact h0
    have hpred_eq :
        ((List.range psL.length).filter fun j =>
            (σL0.getD j 0 == i) && (psL.getD j 0 == ds.getD k 0)) =
        ((List.range I.n).filter fun j =>
            if h : j < I.n then decide (σ ⟨j, h⟩ = ⟨i, hi⟩ ∧ I.p ⟨j, h⟩ = pD ⟨k, hk⟩)
            else false) := by
      simp only [psL, List.length_ofFn]
      refine List.filter_congr fun j hj => ?_
      have hj_lt : j < I.n := List.mem_range.mp hj
      have hj_σ : j < (List.ofFn fun j : Fin I.n => (σ j).val).length := by simp [hj_lt]
      simp only [hj_lt, ↓reduceDIte, σL0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_σ,
        List.getElem?_eq_getElem (by simp [hj_lt] : j < (List.ofFn I.p).length),
        List.getElem?_eq_getElem hk, Option.getD_some, List.getElem_ofFn, pD]
      rw [Bool.eq_iff_iff]
      simp [Fin.ext_iff]
    rw [hpred_eq,
      hfilt_card (P := fun j : Fin I.n => decide (σ j = ⟨i, hi⟩ ∧ I.p j = pD ⟨k, hk⟩))]
    simp
  have hcol_x : ∀ k : Fin ds.length, ∑ i : Fin I.m, x i k = psL.count (pD k) := by
    intro k
    have hcount : psL.count (pD k) = (Finset.univ.filter fun j : Fin I.n => I.p j = pD k).card := by
      have hgen : ∀ {r : ℕ} (f : Fin r → ℕ) (v : ℕ),
          (List.ofFn f).count v = (Finset.univ.filter fun j : Fin r => f j = v).card := by
        intro r; induction r with
        | zero => intro f v; simp
        | succ r ih =>
          intro f v; rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
          by_cases h0 : f 0 = v <;> simp [h0, ih (fun j => f j.succ) v, Nat.add_comm]
      exact hgen I.p (pD k)
    rw [hcount]
    dsimp only [x]
    rw [← Finset.card_biUnion]
    · congr 1; ext j; simp
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hload_x : ∀ i : Fin I.m, matLoad pD x i = I.load σ i := by
    intro i
    rw [matLoad_eq, I.load_eq_sum]
    let typeJ : Fin I.n → Fin ds.length := fun j =>
      ⟨ds.idxOf (I.p j), List.idxOf_lt_length_iff.mpr
        ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun j => σ j = i) typeJ I.p]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ.filter fun j => σ j = i).filter (fun j => typeJ j = k) =
        Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pD k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, typeJ]
      refine and_congr_right fun _ => ⟨fun hidx => ?_, fun hpeq => ?_⟩
      · have hlt' := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
        have hget : ds[ds.idxOf (I.p j)]'hlt' = I.p j := List.getElem_idxOf hlt'
        simpa [pD, hidx] using hget.symm
      · have hlt' := List.idxOf_lt_length_iff.mpr ((hds_mem _).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
        exact (List.Nodup.getElem_inj_iff hds_nd).mp (by rw [List.getElem_idxOf hlt']; exact hpeq)
    rw [hfilt]
    have hconst : ∑ j ∈ Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pD k, I.p j =
        ∑ _j ∈ Finset.univ.filter fun j : Fin I.n => σ j = i ∧ I.p j = pD k, pD k :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [rawModIPToPartition_eq_expand, I.toRaw_eq]
  dsimp only
  let mat0 : List (List ℕ) := (List.range TsL.length).map fun i =>
    (List.range ds.length).map fun k =>
      ((List.range psL.length).filter fun j =>
        (σL0.getD j 0 == i) && (psL.getD j 0 == ds.getD k 0)).length
  let mat1 : List (List ℕ) := rawModIPMatrixToPartition ds TsL (psL.foldl max 0) (ds.idxOf a) mat0
  change (rawAssignFromMatrix psL ds mat1).length = I.n ∧
    ∃ hlt : ∀ j : Fin I.n, (rawAssignFromMatrix psL ds mat1).getD j.val 0 < I.m,
      I.IsFeasiblePartition (fun j => ⟨(rawAssignFromMatrix psL ds mat1).getD j.val 0, hlt j⟩)
  dsimp only [mat1, mat0]
  rw [hpMax_eq, hmat_eq]
  rcases I.bigMachines.eq_empty_or_nonempty with hBe | hBne
  · have hsmall : ∀ i < TsL.length, TsL.getD i 0 < I.pMax ^ 4 := by
      intro i hi
      have hi_m : i < I.m := by simpa [TsL] using hi
      have hnotB : (⟨i, hi_m⟩ : Fin I.m) ∉ I.bigMachines := by rw [hBe]; simp
      rw [I.mem_bigMachines] at hnotB
      simp only [TsL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getElem_ofFn]
      omega
    rw [rawModIPMatrixToPartition_of_all_small ds TsL I.pMax (ds.idxOf a) _ (by simp [TsL]) hsmall]
    set mat := List.ofFn fun i : Fin I.m => List.ofFn fun k : Fin ds.length => x i k
    have hcol_mat : ∀ k : Fin ds.length,
        ∑ i : Fin I.m, (mat.getD i.val []).getD k.val 0 = psL.count ds[k.val] := by
      intro k
      have hcell : ∀ i : Fin I.m, (mat.getD i.val []).getD k.val 0 = x i k := fun i => by
        simp [mat, List.getD_eq_getElem?_getD]
      simp_rw [hcell]
      exact hcol_x k
    obtain ⟨hσ_len, hlt, hload_eq⟩ := rawAssignFromMatrix_spec I.p mat (by simp [mat]) hcol_mat
    refine ⟨hσ_len, hlt, (I.isFeasiblePartition_iff _).mpr fun i => ?_⟩
    rw [I.load_eq_sum, hload_eq i]
    have hcell : ∀ k : Fin ds.length,
        ds[k.val] * (mat.getD i.val []).getD k.val 0 = pD k * x i k := fun k => by
      simp [mat, pD, List.getD_eq_getElem?_getD]
    rw [Finset.sum_congr rfl fun k _ => hcell k, ← matLoad_eq, hload_x i]
    have hiS : i ∈ I.smallMachines := by
      rw [I.mem_smallMachines]
      have hnotB : i ∉ I.bigMachines := by rw [hBe]; simp
      rw [I.mem_bigMachines] at hnotB
      omega
    exact hσ.small_eq i hiS
  · have ha_mem : a ∈ ds := by
      have hpiv_pos : 0 < I.bigPivotCount a σ := by
        have h1 : 0 < I.pMax ^ 2 * I.bigMachines.card :=
          Nat.mul_pos (pow_pos I.pMax_pos 2) hBne.card_pos
        exact lt_of_lt_of_le h1 hσ.pivot_ge
      rw [I.bigPivotCount_eq_card, Finset.card_pos] at hpiv_pos
      obtain ⟨j, hj⟩ := hpiv_pos
      have hpj : I.p j = a := (Finset.mem_filter.mp hj).2.1
      exact (hds_mem a).mpr (List.mem_ofFn.mpr ⟨j, hpj⟩)
    have hka_lt : ds.idxOf a < ds.length := List.idxOf_lt_length_iff.mpr ha_mem
    let ka : Fin ds.length := ⟨ds.idxOf a, hka_lt⟩
    have hpD_ka : pD ka = a := List.getElem_idxOf hka_lt
    have hx_modIP : IsModIPMatrix pD I.pMax I.T ka x := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hsum : ∑ k : Fin ds.length, pD k * ∑ i : Fin I.m, x i k =
            ∑ i : Fin I.m, matLoad pD x i := by
          simp_rw [matLoad_eq, Finset.mul_sum]; exact Finset.sum_comm
        rw [hsum]
        simp_rw [hload_x]
        rw [I.sum_load σ, I.hsum]
      · intro i hi
        rw [hload_x i]; exact hσ.small_eq i (I.mem_smallMachines.mpr hi)
      · intro i hi
        rw [hload_x i, hpD_ka]; exact hσ.big_modEq i (I.mem_bigMachines.mpr hi)
      · have hpiv_eq : ∑ i : Fin I.m with I.pMax ^ 4 ≤ I.T i, x i ka = I.bigPivotCount a σ := by
          rw [I.bigPivotCount_eq_card, I.bigMachines_eq_filter]
          dsimp only [x]
          rw [hpD_ka, ← Finset.card_biUnion]
          · congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hiB, hσj, hpj⟩ => ⟨hpj, hσj ▸ hiB⟩,
              fun ⟨hpj, hiB⟩ => ⟨σ j, hiB, rfl, hpj⟩⟩
          · intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro j h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        rw [hpiv_eq, ← I.bigMachines_eq_filter]
        exact hσ.pivot_ge
    have hraw_eq : rawModIPMatrixToPartition ds TsL I.pMax (ds.idxOf a)
        (List.ofFn fun i : Fin I.m => List.ofFn fun k : Fin ds.length => x i k) =
        List.ofFn fun i : Fin I.m => List.ofFn fun k : Fin ds.length =>
          finModIPToPartitionMatrix pD I.pMax I.T ka x i k := by
      have h := rawModIPMatrixToPartition_eq_fin pD I.pMax I.T ka x
      rwa [hpD_ofFn] at h
    rw [hraw_eq]
    obtain ⟨hz_cons, hz_load⟩ :=
      finModIPToPartitionMatrix_correct hpD_pos hpD_le hds_le_pMax hx_modIP
    set mat' := List.ofFn fun i : Fin I.m => List.ofFn fun k : Fin ds.length =>
      finModIPToPartitionMatrix pD I.pMax I.T ka x i k
    have hcol_mat' : ∀ k : Fin ds.length,
        ∑ i : Fin I.m, (mat'.getD i.val []).getD k.val 0 = psL.count ds[k.val] := by
      intro k
      have hcell : ∀ i : Fin I.m,
          (mat'.getD i.val []).getD k.val 0 = finModIPToPartitionMatrix pD I.pMax I.T ka x i k :=
        fun i => by simp [mat', List.getD_eq_getElem?_getD]
      simp_rw [hcell]
      rw [hz_cons k]
      exact hcol_x k
    obtain ⟨hσ_len, hlt, hload_eq⟩ := rawAssignFromMatrix_spec I.p mat' (by simp [mat']) hcol_mat'
    refine ⟨hσ_len, hlt, (I.isFeasiblePartition_iff _).mpr fun i => ?_⟩
    rw [I.load_eq_sum, hload_eq i]
    have hcell : ∀ k : Fin ds.length,
        ds[k.val] * (mat'.getD i.val []).getD k.val 0 =
          pD k * finModIPToPartitionMatrix pD I.pMax I.T ka x i k := fun k => by
      simp [mat', pD, List.getD_eq_getElem?_getD]
    rw [Finset.sum_congr rfl fun k _ => hcell k, ← matLoad_eq]
    exact hz_load i

/-- **Section 5 Bulk `O(md)` Phase I–II–III (`main.tex:630-635`)**:
`rawModIPMatrixToPartition` runs in polynomial time on `ModIPArgs` and maps any `IsModIPMatrix`
to an exact-load multiplicity matrix preserving all job-type multiplicities. -/
theorem theorem_modIP_high_mult_polyTime :
    ComputableInPolyTime
      (fun x : ModIPArgs => rawModIPMatrixToPartition x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encModIPArgs encHMSchedule ∧
    (∀ {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
      (x : Fin m → Fin d → ℕ),
      (∀ k, 0 < p k) → (∀ k, p k ≤ pMax) → d ≤ pMax →
      IsModIPMatrix p pMax T ka x →
      let mat' := rawModIPMatrixToPartition (List.ofFn p) (List.ofFn T) pMax ka.val
        (List.ofFn fun i => List.ofFn fun k => x i k)
      mat'.length = m ∧
      (∀ k : Fin d, ∑ i : Fin m, (mat'.getD i.val []).getD k.val 0 = ∑ i : Fin m, x i k) ∧
      (∀ i : Fin m, matLoad p (fun i' k => (mat'.getD i'.val []).getD k.val 0) i = T i)) := by
  refine ⟨computableInPolyTime_rawModIPMatrixToPartition,
    fun p pMax T ka x hp_pos hp_le hd_le hx => ?_⟩
  rw [rawModIPMatrixToPartition_eq_fin]
  obtain ⟨hcons, hload⟩ := finModIPToPartitionMatrix_correct hp_pos hp_le hd_le hx
  set z := finModIPToPartitionMatrix p pMax T ka x
  have hcell : ∀ (i : Fin _) (k : Fin _),
      ((List.ofFn fun i' => List.ofFn fun k' => z i' k').getD i.val []).getD k.val 0 = z i k :=
    fun i k => by simp [List.getD_eq_getElem?_getD]
  refine ⟨by simp, fun k => ?_, fun i => ?_⟩
  · simp_rw [hcell]; exact hcons k
  · rw [matLoad_eq]; simp_rw [hcell]; rw [← matLoad_eq]; exact hload i

/-! ### 3. Unpadded Solvers and Headline FPT Complexity Theorems -/

/-- **Unpadded Multiway Partitioning Solver (`main.tex:545-596`)**. -/
@[expose]
def solveRawMultiway (raw : RawMultiwayInput) : Option (List ℕ) :=
  solveRawMultiwayPad raw
    (2 ^ schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length)

/-- **Unpadded High-Multiplicity Uniform-Machine Makespan Solver (`main.tex:612-635`)**. -/
@[expose]
def solveRawHighMult (raw : RawHighMultInput) : Option (List (List ℕ)) :=
  solveRawHighMultPad raw
    (2 ^ schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length)

/-- **Unpadded Natural-Encoding Uniform-Machine Makespan Solver (`main.tex:161-164`)**. -/
@[expose]
def solveRawUniform (raw : RawUniformInput) : Option (List ℕ) :=
  solveRawUniformPad raw
    (2 ^ schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length)

/-- **Section 4 — ETH-Tight FPT Algorithm for Multiway Partitioning (`main.tex:545-596`)**:
`solveRawMultiway` runs on a multi-tape Turing machine in time and space
`O((p_max + 2)^{O(d)} * (|enc(I)| + 1)^{O(1)})` (hence in `Cslib.Complexity.ComputableInFPTTime`
parameterized by `p_max`), and returns a feasible partition for every `MultiwayPartitionInstance`
iff one exists. -/
theorem theorem_multiway_partition_fpt :
    (∃ C D : ℕ,
      ComputableInO solveRawMultiway encRawMultiway (encOption (encList encNat))
        (fun raw =>
          C * (raw.1.foldl max 0 + 2) ^ (D * ((rawDistinctSizes raw.1).length + 2)) *
            ((encRawMultiway raw).length + 1) ^ D)
        (fun raw =>
          C * (raw.1.foldl max 0 + 2) ^ (D * ((rawDistinctSizes raw.1).length + 2)) *
            ((encRawMultiway raw).length + 1) ^ D)) ∧
    Cslib.Complexity.ComputableInFPTTime solveRawMultiway encRawMultiway
      (encOption (encList encNat)) (fun raw => raw.1.foldl max 0) ∧
    (∀ I : MultiwayPartitionInstance,
      match solveRawMultiway I.toRaw with
      | some σL =>
        σL.length = I.n ∧
        ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
          I.IsFeasiblePartition (fun j => ⟨σL.getD j.val 0, hlt j⟩)
      | none => ¬ I.IsFeasible) := by
  have hnu : ComputableInPolyTime
      (fun raw : RawMultiwayInput =>
        schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length)
      encRawMultiway encUnary :=
    computableInPolyTime_schedPadExp.comp
      ((((length_list encNat).comp
        (computableInPolyTime_rawDistinctSizes.comp (fst _ _))).prod
          (computableInPolyTime_listMax.comp (fst _ _))).prod
        ((length_list encNat).comp (snd _ _)))
  obtain ⟨C, D, hO⟩ := computableInPolyTime_solveRawMultiwayPad.exists_computableInO_pad hnu
  have hbound_sharp : ∀ raw : RawMultiwayInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawMultiway raw).length + 1) ^ D ≤
        C * (raw.1.foldl max 0 + 2) ^
            (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
          ((encRawMultiway raw).length + 1) ^ (26 * D) := by
    intro raw
    have hpad := two_pow_mul_schedPadExp_le D (rawDistinctSizes raw.1).length
      (raw.1.foldl max 0) raw.2.length
    have hm_le : raw.2.length ≤ (encRawMultiway raw).length :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) raw.2).trans
        (length_le_encPair_right _ _ raw)
    have hm_pow : (raw.2.length + 1) ^ D * ((encRawMultiway raw).length + 1) ^ D ≤
        ((encRawMultiway raw).length + 1) ^ (26 * D) := by
      have h1 : (raw.2.length + 1) ^ D ≤ ((encRawMultiway raw).length + 1) ^ D :=
        Nat.pow_le_pow_left (by omega) D
      calc (raw.2.length + 1) ^ D * ((encRawMultiway raw).length + 1) ^ D
          ≤ ((encRawMultiway raw).length + 1) ^ D * ((encRawMultiway raw).length + 1) ^ D :=
            Nat.mul_le_mul_right _ h1
        _ = ((encRawMultiway raw).length + 1) ^ (D + D) := (pow_add _ _ _).symm
        _ ≤ ((encRawMultiway raw).length + 1) ^ (26 * D) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length
            (raw.1.foldl max 0) raw.2.length) * ((encRawMultiway raw).length + 1) ^ D
        ≤ C * ((raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            (raw.2.length + 1) ^ D) * ((encRawMultiway raw).length + 1) ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpad)
      _ = C * (raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            ((raw.2.length + 1) ^ D * ((encRawMultiway raw).length + 1) ^ D) := by ring
      _ ≤ C * (raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            ((encRawMultiway raw).length + 1) ^ (26 * D) :=
          Nat.mul_le_mul_left _ hm_pow
  have hbound_d : ∀ raw : RawMultiwayInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawMultiway raw).length + 1) ^ D ≤
        C * (raw.1.foldl max 0 + 2) ^ (26 * D * ((rawDistinctSizes raw.1).length + 2)) *
          ((encRawMultiway raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left _ _) 2)))))
  have hbound_fpt : ∀ raw : RawMultiwayInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawMultiway raw).length + 1) ^ D ≤
        (C * (raw.1.foldl max 0 + 2) ^ (26 * D * (raw.1.foldl max 0 + 3))) *
          ((encRawMultiway raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_right _ _) 2)))))
  refine ⟨⟨C, 26 * D, hO.mono_le hbound_d hbound_d⟩,
    (hO.mono_le hbound_fpt hbound_fpt).computableInFPTTime
      (F := fun k => C * (k + 2) ^ (26 * D * (k + 3))) (c := 26 * D),
    fun I => ?_⟩
  unfold solveRawMultiway
  have hpMax : (I.toRaw.1.foldl max 0) = I.pMax := by
    rw [I.toRaw_eq, I.pMax_eq]; exact listOfFn_foldl_max_eq_sup I.p
  have hds_len : (rawDistinctSizes I.toRaw.1).length = I.numDistinct := by
    rw [I.toRaw_eq]
    obtain ⟨hnd, hmem⟩ := rawDistinctSizes_spec (List.ofFn I.p)
    have hto : (rawDistinctSizes (List.ofFn I.p)).toFinset = I.distinctSizes := by
      ext v; rw [List.mem_toFinset, hmem, I.mem_distinctSizes]; exact List.mem_ofFn
    rw [← I.card_distinctSizes, ← hto, List.toFinset_card_of_nodup hnd]
  have hm_len : I.toRaw.2.length = I.m := by rw [I.toRaw_eq]; simp
  rw [hpMax, hds_len, hm_len]
  obtain ⟨hcfg, hW, hT⟩ := schedPadExp_bounds (m := I.m) I.numDistinct_le_pMax
  have hbase_le : 8 * (I.numDistinct + 1) * I.pMax ^ 4 *
        (I.pMax ^ 4 + I.pMax + I.numDistinct + 1) + 1 ≤
      8 * (I.numDistinct + 2) * I.pMax ^ 4 * (I.pMax ^ 4 + I.pMax + I.numDistinct + 2) + 1 := by
    have h1 : 8 * (I.numDistinct + 1) * I.pMax ^ 4 ≤ 8 * (I.numDistinct + 2) * I.pMax ^ 4 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : I.pMax ^ 4 + I.pMax + I.numDistinct + 1 ≤
        I.pMax ^ 4 + I.pMax + I.numDistinct + 2 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
  exact solveRawMultiwayPad_spec I
    ((Nat.pow_le_pow_right (pow_pos I.pMax_pos 4) (Nat.le_succ _)).trans hcfg)
    (((Nat.pow_le_pow_left hbase_le _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hW)
    ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) I.m).trans hT)

/-- **Section 5 — ETH-Tight FPT Algorithm for High-Multiplicity Makespan (`main.tex:612-635`)**:
`solveRawHighMult` runs on a multi-tape Turing machine in time and space
`O((p_max + 2)^{O(d)} * (|enc(I)| + 1)^{O(1)})` (hence in `Cslib.Complexity.ComputableInFPTTime`
parameterized by `p_max`, where `|encRawHighMult I.toRaw|` satisfies
`HighMultInstance.length_encRawHighMult_le`), and returns an optimal high-multiplicity schedule
for every `HighMultInstance`. -/
theorem theorem_makespan_high_mult_fpt :
    (∃ C D : ℕ,
      ComputableInO solveRawHighMult encRawHighMult (encOption encHMSchedule)
        (fun raw =>
          C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^ (D * (raw.1.length + 2)) *
            ((encRawHighMult raw).length + 1) ^ D)
        (fun raw =>
          C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^ (D * (raw.1.length + 2)) *
            ((encRawHighMult raw).length + 1) ^ D)) ∧
    Cslib.Complexity.ComputableInFPTTime solveRawHighMult encRawHighMult
      (encOption encHMSchedule) (fun raw => (raw.1.map Prod.fst).foldl max 0) ∧
    (∀ I : HighMultInstance,
      ∃ mat : List (List ℕ),
        solveRawHighMult I.toRaw = some mat ∧
        mat.length = I.m ∧
        (∀ row ∈ mat, row.length = I.d) ∧
        I.IsOptimalSchedule (fun i k => (mat.getD i.val []).getD k.val 0)) := by
  have hps : ComputableInPolyTime (fun raw : RawHighMultInput => raw.1.map Prod.fst)
      encRawHighMult (encList encNat) :=
    mapWithInput (f := fun _ (q : ℕ × ℕ) => q.1) (fst _ _)
      ((fst encNat encNat).comp (snd encRawHighMult (encPair encNat encNat)))
  have hnu : ComputableInPolyTime
      (fun raw : RawHighMultInput =>
        schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length)
      encRawHighMult encUnary :=
    computableInPolyTime_schedPadExp.comp
      ((((length_list (encPair encNat encNat)).comp (fst _ _)).prod
          (computableInPolyTime_listMax.comp hps)).prod
        ((length_list encNat).comp (snd _ _)))
  obtain ⟨C, D, hO⟩ := computableInPolyTime_solveRawHighMultPad.exists_computableInO_pad hnu
  have hbound_sharp : ∀ raw : RawHighMultInput,
      C * 2 ^ (D * schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length) *
          ((encRawHighMult raw).length + 1) ^ D ≤
        C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^
            (26 * D * (min raw.1.length ((raw.1.map Prod.fst).foldl max 0 + 1) + 2)) *
          ((encRawHighMult raw).length + 1) ^ (26 * D) := by
    intro raw
    have hpad := two_pow_mul_schedPadExp_le D raw.1.length
      ((raw.1.map Prod.fst).foldl max 0) raw.2.length
    have hm_le : raw.2.length ≤ (encRawHighMult raw).length :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) raw.2).trans
        (length_le_encPair_right _ _ raw)
    have hm_pow : (raw.2.length + 1) ^ D * ((encRawHighMult raw).length + 1) ^ D ≤
        ((encRawHighMult raw).length + 1) ^ (26 * D) := by
      have h1 : (raw.2.length + 1) ^ D ≤ ((encRawHighMult raw).length + 1) ^ D :=
        Nat.pow_le_pow_left (by omega) D
      calc (raw.2.length + 1) ^ D * ((encRawHighMult raw).length + 1) ^ D
          ≤ ((encRawHighMult raw).length + 1) ^ D * ((encRawHighMult raw).length + 1) ^ D :=
            Nat.mul_le_mul_right _ h1
        _ = ((encRawHighMult raw).length + 1) ^ (D + D) := (pow_add _ _ _).symm
        _ ≤ ((encRawHighMult raw).length + 1) ^ (26 * D) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc C * 2 ^ (D * schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length) *
            ((encRawHighMult raw).length + 1) ^ D
        ≤ C * (((raw.1.map Prod.fst).foldl max 0 + 2) ^
              (26 * D * (min raw.1.length ((raw.1.map Prod.fst).foldl max 0 + 1) + 2)) *
            (raw.2.length + 1) ^ D) * ((encRawHighMult raw).length + 1) ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpad)
      _ = C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^
              (26 * D * (min raw.1.length ((raw.1.map Prod.fst).foldl max 0 + 1) + 2)) *
            ((raw.2.length + 1) ^ D * ((encRawHighMult raw).length + 1) ^ D) := by ring
      _ ≤ C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^
              (26 * D * (min raw.1.length ((raw.1.map Prod.fst).foldl max 0 + 1) + 2)) *
            ((encRawHighMult raw).length + 1) ^ (26 * D) :=
          Nat.mul_le_mul_left _ hm_pow
  have hbound_d : ∀ raw : RawHighMultInput,
      C * 2 ^ (D * schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length) *
          ((encRawHighMult raw).length + 1) ^ D ≤
        C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^ (26 * D * (raw.1.length + 2)) *
          ((encRawHighMult raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left _ _) 2)))))
  have hbound_fpt : ∀ raw : RawHighMultInput,
      C * 2 ^ (D * schedPadExp raw.1.length ((raw.1.map Prod.fst).foldl max 0) raw.2.length) *
          ((encRawHighMult raw).length + 1) ^ D ≤
        (C * ((raw.1.map Prod.fst).foldl max 0 + 2) ^
            (26 * D * ((raw.1.map Prod.fst).foldl max 0 + 3))) *
          ((encRawHighMult raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (by
          have := Nat.min_le_right raw.1.length ((raw.1.map Prod.fst).foldl max 0 + 1); omega)))))
  refine ⟨⟨C, 26 * D, hO.mono_le hbound_d hbound_d⟩,
    (hO.mono_le hbound_fpt hbound_fpt).computableInFPTTime
      (F := fun k => C * (k + 2) ^ (26 * D * (k + 3))) (c := 26 * D),
    fun I => ?_⟩
  unfold solveRawHighMult
  have hd_len : I.toRaw.1.length = I.d := by rw [I.toRaw_eq]; simp
  have hpMax : (I.toRaw.1.map Prod.fst).foldl max 0 = I.pMax := by
    rw [I.toRaw_eq, I.pMax_eq]
    have hmap : (List.ofFn fun k : Fin I.d => (I.p k, I.mult k)).map Prod.fst = List.ofFn I.p :=
      List.ext_getElem (by simp) fun k h1 h2 => by simp
    rw [hmap]
    exact listOfFn_foldl_max_eq_sup I.p
  have hm_len : I.toRaw.2.length = I.m := by rw [I.toRaw_eq]; simp
  rw [hd_len, hpMax, hm_len]
  obtain ⟨hcfg, hW, hT⟩ := schedPadExp_bounds (m := I.m) I.d_le_pMax
  exact solveRawHighMultPad_spec I hcfg hW hT

/-- **Theorem 1 (`main.tex:161-164`) — ETH-Tight FPT Algorithm for Makespan Minimization on Uniform
Machines**:
`solveRawUniform` runs on a multi-tape Turing machine in time and space
`O((p_max + 2)^{O(d)} * (|enc(I)| + 1)^{O(1)})` (hence in `Cslib.Complexity.ComputableInFPTTime`
parameterized by `p_max`), and for every `UniformMachineInstance` `I` outputs an explicit optimal
schedule `σ : Fin I.n → Fin I.m` achieving `I.IsOptimalSchedule σ` (`I.makespan σ = I.optMakespan`).
-/
theorem theorem_makespan_uniform_fpt :
    (∃ C D : ℕ,
      ComputableInO solveRawUniform encRawUniform (encOption (encList encNat))
        (fun raw =>
          C * (raw.1.foldl max 0 + 2) ^ (D * ((rawDistinctSizes raw.1).length + 2)) *
            ((encRawUniform raw).length + 1) ^ D)
        (fun raw =>
          C * (raw.1.foldl max 0 + 2) ^ (D * ((rawDistinctSizes raw.1).length + 2)) *
            ((encRawUniform raw).length + 1) ^ D)) ∧
    Cslib.Complexity.ComputableInFPTTime solveRawUniform encRawUniform
      (encOption (encList encNat)) (fun raw => raw.1.foldl max 0) ∧
    (∀ I : UniformMachineInstance,
      ∃ σL : List ℕ,
        solveRawUniform I.toRaw = some σL ∧
        σL.length = I.n ∧
        ∃ hlt : ∀ j : Fin I.n, σL.getD j.val 0 < I.m,
          I.IsOptimalSchedule (fun j => ⟨σL.getD j.val 0, hlt j⟩)) := by
  have hnu : ComputableInPolyTime
      (fun raw : RawUniformInput =>
        schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length)
      encRawUniform encUnary :=
    computableInPolyTime_schedPadExp.comp
      ((((length_list encNat).comp
        (computableInPolyTime_rawDistinctSizes.comp (fst _ _))).prod
          (computableInPolyTime_listMax.comp (fst _ _))).prod
        ((length_list encNat).comp (snd _ _)))
  obtain ⟨C, D, hO⟩ := computableInPolyTime_solveRawUniformPad.exists_computableInO_pad hnu
  have hbound_sharp : ∀ raw : RawUniformInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawUniform raw).length + 1) ^ D ≤
        C * (raw.1.foldl max 0 + 2) ^
            (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
          ((encRawUniform raw).length + 1) ^ (26 * D) := by
    intro raw
    have hpad := two_pow_mul_schedPadExp_le D (rawDistinctSizes raw.1).length
      (raw.1.foldl max 0) raw.2.length
    have hm_le : raw.2.length ≤ (encRawUniform raw).length :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) raw.2).trans
        (length_le_encPair_right _ _ raw)
    have hm_pow : (raw.2.length + 1) ^ D * ((encRawUniform raw).length + 1) ^ D ≤
        ((encRawUniform raw).length + 1) ^ (26 * D) := by
      have h1 : (raw.2.length + 1) ^ D ≤ ((encRawUniform raw).length + 1) ^ D :=
        Nat.pow_le_pow_left (by omega) D
      calc (raw.2.length + 1) ^ D * ((encRawUniform raw).length + 1) ^ D
          ≤ ((encRawUniform raw).length + 1) ^ D * ((encRawUniform raw).length + 1) ^ D :=
            Nat.mul_le_mul_right _ h1
        _ = ((encRawUniform raw).length + 1) ^ (D + D) := (pow_add _ _ _).symm
        _ ≤ ((encRawUniform raw).length + 1) ^ (26 * D) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length
            (raw.1.foldl max 0) raw.2.length) * ((encRawUniform raw).length + 1) ^ D
        ≤ C * ((raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            (raw.2.length + 1) ^ D) * ((encRawUniform raw).length + 1) ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpad)
      _ = C * (raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            ((raw.2.length + 1) ^ D * ((encRawUniform raw).length + 1) ^ D) := by ring
      _ ≤ C * (raw.1.foldl max 0 + 2) ^
              (26 * D * (min (rawDistinctSizes raw.1).length (raw.1.foldl max 0 + 1) + 2)) *
            ((encRawUniform raw).length + 1) ^ (26 * D) :=
          Nat.mul_le_mul_left _ hm_pow
  have hbound_d : ∀ raw : RawUniformInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawUniform raw).length + 1) ^ D ≤
        C * (raw.1.foldl max 0 + 2) ^ (26 * D * ((rawDistinctSizes raw.1).length + 2)) *
          ((encRawUniform raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left _ _) 2)))))
  have hbound_fpt : ∀ raw : RawUniformInput,
      C * 2 ^ (D * schedPadExp (rawDistinctSizes raw.1).length (raw.1.foldl max 0) raw.2.length) *
          ((encRawUniform raw).length + 1) ^ D ≤
        (C * (raw.1.foldl max 0 + 2) ^ (26 * D * (raw.1.foldl max 0 + 3))) *
          ((encRawUniform raw).length + 1) ^ (26 * D) := fun raw =>
    (hbound_sharp raw).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_right _ _) 2)))))
  refine ⟨⟨C, 26 * D, hO.mono_le hbound_d hbound_d⟩,
    (hO.mono_le hbound_fpt hbound_fpt).computableInFPTTime
      (F := fun k => C * (k + 2) ^ (26 * D * (k + 3))) (c := 26 * D),
    fun I => ?_⟩
  unfold solveRawUniform
  have hpMax : (I.toRaw.1.foldl max 0) = I.pMax := by
    rw [I.toRaw_eq, I.pMax_eq]; exact listOfFn_foldl_max_eq_sup I.p
  have hds_len : (rawDistinctSizes I.toRaw.1).length = I.numDistinct := by
    rw [I.toRaw_eq]
    obtain ⟨hnd, hmem⟩ := rawDistinctSizes_spec (List.ofFn I.p)
    have hto : (rawDistinctSizes (List.ofFn I.p)).toFinset = I.distinctSizes := by
      ext v; rw [List.mem_toFinset, hmem, I.mem_distinctSizes]; exact List.mem_ofFn
    rw [← I.card_distinctSizes, ← hto, List.toFinset_card_of_nodup hnd]
  have hm_len : I.toRaw.2.length = I.m := by rw [I.toRaw_eq]; simp
  rw [hpMax, hds_len, hm_len]
  obtain ⟨hcfg, hW, hT⟩ := schedPadExp_bounds (m := I.m) I.numDistinct_le_pMax
  exact solveRawUniformPad_spec I hcfg hW hT

end Papers.arxiv_2501_04859
