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

public import Papers.arxiv_2510_01953.PrimeDistinguishing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Program-Uniform Distinguishing Complexity and Theorem 2 (Algorithmic Utility)

This module builds on `PrimeDistinguishing.lean` to formalize:
1. The program-uniform Buhrman–Fortnow (1997) Lemma (`lem:set-chi`) in both the classical
   (`CDTimeBounded_le_two_mul_log_card_add_program`) and quantum
   (`QCDTimeBounded_le_two_mul_log_card_add_program`) settings.
2. **Theorem 2 (`thm:usefulness`)**, classical (`classical_usefulness`) and quantum
   (`quantum_usefulness`), establishing
   $$|S^{\le |x|}| \ge \frac{2^{d/2 - c}}{(|x| + 2)^{c'}},$$
   together with an explicit counterexample (`usefulness_literal_subtraction_false`) refuting the
   paper's literal subtraction typo `- O(n^{c'})`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

private theorem evalInTime_mono {P : List Bool} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ n, t₁ n ≤ t₂ n) {y : List Bool} {b : Bool}
    (heval : evalInTime P t₁ y = some b) : evalInTime P t₂ y = some b := by
  rw [evalInTime_eq] at heval ⊢
  cases hrun : condUniversalTMRunFor P y (t₁ y.length) with
  | none => simp [hrun] at heval
  | some out =>
    rw [hrun] at heval
    have hout : out ∈ condUniversalTMRunFor P y (t₂ y.length) :=
      condUniversalTMRunFor_mono P y (h y.length) hrun
    rw [hout]
    exact heval

theorem CDTimeBounded_anti_time {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    CDTimeBounded t₂ x ≤ CDTimeBounded t₁ x := by
  by_cases htop : CDTimeBounded t₁ x = ⊤
  · simp [htop]
  · lift CDTimeBounded t₁ x to ℕ using htop with k hk
    obtain ⟨P, hlen, hx, hy⟩ := CDTimeBounded_le_natCast_iff.mp hk.ge
    exact CDTimeBounded_le_natCast_iff.mpr
      ⟨P, hlen, evalInTime_mono h hx, fun y hyx => evalInTime_mono h (hy y hyx)⟩

theorem QCDTimeBounded_anti_time {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) (x : List Bool) :
    QCDTimeBounded t₂ x ≤ QCDTimeBounded t₁ x := by
  by_cases htop : QCDTimeBounded t₁ x = ⊤
  · simp [htop]
  · lift QCDTimeBounded t₁ x to ℕ using htop with k hk
    obtain ⟨P, ε, hlen, hε, hspec⟩ := QCDTimeBounded_le_natCast_iff.mp hk.ge
    refine QCDTimeBounded_le_natCast_iff.mpr ⟨P, ε, hlen, hε, fun y => ?_⟩
    obtain ⟨U, ⟨out, hout, hdec, hwf⟩, h1, h2⟩ := hspec y
    exact ⟨U, ⟨out, condUniversalTMRunFor_mono P y (h y.length) hout, hdec, hwf⟩, h1, h2⟩

private def bfPostFn (q : Bool × (List ℕ × Bool)) : List Bool :=
  if q.1 && q.2.2 && ((q.2.1.map (· != 0) == [true]) || (q.2.1.map (· != 0) == [false])) then
    [true]
  else [false]

private theorem bfPostFn_poly :
    ComputableInPolyTime bfPostFn (encPair encBool Universal.eOut) encBits := by
  have hnz_poly : ComputableInPolyTime (fun n : ℕ => n != 0) encUnary encBool := by
    have hbeq := ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary)
      ComputableInPolyTime.id' (.const 0)
    rw [show (fun n : ℕ => n != 0) = fun n : ℕ => !decide (n = 0) from
      funext fun n => by cases n <;> rfl]
    exact ComputableInPolyTime.bool_not.comp hbeq
  have hmap_poly : ComputableInPolyTime (fun l : List ℕ => l.map (· != 0))
      (encList encUnary) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.id' (encIn := encList encUnary))
        (hnz_poly.comp (ComputableInPolyTime.snd (encList encUnary) encUnary)))
  let encQ := encPair encBool Universal.eOut
  have hq1 : ComputableInPolyTime (fun q : Bool × (List ℕ × Bool) => q.1) encQ encBool :=
    ComputableInPolyTime.fst encBool Universal.eOut
  have hq2 : ComputableInPolyTime (fun q : Bool × (List ℕ × Bool) => q.2)
      encQ Universal.eOut :=
    ComputableInPolyTime.snd encBool Universal.eOut
  have hq21 : ComputableInPolyTime (fun q : Bool × (List ℕ × Bool) => q.2.1)
      encQ (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encBool).comp hq2
  have hq22 : ComputableInPolyTime (fun q : Bool × (List ℕ × Bool) => q.2.2)
      encQ encBool :=
    (ComputableInPolyTime.snd (encList encUnary) encBool).comp hq2
  have hlist_eq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  have ht1 : ComputableInPolyTime
      (fun q : Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [true]) encQ encBool := by
    rw [show (fun q : Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [true]) =
      fun q => decide (q.2.1.map (· != 0) = [true]) from funext fun q => hlist_eq _ _]
    exact (hmap_poly.comp hq21).decide_eq' (.const [true])
  have hf1 : ComputableInPolyTime
      (fun q : Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [false]) encQ encBool := by
    rw [show (fun q : Bool × (List ℕ × Bool) => q.2.1.map (· != 0) == [false]) =
      fun q => decide (q.2.1.map (· != 0) = [false]) from funext fun q => hlist_eq _ _]
    exact (hmap_poly.comp hq21).decide_eq' (.const [false])
  have hor : ComputableInPolyTime
      (fun q : Bool × (List ℕ × Bool) =>
        (q.2.1.map (· != 0) == [true]) || (q.2.1.map (· != 0) == [false])) encQ encBool :=
    ComputableInPolyTime.bool_or.comp (ht1.prod hf1)
  have hand1 : ComputableInPolyTime
      (fun q : Bool × (List ℕ × Bool) => q.1 && q.2.2) encQ encBool :=
    ComputableInPolyTime.bool_and.comp (hq1.prod hq22)
  have hand : ComputableInPolyTime
      (fun q : Bool × (List ℕ × Bool) =>
        q.1 && q.2.2 && ((q.2.1.map (· != 0) == [true]) || (q.2.1.map (· != 0) == [false])))
      encQ encBool :=
    ComputableInPolyTime.bool_and.comp (hand1.prod hor)
  exact ComputableInPolyTime.ite' hand (.const [true]) (.const [false])

private noncomputable def bfMaxC (B_P D1 D3 c_arg c_both c_all : ℕ) : ℕ :=
  let B0 := 2 * (19 + B_P + 104) + 8
  let C_arg := 2 * B0 ^ D1 + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 + B0 ^ D1 + C_arg + C_univ + 1)
  c_all * ((B0 + B0 ^ D1 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) + 1

private noncomputable def bfMaxD (D1 D3 : ℕ) : ℕ :=
  ((D1 + 1) * 6 + 2) * (D3 + 1)

private lemma bf_tm_arith
    (B_P D1 D3 c_arg c_both c_all n ty w0_len y_len W ein_len DL LM outP : ℕ)
    (hy_t : y_len + 1 ≤ ty)
    (hw0_lin : w0_len ≤ 19 * n + B_P + 104)
    (hW_le : W ≤ 2 * (w0_len + y_len) + 4)
    (hein_le : ein_len ≤ c_arg * (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) + 1))
    (hdesc_le : DL ≤ ein_len)
    (hlmax : LM ≤ 1)
    (hout_le : outP ≤ c_both * ((W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) +
      (ein_len + (DL + LM + 2) ^ 6 * ((ty + 1) * (Nat.log 2 (ty + 1) + 1)))) + 1)) :
    c_all * ((((W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) +
      (ein_len + (DL + LM + 2) ^ 6 * ((ty + 1) * (Nat.log 2 (ty + 1) + 1))))) +
      (outP + 1) ^ D3) + 1) ≤
      bfMaxC B_P D1 D3 c_arg c_both c_all * (ty + n + 1) ^ bfMaxD D1 D3 := by
  let D12 := D1 + 1
  let B0 := 2 * (19 + B_P + 104) + 8
  let C_arg := 2 * B0 ^ D1 + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 + B0 ^ D1 + C_arg + C_univ + 1)
  let D_max := bfMaxD D1 D3
  let C_max := bfMaxC B_P D1 D3 c_arg c_both c_all
  let N := ty + n + 1
  let Targ := (W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))
  let LG := (ty + 1) * (Nat.log 2 (ty + 1) + 1)
  let Uterm := ein_len + (DL + LM + 2) ^ 6 * LG
  have hN_pos : 1 ≤ N := by omega
  have hwy_len : W + 1 ≤ B0 * N := by
    have h1 : w0_len ≤ (19 + B_P + 104) * N := by
      have : n ≤ N := by omega
      have hmul : 19 * n ≤ (19 + B_P + 104) * n := Nat.mul_le_mul_right n (by omega)
      calc w0_len ≤ 19 * n + (19 + B_P + 104) := by omega
        _ ≤ (19 + B_P + 104) * n + (19 + B_P + 104) := Nat.add_le_add_right hmul _
        _ = (19 + B_P + 104) * (n + 1) := by ring
        _ ≤ (19 + B_P + 104) * N := Nat.mul_le_mul_left _ (by omega)
    have h2 : y_len ≤ N := by omega
    calc W + 1 ≤ 2 * (w0_len + y_len) + 5 := by omega
      _ ≤ 2 * ((19 + B_P + 104) * N + N) + 5 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 5
      _ = (2 * (19 + B_P + 104) + 2) * N + 5 := by ring
      _ ≤ (2 * (19 + B_P + 104) + 2) * N + 6 * N := by omega
      _ = B0 * N := by dsimp [B0]; ring
  have hp1 : (W + 1) ^ D1 ≤ B0 ^ D1 * N ^ D12 := by
    refine (Nat.pow_le_pow_left hwy_len D1).trans ?_
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos (by omega))
  have hTarg_le : Targ ≤ C_arg * N ^ D12 := by
    have hp3 : W + ty ≤ (B0 + 1) * N ^ D12 := by
      have hN_le : N ≤ N ^ D12 := Nat.le_self_pow (by omega) N
      have hty : ty ≤ N := by omega
      have hW_N : W ≤ B0 * N := by omega
      have hsum : W + ty ≤ (B0 + 1) * N := by
        calc W + ty ≤ B0 * N + N := Nat.add_le_add hW_N hty
          _ = (B0 + 1) * N := by ring
      exact hsum.trans (Nat.mul_le_mul_left (B0 + 1) hN_le)
    calc Targ = (W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty)) := rfl
      _ ≤ B0 ^ D1 * N ^ D12 + (B0 ^ D1 * N ^ D12 + (B0 + 1) * N ^ D12) :=
          Nat.add_le_add hp1 (Nat.add_le_add hp1 hp3)
      _ = C_arg * N ^ D12 := by dsimp [C_arg]; ring
  have hein_N : ein_len ≤ C_in * N ^ D12 := by
    have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
    have h2 : Targ + 1 ≤ (C_arg + 1) * N ^ D12 := by
      calc Targ + 1 ≤ C_arg * N ^ D12 + N ^ D12 := Nat.add_le_add hTarg_le h1N
        _ = (C_arg + 1) * N ^ D12 := by ring
    exact hein_le.trans ((Nat.mul_le_mul_left c_arg h2).trans_eq (by dsimp [C_in]; ring))
  have hdl_N : DL ≤ C_in * N ^ D12 := hdesc_le.trans hein_N
  have hlog_le : LG ≤ N ^ 2 := by
    have h1 : Nat.log 2 (ty + 1) < ty + 1 := Nat.log_lt_self 2 (by omega)
    have h2 : Nat.log 2 (ty + 1) + 1 ≤ N := by omega
    have h3 : ty + 1 ≤ N := by omega
    exact Nat.mul_le_mul h3 h2 |>.trans_eq (sq N).symm
  have huniv_term : Uterm ≤ C_univ * N ^ (D12 * 6 + 2) := by
    have hbase : DL + LM + 2 ≤ (C_in + 3) * N ^ D12 := by
      have h1N : 1 ≤ N ^ D12 := Nat.one_le_pow _ _ hN_pos
      have h3N : 3 ≤ 3 * N ^ D12 := Nat.le_mul_of_pos_right 3 h1N
      calc DL + LM + 2 ≤ C_in * N ^ D12 + 3 := by omega
        _ ≤ C_in * N ^ D12 + 3 * N ^ D12 := Nat.add_le_add_left h3N _
        _ = (C_in + 3) * N ^ D12 := by ring
    have hpow6 : (DL + LM + 2) ^ 6 ≤ (C_in + 3) ^ 6 * N ^ (D12 * 6) := by
      refine (Nat.pow_le_pow_left hbase 6).trans ?_
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hmul := Nat.mul_le_mul hpow6 hlog_le
    have hpow_eq : N ^ (D12 * 6) * N ^ 2 = N ^ (D12 * 6 + 2) := by rw [← Nat.pow_add]
    have hein2 : ein_len ≤ C_in * N ^ (D12 * 6 + 2) :=
      hein_N.trans (Nat.mul_le_mul_left C_in (Nat.pow_le_pow_right hN_pos (by omega)))
    calc Uterm ≤ C_in * N ^ (D12 * 6 + 2) + ((C_in + 3) ^ 6 * N ^ (D12 * 6)) * N ^ 2 :=
            Nat.add_le_add hein2 hmul
      _ = (C_in + (C_in + 3) ^ 6) * N ^ (D12 * 6 + 2) := by
            rw [Nat.mul_assoc ((C_in + 3) ^ 6), hpow_eq, ← Nat.add_mul]
      _ ≤ C_univ * N ^ (D12 * 6 + 2) :=
            Nat.mul_le_mul_right _ (by dsimp [C_univ]; omega)
  have hpre_all' : (W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) + Uterm) ≤
      (B0 + B0 ^ D1 + C_arg + C_univ) * N ^ (D12 * 6 + 2) := by
    have hwy2 : (W + 1) ^ D1 ≤ B0 ^ D1 * N ^ (D12 * 6 + 2) :=
      hp1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos (by omega)))
    have hTarg2 : Targ ≤ C_arg * N ^ (D12 * 6 + 2) :=
      hTarg_le.trans (Nat.mul_le_mul_left C_arg (Nat.pow_le_pow_right hN_pos (by omega)))
    have h_sum := (Nat.add_le_add hwy2 (Nat.add_le_add hTarg2 huniv_term)).trans_eq
      (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_assoc])
    have h_sum' : (W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) + Uterm) ≤
        (B0 ^ D1 + C_arg + C_univ) * N ^ (D12 * 6 + 2) := by
      simpa only [Targ, Nat.add_assoc] using h_sum
    exact h_sum'.trans (Nat.mul_le_mul_right _ (by omega))
  have hboth_le : outP + 1 ≤ (C_both + 1) * N ^ (D12 * 6 + 2) := by
    have h1N : 1 ≤ N ^ (D12 * 6 + 2) := Nat.one_le_pow _ _ hN_pos
    have hsum : (W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) + Uterm) + 1 ≤
        (B0 + B0 ^ D1 + C_arg + C_univ + 1) * N ^ (D12 * 6 + 2) :=
      (Nat.add_le_add hpre_all' h1N).trans_eq
        ((Nat.add_mul (B0 + B0 ^ D1 + C_arg + C_univ) 1 _).trans
          (congrArg _ (Nat.one_mul _))).symm
    dsimp only [Uterm, LG] at hsum
    have h2' : outP ≤ C_both * N ^ (D12 * 6 + 2) :=
      (hout_le.trans (Nat.mul_le_mul_left c_both hsum)).trans_eq
        (by dsimp only [C_both]; rw [Nat.mul_assoc])
    exact (Nat.add_le_add h2' h1N).trans_eq
      ((Nat.add_mul C_both 1 _).trans (congrArg _ (Nat.one_mul _))).symm
  have hpost_pow : (outP + 1) ^ D3 ≤ (C_both + 1) ^ D3 * N ^ D_max := by
    refine (Nat.pow_le_pow_left hboth_le D3).trans ?_
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hN_pos (Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)))
  have hD_le : D12 * 6 + 2 ≤ D_max := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hpre_Dmax := hpre_all'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos hD_le))
  have h1N : 1 ≤ N ^ D_max := Nat.one_le_pow _ _ hN_pos
  have hsum2 : ((W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + ty))) + Uterm)) +
      (outP + 1) ^ D3 + 1 ≤
      ((B0 + B0 ^ D1 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
    have hcalc : (B0 + B0 ^ D1 + C_arg + C_univ) * N ^ D_max +
        (C_both + 1) ^ D3 * N ^ D_max + 1 ≤
        ((B0 + B0 ^ D1 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
      calc _ ≤ (B0 + B0 ^ D1 + C_arg + C_univ) * N ^ D_max +
            (C_both + 1) ^ D3 * N ^ D_max + N ^ D_max := Nat.add_le_add_left h1N _
        _ = ((B0 + B0 ^ D1 + C_arg + C_univ) + (C_both + 1) ^ D3) * N ^ D_max + N ^ D_max := by
            rw [← Nat.add_mul]
        _ = ((B0 + B0 ^ D1 + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ D_max := by
            rw [Nat.add_mul _ 1, Nat.one_mul]
    exact (Nat.add_le_add (Nat.add_le_add hpre_Dmax hpost_pow) le_rfl).trans hcalc
  dsimp only [Uterm, LG] at hsum2
  refine (Nat.mul_le_mul_left c_all hsum2).trans ?_
  dsimp only [C_max, bfMaxC, bfMaxD, D_max]
  calc c_all * ((B0 + B0 ^ D1 + C_arg + C_univ + (C_both + 1) ^ D3 + 1) *
          N ^ (((D1 + 1) * 6 + 2) * (D3 + 1)))
      = (c_all * (B0 + B0 ^ D1 + C_arg + C_univ + (C_both + 1) ^ D3 + 1)) *
          N ^ (((D1 + 1) * 6 + 2) * (D3 + 1)) := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem bf_pre_poly :
    ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        ((progPrimeDecode wy.1 wy.2).1,
          (Universal.decodeDesc
            (unframe (condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2)),
            (dropFrame (condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2)).map eBit)))
      (encPair encBits encBits)
      (encPair encBool (encPair Universal.eDesc (encList encUnary))) := by
  obtain ⟨dd, ed, hdeg_d⟩ := Universal.exists_computableInDegree_decodeDesc
  let encWY := encPair encBits encBits
  have hdec_pp :
      ComputableInPolyTime (fun wy : List Bool × List Bool => progPrimeDecode wy.1 wy.2)
        encWY (encPair encBool encBits) := computableInPolyTime_progPrimeDecode
  have hchk_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool => (progPrimeDecode wy.1 wy.2).1) encWY encBool :=
    (ComputableInPolyTime.fst encBool encBits).comp hdec_pp
  have hprog_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool => (progPrimeDecode wy.1 wy.2).2) encWY encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp hdec_pp
  have hcond_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2) encWY encBits := by
    have huf : ComputableInPolyTime
        (fun wy : List Bool × List Bool => unframe (progPrimeDecode wy.1 wy.2).2)
        encWY encBits := ComputableInPolyTime.unframe.comp hprog_poly
    have hdf : ComputableInPolyTime
        (fun wy : List Bool × List Bool => dropFrame (progPrimeDecode wy.1 wy.2).2)
        encWY encBits := ComputableInPolyTime.dropFrame.comp hprog_poly
    have hfr : ComputableInPolyTime
        (fun wy : List Bool × List Bool => frame (unframe (progPrimeDecode wy.1 wy.2).2))
        encWY encBits := ComputableInPolyTime.frame.comp huf
    have hpr : ComputableInPolyTime
        (fun wy : List Bool × List Bool =>
          encPair encBits encBits (dropFrame (progPrimeDecode wy.1 wy.2).2, wy.2))
        encWY encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (hdf.prod (ComputableInPolyTime.snd encBits encBits))
    simpa only [condUniversalTMProgram] using hfr.bitsAppend hpr
  have hdesc_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        Universal.decodeDesc (unframe (condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2)))
      encWY Universal.eDesc :=
    hdeg_d.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hcond_poly)
  have hebit_poly : ComputableInPolyTime (⇑eBit) encBool encUnary := by
    rw [show ⇑eBit = fun b : Bool => if b then 1 else 0 from funext fun b => by cases b <;> rfl]
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.id' (encIn := encBool))
      (.const (1 : ℕ)) (.const (0 : ℕ))
  have hdrop_list : ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        dropFrame (condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2))
      encWY (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.dropFrame.comp hcond_poly)
  have hinp_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        (dropFrame (condUniversalTMProgram (progPrimeDecode wy.1 wy.2).2 wy.2)).map eBit)
      encWY (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hdrop_list
      (hebit_poly.comp (ComputableInPolyTime.snd encWY encBool))
  exact hchk_poly.prod (hdesc_poly.prod hinp_poly)

private theorem bf_classical_sim_exists {t : ℕ → ℕ} (htc : TimeConstructible t)
    (ht : ∀ m, m + 1 ≤ t m) (B_P : ℕ) :
    ∃ c_hdr C_max D_max : ℕ, ∀ (P w0 : List Bool) (n p r : ℕ),
      w0.length ≤ 19 * n + B_P + 104 →
      (∀ y, progPrimeDecode w0 y = (decide (y.length ≤ n) && decide (codeNat y % p = r), P)) →
      ∃ Q : List Bool, Q.length ≤ c_hdr + w0.length ∧
        ∀ y : List Bool,
          evalInTime Q (fun m => C_max * (t m + n + 1) ^ D_max) y =
            some (decide (y.length ≤ n) && decide (codeNat y % p = r) &&
              (evalInTime P t y).isSome) := by
  obtain ⟨D1, h_pre⟩ := uComputableInO_of_polyTime bf_pre_poly
  have h_chk := ComputableInO.fst' h_pre
  have h_di := ComputableInO.snd' h_pre
  have h_d := ComputableInO.fst' h_di
  have h_inp := ComputableInO.snd' h_di
  have h_t := htc.computableInO.comp (ComputableInO.snd encBits encBits)
  dsimp only [Function.comp_def] at h_chk h_d h_inp h_t
  have h_arg := h_d.prod (h_inp.prod h_t)
  have h_univ := Universal.computableInO_universal_nlogn.comp h_arg
  have h_both := h_chk.prod h_univ
  obtain ⟨D3, h_post⟩ := uComputableInO_of_polyTime bfPostFn_poly
  have h_all := h_post.comp h_both
  obtain ⟨c_all, ⟨k_tm, State, _, tm, htm⟩, -⟩ := h_all
  obtain ⟨c_arg, -, harg_len⟩ := h_arg
  obtain ⟨c_both, -, hboth_len⟩ := h_both
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := uCondHdr tm
  refine ⟨hdr.length, bfMaxC B_P D1 D3 c_arg c_both c_all, bfMaxD D1 D3,
    fun P w0 n p r hw0_lin hdec => ?_⟩
  refine ⟨hdr ++ w0, by simp [List.length_append], fun y => ?_⟩
  have hdec_y := hdec y
  have hprog_y : (progPrimeDecode w0 y).2 = P := congrArg Prod.snd hdec_y
  have hchk_y : (progPrimeDecode w0 y).1 =
      (decide (y.length ≤ n) && decide (codeNat y % p = r)) := congrArg Prod.fst hdec_y
  obtain ⟨hc_out, hc_time, hc_space⟩ := htm (w0, y)
  have hein_le := harg_len (w0, y)
  have hboth_le := hboth_len (w0, y)
  dsimp only [Function.comp_def] at hc_out hc_time hein_le hboth_le
  rw [hprog_y] at hc_out hc_time hein_le hboth_le
  let W := (encPair encBits encBits (w0, y)).length
  let decPy := Universal.decodeDesc (unframe (condUniversalTMProgram P y))
  let inpPy := (dropFrame (condUniversalTMProgram P y)).map eBit
  let ein_len := (Universal.eIn (decPy, inpPy, t y.length)).length
  let DL := Universal.descLen decPy
  let LM := listMax id inpPy
  let outP := (encPair encBool Universal.eOut
    ((progPrimeDecode w0 y).1, Universal.universal (decPy, inpPy, t y.length))).length
  have hW_le : W ≤ 2 * (w0.length + y.length) + 4 := by
    simp only [W, encPair_apply, encBits_apply, List.length_append, length_frame]
    omega
  have hdesc_le : DL ≤ ein_len := by
    simp only [DL, ein_len, Universal.descLen, length_encPair]
    omega
  have hlmax : LM ≤ 1 := by
    refine listMax_le fun m hm => ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    cases b <;> decide
  have htime_bound :
      c_all * ((((W + 1) ^ D1 + (((W + 1) ^ D1 + ((W + 1) ^ D1 + (W + t y.length))) +
        (ein_len + (DL + LM + 2) ^ 6 *
          ((t y.length + 1) * (Nat.log 2 (t y.length + 1) + 1))))) +
        (outP + 1) ^ D3) + 1) ≤
        bfMaxC B_P D1 D3 c_arg c_both c_all * (t y.length + n + 1) ^ bfMaxD D1 D3 :=
    bf_tm_arith B_P D1 D3 c_arg c_both c_all n (t y.length) w0.length y.length
      W ein_len DL LM outP (ht y.length) hw0_lin hW_le hein_le hdesc_le hlmax hboth_le
  have heq_out :
      bfPostFn ((progPrimeDecode w0 y).1, Universal.universal (decPy, inpPy, t y.length)) =
        [decide (y.length ≤ n) && decide (codeNat y % p = r) && (evalInTime P t y).isSome] := by
    dsimp only [bfPostFn, Universal.universal]
    rw [hchk_y]
    cases hchk : decide (y.length ≤ n) && decide (codeNat y % p = r)
    · simp
    · rw [evalInTime_eq]
      unfold condUniversalTMRunFor universalTMRunFor Universal.Desc.runFor
      dsimp only [decPy, inpPy]
      cases hsim : Universal.simulate decPy inpPy (t y.length) with
      | mk out halted =>
        cases halted
        · simp
        · rcases out with _ | ⟨a, _ | ⟨b, l⟩⟩
          · simp
          · by_cases ha : a = 0
            · simp [ha]
            · simp [bne_iff_ne.mpr ha]
          · simp
  rw [heq_out] at hc_out
  have hcy : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
      (encBits [decide (y.length ≤ n) && decide (codeNat y % p = r) &&
        (evalInTime P t y).isSome])
      (bfMaxC B_P D1 D3 c_arg c_both c_all * (t y.length + n + 1) ^ bfMaxD D1 D3) _ :=
    ⟨hc_out, hc_time.mono htime_bound, hc_space⟩
  have hmem : [decide (y.length ≤ n) && decide (codeNat y % p = r) &&
      (evalInTime P t y).isSome] ∈
      tm.runFor (encPair encBits encBits (w0, y))
        (bfMaxC B_P D1 D3 c_arg c_both c_all * (t y.length + n + 1) ^ bfMaxD D1 D3) := by
    have hrun := (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hcy.runFrom_of_le le_rfl)
    simpa [encBits_apply] using hrun
  rw [evalInTime_eq, condUniversalTMRunFor_uCondHdr, Option.mem_def.mp hmem]
  cases decide (y.length ≤ n) && decide (codeNat y % p = r) && (evalInTime P t y).isSome <;> rfl

/-- Program-uniform Buhrman–Fortnow (1997) Lemma: for any time-constructible bound `t` with
`∀ m, m + 1 ≤ t m` and program length offset `B_P`, there exist `C, d` (depending on `t` and `B_P`)
and a constant `c` such that any classical program `P` of length `≤ n + B_P` solving at least `x`
among `S ⊆ {y | |y| ≤ n}` yields
`CD^{t'}(x) ≤ 2 * log₂ |S| + c * (log₂ (n + 2) + 1) + |P|`. -/
theorem CDTimeBounded_le_two_mul_log_card_add_program {t : ℕ → ℕ} (htc : TimeConstructible t)
    (ht : ∀ m, m + 1 ≤ t m) (B_P : ℕ) :
    ∃ c C d : ℕ, ∀ (P : List Bool) (n : ℕ) (S : Finset (List Bool)),
      P.length ≤ n + B_P →
      (∀ y ∈ S, y.length ≤ n) →
      (∀ y, y.length ≤ n → (evalInTime P t y).isSome = true → y ∈ S) →
      ∀ x ∈ S, x.length ≤ n → (evalInTime P t x).isSome = true →
        CDTimeBounded (fun m => C * (t m + n + 1) ^ d) x ≤
          2 * Nat.log 2 S.card + c * (Nat.log 2 (n + 2) + 1) + P.length := by
  obtain ⟨c_hdr, C_max, D_max, hsim⟩ := bf_classical_sim_exists htc ht B_P
  refine ⟨c_hdr + 90, C_max, D_max, fun P n S hPlen hS hSmem x hxS hxn hx_eval => ?_⟩
  obtain ⟨p, r, _, hrp, hp_le, hr_eq, hdist⟩ := exists_distinguishing_prime_pair hS hxS
  let w0 := encProgPrimeData n p r P
  have hw0_len : w0.length ≤
      2 * Nat.log 2 S.card + 16 * (Nat.log 2 (n + 2) + 1) + 70 + P.length :=
    length_encProgPrimeData_le hS ⟨x, hxS⟩ hrp hp_le P
  have hS_card : S.card ≤ 2 ^ (n + 1) := card_le_two_pow_of_length_le hS
  have hw0_lin : w0.length ≤ 19 * n + B_P + 104 := by
    have hlogS : Nat.log 2 S.card ≤ n + 1 :=
      (Nat.log_mono_right hS_card).trans_eq (Nat.log_pow one_lt_two _)
    have hlogn : Nat.log 2 (n + 2) ≤ n + 1 := by
      have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
      omega
    omega
  obtain ⟨Q, hQlen, hQeval⟩ := hsim P w0 n p r hw0_lin (progPrimeDecode_enc n p r P)
  refine (CDTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, ?_, ?_⟩).trans ?_
  · have h := hQeval x
    simpa [hxn, hr_eq, hx_eval] using h
  · intro y hyx
    have h := hQeval y
    cases hyn : decide (y.length ≤ n)
    · simpa [hyn] using h
    · cases hmod : decide (codeNat y % p = r)
      · simpa [hyn, hmod] using h
      · have hy_n : y.length ≤ n := of_decide_eq_true hyn
        have hy_mod : codeNat y % p = r := of_decide_eq_true hmod
        have hy_notS : y ∉ S := fun hS_y => hdist y hS_y hyx hy_mod
        have hy_none : (evalInTime P t y).isSome = false := by
          cases his : (evalInTime P t y).isSome
          · rfl
          · exact absurd (hSmem y hy_n his) hy_notS
        simpa [hyn, hmod, hy_none] using h
  · have h1 : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
    have h74 : 70 ≤ 74 * (Nat.log 2 (n + 2) + 1) :=
      (by omega : 70 ≤ 74).trans (Nat.le_mul_of_pos_right 74 h1)
    have hQ : Q.length ≤
        2 * Nat.log 2 S.card + (c_hdr + 90) * (Nat.log 2 (n + 2) + 1) + P.length := by
      calc Q.length ≤ c_hdr + w0.length := hQlen
        _ ≤ c_hdr * (Nat.log 2 (n + 2) + 1) + w0.length :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right c_hdr h1) _
        _ ≤ c_hdr * (Nat.log 2 (n + 2) + 1) +
            (2 * Nat.log 2 S.card + 16 * (Nat.log 2 (n + 2) + 1) + 70 + P.length) :=
            Nat.add_le_add_left hw0_len _
        _ ≤ c_hdr * (Nat.log 2 (n + 2) + 1) +
            (2 * Nat.log 2 S.card + 16 * (Nat.log 2 (n + 2) + 1) +
              74 * (Nat.log 2 (n + 2) + 1) + P.length) := by
            omega
        _ = 2 * Nat.log 2 S.card + (c_hdr + 90) * (Nat.log 2 (n + 2) + 1) + P.length := by ring
    exact_mod_cast hQ

/-- **Theorem 2 (`thm:usefulness`, classical part)**: For any time-constructible bound `t` with
`∀ m, m + 1 ≤ t m`, there exist `c c' C D : ℕ` such that for any language `L`, instance `x`,
`L`-consistent program `P` solving `x` in time `t` (`P.length + d ≤ CD^{t'}(x)`), the bounded
solved set `S^{\le |x|} = \{y \mid |y| \le |x| \land P(y) \ne \bot\}` satisfies
`|S^{\le |x|}| \ge 2^{d/2 - c} / (|x| + 2)^{c'}`. -/
theorem classical_usefulness {t : ℕ → ℕ} (htc : TimeConstructible t) (ht : ∀ m, m + 1 ≤ t m) :
    ∃ c c' C D : ℕ, ∀ (L : Set (List Bool)) (x P : List Bool) (d : ℕ),
      LConsistent L t P → (evalInTime P t x).isSome = true →
      (P.length : ℕ∞) + d ≤ CDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x →
        (2 : ℝ) ^ ((d : ℝ) / 2 - c) / ((x.length + 2 : ℝ) ^ c') ≤
          ((classicalSolvedLe P t x.length).card : ℝ) := by
  obtain ⟨c_len, C_len, d_len, hlen⟩ := CDTimeBounded_le_length_add
  obtain ⟨c_bf, C_bf, d_bf, hbf⟩ := CDTimeBounded_le_two_mul_log_card_add_program htc ht c_len
  let C := max C_len C_bf
  let D := max d_len d_bf
  let c₀ := (c_bf + 1) / 2
  refine ⟨c₀, c₀, C, D, fun L x P d _ hx_ev hd => ?_⟩
  have hCD_len : CDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x ≤ x.length + c_len := by
    refine (CDTimeBounded_anti_time (fun m => ?_) x).trans (hlen x)
    have htm : m + 1 ≤ t m := ht m
    have h1 : C_len * (m + 1 + x.length + 1) ^ d_len ≤ C * (t m + x.length + 1) ^ d_len :=
      Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by omega) d_len)
    exact h1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hP_len : P.length ≤ x.length + c_len := by
    have h1 : (P.length : ℕ∞) ≤ x.length + c_len :=
      (le_add_of_nonneg_right zero_le).trans (hd.trans hCD_len)
    exact_mod_cast h1
  have hS : ∀ y ∈ classicalSolvedLe P t x.length, y.length ≤ x.length := fun y hy =>
    (mem_classicalSolvedLe.mp hy).1
  have hSmem : ∀ y, y.length ≤ x.length → (evalInTime P t y).isSome = true →
      y ∈ classicalSolvedLe P t x.length := fun y hyn hyev =>
    mem_classicalSolvedLe.mpr ⟨hyn, hyev⟩
  have hxS : x ∈ classicalSolvedLe P t x.length := mem_classicalSolvedLe.mpr ⟨le_rfl, hx_ev⟩
  have hbf_x := hbf P x.length (classicalSolvedLe P t x.length) hP_len hS hSmem x hxS le_rfl hx_ev
  have hCD_bf : CDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x ≤
      CDTimeBounded (fun m => C_bf * (t m + x.length + 1) ^ d_bf) x := by
    refine CDTimeBounded_anti_time (fun m => ?_) x
    have h1 : C_bf * (t m + x.length + 1) ^ d_bf ≤ C * (t m + x.length + 1) ^ d_bf :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    exact h1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hsum : (P.length : ℕ∞) + d ≤
      ↑(2 * Nat.log 2 (classicalSolvedLe P t x.length).card +
        c_bf * (Nat.log 2 (x.length + 2) + 1) + P.length) :=
    hd.trans (hCD_bf.trans hbf_x)
  have hnat : d ≤ 2 * Nat.log 2 (classicalSolvedLe P t x.length).card +
      c_bf * (Nat.log 2 (x.length + 2) + 1) := by
    have hnat0 : P.length + d ≤ 2 * Nat.log 2 (classicalSolvedLe P t x.length).card +
        c_bf * (Nat.log 2 (x.length + 2) + 1) + P.length := by
      exact_mod_cast hsum
    omega
  have hc0 : c_bf ≤ 2 * c₀ := by omega
  have hnat2 : d ≤ 2 * Nat.log 2 (classicalSolvedLe P t x.length).card +
      2 * c₀ * (Nat.log 2 (x.length + 2) + 1) :=
    hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0) _)
  exact real_div_pow_le_card_of_log_ineq (Finset.Nonempty.card_pos ⟨x, hxS⟩) hnat2

private def encQPrimeS := encPair (encPair encBool (encPair encBits encBits)) encUnary
private abbrev encQPrimeOpt := encOption encQPrimeS

private def qPrimeInit (wy : List Bool × List Bool) :
    Option ((Bool × List Bool × List Bool) × ℕ) :=
  let d := progPrimeDecode wy.1 wy.2
  some ((d.1, d.2, wy.2), 0)

private noncomputable def qPrimeStep (s : Option ((Bool × List Bool × List Bool) × ℕ)) :
    Option ((Bool × List Bool × List Bool) × ℕ) :=
  match s with
  | none => none
  | some ((b, P, y), k) =>
    if !b then none
    else if k ≥ 1 ∧ (condUniversalTMRunFor P y k).isSome then none
    else some ((true, P, y), k + 1)

private noncomputable def qPrimeFin (s : Option ((Bool × List Bool × List Bool) × ℕ)) : List Bool :=
  match s with
  | none => []
  | some ((b, P, y), k) =>
    if !b then encQuantumCircuit (pointAcceptCircuit false y)
    else match condUniversalTMRunFor P y k with
      | some out => out
      | none => encQuantumCircuit (pointAcceptCircuit false y)

private theorem computableInPolyTime_qPrimeInit :
    ComputableInPolyTime qPrimeInit (encPair encBits encBits) encQPrimeOpt := by
  let encWY := encPair encBits encBits
  let encBPY := encPair encBool (encPair encBits encBits)
  let encI := encPair encBPY encUnary
  have hdec := computableInPolyTime_progPrimeDecode
  have hb : ComputableInPolyTime
      (fun wy : List Bool × List Bool => (progPrimeDecode wy.1 wy.2).1) encWY encBool :=
    (ComputableInPolyTime.fst encBool encBits).comp hdec
  have hP : ComputableInPolyTime
      (fun wy : List Bool × List Bool => (progPrimeDecode wy.1 wy.2).2) encWY encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp hdec
  have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2) encWY encBits :=
    ComputableInPolyTime.snd encBits encBits
  exact (ComputableInPolyTime.optionSome encI).comp ((hb.prod (hP.prod hy)).prod (.const (0 : ℕ)))

private theorem computableInPolyTime_qPrimeRun :
    ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ => condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2)
      (encPair (encPair encBool (encPair encBits encBits)) encUnary) (encOption encBits) := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  have ha1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1)
      encI encBPY := ComputableInPolyTime.fst encBPY encUnary
  have hpy : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2)
      encI encPY := (ComputableInPolyTime.snd encBool encPY).comp ha1
  have hP : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2.1)
      encI encBits := (ComputableInPolyTime.fst encBits encBits).comp hpy
  have hy : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2.2)
      encI encBits := (ComputableInPolyTime.snd encBits encBits).comp hpy
  have hs : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.2)
      encI encUnary := ComputableInPolyTime.snd encBPY encUnary
  convert computableInPolyTime_condUniversalTMRunFor.comp (hP.prod (hy.prod hs)) using 1; rfl

private theorem computableInPolyTime_qPrimeStep :
    ComputableInPolyTime qPrimeStep encQPrimeOpt encQPrimeOpt := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  have ha1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1)
      encI encBPY := ComputableInPolyTime.fst encBPY encUnary
  have hb : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.1)
      encI encBool := (ComputableInPolyTime.fst encBool encPY).comp ha1
  have hnotb : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => !a.1.1)
      encI encBool := ComputableInPolyTime.bool_not.comp hb
  have hk : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.2)
      encI encUnary := ComputableInPolyTime.snd encBPY encUnary
  have hk1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => decide (1 ≤ a.2))
      encI encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const (0 : ℕ)).prod hk)
  have hrun : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ =>
        (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome) encI encBool :=
    ComputableInPolyTime.optionIsSome computableInPolyTime_qPrimeRun
  have hdone : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ => decide (1 ≤ a.2) &&
        (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome) encI encBool :=
    ComputableInPolyTime.bool_and.comp (hk1.prod hrun)
  have hnext : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ => some ((true, a.1.2), a.2 + 1))
      encI encQPrimeOpt := by
    have hpy : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.1.2)
        encI encPY := (ComputableInPolyTime.snd encBool encPY).comp ha1
    have hs1 : ComputableInPolyTime (fun a : (Bool × List Bool × List Bool) × ℕ => a.2 + 1)
        encI encUnary := ComputableInPolyTime.unary_add' hk (.const 1)
    exact (ComputableInPolyTime.optionSome encI).comp
      (((ComputableInPolyTime.const true).prod hpy).prod hs1)
  have hinner : ComputableInPolyTime
      (fun a : (Bool × List Bool × List Bool) × ℕ =>
        if decide (1 ≤ a.2) && (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome then none
        else some ((true, a.1.2), a.2 + 1)) encI encQPrimeOpt :=
    ComputableInPolyTime.ite' hdone (.const none) hnext
  have hbody : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        if !p.2.1.1 then none
        else if decide (1 ≤ p.2.2) &&
          (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2).isSome then none
        else some ((true, p.2.1.2), p.2.2 + 1))
      (encPair encQPrimeOpt encI) encQPrimeOpt :=
    ComputableInPolyTime.ite' (hnotb.comp (ComputableInPolyTime.snd encQPrimeOpt encI))
      (.const none) (hinner.comp (ComputableInPolyTime.snd encQPrimeOpt encI))
  have hfn : (fun s => Option.elim s none fun a =>
      if !a.1.1 then none
      else if decide (1 ≤ a.2) && (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2).isSome then none
      else some ((true, a.1.2), a.2 + 1)) = qPrimeStep := by
    funext s
    cases s with
    | none => rfl
    | some a =>
      rcases a with ⟨⟨b, prog, y⟩, k⟩
      dsimp only [qPrimeStep]
      cases b <;> simp [Option.elim]
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const none) hbody

private theorem computableInPolyTime_qPrimeFin :
    ComputableInPolyTime qPrimeFin encQPrimeOpt encBits := by
  let encPY := encPair encBits encBits
  let encBPY := encPair encBool encPY
  let encI := encPair encBPY encUnary
  let encSI := encPair encQPrimeOpt encI
  have hSI := ComputableInPolyTime.snd encQPrimeOpt encI
  have ha1 := (ComputableInPolyTime.fst encBPY encUnary).comp hSI
  have hnotb : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) => !p.2.1.1) encSI encBool :=
    ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.fst encBool encPY).comp ha1)
  have hySI : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) => p.2.1.2.2) encSI encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBool encPY).comp ha1)
  have hrejSI : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        encQuantumCircuit (pointAcceptCircuit false p.2.1.2.2)) encSI encBits :=
    (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut := encBits) fun _ => rfl).comp
      (computableInPolyTime_pointAcceptCircuit (.const false) hySI)
  have hrunSI := computableInPolyTime_qPrimeRun.comp hSI
  have hmatch : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        Option.elim (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2)
          (encQuantumCircuit (pointAcceptCircuit false p.2.1.2.2)) id) encSI encBits :=
    ComputableInPolyTime.optionElimWithInput hrunSI hrejSI
      (ComputableInPolyTime.snd encSI encBits)
  have hbody : ComputableInPolyTime
      (fun p : Option ((Bool × List Bool × List Bool) × ℕ) ×
          ((Bool × List Bool × List Bool) × ℕ) =>
        if !p.2.1.1 then encQuantumCircuit (pointAcceptCircuit false p.2.1.2.2)
        else Option.elim (condUniversalTMRunFor p.2.1.2.1 p.2.1.2.2 p.2.2)
          (encQuantumCircuit (pointAcceptCircuit false p.2.1.2.2)) id) encSI encBits :=
    ComputableInPolyTime.ite' hnotb hrejSI hmatch
  have hfn : (fun s => Option.elim s ([] : List Bool) fun a =>
      if !a.1.1 then encQuantumCircuit (pointAcceptCircuit false a.1.2.2)
      else Option.elim (condUniversalTMRunFor a.1.2.1 a.1.2.2 a.2)
        (encQuantumCircuit (pointAcceptCircuit false a.1.2.2)) id) = qPrimeFin := by
    funext s
    cases s with
    | none => rfl
    | some a =>
      rcases a with ⟨⟨b, prog, y⟩, k⟩
      dsimp only [qPrimeFin]
      cases b
      · simp
      · cases hrun : condUniversalTMRunFor prog y k <;> simp [hrun]
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id' (.const []) hbody

private lemma qcd_step_bound_arith (B_P n ty w0_len y_len Lin : ℕ)
    (hy_t : y_len + 1 ≤ ty)
    (hw0_lin : w0_len ≤ 19 * n + B_P + 104)
    (hLin_le : Lin ≤ 2 * (w0_len + y_len) + 4) :
    let C1 := 2 * (19 + B_P + 104) + 12
    let N := ty + n + 1
    4 * w0_len + 2 * y_len + 4 * ty + 20 + Lin + 1 ≤ (3 * C1 + 25) * N := by
  intro C1 N
  have hN_pos : 1 ≤ N := by omega
  have hw0_N : w0_len ≤ (19 + B_P + 104) * N := by
    have hmul : 19 * n ≤ (19 + B_P + 104) * n := Nat.mul_le_mul_right n (by omega)
    calc w0_len ≤ 19 * n + (19 + B_P + 104) := by omega
      _ ≤ (19 + B_P + 104) * n + (19 + B_P + 104) := Nat.add_le_add_right hmul _
      _ = (19 + B_P + 104) * (n + 1) := by ring
      _ ≤ (19 + B_P + 104) * N := Nat.mul_le_mul_left _ (by omega)
  have hy_N : y_len ≤ N := by omega
  have hwy : w0_len + y_len ≤ (19 + B_P + 104 + 1) * N := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hw0_N hy_N
  have hLin_N : Lin ≤ C1 * N := by
    have h4 : 4 ≤ 10 * N := by omega
    calc Lin ≤ 2 * (w0_len + y_len) + 4 := hLin_le
      _ ≤ 2 * ((19 + B_P + 104 + 1) * N) + 10 * N := Nat.add_le_add (Nat.mul_le_mul_left 2 hwy) h4
      _ = (2 * (19 + B_P + 104) + 12) * N := by ring
  have h1 : 4 * w0_len + 2 * y_len ≤ 4 * (19 + B_P + 104) * N + 2 * N := by
    exact Nat.add_le_add (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hw0_N)
      (Nat.mul_le_mul_left 2 hy_N)
  have h2 : 4 * (19 + B_P + 104) * N + 2 * N ≤ 2 * C1 * N := by
    have h22 : 4 * (19 + B_P + 104) + 2 ≤ 2 * C1 := by dsimp [C1]; omega
    calc 4 * (19 + B_P + 104) * N + 2 * N = (4 * (19 + B_P + 104) + 2) * N := by ring
      _ ≤ (2 * C1) * N := Nat.mul_le_mul_right N h22
  have hrem : 4 * ty + 21 ≤ 25 * N := by
    have h1N : 21 ≤ 21 * N := Nat.le_mul_of_pos_right 21 hN_pos
    have h4ty : 4 * ty ≤ 4 * N := by omega
    omega
  calc 4 * w0_len + 2 * y_len + 4 * ty + 20 + Lin + 1
      = (4 * w0_len + 2 * y_len) + Lin + (4 * ty + 21) := by omega
    _ ≤ 2 * C1 * N + C1 * N + 25 * N :=
        Nat.add_le_add (Nat.add_le_add (h1.trans h2) hLin_N) hrem
    _ = (3 * C1 + 25) * N := by ring

/-- Program-uniform quantum Buhrman–Fortnow (1997) Lemma: for any quantum `L`-consistent
program `P` of length `≤ n + B_P` deciding `x` in time `t` (`∀ m, m + 1 ≤ t m`), there exist
`c, C, d` (with `C, d` depending only on `B_P`) such that
`QCD^{t'}(x) ≤ 2 * log₂ |quantumSolvedLe P t ε n| + c * (log₂ (n + 2) + 1) + |P|`. -/
theorem QCDTimeBounded_le_two_mul_log_card_add_program (B_P : ℕ) :
    ∃ c C d : ℕ, ∀ {t : ℕ → ℕ} (_ht : ∀ m, m + 1 ≤ t m)
      (L : Set (List Bool)) (P : List Bool) (ε : ℝ) (n : ℕ) (x : List Bool),
      0 < ε → P.length ≤ n + B_P → x.length ≤ n →
      QuantumLConsistent L t ε P → QuantumDecides t ε P x →
      QCDTimeBounded (fun m => C * (t m + n + 1) ^ d) x ≤
        2 * Nat.log 2 (quantumSolvedLe P t ε n).card + c * (Nat.log 2 (n + 2) + 1) + P.length := by
  obtain ⟨k_tm, State, _, tm, c0, d0, hiter, -⟩ :=
    exists_partial_iterateWhile computableInPolyTime_qPrimeInit
      computableInPolyTime_qPrimeStep computableInPolyTime_qPrimeFin
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := uCondHdr tm
  let C1 := 2 * (19 + B_P + 104) + 12
  let C_sim := c0 * (3 * C1 + 25) ^ d0 + 1
  refine ⟨hdr.length + 90, C_sim, d0 + 1,
    @fun t ht L P ε n x hε hPlen hxn hcons hdec => ?_⟩
  let S := quantumSolvedLe P t ε n
  have hS : ∀ y ∈ S, y.length ≤ n := fun y hy => (mem_quantumSolvedLe.mp hy).1
  have hxS : x ∈ S := by
    obtain ⟨Ux, hgenx, haccx⟩ := hdec
    exact mem_quantumSolvedLe.mpr ⟨hxn, Ux, hgenx, haccx⟩
  have hε_half : 1 / 2 + ε < 1 := by
    obtain ⟨Ux, hgenx, haccx⟩ := hdec
    obtain ⟨_, _, _, hwfx⟩ := hgenx
    have hsum := Ux.qubitProb_true_add_false x hwfx.1
    have hnn : 0 ≤ Ux.qubitProb x 0 false := patternProb_nonneg _ _ _ _
    linarith
  obtain ⟨p, r, _, hrp, hp_le, hr_eq, hdist⟩ := exists_distinguishing_prime_pair hS hxS
  let w0 := encProgPrimeData n p r P
  have hw0_len : w0.length ≤
      2 * Nat.log 2 S.card + 16 * (Nat.log 2 (n + 2) + 1) + 70 + P.length :=
    length_encProgPrimeData_le hS ⟨x, hxS⟩ hrp hp_le P
  have hS_card : S.card ≤ 2 ^ (n + 1) := card_le_two_pow_of_length_le hS
  have hw0_lin : w0.length ≤ 19 * n + B_P + 104 := by
    have hlogS : Nat.log 2 S.card ≤ n + 1 :=
      (Nat.log_mono_right hS_card).trans_eq (Nat.log_pow one_lt_two _)
    have hlogn : Nat.log 2 (n + 2) ≤ n + 1 := by
      have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
      omega
    omega
  have hPw0 : P.length ≤ w0.length := by
    simp only [w0, encProgPrimeData_eq, encPair_apply, encBits_apply, List.length_append]
    omega
  let Q := hdr ++ w0
  have hspec (y : List Bool) : ∃ U : QuantumCircuitDesc,
      GeneratesCircuitWithinFor Q y (C_sim * (t y.length + n + 1) ^ (d0 + 1)) U (max 1 y.length) ∧
      (y = x → 1 / 2 + ε < U.acceptProb y) ∧
      (y ≠ x → U.acceptProb y < 1 / 2 - ε) := by
    have hdec_y := progPrimeDecode_enc n p r P y
    let N := t y.length + n + 1
    let Lin := (encPair encBits encBits (w0, y)).length
    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    have hLin_le : Lin ≤ 2 * (w0.length + y.length) + 4 := by
      simp only [Lin, encPair_apply, encBits_apply, List.length_append, length_frame]
      omega
    have hl_bound : 4 * w0.length + 2 * y.length + 4 * t y.length + 20 + Lin + 1 ≤
        (3 * C1 + 25) * N :=
      qcd_step_bound_arith B_P n (t y.length) w0.length y.length Lin (ht y.length) hw0_lin hLin_le
    by_cases hcond : y.length ≤ n ∧ codeNat y % p = r
    · obtain ⟨Uy, hgen_y, h1y, h2y⟩ := hcons y
      obtain ⟨out_y, hout_y, hdec_Uy, hwf_y⟩ := hgen_y
      have ht_y_pos : 1 ≤ t y.length := by have := ht y.length; omega
      have hRy : ∃ s ≥ 1, (condUniversalTMRunFor P y s).isSome :=
        ⟨t y.length, ht_y_pos, Option.isSome_iff_exists.mpr ⟨out_y, hout_y⟩⟩
      have hfind := Nat.find_spec hRy
      have hfind_le : Nat.find hRy ≤ t y.length :=
        Nat.find_le ⟨ht_y_pos, Option.isSome_iff_exists.mpr ⟨out_y, hout_y⟩⟩
      have hfind_eq : condUniversalTMRunFor P y (Nat.find hRy) = some out_y := by
        obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfind.2
        have hout'_t : out' ∈ condUniversalTMRunFor P y (t y.length) :=
          condUniversalTMRunFor_mono P y hfind_le hout'
        have huniq := Option.some.inj (hout'_t.symm.trans hout_y)
        rw [hout', huniq]
      let r_y := Nat.find hRy
      have hstep_n : ∀ m ≤ r_y, qPrimeStep^[m] (qPrimeInit (w0, y)) = some ((true, P, y), m) := by
        intro m hm
        induction m with
        | zero =>
          dsimp only [Function.iterate_zero_apply, qPrimeInit]
          rw [hdec_y]
          simp [hcond.1, hcond.2]
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          dsimp only [qPrimeStep]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hm_lt : m < Nat.find hRy := by omega
            have hnot := Nat.find_min hRy hm_lt
            have hf : (condUniversalTMRunFor P y m).isSome = false := by
              cases hb' : (condUniversalTMRunFor P y m).isSome
              · rfl
              · exact absurd ⟨by omega, hb'⟩ hnot
            simp [hf]
      have hne_nil : ∀ m < r_y, encQPrimeOpt (qPrimeStep^[m + 1] (qPrimeInit (w0, y))) ≠ [] := by
        intro m hm
        rw [Function.iterate_succ_apply', hstep_n m (by omega)]
        dsimp only [qPrimeStep]
        by_cases hm0 : m = 0
        · subst hm0; simp [encQPrimeOpt]
        · have hm_lt : m < Nat.find hRy := by omega
          have hnot := Nat.find_min hRy hm_lt
          have hf : (condUniversalTMRunFor P y m).isSome = false := by
            cases hb' : (condUniversalTMRunFor P y m).isSome
            · rfl
            · exact absurd ⟨by omega, hb'⟩ hnot
          simp [hf, encQPrimeOpt]
      have hnil_r : encQPrimeOpt (qPrimeStep^[r_y + 1] (qPrimeInit (w0, y))) = [] := by
        rw [Function.iterate_succ_apply', hstep_n r_y le_rfl]
        dsimp only [qPrimeStep]
        simp [r_y, hfind.1, hfind.2, encQPrimeOpt]
      have hl : ∀ m ≤ r_y, (encQPrimeOpt (qPrimeStep^[m] (qPrimeInit (w0, y)))).length ≤
          4 * w0.length + 2 * y.length + 4 * t y.length + 20 := by
        intro m hm
        rw [hstep_n m hm]
        simp only [encQPrimeOpt, encQPrimeS, encOption_some, encPair_apply, encBool_apply,
          encBits_apply, encUnary_apply, length_frame, List.length_cons, List.length_nil,
          List.length_append, List.length_replicate]
        have hmr : m ≤ t y.length := hm.trans hfind_le
        omega
      have hc := hiter (w0, y) r_y _ hl hne_nil hnil_r
      rw [hstep_n r_y le_rfl] at hc
      dsimp only [qPrimeFin] at hc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      rw [show condUniversalTMRunFor P y r_y = some out_y from hfind_eq] at hc
      have htm_le : c0 * (r_y + 1) *
          (4 * w0.length + 2 * y.length + 4 * t y.length + 20 + Lin + 1) ^ d0 ≤
          C_sim * N ^ (d0 + 1) := by
        have hr_le : r_y + 1 ≤ N := by dsimp [r_y, N]; omega
        calc c0 * (r_y + 1) *
              (4 * w0.length + 2 * y.length + 4 * t y.length + 20 + Lin + 1) ^ d0 ≤
              c0 * N * ((3 * C1 + 25) ^ d0 * N ^ d0) := by
                rw [Nat.mul_assoc, Nat.mul_assoc]
                exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul hr_le
                  ((Nat.pow_le_pow_left hl_bound d0).trans_eq (Nat.mul_pow _ _ _)))
          _ = c0 * (3 * C1 + 25) ^ d0 * N ^ (d0 + 1) := by ring
          _ ≤ C_sim * N ^ (d0 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hmem : out_y ∈ condUniversalTMRunFor Q y (C_sim * N ^ (d0 + 1)) := by
        rw [condUniversalTMRunFor_uCondHdr]
        have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
            (encBits out_y) (C_sim * N ^ (d0 + 1)) _ :=
          ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
        have hmem_tm := (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
        simpa [encBits_apply] using hmem_tm
      have hwf1 : Uy.WellFormed (max 1 y.length) :=
        ⟨hwf_y.1,
          (max_le (le_trans (by decide : 1 ≤ 2) (le_max_left 2 y.length))
            (le_max_right 2 y.length)).trans hwf_y.2.1,
          hwf_y.2.2⟩
      refine ⟨Uy, ⟨out_y, hmem, hdec_Uy, hwf1⟩, ?_, ?_⟩
      · intro rfl
        have hyS : y ∈ S := hxS
        obtain ⟨Ux, hgen_x, hacc_x⟩ := (mem_quantumSolvedLe.mp hyS).2
        obtain ⟨out_x, hout_x, hdec_Ux, _⟩ := hgen_x
        have hout_eq : out_y = out_x := Option.some.inj (hout_y.symm.trans hout_x)
        have hU_eq : Uy = Ux := Option.some.inj (hdec_Uy.symm.trans (hout_eq ▸ hdec_Ux))
        rw [Uy.acceptProb_eq_qubitProb y hwf_y.1, hU_eq]
        exact hacc_x
      · intro hyx
        have hy_notS : y ∉ S := fun hyS => hdist y hyS hyx hcond.2
        have hnot_prob : ¬(1 / 2 + ε < Uy.qubitProb y 0 true) := fun hgt =>
          hy_notS (mem_quantumSolvedLe.mpr ⟨hcond.1, Uy, ⟨out_y, hout_y, hdec_Uy, hwf_y⟩, hgt⟩)
        rcases h1y with h1t | h1f
        · exact absurd h1t hnot_prob
        · rw [Uy.acceptProb_eq_qubitProb y hwf_y.1]
          have hsum := Uy.qubitProb_true_add_false y hwf_y.1
          linarith
    · have hinit_eq : qPrimeInit (w0, y) = some ((false, P, y), 0) := by
        dsimp only [qPrimeInit]
        rw [hdec_y]
        have hcond_f : (decide (y.length ≤ n) && decide (codeNat y % p = r)) = false := by
          simpa [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and] using hcond
        simp [hcond_f]
      have hne_nil : ∀ m < 0, encQPrimeOpt (qPrimeStep^[m + 1] (qPrimeInit (w0, y))) ≠ [] := by
        intro m hm; omega
      have hnil_r : encQPrimeOpt (qPrimeStep^[1] (qPrimeInit (w0, y))) = [] := by
        rw [Function.iterate_one, hinit_eq]
        rfl
      have hl : ∀ m ≤ 0, (encQPrimeOpt (qPrimeStep^[m] (qPrimeInit (w0, y)))).length ≤
          4 * w0.length + 2 * y.length + 4 * t y.length + 20 := by
        intro m hm
        obtain rfl : m = 0 := by omega
        rw [Function.iterate_zero_apply, hinit_eq]
        simp only [encQPrimeOpt, encQPrimeS, encOption_some, encPair_apply, encBool_apply,
          encBits_apply, encUnary_apply, length_frame, List.length_cons, List.length_nil,
          List.length_append, List.length_replicate]
        omega
      have hc := hiter (w0, y) 0 _ hl hne_nil hnil_r
      rw [Function.iterate_zero_apply, hinit_eq] at hc
      dsimp only [qPrimeFin] at hc
      simp only [Bool.not_false, ↓reduceIte] at hc
      have htm_le : c0 * (0 + 1) *
          (4 * w0.length + 2 * y.length + 4 * t y.length + 20 + Lin + 1) ^ d0 ≤
          C_sim * N ^ (d0 + 1) := by
        calc c0 * (0 + 1) *
              (4 * w0.length + 2 * y.length + 4 * t y.length + 20 + Lin + 1) ^ d0 ≤
              c0 * N * ((3 * C1 + 25) ^ d0 * N ^ d0) := by
                rw [Nat.mul_assoc, Nat.mul_assoc]
                exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul hN_pos
                  ((Nat.pow_le_pow_left hl_bound d0).trans_eq (Nat.mul_pow _ _ _)))
          _ = c0 * (3 * C1 + 25) ^ d0 * N ^ (d0 + 1) := by ring
          _ ≤ C_sim * N ^ (d0 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hmem : encQuantumCircuit (pointAcceptCircuit false y) ∈
          condUniversalTMRunFor Q y (C_sim * N ^ (d0 + 1)) := by
        rw [condUniversalTMRunFor_uCondHdr]
        have hc' : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
            (encBits (encQuantumCircuit (pointAcceptCircuit false y))) (C_sim * N ^ (d0 + 1)) _ :=
          ⟨hc.1, hc.2.1.mono htm_le, hc.2.2⟩
        simpa [encBits_apply] using
          (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hc'.runFrom_of_le le_rfl)
      refine ⟨pointAcceptCircuit false y,
        ⟨_, hmem, decodeQuantumCircuit?_enc _, pointAcceptCircuit_wellFormed false y⟩, ?_, ?_⟩
      · intro rfl
        exact absurd ⟨hxn, hr_eq.symm⟩ hcond
      · intro _
        simp only [pointAcceptCircuit_acceptProb, Bool.false_eq_true, ↓reduceIte]
        linarith
  refine (QCDTimeBounded_le_natCast_iff.mpr ⟨Q, ε, le_rfl, hε, hspec⟩).trans ?_
  have h1 : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
  have hQ : Q.length ≤ 2 * Nat.log 2 S.card + (hdr.length + 90) * (Nat.log 2 (n + 2) + 1) +
      P.length := by
    simp only [Q, List.length_append]
    nlinarith
  exact_mod_cast hQ

/-- **Theorem 2 (`thm:usefulness`, quantum part)**: For any time bound `t` with `∀ m, m + 1 ≤ t m`,
there exist constants `c, c', C, D` such that for any language `L`, instance `x`, quantum
`(ε)`-`L`-consistent program `P` deciding `x` in time `t` with `|P| + d ≤ QCD^{t'}(x)`, the bounded
"I know" set `quantumSolvedLe P t ε |x|` satisfies
`|S_Q^{\le |x|}| \ge 2^{d/2 - c} / (|x| + 2)^{c'}`. -/
theorem quantum_usefulness :
    ∃ c c' C D : ℕ, ∀ {t : ℕ → ℕ} (_ht : ∀ m, m + 1 ≤ t m)
      (L : Set (List Bool)) (x P : List Bool) (ε : ℝ) (d : ℕ),
      0 < ε → QuantumLConsistent L t ε P → QuantumDecides t ε P x →
      (P.length : ℕ∞) + d ≤ QCDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x →
        (2 : ℝ) ^ ((d : ℝ) / 2 - c) / ((x.length + 2 : ℝ) ^ c') ≤
          ((quantumSolvedLe P t ε x.length).card : ℝ) := by
  obtain ⟨c_len, C_len, d_len, hlen⟩ := QCDTimeBounded_le_length_add
  obtain ⟨c_bf, C_bf, d_bf, hbf⟩ := QCDTimeBounded_le_two_mul_log_card_add_program c_len
  let C := max C_len C_bf
  let D := max d_len d_bf
  let c₀ := (c_bf + 1) / 2
  refine ⟨c₀, c₀, C, D, @fun t ht L x P ε d hε hcons hdec hd => ?_⟩
  have hQCD_len : QCDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x ≤ x.length + c_len := by
    refine (QCDTimeBounded_anti_time (fun m => ?_) x).trans (hlen x)
    have htm : m + 1 ≤ t m := ht m
    have h1 : C_len * (m + x.length + 1) ^ d_len ≤ C * (t m + x.length + 1) ^ d_len :=
      Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by omega) d_len)
    exact h1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hP_len : P.length ≤ x.length + c_len := by
    have h1 : (P.length : ℕ∞) ≤ x.length + c_len :=
      (le_add_of_nonneg_right zero_le).trans (hd.trans hQCD_len)
    exact_mod_cast h1
  have hxS : x ∈ quantumSolvedLe P t ε x.length := by
    obtain ⟨Ux, hgenx, haccx⟩ := hdec
    exact mem_quantumSolvedLe.mpr ⟨le_rfl, Ux, hgenx, haccx⟩
  have hbf_x := hbf ht L P ε x.length x hε hP_len le_rfl hcons hdec
  have hQCD_bf : QCDTimeBounded (fun m => C * (t m + x.length + 1) ^ D) x ≤
      QCDTimeBounded (fun m => C_bf * (t m + x.length + 1) ^ d_bf) x := by
    refine QCDTimeBounded_anti_time (fun m => ?_) x
    have h1 : C_bf * (t m + x.length + 1) ^ d_bf ≤ C * (t m + x.length + 1) ^ d_bf :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    exact h1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hsum : (P.length : ℕ∞) + d ≤
      ↑(2 * Nat.log 2 (quantumSolvedLe P t ε x.length).card +
        c_bf * (Nat.log 2 (x.length + 2) + 1) + P.length) :=
    hd.trans (hQCD_bf.trans hbf_x)
  have hnat : d ≤ 2 * Nat.log 2 (quantumSolvedLe P t ε x.length).card +
      c_bf * (Nat.log 2 (x.length + 2) + 1) := by
    have hnat0 : P.length + d ≤ 2 * Nat.log 2 (quantumSolvedLe P t ε x.length).card +
        c_bf * (Nat.log 2 (x.length + 2) + 1) + P.length := by
      exact_mod_cast hsum
    omega
  have hc0 : c_bf ≤ 2 * c₀ := by omega
  have hnat2 : d ≤ 2 * Nat.log 2 (quantumSolvedLe P t ε x.length).card +
      2 * c₀ * (Nat.log 2 (x.length + 2) + 1) :=
    hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0) _)
  exact real_div_pow_le_card_of_log_ineq (Finset.Nonempty.card_pos ⟨x, hxS⟩) hnat2

/-- **Formalization note on Theorem 2 (`thm:usefulness`)**: The paper writes `|S| ≥ 2^{d/2 - c} -
O(n^{c'})` with subtraction instead of division `2^{d/2 - c} / (n + 2)^{c'}`. When the overhead
exponent `c'` comes from dividing by `(n + 2)^{c'}` (`log |S| ≥ d/2 - c' log(n+2) - c`), the
additive `- O(n^{c'})` bound fails on arithmetic grounds for small `|S|` relative to `2^{d/2 - c}`:
for any candidate constants `c, C₀, c'`, choosing `n = 2^{c+2}` and `k` large yields
`2^{d/2 - c} / (n + 2) ≤ 2^k` while `2^k < 2^{d/2 - c} - C₀ * n^{c'}` for `d = 2k + 2 log₂ n`. -/
theorem usefulness_literal_subtraction_false :
    ∀ c C₀ c' : ℕ, ∃ n k d : ℕ,
      d = 2 * k + 2 * (Nat.log 2 n) ∧
      (2 : ℝ) ^ ((d : ℝ) / 2 - c) / (n + 2 : ℝ) ≤ (2 ^ k : ℝ) ∧
      (2 ^ k : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2 - c) - C₀ * (n : ℝ) ^ c' := by
  intro c C₀ c'
  let n := 2 ^ (c + 2)
  have hlog : Nat.log 2 n = c + 2 := Nat.log_pow one_lt_two (c + 2)
  let M : ℕ := C₀ * n ^ c' + 1
  let k := Nat.log 2 M + 1
  let d := 2 * k + 2 * Nat.log 2 n
  refine ⟨n, k, d, rfl, ?_, ?_⟩
  · have hexp : (d : ℝ) / 2 - (c : ℝ) = (k + 2 : ℝ) := by
      have : (d : ℝ) = 2 * k + 2 * (Nat.log 2 n : ℝ) := by push_cast [d]; rfl
      rw [this, hlog]
      push_cast
      ring
    rw [hexp]
    have hpow : (2 : ℝ) ^ (k + 2 : ℝ) = (2 ^ k : ℝ) * 4 := by
      rw [show (k + 2 : ℝ) = (k : ℝ) + (2 : ℕ) by push_cast; ring, Real.rpow_add two_pos,
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    rw [hpow, div_le_iff₀ (by positivity)]
    have hn4 : (4 : ℝ) ≤ (n + 2 : ℝ) := by
      have h4 : 4 ≤ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right two_pos (by omega)
      exact_mod_cast (by omega : 4 ≤ n + 2)
    exact mul_le_mul_of_nonneg_left hn4 (by positivity)
  · have hexp : (d : ℝ) / 2 - (c : ℝ) = (k + 2 : ℝ) := by
      have : (d : ℝ) = 2 * k + 2 * (Nat.log 2 n : ℝ) := by push_cast [d]; rfl
      rw [this, hlog]
      push_cast
      ring
    rw [hexp]
    have hpow : (2 : ℝ) ^ (k + 2 : ℝ) = (2 ^ k : ℝ) * 4 := by
      rw [show (k + 2 : ℝ) = (k : ℝ) + (2 : ℕ) by push_cast; ring, Real.rpow_add two_pos,
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    rw [hpow]
    have hk_gt : (C₀ : ℝ) * (n : ℝ) ^ c' < (2 ^ k : ℝ) := by
      have hlt : M < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two M
      have hlt_r : (M : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast hlt
      push_cast [M] at hlt_r
      linarith
    have h2k_pos : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 two_pos
    linarith

end Papers.arxiv_2510_01953
