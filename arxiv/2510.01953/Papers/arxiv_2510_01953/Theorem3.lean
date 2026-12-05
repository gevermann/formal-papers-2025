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

public import Papers.arxiv_2510_01953.QueasySatResults

import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3 and Theorem 3: Infinitely Many Queasy Instances for `FAC` and `SAT`

This module derives from `QueasySatResults.lean`:
1. Closure of `TimeConstructible` under polynomial compositions around `pruningTime`.
2. **Lemma 3 (`lemma:pruning`)**: `factoring_infinitely_many_high_ic` and
   `factoring_infinitely_many_deltaIc`.
3. **Theorem 3 (`thm:infqueasy`)**: `infinitely_many_queasy_sat` assuming `FactoringHard ε` and
   `FAC ∈ BQP encFAC` (plus a `BQTIME encFAC (fun n => n ^ 3)` specialization).
4. Explicit non-vacuity witnesses on `FAC`, `SAT`, and `icTimeBounded`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Section 1: Time-Constructibility of Composed Pruning Bounds -/

private theorem nat_pow_le_const_add_two_pow_thm3 (k : ℕ) :
    ∃ U : ℕ, ∀ u : ℕ, u ^ k ≤ U ^ k + 2 ^ u := by
  obtain ⟨U, hU⟩ := nat_pow_eventually_le_two_pow k
  refine ⟨U, fun u => ?_⟩
  rcases le_or_gt U u with h | h
  · exact (hU u h).trans (Nat.le_add_left _ _)
  · exact (Nat.pow_le_pow_left h.le k).trans (Nat.le_add_right _ _)

private theorem pow_length_encNat_le_linear_thm3 (d : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, ((encNat m).length + 1) ^ d ≤ C * (m + 1) := by
  obtain ⟨U, hU⟩ := nat_pow_eventually_le_two_pow d
  refine ⟨max 4 (U ^ d), fun m => ?_⟩
  set u := (encNat m).length + 1
  rcases le_or_gt U u with h | h
  · have h2 : 2 ^ u ≤ 4 * (m + 1) := by
      have hm := two_pow_length_encNat_le m
      have hu : u = (encNat m).length + 1 := rfl
      rw [hu, Nat.pow_succ]
      omega
    exact (hU u h).trans (h2.trans (Nat.mul_le_mul_right _ (le_max_left 4 _)))
  · exact (Nat.pow_le_pow_left h.le d).trans
      ((le_max_right 4 (U ^ d)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)))

private theorem icTimeBounded_ne_top_of_ge :
    ∃ C d : ℕ, ∀ (L : Set (List Bool)) (t₀ : ℕ → ℕ) (x : List Bool) (C' d' : ℕ),
      C ≤ C' → d ≤ d' → x.length + 1 ≤ t₀ x.length →
      icTimeBounded L (fun n => C' * (t₀ n + 1) ^ d') x ≠ ⊤ := by
  obtain ⟨c1, C, d, h1⟩ := icTimeBounded_le_timeBoundedC_add_of_ge
  refine ⟨C, d, fun L t₀ x C' d' hC hd ht htop => ?_⟩
  have hbound : icTimeBounded L (fun n => C' * (t₀ n + 1) ^ d') x ≤ timeBoundedC t₀ x + c1 :=
    h1 L t₀ x C' d' hC hd ht
  have hne : timeBoundedC t₀ x ≠ ⊤ := timeBounded_ne_top (t := t₀) (x := x) ht
  have hsum : timeBoundedC t₀ x + (c1 : ℕ∞) ≠ ⊤ :=
    (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENat.natCast_lt_top c1⟩).ne
  rw [htop] at hbound
  exact hsum (top_le_iff.mp hbound)

private theorem pow_le_const_mul_two_pow_natRootFloor_self
    (a₀ b₀ D_exp : ℕ) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hab₀ : a₀ ≤ b₀) :
    ∃ C_exp : ℕ, ∀ m : ℕ, (m + 1) ^ D_exp ≤ C_exp * 2 ^ natRootFloor a₀ b₀ m := by
  have hr_pos : 0 < (a₀ : ℝ) / (2 * b₀) := by positivity
  have hr_lt : (a₀ : ℝ) / (2 * b₀) < (a₀ : ℝ) / b₀ := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have ha_pos : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
    have hb_pos : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
    nlinarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (poly_mul_two_pow_eventually_le (c₁ := D_exp) (c₂ := 0) hr_pos hr_lt)
  let M₁ := max M₀ 1
  refine ⟨(M₁ + 1) ^ D_exp + 2, fun m => ?_⟩
  have h2u1 : 1 ≤ 2 ^ natRootFloor a₀ b₀ m := Nat.one_le_pow _ _ two_pos
  rcases lt_or_ge m M₁ with hm | hm
  · exact (Nat.pow_le_pow_left (by omega) D_exp).trans
      ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ h2u1))
  · have hm0 : M₀ ≤ m := (le_max_left _ _).trans hm
    have hpolyR : ((m + 1 : ℝ) ^ D_exp) ≤ (2 : ℝ) ^ ((m : ℝ) ^ ((a₀ : ℝ) / b₀)) := by
      have h := hM₀ m hm0
      simpa using h
    have hlt_u : (m : ℝ) ^ ((a₀ : ℝ) / b₀) < (natRootFloor a₀ b₀ m : ℝ) + 1 :=
      rpow_lt_succ_natRootFloor ha₀ hb₀ hab₀ m
    have hpow_u : (2 : ℝ) ^ ((m : ℝ) ^ ((a₀ : ℝ) / b₀)) ≤
        (2 : ℝ) * ((2 ^ natRootFloor a₀ b₀ m : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ ((m : ℝ) ^ ((a₀ : ℝ) / b₀)) ≤
          (2 : ℝ) ^ ((natRootFloor a₀ b₀ m : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt_u.le
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast] at h1
      push_cast
      linarith
    have hnat : (m + 1) ^ D_exp ≤ 2 * 2 ^ natRootFloor a₀ b₀ m := by
      exact_mod_cast hpolyR.trans hpow_u
    exact hnat.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 2 _))

private theorem pow_le_const_mul_two_pow_natRootFloor
    (a₀ b₀ C_f d_f D_exp : ℕ) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hab₀ : a₀ ≤ b₀)
    (hCf : 1 ≤ C_f) (hdf : 1 ≤ d_f) :
    ∃ C_exp : ℕ, ∀ m : ℕ,
      (m + 1) ^ D_exp ≤ C_exp * 2 ^ natRootFloor a₀ b₀ (C_f * (m + 1) ^ d_f) := by
  obtain ⟨C_exp, hC_exp⟩ := pow_le_const_mul_two_pow_natRootFloor_self a₀ b₀ D_exp ha₀ hb₀ hab₀
  refine ⟨C_exp,
    fun m => (hC_exp m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ?_))⟩
  refine natRootFloor_mono ha₀ hb₀ hab₀ ?_
  have hm1 : m ≤ m + 1 := Nat.le_succ m
  have hp : m + 1 ≤ (m + 1) ^ d_f := Nat.le_self_pow (by omega : d_f ≠ 0) _
  have hc : (m + 1) ^ d_f ≤ C_f * (m + 1) ^ d_f := Nat.le_mul_of_pos_left _ hCf
  omega

private theorem timeConstructible_composed_pruningTime
    (a₀ b₀ D₀ C_f d_f C_s D_s C_r D_r : ℕ)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hab₀ : a₀ ≤ b₀)
    (hCf : 1 ≤ C_f) (hdf : 1 ≤ d_f) (hCs : 1 ≤ C_s) (hDs : 1 ≤ D_s)
    (hCr : 1 ≤ C_r) (hDr : 1 ≤ D_r) :
    TimeConstructible fun m =>
      C_r * (C_s * (pruningTime a₀ b₀ D₀ (C_f * (m + 1) ^ d_f) + 1) ^ D_s + m + 1) ^ D_r := by
  let g : ℕ → ℕ := fun m => C_f * (m + 1) ^ d_f
  have hg_unary_poly : ComputableInPolyTime g encUnary encUnary := by
    have h1 := ComputableInPolyTime.unary_add' (.id' (encIn := encUnary)) (.const 1)
    have hp := (ComputableInPolyTime.unary_pow d_f).comp h1
    exact ComputableInPolyTime.unary_mul' (.const C_f) hp
  obtain ⟨D_g, hg_u⟩ := qMainComputableInO_of_polyTime hg_unary_poly
  obtain ⟨D_nrf, hnrf⟩ := qMainComputableInO_of_polyTime (computableInPolyTime_natRootFloor a₀ b₀)
  let hlen_u := ComputableInO.lengthUnary
  have hg_len : ComputableInO (fun x : List Bool => g x.length) encBits encUnary
      (fun x => (x.length + 1) ^ (D_g + 1)) (fun x => (x.length + 1) ^ (D_g + 1)) := by
    refine (hg_u.comp hlen_u).mono 2 (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      have hx : x.length ≤ (x.length + 1) ^ (D_g + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero D_g) _)
      have hpow : (x.length + 1) ^ D_g ≤ (x.length + 1) ^ (D_g + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D_g)
      omega
  let K_g := max D_g D_nrf + d_f + 2
  let D_exp := K_g * (D_nrf + 1) + D_g + 2
  have hnrf_len : ComputableInO (fun x : List Bool => natRootFloor a₀ b₀ (g x.length))
      encBits encUnary (fun x => (x.length + 1) ^ D_exp)
      (fun x => (x.length + 1) ^ D_exp) := by
    have hcomp := hnrf.comp hg_len
    refine hcomp.mono ((C_f + 1) ^ D_nrf + 1) (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      set n := x.length
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hgm : g n + 1 ≤ (C_f + 1) * (n + 1) ^ d_f := by
        dsimp only [g]
        have : 1 ≤ (n + 1) ^ d_f := Nat.one_le_pow _ _ hn1
        nlinarith
      have hpow_g : (g n + 1) ^ D_nrf ≤ (C_f + 1) ^ D_nrf * (n + 1) ^ (d_f * D_nrf) := by
        calc (g n + 1) ^ D_nrf ≤ ((C_f + 1) * (n + 1) ^ d_f) ^ D_nrf := Nat.pow_le_pow_left hgm _
          _ = (C_f + 1) ^ D_nrf * ((n + 1) ^ d_f) ^ D_nrf := Nat.mul_pow _ _ _
          _ = _ := by rw [← Nat.pow_mul]
      have hdf_kg : d_f ≤ K_g := by dsimp [K_g]; omega
      have h1_big : (n + 1) ^ (D_g + 1) ≤ (n + 1) ^ D_exp :=
        Nat.pow_le_pow_right hn1 (by dsimp [D_exp, K_g]; omega)
      have h2_big : (n + 1) ^ (d_f * D_nrf) ≤ (n + 1) ^ D_exp :=
        Nat.pow_le_pow_right hn1 (by dsimp [D_exp]; nlinarith [Nat.zero_le D_nrf])
      calc (n + 1) ^ (D_g + 1) + (g n + 1) ^ D_nrf
          ≤ (n + 1) ^ D_exp + (C_f + 1) ^ D_nrf * (n + 1) ^ D_exp :=
            Nat.add_le_add h1_big (hpow_g.trans (Nat.mul_le_mul_left _ h2_big))
        _ = (1 + (C_f + 1) ^ D_nrf) * (n + 1) ^ D_exp := by ring
        _ ≤ ((C_f + 1) ^ D_nrf + 1) * ((n + 1) ^ D_exp + 1) :=
            Nat.mul_le_mul (by omega) (Nat.le_succ _)
  have hexp_len : ComputableInO (fun x : List Bool => 2 ^ natRootFloor a₀ b₀ (g x.length))
      encBits encNat (fun x => (x.length + 1) ^ D_exp) (fun x => (x.length + 1) ^ D_exp) := by
    have h := ((ComputableInDegree.two_pow_length encUnary).inO_one.comp hnrf_len).of_enc_eq
      (encC := encNat) (g := fun x : List Bool => 2 ^ natRootFloor a₀ b₀ (g x.length))
      fun x => by simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
    refine h.mono (C_f + 2) (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have hle_nrf : natRootFloor a₀ b₀ (g x.length) ≤ g x.length := natRootFloor_le _ _ _
      have hgm : g x.length ≤ C_f * (x.length + 1) ^ D_exp := by
        dsimp only [g]
        have hdf_le : d_f ≤ D_exp := by
          dsimp [D_exp, K_g]
          have : d_f ≤ (max D_g D_nrf + d_f + 2) * (D_nrf + 1) :=
            (by omega : d_f ≤ max D_g D_nrf + d_f + 2).trans (Nat.le_mul_of_pos_right _ (by omega))
          omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hdf_le)
      calc (x.length + 1) ^ D_exp + natRootFloor a₀ b₀ (g x.length)
          ≤ (C_f + 1) * (x.length + 1) ^ D_exp := by nlinarith
        _ ≤ (C_f + 2) * ((x.length + 1) ^ D_exp + 1) := by nlinarith
  have hwrap_poly : ComputableInPolyTime
      (fun q : ℕ × ℕ => C_r * (C_s * ((q.1 + (g q.2 + 1) ^ (D₀ + 1) + 1) + 1) ^ D_s + q.2 + 1) ^
        D_r) (encPair encNat encNat) encNat := by
    have hq1 := ComputableInPolyTime.fst encNat encNat
    have hq2 := ComputableInPolyTime.snd encNat encNat
    have hgp : ComputableInPolyTime (fun q : ℕ × ℕ => g q.2) (encPair encNat encNat) encNat := by
      have h1 := ComputableInPolyTime.binary_add' hq2 (.const 1)
      have hp := ComputableInPolyTime.binary_pow' h1 (.const d_f)
      exact ComputableInPolyTime.binary_mul' (.const C_f) hp
    have hgp1 := ComputableInPolyTime.binary_add' hgp (.const 1)
    have hpow0 := ComputableInPolyTime.binary_pow' hgp1 (.const (D₀ + 1))
    have hpt := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hq1 hpow0) (.const 1)
    have hpt1 := ComputableInPolyTime.binary_add' hpt (.const 1)
    have hpows := ComputableInPolyTime.binary_pow' hpt1 (.const D_s)
    have hmuls := ComputableInPolyTime.binary_mul' (.const C_s) hpows
    have haddn := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hmuls hq2) (.const 1)
    have hpowr := ComputableInPolyTime.binary_pow' haddn (.const D_r)
    exact ComputableInPolyTime.binary_mul' (.const C_r) hpowr
  obtain ⟨d_w, hw⟩ := qMainComputableInO_of_polyTime hwrap_poly
  have hcomp := (hw.comp (hexp_len.prod ComputableInO.lengthNat)).of_enc_eq
    (encC := encNat)
    (g := fun x : List Bool =>
      C_r * (C_s * (pruningTime a₀ b₀ D₀ (g x.length) + 1) ^ D_s + x.length + 1) ^ D_r)
    fun x => by simp [pruningTime_eq, g]
  obtain ⟨U_w, hUw⟩ := nat_pow_le_const_add_two_pow_thm3 d_w
  obtain ⟨C_w, hCw⟩ := pow_length_encNat_le_linear_thm3 d_w
  obtain ⟨C_exp, hCexp⟩ := pow_le_const_mul_two_pow_natRootFloor a₀ b₀ C_f d_f D_exp
    ha₀ hb₀ hab₀ hCf hdf
  let target : ℕ → ℕ := fun m =>
    C_r * (C_s * (pruningTime a₀ b₀ D₀ (g m) + 1) ^ D_s + m + 1) ^ D_r
  let coef := (16 * (D_exp + d_f + 3)) ^ (2 * d_w) * (U_w ^ d_w + C_w + C_f + 16) + C_exp + 16
  refine TimeConstructible.of_computableInO
    (s := fun n => (n + 1) ^ D_exp + n +
      ((encPair encNat encNat (2 ^ natRootFloor a₀ b₀ (g n), n)).length + 1) ^ d_w)
    coef hcomp (fun x => ?_) fun _ => le_rfl
  set n := x.length
  set u := natRootFloor a₀ b₀ (g n)
  have h2u_le : 2 ^ u ≤ target n := by
    have h1 : 2 ^ u ≤ pruningTime a₀ b₀ D₀ (g n) := by
      rw [pruningTime_eq]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h2 : pruningTime a₀ b₀ D₀ (g n) + 1 ≤
        (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s := Nat.le_self_pow (by omega : D_s ≠ 0) _
    have h3 : (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s ≤
        C_s * (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s + n + 1 := by
      have := Nat.le_mul_of_pos_left ((pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s) hCs
      omega
    have h4 : C_s * (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s + n + 1 ≤ target n := by
      dsimp only [target]
      exact (Nat.le_self_pow (by omega : D_r ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hCr)
    omega
  have hnexp_le : (n + 1) ^ D_exp ≤ C_exp * target n :=
    (hCexp n).trans (Nat.mul_le_mul_left C_exp h2u_le)
  have hlin_n : n + 1 ≤ target n := by
    have hng : n + 1 ≤ g n + 1 := by
      dsimp only [g]
      have h1 : n + 1 ≤ (n + 1) ^ d_f := Nat.le_self_pow (by omega : d_f ≠ 0) _
      have h2 : (n + 1) ^ d_f ≤ C_f * (n + 1) ^ d_f := Nat.le_mul_of_pos_left _ hCf
      omega
    have h2 : g n + 1 ≤ pruningTime a₀ b₀ D₀ (g n) := le_pruningTime a₀ b₀ D₀ (g n)
    have h3 : pruningTime a₀ b₀ D₀ (g n) ≤
        C_s * (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s + n + 1 := by
      have ha : pruningTime a₀ b₀ D₀ (g n) + 1 ≤ (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s :=
        Nat.le_self_pow (by omega : D_s ≠ 0) _
      have hb := Nat.le_mul_of_pos_left ((pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s) hCs
      omega
    have h4 : C_s * (pruningTime a₀ b₀ D₀ (g n) + 1) ^ D_s + n + 1 ≤ target n := by
      dsimp only [target]
      exact (Nat.le_self_pow (by omega : D_r ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hCr)
    exact (hng.trans h2).trans (h3.trans h4)
  have htar1 : 1 ≤ target n := by omega
  have hlen_2u : (encNat (2 ^ u)).length ≤ u + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    rw [Nat.pow_succ]; have := Nat.one_le_pow u 2 two_pos; omega
  have hpair : (encPair encNat encNat (2 ^ u, n)).length + 1 ≤
      4 * (u + ((encNat n).length + 1)) := by
    rw [length_encPair]
    dsimp only
    omega
  have hadd2 : ∀ a b : ℕ, (a + b) ^ d_w ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := fun a b => by
    rcases le_total a b with h | h
    · calc (a + b) ^ d_w ≤ (2 * b) ^ d_w := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ d_w * b ^ d_w := Nat.mul_pow _ _ _
        _ ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b) ^ d_w ≤ (2 * a) ^ d_w := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ d_w * a ^ d_w := Nat.mul_pow _ _ _
        _ ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hpow_wrap :
      ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
        8 ^ d_w * ((U_w ^ d_w + C_w + 1) * target n) := by
    have h1 : ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
        4 ^ d_w * (u + ((encNat n).length + 1)) ^ d_w := by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left hpair d_w
    have h2 : (u + ((encNat n).length + 1)) ^ d_w ≤
        2 ^ d_w * ((U_w ^ d_w + 2 ^ u) + C_w * (n + 1)) :=
      (hadd2 _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hUw u) (hCw n)))
    have h3 : U_w ^ d_w + 2 ^ u + C_w * (n + 1) ≤ (U_w ^ d_w + C_w + 1) * target n := by
      calc U_w ^ d_w + 2 ^ u + C_w * (n + 1)
          ≤ U_w ^ d_w * target n + 1 * target n + C_w * target n :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.le_mul_of_pos_right _ htar1) (by simpa using h2u_le))
              (Nat.mul_le_mul_left C_w hlin_n)
        _ = (U_w ^ d_w + C_w + 1) * target n := by ring
    calc ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w
        ≤ 4 ^ d_w * (2 ^ d_w * ((U_w ^ d_w + 2 ^ u) + C_w * (n + 1))) :=
          h1.trans (Nat.mul_le_mul_left _ h2)
      _ = (4 * 2) ^ d_w * (U_w ^ d_w + 2 ^ u + C_w * (n + 1)) := by rw [Nat.mul_pow]; ring
      _ ≤ 8 ^ d_w * ((U_w ^ d_w + C_w + 1) * target n) := Nat.mul_le_mul_left _ h3
  have h8_le : 8 ^ d_w ≤ (16 * (D_exp + d_f + 3)) ^ (2 * d_w) :=
    (Nat.pow_le_pow_left (by omega) d_w).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hterm3 : ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
      (16 * (D_exp + d_f + 3)) ^ (2 * d_w) * ((U_w ^ d_w + C_w + 1) * target n) :=
    hpow_wrap.trans (Nat.mul_le_mul_right _ h8_le)
  have hm1 : 1 ≤ (16 * (D_exp + d_f + 3)) ^ (2 * d_w) := Nat.one_le_pow _ _ (by omega)
  calc (n + 1) ^ D_exp + n + ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w
      ≤ C_exp * target n + target n +
          (16 * (D_exp + d_f + 3)) ^ (2 * d_w) * ((U_w ^ d_w + C_w + 1) * target n) :=
        Nat.add_le_add (Nat.add_le_add hnexp_le ((Nat.le_succ n).trans hlin_n)) hterm3
    _ = (C_exp + 1 + (16 * (D_exp + d_f + 3)) ^ (2 * d_w) * (U_w ^ d_w + C_w + 1)) *
          target n := by ring
    _ ≤ coef * target n :=
        Nat.mul_le_mul_right _ (by dsimp only [coef]; nlinarith)
    _ ≤ coef * target n + coef := Nat.le_add_right _ _

private theorem timeConstructible_poly_pruningTime
    (a₀ b₀ D₀ C_s D_s : ℕ) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hab₀ : a₀ ≤ b₀)
    (hCs : 1 ≤ C_s) (hDs : 1 ≤ D_s) :
    TimeConstructible fun m => C_s * (pruningTime a₀ b₀ D₀ m + 1) ^ D_s := by
  obtain ⟨D_nrf, hnrf⟩ := qMainComputableInO_of_polyTime (computableInPolyTime_natRootFloor a₀ b₀)
  let D_exp := D_nrf + 2
  have hnrf_len : ComputableInO (fun x : List Bool => natRootFloor a₀ b₀ x.length)
      encBits encUnary (fun x => (x.length + 1) ^ D_exp)
      (fun x => (x.length + 1) ^ D_exp) := by
    have h := hnrf.comp ComputableInO.lengthUnary
    refine h.mono 2 (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      have hx : x.length ≤ (x.length + 1) ^ D_exp :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by dsimp [D_exp]; omega) _)
      have hpow : (x.length + 1) ^ D_nrf ≤ (x.length + 1) ^ D_exp :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D_exp]; omega)
      omega
  have hexp_len : ComputableInO (fun x : List Bool => 2 ^ natRootFloor a₀ b₀ x.length)
      encBits encNat (fun x => (x.length + 1) ^ D_exp) (fun x => (x.length + 1) ^ D_exp) := by
    have h := ((ComputableInDegree.two_pow_length encUnary).inO_one.comp hnrf_len).of_enc_eq
      (encC := encNat) (g := fun x : List Bool => 2 ^ natRootFloor a₀ b₀ x.length)
      fun x => by simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
    refine h.mono 2 (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      have hle_nrf : natRootFloor a₀ b₀ x.length ≤ (x.length + 1) ^ D_exp :=
        (natRootFloor_le _ _ _).trans
          ((Nat.le_succ _).trans (Nat.le_self_pow (by dsimp [D_exp]; omega) _))
      omega
  have hwrap_poly : ComputableInPolyTime
      (fun q : ℕ × ℕ => C_s * ((q.1 + (q.2 + 1) ^ (D₀ + 1) + 1) + 1) ^ D_s)
      (encPair encNat encNat) encNat := by
    have hq1 := ComputableInPolyTime.fst encNat encNat
    have hq2 := ComputableInPolyTime.snd encNat encNat
    have hgp1 := ComputableInPolyTime.binary_add' hq2 (.const 1)
    have hpow0 := ComputableInPolyTime.binary_pow' hgp1 (.const (D₀ + 1))
    have hpt := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hq1 hpow0) (.const 1)
    have hpt1 := ComputableInPolyTime.binary_add' hpt (.const 1)
    have hpows := ComputableInPolyTime.binary_pow' hpt1 (.const D_s)
    exact ComputableInPolyTime.binary_mul' (.const C_s) hpows
  obtain ⟨d_w, hw⟩ := qMainComputableInO_of_polyTime hwrap_poly
  have hcomp := (hw.comp (hexp_len.prod ComputableInO.lengthNat)).of_enc_eq
    (encC := encNat)
    (g := fun x : List Bool => C_s * (pruningTime a₀ b₀ D₀ x.length + 1) ^ D_s)
    fun x => by simp [pruningTime_eq]
  obtain ⟨U_w, hUw⟩ := nat_pow_le_const_add_two_pow_thm3 d_w
  obtain ⟨C_w, hCw⟩ := pow_length_encNat_le_linear_thm3 d_w
  obtain ⟨C_exp, hCexp⟩ := pow_le_const_mul_two_pow_natRootFloor_self a₀ b₀ D_exp ha₀ hb₀ hab₀
  let target : ℕ → ℕ := fun m => C_s * (pruningTime a₀ b₀ D₀ m + 1) ^ D_s
  let coef := 16 ^ (2 * d_w) * (U_w ^ d_w + C_w + 16) + C_exp + 16
  refine TimeConstructible.of_computableInO
    (s := fun n => (n + 1) ^ D_exp + n +
      ((encPair encNat encNat (2 ^ natRootFloor a₀ b₀ n, n)).length + 1) ^ d_w)
    coef hcomp (fun x => ?_) fun _ => le_rfl
  set n := x.length
  set u := natRootFloor a₀ b₀ n
  have h2u_le : 2 ^ u ≤ target n := by
    have h1 : 2 ^ u ≤ pruningTime a₀ b₀ D₀ n := by
      rw [pruningTime_eq]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h2 : pruningTime a₀ b₀ D₀ n + 1 ≤ (pruningTime a₀ b₀ D₀ n + 1) ^ D_s :=
      Nat.le_self_pow (by omega : D_s ≠ 0) _
    have h3 : (pruningTime a₀ b₀ D₀ n + 1) ^ D_s ≤ target n :=
      Nat.le_mul_of_pos_left _ hCs
    omega
  have hnexp_le : (n + 1) ^ D_exp ≤ C_exp * target n :=
    (hCexp n).trans (Nat.mul_le_mul_left C_exp h2u_le)
  have hlin_n : n + 1 ≤ target n :=
    (le_pruningTime a₀ b₀ D₀ n).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow (by omega : D_s ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hCs)))
  have htar1 : 1 ≤ target n := by omega
  have hlen_2u : (encNat (2 ^ u)).length ≤ u + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    rw [Nat.pow_succ]; have := Nat.one_le_pow u 2 two_pos; omega
  have hpair : (encPair encNat encNat (2 ^ u, n)).length + 1 ≤
      4 * (u + ((encNat n).length + 1)) := by
    rw [length_encPair]
    dsimp only
    omega
  have hadd2 : ∀ a b : ℕ, (a + b) ^ d_w ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := fun a b => by
    rcases le_total a b with h | h
    · calc (a + b) ^ d_w ≤ (2 * b) ^ d_w := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ d_w * b ^ d_w := Nat.mul_pow _ _ _
        _ ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b) ^ d_w ≤ (2 * a) ^ d_w := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ d_w * a ^ d_w := Nat.mul_pow _ _ _
        _ ≤ 2 ^ d_w * (a ^ d_w + b ^ d_w) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hpow_wrap :
      ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
        8 ^ d_w * ((U_w ^ d_w + C_w + 1) * target n) := by
    have h1 : ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
        4 ^ d_w * (u + ((encNat n).length + 1)) ^ d_w := by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left hpair d_w
    have h2 : (u + ((encNat n).length + 1)) ^ d_w ≤
        2 ^ d_w * ((U_w ^ d_w + 2 ^ u) + C_w * (n + 1)) :=
      (hadd2 _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hUw u) (hCw n)))
    have h3 : U_w ^ d_w + 2 ^ u + C_w * (n + 1) ≤ (U_w ^ d_w + C_w + 1) * target n := by
      calc U_w ^ d_w + 2 ^ u + C_w * (n + 1)
          ≤ U_w ^ d_w * target n + 1 * target n + C_w * target n :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.le_mul_of_pos_right _ htar1) (by simpa using h2u_le))
              (Nat.mul_le_mul_left C_w hlin_n)
        _ = (U_w ^ d_w + C_w + 1) * target n := by ring
    calc ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w
        ≤ 4 ^ d_w * (2 ^ d_w * ((U_w ^ d_w + 2 ^ u) + C_w * (n + 1))) :=
          h1.trans (Nat.mul_le_mul_left _ h2)
      _ = (4 * 2) ^ d_w * (U_w ^ d_w + 2 ^ u + C_w * (n + 1)) := by rw [Nat.mul_pow]; ring
      _ ≤ 8 ^ d_w * ((U_w ^ d_w + C_w + 1) * target n) := Nat.mul_le_mul_left _ h3
  have h8_le : 8 ^ d_w ≤ 16 ^ (2 * d_w) :=
    (Nat.pow_le_pow_left (by omega) d_w).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hterm3 : ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w ≤
      16 ^ (2 * d_w) * ((U_w ^ d_w + C_w + 1) * target n) :=
    hpow_wrap.trans (Nat.mul_le_mul_right _ h8_le)
  have hm1 : 1 ≤ 16 ^ (2 * d_w) := Nat.one_le_pow _ _ (by omega)
  calc (n + 1) ^ D_exp + n + ((encPair encNat encNat (2 ^ u, n)).length + 1) ^ d_w
      ≤ C_exp * target n + target n + 16 ^ (2 * d_w) * ((U_w ^ d_w + C_w + 1) * target n) :=
        Nat.add_le_add (Nat.add_le_add hnexp_le ((Nat.le_succ n).trans hlin_n)) hterm3
    _ = (C_exp + 1 + 16 ^ (2 * d_w) * (U_w ^ d_w + C_w + 1)) * target n := by ring
    _ ≤ coef * target n :=
        Nat.mul_le_mul_right _ (by dsimp only [coef]; nlinarith)
    _ ≤ coef * target n + coef := Nat.le_add_right _ _

/-! ### Section 2: Asymptotic Helpers for Sub-Exponential Time Bounds -/

private theorem pruningTime_poly_eventually_le {a₀ b₀ D₀ C_s D_s : ℕ} {δ : ℝ}
    (ha : 1 ≤ a₀) (hb : 1 ≤ b₀) (hC : 1 ≤ C_s) (hδ : (a₀ : ℝ) / b₀ < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ((C_s * (pruningTime a₀ b₀ D₀ m + 1) ^ D_s : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
  have hr1 : 0 < (a₀ : ℝ) / b₀ := by positivity
  let r' : ℝ := ((a₀ : ℝ) / b₀ + δ) / 2
  have hr'_gt : (a₀ : ℝ) / b₀ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < δ := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := hr1.trans hr'_gt
  have hpt := pruningTime_eventually_le (D := D₀) ha hb hr'_gt
  have hpoly := poly_mul_two_pow_eventually_le (c₁ := 1) (c₂ := D_s) hr'_pos hr'_lt
  filter_upwards [hpt, hpoly, Filter.eventually_ge_atTop (C_s * 2 ^ D_s)] with m hm hm_poly hm_ge
  have hpt_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ r') :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hbase : (pruningTime a₀ b₀ D₀ m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((m : ℝ) ^ r') := by linarith
  have hpow : ((pruningTime a₀ b₀ D₀ m + 1 : ℕ) : ℝ) ^ D_s ≤
      (2 : ℝ) ^ D_s * (2 : ℝ) ^ ((D_s : ℝ) * (m : ℝ) ^ r') := by
    calc ((pruningTime a₀ b₀ D₀ m + 1 : ℕ) : ℝ) ^ D_s
        = ((pruningTime a₀ b₀ D₀ m : ℝ) + 1) ^ D_s := by push_cast; rfl
      _ ≤ (2 * (2 : ℝ) ^ ((m : ℝ) ^ r')) ^ D_s :=
          pow_le_pow_left₀ (by positivity) hbase D_s
      _ = (2 : ℝ) ^ D_s * ((2 : ℝ) ^ ((m : ℝ) ^ r')) ^ D_s := mul_pow _ _ _
      _ = (2 : ℝ) ^ D_s * (2 : ℝ) ^ ((D_s : ℝ) * (m : ℝ) ^ r') := by
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          ring_nf
  have hcs_m : (C_s : ℝ) * (2 : ℝ) ^ D_s ≤ ((m + 1 : ℝ) ^ 1) := by
    have hcm : (C_s * 2 ^ D_s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one] using
      hcm.trans (by linarith)
  calc ((C_s * (pruningTime a₀ b₀ D₀ m + 1) ^ D_s : ℕ) : ℝ)
      = (C_s : ℝ) * ((pruningTime a₀ b₀ D₀ m + 1 : ℕ) : ℝ) ^ D_s := by push_cast; rfl
    _ ≤ (C_s : ℝ) * ((2 : ℝ) ^ D_s * (2 : ℝ) ^ ((D_s : ℝ) * (m : ℝ) ^ r')) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((C_s : ℝ) * (2 : ℝ) ^ D_s) * (2 : ℝ) ^ ((D_s : ℝ) * (m : ℝ) ^ r') := by ring
    _ ≤ ((m + 1 : ℝ) ^ 1) * (2 : ℝ) ^ ((D_s : ℝ) * (m : ℝ) ^ r') :=
        mul_le_mul_of_nonneg_right hcs_m (by positivity)
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := hm_poly

private theorem composed_pruningTime_eventually_le
    {a_t b_t D₀ C_f d_f C_s D_s C_r D_r : ℕ} {r_fac : ℝ}
    (hat : 1 ≤ a_t) (hbt : 1 ≤ b_t) (habt : a_t ≤ b_t)
    (hCf : 1 ≤ C_f) (hdf : 1 ≤ d_f)
    (hr_lt : (d_f : ℝ) * ((a_t : ℝ) / b_t) < r_fac) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ((C_r * (C_s * (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1) ^ D_s +
        m + 1) ^ D_r : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ r_fac) := by
  let q : ℝ := (d_f : ℝ) * ((a_t : ℝ) / b_t)
  have hq_pos : 0 < q := by positivity
  have hab_le1 : (a_t : ℝ) / b_t ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hbt)]; exact_mod_cast habt
  let K_poly := D_r * (D_s * d_f * (D₀ + 1) + 1) + 1
  let K_c := C_r * (C_s * (4 * (C_f + 4) ^ (D₀ + 1)) ^ D_s + 2) ^ D_r + 1
  let K_exp := D_r * D_s * (C_f * 2 ^ d_f)
  have hpoly := poly_mul_two_pow_eventually_le (c₁ := K_poly) (c₂ := K_exp) hq_pos hr_lt
  filter_upwards [hpoly, Filter.eventually_ge_atTop (max 2 K_c)] with m hm_poly hm_ge
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hmkc : K_c ≤ m := le_trans (le_max_right _ _) hm_ge
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm1p : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
  have hgf_bound : (C_f * (m + 1) ^ d_f : ℝ) ≤ (C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ d_f := by
    have hm12 : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) hm12 d_f
    rw [mul_pow] at hp
    calc (C_f * (m + 1 : ℝ) ^ d_f) ≤ (C_f : ℝ) * ((2 : ℝ) ^ d_f * (m : ℝ) ^ d_f) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ d_f := by ring
  have hu_le : (natRootFloor a_t b_t (C_f * (m + 1) ^ d_f) : ℝ) ≤
      ((C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ q) := by
    have h1 : (natRootFloor a_t b_t (C_f * (m + 1) ^ d_f) : ℝ) ≤
        ((C_f * (m + 1) ^ d_f : ℕ) : ℝ) ^ ((a_t : ℝ) / b_t) :=
      natRootFloor_le_rpow hbt _
    have h2 : ((C_f * (m + 1) ^ d_f : ℕ) : ℝ) ^ ((a_t : ℝ) / b_t) ≤
        ((C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ d_f) ^ ((a_t : ℝ) / b_t) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact_mod_cast hgf_bound
    have h3 : ((C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ d_f) ^ ((a_t : ℝ) / b_t) =
        (C_f * 2 ^ d_f : ℝ) ^ ((a_t : ℝ) / b_t) * ((m : ℝ) ^ d_f) ^ ((a_t : ℝ) / b_t) :=
      Real.mul_rpow (by positivity) (by positivity)
    have h4 : (C_f * 2 ^ d_f : ℝ) ^ ((a_t : ℝ) / b_t) ≤ C_f * 2 ^ d_f := by
      have hge1 : (1 : ℝ) ≤ (C_f * 2 ^ d_f : ℝ) := by
        have : (1 : ℝ) ≤ C_f := by exact_mod_cast hCf
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d_f := one_le_pow₀ (by norm_num)
        nlinarith
      exact (Real.rpow_le_rpow_of_exponent_le hge1 hab_le1).trans_eq (Real.rpow_one _)
    have h5 : ((m : ℝ) ^ d_f) ^ ((a_t : ℝ) / b_t) = (m : ℝ) ^ q := by
      rw [← Real.rpow_natCast (m : ℝ) d_f, ← Real.rpow_mul (by positivity)]
    rw [h3, h5] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
  let E_q : ℝ := (2 : ℝ) ^ ((C_f * 2 ^ d_f : ℝ) * (m : ℝ) ^ q)
  have hE_ge1 : (1 : ℝ) ≤ E_q := Real.one_le_rpow (by norm_num) (by positivity)
  have h2u_le : ((2 ^ natRootFloor a_t b_t (C_f * (m + 1) ^ d_f) : ℕ) : ℝ) ≤ E_q := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) _]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_le
  have hgp_le : (C_f * (m + 1) ^ d_f + 1 : ℕ) ≤ (C_f + 4) * (m + 1) ^ d_f := by
    have h1p : 1 ≤ (m + 1) ^ d_f := Nat.one_le_pow _ _ (Nat.succ_pos m)
    nlinarith
  have hgp_pow : ((C_f * (m + 1) ^ d_f + 1 : ℕ) : ℝ) ^ (D₀ + 1) ≤
      (C_f + 4 : ℝ) ^ (D₀ + 1) * (m + 1 : ℝ) ^ (d_f * (D₀ + 1)) := by
    have hnat : ((C_f * (m + 1) ^ d_f + 1 : ℕ) ^ (D₀ + 1)) ≤
        (C_f + 4) ^ (D₀ + 1) * (m + 1) ^ (d_f * (D₀ + 1)) := by
      calc ((C_f * (m + 1) ^ d_f + 1) ^ (D₀ + 1))
          ≤ ((C_f + 4) * (m + 1) ^ d_f) ^ (D₀ + 1) := Nat.pow_le_pow_left hgp_le _
        _ = (C_f + 4) ^ (D₀ + 1) * ((m + 1) ^ d_f) ^ (D₀ + 1) := Nat.mul_pow _ _ _
        _ = (C_f + 4) ^ (D₀ + 1) * (m + 1) ^ (d_f * (D₀ + 1)) := by rw [← Nat.pow_mul]
    exact_mod_cast hnat
  have hpt_le : (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ) ≤
      (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) * (m + 1 : ℝ) ^ (d_f * (D₀ + 1)) * E_q := by
    rw [pruningTime_eq]
    push_cast
    set A : ℝ := (C_f + 4 : ℝ) ^ (D₀ + 1) * (m + 1 : ℝ) ^ (d_f * (D₀ + 1))
    have hcf4 : (1 : ℝ) ≤ (C_f + 4 : ℝ) ^ (D₀ + 1) := one_le_pow₀ (by linarith)
    have hmp : (1 : ℝ) ≤ (m + 1 : ℝ) ^ (d_f * (D₀ + 1)) := one_le_pow₀ hm1p
    have hA1 : (1 : ℝ) ≤ A := by dsimp only [A]; nlinarith
    have hEq_le : E_q ≤ A * E_q := le_mul_of_one_le_left (by positivity) hA1
    have hA_le : A ≤ A * E_q := le_mul_of_one_le_right (by positivity) hE_ge1
    have h2_le : (2 : ℝ) ≤ 2 * (A * E_q) := by nlinarith
    have hsum : E_q + A + 1 + 1 ≤ 4 * (A * E_q) := by linarith
    have hgp' : (↑C_f * (↑m + 1) ^ d_f + 1 : ℝ) ^ (D₀ + 1) ≤ A := by
      push_cast at hgp_pow; exact hgp_pow
    calc (2 : ℝ) ^ natRootFloor a_t b_t (C_f * (m + 1) ^ d_f) +
          (↑C_f * (↑m + 1) ^ d_f + 1 : ℝ) ^ (D₀ + 1) + 1 + 1
        ≤ E_q + A + 1 + 1 := by
          have h2u' : (2 : ℝ) ^ natRootFloor a_t b_t (C_f * (m + 1) ^ d_f) ≤ E_q := by
            push_cast at h2u_le; exact h2u_le
          linarith
      _ ≤ 4 * (A * E_q) := hsum
      _ = (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) * (m + 1 : ℝ) ^ (d_f * (D₀ + 1)) * E_q := by
          dsimp only [A]; ring
  have hpt_Ds : ((pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ)) ^ D_s ≤
      (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s *
        (m + 1 : ℝ) ^ (D_s * (d_f * (D₀ + 1))) * E_q ^ D_s := by
    calc ((pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ)) ^ D_s
        ≤ ((4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) * (m + 1 : ℝ) ^ (d_f * (D₀ + 1)) * E_q) ^ D_s :=
          pow_le_pow_left₀ (by positivity) hpt_le D_s
      _ = (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s *
            ((m + 1 : ℝ) ^ (d_f * (D₀ + 1))) ^ D_s * E_q ^ D_s := by
          rw [mul_pow, mul_pow]
      _ = _ := by
          congr 1; congr 1
          rw [← pow_mul, Nat.mul_comm (d_f * (D₀ + 1)) D_s]
  have hE_Ds_ge1 : 1 ≤ E_q ^ D_s := one_le_pow₀ hE_ge1
  have hm_pow_ge1 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1)) := one_le_pow₀ hm1p
  have hm_le_pow : (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) := by
    calc (m + 1 : ℝ) = (m + 1 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) := pow_le_pow_right₀ hm1p (Nat.le_add_left 1 _)
  have hpow_le_succ : (m + 1 : ℝ) ^ (D_s * (d_f * (D₀ + 1))) ≤
      (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) := by
    rw [mul_assoc]
    exact pow_le_pow_right₀ hm1p (Nat.le_succ _)
  have hmid : (C_s : ℝ) * ((pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ)) ^ D_s +
      (m + 1 : ℝ) ≤
      (C_s * (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s + 2) *
        (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) * E_q ^ D_s := by
    have h1 : (C_s : ℝ) * ((pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ)) ^ D_s ≤
        (C_s : ℝ) * ((4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s *
          (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) * E_q ^ D_s) := by
      refine mul_le_mul_of_nonneg_left (hpt_Ds.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le_succ (by positivity)) (by positivity)
    have h2 : (m + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) * E_q ^ D_s := by
      have := mul_le_mul (by linarith : (m + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1))
        hE_Ds_ge1 (by positivity) (by positivity)
      simpa [mul_assoc] using this
    nlinarith
  have hout : ((C_r * (C_s * (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1) ^ D_s +
      m + 1) ^ D_r : ℕ) : ℝ) ≤
      (C_r * (C_s * (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s + 2) ^ D_r) *
        (m + 1 : ℝ) ^ (D_r * (D_s * d_f * (D₀ + 1) + 1)) * E_q ^ (D_r * D_s) := by
    push_cast
    calc (C_r : ℝ) * ((C_s : ℝ) *
          (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ) ^ D_s + m + 1) ^ D_r
        = (C_r : ℝ) * ((C_s : ℝ) *
            (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1 : ℝ) ^ D_s + (m + 1 : ℝ)) ^ D_r := by
          ring_nf
      _ ≤ (C_r : ℝ) * ((C_s * (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s + 2) *
            (m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1) * E_q ^ D_s) ^ D_r := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmid D_r)
            (by positivity)
      _ = (C_r : ℝ) * ((C_s * (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s + 2) ^ D_r *
            ((m + 1 : ℝ) ^ (D_s * d_f * (D₀ + 1) + 1)) ^ D_r * (E_q ^ D_s) ^ D_r) := by
          rw [mul_pow, mul_pow]
      _ = _ := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (D_s * d_f * (D₀ + 1) + 1) D_r,
            Nat.mul_comm D_s D_r]
          ring
  have hkc_le : (C_r * (C_s * (4 * (C_f + 4 : ℝ) ^ (D₀ + 1)) ^ D_s + 2) ^ D_r) ≤
      (m + 1 : ℝ) := by
    have h1 : (K_c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmkc
    dsimp only [K_c] at h1
    push_cast at h1
    linarith
  have hEq_pow : E_q ^ (D_r * D_s) = (2 : ℝ) ^ ((K_exp : ℝ) * (m : ℝ) ^ q) := by
    dsimp only [E_q, K_exp]
    rw [← Real.rpow_natCast E_q (D_r * D_s)]
    dsimp only [E_q]
    rw [← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  calc ((C_r * (C_s * (pruningTime a_t b_t D₀ (C_f * (m + 1) ^ d_f) + 1) ^ D_s +
        m + 1) ^ D_r : ℕ) : ℝ)
      ≤ (m + 1 : ℝ) * (m + 1 : ℝ) ^ (D_r * (D_s * d_f * (D₀ + 1) + 1)) *
          (2 : ℝ) ^ ((K_exp : ℝ) * (m : ℝ) ^ q) := by
        rw [← hEq_pow]
        exact hout.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hkc_le (by positivity)) (by positivity))
    _ = ((m + 1 : ℝ) ^ K_poly) * (2 : ℝ) ^ ((K_exp : ℝ) * (m : ℝ) ^ q) := by
        dsimp only [K_poly]
        rw [pow_succ']
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ r_fac) := hm_poly

private theorem set_finite_bits_length_lt (M : ℕ) : ({w : List Bool | w.length < M}).Finite := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsub : {w : List Bool | w.length < M + 1} ⊆
        insert ([] : List Bool)
          (((fun w => true :: w) '' {w : List Bool | w.length < M}) ∪
           ((fun w => false :: w) '' {w : List Bool | w.length < M})) := by
      intro w hw
      rcases w with _ | ⟨b, tl⟩
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ?_
        have htl : tl.length < M := by simpa using hw
        cases b
        · exact Or.inr ⟨tl, htl, rfl⟩
        · exact Or.inl ⟨tl, htl, rfl⟩
    exact ((ih.image _).union (ih.image _)).insert [] |>.subset hsub

private theorem set_infinite_filter_enc_length_ge {α : Type} (enc : α ↪ List Bool)
    {S : Set α} (hS : S.Infinite) (M : ℕ) :
    ({a : α | a ∈ S ∧ M ≤ (enc a).length}).Infinite := by
  by_contra hfin
  have hfin' : ({a : α | a ∈ S ∧ M ≤ (enc a).length}).Finite := Set.not_infinite.mp hfin
  have hlt_fin : ({a : α | (enc a).length < M}).Finite := by
    have himg : (enc '' {a : α | (enc a).length < M}).Finite :=
      (set_finite_bits_length_lt M).subset fun _ ⟨a, ha, heq⟩ => heq ▸ ha
    exact himg.of_finite_image (fun _ _ _ _ h => enc.injective h)
  have hsub : S ⊆ {a : α | a ∈ S ∧ M ≤ (enc a).length} ∪ {a : α | (enc a).length < M} := by
    intro a ha
    rcases lt_or_ge (enc a).length M with h | h
    · exact Or.inr h
    · exact Or.inl ⟨ha, h⟩
  exact hS ((hfin'.union hlt_fin).subset hsub)

private theorem encFAC_length_pos (z : ℕ × List Bool) : 1 ≤ (encFAC z).length := by
  simp only [encPair_apply, length_frame, List.length_append]
  omega

private def facDec : Decoder encFAC := Decoder.pair Decoder.nat Decoder.bits

/-! ### Section 3: Lemma 3 (`lemma:pruning`) and Theorem 3 (`thm:infqueasy`) -/

private lemma nat_le_of_div_lt_one {a b : ℕ} (hb : 0 < b) (h : (a : ℝ) / b < 1) : a ≤ b := by
  have hlt : (a : ℝ) < (b : ℝ) := (div_lt_one (by exact_mod_cast hb)).mp h
  exact_mod_cast hlt.le

private lemma pruningTime_poly_mono {a b C_s D_s : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    Monotone (fun m => C_s * (pruningTime a b 0 m + 1) ^ D_s) := fun _ _ hm =>
  Nat.mul_le_mul_left C_s (Nat.pow_le_pow_left
    (Nat.add_le_add_right (monotone_pruningTime ha hb hab hm) 1) D_s)

private lemma pruningTime_poly_ge_succ (a b C_s D_s : ℕ) (hCs : 1 ≤ C_s) (hDs : 1 ≤ D_s) (m : ℕ) :
    m + 1 ≤ C_s * (pruningTime a b 0 m + 1) ^ D_s :=
  (((le_pruningTime a b 0 m).trans (Nat.le_succ _)).trans
    (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- **Lemma 3 (`lemma:pruning`), Part 1 (`ic^t`)**: assuming `FactoringHard ε`, for every
`0 < δ < ε`, there exists a monotone time-constructible bound `t(m) ≤ 2^{m^δ}` (eventually)
such that infinitely many `z ∈ FAC` satisfy `|encFAC z|^δ < ic^t(z : FAC) < ⊤`. -/
theorem factoring_infinitely_many_high_ic {ε δ : ℝ} (hHard : FactoringHard ε)
    (hδ0 : 0 < δ) (hδε : δ < ε) :
    ∃ t : ℕ → ℕ, TimeConstructible t ∧ Monotone t ∧ (∀ m, m + 1 ≤ t m) ∧
      (∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ)) ∧
      Set.Infinite {z : ℕ × List Bool | z ∈ FAC ∧
        ((encFAC z).length : ℝ) ^ δ < ((icTimeBounded (encFAC '' FAC) t (encFAC z)).toNat : ℝ) ∧
        icTimeBounded (encFAC '' FAC) t (encFAC z) ≠ ⊤} := by
  have heps1 : ε ≤ 1 := factoring_hard_le_one hHard
  obtain ⟨a_K, b_K, haK, hbK, hδK, hKε⟩ := pick_rational_between hδ0.le hδε
  have habK : a_K ≤ b_K := nat_le_of_div_lt_one hbK (hKε.trans_le heps1)
  obtain ⟨a_t, b_t, hat, hbt, -, htd⟩ := pick_rational_between (r₁ := 0) (r₂ := δ) le_rfl hδ0
  have habt : a_t ≤ b_t := nat_le_of_div_lt_one hbt (htd.trans (hδε.trans_le heps1))
  obtain ⟨C_len, d_len, hne_top⟩ := icTimeBounded_ne_top_of_ge
  let C_s := max C_len 1
  let D_s := max d_len 1
  let t : ℕ → ℕ := fun m => C_s * (pruningTime a_t b_t 0 m + 1) ^ D_s
  have htc : TimeConstructible t :=
    timeConstructible_poly_pruningTime a_t b_t 0 C_s D_s hat hbt habt (le_max_right _ _)
      (le_max_right _ _)
  have ht_mono : Monotone t := pruningTime_poly_mono hat hbt habt
  have ht_ge : ∀ m, m + 1 ≤ t m :=
    pruningTime_poly_ge_succ a_t b_t C_s D_s (le_max_right _ _) (le_max_right _ _)
  have ht_ev : ∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) :=
    pruningTime_poly_eventually_le hat hbt (le_max_right _ _) htd
  have hinf := factoring_infinitely_many_high_ic_of_tc hHard haK hbK habK hKε
    htc ht_mono hδ0 hδε ht_ev 0
  refine ⟨t, htc, ht_mono, ht_ge, ht_ev, hinf.mono fun z hz => ?_⟩
  rcases hz with ⟨hzFAC, hz_ic⟩
  have hne : icTimeBounded (encFAC '' FAC) t (encFAC z) ≠ ⊤ :=
    hne_top (encFAC '' FAC) (pruningTime a_t b_t 0) (encFAC z) C_s D_s
      (le_max_left _ _) (le_max_left _ _) (le_pruningTime a_t b_t 0 _)
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp hne
  change icTimeBounded (encFAC '' FAC) t (encFAC z) = ↑k at hk_eq
  rw [hk_eq, ENat.natCast_lt_natCast] at hz_ic
  have htoNat : (icTimeBounded (encFAC '' FAC) t (encFAC z)).toNat = k := by rw [hk_eq]; rfl
  have hz1 : (1 : ℝ) ≤ (encFAC z).length := by exact_mod_cast encFAC_length_pos z
  have hrpow1 : ((encFAC z).length : ℝ) ^ δ ≤
      ((encFAC z).length : ℝ) ^ ((a_K : ℝ) / b_K) :=
    Real.rpow_le_rpow_of_exponent_le hz1 hδK.le
  have hrpow2 : ((encFAC z).length : ℝ) ^ ((a_K : ℝ) / b_K) <
      (natRootFloor a_K b_K (encFAC z).length : ℝ) + 1 :=
    rpow_lt_succ_natRootFloor haK hbK habK (encFAC z).length
  have hkR : (natRootFloor a_K b_K (encFAC z).length : ℝ) + 1 < (k : ℝ) := by
    exact_mod_cast hz_ic
  refine ⟨hzFAC, ?_, hne⟩
  rw [htoNat]
  linarith

/-- **Lemma 3 (`lemma:pruning`), Part 2 (`Δic`)**: assuming `FactoringHard ε` and
`FAC ∈ BQP encFAC`, for every `0 < δ < ε`, there exist a monotone time-constructible bound
`t(m) ≤ 2^{m^δ}` and a polynomial bound `t'` such that infinitely many `z ∈ FAC` satisfy
`Δic^{t, t'}(z : FAC) ≥ |encFAC z|^δ`. -/
theorem factoring_infinitely_many_deltaIc {ε δ : ℝ} (hHard : FactoringHard ε)
    (hFAC : FAC ∈ BQP encFAC) (hδ0 : 0 < δ) (hδε : δ < ε) :
    ∃ (t t' : ℕ → ℕ), TimeConstructible t ∧ Monotone t ∧ (∀ m, m + 1 ≤ t m) ∧
      (∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ)) ∧
      (∃ C_q D_q : ℕ, ∀ m, t' m ≤ C_q * (m + 1) ^ D_q) ∧
      Set.Infinite {z : ℕ × List Bool | z ∈ FAC ∧
        ((encFAC z).length : ℝ) ^ δ ≤ (deltaIc (encFAC '' FAC) t t' (encFAC z) : ℝ)} := by
  have heps1 : ε ≤ 1 := factoring_hard_le_one hHard
  obtain ⟨c_Q, C_q, D_q, hQfac⟩ := BQP_subset_Qic_const facDec hFAC
  obtain ⟨a_K, b_K, haK, hbK, hδK, hKε⟩ := pick_rational_between hδ0.le hδε
  have habK : a_K ≤ b_K := nat_le_of_div_lt_one hbK (hKε.trans_le heps1)
  obtain ⟨a_t, b_t, hat, hbt, -, htd⟩ := pick_rational_between (r₁ := 0) (r₂ := δ) le_rfl hδ0
  have habt : a_t ≤ b_t := nat_le_of_div_lt_one hbt (htd.trans (hδε.trans_le heps1))
  obtain ⟨C_len, d_len, hne_top⟩ := icTimeBounded_ne_top_of_ge
  let C_s := max C_len 1
  let D_s := max d_len 1
  let t : ℕ → ℕ := fun m => C_s * (pruningTime a_t b_t 0 m + 1) ^ D_s
  let t' : ℕ → ℕ := fun m => C_q * (m + 1) ^ D_q
  have htc : TimeConstructible t :=
    timeConstructible_poly_pruningTime a_t b_t 0 C_s D_s hat hbt habt (le_max_right _ _)
      (le_max_right _ _)
  have ht_mono : Monotone t := pruningTime_poly_mono hat hbt habt
  have ht_ge : ∀ m, m + 1 ≤ t m :=
    pruningTime_poly_ge_succ a_t b_t C_s D_s (le_max_right _ _) (le_max_right _ _)
  have ht_ev : ∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) :=
    pruningTime_poly_eventually_le hat hbt (le_max_right _ _) htd
  have hinf := factoring_infinitely_many_high_ic_of_tc hHard haK hbK habK hKε
    htc ht_mono hδ0 hδε ht_ev c_Q
  refine ⟨t, t', htc, ht_mono, ht_ge, ht_ev, ⟨C_q, D_q, fun _ => le_rfl⟩,
    hinf.mono fun z hz => ?_⟩
  rcases hz with ⟨hzFAC, hz_ic⟩
  have hne : icTimeBounded (encFAC '' FAC) t (encFAC z) ≠ ⊤ :=
    hne_top (encFAC '' FAC) (pruningTime a_t b_t 0) (encFAC z) C_s D_s
      (le_max_left _ _) (le_max_left _ _) (le_pruningTime a_t b_t 0 _)
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp hne
  change icTimeBounded (encFAC '' FAC) t (encFAC z) = ↑k at hk_eq
  rw [hk_eq, ENat.natCast_lt_natCast] at hz_ic
  have hq_z := hQfac (encFAC z)
  have hq_ne : QicTimeBounded (encFAC '' FAC) t' (encFAC z) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top c_Q) hq_z
  have hq_toNat : (QicTimeBounded (encFAC '' FAC) t' (encFAC z)).toNat ≤ c_Q := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hq_ne]
    exact hq_z
  have hk_toNat : (icTimeBounded (encFAC '' FAC) t (encFAC z)).toNat = k := by rw [hk_eq]; rfl
  have hdelta_ge : natRootFloor a_K b_K (encFAC z).length + 1 ≤
      deltaIc (encFAC '' FAC) t t' (encFAC z) := by
    rw [deltaIc_eq]
    rw [hk_toNat]
    omega
  have hz1 : (1 : ℝ) ≤ (encFAC z).length := by exact_mod_cast encFAC_length_pos z
  have hrpow1 : ((encFAC z).length : ℝ) ^ δ ≤
      ((encFAC z).length : ℝ) ^ ((a_K : ℝ) / b_K) :=
    Real.rpow_le_rpow_of_exponent_le hz1 hδK.le
  have hrpow2 : ((encFAC z).length : ℝ) ^ ((a_K : ℝ) / b_K) <
      (natRootFloor a_K b_K (encFAC z).length : ℝ) + 1 :=
    rpow_lt_succ_natRootFloor haK hbK habK (encFAC z).length
  have hdR : (natRootFloor a_K b_K (encFAC z).length : ℝ) + 1 ≤
      (deltaIc (encFAC '' FAC) t t' (encFAC z) : ℝ) := by exact_mod_cast hdelta_ge
  exact ⟨hzFAC, hrpow1.trans (hrpow2.le.trans hdR)⟩

/-- **Theorem 3 (`thm:infqueasy`)**: assuming `FactoringHard ε` (`ε > 0`) and `FAC ∈ BQP encFAC`,
there exist `δ > 0`, a monotone time-constructible bound `t(m) ≤ 2^{m^δ}` (eventually), and a
polynomial quantum bound `t'` such that infinitely many `φ ∈ SAT` satisfy
`Δic^{t, t'}(φ : SAT) ≥ |encCNF φ|^δ`. -/
theorem infinitely_many_queasy_sat {ε : ℝ} (hHard : FactoringHard ε) (hFAC : FAC ∈ BQP encFAC) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (t t' : ℕ → ℕ),
      TimeConstructible t ∧ Monotone t ∧ (∀ m, m + 1 ≤ t m) ∧
      (∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ)) ∧
      (∃ C_q D_q : ℕ, ∀ m, t' m ≤ C_q * (m + 1) ^ D_q) ∧
      Set.Infinite {φ : CNF ℕ | φ ∈ SAT ∧
        ((encCNF φ).length : ℝ) ^ δ ≤ (deltaIc (encCNF '' SAT) t t' (encCNF φ) : ℝ)} := by
  have heps1 : ε ≤ 1 := factoring_hard_le_one hHard
  obtain ⟨R, _hlen_R⟩ := facToSat_reduction
  obtain ⟨c_R0, d_R0, hcR0⟩ := R.computableInPolyTime_toFun.polyBounded_length.exists_le
  let C_R := max 1 c_R0
  let d_R := max 1 d_R0
  have hCR_ge : ∀ z, (encCNF (R.toFun z)).length ≤ C_R * ((encFAC z).length + 1) ^ d_R := fun z =>
    (hcR0 z).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  obtain ⟨c_fac, C_q0, D_q0, hQfac⟩ := BQP_subset_Qic_const facDec hFAC
  let t_q_fac : ℕ → ℕ := fun m => (C_q0 + 1) * (m + 1) ^ (D_q0 + 1)
  have htq_mono : Monotone t_q_fac := fun m₁ m₂ hm => by
    dsimp only [t_q_fac]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) _)
  have htq_ge : ∀ m, m + 1 ≤ t_q_fac m := fun m => by
    dsimp only [t_q_fac]
    exact (Nat.le_self_pow (Nat.succ_ne_zero D_q0) (m + 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos C_q0))
  have hQfac' : ∀ x : List Bool, QicTimeBounded (encFAC '' FAC) t_q_fac x ≤ c_fac := fun x => by
    refine (QicTimeBounded_anti_time (fun m => ?_) x).trans (hQfac x)
    dsimp only [t_q_fac]
    exact Nat.mul_le_mul (Nat.le_succ C_q0)
      (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ D_q0))
  obtain ⟨c_qr, C_g, d_g, C_qr, D_qr, hCg1, hdg1, hQsat⟩ :=
    QicTimeBounded_le_of_polyTimeInvertibleReduction_of_le cnfDecoder R c_fac
  let t' : ℕ → ℕ := fun m => C_qr * (t_q_fac (C_g * (m + 1) ^ d_g) + m + 1) ^ D_qr
  let c_Q := c_fac + c_qr
  have hQsat_bound : ∀ z : ℕ × List Bool,
      QicTimeBounded (encCNF '' SAT) t' (encCNF (R.toFun z)) ≤ c_Q := fun z => by
    have h1 := hQsat t_q_fac htq_mono htq_ge z (hQfac' (encFAC z))
    have h2 : QicTimeBounded (encFAC '' FAC) t_q_fac (encFAC z) + c_qr ≤ ↑c_fac + ↑c_qr :=
      add_le_add_left (hQfac' (encFAC z)) (c_qr : ℕ∞)
    exact h1.trans (h2.trans_eq (Nat.cast_add c_fac c_qr).symm)
  have ht'_poly : ∃ C_q D_q : ℕ, ∀ m, t' m ≤ C_q * (m + 1) ^ D_q := by
    let C_q := C_qr * ((C_q0 + 1) * (C_g + 1) ^ (D_q0 + 1) + 1) ^ D_qr
    let D_q := D_qr * (d_g * (D_q0 + 1) + 1)
    refine ⟨C_q, D_q, fun m => ?_⟩
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hcgm : C_g * (m + 1) ^ d_g + 1 ≤ (C_g + 1) * (m + 1) ^ d_g := by
      have : 1 ≤ (m + 1) ^ d_g := Nat.one_le_pow _ _ hm1
      nlinarith
    have hpow_g : (C_g * (m + 1) ^ d_g + 1) ^ (D_q0 + 1) ≤
        (C_g + 1) ^ (D_q0 + 1) * (m + 1) ^ (d_g * (D_q0 + 1)) := by
      calc (C_g * (m + 1) ^ d_g + 1) ^ (D_q0 + 1)
          ≤ ((C_g + 1) * (m + 1) ^ d_g) ^ (D_q0 + 1) := Nat.pow_le_pow_left hcgm _
        _ = (C_g + 1) ^ (D_q0 + 1) * ((m + 1) ^ d_g) ^ (D_q0 + 1) := Nat.mul_pow _ _ _
        _ = _ := by rw [← Nat.pow_mul]
    have htin : t_q_fac (C_g * (m + 1) ^ d_g) + m + 1 ≤
        ((C_q0 + 1) * (C_g + 1) ^ (D_q0 + 1) + 1) * (m + 1) ^ (d_g * (D_q0 + 1) + 1) := by
      have hm_le : m + 1 ≤ (m + 1) ^ (d_g * (D_q0 + 1) + 1) :=
        Nat.le_self_pow (by omega) _
      have hp_le : (m + 1) ^ (d_g * (D_q0 + 1)) ≤ (m + 1) ^ (d_g * (D_q0 + 1) + 1) :=
        Nat.pow_le_pow_right hm1 (Nat.le_succ _)
      dsimp only [t_q_fac]
      calc (C_q0 + 1) * (C_g * (m + 1) ^ d_g + 1) ^ (D_q0 + 1) + m + 1
          ≤ (C_q0 + 1) * ((C_g + 1) ^ (D_q0 + 1) * (m + 1) ^ (d_g * (D_q0 + 1) + 1)) +
              (m + 1) ^ (d_g * (D_q0 + 1) + 1) := by
            have h1 := Nat.mul_le_mul_left (C_q0 + 1) (hpow_g.trans (Nat.mul_le_mul_left _ hp_le))
            omega
        _ = ((C_q0 + 1) * (C_g + 1) ^ (D_q0 + 1) + 1) * (m + 1) ^ (d_g * (D_q0 + 1) + 1) := by
            ring
    dsimp only [t', C_q, D_q]
    calc C_qr * (t_q_fac (C_g * (m + 1) ^ d_g) + m + 1) ^ D_qr
        ≤ C_qr * (((C_q0 + 1) * (C_g + 1) ^ (D_q0 + 1) + 1) *
            (m + 1) ^ (d_g * (D_q0 + 1) + 1)) ^ D_qr :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htin D_qr)
      _ = C_qr * ((C_q0 + 1) * (C_g + 1) ^ (D_q0 + 1) + 1) ^ D_qr *
            (m + 1) ^ (D_qr * (d_g * (D_q0 + 1) + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (d_g * (D_q0 + 1) + 1) D_qr, mul_assoc]
  obtain ⟨C_f, d_f, hCf1, hdf1, hRed⟩ :=
    icTimeBounded_le_of_polyTimeReducible_fixedDeg facDec R.computableInPolyTime_toFun R.mem_iff
  obtain ⟨a_K, b_K, haK, hbK, -, hKε⟩ := pick_rational_between (r₁ := 0) (r₂ := ε) le_rfl hHard.1
  have habK : a_K ≤ b_K := nat_le_of_div_lt_one hbK (hKε.trans_le heps1)
  let δ : ℝ := ((a_K : ℝ) / b_K) / (2 * (d_R : ℝ))
  have hdR1 : 1 ≤ d_R := le_max_left _ _
  have hdR_pos : (0 : ℝ) < (d_R : ℝ) := by exact_mod_cast hdR1
  have hK_pos : 0 < (a_K : ℝ) / b_K := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδdR_eq : 2 * (δ * (d_R : ℝ)) = (a_K : ℝ) / b_K := by
    dsimp only [δ]
    field_simp
  have hδ_lt_eps : δ < ε := by
    have h1 : δ ≤ δ * (d_R : ℝ) := le_mul_of_one_le_right hδ0.le (by exact_mod_cast hdR1)
    have h2 : δ * (d_R : ℝ) < (a_K : ℝ) / b_K := by linarith
    exact (h1.trans_lt h2).trans hKε
  let up_t := min δ (ε / (2 * (d_f : ℝ)))
  have hup_pos : 0 < up_t := by
    have hε : 0 < ε := hHard.1
    have hdf_pos : (0 : ℝ) < (d_f : ℝ) := by exact_mod_cast hdf1
    exact lt_min hδ0 (by positivity)
  obtain ⟨a_t, b_t, hat, hbt, -, htu⟩ := pick_rational_between (r₁ := 0) (r₂ := up_t) le_rfl hup_pos
  have htd : (a_t : ℝ) / b_t < δ := htu.trans_le (min_le_left _ _)
  have hdf_t : (d_f : ℝ) * ((a_t : ℝ) / b_t) < ε / 2 := by
    have h1 : (a_t : ℝ) / b_t < ε / (2 * (d_f : ℝ)) := htu.trans_le (min_le_right _ _)
    have hdf_pos : (0 : ℝ) < (d_f : ℝ) := by exact_mod_cast hdf1
    calc (d_f : ℝ) * ((a_t : ℝ) / b_t)
        < (d_f : ℝ) * (ε / (2 * (d_f : ℝ))) := mul_lt_mul_of_pos_left h1 hdf_pos
      _ = ε / 2 := by field_simp
  have habt : a_t ≤ b_t := nat_le_of_div_lt_one hbt (htd.trans (hδ_lt_eps.trans_le heps1))
  obtain ⟨C_len, d_len, hne_top⟩ := icTimeBounded_ne_top_of_ge
  let C_s := max C_len 1
  let D_s := max d_len 1
  let t_sat : ℕ → ℕ := fun m => C_s * (pruningTime a_t b_t 0 m + 1) ^ D_s
  have htc_sat : TimeConstructible t_sat :=
    timeConstructible_poly_pruningTime a_t b_t 0 C_s D_s hat hbt habt (le_max_right _ _)
      (le_max_right _ _)
  have hmono_sat : Monotone t_sat := pruningTime_poly_mono hat hbt habt
  have hge_sat : ∀ m, m + 1 ≤ t_sat m :=
    pruningTime_poly_ge_succ a_t b_t C_s D_s (le_max_right _ _) (le_max_right _ _)
  have ht_sat_ev : ∀ᶠ m : ℕ in Filter.atTop, (t_sat m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) :=
    pruningTime_poly_eventually_le hat hbt (le_max_right _ _) htd
  obtain ⟨c_cl, C_r, D_r, hCr1, hDr1, hic_red⟩ := hRed htc_sat hmono_sat hge_sat
  let t_FAC : ℕ → ℕ := fun m => C_r * (t_sat (C_f * (m + 1) ^ d_f) + m + 1) ^ D_r
  have htc_FAC : TimeConstructible t_FAC :=
    timeConstructible_composed_pruningTime a_t b_t 0 C_f d_f C_s D_s C_r D_r
      hat hbt habt hCf1 hdf1 (le_max_right _ _) (le_max_right _ _) hCr1 hDr1
  have hmono_FAC : Monotone t_FAC := fun m₁ m₂ hm => by
    dsimp only [t_FAC]
    refine Nat.mul_le_mul_left C_r (Nat.pow_le_pow_left ?_ D_r)
    have hg : C_f * (m₁ + 1) ^ d_f ≤ C_f * (m₂ + 1) ^ d_f :=
      Nat.mul_le_mul_left C_f (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) d_f)
    have hts := hmono_sat hg
    omega
  let r_fac : ℝ := ((d_f : ℝ) * ((a_t : ℝ) / b_t) + ε) / 2
  have hr_fac_gt : (d_f : ℝ) * ((a_t : ℝ) / b_t) < r_fac := by
    dsimp only [r_fac]; linarith
  have hr_fac_lt : r_fac < ε := by
    dsimp only [r_fac]; linarith
  have hr_fac_pos : 0 < r_fac := by
    have : 0 < (d_f : ℝ) * ((a_t : ℝ) / b_t) := by positivity
    exact this.trans hr_fac_gt
  have ht_FAC_ev : ∀ᶠ m : ℕ in Filter.atTop, (t_FAC m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ r_fac) :=
    composed_pruningTime_eventually_le hat hbt habt hCf1 hdf1 hr_fac_gt
  have hinf_FAC := factoring_infinitely_many_high_ic_of_tc hHard haK hbK habK hKε
    htc_FAC hmono_FAC hr_fac_pos hr_fac_lt ht_FAC_ev (c_cl + c_Q)
  let M_cut := C_R * 2 ^ d_R
  have hinf_cut := set_infinite_filter_enc_length_ge encFAC hinf_FAC M_cut
  refine ⟨δ, hδ0, t_sat, t', htc_sat, hmono_sat, hge_sat, ht_sat_ev, ht'_poly, ?_⟩
  have himg_inf : (R.toFun '' {z : ℕ × List Bool |
      z ∈ {z : ℕ × List Bool | z ∈ FAC ∧
        ↑(natRootFloor a_K b_K (encFAC z).length + (c_cl + c_Q) + 1) <
          icTimeBounded (encFAC '' FAC) t_FAC (encFAC z)} ∧
      M_cut ≤ (encFAC z).length}).Infinite :=
    hinf_cut.image fun _ _ _ _ h => R.injective h
  refine himg_inf.mono ?_
  rintro φ ⟨z, ⟨⟨hzFAC, hz_ic⟩, hzm_cut⟩, rfl⟩
  refine ⟨(R.mem_iff z).mp hzFAC, ?_⟩
  have hic_le : icTimeBounded (encFAC '' FAC) t_FAC (encFAC z) ≤
      icTimeBounded (encCNF '' SAT) t_sat (encCNF (R.toFun z)) + c_cl := hic_red z
  have hne_sat : icTimeBounded (encCNF '' SAT) t_sat (encCNF (R.toFun z)) ≠ ⊤ :=
    hne_top (encCNF '' SAT) (pruningTime a_t b_t 0) (encCNF (R.toFun z)) C_s D_s
      (le_max_left _ _) (le_max_left _ _) (le_pruningTime a_t b_t 0 _)
  obtain ⟨k_sat, hk_sat_eq⟩ := Option.ne_none_iff_exists'.mp hne_sat
  change icTimeBounded (encCNF '' SAT) t_sat (encCNF (R.toFun z)) = ↑k_sat at hk_sat_eq
  have hlt_k : natRootFloor a_K b_K (encFAC z).length + c_Q + 1 < k_sat := by
    have h1 : (↑(natRootFloor a_K b_K (encFAC z).length + (c_cl + c_Q) + 1) : ℕ∞) <
        ↑k_sat + ↑c_cl := by
      refine hz_ic.trans_le ?_
      rw [← hk_sat_eq]
      exact hic_le
    rw [← Nat.cast_add, ENat.natCast_lt_natCast] at h1
    omega
  have hq_z := hQsat_bound z
  have hq_ne : QicTimeBounded (encCNF '' SAT) t' (encCNF (R.toFun z)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top c_Q) hq_z
  have hq_toNat : (QicTimeBounded (encCNF '' SAT) t' (encCNF (R.toFun z))).toNat ≤ c_Q := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hq_ne]
    exact hq_z
  have hk_toNat : (icTimeBounded (encCNF '' SAT) t_sat (encCNF (R.toFun z))).toNat = k_sat := by
    rw [hk_sat_eq]; rfl
  have hdelta_ge : natRootFloor a_K b_K (encFAC z).length + 1 ≤
      deltaIc (encCNF '' SAT) t_sat t' (encCNF (R.toFun z)) := by
    rw [deltaIc_eq]
    rw [hk_toNat]
    omega
  set m := (encFAC z).length
  have hM_cut_ge : 2 ≤ M_cut := by
    dsimp only [M_cut]
    have h1 : 1 ≤ C_R := le_max_left _ _
    have h2 : 2 ≤ 2 ^ d_R := Nat.le_self_pow (by dsimp [d_R]; omega) 2
    nlinarith
  have hm_ge2 : 2 ≤ m := hM_cut_ge.trans hzm_cut
  have hm_ge1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlenR_le : ((encCNF (R.toFun z)).length : ℝ) ≤
      (M_cut : ℝ) * (m : ℝ) ^ d_R := by
    have h1 : ((encCNF (R.toFun z)).length : ℝ) ≤ (C_R : ℝ) * (m + 1 : ℝ) ^ d_R := by
      exact_mod_cast hCR_ge z
    have hm12 : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) hm12 d_R
    rw [mul_pow] at hp
    calc ((encCNF (R.toFun z)).length : ℝ) ≤ (C_R : ℝ) * ((2 : ℝ) ^ d_R * (m : ℝ) ^ d_R) :=
          h1.trans (mul_le_mul_of_nonneg_left hp (by positivity))
      _ = (M_cut : ℝ) * (m : ℝ) ^ d_R := by dsimp only [M_cut]; push_cast; ring
  have hrpow_phi : ((encCNF (R.toFun z)).length : ℝ) ^ δ ≤
      ((M_cut : ℝ) * (m : ℝ) ^ d_R) ^ δ :=
    Real.rpow_le_rpow (by positivity) hlenR_le hδ0.le
  have hrpow_split : ((M_cut : ℝ) * (m : ℝ) ^ d_R) ^ δ =
      (M_cut : ℝ) ^ δ * (m : ℝ) ^ (δ * (d_R : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (m : ℝ) d_R, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hM_cut_rpow : (M_cut : ℝ) ^ δ ≤ (m : ℝ) ^ (δ * (d_R : ℝ)) := by
    have h1 : (M_cut : ℝ) ^ δ ≤ (m : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hzm_cut) hδ0.le
    have h2 : δ ≤ δ * (d_R : ℝ) := le_mul_of_one_le_right hδ0.le (by exact_mod_cast hdR1)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hm_ge1R h2)
  have hrpow_K : ((encCNF (R.toFun z)).length : ℝ) ^ δ ≤
      (m : ℝ) ^ ((a_K : ℝ) / b_K) := by
    calc ((encCNF (R.toFun z)).length : ℝ) ^ δ
        ≤ (M_cut : ℝ) ^ δ * (m : ℝ) ^ (δ * (d_R : ℝ)) := hrpow_phi.trans_eq hrpow_split
      _ ≤ (m : ℝ) ^ (δ * (d_R : ℝ)) * (m : ℝ) ^ (δ * (d_R : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_cut_rpow (by positivity)
      _ = (m : ℝ) ^ ((a_K : ℝ) / b_K) := by
          rw [← Real.rpow_add (by positivity), ← two_mul, hδdR_eq]
  have hrpow_nrf : (m : ℝ) ^ ((a_K : ℝ) / b_K) < (natRootFloor a_K b_K m : ℝ) + 1 :=
    rpow_lt_succ_natRootFloor haK hbK habK m
  have hdeltaR : (natRootFloor a_K b_K m : ℝ) + 1 ≤
      (deltaIc (encCNF '' SAT) t_sat t' (encCNF (R.toFun z)) : ℝ) := by
    exact_mod_cast hdelta_ge
  exact hrpow_K.trans (hrpow_nrf.le.trans hdeltaR)

/-- `BQTIME` variant of **Theorem 3** matching the `BQTIME(n^3)` Shor hypothesis in the paper. -/
theorem infinitely_many_queasy_sat_of_bqtime {ε : ℝ} (hHard : FactoringHard ε)
    (hFAC : FAC ∈ BQTIME encFAC (fun n => n ^ 3)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (t t' : ℕ → ℕ),
      TimeConstructible t ∧ Monotone t ∧ (∀ m, m + 1 ≤ t m) ∧
      (∀ᶠ m : ℕ in Filter.atTop, (t m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ)) ∧
      (∃ C_q D_q : ℕ, ∀ m, t' m ≤ C_q * (m + 1) ^ D_q) ∧
      Set.Infinite {φ : CNF ℕ | φ ∈ SAT ∧
        ((encCNF φ).length : ℝ) ^ δ ≤ (deltaIc (encCNF '' SAT) t t' (encCNF φ) : ℝ)} :=
  infinitely_many_queasy_sat hHard (BQTIME_subset_BQP _ hFAC)

/-! ### Section 4: Joint Non-Vacuity Witnesses -/

theorem witness_six_mem_FAC : (6, [true, true]) ∈ FAC := by
  have h6 : 2 ≤ 6 := by decide
  have hlpf : largestPrimeFactor 6 = 3 := by
    apply le_antisymm
    · have hp := largestPrimeFactor_prime h6
      have hd := largestPrimeFactor_dvd h6
      have hle6 : largestPrimeFactor 6 ≤ 6 := Nat.le_of_dvd (by decide) hd
      have hge2 : 2 ≤ largestPrimeFactor 6 := hp.two_le
      have hcases : largestPrimeFactor 6 = 2 ∨ largestPrimeFactor 6 = 3 ∨
          largestPrimeFactor 6 = 4 ∨ largestPrimeFactor 6 = 5 ∨
          largestPrimeFactor 6 = 6 := by omega
      rcases hcases with h | h | h | h | h
      · omega
      · omega
      · exfalso; rw [h] at hp; revert hp; decide
      · exfalso; rw [h] at hd; revert hd; decide
      · exfalso; rw [h] at hp; revert hp; decide
    · exact le_largestPrimeFactor_of_prime_dvd h6 (by decide) (by decide)
  refine ⟨h6, ?_⟩
  rw [hlpf]
  decide

theorem witness_sat_single_var : ([[(0, true)]] : CNF ℕ) ∈ SAT :=
  ⟨fun _ => true, rfl⟩

theorem witness_icTimeBounded_nonempty :
    ∃ C d : ℕ, icTimeBounded (encFAC '' FAC) (fun n => C * (n + 2) ^ d)
      (encFAC (6, [true, true])) ≠ ⊤ := by
  obtain ⟨C, d, hne⟩ := icTimeBounded_ne_top_of_ge
  exact ⟨C, d, hne (encFAC '' FAC) (fun n => n + 1) (encFAC (6, [true, true])) C d
    le_rfl le_rfl le_rfl⟩

end Papers.arxiv_2510_01953
