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

public import Papers.arxiv_2510_01953.PruningAndQueasy

import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extend-and-Prune Lemma and Queasy SAT Instances (Lemma 3 & Theorem 3)

This module formalizes Section 5.1 of "Formal Framework for Quantum Advantage":
1. Time-constructible sub-exponential bounds `pruningTime`, binary-string enumeration `allBitsLe`,
   and universal-simulation evaluator `acceptsInTime`.
2. **Lemma 3 (`lemma:pruning`)**: `factoring_infinitely_many_high_ic` and
   `factoring_infinitely_many_deltaIc`.
3. **Theorem 3 (`thm:infqueasy`)**: `infinitely_many_queasy_sat` assuming `FactoringHard ε` and
   `FAC ∈ BQP encFAC` (Shor's algorithm), together with joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

private theorem qSatComputableInO_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ d : ℕ, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 1) ^ d) (fun a => ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, k, State, _, tm, htm⟩ := hf
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨max dt ds, max ct cs + 1, ⟨k, State, inferInstance, tm, fun a => ?_⟩, fun a => ?_⟩
  · have hpow_t : ((encIn a).length + 1) ^ dt ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (Nat.le_succ _)
    have hpow_s : ((encIn a).length + 1) ^ ds ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans (Nat.le_succ _)
    refine ⟨(htm a).1, (htm a).2.1.mono ?_, (htm a).2.2.mono ?_⟩
    · exact (hct (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _)) hpow_t)
    · exact (hcs (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_right ct cs).trans (Nat.le_succ _)) hpow_s)
  · have hpow_t : ((encIn a).length + 1) ^ dt ≤ ((encIn a).length + 1) ^ max dt ds + 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans (Nat.le_succ _)
    exact (htm a).length_output_le.trans
      ((hct (encIn a).length).trans
        (Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _)) hpow_t))

/-! ### Section 1: Arithmetic Helpers and Time-Constructible `pruningTime` -/

private theorem nat_pow_le_const_add_two_pow (k : ℕ) :
    ∃ U : ℕ, ∀ u : ℕ, u ^ k ≤ U ^ k + 2 ^ u := by
  obtain ⟨U, hU⟩ := nat_pow_eventually_le_two_pow k
  refine ⟨U, fun u => ?_⟩
  rcases le_or_gt U u with h | h
  · exact (hU u h).trans (Nat.le_add_left _ _)
  · exact (Nat.pow_le_pow_left h.le k).trans (Nat.le_add_right _ _)

private theorem pow_length_encNat_le_linear (d : ℕ) :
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

/-- Concrete time-constructible sub-exponential bound `2 ^ ⌊m^{a₀/b₀}⌋ + (m + 1)^(D + 1) + 1`. -/
@[expose] def pruningTime (a₀ b₀ D m : ℕ) : ℕ :=
  2 ^ natRootFloor a₀ b₀ m + (m + 1) ^ (D + 1) + 1

theorem monotone_pruningTime {a₀ b₀ D : ℕ} (ha : 1 ≤ a₀) (hb : 1 ≤ b₀) (hab : a₀ ≤ b₀) :
    Monotone (pruningTime a₀ b₀ D) := by
  intro m₁ m₂ hm
  dsimp only [pruningTime]
  have h1 : 2 ^ natRootFloor a₀ b₀ m₁ ≤ 2 ^ natRootFloor a₀ b₀ m₂ :=
    Nat.pow_le_pow_right two_pos (natRootFloor_mono ha hb hab hm)
  have h2 : (m₁ + 1) ^ (D + 1) ≤ (m₂ + 1) ^ (D + 1) :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) (D + 1)
  omega

theorem le_pruningTime (a₀ b₀ D m : ℕ) : m + 1 ≤ pruningTime a₀ b₀ D m := by
  have h1 : m + 1 ≤ (m + 1) ^ (D + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero D) (m + 1)
  have h2 : (m + 1) ^ (D + 1) ≤ pruningTime a₀ b₀ D m := by
    dsimp only [pruningTime]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact h1.trans h2

theorem pruningTime_eventually_le {a₀ b₀ D : ℕ} {δ : ℝ} (ha : 1 ≤ a₀) (hb : 1 ≤ b₀)
    (hδ : (a₀ : ℝ) / b₀ < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, (pruningTime a₀ b₀ D m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
  have hr1 : 0 < (a₀ : ℝ) / b₀ := by positivity
  have hpoly := poly_mul_two_pow_eventually_le (c₁ := D + 2) (c₂ := 1) hr1 hδ
  filter_upwards [hpoly, Filter.eventually_ge_atTop 2] with m hm hm2
  have hu : (natRootFloor a₀ b₀ m : ℝ) ≤ (m : ℝ) ^ ((a₀ : ℝ) / b₀) :=
    natRootFloor_le_rpow hb m
  have hpow2 : ((2 ^ natRootFloor a₀ b₀ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ ((a₀ : ℝ) / b₀)) := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (natRootFloor a₀ b₀ m)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  have h1r : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * (m : ℝ) ^ ((a₀ : ℝ) / b₀)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hm3 : (3 : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have hpow_ge : (1 : ℝ) ≤ (m + 1 : ℝ) ^ (D + 1) := one_le_pow₀ (by linarith)
  calc (pruningTime a₀ b₀ D m : ℝ)
      = ((2 ^ natRootFloor a₀ b₀ m : ℕ) : ℝ) + ((m + 1 : ℝ) ^ (D + 1) + 1) := by
          simp [pruningTime]
          ring
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) * (m : ℝ) ^ ((a₀ : ℝ) / b₀)) +
          ((m + 1 : ℝ) ^ (D + 1) + 1) * (2 : ℝ) ^ ((1 : ℝ) * (m : ℝ) ^ ((a₀ : ℝ) / b₀)) := by
          refine add_le_add (by simpa [one_mul] using hpow2) ?_
          exact le_mul_of_one_le_right (by positivity) h1r
    _ ≤ ((m + 1 : ℝ) ^ (D + 2)) * (2 : ℝ) ^ ((1 : ℝ) * (m : ℝ) ^ ((a₀ : ℝ) / b₀)) := by
          have hle : 1 + ((m + 1 : ℝ) ^ (D + 1) + 1) ≤ (m + 1 : ℝ) ^ (D + 2) := by
            have h3p : (m + 1 : ℝ) ^ (D + 2) = (m + 1 : ℝ) ^ (D + 1) * (m + 1 : ℝ) := pow_succ _ _
            nlinarith
          nlinarith
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ δ) := by
          simpa using hm

theorem timeConstructible_pruningTime (a₀ b₀ : ℕ) :
    ∃ D : ℕ, TimeConstructible (pruningTime a₀ b₀ D) := by
  obtain ⟨D_r, hnrf⟩ := qSatComputableInO_of_polyTime (computableInPolyTime_natRootFloor a₀ b₀)
  have hnrf_len : ComputableInO (fun x : List Bool => natRootFloor a₀ b₀ x.length)
      encBits encUnary (fun x => (x.length + 1) ^ (D_r + 1))
      (fun x => (x.length + 1) ^ (D_r + 1)) := by
    have h := hnrf.comp ComputableInO.lengthUnary
    refine h.mono 2 (fun x => ?_) (fun x => ?_)
    · simp only [encUnary_apply, List.length_replicate]
      have hx : x.length ≤ (x.length + 1) ^ (D_r + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero D_r) _)
      have hpow : (x.length + 1) ^ D_r ≤ (x.length + 1) ^ (D_r + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D_r)
      omega
    · simp only [encUnary_apply, List.length_replicate]
      have hx : x.length ≤ (x.length + 1) ^ (D_r + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero D_r) _)
      have hpow : (x.length + 1) ^ D_r ≤ (x.length + 1) ^ (D_r + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D_r)
      omega
  have hexp : ComputableInO (fun x : List Bool => 2 ^ natRootFloor a₀ b₀ x.length)
      encBits encNat (fun x => (x.length + 1) ^ (D_r + 1))
      (fun x => (x.length + 1) ^ (D_r + 1)) := by
    have h := ((ComputableInDegree.two_pow_length encUnary).inO_one.comp hnrf_len).of_enc_eq
      (encC := encNat) (g := fun x : List Bool => 2 ^ natRootFloor a₀ b₀ x.length) fun x => by
        simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
    refine h.mono 2 (fun x => ?_) (fun x => ?_) <;>
    · simp only [encUnary_apply, List.length_replicate]
      have h1 : natRootFloor a₀ b₀ x.length ≤ (x.length + 1) ^ (D_r + 1) :=
        (natRootFloor_le _ _ _).trans
          ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero D_r) _))
      omega
  have hpolyB : ComputableInPolyTime (fun m : ℕ => (m + 1) ^ (D_r + 1) + 1) encNat encNat := by
    have h1 := ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (.const 1)
    have hpow := ComputableInPolyTime.binary_pow' h1 (.const (D_r + 1))
    exact ComputableInPolyTime.binary_add' hpow (.const 1)
  obtain ⟨d_b, hB_bin⟩ := qSatComputableInO_of_polyTime hpolyB
  obtain ⟨C_b, hCb⟩ := pow_length_encNat_le_linear d_b
  have hB : ComputableInO (fun x : List Bool => (x.length + 1) ^ (D_r + 1) + 1)
      encBits encNat (fun x => x.length + 1) (fun x => x.length + 1) :=
    (hB_bin.comp ComputableInO.lengthNat).mono (C_b + 1)
      (fun x => by have := hCb x.length; change _ ≤ _; nlinarith)
      (fun x => by have := hCb x.length; change _ ≤ _; nlinarith)
  have hadd_poly :
      ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)
  obtain ⟨d_a, hadd⟩ := qSatComputableInO_of_polyTime hadd_poly
  have hcomb := (hadd.comp (hexp.prod hB)).of_enc_eq
    (encC := encNat) (g := fun x : List Bool => pruningTime a₀ b₀ D_r x.length) fun x => by
      simp only [Function.comp_apply, pruningTime]
      congr 1
  obtain ⟨U_a, hUa⟩ := nat_pow_le_const_add_two_pow d_a
  obtain ⟨C_a, hCa⟩ := pow_length_encNat_le_linear d_a
  let M_a := (4 * D_r + 16) ^ (2 * d_a) * (U_a ^ d_a + C_a + 1) + 4
  have hbnd (x : List Bool) :
      (x.length + 1) ^ (D_r + 1) + (x.length + 1) +
        ((encPair encNat encNat
          (2 ^ natRootFloor a₀ b₀ x.length, (x.length + 1) ^ (D_r + 1) + 1)).length + 1) ^ d_a ≤
        M_a * pruningTime a₀ b₀ D_r x.length + M_a := by
    let u := natRootFloor a₀ b₀ x.length
    let n := x.length
    have hA_len : (encNat (2 ^ u)).length ≤ u + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      rw [Nat.pow_succ]; have := Nat.one_le_pow u 2 two_pos; omega
    have hB_len : (encNat ((n + 1) ^ (D_r + 1) + 1)).length ≤
        (D_r + 1) * ((encNat n).length + 1) + 2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      have hn : n + 1 ≤ 2 * 2 ^ (encNat n).length := by
        have := Nat.lt_size_self n
        rw [encNat_apply, Nat.size_eq_bits_len] at *
        omega
      have hn' : n + 1 ≤ 2 ^ ((encNat n).length + 1) := by rw [Nat.pow_succ]; omega
      have hp : (n + 1) ^ (D_r + 1) ≤ 2 ^ ((D_r + 1) * ((encNat n).length + 1)) := by
        calc (n + 1) ^ (D_r + 1) ≤ (2 ^ ((encNat n).length + 1)) ^ (D_r + 1) :=
              Nat.pow_le_pow_left hn' _
          _ = 2 ^ (((encNat n).length + 1) * (D_r + 1)) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ ((D_r + 1) * ((encNat n).length + 1)) := by rw [Nat.mul_comm]
      have hpos := Nat.one_le_pow ((D_r + 1) * ((encNat n).length + 1)) 2 two_pos
      calc (n + 1) ^ (D_r + 1) + 1
          ≤ 2 ^ ((D_r + 1) * ((encNat n).length + 1)) +
              2 ^ ((D_r + 1) * ((encNat n).length + 1)) := Nat.add_le_add hp hpos
        _ < 2 ^ ((D_r + 1) * ((encNat n).length + 1) + 2) := by
            rw [Nat.pow_succ 2, Nat.pow_succ 2]; omega
    have hpair_le :
        (encPair encNat encNat (2 ^ u, (n + 1) ^ (D_r + 1) + 1)).length + 1 ≤
          (4 * D_r + 16) * (u + ((encNat n).length + 1)) := by
      rw [length_encPair]
      have h1 : 1 ≤ (encNat n).length + 1 := Nat.succ_pos _
      calc 2 * (encNat (2 ^ u)).length + 1 + (encNat ((n + 1) ^ (D_r + 1) + 1)).length + 1
          ≤ 2 * (u + 1) + 1 + ((D_r + 1) * ((encNat n).length + 1) + 2) + 1 := by omega
        _ = 2 * u + (D_r + 1) * ((encNat n).length + 1) + 6 := by ring
        _ ≤ 2 * u + (D_r + 1) * ((encNat n).length + 1) + 6 * ((encNat n).length + 1) := by
            nlinarith
        _ ≤ (4 * D_r + 16) * u + (4 * D_r + 16) * ((encNat n).length + 1) := by nlinarith
        _ = (4 * D_r + 16) * (u + ((encNat n).length + 1)) := by ring
    have hpow_le :
        ((encPair encNat encNat (2 ^ u, (n + 1) ^ (D_r + 1) + 1)).length + 1) ^ d_a ≤
          (4 * D_r + 16) ^ d_a * (2 ^ d_a * (u ^ d_a + ((encNat n).length + 1) ^ d_a)) := by
      have hadd2 : ∀ a b : ℕ, (a + b) ^ d_a ≤ 2 ^ d_a * (a ^ d_a + b ^ d_a) := fun a b => by
        rcases le_total a b with h | h
        · calc (a + b) ^ d_a ≤ (2 * b) ^ d_a := Nat.pow_le_pow_left (by omega) _
            _ = 2 ^ d_a * b ^ d_a := Nat.mul_pow _ _ _
            _ ≤ 2 ^ d_a * (a ^ d_a + b ^ d_a) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        · calc (a + b) ^ d_a ≤ (2 * a) ^ d_a := Nat.pow_le_pow_left (by omega) _
            _ = 2 ^ d_a * a ^ d_a := Nat.mul_pow _ _ _
            _ ≤ 2 ^ d_a * (a ^ d_a + b ^ d_a) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      calc ((encPair encNat encNat (2 ^ u, (n + 1) ^ (D_r + 1) + 1)).length + 1) ^ d_a
          ≤ ((4 * D_r + 16) * (u + ((encNat n).length + 1))) ^ d_a := Nat.pow_le_pow_left hpair_le _
        _ = (4 * D_r + 16) ^ d_a * (u + ((encNat n).length + 1)) ^ d_a := Nat.mul_pow _ _ _
        _ ≤ (4 * D_r + 16) ^ d_a * (2 ^ d_a * (u ^ d_a + ((encNat n).length + 1) ^ d_a)) :=
            Nat.mul_le_mul_left _ (hadd2 _ _)
    have hua := hUa u
    have hca := hCa n
    have h2pow : 2 ^ d_a ≤ (4 * D_r + 16) ^ d_a := Nat.pow_le_pow_left (by omega) _
    have hlin : n + 1 ≤ (n + 1) ^ (D_r + 1) := Nat.le_self_pow (Nat.succ_ne_zero D_r) _
    have h2u_le : 2 ^ u ≤ pruningTime a₀ b₀ D_r n := by
      dsimp only [pruningTime]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hpow_pt : (n + 1) ^ (D_r + 1) ≤ pruningTime a₀ b₀ D_r n := by
      dsimp only [pruningTime]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have hp1 : (n + 1) ^ (D_r + 1) + (n + 1) ≤ 2 * pruningTime a₀ b₀ D_r n := by
      have := Nat.add_le_add hpow_pt (hlin.trans hpow_pt)
      omega
    have hpt1 : 1 ≤ pruningTime a₀ b₀ D_r n := Nat.one_le_pow u 2 two_pos |>.trans h2u_le
    have hsum_P : U_a ^ d_a + 2 ^ u + C_a * (n + 1) ≤
        (U_a ^ d_a + C_a + 1) * pruningTime a₀ b₀ D_r n := by
      calc U_a ^ d_a + 2 ^ u + C_a * (n + 1)
          ≤ U_a ^ d_a * pruningTime a₀ b₀ D_r n + 1 * pruningTime a₀ b₀ D_r n +
              C_a * pruningTime a₀ b₀ D_r n :=
            Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hpt1) (by simpa using h2u_le))
              (Nat.mul_le_mul_left C_a (hlin.trans hpow_pt))
        _ = (U_a ^ d_a + C_a + 1) * pruningTime a₀ b₀ D_r n := by ring
    have hpow_coef : (4 * D_r + 16) ^ d_a * 2 ^ d_a ≤ (4 * D_r + 16) ^ (2 * d_a) := by
      calc (4 * D_r + 16) ^ d_a * 2 ^ d_a ≤ (4 * D_r + 16) ^ d_a * (4 * D_r + 16) ^ d_a :=
            Nat.mul_le_mul_left _ h2pow
        _ = (4 * D_r + 16) ^ (2 * d_a) := by rw [← Nat.pow_add, two_mul]
    have hterm2 :
        ((encPair encNat encNat (2 ^ u, (n + 1) ^ (D_r + 1) + 1)).length + 1) ^ d_a ≤
          (4 * D_r + 16) ^ (2 * d_a) * ((U_a ^ d_a + C_a + 1) * pruningTime a₀ b₀ D_r n) := by
      calc _ ≤ (4 * D_r + 16) ^ d_a * (2 ^ d_a * (U_a ^ d_a + 2 ^ u + C_a * (n + 1))) :=
            hpow_le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hua hca)))
        _ = ((4 * D_r + 16) ^ d_a * 2 ^ d_a) * (U_a ^ d_a + 2 ^ u + C_a * (n + 1)) := by ring
        _ ≤ (4 * D_r + 16) ^ (2 * d_a) * ((U_a ^ d_a + C_a + 1) * pruningTime a₀ b₀ D_r n) :=
            Nat.mul_le_mul hpow_coef hsum_P
    calc (n + 1) ^ (D_r + 1) + (n + 1) +
          ((encPair encNat encNat (2 ^ u, (n + 1) ^ (D_r + 1) + 1)).length + 1) ^ d_a
        ≤ 2 * pruningTime a₀ b₀ D_r n +
            (4 * D_r + 16) ^ (2 * d_a) * ((U_a ^ d_a + C_a + 1) * pruningTime a₀ b₀ D_r n) :=
          Nat.add_le_add hp1 hterm2
      _ = ((4 * D_r + 16) ^ (2 * d_a) * (U_a ^ d_a + C_a + 1) + 2) * pruningTime a₀ b₀ D_r n := by
          ring
      _ ≤ M_a * pruningTime a₀ b₀ D_r n :=
          Nat.mul_le_mul_right _ (by dsimp only [M_a]; omega)
      _ ≤ M_a * pruningTime a₀ b₀ D_r n + M_a := Nat.le_add_right _ _
  exact ⟨D_r, TimeConstructible.of_computableInO M_a hcomb
    (s := fun n => M_a * pruningTime a₀ b₀ D_r n + M_a) hbnd hbnd⟩

/-! ### Section 2: Enumerating All Bit Strings of Length `≤ K` (`allBitsLe`) -/

/-- One-bit extension step enumerating `false :: w` and `true :: w` for each `w ∈ l`. -/
@[expose] def extendBits (l : List (List Bool)) : List (List Bool) :=
  l.flatMap fun w => [false :: w, true :: w]

/-- All bit strings of length at most `k`. -/
@[expose] def allBitsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => allBitsLe k ++ extendBits^[k + 1] [[]]

private theorem mem_extendBits_iff {b : Bool} {w : List Bool} {l : List (List Bool)} :
    (b :: w) ∈ extendBits l ↔ w ∈ l := by
  simp only [extendBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil]
  constructor
  · rintro ⟨w', hw', h | h | h⟩
    · cases h; exact hw'
    · cases h; exact hw'
    · cases h
  · intro hw
    cases b
    · exact ⟨w, hw, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr (Or.inl rfl)⟩

private theorem mem_iterate_extendBits_of_length (k : ℕ) (w : List Bool) (hw : w.length = k) :
    w ∈ extendBits^[k] [[]] := by
  induction k generalizing w with
  | zero => simp [List.length_eq_zero_iff.mp hw]
  | succ k ih =>
    cases w with
    | nil => simp at hw
    | cons b tl =>
      rw [Function.iterate_succ_apply', mem_extendBits_iff]
      exact ih tl (by simpa using hw)

theorem mem_allBitsLe_of_length_le {k : ℕ} {w : List Bool} (hw : w.length ≤ k) :
    w ∈ allBitsLe k := by
  induction k with
  | zero => simp [allBitsLe, List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
  | succ k ih =>
    rw [allBitsLe, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hw) with h | h
    · exact Or.inl (ih (Nat.lt_succ_iff.mp h))
    · exact Or.inr (mem_iterate_extendBits_of_length (k + 1) w h)

private theorem length_iterate_extendBits (k : ℕ) : (extendBits^[k] [[]]).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', extendBits, List.length_flatMap]
    have hconst : ∀ l : List (List Bool),
        (l.map (fun w => [false :: w, true :: w].length)).sum = 2 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl]; simp; ring
    rw [hconst, ih, Nat.pow_succ, Nat.mul_comm]

private theorem mem_iterate_extendBits_length {k : ℕ} {w : List Bool}
    (hw : w ∈ extendBits^[k] [[]]) : w.length = k := by
  induction k generalizing w with
  | zero => simp only [Function.iterate_zero_apply, List.mem_singleton] at hw; simp [hw]
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hw
    simp only [extendBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil] at hw
    obtain ⟨w', hw', rfl | rfl | h⟩ := hw
    · simp [ih hw']
    · simp [ih hw']
    · cases h

theorem mem_allBitsLe_length {k : ℕ} {w : List Bool} (hw : w ∈ allBitsLe k) : w.length ≤ k := by
  induction k with
  | zero => simp only [allBitsLe, List.mem_singleton] at hw; simp [hw]
  | succ k ih =>
    rw [allBitsLe, List.mem_append] at hw
    rcases hw with h | h
    · exact (ih h).trans (Nat.le_succ _)
    · exact (mem_iterate_extendBits_length h).le

theorem length_allBitsLe_le (k : ℕ) : (allBitsLe k).length ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [allBitsLe]
  | succ k ih =>
    rw [allBitsLe, List.length_append, length_iterate_extendBits, Nat.pow_succ]
    omega

theorem computableInO_allBitsLe :
    ∃ D_e : ℕ, ComputableInO allBitsLe encUnary (encList encBits)
      (fun k => (k + 1) ^ D_e * 2 ^ (D_e * k)) (fun k => (k + 1) ^ D_e * 2 ^ (D_e * k)) := by
  let S_t := Option (ℕ × List (List Bool) × List (List Bool))
  let encS : S_t ↪ List Bool :=
    encOption (encPair encUnary (encPair (encList encBits) (encList encBits)))
  let enumStep : S_t → S_t
    | some (rem, cur, acc) =>
      if rem = 0 then none
      else
        let nxt := extendBits cur
        some (rem - 1, nxt, acc ++ nxt)
    | none => none
  have hstep_poly : ComputableInPolyTime enumStep encS encS := by
    let encB0 := encPair encUnary (encPair (encList encBits) (encList encBits))
    have hrem : ComputableInPolyTime (fun q : ℕ × List (List Bool) × List (List Bool) => q.1)
        encB0 encUnary := ComputableInPolyTime.fst _ _
    have hcur : ComputableInPolyTime (fun q : ℕ × List (List Bool) × List (List Bool) => q.2.1)
        encB0 (encList encBits) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hacc : ComputableInPolyTime (fun q : ℕ × List (List Bool) × List (List Bool) => q.2.2)
        encB0 (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hzero := (ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary)
      .id' (.const 0)).comp hrem
    have hext : ComputableInPolyTime extendBits (encList encBits) (encList encBits) := by
      unfold extendBits; fun_prop
    have hnxt := hext.comp hcur
    have hpred := ComputableInDegree.unary_pred.computableInPolyTime
    have hnext := (ComputableInPolyTime.optionSome encB0).comp
      ((hpred.comp hrem).prod
        (hnxt.prod ((ComputableInPolyTime.listAppend encBits).comp (hacc.prod hnxt))))
    have hite := ComputableInPolyTime.ite' hzero (.const (encOut := encS) none) hnext
    have hbranch : ComputableInPolyTime
        (fun q : ℕ × List (List Bool) × List (List Bool) =>
          if q.1 = 0 then (none : S_t)
          else some (q.1 - 1, extendBits q.2.1, q.2.2 ++ extendBits q.2.1))
        encB0 encS := by
      rw [show (fun q : ℕ × List (List Bool) × List (List Bool) =>
          if q.1 = 0 then (none : S_t)
          else some (q.1 - 1, extendBits q.2.1, q.2.2 ++ extendBits q.2.1)) =
          fun q => if ((fun x : ℕ => x == 0) ∘ fun q : ℕ × _ => q.1) q = true then none else
            some (q.1 - 1, extendBits q.2.1, q.2.2 ++ extendBits q.2.1) from
        funext fun q => by cases hq : q.1 <;> simp [hq]]
      exact hite
    have hsome := hbranch.comp (ComputableInPolyTime.snd encS encB0)
    have hfn : (fun s : S_t => Option.elim s none fun q =>
        if q.1 = 0 then (none : S_t)
        else some (q.1 - 1, extendBits q.2.1, q.2.2 ++ extendBits q.2.1)) =
        enumStep := by
      funext s; cases s <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput .id' (.const none) hsome
  obtain ⟨ts, ss, hts, hss, ks, Qs, _, tms, htms⟩ := hstep_poly
  obtain ⟨cts, dts, hcts⟩ := Cslib.polynomiallyBounded_iff_le.mp hts
  obtain ⟨css, dss, hcss⟩ := Cslib.polynomiallyBounded_iff_le.mp hss
  let Ds := max dts dss
  let Cs := max cts css + 1
  have hc_base : ComputableInTimeAndSpace enumStep encS encS
      (fun a => Cs * ((encS a).length + 1) ^ Ds)
      (fun a => Cs * ((encS a).length + 1) ^ Ds) :=
    ⟨ks, Qs, inferInstance, tms, fun a => ⟨(htms a).1,
      (htms a).2.1.mono ((hcts _).trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))),
      (htms a).2.2.mono ((hcss _).trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))⟩⟩
  obtain ⟨c_td, htd⟩ := hc_base.exists_computableTidilyInTimeAndSpace
  let rEnum : S_t → ℕ
    | some (rem, _, _) => rem
    | none => 0
  have hr : ∀ a : S_t, IsLeast {n | encS (enumStep^[n + 1] a) = []} (rEnum a) := by
    intro a
    suffices ∀ k : ℕ, ∀ s : S_t, rEnum s = k →
        IsLeast {n | encS (enumStep^[n + 1] s) = []} k from this (rEnum a) a rfl
    intro k
    induction k with
    | zero =>
      intro s hs
      rcases s with _ | ⟨rem, cur, acc⟩
      · exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
      · have h0 : rem = 0 := hs
        subst h0
        exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      intro s hs
      rcases s with _ | ⟨rem, cur, acc⟩
      · cases hs
      · have hr_pos : rem = k + 1 := hs
        subst hr_pos
        have hst1 : enumStep (some (k + 1, cur, acc)) =
            some (k, extendBits cur, acc ++ extendBits cur) := by
          simp [enumStep]
        have ih1 := ih (some (k, extendBits cur, acc ++ extendBits cur)) rfl
        refine ⟨?_, fun n hn_mem => ?_⟩
        · change encS (enumStep^[k + 1 + 1] (some (k + 1, cur, acc))) = []
          rw [Function.iterate_succ_apply, hst1]
          exact ih1.1
        · cases n with
          | zero =>
            change encS (enumStep^[0 + 1] (some (k + 1, cur, acc))) = [] at hn_mem
            rw [Function.iterate_one, hst1] at hn_mem
            dsimp only [encS] at hn_mem
            rw [encOption_some] at hn_mem
            cases hn_mem
          | succ n =>
            change encS (enumStep^[n + 1 + 1] (some (k + 1, cur, acc))) = [] at hn_mem
            rw [Function.iterate_succ_apply, hst1] at hn_mem
            exact Nat.succ_le_succ (ih1.2 hn_mem)
  obtain ⟨c_it, hit⟩ := ComputableTidilyInTimeAndSpace.iterateWhile htd hr
  let eInit : ℕ → S_t := fun k => some (k, [[]], [[]])
  let eFin : S_t → List (List Bool)
    | some (_, _, acc) => acc
    | none => []
  have hinv_e (k i : ℕ) (hik : i ≤ k) :
      enumStep^[i] (eInit k) = some (k - i, extendBits^[i] [[]], allBitsLe i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hk1 : k - i ≠ 0 := by omega
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [enumStep, hk1, ↓reduceIte, allBitsLe]
      rw [Function.iterate_succ_apply']
      congr 2
  have heq_all (k : ℕ) : eFin (enumStep^[rEnum (eInit k)] (eInit k)) = allBitsLe k := by
    change eFin (enumStep^[k] (eInit k)) = allBitsLe k
    rw [hinv_e k k le_rfl]
  have hinit_poly : ComputableInPolyTime eInit encUnary encS := by
    let encB0 := encPair encUnary (encPair (encList encBits) (encList encBits))
    exact (ComputableInPolyTime.optionSome encB0).comp
      (ComputableInPolyTime.id'.prod (.const ([[]], [[]])))
  have hfin_poly : ComputableInPolyTime eFin encS (encList encBits) := by
    let encB0 := encPair encUnary (encPair (encList encBits) (encList encBits))
    have hsome := ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd encUnary _)).comp (ComputableInPolyTime.snd encS encB0)
    have hfn : (fun s : S_t => Option.elim s [] fun q => q.2.2) = eFin := by
      funext s; cases s <;> rfl
    rw [← hfn]
    exact ComputableInPolyTime.optionElimWithInput .id' (.const []) hsome
  obtain ⟨D_i, hinit_O⟩ := qSatComputableInO_of_polyTime hinit_poly
  obtain ⟨D_f, hfin_O⟩ := qSatComputableInO_of_polyTime hfin_poly
  have hit_ts := hit.computableInTimeAndSpace
  have hit_O : ComputableInO (fun a => enumStep^[rEnum a] a) encS encS
      (fun a => (rEnum a + 1) * ((Finset.Iic (rEnum a)).sup
        (fun n => 2 * (Cs * ((encS (enumStep^[n] a)).length + 1) ^ Ds) +
          3 * (Cs * ((encS (enumStep^[n] a)).length + 1) ^ Ds) + c_td) +
        c_it * ((Finset.Iic (rEnum a)).sup (fun n => (encS (enumStep^[n] a)).length) + 1)))
      (fun a => (c_it + 1) * ((Finset.Iic (rEnum a)).sup
        (fun n => c_td * (Cs * ((encS (enumStep^[n] a)).length + 1) ^ Ds + 1)) +
        (Finset.Iic (rEnum a)).sup (fun n => (encS (enumStep^[n] a)).length) + 1)) :=
    ComputableInO.of_bounds hit_ts 1
      (fun a => by rw [one_mul]; exact Nat.le_add_right _ _)
      (fun a => by
        rw [one_mul]
        exact (Nat.mul_le_mul_right _ (Nat.le_succ c_it)).trans (Nat.le_add_right _ _))
      fun a => by
        have hl : (encS (enumStep^[rEnum a] a)).length ≤
            (Finset.Iic (rEnum a)).sup (fun n => (encS (enumStep^[n] a)).length) :=
          Finset.le_sup (f := fun n => (encS (enumStep^[n] a)).length) (Finset.mem_Iic.mpr le_rfl)
        nlinarith
  have hcomp := (hfin_O.comp (hit_O.comp hinit_O)).of_enc_eq (g := allBitsLe) fun k => by
    dsimp only [Function.comp_def]; rw [heq_all k]
  have hlen_encList_bits : ∀ l : List (List Bool), ∀ B : ℕ,
      (∀ w ∈ l, w.length ≤ B) → (encList encBits l).length ≤ l.length * (2 * B + 2) := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
      have ha := hB a List.mem_cons_self
      have hl := ih fun w hw => hB w (List.mem_cons_of_mem a hw)
      calc 2 * a.length + 1 + (encList encBits l).length
          ≤ (2 * B + 2) + l.length * (2 * B + 2) := by omega
        _ = (l.length + 1) * (2 * B + 2) := by ring
  have hlen_s (k i : ℕ) (hi : i ≤ k) :
      (encS (enumStep^[i] (eInit k))).length ≤ 40 * (k + 1) * 2 ^ k := by
    rw [hinv_e k i hi]
    have hcur : (encList encBits (extendBits^[i] [[]])).length ≤ 2 ^ i * (2 * i + 2) :=
      (hlen_encList_bits _ i fun w hw => (mem_iterate_extendBits_length hw).le).trans_eq
        (by rw [length_iterate_extendBits])
    have hacc : (encList encBits (allBitsLe i)).length ≤ 2 ^ (i + 1) * (2 * i + 2) :=
      (hlen_encList_bits _ i fun w hw => mem_allBitsLe_length hw).trans
        (Nat.mul_le_mul_right _ (length_allBitsLe_le i))
    have hpowi : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hi
    have hpowi1 : 2 ^ (i + 1) ≤ 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
    dsimp only [encS]
    rw [encOption_some, List.length_cons, length_encPair, length_encPair,
      encUnary_apply, List.length_replicate]
    have hmul1 : 2 ^ i * (2 * i + 2) ≤ 2 ^ k * (2 * k + 2) :=
      Nat.mul_le_mul hpowi (by omega)
    have hmul2 : 2 ^ (i + 1) * (2 * i + 2) ≤ (2 * 2 ^ k) * (2 * k + 2) :=
      Nat.mul_le_mul hpowi1 (by omega)
    have hk1 : k ≤ (k + 1) * 2 ^ k := (Nat.le_succ k).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow k 2 two_pos))
    have h1p : 1 ≤ (k + 1) * 2 ^ k :=
      Nat.mul_pos (Nat.succ_pos k) (Nat.one_le_pow k 2 two_pos)
    dsimp only
    have hr0 : (2 * 2 ^ k) * (2 * k + 2) = 2 * (2 ^ k * (2 * k + 2)) := by ring
    have hr1 : 2 ^ k * (2 * k + 2) = 2 * ((k + 1) * 2 ^ k) := by ring
    have hr2 : 40 * ((k + 1) * 2 ^ k) = 40 * (k + 1) * 2 ^ k := by ring
    omega
  let D_e := max D_i (max (Ds + 2) D_f) + 2
  have hpow_b (k d : ℕ) (hd : d ≤ D_e) :
      (40 * (k + 1) * 2 ^ k + 1) ^ d ≤
        41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := by
    have h12k : 1 ≤ (k + 1) * 2 ^ k :=
      Nat.mul_pos (Nat.succ_pos k) (Nat.one_le_pow k 2 two_pos)
    have hbase : 40 * (k + 1) * 2 ^ k + 1 ≤ 41 * ((k + 1) * 2 ^ k) := by nlinarith
    calc (40 * (k + 1) * 2 ^ k + 1) ^ d
        ≤ (41 * ((k + 1) * 2 ^ k)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 41 ^ d * ((k + 1) ^ d * (2 ^ k) ^ d) := by rw [Nat.mul_pow, Nat.mul_pow]
      _ = 41 ^ d * ((k + 1) ^ d * 2 ^ (d * k)) := by rw [← Nat.pow_mul, Nat.mul_comm k d]
      _ ≤ 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd)
            (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos k) hd)
              (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right k hd)))
  have hpow_all (k d : ℕ) (hd : d ≤ D_e) :
      ((encS (enumStep^[rEnum (eInit k)] (eInit k))).length + 1) ^ d ≤
        41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen_s k k le_rfl) 1) d).trans (hpow_b k d hd)
  let K_e := 41 ^ D_e * (5 * Cs + c_td + c_it + 2) * (c_it + 1) * (c_td * (Cs + 1) + 2) + 10
  refine ⟨D_e, hcomp.mono K_e (fun k => ?_) (fun k => ?_)⟩
  · dsimp only [Function.comp_def]
    have h1 : (k + 1) ^ D_i ≤ (k + 1) ^ D_e * 2 ^ (D_e * k) :=
      (Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ two_pos))
    have hsup1 : (Finset.Iic k).sup (fun n => (encS (enumStep^[n] (eInit k))).length) ≤
        40 * (k + 1) * 2 ^ k := Finset.sup_le fun n hn => hlen_s k n (Finset.mem_Iic.mp hn)
    have hsup2 :
        (Finset.Iic k).sup (fun n =>
          2 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) +
            3 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) + c_td) ≤
          (5 * Cs + c_td) * 41 ^ D_e * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k)) := by
      refine Finset.sup_le fun n hn => ?_
      have hs := hlen_s k n (Finset.mem_Iic.mp hn)
      have hp : ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds ≤
          41 ^ D_e * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k)) := by
        have h1' : (40 * (k + 1) * 2 ^ k + 1) ^ Ds ≤
            41 ^ Ds * ((k + 1) ^ Ds * 2 ^ (Ds * k)) := by
          have h12k : 1 ≤ (k + 1) * 2 ^ k :=
            Nat.mul_pos (Nat.succ_pos k) (Nat.one_le_pow k 2 two_pos)
          have hbase : 40 * (k + 1) * 2 ^ k + 1 ≤ 41 * ((k + 1) * 2 ^ k) := by nlinarith
          calc (40 * (k + 1) * 2 ^ k + 1) ^ Ds ≤ (41 * ((k + 1) * 2 ^ k)) ^ Ds :=
                Nat.pow_le_pow_left hbase Ds
            _ = 41 ^ Ds * ((k + 1) ^ Ds * 2 ^ (Ds * k)) := by
                rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k Ds]
        refine (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) Ds).trans (h1'.trans ?_)
        gcongr <;> omega
      let Y := 41 ^ D_e * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k))
      have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.one_le_pow D_e 41 (by omega))
        (Nat.mul_pos (Nat.one_le_pow (Ds + 2) (k + 1) (Nat.succ_pos k))
          (Nat.one_le_pow ((Ds + 2) * k) 2 two_pos))
      calc 2 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) +
            3 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) + c_td
          = 5 * Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds + c_td := by ring
        _ ≤ 5 * Cs * Y + c_td * Y :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.le_mul_of_pos_right _ hY1)
        _ = (5 * Cs + c_td) * 41 ^ D_e * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k)) := by
            dsimp [Y]; ring
    have hDs_k : (k + 1) * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k)) ≤
        (k + 1) ^ D_e * 2 ^ (D_e * k) := by
      have h1' : (k + 1) * (k + 1) ^ (Ds + 2) = (k + 1) ^ (Ds + 3) := by ring
      rw [← Nat.mul_assoc, h1']
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos k) (by omega))
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right k (by omega)))
    have hsup1_k : (k + 1) * (40 * (k + 1) * 2 ^ k + 1) ≤
        41 * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := by
      have h12k : 1 ≤ (k + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos k) (Nat.one_le_pow _ _ two_pos)
      have hbase : 40 * (k + 1) * 2 ^ k + 1 ≤ 41 * ((k + 1) * 2 ^ k) := by nlinarith
      have hk2 : (k + 1) ^ 2 ≤ (k + 1) ^ D_e := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
      have h2k : 2 ^ k ≤ 2 ^ (D_e * k) :=
        Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left k (by omega))
      calc (k + 1) * (40 * (k + 1) * 2 ^ k + 1) ≤ (k + 1) * (41 * ((k + 1) * 2 ^ k)) :=
            Nat.mul_le_mul_left _ hbase
        _ = 41 * ((k + 1) ^ 2 * 2 ^ k) := by ring
        _ ≤ 41 * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hk2 h2k)
    have hfin := hpow_all k D_f (by omega)
    have hr_eq : rEnum (eInit k) = k := rfl
    rw [hr_eq, encUnary_apply, List.length_replicate]
    have hterm_mid :
        (k + 1) * ((Finset.Iic k).sup (fun n =>
            2 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) +
              3 * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds) + c_td) +
          c_it * ((Finset.Iic k).sup (fun n => (encS (enumStep^[n] (eInit k))).length) + 1)) ≤
          (5 * Cs + c_td) * 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) +
            c_it * (41 * ((k + 1) ^ D_e * 2 ^ (D_e * k))) := by
      calc (k + 1) * ((Finset.Iic k).sup _ + c_it * ((Finset.Iic k).sup _ + 1))
          ≤ (k + 1) * ((5 * Cs + c_td) * 41 ^ D_e * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k)) +
              c_it * (40 * (k + 1) * 2 ^ k + 1)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hsup2
                (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsup1 1)))
        _ = (5 * Cs + c_td) * 41 ^ D_e * ((k + 1) * ((k + 1) ^ (Ds + 2) * 2 ^ ((Ds + 2) * k))) +
              c_it * ((k + 1) * (40 * (k + 1) * 2 ^ k + 1)) := by ring
        _ ≤ (5 * Cs + c_td) * 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) +
              c_it * (41 * ((k + 1) ^ D_e * 2 ^ (D_e * k))) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hDs_k) (Nat.mul_le_mul_left _ hsup1_k)
    refine (Nat.add_le_add (Nat.add_le_add h1 hterm_mid) hfin).trans ?_
    let X := (k + 1) ^ D_e * 2 ^ (D_e * k)
    have h41 : 1 ≤ 41 ^ D_e := Nat.one_le_pow D_e 41 (by omega)
    have h41_ge : 41 ≤ 41 ^ D_e := Nat.le_self_pow (by omega : D_e ≠ 0) 41
    have hcoef_t : 1 + (5 * Cs + c_td) * 41 ^ D_e + c_it * 41 + 41 ^ D_e ≤ K_e := by
      have hA : c_it * 41 ≤ 41 ^ D_e * c_it :=
        (Nat.mul_comm c_it 41).le.trans (Nat.mul_le_mul_right c_it h41_ge)
      have h2f : 1 ≤ (c_it + 1) * (c_td * (Cs + 1) + 2) :=
        Nat.mul_pos (Nat.succ_pos _) (by omega)
      dsimp only [K_e]
      calc 1 + (5 * Cs + c_td) * 41 ^ D_e + c_it * 41 + 41 ^ D_e
          ≤ 41 ^ D_e + (5 * Cs + c_td) * 41 ^ D_e + 41 ^ D_e * c_it + 41 ^ D_e := by omega
        _ = 41 ^ D_e * (5 * Cs + c_td + c_it + 2) := by ring
        _ = 41 ^ D_e * (5 * Cs + c_td + c_it + 2) * 1 := (mul_one _).symm
        _ ≤ 41 ^ D_e * (5 * Cs + c_td + c_it + 2) * ((c_it + 1) * (c_td * (Cs + 1) + 2)) :=
            Nat.mul_le_mul_left _ h2f
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.le_add_right _ 10
    calc X + ((5 * Cs + c_td) * 41 ^ D_e * X + c_it * (41 * X)) + 41 ^ D_e * X
        = (1 + (5 * Cs + c_td) * 41 ^ D_e + c_it * 41 + 41 ^ D_e) * X := by ring
      _ ≤ K_e * X := Nat.mul_le_mul_right _ hcoef_t
      _ ≤ K_e * (X + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · dsimp only [Function.comp_def]
    have h1 : (k + 1) ^ D_i ≤ (k + 1) ^ D_e * 2 ^ (D_e * k) :=
      (Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ two_pos))
    have hsup1 : (Finset.Iic k).sup (fun n => (encS (enumStep^[n] (eInit k))).length) ≤
        40 * (k + 1) * 2 ^ k := Finset.sup_le fun n hn => hlen_s k n (Finset.mem_Iic.mp hn)
    have hsup3 :
        (Finset.Iic k).sup (fun n =>
          c_td * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds + 1)) ≤
          c_td * (Cs + 1) * 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := by
      refine Finset.sup_le fun n hn => ?_
      have hs := hlen_s k n (Finset.mem_Iic.mp hn)
      have hp := (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) Ds).trans
        (hpow_b k Ds (by omega))
      let Y := 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k))
      have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.one_le_pow D_e 41 (by omega))
        (Nat.mul_pos (Nat.one_le_pow D_e (k + 1) (Nat.succ_pos k))
          (Nat.one_le_pow (D_e * k) 2 two_pos))
      calc c_td * (Cs * ((encS (enumStep^[n] (eInit k))).length + 1) ^ Ds + 1)
          ≤ c_td * (Cs * Y + Y) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hp) hY1)
        _ = c_td * (Cs + 1) * 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := by
              dsimp [Y]; ring
    have hk_le : 40 * (k + 1) * 2 ^ k ≤ 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) := by
      have hk : k + 1 ≤ (k + 1) ^ D_e := Nat.le_self_pow (by omega) _
      have h2 : 2 ^ k ≤ 2 ^ (D_e * k) :=
        Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left k (by omega))
      have h41 : 40 ≤ 41 ^ D_e := by
        have := Nat.le_self_pow (by omega : D_e ≠ 0) 41
        omega
      calc 40 * (k + 1) * 2 ^ k = 40 * ((k + 1) * 2 ^ k) := Nat.mul_assoc _ _ _
        _ ≤ 41 ^ D_e * ((k + 1) * 2 ^ k) := Nat.mul_le_mul_right _ h41
        _ ≤ 41 ^ D_e * ((k + 1) ^ D_e * 2 ^ (D_e * k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h2)
    have hfin := hpow_all k D_f (by omega)
    have hr_eq : rEnum (eInit k) = k := rfl
    rw [hr_eq, encUnary_apply, List.length_replicate]
    refine (Nat.add_le_add (Nat.add_le_add h1
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add hsup3 (hsup1.trans hk_le)) 1))) hfin).trans ?_
    let X := (k + 1) ^ D_e * 2 ^ (D_e * k)
    have h41 : 1 ≤ 41 ^ D_e := Nat.one_le_pow D_e 41 (by omega)
    have hpos1 : 1 ≤ 5 * Cs + c_td + c_it + 2 := by omega
    have hpos2 : 1 ≤ c_td * (Cs + 1) + 2 := by omega
    have hcoef1 : 1 + (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e) + 41 ^ D_e ≤
        K_e := by
      have h2f : 2 ≤ 5 * Cs + c_td + c_it + 2 := by omega
      have hterm1 : (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e) ≤
          41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) := by
        calc (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e)
            = 41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 1)) := by ring
          _ ≤ 41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) := by gcongr; omega
      have hterm2 : 1 + 41 ^ D_e ≤ 41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) := by
        have h2c : 2 ≤ (c_it + 1) * (c_td * (Cs + 1) + 2) :=
          calc 2 = 1 * 2 := by decide
            _ ≤ (c_it + 1) * (c_td * (Cs + 1) + 2) :=
                Nat.mul_le_mul (Nat.succ_pos _) (by omega)
        calc 1 + 41 ^ D_e ≤ 41 ^ D_e * 2 := by omega
          _ ≤ 41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) :=
              Nat.mul_le_mul_left _ h2c
      dsimp only [K_e]
      calc 1 + (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e) + 41 ^ D_e
          = (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e) + (1 + 41 ^ D_e) := by ring
        _ ≤ 41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) +
              41 ^ D_e * ((c_it + 1) * (c_td * (Cs + 1) + 2)) := Nat.add_le_add hterm1 hterm2
        _ = 41 ^ D_e * 2 * (c_it + 1) * (c_td * (Cs + 1) + 2) := by ring
        _ ≤ 41 ^ D_e * (5 * Cs + c_td + c_it + 2) * (c_it + 1) * (c_td * (Cs + 1) + 2) := by gcongr
        _ ≤ _ := Nat.le_add_right _ 10
    have hcoef2 : c_it + 1 ≤ K_e := by
      dsimp only [K_e]
      have h1' : 1 ≤ 41 ^ D_e * (5 * Cs + c_td + c_it + 2) := Nat.mul_pos h41 hpos1
      calc c_it + 1 = 1 * (c_it + 1) * 1 := by ring
        _ ≤ 41 ^ D_e * (5 * Cs + c_td + c_it + 2) * (c_it + 1) * (c_td * (Cs + 1) + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h1') hpos2
        _ ≤ _ := Nat.le_add_right _ 10
    calc X + (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e * X + 41 ^ D_e * X + 1) + 41 ^ D_e * X
        = (1 + (c_it + 1) * (c_td * (Cs + 1) * 41 ^ D_e + 41 ^ D_e) + 41 ^ D_e) * X +
            (c_it + 1) := by ring
      _ ≤ K_e * X + K_e := Nat.add_le_add (Nat.mul_le_mul_right _ hcoef1) hcoef2
      _ = K_e * (X + 1) := by ring

/-! ### Section 3: Universal Evaluator `evalProgramTrue` and `acceptsInTime` -/

/-- Exact Boolean predicate testing whether `evalInSteps P tw w = some true`. -/
@[expose] def evalProgramTrue (P w : List Bool) (tw : ℕ) : Bool :=
  match evalInSteps P tw w with
  | some true => true
  | _ => false

theorem evalProgramTrue_iff (P w : List Bool) (tw : ℕ) :
    evalProgramTrue P w tw = true ↔ evalInSteps P tw w = some true := by
  unfold evalProgramTrue
  cases evalInSteps P tw w with
  | none => simp
  | some b => cases b <;> simp

/-- Time-bounded acceptance predicate `evalInTime P t w = some true`. -/
@[expose] def acceptsInTime (t : ℕ → ℕ) (P w : List Bool) : Bool :=
  evalProgramTrue P w (t w.length)

theorem acceptsInTime_iff (t : ℕ → ℕ) (P w : List Bool) :
    acceptsInTime t P w = true ↔ evalInTime P t w = some true := by
  rw [acceptsInTime, evalInTime_eq_evalInSteps, evalProgramTrue_iff]

private def evalQPre (q : (List Bool × List Bool) × ℕ) : Universal.Desc × List ℕ :=
  (Universal.decodeDesc (unframe (condUniversalTMProgram q.1.1 q.1.2)),
   (dropFrame (condUniversalTMProgram q.1.1 q.1.2)).map eBit)

private lemma evalProgramTrue_arith_bound
    (D1 D2 c_arg c_un C_pre C_u K_u B T qLen eInLen eDescLen lmax eOutLen logT1 : ℕ)
    (hB2 : 2 ≤ B) (hT1 : 1 ≤ T) (hlogT2 : logT1 ≤ T)
    (hQlen_BT : qLen + 1 ≤ 8 * (B * T))
    (hpre_arg : eInLen ≤ c_arg * ((qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) + 1))
    (hdesc_le : eDescLen ≤ eInLen) (hlmax : lmax ≤ 1)
    (hhun : eOutLen ≤ c_un * (((qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) +
      (eInLen + (eDescLen + lmax + 2) ^ 6 * (T * logT1))) + 1))
    (hM_le : 11 * c_arg * 8 ^ D1 + 4 ≤ C_pre)
    (h11_le : 11 * 8 ^ D1 ≤ C_pre)
    (hCu : C_pre ^ 6 * 3 ≤ C_u)
    (hKu : C_u + (c_un * C_u + c_un + 1) ^ D2 ≤ K_u) :
    ((qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) +
      (eInLen + (eDescLen + lmax + 2) ^ 6 * (T * logT1))) + (eOutLen + 1) ^ D2 ≤
    K_u * (B ^ ((max D1 1 * 6 + 3) * (D2 + 1)) * T ^ ((max D1 1 * 6 + 3) * (D2 + 1)) + 1) := by
  let D_pre := max D1 1 * 6 + 3
  let D_u := D_pre * (D2 + 1)
  have hBT1 : 1 ≤ B * T := Nat.mul_pos (by omega) hT1
  have hBT_pow1 : 1 ≤ (B * T) ^ max D1 1 := Nat.one_le_pow _ _ hBT1
  have h8_pow1 : 1 ≤ 8 ^ D1 := Nat.one_le_pow _ _ (by omega)
  have hQ_pow : (qLen + 1) ^ D1 ≤ 8 ^ D1 * (B * T) ^ max D1 1 := by
    calc (qLen + 1) ^ D1 ≤ (8 * (B * T)) ^ D1 := Nat.pow_le_pow_left hQlen_BT D1
      _ = 8 ^ D1 * (B * T) ^ D1 := Nat.mul_pow _ _ _
      _ ≤ 8 ^ D1 * (B * T) ^ max D1 1 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBT1 (le_max_left _ _))
  have hQ1 : qLen ≤ 8 * 8 ^ D1 * (B * T) ^ max D1 1 := by
    have h1' : qLen ≤ 8 * (B * T) := by omega
    have h2' : B * T ≤ (B * T) ^ max D1 1 := Nat.le_self_pow (by omega) _
    calc qLen ≤ 8 * (B * T) := h1'
      _ ≤ 8 * (B * T) ^ max D1 1 := Nat.mul_le_mul_left 8 h2'
      _ = 8 * 1 * (B * T) ^ max D1 1 := by ring
      _ ≤ 8 * 8 ^ D1 * (B * T) ^ max D1 1 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h8_pow1)
  have h1_8pow : 1 ≤ 8 ^ D1 * (B * T) ^ max D1 1 := Nat.mul_pos h8_pow1 hBT_pow1
  have harg_sum :
      (qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) + 1 ≤
      11 * 8 ^ D1 * (B * T) ^ max D1 1 := by
    calc (qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) + 1
        ≤ 8 ^ D1 * (B * T) ^ max D1 1 +
            (8 ^ D1 * (B * T) ^ max D1 1 + 8 * 8 ^ D1 * (B * T) ^ max D1 1) +
            8 ^ D1 * (B * T) ^ max D1 1 :=
          Nat.add_le_add (Nat.add_le_add hQ_pow (Nat.add_le_add hQ_pow hQ1)) h1_8pow
      _ = 11 * 8 ^ D1 * (B * T) ^ max D1 1 := by ring
  let M_Arg := 11 * c_arg * 8 ^ D1 + 1
  have hein_BT : eInLen ≤ M_Arg * (B * T) ^ max D1 1 := by
    calc eInLen ≤ c_arg * (11 * 8 ^ D1 * (B * T) ^ max D1 1) :=
          hpre_arg.trans (Nat.mul_le_mul_left c_arg harg_sum)
      _ = (11 * c_arg * 8 ^ D1) * (B * T) ^ max D1 1 := by ring
      _ ≤ M_Arg * (B * T) ^ max D1 1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hmain_bt :
      ((qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) +
        (eInLen + (eDescLen + lmax + 2) ^ 6 * (T * logT1))) ≤
      C_u * (B * T) ^ D_pre := by
    have hbase : eDescLen + lmax + 2 ≤ (M_Arg + 3) * (B * T) ^ max D1 1 := by
      have h3bt : 3 ≤ 3 * (B * T) ^ max D1 1 := by omega
      calc eDescLen + lmax + 2 ≤ (M_Arg * (B * T) ^ max D1 1 + 1) + 2 :=
            Nat.add_le_add (Nat.add_le_add (hdesc_le.trans hein_BT) hlmax) le_rfl
        _ = M_Arg * (B * T) ^ max D1 1 + 3 := by ring
        _ ≤ M_Arg * (B * T) ^ max D1 1 + 3 * (B * T) ^ max D1 1 :=
            Nat.add_le_add_left h3bt _
        _ = (M_Arg + 3) * (B * T) ^ max D1 1 := by ring
    have hpow6 : (eDescLen + lmax + 2) ^ 6 ≤
        (M_Arg + 3) ^ 6 * (B * T) ^ (max D1 1 * 6) := by
      refine (Nat.pow_le_pow_left hbase 6).trans ?_
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have htlog : T * logT1 ≤ (B * T) ^ 2 := by
      have h1' : T ≤ B * T := Nat.le_mul_of_pos_left T (by omega)
      have h2' : logT1 ≤ B * T := hlogT2.trans h1'
      exact Nat.mul_le_mul h1' h2' |>.trans_eq (sq _).symm
    have hterm2 : (eDescLen + lmax + 2) ^ 6 * (T * logT1) ≤
        (M_Arg + 3) ^ 6 * (B * T) ^ (max D1 1 * 6 + 2) := by
      calc _ ≤ ((M_Arg + 3) ^ 6 * (B * T) ^ (max D1 1 * 6)) * (B * T) ^ 2 :=
            Nat.mul_le_mul hpow6 htlog
        _ = (M_Arg + 3) ^ 6 * ((B * T) ^ (max D1 1 * 6) * (B * T) ^ 2) := by ring
        _ = (M_Arg + 3) ^ 6 * (B * T) ^ (max D1 1 * 6 + 2) := by rw [← Nat.pow_add]
    have hM_le' : M_Arg + 3 ≤ C_pre := hM_le
    have hp_le : max D1 1 ≤ D_pre := by dsimp only [D_pre]; omega
    have hp_le2 : max D1 1 * 6 + 2 ≤ D_pre := by dsimp only [D_pre]; omega
    have hsum_pre : (qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) ≤
        11 * 8 ^ D1 * (B * T) ^ D_pre :=
      calc _ ≤ 11 * 8 ^ D1 * (B * T) ^ max D1 1 := le_trans (Nat.le_succ _) harg_sum
        _ ≤ 11 * 8 ^ D1 * (B * T) ^ D_pre :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBT1 hp_le)
    have h3' : eInLen ≤ M_Arg * (B * T) ^ D_pre :=
      hein_BT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBT1 hp_le))
    have h4' : (eDescLen + lmax + 2) ^ 6 * (T * logT1) ≤ C_pre ^ 6 * (B * T) ^ D_pre :=
      hterm2.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hM_le' 6)
        (Nat.pow_le_pow_right hBT1 hp_le2))
    have h11_le6 : 11 * 8 ^ D1 ≤ C_pre ^ 6 :=
      h11_le.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    have hM_le6 : M_Arg ≤ C_pre ^ 6 :=
      (Nat.le_add_right M_Arg 3).trans (hM_le'.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
    have h11_bt : 11 * 8 ^ D1 * (B * T) ^ D_pre ≤ C_pre ^ 6 * (B * T) ^ D_pre :=
      Nat.mul_le_mul_right _ h11_le6
    have hM_bt : M_Arg * (B * T) ^ D_pre ≤ C_pre ^ 6 * (B * T) ^ D_pre :=
      Nat.mul_le_mul_right _ hM_le6
    calc _ ≤ 11 * 8 ^ D1 * (B * T) ^ D_pre +
            (M_Arg * (B * T) ^ D_pre + C_pre ^ 6 * (B * T) ^ D_pre) :=
          Nat.add_le_add hsum_pre (Nat.add_le_add h3' h4')
      _ ≤ C_pre ^ 6 * (B * T) ^ D_pre +
            (C_pre ^ 6 * (B * T) ^ D_pre + C_pre ^ 6 * (B * T) ^ D_pre) :=
          Nat.add_le_add h11_bt (Nat.add_le_add hM_bt le_rfl)
      _ = C_pre ^ 6 * 3 * (B * T) ^ D_pre := by ring
      _ ≤ C_u * (B * T) ^ D_pre := Nat.mul_le_mul_right _ hCu
  have hBT_pre : 1 ≤ (B * T) ^ D_pre := Nat.one_le_pow _ _ hBT1
  have hout_le : eOutLen + 1 ≤ (c_un * C_u + c_un + 1) * (B * T) ^ D_pre := by
    have harg_un :
        ((qLen + 1) ^ D1 + ((qLen + 1) ^ D1 + qLen) +
          (eInLen + (eDescLen + lmax + 2) ^ 6 * (T * logT1))) + 1 ≤
        (C_u + 1) * (B * T) ^ D_pre := by
      calc _ ≤ C_u * (B * T) ^ D_pre + 1 := Nat.add_le_add_right hmain_bt 1
        _ ≤ C_u * (B * T) ^ D_pre + (B * T) ^ D_pre := Nat.add_le_add_left hBT_pre _
        _ = (C_u + 1) * (B * T) ^ D_pre := by ring
    have h1' : eOutLen ≤ c_un * ((C_u + 1) * (B * T) ^ D_pre) :=
      hhun.trans (Nat.mul_le_mul_left c_un harg_un)
    calc eOutLen + 1 ≤ c_un * ((C_u + 1) * (B * T) ^ D_pre) + (B * T) ^ D_pre :=
          Nat.add_le_add h1' hBT_pre
      _ = (c_un * C_u + c_un + 1) * (B * T) ^ D_pre := by ring
  have hpost_pow : (eOutLen + 1) ^ D2 ≤
      (c_un * C_u + c_un + 1) ^ D2 * (B * T) ^ (D_pre * D2) := by
    calc _ ≤ ((c_un * C_u + c_un + 1) * (B * T) ^ D_pre) ^ D2 := Nat.pow_le_pow_left hout_le D2
      _ = (c_un * C_u + c_un + 1) ^ D2 * ((B * T) ^ D_pre) ^ D2 := Nat.mul_pow _ _ _
      _ = (c_un * C_u + c_un + 1) ^ D2 * (B * T) ^ (D_pre * D2) := by rw [← Nat.pow_mul]
  have hpow_mono1 : (B * T) ^ D_pre ≤ (B * T) ^ D_u :=
    Nat.pow_le_pow_right hBT1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos D2))
  have hpow_mono2 : (B * T) ^ (D_pre * D2) ≤ (B * T) ^ D_u :=
    Nat.pow_le_pow_right hBT1 (Nat.mul_le_mul_left _ (Nat.le_succ D2))
  have hterm_pre := hmain_bt.trans (Nat.mul_le_mul_left _ hpow_mono1)
  have hterm_post := hpost_pow.trans (Nat.mul_le_mul_left _ hpow_mono2)
  calc _ ≤ C_u * (B * T) ^ D_u + (c_un * C_u + c_un + 1) ^ D2 * (B * T) ^ D_u :=
        Nat.add_le_add hterm_pre hterm_post
    _ = (C_u + (c_un * C_u + c_un + 1) ^ D2) * (B * T) ^ D_u := by ring
    _ ≤ K_u * (B * T) ^ D_u := Nat.mul_le_mul_right _ hKu
    _ = K_u * (B ^ D_u * T ^ D_u) := by rw [Nat.mul_pow]
    _ ≤ K_u * (B ^ D_u * T ^ D_u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

private def evalPostFn (res : List ℕ × Bool) : Bool :=
  res.2 && (res.1.map (· != 0) == [true])

private theorem computableInPolyTime_evalQPre :
    ComputableInPolyTime evalQPre
      (encPair (encPair encBits encBits) encNat)
      (encPair Universal.eDesc (encList encUnary)) := by
  obtain ⟨dd, ed, hdeg_d⟩ := Universal.exists_computableInDegree_decodeDesc
  let encQ := encPair (encPair encBits encBits) encNat
  have hebit : ComputableInPolyTime (⇑eBit) encBool encUnary := by
    rw [show ⇑eBit = fun b : Bool => if b then 1 else 0 from
      funext fun b => by cases b <;> rfl]
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.id' (encIn := encBool))
      (.const (1 : ℕ)) (.const (0 : ℕ))
  have hp : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1) encQ encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2) encQ encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcond : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => condUniversalTMProgram q.1.1 q.1.2)
      encQ encBits := by
    have huf := ComputableInPolyTime.unframe.comp hp
    have hdf := ComputableInPolyTime.dropFrame.comp hp
    have hfr2 := ComputableInPolyTime.frame.comp huf
    have hpr : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => encPair encBits encBits (dropFrame q.1.1, q.1.2))
        encQ encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (hdf.prod hw)
    simpa only [condUniversalTMProgram, Function.comp_def] using hfr2.bitsAppend hpr
  have hdesc := hdeg_d.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hcond)
  have hdrop : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        dropFrame (condUniversalTMProgram q.1.1 q.1.2))
      encQ (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.dropFrame.comp hcond)
  have hinp : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        (dropFrame (condUniversalTMProgram q.1.1 q.1.2)).map eBit)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hdrop
      (by simpa only [Function.comp_def] using
        hebit.comp (ComputableInPolyTime.snd encQ encBool))
  exact hdesc.prod hinp

private theorem computableInPolyTime_evalPostFn :
    ComputableInPolyTime evalPostFn Universal.eOut encBool := by
  have hmap_poly : ComputableInPolyTime (fun l : List ℕ => l.map (· != 0))
      (encList encUnary) encBits := by
    have hb : ComputableInPolyTime (fun u : ℕ => u != 0) encUnary encBool := by
      have h0 := ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary) .id' (.const 0)
      rw [show (fun u : ℕ => u != 0) = not ∘ (fun u : ℕ => u == 0) from
        funext fun u => by cases u <;> simp]
      exact ComputableInPolyTime.bool_not.comp h0
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
        (hb.comp (ComputableInPolyTime.snd (encList encUnary) encUnary)))
  have hq1 := ComputableInPolyTime.fst (encList encUnary) encBool
  have hq2 := ComputableInPolyTime.snd (encList encUnary) encBool
  have hlist_eq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  have ht1 : ComputableInPolyTime
      (fun res : List ℕ × Bool => res.1.map (· != 0) == [true]) Universal.eOut encBool := by
    rw [show (fun res : List ℕ × Bool => res.1.map (· != 0) == [true]) =
      fun res => decide (res.1.map (· != 0) = [true]) from funext fun res => hlist_eq _ _]
    exact (hmap_poly.comp hq1).decide_eq' (.const [true])
  exact ComputableInPolyTime.bool_and.comp (hq2.prod ht1)

private theorem computableInO_evalProgramTrue :
    ∃ D_u : ℕ, ComputableInO
      (fun q : (List Bool × List Bool) × ℕ => evalProgramTrue q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encNat) encBool
      (fun q => (q.1.1.length + q.1.2.length + 2) ^ D_u * (q.2 + 1) ^ D_u)
      (fun q => (q.1.1.length + q.1.2.length + 2) ^ D_u * (q.2 + 1) ^ D_u) := by
  let encQ := encPair (encPair encBits encBits) encNat
  obtain ⟨D1, hpre⟩ := qSatComputableInO_of_polyTime computableInPolyTime_evalQPre
  obtain ⟨D2, hpost⟩ := qSatComputableInO_of_polyTime computableInPolyTime_evalPostFn
  have htw : ComputableInO (fun q : (List Bool × List Bool) × ℕ => q.2) encQ encNat
      (fun q => (encQ q).length) (fun q => (encQ q).length) :=
    ComputableInO.snd _ _
  have harg := (ComputableInO.fst' hpre).prod ((ComputableInO.snd' hpre).prod htw)
  have huniv := Universal.computableInO_universal_nlogn.comp harg
  have hboth := (hpost.comp huniv).of_enc_eq (encC := encBool)
    (g := fun q : (List Bool × List Bool) × ℕ => evalProgramTrue q.1.1 q.1.2 q.2) fun q => by
    congr 1
    have hpair (p : List ℕ × Bool) :
        (match (match Option.map (List.map (· != 0))
            (if p.2 = true then some p.1 else none) with
            | some [true] => some true
            | some [false] => some false
            | _ => none) with
          | some true => true
          | _ => false) =
          evalPostFn p := by
      rcases p with ⟨out, halted⟩
      dsimp only [evalPostFn]
      cases halted
      · simp
      · rcases out with _ | ⟨u, _ | ⟨v, l⟩⟩
        · simp
        · by_cases hu : u = 0
          · simp [hu]
          · simp [bne_iff_ne.mpr hu]
        · simp
    dsimp only [Function.comp_def, evalProgramTrue]
    rw [evalInSteps_eq]
    dsimp only [condUniversalTMRunFor, universalTMRunFor, Universal.Desc.runFor,
      Universal.universal, evalQPre]
    exact hpair _
  obtain ⟨c_arg, -, harg_len⟩ := harg
  obtain ⟨c_un, -, hun_len⟩ := huniv
  let D_pre := max D1 1 * 6 + 3
  let D_u := D_pre * (D2 + 1)
  let C_pre := 11 * (c_arg + 1) * 8 ^ D1 + 4
  let C_u := C_pre ^ 6 * 3
  let K_u := C_u + (c_un * C_u + c_un + 1) ^ D2
  have hbound (q : (List Bool × List Bool) × ℕ) :
      (((encQ q).length + 1) ^ D1 + (((encQ q).length + 1) ^ D1 + (encQ q).length) +
        ((Universal.eIn ((evalQPre q).1, (evalQPre q).2, q.2)).length +
        (Universal.descLen ((evalQPre q).1, (evalQPre q).2, q.2).1 +
          listMax id ((evalQPre q).1, (evalQPre q).2, q.2).2.1 + 2) ^ 6 *
          ((((evalQPre q).1, (evalQPre q).2, q.2).2.2 + 1) *
          (Nat.log 2 (((evalQPre q).1, (evalQPre q).2, q.2).2.2 + 1) + 1)))) +
      ((Universal.eOut (Universal.universal
        ((evalQPre q).1, (evalQPre q).2, q.2))).length + 1) ^ D2 ≤
      K_u * ((q.1.1.length + q.1.2.length + 2) ^ D_u * (q.2 + 1) ^ D_u + 1) := by
    dsimp only [Universal.descLen]
    let B := q.1.1.length + q.1.2.length + 2
    let T := q.2 + 1
    let decP := (evalQPre q).1
    let inpP := (evalQPre q).2
    have hnq_le : (encNat q.2).length ≤ q.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hlogT2 : Nat.log 2 T + 1 ≤ T := by
      have := Nat.log_lt_self 2 (by omega : T ≠ 0)
      omega
    have hQlen_BT : (encQ q).length + 1 ≤ 8 * (B * T) := by
      have hQ1 : (encQ q).length + 1 ≤ 4 * B + T + 4 := by
        simp only [encQ, length_encPair, encBits_apply]
        omega
      have hB2 : 2 ≤ B := by dsimp [B]; omega
      have hT1 : 1 ≤ T := by dsimp [T]; omega
      have h1 : B ≤ B * T := Nat.le_mul_of_pos_right B hT1
      have h2 : T ≤ B * T := Nat.le_mul_of_pos_left T (by omega)
      have h3 : 4 ≤ 2 * (B * T) := by
        calc 4 = 2 * 2 := by decide
          _ ≤ 2 * (B * 1) := Nat.mul_le_mul_left 2 (by omega)
          _ ≤ 2 * (B * T) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B hT1)
      omega
    have hlmax : listMax id inpP ≤ 1 := by
      refine listMax_le fun m hm => ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
      cases b <;> decide
    have hdesc_le : (Universal.eDesc decP).length ≤ (Universal.eIn (decP, inpP, q.2)).length := by
      simp only [Universal.eIn, length_encPair]; omega
    have hM_le : 11 * c_arg * 8 ^ D1 + 4 ≤ C_pre := by
      dsimp only [C_pre]
      gcongr
      exact Nat.le_succ c_arg
    have h11_le : 11 * 8 ^ D1 ≤ C_pre := by
      dsimp only [C_pre]
      have h8 : 11 * 8 ^ D1 ≤ 11 * (c_arg + 1) * 8 ^ D1 := by
        rw [Nat.mul_right_comm]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos c_arg)
      exact h8.trans (Nat.le_add_right _ _)
    exact evalProgramTrue_arith_bound D1 D2 c_arg c_un C_pre C_u K_u B T
      (encQ q).length (Universal.eIn (decP, inpP, q.2)).length
      (Universal.eDesc decP).length (listMax id inpP)
      (Universal.eOut (Universal.universal (decP, inpP, q.2))).length (Nat.log 2 T + 1)
      (by dsimp [B]; omega) (by dsimp [T]; omega) hlogT2 hQlen_BT (harg_len q) hdesc_le hlmax
      (hun_len q) hM_le h11_le le_rfl le_rfl
  exact ⟨D_u, hboth.mono K_u hbound hbound⟩

theorem computableInO_acceptsInTime {t : ℕ → ℕ} (htc : TimeConstructible t) :
    ∃ D_a : ℕ, ComputableInO (fun p : List Bool × List Bool => acceptsInTime t p.1 p.2)
      (encPair encBits encBits) encBool
      (fun p => (p.1.length + p.2.length + 2) ^ D_a * (t p.2.length + 1) ^ D_a)
      (fun p => (p.1.length + p.2.length + 2) ^ D_a * (t p.2.length + 1) ^ D_a) := by
  obtain ⟨D_u, heval⟩ := computableInO_evalProgramTrue
  have hp1 := ComputableInO.fst encBits encBits
  have hw1 := ComputableInO.snd encBits encBits
  have htw := htc.computableInO.comp hw1
  have hcomp := (heval.comp ((hp1.prod hw1).prod htw)).of_enc_eq (encC := encBool)
    (g := fun p : List Bool × List Bool => acceptsInTime t p.1 p.2) fun _ => rfl
  have hbound (p : List Bool × List Bool) :
      ((encPair encBits encBits p).length + (encPair encBits encBits p).length +
        ((encPair encBits encBits p).length + t p.2.length)) +
      (((p.1, p.2), ((fun x => t x.length) ∘ Prod.snd) p).1.1.length +
        ((p.1, p.2), ((fun x => t x.length) ∘ Prod.snd) p).1.2.length + 2) ^ D_u *
        (((p.1, p.2), ((fun x => t x.length) ∘ Prod.snd) p).2 + 1) ^ D_u ≤
      8 * ((p.1.length + p.2.length + 2) ^ max D_u 1 * (t p.2.length + 1) ^ max D_u 1 + 1) := by
    simp only [Function.comp_apply]
    let B := p.1.length + p.2.length + 2
    let T := t p.2.length + 1
    have hB1 : 1 ≤ B := by omega
    have hT1 : 1 ≤ T := by omega
    have hp_le : (encPair encBits encBits p).length ≤ 2 * B := by
      simp only [length_encPair, encBits_apply]; omega
    have hB_le : B ≤ B ^ max D_u 1 := Nat.le_self_pow (by omega) _
    have hT_le : T ≤ T ^ max D_u 1 := Nat.le_self_pow (by omega) _
    have h1B : 1 ≤ B ^ max D_u 1 := Nat.one_le_pow _ _ hB1
    have h1T : 1 ≤ T ^ max D_u 1 := Nat.one_le_pow _ _ hT1
    have hpowB : B ^ D_u ≤ B ^ max D_u 1 := Nat.pow_le_pow_right hB1 (le_max_left D_u 1)
    have hpowT : T ^ D_u ≤ T ^ max D_u 1 := Nat.pow_le_pow_right hT1 (le_max_left D_u 1)
    have hBT_le : B ^ D_u * T ^ D_u ≤ B ^ max D_u 1 * T ^ max D_u 1 :=
      Nat.mul_le_mul hpowB hpowT
    have hB_bt : B ≤ B ^ max D_u 1 * T ^ max D_u 1 :=
      hB_le.trans (Nat.le_mul_of_pos_right _ h1T)
    have hT_bt : T ≤ B ^ max D_u 1 * T ^ max D_u 1 :=
      hT_le.trans (Nat.le_mul_of_pos_left _ h1B)
    have ht_bt : t p.2.length ≤ B ^ max D_u 1 * T ^ max D_u 1 :=
      (Nat.le_succ _).trans hT_bt
    have hp_bt : 3 * (encPair encBits encBits p).length ≤ 6 * (B ^ max D_u 1 * T ^ max D_u 1) :=
      by omega
    have hsum : (encPair encBits encBits p).length + (encPair encBits encBits p).length +
        ((encPair encBits encBits p).length + t p.2.length) + B ^ D_u * T ^ D_u ≤
        8 * (B ^ max D_u 1 * T ^ max D_u 1) := by
      linarith
    exact hsum.trans (Nat.mul_le_mul_left 8 (Nat.le_succ _))
  exact ⟨max D_u 1, hcomp.mono 8 hbound hbound⟩

/-- Equation lemma for `pruningTime`. -/
theorem pruningTime_eq (a₀ b₀ D m : ℕ) :
    pruningTime a₀ b₀ D m = 2 ^ natRootFloor a₀ b₀ m + (m + 1) ^ (D + 1) + 1 := rfl

/-- Equation lemma for `extendBits`. -/
theorem extendBits_eq (l : List (List Bool)) :
    extendBits l = l.flatMap fun w => [false :: w, true :: w] := rfl

end Papers.arxiv_2510_01953



