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

public import Papers.arxiv_2510_01953.QuantumUtility
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Residue Distinguishing Primitives and Lemma 2 (`[BuhrmanFortnow97]`)

This module provides the foundational building blocks for Lemma 2 (`lem:set-chi`) and Theorem 2
(`thm:usefulness`), kept modular under 1,000 lines:
1. Canonical injective bit-string code `codeNat`, prime-collision existence
   (`exists_distinguishing_prime_pair`), and compact self-delimiting prime-pair encodings
   (`encPrimeData`, `encProgPrimeData`).
2. Polynomial-time prime-residue checkers/decoders (`primeDistinguishCheck`, `progPrimeDecode`).
3. Canonical bounded solved sets `boundedWordsLe`, `classicalSolvedLe`, and `quantumSolvedLe`.
4. Polynomial-time oracle version of Lemma 2 (`lem_set_chi_oracle`) and the linear-length upper
   bound on quantum distinguishing complexity (`QCDTimeBounded_le_length_add`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-- Canonical universal-program header wrapping a multi-tape Turing machine. -/
@[expose] noncomputable def uCondHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

theorem condUniversalTMRunFor_uCondHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (uCondHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (uCondHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, uCondHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

theorem uComputableInO_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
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

/-! ### Part 1: Canonical bit-string natural codes and prime collisions -/

/-- Canonical injective natural-number code of a bit string `y` (`ofBits (y ++ [true])`). -/
@[expose] def codeNat (y : List Bool) : ℕ :=
  ofBits (y ++ [true])

theorem codeNat_injective : Function.Injective codeNat := by
  intro y₁ y₂ h
  have hb : (codeNat y₁).bits = (codeNat y₂).bits := congrArg Nat.bits h
  simp only [codeNat, bits_ofBits] at hb
  rw [List.rdropWhile_concat_neg _ _ _ (by decide),
    List.rdropWhile_concat_neg _ _ _ (by decide)] at hb
  have hd := congrArg List.dropLast hb
  simpa only [List.dropLast_concat] using hd

theorem codeNat_lt_two_pow {y : List Bool} {n : ℕ} (hy : y.length ≤ n) :
    codeNat y < 2 ^ (n + 1) := by
  have h1 := ofBits_lt_two_pow (y ++ [true])
  have hlen : (y ++ [true]).length ≤ n + 1 := by simp; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos hlen)

private theorem computableInPolyTime_codeNat {α : Type} {encIn : α ↪ List Bool}
    {y : α → List Bool} (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => codeNat (y a)) encIn encNat := by
  unfold codeNat
  exact ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsAppend hy (.const [true]))

/-- Existence of a small prime modulus `p` and residue `r = codeNat x % p` isolating `x` from all
other strings in a bounded finite set `A ⊆ {y | |y| ≤ n}`. -/
theorem exists_distinguishing_prime_pair {n : ℕ} {A : Finset (List Bool)}
    (hA : ∀ y ∈ A, y.length ≤ n) {x : List Bool} (hx : x ∈ A) :
    ∃ p r : ℕ, p.Prime ∧ r < p ∧
      p ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1) ∧
      r = codeNat x % p ∧ ∀ y ∈ A, y ≠ x → codeNat y % p ≠ r := by
  let K := A.card * (n + 1) + 1
  let B := Nat.log 2 K + 1
  let N := 128 * K * B
  have hK_pos : 1 ≤ K := by omega
  have hB_pos : 1 ≤ B := by omega
  have hN_ge : 4 ≤ N := by
    have : 128 ≤ N := by
      calc 128 = 128 * 1 * 1 := by ring
        _ ≤ 128 * K * B := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hK_pos) hB_pos
    omega
  let Q : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hQ_card : Q.card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hK_lt_Q : (K : ℝ) < (Q.card : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le hN_ge
    rw [← hQ_card] at hcheb
    have hKB : N ≤ 2 ^ (2 * B + 7) := by
      have hK_lt : K < 2 ^ B := Nat.lt_pow_succ_log_self (by omega) K
      have hB_lt : B ≤ 2 ^ B := le_of_lt (Nat.lt_two_pow_self (n := B))
      calc N = 2 ^ 7 * K * B := by ring
        _ ≤ 2 ^ 7 * 2 ^ B * 2 ^ B := by gcongr
        _ = 2 ^ (2 * B + 7) := by ring
    have hlogN_le : Real.log (N : ℝ) ≤ ((9 * B : ℕ) : ℝ) * Real.log 2 := by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hKB_real : (N : ℝ) ≤ (2 : ℝ) ^ (2 * B + 7) := by exact_mod_cast hKB
      have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * B + 7)) :=
        Real.log_le_log hN_pos hKB_real
      rw [Real.log_pow] at h1
      have h2B : ((2 * B + 7 : ℕ) : ℝ) ≤ ((9 * B : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_right h2B (Real.log_pos one_lt_two).le)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv1 : ((N : ℝ) * Real.log 2) / (((9 * B : ℕ) : ℝ) * Real.log 2) ≤
        (N : ℝ) * Real.log 2 / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogN_pos hlogN_le
    have hdiv2 : (K : ℝ) < ((N : ℝ) * Real.log 2) / (((9 * B : ℕ) : ℝ) * Real.log 2) := by
      have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      have heq : ((N : ℝ) * Real.log 2) / (((9 * B : ℕ) : ℝ) * Real.log 2) =
          (128 / 9 : ℝ) * (K : ℝ) := by
        push_cast [N]
        field_simp [hB_ne, hlog2_ne]
      rw [heq]
      have hK_real_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      linarith
    exact (hdiv2.trans_le hdiv1).trans_le hcheb
  have hK_lt_Q_nat : K < Q.card := by exact_mod_cast hK_lt_Q
  let bad (y : List Bool) : Finset ℕ := Q.filter fun p => Nat.ModEq p (codeNat y) (codeNat x)
  have hbad_card : ((A.erase x).biUnion bad).card < Q.card := by
    have h1 : ((A.erase x).biUnion bad).card ≤ ∑ y ∈ A.erase x, (bad y).card :=
      Finset.card_biUnion_le
    have h2 : ∀ y ∈ A.erase x, (bad y).card ≤ n + 1 := by
      intro y hy
      have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hy_code : codeNat y ≤ 2 ^ (n + 1) := (codeNat_lt_two_pow (hA y hyA)).le
      have hx_code : codeNat x ≤ 2 ^ (n + 1) := (codeNat_lt_two_pow (hA x hx)).le
      have hne : codeNat y ≠ codeNat x := fun h => hyx (codeNat_injective h)
      have hcol := Nat.card_filter_modEq_le_log hQ_prime hy_code hx_code hne
      rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two] at hcol
      exact hcol
    have h3 : (∑ y ∈ A.erase x, (bad y).card) ≤ (A.erase x).card * (n + 1) := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul (A.erase x) (fun y => (bad y).card)
        (n + 1) h2
    have h4 : (A.erase x).card * (n + 1) < K := by
      have hmul : (A.erase x).card * (n + 1) ≤ A.card * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) Finset.card_erase_le
      dsimp only [K]
      omega
    exact (h1.trans h3).trans_lt (h4.trans hK_lt_Q_nat)
  obtain ⟨p, hpQ, hp_not⟩ : ∃ p ∈ Q, p ∉ (A.erase x).biUnion bad := by
    by_contra! hsub
    exact (Finset.card_le_card hsub).not_gt hbad_card
  rw [Finset.mem_biUnion, not_exists] at hp_not
  have hp_prime : p.Prime := hQ_prime p hpQ
  have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpQ).1)
  refine ⟨p, codeNat x % p, hp_prime, Nat.mod_lt _ hp_prime.pos, hp_le, rfl,
    fun y hyA hyx hmod => ?_⟩
  exact hp_not y ⟨Finset.mem_erase.mpr ⟨hyx, hyA⟩, Finset.mem_filter.mpr ⟨hpQ, hmod⟩⟩

theorem card_le_two_pow_of_length_le {n : ℕ} {A : Finset (List Bool)}
    (hA : ∀ y ∈ A, y.length ≤ n) : A.card ≤ 2 ^ (n + 1) := by
  have himg : (A.image codeNat).card ≤ (Finset.range (2 ^ (n + 1))).card := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (codeNat_lt_two_pow (hA y hy))
  rwa [Finset.card_image_of_injective A codeNat_injective, Finset.card_range] at himg

private theorem length_encNat_prime_le {n : ℕ} {A : Finset (List Bool)}
    (hA : ∀ y ∈ A, y.length ≤ n) (hne : A.Nonempty) {p : ℕ}
    (hp : p ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1)) :
    (encNat p).length ≤ Nat.log 2 A.card + 2 * (Nat.log 2 (n + 2) + 1) + 11 := by
  let la := Nat.log 2 A.card + 1
  let ln := Nat.log 2 (n + 2) + 1
  let K := A.card * (n + 1) + 1
  let B := Nat.log 2 K + 1
  have hA_pos : 1 ≤ A.card := Finset.Nonempty.card_pos hne
  have hA_lt : A.card < 2 ^ la := Nat.lt_pow_succ_log_self one_lt_two A.card
  have hn_lt : n + 2 < 2 ^ ln := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
  have hA_card_le := card_le_two_pow_of_length_le hA
  have hK_le_pow : K ≤ 2 ^ (2 * n + 3) := by
    have hn1 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
    calc K = A.card * (n + 1) + 1 := rfl
      _ ≤ 2 ^ (n + 1) * 2 ^ (n + 1) + 1 := by gcongr
      _ = 2 ^ (2 * n + 2) + 1 := by ring
      _ ≤ 2 ^ (2 * n + 3) := by
          have : 1 ≤ 2 ^ (2 * n + 2) := Nat.one_le_two_pow
          exact (Nat.add_le_add_left this _).trans_eq (by ring)
  have hB_le : B ≤ 2 * n + 4 := by
    have hlogK : Nat.log 2 K ≤ 2 * n + 3 :=
      (Nat.log_mono_right hK_le_pow).trans_eq (Nat.log_pow one_lt_two _)
    omega
  have hB_lt : B < 2 ^ (ln + 2) := by
    have h1 : 2 * n + 4 ≤ 2 * (n + 2) := by omega
    have h2 : 2 * (n + 2) < 2 * 2 ^ ln := Nat.mul_lt_mul_of_pos_left hn_lt two_pos
    have h3 : 2 * 2 ^ ln ≤ 2 ^ (ln + 2) := by
      calc 2 * 2 ^ ln ≤ 4 * 2 ^ ln := by gcongr; norm_num
        _ = 2 ^ (ln + 2) := by rw [pow_add]; ring
    exact (hB_le.trans h1).trans_lt (h2.trans_le h3)
  have hK_lt : K < 2 ^ (la + ln + 1) := by
    have h1 : 1 ≤ A.card * (n + 1) := Nat.mul_pos hA_pos (by omega)
    have hn2 : n + 1 < 2 ^ ln := by omega
    have hmul : A.card * (n + 1) < 2 ^ la * 2 ^ ln :=
      (Nat.mul_lt_mul_of_pos_right hA_lt (by omega)).trans
        (Nat.mul_lt_mul_of_pos_left hn2 (by positivity))
    calc K = A.card * (n + 1) + 1 := rfl
      _ ≤ 2 * (A.card * (n + 1)) := by omega
      _ < 2 * (2 ^ la * 2 ^ ln) := Nat.mul_lt_mul_of_pos_left hmul two_pos
      _ = 2 ^ (la + ln + 1) := by ring
  have hp_lt : p < 2 ^ (la + 2 * ln + 10) := by
    have hKB : K * B < 2 ^ (la + ln + 1) * 2 ^ (ln + 2) :=
      (Nat.mul_lt_mul_of_pos_right hK_lt (by positivity)).trans_le
        (Nat.mul_le_mul_left _ (le_of_lt hB_lt))
    calc p ≤ 128 * K * B := hp
      _ = 128 * (K * B) := by ring
      _ < 128 * (2 ^ (la + ln + 1) * 2 ^ (ln + 2)) := Nat.mul_lt_mul_of_pos_left hKB (by decide)
      _ = 2 ^ (la + 2 * ln + 10) := by ring
  have h := length_encNat_le_of_lt_two_pow hp_lt
  dsimp only [la, ln] at h ⊢
  omega

/-- Compact self-delimiting binary encoding of `(n, p, r)` as
`((n, |encNat p|), encNat p ++ encNat r)`. -/
@[expose] def encPrimeData (n p r : ℕ) : List Bool :=
  encPair (encPair encNat encNat) encBits ((n, (encNat p).length), encNat p ++ encNat r)

theorem length_encPrimeData_le {n : ℕ} {A : Finset (List Bool)}
    (hA : ∀ y ∈ A, y.length ≤ n) (hne : A.Nonempty) {p r : ℕ} (hr : r < p)
    (hp : p ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1)) :
    (encPrimeData n p r).length ≤ 2 * Nat.log 2 A.card + 10 * (Nat.log 2 (n + 2) + 1) + 40 := by
  let ln := Nat.log 2 (n + 2) + 1
  have hn_lt : n + 2 < 2 ^ ln := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
  have hA_card_le := card_le_two_pow_of_length_le hA
  have hp_len : (encNat p).length ≤ Nat.log 2 A.card + 2 * ln + 11 :=
    length_encNat_prime_le hA hne hp
  have hr_len : (encNat r).length ≤ Nat.log 2 A.card + 2 * ln + 11 := by
    have hr' : r ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1) :=
      (le_of_lt hr).trans hp
    exact length_encNat_prime_le hA hne hr'
  have hplen_lt : (encNat p).length < 2 ^ (ln + 4) := by
    have hA_log : Nat.log 2 A.card ≤ n + 1 :=
      (Nat.log_mono_right hA_card_le).trans_eq (Nat.log_pow one_lt_two _)
    have hln_le : ln ≤ 2 ^ ln := le_of_lt (Nat.lt_two_pow_self (n := ln))
    have h1 : 1 ≤ 2 ^ ln := Nat.one_le_two_pow
    have hn_le : n + 1 < 2 ^ ln := by omega
    have hsum : Nat.log 2 A.card + 2 * ln + 11 < 16 * 2 ^ ln := by omega
    exact (hp_len.trans_lt hsum).trans_eq (by rw [pow_add]; ring)
  have hplen_len : (encNat (encNat p).length).length ≤ ln + 4 :=
    length_encNat_le_of_lt_two_pow hplen_lt
  have hn_len : (encNat n).length ≤ ln :=
    length_encNat_le_of_lt_two_pow (lt_of_lt_of_le (by omega) hn_lt.le)
  have hpair_len : (encPair encNat encNat (n, (encNat p).length)).length ≤ 3 * ln + 6 := by
    rw [length_encPair]
    dsimp only
    omega
  rw [encPrimeData, length_encPair, encBits_apply, List.length_append]
  dsimp only [ln] at hpair_len hp_len hr_len ⊢
  omega

/-- Program-paired compact self-delimiting encoding of `(n, p, r, P)`:
`((n, (|encNat p|, |encNat r|)), encNat p ++ encNat r ++ P)`. -/
@[expose] def encProgPrimeData (n p r : ℕ) (P : List Bool) : List Bool :=
  encPair (encPair encNat (encPair encNat encNat)) encBits
    ((n, (encNat p).length, (encNat r).length), encNat p ++ encNat r ++ P)

theorem length_encProgPrimeData_le {n : ℕ} {A : Finset (List Bool)}
    (hA : ∀ y ∈ A, y.length ≤ n) (hne : A.Nonempty) {p r : ℕ} (hr : r < p)
    (hp : p ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1))
    (P : List Bool) :
    (encProgPrimeData n p r P).length ≤
      2 * Nat.log 2 A.card + 16 * (Nat.log 2 (n + 2) + 1) + 70 + P.length := by
  let ln := Nat.log 2 (n + 2) + 1
  have hn_lt : n + 2 < 2 ^ ln := Nat.lt_pow_succ_log_self one_lt_two (n + 2)
  have hA_card_le := card_le_two_pow_of_length_le hA
  have hp_len : (encNat p).length ≤ Nat.log 2 A.card + 2 * ln + 11 :=
    length_encNat_prime_le hA hne hp
  have hr_len : (encNat r).length ≤ Nat.log 2 A.card + 2 * ln + 11 := by
    have hr' : r ≤ 128 * (A.card * (n + 1) + 1) * (Nat.log 2 (A.card * (n + 1) + 1) + 1) :=
      (le_of_lt hr).trans hp
    exact length_encNat_prime_le hA hne hr'
  have hA_log : Nat.log 2 A.card ≤ n + 1 :=
    (Nat.log_mono_right hA_card_le).trans_eq (Nat.log_pow one_lt_two _)
  have hln_le : ln ≤ 2 ^ ln := le_of_lt (Nat.lt_two_pow_self (n := ln))
  have h1 : 1 ≤ 2 ^ ln := Nat.one_le_two_pow
  have hsum_bound : Nat.log 2 A.card + 2 * ln + 11 < 16 * 2 ^ ln := by omega
  have hplen_len : (encNat (encNat p).length).length ≤ ln + 4 :=
    length_encNat_le_of_lt_two_pow ((hp_len.trans_lt hsum_bound).trans_eq (by rw [pow_add]; ring))
  have hrlen_len : (encNat (encNat r).length).length ≤ ln + 4 :=
    length_encNat_le_of_lt_two_pow ((hr_len.trans_lt hsum_bound).trans_eq (by rw [pow_add]; ring))
  have hn_len : (encNat n).length ≤ ln :=
    length_encNat_le_of_lt_two_pow (lt_of_lt_of_le (by omega) hn_lt.le)
  have hhdr_len :
      (encPair encNat (encPair encNat encNat)
        (n, (encNat p).length, (encNat r).length)).length ≤ 6 * ln + 16 := by
    rw [length_encPair, length_encPair]
    dsimp only
    omega
  rw [encProgPrimeData, length_encPair, encBits_apply, List.length_append, List.length_append]
  dsimp only [ln] at hhdr_len hp_len hr_len ⊢
  omega

/-! ### Part 2: Polynomial-time prime-residue decoders -/

/-- Decode `encPrimeData` payload `(n, l, bits)` and test whether `|y| ≤ n` and
`codeNat y % ofBits (bits.take l) = ofBits (bits.drop l)`. -/
@[expose] def primeDistinguishCheck (w y : List Bool) : Bool :=
  let d := Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) Decoder.bits
  let q := d.decode w
  let p := ofBits (q.2.take q.1.2)
  let r := ofBits (q.2.drop q.1.2)
  decide (y.length ≤ q.1.1) && decide (codeNat y % p = r)

theorem primeDistinguishCheck_enc (n p r : ℕ) (y : List Bool) :
    primeDistinguishCheck (encPrimeData n p r) y =
      (decide (y.length ≤ n) && decide (codeNat y % p = r)) := by
  dsimp only [primeDistinguishCheck, encPrimeData]
  rw [Decoder.decode_enc]
  dsimp only
  rw [List.take_left' rfl, List.drop_left' rfl, ofBits_encNat, ofBits_encNat]

private theorem computableInPolyTime_primeDistinguishCheck :
    ComputableInPolyTime (fun p : List Bool × List Bool => primeDistinguishCheck p.1 p.2)
      (encPair encBits encBits) encBool := by
  let encWY := encPair encBits encBits
  let d := Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) Decoder.bits
  have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encWY encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encWY encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => d.decode p.1)
      encWY (encPair (encPair encNat encNat) encBits) :=
    d.computableInPolyTime.comp hw
  have hnl : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1)
      encWY (encPair encNat encNat) :=
    (ComputableInPolyTime.fst (encPair encNat encNat) encBits).comp hdec
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.1)
      encWY encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hnl
  have hl : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.2)
      encWY encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hnl
  have hbits : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).2)
      encWY encBits :=
    (ComputableInPolyTime.snd (encPair encNat encNat) encBits).comp hdec
  have hylen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      encWY encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hy)
  have hbits_len : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).2.length)
      encWY encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hbits)
  have hcap_y : ComputableInPolyTime
      (fun p : List Bool × List Bool => min p.2.length (d.decode p.1).1.1) encWY encUnary :=
    ComputableInPolyTime.binary_min_unary' hylen hn
  have hle_n : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (p.2.length ≤ (d.decode p.1).1.1))
      encWY encBool := by
    rw [show (fun p : List Bool × List Bool => decide (p.2.length ≤ (d.decode p.1).1.1)) =
        fun p => decide (min p.2.length (d.decode p.1).1.1 = p.2.length) from
      funext fun p => by by_cases h : p.2.length ≤ (d.decode p.1).1.1 <;> simp [h]]
    exact ComputableInPolyTime.unary_eq' hcap_y hylen
  have hcap_l : ComputableInPolyTime
      (fun p : List Bool × List Bool => min (d.decode p.1).2.length (d.decode p.1).1.2)
      encWY encUnary :=
    ComputableInPolyTime.binary_min_unary' hbits_len hl
  have htake : ComputableInPolyTime
      (fun p : List Bool × List Bool => (d.decode p.1).2.take (d.decode p.1).1.2)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsTakeWithInput hbits hcap_l
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : (d.decode p.1).2.length ≤ (d.decode p.1).1.2
    · rw [min_eq_left hlen, List.take_of_length_le hlen, List.take_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have hdrop : ComputableInPolyTime
      (fun p : List Bool × List Bool => (d.decode p.1).2.drop (d.decode p.1).1.2)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsDropWithInput hbits hcap_l
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : (d.decode p.1).2.length ≤ (d.decode p.1).1.2
    · rw [min_eq_left hlen, List.drop_of_length_le hlen, List.drop_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have hp : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits ((d.decode p.1).2.take (d.decode p.1).1.2))
      encWY encNat :=
    ComputableInPolyTime.bitsToNat.comp htake
  have hr : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits ((d.decode p.1).2.drop (d.decode p.1).1.2))
      encWY encNat :=
    ComputableInPolyTime.bitsToNat.comp hdrop
  have hmod : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        codeNat p.2 % ofBits ((d.decode p.1).2.take (d.decode p.1).1.2)) encWY encNat :=
    ComputableInPolyTime.binary_mod' (computableInPolyTime_codeNat hy) hp
  have heq : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (codeNat p.2 % ofBits ((d.decode p.1).2.take (d.decode p.1).1.2) =
          ofBits ((d.decode p.1).2.drop (d.decode p.1).1.2))) encWY encBool :=
    hmod.decide_eq' hr
  exact ComputableInPolyTime.bool_and.comp (hle_n.prod heq)

/-- Decode `encProgPrimeData` payload `((n, lp, lr), bits)` into `(check, P)`. -/
@[expose] def progPrimeDecode (w y : List Bool) : Bool × List Bool :=
  let d := Decoder.pair (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat))
    Decoder.bits
  let q := d.decode w
  let n := q.1.1
  let lp := q.1.2.1
  let lr := q.1.2.2
  let bits := q.2
  let p := ofBits (bits.take lp)
  let tail1 := bits.drop lp
  let r := ofBits (tail1.take lr)
  let prog := tail1.drop lr
  (decide (y.length ≤ n) && decide (codeNat y % p = r), prog)

theorem progPrimeDecode_enc (n p r : ℕ) (P y : List Bool) :
    progPrimeDecode (encProgPrimeData n p r P) y =
      (decide (y.length ≤ n) && decide (codeNat y % p = r), P) := by
  dsimp only [progPrimeDecode, encProgPrimeData]
  rw [Decoder.decode_enc]
  dsimp only
  have h1 : (encNat p ++ encNat r ++ P).take (encNat p).length = encNat p := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have h2 : (encNat p ++ encNat r ++ P).drop (encNat p).length = encNat r ++ P := by
    rw [List.append_assoc]; exact List.drop_left' rfl
  rw [h1, h2, List.take_left' rfl, List.drop_left' rfl, ofBits_encNat, ofBits_encNat]

theorem computableInPolyTime_progPrimeDecode :
    ComputableInPolyTime (fun wy : List Bool × List Bool => progPrimeDecode wy.1 wy.2)
      (encPair encBits encBits) (encPair encBool encBits) := by
  let encWY := encPair encBits encBits
  let d := Decoder.pair (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat))
    Decoder.bits
  have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encWY encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encWY encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => d.decode p.1)
      encWY (encPair (encPair encNat (encPair encNat encNat)) encBits) :=
    d.computableInPolyTime.comp hw
  have hhdr : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1)
      encWY (encPair encNat (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst (encPair encNat (encPair encNat encNat)) encBits).comp hdec
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.1)
      encWY encNat :=
    (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hhdr
  have hlpr : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.2)
      encWY (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hhdr
  have hlp : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.2.1)
      encWY encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hlpr
  have hlr : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).1.2.2)
      encWY encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hlpr
  have hbits : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).2)
      encWY encBits :=
    (ComputableInPolyTime.snd (encPair encNat (encPair encNat encNat)) encBits).comp hdec
  have hylen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      encWY encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hy)
  have hcap_y : ComputableInPolyTime
      (fun p : List Bool × List Bool => min p.2.length (d.decode p.1).1.1) encWY encUnary :=
    ComputableInPolyTime.binary_min_unary' hylen hn
  have hle_n : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (p.2.length ≤ (d.decode p.1).1.1))
      encWY encBool := by
    rw [show (fun p : List Bool × List Bool => decide (p.2.length ≤ (d.decode p.1).1.1)) =
        fun p => decide (min p.2.length (d.decode p.1).1.1 = p.2.length) from
      funext fun p => by by_cases h : p.2.length ≤ (d.decode p.1).1.1 <;> simp [h]]
    exact ComputableInPolyTime.unary_eq' hcap_y hylen
  have hbits_len : ComputableInPolyTime (fun p : List Bool × List Bool => (d.decode p.1).2.length)
      encWY encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hbits)
  have hcap_lp : ComputableInPolyTime
      (fun p : List Bool × List Bool => min (d.decode p.1).2.length (d.decode p.1).1.2.1)
      encWY encUnary :=
    ComputableInPolyTime.binary_min_unary' hbits_len hlp
  have htake_p : ComputableInPolyTime
      (fun p : List Bool × List Bool => (d.decode p.1).2.take (d.decode p.1).1.2.1)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsTakeWithInput hbits hcap_lp
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : (d.decode p.1).2.length ≤ (d.decode p.1).1.2.1
    · rw [min_eq_left hlen, List.take_of_length_le hlen, List.take_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have htail1 : ComputableInPolyTime
      (fun p : List Bool × List Bool => (d.decode p.1).2.drop (d.decode p.1).1.2.1)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsDropWithInput hbits hcap_lp
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : (d.decode p.1).2.length ≤ (d.decode p.1).1.2.1
    · rw [min_eq_left hlen, List.drop_of_length_le hlen, List.drop_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have htail1_len : ComputableInPolyTime
      (fun p : List Bool × List Bool => ((d.decode p.1).2.drop (d.decode p.1).1.2.1).length)
      encWY encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp htail1)
  have hcap_lr : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        min ((d.decode p.1).2.drop (d.decode p.1).1.2.1).length (d.decode p.1).1.2.2)
      encWY encUnary :=
    ComputableInPolyTime.binary_min_unary' htail1_len hlr
  have htake_r : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((d.decode p.1).2.drop (d.decode p.1).1.2.1).take (d.decode p.1).1.2.2)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsTakeWithInput htail1 hcap_lr
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : ((d.decode p.1).2.drop (d.decode p.1).1.2.1).length ≤ (d.decode p.1).1.2.2
    · rw [min_eq_left hlen, List.take_of_length_le hlen, List.take_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have hprog : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((d.decode p.1).2.drop (d.decode p.1).1.2.1).drop (d.decode p.1).1.2.2)
      encWY encBits := by
    have h := ComputableInPolyTime.bitsDropWithInput htail1 hcap_lr
    refine h.of_enc_eq fun p => ?_
    dsimp only [encBits_apply, Function.comp_apply]
    by_cases hlen : ((d.decode p.1).2.drop (d.decode p.1).1.2.1).length ≤ (d.decode p.1).1.2.2
    · rw [min_eq_left hlen, List.drop_of_length_le hlen, List.drop_of_length_le le_rfl]
    · rw [min_eq_right (le_of_not_ge hlen)]
  have hp : ComputableInPolyTime
      (fun p : List Bool × List Bool => ofBits ((d.decode p.1).2.take (d.decode p.1).1.2.1))
      encWY encNat :=
    ComputableInPolyTime.bitsToNat.comp htake_p
  have hr : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ofBits (((d.decode p.1).2.drop (d.decode p.1).1.2.1).take (d.decode p.1).1.2.2))
      encWY encNat :=
    ComputableInPolyTime.bitsToNat.comp htake_r
  have hmod : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        codeNat p.2 % ofBits ((d.decode p.1).2.take (d.decode p.1).1.2.1)) encWY encNat :=
    ComputableInPolyTime.binary_mod' (computableInPolyTime_codeNat hy) hp
  have heq : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (codeNat p.2 % ofBits ((d.decode p.1).2.take (d.decode p.1).1.2.1) =
          ofBits (((d.decode p.1).2.drop (d.decode p.1).1.2.1).take (d.decode p.1).1.2.2)))
      encWY encBool :=
    hmod.decide_eq' hr
  exact (ComputableInPolyTime.bool_and.comp (hle_n.prod heq)).prod hprog

/-! ### Part 3: Canonical bounded solved sets `S^{\le n}` -/

/-- Finite set of all binary strings of length at most `n`. -/
@[expose] def boundedWordsLe (n : ℕ) : Finset (List Bool) :=
  ((List.range (n + 1)).flatMap Cslib.BitString.enumList).toFinset

theorem mem_boundedWordsLe {n : ℕ} {y : List Bool} :
    y ∈ boundedWordsLe n ↔ y.length ≤ n := by
  simp only [boundedWordsLe, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hy⟩
    rw [Cslib.BitString.enumList, List.mem_map] at hy
    obtain ⟨g, _, rfl⟩ := hy
    simpa using hk
  · intro hy
    refine ⟨y.length, hy, ?_⟩
    rw [Cslib.BitString.enumList, List.mem_map]
    refine ⟨fun i => y[i], Cslib.BitString.mem_enum _ _, ?_⟩
    simp [List.ofFn_getElem]

/-- Classical bounded solved set `S^{\le n} = \{y \mid |y| \le n \land P(y) \ne \bot\}`. -/
@[expose] noncomputable def classicalSolvedLe (P : List Bool) (t : ℕ → ℕ) (n : ℕ) :
    Finset (List Bool) :=
  @Finset.filter _ (fun y => (evalInTime P t y).isSome = true) (Classical.decPred _)
    (boundedWordsLe n)

theorem mem_classicalSolvedLe {P : List Bool} {t : ℕ → ℕ} {n : ℕ} {y : List Bool} :
    y ∈ classicalSolvedLe P t n ↔ y.length ≤ n ∧ (evalInTime P t y).isSome = true := by
  simp [classicalSolvedLe, mem_boundedWordsLe]

/-- Quantum bounded "I know" set: strings of length `≤ n` for which `P` produces a circuit
signaling knowledge (`p(q₀ = 1) > 1/2 + ε`). -/
@[expose] noncomputable def quantumSolvedLe (P : List Bool) (t : ℕ → ℕ) (ε : ℝ) (n : ℕ) :
    Finset (List Bool) :=
  @Finset.filter _ (fun y =>
    ∃ U, GeneratesCircuitWithinFor P y (t y.length) U (max 2 y.length) ∧
      1 / 2 + ε < U.qubitProb y 0 true) (Classical.decPred _) (boundedWordsLe n)

theorem mem_quantumSolvedLe {P : List Bool} {t : ℕ → ℕ} {ε : ℝ} {n : ℕ} {y : List Bool} :
    y ∈ quantumSolvedLe P t ε n ↔
      y.length ≤ n ∧ ∃ U, GeneratesCircuitWithinFor P y (t y.length) U (max 2 y.length) ∧
        1 / 2 + ε < U.qubitProb y 0 true := by
  simp [quantumSolvedLe, mem_boundedWordsLe]

/-! ### Part 4: Lemma 2 (oracle version) and point-acceptance circuit -/

/-- **Lemma 2 (`lem:set-chi`, `[BuhrmanFortnow97]`, polynomial-time decider version)**:
For any finite set `A : Finset (List Bool)` of strings of length at most `n` decided by a
polynomial-time predicate `dec : List Bool → Bool`, any `x ∈ A` has distinguishing complexity at
most `2 * log₂ |A| + O(log n)` in time polynomial in `(|y| + n + 1)`. -/
theorem lem_set_chi_oracle {dec : List Bool → Bool}
    (hdec : ComputableInPolyTime dec encBits encBool) :
    ∃ c C d : ℕ, ∀ (n : ℕ) (A : Finset (List Bool)),
      (∀ y ∈ A, y.length ≤ n) → (∀ y, y.length ≤ n → dec y = decide (y ∈ A)) →
      ∀ x ∈ A,
        CDTimeBounded (fun m => C * (m + n + 1) ^ d) x ≤
          2 * Nat.log 2 A.card + c * (Nat.log 2 (n + 2) + 1) := by
  let fn : List Bool × List Bool → List Bool := fun wy =>
    if primeDistinguishCheck wy.1 wy.2 && dec wy.2 then [true] else [false]
  have hfn_poly : ComputableInPolyTime fn (encPair encBits encBits) encBits := by
    have htest : ComputableInPolyTime
        (fun wy : List Bool × List Bool => primeDistinguishCheck wy.1 wy.2 && dec wy.2)
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bool_and.comp
        (computableInPolyTime_primeDistinguishCheck.prod
          (hdec.comp (ComputableInPolyTime.snd encBits encBits)))
    exact ComputableInPolyTime.ite' htest (.const [true]) (.const [false])
  obtain ⟨t_tm, _, ht_poly, -, k_tm, State, _, tm, htm⟩ := hfn_poly
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_poly
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := uCondHdr tm
  let c := hdr.length + 50
  let C := ct * 140 ^ dt + 1
  refine ⟨c, C, dt, fun n A hA hdecA x hx => ?_⟩
  obtain ⟨p, r, _, hrp, hp_le, hr_eq, hdist⟩ := exists_distinguishing_prime_pair hA hx
  let w0 := encPrimeData n p r
  have hw0_len : w0.length ≤ 2 * Nat.log 2 A.card + 10 * (Nat.log 2 (n + 2) + 1) + 40 :=
    length_encPrimeData_le hA ⟨x, hx⟩ hrp hp_le
  have hA_card : A.card ≤ 2 ^ (n + 1) := card_le_two_pow_of_length_le hA
  have hw0_lin : w0.length ≤ 14 * n + 64 := by
    have hlogA : Nat.log 2 A.card ≤ n + 1 :=
      (Nat.log_mono_right hA_card).trans_eq (Nat.log_pow one_lt_two _)
    have hlogn : Nat.log 2 (n + 2) ≤ n + 1 := by
      have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
      omega
    omega
  let Q := hdr ++ w0
  have hrun (y : List Bool) :
      evalInTime Q (fun m => C * (m + n + 1) ^ dt) y =
        some (decide (y = x)) := by
    have htm_y := htm (w0, y)
    have htime_y : t_tm (encPair encBits encBits (w0, y)).length ≤ C * (y.length + n + 1) ^ dt := by
      have h1 : (encPair encBits encBits (w0, y)).length + 1 ≤ 140 * (y.length + n + 1) := by
        simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
        omega
      calc t_tm (encPair encBits encBits (w0, y)).length
          ≤ ct * ((encPair encBits encBits (w0, y)).length + 1) ^ dt := hct _
        _ ≤ ct * (140 * (y.length + n + 1)) ^ dt :=
            Nat.mul_le_mul_left ct (Nat.pow_le_pow_left h1 dt)
        _ = (ct * 140 ^ dt) * (y.length + n + 1) ^ dt := by rw [Nat.mul_pow]; ring
        _ ≤ C * (y.length + n + 1) ^ dt := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmem : fn (w0, y) ∈
        tm.runFor (encPair encBits encBits (w0, y)) (C * (y.length + n + 1) ^ dt) := by
      have hrun_tm : tm.ComputesInTimeAndSpace (encPair encBits encBits (w0, y))
          (encBits (fn (w0, y))) (C * (y.length + n + 1) ^ dt) _ :=
        ⟨htm_y.1, htm_y.2.1.mono htime_y, htm_y.2.2⟩
      simpa [encBits_apply] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hrun_tm.runFrom_of_le le_rfl)
    have hcond : (primeDistinguishCheck w0 y && dec y) = decide (y = x) := by
      rw [primeDistinguishCheck_enc]
      by_cases hyn : y.length ≤ n
      · rw [hdecA y hyn]
        by_cases hyx : y = x
        · subst hyx
          simp [hyn, hr_eq, hx]
        · by_cases hyA : y ∈ A
          · simp [hyn, hyA, hyx, hdist y hyA hyx]
          · simp [hyn, hyA, hyx]
      · have hyx : y ≠ x := fun h => hyn (h ▸ hA x hx)
        simp [hyn, hyx]
    rw [evalInTime_eq]
    rw [condUniversalTMRunFor_uCondHdr, Option.mem_def.mp hmem]
    dsimp only [fn]
    rw [hcond]
    by_cases hyx : y = x <;> simp [hyx]
  refine (CDTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, ?_, ?_⟩).trans ?_
  · simpa using hrun x
  · intro y hyx
    simpa [hyx] using hrun y
  · have h1 : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
    have hQ : Q.length ≤ 2 * Nat.log 2 A.card + c * (Nat.log 2 (n + 2) + 1) := by
      simp only [Q, List.length_append, c]
      nlinarith
    exact_mod_cast hQ

/-- Classical 1-gate circuit fixing qubit `0` on input `y` to `b`
(`acceptProb = 1` if `b`, else `0`). -/
@[expose] def pointAcceptCircuit (b : Bool) (y : List Bool) : QuantumCircuitDesc :=
  (max 1 y.length, if y.getD 0 false != b then [(false, 0, [])] else [])

private theorem pointAcceptCircuit_isClassical (b : Bool) (y : List Bool) :
    GateCode.IsClassical (pointAcceptCircuit b y).1 (pointAcceptCircuit b y).2 := by
  intro g hg
  simp only [pointAcceptCircuit] at hg
  split_ifs at hg
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [pointAcceptCircuit, GateCode.WellFormed]⟩
  · simp at hg

theorem pointAcceptCircuit_wellFormed (b : Bool) (y : List Bool) :
    (pointAcceptCircuit b y).WellFormed (max 1 y.length) :=
  ⟨by simp [pointAcceptCircuit], le_rfl,
    fun g hg => ((pointAcceptCircuit_isClassical b y) g hg).2⟩

theorem pointAcceptCircuit_acceptProb (b : Bool) (y : List Bool) :
    (pointAcceptCircuit b y).acceptProb y = if b then 1 else 0 := by
  have hm : 0 < (pointAcceptCircuit b y).1 := by simp [pointAcceptCircuit]
  have hlen : y.length ≤ max 1 y.length := le_max_right 1 y.length
  have hm0 : 0 < max 1 y.length := by omega
  rw [QuantumCircuitDesc.acceptProb_eq_qubitProb _ y hm]
  rw [QuantumCircuitDesc.qubitProb_eq]; unfold patternProb
  rw [Circuit.run_ofCodes (pointAcceptCircuit_isClassical b y) (inputState _ y), measureProb_ket]
  simp only [mem_patternAt, List.mem_singleton, forall_eq, hm, true_and]
  have hread_fin : readBit (GateCode.classicalRun (pointAcceptCircuit b y).2
      (inputState (max 1 y.length) y)) 0 = b := by
    simp only [pointAcceptCircuit]
    split_ifs with hdiff
    · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, hm0,
        List.all_nil, Bool.and_true, readBit_inputState hlen 0]
      cases hy0 : y.getD 0 false <;> cases b <;> simp_all
    · simp only [GateCode.classicalRun_nil, readBit_inputState hlen 0]
      cases hy0 : y.getD 0 false <;> cases b <;> simp_all
  change (if readBit (GateCode.classicalRun (pointAcceptCircuit b y).2
      (inputState (max 1 y.length) y)) 0 = true then (1 : ℝ) else 0) = if b then 1 else 0
  rw [hread_fin]

theorem computableInPolyTime_pointAcceptCircuit {α : Type} {encIn : α ↪ List Bool}
    {b : α → Bool} {y : α → List Bool} (hb : ComputableInPolyTime b encIn encBool)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => pointAcceptCircuit (b a) (y a)) encIn encQuantumCircuit := by
  have hlen : ComputableInPolyTime (fun a => (y a).length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp ((bits_encList_polyTime encBool).1.comp hy)
  have hm : ComputableInPolyTime (fun a => max 1 (y a).length) encIn encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const (1 : ℕ)).prod hlen)
    rw [show (fun a => max 1 (y a).length) =
        fun a => if decide (1 < (y a).length) then (y a).length else 1 from
      funext fun a => by
        by_cases h : 1 < (y a).length
        · simp [h, le_of_lt h]
        · simp [h, Nat.le_of_not_lt h]]
    exact ComputableInPolyTime.ite' hlt hlen (.const 1)
  have hb0 : ComputableInPolyTime (fun a => (y a).getD 0 false) encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hy (.const 0) false
  have hne : ComputableInPolyTime (fun a => (y a).getD 0 false != b a) encIn encBool :=
    ComputableInPolyTime.bne hb0 hb
  have hgs : ComputableInPolyTime
      (fun a => if (y a).getD 0 false != b a then [(false, 0, [])] else ([] : List GateCode))
      encIn (encList encGateCode) :=
    ComputableInPolyTime.ite' hne (.const [(false, 0, [])]) (.const [])
  exact hm.prod hgs

/-- Linear-length upper bound on quantum distinguishing complexity:
`QCD^{C * (m + |x| + 1)^d}(x) ≤ |x| + c`. -/
theorem QCDTimeBounded_le_length_add :
    ∃ c C d : ℕ, ∀ x : List Bool,
      QCDTimeBounded (fun m => C * (m + x.length + 1) ^ d) x ≤ x.length + c := by
  let fn : List Bool × List Bool → List Bool := fun xy =>
    encQuantumCircuit (pointAcceptCircuit (decide (xy.2 = xy.1)) xy.2)
  have hfn_poly : ComputableInPolyTime fn (encPair encBits encBits) encBits := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hy := ComputableInPolyTime.snd encBits encBits
    have heq : ComputableInPolyTime (fun xy : List Bool × List Bool => decide (xy.2 = xy.1))
        (encPair encBits encBits) encBool := hy.decide_eq' hx
    exact (ComputableInPolyTime.of_eq (f := encQuantumCircuit) (encOut :=
      encBits) fun _ => rfl).comp
      (computableInPolyTime_pointAcceptCircuit heq hy)
  obtain ⟨t_tm, _, ht_poly, -, k_tm, State, _, tm, htm⟩ := hfn_poly
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_poly
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := uCondHdr tm
  let C := ct * 4 ^ dt + 1
  refine ⟨hdr.length, C, dt, fun x => ?_⟩
  let Q := hdr ++ x
  have hspec (y : List Bool) : ∃ U : QuantumCircuitDesc,
      GeneratesCircuitWithinFor Q y (C * (y.length + x.length + 1) ^ dt) U (max 1 y.length) ∧
      (y = x → 1 / 2 + (1 / 3 : ℝ) < U.acceptProb y) ∧
      (y ≠ x → U.acceptProb y < 1 / 2 - (1 / 3 : ℝ)) := by
    have h1 : (encPair encBits encBits (x, y)).length + 1 ≤ 4 * (y.length + x.length + 1) := by
      simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
      omega
    have htime : t_tm (encPair encBits encBits (x, y)).length ≤
      C * (y.length + x.length + 1) ^ dt := by
      calc t_tm (encPair encBits encBits (x, y)).length
          ≤ ct * ((encPair encBits encBits (x, y)).length + 1) ^ dt := hct _
        _ ≤ ct * (4 * (y.length + x.length + 1)) ^ dt :=
            Nat.mul_le_mul_left ct (Nat.pow_le_pow_left h1 dt)
        _ = ct * 4 ^ dt * (y.length + x.length + 1) ^ dt := by rw [Nat.mul_pow]; ring
        _ ≤ C * (y.length + x.length + 1) ^ dt := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmem : fn (x, y) ∈
        tm.runFor (encPair encBits encBits (x, y)) (C * (y.length + x.length + 1) ^ dt) := by
      have htm_xy := htm (x, y)
      have hrun_xy : tm.ComputesInTimeAndSpace (encPair encBits encBits (x, y))
          (encBits (fn (x, y))) (C * (y.length + x.length + 1) ^ dt) _ :=
        ⟨htm_xy.1, htm_xy.2.1.mono htime, htm_xy.2.2⟩
      simpa [encBits_apply] using
        (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hrun_xy.runFrom_of_le le_rfl)
    rw [← condUniversalTMRunFor_uCondHdr] at hmem
    refine ⟨pointAcceptCircuit (decide (y = x)) y,
      ⟨fn (x, y), hmem, decodeQuantumCircuit?_enc _, pointAcceptCircuit_wellFormed _ _⟩, ?_, ?_⟩
    · intro rfl
      rw [pointAcceptCircuit_acceptProb]
      norm_num
    · intro hyx
      rw [pointAcceptCircuit_acceptProb]
      simp [hyx]
      norm_num
  refine (QCDTimeBounded_le_natCast_iff.mpr ⟨Q, 1 / 3, le_rfl, by norm_num, hspec⟩).trans ?_
  simp only [Q, List.length_append]
  exact_mod_cast show hdr.length + x.length ≤ x.length + hdr.length by omega

theorem real_div_pow_le_card_of_log_ineq {d c₀ k_card n : ℕ} (hcard_pos : 1 ≤ k_card)
    (hle : d ≤ 2 * Nat.log 2 k_card + 2 * c₀ * (Nat.log 2 (n + 2) + 1)) :
    (2 : ℝ) ^ ((d : ℝ) / 2 - (c₀ : ℝ)) / ((n + 2 : ℝ) ^ c₀) ≤ (k_card : ℝ) := by
  let k := Nat.log 2 k_card
  let l := Nat.log 2 (n + 2) + 1
  have hk_pow : (2 : ℝ) ^ k ≤ (k_card : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k_card ≠ 0)
  have hl_pow : (2 : ℝ) ^ (l - 1) ≤ (n + 2 : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hden_pos : (0 : ℝ) < (n + 2 : ℝ) ^ c₀ := by positivity
  rw [div_le_iff₀ hden_pos]
  have hexp : (d : ℝ) / 2 - (c₀ : ℝ) ≤ (k : ℝ) + (c₀ : ℝ) * ((l - 1 : ℕ) : ℝ) := by
    have hd_real : (d : ℝ) ≤ 2 * (k : ℝ) + 2 * (c₀ : ℝ) * (l : ℝ) := by exact_mod_cast hle
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      have : 1 ≤ l := by dsimp [l]; omega
      simpa using Nat.cast_sub this
    rw [hl1]
    linarith
  calc (2 : ℝ) ^ ((d : ℝ) / 2 - (c₀ : ℝ))
      ≤ (2 : ℝ) ^ ((k : ℝ) + (c₀ : ℝ) * ((l - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((c₀ * (l - 1) : ℕ) : ℝ) := by
        rw [Real.rpow_add two_pos]; push_cast; ring_nf
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (l - 1)) ^ c₀ := by
        rw [Real.rpow_natCast, Real.rpow_natCast, pow_mul']
    _ ≤ (k_card : ℝ) * (n + 2 : ℝ) ^ c₀ :=
        mul_le_mul hk_pow (pow_le_pow_left₀ (by positivity) hl_pow c₀) (by positivity)
          (by positivity)

/-- Equation lemma for `encProgPrimeData`. -/
theorem encProgPrimeData_eq (n p r : ℕ) (P : List Bool) :
    encProgPrimeData n p r P =
      encPair (encPair encNat (encPair encNat encNat)) encBits
        ((n, (encNat p).length, (encNat r).length), encNat p ++ encNat r ++ P) := rfl

end Papers.arxiv_2510_01953
