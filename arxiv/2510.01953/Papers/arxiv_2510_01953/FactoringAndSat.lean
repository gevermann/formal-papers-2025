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

public import Papers.arxiv_2510_01953.Usefulness

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factoring, SAT Reductions, and Classical Instance Complexity Monotonicity

This module formalizes parts of Section 5.1 of "Formal Framework for Quantum Advantage":
1. `FAC ∈ NP ∩ coNP` (`FAC_mem_NP`, `FAC_mem_coNP`).
2. A 1-1 polynomial-time invertible reduction from `FAC` to `SAT` (`facToSat_reduction`).
3. **Lemma 4, Part 1 (`lem:easytoeasyhardtohard`)**: classical instance complexity monotonicity
   under polynomial-time many-one reductions (`icTimeBounded_le_of_polyTimeReducible`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset

/-! ### Section 1: `FAC ∈ NP ∩ coNP` -/

private theorem prime_dvd_of_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd h hp.not_dvd_one
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hdvd⟩ := prime_dvd_of_dvd_prod hp hl
      exact ⟨q, List.mem_cons_of_mem a hq, hdvd⟩

private theorem foldl_max_eq_largestPrimeFactor {x : ℕ} (hx : 2 ≤ x) {ps : List ℕ}
    (_hne : ps ≠ []) (hp : ∀ q ∈ ps, q.Prime) (hprod : ps.prod = x) :
    ps.foldl max 0 = largestPrimeFactor x := by
  have hle_fold : ∀ (s : ℕ) (l : List ℕ), s ≤ l.foldl max s ∧ ∀ q ∈ l, q ≤ l.foldl max s := by
    intro s l
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max s a)
      refine ⟨(le_max_left s a).trans h1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hql
      · exact (le_max_right s q).trans h1
      · exact h2 q hql
  have hmem_le : ∀ {s : ℕ} {l : List ℕ}, s ≤ largestPrimeFactor x →
      (∀ q ∈ l, q ≤ largestPrimeFactor x) → l.foldl max s ≤ largestPrimeFactor x := by
    intro s l hs hl
    induction l generalizing s with
    | nil => exact hs
    | cons a l ih =>
      exact ih (max_le hs (hl a List.mem_cons_self)) fun q hq => hl q (List.mem_cons_of_mem a hq)
  apply le_antisymm
  · refine hmem_le (Nat.zero_le _) fun q hq => ?_
    have hqdvd : q ∣ x := hprod ▸ List.dvd_prod hq
    exact le_largestPrimeFactor_of_prime_dvd hx (hp q hq) hqdvd
  · have hlpf_p := largestPrimeFactor_prime hx
    have hlpf_dvd : largestPrimeFactor x ∣ ps.prod := by
      rw [hprod]
      exact largestPrimeFactor_dvd hx
    obtain ⟨q, hq_mem, hqdvd⟩ := prime_dvd_of_dvd_prod hlpf_p hlpf_dvd
    have heq : largestPrimeFactor x = q := by
      rcases (Nat.dvd_prime (hp q hq_mem)).mp hqdvd with h1 | hq
      · exact absurd h1 hlpf_p.ne_one
      · exact hq
    rw [heq]
    exact (hle_fold 0 ps).2 q hq_mem

private theorem length_encList_nat_le (ps : List ℕ) {B : ℕ} (hB : ∀ q ∈ ps, (encNat q).length ≤ B) :
    (encList encNat ps).length ≤ ps.length * (2 * B + 2) := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have ha := hB a List.mem_cons_self
    have hps := ih fun q hq => hB q (List.mem_cons_of_mem a hq)
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    calc 2 * (encNat a).length + 1 + (encList encNat ps).length
        ≤ (2 * B + 2) + ps.length * (2 * B + 2) := Nat.add_le_add (by omega) hps
      _ = (ps.length + 1) * (2 * B + 2) := by ring

private theorem two_pow_length_le_prod :
    ∀ {l : List ℕ}, (∀ q ∈ l, 2 ≤ q) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, List.prod_cons]
    exact Nat.mul_le_mul (h a List.mem_cons_self)
      (two_pow_length_le_prod fun q hq => h q (List.mem_cons_of_mem a hq))

private theorem primeFactorsList_length_le_size {x : ℕ} (hx : 2 ≤ x) :
    x.primeFactorsList.length ≤ x.size := by
  have hx0 : x ≠ 0 := by omega
  have h2pow : 2 ^ x.primeFactorsList.length ≤ x.primeFactorsList.prod :=
    two_pow_length_le_prod fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
  rw [Nat.prod_primeFactorsList hx0] at h2pow
  have hlt : 2 ^ x.primeFactorsList.length < 2 ^ x.size :=
    h2pow.trans_lt (Nat.lt_size_self x)
  exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt).le

private def facWitnessDec :
    Decoder (encPair (encList encNat) encBits) :=
  Decoder.pair (Decoder.list Decoder.nat) Decoder.bits

private def facCheckFactors (primeB : ℕ → Bool) (z : ℕ × List Bool) (ps : List ℕ) : Bool :=
  decide (2 ≤ z.1) && !ps.isEmpty && ps.all primeB && decide (ps.prod = z.1)

private def facMaxList (ps : List ℕ) : ℕ :=
  ps.foldl max 0

private def facNPVerifier (primeB : ℕ → Bool) (v : (ℕ × List Bool) × List Bool) : Bool :=
  let ps := (facWitnessDec.decode v.2).1
  facCheckFactors primeB v.1 ps &&
    decide (v.1.2 = (facMaxList ps).bits.reverse.take v.1.2.length)

private def facCoNPVerifier (primeB : ℕ → Bool) (v : (ℕ × List Bool) × List Bool) : Bool :=
  let ps := (facWitnessDec.decode v.2).1
  !decide (2 ≤ v.1.1) ||
    (facCheckFactors primeB v.1 ps &&
      !decide (v.1.2 = (facMaxList ps).bits.reverse.take v.1.2.length))

private theorem computableInPolyTime_facMaxList :
    ComputableInPolyTime facMaxList (encList encNat) encNat := by
  have hq := ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat
  have hmax : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) => max p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat := by
    have hs := hq.snd'
    have ha := ComputableInPolyTime.snd (encPair (encList encNat) encNat) encNat
    have hlt := ComputableInPolyTime.binary_lt.comp (hs.prod ha)
    have hite := ComputableInPolyTime.ite' hlt ha hs
    rw [show (fun p : (List ℕ × ℕ) × ℕ => max p.1.2 p.2) =
      fun x => if ((fun p : ℕ × ℕ => decide (p.1 < p.2)) ∘ fun a => (a.1.2, a.2)) x = true then
        x.2 else x.1.2 from funext fun p => by
      by_cases h : p.1.2 < p.2
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]]
    exact hite
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => max s a) .id' .id' (.const 0) hmax
    (growth := fun l => (encList encNat l).length) .self fun l s a ha => ?_
  have hla := length_le_encList_of_mem encNat ha
  rcases le_total s a with h | h
  · rw [max_eq_right h]
    exact hla.trans (Nat.le_add_left _ _)
  · rw [max_eq_left h]
    exact Nat.le_add_right _ _

private theorem computableInPolyTime_facCheckFactors {primeB : ℕ → Bool}
    (hprime : ComputableInPolyTime primeB encNat encBool) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => facCheckFactors primeB p.1 p.2)
      (encPair encFAC (encList encNat)) encBool := by
  let encIn := encPair encFAC (encList encNat)
  have hz : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => p.1) encIn encFAC :=
    ComputableInPolyTime.fst encFAC (encList encNat)
  have hps : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => p.2)
      encIn (encList encNat) :=
    ComputableInPolyTime.snd encFAC (encList encNat)
  have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => p.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encBits).comp hz
  have h2le : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => decide (2 ≤ p.1.1))
      encIn encBool := by
    have hlt := ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 1).prod hx)
    rw [show (fun p : (ℕ × List Bool) × List ℕ => decide (2 ≤ p.1.1)) =
      (fun p : ℕ × ℕ => decide (p.1 < p.2)) ∘ fun a => (1, a.1.1) from funext fun p => by
      by_cases hp : 2 ≤ p.1.1 <;> simp [hp, show 1 < p.1.1 ↔ 2 ≤ p.1.1 by omega]]
    exact hlt
  have hne : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => !p.2.isEmpty)
      encIn encBool := by
    have hlen : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => p.2.length)
        encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hps
    have h0 := (ComputableInPolyTime.unary_beq (α := ℕ) (input := encUnary)
      .id' (.const 0)).comp hlen
    have hne0 := ComputableInPolyTime.bool_not.comp h0
    rw [show (fun p : (ℕ × List Bool) × List ℕ => !p.2.isEmpty) =
      not ∘ (fun a : ℕ => a == 0) ∘ fun p : (ℕ × List Bool) × List ℕ => p.2.length from
      funext fun ⟨_, l⟩ => by cases l <;> rfl]
    exact hne0
  have hall : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => p.2.all primeB)
      encIn encBool := by
    have h := ComputableInPolyTime.allWithEncoding (encA := encNat) (encL := encList encNat)
      (encP := encUnit) (par := fun _ : (ℕ × List Bool) × List ℕ => ()) (list := Prod.snd)
      (test := fun q : Unit × ℕ => primeB q.2)
      (hprime.comp (ComputableInPolyTime.snd encUnit encNat))
      (.const ()) hps
    simpa using h
  have hprod : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => decide (p.2.prod = p.1.1))
      encIn encBool :=
    (ComputableInPolyTime.binary_prod.comp hps).decide_eq' hx
  have h1 := ComputableInPolyTime.bool_and.comp (h2le.prod hne)
  have h2 := ComputableInPolyTime.bool_and.comp (h1.prod hall)
  exact ComputableInPolyTime.bool_and.comp (h2.prod hprod)

private theorem computableInPolyTime_facNPVerifier {primeB : ℕ → Bool}
    (hprime : ComputableInPolyTime primeB encNat encBool) :
    ComputableInPolyTime (facNPVerifier primeB) (encPair encFAC encBits) encBool := by
  let encIn := encPair encFAC encBits
  have hv1 : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.1) encIn encFAC :=
    ComputableInPolyTime.fst encFAC encBits
  have hv2 : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.2) encIn encBits :=
    ComputableInPolyTime.snd encFAC encBits
  have hps : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      (facWitnessDec.decode v.2).1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encBits).comp
      (facWitnessDec.computableInPolyTime.comp hv2)
  have hchk := (computableInPolyTime_facCheckFactors hprime).comp (hv1.prod hps)
  have ha : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.1.2) encIn encBits :=
    (ComputableInPolyTime.snd encNat encBits).comp hv1
  have hrev : ComputableInPolyTime
      (fun v : (ℕ × List Bool) × List Bool =>
        (facMaxList (facWitnessDec.decode v.2).1).bits.reverse)
      encIn encBits :=
    ComputableInPolyTime.bitsReverse.comp
      (ComputableInPolyTime.natBits.comp (computableInPolyTime_facMaxList.comp hps))
  have htake : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      (facMaxList (facWitnessDec.decode v.2).1).bits.reverse.take v.1.2.length) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hrev (ComputableInPolyTime.length_bits.comp ha)
  have heq : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      decide (v.1.2 = (facMaxList (facWitnessDec.decode v.2).1).bits.reverse.take v.1.2.length))
      encIn encBool :=
    ha.decide_eq' htake
  exact ComputableInPolyTime.bool_and.comp (hchk.prod heq)

private theorem computableInPolyTime_facCoNPVerifier {primeB : ℕ → Bool}
    (hprime : ComputableInPolyTime primeB encNat encBool) :
    ComputableInPolyTime (facCoNPVerifier primeB) (encPair encFAC encBits) encBool := by
  let encIn := encPair encFAC encBits
  have hv1 : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.1) encIn encFAC :=
    ComputableInPolyTime.fst encFAC encBits
  have hv2 : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.2) encIn encBits :=
    ComputableInPolyTime.snd encFAC encBits
  have hps : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      (facWitnessDec.decode v.2).1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encBits).comp
      (facWitnessDec.computableInPolyTime.comp hv2)
  have hx : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encBits).comp hv1
  have h2le : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => decide (2 ≤ v.1.1))
      encIn encBool := by
    have hlt := ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 1).prod hx)
    rw [show (fun v : (ℕ × List Bool) × List Bool => decide (2 ≤ v.1.1)) =
      (fun p : ℕ × ℕ => decide (p.1 < p.2)) ∘ fun a => (1, a.1.1) from funext fun p => by
      by_cases hp : 2 ≤ p.1.1 <;> simp [hp, show 1 < p.1.1 ↔ 2 ≤ p.1.1 by omega]]
    exact hlt
  have hnot2le := ComputableInPolyTime.bool_not.comp h2le
  have hchk := (computableInPolyTime_facCheckFactors hprime).comp (hv1.prod hps)
  have ha : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool => v.1.2) encIn encBits :=
    (ComputableInPolyTime.snd encNat encBits).comp hv1
  have hrev : ComputableInPolyTime
      (fun v : (ℕ × List Bool) × List Bool =>
        (facMaxList (facWitnessDec.decode v.2).1).bits.reverse)
      encIn encBits :=
    ComputableInPolyTime.bitsReverse.comp
      (ComputableInPolyTime.natBits.comp (computableInPolyTime_facMaxList.comp hps))
  have htake : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      (facMaxList (facWitnessDec.decode v.2).1).bits.reverse.take v.1.2.length) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hrev (ComputableInPolyTime.length_bits.comp ha)
  have heq : ComputableInPolyTime (fun v : (ℕ × List Bool) × List Bool =>
      decide (v.1.2 = (facMaxList (facWitnessDec.decode v.2).1).bits.reverse.take v.1.2.length))
      encIn encBool :=
    ha.decide_eq' htake
  have hneq := ComputableInPolyTime.bool_not.comp heq
  exact ComputableInPolyTime.bool_or.comp
    (hnot2le.prod (ComputableInPolyTime.bool_and.comp (hchk.prod hneq)))

private noncomputable def facCertPoly : Polynomial ℕ :=
  5 * Polynomial.X ^ 2 + 5 * Polynomial.X + 3

private theorem frame_encList_primeFactorsList_length_le {x : ℕ} (hx : 2 ≤ x) (a : List Bool) :
    (frame (encList encNat x.primeFactorsList)).length ≤
      facCertPoly.eval (encFAC (x, a)).length := by
  have hlen_x : (encNat x).length = x.size := by simp [encNat_apply, Nat.size_eq_bits_len]
  have hlen_ps : x.primeFactorsList.length ≤ (encNat x).length := by
    rw [hlen_x]
    exact primeFactorsList_length_le_size hx
  have hmem_le : ∀ q ∈ x.primeFactorsList, (encNat q).length ≤ (encNat x).length := by
    intro q hq
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have hx0 : x ≠ 0 := by omega
    exact Nat.size_le_size (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq))
  have hl := length_encList_nat_le x.primeFactorsList hmem_le
  have hl' : (encList encNat x.primeFactorsList).length ≤
      (encNat x).length * (2 * (encNat x).length + 2) :=
    hl.trans (Nat.mul_le_mul_right _ hlen_ps)
  have hxn : (encNat x).length ≤ (encFAC (x, a)).length := by
    simp only [encPair_apply, length_frame, List.length_append]
    omega
  set N := (encFAC (x, a)).length
  have h1 : (encList encNat x.primeFactorsList).length ≤ N * (2 * N + 2) :=
    hl'.trans (Nat.mul_le_mul hxn (by omega))
  rw [length_frame]
  have hpoly : facCertPoly.eval N = 5 * N ^ 2 + 5 * N + 3 := by
    simp [facCertPoly]
  rw [hpoly]
  nlinarith

/-- `FAC ∈ NP` with binary pairing encoding `encFAC`. -/
theorem FAC_mem_NP : FAC ∈ NP encFAC := by
  obtain ⟨primeB, hprime_poly, hprime_spec⟩ := mem_P.mp primes_mem_P
  refine mem_NP.mpr ⟨facCertPoly, facNPVerifier primeB,
    computableInPolyTime_facNPVerifier hprime_poly, ?_⟩
  refine IsVerifier.of_padding (fun z w _ hw => ?_) (fun z hz => ?_)
  · simp only [facNPVerifier, facCheckFactors, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hw
    rcases hw with ⟨⟨⟨⟨hz1, hne⟩, hall⟩, hprod⟩, hpref⟩
    have hp : ∀ q ∈ (facWitnessDec.decode w).1, q.Prime := fun q hq =>
      (hprime_spec q).mpr (hall q hq)
    have hmax := foldl_max_eq_largestPrimeFactor hz1 hne hp hprod
    change z.1 ≥ 2 ∧ _
    refine ⟨hz1, ?_⟩
    rw [facMaxList, hmax] at hpref
    exact List.prefix_iff_eq_take.mpr hpref
  · rcases hz with ⟨hx, hpref⟩
    have hx0 : z.1 ≠ 0 := by omega
    let u := frame (encList encNat z.1.primeFactorsList)
    refine ⟨u, frame_encList_primeFactorsList_length_le hx z.2, fun k => ?_⟩
    have hdec : (facWitnessDec.decode (u ++ List.replicate k false)).1 = z.1.primeFactorsList := by
      change (facWitnessDec.decode (encPair (encList encNat) encBits
        (z.1.primeFactorsList, List.replicate k false))).1 = z.1.primeFactorsList
      rw [facWitnessDec.decode_enc]
    have hne : z.1.primeFactorsList ≠ [] := by
      intro hemp
      have hpr := Nat.prod_primeFactorsList hx0
      rw [hemp, List.prod_nil] at hpr
      omega
    have hp : ∀ q ∈ z.1.primeFactorsList, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactorsList hq
    have hmax : facMaxList z.1.primeFactorsList = largestPrimeFactor z.1 :=
      foldl_max_eq_largestPrimeFactor hx hne hp (Nat.prod_primeFactorsList hx0)
    simp only [facNPVerifier, hdec, facCheckFactors, hmax, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨⟨⟨⟨hx, hne⟩, fun q hq => (hprime_spec q).mp (hp q hq)⟩,
      Nat.prod_primeFactorsList hx0⟩, List.prefix_iff_eq_take.mp hpref⟩

/-- `FAC ∈ coNP` with binary pairing encoding `encFAC`. -/
theorem FAC_mem_coNP : FAC ∈ coNP encFAC := by
  rw [mem_coNP]
  obtain ⟨primeB, hprime_poly, hprime_spec⟩ := mem_P.mp primes_mem_P
  refine mem_NP.mpr ⟨facCertPoly, facCoNPVerifier primeB,
    computableInPolyTime_facCoNPVerifier hprime_poly, ?_⟩
  refine IsVerifier.of_padding (fun z w _ hw => ?_) (fun z hz => ?_)
  · simp only [facCoNPVerifier, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_le, Bool.and_eq_true, decide_eq_true_eq, facCheckFactors,
      List.isEmpty_eq_false_iff, List.all_eq_true] at hw
    intro hmem
    rcases hw with hlt | ⟨⟨⟨⟨_, hne⟩, hall⟩, hprod⟩, hnpref⟩
    · exact absurd hmem.1 (not_le.mpr hlt)
    · have hp : ∀ q ∈ (facWitnessDec.decode w).1, q.Prime := fun q hq =>
        (hprime_spec q).mpr (hall q hq)
      have hmax := foldl_max_eq_largestPrimeFactor hmem.1 hne hp hprod
      rw [facMaxList, hmax] at hnpref
      exact hnpref (List.prefix_iff_eq_take.mp hmem.2)
  · by_cases hx : 2 ≤ z.1
    · have hx0 : z.1 ≠ 0 := by omega
      have hnpref : ¬(z.2 <+: (largestPrimeFactor z.1).bits.reverse) :=
        fun h => hz ⟨hx, h⟩
      let u := frame (encList encNat z.1.primeFactorsList)
      refine ⟨u, frame_encList_primeFactorsList_length_le hx z.2, fun k => ?_⟩
      have hdec : (facWitnessDec.decode (u ++ List.replicate k false)).1 =
        z.1.primeFactorsList := by
        change (facWitnessDec.decode (encPair (encList encNat) encBits
          (z.1.primeFactorsList, List.replicate k false))).1 = z.1.primeFactorsList
        rw [facWitnessDec.decode_enc]
      have hne : z.1.primeFactorsList ≠ [] := by
        intro hemp
        have hpr := Nat.prod_primeFactorsList hx0
        rw [hemp, List.prod_nil] at hpr
        omega
      have hp : ∀ q ∈ z.1.primeFactorsList, q.Prime := fun q hq =>
        Nat.prime_of_mem_primeFactorsList hq
      have hmax : facMaxList z.1.primeFactorsList = largestPrimeFactor z.1 :=
        foldl_max_eq_largestPrimeFactor hx hne hp (Nat.prod_primeFactorsList hx0)
      simp only [facCoNPVerifier, hdec, facCheckFactors, hmax, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq,
        List.isEmpty_eq_false_iff, List.all_eq_true]
      right
      refine ⟨⟨⟨⟨hx, hne⟩, fun q hq => (hprime_spec q).mp (hp q hq)⟩,
        Nat.prod_primeFactorsList hx0⟩, fun h => hnpref (List.prefix_iff_eq_take.mpr h)⟩
    · refine ⟨[], Nat.zero_le _, fun k => ?_⟩
      simp only [facCoNPVerifier, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_le]
      exact Or.inl (not_le.mp hx)

/-! ### Section 2: 1-1 Poly-Time Invertible Reduction from `FAC` to `SAT` -/

/-- A 1-1 polynomial-time invertible many-one reduction `f : α → β` with poly-time inverse `g`
satisfying `g (f a) = a` and poly-time exact encoding decoders. -/
structure PolyTimeInvertibleReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) where
  /-- Forward reduction map. -/
  toFun : α → β
  /-- Left-inverse map recovering the source instance from its image. -/
  invFun : β → α
  computableInPolyTime_toFun : ComputableInPolyTime toFun encA encB
  computableInPolyTime_invFun : ComputableInPolyTime invFun encB encA
  mem_iff : ∀ a, a ∈ A ↔ toFun a ∈ B
  left_inv : ∀ a, invFun (toFun a) = a

theorem PolyTimeInvertibleReduction.injective {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (R : PolyTimeInvertibleReduction encA encB A B) : Function.Injective R.toFun :=
  fun _ _ h => by simpa [R.left_inv] using congrArg R.invFun h

/-- Explicit 1-1 polynomial-time invertible Cook–Levin reduction from `FAC` to `SAT`, padded with
the source instance bits via `SAT.pad`. -/
theorem facToSat_reduction :
    ∃ R : PolyTimeInvertibleReduction encFAC encCNF FAC SAT,
      (∀ z, (encFAC z).length ≤ (encCNF (R.toFun z)).length) := by
  obtain ⟨f0, hf0_poly, hf0_mem⟩ := CookLevin.SAT_npComplete.2 encFAC FAC FAC_mem_NP
  let toFun : ℕ × List Bool → CNF ℕ := fun z => SAT.pad (f0 z) (encFAC z)
  let invFun : CNF ℕ → ℕ × List Bool := fun φ =>
    (Decoder.pair Decoder.nat Decoder.bits).decode (SAT.unpad φ)
  have hto_poly : ComputableInPolyTime toFun encFAC encCNF := by
    have henc : ComputableInPolyTime (fun z : ℕ × List Bool => (encFAC z : List Bool))
        encFAC encBits :=
      ComputableInPolyTime.of_eq (f := fun z : ℕ × List Bool => encFAC z) fun _ => rfl
    have hcomp := SAT.computableInPolyTime_pad.comp (hf0_poly.prod henc)
    simpa only [toFun, Function.comp_def] using hcomp
  have hinv_poly : ComputableInPolyTime invFun encCNF encFAC :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.comp
      SAT.computableInPolyTime_unpad
  have hleft : ∀ z, invFun (toFun z) = z := fun z => by
    simp only [invFun, toFun, SAT.unpad_pad]
    exact (Decoder.pair Decoder.nat Decoder.bits).decode_enc z
  have hmem : ∀ z, z ∈ FAC ↔ toFun z ∈ SAT := fun z => by
    rw [hf0_mem z, mem_SAT, mem_SAT, SAT.satisfiable_pad]
  refine ⟨⟨toFun, invFun, hto_poly, hinv_poly, hmem, hleft⟩, fun z => ?_⟩
  have hsub : SAT.unpad (toFun z) = encFAC z := SAT.unpad_pad (f0 z) (encFAC z)
  have hlen : (SAT.unpad (toFun z)).length ≤ (encCNF (toFun z)).length := by
    let φ := toFun z
    change (((φ.headD []).headD (0, false)).1.bits.dropLast).length ≤ (encCNF φ).length
    have h1 : (((φ.headD []).headD (0, false)).1.bits.dropLast).length ≤
        ((φ.headD []).headD (0, false)).1.bits.length := by simp
    have h2 : ((φ.headD []).headD (0, false)).1.bits.length ≤ (encCNF (toFun z)).length := by
      simp only [toFun, SAT.pad, SAT.padClause]
      have hmem_head : (ofBits (encFAC z ++ [true]), true) ∈ SAT.padClause (encFAC z) := by
        simp [SAT.padClause]
      have hmem_φ : SAT.padClause (encFAC z) ∈ toFun z := by simp [toFun, SAT.pad]
      have hl1 := length_le_encList_of_mem (encPair encNat encBool) hmem_head
      have hl2 := length_le_encList_of_mem (encList (encPair encNat encBool)) hmem_φ
      have hl0 : (encNat (ofBits (encFAC z ++ [true]))).length ≤
          (encPair encNat encBool (ofBits (encFAC z ++ [true]), true)).length := by
        simp only [encPair_apply, length_frame, List.length_append]
        omega
      change (((ofBits (encFAC z ++ [true]), true).1).bits).length ≤ (encCNF (toFun z)).length
      simpa only [encNat_apply, Nat.size_eq_bits_len, encCNF] using (hl0.trans hl1).trans hl2
    exact h1.trans h2
  simpa [hsub] using hlen

/-! ### Section 3: Lemma 4 (`lem:easytoeasyhardtohard`) — Instance Complexity Under Reductions -/

private noncomputable def redHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : List Bool :=
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  frame (eDesc (desc eS eBit tm))

private theorem condUniversalTMRunFor_redHdr {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (w y : List Bool) (s : ℕ) :
    condUniversalTMRunFor (redHdr tm ++ w) y s =
      tm.runFor (encPair encBits encBits (w, y)) s := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hprog : condUniversalTMProgram (redHdr tm ++ w) y =
      frame (eDesc (desc eS eBit tm)) ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, redHdr, eS]
  rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]

/-- Exact total option-decoder from a total `Decoder enc`. Returns `some a` iff `enc a = w`. -/
def decodeOpt {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc) (w : List Bool) : Option α :=
  let a := dec.decode w
  if decide (enc a = w) then some a else none

theorem decodeOpt_eq_some_iff {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc)
    {w : List Bool} {a : α} : decodeOpt dec w = some a ↔ enc a = w := by
  unfold decodeOpt
  dsimp only
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl; exact of_decide_eq_true h
    · intro ha; exact enc.injective ((of_decide_eq_true h).trans ha.symm)
  · simp only [false_iff]
    intro ha
    rw [← ha, dec.decode_enc] at h
    exact h (decide_eq_true rfl)

theorem computableInPolyTime_decodeOpt {α : Type} {enc : α ↪ List Bool} (dec : Decoder enc) :
    ComputableInPolyTime (decodeOpt dec) encBits (encOption enc) := by
  have hdec := dec.computableInPolyTime
  have henc : ComputableInPolyTime (fun a : α => (enc a : List Bool)) enc encBits :=
    ComputableInPolyTime.of_eq (f := fun a : α => enc a) fun _ => rfl
  have heq : ComputableInPolyTime (fun w : List Bool => decide (enc (dec.decode w) = w))
      encBits encBool :=
    (henc.comp hdec).decide_eq' .id'
  have hfn : (fun w : List Bool =>
      if decide (enc (dec.decode w) = w) = true then some (dec.decode w) else none) =
      decodeOpt dec := by
    funext w
    simp [decodeOpt]
  rw [← hfn]
  exact ComputableInPolyTime.ite' heq ((ComputableInPolyTime.optionSome _).comp hdec) (.const none)

private theorem icTimeBounded_le_length_add_of_ge :
    ∃ c C d : ℕ, ∀ (L : Set (List Bool)) (t₀ : ℕ → ℕ) (x : List Bool) (C' d' : ℕ),
      C ≤ C' → d ≤ d' → x.length + 1 ≤ t₀ x.length →
      icTimeBounded L (fun n => C' * (t₀ n + 1) ^ d') x ≤ x.length + c := by
  obtain ⟨c1, C, d, h1⟩ := icTimeBounded_le_timeBoundedC_add_of_ge
  refine ⟨c1 + copyOverhead, C, d, fun L t₀ x C' d' hC hd ht => ?_⟩
  have hbound : icTimeBounded L (fun n => C' * (t₀ n + 1) ^ d') x ≤ timeBoundedC t₀ x + c1 :=
    h1 L t₀ x C' d' hC hd ht
  have hne := timeBounded_ne_top (t := t₀) (x := x) ht
  have htb : timeBoundedC t₀ x + c1 ≤ x.length + (c1 + copyOverhead) := by
    rw [timeBoundedC_eq]
    rw [← natCast_timeBoundedNat hne]
    exact_mod_cast show timeBoundedNat t₀ x + c1 ≤ x.length + (c1 + copyOverhead) by
      have := timeBoundedNat_le_length_add (t := t₀) (x := x) ht
      omega
  exact hbound.trans htb

private def redClassPostFn (q : Bool × (List ℕ × Bool)) : List Bool :=
  if !q.1 then [false]
  else if q.2.2 && (q.2.1.map (· != 0) == [true]) then [true]
  else if q.2.2 && (q.2.1.map (· != 0) == [false]) then [false]
  else []

private theorem redClassPostFn_poly :
    ComputableInPolyTime redClassPostFn (encPair encBool Universal.eOut) encBits := by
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
  have hq22 : ComputableInPolyTime (fun q : Bool × (List ℕ × Bool) => q.2.2) encQ encBool :=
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
  have hct := ComputableInPolyTime.bool_and.comp (hq22.prod ht1)
  have hcf := ComputableInPolyTime.bool_and.comp (hq22.prod hf1)
  have hb3 := ComputableInPolyTime.ite' hcf
    (ComputableInPolyTime.const (encOut := encBits) [false])
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool))
  have hb2 := ComputableInPolyTime.ite' hct
    (ComputableInPolyTime.const (encOut := encBits) [true]) hb3
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hq1)
    (ComputableInPolyTime.const (encOut := encBits) [false]) hb2

private noncomputable def redClassMaxC (c_len D D3 c_arg c_both c_all : ℕ) : ℕ :=
  let B0 := 4 * (c_len + 2) + 8
  let C_arg := 3 * B0 ^ D + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 ^ D + C_arg + C_univ + 1)
  c_all * ((B0 ^ D + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) + 1

private noncomputable def redClassMaxD (D D3 : ℕ) : ℕ :=
  ((D + 1) * 6 + 2) * (D3 + 1)

private lemma redClass_tm_arith
    (c_len D D3 c_arg c_both c_all n ty W ein_len DL LM outP : ℕ)
    (hy_t : 1 ≤ ty)
    (hW_le : W ≤ 2 * (n + c_len + n) + 4)
    (hein_le : ein_len ≤ c_arg * (((W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty))) + 1))
    (hdesc_le : DL ≤ ein_len)
    (hlmax : LM ≤ 1)
    (hout_le : outP ≤ c_both * ((W + 1) ^ D + (((W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty))) +
      (ein_len + (DL + LM + 2) ^ 6 * ((ty + 1) * (Nat.log 2 (ty + 1) + 1)))) + 1)) :
    c_all * ((((W + 1) ^ D + (((W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty))) +
      (ein_len + (DL + LM + 2) ^ 6 * ((ty + 1) * (Nat.log 2 (ty + 1) + 1))))) +
      (outP + 1) ^ D3) + 1) ≤
      redClassMaxC c_len D D3 c_arg c_both c_all * (ty + n + 1) ^ redClassMaxD D D3 := by
  let D12 := D + 1
  let B0 := 4 * (c_len + 2) + 8
  let C_arg := 3 * B0 ^ D + B0 + 1
  let C_in := c_arg * (C_arg + 1)
  let C_univ := (C_in + 3) ^ 6 + C_in + 1
  let C_both := c_both * (B0 ^ D + C_arg + C_univ + 1)
  let N := ty + n + 1
  let Targ := (W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty))
  let LG := (ty + 1) * (Nat.log 2 (ty + 1) + 1)
  let Uterm := ein_len + (DL + LM + 2) ^ 6 * LG
  have hN_pos : 1 ≤ N := by omega
  have hW_N : W + 1 ≤ B0 * N := by
    have hn : n + 1 ≤ N := by omega
    calc W + 1 ≤ 4 * n + 2 * c_len + 5 := by omega
      _ ≤ 4 * N + 2 * c_len * N + 5 * N := by nlinarith
      _ ≤ (4 * (c_len + 2) + 8) * N := by nlinarith
      _ = B0 * N := rfl
  have hp1 : (W + 1) ^ D ≤ B0 ^ D * N ^ D12 := by
    refine (Nat.pow_le_pow_left hW_N D).trans ?_
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos (by omega))
  have hTarg_le : Targ ≤ C_arg * N ^ D12 := by
    have hty_N : ty ≤ N ^ D12 := (show ty ≤ N by omega).trans (Nat.le_self_pow (by omega) N)
    calc Targ = (W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty)) := rfl
      _ ≤ B0 ^ D * N ^ D12 + (B0 ^ D * N ^ D12 + (B0 ^ D * N ^ D12 + 1 * N ^ D12)) :=
          Nat.add_le_add hp1 (Nat.add_le_add hp1 (Nat.add_le_add hp1 (by omega)))
      _ ≤ (3 * B0 ^ D + B0 + 1) * N ^ D12 := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = C_arg * N ^ D12 := rfl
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
  have hpre_all : (W + 1) ^ D + (Targ + Uterm) ≤ (B0 ^ D + C_arg + C_univ) * N ^ (D12 * 6 + 2) := by
    have hp2 : (W + 1) ^ D ≤ B0 ^ D * N ^ (D12 * 6 + 2) :=
      hp1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos (by omega)))
    have hTarg2 : Targ ≤ C_arg * N ^ (D12 * 6 + 2) :=
      hTarg_le.trans (Nat.mul_le_mul_left C_arg (Nat.pow_le_pow_right hN_pos (by omega)))
    have hsum := Nat.add_le_add hp2 (Nat.add_le_add hTarg2 huniv_term)
    simpa only [← Nat.add_mul, Nat.add_assoc] using hsum
  have hboth_le : outP + 1 ≤ (C_both + 1) * N ^ (D12 * 6 + 2) := by
    have h1N : 1 ≤ N ^ (D12 * 6 + 2) := Nat.one_le_pow _ _ hN_pos
    have hsum : (W + 1) ^ D + (Targ + Uterm) + 1 ≤
        (B0 ^ D + C_arg + C_univ + 1) * N ^ (D12 * 6 + 2) :=
      (Nat.add_le_add hpre_all h1N).trans_eq
        ((Nat.add_mul (B0 ^ D + C_arg + C_univ) 1 _).trans (congrArg _ (Nat.one_mul _))).symm
    dsimp only [Targ, Uterm, LG] at hsum
    have h2' : outP ≤ C_both * N ^ (D12 * 6 + 2) := by
      refine (hout_le.trans (Nat.mul_le_mul_left c_both ?_)).trans_eq
        (by dsimp only [C_both]; rw [Nat.mul_assoc])
      simpa only [Nat.add_assoc] using hsum
    exact (Nat.add_le_add h2' h1N).trans_eq
      ((Nat.add_mul C_both 1 _).trans (congrArg _ (Nat.one_mul _))).symm
  have hpost_pow : (outP + 1) ^ D3 ≤ (C_both + 1) ^ D3 * N ^ redClassMaxD D D3 := by
    refine (Nat.pow_le_pow_left hboth_le D3).trans ?_
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hN_pos (Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)))
  have hD_le : D12 * 6 + 2 ≤ redClassMaxD D D3 :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hpre_Dmax : (W + 1) ^ D + (Targ + Uterm) ≤
      (B0 ^ D + C_arg + C_univ) * N ^ redClassMaxD D D3 :=
    hpre_all.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_pos hD_le))
  have h1N : 1 ≤ N ^ redClassMaxD D D3 := Nat.one_le_pow _ _ hN_pos
  have hsum2 : ((W + 1) ^ D + (Targ + Uterm)) + (outP + 1) ^ D3 + 1 ≤
      ((B0 ^ D + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ redClassMaxD D D3 := by
    have hcalc : (B0 ^ D + C_arg + C_univ) * N ^ redClassMaxD D D3 +
        (C_both + 1) ^ D3 * N ^ redClassMaxD D D3 + 1 ≤
        ((B0 ^ D + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ redClassMaxD D D3 := by
      calc _ ≤ (B0 ^ D + C_arg + C_univ) * N ^ redClassMaxD D D3 +
            (C_both + 1) ^ D3 * N ^ redClassMaxD D D3 + N ^ redClassMaxD D D3 :=
              Nat.add_le_add_left h1N _
        _ = ((B0 ^ D + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ redClassMaxD D D3 := by ring
    exact (Nat.add_le_add (Nat.add_le_add hpre_Dmax hpost_pow) le_rfl).trans hcalc
  have hsum2' : (W + 1) ^ D + (((W + 1) ^ D + ((W + 1) ^ D + ((W + 1) ^ D + ty))) + Uterm) +
      (outP + 1) ^ D3 + 1 ≤
      ((B0 ^ D + C_arg + C_univ) + (C_both + 1) ^ D3 + 1) * N ^ redClassMaxD D D3 := by
    simpa only [Targ, Nat.add_assoc] using hsum2
  dsimp only [Uterm, LG] at hsum2'
  refine (Nat.mul_le_mul_left c_all hsum2').trans ?_
  dsimp only [redClassMaxC, B0, C_arg, C_in, C_univ, C_both]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- **Lemma 4, Part 1 (`lem:easytoeasyhardtohard`), fixed reduction exponents**: the target
length blowup constants `C_f, d_f` depend only on `decA` and `f`, independent of `t`. -/
theorem icTimeBounded_le_of_polyTimeReducible_fixedDeg {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decA : Decoder encA)
    {A : Set α} {B : Set β} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) (hmem : ∀ a, a ∈ A ↔ f a ∈ B) :
    ∃ C_f d_f : ℕ, 1 ≤ C_f ∧ 1 ≤ d_f ∧
      ∀ {t : ℕ → ℕ}, TimeConstructible t → Monotone t → (∀ m, m + 1 ≤ t m) →
        ∃ c C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ x : α,
          icTimeBounded (encA '' A) (fun m => C * (t (C_f * (m + 1) ^ d_f) + m + 1) ^ D)
            (encA x) ≤ icTimeBounded (encB '' B) t (encB (f x)) + c := by
  obtain ⟨c_len, C_len, d_len, hlen⟩ := icTimeBounded_le_length_add_of_ge
  obtain ⟨dd, ed, hdeg_d⟩ := Universal.exists_computableInDegree_decodeDesc
  let encWY := encPair encBits encBits
  let mapTarget : List Bool → List Bool := fun w =>
    Option.elim (decodeOpt decA w) [] fun a => encB (f a)
  have hdecA : ComputableInPolyTime (decodeOpt decA) encBits (encOption encA) :=
    computableInPolyTime_decodeOpt decA
  have hmap_poly : ComputableInPolyTime mapTarget encBits encBits := by
    have hfb : ComputableInPolyTime (fun a : α => (encB (f a) : List Bool)) encA encBits :=
      (ComputableInPolyTime.of_eq (f := fun b : β => (encB b : List Bool)) fun _ => rfl).comp hf
    exact ComputableInPolyTime.optionElimWithInput hdecA (.const [])
      (hfb.comp (ComputableInPolyTime.snd encBits encA))
  obtain ⟨c_f0, d_f0, hcf_len⟩ := hmap_poly.polyBounded_length.exists_le
  let C_f := max 1 c_f0
  let d_f := max 1 d_f0
  have hcf_ge : ∀ a : α, (encB (f a)).length ≤ C_f * ((encA a).length + 1) ^ d_f := by
    intro a
    have h0 := hcf_len (encA a)
    have hmap_a : mapTarget (encA a) = encB (f a) := by
      simp [mapTarget, (decodeOpt_eq_some_iff decA).mpr rfl]
    rw [hmap_a, encBits_apply] at h0
    exact h0.trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  have hpre_poly : ComputableInPolyTime
      (fun wy : List Bool × List Bool =>
        ((decodeOpt decA wy.2).isSome,
          (Universal.decodeDesc
            (unframe (condUniversalTMProgram wy.1 (mapTarget wy.2))),
            (dropFrame (condUniversalTMProgram wy.1 (mapTarget wy.2))).map eBit)))
      encWY (encPair encBool (encPair Universal.eDesc (encList encUnary))) := by
    have hw : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1) encWY encBits :=
      ComputableInPolyTime.fst encBits encBits
    have hy : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.2) encWY encBits :=
      ComputableInPolyTime.snd encBits encBits
    have hy' : ComputableInPolyTime (fun wy : List Bool × List Bool => mapTarget wy.2)
        encWY encBits :=
      hmap_poly.comp hy
    have hvis : ComputableInPolyTime
        (fun wy : List Bool × List Bool => (decodeOpt decA wy.2).isSome)
        encWY encBool :=
      ComputableInPolyTime.optionIsSome (hdecA.comp hy)
    have hcond : ComputableInPolyTime
        (fun wy : List Bool × List Bool => condUniversalTMProgram wy.1 (mapTarget wy.2))
        encWY encBits := by
      have huf := ComputableInPolyTime.unframe.comp hw
      have hdf := ComputableInPolyTime.dropFrame.comp hw
      have hfr := ComputableInPolyTime.frame.comp huf
      have hpr : ComputableInPolyTime
          (fun wy : List Bool × List Bool =>
            encPair encBits encBits (dropFrame wy.1, mapTarget wy.2))
          encWY encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
          fun _ => rfl).comp (hdf.prod hy')
      simpa only [condUniversalTMProgram, Function.comp_def] using hfr.bitsAppend hpr
    have hdesc := hdeg_d.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hcond)
    have hebit : ComputableInPolyTime (⇑eBit) encBool encUnary := by
      rw [show ⇑eBit = fun b : Bool => if b then 1 else 0 from
        funext fun b => by cases b <;> rfl]
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.id' (encIn := encBool))
        (.const (1 : ℕ)) (.const (0 : ℕ))
    have hdrop_list : ComputableInPolyTime
        (fun wy : List Bool × List Bool =>
          dropFrame (condUniversalTMProgram wy.1 (mapTarget wy.2)))
        encWY (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.dropFrame.comp hcond)
    have hinp : ComputableInPolyTime
        (fun wy : List Bool × List Bool =>
          (dropFrame (condUniversalTMProgram wy.1 (mapTarget wy.2))).map eBit)
        encWY (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hdrop_list
        (by simpa only [Function.comp_def] using
          hebit.comp (ComputableInPolyTime.snd encWY encBool))
    exact hvis.prod (hdesc.prod hinp)
  obtain ⟨D1, h_pre⟩ := uComputableInO_of_polyTime hpre_poly
  obtain ⟨D0, h_tgt⟩ := uComputableInO_of_polyTime
    (hmap_poly.comp (ComputableInPolyTime.snd encBits encBits))
  let D := max D1 D0
  have h_pre' : ComputableInO
      (fun wy : List Bool × List Bool =>
        ((decodeOpt decA wy.2).isSome,
          (Universal.decodeDesc (unframe (condUniversalTMProgram wy.1 (mapTarget wy.2))),
            (dropFrame (condUniversalTMProgram wy.1 (mapTarget wy.2))).map eBit)))
      encWY (encPair encBool (encPair Universal.eDesc (encList encUnary)))
      (fun wy => ((encWY wy).length + 1) ^ D) (fun wy => ((encWY wy).length + 1) ^ D) :=
    h_pre.mono 1
      (fun wy => (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D1 D0)).trans
        (by simpa only [one_mul] using Nat.le_succ (((encWY wy).length + 1) ^ D)))
      fun wy => (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D1 D0)).trans
        (by simpa only [one_mul] using Nat.le_succ (((encWY wy).length + 1) ^ D))
  have h_tgt' : ComputableInO (fun wy : List Bool × List Bool => mapTarget wy.2) encWY encBits
      (fun wy => ((encWY wy).length + 1) ^ D) (fun wy => ((encWY wy).length + 1) ^ D) :=
    h_tgt.mono 1
      (fun wy => (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right D1 D0)).trans
        (by simpa only [one_mul] using Nat.le_succ (((encWY wy).length + 1) ^ D)))
      fun wy => (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right D1 D0)).trans
        (by simpa only [one_mul] using Nat.le_succ (((encWY wy).length + 1) ^ D))
  refine ⟨C_f, d_f, le_max_left _ _, le_max_left _ _, fun {t} htc ht_mono ht_ge => ?_⟩
  have h_t := htc.computableInO.comp h_tgt'
  have h_chk := ComputableInO.fst' h_pre'
  have h_di := ComputableInO.snd' h_pre'
  have h_d := ComputableInO.fst' h_di
  have h_inp := ComputableInO.snd' h_di
  dsimp only [Function.comp_def] at h_chk h_d h_inp h_t
  have h_arg := h_d.prod (h_inp.prod h_t)
  have h_univ := Universal.computableInO_universal_nlogn.comp h_arg
  have h_both := h_chk.prod h_univ
  obtain ⟨D3, h_post⟩ := uComputableInO_of_polyTime redClassPostFn_poly
  have h_all := h_post.comp h_both
  obtain ⟨c_all, ⟨k_tm, State, _, tm, htm⟩, -⟩ := h_all
  obtain ⟨c_arg, -, harg_len⟩ := h_arg
  obtain ⟨c_both, -, hboth_len⟩ := h_both
  let _instF : Fintype State := Fintype.ofFinite State
  let hdr := redHdr tm
  let C_raw := redClassMaxC c_len D D3 c_arg c_both c_all
  let D_raw := redClassMaxD D D3
  let c_out := max c_len hdr.length
  let C_out := max C_len C_raw
  let D_out := max d_len D_raw
  have hC1 : 1 ≤ C_out :=
    (show 1 ≤ C_raw by dsimp [C_raw, redClassMaxC]; omega).trans (le_max_right _ _)
  have hD1 : 1 ≤ D_out :=
    (show 1 ≤ D_raw by dsimp [D_raw, redClassMaxD]; nlinarith).trans (le_max_right _ _)
  refine ⟨c_out, C_out, D_out, hC1, hD1, fun x => ?_⟩
  let t₀ : ℕ → ℕ := fun m => t (C_f * (m + 1) ^ d_f) + m
  let t' : ℕ → ℕ := fun m => C_out * (t₀ m + 1) ^ D_out
  have hlen_bound : icTimeBounded (encA '' A) t' (encA x) ≤ (encA x).length + c_len := by
    have ht₀_x : (encA x).length + 1 ≤ t₀ (encA x).length := by
      have h1 := ht_ge (C_f * ((encA x).length + 1) ^ d_f)
      dsimp only [t₀]
      omega
    exact hlen (encA '' A) t₀ (encA x) C_out D_out (le_max_left _ _) (le_max_left _ _) ht₀_x
  by_cases htop : icTimeBounded (encB '' B) t (encB (f x)) = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨k, hk_eq⟩ := Option.ne_none_iff_exists'.mp htop
  change icTimeBounded (encB '' B) t (encB (f x)) = ↑k at hk_eq
  by_cases hk_big : (encA x).length + c_len ≤ k
  · calc icTimeBounded (encA '' A) t' (encA x)
        ≤ (encA x).length + c_len := hlen_bound
      _ ≤ k := by exact_mod_cast hk_big
      _ ≤ k + c_out := by exact_mod_cast Nat.le_add_right k c_out
      _ = icTimeBounded (encB '' B) t (encB (f x)) + ↑c_out := by rw [hk_eq]
  · have hk_lt : k < (encA x).length + c_len := Nat.lt_of_not_ge hk_big
    obtain ⟨P_B, hPlen_le, hPcons, hPdec⟩ :=
      icTimeBounded_le_natCast_iff.mp (le_of_eq hk_eq)
    have hPlen : P_B.length ≤ (encA x).length + c_len := hPlen_le.trans hk_lt.le
    let Q := hdr ++ P_B
    have hpost_eq (y : List Bool) :
        let decP := Universal.decodeDesc (unframe (condUniversalTMProgram P_B (mapTarget y)))
        let inpP := (dropFrame (condUniversalTMProgram P_B (mapTarget y))).map eBit
        let ty := t (mapTarget y).length
        redClassPostFn ((decodeOpt decA y).isSome, Universal.universal (decP, inpP, ty)) =
          match decodeOpt decA y with
          | none => [false]
          | some a =>
            match evalInTime P_B t (encB (f a)) with
            | some b => [b]
            | none => [] := by
      dsimp only
      cases hopt : decodeOpt decA y with
      | none =>
        simp [redClassPostFn]
      | some a =>
        have hmap_a : mapTarget y = encB (f a) := by simp [mapTarget, hopt]
        dsimp only [redClassPostFn, Universal.universal]
        simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmap_a]
        rw [evalInTime_eq]
        unfold condUniversalTMRunFor universalTMRunFor Universal.Desc.runFor
        cases hsim : Universal.simulate
            (Universal.decodeDesc (unframe (condUniversalTMProgram P_B (encB (f a)))))
            ((dropFrame (condUniversalTMProgram P_B (encB (f a)))).map eBit)
            (t (encB (f a)).length) with
        | mk out halted =>
          cases halted
          · simp
          · rcases out with _ | ⟨u, _ | ⟨v, l⟩⟩
            · simp
            · by_cases hu : u = 0
              · simp [hu]
              · simp [bne_iff_ne.mpr hu]
            · simp
    have hcons : LConsistent (encA '' A) t' Q := by
      intro y b hy
      rw [evalInTime_eq] at hy
      rw [condUniversalTMRunFor_redHdr] at hy
      cases hrun : tm.runFor (encPair encBits encBits (P_B, y)) (t' y.length) with
      | none => rw [hrun] at hy; simp at hy
      | some out =>
        rw [hrun] at hy
        obtain ⟨u, hu_halt, hu_out⟩ : ∃ u,
            (tm.runFrom (tm.initCfg (encPair encBits encBits (P_B, y))) u).1 = none ∧
            (tm.runFrom (tm.initCfg (encPair encBits encBits (P_B, y))) u).5 =
              encBits (redClassPostFn ((decodeOpt decA y).isSome,
                Universal.universal
                  (Universal.decodeDesc (unframe (condUniversalTMProgram P_B (mapTarget y))),
                   (dropFrame (condUniversalTMProgram P_B (mapTarget y))).map eBit,
                   t (mapTarget y).length))) :=
          ⟨_, (htm (P_B, y)).runFrom_of_le le_rfl⟩
        obtain ⟨hr_halt, hr_out⟩ := (Turing.MultiTapeTM.mem_runFor_iff tm).mp hrun
        have hout_eq : out = redClassPostFn ((decodeOpt decA y).isSome,
            Universal.universal
              (Universal.decodeDesc (unframe (condUniversalTMProgram P_B (mapTarget y))),
               (dropFrame (condUniversalTMProgram P_B (mapTarget y))).map eBit,
               t (mapTarget y).length)) := by
          rcases le_total u (t' y.length) with hle | hle
          · rw [← hr_out, tm.runFrom_eq_of_halt _ hle hu_halt, hu_out, encBits_apply]
          · rw [← hr_out, ← tm.runFrom_eq_of_halt _ hle hr_halt, hu_out, encBits_apply]
        rw [hout_eq, hpost_eq y] at hy
        cases hopt : decodeOpt decA y with
        | none =>
          rw [hopt] at hy
          simp only [Option.some.injEq] at hy
          subst hy
          constructor
          · intro h; exact absurd h Bool.false_ne_true
          · rintro ⟨a, _, ha⟩
            have hsome := (decodeOpt_eq_some_iff decA).mpr ha
            rw [hopt] at hsome
            cases hsome
        | some a =>
          rw [hopt] at hy
          dsimp only at hy
          have hya : encA a = y := (decodeOpt_eq_some_iff decA).mp hopt
          cases hev : evalInTime P_B t (encB (f a)) with
          | none => rw [hev] at hy; simp at hy
          | some b' =>
            rw [hev] at hy
            have hbb' : b' = b := by cases b' <;> cases hy <;> rfl
            subst hbb'
            have hcons_a := hPcons (encB (f a)) b' hev
            rw [hcons_a]
            constructor
            · rintro ⟨c, hcB, hcf⟩
              exact ⟨a, (hmem a).mpr (encB.injective hcf ▸ hcB), hya⟩
            · rintro ⟨a', ha'A, ha'y⟩
              obtain rfl : a' = a := encA.injective (ha'y.trans hya.symm)
              exact ⟨f a', (hmem a').mp ha'A, rfl⟩
    have hdec : (evalInTime Q t' (encA x)).isSome = true := by
      obtain ⟨hc_out, hc_time, hc_space⟩ := htm (P_B, encA x)
      have hein_le := harg_len (P_B, encA x)
      have hboth_le := hboth_len (P_B, encA x)
      dsimp only [Function.comp_def] at hc_out hc_time hc_space hein_le hboth_le
      have hmap_x : mapTarget (encA x) = encB (f x) := by
        simp [mapTarget, (decodeOpt_eq_some_iff decA).mpr rfl]
      let W := (encPair encBits encBits (P_B, encA x)).length
      let decP := Universal.decodeDesc (unframe (condUniversalTMProgram P_B (mapTarget (encA x))))
      let inpP := (dropFrame (condUniversalTMProgram P_B (mapTarget (encA x)))).map eBit
      let ty := t (mapTarget (encA x)).length
      let ein_len := (Universal.eIn (decP, inpP, ty)).length
      let DL := Universal.descLen decP
      let LM := listMax id inpP
      let outP := (encPair encBool Universal.eOut
        ((decodeOpt decA (encA x)).isSome, Universal.universal (decP, inpP, ty))).length
      have hW_le : W ≤ 2 * ((encA x).length + c_len + (encA x).length) + 4 := by
        simp only [W, encPair_apply, encBits_apply, List.length_append, length_frame]
        omega
      have hdesc_le : DL ≤ ein_len := by
        simp only [DL, ein_len, Universal.descLen, length_encPair]
        omega
      have hlmax : LM ≤ 1 := by
        refine listMax_le fun m hm => ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
        cases b <;> decide
      have htm_le0 := redClass_tm_arith c_len D D3 c_arg c_both c_all
        (encA x).length ty W ein_len DL LM outP
        (by have := ht_ge (mapTarget (encA x)).length; omega)
        hW_le hein_le hdesc_le hlmax hboth_le
      have hty_le : ty ≤ t (C_f * ((encA x).length + 1) ^ d_f) := by
        dsimp only [ty]
        rw [hmap_x]
        exact ht_mono (hcf_ge x)
      have hmono_t : c_all * ((((W + 1) ^ D + (((W + 1) ^ D + ((W + 1) ^ D +
          ((W + 1) ^ D + ty))) + (ein_len + (DL + LM + 2) ^ 6 *
            ((ty + 1) * (Nat.log 2 (ty + 1) + 1))))) + (outP + 1) ^ D3) + 1) ≤
          t' (encA x).length := by
        have hstep2 : C_raw * (ty + (encA x).length + 1) ^ D_raw ≤ t' (encA x).length := by
          dsimp only [t', t₀]
          exact Nat.mul_le_mul (le_max_right _ _)
            ((Nat.pow_le_pow_left (by omega) D_raw).trans
              (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
        exact htm_le0.trans hstep2
      have hcx : tm.ComputesInTimeAndSpace (encPair encBits encBits (P_B, encA x))
          (encBits (redClassPostFn ((decodeOpt decA (encA x)).isSome,
            Universal.universal (decP, inpP, ty)))) (t' (encA x).length) _ :=
        ⟨hc_out, hc_time.mono hmono_t, hc_space⟩
      have hmem_x := (Turing.MultiTapeTM.mem_runFor_iff tm).mpr (hcx.runFrom_of_le le_rfl)
      obtain ⟨bx, hbx⟩ := Option.isSome_iff_exists.mp hPdec
      have hpost_x : redClassPostFn ((decodeOpt decA (encA x)).isSome,
          Universal.universal (decP, inpP, ty)) = [bx] := by
        rw [hpost_eq (encA x), (decodeOpt_eq_some_iff decA).mpr rfl]
        dsimp only
        rw [hbx]
      rw [hpost_x, encBits_apply] at hmem_x
      rw [evalInTime_eq]
      rw [condUniversalTMRunFor_redHdr, Option.mem_def.mp hmem_x]
      cases bx <;> rfl
    refine (icTimeBounded_le_natCast_iff.mpr ⟨Q, le_rfl, hcons, hdec⟩).trans ?_
    rw [show Q.length = hdr.length + P_B.length by simp [Q], hk_eq]
    exact_mod_cast show hdr.length + P_B.length ≤ k + c_out by
      dsimp only [c_out]
      omega

/-- **Lemma 4, Part 1 (`lem:easytoeasyhardtohard`)**: If `A ≤_m^p B` via polynomial-time `f`
with an exact total decoder `decA` on `encA`, then for any monotone `TimeConstructible t`
(`∀ m, m + 1 ≤ t m`), there exist `c, C_f, d_f, C, D` (independent of `x`) such that
`ic^{t'}(encA x : encA '' A) ≤ ic^t(encB (f x) : encB '' B) + c` where
`t' m = C * (t (C_f * (m + 1) ^ d_f) + m + 1) ^ D`. -/
theorem icTimeBounded_le_of_polyTimeReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (decA : Decoder encA)
    {A : Set α} {B : Set β} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) (hmem : ∀ a, a ∈ A ↔ f a ∈ B)
    {t : ℕ → ℕ} (htc : TimeConstructible t) (ht_mono : Monotone t)
    (ht_ge : ∀ m, m + 1 ≤ t m) :
    ∃ c C_f d_f C D : ℕ, 1 ≤ C_f ∧ 1 ≤ d_f ∧ ∀ x : α,
      icTimeBounded (encA '' A) (fun m => C * (t (C_f * (m + 1) ^ d_f) + m + 1) ^ D)
        (encA x) ≤ icTimeBounded (encB '' B) t (encB (f x)) + c := by
  obtain ⟨C_f, d_f, hCf, hdf, h⟩ :=
    icTimeBounded_le_of_polyTimeReducible_fixedDeg decA hf hmem
  obtain ⟨c, C, D, -, -, hrest⟩ := h htc ht_mono ht_ge
  exact ⟨c, C_f, d_f, C, D, hCf, hdf, hrest⟩

end Papers.arxiv_2510_01953
