module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Information Extraction Under 3D Grid Refinement

Formalizes Section 6 (`sec:extract-x`, `main.tex:359-474`) of `arXiv:2508.07125` directly on
`CslibFrontier`'s quantum circuit framework (`Cslib.Quantum.Circuit`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.ket`).

Doubling the resolution of a `2^ℓ × 2^ℓ × 2^ℓ` 3D grid splits a single target cell `(i, j, k)`
with 1D index `r = k + 2^ℓ j + 2^{2ℓ} i` into 8 subcells `(2i + δ_i, 2j + δ_j, 2k + δ_k)` with
indices `r' + δ_k + 2^{ℓ+1} δ_j + 2^{2ℓ+2} δ_i` where `r' = 2k + 2^{ℓ+2} j + 2^{2ℓ+3} i`.
Preparing the uniform superposition `|φ^{(2n)}⟩` over these 8 subcells requires shifting the
`X`-gate locations by `+1`, `+2`, `+3` across the three `ℓ`-bit blocks and adding only 3 qubits
and 3 Hadamard gates (`H^{(2ℓ+2)} H^{(ℓ+1)} H^{(0)} |r'⟩ = |φ^{(2n)}⟩`).

## Main definitions

* `Papers.arxiv_2508_07125.natToBits`, `bitsToNat`, `bitsEquiv`: binary encoding between
  `Fin (2 ^ m)` and `Fin m → Bool`.
* `Papers.arxiv_2508_07125.origIndex`, `refinedBaseIndex`, `refinedSubcellIndex`: 1D grid
  indices before and after doubling the grid resolution (`main.tex:364, 442-444`).
* `Papers.arxiv_2508_07125.refinedBitPos`: shifted 1-bit positions `l'_a` (`main.tex:457-461`).
* `Papers.arxiv_2508_07125.placedNot`, `placedHadamard`: single-qubit `X` and `H` placed gates
  in `Cslib.Quantum.PlacedGate`.
* `Papers.arxiv_2508_07125.xPrepCircuit`, `refinedExtractionCircuit`: explicit quantum circuits
  in `Cslib.Quantum.Circuit (3 * ℓ + 3)` preparing `|r'⟩` and `|φ^{(2n)}⟩`.

## Main results

* `Papers.arxiv_2508_07125.refinedSubcellIndex_eq`: exact 8-subcell index formula
  `r' + δ_k + 2n δ_j + 4n² δ_i` (`main.tex:442`).
* `Papers.arxiv_2508_07125.placedHadamard_eval_ket_of_false`:
  `H^{(p)} |s⟩ = (|s⟩ + |s + 2^p⟩) / √2` when bit `p` of `s` is `0` (`main.tex:466`).
* `Papers.arxiv_2508_07125.xPrepCircuit_run`: `X` gates at `{l'_a}` prepare `|r'⟩`
  (`main.tex:463`).
* `Papers.arxiv_2508_07125.refinedExtractionCircuit_run`:
  `H^{(2ℓ+2)} H^{(ℓ+1)} H^{(0)} |r'⟩ = |φ^{(2n)}⟩` (`main.tex:450-452, 471`).
* `Papers.arxiv_2508_07125.refinedExtractionCircuit_inner`: exact Hadamard-test amplitude
  `⟨φ^{(2n)} | x^{(2n)}⟩` as the scaled average over the 8 refined subcells (`main.tex:447`).
* `Papers.arxiv_2508_07125.refinedExtractionCircuit_gate_overhead`: doubling the grid adds
  exactly 3 qubits and 3 Hadamard gates (`main.tex:473`).
-/

public section

namespace Papers.arxiv_2508_07125

open Cslib.Quantum Finset

/-! ### 1. Binary Encoding `Fin (2 ^ m) ≃ (Fin m → Bool)` -/

/-- Least-significant-bit-first binary representation of `x : Fin (2 ^ m)` as `Fin m → Bool`. -/
def natToBits (m : ℕ) (x : Fin (2 ^ m)) : Fin m → Bool :=
  fun p ↦ Nat.testBit x.val p.val

/-- Integer value of a bit vector `b : Fin m → Bool`. -/
def bitsToNatVal {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ p : Fin m, if b p then 2 ^ p.val else 0

private lemma bitsToNatVal_lt {m : ℕ} (b : Fin m → Bool) : bitsToNatVal b < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNatVal]
  | succ k ih =>
    unfold bitsToNatVal
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ p : Fin k, if b p.castSucc then 2 ^ p.castSucc.val else 0) < 2 ^ k := by
      simpa [bitsToNatVal] using ih (fun p ↦ b p.castSucc)
    have hlast : (if b (Fin.last k) then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    calc
      (∑ p : Fin k, if b p.castSucc then 2 ^ p.castSucc.val else 0) +
          (if b (Fin.last k) then 2 ^ (Fin.last k).val else 0)
        < 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- Binary decoding `Fin m → Bool → Fin (2 ^ m)`. -/
def bitsToNat {m : ℕ} (b : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨bitsToNatVal b, bitsToNatVal_lt b⟩

private lemma bitsToNatVal_natToBits (m : ℕ) (x : ℕ) (hx : x < 2 ^ m) :
    bitsToNatVal (natToBits m ⟨x, hx⟩) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [bitsToNatVal]
    omega
  | succ k ih =>
    unfold bitsToNatVal natToBits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero]
    have hdiv : x / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have htail :
        (∑ i : Fin k, if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * bitsToNatVal (natToBits k ⟨x / 2, hdiv⟩) := by
      unfold bitsToNatVal natToBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [htail, ih (x / 2) hdiv]
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    rcases hmod with h0 | h1
    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [h1, decide_true, ↓reduceIte]
      omega

private lemma testBit_bitsToNatVal {m : ℕ} (b : Fin m → Bool) (p : Fin m) :
    Nat.testBit (bitsToNatVal b) p.val = b p := by
  induction m with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    unfold bitsToNatVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have htail : (∑ i : Fin k, if b i.succ then 2 ^ (i.val + 1) else 0) =
        2 * bitsToNatVal (fun i : Fin k ↦ b i.succ) := by
      unfold bitsToNatVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [htail]
    refine Fin.cases ?_ ?_ p
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases hb : b 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNatVal (fun i : Fin k ↦ b i.succ)) / 2 =
          bitsToNatVal (fun i : Fin k ↦ b i.succ) := by
        cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;> omega
      rw [hdiv]
      exact ih (fun i ↦ b i.succ) j

/-- Equivalence between `Fin (2 ^ m)` and `m`-bit strings `Fin m → Bool`. -/
def bitsEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun := natToBits m
  invFun := bitsToNat
  left_inv x := Fin.ext (bitsToNatVal_natToBits m x.val x.isLt)
  right_inv b := funext fun p ↦ testBit_bitsToNatVal b p

/-- The zero index `0 : Fin (2 ^ m)` encodes to the all-`false` bit string. -/
theorem bitsEquiv_zero (m : ℕ) :
    bitsEquiv m ⟨0, by positivity⟩ = fun _ ↦ false := by
  funext p
  simp [bitsEquiv, natToBits]

/-- Flipping bit `p` from `false` to `true` adds `2 ^ p` to the integer value (`main.tex:466`). -/
theorem bitsToNatVal_update_true {m : ℕ} (b : Fin m → Bool) (p : Fin m) (hp : b p = false) :
    bitsToNatVal (Function.update b p true) = bitsToNatVal b + 2 ^ p.val := by
  unfold bitsToNatVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [Function.update_self, ↓reduceIte, hp, Bool.false_eq_true, zero_add]
  have hrest :
      (∑ x ∈ Finset.univ.erase p, if Function.update b p true x then 2 ^ x.val else 0) =
      ∑ x ∈ Finset.univ.erase p, if b x then 2 ^ x.val else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, add_comm]

/-! ### 2. Grid Indices and Bit Shifting Under Resolution Doubling -/

/-- Original 1D index `r = k + 2^ℓ j + 2^{2ℓ} i` of cell `(i, j, k)` in a `2^ℓ × 2^ℓ × 2^ℓ`
grid (`main.tex:364`). -/
def origIndex (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) : Fin (2 ^ (3 * ℓ)) :=
  ⟨k.val + 2 ^ ℓ * j.val + 2 ^ (2 * ℓ) * i.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hpow2 : 2 ^ (2 * ℓ) = 2 ^ ℓ * 2 ^ ℓ := by rw [two_mul, pow_add]
    have hpow3 : 2 ^ (3 * ℓ) = 2 ^ (2 * ℓ) * 2 ^ ℓ := by
      rw [show 3 * ℓ = 2 * ℓ + ℓ by omega, pow_add]
    have hkj : k.val + 2 ^ ℓ * j.val < 2 ^ (2 * ℓ) := by
      calc
        k.val + 2 ^ ℓ * j.val < 2 ^ ℓ + 2 ^ ℓ * j.val := by omega
        _ = 2 ^ ℓ * (j.val + 1) := by ring
        _ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul_left _ hj
        _ = 2 ^ (2 * ℓ) := hpow2.symm
    calc
      k.val + 2 ^ ℓ * j.val + 2 ^ (2 * ℓ) * i.val
        < 2 ^ (2 * ℓ) + 2 ^ (2 * ℓ) * i.val := by omega
      _ = 2 ^ (2 * ℓ) * (i.val + 1) := by ring
      _ ≤ 2 ^ (2 * ℓ) * 2 ^ ℓ := Nat.mul_le_mul_left _ hi
      _ = 2 ^ (3 * ℓ) := hpow3.symm⟩

/-- Refined base index `r' = 2k + 2^{ℓ+2} j + 2^{2ℓ+3} i = 2k + 2n(2j + 2n · 2i)` in the
`2^{ℓ+1} × 2^{ℓ+1} × 2^{ℓ+1}` grid (`main.tex:444, 454`). -/
def refinedBaseIndex (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) : Fin (2 ^ (3 * ℓ + 3)) :=
  ⟨2 * k.val + 2 ^ (ℓ + 2) * j.val + 2 ^ (2 * ℓ + 3) * i.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have h1 : 2 ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ']
    have h2 : 2 ^ (2 * ℓ + 3) = 2 * 2 ^ (2 * ℓ + 2) := by
      rw [show 2 * ℓ + 3 = (2 * ℓ + 2) + 1 by omega, pow_succ']
    have h3 : 2 ^ (2 * ℓ + 2) = 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := by
      rw [show 2 * ℓ + 2 = (ℓ + 1) + (ℓ + 1) by omega, pow_add]
    have h4 : 2 ^ (3 * ℓ + 3) = 2 ^ (2 * ℓ + 2) * 2 ^ (ℓ + 1) := by
      rw [show 3 * ℓ + 3 = (2 * ℓ + 2) + (ℓ + 1) by omega, pow_add]
    have hkj : 2 * k.val + 2 ^ (ℓ + 2) * j.val < 2 ^ (2 * ℓ + 2) := by
      have hk' : 2 * k.val < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
      have hj' : 2 * j.val + 1 ≤ 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
      calc
        2 * k.val + 2 ^ (ℓ + 2) * j.val
          < 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) * (2 * j.val) := by rw [h1]; nlinarith
        _ = 2 ^ (ℓ + 1) * (2 * j.val + 1) := by ring
        _ ≤ 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left _ hj'
        _ = 2 ^ (2 * ℓ + 2) := h3.symm
    have hi' : 2 * i.val + 1 ≤ 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
    calc
      2 * k.val + 2 ^ (ℓ + 2) * j.val + 2 ^ (2 * ℓ + 3) * i.val
        < 2 ^ (2 * ℓ + 2) + 2 ^ (2 * ℓ + 2) * (2 * i.val) := by rw [h2]; nlinarith
      _ = 2 ^ (2 * ℓ + 2) * (2 * i.val + 1) := by ring
      _ ≤ 2 ^ (2 * ℓ + 2) * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left _ hi'
      _ = 2 ^ (3 * ℓ + 3) := h4.symm⟩

/-- Index of the refined subcell `(2i + δ_i, 2j + δ_j, 2k + δ_k)` in the `2n × 2n × 2n` grid
(`main.tex:438-444`). -/
def refinedSubcellIndex (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) (δ : Bool × Bool × Bool) :
    Fin (2 ^ (3 * ℓ + 3)) :=
  origIndex (ℓ + 1)
    ⟨2 * i.val + δ.1.toNat, by
      have := i.isLt; rw [pow_succ']
      cases δ.1 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
    ⟨2 * j.val + δ.2.1.toNat, by
      have := j.isLt; rw [pow_succ']
      cases δ.2.1 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
    ⟨2 * k.val + δ.2.2.toNat, by
      have := k.isLt; rw [pow_succ']
      cases δ.2.2 <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- Exact formula for the 8 refined subcell indices (`main.tex:442`):
`r' + δ_k + 2n · δ_j + 4n² · δ_i`, where `n = 2^ℓ`. -/
theorem refinedSubcellIndex_eq (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) (δ : Bool × Bool × Bool) :
    (refinedSubcellIndex ℓ i j k δ).val =
      (refinedBaseIndex ℓ i j k).val +
        δ.2.2.toNat + 2 * 2 ^ ℓ * δ.2.1.toNat + 4 * (2 ^ ℓ) ^ 2 * δ.1.toNat := by
  simp only [refinedSubcellIndex, origIndex, refinedBaseIndex]
  have h1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
  have h2 : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_succ', pow_succ']; ring
  have h3 : 2 ^ (2 * (ℓ + 1)) = 4 * (2 ^ ℓ) ^ 2 := by
    rw [show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega, pow_add, two_mul, pow_add]
    ring
  have h4 : 2 ^ (2 * ℓ + 3) = 8 * (2 ^ ℓ) ^ 2 := by
    rw [pow_add, two_mul, pow_add]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- Shifted bit-position map `l'_a` (`main.tex:457-461`):
`a + 1` for `a < ℓ`, `a + 2` for `ℓ ≤ a < 2ℓ`, and `a + 3` for `2ℓ ≤ a < 3ℓ`. -/
def refinedBitPos (ℓ : ℕ) (a : Fin (3 * ℓ)) : Fin (3 * ℓ + 3) :=
  if h1 : a.val < ℓ then ⟨a.val + 1, by omega⟩
  else if h2 : a.val < 2 * ℓ then ⟨a.val + 2, by omega⟩
  else ⟨a.val + 3, by omega⟩

theorem refinedBitPos_injective (ℓ : ℕ) : Function.Injective (refinedBitPos ℓ) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  simp only [refinedBitPos] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

private lemma testBit_add_mul_pow_two_lt {x y t p : ℕ} (hp : p < t) :
    Nat.testBit (x + 2 ^ t * y) p = Nat.testBit x p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (x + 2 ^ t * y) / 2 ^ p = x / 2 ^ p + 2 ^ (t - p) * y := by
    have hpow : 2 ^ t = 2 ^ p * 2 ^ (t - p) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hp)]
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (t - p) * y := by
    have hpos : 1 ≤ t - p := by omega
    have h2 : 2 ∣ 2 ^ (t - p) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2 y
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.add_mul_mod_self_left]

private lemma testBit_add_mul_pow_two_ge {x y t p : ℕ} (hx : x < 2 ^ t) (hp : t ≤ p) :
    Nat.testBit (x + 2 ^ t * y) p = Nat.testBit y (p - t) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ p = 2 ^ t * 2 ^ (p - t) := by
    rw [← pow_add, Nat.add_sub_of_le hp]
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hx, zero_add]

private lemma origIndex_testBit (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) (a : Fin (3 * ℓ)) :
    natToBits (3 * ℓ) (origIndex ℓ i j k) a =
      if a.val < ℓ then Nat.testBit k.val a.val
      else if a.val < 2 * ℓ then Nat.testBit j.val (a.val - ℓ)
      else Nat.testBit i.val (a.val - 2 * ℓ) := by
  simp only [natToBits, origIndex]
  have hpow2 : 2 ^ (2 * ℓ) = 2 ^ ℓ * 2 ^ ℓ := by rw [two_mul, pow_add]
  have hkj : k.val + 2 ^ ℓ * j.val < 2 ^ (2 * ℓ) := by
    calc
      k.val + 2 ^ ℓ * j.val < 2 ^ ℓ + 2 ^ ℓ * j.val := by have := k.isLt; omega
      _ = 2 ^ ℓ * (j.val + 1) := by ring
      _ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul_left _ j.isLt
      _ = 2 ^ (2 * ℓ) := hpow2.symm
  split_ifs with h1 h2
  · rw [testBit_add_mul_pow_two_lt (by omega), testBit_add_mul_pow_two_lt h1]
  · rw [testBit_add_mul_pow_two_lt h2, testBit_add_mul_pow_two_ge k.isLt (by omega)]
  · rw [testBit_add_mul_pow_two_ge hkj (by omega)]

/-- Exact bit-by-bit characterization of `r'` (`main.tex:454-462, 469`):
bits `0`, `ℓ + 1`, `2ℓ + 2` are `0`, and each bit at `refinedBitPos ℓ a` equals bit `a` of `r`. -/
theorem refinedBaseIndex_testBit (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) :
    natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k) ⟨0, by omega⟩ = false ∧
    natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k) ⟨ℓ + 1, by omega⟩ = false ∧
    natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k) ⟨2 * ℓ + 2, by omega⟩ = false ∧
    ∀ a : Fin (3 * ℓ),
      natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k) (refinedBitPos ℓ a) =
        natToBits (3 * ℓ) (origIndex ℓ i j k) a := by
  have hk_lt : 2 * k.val < 2 ^ (ℓ + 1) := by rw [pow_succ']; have := k.isLt; omega
  have h1 : 2 ^ (ℓ + 2) = 2 ^ (ℓ + 1) * 2 := by rw [pow_succ]
  have h2 : 2 ^ (2 * ℓ + 3) = 2 ^ (2 * ℓ + 2) * 2 := by
    rw [show 2 * ℓ + 3 = (2 * ℓ + 2) + 1 by omega, pow_succ]
  have h3 : 2 ^ (2 * ℓ + 2) = 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := by
    rw [show 2 * ℓ + 2 = (ℓ + 1) + (ℓ + 1) by omega, pow_add]
  have hkj_lt : 2 * k.val + 2 ^ (ℓ + 2) * j.val < 2 ^ (2 * ℓ + 2) := by
    have hj' : 2 * j.val + 1 ≤ 2 ^ (ℓ + 1) := by rw [pow_succ']; have := j.isLt; omega
    calc
      2 * k.val + 2 ^ (ℓ + 2) * j.val
        < 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) * (2 * j.val) := by rw [h1]; nlinarith
      _ = 2 ^ (ℓ + 1) * (2 * j.val + 1) := by ring
      _ ≤ 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left _ hj'
      _ = 2 ^ (2 * ℓ + 2) := h3.symm
  have hval_rew : (refinedBaseIndex ℓ i j k).val =
      (2 * k.val + 2 ^ (ℓ + 1) * (2 * j.val)) + 2 ^ (2 * ℓ + 2) * (2 * i.val) := by
    simp only [refinedBaseIndex]
    rw [h1, h2]
    ring
  have hkj_lt' : 2 * k.val + 2 ^ (ℓ + 1) * (2 * j.val) < 2 ^ (2 * ℓ + 2) := by
    simpa [h1, mul_assoc] using hkj_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [natToBits, hval_rew]
    rw [testBit_add_mul_pow_two_lt (by omega),
      testBit_add_mul_pow_two_lt (by omega), Nat.testBit_zero]
    simp
  · simp only [natToBits, hval_rew]
    rw [testBit_add_mul_pow_two_lt (by omega),
      testBit_add_mul_pow_two_ge hk_lt le_rfl, Nat.sub_self, Nat.testBit_zero]
    simp
  · simp only [natToBits, hval_rew]
    rw [testBit_add_mul_pow_two_ge hkj_lt' le_rfl, Nat.sub_self, Nat.testBit_zero]
    simp
  · intro a
    rw [origIndex_testBit]
    simp only [natToBits, hval_rew, refinedBitPos]
    split_ifs with ha1 ha2
    · dsimp only
      rw [testBit_add_mul_pow_two_lt (by omega),
        testBit_add_mul_pow_two_lt (by omega), Nat.testBit_succ]
      simp
    · dsimp only
      rw [testBit_add_mul_pow_two_lt (by omega),
        testBit_add_mul_pow_two_ge hk_lt (by omega)]
      have hsub : a.val + 2 - (ℓ + 1) = (a.val - ℓ) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
      simp
    · dsimp only
      rw [testBit_add_mul_pow_two_ge hkj_lt' (by omega)]
      have hsub : a.val + 3 - (2 * ℓ + 2) = (a.val - 2 * ℓ) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
      simp

/-! ### 3. Single-Qubit `X` and `H` Gates on `Cslib.Quantum.Circuit` -/

/-- Single-qubit `X` (NOT) gate placed on qubit `p : Fin m`. -/
noncomputable def placedNot {m : ℕ} (p : Fin m) : PlacedGate m where
  arity := 1
  gate := Gate.not
  wires := ⟨fun _ ↦ p, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Single-qubit Hadamard gate `H^{(p)}` placed on qubit `p : Fin m`. -/
noncomputable def placedHadamard {m : ℕ} (p : Fin m) : PlacedGate m where
  arity := 1
  gate := Gate.hadamard
  wires := ⟨fun _ ↦ p, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Applying `X` on qubit `p` flips bit `p` of a computational basis state `|x⟩`. -/
theorem placedNot_eval_ket {m : ℕ} (p : Fin m) (x : Fin m → Bool) :
    (placedNot p).eval (ket x) = ket (Function.update x p (!x p)) := by
  let A : Fin 1 ↪ Fin m := ⟨fun _ ↦ p, fun a b _ ↦ Subsingleton.elim a b⟩
  let σ : Equiv.Perm (Fin 1 → Bool) :=
    Function.Involutive.toPerm (fun (v : Fin 1 → Bool) (_ : Fin 1) ↦ !v 0)
      (fun v ↦ by funext i; fin_cases i; simp)
  have hperm := PlacedGate.eval_ofPerm_ket σ A x
  change (PlacedGate.mk 1 (Gate.ofPerm σ) A).eval (ket x) = _
  rw [hperm]
  congr 1
  funext q
  by_cases hqp : q = p
  · subst hqp
    have hwire : A 0 = q := rfl
    conv_lhs => rw [← hwire]
    rw [splitEquiv_symm_apply_wire, Function.update_self]
    rfl
  · have hnot : ¬∃ i : Fin 1, A i = q := by
      rintro ⟨i, hi⟩
      exact hqp hi.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ q hnot, Function.update_of_ne hqp]
    rfl

/-- **Section 6 Hadamard Action (`main.tex:466`)**: if qubit `p` of computational basis state `|x⟩`
is `0` (`false`), then `H^{(p)} |x⟩ = (|x⟩ + |x ⊕ e_p⟩) / √2`. -/
theorem placedHadamard_eval_ket_of_false {m : ℕ} (p : Fin m) (x : Fin m → Bool)
    (hx : x p = false) :
    (placedHadamard p).eval (ket x) =
      (((Real.sqrt 2 : ℂ)⁻¹)) • (ket x + ket (Function.update x p true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change (if ∀ j : Fin m, (¬∃ i : Fin 1, p = j) → y j = x j then
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y p) (fun _ ↦ x p)
    else 0) = _
  by_cases hag : ∀ j : Fin m, (¬∃ _ : Fin 1, p = j) → y j = x j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hag).elim), Gate.hadamard_apply]
    rw [hx, Bool.and_false, ite_eq_right_iff.mpr (fun h ↦ (Bool.false_ne_true h).elim),
      one_mul, Complex.ofReal_inv]
    have hy_cases : y = x ∨ y = Function.update x p true := by
      cases hyp : y p
      · left
        funext j
        by_cases hjp : j = p
        · subst hjp; rw [hyp, hx]
        · exact hag j (by rintro ⟨_, h⟩; exact hjp h.symm)
      · right
        funext j
        by_cases hjp : j = p
        · subst hjp; rw [hyp, Function.update_self]
        · rw [Function.update_of_ne hjp]
          exact hag j (by rintro ⟨_, h⟩; exact hjp h.symm)
    have hne : x ≠ Function.update x p true := by
      intro h
      have := congrFun h p
      rw [hx, Function.update_self] at this
      exact Bool.false_ne_true this
    rcases hy_cases with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hag h).elim)]
    have hne1 : y ≠ x := by
      intro h; subst h; exact hag (fun _ _ ↦ rfl)
    have hne2 : y ≠ Function.update x p true := by
      intro h
      apply hag
      intro j hj
      have hjp : j ≠ p := fun hEq ↦ hj ⟨0, hEq.symm⟩
      rw [h, Function.update_of_ne hjp]
    simp [hne1, hne2]

/-! ### 4. Explicit Grid-Refinement Circuit and Main Extraction Theorem -/

/-- Auxiliary `X`-gate preparation circuit applying `X` on every wire in `ws`. -/
noncomputable def notCircuitOfList {m : ℕ} (ws : List (Fin m)) : Circuit m :=
  ws.map placedNot

private lemma notCircuitOfList_eval_ket {m : ℕ} (ws : List (Fin m)) (hnd : ws.Nodup)
    (x : Fin m → Bool) :
    Circuit.eval (notCircuitOfList ws) (ket x) =
      ket (fun q ↦ if q ∈ ws then !x q else x q) := by
  induction ws generalizing x with
  | nil =>
    simp [notCircuitOfList]
  | cons w tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [notCircuitOfList, List.map_cons, Circuit.eval_cons, placedNot_eval_ket]
    change Circuit.eval (notCircuitOfList tl) (ket (Function.update x w (!x w))) = _
    rw [ih hnd.2]
    congr 1
    funext q
    by_cases hqw : q = w
    · subst hqw
      simp [hnd.1]
    · simp [hqw]

/-- The `X`-gate circuit preparing `|r'⟩` from `|0⟩` by applying `X` on `{l'_a : bit a of r = 1}`
(`main.tex:463`). -/
noncomputable def xPrepCircuit (ℓ : ℕ) (r : Fin (2 ^ (3 * ℓ))) : Circuit (3 * ℓ + 3) :=
  notCircuitOfList
    (((List.finRange (3 * ℓ)).filter fun a ↦ natToBits (3 * ℓ) r a).map (refinedBitPos ℓ))

/-- **Section 6 `|r'⟩` Preparation (`main.tex:463`)**: applying `X` gates at the shifted locations
`{l'_a}` prepares `|r'⟩` from `|0^{⊗(3ℓ+3)}⟩`. -/
theorem xPrepCircuit_run (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) :
    Circuit.run (xPrepCircuit ℓ (origIndex ℓ i j k)) (fun _ ↦ false) =
      ket (natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k)) := by
  unfold Circuit.run xPrepCircuit
  set ws := ((List.finRange (3 * ℓ)).filter fun a ↦
    natToBits (3 * ℓ) (origIndex ℓ i j k) a).map (refinedBitPos ℓ)
  have hnd : ws.Nodup :=
    ((List.nodup_finRange (3 * ℓ)).filter _).map (refinedBitPos_injective ℓ)
  rw [notCircuitOfList_eval_ket ws hnd]
  congr 1
  funext q
  have hbits := refinedBaseIndex_testBit ℓ i j k
  by_cases hq : q ∈ ws
  · simp only [hq, ↓reduceIte, Bool.not_false]
    simp only [ws, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    rw [hbits.2.2.2 a, ha]
  · simp only [hq, ↓reduceIte]
    -- `q` is either one of the 3 zero positions `{0, ℓ+1, 2ℓ+2}` or `refinedBitPos ℓ a` with bit 0.
    by_cases hq0 : q.val = 0
    · have hEq : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [hEq, hbits.1]
    · by_cases hq1 : q.val < ℓ + 1
      · let a : Fin (3 * ℓ) := ⟨q.val - 1, by omega⟩
        have hpos : refinedBitPos ℓ a = q := by
          ext; simp [refinedBitPos, a, show q.val - 1 < ℓ by omega]; omega
        rw [← hpos, hbits.2.2.2 a]
        cases ha : natToBits (3 * ℓ) (origIndex ℓ i j k) a
        · rfl
        · exfalso
          apply hq
          simp only [ws, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
          exact ⟨a, ha, hpos⟩
      · by_cases hq2 : q.val = ℓ + 1
        · have hEq : q = ⟨ℓ + 1, by omega⟩ := Fin.ext hq2
          rw [hEq, hbits.2.1]
        · by_cases hq3 : q.val < 2 * ℓ + 2
          · let a : Fin (3 * ℓ) := ⟨q.val - 2, by omega⟩
            have hpos : refinedBitPos ℓ a = q := by
              ext
              simp only [refinedBitPos, a, show ¬(q.val - 2 < ℓ) by omega,
                show q.val - 2 < 2 * ℓ by omega, ↓reduceDIte]
              omega
            rw [← hpos, hbits.2.2.2 a]
            cases ha : natToBits (3 * ℓ) (origIndex ℓ i j k) a
            · rfl
            · exfalso
              apply hq
              simp only [ws, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
              exact ⟨a, ha, hpos⟩
          · by_cases hq4 : q.val = 2 * ℓ + 2
            · have hEq : q = ⟨2 * ℓ + 2, by omega⟩ := Fin.ext hq4
              rw [hEq, hbits.2.2.1]
            · let a : Fin (3 * ℓ) := ⟨q.val - 3, by omega⟩
              have hpos : refinedBitPos ℓ a = q := by
                ext
                simp only [refinedBitPos, a, show ¬(q.val - 3 < ℓ) by omega,
                  show ¬(q.val - 3 < 2 * ℓ) by omega, ↓reduceDIte]
                omega
              rw [← hpos, hbits.2.2.2 a]
              cases ha : natToBits (3 * ℓ) (origIndex ℓ i j k) a
              · rfl
              · exfalso
                apply hq
                simp only [ws, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
                exact ⟨a, ha, hpos⟩

/-- The full grid-refinement extraction circuit `H^{(2ℓ+2)} H^{(ℓ+1)} H^{(0)} X_{r'}`
on `3ℓ + 3` qubits (`main.tex:471`). -/
noncomputable def refinedExtractionCircuit (ℓ : ℕ) (r : Fin (2 ^ (3 * ℓ))) :
    Circuit (3 * ℓ + 3) :=
  xPrepCircuit ℓ r ++
    [placedHadamard ⟨0, by omega⟩,
     placedHadamard ⟨ℓ + 1, by omega⟩,
     placedHadamard ⟨2 * ℓ + 2, by omega⟩]

/-- Target uniform superposition state `|φ^{(2n)}⟩` over the 8 refined subcells
(`main.tex:450-452`). -/
noncomputable def refinedExtractionState (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) : Qubits (3 * ℓ + 3) :=
  ((Real.sqrt 8 : ℂ)⁻¹) •
    ∑ δ : Bool × Bool × Bool, ket (natToBits (3 * ℓ + 3) (refinedSubcellIndex ℓ i j k δ))

private lemma natToBits_refinedSubcell (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) (δ : Bool × Bool × Bool) :
    natToBits (3 * ℓ + 3) (refinedSubcellIndex ℓ i j k δ) =
      Function.update
        (Function.update
          (Function.update (natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k))
            ⟨0, by omega⟩ δ.2.2)
          ⟨ℓ + 1, by omega⟩ δ.2.1)
        ⟨2 * ℓ + 2, by omega⟩ δ.1 := by
  have hbits := refinedBaseIndex_testBit ℓ i j k
  set b0 := natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k)
  set b1 := Function.update b0 ⟨0, by omega⟩ δ.2.2
  set b2 := Function.update b1 ⟨ℓ + 1, by omega⟩ δ.2.1
  set b3 := Function.update b2 ⟨2 * ℓ + 2, by omega⟩ δ.1
  apply (bitsEquiv (3 * ℓ + 3)).symm.injective
  change (bitsEquiv (3 * ℓ + 3)).symm ((bitsEquiv (3 * ℓ + 3)) (refinedSubcellIndex ℓ i j k δ)) = _
  rw [(bitsEquiv (3 * ℓ + 3)).symm_apply_apply]
  apply Fin.ext
  change (refinedSubcellIndex ℓ i j k δ).val = bitsToNatVal b3
  have hb0_val : bitsToNatVal b0 = (refinedBaseIndex ℓ i j k).val :=
    bitsToNatVal_natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k).val
      (refinedBaseIndex ℓ i j k).isLt
  have hb1_val : bitsToNatVal b1 = bitsToNatVal b0 + δ.2.2.toNat := by
    cases h : δ.2.2
    · have : b1 = b0 := by
        funext q; by_cases hq : q = ⟨0, by omega⟩
        · subst hq; simp only [b1, h, Function.update_self]; exact hbits.1.symm
        · simp only [b1, Function.update_of_ne hq]
      rw [this]; simp
    · simpa [b1, h] using bitsToNatVal_update_true b0 ⟨0, by omega⟩ hbits.1
  have hb1_l1 : b1 ⟨ℓ + 1, by omega⟩ = false := by
    have hne : (⟨ℓ + 1, by omega⟩ : Fin (3 * ℓ + 3)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [b1, Function.update_of_ne hne]
    exact hbits.2.1
  have hb2_val : bitsToNatVal b2 = bitsToNatVal b1 + 2 * 2 ^ ℓ * δ.2.1.toNat := by
    cases h : δ.2.1
    · have : b2 = b1 := by
        funext q; by_cases hq : q = ⟨ℓ + 1, by omega⟩
        · subst hq; simp only [b2, h, Function.update_self]; exact hb1_l1.symm
        · simp only [b2, Function.update_of_ne hq]
      rw [this]; simp
    · have hupd := bitsToNatVal_update_true b1 ⟨ℓ + 1, by omega⟩ hb1_l1
      simp only [b2, h, Bool.toNat_true, mul_one] at hupd ⊢
      rw [hupd, pow_succ']
  have hb2_2l2 : b2 ⟨2 * ℓ + 2, by omega⟩ = false := by
    have hne1 : (⟨2 * ℓ + 2, by omega⟩ : Fin (3 * ℓ + 3)) ≠ ⟨ℓ + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne0 : (⟨2 * ℓ + 2, by omega⟩ : Fin (3 * ℓ + 3)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [b2, b1, Function.update_of_ne hne1, Function.update_of_ne hne0]
    exact hbits.2.2.1
  have hb3_val : bitsToNatVal b3 = bitsToNatVal b2 + 4 * (2 ^ ℓ) ^ 2 * δ.1.toNat := by
    cases h : δ.1
    · have : b3 = b2 := by
        funext q; by_cases hq : q = ⟨2 * ℓ + 2, by omega⟩
        · subst hq; simp only [b3, h, Function.update_self]; exact hb2_2l2.symm
        · simp only [b3, Function.update_of_ne hq]
      rw [this]; simp
    · have hupd := bitsToNatVal_update_true b2 ⟨2 * ℓ + 2, by omega⟩ hb2_2l2
      simp only [b3, h, Bool.toNat_true, mul_one] at hupd ⊢
      rw [hupd, show 2 ^ (2 * ℓ + 2) = 4 * (2 ^ ℓ) ^ 2 by
        rw [pow_add, two_mul, pow_add]; ring]
  rw [refinedSubcellIndex_eq, hb3_val, hb2_val, hb1_val, hb0_val]

/-- **Main Section 6 Theorem (`main.tex:450-452, 471`)**: running `refinedExtractionCircuit ℓ r` on
`|0⟩` prepares the exact uniform superposition `|φ^{(2n)}⟩` over the 8 refined subcells
`{(2i + δ_i, 2j + δ_j, 2k + δ_k)}`. -/
theorem refinedExtractionCircuit_run (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) :
    Circuit.run (refinedExtractionCircuit ℓ (origIndex ℓ i j k)) (fun _ ↦ false) =
      refinedExtractionState ℓ i j k := by
  unfold Circuit.run refinedExtractionCircuit
  rw [Circuit.eval_append]
  have hprep : Circuit.eval (xPrepCircuit ℓ (origIndex ℓ i j k)) (ket (fun _ ↦ false)) =
      ket (natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k)) :=
    xPrepCircuit_run ℓ i j k
  rw [hprep]
  set b0 := natToBits (3 * ℓ + 3) (refinedBaseIndex ℓ i j k)
  set p0 : Fin (3 * ℓ + 3) := ⟨0, by omega⟩
  set p1 : Fin (3 * ℓ + 3) := ⟨ℓ + 1, by omega⟩
  set p2 : Fin (3 * ℓ + 3) := ⟨2 * ℓ + 2, by omega⟩
  have hbits := refinedBaseIndex_testBit ℓ i j k
  have hp10 : p1 ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hp20 : p2 ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
  have hp21 : p2 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have hupd_f : ∀ (b : Fin (3 * ℓ + 3) → Bool) (p : Fin (3 * ℓ + 3)),
      b p = false → Function.update b p false = b := by
    intro b p hp; funext q; by_cases hq : q = p
    · subst hq; simp [hp]
    · simp [Function.update_of_ne hq]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  -- Apply H^(0)
  rw [placedHadamard_eval_ket_of_false p0 b0 hbits.1]
  -- Apply H^(ℓ+1)
  rw [map_smul, map_add,
    placedHadamard_eval_ket_of_false p1 b0 hbits.2.1,
    placedHadamard_eval_ket_of_false p1 (Function.update b0 p0 true)
      (by rw [Function.update_of_ne hp10]; exact hbits.2.1)]
  -- Apply H^(2ℓ+2)
  rw [map_smul, map_add, map_smul, map_smul, map_add, map_add,
    placedHadamard_eval_ket_of_false p2 b0 hbits.2.2.1,
    placedHadamard_eval_ket_of_false p2 (Function.update b0 p1 true)
      (by rw [Function.update_of_ne hp21]; exact hbits.2.2.1),
    placedHadamard_eval_ket_of_false p2 (Function.update b0 p0 true)
      (by rw [Function.update_of_ne hp20]; exact hbits.2.2.1),
    placedHadamard_eval_ket_of_false p2 (Function.update (Function.update b0 p0 true) p1 true)
      (by rw [Function.update_of_ne hp21, Function.update_of_ne hp20]; exact hbits.2.2.1)]
  -- Simplify scalar factor (√2)⁻¹ * (√2)⁻¹ * (√2)⁻¹ = (√8)⁻¹
  have hsqrt8 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) =
      (Real.sqrt 8 : ℂ)⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have h8 : (8 : ℝ) = 2 * 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  -- Expand the 8-term Bool × Bool × Bool sum in `refinedExtractionState`
  unfold refinedExtractionState
  simp_rw [natToBits_refinedSubcell]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  -- Normalize all `Function.update _ _ false` identities
  have hf0 : Function.update b0 p0 false = b0 := hupd_f b0 p0 hbits.1
  have hf1_0 : Function.update b0 p1 false = b0 := hupd_f b0 p1 hbits.2.1
  have hf1_1 : Function.update (Function.update b0 p0 true) p1 false =
      Function.update b0 p0 true :=
    hupd_f _ p1 (by rw [Function.update_of_ne hp10]; exact hbits.2.1)
  have hf2_00 : Function.update b0 p2 false = b0 := hupd_f b0 p2 hbits.2.2.1
  have hf2_01 : Function.update (Function.update b0 p0 true) p2 false =
      Function.update b0 p0 true :=
    hupd_f _ p2 (by rw [Function.update_of_ne hp20]; exact hbits.2.2.1)
  have hf2_10 : Function.update (Function.update b0 p1 true) p2 false =
      Function.update b0 p1 true :=
    hupd_f _ p2 (by rw [Function.update_of_ne hp21]; exact hbits.2.2.1)
  have hf2_11 : Function.update (Function.update (Function.update b0 p0 true) p1 true) p2 false =
      Function.update (Function.update b0 p0 true) p1 true :=
    hupd_f _ p2 (by rw [Function.update_of_ne hp21, Function.update_of_ne hp20]; exact hbits.2.2.1)
  change _ = ((Real.sqrt 8 : ℂ)⁻¹) •
    ((ket (Function.update (Function.update (Function.update b0 p0 true) p1 true) p2 true) +
      ket (Function.update (Function.update (Function.update b0 p0 false) p1 true) p2 true)) +
     (ket (Function.update (Function.update (Function.update b0 p0 true) p1 false) p2 true) +
      ket (Function.update (Function.update (Function.update b0 p0 false) p1 false) p2 true)) +
     ((ket (Function.update (Function.update (Function.update b0 p0 true) p1 true) p2 false) +
       ket (Function.update (Function.update (Function.update b0 p0 false) p1 true) p2 false)) +
      (ket (Function.update (Function.update (Function.update b0 p0 true) p1 false) p2 false) +
       ket (Function.update (Function.update (Function.update b0 p0 false) p1 false) p2 false))))
  rw [hf0, hf1_0, hf1_1, hf2_00, hf2_01, hf2_10, hf2_11, ← hsqrt8]
  ext y
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- **Section 6 Inner-Product Extraction (`main.tex:447`)**: the inner product
`⟨φ^{(2n)} | x^{(2n)}⟩` equals `(1/√8)` times the sum of `x^{(2n)}` over the 8 refined subcells
of cell `(i, j, k)`. -/
theorem refinedExtractionCircuit_inner (ℓ : ℕ) (i j k : Fin (2 ^ ℓ))
    (x : Qubits (3 * ℓ + 3)) :
    @inner ℂ _ _ (Circuit.run (refinedExtractionCircuit ℓ (origIndex ℓ i j k)) (fun _ ↦ false)) x =
      ((Real.sqrt 8 : ℂ)⁻¹) *
        ∑ δ : Bool × Bool × Bool,
          x.ofLp (natToBits (3 * ℓ + 3) (refinedSubcellIndex ℓ i j k δ)) := by
  rw [refinedExtractionCircuit_run]
  unfold refinedExtractionState
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, ket_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Section 6 Gate Overhead (`main.tex:473`)**: doubling the grid resolution adds exactly 3
qubits (`3(ℓ + 1) = 3ℓ + 3`) and 3 Hadamard gates on top of the `X`-gate preparation circuit. -/
theorem refinedExtractionCircuit_gate_overhead (ℓ : ℕ) (r : Fin (2 ^ (3 * ℓ))) :
    3 * (ℓ + 1) = 3 * ℓ + 3 ∧
      (refinedExtractionCircuit ℓ r).length = (xPrepCircuit ℓ r).length + 3 := by
  refine ⟨by omega, ?_⟩
  simp [refinedExtractionCircuit]

end Papers.arxiv_2508_07125
