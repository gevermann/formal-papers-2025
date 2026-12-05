module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Sinha, Sumitra, Richa Kumari,
   Akashdeep Bhardwaj, Shawon Rahman, "Enhancing Distributed Authorization With Lagrange
   Interpolation And Attribute-Based Encryption", arXiv:2512.21525,
   https://arxiv.org/abs/2512.21525, DOI: https://doi.org/10.5121/ijcnc.2025.17608. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Papers.arxiv_2512_21525.InvolutionCipher
public import Papers.arxiv_2512_21525.ShamirLagrange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Security Analysis: Theorems 1, 2, and 3 (Section 4.2.3)

This module formalizes Section 4.2.3 (*Security Analysis*, Theorems 1–3) of
*Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption*
(`arXiv:2512.21525`, `paper.md:493-514`):

1. **Theorem 1 (Refuted on the paper's Algorithm 2 encryption scheme; `paper.md:497-502`)**:
   - The paper's sole specified data encryption mechanism is Algorithm 2 (`EncryptData`:
     deterministic LCG keystream + bitwise XOR + deterministic bit-by-bit involution cipher
     `bit ↦ (a - bit^(1/p))^p`; Section 3.2 explicitly states *"It encrypts and decrypts data
     using deterministic procedures"*).
   - We instantiate Algorithm 2 as a genuine `Cslib.Crypto.SymmetricCipher`
     (`algorithm2SymmetricCipher`), proving exact decryption correctness and strict PPT /
     polynomial-time computability.
   - Using `Cslib.Crypto.SymmetricCipher.not_indcpa_of_deterministic` and
     `advantage_cpaGame_detCPAAdversary` (Boneh–Shoup Example 5.1), we prove unconditionally under
     standard Lean axioms that `algorithm2SymmetricCipher` achieves CPA advantage `1` against a
     2-query PPT adversary (`theorem1_algorithm2_cpa_advantage_one`) and therefore **cannot**
     satisfy `INDCPA` (`theorem1_algorithm2_not_indcpa`), independent of whether the decisional
     `q`-parallel BDHE assumption holds. We also prove single-ciphertext bit-equality leakage for
     `involutionCipher` (`theorem1_involutionCipher_bit_equality_leakage`).

2. **Theorem 2 (Faithfully proved; `paper.md:503-508`)**:
   - **Parabolic 3-point sufficiency (`theorem2_parabolic_sufficiency`)**: any 3 distinct
     participants (Organization Server, Owner, Receiver) in the `(3, n)` Shamir scheme over
     `ZMod p` reconstruct both the secret key `a₀` and the full parabolic polynomial
     `a₀ + a₁ X + a₂ X²`.
   - **Threshold information-theoretic privacy (`theorem2_threshold_secrecy`)**: any coalition `s`
     holding fewer than `j` shares in the `(j, n)` Shamir scheme over `ZMod p` obtains secret-
     independent uniform views, unchanged posterior secret distributions, and zero mutual
     information with the secret.
   - **Exact guessing probability `P_i` (`theorem2_guessing_probability_uniform`)**: directly
     formalizing `P_i` from Theorem 2's proof (`paper.md:507`), any unbounded randomized guessing
     strategy given `i = s.card < j` shares of a uniform secret in `ZMod p` succeeds with
     probability exactly `1 / p`.

3. **Theorem 3 (Counterexample on single-parabola Algorithm 1 + exact per-user parabolic repair;
   `paper.md:509-514`)**:
   - **Single-parabola collusion attack (`theorem3_single_parabola_collusion_attack`,
     `theorem3_table1_collusion_attack`)**: when all `n ≥ 5` participants receive shares on a
     single shared parabola (Algorithm 1 and Table 1), any 3 colluding receivers (e.g.,
     `D₀ = (1, 1494)`, `D₂ = (3, 2578)`, `D₅ = (6, 5614)` in Table 1) reconstruct the secret key
     `a₀` **without** the Organization Server or Owner points. Two colluding receivers remain
     perfectly private (`theorem3_two_receivers_private`).
   - **Per-user independent parabolic access scheme (`perUserParabolicScheme`,
     `theorem3_per_user_collusion_resistance`)**: assigning each user `u : User` an independent
     uniform quadratic polynomial `F_u(X) = a₀ + r_{u,1} X + r_{u,2} X²` evaluated at three
     distinct nonzero role points `(1, 2, 3)` (Server, Owner, Receiver `u`) forms a genuine
     `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` over `authAccessStructure User`
     (`server ∈ s ∧ owner ∈ s ∧ ∃ u, receiver u ∈ s`), achieving perfect correctness and full
     information-theoretic collusion resistance against arbitrarily many colluding receivers, even
     when aided by the Server alone or by the Owner alone.
-/

public section

universe u

namespace Papers.arxiv_2512_21525

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open Cslib.Probability.PMF Turing.MultiTapeTM
open scoped ENNReal Polynomial

/-! ## 1. Theorem 1: Algorithm 2 as a `SymmetricCipher` and IND-CPA Refutation -/

/-- Bit width `Nat.clog 2 (a ^ exp + 1)` sufficient to represent both `involutionBit a exp false`
(`a ^ exp`) and `involutionBit a exp true` (`(a - 1) ^ exp`) without collision. -/
def involutionWordWidth (a exp : ℕ) : ℕ :=
  Nat.clog 2 (a ^ exp + 1)

/-- Fixed-width binary encoding of the discrete involution output `involutionBit a exp b`
(`(a - b^(1/exp))^exp`). -/
def involutionBitWord (a exp : ℕ) (b : Bool) : List Bool :=
  BitString.binaryWord (involutionWordWidth a exp) (involutionBit a exp b)

private theorem involutionBit_lt_two_pow_width {a exp : ℕ} (ha : 1 ≤ a) (b : Bool) :
    involutionBit a exp b < 2 ^ involutionWordWidth a exp := by
  have hle : a ^ exp + 1 ≤ 2 ^ involutionWordWidth a exp :=
    Nat.le_pow_clog (by decide : 1 < 2) (a ^ exp + 1)
  cases b
  · simp only [involutionBit_false]
    omega
  · simp only [involutionBit_true]
    have hpow : (a - 1) ^ exp ≤ a ^ exp := Nat.pow_le_pow_left (by omega) exp
    omega

/-- Each encoded involution bit word has length exactly `involutionWordWidth a exp`. -/
theorem length_involutionBitWord {a exp : ℕ} (ha : 1 ≤ a) (b : Bool) :
    (involutionBitWord a exp b).length = involutionWordWidth a exp :=
  BitString.length_binaryWord (involutionBit_lt_two_pow_width ha b)

/-- The binary words encoding `false` and `true` under `involutionBitWord a exp` are distinct
whenever `1 ≤ a` and `1 ≤ exp`. -/
theorem involutionBitWord_false_ne_true {a exp : ℕ} (ha : 1 ≤ a) (hexp : 1 ≤ exp) :
    involutionBitWord a exp false ≠ involutionBitWord a exp true := by
  intro h
  have hv := congrArg BitString.binaryValue h
  simp only [involutionBitWord, BitString.binaryValue_binaryWord] at hv
  exact Bool.false_ne_true (involutionBit_injective ha hexp hv)

/-- Modular binary seed extraction `seedMod m k = binaryValue k % m`, folding bit-by-bit while
keeping every intermediate state bounded by `m`. -/
def seedMod (m : ℕ) (k : List Bool) : ℕ :=
  k.foldl (fun acc b => (2 * acc + b.toNat) % m) 0

private theorem lcgBits_mod_eq (seed a c m count : ℕ) :
    lcgBits (seed % m) a c m count = lcgBits seed a c m count := by
  cases count with
  | zero => simp only [lcgBits_zero]
  | succ k => simp only [lcgBits_succ, lcgStep_mod_eq]

private def lcgFoldStep (a c m : ℕ) (st : ℕ × List Bool) (_ : Bool) : ℕ × List Bool :=
  let next := lcgStep a c m st.1
  (next, (next % 2 == 1) :: st.2)

private theorem foldl_lcgFoldStep_eq (a c m seed : ℕ) (acc : List Bool) :
    ∀ count : ℕ,
      ((List.replicate count true).foldl (lcgFoldStep a c m) (seed, acc)).2.reverse =
        acc.reverse ++ lcgBits seed a c m count
  | 0 => by simp
  | count + 1 => by
    rw [List.replicate_succ, List.foldl_cons]
    dsimp only [lcgFoldStep]
    rw [foldl_lcgFoldStep_eq a c m (lcgStep a c m seed)
      ((lcgStep a c m seed % 2 == 1) :: acc) count]
    simp [lcgBits_succ]

private theorem foldl_lcgFoldStep_state_bounds {a c m : ℕ} (hm : 0 < m)
    (seed : ℕ) (hseed : seed < m) (acc : List Bool) :
    ∀ k : ℕ,
      let res := (List.replicate k true).foldl (lcgFoldStep a c m) (seed, acc)
      res.1 < m ∧ res.2.length = acc.length + k
  | 0 => ⟨hseed, by simp⟩
  | k + 1 => by
    rw [List.replicate_succ, List.foldl_cons]
    dsimp only [lcgFoldStep]
    have hnext : lcgStep a c m seed < m := lcgStep_lt hm seed
    have ih := foldl_lcgFoldStep_state_bounds (a := a) (c := c) hm (lcgStep a c m seed) hnext
      ((lcgStep a c m seed % 2 == 1) :: acc) k
    exact ⟨ih.1, by simp only [List.length_cons] at ih; omega⟩

/-- Bit-encoded Algorithm 2 encryption (`LCG` + `XOR` + fixed-width binary `InvolutionCipher`)
on an `n`-bit message `msg` under key `k` (`paper.md:265-289`). -/
def algorithm2EncryptBits (aLcg cLcg mLcg a exp n : ℕ) (k msg : List Bool) : List Bool :=
  let keystream := lcgBits (seedMod mLcg k) aLcg cLcg mLcg n
  let xored := xorBits msg keystream
  (xored.map (involutionBitWord a exp)).flatten

/-- Bit-encoded Algorithm 2 decryption matching `algorithm2EncryptBits`, rejecting any ciphertext
whose length is not `n * involutionWordWidth a exp` or which contains an invalid block. -/
def algorithm2DecryptBits (aLcg cLcg mLcg a exp n : ℕ) (k ct : List Bool) : Option (List Bool) :=
  let w := involutionWordWidth a exp
  let enc0 := involutionBitWord a exp false
  let enc1 := involutionBitWord a exp true
  let rows := BitString.listRows n w ct
  if (ct.length == n * w) && rows.all (fun r => (r == enc0) || (r == enc1)) then
    let recovered := rows.map (fun r => r == enc1)
    let keystream := lcgBits (seedMod mLcg k) aLcg cLcg mLcg n
    some (xorBits recovered keystream)
  else
    none

/-- Exact decryption correctness of `algorithm2EncryptBits` / `algorithm2DecryptBits` for every
`n`-bit message `msg` whenever `1 ≤ a` and `1 ≤ exp`. -/
theorem algorithm2DecryptBits_encryptBits {aLcg cLcg mLcg a exp : ℕ}
    (ha : 1 ≤ a) (hexp : 1 ≤ exp) (n : ℕ) (k msg : List Bool) (hmsg : msg.length = n) :
    algorithm2DecryptBits aLcg cLcg mLcg a exp n k
        (algorithm2EncryptBits aLcg cLcg mLcg a exp n k msg) = some msg := by
  set w := involutionWordWidth a exp
  set enc0 := involutionBitWord a exp false
  set enc1 := involutionBitWord a exp true
  set ks := lcgBits (seedMod mLcg k) aLcg cLcg mLcg n
  set xored := xorBits msg ks
  have hks_len : ks.length = n := lcgBits_length _ _ _ _ n
  have hxored_len : xored.length = n := by
    simp only [xored, xorBits_length, hmsg, hks_len, min_self]
  set words := xored.map (involutionBitWord a exp)
  have hwords_len : words.length = n := by simp [words, hxored_len]
  have hwords_w : ∀ r ∈ words, r.length = w := by
    intro r hr
    simp only [words, List.mem_map] at hr
    obtain ⟨b, _, rfl⟩ := hr
    exact length_involutionBitWord ha b
  have hflat_len : words.flatten.length = n * w := by
    rw [List.length_flatten, List.map_congr_left hwords_w, List.map_const', List.sum_replicate,
      smul_eq_mul, hwords_len]
  have hrows : BitString.listRows n w words.flatten = words := by
    rw [← hwords_len]
    exact BitString.listRows_flatten words hwords_w
  have hall : words.all (fun r => (r == enc0) || (r == enc1)) = true := by
    rw [List.all_eq_true]
    intro r hr
    simp only [words, List.mem_map] at hr
    obtain ⟨b, _, rfl⟩ := hr
    cases b <;> simp [enc0, enc1]
  have hne : enc0 ≠ enc1 := involutionBitWord_false_ne_true ha hexp
  have hdec : words.map (fun r => r == enc1) = xored := by
    simp only [words, List.map_map]
    refine List.map_id'' ?_ xored
    intro b
    cases b
    · simp only [Function.comp_apply]
      exact beq_eq_false_iff_ne.mpr hne
    · simp only [Function.comp_apply, enc1, beq_self_eq_true]
  unfold algorithm2DecryptBits algorithm2EncryptBits
  dsimp only
  change (if (words.flatten.length == n * w) &&
      (BitString.listRows n w words.flatten).all (fun r => (r == enc0) || (r == enc1)) then
    some (xorBits ((BitString.listRows n w words.flatten).map (fun r => r == enc1)) ks)
    else none) = some msg
  rw [hflat_len, beq_self_eq_true, hrows, hall, hdec]
  simp only [Bool.and_self, ↓reduceIte]
  exact congrArg some (xorBits_involutive (by rw [hmsg, hks_len]))

private theorem computableInPolyTime_seedMod {m : ℕ} (hm : 0 < m) :
    ComputableInPolyTime (seedMod m) encBits encUnary := by
  unfold seedMod
  have hstep : ComputableInPolyTime (fun p : ℕ × Bool => (2 * p.1 + p.2.toNat) % m)
      (encPair encUnary encBool) encUnary := by
    have hfun : (fun p : ℕ × Bool => (2 * p.1 + p.2.toNat) % m) =
        fun p => (2 * p.1 + if p.2 then 1 else 0) % m := by
      funext ⟨x, b⟩; cases b <;> rfl
    rw [hfun]
    fun_prop
  refine ComputableInPolyTime.foldl' (encA := encBool) (encB := encUnary) (encL := encBits)
    (list := id) (init := fun _ => 0) (step := fun acc b => (2 * acc + b.toNat) % m)
    .id' (.const 0) hstep (B := fun _ => m) (.const m) ?_
  intro k i _
  simp only [encUnary_apply, List.length_replicate, id_eq]
  have hbound : ∀ l : List Bool, ∀ acc : ℕ, acc < m →
      l.foldl (fun a b => (2 * a + b.toNat) % m) acc < m := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons b t ih =>
      intro acc _
      exact ih _ (Nat.mod_lt _ hm)
  exact (hbound (k.take i) 0 hm).le

private theorem computableInPolyTime_lcgBits {a c m : ℕ} (hm : 0 < m) :
    ComputableInPolyTime (fun p : ℕ × ℕ => lcgBits p.1 a c m p.2)
      (encPair encUnary encUnary) encBits := by
  have hstep_eq : (fun p : (ℕ × List Bool) × Bool => lcgFoldStep a c m p.1 p.2) =
      fun p => ((a * p.1.1 + c) % m, ((a * p.1.1 + c) % m % 2 == 1) :: p.1.2) := by
    funext ⟨⟨s, acc⟩, _⟩
    simp only [lcgFoldStep, lcgStep_eq]
  have hstep : ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => lcgFoldStep a c m p.1 p.2)
      (encPair (encPair encUnary encBits) encBool) (encPair encUnary encBits) := by
    rw [hstep_eq]
    fun_prop
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 % m, ([] : List Bool)))
      (encPair encUnary encUnary) (encPair encUnary encBits) := by
    fun_prop
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.2 true)
      (encPair encUnary encUnary) encBits := by
    fun_prop
  have hB : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p : ℕ × ℕ => 2 * m + p.2 + 4) :=
    ComputableInPolyTime.polyBounded (f := fun p : ℕ × ℕ => 2 * m + p.2 + 4) (by fun_prop)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.replicate p.2 true).foldl (lcgFoldStep a c m) (p.1 % m, []))
      (encPair encUnary encUnary) (encPair encUnary encBits) := by
    refine ComputableInPolyTime.foldl' (encA := encBool) (encB := encPair encUnary encBits)
      (encL := encBits) hlist hinit hstep hB ?_
    intro p i hi
    simp only [List.length_replicate] at hi
    rw [List.take_replicate, min_eq_left hi]
    have hbounds := foldl_lcgFoldStep_state_bounds (a := a) (c := c) hm (p.1 % m)
      (Nat.mod_lt p.1 hm) [] i
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    simp only [List.length_nil, zero_add] at hbounds
    omega
  have hrev : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.replicate p.2 true).foldl (lcgFoldStep a c m) (p.1 % m, [])).2.reverse)
      (encPair encUnary encUnary) encBits :=
    ComputableInPolyTime.bitsReverse.comp hfold.snd'
  have heq : (fun p : ℕ × ℕ => lcgBits p.1 a c m p.2) =
      fun p => ((List.replicate p.2 true).foldl (lcgFoldStep a c m) (p.1 % m, [])).2.reverse := by
    funext p
    rw [foldl_lcgFoldStep_eq, List.reverse_nil, List.nil_append, lcgBits_mod_eq]
  rw [heq]
  exact hrev

private theorem computableInPolyTime_algorithm2EncryptBits {aLcg cLcg mLcg : ℕ} (hm : 0 < mLcg)
    (a exp : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        algorithm2EncryptBits aLcg cLcg mLcg a exp p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  have hseed : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => seedMod mLcg p.2.1)
      (encPair encUnary (encPair encBits encBits)) encUnary :=
    (computableInPolyTime_seedMod hm).comp (by fun_prop)
  have hks : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)
      (encPair encUnary (encPair encBits encBits)) encBits :=
    (computableInPolyTime_lcgBits (a := aLcg) (c := cLcg) hm).comp
      (hseed.prod (by fun_prop))
  have hxored : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        xorBits p.2.2 (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1))
      (encPair encUnary (encPair encBits encBits)) encBits := by
    have hfun : (fun p : ℕ × List Bool × List Bool =>
        xorBits p.2.2 (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)) =
        fun p => List.zipWith xor p.2.2 (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1) := by
      funext p
      exact xorBits_eq_zipWith _ _
    rw [hfun]
    exact ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) hks
  have hword : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × Bool => involutionBitWord a exp p.2)
      (encPair (encPair encUnary (encPair encBits encBits)) encBool) encBits := by
    have hfun : (fun p : (ℕ × List Bool × List Bool) × Bool => involutionBitWord a exp p.2) =
        fun p => if p.2 then involutionBitWord a exp true else involutionBitWord a exp false := by
      funext ⟨_, b⟩; cases b <;> rfl
    rw [hfun]
    fun_prop
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (xorBits p.2.2 (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)).map
          (involutionBitWord a exp))
      (encPair encUnary (encPair encBits encBits)) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (encA := encBool) (encB := encBits)
      (ComputableInPolyTime.bitsToList.comp hxored) hword
  exact ComputableInPolyTime.bitsFlatten hmap

private theorem computableInPolyTime_algorithm2DecryptBits {aLcg cLcg mLcg : ℕ} (hm : 0 < mLcg)
    (a exp : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        algorithm2DecryptBits aLcg cLcg mLcg a exp p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) (encOption encBits) := by
  set w := involutionWordWidth a exp
  set enc0 := involutionBitWord a exp false
  set enc1 := involutionBitWord a exp true
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => BitString.listRows p.1 w p.2.2)
      (encPair encUnary (encPair encBits encBits)) (encList encBits) := by
    fun_prop
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.2.2.length == p.1 * w) &&
          (BitString.listRows p.1 w p.2.2).all (fun r => (r == enc0) || (r == enc1)))
      (encPair encUnary (encPair encBits encBits)) encBool := by
    have hlen : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.2.length == p.1 * w)
        (encPair encUnary (encPair encBits encBits)) encBool := by fun_prop
    have hall : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (BitString.listRows p.1 w p.2.2).all (fun r => (r == enc0) || (r == enc1)))
        (encPair encUnary (encPair encBits encBits)) encBool :=
      ComputableInPolyTime.allWithInput hrows (by fun_prop)
    exact ComputableInPolyTime.bool_and.comp (hlen.prod hall)
  have hrec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (BitString.listRows p.1 w p.2.2).map (fun r => r == enc1))
      (encPair encUnary (encPair encBits encBits)) encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.mapWithInput (encA := encBits) (encB := encBool) hrows (by fun_prop))
  have hseed : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => seedMod mLcg p.2.1)
      (encPair encUnary (encPair encBits encBits)) encUnary :=
    (computableInPolyTime_seedMod hm).comp (by fun_prop)
  have hks : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)
      (encPair encUnary (encPair encBits encBits)) encBits :=
    (computableInPolyTime_lcgBits (a := aLcg) (c := cLcg) hm).comp
      (hseed.prod (by fun_prop))
  have hplain : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        xorBits ((BitString.listRows p.1 w p.2.2).map (fun r => r == enc1))
          (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1))
      (encPair encUnary (encPair encBits encBits)) encBits := by
    have hfun : (fun p : ℕ × List Bool × List Bool =>
        xorBits ((BitString.listRows p.1 w p.2.2).map (fun r => r == enc1))
          (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)) =
        fun p => List.zipWith xor ((BitString.listRows p.1 w p.2.2).map (fun r => r == enc1))
          (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1) := by
      funext p
      exact xorBits_eq_zipWith _ _
    rw [hfun]
    exact ComputableInPolyTime.bitsZipWithInput xor hrec hks
  unfold algorithm2DecryptBits
  have hsome : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        some (xorBits ((BitString.listRows p.1 w p.2.2).map (fun r => r == enc1))
          (lcgBits (seedMod mLcg p.2.1) aLcg cLcg mLcg p.1)))
      (encPair encUnary (encPair encBits encBits)) (encOption encBits) := by
    fun_prop
  exact ComputableInPolyTime.ite hcond hsome (.const none)

/-- Canonical `Cslib.Crypto.SymmetricCipher` instantiation of the paper's Algorithm 2 (`LCG` +
`XOR` + fixed-width binary `InvolutionCipher`) for arbitrary positive modulus `mLcg > 0` and
involution parameters `1 ≤ a`, `1 ≤ exp`. -/
noncomputable def algorithm2SymmetricCipher (aLcg cLcg mLcg : ℕ) (hm : 0 < mLcg)
    (a exp : ℕ) (ha : 1 ≤ a) (hexp : 1 ≤ exp) : SymmetricCipher where
  keyGen := BitString.sampleList
  encrypt n k msg := pure (algorithm2EncryptBits aLcg cLcg mLcg a exp n k msg)
  decrypt n k ct := algorithm2DecryptBits aLcg cLcg mLcg a exp n k ct
  keyGen_ppt := isPPTOn_sampleList
  encrypt_ppt := (computableInPolyTime_algorithm2EncryptBits hm a exp).isPPTOn
  decrypt_polyTime := computableInPolyTime_algorithm2DecryptBits hm a exp
  decrypt_encrypt n k _ msg hmsg ct hct := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    exact algorithm2DecryptBits_encryptBits ha hexp n k msg hmsg

/-- **Theorem 1 refutation — quantitative advantage `1` (`paper.md:497-502`)**:
at every security parameter `n ≥ 1`, the 2-query PPT adversary `detCPAAdversary` achieves adaptive
IND-CPA advantage `1` against Algorithm 2's deterministic symmetric cipher. -/
theorem theorem1_algorithm2_cpa_advantage_one (aLcg cLcg mLcg : ℕ) (hm : 0 < mLcg)
    (a exp : ℕ) (ha : 1 ≤ a) (hexp : 1 ≤ exp) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval
        ((algorithm2SymmetricCipher aLcg cLcg mLcg hm a exp ha hexp).cpaGame
          (SymmetricCipher.detCPAAdversary (fun m => m * involutionWordWidth a exp)) false n))
      (ProbComp.eval
        ((algorithm2SymmetricCipher aLcg cLcg mLcg hm a exp ha hexp).cpaGame
          (SymmetricCipher.detCPAAdversary (fun m => m * involutionWordWidth a exp)) true n)) =
      1 := by
  refine SymmetricCipher.advantage_cpaGame_detCPAAdversary
    (algorithm2SymmetricCipher aLcg cLcg mLcg hm a exp ha hexp)
    (fun m => m * involutionWordWidth a exp) hn ?_ ?_
  · intro k _ msg hmsg ct hct
    simp only [algorithm2SymmetricCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    unfold algorithm2EncryptBits
    set ks := lcgBits (seedMod mLcg k) aLcg cLcg mLcg n
    set xored := xorBits msg ks
    have hwords_w : ∀ r ∈ xored.map (involutionBitWord a exp),
        r.length = involutionWordWidth a exp := by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨b, _, rfl⟩ := hr
      exact length_involutionBitWord ha b
    rw [List.length_flatten, List.map_congr_left hwords_w, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_map, xorBits_length, hmsg, lcgBits_length, min_self]
  · intro k _
    exact ⟨algorithm2EncryptBits aLcg cLcg mLcg a exp n k (List.replicate n false),
      ProbComp.eval_pure _⟩

/-- **Theorem 1 refutation (`paper.md:497-502`)**:
Algorithm 2 (`algorithm2SymmetricCipher`) is unconditionally **not** IND-CPA secure under standard
Lean axioms, because its encryption procedure is deterministic (Boneh–Shoup Example 5.1, via
`Cslib.Crypto.SymmetricCipher.not_indcpa_of_deterministic`). This holds regardless of whether the
decisional `q`-parallel BDHE assumption holds. -/
theorem theorem1_algorithm2_not_indcpa (aLcg cLcg mLcg : ℕ) (hm : 0 < mLcg)
    (a exp : ℕ) (ha : 1 ≤ a) (hexp : 1 ≤ exp) :
    ¬ (algorithm2SymmetricCipher aLcg cLcg mLcg hm a exp ha hexp).INDCPA :=
  SymmetricCipher.not_indcpa_of_deterministic _ 0 fun n _ k _ =>
    ⟨algorithm2EncryptBits aLcg cLcg mLcg a exp n k (List.replicate n false), ProbComp.eval_pure _⟩

/-- Concrete non-vacuity witness for Theorem 1's refutation instantiated on the paper's Section 4
`N1` LCG parameters `(a = 1674, c = 1234, m = 231)` (`paper.md:375`) and involution parameters
`(a = 1234, exp = 2)`. -/
theorem theorem1_section4_n1_witness :
    ¬ (algorithm2SymmetricCipher n1Params.a n1Params.c n1Params.m n1Params_m_pos
        1234 2 (by decide) (by decide)).INDCPA :=
  theorem1_algorithm2_not_indcpa n1Params.a n1Params.c n1Params.m n1Params_m_pos
    1234 2 (by decide) (by decide)

/-- **One-time bit-equality leakage of `InvolutionCipher` alone (`paper.md:278-283`)**:
for any `1 ≤ a` and `1 ≤ n`, two ciphertext coordinates of `involutionCipher a n data` coincide iff
the corresponding plaintext bits coincide; in particular, `involutionCipher` deterministically
separates `[false, false]` from `[false, true]` on a single ciphertext without knowing the key. -/
theorem theorem1_involutionCipher_bit_equality_leakage {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (data : List Bool) {i j : ℕ} (hi : i < data.length) (hj : j < data.length) :
    ((involutionCipher (a : ℝ) (n : ℝ) data)[i]'(by simpa using hi) =
      (involutionCipher (a : ℝ) (n : ℝ) data)[j]'(by simpa using hj)) ↔ data[i] = data[j] := by
  rw [involutionCipher_getElem (a : ℝ) (n : ℝ) data i hi,
    involutionCipher_getElem (a : ℝ) (n : ℝ) data j hj,
    involutionMap_bit_eq ha hn, involutionMap_bit_eq ha hn, Nat.cast_inj]
  exact ⟨fun h => involutionBit_injective ha hn h, fun h => congrArg (involutionBit a n) h⟩

/-! ## 2. Theorem 2: Parabolic Sufficiency and Threshold Privacy (Section 4.2.3, `paper.md:503-508`)
-/

/-- **Theorem 2 — Part 1 (Parabolic 3-point sufficiency, `paper.md:505`)**:
in the `(3, n)` Shamir scheme over `ZMod p` (`p` prime, `3 ≤ n < p`), any three pairwise distinct
participants (Organization Server, Owner, and Receiver) form an authorized coalition that
reconstructs both the secret key `a₀` and the full parabolic polynomial `a₀ + a₁ X + a₂ X²`. -/
theorem theorem2_parabolic_sufficiency (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (hnp : n < p)
    (a₀ a₁ a₂ : ZMod p) {server owner receiver : Fin n}
    (hso : server ≠ owner) (hsr : server ≠ receiver) (hor : owner ≠ receiver) :
    let params := shamirParams p 3 n (by omega) hn3 hnp
    let coal : Finset (Fin n) := {server, owner, receiver}
    Shamir.authorized params coal ∧
      Shamir.reconstruct params coal
        (fun i : coal => Shamir.share params ![a₁, a₂] a₀ i.1) = a₀ ∧
      quadLagrangeInterpolate (shamirPoint p n server) (shamirPoint p n owner)
        (shamirPoint p n receiver)
        (Shamir.share params ![a₁, a₂] a₀ server)
        (Shamir.share params ![a₁, a₂] a₀ owner)
        (Shamir.share params ![a₁, a₂] a₀ receiver) = parabolicPoly a₀ a₁ a₂ := by
  have hcard : ({server, owner, receiver} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hor]
    simp [hso, hsr]
  have hauth : Shamir.authorized (shamirParams p 3 n (by omega) hn3 hnp)
      {server, owner, receiver} :=
    (shamirParams_authorized_iff p 3 n (by omega) hn3 hnp _).mpr (by omega)
  have hrec : Shamir.reconstruct (shamirParams p 3 n (by omega) hn3 hnp)
      {server, owner, receiver}
      (fun i => Shamir.share (shamirParams p 3 n (by omega) hn3 hnp) ![a₁, a₂] a₀ i.1) = a₀ :=
    shamir_reconstruct_of_card_ge p 3 n (by omega) hn3 hnp ![a₁, a₂] a₀ (by omega)
  have hpinj := (shamirParams p 3 n (by omega) hn3 hnp).point_injective
  have hpoly : quadLagrangeInterpolate (shamirPoint p n server) (shamirPoint p n owner)
      (shamirPoint p n receiver)
      (Shamir.share (shamirParams p 3 n (by omega) hn3 hnp) ![a₁, a₂] a₀ server)
      (Shamir.share (shamirParams p 3 n (by omega) hn3 hnp) ![a₁, a₂] a₀ owner)
      (Shamir.share (shamirParams p 3 n (by omega) hn3 hnp) ![a₁, a₂] a₀ receiver) =
      parabolicPoly a₀ a₁ a₂ := by
    rw [shamir_share_parabolic_eq, shamir_share_parabolic_eq, shamir_share_parabolic_eq]
    exact (parabolicPoly_reconstruct_eq a₀ a₁ a₂
      (fun h => hso (hpinj h)) (fun h => hsr (hpinj h)) (fun h => hor (hpinj h))).1
  exact ⟨hauth, hrec, hpoly⟩

/-- **Theorem 2 — Part 2 (Information-theoretic privacy with `< j` shares, `paper.md:505-507`)**:
for any threshold `1 ≤ j ≤ n < p` and any coalition `s` possessing fewer than `j` shares
(`s.card < j`), the adversary's view distribution is independent of the secret and uniform on
`s → ZMod p`, the posterior secret distribution equals the prior for every secret distribution, and
the Shannon mutual information between the secret and `s`'s shares is identically `0`. -/
theorem theorem2_threshold_secrecy (p j n : ℕ) [Fact p.Prime]
    (hj : 1 ≤ j) (hjn : j ≤ n) (hnp : n < p)
    {s : Finset (Fin n)} (hs : s.card < j) :
    let scheme := shamirAccessScheme p j n hj hjn hnp
    let src := uniformOfFintype (Shamir.Randomness (shamirParams p j n hj hjn hnp))
    ¬ scheme.access.authorized s ∧
      (∀ secret₀ secret₁ : ZMod p, scheme.viewDist src s secret₀ = scheme.viewDist src s secret₁) ∧
      (∀ secret : ZMod p, scheme.viewDist src s secret = uniformOfFintype (s → ZMod p)) ∧
      (∀ (secretDist : PMF (ZMod p)) (v : s → ZMod p)
        (hv : v ∈ (secretDist.bind (scheme.viewDist src s)).support),
        scheme.posteriorSecretDist src s secretDist v hv = secretDist) ∧
      (∀ secretDist : PMF (ZMod p),
        mutualInfo (jointSecretView src scheme.share s secretDist) = 0) := by
  dsimp only
  rw [shamirAccessScheme_eq_uniform]
  have hunauth : ¬ (shamirUniformAccessScheme (shamirParams p j n hj hjn hnp)).access.authorized
      s := by
    rw [shamirUniformAccessScheme_access, shamirAccessStructure_authorized_iff,
      shamirParams_authorized_iff]
    omega
  refine ⟨hunauth, ?_, ?_, ?_, ?_⟩
  · intro secret₀ secret₁
    exact (shamirUniformAccessScheme (shamirParams p j n hj hjn hnp)).view_indist _
      (Set.mem_singleton _) s hunauth secret₀ secret₁
  · intro secret
    exact shamirUniform_viewDist_eq (shamirParams p j n hj hjn hnp) hunauth secret
  · intro secretDist v hv
    exact (shamirUniformAccessScheme (shamirParams p j n hj hjn hnp)).perfectlyPrivate _
      (Set.mem_singleton _) s hunauth secretDist v hv
  · intro secretDist
    exact shamirUniform_mutualInfo_eq_zero (shamirParams p j n hj hjn hnp) hunauth secretDist

/-- Probability `P_i` that a guessing adversary `guess : (s → ZMod p) → PMF (ZMod p)` correctly
outputs a secret drawn from `secretDist` after observing the shares of coalition `s` under uniform
Shamir randomness (Theorem 2 proof, `paper.md:507`). -/
noncomputable def shamirGuessingProb (p j n : ℕ) [Fact p.Prime]
    (hj : 1 ≤ j) (hjn : j ≤ n) (hnp : n < p)
    (s : Finset (Fin n)) (secretDist : PMF (ZMod p))
    (guess : (s → ZMod p) → PMF (ZMod p)) : ℝ≥0∞ :=
  (secretDist.bind fun secret =>
    ((shamirAccessScheme p j n hj hjn hnp).viewDist
      (uniformOfFintype (Shamir.Randomness (shamirParams p j n hj hjn hnp))) s secret).bind
      fun view => (guess view).map fun g => decide (g = secret)) true

/-- **Theorem 2 — Exact guessing probability `P_i = 1 / p` (`paper.md:507`)**:
when the secret key is uniformly distributed on `ZMod p` and the adversary holds `i = s.card < j`
shares, EVERY (even computationally unbounded) randomized guessing strategy succeeds with
probability exactly `1 / p`, identical to blind guessing with `0` shares. -/
theorem theorem2_guessing_probability_uniform (p j n : ℕ) [Fact p.Prime]
    (hj : 1 ≤ j) (hjn : j ≤ n) (hnp : n < p)
    {s : Finset (Fin n)} (hs : s.card < j)
    (guess : (s → ZMod p) → PMF (ZMod p)) :
    shamirGuessingProb p j n hj hjn hnp s (uniformOfFintype (ZMod p)) guess =
      (p : ℝ≥0∞)⁻¹ := by
  have hview := (theorem2_threshold_secrecy p j n hj hjn hnp hs).2.2.1
  set u := uniformOfFintype (s → ZMod p)
  have htsum_eq : ∀ secret : ZMod p,
      ((u.bind fun view => (guess view).map fun g => decide (g = secret)) true) =
        ∑' view : s → ZMod p, u view * (guess view) secret := by
    intro secret
    rw [PMF.bind_apply]
    refine tsum_congr fun view => ?_
    congr 1
    rw [PMF.map_apply, tsum_eq_single secret]
    · simp
    · intro g hg
      simp [hg]
  unfold shamirGuessingProb
  rw [PMF.bind_apply]
  have hstep1 : (∑' secret : ZMod p, (uniformOfFintype (ZMod p)) secret *
      (((shamirAccessScheme p j n hj hjn hnp).viewDist
          (uniformOfFintype (Shamir.Randomness (shamirParams p j n hj hjn hnp))) s secret).bind
        fun view => (guess view).map fun g => decide (g = secret)) true) =
      ∑' secret : ZMod p, ((p : ℝ≥0∞)⁻¹ * ∑' view : s → ZMod p, u view * (guess view) secret) := by
    refine tsum_congr fun secret => ?_
    rw [hview secret, htsum_eq secret, uniformOfFintype_apply, ZMod.card]
  rw [hstep1, ENNReal.tsum_mul_left, tsum_comm]
  have hinner : (∑' view : s → ZMod p, ∑' secret : ZMod p, u view * (guess view) secret) = 1 := by
    calc
      (∑' view : s → ZMod p, ∑' secret : ZMod p, u view * (guess view) secret) =
          ∑' view : s → ZMod p, u view * ∑' secret : ZMod p, (guess view) secret :=
        tsum_congr fun view => ENNReal.tsum_mul_left
      _ = ∑' view : s → ZMod p, u view * 1 :=
        tsum_congr fun view => by rw [PMF.tsum_coe]
      _ = ∑' view : s → ZMod p, u view := by simp
      _ = 1 := PMF.tsum_coe u
  rw [hinner, mul_one]

/-- The prime modulus `p = 7919` (`> 1234`) used for concrete finite-field witnesses. -/
theorem natPrime_7919 : Nat.Prime 7919 := by
  norm_num

/-- Non-degenerate joint witness for Theorem 2 on prime `p = 7919`, `n = 6`, threshold `j = 3`,
and the paper's worked parabolic coefficients `(a₀ = 1234, a₁ = 166, a₂ = 94)`. -/
theorem theorem2_concrete_witness :
    let _ : Fact (Nat.Prime 7919) := ⟨natPrime_7919⟩
    let params := shamirParams 7919 3 6 (by decide) (by decide) (by decide)
    Shamir.reconstruct params ({⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 6))
      (fun i => Shamir.share params ![166, 94] 1234 i.1) = (1234 : ZMod 7919) ∧
      ∀ guess : (({⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 6)) → ZMod 7919) → PMF (ZMod 7919),
        shamirGuessingProb 7919 3 6 (by decide) (by decide) (by decide)
          ({⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 6))
          (uniformOfFintype (ZMod 7919)) guess = (7919 : ℝ≥0∞)⁻¹ := by
  have : Fact (Nat.Prime 7919) := ⟨natPrime_7919⟩
  refine ⟨?_, ?_⟩
  · exact (theorem2_parabolic_sufficiency 7919 6 (by decide) (by decide) 1234 166 94
      (server := ⟨1, by decide⟩) (owner := ⟨3, by decide⟩) (receiver := ⟨4, by decide⟩)
      (by decide) (by decide) (by decide)).2.1
  · intro guess
    have hcard : ({⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 6)).card < 3 := by decide
    exact theorem2_guessing_probability_uniform 7919 3 6 (by decide) (by decide) (by decide)
      hcard guess

/-! ## 3. Theorem 3: Single-Parabola Collusion Attack and Per-User Parabolic Repair -/

/-- **Theorem 3 counterexample on literal single-parabola sharing (Algorithm 1 & Table 1)**:
whenever all `n ≥ 5` participants receive shares on the same degree-2 parabola, any three
colluding receivers `r₁, r₂, r₃` distinct from `server` and `owner` reconstruct the secret key `a₀`
**without** either the Organization Server point or the Owner point. -/
theorem theorem3_single_parabola_collusion_attack (p n : ℕ) [Fact p.Prime]
    (hn5 : 5 ≤ n) (hnp : n < p) (a₀ a₁ a₂ : ZMod p)
    {server owner r₁ r₂ r₃ : Fin n}
    (hs1 : server ≠ r₁) (hs2 : server ≠ r₂) (hs3 : server ≠ r₃)
    (ho1 : owner ≠ r₁) (ho2 : owner ≠ r₂) (ho3 : owner ≠ r₃)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    let params := shamirParams p 3 n (by omega) (by omega) hnp
    let colluders : Finset (Fin n) := {r₁, r₂, r₃}
    server ∉ colluders ∧ owner ∉ colluders ∧
      Shamir.reconstruct params colluders
        (fun i : colluders => Shamir.share params ![a₁, a₂] a₀ i.1) = a₀ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hs1, hs2, hs3]
  · simp [ho1, ho2, ho3]
  · exact (theorem2_parabolic_sufficiency p n (by omega) hnp a₀ a₁ a₂ h12 h13 h23).2.1

/-- **Concrete Table 1 collusion witness (`paper.md:209-225`)**:
in Table 1 (`F(X) = 94 X² + 166 X + 1234`), where `D₁ = (2, 1942)` is the Organization Server point
and `D₃ = (4, 3402)` is the Owner point, three other participants holding `D₀ = (1, 1494)`,
`D₂ = (3, 2578)`, and `D₅ = (6, 5614)` reconstruct both `F(X)` and the secret key `1234` without
either `D₁` or `D₃`. -/
theorem theorem3_table1_collusion_attack :
    quadLagrangeInterpolate (1 : ℚ) 3 6 1494 2578 5614 = exampleParabolicPoly ∧
      (quadLagrangeInterpolate (1 : ℚ) 3 6 1494 2578 5614).eval 0 = 1234 := by
  have ht := table1_evaluations
  have hrec := parabolicPoly_reconstruct_eq (F := ℚ) 1234 166 94
    (x₀ := 1) (x₁ := 3) (x₂ := 6) (by norm_num) (by norm_num) (by norm_num)
  rw [exampleParabolicPoly_eq]
  rw [exampleParabolicPoly_eq] at ht
  rw [← ht.1, ← ht.2.2.1, ← ht.2.2.2.2.2]
  exact hrec

/-- Even on a single parabola (`k = 3`), any coalition of at most 2 receivers (without Server and
Owner) remains information-theoretically private with zero mutual information. -/
theorem theorem3_two_receivers_private (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (hnp : n < p)
    (r₁ r₂ : Fin n) (secretDist : PMF (ZMod p)) :
    mutualInfo (jointSecretView
      (uniformOfFintype (Shamir.Randomness (shamirParams p 3 n (by omega) hn3 hnp)))
      (shamirAccessScheme p 3 n (by omega) hn3 hnp).share {r₁, r₂} secretDist) = 0 := by
  have hcard : ({r₁, r₂} : Finset (Fin n)).card < 3 := by
    calc
      ({r₁, r₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ < 3 := by decide
  exact (theorem2_threshold_secrecy p 3 n (by omega) hn3 hnp hcard).2.2.2.2 secretDist

/-! ### Per-User Independent Parabolic Access Scheme (Sharp Repair for Theorem 3) -/

/-- Participant roles in the distributed authorization system (Section 3, Section 3.4, Theorem 3):
the Organization Server, the Data Owner, and each Data Receiver `u : User`. -/
inductive AuthParty (User : Type*) where
  /-- The Organization Server. -/
  | server
  /-- The Data Owner. -/
  | owner
  /-- A Data Receiver `u : User` with distinct credentials `(U_i, UT_i, UC_i)`. -/
  | receiver (u : User)
  deriving DecidableEq

/-- Canonical equivalence `AuthParty User ≃ Option (Option User)`. -/
def authPartyEquiv (User : Type*) : AuthParty User ≃ Option (Option User) where
  toFun
    | .server => none
    | .owner => some none
    | .receiver u => some (some u)
  invFun
    | none => .server
    | some none => .owner
    | some (some u) => .receiver u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | u) <;> rfl

/-- `AuthParty User` is finite whenever `User` is finite. -/
instance instFintypeAuthParty {User : Type*} [Fintype User] : Fintype (AuthParty User) :=
  Fintype.ofEquiv (Option (Option User)) (authPartyEquiv User).symm

/-- Monotone access structure for Theorem 3's intended authorization requirement: a coalition `s`
is authorized iff it contains the Organization Server, the Data Owner, and at least one Data
Receiver `u : User`. -/
def authAccessStructure (User : Type*) : AccessStructure (AuthParty User) where
  authorized s :=
    AuthParty.server ∈ s ∧ AuthParty.owner ∈ s ∧ ∃ u : User, AuthParty.receiver u ∈ s
  mono _ _ hst := fun ⟨hs, ho, u, hu⟩ => ⟨hst hs, hst ho, u, hst hu⟩

/-- Characterization of authorized coalitions in `authAccessStructure User`. -/
theorem authAccessStructure_authorized_iff {User : Type*} (s : Finset (AuthParty User)) :
    (authAccessStructure User).authorized s ↔
      AuthParty.server ∈ s ∧ AuthParty.owner ∈ s ∧ ∃ u : User, AuthParty.receiver u ∈ s :=
  Iff.rfl

/-- Party-indexed share type for the per-user independent parabolic authorization scheme:
the Organization Server and Data Owner hold one point per user's independent parabola, whereas
each Data Receiver `u` holds only their own share in `F`. -/
@[expose]
def PerUserShare (F : Type u) (User : Type u) : AuthParty User → Type u
  | .server => User → F
  | .owner => User → F
  | .receiver _ => F

/-- Each party's share space in `PerUserShare F User` is finite whenever `F` and `User` are. -/
instance instFintypePerUserShare {F User : Type u} [Fintype F] [Fintype User] [DecidableEq User] :
    ∀ p : AuthParty User, Fintype (PerUserShare F User p)
  | .server => inferInstanceAs (Fintype (User → F))
  | .owner => inferInstanceAs (Fintype (User → F))
  | .receiver _ => inferInstanceAs (Fintype F)

/-- Per-user independent parabolic sharing map: each user `u` is assigned an independent quadratic
polynomial `F_u(X) = secret + r u 0 * X + r u 1 * X²` over `ZMod p`, evaluated at `X = 1`
(Organization Server), `X = 2` (Data Owner), and `X = 3` (Receiver `u`). -/
noncomputable def perUserParabolicShare (p : ℕ) {User : Type}
    (r : User → Fin 2 → ZMod p) (secret : ZMod p) :
    (party : AuthParty User) → PerUserShare (ZMod p) User party
  | AuthParty.server => fun u => (parabolicPoly secret (r u 0) (r u 1)).eval (1 : ZMod p)
  | AuthParty.owner => fun u => (parabolicPoly secret (r u 0) (r u 1)).eval (2 : ZMod p)
  | AuthParty.receiver u => ((parabolicPoly secret (r u 0) (r u 1)).eval (3 : ZMod p) : ZMod p)

/-- Reconstruction map for `perUserParabolicShare`: given an authorized coalition containing
`server`, `owner`, and some `receiver u`, applies 3-point Lagrange interpolation at `(1, 2, 3)` on
user `u`'s parabola to recover `F_u(0) = secret`. -/
noncomputable def perUserParabolicReconstruct (p : ℕ) [Fact p.Prime] {User : Type}
    (s : Finset (AuthParty User))
    (σ : (i : s) → PerUserShare (ZMod p) User i.1) : ZMod p := by
  classical
  exact if h : AuthParty.server ∈ s ∧ AuthParty.owner ∈ s ∧
      ∃ u : User, AuthParty.receiver u ∈ s then
    let u := h.2.2.choose
    let hu : AuthParty.receiver u ∈ s := h.2.2.choose_spec
    let yS : ZMod p := σ ⟨AuthParty.server, h.1⟩ u
    let yO : ZMod p := σ ⟨AuthParty.owner, h.2.1⟩ u
    let yR : ZMod p := σ ⟨AuthParty.receiver u, hu⟩
    (quadLagrangeInterpolate (1 : ZMod p) 2 3 yS yO yR).eval 0
  else
    0

private theorem zmod_123_distinct {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (1 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 3 ∧ (2 : ZMod p) ≠ 3 := by
  have hne : ∀ a b : ℕ, a < p → b < p → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
    intro a b ha hb hab h
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hab hval
  refine ⟨?_, ?_, ?_⟩
  · simpa using hne 1 2 (by omega) (by omega) (by decide)
  · simpa using hne 1 3 (by omega) (by omega) (by decide)
  · simpa using hne 2 3 (by omega) (by omega) (by decide)

private def roleActive {User : Type} [DecidableEq User]
    (s : Finset (AuthParty User)) (u : User) (j : Fin 3) : Bool :=
  if j.1 = 0 then decide (AuthParty.server ∈ s)
  else if j.1 = 1 then decide (AuthParty.owner ∈ s)
  else decide (AuthParty.receiver u ∈ s)

private def observedRoles {User : Type} [DecidableEq User]
    (s : Finset (AuthParty User)) (u : User) : Finset (Fin 3) :=
  Finset.univ.filter fun j : Fin 3 => roleActive s u j = true

private lemma observedRoles_card_le_two {User : Type} [DecidableEq User]
    (s : Finset (AuthParty User))
    (hs : ¬ (authAccessStructure User).authorized s) (u : User) :
    (observedRoles s u).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (observedRoles s u).card := by omega
  have hle3 : (observedRoles s u).card ≤ 3 :=
    (Finset.card_le_univ (observedRoles s u)).trans (by simp)
  have huniv : observedRoles s u = Finset.univ :=
    Finset.eq_univ_of_card (observedRoles s u) (by simpa using le_antisymm hle3 hge3)
  have h0 : AuthParty.server ∈ s := by
    have hm : (⟨0, by decide⟩ : Fin 3) ∈ observedRoles s u := huniv ▸ Finset.mem_univ _
    have hp0 := (Finset.mem_filter.mp hm).2
    simpa [roleActive] using hp0
  have h1 : AuthParty.owner ∈ s := by
    have hm : (⟨1, by decide⟩ : Fin 3) ∈ observedRoles s u := huniv ▸ Finset.mem_univ _
    have hp1 := (Finset.mem_filter.mp hm).2
    simpa [roleActive] using hp1
  have h2 : AuthParty.receiver u ∈ s := by
    have hm : (⟨2, by decide⟩ : Fin 3) ∈ observedRoles s u := huniv ▸ Finset.mem_univ _
    have hp2 := (Finset.mem_filter.mp hm).2
    simpa [roleActive] using hp2
  exact hs ⟨h0, h1, u, h2⟩

private noncomputable def perUserPrivacyShift (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {User : Type} [DecidableEq User]
    (s : Finset (AuthParty User)) (hs : ¬ (authAccessStructure User).authorized s)
    (secret₀ secret₁ : ZMod p) : User → Fin 2 → ZMod p :=
  let params3 := shamirParams p 3 3 (by decide) (by decide) hp
  fun u => Shamir.interpCoeffs params3 (observedRoles s u) (observedRoles_card_le_two s hs u)
    (secret₁ - secret₀) (fun _ => 0)

private theorem perUserPrivacyShift_spec (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {User : Type} [DecidableEq User]
    (s : Finset (AuthParty User)) (hs : ¬ (authAccessStructure User).authorized s)
    (secret₀ secret₁ : ZMod p) (r : User → Fin 2 → ZMod p) :
    (fun i : s => perUserParabolicShare p r secret₀ i.1) =
      (fun i : s =>
        perUserParabolicShare p
          (r + perUserPrivacyShift p hp s hs secret₀ secret₁) secret₁ i.1) := by
  let params3 := shamirParams p 3 3 (by decide) (by decide) hp
  have hshift : ∀ (u : User) (j : Fin 3), roleActive s u j = true →
      Shamir.share params3 (perUserPrivacyShift p hp s hs secret₀ secret₁ u)
        (secret₁ - secret₀) j = 0 := by
    intro u j hj
    have hjmem : j ∈ observedRoles s u := by
      simp only [observedRoles, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    simpa [perUserPrivacyShift, params3] using
      Shamir.share_interpCoeffs params3 (observedRoles s u) (observedRoles_card_le_two s hs u)
        (secret₁ - secret₀) (fun _ => 0) ⟨j, hjmem⟩
  have heval_eq : ∀ (j : Fin 3) (c : Fin 2 → ZMod p) (sec : ZMod p),
      Shamir.share params3 c sec j =
        (parabolicPoly sec (c 0) (c 1)).eval ((j.1 + 1 : ℕ) : ZMod p) := by
    intro j c sec
    have hc : c = ![c 0, c 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hc]
    simpa [params3, shamirPoint_eq] using
      shamir_share_parabolic_eq p 3 (by decide) hp sec (c 0) (c 1) j
  have hpoint_eq : ∀ (u : User) (j : Fin 3), roleActive s u j = true →
      (parabolicPoly secret₀ (r u 0) (r u 1)).eval ((j.1 + 1 : ℕ) : ZMod p) =
        (parabolicPoly secret₁
          ((r + perUserPrivacyShift p hp s hs secret₀ secret₁) u 0)
          ((r + perUserPrivacyShift p hp s hs secret₀ secret₁) u 1)).eval
            ((j.1 + 1 : ℕ) : ZMod p) := by
    intro u j hj
    have h0 := hshift u j hj
    rw [heval_eq j _ (secret₁ - secret₀)] at h0
    simp only [parabolicPoly_eval, Pi.add_apply] at h0 ⊢
    linear_combination -h0
  funext ⟨party, hparty⟩
  cases party with
  | server =>
    funext u
    have hact : roleActive s u ⟨0, by decide⟩ = true := by
      simp [roleActive, hparty]
    simpa [perUserParabolicShare] using hpoint_eq u ⟨0, by decide⟩ hact
  | owner =>
    funext u
    have hact : roleActive s u ⟨1, by decide⟩ = true := by
      simp [roleActive, hparty]
    simpa [perUserParabolicShare] using hpoint_eq u ⟨1, by decide⟩ hact
  | receiver u =>
    have hact : roleActive s u ⟨2, by decide⟩ = true := by
      simp [roleActive, hparty]
    exact hpoint_eq u ⟨2, by decide⟩ hact

/-- **Sharp Repair for Theorem 3 (`perUserParabolicScheme`)**:
a full `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` over `authAccessStructure User`
assigning each user `u : User` an independent uniform quadratic polynomial
`F_u(X) = a₀ + r_{u,1} X + r_{u,2} X²` over `ZMod p` (`p` prime, `p > 3`), with Server point at
`X = 1`, Owner point at `X = 2`, and Receiver `u`'s point at `X = 3`. -/
noncomputable def perUserParabolicScheme (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (User : Type) [Fintype User] [DecidableEq User] :
    AccessScheme (ZMod p) (User → Fin 2 → ZMod p) (AuthParty User)
      (PerUserShare (ZMod p) User) where
  access := authAccessStructure User
  sources := SourceClass.singleton (uniformOfFintype (User → Fin 2 → ZMod p))
  share := perUserParabolicShare p
  reconstruct := perUserParabolicReconstruct p
  correct r secret s hs := by
    classical
    unfold perUserParabolicReconstruct
    have hs' : AuthParty.server ∈ s ∧ AuthParty.owner ∈ s ∧
        ∃ u : User, AuthParty.receiver u ∈ s := hs
    simp only [hs']
    dsimp only [perUserParabolicShare]
    obtain ⟨h12, h13, h23⟩ := zmod_123_distinct hp
    exact (parabolicPoly_reconstruct_eq secret (r hs'.2.2.choose 0) (r hs'.2.2.choose 1)
      h12 h13 h23).2
  view_indist P hP s hs secret₀ secret₁ := by
    rw [Set.mem_singleton_iff] at hP
    subst hP
    set δ := perUserPrivacyShift p hp s hs secret₀ secret₁
    unfold AccessStructure.viewDistOf
    calc
      (uniformOfFintype (User → Fin 2 → ZMod p)).map
          (fun r (i : s) => perUserParabolicShare p r secret₀ i.1) =
        (uniformOfFintype (User → Fin 2 → ZMod p)).map
          (fun r (i : s) => perUserParabolicShare p (r + δ) secret₁ i.1) := by
          congr 1
          funext r
          exact perUserPrivacyShift_spec p hp s hs secret₀ secret₁ r
      _ = ((uniformOfFintype (User → Fin 2 → ZMod p)).map (fun r => r + δ)).map
          (fun r (i : s) => perUserParabolicShare p r secret₁ i.1) := by
          rw [PMF.map_comp]
          rfl
      _ = (uniformOfFintype (User → Fin 2 → ZMod p)).map
          (fun r (i : s) => perUserParabolicShare p r secret₁ i.1) := by
          have hinv : (uniformOfFintype (User → Fin 2 → ZMod p)).map (fun r => r + δ) =
              uniformOfFintype (User → Fin 2 → ZMod p) := by
            simpa using uniformOfFintype_map_equiv (Equiv.addRight δ)
          rw [hinv]

/-- The access structure of `perUserParabolicScheme` is `authAccessStructure User`. -/
@[simp]
theorem perUserParabolicScheme_access (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (User : Type) [Fintype User] [DecidableEq User] :
    (perUserParabolicScheme p hp User).access = authAccessStructure User := by
  rfl

/-- The source class of `perUserParabolicScheme` is the uniform singleton source. -/
@[simp]
theorem perUserParabolicScheme_sources (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (User : Type) [Fintype User] [DecidableEq User] :
    (perUserParabolicScheme p hp User).sources =
      SourceClass.singleton (uniformOfFintype (User → Fin 2 → ZMod p)) := by
  rfl

/-- **Theorem 3 — Full Information-Theoretic Collusion Resistance under Per-User Sharing**:
for any prime `p > 3` and any finite set of users `User`:
1. Every authorized triple `{server, owner, receiver u}` reconstructs `secret` (`PerfectlyCorrect`).
2. Every unauthorized coalition `s` satisfies view indistinguishability, posterior privacy, and
   zero Shannon mutual information with the secret (`PerfectlyPrivate`, `mutualInfo = 0`).
3. In particular, all four key unauthorized collusion scenarios leak zero mutual information:
   - all receivers colluding together without Server and Owner,
   - all receivers colluding with the Organization Server (missing Owner),
   - all receivers colluding with the Data Owner (missing Server),
   - the Organization Server and Data Owner without any receiver. -/
theorem theorem3_per_user_collusion_resistance (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (User : Type) [Fintype User] [DecidableEq User] :
    let scheme := perUserParabolicScheme p hp User
    let src := uniformOfFintype (User → Fin 2 → ZMod p)
    PerfectlyCorrect scheme.access scheme.share scheme.reconstruct ∧
      scheme.PerfectlyPrivate ∧
      (∀ secretDist : PMF (ZMod p),
        mutualInfo (jointSecretView src scheme.share
          (Finset.univ.image AuthParty.receiver) secretDist) = 0) ∧
      (∀ secretDist : PMF (ZMod p),
        mutualInfo (jointSecretView src scheme.share
          (insert AuthParty.server (Finset.univ.image AuthParty.receiver)) secretDist) = 0) ∧
      (∀ secretDist : PMF (ZMod p),
        mutualInfo (jointSecretView src scheme.share
          (insert AuthParty.owner (Finset.univ.image AuthParty.receiver)) secretDist) = 0) ∧
      (∀ secretDist : PMF (ZMod p),
        mutualInfo (jointSecretView src scheme.share
          ({AuthParty.server, AuthParty.owner} : Finset (AuthParty User)) secretDist) = 0) := by
  have hsrc : uniformOfFintype (User → Fin 2 → ZMod p) ∈
      (perUserParabolicScheme p hp User).sources := by
    rw [perUserParabolicScheme_sources]
    exact Set.mem_singleton _
  have h1 : ¬ (perUserParabolicScheme p hp User).access.authorized
      (Finset.univ.image AuthParty.receiver) := by
    rw [perUserParabolicScheme_access, authAccessStructure_authorized_iff]
    intro h
    have hs : AuthParty.server ∈ Finset.univ.image (AuthParty.receiver : User → AuthParty User) :=
      h.1
    simp at hs
  have h2 : ¬ (perUserParabolicScheme p hp User).access.authorized
      (insert AuthParty.server (Finset.univ.image AuthParty.receiver)) := by
    rw [perUserParabolicScheme_access, authAccessStructure_authorized_iff]
    intro h
    have ho : AuthParty.owner ∈
        insert AuthParty.server (Finset.univ.image (AuthParty.receiver : User → AuthParty User)) :=
      h.2.1
    simp at ho
  have h3 : ¬ (perUserParabolicScheme p hp User).access.authorized
      (insert AuthParty.owner (Finset.univ.image AuthParty.receiver)) := by
    rw [perUserParabolicScheme_access, authAccessStructure_authorized_iff]
    intro h
    have hs : AuthParty.server ∈
        insert AuthParty.owner (Finset.univ.image (AuthParty.receiver : User → AuthParty User)) :=
      h.1
    simp at hs
  have h4 : ¬ (perUserParabolicScheme p hp User).access.authorized
      ({AuthParty.server, AuthParty.owner} : Finset (AuthParty User)) := by
    rw [perUserParabolicScheme_access, authAccessStructure_authorized_iff]
    intro h
    obtain ⟨u, hu⟩ := h.2.2
    simp at hu
  refine ⟨(perUserParabolicScheme p hp User).perfectlyCorrect,
    (perUserParabolicScheme p hp User).perfectlyPrivate,
    fun d => (perUserParabolicScheme p hp User).mutualInfo_view_eq_zero hsrc h1 d,
    fun d => (perUserParabolicScheme p hp User).mutualInfo_view_eq_zero hsrc h2 d,
    fun d => (perUserParabolicScheme p hp User).mutualInfo_view_eq_zero hsrc h3 d,
    fun d => (perUserParabolicScheme p hp User).mutualInfo_view_eq_zero hsrc h4 d⟩

/-- Non-degenerate joint witness for Theorem 3's per-user parabolic scheme on `p = 7919` with
`4` distinct receivers (`Fin 4`), demonstrating both authorized reconstruction and zero mutual
information when all 4 receivers collude with the Server (without the Owner). -/
theorem theorem3_concrete_witness :
    let _ : Fact (Nat.Prime 7919) := ⟨natPrime_7919⟩
    let scheme := perUserParabolicScheme 7919 (by decide) (Fin 4)
    let src := uniformOfFintype (Fin 4 → Fin 2 → ZMod 7919)
    (∀ (r : Fin 4 → Fin 2 → ZMod 7919),
      scheme.reconstruct {AuthParty.server, AuthParty.owner, AuthParty.receiver 0}
        (fun i => scheme.share r 1234 i.1) = 1234) ∧
      mutualInfo (jointSecretView src scheme.share
        (insert AuthParty.server (Finset.univ.image AuthParty.receiver))
        (uniformOfFintype (ZMod 7919))) = 0 := by
  have : Fact (Nat.Prime 7919) := ⟨natPrime_7919⟩
  have hres := theorem3_per_user_collusion_resistance 7919 (by decide) (Fin 4)
  have hauth : (perUserParabolicScheme 7919 (by decide) (Fin 4)).access.authorized
      {AuthParty.server, AuthParty.owner, AuthParty.receiver 0} := by
    rw [perUserParabolicScheme_access, authAccessStructure_authorized_iff]
    exact ⟨by simp, by simp, 0, by simp⟩
  exact ⟨fun r => hres.1 r 1234 _ hauth, hres.2.2.2.1 (uniformOfFintype (ZMod 7919))⟩

end Papers.arxiv_2512_21525
