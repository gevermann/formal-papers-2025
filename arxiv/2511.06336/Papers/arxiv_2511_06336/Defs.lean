module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcai Liu, Siwei Chen, Zejun Xiang,
   Shasha Zhang, Xiangyong Zeng, "Enhancing Deep Learning-Based Rotational-XOR Attacks on
   Lightweight Block Ciphers Simon32/64 and Simeck32/64", arXiv:2511.06336,
   https://arxiv.org/abs/2511.06336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming

/-!
# Core Definitions for Rotational-XOR Cryptanalysis of Simon and Simeck

This module formalizes the foundational mathematical objects from Section 2 (`sec:2_0`) of
Liu, Chen, Xiang, Zhang, and Zeng, *Enhancing Deep Learning-Based Rotational-XOR Attacks on
Lightweight Block Ciphers Simon32/64 and Simeck32/64* (`arXiv:2511.06336`):

- Bit-string operations over `𝔽₂ⁿ` realized via `Cslib.BitString n` (`Fin n → Bool`, a Boolean
  ring where `+` is bitwise XOR and `*` is bitwise AND), together with circular left/right shifts
  `rotl` / `rotr` and their ring-automorphism and `BitVec` compatibility properties
  (`main.tex:195-213`).
- **Definition 1 (Data Format, `main.tex:219-225`)**: `DataFormat n N` representing an `N`-tuple
  `(D₀, …, D_{N-1}) ∈ (𝔽₂ⁿ)ᴺ` (`N ≥ 1`).
- **Definition 2 (Multi-ciphertext Data Format, `main.tex:229-231`)**: `IsMultiCiphertextFormat`
  capturing `2k ≤ N` distinct paired ciphertext components inside a data format, plus multi-pair
  flattening `multiPairFormat`.
- **Definition 3 (RX-difference, `main.tex:255-260`)**: `rxDiff` and `IsRXPair` for
  `Δ_λ(x, x') = (x ⋘ λ) ⊕ x'`, with exact linearity, rotation commutation, bitwise-AND
  propagation, constant-injection, and swap-duality identities.
- **Definition 4 (Half RX-difference, `main.tex:264-266`)**: `IsHalfRXDiff` and finite candidate
  sets `halfRXDiffWeightSet` for Hamming-weight enumeration (`main.tex:276`).
- **Simon-like Feistel ciphers and key schedules (`main.tex:235-249`)**: `simonLikeF`, `simonF`,
  `simeckF`, multi-round Feistel permutation `simonLikeEncrypt` built directly from
  `Cslib.Crypto.LubyRackoff.feistelNetwork`, Simon's `m = 4` linear key schedule
  `simonKeySchedule` (`main.tex:237`), and Simeck's nonlinear key schedule `simeckKeySchedule`
  (`main.tex:238`).
-/

public section

namespace Papers.arxiv_2511_06336

open Cslib

/-! ### Circular Bit-String Rotations on `Cslib.BitString n` -/

/-- Index permutation underlying circular left shift by `r` bits on `Fin n`
(LSB at index `0`, MSB at index `n - 1`). -/
private def rotlIdx {n : ℕ} (r : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + (n - r % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Index permutation underlying circular right shift by `r` bits on `Fin n`. -/
private def rotrIdx {n : ℕ} (r : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem rotrIdx_rotlIdx {n : ℕ} (r : ℕ) (i : Fin n) :
    rotrIdx r (rotlIdx r i) = i := by
  ext
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hrm : r % n < n := Nat.mod_lt r hn
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  simp only [rotrIdx, rotlIdx]
  rw [Nat.mod_add_mod]
  have heq : i.val + (n - r % n) + r = i.val + n * (r / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private theorem rotlIdx_rotrIdx {n : ℕ} (r : ℕ) (i : Fin n) :
    rotlIdx r (rotrIdx r i) = i := by
  ext
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hrm : r % n < n := Nat.mod_lt r hn
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  simp only [rotrIdx, rotlIdx]
  rw [Nat.mod_add_mod]
  have heq : i.val + r + (n - r % n) = i.val + n * (r / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private theorem rotlIdx_add {n : ℕ} (r₁ r₂ : ℕ) (i : Fin n) :
    rotlIdx r₂ (rotlIdx r₁ i) = rotlIdx (r₁ + r₂) i := by
  have hinj : Function.Injective (rotrIdx (r₁ + r₂) : Fin n → Fin n) :=
    Function.LeftInverse.injective (rotlIdx_rotrIdx (r₁ + r₂))
  have hcomp : ∀ x : Fin n, rotrIdx (r₁ + r₂) x = rotrIdx r₁ (rotrIdx r₂ x) := by
    intro x
    ext
    simp only [rotrIdx]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm r₂ r₁]
  apply hinj
  rw [hcomp, rotrIdx_rotlIdx, rotrIdx_rotlIdx, rotrIdx_rotlIdx]

/-- Circular left shift `x ⋘ r` on an `n`-bit string (`main.tex:206`). -/
def rotl {n : ℕ} (r : ℕ) (x : BitString n) : BitString n :=
  fun i => x (rotlIdx r i)

/-- Circular right shift `x ⋙ r` on an `n`-bit string (`main.tex:207`). -/
def rotr {n : ℕ} (r : ℕ) (x : BitString n) : BitString n :=
  fun i => x (rotrIdx r i)

/-- Coordinate formula for `rotl`. -/
theorem rotl_apply {n : ℕ} (r : ℕ) (x : BitString n) (i : Fin n) :
    rotl r x i = x ⟨(i.val + (n - r % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rfl

/-- Coordinate formula for `rotr`. -/
theorem rotr_apply {n : ℕ} (r : ℕ) (x : BitString n) (i : Fin n) :
    rotr r x i = x ⟨(i.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rfl

/-- Circular left shift by `0` is the identity. -/
@[simp]
theorem rotl_zero_shift {n : ℕ} (x : BitString n) : rotl 0 x = x := by
  funext i
  simp only [rotl_apply, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Circular right shift by `0` is the identity. -/
@[simp]
theorem rotr_zero_shift {n : ℕ} (x : BitString n) : rotr 0 x = x := by
  funext i
  simp only [rotr_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

/-- Circular left shift by `n` is the identity on `n`-bit strings. -/
@[simp]
theorem rotl_width {n : ℕ} (x : BitString n) : rotl n x = x := by
  funext i
  simp only [rotl_apply, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Circular right shift by `n` is the identity on `n`-bit strings. -/
@[simp]
theorem rotr_width {n : ℕ} (x : BitString n) : rotr n x = x := by
  funext i
  simp only [rotr_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Circular left shift reduces its offset modulo `n`. -/
theorem rotl_mod {n : ℕ} (r : ℕ) (x : BitString n) : rotl (r % n) x = rotl r x := by
  funext i
  simp only [rotl_apply, Nat.mod_mod]

/-- Circular right shift reduces its offset modulo `n`. -/
theorem rotr_mod {n : ℕ} (r : ℕ) (x : BitString n) : rotr (r % n) x = rotr r x := by
  funext i
  simp only [rotr_apply, Nat.add_mod, Nat.mod_mod]

/-- `rotl r` equals `rotr (n - r % n)`. -/
theorem rotl_eq_rotr {n : ℕ} (r : ℕ) (x : BitString n) :
    rotl r x = rotr (n - r % n) x := by
  rfl

/-- `rotr r` is left-inverse to `rotl r`. -/
@[simp]
theorem rotr_rotl {n : ℕ} (r : ℕ) (x : BitString n) : rotr r (rotl r x) = x := by
  funext i
  exact congrArg x (rotlIdx_rotrIdx r i)

/-- `rotl r` is left-inverse to `rotr r`. -/
@[simp]
theorem rotl_rotr {n : ℕ} (r : ℕ) (x : BitString n) : rotl r (rotr r x) = x := by
  funext i
  exact congrArg x (rotrIdx_rotlIdx r i)

/-- Composition of two circular left shifts adds their offsets. -/
theorem rotl_rotl {n : ℕ} (r₁ r₂ : ℕ) (x : BitString n) :
    rotl r₁ (rotl r₂ x) = rotl (r₁ + r₂) x := by
  funext i
  exact congrArg x (rotlIdx_add r₁ r₂ i)

/-- Composition of two circular right shifts adds their offsets. -/
theorem rotr_rotr {n : ℕ} (r₁ r₂ : ℕ) (x : BitString n) :
    rotr r₁ (rotr r₂ x) = rotr (r₁ + r₂) x := by
  funext i
  simp only [rotr_apply]
  congr 1
  ext
  dsimp only
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Circular left shifts commute with each other. -/
theorem rotl_comm {n : ℕ} (r₁ r₂ : ℕ) (x : BitString n) :
    rotl r₁ (rotl r₂ x) = rotl r₂ (rotl r₁ x) := by
  rw [rotl_rotl, rotl_rotl, Nat.add_comm]

/-- Circular left and right shifts commute. -/
theorem rotl_rotr_comm {n : ℕ} (r₁ r₂ : ℕ) (x : BitString n) :
    rotl r₁ (rotr r₂ x) = rotr r₂ (rotl r₁ x) := by
  rw [rotl_eq_rotr, rotl_eq_rotr, rotr_rotr, rotr_rotr, Nat.add_comm]

/-- Circular left shift preserves the zero bit string. -/
@[simp]
theorem rotl_zero {n : ℕ} (r : ℕ) : rotl r (0 : BitString n) = 0 := by
  rfl

/-- Circular right shift preserves the zero bit string. -/
@[simp]
theorem rotr_zero {n : ℕ} (r : ℕ) : rotr r (0 : BitString n) = 0 := by
  rfl

/-- Circular left shift preserves bitwise XOR (`+`). -/
@[simp]
theorem rotl_add {n : ℕ} (r : ℕ) (x y : BitString n) :
    rotl r (x + y) = rotl r x + rotl r y := by
  rfl

/-- Circular right shift preserves bitwise XOR (`+`). -/
@[simp]
theorem rotr_add {n : ℕ} (r : ℕ) (x y : BitString n) :
    rotr r (x + y) = rotr r x + rotr r y := by
  rfl

/-- Circular left shift preserves bitwise AND (`*`). -/
@[simp]
theorem rotl_mul {n : ℕ} (r : ℕ) (x y : BitString n) :
    rotl r (x * y) = rotl r x * rotl r y := by
  rfl

/-- Circular right shift preserves bitwise AND (`*`). -/
@[simp]
theorem rotr_mul {n : ℕ} (r : ℕ) (x y : BitString n) :
    rotr r (x * y) = rotr r x * rotr r y := by
  rfl

/-- Circular left shift preserves the all-ones bit string (`1`). -/
@[simp]
theorem rotl_one {n : ℕ} (r : ℕ) : rotl r (1 : BitString n) = 1 := by
  rfl

/-- Circular left shift is a ring automorphism of the Boolean ring `BitString n`. -/
def rotlRingEquiv (n r : ℕ) : BitString n ≃+* BitString n where
  toFun := rotl r
  invFun := rotr r
  left_inv := rotr_rotl r
  right_inv := rotl_rotr r
  map_mul' := rotl_mul r
  map_add' := rotl_add r

/-- Forward application of `rotlRingEquiv`. -/
@[simp]
theorem rotlRingEquiv_apply (n r : ℕ) (x : BitString n) :
    rotlRingEquiv n r x = rotl r x := by
  rfl

/-- Inverse application of `rotlRingEquiv`. -/
@[simp]
theorem rotlRingEquiv_symm_apply (n r : ℕ) (x : BitString n) :
    (rotlRingEquiv n r).symm x = rotr r x := by
  rfl

/-- `rotl` agrees with Lean's `BitVec.rotateLeft` under `Cslib.BitString.equivBitVec`. -/
theorem equivBitVec_rotl {n : ℕ} (r : ℕ) (x : BitString n) :
    BitString.equivBitVec (rotl r x) = (BitString.equivBitVec x).rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitString.getLsbD_equivBitVec (rotl r x) ⟨i, hi⟩, rotl_apply,
    BitVec.getLsbD_rotateLeft]
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hrm : r % n < n := Nat.mod_lt r hn
  by_cases hlt : i < r % n
  · have hidx : n - r % n + i < n := by omega
    have hmod : (i + (n - r % n)) % n = n - r % n + i := by
      rw [Nat.add_comm, Nat.mod_eq_of_lt hidx]
    simp only [hlt, ↓reduceIte]
    rw [BitString.getLsbD_equivBitVec x ⟨n - r % n + i, hidx⟩]
    congr 1
    ext
    exact hmod
  · have hsub : i - r % n < n := by omega
    have hmod : (i + (n - r % n)) % n = i - r % n := by
      have heq : i + (n - r % n) = (i - r % n) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    simp only [hi, hlt, ↓reduceIte, decide_true, Bool.true_and]
    rw [BitString.getLsbD_equivBitVec x ⟨i - r % n, hsub⟩]
    congr 1
    ext
    exact hmod

/-- `rotr` agrees with Lean's `BitVec.rotateRight` under `Cslib.BitString.equivBitVec`. -/
theorem equivBitVec_rotr {n : ℕ} (r : ℕ) (x : BitString n) :
    BitString.equivBitVec (rotr r x) = (BitString.equivBitVec x).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitString.getLsbD_equivBitVec (rotr r x) ⟨i, hi⟩, rotr_apply,
    BitVec.getLsbD_rotateRight]
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hrm : r % n < n := Nat.mod_lt r hn
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  by_cases hlt : i < n - r % n
  · have hsum : r % n + i < n := by omega
    have hmod : (i + r) % n = r % n + i := by
      have heq : i + r = (r % n + i) + n * (r / n) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
    simp only [hlt, ↓reduceIte]
    rw [BitString.getLsbD_equivBitVec x ⟨r % n + i, hsum⟩]
    congr 1
    ext
    exact hmod
  · have hsub : i - (n - r % n) < n := by omega
    have hmod : (i + r) % n = i - (n - r % n) := by
      have heq : i + r = (i - (n - r % n)) + n * (r / n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
    simp only [hi, hlt, ↓reduceIte, decide_true, Bool.true_and]
    rw [BitString.getLsbD_equivBitVec x ⟨i - (n - r % n), hsub⟩]
    congr 1
    ext
    exact hmod

/-- Circular left shift preserves Hamming distance. -/
theorem hammingDist_rotl {n : ℕ} (r : ℕ) (x y : BitString n) :
    hammingDist (rotl r x) (rotl r y) = hammingDist x y := by
  let e : Equiv.Perm (Fin n) :=
    ⟨rotlIdx r, rotrIdx r, rotrIdx_rotlIdx r, rotlIdx_rotrIdx r⟩
  simp only [hammingDist]
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change x (e (e.symm j)) ≠ y (e (e.symm j))
    rwa [e.apply_symm_apply]

/-- Circular left shift preserves Hamming weight (`hammingNorm`). -/
@[simp]
theorem hammingNorm_rotl {n : ℕ} (r : ℕ) (x : BitString n) :
    hammingNorm (rotl r x) = hammingNorm x := by
  change hammingDist (rotl r x) 0 = hammingDist x 0
  conv_lhs => rw [← rotl_zero r]
  exact hammingDist_rotl r x 0

/-- Circular right shift preserves Hamming weight (`hammingNorm`). -/
@[simp]
theorem hammingNorm_rotr {n : ℕ} (r : ℕ) (x : BitString n) :
    hammingNorm (rotr r x) = hammingNorm x := by
  rw [← hammingNorm_rotl r (rotr r x), rotl_rotr]

/-- Convert a natural number (mod `2 ^ n`) to a `BitString n` via `BitVec.ofNat`. -/
@[expose]
def ofNatBitString (n : ℕ) (v : ℕ) : BitString n :=
  BitString.equivBitVec.symm (BitVec.ofNat n v)

/-- `equivBitVec` recovers `BitVec.ofNat n v` from `ofNatBitString n v`. -/
@[simp]
theorem equivBitVec_ofNatBitString (n v : ℕ) :
    BitString.equivBitVec (ofNatBitString n v) = BitVec.ofNat n v := by
  simp only [ofNatBitString, Equiv.apply_symm_apply]

/-! ### Definitions 1 & 2: Data Format and Multi-ciphertext Data Format (`main.tex:219-231`) -/

/-- **Definition 1 (Data Format, `main.tex:219-225`)**: an `N`-tuple `(D₀, …, D_{N-1})` of
`n`-bit components in `𝔽₂ⁿ` (used with `1 ≤ N`). -/
abbrev DataFormat (n N : ℕ) : Type :=
  Fin N → BitString n

/-- **Definition 2 (Multi-ciphertext Data Format, `main.tex:229-231`)**: a data format `D` is a
`k`-multi-ciphertext data format (with respect to a ciphertext-pair relation `pairRel`) if there
exist `2k` distinct component positions `idx : Fin (2 * k) ↪ Fin N` such that each consecutive
pair `(D (idx (2i)), D (idx (2i + 1)))` satisfies `pairRel`. -/
def IsMultiCiphertextFormat {n N : ℕ} (pairRel : BitString n → BitString n → Prop)
    (k : ℕ) (D : DataFormat n N) : Prop :=
  ∃ idx : Fin (2 * k) ↪ Fin N,
    ∀ i : Fin k,
      pairRel
        (D (idx ⟨2 * i.val, by omega⟩))
        (D (idx ⟨2 * i.val + 1, by omega⟩))

/-- Any `k`-multi-ciphertext data format has at least `2k` components (`2k ≤ N`, `main.tex:230`). -/
theorem two_mul_le_of_isMultiCiphertextFormat {n N k : ℕ}
    {pairRel : BitString n → BitString n → Prop} {D : DataFormat n N}
    (h : IsMultiCiphertextFormat pairRel k D) :
    2 * k ≤ N := by
  rcases h with ⟨idx, _⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx idx.injective

/-- Pack `k` samples of a `c`-component base format into a single `(k * c)`-component
multi-ciphertext data format (used for `𝒟₅²⁸` and `𝒟₇³⁶`, `main.tex:382`). -/
def multiPairFormat {n k c : ℕ} (samples : Fin k → DataFormat n c) :
    DataFormat n (k * c) :=
  fun idx => samples ((finProdFinEquiv.symm idx).1) ((finProdFinEquiv.symm idx).2)

/-- Coordinate evaluation of `multiPairFormat`. -/
theorem multiPairFormat_apply {n k c : ℕ} (samples : Fin k → DataFormat n c)
    (i : Fin k) (j : Fin c) :
    multiPairFormat samples (finProdFinEquiv (i, j)) = samples i j := by
  simp only [multiPairFormat, Equiv.symm_apply_apply]

/-- If every per-pair sample contains a distinguished ciphertext pair at two distinct slots
`s₁ ≠ s₂`, then `multiPairFormat` satisfies Definition 2 (`IsMultiCiphertextFormat`) for `k`
pairs. -/
theorem isMultiCiphertextFormat_multiPairFormat {n k c : ℕ}
    {pairRel : BitString n → BitString n → Prop}
    (s₁ s₂ : Fin c) (hs : s₁ ≠ s₂)
    (samples : Fin k → DataFormat n c)
    (hpairs : ∀ i : Fin k, pairRel (samples i s₁) (samples i s₂)) :
    IsMultiCiphertextFormat pairRel k (multiPairFormat samples) := by
  let idxFn : Fin (2 * k) → Fin (k * c) := fun t =>
    finProdFinEquiv (⟨t.val / 2, by omega⟩, if t.val % 2 = 0 then s₁ else s₂)
  have hInj : Function.Injective idxFn := by
    intro a b hab
    have hpair := finProdFinEquiv.injective hab
    have hdiv : a.val / 2 = b.val / 2 := congrArg (fun p => p.1.val) hpair
    have hmod : a.val % 2 = b.val % 2 := by
      have hsEq : (if a.val % 2 = 0 then s₁ else s₂) = (if b.val % 2 = 0 then s₁ else s₂) :=
        congrArg Prod.snd hpair
      by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
      · omega
      · simp only [ha, hb, ↓reduceIte] at hsEq; exact (hs hsEq).elim
      · simp only [ha, hb, ↓reduceIte] at hsEq; exact (hs hsEq.symm).elim
      · omega
    ext
    omega
  refine ⟨⟨idxFn, hInj⟩, fun i => ?_⟩
  have h0 : (2 * i.val) / 2 = i.val := by omega
  have h0m : (2 * i.val) % 2 = 0 := by omega
  have h1 : (2 * i.val + 1) / 2 = i.val := by omega
  have h1m : (2 * i.val + 1) % 2 ≠ 0 := by omega
  change pairRel (multiPairFormat samples (idxFn ⟨2 * i.val, _⟩))
    (multiPairFormat samples (idxFn ⟨2 * i.val + 1, _⟩))
  simp only [idxFn, h0, h0m, h1, h1m, ↓reduceIte, Fin.eta, multiPairFormat_apply]
  exact hpairs i

/-! ### Definitions 3 & 4: RX-difference and Half RX-difference (`main.tex:255-266`) -/

/-- **Definition 3 (RX-difference, `main.tex:255-260`)**: for rotational offset `λ` and
`x, x' ∈ 𝔽₂ⁿ`, `Δ_λ(x, x') = (x ⋘ λ) ⊕ x'`. -/
def rxDiff {n : ℕ} (lam : ℕ) (x x' : BitString n) : BitString n :=
  rotl lam x + x'

/-- Explicit algebraic formula for `rxDiff`. -/
theorem rxDiff_eq_rotl_add {n : ℕ} (lam : ℕ) (x x' : BitString n) :
    rxDiff lam x x' = rotl lam x + x' := by
  rfl

/-- Predicate stating that `(x, x')` is an RX pair with offset `λ` and difference `α`,
i.e. `x' = (x ⋘ λ) ⊕ α` (`main.tex:255-259`). -/
def IsRXPair {n : ℕ} (lam : ℕ) (α x x' : BitString n) : Prop :=
  x' = rotl lam x + α

/-- Characterization of `IsRXPair`. -/
theorem isRXPair_iff {n : ℕ} (lam : ℕ) (α x x' : BitString n) :
    IsRXPair lam α x x' ↔ x' = rotl lam x + α := by
  rfl

/-- Exact equivalence between `rxDiff lam x x' = α` and `IsRXPair lam α x x'` (`main.tex:257`). -/
theorem rxDiff_eq_iff {n : ℕ} (lam : ℕ) (x x' α : BitString n) :
    rxDiff lam x x' = α ↔ IsRXPair lam α x x' := by
  simp only [rxDiff, IsRXPair]
  constructor
  · intro h
    rw [← h, BitString.add_cancel_left]
  · intro h
    rw [h, BitString.add_cancel_left]

/-- `rxDiff` is linear with respect to bitwise XOR (`+`). -/
theorem rxDiff_add {n : ℕ} (lam : ℕ) (x y x' y' : BitString n) :
    rxDiff lam (x + y) (x' + y') = rxDiff lam x x' + rxDiff lam y y' := by
  simp only [rxDiff, rotl_add]
  abel

/-- `rxDiff` commutes with circular left shift. -/
theorem rxDiff_rotl {n : ℕ} (lam s : ℕ) (x x' : BitString n) :
    rxDiff lam (rotl s x) (rotl s x') = rotl s (rxDiff lam x x') := by
  simp only [rxDiff, rotl_add, rotl_comm]

/-- `rxDiff` commutes with circular right shift. -/
theorem rxDiff_rotr {n : ℕ} (lam s : ℕ) (x x' : BitString n) :
    rxDiff lam (rotr s x) (rotr s x') = rotr s (rxDiff lam x x') := by
  simp only [rxDiff, rotr_add, rotl_rotr_comm]

/-- Constant injection yields RX-difference `(c ⋘ λ) ⊕ c` (`main.tex:253`). -/
theorem rxDiff_self {n : ℕ} (lam : ℕ) (c : BitString n) :
    rxDiff lam c c = rotl lam c + c := by
  rfl

/-- Exact RX-difference propagation across bitwise AND (`*`):
`Δ_λ(x ⊙ y, x' ⊙ y') = (α ⊙ (y ⋘ λ)) ⊕ ((x ⋘ λ) ⊙ β) ⊕ (α ⊙ β)` where `α = Δ_λ(x, x')`
and `β = Δ_λ(y, y')`. -/
theorem rxDiff_mul {n : ℕ} (lam : ℕ) (x y x' y' : BitString n) :
    rxDiff lam (x * y) (x' * y') =
      rxDiff lam x x' * rotl lam y +
        rotl lam x * rxDiff lam y y' +
        rxDiff lam x x' * rxDiff lam y y' := by
  have hx' : x' = rotl lam x + rxDiff lam x x' := (rxDiff_eq_iff lam x x' _).mp rfl
  have hy' : y' = rotl lam y + rxDiff lam y y' := (rxDiff_eq_iff lam y y' _).mp rfl
  rw [rxDiff, rotl_mul]
  conv_lhs => rw [hx', hy']
  rw [mul_add, add_mul, add_mul]
  have h0 : rotl lam x * rotl lam y + rotl lam x * rotl lam y = 0 := BitString.add_self _
  calc
    rotl lam x * rotl lam y +
        (rotl lam x * rotl lam y + rxDiff lam x x' * rotl lam y +
          (rotl lam x * rxDiff lam y y' + rxDiff lam x x' * rxDiff lam y y'))
        = (rotl lam x * rotl lam y + rotl lam x * rotl lam y) +
            (rxDiff lam x x' * rotl lam y + rotl lam x * rxDiff lam y y' +
              rxDiff lam x x' * rxDiff lam y y') := by abel
    _ = rxDiff lam x x' * rotl lam y + rotl lam x * rxDiff lam y y' +
          rxDiff lam x x' * rxDiff lam y y' := by rw [h0, zero_add]

/-- **RX-pair swap duality**: swapping `(x, x')` maps offset `λ` to `n - λ` and transforms the
RX-difference `α` to `α ⋘ (n - λ)` (for `λ ≤ n`). -/
theorem rxDiff_swap {n : ℕ} {lam : ℕ} (hlam : lam ≤ n) (x x' : BitString n) :
    rxDiff (n - lam) x' x = rotl (n - lam) (rxDiff lam x x') := by
  simp only [rxDiff, rotl_add, rotl_rotl]
  rw [Nat.sub_add_cancel hlam, rotl_width, add_comm]

/-- **Definition 4 (Half RX-difference, `main.tex:264-266`)**: for a `2n`-bit Feistel cipher,
`(Δ_L, Δ_R)` with rotational offset `λ` is a half RX-difference `[λ, Δ_R]` when `0 < λ < n`,
the left branch is inactive (`Δ_L = 0`), and the right branch is active (`Δ_R ≠ 0`). -/
def IsHalfRXDiff (n lam : ℕ) (deltaL deltaR : BitString n) : Prop :=
  0 < lam ∧ lam < n ∧ deltaL = 0 ∧ deltaR ≠ 0

/-- Characterization of `IsHalfRXDiff`. -/
theorem isHalfRXDiff_iff (n lam : ℕ) (deltaL deltaR : BitString n) :
    IsHalfRXDiff n lam deltaL deltaR ↔
      0 < lam ∧ lam < n ∧ deltaL = 0 ∧ deltaR ≠ 0 := by
  rfl

/-- The finite set of all valid half RX-differences `[λ, Δ_R]` of branch size `n` whose active
right branch `Δ_R` has exact Hamming weight `w` (`main.tex:276`). -/
noncomputable def halfRXDiffWeightSet (n w : ℕ) : Finset (ℕ × BitString n) :=
  (Finset.Ioo 0 n) ×ˢ (Finset.univ.filter fun Δ : BitString n => hammingNorm Δ = w ∧ Δ ≠ 0)

/-- Product-set characterization of `halfRXDiffWeightSet`. -/
theorem halfRXDiffWeightSet_eq_product (n w : ℕ) :
    halfRXDiffWeightSet n w =
      (Finset.Ioo 0 n) ×ˢ
        (Finset.univ.filter fun Δ : BitString n => hammingNorm Δ = w ∧ Δ ≠ 0) := by
  rfl

/-- Membership characterization for `halfRXDiffWeightSet`. -/
theorem mem_halfRXDiffWeightSet_iff {n w : ℕ} {p : ℕ × BitString n} :
    p ∈ halfRXDiffWeightSet n w ↔
      IsHalfRXDiff n p.1 0 p.2 ∧ hammingNorm p.2 = w := by
  simp only [halfRXDiffWeightSet, Finset.mem_product, Finset.mem_Ioo, Finset.mem_filter,
    Finset.mem_univ, true_and, IsHalfRXDiff]
  tauto

/-! ### Simon-Like Feistel Ciphers and Key Schedules (`main.tex:235-249`) -/

/-- Nonlinear round function `f_{a,b,c}(x) = ((x ⋘ a) ⊙ (x ⋘ b)) ⊕ (x ⋘ c)` shared by
Simon (`(1, 8, 2)`) and Simeck (`(0, 5, 1)`) (`main.tex:235-249`). -/
def simonLikeF {n : ℕ} (a b c : ℕ) (x : BitString n) : BitString n :=
  rotl a x * rotl b x + rotl c x

/-- Simon round function `f_Simon(x) = ((x ⋘ 1) ⊙ (x ⋘ 8)) ⊕ (x ⋘ 2)`
(Beaulieu et al. 2013, `main.tex:236-249`). -/
def simonF {n : ℕ} (x : BitString n) : BitString n :=
  simonLikeF 1 8 2 x

/-- Simeck round function `f_Simeck(x) = (x ⊙ (x ⋘ 5)) ⊕ (x ⋘ 1)`
(Yang et al. 2015, `main.tex:238-249`). -/
def simeckF {n : ℕ} (x : BitString n) : BitString n :=
  simonLikeF 0 5 1 x

/-- Formula for `simonLikeF`. -/
theorem simonLikeF_apply {n : ℕ} (a b c : ℕ) (x : BitString n) :
    simonLikeF a b c x = rotl a x * rotl b x + rotl c x := by
  rfl

/-- Formula for `simonF`. -/
theorem simonF_eq {n : ℕ} (x : BitString n) :
    simonF x = simonLikeF 1 8 2 x := by
  rfl

/-- Formula for `simeckF`. -/
theorem simeckF_eq {n : ℕ} (x : BitString n) :
    simeckF x = simonLikeF 0 5 1 x := by
  rfl

/-- One Feistel encryption round `(L, R) ↦ (R ⊕ f(L) ⊕ k, L)` conjugated from
`Cslib.Crypto.LubyRackoff.feistelRoundEquiv` via branch swap (`main.tex:235-249`). -/
def feistelEncryptRoundEquiv {n : ℕ} (f : BitString n → BitString n) (k : BitString n) :
    BitString n × BitString n ≃ BitString n × BitString n :=
  (Equiv.prodComm (BitString n) (BitString n)).trans
    ((Crypto.LubyRackoff.feistelRoundEquiv (fun x => f x + k)).trans
      (Equiv.prodComm (BitString n) (BitString n)))

/-- Left branch after one Simon/Simeck Feistel encryption round: `L' = R ⊕ f(L) ⊕ k`. -/
@[simp]
theorem feistelEncryptRoundEquiv_fst {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (p : BitString n × BitString n) :
    (feistelEncryptRoundEquiv f k p).1 = p.2 + (f p.1 + k) := by
  rfl

/-- Right branch after one Simon/Simeck Feistel encryption round: `R' = L`. -/
@[simp]
theorem feistelEncryptRoundEquiv_snd {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (p : BitString n × BitString n) :
    (feistelEncryptRoundEquiv f k p).2 = p.1 := by
  rfl

/-- Left branch after one Simon/Simeck Feistel decryption round: `L = R'`. -/
@[simp]
theorem feistelEncryptRoundEquiv_symm_fst {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (p : BitString n × BitString n) :
    ((feistelEncryptRoundEquiv f k).symm p).1 = p.2 := by
  rfl

/-- Right branch after one Simon/Simeck Feistel decryption round: `R = L' ⊕ f(R') ⊕ k`. -/
@[simp]
theorem feistelEncryptRoundEquiv_symm_snd {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (p : BitString n × BitString n) :
    ((feistelEncryptRoundEquiv f k).symm p).2 = p.1 + (f p.2 + k) := by
  have hneg : ∀ x : BitString n, -x = x := fun x =>
    neg_eq_iff_add_eq_zero.mpr (BitString.add_self x)
  simp only [feistelEncryptRoundEquiv, Equiv.symm_trans_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Crypto.LubyRackoff.feistelRoundEquiv_symm_apply, Prod.snd_swap,
    Crypto.LubyRackoff.feistelInvRound_fst, Prod.fst_swap, sub_eq_add_neg, hneg]

/-- Multi-round Simon/Simeck Feistel encryption built directly on
`Cslib.Crypto.LubyRackoff.feistelNetwork`. -/
def simonLikeEncrypt {n : ℕ} (f : BitString n → BitString n) (keys : List (BitString n)) :
    BitString n × BitString n ≃ BitString n × BitString n :=
  (Equiv.prodComm (BitString n) (BitString n)).trans
    ((Crypto.LubyRackoff.feistelNetwork (keys.map fun k x => f x + k)).trans
      (Equiv.prodComm (BitString n) (BitString n)))

/-- Zero-round encryption is the identity permutation. -/
@[simp]
theorem simonLikeEncrypt_nil {n : ℕ} (f : BitString n → BitString n) :
    simonLikeEncrypt f [] = Equiv.refl _ := by
  ext ⟨a, b⟩ <;> rfl

/-- Multi-round encryption decomposes cleanly by prepending the first round key. -/
theorem simonLikeEncrypt_cons {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (ks : List (BitString n)) :
    simonLikeEncrypt f (k :: ks) =
      (feistelEncryptRoundEquiv f k).trans (simonLikeEncrypt f ks) := by
  ext ⟨a, b⟩ <;> simp [simonLikeEncrypt, feistelEncryptRoundEquiv]

/-- Multi-round encryption decomposes cleanly across concatenated round-key lists. -/
theorem simonLikeEncrypt_append {n : ℕ} (f : BitString n → BitString n)
    (ks₁ ks₂ : List (BitString n)) :
    simonLikeEncrypt f (ks₁ ++ ks₂) =
      (simonLikeEncrypt f ks₁).trans (simonLikeEncrypt f ks₂) := by
  ext ⟨a, b⟩ <;>
    simp [simonLikeEncrypt, List.map_append, Crypto.LubyRackoff.feistelNetwork_append]

/-- Linear feedback transformation `(u ⊕ (v ⋙ 3)) ⊕ ((u ⊕ (v ⋙ 3)) ⋙ 1)` in Simon's `m = 4`
key schedule (`main.tex:237`). -/
def simonKeyStep {n : ℕ} (u v : BitString n) : BitString n :=
  (u + rotr 3 v) + rotr 1 (u + rotr 3 v)

/-- `simonKeyStep` is XOR-linear in both arguments. -/
theorem simonKeyStep_add {n : ℕ} (u₁ u₂ v₁ v₂ : BitString n) :
    simonKeyStep (u₁ + u₂) (v₁ + v₂) = simonKeyStep u₁ v₁ + simonKeyStep u₂ v₂ := by
  simp only [simonKeyStep, rotr_add]
  abel

/-- `simonKeyStep` commutes with circular left shifts. -/
theorem simonKeyStep_rotl {n : ℕ} (lam : ℕ) (u v : BitString n) :
    simonKeyStep (rotl lam u) (rotl lam v) = rotl lam (simonKeyStep u v) := by
  simp only [simonKeyStep, rotl_add, rotl_rotr_comm]

/-- Four-word rolling state of the Simon `m = 4` key schedule (`main.tex:237`). -/
private def simonKeyState {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) :
    ℕ → BitString n × BitString n × BitString n × BitString n
  | 0 => (k₀, k₁, k₂, k₃)
  | i + 1 =>
      let s := simonKeyState c k₀ k₁ k₂ k₃ i
      (s.2.1, s.2.2.1, s.2.2.2, s.1 + simonKeyStep s.2.1 s.2.2.2 + c (i + 4))

/-- Simon `m = 4` linear key schedule (`main.tex:237`): given round constants `c` and master key
words `(k₀, k₁, k₂, k₃)`, produces the `i`-th round subkey `kᵢ`. -/
def simonKeySchedule {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) (i : ℕ) : BitString n :=
  (simonKeyState c k₀ k₁ k₂ k₃ i).1

/-- Base subkey `k₀` of `simonKeySchedule`. -/
@[simp]
theorem simonKeySchedule_zero {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simonKeySchedule c k₀ k₁ k₂ k₃ 0 = k₀ := by
  rfl

/-- Second master-key word `k₁` of `simonKeySchedule`. -/
@[simp]
theorem simonKeySchedule_one {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simonKeySchedule c k₀ k₁ k₂ k₃ 1 = k₁ := by
  rfl

/-- Third master-key word `k₂` of `simonKeySchedule`. -/
@[simp]
theorem simonKeySchedule_two {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simonKeySchedule c k₀ k₁ k₂ k₃ 2 = k₂ := by
  rfl

/-- Fourth master-key word `k₃` of `simonKeySchedule`. -/
@[simp]
theorem simonKeySchedule_three {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simonKeySchedule c k₀ k₁ k₂ k₃ 3 = k₃ := by
  rfl

/-- Exact recurrence of the Simon `m = 4` key schedule (`main.tex:237`):
`k_{i+4} = kᵢ ⊕ ((k_{i+1} ⊕ (k_{i+3} ⋙ 3)) ⊕ ((k_{i+1} ⊕ (k_{i+3} ⋙ 3)) ⋙ 1)) ⊕ c_{i+4}`. -/
theorem simonKeySchedule_step {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) (i : ℕ) :
    simonKeySchedule c k₀ k₁ k₂ k₃ (i + 4) =
      simonKeySchedule c k₀ k₁ k₂ k₃ i +
        simonKeyStep (simonKeySchedule c k₀ k₁ k₂ k₃ (i + 1))
          (simonKeySchedule c k₀ k₁ k₂ k₃ (i + 3)) +
        c (i + 4) := by
  rfl

/-- Four-word rolling state of the Simeck nonlinear key schedule (`main.tex:238`). -/
private def simeckKeyState {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) :
    ℕ → BitString n × BitString n × BitString n × BitString n
  | 0 => (k₀, k₁, k₂, k₃)
  | i + 1 =>
      let s := simeckKeyState c k₀ k₁ k₂ k₃ i
      (s.2.1, s.2.2.1, s.2.2.2, s.1 + simeckF s.2.1 + c i)

/-- Simeck nonlinear key schedule (`main.tex:238`, Yang et al. 2015), reusing `simeckF` as the
key-update function: `k_{i+4} = kᵢ ⊕ f_Simeck(k_{i+1}) ⊕ cᵢ`. -/
def simeckKeySchedule {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) (i : ℕ) : BitString n :=
  (simeckKeyState c k₀ k₁ k₂ k₃ i).1

/-- Base subkey `k₀` of `simeckKeySchedule`. -/
@[simp]
theorem simeckKeySchedule_zero {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simeckKeySchedule c k₀ k₁ k₂ k₃ 0 = k₀ := by
  rfl

/-- Second master-key word `k₁` (`t₀`) of `simeckKeySchedule`. -/
@[simp]
theorem simeckKeySchedule_one {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simeckKeySchedule c k₀ k₁ k₂ k₃ 1 = k₁ := by
  rfl

/-- Third master-key word `k₂` (`t₁`) of `simeckKeySchedule`. -/
@[simp]
theorem simeckKeySchedule_two {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simeckKeySchedule c k₀ k₁ k₂ k₃ 2 = k₂ := by
  rfl

/-- Fourth master-key word `k₃` (`t₂`) of `simeckKeySchedule`. -/
@[simp]
theorem simeckKeySchedule_three {n : ℕ} (c : ℕ → BitString n) (k₀ k₁ k₂ k₃ : BitString n) :
    simeckKeySchedule c k₀ k₁ k₂ k₃ 3 = k₃ := by
  rfl

/-- Exact recurrence of the Simeck nonlinear key schedule (`main.tex:238`). -/
theorem simeckKeySchedule_step {n : ℕ} (c : ℕ → BitString n)
    (k₀ k₁ k₂ k₃ : BitString n) (i : ℕ) :
    simeckKeySchedule c k₀ k₁ k₂ k₃ (i + 4) =
      simeckKeySchedule c k₀ k₁ k₂ k₃ i +
        simeckF (simeckKeySchedule c k₀ k₁ k₂ k₃ (i + 1)) +
        c i := by
  rfl

end Papers.arxiv_2511_06336
