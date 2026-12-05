module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Itzhak Weinberg, "Singularity
   Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein Bottle
   Illusions", arXiv:2507.21097, https://arxiv.org/abs/2507.21097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21097.BinaryEncoding
public import Papers.arxiv_2507_21097.MissingSquareParadox
public import Papers.arxiv_2507_21097.TopologicalLayer

import Mathlib.Tactic.NormNum

/-!
# Singularity Cipher: End-to-End Encryption and Decryption Algorithms

This module formalizes Algorithms 1 and 2 (`alg:encrypt`, `alg:decrypt`) of Abraham Itzhak
Weinberg, *Singularity Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox
and Klein Bottle Illusions* (`arXiv:2507.21097`, Section 5 `main.tex:233–294`), composing:

1. Layer 1 (`TopologicalLayer`): two-twist Klein-bottle / Möbius permutations $T_1, T_2$,
2. Binary conversion (`BinaryEncoding`): fixed-width `toBinary` / `fromBinary`,
3. Layer 2 (`MissingSquareParadox`): geometric bit-to-visual paradox encoding and area-invariant
   decoding.

Both the symbol-level scheme (`Equiv.Perm α × Equiv.Perm α`, Section 1.1 `main.tex:81–84`,
Section 4.2 `main.tex:212`, Section 6.2 `main.tex:308`) and the general message-level scheme
(`Equiv.Perm (List α) × Equiv.Perm (List α)`, Section 4.2 `main.tex:215`, Section 5
`main.tex:237–291`) are formalized together with concrete non-degenerate Klein-bottle byte
($n = 256, w = 8$) and position-dependent instantiations.

## Main definitions

- `singularityEncrypt`, `singularityDecrypt`: Algorithm 1 and Algorithm 2 for symbol-level
  two-twist keys $K = (T_1, T_2) \in \mathrm{Perm}(\mathcal{A}) \times \mathrm{Perm}(\mathcal{A})$.
- `singularityMessageEncrypt`, `singularityMessageDecrypt`: Algorithm 1 and Algorithm 2 for
  general message-level twist keys $K = (T_1, T_2) \in \mathrm{Perm}(\mathcal{A}^*) \times
  \mathrm{Perm}(\mathcal{A}^*)$.
- `kleinByteEquiv`: concrete equivalence between the $16 \times 16$ discrete Klein-bottle grid
  $\mathbb{Z}/16\mathbb{Z} \times \mathbb{Z}/16\mathbb{Z}$ and `Fin 256`.

## Main results

- `singularityDecrypt_singularityEncrypt`: end-to-end correctness of Algorithms 1 and 2
  (`main.tex:241–293`).
- `singularityEncrypt_injective`: injectivity of visual cipher encryption for every fixed key.
- `singularityMessageDecrypt_singularityMessageEncrypt`: message-level round-trip correctness.
- `kleinByte_endToEnd_witness`, `posShift_endToEnd_witness`: concrete non-degenerate end-to-end
  instantiations on the $n = 256$ byte Klein-bottle grid and position-dependent
  $\mathbb{Z}/16\mathbb{Z}$ streams.
-/

public section

namespace Papers.arxiv_2507_21097

section SymbolCipher

variable {α : Type*} {n : ℕ}

/-- Algorithm 1 (`alg:encrypt`, `main.tex:241–267`) for symbol-level topological keys
$K = (T_1, T_2) \in \mathrm{Perm}(\mathcal{A}) \times \mathrm{Perm}(\mathcal{A})$: applies
$c_1 \leftarrow T_1(m)$, $c_2 \leftarrow T_2(c_1)$, converts $c_2$ via `toBinary`, and renders
each bit as a consistent right triangle (`0`) or missing-square paradox (`1`). -/
def singularityEncrypt (w : ℕ) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (m : List α) : List Dissection2D :=
  let c₁ := m.map K.1
  let c₂ := c₁.map K.2
  let b := toBinary w e c₂
  assembleImage b

/-- Algorithm 2 (`alg:decrypt`, `main.tex:271–291`) for symbol-level topological keys
$K = (T_1, T_2)$: extracts bits from the visual cipher image via `decodeBinaryFromImage`, decodes
symbols via `fromBinary`, and applies $T_2^{-1}$ followed by $T_1^{-1}$. -/
def singularityDecrypt (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (img : List Dissection2D) : Option (List α) :=
  let b := decodeBinaryFromImage img
  (fromBinary w hw e b).map (fun c₂ ↦ (c₂.map K.2.symm).map K.1.symm)

/-- `singularityEncrypt` factors through `wordEncrypt`, `toBinary`, and `assembleImage`. -/
theorem singularityEncrypt_eq_layers (w : ℕ) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (m : List α) :
    singularityEncrypt w e K m = assembleImage (toBinary w e (wordEncrypt K.1 K.2 m)) := by
  change assembleImage (toBinary w e ((m.map K.1).map K.2)) = _
  rw [List.map_map, wordEncrypt_eq_map_mul]
  rfl

/-- `singularityDecrypt` factors through `decodeBinaryFromImage`, `fromBinary`, and
`wordDecrypt`. -/
theorem singularityDecrypt_eq_layers (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (img : List Dissection2D) :
    singularityDecrypt w hw e K img =
      (fromBinary w hw e (decodeBinaryFromImage img)).map (wordDecrypt K.1 K.2) := by
  change (fromBinary w hw e (decodeBinaryFromImage img)).map
      (fun c₂ ↦ (c₂.map K.2.symm).map K.1.symm) = _
  congr 1
  funext c₂
  rw [List.map_map, wordDecrypt_eq_map_inv_mul]
  rfl

/-- Number of visual geometric tiles produced by Algorithm 1 is `w * m.length`. -/
@[simp]
theorem singularityEncrypt_length (w : ℕ) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (m : List α) :
    (singularityEncrypt w e K m).length = w * m.length := by
  rw [singularityEncrypt_eq_layers, assembleImage_length, toBinary_length, wordEncrypt_length]

/-- Exact round-trip correctness of Algorithms 1 and 2 (`main.tex:241–293`): decrypting the
visual cipher image produced by `singularityEncrypt` with the same key $K = (T_1, T_2)$ recovers
the exact original plaintext $m \in \mathcal{A}^*$. -/
theorem singularityDecrypt_singularityEncrypt {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (K : Equiv.Perm α × Equiv.Perm α) (m : List α) :
    singularityDecrypt w hw e K (singularityEncrypt w e K m) = some m := by
  rw [singularityDecrypt_eq_layers, singularityEncrypt_eq_layers,
    decodeBinaryFromImage_assembleImage, fromBinary_toBinary hw hn e]
  simp

/-- Algorithm 1 encryption is injective on plaintext strings $m \in \mathcal{A}^*$ for every
fixed key $K = (T_1, T_2)$. -/
theorem singularityEncrypt_injective {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (K : Equiv.Perm α × Equiv.Perm α) :
    Function.Injective (singularityEncrypt w e K) := by
  intro m₁ m₂ h
  have hdec := congrArg (singularityDecrypt w hw e K) h
  rw [singularityDecrypt_singularityEncrypt hw hn e K m₁,
    singularityDecrypt_singularityEncrypt hw hn e K m₂] at hdec
  exact Option.some.inj hdec

/-- Exact characterization of successful Algorithm 2 decryption in terms of the extracted binary
stream. -/
theorem singularityDecrypt_eq_some_iff {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (K : Equiv.Perm α × Equiv.Perm α)
    (img : List Dissection2D) (m : List α) :
    singularityDecrypt w hw e K img = some m ↔
      toBinary w e (wordEncrypt K.1 K.2 m) = decodeBinaryFromImage img := by
  rw [singularityDecrypt_eq_layers]
  constructor
  · intro h
    cases hbin : fromBinary w hw e (decodeBinaryFromImage img) with
    | none =>
      simp [hbin] at h
    | some c₂ =>
      simp only [hbin, Option.map_some, Option.some.injEq] at h
      have hc₂ : wordEncrypt K.1 K.2 m = c₂ := by
        rw [← h, wordEncrypt_wordDecrypt]
      rw [hc₂]
      exact (fromBinary_eq_some_iff hw hn e _ _).mp hbin
  · intro h
    have hbin : fromBinary w hw e (decodeBinaryFromImage img) = some (wordEncrypt K.1 K.2 m) :=
      (fromBinary_eq_some_iff hw hn e _ _).mpr h
    rw [hbin]
    simp

/-- Two symbol-level keys with the same composite permutation $T_2 \circ T_1 = T_2' \circ T_1'$
produce identical visual cipher images on every plaintext $m \in \mathcal{A}^*$. -/
theorem singularityEncrypt_congr_comp (w : ℕ) (e : α ≃ Fin n)
    {K K' : Equiv.Perm α × Equiv.Perm α} (hcomp : K.2 * K.1 = K'.2 * K'.1) (m : List α) :
    singularityEncrypt w e K m = singularityEncrypt w e K' m := by
  rw [singularityEncrypt_eq_layers, singularityEncrypt_eq_layers,
    wordEncrypt_eq_map_mul, wordEncrypt_eq_map_mul, hcomp]

/-- Two symbol-level keys with the same composite permutation produce identical Algorithm 2
decryption outputs on every visual cipher image. -/
theorem singularityDecrypt_congr_comp (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n)
    {K K' : Equiv.Perm α × Equiv.Perm α} (hcomp : K.2 * K.1 = K'.2 * K'.1)
    (img : List Dissection2D) :
    singularityDecrypt w hw e K img = singularityDecrypt w hw e K' img := by
  rw [singularityDecrypt_eq_layers, singularityDecrypt_eq_layers]
  congr 1
  funext c₂
  rw [wordDecrypt_eq_map_inv_mul, wordDecrypt_eq_map_inv_mul, hcomp]

end SymbolCipher

section MessageCipher

variable {α : Type*} {n : ℕ}

/-- Algorithm 1 (`alg:encrypt`, `main.tex:241–267`) for general message-level topological twists
$K = (T_1, T_2) \in \mathrm{Perm}(\mathcal{A}^*) \times \mathrm{Perm}(\mathcal{A}^*)$,
supporting position-dependent scrambling and reversal (`main.tex:215`). -/
def singularityMessageEncrypt (w : ℕ) (e : α ≃ Fin n)
    (K : Equiv.Perm (List α) × Equiv.Perm (List α)) (m : List α) : List Dissection2D :=
  assembleImage (toBinary w e (messageEncrypt K.1 K.2 m))

/-- Algorithm 2 (`alg:decrypt`, `main.tex:271–291`) for general message-level topological twists
$K = (T_1, T_2) \in \mathrm{Perm}(\mathcal{A}^*) \times \mathrm{Perm}(\mathcal{A}^*)$. -/
def singularityMessageDecrypt (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n)
    (K : Equiv.Perm (List α) × Equiv.Perm (List α)) (img : List Dissection2D) :
    Option (List α) :=
  (fromBinary w hw e (decodeBinaryFromImage img)).map (messageDecrypt K.1 K.2)

/-- Exact round-trip correctness of message-level Algorithms 1 and 2 (`main.tex:241–293`). -/
theorem singularityMessageDecrypt_singularityMessageEncrypt {w : ℕ} (hw : 0 < w)
    (hn : n ≤ 2 ^ w) (e : α ≃ Fin n)
    (K : Equiv.Perm (List α) × Equiv.Perm (List α)) (m : List α) :
    singularityMessageDecrypt w hw e K (singularityMessageEncrypt w e K m) = some m := by
  change (fromBinary w hw e (decodeBinaryFromImage
    (assembleImage (toBinary w e (messageEncrypt K.1 K.2 m))))).map (messageDecrypt K.1 K.2) =
    some m
  rw [decodeBinaryFromImage_assembleImage, fromBinary_toBinary hw hn e]
  simp

/-- Message-level Algorithm 1 encryption is injective on $\mathcal{A}^*$. -/
theorem singularityMessageEncrypt_injective {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (K : Equiv.Perm (List α) × Equiv.Perm (List α)) :
    Function.Injective (singularityMessageEncrypt w e K) := by
  intro m₁ m₂ h
  have hdec := congrArg (singularityMessageDecrypt w hw e K) h
  rw [singularityMessageDecrypt_singularityMessageEncrypt hw hn e K m₁,
    singularityMessageDecrypt_singularityMessageEncrypt hw hn e K m₂] at hdec
  exact Option.some.inj hdec

end MessageCipher

section ConcreteInstantiations

/-- Explicit bijection between the $16 \times 16$ discrete Klein-bottle grid
$\mathbb{Z}/16\mathbb{Z} \times \mathbb{Z}/16\mathbb{Z}$ and the 256-symbol byte alphabet
`Fin 256` (`main.tex:310`). -/
def kleinByteEquiv : ZMod (2 * 8) × ZMod 16 ≃ Fin 256 where
  toFun p := ⟨p.1.val * 16 + p.2.val, by
    have h1 : p.1.val < 16 := p.1.val_lt
    have h2 : p.2.val < 16 := p.2.val_lt
    omega⟩
  invFun i := (((i.val / 16 : ℕ) : ZMod (2 * 8)), ((i.val % 16 : ℕ) : ZMod 16))
  left_inv p := by
    have h1 : p.1.val < 16 := p.1.val_lt
    have h2 : p.2.val < 16 := p.2.val_lt
    ext
    · apply ZMod.val_injective
      change (((p.1.val * 16 + p.2.val) / 16 : ℕ) : ZMod (2 * 8)).val = p.1.val
      have hdiv : (p.1.val * 16 + p.2.val) / 16 = p.1.val := by omega
      rw [hdiv, ZMod.val_natCast_of_lt (by omega)]
    · apply ZMod.val_injective
      change (((p.1.val * 16 + p.2.val) % 16 : ℕ) : ZMod 16).val = p.2.val
      have hmod : (p.1.val * 16 + p.2.val) % 16 = p.2.val := by omega
      rw [hmod, ZMod.val_natCast_of_lt (by omega)]
  right_inv i := by
    have hi : i.val < 256 := i.isLt
    ext
    change (((i.val / 16 : ℕ) : ZMod (2 * 8)).val * 16 +
      ((i.val % 16 : ℕ) : ZMod 16).val) = i.val
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Concrete non-degenerate end-to-end witness on the 256-symbol Klein-bottle byte alphabet
($n = 256, w = 8$) using two non-commuting Klein-bottle twists $T_1 = a^3 b^5$, $T_2 = a^1 b^7$:
encryption produces a 24-tile visual puzzle image for a 3-byte message and Algorithm 2 recovers
the exact plaintext. -/
theorem kleinByte_endToEnd_witness :
    (singularityEncrypt 8 kleinByteEquiv
        (kleinTwist 8 16 3 5, kleinTwist 8 16 1 7)
        [(0, 0), (1, 2), (5, 11)]).length = 24 ∧
      singularityDecrypt 8 (Nat.succ_pos 7) kleinByteEquiv
        (kleinTwist 8 16 3 5, kleinTwist 8 16 1 7)
        (singularityEncrypt 8 kleinByteEquiv
          (kleinTwist 8 16 3 5, kleinTwist 8 16 1 7)
          [(0, 0), (1, 2), (5, 11)]) =
        some [(0, 0), (1, 2), (5, 11)] := by
  refine ⟨?_, ?_⟩
  · rw [singularityEncrypt_length]
    norm_num
  · exact singularityDecrypt_singularityEncrypt (Nat.succ_pos 7) (by decide)
      kleinByteEquiv _ _

/-- Concrete non-degenerate message-level witness using position-dependent modular shifts and
reversal (`posShiftTwist`) on `List (ZMod 16)` with $w = 4$ bits per symbol. -/
theorem posShift_endToEnd_witness :
    singularityMessageDecrypt 4 (Nat.succ_pos 3) (Equiv.refl (Fin 16))
        (posShiftTwist 16 3 5, posShiftTwist 16 7 11)
        (singularityMessageEncrypt 4 (Equiv.refl (Fin 16))
          (posShiftTwist 16 3 5, posShiftTwist 16 7 11) [0, 0, 1]) =
        some [0, 0, 1] ∧
      (∀ f : ZMod 16 → ZMod 16,
        posShiftTwist 16 3 5 ≠ (List.map f : List (ZMod 16) → List (ZMod 16))) := by
  refine ⟨?_, ?_⟩
  · exact singularityMessageDecrypt_singularityMessageEncrypt (Nat.succ_pos 3) (by decide)
      (Equiv.refl (Fin 16)) _ _
  · exact posShiftTwist_not_symbolwise (by decide)

end ConcreteInstantiations

end Papers.arxiv_2507_21097

end
