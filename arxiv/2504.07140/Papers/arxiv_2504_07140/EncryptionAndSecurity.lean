module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexej Schelle, "Secure Text Mail
   Encryption with Generative Adversarial Networks", arXiv:2504.07140,
   https://arxiv.org/abs/2504.07140, DOI: https://doi.org/10.32604/jihpp.2025.067510. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07140.Defs
public import Papers.arxiv_2504_07140.EncodingAndGates
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Encryption Correctness, Key-Space Scaling, Deletion, and Secrecy (`arXiv:2504.07140`)

Formalizes the encryption/decryption equations (Eqs. (2)–(4)), key-space scaling, irreversible
text deletion, password complexity classes, and information-theoretic secrecy properties of
Alexej Schelle, *"Secure Text Mail Encryption with Generative Adversarial Networks"*
(`arXiv:2504.07140`, `main.tex`), using
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and Shannon's key-space bound
`EncScheme.perfectlySecret_keySpace_ge`:

## Main definitions

- `Papers.arxiv_2504_07140.ganShiftEncScheme`: `Cslib` encryption scheme for the literal
  1-indexed Eq. (1)–(3) modular shift cipher.
- `Papers.arxiv_2504_07140.knownCircuitEncScheme`: `Cslib` encryption scheme transmitting
  `(ciphertext, R)` when the bijective circuit `e` is fixed and public.
- `Papers.arxiv_2504_07140.sharedNotCircuitEncScheme`: `Cslib` encryption scheme with a single
  secret shared `NOT`-gate circuit mask reused across all $M$ characters and randomized public
  reference keys $R$ (0-indexed shifts).
- `Papers.arxiv_2504_07140.perCharNotCircuitEncScheme`: `Cslib` encryption scheme with
  independent secret per-character `NOT`-gate circuit masks and randomized public reference keys
  $R$ (0-indexed shifts).

## Main results

- `Papers.arxiv_2504_07140.encryptChar_val`, `encryptChar_val_eq_re`, `decryptChar_eq_emod`,
  `decryptChar_encryptChar`, `encryptChar_decryptChar`, `decryptWithCircuit_encryptWithCircuit`:
  exact modular arithmetic correspondence and round-trip invertibility of Eqs. (2)–(3)
  (`main.tex:115-134`).
- `Papers.arxiv_2504_07140.encryptChar_val_mod_two` and
  `ganShiftEncScheme_not_perfectlySecret_of_even`: parity preservation of the literal 1-indexed
  Eq. (1)–(2) cipher for even alphabet sizes $K$, refuting perfect secrecy for every key
  distribution.
- `Papers.arxiv_2504_07140.card_totalKeySpace`, `ncard_sharedNotCircuit_dynamicKeys`,
  `ncard_sharedNotCircuit_lt_totalKeySpace`, `ncard_perCharNotCircuit_dynamicKeys`: total key
  space $2^{M \cdot N}$ vs. collapse to $2^N$ under a single shared `NOT`-gate circuit
  (`main.tex:105-109, 115`).
- `Papers.arxiv_2504_07140.irreversible_decryption_ambiguous`,
  `irreversible_bitReduction_ambiguous`: non-unique decryption under irreversible circuits for
  text deletion (`main.tex:212-216`).
- `Papers.arxiv_2504_07140.knownCircuitEncScheme_not_perfectlySecret`,
  `sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt` (via Shannon's bound
  `EncScheme.perfectlySecret_keySpace_ge`), and `perCharNotCircuitEncScheme_perfectlySecret`
  (when $K \mid 2^N$).
- `Papers.arxiv_2504_07140.isMostSecurePassword_append` and concrete non-degenerate witnesses
  on intended parameters (`N = 8`, `K = 128`, `M = 4`, password `"A1!a"`).
-/

public section

namespace Papers.arxiv_2504_07140

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Equations (2)–(3): Modular Arithmetic and Round-Trip Invertibility -/

/-- Exact natural-number modulo formula of Eq. (2) (`main.tex:119-121`):
$B_k = (f(A_k) + \mathrm{binaryValue}(G)) \bmod K$. -/
theorem encryptChar_val {α : Type*} {N K : ℕ} [NeZero K]
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) :
    (encryptChar f G a).val = ((f a).val + binaryValue G) % K := by
  rw [encryptChar_eq, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

/-- Direct link between Eq. (1), Eq. (2), and Eq. (4) (`main.tex:89, 120, 130`): the modular
shift equals $\mathrm{Re}[m(\mathrm{GAN}_c(G, R))]$. -/
theorem encryptChar_val_eq_re {α : Type*} {N K : ℕ} [NeZero K]
    (f : α ≃ ZMod K) (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (G R : Fin N → ZMod 2) (a : α) :
    (encryptChar f (ganOp circuit (G, R)).1 a).val =
      ((f a).val +
        ⌊(complexKeyMap (ganOp circuit (G, R)).1 (ganOp circuit (G, R)).2).re⌋₊) % K := by
  rw [ganOp_fst, complexKeyMap_re, Nat.floor_natCast, encryptChar_val]

/-- Exact Euclidean integer modulo formula of Eq. (3) (`main.tex:124-126`):
$A_k = f^{-1}((B_k - \mathrm{binaryValue}(G)) \bmod K)$. -/
theorem decryptChar_eq_emod {α : Type*} {N K : ℕ} [NeZero K]
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (b : ZMod K) :
    decryptChar f G b =
      f.symm ((((b.val : ℤ) - (binaryValue G : ℤ)) % (K : ℤ) : ℤ) : ZMod K) := by
  rw [decryptChar_eq]
  congr 1
  rw [ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Character decryption inverts character encryption for every dynamic key `G`
(`main.tex:119-126`). -/
@[simp]
theorem decryptChar_encryptChar {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) :
    decryptChar f G (encryptChar f G a) = a := by
  rw [decryptChar_eq, encryptChar_eq, add_sub_cancel_right, f.symm_apply_apply]

/-- Character encryption inverts character decryption for every dynamic key `G`. -/
@[simp]
theorem encryptChar_decryptChar {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (b : ZMod K) :
    encryptChar f G (decryptChar f G b) = b := by
  rw [encryptChar_eq, decryptChar_eq, f.apply_symm_apply, sub_add_cancel]

/-- For every dynamic key `G`, character encryption `encryptChar f G` is bijective. -/
theorem encryptChar_bijective {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) :
    Function.Bijective (encryptChar f G) :=
  ⟨Function.LeftInverse.injective (decryptChar_encryptChar f G),
    Function.RightInverse.surjective (encryptChar_decryptChar f G)⟩

/-- Componentwise text decryption inverts text encryption (`main.tex:115-126`). -/
@[simp]
theorem decryptText_encryptText {α : Type*} {M N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    decryptText f G (encryptText f G msg) = msg := by
  ext k
  simp [decryptChar_encryptChar]

/-- Componentwise text encryption inverts text decryption. -/
@[simp]
theorem encryptText_decryptText {α : Type*} {M N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) :
    encryptText f G (decryptText f G ct) = ct := by
  ext k
  simp [encryptChar_decryptChar]

/-- Round-trip decryption for 0-indexed character encryption. -/
@[simp]
theorem standardDecryptChar_standardEncryptChar {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) :
    standardDecryptChar f G (standardEncryptChar f G a) = a := by
  rw [standardDecryptChar_eq, standardEncryptChar_eq, add_sub_cancel_right, f.symm_apply_apply]

/-- Right inverse for 0-indexed character encryption. -/
@[simp]
theorem standardEncryptChar_standardDecryptChar {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (b : ZMod K) :
    standardEncryptChar f G (standardDecryptChar f G b) = b := by
  rw [standardEncryptChar_eq, standardDecryptChar_eq, f.apply_symm_apply, sub_add_cancel]

/-- Round-trip decryption for 0-indexed text encryption. -/
@[simp]
theorem standardDecryptText_standardEncryptText {α : Type*} {M N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    standardDecryptText f G (standardEncryptText f G msg) = msg := by
  ext k
  simp [standardDecryptChar_standardEncryptChar]

/-- Right inverse for 0-indexed text encryption. -/
@[simp]
theorem standardEncryptText_standardDecryptText {α : Type*} {M N K : ℕ}
    (f : α ≃ ZMod K) (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) :
    standardEncryptText f G (standardDecryptText f G ct) = ct := by
  ext k
  simp [standardEncryptChar_standardDecryptChar]

/-- End-to-end reversible text-mail encryption and decryption (`main.tex:27, 72, 99, 108, 156`):
for any bijective GAN circuit `e`, transmitting the encrypted text together with the public
reference keys `R_k = e (G_k)` allows exact recovery of the original message. -/
theorem decryptWithCircuit_encryptWithCircuit {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    decryptWithCircuit e f (encryptWithCircuit e f G msg) = msg := by
  have hpair : encryptWithCircuit e f G msg = (encryptText f G msg, fun k ↦ e (G k)) :=
    Prod.ext (encryptWithCircuit_fst e f G msg) (encryptWithCircuit_snd e f G msg)
  rw [hpair, decryptWithCircuit_eq]
  have hG : (fun k ↦ e.symm (e (G k))) = G := funext fun k ↦ e.symm_apply_apply (G k)
  rw [hG, decryptText_encryptText]

/-- Reversible text-mail encryption and decryption specialized to any `L`-gate `NOT` circuit `C`
(`main.tex:105-108, 184`). -/
theorem decryptWithNotCircuit_encryptWithNotCircuit {α : Type*} {M N K : ℕ}
    (C : List (Fin N)) (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    decryptWithCircuit (notCircuitEquiv C) f (encryptWithCircuit (notCircuitEquiv C) f G msg) =
      msg :=
  decryptWithCircuit_encryptWithCircuit (notCircuitEquiv C) f G msg

/-! ### Parity-Preservation Discrepancy of Eq. (1) + Eq. (2) -/

/-- Parity-preservation theorem (`## Formalization Notes`): because the literal 1-indexed Eq. (1)
sum $\sum_{j=1}^N a_j 2^j$ is always even, whenever the alphabet size `K` is even (e.g., ASCII
`K = 128` or byte-level UTF-8 `K = 256`), Eq. (2) strictly preserves the parity of every
character's numeric code regardless of the dynamic key `G`. -/
theorem encryptChar_val_mod_two {α : Type*} {N K : ℕ} [NeZero K] (hK : Even K)
    (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) :
    (encryptChar f G a).val % 2 = (f a).val % 2 := by
  rw [encryptChar_val]
  have h2K : 2 ∣ K := even_iff_two_dvd.mp hK
  rw [Nat.mod_mod_of_dvd _ h2K, Nat.add_mod]
  have h2G : binaryValue G % 2 = 0 := Nat.even_iff.mp (binaryValue_even G)
  rw [h2G, add_zero, Nat.mod_mod]

/-! ### Key-Space Scaling: Total Key Space vs. Shared and Per-Character `NOT` Circuits -/

/-- Total key-space cardinality (`main.tex:108-109, 115`): $M$ binary keys of width $N$ form a
key space of size $2^{M \cdot N}$. -/
theorem card_totalKeySpace (M N : ℕ) :
    Fintype.card (Fin M → Fin N → ZMod 2) = 2 ^ (M * N) := by
  simp [← pow_mul, mul_comm]

/-- Shared-circuit key-space collapse (`## Formalization Notes`, `main.tex:105-109`): when a
single `NOT`-gate circuit `C` of arbitrary length is reused across all `M ≥ 1` characters, the
set of dynamic-key sequences `(G_k)` consistent with the transmitted public reference keys `R`
has exact cardinality $2^N$ (independent of message length `M` and gate count `L`). -/
theorem ncard_sharedNotCircuit_dynamicKeys {M N : ℕ} (hM : 0 < M)
    (R : Fin M → (Fin N → ZMod 2)) :
    (Set.range (fun C : List (Fin N) ↦ fun k : Fin M ↦ evalNotCircuit C (R k))).ncard = 2 ^ N := by
  have hrange :
      Set.range (fun C : List (Fin N) ↦ fun k : Fin M ↦ evalNotCircuit C (R k)) =
        Set.range (fun m : Fin N → ZMod 2 ↦ fun k : Fin M ↦ R k + m) := by
    ext g
    simp only [Set.mem_range]
    constructor
    · rintro ⟨C, rfl⟩
      exact ⟨notCircuitMask C, funext fun k ↦ (evalNotCircuit_eq_add_mask C (R k)).symm⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨C, hC⟩ := exists_notCircuit_with_mask m
      refine ⟨C, funext fun k ↦ ?_⟩
      rw [evalNotCircuit_eq_add_mask, hC]
  rw [hrange]
  have hinj : Function.Injective (fun m : Fin N → ZMod 2 ↦ fun k : Fin M ↦ R k + m) := by
    intro m₁ m₂ h
    have h0 : R ⟨0, hM⟩ + m₁ = R ⟨0, hM⟩ + m₂ := congrFun h ⟨0, hM⟩
    exact add_left_cancel h0
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

/-- Strict inequality: for any multi-character message (`M ≥ 2`) and `N ≥ 1`, reusing a single
`NOT`-gate circuit yields strictly fewer candidate dynamic-key sequences ($2^N$) than the full
key space ($2^{M \cdot N}$). -/
theorem ncard_sharedNotCircuit_lt_totalKeySpace {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (R : Fin M → (Fin N → ZMod 2)) :
    (Set.range (fun C : List (Fin N) ↦ fun k : Fin M ↦ evalNotCircuit C (R k))).ncard <
      Fintype.card (Fin M → Fin N → ZMod 2) := by
  rw [ncard_sharedNotCircuit_dynamicKeys (by omega) R, card_totalKeySpace]
  have hlt : N < M * N := by nlinarith
  exact Nat.pow_lt_pow_right (by omega) hlt

/-- Per-character circuit key space: choosing an independent `NOT`-gate circuit `C k` for each
character `k : Fin M` spans the full $2^{M \cdot N}$ dynamic-key space for every fixed reference
sequence `R`. -/
theorem ncard_perCharNotCircuit_dynamicKeys (M N : ℕ) (R : Fin M → (Fin N → ZMod 2)) :
    (Set.range (fun C : Fin M → List (Fin N) ↦ fun k : Fin M ↦ evalNotCircuit (C k) (R k))).ncard =
      2 ^ (M * N) := by
  have hrange :
      Set.range (fun C : Fin M → List (Fin N) ↦ fun k : Fin M ↦ evalNotCircuit (C k) (R k)) =
        Set.range (fun m : Fin M → (Fin N → ZMod 2) ↦ fun k : Fin M ↦ R k + m k) := by
    ext g
    simp only [Set.mem_range]
    constructor
    · rintro ⟨C, rfl⟩
      exact ⟨fun k ↦ notCircuitMask (C k),
        funext fun k ↦ (evalNotCircuit_eq_add_mask (C k) (R k)).symm⟩
    · rintro ⟨m, rfl⟩
      have hex : ∀ k : Fin M, ∃ C : List (Fin N), notCircuitMask C = m k :=
        fun k ↦ exists_notCircuit_with_mask (m k)
      choose C hC using hex
      refine ⟨C, funext fun k ↦ ?_⟩
      rw [evalNotCircuit_eq_add_mask, hC k]
  rw [hrange]
  have hinj :
      Function.Injective (fun m : Fin M → (Fin N → ZMod 2) ↦ fun k : Fin M ↦ R k + m k) := by
    intro m₁ m₂ h
    funext k
    exact add_left_cancel (congrFun h k)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_totalKeySpace]

/-! ### Irreversible Text Deletion (`main.tex:212-216`) -/

/-- Irreversible text deletion ambiguity (`main.tex:212-216`): if a circuit map `T` is not
injective and `2 ^ (N + 1) ≤ K`, then there exist two distinct dynamic keys `G₁ ≠ G₂` mapping
to the same reference key `T G₁ = T G₂` that decrypt every ciphertext code `b : ZMod K` to
strictly distinct plaintext characters. -/
theorem irreversible_decryption_ambiguous {α : Type*} {N K : ℕ}
    (f : α ≃ ZMod K) (T : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (hT : ¬ Function.Injective T) (hK : 2 ^ (N + 1) ≤ K) :
    ∃ G₁ G₂ : Fin N → ZMod 2, G₁ ≠ G₂ ∧ T G₁ = T G₂ ∧
      ∀ b : ZMod K, decryptChar f G₁ b ≠ decryptChar f G₂ b := by
  have : NeZero K := ⟨by have := Nat.two_pow_pos (N + 1); omega⟩
  have hcol : ∃ G₁ G₂, T G₁ = T G₂ ∧ G₁ ≠ G₂ := by
    by_contra h
    push Not at h
    exact hT fun _ _ hEq ↦ h _ _ hEq
  obtain ⟨G₁, G₂, hEq, hne⟩ := hcol
  refine ⟨G₁, G₂, hne, hEq, fun b hdec ↦ ?_⟩
  rw [decryptChar_eq, decryptChar_eq] at hdec
  have hsub : b - (binaryValue G₁ : ZMod K) = b - (binaryValue G₂ : ZMod K) :=
    f.symm.injective hdec
  have hcast : (binaryValue G₁ : ZMod K) = (binaryValue G₂ : ZMod K) :=
    sub_right_inj.mp hsub
  have hval : ((binaryValue G₁ : ZMod K)).val = ((binaryValue G₂ : ZMod K)).val :=
    congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (binaryValue_lt G₁) hK),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (binaryValue_lt G₂) hK)] at hval
  exact hne (binaryValue_injective N hval)

/-- Any bit-width-reducing circuit `T : (Fin N → ZMod 2) → (Fin N' → ZMod 2)` with `N' < N`
yields irreversible ambiguous decryption when `2 ^ (N + 1) ≤ K`. -/
theorem irreversible_bitReduction_ambiguous {α : Type*} {N N' K : ℕ}
    (hNN' : N' < N) (f : α ≃ ZMod K)
    (T : (Fin N → ZMod 2) → (Fin N' → ZMod 2)) (hK : 2 ^ (N + 1) ≤ K) :
    ∃ G₁ G₂ : Fin N → ZMod 2, G₁ ≠ G₂ ∧ T G₁ = T G₂ ∧
      ∀ b : ZMod K, decryptChar f G₁ b ≠ decryptChar f G₂ b := by
  have : NeZero K := ⟨by have := Nat.two_pow_pos (N + 1); omega⟩
  have hT := not_injective_of_bitReduction hNN' T
  have hcol : ∃ G₁ G₂, T G₁ = T G₂ ∧ G₁ ≠ G₂ := by
    by_contra h
    push Not at h
    exact hT fun _ _ hEq ↦ h _ _ hEq
  obtain ⟨G₁, G₂, hEq, hne⟩ := hcol
  refine ⟨G₁, G₂, hne, hEq, fun b hdec ↦ ?_⟩
  rw [decryptChar_eq, decryptChar_eq] at hdec
  have hsub : b - (binaryValue G₁ : ZMod K) = b - (binaryValue G₂ : ZMod K) :=
    f.symm.injective hdec
  have hcast : (binaryValue G₁ : ZMod K) = (binaryValue G₂ : ZMod K) := sub_right_inj.mp hsub
  have hval : ((binaryValue G₁ : ZMod K)).val = ((binaryValue G₂ : ZMod K)).val :=
    congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (binaryValue_lt G₁) hK),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (binaryValue_lt G₂) hK)] at hval
  exact hne (binaryValue_injective N hval)

/-! ### Information-Theoretic Secrecy via `Cslib.Crypto.Protocols.PerfectSecrecy` -/

/-- `Cslib` encryption scheme modeling the literal Eq. (1)–(3) modular shift cipher with key
distribution `keyDist` over $M$ dynamic $N$-bit keys. -/
noncomputable def ganShiftEncScheme {α : Type} {M N K : ℕ}
    (f : α ≃ ZMod K) (keyDist : PMF (Fin M → Fin N → ZMod 2)) :
    EncScheme (Fin M → α) (Fin M → Fin N → ZMod 2) (Fin M → ZMod K) :=
  EncScheme.ofPure keyDist (encryptText f) (decryptText f) (decryptText_encryptText f)

/-- Impossibility of perfect secrecy for literal Eq. (1)–(2) on even alphabets
(`## Formalization Notes`): when `K ≥ 2` is even and `M ≥ 1`, the literal 1-indexed shift cipher
`ganShiftEncScheme` fails `Cslib`'s `PerfectlySecret` for **every** key distribution `keyDist`. -/
theorem ganShiftEncScheme_not_perfectlySecret_of_even {α : Type} {M N K : ℕ} [NeZero K]
    (hKeven : Even K) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (f : α ≃ ZMod K) (keyDist : PMF (Fin M → Fin N → ZMod 2)) :
    ¬ (ganShiftEncScheme f keyDist).PerfectlySecret := by
  intro hps
  have hci := (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps
  let m₀ : Fin M → α := fun _ ↦ f.symm 0
  let m₁ : Fin M → α := fun _ ↦ f.symm 1
  obtain ⟨G₀, hG₀⟩ := keyDist.support_nonempty
  let c₁ : Fin M → ZMod K := encryptText f G₀ m₁
  have hmem₁ : c₁ ∈ ((ganShiftEncScheme f keyDist).ciphertextDist m₁).support := by
    change c₁ ∈ (keyDist.bind fun G ↦ PMF.pure (encryptText f G m₁)).support
    rw [PMF.mem_support_bind_iff]
    exact ⟨G₀, hG₀, by simp [c₁]⟩
  have hmem₀ : c₁ ∈ ((ganShiftEncScheme f keyDist).ciphertextDist m₀).support := by
    rwa [hci m₀ m₁]
  change c₁ ∈ (keyDist.bind fun G ↦ PMF.pure (encryptText f G m₀)).support at hmem₀
  rw [PMF.mem_support_bind_iff] at hmem₀
  obtain ⟨G, _, hEq⟩ := hmem₀
  rw [PMF.mem_support_pure_iff] at hEq
  let i₀ : Fin M := ⟨0, by omega⟩
  have hcoord : encryptChar f (G i₀) (f.symm 0) = encryptChar f (G₀ i₀) (f.symm 1) := by
    simpa [c₁, m₀, m₁] using (congrFun hEq i₀).symm
  have hpar := congrArg (fun z : ZMod K ↦ z.val % 2) hcoord
  rw [encryptChar_val_mod_two hKeven, encryptChar_val_mod_two hKeven,
    f.apply_symm_apply, f.apply_symm_apply] at hpar
  have hv0 : ((0 : ZMod K)).val = 0 := ZMod.val_zero
  have hv1 : ((1 : ZMod K)).val = 1 := by
    have : Fact (1 < K) := ⟨by omega⟩
    exact ZMod.val_one K
  rw [hv0, hv1] at hpar
  norm_num at hpar

/-- `Cslib` encryption scheme transmitting `(ciphertext, referenceKeys)` when the bijective circuit
`e` is fixed and known to the receiver (and any eavesdropper). -/
noncomputable def knownCircuitEncScheme {α : Type} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (keyDist : PMF (Fin M → Fin N → ZMod 2)) :
    EncScheme (Fin M → α) (Fin M → Fin N → ZMod 2)
      ((Fin M → ZMod K) × (Fin M → Fin N → ZMod 2)) :=
  EncScheme.ofPure keyDist (encryptWithCircuit e f) (fun _ ↦ decryptWithCircuit e f)
    (fun G msg ↦ decryptWithCircuit_encryptWithCircuit e f G msg)

/-- Security necessity of hiding the circuit (`main.tex:29, 66, 157`): if the bijective circuit
`e` is known and reference keys `R_k = e(G_k)` are transmitted alongside the ciphertext, the
scheme is never `PerfectlySecret` whenever `K ≥ 2` and `M ≥ 1`. -/
theorem knownCircuitEncScheme_not_perfectlySecret {α : Type} {M N K : ℕ}
    (hK : 2 ≤ K) (hM : 1 ≤ M)
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (keyDist : PMF (Fin M → Fin N → ZMod 2)) :
    ¬ (knownCircuitEncScheme e f keyDist).PerfectlySecret := by
  have : NeZero K := ⟨by omega⟩
  intro hps
  have hci := (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps
  let m₀ : Fin M → α := fun _ ↦ f.symm 0
  let m₁ : Fin M → α := fun _ ↦ f.symm 1
  obtain ⟨G₀, hG₀⟩ := keyDist.support_nonempty
  let c₁ := encryptWithCircuit e f G₀ m₁
  have hmem₁ : c₁ ∈ ((knownCircuitEncScheme e f keyDist).ciphertextDist m₁).support := by
    change c₁ ∈ (keyDist.bind fun G ↦ PMF.pure (encryptWithCircuit e f G m₁)).support
    rw [PMF.mem_support_bind_iff]
    exact ⟨G₀, hG₀, by simp [c₁]⟩
  have hmem₀ : c₁ ∈ ((knownCircuitEncScheme e f keyDist).ciphertextDist m₀).support := by
    rwa [hci m₀ m₁]
  change c₁ ∈ (keyDist.bind fun G ↦ PMF.pure (encryptWithCircuit e f G m₀)).support at hmem₀
  rw [PMF.mem_support_bind_iff] at hmem₀
  obtain ⟨G, _, hEq⟩ := hmem₀
  rw [PMF.mem_support_pure_iff] at hEq
  have hdec := congrArg (decryptWithCircuit e f) hEq
  rw [decryptWithCircuit_encryptWithCircuit, decryptWithCircuit_encryptWithCircuit] at hdec
  have h01 : f.symm (0 : ZMod K) = f.symm (1 : ZMod K) :=
    (congrFun hdec ⟨0, by omega⟩).symm
  have h01z : (0 : ZMod K) = (1 : ZMod K) := f.symm.injective h01
  have hval := congrArg ZMod.val h01z
  have hv1 : ((1 : ZMod K)).val = 1 := by
    have : Fact (1 < K) := ⟨by omega⟩
    exact ZMod.val_one K
  rw [ZMod.val_zero, hv1] at hval
  omega

/-- `Cslib` encryption scheme modeling a **single secret shared `NOT`-gate circuit** (hidden mask
`mask : Fin N → ZMod 2` reused across all $M$ characters) with randomized public reference keys
`R ← uniformOfFintype (Fin M → Fin N → ZMod 2)` transmitted alongside the 0-indexed ciphertext. -/
noncomputable def sharedNotCircuitEncScheme {α : Type} {M N K : ℕ}
    (f : α ≃ ZMod K) (maskDist : PMF (Fin N → ZMod 2)) :
    EncScheme (Fin M → α) (Fin N → ZMod 2)
      ((Fin M → ZMod K) × (Fin M → Fin N → ZMod 2)) where
  gen := maskDist
  enc mask msg :=
    (uniformOfFintype (Fin M → Fin N → ZMod 2)).map fun R ↦
      (standardEncryptText f (fun k ↦ R k + mask) msg, R)
  dec mask payload :=
    standardDecryptText f (fun k ↦ payload.2 k + mask) payload.1
  correct mask _ msg payload hmem := by
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨R, _, rfl⟩ := hmem
    exact standardDecryptText_standardEncryptText f (fun k ↦ R k + mask) msg

/-- Impossibility of perfect secrecy for a single shared `NOT`-gate circuit via `Cslib`'s Shannon
theorem (`EncScheme.perfectlySecret_keySpace_ge`): whenever `2 ^ N < K ^ M`, no distribution over
single shared $N$-bit `NOT`-gate circuit masks can make `sharedNotCircuitEncScheme` perfectly
secret (`main.tex:105-109, 212`). -/
theorem sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt {α : Type} {M N K : ℕ}
    [NeZero K] (f : α ≃ ZMod K) (maskDist : PMF (Fin N → ZMod 2))
    (hlt : 2 ^ N < K ^ M) :
    ¬ (sharedNotCircuitEncScheme (M := M) f maskDist).PerfectlySecret := by
  intro hps
  have hshannon :=
    EncScheme.perfectlySecret_keySpace_ge (sharedNotCircuitEncScheme (M := M) f maskDist) hps
  have hMcard : Nat.card (Fin M → α) = K ^ M := by
    have : Fintype α := Fintype.ofEquiv (ZMod K) f.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_congr f, ZMod.card,
      Fintype.card_fin]
  have hKcard : Nat.card (Fin N → ZMod 2) = 2 ^ N := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hMcard, hKcard] at hshannon
  omega

/-- `Cslib` encryption scheme modeling **independent uniform per-character secret `NOT`-gate
circuit masks** `mask : Fin M → Fin N → ZMod 2` with randomized public reference keys
`R ← uniformOfFintype (Fin M → Fin N → ZMod 2)` and 0-indexed modular shifts. -/
noncomputable def perCharNotCircuitEncScheme {α : Type} {M N K : ℕ} (f : α ≃ ZMod K) :
    EncScheme (Fin M → α) (Fin M → Fin N → ZMod 2)
      ((Fin M → ZMod K) × (Fin M → Fin N → ZMod 2)) where
  gen := uniformOfFintype (Fin M → Fin N → ZMod 2)
  enc mask msg :=
    (uniformOfFintype (Fin M → Fin N → ZMod 2)).map fun R ↦
      (standardEncryptText f (fun k ↦ R k + mask k) msg, R)
  dec mask payload :=
    standardDecryptText f (fun k ↦ payload.2 k + mask k) payload.1
  correct mask _ msg payload hmem := by
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨R, _, rfl⟩ := hmem
    exact standardDecryptText_standardEncryptText f (fun k ↦ R k + mask k) msg

/-- Decomposition equivalence `(Fin N → ZMod 2) ≃ ZMod K × Fin q` when `2 ^ N = K * q`, whose
first projection is `(standardBinaryValue x : ZMod K)`. -/
private noncomputable def bitVecDivEquiv {N K q : ℕ} [NeZero K] (hq : 2 ^ N = K * q) :
    (Fin N → ZMod 2) ≃ ZMod K × Fin q :=
  Equiv.ofBijective
    (fun x ↦
      ((standardBinaryValue x : ZMod K),
        ⟨standardBinaryValue x / K, by
          have hlt := standardBinaryValue_lt x
          rw [hq] at hlt
          exact Nat.div_lt_of_lt_mul hlt⟩)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : (standardBinaryValue x : ZMod K) = (standardBinaryValue y : ZMod K) :=
        congrArg Prod.fst hxy
      have hmod : standardBinaryValue x % K = standardBinaryValue y % K := by
        have hv := congrArg ZMod.val h1
        simpa [ZMod.val_natCast] using hv
      have hdiv : standardBinaryValue x / K = standardBinaryValue y / K :=
        congrArg (fun p ↦ p.2.val) hxy
      have hval : standardBinaryValue x = standardBinaryValue y := by
        rw [← Nat.div_add_mod (standardBinaryValue x) K,
          ← Nat.div_add_mod (standardBinaryValue y) K, hdiv, hmod]
      exact standardBinaryValue_injective N hval
    · simp [hq]

/-- Marginalizing `uniformOfFintype (A × B)` onto the first component yields
`uniformOfFintype A`. -/
private lemma uniformOfFintype_map_fst {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] :
    (uniformOfFintype (A × B)).map Prod.fst = uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, uniformOfFintype_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.sum_prod_type]
  have hsum :
      ∑ x : A, ∑ _y : B, (if a = x then ((Fintype.card (A × B) : ENNReal))⁻¹ else 0) =
        (Fintype.card B : ENNReal) *
          ((Fintype.card A : ENNReal) * (Fintype.card B : ENNReal))⁻¹ := by
    rw [Finset.sum_eq_single a]
    · simp [Fintype.card_prod]
    · intro x _ hxa
      simp [Ne.symm hxa]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsum]
  have hA0 : (Fintype.card A : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB0 : (Fintype.card B : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAtop : (Fintype.card A : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hBtop : (Fintype.card B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAtop), mul_left_comm,
    ENNReal.mul_inv_cancel hB0 hBtop, mul_one]

/-- Pushing uniform `mask` through 0-indexed shift encryption with fixed `R` and `msg` yields the
uniform ciphertext distribution on `Fin M → ZMod K` whenever `K ∣ 2 ^ N`. -/
private lemma perChar_inner_ciphertextDist {α : Type} {M N K : ℕ} [NeZero K]
    (hdiv : K ∣ 2 ^ N) (f : α ≃ ZMod K)
    (R : Fin M → Fin N → ZMod 2) (msg : Fin M → α) :
    (uniformOfFintype (Fin M → Fin N → ZMod 2)).map
        (fun mask ↦ standardEncryptText f (fun k ↦ R k + mask k) msg) =
      uniformOfFintype (Fin M → ZMod K) := by
  obtain ⟨q, hq⟩ := hdiv
  have hqpos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    exact absurd hq (Nat.ne_of_gt (Nat.two_pow_pos N))
  have : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
  let eShift : (Fin M → Fin N → ZMod 2) ≃ (Fin M → Fin N → ZMod 2) :=
    Equiv.piCongrRight fun k ↦ Equiv.addLeft (R k)
  let eDiv : (Fin M → Fin N → ZMod 2) ≃ (Fin M → ZMod K) × (Fin M → Fin q) :=
    { toFun := fun G ↦
        (fun k ↦ (bitVecDivEquiv hq (G k)).1, fun k ↦ (bitVecDivEquiv hq (G k)).2)
      invFun := fun p k ↦ (bitVecDivEquiv hq).symm (p.1 k, p.2 k)
      left_inv := fun G ↦ funext fun k ↦ (bitVecDivEquiv hq).symm_apply_apply (G k)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (funext fun k ↦ congrArg Prod.fst ((bitVecDivEquiv hq).apply_symm_apply (a k, b k)))
        (funext fun k ↦ congrArg Prod.snd ((bitVecDivEquiv hq).apply_symm_apply (a k, b k))) }
  let eAdd : (Fin M → ZMod K) × (Fin M → Fin q) ≃ (Fin M → ZMod K) × (Fin M → Fin q) :=
    Equiv.prodCongr (Equiv.addLeft (fun k ↦ f (msg k))) (Equiv.refl _)
  let eAll : (Fin M → Fin N → ZMod 2) ≃ (Fin M → ZMod K) × (Fin M → Fin q) :=
    (eShift.trans eDiv).trans eAdd
  have hcomp :
      (fun mask : Fin M → Fin N → ZMod 2 ↦ standardEncryptText f (fun k ↦ R k + mask k) msg) =
        Prod.fst ∘ eAll := by
    funext mask
    ext k
    simp [eAll, eAdd, eDiv, eShift, bitVecDivEquiv, standardEncryptChar_eq]
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv, uniformOfFintype_map_fst]

/-- Exact uniform ciphertext distribution of `perCharNotCircuitEncScheme` whenever `K ∣ 2 ^ N`
(e.g., ASCII `K = 128 = 2 ^ 7` or byte-level UTF-8 `K = 256 = 2 ^ 8` with `N ≥ 8`). -/
theorem perCharNotCircuitEncScheme_ciphertextDist {α : Type} {M N K : ℕ} [NeZero K]
    (hdiv : K ∣ 2 ^ N) (f : α ≃ ZMod K) (msg : Fin M → α) :
    (perCharNotCircuitEncScheme (M := M) (N := N) f).ciphertextDist msg =
      uniformOfFintype ((Fin M → ZMod K) × (Fin M → Fin N → ZMod 2)) := by
  change (uniformOfFintype (Fin M → Fin N → ZMod 2)).bind
      (fun mask ↦ (uniformOfFintype (Fin M → Fin N → ZMod 2)).bind
        (fun R ↦ PMF.pure (standardEncryptText f (fun k ↦ R k + mask k) msg, R))) = _
  rw [PMF.bind_comm]
  have hinner :
      (fun R : Fin M → Fin N → ZMod 2 ↦
        (uniformOfFintype (Fin M → Fin N → ZMod 2)).bind fun mask ↦
          PMF.pure (standardEncryptText f (fun k ↦ R k + mask k) msg, R)) =
      (fun R : Fin M → Fin N → ZMod 2 ↦
        (uniformOfFintype (Fin M → ZMod K)).map fun ct ↦ (ct, R)) := by
    funext R
    have hmap :
        (uniformOfFintype (Fin M → Fin N → ZMod 2)).bind
            (fun mask ↦ PMF.pure (standardEncryptText f (fun k ↦ R k + mask k) msg, R)) =
          ((uniformOfFintype (Fin M → Fin N → ZMod 2)).map
            (fun mask ↦ standardEncryptText f (fun k ↦ R k + mask k) msg)).map
            (fun ct ↦ (ct, R)) := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, perChar_inner_ciphertextDist hdiv f R msg]
  rw [hinner]
  change (uniformOfFintype (Fin M → Fin N → ZMod 2)).bind
      (fun R ↦ (uniformOfFintype (Fin M → ZMod K)).bind fun ct ↦ PMF.pure (ct, R)) = _
  rw [PMF.bind_comm]
  exact uniformOfFintype_prod (Fin M → ZMod K) (Fin M → Fin N → ZMod 2)

/-- Positive perfect secrecy theorem: with 0-indexed `standardBinaryValue` shifts, `K ∣ 2 ^ N`,
and independent uniform secret per-character `NOT`-gate circuit masks, transmitting
`(ciphertext, referenceKeys)` achieves `Cslib`'s `PerfectlySecret`. -/
theorem perCharNotCircuitEncScheme_perfectlySecret {α : Type} {M N K : ℕ} [NeZero K]
    (hdiv : K ∣ 2 ^ N) (f : α ≃ ZMod K) :
    (perCharNotCircuitEncScheme (M := M) (N := N) f).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ ↦
    (perCharNotCircuitEncScheme_ciphertextDist hdiv f m₀).trans
      (perCharNotCircuitEncScheme_ciphertextDist hdiv f m₁).symm

/-! ### Password Complexity Classes (`main.tex:202-210`) & Concrete Non-Vacuity Witnesses -/

/-- Combining passwords that individually satisfy classes 1, 2, and 3 yields a password satisfying
the combined `IsMostSecurePassword` condition (`main.tex:207`). -/
theorem isMostSecurePassword_append {s₁ s₂ s₃ : List Char}
    (h₁ : IsClass1Password s₁) (h₂ : IsClass2Password s₂) (h₃ : IsClass3Password s₃) :
    IsMostSecurePassword (s₁ ++ s₂ ++ s₃) := by
  rw [isMostSecurePassword_iff]
  rw [isClass1Password_iff] at h₁ ⊢
  rw [isClass2Password_iff] at h₂ ⊢
  rw [isClass3Password_iff] at h₃ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hsp⟩ := h₁
    exact ⟨c, List.mem_append_left _ (List.mem_append_left _ hc), hsp⟩
  · obtain ⟨c, hc, hd⟩ := h₂
    exact ⟨c, List.mem_append_left _ (List.mem_append_right _ hc), hd⟩
  · obtain ⟨⟨c, hc, hu⟩, _⟩ := h₃
    exact ⟨c, List.mem_append_right _ hc, hu⟩
  · obtain ⟨_, ⟨c, hc, hl⟩⟩ := h₃
    exact ⟨c, List.mem_append_right _ hc, hl⟩

/-- Concrete non-degenerate password witness satisfying all three complexity classes
(`main.tex:204-207`). -/
theorem witness_mostSecurePassword :
    IsMostSecurePassword ['A', '1', '!', 'a'] := by
  rw [isMostSecurePassword_iff, isClass1Password_iff, isClass2Password_iff, isClass3Password_iff]
  refine ⟨⟨'!', by simp, ?_⟩, ⟨'1', by simp, by decide⟩,
    ⟨'A', by simp, by decide⟩, ⟨'a', by simp, by decide⟩⟩
  rw [isSpecialChar_iff]
  decide

/-- Concrete intended-domain witness on 8-bit ASCII encryption (`N = 8`, `K = 128`, `M = 4`):
demonstrates simultaneous inhabitation of round-trip reversibility, Eq. (1) parity leakage,
shared-circuit Shannon impossibility (`2 ^ 8 < 128 ^ 4`), and per-character perfect secrecy
(`128 ∣ 2 ^ 8`). -/
theorem witness_ascii_8bit_summary :
    (∀ (C : List (Fin 8)) (G : Fin 4 → Fin 8 → ZMod 2) (msg : Fin 4 → ZMod 128),
      decryptWithCircuit (notCircuitEquiv C) (Equiv.refl (ZMod 128))
        (encryptWithCircuit (notCircuitEquiv C) (Equiv.refl (ZMod 128)) G msg) = msg) ∧
    (¬ (ganShiftEncScheme (M := 4) (N := 8) (Equiv.refl (ZMod 128))
        (uniformOfFintype _)).PerfectlySecret) ∧
    (¬ (sharedNotCircuitEncScheme (M := 4) (N := 8) (Equiv.refl (ZMod 128))
        (uniformOfFintype _)).PerfectlySecret) ∧
    ((perCharNotCircuitEncScheme (M := 4) (N := 8)
        (Equiv.refl (ZMod 128))).PerfectlySecret) := by
  refine ⟨fun C G msg ↦ decryptWithNotCircuit_encryptWithNotCircuit C _ G msg, ?_, ?_, ?_⟩
  · exact ganShiftEncScheme_not_perfectlySecret_of_even ⟨64, by norm_num⟩ (by norm_num)
      (by norm_num) (Equiv.refl (ZMod 128)) _
  · exact sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt (Equiv.refl (ZMod 128)) _
      (by norm_num)
  · exact perCharNotCircuitEncScheme_perfectlySecret ⟨2, by norm_num⟩ (Equiv.refl (ZMod 128))

end Papers.arxiv_2504_07140
