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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Core Definitions for GAN-Based Text Mail Encryption (`arXiv:2504.07140`)

Defines the mathematical objects introduced in Sections II and III of Alexej Schelle,
*"Secure Text Mail Encryption with Generative Adversarial Networks"* (`arXiv:2504.07140`,
`main.tex`), together with their abstraction-preserving
semantic API lemmas:

## Main definitions

- `Papers.arxiv_2504_07140.binaryValue`: the 1-indexed binary-to-natural decoding
  $\sum_{j=1}^N a_j 2^j$ of an $N$-bit vector $G \in \mathbb{Z}_2^N$ (Eq. (1), `main.tex:89`).
- `Papers.arxiv_2504_07140.standardBinaryValue`: the 0-indexed binary decoding
  $\sum_{j=0}^{N-1} a_j 2^j$ used to analyze and repair the parity restriction of Eq. (1).
- `Papers.arxiv_2504_07140.complexKeyMap`: the map $m : \mathbb{Z}_2^N \times \mathbb{Z}_2^N \to
  \mathbb{C}$ encoding dynamic and reference key pairs (Eq. (1), `main.tex:88-92`).
- `Papers.arxiv_2504_07140.gateAnd`, `gateOr`, `gateNor`, `gateXor`, `gateNotPair`: the five
  logical gate operations tabulated in Table I (`main.tex:138-153`).
- `Papers.arxiv_2504_07140.wireNot`, `evalNotCircuit`, `notCircuitMask`, `notCircuitEquiv`:
  reversible $N$-bit circuits composed of $L$ logical NOT gates (`main.tex:96-99, 105-107, 184`).
- `Papers.arxiv_2504_07140.ganRelativeRef`, `ganOp`: the GAN circuit deviation operator
  $(G, R') = \mathrm{GAN}_c(G, R)$ (Eq. (4), `main.tex:107, 127-134`).
- `Papers.arxiv_2504_07140.encryptChar`, `decryptChar`, `encryptText`, `decryptText`,
  `encryptWithCircuit`, `decryptWithCircuit`: componentwise modular character and text encryption
  and decryption (Eqs. (2)–(3), `main.tex:115-134`), together with their 0-indexed counterparts
  `standardEncryptChar`, `standardDecryptChar`, `standardEncryptText`, `standardDecryptText`.
- `Papers.arxiv_2504_07140.IsSpecialChar`, `IsClass1Password`, `IsClass2Password`,
  `IsClass3Password`, `IsMostSecurePassword`: the three password complexity classes of Section III
  (`main.tex:202-210`).
-/

public section

namespace Papers.arxiv_2504_07140

/-- The 1-indexed binary sum $\sum_{j=1}^N a_j 2^j$ of an $N$-bit key vector
$a = [a_1, \dots, a_N] \in \mathbb{Z}_2^N$ appearing in Eq. (1) (`main.tex:89`). -/
def binaryValue {N : ℕ} (x : Fin N → ZMod 2) : ℕ :=
  ∑ j : Fin N, (x j).val * 2 ^ (j.val + 1)

/-- The standard 0-indexed binary value $\sum_{j=0}^{N-1} a_j 2^j$ of an $N$-bit vector
$a \in \mathbb{Z}_2^N$, spanning `{0, ..., 2 ^ N - 1}` without the factor-of-2 shift of Eq. (1). -/
def standardBinaryValue {N : ℕ} (x : Fin N → ZMod 2) : ℕ :=
  ∑ j : Fin N, (x j).val * 2 ^ j.val

/-- The 1-indexed Eq. (1) sum equals twice the standard 0-indexed binary value. -/
theorem binaryValue_eq_two_mul {N : ℕ} (x : Fin N → ZMod 2) :
    binaryValue x = 2 * standardBinaryValue x := by
  unfold binaryValue standardBinaryValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ']
  ring

/-- The 0-indexed binary value of the unique empty bit vector is `0`. -/
@[simp]
theorem standardBinaryValue_finZero (x : Fin 0 → ZMod 2) :
    standardBinaryValue x = 0 := by
  simp [standardBinaryValue]

/-- Recursive decomposition of `standardBinaryValue` by splitting off coordinate `0`. -/
theorem standardBinaryValue_succ {N : ℕ} (x : Fin (N + 1) → ZMod 2) :
    standardBinaryValue x = (x 0).val + 2 * standardBinaryValue (fun j : Fin N ↦ x j.succ) := by
  unfold standardBinaryValue
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ']
  ring

/-- The 0-indexed binary value of the zero vector is `0`. -/
@[simp]
theorem standardBinaryValue_zero (N : ℕ) :
    standardBinaryValue (0 : Fin N → ZMod 2) = 0 := by
  simp [standardBinaryValue]

/-- The 1-indexed binary value of the zero vector is `0`. -/
@[simp]
theorem binaryValue_zero (N : ℕ) :
    binaryValue (0 : Fin N → ZMod 2) = 0 := by
  rw [binaryValue_eq_two_mul, standardBinaryValue_zero, mul_zero]

/-- The complex-valued key encoding $m(G, R) = \sum_{j=1}^N a_j 2^j + i \sum_{j=1}^N b_j 2^j$
from Eq. (1) (`main.tex:88-92`). -/
def complexKeyMap {N : ℕ} (G R : Fin N → ZMod 2) : ℂ :=
  (binaryValue G : ℂ) + Complex.I * (binaryValue R : ℂ)

/-- Real part of `complexKeyMap G R` equals `binaryValue G`. -/
@[simp]
theorem complexKeyMap_re {N : ℕ} (G R : Fin N → ZMod 2) :
    (complexKeyMap G R).re = (binaryValue G : ℝ) := by
  simp [complexKeyMap]

/-- Imaginary part of `complexKeyMap G R` equals `binaryValue R`. -/
@[simp]
theorem complexKeyMap_im {N : ℕ} (G R : Fin N → ZMod 2) :
    (complexKeyMap G R).im = (binaryValue R : ℝ) := by
  simp [complexKeyMap]

/-- Binary logical `AND` gate on $\mathbb{Z}_2 \times \mathbb{Z}_2 \to \mathbb{Z}_2$
(Table I, `main.tex:142-147`). -/
def gateAnd (a b : ZMod 2) : ZMod 2 :=
  a * b

/-- Binary logical `OR` gate on $\mathbb{Z}_2 \times \mathbb{Z}_2 \to \mathbb{Z}_2$
(Table I, `main.tex:142-147`). -/
def gateOr (a b : ZMod 2) : ZMod 2 :=
  a + b + a * b

/-- Binary logical `NOR` gate on $\mathbb{Z}_2 \times \mathbb{Z}_2 \to \mathbb{Z}_2$
(Table I, `main.tex:142-147`). -/
def gateNor (a b : ZMod 2) : ZMod 2 :=
  1 + a + b + a * b

/-- Binary logical `XOR` gate on $\mathbb{Z}_2 \times \mathbb{Z}_2 \to \mathbb{Z}_2$
(Table I, `main.tex:142-147`). -/
def gateXor (a b : ZMod 2) : ZMod 2 :=
  a + b

/-- Pairwise logical `NOT` gate on $\mathbb{Z}_2 \times \mathbb{Z}_2 \to \mathbb{Z}_2 \times
\mathbb{Z}_2$ (Table I, `main.tex:142-147`). -/
def gateNotPair (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 + 1, p.2 + 1)

/-- Algebraic formula for `gateAnd` on $\mathbb{Z}_2$. -/
theorem gateAnd_eq_mul (a b : ZMod 2) : gateAnd a b = a * b := by
  rfl

/-- Algebraic formula for `gateOr` on $\mathbb{Z}_2$. -/
theorem gateOr_eq (a b : ZMod 2) : gateOr a b = a + b + a * b := by
  rfl

/-- Algebraic formula for `gateNor` on $\mathbb{Z}_2$. -/
theorem gateNor_eq (a b : ZMod 2) : gateNor a b = 1 + a + b + a * b := by
  rfl

/-- Algebraic formula for `gateXor` on $\mathbb{Z}_2$. -/
theorem gateXor_eq_add (a b : ZMod 2) : gateXor a b = a + b := by
  rfl

/-- Algebraic formula for `gateNotPair` on $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem gateNotPair_eq (p : ZMod 2 × ZMod 2) : gateNotPair p = (p.1 + 1, p.2 + 1) := by
  rfl

/-- Single logical `NOT` gate applied to wire `j` of an $N$-bit vector (`main.tex:98, 106`). -/
def wireNot {N : ℕ} (j : Fin N) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  x + Pi.single j 1

/-- Applying `wireNot j` flips coordinate `j`. -/
@[simp]
theorem wireNot_apply_same {N : ℕ} (j : Fin N) (x : Fin N → ZMod 2) :
    wireNot j x j = x j + 1 := by
  simp [wireNot]

/-- Applying `wireNot j` leaves every coordinate `i ≠ j` unchanged. -/
theorem wireNot_apply_of_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) (x : Fin N → ZMod 2) :
    wireNot j x i = x i := by
  simp [wireNot, Pi.single_eq_of_ne h]

/-- Evaluate a sequential circuit `C` of logical `NOT` gates on an $N$-bit vector
(`main.tex:105-107, 184`). -/
def evalNotCircuit {N : ℕ} (C : List (Fin N)) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  C.foldl (fun v j ↦ wireNot j v) x

/-- Net bit-flip mask of a `NOT`-gate circuit `C`: coordinate `i` is flipped iff `i` appears an
odd number of times in `C`. -/
def notCircuitMask {N : ℕ} (C : List (Fin N)) : Fin N → ZMod 2 :=
  fun i ↦ (C.count i : ZMod 2)

/-- Empty `NOT`-gate circuit acts as the identity. -/
@[simp]
theorem evalNotCircuit_nil {N : ℕ} (x : Fin N → ZMod 2) :
    evalNotCircuit ([] : List (Fin N)) x = x := by
  rfl

/-- Prepending a `NOT` gate on wire `j` applies `wireNot j` before the remaining circuit. -/
@[simp]
theorem evalNotCircuit_cons {N : ℕ} (j : Fin N) (C : List (Fin N)) (x : Fin N → ZMod 2) :
    evalNotCircuit (j :: C) x = evalNotCircuit C (wireNot j x) := by
  rfl

/-- The empty `NOT`-gate circuit has zero mask. -/
@[simp]
theorem notCircuitMask_nil {N : ℕ} :
    notCircuitMask ([] : List (Fin N)) = 0 := by
  ext i
  simp [notCircuitMask]

/-- Prepending wire `j` adds `Pi.single j 1` to the circuit mask. -/
@[simp]
theorem notCircuitMask_cons {N : ℕ} (j : Fin N) (C : List (Fin N)) :
    notCircuitMask (j :: C) = notCircuitMask C + Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h
    simp [notCircuitMask, Pi.single_eq_same]
  · simp [notCircuitMask, Ne.symm h]

/-- Coordinate evaluation of `notCircuitMask C` at wire `i`. -/
theorem notCircuitMask_apply {N : ℕ} (C : List (Fin N)) (i : Fin N) :
    notCircuitMask C i = (C.count i : ZMod 2) := by
  rfl

/-- Evaluating any `NOT`-gate circuit `C` adds its bit-flip mask modulo 2. -/
theorem evalNotCircuit_eq_add_mask {N : ℕ} (C : List (Fin N)) (x : Fin N → ZMod 2) :
    evalNotCircuit C x = x + notCircuitMask C := by
  induction C generalizing x with
  | nil => simp
  | cons j C ih =>
    rw [evalNotCircuit_cons, ih, wireNot, notCircuitMask_cons]
    ext i
    simp only [Pi.add_apply]
    ring

/-- Adding any vector in $\mathbb{Z}_2^N$ to itself yields zero. -/
theorem add_self_zmod2 {N : ℕ} (v : Fin N → ZMod 2) : v + v = 0 := by
  ext i
  change v i + v i = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    v i + v i = (2 : ZMod 2) * v i := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Every `NOT`-gate circuit is an involution on $\mathbb{Z}_2^N$. -/
theorem evalNotCircuit_involutive {N : ℕ} (C : List (Fin N)) :
    Function.Involutive (evalNotCircuit C) := by
  intro x
  rw [evalNotCircuit_eq_add_mask, evalNotCircuit_eq_add_mask, add_assoc, add_self_zmod2, add_zero]

/-- The bijective equivalence on $\mathbb{Z}_2^N$ realized by a `NOT`-gate circuit `C`
(`main.tex:97-99, 184`). -/
def notCircuitEquiv {N : ℕ} (C : List (Fin N)) : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2) :=
  (evalNotCircuit_involutive C).toPerm (evalNotCircuit C)

/-- Forward application of `notCircuitEquiv C` is `evalNotCircuit C`. -/
@[simp]
theorem notCircuitEquiv_apply {N : ℕ} (C : List (Fin N)) (x : Fin N → ZMod 2) :
    notCircuitEquiv C x = evalNotCircuit C x := by
  rfl

/-- Inverse application of `notCircuitEquiv C` is `evalNotCircuit C`. -/
@[simp]
theorem notCircuitEquiv_symm_apply {N : ℕ} (C : List (Fin N)) (x : Fin N → ZMod 2) :
    (notCircuitEquiv C).symm x = evalNotCircuit C x := by
  rfl

/-- The relative reference key / deviation vector $R' = C(G) + R \in \mathbb{Z}_2^N$ comparing the
circuit output $C(G)$ against a reference key $R$ (`main.tex:107, 127-131`). Zero deviation
`R' = 0` holds iff `C G = R`. -/
def ganRelativeRef {N : ℕ} (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (G R : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  circuit G + R

/-- Relative reference key vanishes if and only if the circuit output matches `R`. -/
@[simp]
theorem ganRelativeRef_eq_zero_iff {N : ℕ}
    (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2)) (G R : Fin N → ZMod 2) :
    ganRelativeRef circuit G R = 0 ↔ circuit G = R := by
  unfold ganRelativeRef
  constructor
  · intro h
    calc
      circuit G = circuit G + R + R := by rw [add_assoc, add_self_zmod2, add_zero]
      _ = 0 + R := by rw [h]
      _ = R := zero_add R
  · intro h
    rw [h, add_self_zmod2]

/-- Relative reference key against the zero reference vector equals `circuit G`. -/
@[simp]
theorem ganRelativeRef_zero_right {N : ℕ}
    (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2)) (G : Fin N → ZMod 2) :
    ganRelativeRef circuit G 0 = circuit G := by
  simp [ganRelativeRef]

/-- The GAN circuit operator $\mathrm{GAN}_c(G, R) = (G, R')$ from Eq. (4) (`main.tex:129-131`),
pairing the dynamic key $G$ with the relative reference key $R' = C(G) + R$. -/
def ganOp {N : ℕ} (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (p : (Fin N → ZMod 2) × (Fin N → ZMod 2)) :
    (Fin N → ZMod 2) × (Fin N → ZMod 2) :=
  (p.1, ganRelativeRef circuit p.1 p.2)

/-- First coordinate of `ganOp circuit (G, R)` is the dynamic key `G`. -/
@[simp]
theorem ganOp_fst {N : ℕ} (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (G R : Fin N → ZMod 2) :
    (ganOp circuit (G, R)).1 = G := by
  rfl

/-- Second coordinate of `ganOp circuit (G, R)` is `ganRelativeRef circuit G R`. -/
@[simp]
theorem ganOp_snd {N : ℕ} (circuit : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (G R : Fin N → ZMod 2) :
    (ganOp circuit (G, R)).2 = ganRelativeRef circuit G R := by
  rfl

/-- Character encryption $B_k = (f(A_k) + \mathrm{Re}[m(\mathrm{GAN}_c(G, R))]) \bmod K$ from
Eq. (2) (`main.tex:119-121`), represented in `ZMod K` for an alphabet bijection
`f : α ≃ ZMod K`. -/
def encryptChar {α : Type*} {N K : ℕ} (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) : ZMod K :=
  f a + (binaryValue G : ZMod K)

/-- Character decryption $A_k = f^{-1}((B_k - \mathrm{Re}[m(\mathrm{GAN}_c(G, R))]) \bmod K)$ from
Eq. (3) (`main.tex:124-126`). -/
def decryptChar {α : Type*} {N K : ℕ} (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (b : ZMod K) : α :=
  f.symm (b - (binaryValue G : ZMod K))

/-- Explicit additive formula for `encryptChar` in `ZMod K`. -/
theorem encryptChar_eq {α : Type*} {N K : ℕ} (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (a : α) :
    encryptChar f G a = f a + (binaryValue G : ZMod K) := by
  rfl

/-- Explicit subtractive formula for `decryptChar` in `ZMod K`. -/
theorem decryptChar_eq {α : Type*} {N K : ℕ} (f : α ≃ ZMod K) (G : Fin N → ZMod 2) (b : ZMod K) :
    decryptChar f G b = f.symm (b - (binaryValue G : ZMod K)) := by
  rfl

/-- Componentwise encryption of a length-$M$ text message using $M$ dynamic $N$-bit keys
(Eq. (2), `main.tex:115-121`). -/
def encryptText {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) : Fin M → ZMod K :=
  fun k ↦ encryptChar f (G k) (msg k)

/-- Componentwise decryption of a length-$M$ ciphertext using $M$ dynamic $N$-bit keys
(Eq. (3), `main.tex:115-126`). -/
def decryptText {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) : Fin M → α :=
  fun k ↦ decryptChar f (G k) (ct k)

/-- Coordinate evaluation of `encryptText`. -/
@[simp]
theorem encryptText_apply {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) (k : Fin M) :
    encryptText f G msg k = encryptChar f (G k) (msg k) := by
  rfl

/-- Coordinate evaluation of `decryptText`. -/
@[simp]
theorem decryptText_apply {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) (k : Fin M) :
    decryptText f G ct k = decryptChar f (G k) (ct k) := by
  rfl

/-- Sender-side text encryption paired with the $M$ public reference keys $R_k = e(G_k)$ generated
by a bijective circuit $e$ (`main.tex:72, 108, 155`). -/
def encryptWithCircuit {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    (Fin M → ZMod K) × (Fin M → (Fin N → ZMod 2)) :=
  (encryptText f G msg, fun k ↦ e (G k))

/-- Receiver-side text decryption recovering each dynamic key $G_k = e^{-1}(R_k)$ from the
transmitted reference keys $R_k$ via a bijective circuit $e$ (`main.tex:108, 156`). -/
def decryptWithCircuit {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (payload : (Fin M → ZMod K) × (Fin M → (Fin N → ZMod 2))) : Fin M → α :=
  decryptText f (fun k ↦ e.symm (payload.2 k)) payload.1

/-- First component of `encryptWithCircuit` is the encrypted ciphertext `encryptText f G msg`. -/
@[simp]
theorem encryptWithCircuit_fst {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    (encryptWithCircuit e f G msg).1 = encryptText f G msg := by
  rfl

/-- Second component of `encryptWithCircuit` is the transmitted reference-key sequence. -/
@[simp]
theorem encryptWithCircuit_snd {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) :
    (encryptWithCircuit e f G msg).2 = fun k ↦ e (G k) := by
  rfl

/-- Evaluation of `decryptWithCircuit` on a `(ct, R)` transmission pair. -/
theorem decryptWithCircuit_eq {α : Type*} {M N K : ℕ}
    (e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)) (f : α ≃ ZMod K)
    (ct : Fin M → ZMod K) (R : Fin M → (Fin N → ZMod 2)) :
    decryptWithCircuit e f (ct, R) = decryptText f (fun k ↦ e.symm (R k)) ct := by
  rfl

/-- Character encryption using the 0-indexed `standardBinaryValue` shift (`## Formalization Notes`:
eliminates the factor-of-2 parity bias of Eq. (1)). -/
def standardEncryptChar {α : Type*} {N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin N → ZMod 2) (a : α) : ZMod K :=
  f a + (standardBinaryValue G : ZMod K)

/-- Character decryption corresponding to `standardEncryptChar`. -/
def standardDecryptChar {α : Type*} {N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin N → ZMod 2) (b : ZMod K) : α :=
  f.symm (b - (standardBinaryValue G : ZMod K))

/-- Explicit additive formula for `standardEncryptChar`. -/
theorem standardEncryptChar_eq {α : Type*} {N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin N → ZMod 2) (a : α) :
    standardEncryptChar f G a = f a + (standardBinaryValue G : ZMod K) := by
  rfl

/-- Explicit subtractive formula for `standardDecryptChar`. -/
theorem standardDecryptChar_eq {α : Type*} {N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin N → ZMod 2) (b : ZMod K) :
    standardDecryptChar f G b = f.symm (b - (standardBinaryValue G : ZMod K)) := by
  rfl

/-- Componentwise text encryption using 0-indexed `standardBinaryValue` shifts. -/
def standardEncryptText {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) : Fin M → ZMod K :=
  fun k ↦ standardEncryptChar f (G k) (msg k)

/-- Componentwise text decryption corresponding to `standardEncryptText`. -/
def standardDecryptText {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) : Fin M → α :=
  fun k ↦ standardDecryptChar f (G k) (ct k)

/-- Coordinate evaluation of `standardEncryptText`. -/
@[simp]
theorem standardEncryptText_apply {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (msg : Fin M → α) (k : Fin M) :
    standardEncryptText f G msg k = standardEncryptChar f (G k) (msg k) := by
  rfl

/-- Coordinate evaluation of `standardDecryptText`. -/
@[simp]
theorem standardDecryptText_apply {α : Type*} {M N K : ℕ} (f : α ≃ ZMod K)
    (G : Fin M → (Fin N → ZMod 2)) (ct : Fin M → ZMod K) (k : Fin M) :
    standardDecryptText f G ct k = standardDecryptChar f (G k) (ct k) := by
  rfl

/-- A character is classified as a special (non-alphanumeric) character (`main.tex:202-206`). -/
def IsSpecialChar (c : Char) : Prop :=
  ¬ c.isAlphanum

/-- Characterization of `IsSpecialChar`. -/
theorem isSpecialChar_iff (c : Char) : IsSpecialChar c ↔ ¬ c.isAlphanum := by
  rfl

instance instDecidablePredIsSpecialChar : DecidablePred IsSpecialChar :=
  fun c ↦ decidable_of_iff (¬ c.isAlphanum) (isSpecialChar_iff c).symm

/-- Password complexity class 1: special-character recognition (`main.tex:205`). -/
def IsClass1Password (s : List Char) : Prop :=
  ∃ c ∈ s, IsSpecialChar c

/-- Characterization of `IsClass1Password`. -/
theorem isClass1Password_iff (s : List Char) :
    IsClass1Password s ↔ ∃ c ∈ s, IsSpecialChar c := by
  rfl

instance instDecidablePredIsClass1Password : DecidablePred IsClass1Password :=
  fun s ↦ decidable_of_iff (s.any fun c ↦ !c.isAlphanum) <| by
    rw [List.any_eq_true, isClass1Password_iff]
    simp [isSpecialChar_iff]

/-- Password complexity class 2: numeric-digit recognition (`main.tex:205`). -/
def IsClass2Password (s : List Char) : Prop :=
  ∃ c ∈ s, c.isDigit

/-- Characterization of `IsClass2Password`. -/
theorem isClass2Password_iff (s : List Char) :
    IsClass2Password s ↔ ∃ c ∈ s, c.isDigit := by
  rfl

instance instDecidablePredIsClass2Password : DecidablePred IsClass2Password :=
  fun s ↦ decidable_of_iff (s.any Char.isDigit) <| by
    rw [List.any_eq_true, isClass2Password_iff]

/-- Password complexity class 3: case-sensitive letter recognition requiring both uppercase and
lowercase letters (`main.tex:203, 206`). -/
def IsClass3Password (s : List Char) : Prop :=
  (∃ c ∈ s, c.isUpper) ∧ (∃ c ∈ s, c.isLower)

/-- Characterization of `IsClass3Password`. -/
theorem isClass3Password_iff (s : List Char) :
    IsClass3Password s ↔ (∃ c ∈ s, c.isUpper) ∧ (∃ c ∈ s, c.isLower) := by
  rfl

instance instDecidablePredIsClass3Password : DecidablePred IsClass3Password :=
  fun s ↦ decidable_of_iff (s.any Char.isUpper && s.any Char.isLower) <| by
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true, isClass3Password_iff]

/-- Combined complexity condition ("most secure passwords") satisfying classes 1, 2, and 3
simultaneously (`main.tex:207`). -/
def IsMostSecurePassword (s : List Char) : Prop :=
  IsClass1Password s ∧ IsClass2Password s ∧ IsClass3Password s

/-- Characterization of `IsMostSecurePassword`. -/
theorem isMostSecurePassword_iff (s : List Char) :
    IsMostSecurePassword s ↔ IsClass1Password s ∧ IsClass2Password s ∧ IsClass3Password s := by
  rfl

instance instDecidablePredIsMostSecurePassword : DecidablePred IsMostSecurePassword :=
  fun s ↦ decidable_of_iff (IsClass1Password s ∧ IsClass2Password s ∧ IsClass3Password s)
    (isMostSecurePassword_iff s).symm

end Papers.arxiv_2504_07140
