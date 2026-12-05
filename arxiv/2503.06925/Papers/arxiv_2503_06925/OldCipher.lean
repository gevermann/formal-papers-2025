module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Makwana, Anupama Panigrahi, Saibal K.
   Pal, "Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher
   for Color Image Encryption: Bio-SNOW", arXiv:2503.06925, https://arxiv.org/abs/2503.06925.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Al-Husainy et al. DNA-Based Cipher, Avalanche Analysis, and Improved Cipher

Formalization of Sections 3.1, 3.2, and 3.4 of Makwana, Panigrahi, and Pal,
*"Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher for Color
Image Encryption: Bio-SNOW"* (`arXiv:2503.06925`), proved under standard Lean axioms:

* **Section 3.1 (`main.tex:124–180`)**: Block representation `SBlock N` ($N \times N$ binary
  matrices over $\mathbb{F}_2$, with paper configuration $N = 8n$), secret keys
  `OldKey N` ($K = (RV, CV, MV)$ of $3N = 24n$ bits), the substitution phase
  (`substituteBlock`), the sequential transposition stage (`transposeStage`, Algorithm 1,
  `main.tex:152–163`), the cyclic-shift sequence-update schedule
  (`keyUpdateStep` / `roundKey`, Algorithm 2, `main.tex:229–249`), multi-block encryption and
  decryption, and `Cslib.Crypto.Cipher.Correct` instantiation (`oldSymmetricCipher`).
* **Section 3.2 (`main.tex:182–200`)**: Normalized Hamming-distance avalanche effect
  (`avalancheEffect`, Equation `\eqref{eq:avalanche}`, using Mathlib's `hammingDist`), exact
  1-bit mutator-flip Hamming distance $(T - 1)(2N - 2)$ (giving avalanche $< 7/32 = 21.875\%$ for
  $N = 8$), Block-0 row/column 1-bit flip sparsity ($\le 2N - 1$ changed bits), $N = 8$
  key-schedule nilpotency ($s^{(t)} = 0$ for $t \ge 4$, $(r^{(t)}, c^{(t)}) = (mv, mv)$ for
  $t \ge 5$), and zero avalanche under global complement flips.
* **Section 3.4 (`main.tex:262–328`)**: The proposed diagonal mutator XOR
  ($q'_{ii} = q_{ii} \oplus mv_i$, `main.tex:271`), the improved encryption algorithm
  (`improvedEncryptBlock`, Algorithm 3, `main.tex:285–324`) parameterized over the Amino Acid
  S-Box, proof that Algorithm 3's `cv_k == rv_k` condition yields the same transposition
  permutation as Algorithm 1 via mask-complement invariance, decryption correctness for any
  bijective S-Box (`improvedSymmetricCipher_correct`), and formal proof that the diagonal mutator
  XOR breaks Equation `\eqref{rici}` and Block-0 mutator invariance.
-/

public section

namespace Papers.arxiv_2503_06925

open Cslib.Crypto

/-! ### Helper arithmetic over `ZMod 2` -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_add_cancel_right (x y : ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma zmod2_ne_one_iff (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by
  revert x; decide

private lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

/-! ### Section 3.1: Specifications of the Al-Husainy et al. DNA-Based Cipher -/

/-- An `N × N` binary plaintext or ciphertext block (`SBlock`, Section 3.1, `main.tex:127`),
where the paper sets `N = 8 * n`. -/
abbrev SBlock (N : ℕ) : Type := Matrix (Fin N) (Fin N) (ZMod 2)

/-- Secret key `K = (RV, CV, MV)` of the Al-Husainy et al. DNA-based cipher
(Section 3.1, `main.tex:130–131`), consisting of `N`-bit row, column, and mutator vectors. -/
@[ext]
structure OldKey (N : ℕ) where
  /-- Row vector `RV = (r₁, …, r_N)`. -/
  rv : Fin N → ZMod 2
  /-- Column vector `CV = (c₁, …, c_N)`. -/
  cv : Fin N → ZMod 2
  /-- Mutator vector `MV = (mv₁, …, mv_N)`. -/
  mv : Fin N → ZMod 2
  deriving DecidableEq

/-- Equivalence between `OldKey N` and triples of `N`-bit vectors over `ZMod 2`. -/
def oldKeyEquiv (N : ℕ) :
    OldKey N ≃ (Fin N → ZMod 2) × (Fin N → ZMod 2) × (Fin N → ZMod 2) where
  toFun K := (K.rv, K.cv, K.mv)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOldKey (N : ℕ) : Fintype (OldKey N) :=
  Fintype.ofEquiv _ (oldKeyEquiv N).symm

/-- The total keyspace of `OldKey N` has cardinality `2 ^ (3 * N)`
(Section 3.1, `main.tex:131`, and Section 3.3.1, `main.tex:203`). -/
theorem card_oldKey (N : ℕ) : Fintype.card (OldKey N) = 2 ^ (3 * N) := by
  rw [Fintype.card_congr (oldKeyEquiv N)]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- For block dimension `N = 8 * n`, the keyspace has size `2 ^ (24 * n)`
(Section 3.1, `main.tex:131`). -/
theorem card_oldKey_eight_mul (n : ℕ) : Fintype.card (OldKey (8 * n)) = 2 ^ (24 * n) := by
  rw [card_oldKey]
  congr 1
  omega

/-- Substitution phase of the Al-Husainy et al. cipher (`main.tex:139`, `main.tex:221`,
`main.tex:303`): each entry `(i, j)` is XORed with `rv i` and `cv j`. -/
def substituteBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) : SBlock N :=
  Matrix.of fun i j ↦ p i j + rv i + cv j

/-- Entrywise characterization of `substituteBlock`. -/
theorem substituteBlock_apply {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (i j : Fin N) :
    substituteBlock rv cv p i j = p i j + rv i + cv j := by
  rfl

/-- The substitution phase is an involution. -/
@[simp]
theorem substituteBlock_substituteBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    substituteBlock rv cv (substituteBlock rv cv p) = p := by
  ext i j
  simp only [substituteBlock_apply]
  have hr : rv i + rv i = 0 := zmod2_add_self (rv i)
  have hc : cv j + cv j = 0 := zmod2_add_self (cv j)
  calc
    p i j + rv i + cv j + rv i + cv j
        = p i j + (rv i + rv i) + (cv j + cv j) := by ring
    _ = p i j := by rw [hr, hc, add_zero, add_zero]

/-- Interchanging the `i`-th row and `i`-th column of an `N × N` block
(Algorithm 1, `main.tex:158`). -/
def swapRowCol {N : ℕ} (i : Fin N) (M : SBlock N) : SBlock N :=
  Matrix.of fun a b ↦ if a = i ∨ b = i then M b a else M a b

/-- Entrywise characterization of `swapRowCol`. -/
theorem swapRowCol_apply {N : ℕ} (i : Fin N) (M : SBlock N) (a b : Fin N) :
    swapRowCol i M a b = if a = i ∨ b = i then M b a else M a b := by
  rfl

/-- Prefix execution of Algorithm 1 (`\label{alg:transposition}`, `main.tex:152–163`) for loop
indices `0, …, k - 1`. -/
def transposeLoop {N : ℕ} (d : Fin N → ZMod 2) :
    (k : ℕ) → k ≤ N → SBlock N → SBlock N
  | 0, _, M => M
  | k + 1, hk, M =>
      let i : Fin N := ⟨k, hk⟩
      let prev := transposeLoop d k (Nat.le_of_succ_le hk) M
      if d i = 1 then swapRowCol i prev else prev

/-- Transposition phase governed by Algorithm 1 (`\label{alg:transposition}`,
`main.tex:152–163`): for each `i` with `d i = 1`, interchange row `i` and column `i`. -/
def transposeStage {N : ℕ} (d : Fin N → ZMod 2) (M : SBlock N) : SBlock N :=
  transposeLoop d N le_rfl M

private theorem transposeLoop_apply {N : ℕ} (d : Fin N → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ N) (M : SBlock N) (a b : Fin N),
      transposeLoop d k hk M a b =
        if (if a.val < k then d a else 0) ≠ (if b.val < k then d b else 0)
        then M b a else M a b
  | 0, _, M, a, b => by simp [transposeLoop]
  | k + 1, hk, M, a, b => by
      have ih := transposeLoop_apply d k (Nat.le_of_succ_le hk) M
      set i : Fin N := ⟨k, hk⟩
      change (if d i = 1 then swapRowCol i (transposeLoop d k (Nat.le_of_succ_le hk) M)
        else transposeLoop d k (Nat.le_of_succ_le hk) M) a b = _
      by_cases hdi : d i = 1
      · simp only [hdi, ↓reduceIte, swapRowCol_apply]
        by_cases ha : a = i
        · subst ha
          by_cases hb : b = i
          · subst hb
            simp [ih i i]
          · have hbi : b.val ≠ i.val := fun h ↦ hb (Fin.ext h)
            have hlt_b : b.val < k + 1 ↔ b.val < k := by
              change b.val < i.val + 1 ↔ b.val < i.val
              omega
            have hi_not_lt : ¬(i.val < k) := by simp [i]
            have hi_lt : i.val < k + 1 := by simp [i]
            simp only [true_or, ↓reduceIte, ih b i, hi_not_lt, hi_lt, hdi, hlt_b]
            by_cases hact : (if b.val < k then d b else 0) = 1
            · rw [hact]; simp
            · have hact0 : (if b.val < k then d b else 0) = 0 :=
                (zmod2_ne_one_iff _).mp hact
              rw [hact0]; simp
        · by_cases hb : b = i
          · subst hb
            have hai : a.val ≠ i.val := fun h ↦ ha (Fin.ext h)
            have hlt_a : a.val < k + 1 ↔ a.val < k := by
              change a.val < i.val + 1 ↔ a.val < i.val
              omega
            have hi_not_lt : ¬(i.val < k) := by simp [i]
            have hi_lt : i.val < k + 1 := by simp [i]
            simp only [or_true, ↓reduceIte, ih i a, hi_not_lt, hi_lt, hdi, hlt_a]
            by_cases hact : (if a.val < k then d a else 0) = 1
            · rw [hact]; simp
            · have hact0 : (if a.val < k then d a else 0) = 0 :=
                (zmod2_ne_one_iff _).mp hact
              rw [hact0]; simp
          · have hai : a.val ≠ i.val := fun h ↦ ha (Fin.ext h)
            have hbi : b.val ≠ i.val := fun h ↦ hb (Fin.ext h)
            have hlt_a : a.val < k + 1 ↔ a.val < k := by
              change a.val < i.val + 1 ↔ a.val < i.val
              omega
            have hlt_b : b.val < k + 1 ↔ b.val < k := by
              change b.val < i.val + 1 ↔ b.val < i.val
              omega
            simp only [ha, hb, or_self, ↓reduceIte, ih a b, hlt_a, hlt_b]
      · have hdi0 : d i = 0 := (zmod2_ne_one_iff _).mp hdi
        simp only [hdi, ↓reduceIte, ih a b]
        have hstep : ∀ x : Fin N,
            (if x.val < k + 1 then d x else 0) = (if x.val < k then d x else 0) := by
          intro x
          by_cases hx : x = i
          · subst hx
            simp [i, hdi0]
          · have hxi : x.val ≠ i.val := fun h ↦ hx (Fin.ext h)
            have hlt : x.val < k + 1 ↔ x.val < k := by
              change x.val < i.val + 1 ↔ x.val < i.val
              omega
            simp [hlt]
        rw [hstep a, hstep b]

/-- Closed-form characterization of Algorithm 1 (`transposeStage`): after executing the loop
`for i = 1 to N`, entry `(a, b)` is transposed with `(b, a)` if and only if `d a ≠ d b`. -/
theorem transposeStage_apply {N : ℕ} (d : Fin N → ZMod 2) (M : SBlock N) (a b : Fin N) :
    transposeStage d M a b = if d a ≠ d b then M b a else M a b := by
  simpa [transposeStage, a.isLt, b.isLt] using transposeLoop_apply d N le_rfl M a b

/-- Diagonal entries are left invariant by Algorithm 1 (Section 3.3.1, `main.tex:209–212`). -/
@[simp]
theorem transposeStage_diag {N : ℕ} (d : Fin N → ZMod 2) (M : SBlock N) (i : Fin N) :
    transposeStage d M i i = M i i := by
  simp [transposeStage_apply]

/-- Algorithm 1 is an involution for every mask `d`. -/
@[simp]
theorem transposeStage_transposeStage {N : ℕ} (d : Fin N → ZMod 2) (M : SBlock N) :
    transposeStage d (transposeStage d M) = M := by
  ext a b
  by_cases h : d a ≠ d b
  · have h' : d b ≠ d a := Ne.symm h
    simp [transposeStage_apply, h, h']
  · simp [transposeStage_apply, h]

/-- Complementing every bit of the transposition mask leaves Algorithm 1 unchanged. In particular,
Algorithm 3's `cv_k == rv_k` swap condition computes the exact same permutation as Algorithm 1's
`r_i ⊕ c_i = 1` condition. -/
theorem transposeStage_add_const_one {N : ℕ} (d : Fin N → ZMod 2) (M : SBlock N) :
    transposeStage (fun i ↦ d i + 1) M = transposeStage d M := by
  ext a b
  have hiff : (d a + 1 ≠ d b + 1) ↔ (d a ≠ d b) := by
    constructor <;> intro h heq <;> apply h
    · rw [heq]
    · exact add_right_cancel heq
  simp [transposeStage_apply, hiff]

/-- Coordinate bijection on `Fin N × Fin N` induced by Algorithm 1 with mask `d`. -/
def transposeCoordEquiv {N : ℕ} (d : Fin N → ZMod 2) : Equiv.Perm (Fin N × Fin N) where
  toFun p := if d p.1 ≠ d p.2 then (p.2, p.1) else p
  invFun p := if d p.1 ≠ d p.2 then (p.2, p.1) else p
  left_inv p := by
    by_cases h : d p.1 ≠ d p.2
    · simp [h, Ne.symm h]
    · simp [h]
  right_inv p := by
    by_cases h : d p.1 ≠ d p.2
    · simp [h, Ne.symm h]
    · simp [h]

/-- Single-block encryption of the Al-Husainy et al. cipher (Section 3.1, `main.tex:137–163`):
substitution followed by Algorithm 1 transposition with mask `rv + cv`. -/
def encryptBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) : SBlock N :=
  transposeStage (rv + cv) (substituteBlock rv cv p)

/-- Single-block decryption of the Al-Husainy et al. cipher: Algorithm 1 transposition followed by
substitution. -/
def decryptBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (q : SBlock N) : SBlock N :=
  substituteBlock rv cv (transposeStage (rv + cv) q)

/-- Entrywise characterization of `encryptBlock`. -/
theorem encryptBlock_apply {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (a b : Fin N) :
    encryptBlock rv cv p a b =
      if rv a + cv a ≠ rv b + cv b then p b a + rv b + cv a else p a b + rv a + cv b := by
  simp [encryptBlock, transposeStage_apply, substituteBlock_apply]

/-- Single-block decryption inverts single-block encryption. -/
@[simp]
theorem decryptBlock_encryptBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    decryptBlock rv cv (encryptBlock rv cv p) = p := by
  simp [decryptBlock, encryptBlock]

/-- Single-block encryption inverts single-block decryption. -/
@[simp]
theorem encryptBlock_decryptBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (q : SBlock N) :
    encryptBlock rv cv (decryptBlock rv cv q) = q := by
  simp [decryptBlock, encryptBlock]

/-! ### Algorithm 2: Sequence Update / Key Generation Phase (`main.tex:229–249`) -/

/-- Cyclic left shift `ls` of an `N`-bit vector (Algorithm 2, `main.tex:236–239`):
`ls i = s (i + 1)` modulo `N`. -/
def leftCyclicShift {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun i ↦ s (i + 1)

/-- Cyclic right shift `rs` of an `N`-bit vector (Algorithm 2, `main.tex:240–243`):
`rs i = s (i - 1)` modulo `N`. -/
def rightCyclicShift {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun i ↦ s (i - 1)

/-- Entrywise formula for `leftCyclicShift`. -/
theorem leftCyclicShift_apply {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) (i : Fin N) :
    leftCyclicShift s i = s (i + 1) := by
  rfl

/-- Entrywise formula for `rightCyclicShift`. -/
theorem rightCyclicShift_apply {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) (i : Fin N) :
    rightCyclicShift s i = s (i - 1) := by
  rfl

/-- One step of the Sequence Update Algorithm (Algorithm 2, `main.tex:229–249`):
given `(r, c)` and mutator vector `mv`, sets `s = r + c`, `r' = ls + mv`, `c' = rs + mv`. -/
def keyUpdateStep {N : ℕ} [NeZero N] (mv : Fin N → ZMod 2)
    (rc : (Fin N → ZMod 2) × (Fin N → ZMod 2)) :
    (Fin N → ZMod 2) × (Fin N → ZMod 2) :=
  let s := rc.1 + rc.2
  (leftCyclicShift s + mv, rightCyclicShift s + mv)

/-- First component of `keyUpdateStep` (Equation `\eqref{mveqn}`, `main.tex:254`). -/
theorem keyUpdateStep_fst {N : ℕ} [NeZero N] (mv : Fin N → ZMod 2)
    (rc : (Fin N → ZMod 2) × (Fin N → ZMod 2)) :
    (keyUpdateStep mv rc).1 = leftCyclicShift (rc.1 + rc.2) + mv := by
  rfl

/-- Second component of `keyUpdateStep` (Equation `\eqref{mveqn}`, `main.tex:255`). -/
theorem keyUpdateStep_snd {N : ℕ} [NeZero N] (mv : Fin N → ZMod 2)
    (rc : (Fin N → ZMod 2) × (Fin N → ZMod 2)) :
    (keyUpdateStep mv rc).2 = rightCyclicShift (rc.1 + rc.2) + mv := by
  rfl

/-- The mutator vector cancels in the sum `r' + c'` after one update step:
`r' + c' = ls + rs` depends only on `r + c`, never on `mv`. -/
theorem keyUpdateStep_sum {N : ℕ} [NeZero N] (mv : Fin N → ZMod 2)
    (rc : (Fin N → ZMod 2) × (Fin N → ZMod 2)) :
    (keyUpdateStep mv rc).1 + (keyUpdateStep mv rc).2 =
      leftCyclicShift (rc.1 + rc.2) + rightCyclicShift (rc.1 + rc.2) := by
  ext i
  simp only [keyUpdateStep_fst, keyUpdateStep_snd, Pi.add_apply]
  have hmv : mv i + mv i = 0 := zmod2_add_self (mv i)
  calc
    leftCyclicShift (rc.1 + rc.2) i + mv i + (rightCyclicShift (rc.1 + rc.2) i + mv i)
        = leftCyclicShift (rc.1 + rc.2) i + rightCyclicShift (rc.1 + rc.2) i +
            (mv i + mv i) := by ring
    _ = leftCyclicShift (rc.1 + rc.2) i + rightCyclicShift (rc.1 + rc.2) i := by
          rw [hmv, add_zero]

/-- Round key `(rv^{(t)}, cv^{(t)})` allocated to SBlock `t` by iterating Algorithm 2 `t` times
from `(K.rv, K.cv)` (Section 3.1 item 3(c) and Algorithm 2, `main.tex:170–178`, `229–249`). -/
def roundKey {N : ℕ} [NeZero N] (K : OldKey N) (t : ℕ) :
    (Fin N → ZMod 2) × (Fin N → ZMod 2) :=
  (keyUpdateStep K.mv)^[t] (K.rv, K.cv)

/-- Round key at block `0` is the initial `(K.rv, K.cv)`. -/
@[simp]
theorem roundKey_zero {N : ℕ} [NeZero N] (K : OldKey N) :
    roundKey K 0 = (K.rv, K.cv) := by
  rfl

/-- Round key recurrence from block `t` to block `t + 1`. -/
@[simp]
theorem roundKey_succ {N : ℕ} [NeZero N] (K : OldKey N) (t : ℕ) :
    roundKey K (t + 1) = keyUpdateStep K.mv (roundKey K t) := by
  simp [roundKey, Function.iterate_succ_apply']

/-- The sum `rv^{(t+1)} + cv^{(t+1)}` evolves purely via `s ↦ ls + rs`, independently of `K.mv`. -/
theorem roundKey_sum_succ {N : ℕ} [NeZero N] (K : OldKey N) (t : ℕ) :
    (roundKey K (t + 1)).1 + (roundKey K (t + 1)).2 =
      leftCyclicShift ((roundKey K t).1 + (roundKey K t).2) +
        rightCyclicShift ((roundKey K t).1 + (roundKey K t).2) := by
  rw [roundKey_succ, keyUpdateStep_sum]

/-- For the paper's `N = 8` (24-bit key) configuration (`main.tex:301`, `341`), the key-schedule
sum operator `s ↦ ls + rs` over `ZMod 2` is nilpotent of index `4`: `rv^{(t)} + cv^{(t)} = 0` for
every block `t ≥ 4`. -/
theorem roundKey_sum_eq_zero_of_ge_four (K : OldKey 8) :
    ∀ {t : ℕ}, 4 ≤ t → (roundKey K t).1 + (roundKey K t).2 = 0 := by
  have hstep : ∀ s : Fin 8 → ZMod 2,
      (fun u : Fin 8 → ZMod 2 ↦ leftCyclicShift u + rightCyclicShift u)^[4] s = 0 := by
    intro s
    ext i
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Pi.add_apply,
      leftCyclicShift_apply, rightCyclicShift_apply, Pi.zero_apply]
    have h4 : i + 1 + 1 + 1 + 1 = i - 1 - 1 - 1 - 1 := by
      revert i; decide
    have h2 : i + 1 + 1 - 1 - 1 = i := by abel
    have h3 : i + 1 + 1 + 1 - 1 = i + 1 + 1 := by abel
    have h3' : i + 1 + 1 - 1 + 1 = i + 1 + 1 := by abel
    have h3'' : i + 1 - 1 + 1 + 1 = i + 1 + 1 := by abel
    have h3''' : i - 1 + 1 + 1 + 1 = i + 1 + 1 := by abel
    have hm3 : i - 1 - 1 - 1 + 1 = i - 1 - 1 := by abel
    have hm3' : i - 1 - 1 + 1 - 1 = i - 1 - 1 := by abel
    have hm3'' : i - 1 + 1 - 1 - 1 = i - 1 - 1 := by abel
    have hm3''' : i + 1 - 1 - 1 - 1 = i - 1 - 1 := by abel
    have h0a : i + 1 - 1 + 1 - 1 = i := by abel
    have h0b : i + 1 - 1 - 1 + 1 = i := by abel
    have h0c : i - 1 + 1 + 1 - 1 = i := by abel
    have h0d : i - 1 + 1 - 1 + 1 = i := by abel
    have h0e : i - 1 - 1 + 1 + 1 = i := by abel
    rw [h4, h2, h3, h3', h3'', h3''', hm3, hm3', hm3'', hm3''', h0a, h0b, h0c, h0d, h0e]
    have hchar : (2 : ZMod 2) = 0 := by decide
    have h4z : (4 : ZMod 2) = 0 := by decide
    have h6z : (6 : ZMod 2) = 0 := by decide
    calc
      s (i - 1 - 1 - 1 - 1) + s (i + 1 + 1) + (s (i + 1 + 1) + s i) +
          (s (i + 1 + 1) + s i + (s i + s (i - 1 - 1))) +
          (s (i + 1 + 1) + s i + (s i + s (i - 1 - 1)) +
            (s i + s (i - 1 - 1) + (s (i - 1 - 1) + s (i - 1 - 1 - 1 - 1))))
          = 2 * s (i - 1 - 1 - 1 - 1) + 4 * s (i + 1 + 1) + 6 * s i + 4 * s (i - 1 - 1) := by
            ring
      _ = 0 := by rw [hchar, h4z, h6z]; ring
  have hiter : ∀ t : ℕ, (roundKey K t).1 + (roundKey K t).2 =
      (fun u : Fin 8 → ZMod 2 ↦ leftCyclicShift u + rightCyclicShift u)^[t] (K.rv + K.cv) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [roundKey_sum_succ, ih, Function.iterate_succ_apply']
  intro t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  rw [hiter, add_comm, Function.iterate_add_apply, hstep]
  induction m with
  | zero => rfl
  | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm]
      ext i
      simp [leftCyclicShift_apply, rightCyclicShift_apply]

/-- For `N = 8` and every block `t ≥ 5`, Algorithm 2 outputs the constant round key
`(K.mv, K.mv)`, completely independent of `(K.rv, K.cv)`. -/
theorem roundKey_eq_mv_of_ge_five (K : OldKey 8) {t : ℕ} (ht : 5 ≤ t) :
    roundKey K t = (K.mv, K.mv) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hprev : (roundKey K (4 + m)).1 + (roundKey K (4 + m)).2 = 0 :=
    roundKey_sum_eq_zero_of_ge_four K (Nat.le_add_right 4 m)
  have hstep : 5 + m = (4 + m) + 1 := by omega
  rw [hstep, roundKey_succ]
  ext i
  · simp [keyUpdateStep_fst, hprev, leftCyclicShift_apply]
  · simp [keyUpdateStep_snd, hprev, rightCyclicShift_apply]

/-- Multi-block encryption of `T` plaintext blocks under key `K`
(Section 3.1, `main.tex:124–180`). -/
def encryptMulti {N T : ℕ} [NeZero N] (K : OldKey N) (P : Fin T → SBlock N) :
    Fin T → SBlock N :=
  fun t ↦
    let rc := roundKey K t.val
    encryptBlock rc.1 rc.2 (P t)

/-- Multi-block decryption of `T` ciphertext blocks under key `K`. -/
def decryptMulti {N T : ℕ} [NeZero N] (K : OldKey N) (C : Fin T → SBlock N) :
    Fin T → SBlock N :=
  fun t ↦
    let rc := roundKey K t.val
    decryptBlock rc.1 rc.2 (C t)

/-- Blockwise characterization of `encryptMulti`. -/
theorem encryptMulti_apply {N T : ℕ} [NeZero N] (K : OldKey N) (P : Fin T → SBlock N)
    (t : Fin T) :
    encryptMulti K P t = encryptBlock (roundKey K t.val).1 (roundKey K t.val).2 (P t) := by
  rfl

/-- Blockwise characterization of `decryptMulti`. -/
theorem decryptMulti_apply {N T : ℕ} [NeZero N] (K : OldKey N) (C : Fin T → SBlock N)
    (t : Fin T) :
    decryptMulti K C t = decryptBlock (roundKey K t.val).1 (roundKey K t.val).2 (C t) := by
  rfl

/-- Multi-block decryption inverts multi-block encryption. -/
@[simp]
theorem decryptMulti_encryptMulti {N T : ℕ} [NeZero N] (K : OldKey N) (P : Fin T → SBlock N) :
    decryptMulti K (encryptMulti K P) = P := by
  ext t i j
  simp [decryptMulti_apply, encryptMulti_apply]

/-- Multi-block encryption inverts multi-block decryption. -/
@[simp]
theorem encryptMulti_decryptMulti {N T : ℕ} [NeZero N] (K : OldKey N) (C : Fin T → SBlock N) :
    encryptMulti K (decryptMulti K C) = C := by
  ext t i j
  simp [decryptMulti_apply, encryptMulti_apply]

/-- The Al-Husainy et al. cipher packaged as a `Cslib.Crypto.Cipher` on `T` blocks of size
`N × N`. -/
def oldSymmetricCipher (N T : ℕ) [NeZero N] :
    Cipher (OldKey N) (Fin T → SBlock N) (Fin T → SBlock N) where
  encrypt K P := pure (encryptMulti K P)
  decrypt K C := some (decryptMulti K C)

/-- Decryption correctness (`Cslib.Crypto.Cipher.Correct`) of the Al-Husainy et al. cipher. -/
theorem oldSymmetricCipher_correct (N T : ℕ) [NeZero N] :
    (oldSymmetricCipher N T).Correct := by
  intro K P C hC
  have hEq : C = encryptMulti K P := by
    simpa [oldSymmetricCipher] using hC
  subst hEq
  simp [oldSymmetricCipher]

/-! ### Section 3.2: Avalanche Effect and Related-Key Vulnerabilities (`main.tex:182–200`) -/

/-- Flatten a `T`-block binary sequence into a single bit array indexed by
`Fin T × Fin N × Fin N`. -/
def flattenBlocks {N T : ℕ} (C : Fin T → SBlock N) : Fin T × Fin N × Fin N → ZMod 2 :=
  fun p ↦ C p.1 p.2.1 p.2.2

/-- Avalanche effect between two `T`-block ciphertexts (Equation `\eqref{eq:avalanche}`,
`main.tex:184`): the fraction of changed bits over total bits. -/
noncomputable def avalancheEffect {N T : ℕ} (C₁ C₂ : Fin T → SBlock N) : ℝ :=
  (hammingDist (flattenBlocks C₁) (flattenBlocks C₂) : ℝ) /
    (Fintype.card (Fin T × Fin N × Fin N) : ℝ)

/-- The avalanche effect is always nonnegative. -/
theorem avalancheEffect_nonneg {N T : ℕ} (C₁ C₂ : Fin T → SBlock N) :
    0 ≤ avalancheEffect C₁ C₂ := by
  unfold avalancheEffect
  positivity

/-- The avalanche effect never exceeds `1`. -/
theorem avalancheEffect_le_one {N T : ℕ} (C₁ C₂ : Fin T → SBlock N) :
    avalancheEffect C₁ C₂ ≤ 1 := by
  unfold avalancheEffect
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- Identical ciphertexts have zero avalanche effect. -/
@[simp]
theorem avalancheEffect_self {N T : ℕ} (C : Fin T → SBlock N) :
    avalancheEffect C C = 0 := by
  simp [avalancheEffect]

/-- Flip a single bit at coordinate `k` of an `N`-bit vector. -/
def flipBit {N : ℕ} (k : Fin N) (v : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  Function.update v k (v k + 1)

/-- Flip a single bit at coordinate `k` of the mutator vector `mv`. -/
def flipMutatorBit {N : ℕ} (k : Fin N) (K : OldKey N) : OldKey N :=
  ⟨K.rv, K.cv, flipBit k K.mv⟩

/-- Flip a single bit at coordinate `k` of the row vector `rv`. -/
def flipRowBit {N : ℕ} (k : Fin N) (K : OldKey N) : OldKey N :=
  ⟨flipBit k K.rv, K.cv, K.mv⟩

private lemma flipBit_apply {N : ℕ} (k i : Fin N) (v : Fin N → ZMod 2) :
    flipBit k v i = if i = k then v k + 1 else v i := by
  simp [flipBit, Function.update]

private lemma roundKey_flipMutatorBit_sum {N : ℕ} [NeZero N] (k : Fin N) (K : OldKey N) (t : ℕ) :
    (roundKey (flipMutatorBit k K) t).1 + (roundKey (flipMutatorBit k K) t).2 =
      (roundKey K t).1 + (roundKey K t).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [roundKey_sum_succ, roundKey_sum_succ, ih]

private lemma roundKey_flipMutatorBit_succ {N : ℕ} [NeZero N] (k : Fin N) (K : OldKey N) (t : ℕ) :
    roundKey (flipMutatorBit k K) (t + 1) =
      (flipBit k (roundKey K (t + 1)).1, flipBit k (roundKey K (t + 1)).2) := by
  have hsum := roundKey_flipMutatorBit_sum k K t
  rw [roundKey_succ, roundKey_succ]
  ext i
  · simp only [keyUpdateStep_fst, Pi.add_apply]
    rw [hsum]
    simp only [flipMutatorBit, flipBit_apply]
    by_cases hi : i = k
    · subst hi; simp [add_assoc]
    · simp [hi]
  · simp only [keyUpdateStep_snd, Pi.add_apply]
    rw [hsum]
    simp only [flipMutatorBit, flipBit_apply]
    by_cases hi : i = k
    · subst hi; simp [add_assoc]
    · simp [hi]

private lemma hammingDist_block_flipBoth {N : ℕ} (k : Fin N) (rv cv : Fin N → ZMod 2)
    (p : SBlock N) :
    hammingDist
      (fun q : Fin N × Fin N ↦ encryptBlock (flipBit k rv) (flipBit k cv) p q.1 q.2)
      (fun q : Fin N × Fin N ↦ encryptBlock rv cv p q.1 q.2) = 2 * N - 2 := by
  have hmask : flipBit k rv + flipBit k cv = rv + cv := by
    ext i
    simp only [Pi.add_apply, flipBit_apply]
    split_ifs with hi
    · subst hi
      calc
        rv i + 1 + (cv i + 1) = rv i + cv i + (1 + 1) := by ring
        _ = rv i + cv i := by rw [zmod2_add_self, add_zero]
    · rfl
  have hsub :
      (fun q : Fin N × Fin N ↦ encryptBlock (flipBit k rv) (flipBit k cv) p q.1 q.2) =
      (fun q : Fin N × Fin N ↦ substituteBlock (flipBit k rv) (flipBit k cv) p q.1 q.2) ∘
        transposeCoordEquiv (rv + cv) := by
    ext ⟨a, b⟩
    simp only [encryptBlock, hmask, transposeStage_apply, Function.comp_apply,
      transposeCoordEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have hsub₀ :
      (fun q : Fin N × Fin N ↦ encryptBlock rv cv p q.1 q.2) =
      (fun q : Fin N × Fin N ↦ substituteBlock rv cv p q.1 q.2) ∘
        transposeCoordEquiv (rv + cv) := by
    ext ⟨a, b⟩
    simp only [encryptBlock, transposeStage_apply, Function.comp_apply,
      transposeCoordEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hsub, hsub₀, Equiv.hammingDist_comp]
  have hdiff : ∀ q : Fin N × Fin N,
      (substituteBlock (flipBit k rv) (flipBit k cv) p q.1 q.2 ≠
        substituteBlock rv cv p q.1 q.2) ↔
      ((q.1 = k ∧ q.2 ≠ k) ∨ (q.1 ≠ k ∧ q.2 = k)) := by
    intro ⟨a, b⟩
    simp only [substituteBlock_apply, flipBit_apply]
    by_cases ha : a = k
    · by_cases hb : b = k
      · rw [ha, hb]
        have h2 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
        have heq : p k k + (rv k + 1) + (cv k + 1) = p k k + rv k + cv k := by
          calc
            p k k + (rv k + 1) + (cv k + 1) = p k k + rv k + cv k + (1 + 1) := by ring
            _ = p k k + rv k + cv k := by rw [h2, add_zero]
        simp [heq]
      · rw [ha]
        simp only [↓reduceIte, hb, true_and, ne_eq, not_true_eq_false, false_and, or_false,
          not_false_eq_true, iff_true]
        intro h
        have h1 : (1 : ZMod 2) = 0 := by
          have h' : p k b + rv k + cv b + 1 = p k b + rv k + cv b + 0 := by
            calc
              p k b + rv k + cv b + 1 = p k b + (rv k + 1) + cv b := by ring
              _ = p k b + rv k + cv b + 0 := by rw [h, add_zero]
          exact add_left_cancel h'
        exact one_ne_zero h1
    · by_cases hb : b = k
      · rw [hb]
        simp only [ha, ↓reduceIte, ne_eq, not_false_eq_true, and_true, false_and, or_true,
          iff_true]
        intro h
        have h1 : (1 : ZMod 2) = 0 := by
          have h' : p a k + rv a + cv k + 1 = p a k + rv a + cv k + 0 := by
            calc
              p a k + rv a + cv k + 1 = p a k + rv a + (cv k + 1) := by ring
              _ = p a k + rv a + cv k + 0 := by rw [h, add_zero]
          exact add_left_cancel h'
        exact one_ne_zero h1
      · simp [ha, hb]
  rw [hammingDist]
  have hfilt :
      Finset.filter (fun q : Fin N × Fin N ↦
        substituteBlock (flipBit k rv) (flipBit k cv) p q.1 q.2 ≠
          substituteBlock rv cv p q.1 q.2) Finset.univ =
      (Finset.filter (fun q : Fin N × Fin N ↦ q.1 = k ∧ q.2 ≠ k) Finset.univ) ∪
        (Finset.filter (fun q : Fin N × Fin N ↦ q.1 ≠ k ∧ q.2 = k) Finset.univ) := by
    ext q
    simp [hdiff]
  rw [hfilt, Finset.card_union_of_disjoint]
  · have hc1 :
        (Finset.filter (fun q : Fin N × Fin N ↦ q.1 = k ∧ q.2 ≠ k) Finset.univ).card =
          N - 1 := by
      have hbij :
          (Finset.filter (fun q : Fin N × Fin N ↦ q.1 = k ∧ q.2 ≠ k) Finset.univ) =
            (Finset.univ.erase k).image (fun b ↦ (k, b)) := by
        ext ⟨a, b⟩
        simp [eq_comm, and_comm]
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    have hc2 :
        (Finset.filter (fun q : Fin N × Fin N ↦ q.1 ≠ k ∧ q.2 = k) Finset.univ).card =
          N - 1 := by
      have hbij :
          (Finset.filter (fun q : Fin N × Fin N ↦ q.1 ≠ k ∧ q.2 = k) Finset.univ) =
            (Finset.univ.erase k).image (fun a ↦ (a, k)) := by
        ext ⟨a, b⟩
        simp [eq_comm, and_comm]
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    rw [hc1, hc2]
    omega
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    exact hq2.1 hq1.1

/-- Flipping any single bit of `MV` changes `0` bits in block `0` and changes **exact**
`2 * N - 2` bits in every subsequent block `t ≥ 1`, giving total Hamming distance
`(T - 1) * (2 * N - 2)` across `T` blocks (Section 3.2, `main.tex:182–200`). -/
theorem hammingDist_flipMutatorBit {N T : ℕ} [NeZero N] (k : Fin N) (K : OldKey N)
    (P : Fin T → SBlock N) :
    hammingDist (flattenBlocks (encryptMulti (flipMutatorBit k K) P))
      (flattenBlocks (encryptMulti K P)) = (T - 1) * (2 * N - 2) := by
  have hsum :
      hammingDist (flattenBlocks (encryptMulti (flipMutatorBit k K) P))
        (flattenBlocks (encryptMulti K P)) =
      ∑ t : Fin T, hammingDist
        (fun q : Fin N × Fin N ↦ encryptMulti (flipMutatorBit k K) P t q.1 q.2)
        (fun q : Fin N × Fin N ↦ encryptMulti K P t q.1 q.2) := by
    rw [hammingDist, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hammingDist, Finset.card_filter]
    rfl
  rw [hsum]
  cases T with
  | zero => simp
  | succ T' =>
      rw [Fin.sum_univ_succ]
      have h0 :
          hammingDist
            (fun q : Fin N × Fin N ↦ encryptMulti (flipMutatorBit k K) P 0 q.1 q.2)
            (fun q : Fin N × Fin N ↦ encryptMulti K P 0 q.1 q.2) = 0 := by
        simp [encryptMulti_apply, flipMutatorBit]
      rw [h0, zero_add]
      have hsucc : ∀ t : Fin T',
          hammingDist
            (fun q : Fin N × Fin N ↦ encryptMulti (flipMutatorBit k K) P t.succ q.1 q.2)
            (fun q : Fin N × Fin N ↦ encryptMulti K P t.succ q.1 q.2) = 2 * N - 2 := by
        intro t
        simp only [encryptMulti_apply, Fin.val_succ, roundKey_flipMutatorBit_succ]
        exact hammingDist_block_flipBoth k (roundKey K (t.val + 1)).1
          (roundKey K (t.val + 1)).2 (P t.succ)
      simp [hsucc]

/-- Exact avalanche effect of flipping any single bit of `MV`:
`(T - 1) * (2 * N - 2) / (T * N * N)` (strictly `< 7 / 32 = 21.875%` for `N = 8`). -/
theorem avalancheEffect_flipMutatorBit {N T : ℕ} [NeZero N] (k : Fin N) (K : OldKey N)
    (P : Fin T → SBlock N) :
    avalancheEffect (encryptMulti (flipMutatorBit k K) P) (encryptMulti K P) =
      (((T - 1) * (2 * N - 2) : ℕ) : ℝ) / ((T * (N * N) : ℕ) : ℝ) := by
  simp only [avalancheEffect, hammingDist_flipMutatorBit, Fintype.card_prod, Fintype.card_fin]

/-- For the paper's `N = 8` (24-bit key) configuration and any `T ≥ 1` blocks, flipping any
mutator bit produces avalanche effect strictly below `7 / 32` (`21.875%`), well below the ideal
`50%` avalanche benchmark (Section 3.2, `main.tex:182–200`). -/
theorem avalancheEffect_flipMutatorBit_lt_eight {T : ℕ} (hT : 1 ≤ T) (k : Fin 8) (K : OldKey 8)
    (P : Fin T → SBlock 8) :
    avalancheEffect (encryptMulti (flipMutatorBit k K) P) (encryptMulti K P) < 7 / 32 := by
  rw [avalancheEffect_flipMutatorBit]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hden : (0 : ℝ) < ((T * (8 * 8) : ℕ) : ℝ) := by
    push_cast
    linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 32)]
  have hsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hT
  have hnum : (((T - 1) * (2 * 8 - 2) : ℕ) : ℝ) = ((T : ℝ) - 1) * 14 := by
    rw [Nat.cast_mul, hsub]
    norm_num
  rw [hnum]
  push_cast
  linarith

/-- Flipping any single bit of `RV` at index `k` leaves all entries outside row `k` and column
`k` untouched in Block `0`, changing at most `2 * N - 1` of the `N²` bits. -/
theorem hammingDist_block0_flipRowBit_le {N : ℕ} (k : Fin N) (rv cv : Fin N → ZMod 2)
    (p : SBlock N) :
    hammingDist
      (fun q : Fin N × Fin N ↦ encryptBlock (flipBit k rv) cv p q.1 q.2)
      (fun q : Fin N × Fin N ↦ encryptBlock rv cv p q.1 q.2) ≤ 2 * N - 1 := by
  classical
  rw [hammingDist]
  have hsub :
      Finset.filter (fun q : Fin N × Fin N ↦
        encryptBlock (flipBit k rv) cv p q.1 q.2 ≠ encryptBlock rv cv p q.1 q.2) Finset.univ ⊆
      (Finset.univ.image (fun b : Fin N ↦ (k, b))) ∪
        ((Finset.univ.erase k).image (fun a : Fin N ↦ (a, k))) := by
    intro ⟨a, b⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases ha : a = k
    · subst ha
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    · by_cases hb : b = k
      · subst hb
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩)
      · exfalso
        apply hmem
        simp [encryptBlock_apply, flipBit_apply, ha, hb]
  calc
    (Finset.filter (fun q : Fin N × Fin N ↦
      encryptBlock (flipBit k rv) cv p q.1 q.2 ≠ encryptBlock rv cv p q.1 q.2) Finset.univ).card
        ≤ ((Finset.univ.image (fun b : Fin N ↦ (k, b))) ∪
            ((Finset.univ.erase k).image (fun a : Fin N ↦ (a, k)))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun b : Fin N ↦ (k, b))).card +
          ((Finset.univ.erase k).image (fun a : Fin N ↦ (a, k))).card :=
          Finset.card_union_le _ _
    _ = N + (N - 1) := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    _ = 2 * N - 1 := by
          have hN : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos k |>.ne')
          omega

/-- For `N = 8`, flipping any bit of `RV` (or changing `(RV, CV)` arbitrarily) changes **zero**
bits in every block `t ≥ 5`. -/
theorem encryptMulti_flipRowBit_eq_of_ge_five {T : ℕ} (k : Fin 8) (K : OldKey 8)
    (P : Fin T → SBlock 8) (t : Fin T) (ht : 5 ≤ t.val) :
    encryptMulti (flipRowBit k K) P t = encryptMulti K P t := by
  simp only [encryptMulti_apply]
  rw [roundKey_eq_mv_of_ge_five (flipRowBit k K) ht, roundKey_eq_mv_of_ge_five K ht]
  rfl

/-! ### Section 3.4: Proposed Improvement (Algorithm 3, `main.tex:262–328`) -/

/-- Diagonal mutator XOR step `q'_{ii} = q_{ii} ⊕ mv_i` (Section 3.4, `main.tex:271`). -/
def diagMutatorXor {N : ℕ} (mv : Fin N → ZMod 2) (M : SBlock N) : SBlock N :=
  Matrix.of fun a b ↦ if a = b then M a b + mv a else M a b

/-- Entrywise characterization of `diagMutatorXor`. -/
theorem diagMutatorXor_apply {N : ℕ} (mv : Fin N → ZMod 2) (M : SBlock N) (a b : Fin N) :
    diagMutatorXor mv M a b = if a = b then M a b + mv a else M a b := by
  rfl

/-- The diagonal mutator XOR is an involution. -/
@[simp]
theorem diagMutatorXor_diagMutatorXor {N : ℕ} (mv : Fin N → ZMod 2) (M : SBlock N) :
    diagMutatorXor mv (diagMutatorXor mv M) = M := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [diagMutatorXor_apply, zmod2_add_cancel_right]
  · simp [diagMutatorXor_apply, h]

/-- Flipping a single diagonal entry `(i, i)` by `bit` (Algorithm 3, `main.tex:315`). -/
def flipDiagAt {N : ℕ} (i : Fin N) (bit : ZMod 2) (M : SBlock N) : SBlock N :=
  Matrix.of fun a b ↦ if a = i ∧ b = i then M a b + bit else M a b

/-- Prefix execution of the transposition-and-diagonal-XOR loop in Algorithm 3
(`main.tex:311–316`) for indices `0, …, k - 1`. -/
def improvedPostLoop {N : ℕ} (rv cv mv : Fin N → ZMod 2) :
    (k : ℕ) → k ≤ N → SBlock N → SBlock N
  | 0, _, M => M
  | k + 1, hk, M =>
      let i : Fin N := ⟨k, hk⟩
      let prev := improvedPostLoop rv cv mv k (Nat.le_of_succ_le hk) M
      let swapped := if cv i = rv i then swapRowCol i prev else prev
      flipDiagAt i (mv i) swapped

/-- Full transposition-and-diagonal-XOR stage of Algorithm 3 (`main.tex:311–316`). -/
def improvedPostStage {N : ℕ} (rv cv mv : Fin N → ZMod 2) (M : SBlock N) : SBlock N :=
  improvedPostLoop rv cv mv N le_rfl M

private theorem improvedPostLoop_apply {N : ℕ} (rv cv mv : Fin N → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ N) (M : SBlock N) (a b : Fin N),
      improvedPostLoop rv cv mv k hk M a b =
        if a = b then
          if a.val < k then M a a + mv a else M a a
        else
          transposeLoop (fun i ↦ rv i + cv i + 1) k hk M a b
  | 0, _, M, a, b => by
      by_cases hab : a = b
      · subst hab; simp [improvedPostLoop]
      · simp [improvedPostLoop, transposeLoop, hab]
  | k + 1, hk, M, a, b => by
      have ih := improvedPostLoop_apply rv cv mv k (Nat.le_of_succ_le hk) M
      set i : Fin N := ⟨k, hk⟩
      set prev := improvedPostLoop rv cv mv k (Nat.le_of_succ_le hk) M
      have hcond : (cv i = rv i) ↔ (rv i + cv i + 1 = 1) := by
        constructor
        · intro h
          rw [h, zmod2_add_self, zero_add]
        · intro h
          have h0 : rv i + cv i = 0 := by
            have h' : rv i + cv i + 1 + 1 = 1 + 1 := congrArg (· + 1) h
            simpa [zmod2_add_cancel_right, zmod2_add_self] using h'
          exact ((zmod2_add_eq_zero_iff (rv i) (cv i)).mp h0).symm
      change flipDiagAt i (mv i) (if cv i = rv i then swapRowCol i prev else prev) a b = _
      simp only [flipDiagAt, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, and_self]
        by_cases hai : a = i
        · subst hai
          have hi_not : ¬(i.val < k) := by simp [i]
          have hi_lt : i.val < k + 1 := by simp [i]
          have hprev_ii : prev i i = M i i := by
            simpa [prev, hi_not] using ih i i
          simp only [↓reduceIte, hi_lt]
          by_cases hcv : cv i = rv i
          · simp [hcv, swapRowCol_apply, hprev_ii]
          · simp [hcv, hprev_ii]
        · have hne : a.val ≠ i.val := fun h ↦ hai (Fin.ext h)
          have hlt : a.val < k + 1 ↔ a.val < k := by
            change a.val < i.val + 1 ↔ a.val < i.val
            omega
          have hprev_aa : prev a a = if a.val < k then M a a + mv a else M a a := by
            simpa [prev] using ih a a
          simp only [hai, ↓reduceIte, hlt]
          by_cases hcv : cv i = rv i
          · simp [hcv, swapRowCol_apply, hai, hprev_aa]
          · simp [hcv, hprev_aa]
      · have hnotboth : ¬(a = i ∧ b = i) := fun ⟨ha, hb⟩ ↦ hab (ha.trans hb.symm)
        simp only [hnotboth, hab, ↓reduceIte]
        set tprev := transposeLoop (fun j ↦ rv j + cv j + 1) k (Nat.le_of_succ_le hk) M
        have hprev_ab : prev a b = tprev a b := by
          simpa [prev, tprev, hab] using ih a b
        have hprev_ba : prev b a = tprev b a := by
          simpa [prev, tprev, Ne.symm hab] using ih b a
        change (if cv i = rv i then swapRowCol i prev else prev) a b =
          (if rv i + cv i + 1 = 1 then swapRowCol i tprev else tprev) a b
        by_cases hcv : cv i = rv i
        · have h1 : rv i + cv i + 1 = 1 := hcond.mp hcv
          have hl : (if cv i = rv i then swapRowCol i prev else prev) = swapRowCol i prev := by
            simp [hcv]
          have hr : (if rv i + cv i + 1 = 1 then swapRowCol i tprev else tprev) =
              swapRowCol i tprev := by
            simp [h1]
          rw [hl, hr, swapRowCol_apply, swapRowCol_apply]
          by_cases hior : a = i ∨ b = i
          · simp [hior, hprev_ba]
          · simp [hior, hprev_ab]
        · have h1 : ¬(rv i + cv i + 1 = 1) := fun h ↦ hcv (hcond.mpr h)
          have hl : (if cv i = rv i then swapRowCol i prev else prev) = prev := by
            simp [hcv]
          have hr : (if rv i + cv i + 1 = 1 then swapRowCol i tprev else tprev) = tprev := by
            simp [h1]
          rw [hl, hr, hprev_ab]

/-- Algorithm 3's interleaved transposition-and-diagonal-XOR loop equals Algorithm 1's
`transposeStage (rv + cv)` followed by `diagMutatorXor mv`. -/
theorem improvedPostStage_eq {N : ℕ} (rv cv mv : Fin N → ZMod 2) (M : SBlock N) :
    improvedPostStage rv cv mv M = diagMutatorXor mv (transposeStage (rv + cv) M) := by
  ext a b
  have h := improvedPostLoop_apply rv cv mv N le_rfl M a b
  change improvedPostLoop rv cv mv N le_rfl M a b = _
  rw [h, diagMutatorXor_apply]
  by_cases hab : a = b
  · subst hab
    simp [a.isLt]
  · simp only [hab, ↓reduceIte]
    have hcomp := congrFun (congrFun (transposeStage_add_const_one (rv + cv) M) a) b
    simpa [transposeStage, Pi.add_apply] using hcomp

/-- Single-block encryption of the improved cipher (Algorithm 3, `main.tex:285–324`),
parameterized over the Amino Acid S-Box `sbox : SBlock N → SBlock N`
(Figure `\ref{fig:AminoAcid}`, `slide2.png`, external to the TeX source). -/
def improvedEncryptBlock {N : ℕ} (sbox : SBlock N → SBlock N)
    (rv cv mv : Fin N → ZMod 2) (p : SBlock N) : SBlock N :=
  improvedPostStage rv cv mv (sbox (substituteBlock rv cv p))

/-- Single-block decryption of the improved cipher for a bijective S-Box `sbox`. -/
def improvedDecryptBlock {N : ℕ} (sbox : Equiv.Perm (SBlock N))
    (rv cv mv : Fin N → ZMod 2) (q : SBlock N) : SBlock N :=
  substituteBlock rv cv (sbox.symm (transposeStage (rv + cv) (diagMutatorXor mv q)))

/-- Single-block decryption inverts Algorithm 3 encryption for every bijective S-Box. -/
@[simp]
theorem improvedDecryptBlock_encryptBlock {N : ℕ} (sbox : Equiv.Perm (SBlock N))
    (rv cv mv : Fin N → ZMod 2) (p : SBlock N) :
    improvedDecryptBlock sbox rv cv mv (improvedEncryptBlock sbox rv cv mv p) = p := by
  simp [improvedDecryptBlock, improvedEncryptBlock, improvedPostStage_eq]

/-- Multi-block encryption of the improved cipher (Algorithm 3, `main.tex:285–324`). -/
def improvedEncryptMulti {N T : ℕ} [NeZero N] (sbox : SBlock N → SBlock N)
    (K : OldKey N) (P : Fin T → SBlock N) : Fin T → SBlock N :=
  fun t ↦
    let rc := roundKey K t.val
    improvedEncryptBlock sbox rc.1 rc.2 K.mv (P t)

/-- Multi-block decryption of the improved cipher for a bijective S-Box. -/
def improvedDecryptMulti {N T : ℕ} [NeZero N] (sbox : Equiv.Perm (SBlock N))
    (K : OldKey N) (C : Fin T → SBlock N) : Fin T → SBlock N :=
  fun t ↦
    let rc := roundKey K t.val
    improvedDecryptBlock sbox rc.1 rc.2 K.mv (C t)

/-- The improved cipher packaged as a `Cslib.Crypto.Cipher`. -/
def improvedSymmetricCipher (N T : ℕ) [NeZero N] (sbox : Equiv.Perm (SBlock N)) :
    Cipher (OldKey N) (Fin T → SBlock N) (Fin T → SBlock N) where
  encrypt K P := pure (improvedEncryptMulti sbox K P)
  decrypt K C := some (improvedDecryptMulti sbox K C)

/-- Decryption correctness (`Cslib.Crypto.Cipher.Correct`) of the improved cipher (Algorithm 3)
for every bijective S-Box `sbox`. -/
theorem improvedSymmetricCipher_correct (N T : ℕ) [NeZero N] (sbox : Equiv.Perm (SBlock N)) :
    (improvedSymmetricCipher N T sbox).Correct := by
  intro K P C hC
  have hEq : C = improvedEncryptMulti sbox K P := by
    simpa [improvedSymmetricCipher] using hC
  subst hEq
  simp only [improvedSymmetricCipher, Option.some.injEq]
  ext t i j
  simp [improvedDecryptMulti, improvedEncryptMulti]

/-- Diagonal-attack obstruction (Section 3.4, `main.tex:271–274`): even without the S-Box
(`sbox = id`), adding the diagonal mutator XOR `q'_{ii} = q_{ii} ⊕ mv_i` renders the diagonal
equations consistent with **any** prescribed mask `d = rv + cv`, breaking
Equation `\eqref{rici}`. -/
theorem diagMutatorXor_breaks_diag_recovery {N : ℕ} (p q : SBlock N) (d : Fin N → ZMod 2) :
    ∃ K : OldKey N,
      K.rv + K.cv = d ∧
      ∀ i : Fin N, improvedEncryptBlock id K.rv K.cv K.mv p i i = q i i := by
  refine ⟨⟨d, 0, fun i ↦ p i i + q i i + d i⟩, by ext i; simp, ?_⟩
  intro i
  simp only [improvedEncryptBlock, improvedPostStage_eq, diagMutatorXor_apply, ↓reduceIte,
    transposeStage_diag, id_eq, substituteBlock_apply, Pi.zero_apply, add_zero]
  have hp : p i i + p i i = 0 := zmod2_add_self (p i i)
  have hd : d i + d i = 0 := zmod2_add_self (d i)
  calc
    p i i + d i + (p i i + q i i + d i)
        = q i i + (p i i + p i i) + (d i + d i) := by ring
    _ = q i i := by rw [hp, hd, add_zero, add_zero]

/-- Adding the diagonal mutator XOR breaks Block-0 mutator invariance: complementing all bits of
`mv` changes all `N` diagonal bits of Block `0` (whereas it changed `0` bits in the old cipher). -/
theorem improvedEncryptBlock_diag_complement_mv {N : ℕ} (sbox : SBlock N → SBlock N)
    (rv cv mv : Fin N → ZMod 2) (p : SBlock N) (i : Fin N) :
    improvedEncryptBlock sbox rv cv (fun j ↦ mv j + 1) p i i ≠
      improvedEncryptBlock sbox rv cv mv p i i := by
  simp only [improvedEncryptBlock, improvedPostStage_eq, diagMutatorXor_apply, ↓reduceIte,
    transposeStage_diag]
  intro h
  have h1 : (1 : ZMod 2) = 0 := by
    have h' :
        sbox (substituteBlock rv cv p) i i + mv i + 1 =
          sbox (substituteBlock rv cv p) i i + mv i + 0 := by
      calc
        sbox (substituteBlock rv cv p) i i + mv i + 1
            = sbox (substituteBlock rv cv p) i i + (mv i + 1) := by ring
        _ = sbox (substituteBlock rv cv p) i i + mv i + 0 := by rw [h, add_zero]
    exact add_left_cancel h'
  exact one_ne_zero h1

/-- Residual gauge symmetry of Algorithm 3: complementing both `rv` and `cv` still leaves
Algorithm 3 encryption identical on every block and every plaintext. -/
theorem improvedEncryptMulti_complementRowCol {N T : ℕ} [NeZero N] (sbox : SBlock N → SBlock N)
    (K : OldKey N) (P : Fin T → SBlock N) :
    improvedEncryptMulti sbox ⟨K.rv + fun _ ↦ 1, K.cv + fun _ ↦ 1, K.mv⟩ P =
      improvedEncryptMulti sbox K P := by
  have hsum : (K.rv + fun _ ↦ 1) + (K.cv + fun _ ↦ 1) = K.rv + K.cv := by
    ext i
    simp only [Pi.add_apply]
    have h1 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
    calc
      K.rv i + 1 + (K.cv i + 1) = K.rv i + K.cv i + (1 + 1) := by ring
      _ = K.rv i + K.cv i := by rw [h1, add_zero]
  have hsub0 : substituteBlock (K.rv + fun _ ↦ 1) (K.cv + fun _ ↦ 1) =
      substituteBlock K.rv K.cv := by
    funext p
    ext i j
    simp only [substituteBlock_apply, Pi.add_apply]
    have h1 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
    calc
      p i j + (K.rv i + 1) + (K.cv j + 1) = p i j + K.rv i + K.cv j + (1 + 1) := by ring
      _ = p i j + K.rv i + K.cv j := by rw [h1, add_zero]
  have hround : ∀ t : ℕ, 1 ≤ t →
      roundKey ⟨K.rv + fun _ ↦ 1, K.cv + fun _ ↦ 1, K.mv⟩ t = roundKey K t := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction m with
    | zero =>
        simp only [add_zero, roundKey_succ, roundKey_zero]
        ext i
        · simp [keyUpdateStep_fst, hsum]
        · simp [keyUpdateStep_snd, hsum]
    | succ m ihm =>
        have hstep : 1 + (m + 1) = (1 + m) + 1 := by omega
        rw [hstep, roundKey_succ, roundKey_succ, ihm]
  ext t i j
  simp only [improvedEncryptMulti, improvedEncryptBlock, improvedPostStage_eq]
  cases ht : t.val with
  | zero =>
      simp only [roundKey_zero]
      rw [hsum, hsub0]
  | succ m =>
      rw [← ht, hround t.val (by omega)]

end Papers.arxiv_2503_06925
