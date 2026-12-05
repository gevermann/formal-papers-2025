module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Homomorphic
   Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains", arXiv:2511.17842,
   https://arxiv.org/abs/2511.17842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17842.ElGamal
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Hault Notes, Encrypted Balances, and Auditor Readability

Formalizes Section 3.3 ("Notes", `main.tex:297-324`) of Xavier Salleras, *Homomorphic
Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`).

## Main definitions

* `Papers.arxiv_2511_17842.Note`: a Hault note `(v_enc, V_enc)` pairing a recoverable encryption
  and a homomorphic encryption of the same value (`main.tex:302`).
* `Papers.arxiv_2511_17842.Note.mkEncrypted`: honest construction of a note under a public key
  (used both for user notes and auditor notes, `main.tex:306-308,319-323`).
* `Papers.arxiv_2511_17842.Note.plaintextValue`: plaintext recovery `LSB_b(Dec_sk(note.v_enc))`.
* `Papers.arxiv_2511_17842.Note.IsConsistent` and `Note.IsValid`: consistency between the
  recoverable and homomorphic ciphertexts of a note.
* `Papers.arxiv_2511_17842.aggregateHomomorphic`: total encrypted balance `∑_i note_i.V_enc`
  (`main.tex:312`).
* `Papers.arxiv_2511_17842.aggregatePlaintext`: total plaintext balance
  `∑_i LSB_b(Dec_sk(note_i.v_enc))` (`main.tex:316`).

## Main results

* `Papers.arxiv_2511_17842.Note.isConsistent_mkEncrypted`: honest note creation (including
  auditor notes) satisfies consistency and recovers the exact plaintext value.
* `Papers.arxiv_2511_17842.aggregate_balance_consistency`: for any list of valid notes,
  `Dec_sk(∑_i note_i.V_enc) = (∑_i LSB_b(Dec_sk(note_i.v_enc))) • G` (`main.tex:316`).
-/

public section

namespace Papers.arxiv_2511_17842

variable {q r : ℕ} [Fact q.Prime] [Fact r.Prime]

/-- A Hault note `note = (v_enc, V_enc)` (`main.tex:302`) encapsulating a value `v` via both a
recoverable encryption `vEnc` and an additively homomorphic encryption `VEnc`. -/
@[ext]
structure Note (S : EllipticSubgroup q r) where
  /-- Recoverable EC-ElGamal ciphertext `v_enc` encrypting `MapRecoverable(v)`. -/
  vEnc : Ciphertext S
  /-- Homomorphic EC-ElGamal ciphertext `V_enc` encrypting `MapHomomorphic(v)`. -/
  VEnc : Ciphertext S

namespace Note

/-- Honest encryption of a value `v` (with recoverable representative `vRec`) under public key
`pk` using randomness `(kRec, kHom)` (`main.tex:306-308,319-323`). -/
def mkEncrypted (S : EllipticSubgroup q r) (pk vRec : SubgroupPoint S) (v : ℕ)
    (kRec kHom : ZMod r) : Note S where
  vEnc := enc S pk vRec kRec
  VEnc := enc S pk (mapHomomorphic S (v : ZMod r)) kHom

@[simp] theorem mkEncrypted_vEnc (S : EllipticSubgroup q r) (pk vRec : SubgroupPoint S)
    (v : ℕ) (kRec kHom : ZMod r) :
    (mkEncrypted S pk vRec v kRec kHom).vEnc = enc S pk vRec kRec := by rfl

@[simp] theorem mkEncrypted_VEnc (S : EllipticSubgroup q r) (pk vRec : SubgroupPoint S)
    (v : ℕ) (kRec kHom : ZMod r) :
    (mkEncrypted S pk vRec v kRec kHom).VEnc =
      enc S pk (mapHomomorphic S (v : ZMod r)) kHom := by rfl

/-- Extract the plaintext value `LSB_b(Dec_sk(note.v_enc))` of a note (`main.tex:316`). -/
def plaintextValue (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) (n : Note S) : ℕ :=
  lsb b (dec S sk n.vEnc).val

/-- Semantic characterization of `Note.plaintextValue`. -/
theorem plaintextValue_eq (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) (n : Note S) :
    n.plaintextValue S b sk = lsb b (dec S sk n.vEnc).val := by rfl

/-- The recovered plaintext value of any note is strictly less than `2^b`. -/
theorem plaintextValue_lt (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) (n : Note S) :
    n.plaintextValue S b sk < 2 ^ b :=
  lsb_lt b (dec S sk n.vEnc).val

/-- Consistency of a note `n` with plaintext value `v ∈ [0, 2^b)` under secret key `sk`:
`v_enc` decrypts to a non-identity point with `LSB_b = v`, and `V_enc` decrypts to
`MapHomomorphic(v)`. -/
structure IsConsistent (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) (v : ℕ)
    (n : Note S) : Prop where
  /-- The encoded value fits in `b` bits. -/
  val_lt : v < 2 ^ b
  /-- The decrypted recoverable point is non-identity. -/
  vEnc_ne_zero : dec S sk n.vEnc ≠ 0
  /-- Extracting the `b` least significant bits of `Dec_sk(v_enc)` yields `v`. -/
  lsb_vEnc : lsb b (dec S sk n.vEnc).val = v
  /-- Decrypting `V_enc` yields `MapHomomorphic(v)`. -/
  dec_VEnc : dec S sk n.VEnc = mapHomomorphic S (v : ZMod r)

/-- A note is valid under secret key `sk` if it is consistent with its own recovered plaintext
value. -/
def IsValid (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) (n : Note S) : Prop :=
  n.IsConsistent S b sk (n.plaintextValue S b sk)

/-- A consistent note recovers its exact value `v`. -/
theorem IsConsistent.plaintextValue_eq {S : EllipticSubgroup q r} {b : ℕ} {sk : ZMod r}
    {v : ℕ} {n : Note S} (h : n.IsConsistent S b sk v) :
    n.plaintextValue S b sk = v :=
  h.lsb_vEnc

/-- Every consistent note is valid. -/
theorem IsConsistent.isValid {S : EllipticSubgroup q r} {b : ℕ} {sk : ZMod r}
    {v : ℕ} {n : Note S} (h : n.IsConsistent S b sk v) :
    n.IsValid S b sk := by
  unfold IsValid
  rwa [h.plaintextValue_eq]

/-- Honest note creation produces a consistent note for `v`. -/
theorem isConsistent_mkEncrypted (S : EllipticSubgroup q r) {b : ℕ} (sk : ZMod r)
    {v : ℕ} {vRec : SubgroupPoint S} (hv : v < 2 ^ b)
    (hrec : IsRecoverablePoint S b v vRec) (kRec kHom : ZMod r) :
    (mkEncrypted S (publicKey S sk) vRec v kRec kHom).IsConsistent S b sk v where
  val_lt := hv
  vEnc_ne_zero := by
    rw [mkEncrypted_vEnc, dec_enc]
    exact hrec.ne_zero
  lsb_vEnc := by
    rw [mkEncrypted_vEnc, dec_enc]
    exact hrec.lsb_eq
  dec_VEnc := by
    rw [mkEncrypted_VEnc, dec_enc]

/-- Honest note creation recovers `v` via `plaintextValue`. -/
theorem plaintextValue_mkEncrypted (S : EllipticSubgroup q r) {b : ℕ} (sk : ZMod r)
    {v : ℕ} {vRec : SubgroupPoint S} (hrec : IsRecoverablePoint S b v vRec)
    (kRec kHom : ZMod r) :
    (mkEncrypted S (publicKey S sk) vRec v kRec kHom).plaintextValue S b sk = v := by
  simp only [plaintextValue, mkEncrypted_vEnc, dec_enc]
  exact hrec.lsb_eq

/-- A valid note satisfies `Dec_sk(note.V_enc) = MapHomomorphic(plaintextValue note)`. -/
theorem IsValid.dec_VEnc_eq {S : EllipticSubgroup q r} {b : ℕ} {sk : ZMod r} {n : Note S}
    (h : n.IsValid S b sk) :
    dec S sk n.VEnc = mapHomomorphic S (n.plaintextValue S b sk : ZMod r) :=
  h.dec_VEnc

end Note

/-- Total encrypted homomorphic balance `V_enc = ∑_i note_i.V_enc` (`main.tex:312`). -/
def aggregateHomomorphic (S : EllipticSubgroup q r) (notes : List (Note S)) : Ciphertext S :=
  (notes.map Note.VEnc).sum

/-- Total plaintext balance `v = ∑_i LSB_b(Dec_sk(note_i.v_enc))` (`main.tex:316`). -/
def aggregatePlaintext (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    (notes : List (Note S)) : ℕ :=
  (notes.map (Note.plaintextValue S b sk)).sum

/-- Every note in a list is valid under secret key `sk`. -/
def AllNotesValid (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    (notes : List (Note S)) : Prop :=
  ∀ n ∈ notes, n.IsValid S b sk

@[simp] theorem aggregateHomomorphic_nil (S : EllipticSubgroup q r) :
    aggregateHomomorphic S [] = 0 := by rfl

@[simp] theorem aggregateHomomorphic_singleton (S : EllipticSubgroup q r) (n : Note S) :
    aggregateHomomorphic S [n] = n.VEnc := by
  simp only [aggregateHomomorphic, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]

@[simp] theorem aggregateHomomorphic_append (S : EllipticSubgroup q r)
    (l₁ l₂ : List (Note S)) :
    aggregateHomomorphic S (l₁ ++ l₂) =
      aggregateHomomorphic S l₁ + aggregateHomomorphic S l₂ := by
  simp only [aggregateHomomorphic, List.map_append, List.sum_append]

@[simp] theorem aggregatePlaintext_nil (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) :
    aggregatePlaintext S b sk [] = 0 := by rfl

@[simp] theorem aggregatePlaintext_singleton (S : EllipticSubgroup q r) (b : ℕ)
    (sk : ZMod r) (n : Note S) :
    aggregatePlaintext S b sk [n] = n.plaintextValue S b sk := by
  simp only [aggregatePlaintext, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]

@[simp] theorem aggregatePlaintext_append (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    (l₁ l₂ : List (Note S)) :
    aggregatePlaintext S b sk (l₁ ++ l₂) =
      aggregatePlaintext S b sk l₁ + aggregatePlaintext S b sk l₂ := by
  simp only [aggregatePlaintext, List.map_append, List.sum_append]

@[simp] theorem allNotesValid_nil (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r) :
    AllNotesValid S b sk [] := by
  intro n hn
  cases hn

theorem allNotesValid_singleton_iff (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    (n : Note S) : AllNotesValid S b sk [n] ↔ n.IsValid S b sk := by
  constructor
  · intro h
    exact h n (List.mem_singleton_self n)
  · intro h m hm
    rw [List.mem_singleton.mp hm]
    exact h

theorem allNotesValid_append_iff (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    (l₁ l₂ : List (Note S)) :
    AllNotesValid S b sk (l₁ ++ l₂) ↔ AllNotesValid S b sk l₁ ∧ AllNotesValid S b sk l₂ := by
  constructor
  · intro h
    exact ⟨fun n hn ↦ h n (List.mem_append_left l₂ hn),
      fun n hn ↦ h n (List.mem_append_right l₁ hn)⟩
  · rintro ⟨h₁, h₂⟩ n hn
    rcases List.mem_append.mp hn with h | h
    · exact h₁ n h
    · exact h₂ n h

/-- Balance consistency equation (`main.tex:316`): for any list of valid notes owned by a user with
secret key `sk`, decrypting the homomorphic sum `V_enc = ∑_i note_i.V_enc` equals
`MapHomomorphic(v) = v • G`, where `v = ∑_i LSB_b(Dec_sk(note_i.v_enc))`. -/
theorem aggregate_balance_consistency (S : EllipticSubgroup q r) (b : ℕ) (sk : ZMod r)
    {notes : List (Note S)} (hvalid : AllNotesValid S b sk notes) :
    dec S sk (aggregateHomomorphic S notes) =
      mapHomomorphic S (aggregatePlaintext S b sk notes : ZMod r) := by
  induction notes with
  | nil =>
    simp only [aggregateHomomorphic_nil, map_zero, aggregatePlaintext_nil, Nat.cast_zero]
  | cons n ns ih =>
    have hn : n.IsValid S b sk := hvalid n List.mem_cons_self
    have hns : AllNotesValid S b sk ns := fun m hm ↦ hvalid m (List.mem_cons_of_mem n hm)
    simp only [aggregateHomomorphic, aggregatePlaintext, List.map_cons, List.sum_cons, map_add,
      Nat.cast_add]
    rw [hn.dec_VEnc_eq]
    exact congrArg (mapHomomorphic S (n.plaintextValue S b sk : ZMod r) + ·) (ih hns)

end Papers.arxiv_2511_17842
