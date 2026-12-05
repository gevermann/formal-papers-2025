module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa Nguyen, Tanveer Khan, Hossein
   Abdinasibfar, Antonis Michalas, "A Privacy-Centric Approach: Scalable and Secure Federated
   Learning Enabled by Hybrid Homomorphic Encryption", arXiv:2507.14853,
   https://arxiv.org/abs/2507.14853. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Homomorphic and Hybrid Homomorphic Encryption

Formalization of the Homomorphic Encryption (`HE`, §3.2, `main.tex:132-140`) and Hybrid Homomorphic
Encryption (`HHE`, §3.3, `main.tex:146-168`) definitions from Nguyen, Khan, Abdinasibfar, and
Michalas, *"A Privacy-Centric Approach: Scalable and Secure Federated Learning Enabled by Hybrid
Homomorphic Encryption"* (`arXiv:2507.14853`), together with end-to-end transciphering correctness
and computational IND-CPA / multi-query left-or-right CPA security built directly on canonical
`CslibFrontier` cryptographic primitives.

## Main definitions

* `Papers.arxiv_2507_14853.BitHEScheme`: alias for `Cslib.Crypto.Homomorphic.Scheme`.
* `Papers.arxiv_2507_14853.HEScheme`: typed public-key homomorphic encryption quadruple
  `(KeyGen, Enc, Eval, Dec)` over `ProbComp` (§3.2).
* `Papers.arxiv_2507_14853.SKEScheme`: typed symmetric-key encryption triple `(Gen, Enc, Dec)`
  over `ProbComp` (§3.3).
* `Papers.arxiv_2507_14853.HHEScheme`: hybrid homomorphic encryption quintuple
  `(KeyGen, Enc, Decomp, Eval, Dec)` combining `HEScheme` and `SKEScheme` (§3.3).
* `Papers.arxiv_2507_14853.hheWordEncrypt`: word-level `HHE.Enc` realized directly via
  `Cslib.Crypto.Encryption.hybridEncrypt` and `Cslib.Crypto.Encryption.encryptKeyEncaps`.

## Main results

* `Papers.arxiv_2507_14853.HHEScheme.decomp_encrypt_decrypt_eq`: single-message transciphering
  correctness of `HHE.Decomp` composed with `HHE.Enc`.
* `Papers.arxiv_2507_14853.HHEScheme.eval_correct`: end-to-end multi-input correctness of
  `HHE.Enc`, `HHE.Decomp`, `HHE.Eval`, and `HHE.Dec`.
* `Papers.arxiv_2507_14853.hheWordEncrypt_wordINDCPA`: single-challenge `WordINDCPA` security of
  word-level HHE encryption from `WordINDCPA` of the underlying `HE` scheme and one-time DEM
  security of `SKE`.
* `Papers.arxiv_2507_14853.hheWordEncrypt_wordINDCPAOracle`: public-key encryption-oracle
  `WordINDCPAOracle` security of `hheWordEncrypt`.
* `Papers.arxiv_2507_14853.hheWordEncrypt_wordLoRINDCPA`: multi-client / multi-round
  `WordLoRINDCPA` security of `hheWordEncrypt` against any polynomial number `Q(λ)` of adaptive
  queries, formalizing semi-honest server privacy (Threat Model §4.2 (ii)–(iii)).
* `Papers.arxiv_2507_14853.hheWordEncrypt_of_bitHE_wordINDCPA`: lifts any single-bit `INDCPA`
  `Cslib.Crypto.Homomorphic.Scheme` via `bitwiseEncrypt` to a `WordINDCPA` HHE encryption scheme.
* `Papers.arxiv_2507_14853.hheWordEncrypt_otp_wordLoRINDCPA`: concrete multi-client security
  instantiation with `Cslib.Crypto.Encryption.otpWordEncrypt`.
-/

public section

namespace Papers.arxiv_2507_14853

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Encryption
open Cslib.Probability
open Turing.MultiTapeTM

/-- Canonical upstream bit-circuit homomorphic encryption scheme from `CslibFrontier`
(corresponding to the bit-circuit instance of §3.2, `main.tex:132-140`). -/
abbrev BitHEScheme : Type := Cslib.Crypto.Homomorphic.Scheme

/-- A typed public-key homomorphic encryption scheme `HE = (KeyGen, Enc, Eval, Dec)` over
`ProbComp` (§3.2, `main.tex:132-140`), paired with its plaintext evaluation semantics `evalPlain`
and permitted circuit/function family `permitted`. -/
@[ext] structure HEScheme (PK EVK SK Msg Ct Fn : Type*) where
  /-- Key generation `(pk, evk, sk) ← HE.KeyGen(1^λ)` (`main.tex:136`). -/
  keyGen : ℕ → ProbComp (PK × EVK × SK)
  /-- Public-key encryption `c ← HE.Enc(pk, x)` (`main.tex:137`). -/
  encrypt : ℕ → PK → Msg → ProbComp Ct
  /-- Homomorphic evaluation `c_f ← HE.Eval(evk, f, c_1, ..., c_n)` (`main.tex:138`). -/
  eval : ℕ → EVK → Fn → List Ct → ProbComp Ct
  /-- Secret-key decryption `HE.Dec(sk, c) → x` (`main.tex:139`). -/
  decrypt : ℕ → SK → Ct → Msg
  /-- Plaintext semantics of the function `f` evaluated homomorphically. -/
  evalPlain : Fn → List Msg → Msg
  /-- Family of functions `(f, arity)` permitted for homomorphic evaluation at parameter `n`. -/
  permitted : ℕ → Fn → ℕ → Prop

namespace HEScheme

variable {PK EVK SK Msg Ct Fn : Type*} (E : HEScheme PK EVK SK Msg Ct Fn)

/-- Pointwise fresh HE encryption relation matching `xs` to supported fresh ciphertexts `cs`. -/
def FreshInputs (n : ℕ) (pk : PK) (xs : List Msg) (cs : List Ct) : Prop :=
  List.Forall₂ (fun x c ↦ c ∈ (ProbComp.eval (E.encrypt n pk x)).support) xs cs

/-- Pointwise ciphertext validity relation: each ciphertext in `cs` decrypts under `sk` to the
corresponding plaintext in `xs`. This accommodates both fresh HE ciphertexts and transciphered
ciphertexts produced by `HHE.Decomp`. -/
def ValidCiphertexts (n : ℕ) (sk : SK) (xs : List Msg) (cs : List Ct) : Prop :=
  List.Forall₂ (fun x c ↦ E.decrypt n sk c = x) xs cs

/-- Characterization of `ValidCiphertexts` as a pointwise decryption relation. -/
theorem validCiphertexts_iff {n : ℕ} {sk : SK} {xs : List Msg} {cs : List Ct} :
    E.ValidCiphertexts n sk xs cs ↔ List.Forall₂ (fun x c ↦ E.decrypt n sk c = x) xs cs := by
  rfl

/-- Valid ciphertext lists have the same length as their corresponding plaintext lists. -/
theorem ValidCiphertexts.length_eq {n : ℕ} {sk : SK} {xs : List Msg} {cs : List Ct}
    (h : E.ValidCiphertexts n sk xs cs) : xs.length = cs.length :=
  List.Forall₂.length_eq h

/-- Fresh-input correctness of a homomorphic encryption scheme: fresh ciphertexts decrypt to their
plaintexts, and homomorphic evaluation of permitted functions on fresh ciphertexts decrypts to
`evalPlain`. -/
structure FreshCorrect : Prop where
  /-- Every supported fresh ciphertext decrypts to the encrypted plaintext. -/
  decrypt_encrypt : ∀ n pk evk sk, (pk, evk, sk) ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ x c, c ∈ (ProbComp.eval (E.encrypt n pk x)).support → E.decrypt n sk c = x
  /-- Homomorphic evaluation of a permitted function on fresh ciphertexts decrypts to
  `E.evalPlain f xs`. -/
  decrypt_eval_fresh : ∀ n pk evk sk, (pk, evk, sk) ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ f xs cs, E.permitted n f xs.length → E.FreshInputs n pk xs cs →
      ∀ c, c ∈ (ProbComp.eval (E.eval n evk f cs)).support →
        E.decrypt n sk c = E.evalPlain f xs

/-- Full correctness of a homomorphic encryption scheme on arbitrary valid ciphertexts (including
transciphered ciphertexts output by `HHE.Decomp`). -/
structure Correct : Prop where
  /-- Every supported fresh ciphertext decrypts to the encrypted plaintext. -/
  decrypt_encrypt : ∀ n pk evk sk, (pk, evk, sk) ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ x c, c ∈ (ProbComp.eval (E.encrypt n pk x)).support → E.decrypt n sk c = x
  /-- Homomorphic evaluation of a permitted function on valid ciphertexts decrypts to
  `E.evalPlain f xs`. -/
  decrypt_eval : ∀ n pk evk sk, (pk, evk, sk) ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ f xs cs, E.permitted n f xs.length → E.ValidCiphertexts n sk xs cs →
      ∀ c, c ∈ (ProbComp.eval (E.eval n evk f cs)).support →
        E.decrypt n sk c = E.evalPlain f xs

/-- Fresh encryptions are valid ciphertexts whenever `decrypt_encrypt` holds at `(pk, sk)`. -/
theorem freshInputs_imp_validCiphertexts {n : ℕ} {pk : PK} {sk : SK}
    (hdec : ∀ x c, c ∈ (ProbComp.eval (E.encrypt n pk x)).support → E.decrypt n sk c = x)
    {xs : List Msg} {cs : List Ct} (hfresh : E.FreshInputs n pk xs cs) :
    E.ValidCiphertexts n sk xs cs :=
  hfresh.imp fun _ _ hc ↦ hdec _ _ hc

/-- Full correctness implies fresh-input correctness. -/
theorem Correct.toFreshCorrect {E : HEScheme PK EVK SK Msg Ct Fn} (h : E.Correct) :
    E.FreshCorrect where
  decrypt_encrypt := h.decrypt_encrypt
  decrypt_eval_fresh n pk evk sk hkey f xs cs hperm hfresh c hc :=
    h.decrypt_eval n pk evk sk hkey f xs cs hperm
      (hfresh.imp fun _ _ hci ↦ h.decrypt_encrypt n pk evk sk hkey _ _ hci) c hc

/-- Canonical embedding of `Cslib.Crypto.Homomorphic.Scheme` into `HEScheme`, identifying `evk`
with `pk` and using Boolean circuit evaluation as `evalPlain`. -/
def ofBitScheme (B : BitHEScheme) :
    HEScheme (List Bool) (List Bool) (List Bool) Bool (List Bool)
      (Σ m, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature m 1) where
  keyGen n := (fun ks ↦ (ks.1, ks.1, ks.2)) <$> B.keyGen n
  encrypt := B.encrypt
  eval := B.evaluate
  decrypt := B.decrypt
  evalPlain C bits :=
    C.2.eval Cslib.Circuits.Boolean.interpretation (Cslib.BitString.ofList C.1 bits) 0
  permitted n C arity := B.permitted n C ∧ arity = C.1

/-- `Cslib.Crypto.Homomorphic.Scheme.Correct` lifts directly to `HEScheme.FreshCorrect` for
`ofBitScheme`. -/
theorem ofBitScheme_freshCorrect {B : BitHEScheme} (hB : B.Correct) :
    (ofBitScheme B).FreshCorrect where
  decrypt_encrypt n pk evk sk hkey b c hc := by
    simp only [ofBitScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkey
    obtain ⟨keys, hkeys, hEq⟩ := hkey
    cases hEq
    exact hB.decrypt_encrypt n keys hkeys b c hc
  decrypt_eval_fresh n pk evk sk hkey C bits inputs hperm hfresh c hc := by
    simp only [ofBitScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkey
    obtain ⟨keys, hkeys, hEq⟩ := hkey
    cases hEq
    exact hB.decrypt_evaluate n keys hkeys C hperm.1 bits inputs hperm.2 hfresh c hc

end HEScheme

/-- A typed symmetric-key encryption scheme `SKE = (Gen, Enc, Dec)` over `ProbComp`
(§3.3, `main.tex:146, 157-160`). -/
@[ext] structure SKEScheme (Key Msg SymCt : Type*) where
  /-- Symmetric key generation `K ← SKE.Gen(1^λ)` (`main.tex:157`). -/
  keyGen : ℕ → ProbComp Key
  /-- Symmetric encryption `c ← SKE.Enc(K, x)` (`main.tex:160`). -/
  encrypt : ℕ → Key → Msg → ProbComp SymCt
  /-- Symmetric decryption `SKE.Dec(K, c) → x`. -/
  decrypt : ℕ → Key → SymCt → Msg

namespace SKEScheme

variable {Key Msg SymCt : Type*} (S : SKEScheme Key Msg SymCt)

/-- Correctness of a symmetric-key encryption scheme: every supported encryption under every
supported symmetric key decrypts to the original message. -/
structure Correct : Prop where
  /-- Supported symmetric ciphertexts decrypt to their plaintext under supported keys. -/
  decrypt_encrypt : ∀ n k, k ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ x c, c ∈ (ProbComp.eval (S.encrypt n k x)).support → S.decrypt n k c = x

/-- View a fixed-parameter slice of `SKEScheme` as an upstream `Cslib.Crypto.Cipher`. -/
def toCipher {Key Msg SymCt : Type} (S : SKEScheme Key Msg SymCt) (n : ℕ) :
    Cipher Key Msg SymCt where
  encrypt k x := S.encrypt n k x
  decrypt k c := some (S.decrypt n k c)

/-- If every key decrypts every ciphertext produced under it, `toCipher` satisfies
`Cslib.Crypto.Cipher.Correct`. -/
theorem toCipher_correct {Key Msg SymCt : Type} (S : SKEScheme Key Msg SymCt) (n : ℕ)
    (h : ∀ k x c, c ∈ (ProbComp.eval (S.encrypt n k x)).support → S.decrypt n k c = x) :
    (S.toCipher n).Correct := by
  intro k x c hc
  simp only [toCipher, h k x c hc]

end SKEScheme

/-- A Hybrid Homomorphic Encryption scheme `HHE = (KeyGen, Enc, Decomp, Eval, Dec)`
(§3.3, `main.tex:146-168`), combining a public-key `HEScheme` and a symmetric-key `SKEScheme` with
homomorphic key encryption `encKey` and server-side transciphering `decomp`. -/
@[ext] structure HHEScheme (PK EVK SK Key KeyCt Msg SymCt Ct Fn : Type*) where
  /-- Underlying public-key homomorphic encryption scheme `HE`. -/
  he : HEScheme PK EVK SK Msg Ct Fn
  /-- Underlying symmetric-key encryption scheme `SKE`. -/
  ske : SKEScheme Key Msg SymCt
  /-- Homomorphic encryption of a symmetric key `c_K ← HE.Enc(pk, K)` (`main.tex:159`). -/
  encKey : ℕ → PK → Key → ProbComp KeyCt
  /-- Transciphering `c' ← HHE.Decomp(evk, c, c_K)` converting symmetric ciphertexts into
  homomorphic ciphertexts (`main.tex:162`). -/
  decomp : ℕ → EVK → SymCt → KeyCt → ProbComp Ct

namespace HHEScheme

universe u v

variable {PK EVK SK Msg Ct Fn : Type v} {Key KeyCt SymCt : Type u}
  (H : HHEScheme PK EVK SK Key KeyCt Msg SymCt Ct Fn)

/-- `HHE.KeyGen(1^λ)` outputs the underlying HE key triple `(pk, evk, sk)` (`main.tex:152`). -/
def keyGen (n : ℕ) : ProbComp (PK × EVK × SK) := H.he.keyGen n

/-- `HHE.KeyGen` agrees with `HE.KeyGen`. -/
theorem keyGen_eq (n : ℕ) : H.keyGen n = H.he.keyGen n := by rfl

/-- `HHE.Enc(pk, x)` executes the three steps of `main.tex:155-161`: sample `K ← SKE.Gen`,
homomorphically encrypt the key `c_K ← HE.Enc(pk, K)`, and symmetrically encrypt the message
`c ← SKE.Enc(K, x)`, returning `(c_K, c)`. -/
def encrypt (n : ℕ) (pk : PK) (x : Msg) : ProbComp (KeyCt × SymCt) := do
  let k ← H.ske.keyGen n
  let cK ← H.encKey n pk k
  let c ← H.ske.encrypt n k x
  pure (cK, c)

/-- `HHE.Eval(evk, f, cs')` delegates homomorphic evaluation to `HE.Eval` (`main.tex:164`). -/
def eval (n : ℕ) (evk : EVK) (f : Fn) (cs' : List Ct) : ProbComp Ct :=
  H.he.eval n evk f cs'

/-- `HHE.Eval` delegates to `HE.Eval`. -/
theorem eval_eq (n : ℕ) (evk : EVK) (f : Fn) (cs' : List Ct) :
    H.eval n evk f cs' = H.he.eval n evk f cs' := by rfl

/-- `HHE.Dec(sk, c'_eval)` delegates decryption to `HE.Dec` (`main.tex:166`). -/
def decrypt (n : ℕ) (sk : SK) (c : Ct) : Msg :=
  H.he.decrypt n sk c

/-- `HHE.Dec` delegates to `HE.Dec`. -/
theorem decrypt_eq (n : ℕ) (sk : SK) (c : Ct) :
    H.decrypt n sk c = H.he.decrypt n sk c := by rfl

/-- Multi-client HHE encryption: each client independently samples a fresh symmetric key `K_i`,
encrypts `K_i` under `pk`, and encrypts its plaintext `x_i` under `K_i` (§4.1, `main.tex:223`). -/
def encryptMany (n : ℕ) (pk : PK) (xs : List Msg) : ProbComp (List (KeyCt × SymCt)) :=
  xs.mapM (H.encrypt n pk)

/-- Server-side transciphering of a list of client `(c_{K_i}, c_i)` pairs via `HHE.Decomp`
(§4.1, `main.tex:226`). -/
def decompMany (n : ℕ) (evk : EVK) (pairs : List (KeyCt × SymCt)) : ProbComp (List Ct) :=
  pairs.mapM fun p ↦ H.decomp n evk p.2 p.1

/-- Transciphering correctness of `HHE.Decomp`: given any supported HE key triple `(pk, evk, sk)`,
symmetric key `k`, encrypted key `cK`, and symmetric ciphertext `c`, every supported output `c'` of
`HHE.Decomp(evk, c, cK)` decrypts under `sk` to `SKE.Dec(k, c)` (`main.tex:162`). -/
structure DecompCorrect : Prop where
  /-- Supported transciphered ciphertexts decrypt under `sk` to the symmetric decryption. -/
  decrypt_decomp : ∀ n pk evk sk, (pk, evk, sk) ∈ (ProbComp.eval (H.keyGen n)).support →
    ∀ k, k ∈ (ProbComp.eval (H.ske.keyGen n)).support →
    ∀ cK, cK ∈ (ProbComp.eval (H.encKey n pk k)).support →
    ∀ x c, c ∈ (ProbComp.eval (H.ske.encrypt n k x)).support →
    ∀ c', c' ∈ (ProbComp.eval (H.decomp n evk c cK)).support →
      H.decrypt n sk c' = H.ske.decrypt n k c

/-- Single-message HHE transciphering correctness: encrypting `x` with `HHE.Enc` and applying
`HHE.Decomp` yields a homomorphic ciphertext decrypting to `x` under `HHE.Dec`. -/
theorem decomp_encrypt_decrypt_eq (hske : H.ske.Correct) (hdecomp : H.DecompCorrect)
    {n : ℕ} {pk : PK} {evk : EVK} {sk : SK}
    (hkey : (pk, evk, sk) ∈ (ProbComp.eval (H.keyGen n)).support)
    {x : Msg} {pair : KeyCt × SymCt}
    (hpair : pair ∈ (ProbComp.eval (H.encrypt n pk x)).support)
    {c' : Ct} (hc' : c' ∈ (ProbComp.eval (H.decomp n evk pair.2 pair.1)).support) :
    H.decrypt n sk c' = x := by
  simp only [encrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hpair
  rcases hpair with ⟨k, hk, cK, hcK, c, hc, rfl⟩
  rw [hdecomp.decrypt_decomp n pk evk sk hkey k hk cK hcK x c hc c' hc',
    hske.decrypt_encrypt n k hk x c hc]

private theorem mem_support_mapM_iff {α : Type*} {β : Type u}
    (f : α → ProbComp β) : ∀ (xs : List α) (ys : List β),
    ys ∈ (ProbComp.eval (xs.mapM f)).support ↔
      List.Forall₂ (fun x y ↦ y ∈ (ProbComp.eval (f x)).support) xs ys
  | [], ys => by
      simp only [List.mapM_nil, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        List.forall₂_nil_left_iff]
  | x :: xs, ys => by
      simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, List.forall₂_cons_left_iff]
      constructor
      · rintro ⟨y, hy, zs, hzs, rfl⟩
        exact ⟨y, zs, hy, (mem_support_mapM_iff f xs zs).mp hzs, rfl⟩
      · rintro ⟨y, zs, hy, hzs, rfl⟩
        exact ⟨y, hy, zs, (mem_support_mapM_iff f xs zs).mpr hzs, rfl⟩

private theorem forall₂_compose {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ},
      List.Forall₂ R xs ys → List.Forall₂ S ys zs →
      (∀ a b c, R a b → S b c → T a c) → List.Forall₂ T xs zs
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ hr, .cons h₂ hs, hcomp =>
      .cons (hcomp _ _ _ h₁ h₂) (forall₂_compose hr hs hcomp)

/-- Multi-input transciphering produces pointwise valid HE ciphertexts for `xs`. -/
theorem decompMany_encryptMany_validCiphertexts (hske : H.ske.Correct) (hdecomp : H.DecompCorrect)
    {n : ℕ} {pk : PK} {evk : EVK} {sk : SK}
    (hkey : (pk, evk, sk) ∈ (ProbComp.eval (H.keyGen n)).support)
    {xs : List Msg} {pairs : List (KeyCt × SymCt)} {cs' : List Ct}
    (hpairs : pairs ∈ (ProbComp.eval (H.encryptMany n pk xs)).support)
    (hcs' : cs' ∈ (ProbComp.eval (H.decompMany n evk pairs)).support) :
    H.he.ValidCiphertexts n sk xs cs' := by
  rw [encryptMany, mem_support_mapM_iff] at hpairs
  rw [decompMany, mem_support_mapM_iff] at hcs'
  exact forall₂_compose hpairs hcs' fun _ _ _ hpair hc' ↦
    H.decomp_encrypt_decrypt_eq hske hdecomp hkey hpair hc'

/-- **End-to-end correctness of Hybrid Homomorphic Encryption** (§3.3, `main.tex:146-168`):
for any supported key triple `(pk, evk, sk)`, any plaintext list `xs`, and any permitted function
`f` of arity `xs.length`, running `HHE.Enc` per input, `HHE.Decomp` on each ciphertext pair,
`HHE.Eval` on the resulting homomorphic ciphertexts, and `HHE.Dec` recovers `H.he.evalPlain f xs`.
-/
theorem eval_correct (hhe : H.he.Correct) (hske : H.ske.Correct) (hdecomp : H.DecompCorrect)
    {n : ℕ} {pk : PK} {evk : EVK} {sk : SK}
    (hkey : (pk, evk, sk) ∈ (ProbComp.eval (H.keyGen n)).support)
    {f : Fn} {xs : List Msg} (hperm : H.he.permitted n f xs.length)
    {pairs : List (KeyCt × SymCt)}
    (hpairs : pairs ∈ (ProbComp.eval (H.encryptMany n pk xs)).support)
    {cs' : List Ct}
    (hcs' : cs' ∈ (ProbComp.eval (H.decompMany n evk pairs)).support)
    {cEval : Ct}
    (hcEval : cEval ∈ (ProbComp.eval (H.eval n evk f cs')).support) :
    H.decrypt n sk cEval = H.he.evalPlain f xs := by
  have hvalid := H.decompMany_encryptMany_validCiphertexts hske hdecomp hkey hpairs hcs'
  exact hhe.decrypt_eval n pk evk sk hkey f xs cs' hperm hvalid cEval hcEval

end HHEScheme

/-! ### Computational IND-CPA and Multi-Client Security of Word-Level HHE Encryption -/

/-- Word-level `HHE.Enc` (§3.3, `main.tex:155-161`) realized via canonical `CslibFrontier` KEM–DEM
composition: sample a uniform `keyLen n`-bit symmetric key `K`, encrypt `K` under the public-key
`HE` encryption algorithm (`encryptKeyEncaps`), encrypt the message word under `K` via `skeEncrypt`,
and frame the pair `(c_K, c)` via `hybridEncrypt`. -/
@[expose] noncomputable def hheWordEncrypt (keyLen : ℕ → ℕ)
    (heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (pk msg : List Bool) : ProbComp (List Bool) :=
  hybridEncrypt (encryptKeyEncaps keyLen heEncrypt) skeEncrypt n pk msg

/-- Word-level HHE encryption is uniform strict PPT whenever `keyLen`, `heEncrypt`, and
`skeEncrypt` are. -/
@[fun_prop] theorem isPPTOn_hheWordEncrypt {keyLen : ℕ → ℕ}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hhe : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hske : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p ↦ hheWordEncrypt keyLen heEncrypt skeEncrypt p.1 p.2.1 p.2.2) :=
  isPPTOn_hybridEncrypt (isPPTOn_encryptKeyEncaps hkeyLen hhe) hske

/-- Length bound on supported `hheWordEncrypt` ciphertexts given separate ciphertext length bounds
on the underlying `HE` and `SKE` encryption algorithms. -/
theorem length_of_mem_support_hheWordEncrypt {keyLen heCtBound skeCtBound : ℕ → ℕ}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheLen : ∀ n pk k c, c ∈ (ProbComp.eval (heEncrypt n pk k)).support → c.length ≤ heCtBound n)
    (hskeLen : ∀ n k msg c, c ∈ (ProbComp.eval (skeEncrypt n k msg)).support →
      c.length ≤ skeCtBound n)
    {n : ℕ} {pk msg ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (hheWordEncrypt keyLen heEncrypt skeEncrypt n pk msg)).support) :
    ct.length ≤ 2 * heCtBound n + 1 + skeCtBound n := by
  simp only [hheWordEncrypt, hybridEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨⟨k, ctKem⟩, hkc, ctDem, hctDem, rfl⟩
  simp only [encryptKeyEncaps, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkc
  rcases hkc with ⟨k', _, ctKem', hctKem', hEq⟩
  cases hEq
  rw [length_encPair]
  simp only [encBits_apply]
  have h1 := hheLen n pk k ctKem hctKem'
  have h2 := hskeLen n k msg ctDem hctDem
  omega

/-- **Single-challenge IND-CPA security of word-level HHE encryption** (§3.3, §4.2):
if the underlying public-key `HE` encryption is `WordINDCPA` and the symmetric cipher `SKE` is
one-time `DEMOneTimeKeyWordINDCPA` at key length `keyLen`, then `hheWordEncrypt` satisfies
`WordINDCPA`. -/
theorem hheWordEncrypt_wordINDCPA {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hskeSec : DEMOneTimeKeyWordINDCPA keyLen skeEncrypt)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hskePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2)) :
    WordINDCPA keyGen (hheWordEncrypt keyLen heEncrypt skeEncrypt) := by
  have hkem : KEMINDCPA keyLen keyGen (encryptKeyEncaps keyLen heEncrypt) :=
    hheSec.kemINDCPA_encryptKeyEncaps hkeyLen
  have hvalid : ComputableInPolyTime
      (fun ⟨_n, _pk, m₀, m₁⟩ ↦ m₀.length == m₁.length)
      (encChallengePairInput encBits) encBool := by
    let hm := (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).snd'
    exact hm.fst'.length_bits_comp.beq hm.snd'.length_bits_comp
  exact hkem.hybrid_indcpaOn hskeSec hvalid (fun _ _ _ _ ↦ rfl) hkeyGen
    (isPPTOn_encryptKeyEncaps hkeyLen hhePPT) hskePPT

/-- **Encryption-oracle IND-CPA security of word-level HHE encryption** (`WordINDCPAOracle`):
a semi-honest adversary with access to `pk` and an encryption oracle has negligible distinguishing
advantage against `hheWordEncrypt`. -/
theorem hheWordEncrypt_wordINDCPAOracle {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hskeSec : DEMOneTimeKeyWordINDCPA keyLen skeEncrypt)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hskePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2)) :
    WordINDCPAOracle keyGen (hheWordEncrypt keyLen heEncrypt skeEncrypt) :=
  (hheWordEncrypt_wordINDCPA hheSec hskeSec hkeyLen hkeyGen hhePPT hskePPT).wordINDCPAOracle
    (isPPTOn_hheWordEncrypt hkeyLen hhePPT hskePPT)

private theorem polynomiallyBounded_hheCtBound {heCtBound skeCtBound : ℕ → ℕ}
    (hhe : Cslib.PolynomiallyBounded heCtBound)
    (hske : Cslib.PolynomiallyBounded skeCtBound) :
    Cslib.PolynomiallyBounded (fun n ↦ 2 * heCtBound n + 1 + skeCtBound n) := by
  fun_prop

/-- **Multi-client / multi-round semi-honest server privacy (`WordLoRINDCPA`)** (§4.1–§4.2,
`main.tex:221-237`): for any unary-polynomial number `Q(λ)` of adaptive client uploads (each with
its own fresh symmetric key `K_i` encrypted under `pk` and local model encrypted under `K_i`),
`WordINDCPA` of `HE` and `DEMOneTimeKeyWordINDCPA` of `SKE` (with polynomially bounded ciphertext
lengths) guarantee that the server's entire `Q(λ)`-client transcript is computationally
indistinguishable across equal-length client update pairs. -/
theorem hheWordEncrypt_wordLoRINDCPA {keyLen Q heCtBound skeCtBound : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hskeSec : DEMOneTimeKeyWordINDCPA keyLen skeEncrypt)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hskePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2))
    (hheBound : Cslib.PolynomiallyBounded heCtBound)
    (hheLen : ∀ n pk k c, c ∈ (ProbComp.eval (heEncrypt n pk k)).support → c.length ≤ heCtBound n)
    (hskeBound : Cslib.PolynomiallyBounded skeCtBound)
    (hskeLen : ∀ n k msg c, c ∈ (ProbComp.eval (skeEncrypt n k msg)).support →
      c.length ≤ skeCtBound n)
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    WordLoRINDCPA keyGen (hheWordEncrypt keyLen heEncrypt skeEncrypt) Q :=
  (hheWordEncrypt_wordINDCPA hheSec hskeSec hkeyLen hkeyGen hhePPT hskePPT).wordLoRINDCPA
    (isPPTOn_hheWordEncrypt hkeyLen hhePPT hskePPT)
    (polynomiallyBounded_hheCtBound hheBound hskeBound)
    (fun _ _ _ _ hct ↦ length_of_mem_support_hheWordEncrypt hheLen hskeLen hct)
    hQ

/-- **Bit-level FHE lifting theorem**: any single-bit `INDCPA` homomorphic encryption scheme
`E : BitHEScheme` (`Cslib.Crypto.Homomorphic.Scheme`) with uniform strict-PPT `keyGen` and
`encrypt`, combined via `bitwiseEncrypt` with any one-time `DEMOneTimeKeyWordINDCPA` symmetric
cipher `skeEncrypt`, yields a `WordINDCPA` HHE encryption scheme. -/
theorem hheWordEncrypt_of_bitHE_wordINDCPA {keyLen : ℕ → ℕ}
    {E : BitHEScheme}
    {skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hE : INDCPA E.keyGen E.encrypt)
    (hskeSec : DEMOneTimeKeyWordINDCPA keyLen skeEncrypt)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBool) encBits (fun p ↦ E.encrypt p.1 p.2.1 p.2.2))
    (hskePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2)) :
    WordINDCPA E.keyGen (hheWordEncrypt keyLen (bitwiseEncrypt E.encrypt) skeEncrypt) :=
  hheWordEncrypt_wordINDCPA
    (hE.wordINDCPA_bitwiseEncrypt hkeyGen hhePPT)
    hskeSec hkeyLen hkeyGen
    (isPPTOn_bitwiseEncrypt hhePPT) hskePPT

/-- Concrete instantiation of `hheWordEncrypt_wordINDCPA` using `CslibFrontier`'s word one-time
pad DEM `otpWordEncrypt` (`keyLen n = n`), discharging symmetric DEM security unconditionally. -/
theorem hheWordEncrypt_otp_wordINDCPA
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2)) :
    WordINDCPA keyGen (hheWordEncrypt (fun n ↦ n) heEncrypt otpWordEncrypt) :=
  hheWordEncrypt_wordINDCPA hheSec demOneTimeWordINDCPA_otpWordEncrypt
    ComputableInPolyTime.id' hkeyGen hhePPT isPPTOn_otpWordEncrypt

/-- Concrete multi-client instantiation of `hheWordEncrypt_wordLoRINDCPA` using `otpWordEncrypt`:
for any polynomial client/round count `Q`, `WordINDCPA` of `HE` (with polynomially bounded
ciphertexts) unconditionally implies `WordLoRINDCPA` multi-client HHE security. -/
theorem hheWordEncrypt_otp_wordLoRINDCPA {Q heCtBound : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hheBound : Cslib.PolynomiallyBounded heCtBound)
    (hheLen : ∀ n pk k c, c ∈ (ProbComp.eval (heEncrypt n pk k)).support → c.length ≤ heCtBound n)
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    WordLoRINDCPA keyGen (hheWordEncrypt (fun n ↦ n) heEncrypt otpWordEncrypt) Q := by
  have hotpBound : Cslib.PolynomiallyBounded (fun n : ℕ ↦ n) := by fun_prop
  have hotpLen : ∀ n k msg c, c ∈ (ProbComp.eval (otpWordEncrypt n k msg)).support →
      c.length ≤ n := by
    intro n k msg c hc
    simp only [otpWordEncrypt, otpKeyWordEncrypt, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hc
    subst hc
    simp [Cslib.BitString.length_listXor]
  exact hheWordEncrypt_wordLoRINDCPA hheSec demOneTimeWordINDCPA_otpWordEncrypt
    ComputableInPolyTime.id' hkeyGen hhePPT isPPTOn_otpWordEncrypt
    hheBound hheLen hotpBound hotpLen hQ

end Papers.arxiv_2507_14853
