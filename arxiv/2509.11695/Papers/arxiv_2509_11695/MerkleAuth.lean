module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Herzinger, Linus Heise, Daniel
   Loebenberger, Matthias Söllner, "Time-Based State-Management of Hash-Based Signature CAs for
   VPN-Authentication", arXiv:2509.11695, https://arxiv.org/abs/2509.11695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11695.Schedule
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.GetD

/-!
# XMSS CA Merkle-Tree Authentication, WOTS+ Verification, and Peer Checks (`arXiv:2509.11695`)

This module connects the XMSS CA root anchor, WOTS+ one-time signature verification over the
certificate's To-Be-Signed (TBS) payload, and peer certificate verification rules of Sections 3.1
and 3.2.1 (`main.tex:132-133, 214, 244-248, 281-282, 579-582`) to the Merkle-tree
position-binding and Winternitz domination-free encoding infrastructure of `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2509_11695.leafCertTBS`: injective binary encoding of a `LeafCert`'s TBS payload
  `(xmssIndex, notBefore, notAfter, subjectPubKey)`.
* `Papers.arxiv_2509_11695.WotsParams`, `wotsChain`, `wotsPkOfSk`, `wotsSign`, `wotsVerify`:
  WOTS+ one-time signature scheme using `Cslib.Crypto.OneTimeSignature.winternitzDigitList`.
* `Papers.arxiv_2509_11695.XMSSLeafAuth`: verifies that an XMSS OTS leaf public key
  authenticates at leaf index `idx < 2 ^ h` against `XMSS-Root` via `Cslib.Crypto.merkleVerify`.
* `Papers.arxiv_2509_11695.PeerAcceptsCert`, `PeerAcceptsCertWithOverlap`: peer-side certificate
  verification combining Merkle leaf authentication against `caRoot`, WOTS+ verification over
  `leafCertTBS c`, and active signed time-schedule enforcement (`main.tex:453-459, 579-582`).

## Main results

* `wotsVerify_sign`: completeness of WOTS+ signing and verification.
* `wots_domination_free_of_distinct_tbs`: distinct TBS payloads cannot dominate one another in
  Winternitz digits unless `H k` collides on the payloads.
* `xmssLeafAuth_lt_two_pow`, `xmssLeafAuth_honest_complete`,
  `xmssLeafAuth_collision_of_distinct_keys`, `xmssLeafAuth_collision_against_honest_tree`,
  `xmss_ca_merkle_position_binding`: Merkle authentication completeness and binding.
* `peerAcceptsCert_honest_complete`, `peerAcceptsCert_isValidAt`, `peerAcceptsCert_unique_index`,
  `peerAcceptsCert_rejects_prior_after_update`, `peerAcceptsCertWithOverlap_at_most_two`:
  end-to-end peer verification completeness, validity, overlap multiplicity, and permanent
  rejection of prior certificates after schedule updates (`main.tex:574-582`).
-/

public section

namespace Papers.arxiv_2509_11695

open Cslib Cslib.Crypto Cslib.Crypto.OneTimeSignature Cslib.BitString Turing.MultiTapeTM

/-! ### Certificate TBS Encoding and WOTS+ One-Time Signatures -/

/-- Canonical injective encoding of a `LeafCert`'s To-Be-Signed (TBS) payload
`(xmssIndex, notBefore, notAfter, subjectPubKey)` (`fig:rsa_cert_struct`, `main.tex:250-298`).
The auxiliary ghost field `issueTime` is excluded because it is not part of the signed X.509
certificate body. -/
@[expose]
def leafCertTBS (c : LeafCert) : List Bool :=
  encPair encNat (encPair encNat (encPair encNat encBits))
    (c.xmssIndex, c.notBefore, c.notAfter, c.subjectPubKey)

/-- `leafCertTBS` uniquely determines all signed certificate fields
`(xmssIndex, notBefore, notAfter, subjectPubKey)`. -/
theorem leafCertTBS_eq_iff (c₁ c₂ : LeafCert) :
    leafCertTBS c₁ = leafCertTBS c₂ ↔
      c₁.xmssIndex = c₂.xmssIndex ∧
      c₁.notBefore = c₂.notBefore ∧
      c₁.notAfter = c₂.notAfter ∧
      c₁.subjectPubKey = c₂.subjectPubKey := by
  unfold leafCertTBS
  rw [(encPair encNat (encPair encNat (encPair encNat encBits))).injective.eq_iff]
  simp [Prod.ext_iff]

/-- Winternitz One-Time Signature Plus (WOTS+) parameter bundle (`w = d + 1`, `n0` message-digest
chains, `n1` complement-checksum chains satisfying Boneh–Shoup Lemma 14.5). -/
@[ext]
structure WotsParams where
  /-- Maximum chain length `d = w - 1` (`0 < d`, e.g., `15` for `w = 16`). -/
  d : ℕ
  /-- Number of base-`(d + 1)` message-digest chains. -/
  n0 : ℕ
  /-- Number of base-`(d + 1)` checksum chains. -/
  n1 : ℕ
  /-- Positive chain length `0 < d`. -/
  hd : 0 < d
  /-- Checksum capacity condition `d * n0 < (d + 1) ^ n1`. -/
  hchk : d * n0 < (d + 1) ^ n1
  deriving DecidableEq, Repr

namespace WotsParams

/-- Total number of WOTS+ hash chains `n0 + n1`. -/
@[expose]
def len (p : WotsParams) : ℕ :=
  p.n0 + p.n1

end WotsParams

/-- WOTS+ step-indexed hash chain iterating `F chainIdx (start + j)` for `steps` steps
starting from `x` (`RFC 8391` §3.1.2). -/
@[expose]
def wotsChain (F : ℕ → ℕ → List Bool → List Bool) (chainIdx start : ℕ) :
    ℕ → List Bool → List Bool
  | 0, x => x
  | s + 1, x => F chainIdx (start + s) (wotsChain F chainIdx start s x)

/-- Composing two contiguous WOTS+ chain segments yields the combined chain. -/
theorem wotsChain_add (F : ℕ → ℕ → List Bool → List Bool) (chainIdx start s₁ s₂ : ℕ)
    (x : List Bool) :
    wotsChain F chainIdx (start + s₁) s₂ (wotsChain F chainIdx start s₁ x) =
      wotsChain F chainIdx start (s₁ + s₂) x := by
  induction s₂ with
  | zero => rfl
  | succ s₂ ih =>
    simp only [wotsChain, ih, Nat.add_assoc]
    rfl

/-- Winternitz message-and-checksum digit list for TBS payload `tbs` hashed under `H k`, built
directly from `Cslib.Crypto.OneTimeSignature.winternitzDigitList`. -/
@[expose]
def wotsMessageDigits (p : WotsParams) (H : List Bool → List Bool → List Bool)
    (k tbs : List Bool) : List ℕ :=
  winternitzDigitList p.d p.n0 p.n1 (binaryValue (H k tbs))

/-- Length of `wotsMessageDigits` equals `p.len = p.n0 + p.n1`. -/
@[simp]
theorem wotsMessageDigits_length (p : WotsParams) (H : List Bool → List Bool → List Bool)
    (k tbs : List Bool) :
    (wotsMessageDigits p H k tbs).length = p.len := by
  have _ := p.n0
  rw [wotsMessageDigits, winternitzDigitList_length, WotsParams.len]

/-- Derive the WOTS+ leaf public key blocks `[chain_0(sk_0, d), ..., chain_{len-1}(sk_{len-1}, d)]`
from secret key blocks `sk`. -/
@[expose]
def wotsPkOfSk (p : WotsParams) (F : ℕ → ℕ → List Bool → List Bool)
    (sk : List (List Bool)) : List (List Bool) :=
  (List.finRange p.len).map fun i ↦ wotsChain F i.val 0 p.d (sk.getD i.val [])

/-- Sign a TBS payload `tbs` with WOTS+ secret key blocks `sk` by advancing chain `i` by
`digits[i]` steps. -/
@[expose]
def wotsSign (p : WotsParams) (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (sk : List (List Bool))
    (tbs : List Bool) : List (List Bool) :=
  let digits := wotsMessageDigits p H k tbs
  (List.finRange p.len).map fun i ↦
    wotsChain F i.val 0 (digits.getD i.val 0) (sk.getD i.val [])

/-- Deterministically verify a WOTS+ signature `otsSig` on TBS payload `tbs` against WOTS+ public
key blocks `otsPk` by completing the remaining `p.d - c` chain steps on every chain `i`. -/
@[expose]
def wotsVerify (p : WotsParams) (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (otsPk : List (List Bool)) (tbs : List Bool)
    (otsSig : List (List Bool)) : Bool :=
  let digits := wotsMessageDigits p H k tbs
  otsPk.length == p.len &&
  otsSig.length == p.len &&
  (List.finRange p.len).all fun i ↦
    let c := digits.getD i.val 0
    decide (c ≤ p.d) &&
    (wotsChain F i.val c (p.d - c) (otsSig.getD i.val []) == otsPk.getD i.val [])

/-- Canonical encoding of WOTS+ leaf public key blocks into a `List Bool` Merkle-tree leaf. -/
@[expose]
def wotsEncodePk (otsPk : List (List Bool)) : List Bool :=
  encList encBits otsPk

/-- **Completeness of WOTS+ Signing and Verification**: any signature produced by `wotsSign`
under `sk` passes `wotsVerify` against `wotsPkOfSk p F sk`. -/
theorem wotsVerify_sign (p : WotsParams) (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (sk : List (List Bool)) (tbs : List Bool) :
    wotsVerify p H k F (wotsPkOfSk p F sk) tbs (wotsSign p H k F sk tbs) = true := by
  unfold wotsVerify
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [wotsPkOfSk]
  · simp [wotsSign]
  · intro i
    have hi : i.val < (wotsMessageDigits p H k tbs).length := by
      simp
    have hget_dig : (wotsMessageDigits p H k tbs).getD i.val 0 =
        (winternitzDigits p.d p.n0 p.n1 (binaryValue (H k tbs))
          ⟨i.val, by simpa [WotsParams.len] using i.isLt⟩).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact getElem_winternitzDigitList p.d p.n0 p.n1 (binaryValue (H k tbs)) i.val hi
    have hcle : (wotsMessageDigits p H k tbs).getD i.val 0 ≤ p.d := by
      rw [hget_dig]
      exact Nat.lt_succ_iff.mp (Fin.isLt _)
    have hget_sig : (wotsSign p H k F sk tbs).getD i.val [] =
        wotsChain F i.val 0 ((wotsMessageDigits p H k tbs).getD i.val 0) (sk.getD i.val []) := by
      have hisig : i.val < (wotsSign p H k F sk tbs).length := by
        simp [wotsSign]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hisig, Option.getD_some]
      simp [wotsSign]
    have hget_pk : (wotsPkOfSk p F sk).getD i.val [] =
        wotsChain F i.val 0 p.d (sk.getD i.val []) := by
      have hipk : i.val < (wotsPkOfSk p F sk).length := by
        simp [wotsPkOfSk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hipk, Option.getD_some]
      simp [wotsPkOfSk]
    refine ⟨hcle, ?_⟩
    rw [hget_sig, hget_pk]
    have hadd := wotsChain_add F i.val 0 ((wotsMessageDigits p H k tbs).getD i.val 0)
      (p.d - (wotsMessageDigits p H k tbs).getD i.val 0) (sk.getD i.val [])
    rw [Nat.zero_add, Nat.add_sub_cancel' hcle] at hadd
    exact hadd

/-- **Winternitz One-Time Domination-Freeness for TBS Digests** (via
`Cslib.Crypto.OneTimeSignature.winternitzDigits_dominationFree`): when `H k` outputs `ℓ`-bit
digests with `2 ^ ℓ ≤ (p.d + 1) ^ p.n0`, any two distinct TBS payloads `tbs₁ ≠ tbs₂` either
collide under `H k` or admit a WOTS+ chain index `i` where `tbs₂`'s digit is strictly smaller
than `tbs₁`'s digit (requiring chain preimage inversion or collision to forge `tbs₂` from a
signature on `tbs₁`). -/
theorem wots_domination_free_of_distinct_tbs (p : WotsParams)
    (H : List Bool → List Bool → List Bool) (k : List Bool) {ℓ : ℕ}
    (hlen : ∀ x, (H k x).length = ℓ) (hpow : 2 ^ ℓ ≤ (p.d + 1) ^ p.n0)
    {tbs₁ tbs₂ : List Bool} (hne : tbs₁ ≠ tbs₂) :
    (H k tbs₁ = H k tbs₂ ∧ tbs₁ ≠ tbs₂) ∨
    ∃ i : Fin p.len,
      (wotsMessageDigits p H k tbs₂).getD i.val 0 <
        (wotsMessageDigits p H k tbs₁).getD i.val 0 := by
  by_cases hcol : H k tbs₁ = H k tbs₂
  · exact Or.inl ⟨hcol, hne⟩
  · right
    have hbv_ne : binaryValue (H k tbs₁) ≠ binaryValue (H k tbs₂) := by
      intro hbv
      exact hcol (binaryValue_injective_of_length_eq ((hlen tbs₁).trans (hlen tbs₂).symm) hbv)
    have hbound : ∀ d : {w : List Bool // w.length = ℓ}, binaryValue d.1 < (p.d + 1) ^ p.n0 := by
      intro ⟨w, hw⟩
      calc binaryValue w < 2 ^ w.length := binaryValue_lt_two_pow w
        _ = 2 ^ ℓ := by rw [hw]
        _ ≤ (p.d + 1) ^ p.n0 := hpow
    have hinj : Function.Injective (fun d : {w : List Bool // w.length = ℓ} ↦
        binaryValue d.1) := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hbv
      ext1
      exact binaryValue_injective_of_length_eq (hw₁.trans hw₂.symm) hbv
    have hdf := winternitzDigits_dominationFree hinj hbound p.hchk
    let d₁ : {w : List Bool // w.length = ℓ} := ⟨H k tbs₁, hlen tbs₁⟩
    let d₂ : {w : List Bool // w.length = ℓ} := ⟨H k tbs₂, hlen tbs₂⟩
    have hd_ne : d₁ ≠ d₂ := by
      intro h
      exact hcol (congrArg Subtype.val h)
    have hnotle := hdf hd_ne
    have hnotle_fin : ¬ ∀ i : Fin (p.n0 + p.n1),
        winternitzDigits p.d p.n0 p.n1 (binaryValue (H k tbs₁)) i ≤
          winternitzDigits p.d p.n0 p.n1 (binaryValue (H k tbs₂)) i := hnotle
    push Not at hnotle_fin
    rcases hnotle_fin with ⟨i, hi⟩
    refine ⟨⟨i.val, i.isLt⟩, ?_⟩
    have hlt₁ : i.val < (wotsMessageDigits p H k tbs₁).length := by
      simp [WotsParams.len]
    have hget₁ : (wotsMessageDigits p H k tbs₁).getD i.val 0 =
        (winternitzDigits p.d p.n0 p.n1 (binaryValue (H k tbs₁)) i).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁, Option.getD_some]
      exact getElem_winternitzDigitList p.d p.n0 p.n1 (binaryValue (H k tbs₁)) i.val hlt₁
    have hlt₂ : i.val < (wotsMessageDigits p H k tbs₂).length := by
      simp [WotsParams.len]
    have hget₂ : (wotsMessageDigits p H k tbs₂).getD i.val 0 =
        (winternitzDigits p.d p.n0 p.n1 (binaryValue (H k tbs₂)) i).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₂, Option.getD_some]
      exact getElem_winternitzDigitList p.d p.n0 p.n1 (binaryValue (H k tbs₂)) i.val hlt₂
    rw [hget₁, hget₂]
    exact hi

/-! ### XMSS Merkle Leaf Authentication and Peer Verification -/

/-- XMSS CA leaf-key authentication predicate (`main.tex:244-248, 281-282`): an encoded OTS leaf
public key `otsPk` at index `idx` authenticates against the CA's `XMSS-Root` (`caRoot`) of
tree height `h` via `Cslib.Crypto.merkleVerify`. -/
@[expose]
def XMSSLeafAuth (H : List Bool → List Bool → List Bool) (k : List Bool)
    (h : ℕ) (caRoot : List Bool) (idx : ℕ) (otsPk : List Bool)
    (authPath : List (List Bool)) : Prop :=
  merkleVerify H k h caRoot idx otsPk authPath = true

/-- Peer-side leaf certificate acceptance predicate (`main.tex:244-248, 281-282, 579-582`):
a VPN peer holding the CA's `caRoot`, WOTS+ parameters `p`, step hash `F`, and active signed
time-schedule `sched` accepts leaf certificate `c` at timestamp `t` when:
1. the encoded WOTS+ leaf public key `wotsEncodePk otsPk` at `c.xmssIndex` authenticates against
   `caRoot` at height `h`,
2. `otsSig` passes WOTS+ verification `wotsVerify` under `otsPk` over `leafCertTBS c`,
3. `c.xmssIndex` matches the active schedule slot for `t`, and
4. the certificate's `[notBefore, notAfter)` window matches the schedule's slot for
   `c.xmssIndex`. -/
@[expose]
def PeerAcceptsCert (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (p : WotsParams)
    (h : ℕ) (caRoot : List Bool) (sched : TimeSchedule) (c : LeafCert)
    (otsPk otsSig : List (List Bool)) (authPath : List (List Bool)) (t : ℕ) : Prop :=
  XMSSLeafAuth H k h caRoot c.xmssIndex (wotsEncodePk otsPk) authPath ∧
  wotsVerify p H k F otsPk (leafCertTBS c) otsSig = true ∧
  sched.InSlot c.xmssIndex t ∧
  c.notBefore = sched.slotStart c.xmssIndex ∧
  c.notAfter = sched.slotEnd c.xmssIndex

/-- Overlap-aware peer-side leaf certificate acceptance predicate (`main.tex:453-459, 579-582`):
same Merkle + WOTS+ cryptographic checks as `PeerAcceptsCert`, using `InSlotWithOverlap` with
pre-expiry overlap margin `overlapMargin`. Reduces identically to `PeerAcceptsCert` when
`overlapMargin = 0`. -/
@[expose]
def PeerAcceptsCertWithOverlap (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (p : WotsParams) (overlapMargin : ℕ)
    (h : ℕ) (caRoot : List Bool) (sched : TimeSchedule) (c : LeafCert)
    (otsPk otsSig : List (List Bool)) (authPath : List (List Bool)) (t : ℕ) : Prop :=
  XMSSLeafAuth H k h caRoot c.xmssIndex (wotsEncodePk otsPk) authPath ∧
  wotsVerify p H k F otsPk (leafCertTBS c) otsSig = true ∧
  sched.InSlotWithOverlap overlapMargin c.xmssIndex t ∧
  c.notBefore = sched.overlapSlotStart overlapMargin c.xmssIndex ∧
  c.notAfter = sched.overlapSlotEnd overlapMargin c.xmssIndex

/-- At `overlapMargin = 0`, `PeerAcceptsCertWithOverlap` coincides with `PeerAcceptsCert`. -/
theorem peerAcceptsCertWithOverlap_zero_iff (H : List Bool → List Bool → List Bool) (k : List Bool)
    (F : ℕ → ℕ → List Bool → List Bool) (p : WotsParams)
    (h : ℕ) (caRoot : List Bool) (sched : TimeSchedule) (c : LeafCert)
    (otsPk otsSig : List (List Bool)) (authPath : List (List Bool)) (t : ℕ) :
    PeerAcceptsCertWithOverlap H k F p 0 h caRoot sched c otsPk otsSig authPath t ↔
      PeerAcceptsCert H k F p h caRoot sched c otsPk otsSig authPath t :=
  by rfl

/-- Any XMSS leaf index accepted by `XMSSLeafAuth` lies strictly below `2 ^ h`. -/
theorem xmssLeafAuth_lt_two_pow {H : List Bool → List Bool → List Bool} {k : List Bool}
    {h : ℕ} {caRoot : List Bool} {idx : ℕ} {otsPk : List Bool} {authPath : List (List Bool)}
    (hauth : XMSSLeafAuth H k h caRoot idx otsPk authPath) :
    idx < xmssTotalLeaves h :=
  (merkleVerify_eq_true_iff.mp hauth).2.1

/-- **Completeness of honest XMSS CA openings**: when every digest of `H k` has length `ℓ`,
every leaf `idx < 2 ^ h` of an honest XMSS leaf-key list `leaves` of depth `h` is accepted
by `XMSSLeafAuth` against `merkleRoot H k leaves` using `merklePath H k leaves idx`. -/
theorem xmssLeafAuth_honest_complete {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ h idx : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {leaves : List (List Bool)} (hd : Nat.clog 2 leaves.length = h) (hi : idx < 2 ^ h) :
    XMSSLeafAuth H k h (merkleRoot H k leaves) idx (leaves.getD idx [])
      (merklePath H k leaves idx) :=
  merkleVerify_merklePath_of_clog_eq hlen hd hi

/-- **Collision extraction from conflicting XMSS leaf openings** (`main.tex:132-133, 281-282`):
if two distinct OTS leaf public keys `otsPk₁ ≠ otsPk₂` authenticate at the same XMSS index
`idx` under the same `caRoot`, `extractMerkleCollision` yields a hash collision of `H k`. -/
theorem xmssLeafAuth_collision_of_distinct_keys {H : List Bool → List Bool → List Bool}
    {k : List Bool} {h idx n : ℕ} {caRoot otsPk₁ otsPk₂ : List Bool}
    {path₁ path₂ : List (List Bool)}
    (h₁ : XMSSLeafAuth H k h caRoot idx otsPk₁ path₁)
    (h₂ : XMSSLeafAuth H k h caRoot idx otsPk₂ path₂)
    (hne : otsPk₁ ≠ otsPk₂) :
    isCollision H (fun _ _ ↦ true) n k
      (extractMerkleCollision H k otsPk₁ otsPk₂ idx path₁ path₂).1
      (extractMerkleCollision H k otsPk₁ otsPk₂ idx path₁ path₂).2 = true :=
  isCollision_of_merkleVerify h₁ h₂ hne n

/-- **Collision extraction against an honest XMSS CA tree**: authenticating a forged OTS leaf
public key `otsPk ≠ leaves.getD idx []` at position `idx` against the honest CA root
`merkleRoot H k leaves` yields an explicit hash collision of `H k`. -/
theorem xmssLeafAuth_collision_against_honest_tree {H : List Bool → List Bool → List Bool}
    {k : List Bool} {leaves : List (List Bool)} {h idx n : ℕ}
    {otsPk : List Bool} {path : List (List Bool)}
    (hd : Nat.clog 2 leaves.length = h)
    (hauth : XMSSLeafAuth H k h (merkleRoot H k leaves) idx otsPk path)
    (hne : otsPk ≠ leaves.getD idx []) :
    isCollision H (fun _ _ ↦ true) n k
      (extractMerkleCollision H k otsPk (leaves.getD idx []) idx path
        (merklePath H k leaves idx)).1
      (extractMerkleCollision H k otsPk (leaves.getD idx []) idx path
        (merklePath H k leaves idx)).2 = true :=
  isCollision_of_merkleVerify_merklePath hd hauth hne n

/-- **Computational position binding of the XMSS CA root** (`main.tex:132-133, 281-282`):
for any collision-resistant hash family `H`, the Merkle-tree root anchoring the XMSS CA
satisfies `Cslib.Crypto.MerklePositionBinding` on every leaf space. -/
theorem xmss_ca_merkle_position_binding {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    MerklePositionBinding H leafSpace :=
  merklePositionBinding_of_hashFamily hH leafSpace

/-- **Completeness of Honest XMSS+WOTS+ Peer Acceptance**: an honestly scheduled certificate
`c = LeafCert.ofSchedule sched idx pk tIss` signed by `wotsSign` with leaf key `wotsPkOfSk p F sk`
stored at `leaves[idx]` passes `PeerAcceptsCert` at any timestamp `t` in slot `idx`. -/
theorem peerAcceptsCert_honest_complete {H : List Bool → List Bool → List Bool} {k : List Bool}
    {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams}
    {ℓ h idx : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {leaves : List (List Bool)} (hd : Nat.clog 2 leaves.length = h) (hi : idx < 2 ^ h)
    {sk : List (List Bool)} (hleaf : leaves.getD idx [] = wotsEncodePk (wotsPkOfSk p F sk))
    {sched : TimeSchedule} {pk : List Bool} {tIss t : ℕ} (hslot : sched.InSlot idx t) :
    let c := LeafCert.ofSchedule sched idx pk tIss
    PeerAcceptsCert H k F p h (merkleRoot H k leaves) sched c
      (wotsPkOfSk p F sk) (wotsSign p H k F sk (leafCertTBS c))
      (merklePath H k leaves idx) t := by
  intro c
  have hauth : XMSSLeafAuth H k h (merkleRoot H k leaves) idx
      (wotsEncodePk (wotsPkOfSk p F sk)) (merklePath H k leaves idx) := by
    rw [← hleaf]
    exact xmssLeafAuth_honest_complete hlen hd hi
  exact ⟨hauth, wotsVerify_sign p H k F sk (leafCertTBS c), hslot, rfl, rfl⟩

/-- Every certificate accepted by a peer at timestamp `t` is within its `[notBefore, notAfter)`
validity window at `t`. -/
theorem peerAcceptsCert_isValidAt {H : List Bool → List Bool → List Bool} {k : List Bool}
    {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams}
    {h : ℕ} {caRoot : List Bool} {sched : TimeSchedule} {c : LeafCert}
    {otsPk otsSig : List (List Bool)} {authPath : List (List Bool)} {t : ℕ}
    (hacc : PeerAcceptsCert H k F p h caRoot sched c otsPk otsSig authPath t) :
    c.IsValidAt t := by
  rcases hacc with ⟨_, _, ⟨_, _, hlo, hhi⟩, hnb, hna⟩
  exact ⟨hnb.symm ▸ hlo, hna.symm ▸ hhi⟩

/-- At any timestamp `t`, under a schedule with positive slot duration, any two certificates
accepted by a peer must carry the same XMSS leaf index (`main.tex:508-514, 579-582`). -/
theorem peerAcceptsCert_unique_index {H : List Bool → List Bool → List Bool} {k : List Bool}
    {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams}
    {h : ℕ} {caRoot : List Bool} {sched : TimeSchedule} (hΔ : 0 < sched.validityTime)
    {c₁ c₂ : LeafCert} {otsPk₁ otsPk₂ otsSig₁ otsSig₂ : List (List Bool)}
    {path₁ path₂ : List (List Bool)} {t : ℕ}
    (h₁ : PeerAcceptsCert H k F p h caRoot sched c₁ otsPk₁ otsSig₁ path₁ t)
    (h₂ : PeerAcceptsCert H k F p h caRoot sched c₂ otsPk₂ otsSig₂ path₂ t) :
    c₁.xmssIndex = c₂.xmssIndex :=
  sched.slot_disjoint_of_ne hΔ h₁.2.2.1 h₂.2.2.1

/-- Under `2 * overlapMargin ≤ sched.validityTime` (e.g., the paper's `2`-minute pre-expiry
overlap margin), any two certificates accepted by `PeerAcceptsCertWithOverlap` at timestamp `t`
have XMSS indices differing by at most `1` (`main.tex:453-459`). -/
theorem peerAcceptsCertWithOverlap_at_most_two {H : List Bool → List Bool → List Bool}
    {k : List Bool} {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams}
    {overlapMargin h : ℕ} {caRoot : List Bool} {sched : TimeSchedule}
    (hmargin : 2 * overlapMargin ≤ sched.validityTime)
    {c₁ c₂ : LeafCert} {otsPk₁ otsPk₂ otsSig₁ otsSig₂ : List (List Bool)}
    {path₁ path₂ : List (List Bool)} {t : ℕ}
    (h₁ : PeerAcceptsCertWithOverlap H k F p overlapMargin h caRoot sched c₁ otsPk₁ otsSig₁
      path₁ t)
    (h₂ : PeerAcceptsCertWithOverlap H k F p overlapMargin h caRoot sched c₂ otsPk₂ otsSig₂
      path₂ t) :
    c₁.xmssIndex ≤ c₂.xmssIndex + 1 ∧ c₂.xmssIndex ≤ c₁.xmssIndex + 1 :=
  sched.inSlotWithOverlap_at_most_two hmargin h₁.2.2.1 h₂.2.2.1

/-- **Peer Rejection of Premature Certificates After Schedule Update** (`main.tex:574-582`):
once peers receive an updated schedule `sched.update signIdx tUpdate Δ'` signed with XMSS
index `signIdx`, NO certificate `c` signed prior to the update (`c.xmssIndex < signIdx`) can
be accepted by any peer at ANY timestamp `t'`, even if its Merkle leaf opening and WOTS+
signature are cryptographically valid. -/
theorem peerAcceptsCert_rejects_prior_after_update
    {H : List Bool → List Bool → List Bool} {k : List Bool}
    {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams} {h : ℕ} {caRoot : List Bool}
    (sched : TimeSchedule) {signIdx tUpdate Δ' : ℕ} {c : LeafCert}
    (hprior : c.xmssIndex < signIdx) (otsPk otsSig : List (List Bool))
    (authPath : List (List Bool)) (t' : ℕ) :
    ¬ PeerAcceptsCert H k F p h caRoot (sched.update signIdx tUpdate Δ') c otsPk otsSig
        authPath t' := by
  intro hacc
  exact sched.update_invalidates_prior_cert hprior t' hacc.2.2.1

/-- Even under an overlap-aware schedule (`PeerAcceptsCertWithOverlap`), a schedule update
signed with `signIdx` permanently rejects every prior certificate (`c.xmssIndex < signIdx`)
at every timestamp `t'` (`main.tex:574-582`). -/
theorem peerAcceptsCertWithOverlap_rejects_prior_after_update
    {H : List Bool → List Bool → List Bool} {k : List Bool}
    {F : ℕ → ℕ → List Bool → List Bool} {p : WotsParams} {overlapMargin h : ℕ}
    {caRoot : List Bool} (sched : TimeSchedule) {signIdx tUpdate Δ' : ℕ} {c : LeafCert}
    (hprior : c.xmssIndex < signIdx) (otsPk otsSig : List (List Bool))
    (authPath : List (List Bool)) (t' : ℕ) :
    ¬ PeerAcceptsCertWithOverlap H k F p overlapMargin h caRoot
        (sched.update signIdx tUpdate Δ') c otsPk otsSig authPath t' := by
  intro hacc
  exact sched.update_invalidates_prior_cert_withOverlap hprior t' hacc.2.2.1

end Papers.arxiv_2509_11695
