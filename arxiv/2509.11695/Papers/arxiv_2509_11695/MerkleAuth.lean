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

/-!
# XMSS CA Merkle-Tree Authentication and Peer Certificate Verification (`arXiv:2509.11695`)

This module connects the XMSS CA root anchor and peer certificate verification rules of
Sections 3.1 and 3.2.1 (`main.tex:132-133, 244-248, 281-282, 579-582`) to the Merkle-tree
position-binding infrastructure of `CslibFrontier.Crypto.Computational.MerkleTree.Binding`.

## Main definitions

* `Papers.arxiv_2509_11695.XMSSLeafAuth`: verifies that an XMSS one-time-signature (OTS)
  leaf public key authenticates at leaf index `idx < 2 ^ h` against the CA's `XMSS-Root` via
  `Cslib.Crypto.merkleVerify`.
* `Papers.arxiv_2509_11695.PeerAcceptsCert`: peer-side certificate verification combining
  Merkle leaf authentication against `caRoot` with active signed time-schedule enforcement
  (`main.tex:579-582`).

## Main results

* `xmssLeafAuth_lt_two_pow`: authenticated leaf indices lie in `[0, 2 ^ h)`.
* `xmssLeafAuth_honest_complete`: honest openings produced by `Cslib.Crypto.merklePath` pass
  `XMSSLeafAuth`.
* `xmssLeafAuth_collision_of_distinct_keys`, `xmssLeafAuth_collision_against_honest_tree`:
  authenticating a conflicting OTS leaf key at the same XMSS index yields an explicit hash
  collision via `Cslib.Crypto.isCollision_of_merkleVerify` and
  `Cslib.Crypto.isCollision_of_merkleVerify_merklePath`.
* `xmss_ca_merkle_position_binding`: collision resistance of `H` implies
  `Cslib.Crypto.MerklePositionBinding` for the XMSS CA tree.
* `peerAcceptsCert_isValidAt`, `peerAcceptsCert_unique_index`,
  `peerAcceptsCert_rejects_prior_after_update`: accepted certificates are valid, uniquely
  indexed per time slot, and all prior (including premature) certificates are rejected once a
  schedule update is distributed (`main.tex:574-582`).
-/

public section

namespace Papers.arxiv_2509_11695

open Cslib.Crypto

/-- XMSS CA leaf-key authentication predicate (`main.tex:244-248, 281-282`): an OTS leaf
public key `otsPk` at index `idx` authenticates against the CA's `XMSS-Root` (`caRoot`) of
tree height `h` via `Cslib.Crypto.merkleVerify`. -/
@[expose]
def XMSSLeafAuth (H : List Bool → List Bool → List Bool) (k : List Bool)
    (h : ℕ) (caRoot : List Bool) (idx : ℕ) (otsPk : List Bool)
    (authPath : List (List Bool)) : Prop :=
  merkleVerify H k h caRoot idx otsPk authPath = true

/-- Peer-side leaf certificate acceptance predicate (`main.tex:244-248, 579-582`): a VPN peer
holding the CA's `caRoot` and the active signed time-schedule `sched` accepts leaf certificate
`c` at timestamp `t` when:
1. the OTS leaf key at `c.xmssIndex` authenticates against `caRoot` at height `h`,
2. `c.xmssIndex` matches the active schedule slot for `t`, and
3. the certificate's `[notBefore, notAfter)` window matches the schedule's slot for
   `c.xmssIndex`. -/
@[expose]
def PeerAcceptsCert (H : List Bool → List Bool → List Bool) (k : List Bool)
    (h : ℕ) (caRoot : List Bool) (sched : TimeSchedule) (c : LeafCert)
    (otsPk : List Bool) (authPath : List (List Bool)) (t : ℕ) : Prop :=
  XMSSLeafAuth H k h caRoot c.xmssIndex otsPk authPath ∧
  sched.InSlot c.xmssIndex t ∧
  c.notBefore = sched.slotStart c.xmssIndex ∧
  c.notAfter = sched.slotEnd c.xmssIndex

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

/-- Every certificate accepted by a peer at timestamp `t` is within its `[notBefore, notAfter)`
validity window at `t`. -/
theorem peerAcceptsCert_isValidAt {H : List Bool → List Bool → List Bool} {k : List Bool}
    {h : ℕ} {caRoot : List Bool} {sched : TimeSchedule} {c : LeafCert}
    {otsPk : List Bool} {authPath : List (List Bool)} {t : ℕ}
    (hacc : PeerAcceptsCert H k h caRoot sched c otsPk authPath t) :
    c.IsValidAt t := by
  rcases hacc with ⟨_, ⟨_, _, hlo, hhi⟩, hnb, hna⟩
  exact ⟨hnb.symm ▸ hlo, hna.symm ▸ hhi⟩

/-- At any timestamp `t`, under a schedule with positive slot duration, any two certificates
accepted by a peer must carry the same XMSS leaf index (`main.tex:508-514, 579-582`). -/
theorem peerAcceptsCert_unique_index {H : List Bool → List Bool → List Bool} {k : List Bool}
    {h : ℕ} {caRoot : List Bool} {sched : TimeSchedule} (hΔ : 0 < sched.validityTime)
    {c₁ c₂ : LeafCert} {otsPk₁ otsPk₂ : List Bool} {path₁ path₂ : List (List Bool)} {t : ℕ}
    (h₁ : PeerAcceptsCert H k h caRoot sched c₁ otsPk₁ path₁ t)
    (h₂ : PeerAcceptsCert H k h caRoot sched c₂ otsPk₂ path₂ t) :
    c₁.xmssIndex = c₂.xmssIndex :=
  sched.slot_disjoint_of_ne hΔ h₁.2.1 h₂.2.1

/-- **Peer Rejection of Premature Certificates After Schedule Update** (`main.tex:574-582`):
once peers receive an updated schedule `sched.update signIdx tUpdate Δ'` signed with XMSS
index `signIdx`, NO certificate `c` signed prior to the update (`c.xmssIndex < signIdx`) can
be accepted by any peer at ANY timestamp `t'`, even if its Merkle leaf opening against
`caRoot` is cryptographically valid. -/
theorem peerAcceptsCert_rejects_prior_after_update
    {H : List Bool → List Bool → List Bool} {k : List Bool} {h : ℕ} {caRoot : List Bool}
    (sched : TimeSchedule) {signIdx tUpdate Δ' : ℕ} {c : LeafCert}
    (hprior : c.xmssIndex < signIdx) (otsPk : List Bool) (authPath : List (List Bool))
    (t' : ℕ) :
    ¬ PeerAcceptsCert H k h caRoot (sched.update signIdx tUpdate Δ') c otsPk authPath t' := by
  intro hacc
  exact sched.update_invalidates_prior_cert hprior t' hacc.2.1

end Papers.arxiv_2509_11695
