module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QScale Protocol Data Structures, Chain Locking, Complexity Analysis, and Static Committee

This module formalizes the core deterministic protocol structures and invariants of QScale from
`arXiv:2510.01536` (Sections 2, 3.2, 3.3, and Appendix B):

* Blocks, multi-signature certificates, certified blocks, hash-linked chains, consecutive-epoch
  chains, and the `get_ledger(κ)` commitment predicate (Algorithms 1–2, `main.tex:436-590`).
* The deterministic partial-synchrony quorum-intersection and height-locking lemma
  (`psync_conflicting_chains_small_candidate_pairs`, `main.tex:682-699, 1206-1327`), reusing
  `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem`.
* The expected message and communication complexity bounds of Section 3.3 (`main.tex:638-665`).
* The hypergeometric CDF `hypergeometricCDF` for the static-committee comparison in Appendix B
  (`main.tex:902-916`).

## Main definitions

* `Papers.arxiv_2510_01536.Block`: block tuple `(epoch, txs, parentHash, height)`.
* `Papers.arxiv_2510_01536.Certificate`: aggregated multi-signature and voter set.
* `Papers.arxiv_2510_01536.CertifiedBlock`: a block paired with its quorum certificate.
* `Papers.arxiv_2510_01536.IsChain`, `Papers.arxiv_2510_01536.ConsecutiveEpochs`,
  `Papers.arxiv_2510_01536.IsCommittedLedger`,
  `Papers.arxiv_2510_01536.ConflictingCertifiedChains`.
* `Papers.arxiv_2510_01536.epochExpectedMessages`,
  `Papers.arxiv_2510_01536.perBlockExpectedMessages`,
  `Papers.arxiv_2510_01536.amortizedPerProcessMessages`.
* `Papers.arxiv_2510_01536.hypergeometricCDF`.

## Main results

* `Papers.arxiv_2510_01536.psync_quorum_intersection_or_le_half`: two voter sets sharing no
  correct process have at least one side of size at most `(n + f) / 2`.
* `Papers.arxiv_2510_01536.psync_conflicting_chains_small_candidate_pairs`: any two conflicting
  `κ`-block consecutive chains under single-vote-per-epoch, height-locking, and collision
  resistance produce `κ - 1` aligned block pairs each having a side with at most `(n + f) / 2`
  eligible voters.
* `Papers.arxiv_2510_01536.epochExpectedMessages_le`,
  `Papers.arxiv_2510_01536.perBlockExpectedMessages_le`,
  `Papers.arxiv_2510_01536.amortizedPerProcessMessages_le`: Section 3.3 complexity bounds.
-/

public section

namespace Papers.arxiv_2510_01536

/-! ### Protocol Data Structures (Algorithm 1, `main.tex:436-500`) -/

/-- A QScale ledger block `(epoch, txs, parentHash, height)` (`main.tex:430-441`). -/
@[ext]
structure Block (Tx Hash : Type*) where
  /-- Epoch in which the block was proposed. -/
  epoch : ℕ
  /-- Transaction batch contained in the block. -/
  txs : Tx
  /-- Hash of the parent block. -/
  parentHash : Hash
  /-- Distance from the genesis block. -/
  height : ℕ
  deriving @[expose] DecidableEq

/-- An aggregated multi-signature certificate `(sig, voters)` (`main.tex:442, 461-463`). -/
@[ext]
structure Certificate (P Sig : Type*) where
  /-- Aggregated multi-signature bytes/object. -/
  sig : Sig
  /-- Set of validator IDs whose votes were aggregated. -/
  voters : Finset P
  deriving @[expose] DecidableEq

/-- A certified block consisting of a block and its certificate (`main.tex:442`). -/
@[ext]
structure CertifiedBlock (P Tx Hash Sig : Type*) where
  /-- Underlying proposed block. -/
  block : Block Tx Hash
  /-- Quorum certificate approving `block`. -/
  cert : Certificate P Sig
  deriving @[expose] DecidableEq

/-- A list of blocks forms a hash-linked chain with consecutive heights (`main.tex:410, 1209-1215`)
under hash function `H`. -/
def IsChain {Tx Hash : Type*} (H : Block Tx Hash → Hash) (chain : List (Block Tx Hash)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < chain.length),
    chain[i].height + 1 = chain[i + 1].height ∧ H chain[i] = chain[i + 1].parentHash

/-- Semantic characterization of `IsChain`. -/
theorem isChain_iff {Tx Hash : Type*} {H : Block Tx Hash → Hash} {chain : List (Block Tx Hash)} :
    IsChain H chain ↔
      ∀ (i : ℕ) (hi : i + 1 < chain.length),
        chain[i].height + 1 = chain[i + 1].height ∧ H chain[i] = chain[i + 1].parentHash :=
  Iff.rfl

/-- A list of blocks was proposed in strictly consecutive epochs (`main.tex:415, 1217-1218`). -/
def ConsecutiveEpochs {Tx Hash : Type*} (chain : List (Block Tx Hash)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < chain.length), chain[i].epoch + 1 = chain[i + 1].epoch

/-- Semantic characterization of `ConsecutiveEpochs`. -/
theorem consecutiveEpochs_iff {Tx Hash : Type*} {chain : List (Block Tx Hash)} :
    ConsecutiveEpochs chain ↔
      ∀ (i : ℕ) (hi : i + 1 < chain.length), chain[i].epoch + 1 = chain[i + 1].epoch :=
  Iff.rfl

/-- Exact height formula along a hash-linked chain (`main.tex:1212`). -/
theorem IsChain.height_eq {Tx Hash : Type*} {H : Block Tx Hash → Hash}
    {chain : List (Block Tx Hash)} (hc : IsChain H chain) {i : ℕ} (hi : i < chain.length) :
    chain[i].height = (chain[0]'(Nat.zero_lt_of_lt hi)).height + i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < chain.length := Nat.lt_of_succ_lt hi
    have hstep := (hc k hi).1
    rw [← hstep, ih hk]
    omega

/-- Exact epoch formula along a consecutive-epoch chain (`main.tex:1218`). -/
theorem ConsecutiveEpochs.epoch_eq {Tx Hash : Type*} {chain : List (Block Tx Hash)}
    (he : ConsecutiveEpochs chain) {i : ℕ} (hi : i < chain.length) :
    chain[i].epoch = (chain[0]'(Nat.zero_lt_of_lt hi)).epoch + i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < chain.length := Nat.lt_of_succ_lt hi
    have hstep := he k hi
    rw [← hstep, ih hk]
    omega

/-- If two hash-linked chains under a collision-resistant (injective) hash function differ at
index `0`, they differ at every common index. -/
theorem IsChain.getElem_ne_of_zero_ne {Tx Hash : Type*} {H : Block Tx Hash → Hash}
    (hH : Function.Injective H) {c₁ c₂ : List (Block Tx Hash)}
    (hc₁ : IsChain H c₁) (hc₂ : IsChain H c₂)
    (h0₁ : 0 < c₁.length) (h0₂ : 0 < c₂.length) (hne : c₁[0] ≠ c₂[0])
    {i : ℕ} (hi₁ : i < c₁.length) (hi₂ : i < c₂.length) :
    c₁[i] ≠ c₂[i] := by
  induction i with
  | zero => exact hne
  | succ k ih =>
    intro heq
    have hk₁ : k < c₁.length := Nat.lt_of_succ_lt hi₁
    have hk₂ : k < c₂.length := Nat.lt_of_succ_lt hi₂
    have hhash : H c₁[k] = H c₂[k] := by
      rw [(hc₁ k hi₁).2, (hc₂ k hi₂).2, heq]
    exact ih hk₁ hk₂ (hH hhash)

/-- The `get_ledger(κ)` commitment predicate of Algorithm 1 (`main.tex:484-491`):
`genesis :: (prefixChain ++ suffixChain)` is a hash-linked chain of certified blocks whose final
`κ` blocks `suffixChain` were proposed in consecutive epochs and have no conflicting certified
block at the height of `suffixChain[0]`. -/
structure IsCommittedLedger {Tx Hash : Type*} (H : Block Tx Hash → Hash)
    (genesis : Block Tx Hash) (certified : Set (Block Tx Hash)) (κ : ℕ)
    (prefixChain suffixChain : List (Block Tx Hash)) : Prop where
  /-- Security parameter `κ ≥ 1` (typically `κ ≥ 2`). -/
  kappa_pos : 1 ≤ κ
  /-- The suffix has exact length `κ`. -/
  suffix_len : suffixChain.length = κ
  /-- Full ledger starting at `genesis` is a hash-linked chain. -/
  is_chain : IsChain H (genesis :: (prefixChain ++ suffixChain))
  /-- Suffix blocks are proposed in consecutive epochs. -/
  consec_epochs : ConsecutiveEpochs suffixChain
  /-- Every non-genesis block in the ledger is certified. -/
  all_certified : ∀ b ∈ prefixChain ++ suffixChain, b ∈ certified
  /-- No conflicting certified block shares the height of the first suffix block `B₁`. -/
  no_conflict :
    ∀ b ∈ certified,
      b.height = (suffixChain[0]'(by omega)).height →
      b.txs = (suffixChain[0]'(by omega)).txs

/-- Ledger safety holds between two ledgers if one is a prefix of the other (`main.tex:324-325`). -/
def LedgerSafe {Tx Hash : Type*} (ledger₁ ledger₂ : List (Block Tx Hash)) : Prop :=
  ledger₁ <+: ledger₂ ∨ ledger₂ <+: ledger₁

/-- Two conflicting `κ`-block chains witnessing a safety violation (`main.tex:1226-1231`):
both have length `κ ≥ 2`, are hash-linked with consecutive epochs, start at the same height,
and disagree on the transaction payload of their first block. -/
structure ConflictingCertifiedChains {Tx Hash : Type*} (H : Block Tx Hash → Hash)
    (κ : ℕ) (chain₁ chain₂ : List (Block Tx Hash)) : Prop where
  /-- Security parameter `κ ≥ 2`. -/
  two_le_kappa : 2 ≤ κ
  /-- First chain has length `κ`. -/
  len₁ : chain₁.length = κ
  /-- Second chain has length `κ`. -/
  len₂ : chain₂.length = κ
  /-- First chain is hash-linked with consecutive heights. -/
  is_chain₁ : IsChain H chain₁
  /-- Second chain is hash-linked with consecutive heights. -/
  is_chain₂ : IsChain H chain₂
  /-- First chain is proposed in consecutive epochs. -/
  consec₁ : ConsecutiveEpochs chain₁
  /-- Second chain is proposed in consecutive epochs. -/
  consec₂ : ConsecutiveEpochs chain₂
  /-- Both chains start at the same height. -/
  height_eq :
    (chain₁[0]'(by omega)).height = (chain₂[0]'(by omega)).height
  /-- The first blocks carry conflicting transaction payloads. -/
  txs_ne :
    (chain₁[0]'(by omega)).txs ≠ (chain₂[0]'(by omega)).txs

/-! ### Quorum Intersection & Locking Invariant (Section 3.4 & Appendix E) -/

/-- If two finite sets of processes `V₁, V₂` share no correct process outside the Byzantine set `F`
(with `|F| ≤ f`), then `|V₁| + |V₂| ≤ n + f`, and consequently at least one set has size at most
`(n + f) / 2` (`main.tex:696-698, 1089-1091, 1243-1245`). Reuses
`Cslib.Distributed.PartialSynchrony.quorum_inter_notMem`. -/
theorem psync_quorum_intersection_or_le_half {P : Type*} [Fintype P]
    {F V₁ V₂ : Finset P} {f : ℕ} (hF : F.card ≤ f)
    (hdisj : ∀ p ∈ V₁, p ∈ V₂ → p ∈ F) :
    V₁.card + V₂.card ≤ Fintype.card P + f ∧
      (2 * V₁.card ≤ Fintype.card P + f ∨ 2 * V₂.card ≤ Fintype.card P + f) := by
  classical
  have hsum : V₁.card + V₂.card ≤ Fintype.card P + F.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hpF⟩ := Cslib.Distributed.PartialSynchrony.quorum_inter_notMem hlt
    rw [Finset.mem_inter] at hp
    exact hpF (hdisj p hp.1 hp.2)
  have hsumf : V₁.card + V₂.card ≤ Fintype.card P + f := by omega
  refine ⟨hsumf, ?_⟩
  omega

/-- Single-vote-per-epoch and height-locking discipline of correct processes in QScale
(`main.tex:382, 472-473, 687, 1244, 1254`):
* `single_vote`: in any epoch, no correct process votes for two distinct blocks;
* `height_lock`: if `bNext` extends a block `bPrev` (carrying `bPrev`'s certificate), then no
  correct process that votes for `bNext` later votes for any block of height at most
  `bPrev.height`. -/
structure HonestVotingDiscipline {P Tx Hash : Type*} (H : Block Tx Hash → Hash)
    (F : Finset P) (voters : Block Tx Hash → Finset P) : Prop where
  /-- A correct process votes for at most one block per epoch (`main.tex:473, 1244`). -/
  single_vote :
    ∀ b₁ b₂ : Block Tx Hash, b₁.epoch = b₂.epoch → b₁ ≠ b₂ →
      ∀ p ∈ voters b₁, p ∈ voters b₂ → p ∈ F
  /-- A correct process voting for `bNext` (extending `bPrev`) locks at `bPrev.height` and never
  votes in a strictly later epoch for a block of height `≤ bPrev.height` (`main.tex:472, 1254`). -/
  height_lock :
    ∀ bPrev bNext bOther : Block Tx Hash,
      bPrev.height + 1 = bNext.height →
      H bPrev = bNext.parentHash →
      bNext.epoch < bOther.epoch →
      bOther.height ≤ bPrev.height →
      ∀ p ∈ voters bNext, p ∈ voters bOther → p ∈ F

/-- Deterministic core of Partial-Synchrony Safety (`main.tex:1236-1327`):
given two conflicting `κ`-block chains (`κ ≥ 2`) under collision-resistant hashing `H` and
`HonestVotingDiscipline`, there exist `κ - 1` aligned pairs of blocks `(b₁ m, b₂ m)` (with
strictly increasing indices in both chains) such that for every `m : Fin (κ - 1)`, the voter sets
`voters (b₁ m)` and `voters (b₂ m)` share no correct process and hence satisfy
`2 * |voters (b₁ m)| ≤ n + f ∨ 2 * |voters (b₂ m)| ≤ n + f`. -/
theorem psync_conflicting_chains_small_candidate_pairs {P Tx Hash : Type*}
    [Fintype P] {H : Block Tx Hash → Hash} (hH : Function.Injective H)
    {F : Finset P} {f κ : ℕ} (hF : F.card ≤ f)
    {chain₁ chain₂ : List (Block Tx Hash)}
    (hconf : ConflictingCertifiedChains H κ chain₁ chain₂)
    {voters : Block Tx Hash → Finset P}
    (hdisc : HonestVotingDiscipline H F voters) :
    ∃ (idx₁ idx₂ : Fin (κ - 1) → ℕ),
      StrictMono idx₁ ∧ StrictMono idx₂ ∧
      (∀ m, idx₁ m < chain₁.length) ∧ (∀ m, idx₂ m < chain₂.length) ∧
      ∀ (m : Fin (κ - 1)) (h₁ : idx₁ m < chain₁.length) (h₂ : idx₂ m < chain₂.length),
        (∀ p ∈ voters chain₁[idx₁ m], p ∈ voters chain₂[idx₂ m] → p ∈ F) ∧
        (2 * (voters chain₁[idx₁ m]).card ≤ Fintype.card P + f ∨
         2 * (voters chain₂[idx₂ m]).card ≤ Fintype.card P + f) := by
  classical
  have hk2 := hconf.two_le_kappa
  have hlen₁ := hconf.len₁
  have hlen₂ := hconf.len₂
  have h0₁ : 0 < chain₁.length := by omega
  have h0₂ : 0 < chain₂.length := by omega
  have hne0 : chain₁[0] ≠ chain₂[0] := fun heq => hconf.txs_ne (congrArg Block.txs heq)
  rcases lt_trichotomy chain₁[0].epoch chain₂[0].epoch with hlt | heq | hgt
  · -- Case 1: chain₁ starts strictly before chain₂. Pair (chain₁[m+1], chain₂[m]).
    refine ⟨fun m => m.1 + 1, fun m => m.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab; exact Nat.add_lt_add_right hab 1
    · intro a b hab; exact hab
    · intro m; have := m.2; dsimp only; omega
    · intro m; have := m.2; dsimp only; omega
    · intro m h₁ h₂
      have hm₁ : m.1 < chain₁.length := by have := m.2; omega
      have he₁ : chain₁[m.1 + 1].epoch = chain₁[0].epoch + (m.1 + 1) :=
        hconf.consec₁.epoch_eq h₁
      have he₂ : chain₂[m.1].epoch = chain₂[0].epoch + m.1 :=
        hconf.consec₂.epoch_eq h₂
      have hdisj : ∀ p ∈ voters chain₁[m.1 + 1], p ∈ voters chain₂[m.1] → p ∈ F := by
        by_cases hsame : chain₁[0].epoch + 1 = chain₂[0].epoch
        · apply hdisc.single_vote
          · omega
          · intro hbeq
            have hh₁ : chain₁[m.1 + 1].height = chain₁[0].height + (m.1 + 1) :=
              hconf.is_chain₁.height_eq h₁
            have hh₂ : chain₂[m.1].height = chain₂[0].height + m.1 :=
              hconf.is_chain₂.height_eq h₂
            have hheq := congrArg Block.height hbeq
            have := hconf.height_eq
            omega
        · have hstep := hconf.is_chain₁ m.1 h₁
          have hhh₁ : chain₁[m.1].height = chain₁[0].height + m.1 :=
            hconf.is_chain₁.height_eq hm₁
          have hhh₂ : chain₂[m.1].height = chain₂[0].height + m.1 :=
            hconf.is_chain₂.height_eq h₂
          have := hconf.height_eq
          exact hdisc.height_lock chain₁[m.1] chain₁[m.1 + 1] chain₂[m.1]
            hstep.1 hstep.2 (by omega) (by omega)
      exact ⟨hdisj, (psync_quorum_intersection_or_le_half hF hdisj).2⟩
  · -- Case 2: chain₁ and chain₂ start in the same epoch. Pair (chain₁[m], chain₂[m]).
    refine ⟨fun m => m.1, fun m => m.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab; exact hab
    · intro a b hab; exact hab
    · intro m; have := m.2; dsimp only; omega
    · intro m; have := m.2; dsimp only; omega
    · intro m h₁ h₂
      have he₁ : chain₁[m.1].epoch = chain₁[0].epoch + m.1 := hconf.consec₁.epoch_eq h₁
      have he₂ : chain₂[m.1].epoch = chain₂[0].epoch + m.1 := hconf.consec₂.epoch_eq h₂
      have hne : chain₁[m.1] ≠ chain₂[m.1] :=
        IsChain.getElem_ne_of_zero_ne hH hconf.is_chain₁ hconf.is_chain₂ h0₁ h0₂ hne0 h₁ h₂
      have hdisj : ∀ p ∈ voters chain₁[m.1], p ∈ voters chain₂[m.1] → p ∈ F :=
        hdisc.single_vote _ _ (by omega) hne
      exact ⟨hdisj, (psync_quorum_intersection_or_le_half hF hdisj).2⟩
  · -- Case 3: chain₂ starts strictly before chain₁. Pair (chain₁[m], chain₂[m+1]).
    refine ⟨fun m => m.1, fun m => m.1 + 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab; exact hab
    · intro a b hab; exact Nat.add_lt_add_right hab 1
    · intro m; have := m.2; dsimp only; omega
    · intro m; have := m.2; dsimp only; omega
    · intro m h₁ h₂
      have hm₂ : m.1 < chain₂.length := by omega
      have he₁ : chain₁[m.1].epoch = chain₁[0].epoch + m.1 :=
        hconf.consec₁.epoch_eq h₁
      have he₂ : chain₂[m.1 + 1].epoch = chain₂[0].epoch + (m.1 + 1) :=
        hconf.consec₂.epoch_eq h₂
      have hdisj : ∀ p ∈ voters chain₁[m.1], p ∈ voters chain₂[m.1 + 1] → p ∈ F := by
        by_cases hsame : chain₂[0].epoch + 1 = chain₁[0].epoch
        · apply hdisc.single_vote
          · omega
          · intro hbeq
            have hh₁ : chain₁[m.1].height = chain₁[0].height + m.1 :=
              hconf.is_chain₁.height_eq h₁
            have hh₂ : chain₂[m.1 + 1].height = chain₂[0].height + (m.1 + 1) :=
              hconf.is_chain₂.height_eq h₂
            have hheq := congrArg Block.height hbeq
            have := hconf.height_eq
            omega
        · intro p hp₁ hp₂
          have hstep := hconf.is_chain₂ m.1 h₂
          have hhh₁ : chain₁[m.1].height = chain₁[0].height + m.1 :=
            hconf.is_chain₁.height_eq h₁
          have hhh₂ : chain₂[m.1].height = chain₂[0].height + m.1 :=
            hconf.is_chain₂.height_eq hm₂
          have := hconf.height_eq
          exact hdisc.height_lock chain₂[m.1] chain₂[m.1 + 1] chain₁[m.1]
            hstep.1 hstep.2 (by omega) (by omega) p hp₂ hp₁
      exact ⟨hdisj, (psync_quorum_intersection_or_le_half hF hdisj).2⟩

/-! ### Complexity Analysis (Section 3.3, `main.tex:638-665`) -/

/-- Expected total number of messages sent during one epoch of QScale (`main.tex:643-649`):
`n * pSample` (propose) `+ (n * pSample)^2` (disseminate) `+ n * pVote` (vote)
`+ 3 * n^2 * pProp` (propagation across 3 rounds). -/
def epochExpectedMessages (n : ℕ) (pSample pVote pProp : ℝ) : ℝ :=
  (n : ℝ) * pSample + ((n : ℝ) * pSample) ^ 2 + (n : ℝ) * pVote + 3 * (n : ℝ) ^ 2 * pProp

/-- Expected total number of messages per committed block across `κ` epochs (`main.tex:650`). -/
def perBlockExpectedMessages (κ n : ℕ) (pSample pVote pProp : ℝ) : ℝ :=
  (κ : ℝ) * epochExpectedMessages n pSample pVote pProp

/-- Expected messages sent per epoch by the leader or a first-layer sample member
(`main.tex:641, 659-660`): `n * pSample + pVote + 3 * n * pProp`. -/
def leaderExpectedMessages (n : ℕ) (pSample pVote pProp : ℝ) : ℝ :=
  (n : ℝ) * pSample + pVote + 3 * (n : ℝ) * pProp

/-- Amortized expected per-block per-process message count across `κ` epochs (`main.tex:661-664`),
where each process is leader with probability `1 / n`. -/
noncomputable def amortizedPerProcessMessages (κ n : ℕ) (pSample pVote pProp : ℝ) : ℝ :=
  (κ : ℝ) * ((1 / (n : ℝ)) * ((n : ℝ) * pSample) + pVote + 3 * ((n : ℝ) * pProp))

/-- Expected per-epoch message complexity is `O(n)` (`main.tex:643-649`): when `n ≥ 1`,
`pSample ≤ cS / √n`, `pVote ≤ cV / n` (or `pVote ≤ cV` after absorbing `polylog n / n ≤ cV`),
and `pProp ≤ cP / n`, we have
`epochExpectedMessages n pSample pVote pProp ≤ (cS + cS^2 + cV + 3 * cP) * n`. -/
theorem epochExpectedMessages_le {n : ℕ} (hn : 1 ≤ n)
    {pSample pVote pProp cS cV cP : ℝ}
    (hpS0 : 0 ≤ pSample) (hcS0 : 0 ≤ cS)
    (hpS : pSample ≤ cS / Real.sqrt (n : ℝ))
    (hpV : pVote ≤ cV) (hpP : pProp ≤ cP / (n : ℝ)) :
    epochExpectedMessages n pSample pVote pProp ≤ (cS + cS ^ 2 + cV + 3 * cP) * (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have hsqrtLe : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_mul_self hnPos.le
  have hns : (n : ℝ) * pSample ≤ cS * Real.sqrt (n : ℝ) := by
    calc (n : ℝ) * pSample ≤ (n : ℝ) * (cS / Real.sqrt (n : ℝ)) := by gcongr
      _ = cS * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
      _ = cS * Real.sqrt (n : ℝ) := by
          congr 1
          rw [div_eq_iff hsqrtPos.ne', Real.mul_self_sqrt hnPos.le]
  have hns1 : (n : ℝ) * pSample ≤ cS * (n : ℝ) :=
    hns.trans (mul_le_mul_of_nonneg_left hsqrtLe hcS0)
  have hns2 : ((n : ℝ) * pSample) ^ 2 ≤ cS ^ 2 * (n : ℝ) := by
    have hnonneg : 0 ≤ (n : ℝ) * pSample := by positivity
    calc ((n : ℝ) * pSample) ^ 2 ≤ (cS * Real.sqrt (n : ℝ)) ^ 2 := by gcongr
      _ = cS ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = cS ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hnPos.le]
  have hnv : (n : ℝ) * pVote ≤ cV * (n : ℝ) := by nlinarith
  have hnp : 3 * (n : ℝ) ^ 2 * pProp ≤ 3 * cP * (n : ℝ) := by
    calc 3 * (n : ℝ) ^ 2 * pProp ≤ 3 * (n : ℝ) ^ 2 * (cP / (n : ℝ)) := by gcongr
      _ = 3 * cP * (n : ℝ) := by field_simp [hnPos.ne']
  unfold epochExpectedMessages
  linarith

/-- Expected per-block total message complexity is `O(κ * n)` (`main.tex:650`). -/
theorem perBlockExpectedMessages_le {κ n : ℕ} (hn : 1 ≤ n)
    {pSample pVote pProp cS cV cP : ℝ}
    (hpS0 : 0 ≤ pSample) (hcS0 : 0 ≤ cS)
    (hpS : pSample ≤ cS / Real.sqrt (n : ℝ))
    (hpV : pVote ≤ cV) (hpP : pProp ≤ cP / (n : ℝ)) :
    perBlockExpectedMessages κ n pSample pVote pProp ≤
      (cS + cS ^ 2 + cV + 3 * cP) * ((κ : ℝ) * (n : ℝ)) := by
  unfold perBlockExpectedMessages
  have h := epochExpectedMessages_le hn hpS0 hcS0 hpS hpV hpP
  have hκ : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
  calc (κ : ℝ) * epochExpectedMessages n pSample pVote pProp
      ≤ (κ : ℝ) * ((cS + cS ^ 2 + cV + 3 * cP) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h hκ
    _ = (cS + cS ^ 2 + cV + 3 * cP) * ((κ : ℝ) * (n : ℝ)) := by ring

/-- Expected per-epoch leader message complexity is `O(√n)` (`main.tex:641, 659`). -/
theorem leaderExpectedMessages_le {n : ℕ} (hn : 1 ≤ n)
    {pSample pVote pProp cS cP : ℝ}
    (hcP0 : 0 ≤ cP)
    (hpS : pSample ≤ cS / Real.sqrt (n : ℝ))
    (hpV : pVote ≤ 1) (hpP : pProp ≤ cP / (n : ℝ)) :
    leaderExpectedMessages n pSample pVote pProp ≤
      (cS + 1 + 3 * cP) * Real.sqrt (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have h1sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hnR
  have hns : (n : ℝ) * pSample ≤ cS * Real.sqrt (n : ℝ) := by
    calc (n : ℝ) * pSample ≤ (n : ℝ) * (cS / Real.sqrt (n : ℝ)) := by gcongr
      _ = cS * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
      _ = cS * Real.sqrt (n : ℝ) := by
          congr 1
          rw [div_eq_iff hsqrtPos.ne', Real.mul_self_sqrt hnPos.le]
  have hnp : 3 * (n : ℝ) * pProp ≤ 3 * cP := by
    calc 3 * (n : ℝ) * pProp ≤ 3 * (n : ℝ) * (cP / (n : ℝ)) := by gcongr
      _ = 3 * cP := by field_simp [hnPos.ne']
  unfold leaderExpectedMessages
  nlinarith

/-- Amortized per-block per-process message complexity is `O(κ)` (`main.tex:661-664`). -/
theorem amortizedPerProcessMessages_le {κ n : ℕ} (hn : 1 ≤ n)
    {pSample pVote pProp cS cP : ℝ}
    (hcS0 : 0 ≤ cS)
    (hpS : pSample ≤ cS / Real.sqrt (n : ℝ))
    (hpV : pVote ≤ 1) (hpP : pProp ≤ cP / (n : ℝ)) :
    amortizedPerProcessMessages κ n pSample pVote pProp ≤
      (cS + 1 + 3 * cP) * (κ : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hnR
  have hpS' : pSample ≤ cS :=
    hpS.trans (div_le_self hcS0 h1sqrt)
  have hnp : (n : ℝ) * pProp ≤ cP := by
    calc (n : ℝ) * pProp ≤ (n : ℝ) * (cP / (n : ℝ)) := by gcongr
      _ = cP := by field_simp [hnPos.ne']
  have h1 : (1 / (n : ℝ)) * ((n : ℝ) * pSample) = pSample := by
    field_simp [hnPos.ne']
  unfold amortizedPerProcessMessages
  rw [h1]
  have hκ : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
  calc (κ : ℝ) * (pSample + pVote + 3 * ((n : ℝ) * pProp))
      ≤ (κ : ℝ) * (cS + 1 + 3 * cP) := mul_le_mul_of_nonneg_left (by linarith) hκ
    _ = (cS + 1 + 3 * cP) * (κ : ℝ) := by ring

/-! ### Static Committee Hypergeometric CDF (Appendix B, `main.tex:902-916`) -/

/-- Cumulative distribution function `HG_CDF(N, R, s, k)` of the hypergeometric distribution
from Appendix B (`main.tex:902-905`): the probability that a random committee of size `s` drawn
without replacement from a population of size `N` with `R` distinguished elements contains at most
`k` distinguished elements. -/
noncomputable def hypergeometricCDF (N R s k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (s - (N - R)) k,
    ((R.choose i : ℝ) * ((N - R).choose (s - i) : ℝ)) / (N.choose s : ℝ)

/-- Every term in `hypergeometricCDF` is nonnegative, so `0 ≤ hypergeometricCDF N R s k`. -/
theorem hypergeometricCDF_nonneg (N R s k : ℕ) : 0 ≤ hypergeometricCDF N R s k := by
  unfold hypergeometricCDF
  exact Finset.sum_nonneg fun i _ => by positivity

/-- `hypergeometricCDF N R s` is monotone in its upper threshold `k`. -/
theorem hypergeometricCDF_mono (N R s : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    hypergeometricCDF N R s k₁ ≤ hypergeometricCDF N R s k₂ := by
  unfold hypergeometricCDF
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hk) (fun i _ _ => by positivity)

end Papers.arxiv_2510_01536
