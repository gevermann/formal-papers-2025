module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Ahad Baig, Krzysztof Pietrzak, "On
   the (in)security of Proofs-of-Space based Longest-Chain Blockchains", arXiv:2505.14891,
   https://arxiv.org/abs/2505.14891. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14891.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Proof-of-Space Forking Game

Step-by-step operational semantics of the `(φ, ε, ρ, Λ)`-forking game from Section 2.4 of
Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based
Longest-Chain Blockchains* (`arXiv:2505.14891`).

## Main definitions

- `GameState`: state of the forking game (round counter, replotting lock, current adversarial
  space, honest chain, fork base index, and adversarial suffix).
- `GameStep`, `Reachable`: single-round transition relation (`follow`, `lockWait`, `bootstrap`,
  `replot`) and reachable game states.
- `IsWinningState`, `CanWin`: terminal winning condition and `ℓ`-winnability of the
  `(φ, ε, ρ, Λ)`-forking game.

## Main results

- `Reachable.invariant`: structural invariants of reachable states, including honest chain
  length, consecutive `(1 + ε)`-bounded space ratios, and the exact per-block replot accounting
  invariant `ρ * replots.sum ≤ (round - forkBase) + lock`.
- `reach_build_block_by_replot`, `reach_build_blocks_by_replot`: reusable adversary strategy
  combinators for replotting sequences of blocks under constant space.
- `alwaysHonestRule_not_canWin`: the trivial non-order-independent rule `fun _ _ ↦ false` is
  unwinnable.
-/

public section

namespace Papers.arxiv_2505_14891

/-! ### List Helpers for Tip Replacement -/

/-- Replace the last element of a list of blocks with `b` (appending `[b]` if empty). -/
def replaceLast (l : List Block) (b : Block) : List Block :=
  l.dropLast ++ [b]

/-- Replacing the last element of `xs ++ [x]` yields `xs ++ [b]`. -/
theorem replaceLast_append_singleton (xs : List Block) (x b : Block) :
    replaceLast (xs ++ [x]) b = xs ++ [b] := by
  simp [replaceLast]

/-- Replacing the last element of a nonempty list preserves its length. -/
theorem length_replaceLast {l : List Block} (hl : l ≠ []) (b : Block) :
    (replaceLast l b).length = l.length := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  simp only [replaceLast, List.length_append, List.length_dropLast, List.length_singleton]
  omega

/-- Replacing the last element leaves all strictly earlier elements unchanged. -/
theorem getElem_replaceLast_lt {l : List Block} (hl : l ≠ []) (b : Block) {k : ℕ}
    (hk : k + 1 < l.length) :
    (replaceLast l b)[k]'(by rw [length_replaceLast hl b]; omega) = l[k]'(by omega) := by
  have hdl : k < l.dropLast.length := by simp only [List.length_dropLast]; omega
  simp only [replaceLast, List.getElem_append_left hdl, List.getElem_dropLast]

/-- The last element of `replaceLast l b` is `b`. -/
theorem getElem_replaceLast_last {l : List Block} (hl : l ≠ []) (b : Block) :
    (replaceLast l b)[l.length - 1]'(by
      rw [length_replaceLast hl b]
      exact Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.zero_lt_one) = b := by
  simp only [replaceLast]
  have hdl : l.dropLast.length = l.length - 1 := List.length_dropLast
  rw [List.getElem_append_right (by omega)]
  simp [hdl]

/-! ### Forking Game State and Transitions (§2.4) -/

/-- State of the `(φ, ε, ρ)`-forking game after `round` discrete time steps. -/
@[ext]
structure GameState where
  /-- Current round index `i`. -/
  round : ℕ
  /-- Remaining replotting lock steps (`0` when unlocked). -/
  lock : ℕ
  /-- Current adversarial space `s^A_i ∈ ℝ_{>0}`. -/
  advSpace : ℝ
  /-- Positivity of adversarial space `s^A_i > 0`. -/
  advSpace_pos : 0 < advSpace
  /-- Honest chain `C_0^i` constructed so far. -/
  honestChain : Chain
  /-- Index `m ≤ round` of the last honest block shared as common prefix before forking. -/
  forkBase : ℕ
  /-- Adversarial post-fork blocks `b̃_{m+1}, ..., b̃_j`. -/
  advSuffix : List Block
  /-- Whether the adversary has branched off the honest chain (`false` while following). -/
  forking : Bool

namespace GameState

/-- Initial state of the forking game at round `0` with adversary-chosen initial space
`s^A_0 > 0` and genesis chain `C_0^0 = C̃_0^0 = b_0` (§2.4, step 1). -/
def init (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : GameState :=
  { round := 0
    lock := 0
    advSpace := sA₀
    advSpace_pos := hsA₀
    honestChain := Chain.genesis
    forkBase := 0
    advSuffix := []
    forking := false }

/-- The adversary's current full chain `C̃_0^j`, formed by extending the shared prefix
`C_0^{forkBase}` with `advSuffix`. -/
def advChain (st : GameState) : Chain :=
  ⟨st.honestChain.blocks.take st.forkBase ++ st.advSuffix⟩

/-- The `round`-block prefix `C̃_0^i` of the adversarial chain evaluated by `Λ` (§2.4). -/
def advPrefix (st : GameState) : Chain :=
  st.advChain.take st.round

@[simp]
theorem init_round (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).round = 0 := by rfl

@[simp]
theorem init_lock (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).lock = 0 := by rfl

@[simp]
theorem init_advSpace (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).advSpace = sA₀ := by rfl

@[simp]
theorem init_honestChain (sA₀ : ℝ) (hsA₀ : 0 < sA₀) :
    (init sA₀ hsA₀).honestChain = Chain.genesis := by rfl

@[simp]
theorem init_forkBase (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).forkBase = 0 := by rfl

@[simp]
theorem init_advSuffix (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).advSuffix = [] := by rfl

@[simp]
theorem init_forking (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : (init sA₀ hsA₀).forking = false := by rfl

@[simp]
theorem advChain_blocks (st : GameState) :
    st.advChain.blocks = st.honestChain.blocks.take st.forkBase ++ st.advSuffix := by rfl

@[simp]
theorem advChain_length (st : GameState) :
    st.advChain.length = min st.forkBase st.honestChain.length + st.advSuffix.length := by
  simp [advChain, Chain.blocks_length]

@[simp]
theorem advPrefix_blocks (st : GameState) :
    st.advPrefix.blocks = (st.honestChain.blocks.take st.forkBase ++ st.advSuffix).take st.round :=
  by simp [advPrefix, advChain]

end GameState

/-- Positivity of any space adjustment factor `γ ≥ (1 + ε)⁻¹` when `ε > 0`. -/
theorem gamma_pos_of_inv_le {ε γ : ℝ} (hε : 0 < ε) (hγ_lo : (1 + ε)⁻¹ ≤ γ) : 0 < γ :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith)) hγ_lo

/-- Advance the honest chain by one round using space adjustment factor `γ` with
`s^A_{i+1} = s^A_i · γ` and `s^H_{i+1} = s^A_{i+1} · φ`. -/
def advanceHonest (φ : ℝ) (hφ : 1 < φ) (st : GameState) (γ : ℝ) (hγ : 0 < γ) : Chain :=
  let sA' := st.advSpace * γ
  let sH' := sA' * φ
  let hpos : 0 < sH' := mul_pos (mul_pos st.advSpace_pos hγ) (by linarith)
  st.honestChain.append ⟨sH', hpos, 0⟩

/-- Blocks of `advanceHonest`. -/
theorem advanceHonest_blocks (φ : ℝ) (hφ : 1 < φ) (st : GameState) (γ : ℝ) (hγ : 0 < γ) :
    (advanceHonest φ hφ st γ hγ).blocks =
      st.honestChain.blocks ++
        [⟨st.advSpace * γ * φ, mul_pos (mul_pos st.advSpace_pos hγ) (by linarith), 0⟩] := by
  simp [advanceHonest]

/-- Length of `advanceHonest`. -/
theorem advanceHonest_length (φ : ℝ) (hφ : 1 < φ) (st : GameState) (γ : ℝ) (hγ : 0 < γ) :
    (advanceHonest φ hφ st γ hγ).length = st.honestChain.length + 1 := by
  simp [advanceHonest]

/-- Single-round transition relation for the `(φ, ε, ρ)`-forking game (§2.4, step 2).
In each round, the adversary chooses `γ ∈ [(1 + ε)⁻¹, 1 + ε]`, updates `s^A` and `s^H = s^A · φ`,
the honest chain appends `b_{i+1}` of space `s^H`, and the adversary either continues following
the honest chain, waits out a positive replotting lock, bootstraps `0` or more blocks of weight
`≤ s^A`, or bootstraps `0` or more blocks and replots the last block by at most `s^A` (setting
`lock := ρ - 1`). -/
inductive GameStep (φ ε : ℝ) (ρ : ℕ) : GameState → GameState → Prop
  | follow {st : GameState} (hφ : 1 < φ) (hε : 0 < ε) (γ : ℝ)
      (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1 + ε)
      (hfork : st.forking = false) :
      GameStep φ ε ρ st
        { round := st.round + 1
          lock := 0
          advSpace := st.advSpace * γ
          advSpace_pos := mul_pos st.advSpace_pos (gamma_pos_of_inv_le hε hγ_lo)
          honestChain := advanceHonest φ hφ st γ (gamma_pos_of_inv_le hε hγ_lo)
          forkBase := st.round + 1
          advSuffix := []
          forking := false }
  | lockWait {st : GameState} (hφ : 1 < φ) (hε : 0 < ε) (γ : ℝ)
      (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1 + ε)
      (hfork : st.forking = true) (hlock : 0 < st.lock) :
      GameStep φ ε ρ st
        { round := st.round + 1
          lock := st.lock - 1
          advSpace := st.advSpace * γ
          advSpace_pos := mul_pos st.advSpace_pos (gamma_pos_of_inv_le hε hγ_lo)
          honestChain := advanceHonest φ hφ st γ (gamma_pos_of_inv_le hε hγ_lo)
          forkBase := st.forkBase
          advSuffix := st.advSuffix
          forking := true }
  | bootstrap {st : GameState} (hφ : 1 < φ) (hε : 0 < ε) (γ : ℝ)
      (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1 + ε)
      (hlock : st.lock = 0)
      (newBlocks : List Block)
      (hbound : ∀ b ∈ newBlocks, b.space ≤ st.advSpace * γ) :
      GameStep φ ε ρ st
        { round := st.round + 1
          lock := 0
          advSpace := st.advSpace * γ
          advSpace_pos := mul_pos st.advSpace_pos (gamma_pos_of_inv_le hε hγ_lo)
          honestChain := advanceHonest φ hφ st γ (gamma_pos_of_inv_le hε hγ_lo)
          forkBase := st.forkBase
          advSuffix := st.advSuffix ++ newBlocks
          forking := true }
  | replot {st : GameState} (hφ : 1 < φ) (hε : 0 < ε) (γ : ℝ)
      (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ_hi : γ ≤ 1 + ε)
      (hlock : st.lock = 0)
      (newBlocks : List Block)
      (hbound : ∀ b ∈ newBlocks, b.space ≤ st.advSpace * γ)
      (hmid : st.advSuffix ++ newBlocks ≠ [])
      (b' : Block)
      (hreplot : b'.space ≤ ((st.advSuffix ++ newBlocks).getLast hmid).space + st.advSpace * γ) :
      GameStep φ ε ρ st
        { round := st.round + 1
          lock := ρ - 1
          advSpace := st.advSpace * γ
          advSpace_pos := mul_pos st.advSpace_pos (gamma_pos_of_inv_le hε hγ_lo)
          honestChain := advanceHonest φ hφ st γ (gamma_pos_of_inv_le hε hγ_lo)
          forkBase := st.forkBase
          advSuffix := replaceLast (st.advSuffix ++ newBlocks) b'
          forking := true }

/-- States reachable from some valid initial state `GameState.init sA₀ hsA₀` in the
`(φ, ε, ρ)`-forking game. -/
inductive Reachable (φ ε : ℝ) (ρ : ℕ) : GameState → Prop
  | init (sA₀ : ℝ) (hsA₀ : 0 < sA₀) : Reachable φ ε ρ (GameState.init sA₀ hsA₀)
  | step {st st' : GameState} : Reachable φ ε ρ st → GameStep φ ε ρ st st' → Reachable φ ε ρ st'

/-- A game state `st` is an `ℓ`-winning terminal state for rule `Λ` in the `(φ, ε, ρ, Λ)`-forking
game (§2.4): reachable, actively forked at `st.forkBase`, unlocked (`lock = 0`), with adversarial
chain length at least `round`, exact fork point `commonPrefixLen = forkBase`, winning under `Λ`,
and fork length `ℓ`. -/
structure IsWinningState (φ ε : ℝ) (ρ : ℕ) (Λ : ChainSelectionRule) (st : GameState) (ℓ : ℕ) :
    Prop where
  /-- The state is legally reachable from some initial state. -/
  reachable : Reachable φ ε ρ st
  /-- The adversary has forked off the honest chain. -/
  forking : st.forking = true
  /-- No replotting lock is active at stopping time. -/
  lock_zero : st.lock = 0
  /-- The adversarial chain is at least as long as the honest chain. -/
  adv_len_ge : st.round ≤ st.advChain.length
  /-- The common prefix length equals `st.forkBase`. -/
  common_prefix : st.honestChain.commonPrefixLen st.advPrefix = st.forkBase
  /-- At least one diverging round occurred after `st.forkBase`. -/
  forkBase_lt : st.forkBase < st.round
  /-- The chain selection rule picks the adversarial chain prefix (`Λ(C, C̃) = 1`). -/
  rule_wins : Λ st.honestChain st.advPrefix = true
  /-- The fork length equals `ℓ`. -/
  fork_len : st.honestChain.forkLength st.advPrefix = ℓ

/-- The `(φ, ε, ρ, Λ)`-forking game can be `ℓ`-won if there exists an `ℓ`-winning terminal
state. -/
def CanWin (φ ε : ℝ) (ρ : ℕ) (Λ : ChainSelectionRule) (ℓ : ℕ) : Prop :=
  ∃ st : GameState, IsWinningState φ ε ρ Λ st ℓ

/-- Characterization of `CanWin` in terms of an `IsWinningState` witness. -/
theorem canWin_iff (φ ε : ℝ) (ρ : ℕ) (Λ : ChainSelectionRule) (ℓ : ℕ) :
    CanWin φ ε ρ Λ ℓ ↔ ∃ st : GameState, IsWinningState φ ε ρ Λ st ℓ := by rfl

/-! ### Structural and Replot-Accounting Invariants -/

/-- Master inductive invariant satisfied by every reachable state when `1 ≤ ρ`. -/
structure StateInvariant (φ ε : ℝ) (ρ : ℕ) (st : GameState) : Prop where
  /-- The honest chain length equals the round counter. -/
  honest_len : st.honestChain.length = st.round
  /-- The fork base never exceeds the current round. -/
  forkBase_le : st.forkBase ≤ st.round
  /-- Before forking starts, `forkBase = round`, `lock = 0`, and `advSuffix = []`. -/
  not_forking : st.forking = false → st.forkBase = st.round ∧ st.lock = 0 ∧ st.advSuffix = []
  /-- After round `0`, the latest honest block space equals `st.advSpace * φ`. -/
  last_honest : ∀ hpos : 0 < st.round,
    (st.honestChain.blocks[st.round - 1]'(by
      change st.round - 1 < st.honestChain.length; omega)).space = st.advSpace * φ
  /-- Consecutive honest blocks vary by at most a factor of `1 + ε` downwards. -/
  honest_ratio_lo : ∀ t : ℕ, ∀ ht : t + 1 < st.honestChain.blocks.length,
    (st.honestChain.blocks[t]'(by omega)).space / (1 + ε) ≤ (st.honestChain.blocks[t + 1]'ht).space
  /-- Consecutive honest blocks vary by at most a factor of `1 + ε` upwards. -/
  honest_ratio_hi : ∀ t : ℕ, ∀ ht : t + 1 < st.honestChain.blocks.length,
    (st.honestChain.blocks[t + 1]'ht).space ≤ (st.honestChain.blocks[t]'(by omega)).space * (1 + ε)
  /-- Per-block replot accounting: there exist nonnegative integer replot counts `replots` for
  `st.advSuffix` consuming at most `(round - forkBase) + lock` total rounds and bounding each
  adversarial block's space by `(1 + replots[k]) * M` for any upper bound `M` on adversarial
  space during the fork. -/
  replot_accounting :
    ∃ replots : List ℕ, ∃ hrl : replots.length = st.advSuffix.length,
      ρ * replots.sum ≤ (st.round - st.forkBase) + st.lock ∧
      ∀ M : ℝ,
        (∀ t : ℕ, ∀ ht : t < st.honestChain.blocks.length, st.forkBase ≤ t →
          (st.honestChain.blocks[t]'ht).space ≤ M * φ) →
        ∀ k : ℕ, ∀ hk : k < st.advSuffix.length,
          (st.advSuffix[k]'hk).space ≤
            (1 + (replots[k]'(by omega) : ℝ)) * M

private theorem advanceHonest_ratio_lo {φ ε : ℝ} {ρ : ℕ} {st : GameState}
    (inv : StateInvariant φ ε ρ st) (hφ : 1 < φ) {γ : ℝ}
    (hγ_lo : (1 + ε)⁻¹ ≤ γ) (hγ : 0 < γ) :
    ∀ t : ℕ, ∀ ht : t + 1 < (advanceHonest φ hφ st γ hγ).blocks.length,
      ((advanceHonest φ hφ st γ hγ).blocks[t]'(by omega)).space / (1 + ε) ≤
        ((advanceHonest φ hφ st γ hγ).blocks[t + 1]'ht).space := by
  intro t ht
  have hstlen : st.honestChain.blocks.length = st.round := inv.honest_len
  have hlen : (advanceHonest φ hφ st γ hγ).blocks.length = st.round + 1 := by
    rw [advanceHonest_blocks]; simp [hstlen]
  by_cases hlt : t + 1 < st.round
  · have hlt' : t + 1 < st.honestChain.blocks.length := by omega
    simp only [advanceHonest_blocks]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact inv.honest_ratio_lo t hlt'
  · have hteq : t + 1 = st.round := by omega
    have hpos : 0 < st.round := by omega
    have ht_eq : t = st.round - 1 := by omega
    simp only [advanceHonest_blocks]
    have hlast : (st.honestChain.blocks ++
        [⟨st.advSpace * γ * φ, mul_pos (mul_pos st.advSpace_pos hγ) (by linarith), 0⟩])[t + 1]'(by
          simp [hstlen]; omega) =
        ⟨st.advSpace * γ * φ, mul_pos (mul_pos st.advSpace_pos hγ) (by linarith), 0⟩ := by
      rw [List.getElem_append_right (by omega)]
      simp [hstlen, hteq]
    rw [hlast, List.getElem_append_left (by omega)]
    have hprev : (st.honestChain.blocks[t]'(by omega)).space = st.advSpace * φ := by
      have h := inv.last_honest hpos
      simpa [ht_eq] using h
    rw [hprev]
    have hmul : st.advSpace * (1 + ε)⁻¹ * φ ≤ st.advSpace * γ * φ := by
      have h1 : st.advSpace * (1 + ε)⁻¹ ≤ st.advSpace * γ :=
        mul_le_mul_of_nonneg_left hγ_lo (le_of_lt st.advSpace_pos)
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    calc
      st.advSpace * φ / (1 + ε) = st.advSpace * (1 + ε)⁻¹ * φ := by ring
      _ ≤ st.advSpace * γ * φ := hmul

private theorem advanceHonest_ratio_hi {φ ε : ℝ} {ρ : ℕ} {st : GameState}
    (inv : StateInvariant φ ε ρ st) (hφ : 1 < φ) {γ : ℝ}
    (hγ_hi : γ ≤ 1 + ε) (hγ : 0 < γ) :
    ∀ t : ℕ, ∀ ht : t + 1 < (advanceHonest φ hφ st γ hγ).blocks.length,
      ((advanceHonest φ hφ st γ hγ).blocks[t + 1]'ht).space ≤
        ((advanceHonest φ hφ st γ hγ).blocks[t]'(by omega)).space * (1 + ε) := by
  intro t ht
  have hstlen : st.honestChain.blocks.length = st.round := inv.honest_len
  have hlen : (advanceHonest φ hφ st γ hγ).blocks.length = st.round + 1 := by
    rw [advanceHonest_blocks]; simp [hstlen]
  by_cases hlt : t + 1 < st.round
  · have hlt' : t + 1 < st.honestChain.blocks.length := by omega
    simp only [advanceHonest_blocks]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact inv.honest_ratio_hi t hlt'
  · have hteq : t + 1 = st.round := by omega
    have hpos : 0 < st.round := by omega
    have ht_eq : t = st.round - 1 := by omega
    simp only [advanceHonest_blocks]
    have hlast : (st.honestChain.blocks ++
        [⟨st.advSpace * γ * φ, mul_pos (mul_pos st.advSpace_pos hγ) (by linarith), 0⟩])[t + 1]'(by
          simp [hstlen]; omega) =
        ⟨st.advSpace * γ * φ, mul_pos (mul_pos st.advSpace_pos hγ) (by linarith), 0⟩ := by
      rw [List.getElem_append_right (by omega)]
      simp [hstlen, hteq]
    rw [hlast, List.getElem_append_left (by omega)]
    have hprev : (st.honestChain.blocks[t]'(by omega)).space = st.advSpace * φ := by
      have h := inv.last_honest hpos
      simpa [ht_eq] using h
    rw [hprev]
    have h1 : st.advSpace * γ ≤ st.advSpace * (1 + ε) :=
      mul_le_mul_of_nonneg_left hγ_hi (le_of_lt st.advSpace_pos)
    calc
      st.advSpace * γ * φ ≤ st.advSpace * (1 + ε) * φ :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = st.advSpace * φ * (1 + ε) := by ring

private theorem advanceHonest_last {φ : ℝ} (hφ : 1 < φ) {st : GameState}
    (hlen : st.honestChain.length = st.round) {γ : ℝ} (hγ : 0 < γ) :
    ((advanceHonest φ hφ st γ hγ).blocks[st.round]'(by
      rw [advanceHonest_blocks]
      have : st.honestChain.blocks.length = st.round := hlen
      simp [this])).space = st.advSpace * γ * φ := by
  simp only [advanceHonest_blocks]
  have hstlen : st.honestChain.blocks.length = st.round := hlen
  rw [List.getElem_append_right (by omega)]
  simp [hstlen]

private theorem restrict_M_bound {φ : ℝ} (hφ : 1 < φ) {st : GameState}
    (hlen : st.honestChain.length = st.round) (hfb : st.forkBase ≤ st.round)
    {γ : ℝ} (hγ : 0 < γ) {M : ℝ}
    (hM : ∀ t : ℕ, ∀ ht : t < (advanceHonest φ hφ st γ hγ).blocks.length, st.forkBase ≤ t →
      ((advanceHonest φ hφ st γ hγ).blocks[t]'ht).space ≤ M * φ) :
    (∀ t : ℕ, ∀ ht : t < st.honestChain.blocks.length, st.forkBase ≤ t →
      (st.honestChain.blocks[t]'ht).space ≤ M * φ) ∧ st.advSpace * γ ≤ M := by
  have hstlen : st.honestChain.blocks.length = st.round := hlen
  constructor
  · intro t ht hge
    have ht' : t < (advanceHonest φ hφ st γ hγ).blocks.length := by
      rw [advanceHonest_blocks]; simp; omega
    have h := hM t ht' hge
    simp only [advanceHonest_blocks] at h
    rwa [List.getElem_append_left ht] at h
  · have hlt : st.round < (advanceHonest φ hφ st γ hγ).blocks.length := by
      rw [advanceHonest_blocks]; simp [hstlen]
    have h := hM st.round hlt hfb
    rw [advanceHonest_last hφ hlen hγ] at h
    have hφpos : 0 < φ := by linarith
    exact le_of_mul_le_mul_right h hφpos

/-- Every reachable state of the `(φ, ε, ρ)`-forking game satisfies `StateInvariant` whenever
`1 ≤ ρ`. -/
theorem Reachable.invariant {φ ε : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) {st : GameState}
    (hr : Reachable φ ε ρ st) : StateInvariant φ ε ρ st := by
  induction hr with
  | init sA₀ hsA₀ =>
    refine ⟨by simp [GameState.init], le_rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by simp at h,
      fun t ht => by simp [Chain.genesis_blocks] at ht,
      fun t ht => by simp [Chain.genesis_blocks] at ht,
      ⟨[], rfl, by simp, fun _ _ k hk => by simp at hk⟩⟩
  | @step st0 _ hr hstep ih =>
    cases hstep with
    | follow hφ hε γ hγ_lo hγ_hi hfork =>
      have hγ := gamma_pos_of_inv_le hε hγ_lo
      refine ⟨by rw [advanceHonest_length, ih.honest_len], le_rfl,
        fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => advanceHonest_last hφ ih.honest_len hγ,
        advanceHonest_ratio_lo ih hφ hγ_lo hγ,
        advanceHonest_ratio_hi ih hφ hγ_hi hγ,
        ⟨[], rfl, by simp, fun _ _ k hk => by simp at hk⟩⟩
    | lockWait hφ hε γ hγ_lo hγ_hi hfork hlock =>
      have hγ := gamma_pos_of_inv_le hε hγ_lo
      rcases ih.replot_accounting with ⟨replots, hrl, hrsum, hrbound⟩
      refine ⟨by rw [advanceHonest_length, ih.honest_len],
        by dsimp only; have := ih.forkBase_le; omega,
        fun h => by simp at h,
        fun _ => advanceHonest_last hφ ih.honest_len hγ,
        advanceHonest_ratio_lo ih hφ hγ_lo hγ,
        advanceHonest_ratio_hi ih hφ hγ_hi hγ,
        ⟨replots, hrl, ?_, ?_⟩⟩
      · dsimp only
        have hfb := ih.forkBase_le
        omega
      · intro M hM k hk
        have hM' := (restrict_M_bound hφ ih.honest_len ih.forkBase_le hγ hM).1
        exact hrbound M hM' k hk
    | bootstrap hφ hε γ hγ_lo hγ_hi hlock newBlocks hbound =>
      have hγ := gamma_pos_of_inv_le hε hγ_lo
      rcases ih.replot_accounting with ⟨replots, hrl, hrsum, hrbound⟩
      refine ⟨by rw [advanceHonest_length, ih.honest_len],
        by dsimp only; have := ih.forkBase_le; omega,
        fun h => by simp at h,
        fun _ => advanceHonest_last hφ ih.honest_len hγ,
        advanceHonest_ratio_lo ih hφ hγ_lo hγ,
        advanceHonest_ratio_hi ih hφ hγ_hi hγ,
        ⟨replots ++ List.replicate newBlocks.length 0, by simp [hrl], ?_, ?_⟩⟩
      · dsimp only
        simp only [List.sum_append, List.sum_replicate, smul_zero, add_zero]
        have hfb := ih.forkBase_le
        omega
      · intro M hM k hk
        rcases restrict_M_bound hφ ih.honest_len ih.forkBase_le hγ hM with ⟨hM', hsA⟩
        by_cases hlt : k < st0.advSuffix.length
        · rw [List.getElem_append_left hlt]
          have hidx : (replots ++ List.replicate newBlocks.length 0)[k]'(by simp [hrl]; omega) =
              replots[k]'(by omega) := List.getElem_append_left (by omega)
          rw [hidx]
          exact hrbound M hM' k hlt
        · have hk2 : k - st0.advSuffix.length < newBlocks.length := by
            simp only [List.length_append] at hk; omega
          rw [List.getElem_append_right (by omega)]
          have hidx : (replots ++ List.replicate newBlocks.length 0)[k]'(by simp [hrl]; omega) =
              0 := by
            rw [List.getElem_append_right (by omega), List.getElem_replicate]
          rw [hidx]
          have hmem : newBlocks[k - st0.advSuffix.length]'hk2 ∈ newBlocks := List.getElem_mem hk2
          have hb := hbound _ hmem
          simp only [Nat.cast_zero, add_zero, one_mul]
          exact le_trans hb hsA
    | replot hφ hε γ hγ_lo hγ_hi hlock newBlocks hbound hmid b' hreplot =>
      have hγ := gamma_pos_of_inv_le hε hγ_lo
      rcases ih.replot_accounting with ⟨replots, hrl, hrsum, hrbound⟩
      let mid := st0.advSuffix ++ newBlocks
      let midRep := replots ++ List.replicate newBlocks.length 0
      have hmidLen : midRep.length = mid.length := by simp [mid, midRep, hrl]
      have hmidRep_ne : midRep ≠ [] := by
        intro h
        apply hmid
        rw [← List.length_eq_zero_iff, ← hmidLen, h]
        rfl
      have hmidRep_split : midRep.dropLast ++ [midRep.getLast hmidRep_ne] = midRep :=
        List.dropLast_append_getLast hmidRep_ne
      let rep' := midRep.dropLast ++ [midRep.getLast hmidRep_ne + 1]
      have hrep'_len : rep'.length = (replaceLast mid b').length := by
        rw [length_replaceLast hmid b']
        have hpos : 0 < midRep.length := List.length_pos_of_ne_nil hmidRep_ne
        have hpos' : 0 < mid.length := hmidLen ▸ hpos
        simp only [rep', List.length_append, List.length_dropLast, List.length_singleton]
        rw [hmidLen]
        simp only [mid, List.length_append] at hpos' ⊢
        omega
      have hrep'_sum : rep'.sum = replots.sum + 1 := by
        have hmidSum : midRep.sum = replots.sum := by
          simp [midRep, List.sum_append, List.sum_replicate]
        have hsplitSum : midRep.dropLast.sum + midRep.getLast hmidRep_ne = midRep.sum := by
          conv_rhs => rw [← hmidRep_split]
          simp [List.sum_append]
        simp only [rep', List.sum_append, List.sum_singleton]
        omega
      refine ⟨by rw [advanceHonest_length, ih.honest_len],
        by dsimp only; have := ih.forkBase_le; omega,
        fun h => by simp at h,
        fun _ => advanceHonest_last hφ ih.honest_len hγ,
        advanceHonest_ratio_lo ih hφ hγ_lo hγ,
        advanceHonest_ratio_hi ih hφ hγ_hi hγ,
        ⟨rep', hrep'_len, ?_, ?_⟩⟩
      · dsimp only
        rw [hrep'_sum, mul_add, mul_one]
        have hfb := ih.forkBase_le
        rw [hlock, add_zero] at hrsum
        omega
      · intro M hM k hk
        rcases restrict_M_bound hφ ih.honest_len ih.forkBase_le hγ hM with ⟨hM', hsA⟩
        have hmidBound : ∀ j : ℕ, ∀ hj : j < mid.length,
            (mid[j]'hj).space ≤ (1 + (midRep[j]'(by omega) : ℝ)) * M := by
          intro j hj
          by_cases hlt : j < st0.advSuffix.length
          · have h1 : mid[j]'hj = st0.advSuffix[j]'hlt := List.getElem_append_left hlt
            have h2 : midRep[j]'(by omega) = replots[j]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [h1, h2]
            exact hrbound M hM' j hlt
          · have hj2 : j - st0.advSuffix.length < newBlocks.length := by
              simp only [mid, List.length_append] at hj; omega
            have h1 : mid[j]'hj = newBlocks[j - st0.advSuffix.length]'hj2 :=
              List.getElem_append_right (by omega)
            have h2 : midRep[j]'(by omega) = 0 := by
              simp only [midRep]
              rw [List.getElem_append_right (by omega), List.getElem_replicate]
            rw [h1, h2]
            simp only [Nat.cast_zero, add_zero, one_mul]
            exact le_trans (hbound _ (List.getElem_mem hj2)) hsA
        have hkl : k < mid.length := by
          dsimp only at hk
          rwa [length_replaceLast hmid b'] at hk
        have hrep'_mid : rep'.length = mid.length := by
          rw [hrep'_len, length_replaceLast hmid b']
        by_cases hlast : k + 1 < mid.length
        · rw [getElem_replaceLast_lt hmid b' hlast]
          have hdl : k < midRep.dropLast.length := by simp only [List.length_dropLast]; omega
          have hrepk : rep'[k]'(by omega) = midRep[k]'(by omega) := by
            simp only [rep', List.getElem_append_left hdl, List.getElem_dropLast]
          rw [hrepk]
          exact hmidBound k hkl
        · have hkeq : k = mid.length - 1 := by omega
          have hget : (replaceLast mid b')[k]'hk = b' := by
            subst hkeq
            exact getElem_replaceLast_last hmid b'
          have hdl : midRep.dropLast.length = mid.length - 1 := by
            simp only [List.length_dropLast]; omega
          have hrepk : rep'[k]'(by omega) = midRep.getLast hmidRep_ne + 1 := by
            simp only [rep']
            rw [List.getElem_append_right (by omega)]
            simp [hdl, hkeq]
          rw [hget, hrepk]
          have hlastIdx : mid.length - 1 < mid.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hmid) Nat.zero_lt_one
          have hgl : (mid.getLast hmid).space = (mid[mid.length - 1]'hlastIdx).space := by
            rw [List.getLast_eq_getElem]
          have hglRep : midRep.getLast hmidRep_ne = midRep[mid.length - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          have hmb := hmidBound (mid.length - 1) hlastIdx
          rw [← hgl, ← hglRep] at hmb
          push_cast
          linarith

/-- Consecutive `(1 + ε)`-Lipschitz ratio implies the multi-step bound
`s(b_x) ≤ s(b_i) * (1 + ε)^{|i - x|}` along the honest chain of any reachable state. -/
theorem Reachable.honest_space_le_mul_pow_dist {φ ε : ℝ} {ρ : ℕ} (hε : 0 < ε) (hρ : 1 ≤ ρ)
    {st : GameState} (hr : Reachable φ ε ρ st) {x i : ℕ}
    (hx : x < st.honestChain.blocks.length) (hi : i < st.honestChain.blocks.length) :
    (st.honestChain.blocks[x]'hx).space ≤
      (st.honestChain.blocks[i]'hi).space * (1 + ε) ^ Nat.dist i x := by
  have inv := hr.invariant hρ
  have h1e : 0 < 1 + ε := by linarith
  have hstep_right : ∀ d : ℕ, ∀ a : ℕ, ∀ ha : a + d < st.honestChain.blocks.length,
      (st.honestChain.blocks[a]'(by omega)).space ≤
        (st.honestChain.blocks[a + d]'ha).space * (1 + ε) ^ d := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := inv.honest_ratio_lo (a + d) ha
      have h3 : (st.honestChain.blocks[a + d]'(by omega)).space ≤
          (st.honestChain.blocks[a + d + 1]'ha).space * (1 + ε) :=
        (div_le_iff₀ h1e).mp h2
      calc
        (st.honestChain.blocks[a]'(by omega)).space
            ≤ (st.honestChain.blocks[a + d]'(by omega)).space * (1 + ε) ^ d := h1
        _ ≤ ((st.honestChain.blocks[a + d + 1]'ha).space * (1 + ε)) * (1 + ε) ^ d :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (le_of_lt h1e) _)
        _ = (st.honestChain.blocks[a + d + 1]'ha).space * (1 + ε) ^ (d + 1) := by ring
  have hstep_left : ∀ d : ℕ, ∀ a : ℕ, ∀ ha : a + d < st.honestChain.blocks.length,
      (st.honestChain.blocks[a + d]'ha).space ≤
        (st.honestChain.blocks[a]'(by omega)).space * (1 + ε) ^ d := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := inv.honest_ratio_hi (a + d) ha
      calc
        (st.honestChain.blocks[a + d + 1]'ha).space
            ≤ (st.honestChain.blocks[a + d]'(by omega)).space * (1 + ε) := h2
        _ ≤ ((st.honestChain.blocks[a]'(by omega)).space * (1 + ε) ^ d) * (1 + ε) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt h1e)
        _ = (st.honestChain.blocks[a]'(by omega)).space * (1 + ε) ^ (d + 1) := by ring
  rcases le_total x i with hxi | hix
  · have hdist : Nat.dist i x = i - x := by rw [Nat.dist_comm]; exact Nat.dist_eq_sub_of_le hxi
    rw [hdist]
    have hsum : x + (i - x) = i := Nat.add_sub_of_le hxi
    have h := hstep_right (i - x) x (by omega)
    simpa [hsum] using h
  · have hdist : Nat.dist i x = x - i := Nat.dist_eq_sub_of_le hix
    rw [hdist]
    have hsum : i + (x - i) = x := Nat.add_sub_of_le hix
    have h := hstep_left (x - i) i (by omega)
    simpa [hsum] using h

/-! ### Reusable Adversary Execution Combinators -/

/-- Advance `n` rounds with constant space (`γ = 1`) while keeping `lock = 0` and leaving
`advSuffix` unchanged (idling). -/
theorem reach_const_idle {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (n : ℕ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (hfork : n = 0 → st.forking = true) :
    Reachable φ ε ρ
      { round := st.round + n
        lock := 0
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate n ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true } := by
  induction n with
  | zero =>
    have hf := hfork rfl
    have heq :
        ({ round := st.round + 0
           lock := 0
           advSpace := st.advSpace
           advSpace_pos := st.advSpace_pos
           honestChain := ⟨st.honestChain.blocks ++
             List.replicate 0 ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
           forkBase := st.forkBase
           advSuffix := st.advSuffix
           forking := true } : GameState) = st := by
      cases st
      simp_all
    rw [heq]
    exact hr
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
      have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
      have hst := GameStep.bootstrap (ρ := ρ) hφ hε 1 h1lo h1hi hlock [] (by simp)
      have hr' := Reachable.step hr hst
      convert hr' using 1
      ext <;> simp [advanceHonest_blocks]
    · have ih' := ih (fun h => False.elim (hm h))
      have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
      have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
      let stMid : GameState :=
        { round := st.round + m
          lock := 0
          advSpace := st.advSpace
          advSpace_pos := st.advSpace_pos
          honestChain := ⟨st.honestChain.blocks ++
            List.replicate m ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
          forkBase := st.forkBase
          advSuffix := st.advSuffix
          forking := true }
      have hst := GameStep.bootstrap (st := stMid) (ρ := ρ) hφ hε 1 h1lo h1hi rfl [] (by simp)
      have hr' := Reachable.step ih' hst
      convert hr' using 1
      ext
      · simp [stMid]; omega
      · simp
      · simp [stMid]
      · simp [stMid, advanceHonest_blocks, List.replicate_succ', List.append_assoc]
      · simp [stMid]
      · simp [stMid]
      · simp

/-- Advance `n` locked rounds (`lockWait`) with constant space (`γ = 1`), decrementing `lock`
by `n`. -/
theorem reach_const_lockWait {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (n : ℕ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hfork : st.forking = true)
    (hlock : n ≤ st.lock) :
    Reachable φ ε ρ
      { round := st.round + n
        lock := st.lock - n
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate n ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true } := by
  induction n with
  | zero =>
    have heq :
        ({ round := st.round + 0
           lock := st.lock - 0
           advSpace := st.advSpace
           advSpace_pos := st.advSpace_pos
           honestChain := ⟨st.honestChain.blocks ++
             List.replicate 0 ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
           forkBase := st.forkBase
           advSuffix := st.advSuffix
           forking := true } : GameState) = st := by
      cases st
      simp_all
    rw [heq]
    exact hr
  | succ m ih =>
    have ih' := ih (by omega)
    have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
    have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
    have hpos : 0 < st.lock - m := by omega
    let stMid : GameState :=
      { round := st.round + m
        lock := st.lock - m
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate m ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix
        forking := true }
    have hst := GameStep.lockWait (st := stMid) (ρ := ρ) hφ hε 1 h1lo h1hi rfl hpos
    have hr' := Reachable.step ih' hst
    convert hr' using 1
    ext
    · simp [stMid]; omega
    · simp [stMid]; omega
    · simp [stMid]
    · simp [stMid, advanceHonest_blocks, List.replicate_succ', List.append_assoc]
    · simp [stMid]
    · simp [stMid]
    · simp

/-- Execute a single replot cycle of `ρ` rounds (`1` replot + `ρ - 1` lock-wait rounds) with
constant space (`γ = 1`), optionally bootstrapping `newBlocks` on the first round and replacing
the tip with `b'`, ending with `lock = 0`. -/
theorem reach_const_replot_cycle {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (newBlocks : List Block) (hbound : ∀ b ∈ newBlocks, b.space ≤ st.advSpace)
    (hmid : st.advSuffix ++ newBlocks ≠ []) (b' : Block)
    (hreplot : b'.space ≤ ((st.advSuffix ++ newBlocks).getLast hmid).space + st.advSpace) :
    Reachable φ ε ρ
      { round := st.round + ρ
        lock := 0
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate ρ ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := replaceLast (st.advSuffix ++ newBlocks) b'
        forking := true } := by
  have h1lo : (1 + ε)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
  have h1hi : (1 : ℝ) ≤ 1 + ε := by linarith
  have hst := GameStep.replot (ρ := ρ) hφ hε 1 h1lo h1hi hlock newBlocks
    (by simpa using hbound) hmid b' (by simpa using hreplot)
  have hr1 := Reachable.step hr hst
  have hr2 := reach_const_lockWait hφ hε (ρ - 1) hr1 rfl le_rfl
  convert hr2 using 1
  refine GameState.ext (by simp; omega) (by simp) (by simp) ?_ (by simp) (by simp) (by simp)
  apply Chain.ext
  simp only [advanceHonest_blocks, mul_one, List.append_assoc]
  congr 1
  let honBlk : Block := ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩
  have hrep : [honBlk] ++ List.replicate (ρ - 1) honBlk = List.replicate ρ honBlk := by
    have h1 : 1 + (ρ - 1) = ρ := by omega
    rw [← List.replicate_one, ← List.replicate_add, h1]
  exact hrep.symm

/-- Build a single target block `b` using `r ≥ 1` replot cycles (`r * ρ` rounds) under constant
space (`γ = 1`), assuming `b.space ≤ (1 + r) * st.advSpace`, ending with `lock = 0`. -/
theorem reach_build_block_by_replot {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (b : Block) (r : ℕ) (hr_pos : 1 ≤ r)
    (hb : b.space ≤ (1 + (r : ℝ)) * st.advSpace) :
    Reachable φ ε ρ
      { round := st.round + r * ρ
        lock := 0
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate (r * ρ) ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix ++ [b]
        forking := true } := by
  have haux : ∀ m : ℕ, 1 ≤ m → ∀ (blk : Block), blk.space ≤ (1 + (m : ℝ)) * st.advSpace →
      Reachable φ ε ρ
        { round := st.round + m * ρ
          lock := 0
          advSpace := st.advSpace
          advSpace_pos := st.advSpace_pos
          honestChain := ⟨st.honestChain.blocks ++
            List.replicate (m * ρ) ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
          forkBase := st.forkBase
          advSuffix := st.advSuffix ++ [blk]
          forking := true } := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ blk hblk
      by_cases hk : k = 0
      · subst hk
        let seed : Block := ⟨st.advSpace, st.advSpace_pos, blk.id⟩
        have hmid : st.advSuffix ++ [seed] ≠ [] := by simp
        have hgl : ((st.advSuffix ++ [seed]).getLast hmid).space = st.advSpace := by
          simp [seed]
        have hrep : blk.space ≤ ((st.advSuffix ++ [seed]).getLast hmid).space + st.advSpace := by
          rw [hgl]
          push_cast at hblk
          linarith
        have h1 := reach_const_replot_cycle hφ hε hρ hr hlock [seed]
          (by simp [seed]) hmid blk hrep
        convert h1 using 1
        ext
        · simp
        · rfl
        · rfl
        · simp
        · rfl
        · simp [replaceLast_append_singleton]
        · rfl
      · have hk_pos : 1 ≤ k := by omega
        let midSpace : ℝ := min blk.space ((1 + (k : ℝ)) * st.advSpace)
        have hmid_pos : 0 < midSpace := by
          apply lt_min blk.space_pos
          exact mul_pos (by positivity) st.advSpace_pos
        let midBlk : Block := ⟨midSpace, hmid_pos, blk.id⟩
        have hmid_le : midBlk.space ≤ (1 + (k : ℝ)) * st.advSpace := min_le_right _ _
        have hrk := ih hk_pos midBlk hmid_le
        have hmid_ne : (st.advSuffix ++ [midBlk]) ++ [] ≠ [] := by simp
        have hrep : blk.space ≤
            (((st.advSuffix ++ [midBlk]) ++ []).getLast hmid_ne).space + st.advSpace := by
          simp only [List.append_nil, List.getLast_concat]
          simp only [midBlk, midSpace]
          rcases le_total blk.space ((1 + (k : ℝ)) * st.advSpace) with hle | hge
          · rw [min_eq_left hle]
            linarith [st.advSpace_pos]
          · rw [min_eq_right hge]
            push_cast at hblk
            linarith
        have hnext := reach_const_replot_cycle hφ hε hρ hrk rfl [] (by simp) hmid_ne blk hrep
        convert hnext using 1
        ext
        · simp only [Nat.succ_mul]; omega
        · rfl
        · rfl
        · simp only [List.append_assoc, ← List.replicate_add, Nat.succ_mul]
        · rfl
        · simp [replaceLast_append_singleton]
        · rfl
  exact haux r hr_pos b hb

/-- Build a list of target blocks `bs` with positive replot budgets `(b, r)` sequentially under
constant space (`γ = 1`), taking `(bs.map Prod.snd).sum * ρ` total rounds. -/
theorem reach_build_blocks_by_replot {φ ε : ℝ} {ρ : ℕ} (hφ : 1 < φ) (hε : 0 < ε) (hρ : 1 ≤ ρ)
    (bs : List (Block × ℕ)) (hpos : ∀ p ∈ bs, 1 ≤ p.2)
    {st : GameState} (hr : Reachable φ ε ρ st) (hlock : st.lock = 0)
    (hfork : bs = [] → st.forking = true)
    (hbound : ∀ p ∈ bs, p.1.space ≤ (1 + (p.2 : ℝ)) * st.advSpace) :
    Reachable φ ε ρ
      { round := st.round + (bs.map Prod.snd).sum * ρ
        lock := 0
        advSpace := st.advSpace
        advSpace_pos := st.advSpace_pos
        honestChain := ⟨st.honestChain.blocks ++
          List.replicate ((bs.map Prod.snd).sum * ρ)
            ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
        forkBase := st.forkBase
        advSuffix := st.advSuffix ++ bs.map Prod.fst
        forking := true } := by
  induction bs generalizing st with
  | nil =>
    have hf := hfork rfl
    have heq :
        ({ round := st.round + (([] : List (Block × ℕ)).map Prod.snd).sum * ρ
           lock := 0
           advSpace := st.advSpace
           advSpace_pos := st.advSpace_pos
           honestChain := ⟨st.honestChain.blocks ++
             List.replicate ((([] : List (Block × ℕ)).map Prod.snd).sum * ρ)
               ⟨st.advSpace * φ, mul_pos st.advSpace_pos (by linarith), 0⟩⟩
           forkBase := st.forkBase
           advSuffix := st.advSuffix ++ ([] : List (Block × ℕ)).map Prod.fst
           forking := true } : GameState) = st := by
      cases st
      simp_all
    rw [heq]
    exact hr
  | cons p ps ih =>
    have hp1 : 1 ≤ p.2 := hpos p (by simp)
    have hpb : p.1.space ≤ (1 + (p.2 : ℝ)) * st.advSpace := hbound p (by simp)
    have hr1 := reach_build_block_by_replot hφ hε hρ hr hlock p.1 p.2 hp1 hpb
    have hr2 := ih (fun q hq => hpos q (by simp [hq])) hr1 rfl (fun _ => rfl)
      (fun q hq => hbound q (by simp [hq]))
    convert hr2 using 1
    ext
    · simp only [List.map_cons, List.sum_cons, add_mul]; omega
    · rfl
    · rfl
    · simp only [List.append_assoc, List.map_cons, List.sum_cons, add_mul, ← List.replicate_add]
    · rfl
    · simp [List.append_assoc]
    · rfl

/-- The trivial biased chain selection rule `fun _ _ ↦ false` (which always selects its first
argument regardless of the input chains, violating `IsOrderIndependent`) can never be won. -/
theorem alwaysHonestRule_not_canWin (φ ε : ℝ) (ρ ℓ : ℕ) :
    ¬ CanWin φ ε ρ (fun _ _ => false) ℓ := by
  rintro ⟨st, h⟩
  have hwin := h.rule_wins
  simp at hwin

end Papers.arxiv_2505_14891
