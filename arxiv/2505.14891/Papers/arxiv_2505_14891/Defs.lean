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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Dist

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chains, Space Profiles, and Chain Selection Rules

Core definitions for the Proof-of-Space longest-chain model in Section 2 of
Mirza Ahad Baig and Krzysztof Pietrzak, *On the (in)security of Proofs-of-Space based
Longest-Chain Blockchains* (`arXiv:2505.14891`).

## Main definitions

- `Block`, `genesisBlock`, `Chain`: blocks with positive space weights and finite chains
  anchored at the genesis block (`s(b_0) = 1`).
- `Chain.commonPrefixLen`, `Chain.forkLength`, `Chain.totalWeight`, `Chain.forkSuffix`:
  common prefix length, fork length, cumulative weight, and post-fork space profile.
- `ChainSelectionRule`, `IsOrderIndependent`, `IsAntisymmetricRule`: chain selection rules
  and order-independence / antisymmetry conditions.
- `highestWeightRule`: highest-weight rule `Λ_w` (§2.2).
- `genesisWindowWeight`, `genesisRule`: Ouroboros Genesis rule `Λ_genesis^k` (§2.2).
- `tentValue`, `CoversTent`, `maxTentSize`, `forkTentSize`, `tentRule`, `tentRuleLiberal`,
  `tentRulePaper`: tents and the tent chain selection rule `Λ_tent` (§2.6 & Appendix A.2).
-/

public section

namespace Papers.arxiv_2505_14891

/-! ### Blocks and Chains (§2.1) -/

/-- A blockchain block recording the positive space weight `s(b) ∈ ℝ_{>0}` used to produce it
together with a content identifier distinguishing otherwise equal-weight blocks. -/
@[ext]
structure Block where
  /-- Space weight `s(b)` reflected by the block. -/
  space : ℝ
  /-- Positivity of block space (`s(b) > 0`). -/
  space_pos : 0 < space
  /-- Content identifier (payload / commitment tag) distinguishing distinct blocks. -/
  id : ℕ := 0

/-- The genesis block `b_0`, with normalized space weight `s(b_0) = 1`. -/
def genesisBlock : Block := ⟨1, zero_lt_one, 0⟩

@[simp]
theorem genesisBlock_space : genesisBlock.space = 1 := by rfl

@[simp]
theorem genesisBlock_id : genesisBlock.id = 0 := by rfl

/-- Strict lexicographic order on blocks by `(space, id)`, used for deterministic antisymmetric
tie-breaking between distinct chains. -/
def Block.lexLt (a b : Block) : Prop :=
  a.space < b.space ∨ (a.space = b.space ∧ a.id < b.id)

/-- `Block.lexLt` is irreflexive. -/
theorem Block.lexLt_irrefl (a : Block) : ¬ a.lexLt a := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

/-- `Block.lexLt` is asymmetric. -/
theorem Block.lexLt_asymm {a b : Block} (h : a.lexLt b) : ¬ b.lexLt a := by
  rintro (hba | ⟨heq, hba⟩)
  · rcases h with hab | ⟨hab, _⟩
    · exact lt_asymm hab hba
    · linarith
  · rcases h with hab | ⟨_, hab⟩
    · linarith
    · exact Nat.lt_asymm hab hba

/-- Any two distinct blocks are ordered by `Block.lexLt`. -/
theorem Block.lexLt_trichotomous {a b : Block} (hne : a ≠ b) : a.lexLt b ∨ b.lexLt a := by
  rcases lt_trichotomy a.space b.space with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.id b.id with hid | hid | hid
    · exact Or.inl (Or.inr ⟨h, hid⟩)
    · exact False.elim (hne (Block.ext h hid))
    · exact Or.inr (Or.inr ⟨h.symm, hid⟩)
  · exact Or.inr (Or.inl h)

/-- A finite chain `C_0^j = b_0 ↩ b_1 ↩ ... ↩ b_j` anchored at `genesisBlock`, represented by its
list `blocks = [b_1, ..., b_j]` of post-genesis blocks. -/
@[ext]
structure Chain where
  /-- Post-genesis blocks `[b_1, ..., b_j]` extending `genesisBlock`. -/
  blocks : List Block

namespace Chain

/-- The genesis chain `C_0^0 = b_0` of length `0`. -/
def genesis : Chain := ⟨[]⟩

/-- Length `j` of a chain `C_0^j` (number of blocks after `b_0`). -/
@[expose] def length (C : Chain) : ℕ := C.blocks.length

@[simp]
theorem length_mk (bs : List Block) : (Chain.mk bs).length = bs.length := by rfl

/-- The number of post-genesis blocks equals `C.length`. -/
theorem blocks_length (C : Chain) : C.blocks.length = C.length := by rfl

@[simp]
theorem length_genesis : genesis.length = 0 := by rfl

@[simp]
theorem genesis_blocks : genesis.blocks = [] := by rfl

/-- The `i`-th block `b_i` of a chain (`b_0 = genesisBlock`; out-of-range defaults to
`genesisBlock`). -/
def blockAt (C : Chain) : ℕ → Block
  | 0 => genesisBlock
  | i + 1 => C.blocks.getD i genesisBlock

/-- The space weight `s(b_i)` of the `i`-th block of a chain. -/
def spaceAt (C : Chain) (i : ℕ) : ℝ := (C.blockAt i).space

@[simp]
theorem blockAt_zero (C : Chain) : C.blockAt 0 = genesisBlock := by rfl

@[simp]
theorem spaceAt_zero (C : Chain) : C.spaceAt 0 = 1 := by rfl

/-- Every block along a chain has strictly positive space weight. -/
theorem spaceAt_pos (C : Chain) (i : ℕ) : 0 < C.spaceAt i := (C.blockAt i).space_pos

/-- For `i < C.length`, `blockAt (i + 1)` equals the `i`-th post-genesis block. -/
theorem blockAt_succ_of_lt (C : Chain) {i : ℕ} (hi : i < C.length) :
    C.blockAt (i + 1) = C.blocks[i]'hi := by
  simp [blockAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- For `i < C.length`, `spaceAt (i + 1)` equals the space weight of `C.blocks[i]`. -/
theorem spaceAt_succ_of_lt (C : Chain) {i : ℕ} (hi : i < C.length) :
    C.spaceAt (i + 1) = (C.blocks[i]'hi).space := by
  simp [spaceAt, blockAt_succ_of_lt C hi]

/-- The `n`-block prefix `C_0^n` of a chain. -/
def take (C : Chain) (n : ℕ) : Chain := ⟨C.blocks.take n⟩

@[simp]
theorem take_blocks (C : Chain) (n : ℕ) : (C.take n).blocks = C.blocks.take n := by rfl

@[simp]
theorem length_take (C : Chain) (n : ℕ) : (C.take n).length = min n C.length := by
  simp [take, length]

/-- Extend a chain by appending a single block `b`. -/
def append (C : Chain) (b : Block) : Chain := ⟨C.blocks ++ [b]⟩

@[simp]
theorem append_blocks (C : Chain) (b : Block) : (C.append b).blocks = C.blocks ++ [b] := by rfl

@[simp]
theorem length_append (C : Chain) (b : Block) : (C.append b).length = C.length + 1 := by
  simp [append, length]

/-- The space profile `S(C_0^j) = (s(b_0), s(b_1), ..., s(b_j))` as a list of length `j + 1`. -/
def spaceProfile (C : Chain) : List ℝ :=
  1 :: C.blocks.map Block.space

@[simp]
theorem length_spaceProfile (C : Chain) : C.spaceProfile.length = C.length + 1 := by
  simp [spaceProfile, length]

/-- Total cumulative space weight `∑_{i=0}^j s(b_i)` of a chain `C_0^j`. -/
def totalWeight (C : Chain) : ℝ :=
  ∑ i ∈ Finset.range (C.length + 1), C.spaceAt i

/-- Express `totalWeight` as `1` (genesis) plus the sum over post-genesis indices. -/
theorem totalWeight_eq_one_add_sum (C : Chain) :
    C.totalWeight = 1 + ∑ i : Fin C.length, (C.blocks[i.val]'i.isLt).space := by
  unfold totalWeight
  rw [Finset.sum_range_succ', spaceAt_zero, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => spaceAt_succ_of_lt C i.isLt

/-- Express `totalWeight` as `1` plus the list sum of post-genesis block spaces. -/
theorem totalWeight_eq_one_add_list_sum (C : Chain) :
    C.totalWeight = 1 + (C.blocks.map Block.space).sum := by
  rw [totalWeight_eq_one_add_sum]
  congr 1
  have haux : ∀ (bs : List Block),
      (∑ i : Fin bs.length, (bs[i.val]'i.isLt).space) = (bs.map Block.space).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.map_cons, List.sum_cons, Fin.val_zero, Fin.val_succ]
      rw [ih]
  exact haux C.blocks

/-- Strict lexicographic order on chains induced by `Block.lexLt`. -/
def lexLt (C₁ C₂ : Chain) : Prop :=
  List.Lex Block.lexLt C₁.blocks C₂.blocks

/-- `Chain.lexLt` is irreflexive. -/
theorem lexLt_irrefl (C : Chain) : ¬ C.lexLt C := by
  unfold lexLt
  generalize C.blocks = l
  induction l with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | rel hab => exact Block.lexLt_irrefl a hab
    | cons htail => exact ih htail

/-- `Chain.lexLt` is asymmetric. -/
theorem lexLt_asymm {C₁ C₂ : Chain} (h : C₁.lexLt C₂) : ¬ C₂.lexLt C₁ := by
  unfold lexLt at h ⊢
  generalize C₁.blocks = l₁, C₂.blocks = l₂ at h ⊢
  induction h with
  | nil => intro h2; cases h2
  | rel hab =>
    intro h2
    cases h2 with
    | rel hba => exact Block.lexLt_asymm hab hba
    | cons _ => exact Block.lexLt_irrefl _ hab
  | cons _ ih =>
    intro h2
    cases h2 with
    | rel hba => exact Block.lexLt_irrefl _ hba
    | cons htail => exact ih htail

/-- Any two distinct chains are strictly ordered by `Chain.lexLt`. -/
theorem lexLt_trichotomous {C₁ C₂ : Chain} (hne : C₁ ≠ C₂) : C₁.lexLt C₂ ∨ C₂.lexLt C₁ := by
  have hne' : C₁.blocks ≠ C₂.blocks := fun h => hne (Chain.ext h)
  unfold lexLt
  generalize C₁.blocks = l₁, C₂.blocks = l₂ at hne' ⊢
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact False.elim (hne' rfl)
    | cons b bs => exact Or.inl List.Lex.nil
  | cons a as ih =>
    cases l₂ with
    | nil => exact Or.inr List.Lex.nil
    | cons b bs =>
      classical
      by_cases hab : a = b
      · subst hab
        have htl : as ≠ bs := fun h => hne' (congrArg (List.cons a) h)
        rcases ih bs htl with h1 | h2
        · exact Or.inl (List.Lex.cons h1)
        · exact Or.inr (List.Lex.cons h2)
      · rcases Block.lexLt_trichotomous hab with h1 | h2
        · exact Or.inl (List.Lex.rel h1)
        · exact Or.inr (List.Lex.rel h2)

/-- Length of the longest common prefix of two lists of blocks. -/
noncomputable def listCommonPrefixLen : List Block → List Block → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs =>
    @ite _ (a = b) (Classical.propDecidable _) (listCommonPrefixLen as bs + 1) 0

@[simp]
theorem listCommonPrefixLen_nil_left (l : List Block) : listCommonPrefixLen [] l = 0 := by rfl

@[simp]
theorem listCommonPrefixLen_nil_right (l : List Block) : listCommonPrefixLen l [] = 0 := by
  cases l <;> rfl

/-- Recursive step of `listCommonPrefixLen` when heads coincide. -/
theorem listCommonPrefixLen_cons_eq (a : Block) (as bs : List Block) :
    listCommonPrefixLen (a :: as) (a :: bs) = listCommonPrefixLen as bs + 1 := by
  rw [listCommonPrefixLen]
  simp only [↓reduceIte]

/-- Recursive step of `listCommonPrefixLen` when heads differ. -/
theorem listCommonPrefixLen_cons_ne {a b : Block} (hab : a ≠ b) (as bs : List Block) :
    listCommonPrefixLen (a :: as) (b :: bs) = 0 := by
  rw [listCommonPrefixLen]
  simp only [hab, ↓reduceIte]

/-- `listCommonPrefixLen` is symmetric in its two arguments. -/
theorem listCommonPrefixLen_comm (l₁ l₂ : List Block) :
    listCommonPrefixLen l₁ l₂ = listCommonPrefixLen l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      classical
      by_cases h : a = b
      · subst h; simp [listCommonPrefixLen_cons_eq, ih]
      · have h' : b ≠ a := Ne.symm h
        simp [listCommonPrefixLen_cons_ne h, listCommonPrefixLen_cons_ne h']

/-- `listCommonPrefixLen` is bounded by the left list length. -/
theorem listCommonPrefixLen_le_left (l₁ l₂ : List Block) :
    listCommonPrefixLen l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      classical
      by_cases h : a = b
      · subst h
        simp only [listCommonPrefixLen_cons_eq, List.length_cons]
        exact Nat.succ_le_succ (ih bs)
      · simp [listCommonPrefixLen_cons_ne h]

/-- `listCommonPrefixLen` is bounded by the right list length. -/
theorem listCommonPrefixLen_le_right (l₁ l₂ : List Block) :
    listCommonPrefixLen l₁ l₂ ≤ l₂.length := by
  rw [listCommonPrefixLen_comm]
  exact listCommonPrefixLen_le_left l₂ l₁

/-- Common prefix length of a list with itself is its length. -/
theorem listCommonPrefixLen_self (l : List Block) : listCommonPrefixLen l l = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [listCommonPrefixLen_cons_eq, ih]

/-- Prepending a shared prefix `p` adds `p.length` to `listCommonPrefixLen`. -/
theorem listCommonPrefixLen_append_left (p l₁ l₂ : List Block) :
    listCommonPrefixLen (p ++ l₁) (p ++ l₂) = p.length + listCommonPrefixLen l₁ l₂ := by
  induction p with
  | nil => simp
  | cons a ps ih =>
    simp only [List.cons_append, listCommonPrefixLen_cons_eq, ih, List.length_cons]
    omega

/-- The prefixes of length `listCommonPrefixLen l₁ l₂` are identical. -/
theorem take_listCommonPrefixLen_eq (l₁ l₂ : List Block) :
    l₁.take (listCommonPrefixLen l₁ l₂) = l₂.take (listCommonPrefixLen l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      classical
      by_cases h : a = b
      · subst h
        simp only [listCommonPrefixLen_cons_eq, List.take_succ_cons]
        exact congrArg (List.cons a) (ih bs)
      · simp [listCommonPrefixLen_cons_ne h]

/-- Distinct lists of equal length have strictly shorter common prefix. -/
theorem listCommonPrefixLen_lt_of_ne {l₁ l₂ : List Block} (hlen : l₁.length = l₂.length)
    (hne : l₁ ≠ l₂) : listCommonPrefixLen l₁ l₂ < l₁.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      classical
      by_cases h : a = b
      · subst h
        simp only [listCommonPrefixLen_cons_eq, List.length_cons]
        have hlen' : as.length = bs.length := by simpa using hlen
        have hne' : as ≠ bs := fun heq => hne (congrArg (List.cons a) heq)
        exact Nat.succ_lt_succ (ih hlen' hne')
      · simp [listCommonPrefixLen_cons_ne h]

/-- At the index `listCommonPrefixLen l₁ l₂`, the two lists diverge. -/
theorem getElem_listCommonPrefixLen_ne {l₁ l₂ : List Block}
    (h1 : listCommonPrefixLen l₁ l₂ < l₁.length) (h2 : listCommonPrefixLen l₁ l₂ < l₂.length) :
    l₁[listCommonPrefixLen l₁ l₂]'h1 ≠ l₂[listCommonPrefixLen l₁ l₂]'h2 := by
  induction l₁ generalizing l₂ with
  | nil => simp at h1
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h2
    | cons b bs =>
      classical
      by_cases h : a = b
      · subst h
        simp only [listCommonPrefixLen_cons_eq, List.getElem_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ (by simpa [listCommonPrefixLen_cons_eq] using h1))
          (Nat.lt_of_succ_lt_succ (by simpa [listCommonPrefixLen_cons_eq] using h2))
      · simp only [listCommonPrefixLen_cons_ne h, List.getElem_cons_zero]
        exact h

/-- Index `λ = max { k | ∀ t ≤ k, b_t = b̃_t }` of the last shared block before two chains
diverge (`0` if they diverge immediately at `b_1 ≠ b̃_1`). -/
noncomputable def commonPrefixLen (C₁ C₂ : Chain) : ℕ :=
  listCommonPrefixLen C₁.blocks C₂.blocks

/-- `commonPrefixLen` equals `listCommonPrefixLen` on the underlying block lists. -/
theorem commonPrefixLen_eq (C₁ C₂ : Chain) :
    C₁.commonPrefixLen C₂ = listCommonPrefixLen C₁.blocks C₂.blocks := by rfl

/-- If two chains start with distinct first blocks, their common prefix length is `0`. -/
theorem commonPrefixLen_eq_zero_of_cons_ne {C₁ C₂ : Chain} {a b : Block} {as bs : List Block}
    (h1 : C₁.blocks = a :: as) (h2 : C₂.blocks = b :: bs) (hab : a ≠ b) :
    C₁.commonPrefixLen C₂ = 0 := by
  rw [commonPrefixLen_eq, h1, h2]
  exact listCommonPrefixLen_cons_ne hab as bs

/-- `commonPrefixLen` is symmetric in the two chains. -/
theorem commonPrefixLen_comm (C₁ C₂ : Chain) :
    C₁.commonPrefixLen C₂ = C₂.commonPrefixLen C₁ :=
  listCommonPrefixLen_comm C₁.blocks C₂.blocks

/-- `commonPrefixLen` is at most the left chain's length. -/
theorem commonPrefixLen_le_left (C₁ C₂ : Chain) : C₁.commonPrefixLen C₂ ≤ C₁.length :=
  listCommonPrefixLen_le_left C₁.blocks C₂.blocks

/-- `commonPrefixLen` is at most the right chain's length. -/
theorem commonPrefixLen_le_right (C₁ C₂ : Chain) : C₁.commonPrefixLen C₂ ≤ C₂.length :=
  listCommonPrefixLen_le_right C₁.blocks C₂.blocks

/-- `commonPrefixLen` of a chain with itself equals its length. -/
theorem commonPrefixLen_self (C : Chain) : C.commonPrefixLen C = C.length :=
  listCommonPrefixLen_self C.blocks

/-- Distinct chains of equal length have common prefix strictly shorter than their length. -/
theorem commonPrefixLen_lt_of_ne {C₁ C₂ : Chain} (hlen : C₁.length = C₂.length)
    (hne : C₁ ≠ C₂) : C₁.commonPrefixLen C₂ < C₁.length :=
  listCommonPrefixLen_lt_of_ne hlen (fun h => hne (Chain.ext h))

/-- Fork length `ℓ = length(C₁) - λ`, i.e., the number of blocks following the last shared
prefix block (§2.4). -/
noncomputable def forkLength (C₁ C₂ : Chain) : ℕ :=
  C₁.length - C₁.commonPrefixLen C₂

/-- Formula expressing `forkLength` as chain length minus common prefix length. -/
theorem forkLength_eq (C₁ C₂ : Chain) :
    C₁.forkLength C₂ = C₁.length - C₁.commonPrefixLen C₂ := by rfl

/-- Distinct chains of equal length have strictly positive fork length. -/
theorem forkLength_pos_of_ne {C₁ C₂ : Chain} (hlen : C₁.length = C₂.length)
    (hne : C₁ ≠ C₂) : 0 < C₁.forkLength C₂ := by
  have hlt := commonPrefixLen_lt_of_ne hlen hne
  unfold forkLength
  omega

/-- The space profile `(s(b_{λ+1}), ..., s(b_j))` of the post-fork suffix of `C₁` relative to
`C₂`. -/
noncomputable def forkSuffix (C₁ C₂ : Chain) : List ℝ :=
  (C₁.blocks.drop (C₁.commonPrefixLen C₂)).map Block.space

/-- Formula expressing `forkSuffix` in terms of dropping the common prefix and mapping `space`. -/
theorem forkSuffix_eq (C₁ C₂ : Chain) :
    C₁.forkSuffix C₂ = (C₁.blocks.drop (C₁.commonPrefixLen C₂)).map Block.space := by rfl

@[simp]
theorem length_forkSuffix (C₁ C₂ : Chain) :
    (C₁.forkSuffix C₂).length = C₁.forkLength C₂ := by
  simp [forkSuffix, forkLength, length]

/-- Every space entry in `forkSuffix` is strictly positive. -/
theorem forkSuffix_mem_pos {C₁ C₂ : Chain} {s : ℝ} (hs : s ∈ C₁.forkSuffix C₂) : 0 < s := by
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  exact b.space_pos

end Chain

/-! ### Chain Selection Rules (§2.2) -/

/-- A chain selection rule `Λ : C × C → {0, 1}`, returning `false` (`0`) to select the first
chain and `true` (`1`) to select the second chain. -/
abbrev ChainSelectionRule := Chain → Chain → Bool

/-- Order-independence (symmetry) of a chain selection rule: for two distinct same-length
chains `C₁ ≠ C₂`, `Λ` cannot return `0` in both input orders (equivalently, at least one of
`Λ C₁ C₂` or `Λ C₂ C₁` returns `1`). This formalizes that a permissionless chain selection rule
does not know which input is the honest chain (§1.3, §2.6). -/
def IsOrderIndependent (Λ : ChainSelectionRule) : Prop :=
  ∀ C₁ C₂ : Chain, C₁.length = C₂.length → C₁ ≠ C₂ → Λ C₁ C₂ = false → Λ C₂ C₁ = true

/-- If an order-independent rule returns `false` on `(C₁, C₂)` for distinct equal-length chains,
it must return `true` on `(C₂, C₁)`. -/
theorem IsOrderIndependent.eq_true_of_eq_false {Λ : ChainSelectionRule} (hΛ : IsOrderIndependent Λ)
    {C₁ C₂ : Chain} (hlen : C₁.length = C₂.length) (hne : C₁ ≠ C₂) (h0 : Λ C₁ C₂ = false) :
    Λ C₂ C₁ = true :=
  hΛ C₁ C₂ hlen hne h0

/-- Strict antisymmetry of a chain selection rule on distinct same-length chains:
`Λ(C₁, C₂) = 1 - Λ(C₂, C₁)` whenever `C₁ ≠ C₂` have the same length. -/
def IsAntisymmetricRule (Λ : ChainSelectionRule) : Prop :=
  ∀ C₁ C₂ : Chain, C₁.length = C₂.length → C₁ ≠ C₂ → Λ C₁ C₂ = !Λ C₂ C₁

/-- Every strictly antisymmetric chain selection rule is order-independent. -/
theorem IsAntisymmetricRule.isOrderIndependent {Λ : ChainSelectionRule}
    (hΛ : IsAntisymmetricRule Λ) : IsOrderIndependent Λ := by
  intro C₁ C₂ hlen hne h0
  have h := hΛ C₁ C₂ hlen hne
  rw [h0] at h
  cases h2 : Λ C₂ C₁ <;> simp [h2] at h ⊢

/-- The highest-weight chain selection rule `Λ_w` (§2.2): returns `false` (`0`) iff
`∑_{i=0}^ℓ s(b_i) > ∑_{i=0}^{ℓ'} s(b̃_i)`. -/
noncomputable def highestWeightRule : ChainSelectionRule :=
  fun C₁ C₂ => by
    classical
    exact decide (C₁.totalWeight ≤ C₂.totalWeight)

/-- `highestWeightRule` selects the first chain iff its total weight is strictly larger. -/
theorem highestWeightRule_eq_false_iff (C₁ C₂ : Chain) :
    highestWeightRule C₁ C₂ = false ↔ C₂.totalWeight < C₁.totalWeight := by
  classical
  simp [highestWeightRule]

/-- `highestWeightRule` selects the second chain iff its total weight is at least the first's. -/
theorem highestWeightRule_eq_true_iff (C₁ C₂ : Chain) :
    highestWeightRule C₁ C₂ = true ↔ C₁.totalWeight ≤ C₂.totalWeight := by
  classical
  simp [highestWeightRule]

/-- `highestWeightRule` is order-independent. -/
theorem highestWeightRule_isOrderIndependent : IsOrderIndependent highestWeightRule := by
  intro C₁ C₂ _ _ h0
  rw [highestWeightRule_eq_false_iff] at h0
  rw [highestWeightRule_eq_true_iff]
  exact le_of_lt h0

/-- Weight of the `k` blocks immediately following the fork point `λ` of a chain `C`:
`∑_{i = λ + 1}^{min(j, λ + k)} s(b_i)` (§2.2, `lem:genesis`). -/
def genesisWindowWeight (C : Chain) (lam k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (lam + 1) (min C.length (lam + k)), C.spaceAt i

/-- Formula expressing `genesisWindowWeight` as a finite sum over the `k`-block window. -/
theorem genesisWindowWeight_eq (C : Chain) (lam k : ℕ) :
    genesisWindowWeight C lam k =
      ∑ i ∈ Finset.Icc (lam + 1) (min C.length (lam + k)), C.spaceAt i := by rfl

/-- The Ouroboros Genesis chain selection rule `Λ_genesis^k` (§2.2): compares the total space
of the first `k` blocks following the last common prefix block `λ = commonPrefixLen C₁ C₂`. -/
noncomputable def genesisRule (k : ℕ) : ChainSelectionRule :=
  fun C₁ C₂ => by
    classical
    let lam := C₁.commonPrefixLen C₂
    exact decide (genesisWindowWeight C₁ lam k ≤ genesisWindowWeight C₂ lam k)

/-- `genesisRule k` selects the first chain iff its post-fork `k`-block window is strictly
heavier. -/
theorem genesisRule_eq_false_iff (k : ℕ) (C₁ C₂ : Chain) :
    genesisRule k C₁ C₂ = false ↔
      genesisWindowWeight C₂ (C₁.commonPrefixLen C₂) k <
        genesisWindowWeight C₁ (C₁.commonPrefixLen C₂) k := by
  classical
  simp [genesisRule]

/-- `genesisRule k` selects the second chain iff its post-fork `k`-block window is at least as
heavy as the first chain's. -/
theorem genesisRule_eq_true_iff (k : ℕ) (C₁ C₂ : Chain) :
    genesisRule k C₁ C₂ = true ↔
      genesisWindowWeight C₁ (C₁.commonPrefixLen C₂) k ≤
        genesisWindowWeight C₂ (C₁.commonPrefixLen C₂) k := by
  classical
  simp [genesisRule]

/-- `genesisRule k` is order-independent for every window size `k`. -/
theorem genesisRule_isOrderIndependent (k : ℕ) : IsOrderIndependent (genesisRule k) := by
  intro C₁ C₂ _ _ h0
  rw [genesisRule_eq_false_iff] at h0
  rw [genesisRule_eq_true_iff, Chain.commonPrefixLen_comm]
  exact le_of_lt h0

/-! ### Tents and the Tent Chain Selection Rule `Λ_tent` (§2.6 & Appendix A.2) -/

/-- The `i`-th entry of the `((1 + ε), x, y)`-tent: `y_i = y / (1 + ε)^{|i - x|}`. -/
noncomputable def tentValue (ε : ℝ) (x : ℕ) (y : ℝ) (i : ℕ) : ℝ :=
  y / (1 + ε) ^ Nat.dist i x

/-- Explicit formula for `tentValue`. -/
theorem tentValue_eq (ε : ℝ) (x : ℕ) (y : ℝ) (i : ℕ) :
    tentValue ε x y i = y / (1 + ε) ^ Nat.dist i x := by rfl

@[simp]
theorem tentValue_self (ε : ℝ) (x : ℕ) (y : ℝ) : tentValue ε x y x = y := by
  simp [tentValue]

/-- A finite space profile `prof` covers the `((1 + ε), x, y)`-tent if every entry lies at or
above the tent curve: `∀ i, y / (1 + ε)^{|i - x|} ≤ prof[i]`. -/
def CoversTent (ε : ℝ) (prof : List ℝ) (x : ℕ) (y : ℝ) : Prop :=
  ∀ i : Fin prof.length, tentValue ε x y i.val ≤ prof[i.val]'i.isLt

/-- Pointwise evaluation of a `CoversTent` witness. -/
theorem CoversTent.le_at {ε : ℝ} {prof : List ℝ} {x : ℕ} {y : ℝ}
    (h : CoversTent ε prof x y) (i : Fin prof.length) :
    tentValue ε x y i.val ≤ prof[i.val]'i.isLt :=
  h i

/-- Constructor for `CoversTent` from a pointwise bound. -/
theorem CoversTent.of_forall {ε : ℝ} {prof : List ℝ} {x : ℕ} {y : ℝ}
    (h : ∀ i : Fin prof.length, tentValue ε x y i.val ≤ prof[i.val]'i.isLt) :
    CoversTent ε prof x y :=
  h

/-- Covering a tent is downward-closed in tent height `y`. -/
theorem CoversTent.mono {ε : ℝ} {prof : List ℝ} {x : ℕ} {y₁ y₂ : ℝ} (hε : 0 < ε)
    (hy : y₁ ≤ y₂) (h : CoversTent ε prof x y₂) : CoversTent ε prof x y₁ := by
  intro i
  have hpos : 0 < (1 + ε) ^ Nat.dist i.val x := pow_pos (by linarith) _
  exact le_trans (div_le_div_of_nonneg_right hy (le_of_lt hpos)) (h i)

/-- Maximal tent height `μ` embeddable under a finite space profile `prof` centered at some
index `x ∈ {0, ..., prof.length - 1}` (returns `0` on the empty profile). -/
noncomputable def maxTentSize (ε : ℝ) (prof : List ℝ) : ℝ :=
  if h : 0 < prof.length then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) fun x : Fin prof.length =>
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) fun i : Fin prof.length =>
        prof[i.val]'i.isLt * (1 + ε) ^ Nat.dist i.val x.val
  else 0

/-- A profile covers the tent `(1 + ε, x, y)` iff `y` lies below the pointwise minimum at `x`. -/
theorem coversTent_iff_le_inf' {ε : ℝ} (hε : 0 < ε) {prof : List ℝ} (hpos : 0 < prof.length)
    (x : Fin prof.length) (y : ℝ) :
    CoversTent ε prof x.val y ↔
      y ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) fun i : Fin prof.length =>
        prof[i.val]'i.isLt * (1 + ε) ^ Nat.dist i.val x.val := by
  rw [Finset.le_inf'_iff]
  constructor
  · intro h i _
    have hpow : 0 < (1 + ε) ^ Nat.dist i.val x.val := pow_pos (by linarith) _
    exact (div_le_iff₀ hpow).mp (h i)
  · intro h i
    have hpow : 0 < (1 + ε) ^ Nat.dist i.val x.val := pow_pos (by linarith) _
    exact (div_le_iff₀ hpow).mpr (h i (Finset.mem_univ i))

/-- `y ≤ maxTentSize ε prof` iff `prof` covers a tent of height `y` at some center `x`. -/
theorem le_maxTentSize_iff {ε : ℝ} (hε : 0 < ε) {prof : List ℝ} (hpos : 0 < prof.length)
    (y : ℝ) :
    y ≤ maxTentSize ε prof ↔ ∃ x : Fin prof.length, CoversTent ε prof x.val y := by
  unfold maxTentSize
  simp only [hpos, ↓reduceDIte]
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, (coversTent_iff_le_inf' hε hpos x y).mpr hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ x, (coversTent_iff_le_inf' hε hpos x y).mp hx⟩

/-- Every nonempty profile attains its maximal tent height at some center `x`. -/
theorem exists_coversTent_maxTentSize {ε : ℝ} (hε : 0 < ε) {prof : List ℝ}
    (hpos : 0 < prof.length) :
    ∃ x : Fin prof.length, CoversTent ε prof x.val (maxTentSize ε prof) :=
  (le_maxTentSize_iff hε hpos (maxTentSize ε prof)).mp le_rfl

/-- Any nonempty profile of positive entries has strictly positive maximal tent height. -/
theorem maxTentSize_pos {ε : ℝ} (hε : 0 < ε) {prof : List ℝ} (hpos : 0 < prof.length)
    (hmem : ∀ i : Fin prof.length, 0 < prof[i.val]'i.isLt) :
    0 < maxTentSize ε prof := by
  unfold maxTentSize
  simp only [hpos, ↓reduceDIte]
  rw [Finset.lt_sup'_iff]
  refine ⟨⟨0, hpos⟩, Finset.mem_univ _, ?_⟩
  rw [Finset.lt_inf'_iff]
  intro i _
  exact mul_pos (hmem i) (pow_pos (by linarith) _)

/-- Maximal tent height of the post-fork suffix of `C₁` relative to `C₂`. -/
noncomputable def forkTentSize (ε : ℝ) (C₁ C₂ : Chain) : ℝ :=
  maxTentSize ε (C₁.forkSuffix C₂)

/-- Formula relating `forkTentSize` to `maxTentSize` on `forkSuffix`. -/
theorem forkTentSize_eq (ε : ℝ) (C₁ C₂ : Chain) :
    forkTentSize ε C₁ C₂ = maxTentSize ε (C₁.forkSuffix C₂) := by rfl

/-- The paper's literal tent rule `Λ_tent` (Appendix A.2): picks `C₁` (`false`) iff
`μ ≥ μ̃`, i.e., picks `C₂` (`true`) iff `μ < μ̃`. -/
noncomputable def tentRulePaper (ε : ℝ) : ChainSelectionRule :=
  fun C₁ C₂ => by
    classical
    exact decide (forkTentSize ε C₁ C₂ < forkTentSize ε C₂ C₁)

/-- Liberal tent rule that selects the second chain on distinct chains whenever `μ ≤ μ̃`
(giving ties to the adversary). Any lower bound for `tentRuleLiberal` immediately implies the
same lower bound for both `tentRule` and `tentRulePaper`. -/
noncomputable def tentRuleLiberal (ε : ℝ) : ChainSelectionRule :=
  fun C₁ C₂ => by
    classical
    exact decide (C₁ ≠ C₂ ∧ forkTentSize ε C₁ C₂ ≤ forkTentSize ε C₂ C₁)

/-- Order-independent, strictly antisymmetric tent chain selection rule `Λ_tent`: compares the
maximal fork tent heights `μ` and `μ̃`, breaking exact ties between distinct chains
antisymmetrically via `Chain.lexLt`. -/
noncomputable def tentRule (ε : ℝ) : ChainSelectionRule :=
  fun C₁ C₂ => by
    classical
    exact if C₁ = C₂ then false
      else if forkTentSize ε C₂ C₁ < forkTentSize ε C₁ C₂ then false
      else if forkTentSize ε C₁ C₂ < forkTentSize ε C₂ C₁ then true
      else decide (C₁.lexLt C₂)

/-- `tentRulePaper ε` selects the second chain iff its maximal fork tent is strictly larger. -/
theorem tentRulePaper_eq_true_iff (ε : ℝ) (C₁ C₂ : Chain) :
    tentRulePaper ε C₁ C₂ = true ↔ forkTentSize ε C₁ C₂ < forkTentSize ε C₂ C₁ := by
  classical
  simp [tentRulePaper]

/-- `tentRuleLiberal ε` selects the second chain iff the chains differ and `μ ≤ μ̃`. -/
theorem tentRuleLiberal_eq_true_iff (ε : ℝ) (C₁ C₂ : Chain) :
    tentRuleLiberal ε C₁ C₂ = true ↔ C₁ ≠ C₂ ∧ forkTentSize ε C₁ C₂ ≤ forkTentSize ε C₂ C₁ := by
  classical
  simp [tentRuleLiberal]

/-- `tentRule ε` is strictly antisymmetric on distinct chains of equal length. -/
theorem tentRule_isAntisymmetric (ε : ℝ) : IsAntisymmetricRule (tentRule ε) := by
  intro C₁ C₂ _ hne
  classical
  have hne' : C₂ ≠ C₁ := Ne.symm hne
  simp only [tentRule, ite_eq_right_iff.mpr (fun h => False.elim (hne h)),
    ite_eq_right_iff.mpr (fun h => False.elim (hne' h))]
  rcases lt_trichotomy (forkTentSize ε C₁ C₂) (forkTentSize ε C₂ C₁) with hlt | heq | hgt
  · have hnot : ¬ forkTentSize ε C₂ C₁ < forkTentSize ε C₁ C₂ := not_lt_of_gt hlt
    simp [hlt, hnot]
  · simp only [heq, lt_irrefl, ↓reduceIte]
    rcases Chain.lexLt_trichotomous hne with h12 | h21
    · have hnot : ¬ C₂.lexLt C₁ := Chain.lexLt_asymm h12
      simp [h12, hnot]
    · have hnot : ¬ C₁.lexLt C₂ := Chain.lexLt_asymm h21
      simp [h21, hnot]
  · have hnot : ¬ forkTentSize ε C₁ C₂ < forkTentSize ε C₂ C₁ := not_lt_of_gt hgt
    simp [hgt, hnot]

/-- `tentRule ε` is order-independent. -/
theorem tentRule_isOrderIndependent (ε : ℝ) : IsOrderIndependent (tentRule ε) :=
  (tentRule_isAntisymmetric ε).isOrderIndependent

/-- Any chain pair won under `tentRule ε` is also won under `tentRuleLiberal ε`. -/
theorem tentRuleLiberal_of_tentRule {ε : ℝ} {C₁ C₂ : Chain}
    (h : tentRule ε C₁ C₂ = true) : tentRuleLiberal ε C₁ C₂ = true := by
  classical
  rw [tentRuleLiberal_eq_true_iff]
  unfold tentRule at h
  by_cases heq : C₁ = C₂
  · simp [heq] at h
  · simp only [heq, ↓reduceIte] at h
    refine ⟨heq, ?_⟩
    by_contra hgt
    push Not at hgt
    simp [hgt] at h

/-- Any chain pair won under `tentRulePaper ε` is also won under `tentRule ε`. -/
theorem tentRule_of_tentRulePaper {ε : ℝ} {C₁ C₂ : Chain}
    (h : tentRulePaper ε C₁ C₂ = true) : tentRule ε C₁ C₂ = true := by
  classical
  rw [tentRulePaper_eq_true_iff] at h
  have hne : C₁ ≠ C₂ := by
    intro heq
    subst heq
    exact lt_irrefl _ h
  have hnot : ¬ forkTentSize ε C₂ C₁ < forkTentSize ε C₁ C₂ := not_lt_of_gt h
  simp [tentRule, hne, hnot, h]

end Papers.arxiv_2505_14891
