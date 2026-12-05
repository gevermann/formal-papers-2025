module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Blocked Bloom Filters with Choices", arXiv:2501.18977,
   https://arxiv.org/abs/2501.18977, DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Blocked Bloom Filters with Choices: Core Definitions

Core data structures, filter operations, block-selection cost functions, distinct bit-address
selection, parallel sub-array partitioning, and hash function constructions from
*Blocked Bloom Filters with Choices* (`arXiv:2501.18977`, Sections 2–3 and Appendices A–B).

## Main definitions

* `BloomConfig`, `BloomState`, `bloomInsert`, `bloomContains`: standard Bloom filter
  (Section 2.1, `sec:bloom`).
* `BlowChocConfig`, `BlowChocState`, `blowChocInsert`, `blowChocContains`,
  `blockedBloomInsert`, `blockedBloomContains`: Blocked Bloom filter with `c` choices
  (Sections 2.2, 3.1, 3.2, `sec:blocked`, `sec:basicidea`, `sec:costfunc`).
* `totalBitsAfter`, `newBitsCount`, `mixedCostGen`, `mixedCost`, `lookaheadCost`, `expCost`,
  `goldenExpCost`: block insertion metrics and cost functions (Section 3.2, Appendix A,
  `eq:cost:exp`, `eq:cost:mix`, `eq:cost:la`).
* `overloadFPR`, `maxAllowedLoad`, `exactMaxAllowedLoad`: analytical FPR and load threshold
  formulas (Sections 2.1, 3.1, `eq:bloom:eps`, `fig:maxbits`).
* `distinctInsertStep`, `distinctBitAux`, `distinctBitList`, `distinctBitFin`,
  `distinctBitSet`: insertion-sort distinct bit-address selection (Section 3.3, Appendix B,
  `app:distinct`).
* `ParallelBlowChocConfig`, `ParallelBlowChocState`, `linearHash`, `pow2Hash`, `evenHash`:
  sub-array parallelization and hash function definitions (Section 3.4, `sec:implementation`).
-/

public section

namespace Papers.arxiv_2501_18977

/-! ### Standard Bloom filter (Section 2.1, `sec:bloom`) -/

/-- Hash configuration of a standard Bloom filter with `m` bits and `k` hash functions
`f₁, ..., fₖ : U → Fin m` (Section 2.1, `main.tex:196`). -/
@[ext]
structure BloomConfig (U : Type*) (m k : ℕ) where
  /-- The `k` bit-address hash functions mapping keys to bit positions in `[m]`. -/
  hash : Fin k → U → Fin m

/-- State of a standard Bloom filter: the subset of bits currently set to `1` in `[m]`. -/
@[ext]
structure BloomState (m : ℕ) where
  /-- The set of bit addresses currently equal to `1`. -/
  bits : Finset (Fin m)

/-- The initial empty standard Bloom filter with all `m` bits unset (`0`). -/
def bloomEmpty (m : ℕ) : BloomState m := ⟨∅⟩

@[simp]
theorem bloomEmpty_bits (m : ℕ) : (bloomEmpty m).bits = ∅ := by rfl

/-- The set of bit addresses `{ fᵢ(x) | i = 1, ..., k }` queried or set for key `x`
(Section 2.1, `main.tex:197-198`). -/
def bloomBitSet {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (x : U) : Finset (Fin m) :=
  Finset.univ.image (fun i => cfg.hash i x)

/-- Membership in `bloomBitSet` characterizes the image of the `k` hash functions on `x`. -/
theorem mem_bloomBitSet {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (x : U) (b : Fin m) :
    b ∈ bloomBitSet cfg x ↔ ∃ i : Fin k, cfg.hash i x = b := by
  simp [bloomBitSet]

/-- Each key addresses at most `k` distinct bits in a standard Bloom filter. -/
theorem bloomBitSet_card_le {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (x : U) :
    (bloomBitSet cfg x).card ≤ k := by
  simpa [bloomBitSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => cfg.hash i x))

/-- Insert key `x` into a standard Bloom filter by setting all bits `fᵢ(x)` to `1`
(Section 2.1, `main.tex:197`). -/
def bloomInsert {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (st : BloomState m) (x : U) :
    BloomState m :=
  ⟨st.bits ∪ bloomBitSet cfg x⟩

@[simp]
theorem bloomInsert_bits {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (st : BloomState m)
    (x : U) : (bloomInsert cfg st x).bits = st.bits ∪ bloomBitSet cfg x := by rfl

/-- Query membership of key `x` in a standard Bloom filter by taking the logical conjunction of
all queried bits `fᵢ(x)` (Section 2.1, `main.tex:198`). -/
def bloomContains {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k) (st : BloomState m) (x : U) :
    Bool :=
  decide (∀ i : Fin k, cfg.hash i x ∈ st.bits)

/-- A standard Bloom filter query returns `true` iff every bit of `bloomBitSet cfg x` is set. -/
theorem bloomContains_eq_true_iff {U : Type*} {m k : ℕ} (cfg : BloomConfig U m k)
    (st : BloomState m) (x : U) :
    bloomContains cfg st x = true ↔ bloomBitSet cfg x ⊆ st.bits := by
  simp [bloomContains, bloomBitSet, Finset.subset_iff]

/-- Load factor `p₁ = |bits| / m` (fraction of `1`-bits) of a standard Bloom filter
(Section 2.1, `main.tex:199`). -/
noncomputable def bloomLoad {m : ℕ} (st : BloomState m) : ℝ :=
  (st.bits.card : ℝ) / (m : ℝ)

/-- Express `bloomLoad` as the ratio of set bits to total filter length `m`. -/
theorem bloomLoad_eq {m : ℕ} (st : BloomState m) :
    bloomLoad st = (st.bits.card : ℝ) / (m : ℝ) := by rfl

/-! ### Blocked Bloom filter with choices (Sections 2.2, 3.1, 3.2) -/

/-- Default cache-line block size `512` bits used throughout `arXiv:2501.18977`
(Section 2.2, `main.tex:231-232`). -/
abbrev defaultBlockBits : ℕ := 512

/-- Configuration of a Blocked Bloom filter with `c` choices (`BlowChoc`), consisting of `M`
blocks of `B` bits, `c` block-address hash functions `h₁, ..., h_c : U → Fin M`, and a
within-block bit-address selector `F : U → Finset (Fin B)` covering both random and distinct
bit-selection strategies (Sections 3.1 and 3.3, `eq:bitset`, `main.tex:284-295`). -/
@[ext]
structure BlowChocConfig (U : Type*) (M B c : ℕ) where
  /-- The `c` block-address hash functions `h₁, ..., h_c : U → [M]`. -/
  blockHash : Fin c → U → Fin M
  /-- The set `F(x) ⊆ [B]` of bit addresses within a block for key `x`. -/
  bitSet : U → Finset (Fin B)

/-- Construct the random bit-selection set `F(x) := { fᵢ(x) | i = 1, ..., k }` from `k`
bit-address hash functions (Section 3.1, `eq:bitset`, `main.tex:288`). -/
def randomBitSet {U : Type*} {B k : ℕ} (bitHash : Fin k → U → Fin B) (x : U) : Finset (Fin B) :=
  Finset.univ.image (fun i => bitHash i x)

/-- Membership in `randomBitSet` characterizes the image of the `k` bit-address hashes on `x`. -/
theorem mem_randomBitSet {U : Type*} {B k : ℕ} (bitHash : Fin k → U → Fin B) (x : U) (b : Fin B) :
    b ∈ randomBitSet bitHash x ↔ ∃ i : Fin k, bitHash i x = b := by
  simp [randomBitSet]

/-- The random bit set `F(x)` has cardinality at most `k` (`main.tex:292`). -/
theorem randomBitSet_card_le {U : Type*} {B k : ℕ} (bitHash : Fin k → U → Fin B) (x : U) :
    (randomBitSet bitHash x).card ≤ k := by
  simpa [randomBitSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => bitHash i x))

/-- State of a Blocked Bloom filter (with or without choices): `M` blocks each storing a subset
of `[B]` (total `m = B * M` bits; Section 2.2, `main.tex:232`, Section 3.1, `main.tex:284`). -/
@[ext]
structure BlowChocState (M B : ℕ) where
  /-- The set of `1`-bits stored in each block `b ∈ [M]`. -/
  blocks : Fin M → Finset (Fin B)

/-- The initial empty BlowChoc filter state with all `B * M` bits unset. -/
def blowChocEmpty (M B : ℕ) : BlowChocState M B := ⟨fun _ => ∅⟩

@[simp]
theorem blowChocEmpty_blocks (M B : ℕ) (b : Fin M) : (blowChocEmpty M B).blocks b = ∅ := by rfl

/-- Total number of `1`-bits across all `M` blocks of a BlowChoc state. -/
def totalSetBits {M B : ℕ} (st : BlowChocState M B) : ℕ :=
  ∑ b : Fin M, (st.blocks b).card

/-- Express `totalSetBits` as the sum of set-bit counts across all `M` blocks. -/
theorem totalSetBits_eq_sum {M B : ℕ} (st : BlowChocState M B) :
    totalSetBits st = ∑ b : Fin M, (st.blocks b).card := by rfl

/-- Local load factor `|block b| / B` of block `b` in a BlowChoc state. -/
noncomputable def blockLoad {M B : ℕ} (st : BlowChocState M B) (b : Fin M) : ℝ :=
  ((st.blocks b).card : ℝ) / (B : ℝ)

/-- Express `blockLoad` as the fraction of set bits in block `b`. -/
theorem blockLoad_eq {M B : ℕ} (st : BlowChocState M B) (b : Fin M) :
    blockLoad st b = ((st.blocks b).card : ℝ) / (B : ℝ) := by rfl

/-- Total number of set bits `j = |F' ∪ F(x)|` in a block after inserting bit set `F(x)` into
existing block bits `F'` (Section 3.2, `main.tex:330`; Appendix A, `main.tex:616`). -/
def totalBitsAfter {B : ℕ} (block bits : Finset (Fin B)) : ℕ :=
  (block ∪ bits).card

/-- Express `totalBitsAfter` as `(block ∪ bits).card`. -/
theorem totalBitsAfter_eq {B : ℕ} (block bits : Finset (Fin B)) :
    totalBitsAfter block bits = (block ∪ bits).card := by rfl

/-- Number of newly set bits `a = |F(x) \ F'|` required when inserting bit set `F(x)` into
existing block bits `F'` (Section 3.2, `main.tex:330`; Appendix A, `main.tex:616`). -/
def newBitsCount {B : ℕ} (block bits : Finset (Fin B)) : ℕ :=
  (bits \ block).card

/-- Express `newBitsCount` as `(bits \ block).card`. -/
theorem newBitsCount_eq {B : ℕ} (block bits : Finset (Fin B)) :
    newBitsCount block bits = (bits \ block).card := by rfl

/-- Deterministic first-minimizer index in `Fin c` for a real-valued score function (`c > 0`). -/
noncomputable def argminFin : {c : ℕ} → 0 < c → (Fin c → ℝ) → Fin c
  | 0, hc, _ => absurd hc (lt_irrefl 0)
  | 1, _, _ => 0
  | c + 2, _, score => by
    classical
    let rest := argminFin (Nat.succ_pos c) (fun i => score i.succ)
    exact if score 0 ≤ score rest.succ then 0 else rest.succ

@[simp]
theorem argminFin_one (score : Fin 1 → ℝ) : argminFin Nat.one_pos score = 0 := by rfl

/-- The index returned by `argminFin` attains the minimum value of `score` on `Fin c`. -/
theorem argminFin_le : ∀ {c : ℕ} (hc : 0 < c) (score : Fin c → ℝ) (i : Fin c),
    score (argminFin hc score) ≤ score i
  | 0, hc, _, _ => absurd hc (lt_irrefl 0)
  | 1, _, score, i => by
    rw [Fin.eq_zero i]
    exact le_rfl
  | c + 2, _, score, i => by
    have ih := argminFin_le (Nat.succ_pos c) (fun j => score j.succ)
    unfold argminFin
    dsimp only
    split_ifs with h0
    · refine Fin.cases le_rfl (fun j => h0.trans (ih j)) i
    · have hlt : score (argminFin (Nat.succ_pos c) (fun j => score j.succ)).succ ≤ score 0 :=
        le_of_not_ge h0
      exact Fin.cases hlt ih i

/-- If index `0` minimizes `score`, then `argminFin` returns index `0` (tie-breaking rule). -/
theorem argminFin_eq_zero_of_le : ∀ {c : ℕ} (hc : 0 < c) (score : Fin c → ℝ),
    (∀ i : Fin c, score ⟨0, hc⟩ ≤ score i) → argminFin hc score = ⟨0, hc⟩
  | 0, hc, _, _ => absurd hc (lt_irrefl 0)
  | 1, _, _, _ => by rfl
  | c + 2, _, score, h => by
    unfold argminFin
    dsimp only
    have h0 : score 0 ≤ score (argminFin (Nat.succ_pos c) (fun i => score i.succ)).succ := h _
    simp [h0]

/-- Query membership of key `x` in a BlowChoc filter: returns `true` iff all bits of `F(x)` are
set in at least one of the `c` candidate blocks `h₁(x), ..., h_c(x)`
(Section 3.1, `main.tex:274`). -/
def blowChocContains {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (st : BlowChocState M B) (x : U) : Bool :=
  decide (∃ r : Fin c, cfg.bitSet x ⊆ st.blocks (cfg.blockHash r x))

/-- A BlowChoc query returns `true` iff some candidate block contains all bit addresses `F(x)`. -/
theorem blowChocContains_eq_true_iff {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (st : BlowChocState M B) (x : U) :
    blowChocContains cfg st x = true ↔
      ∃ r : Fin c, cfg.bitSet x ⊆ st.blocks (cfg.blockHash r x) := by
  simp [blowChocContains]

/-- Index `r* ∈ Fin c` of the candidate block minimizing `cost (j_r, a_r)` for key `x`
(Section 3.1, `main.tex:290`; Section 3.2, `main.tex:325-330`). -/
noncomputable def chooseMinCostBlock {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) : Fin c :=
  argminFin hc (fun r =>
    cost (totalBitsAfter (st.blocks (cfg.blockHash r x)) (cfg.bitSet x))
      (newBitsCount (st.blocks (cfg.blockHash r x)) (cfg.bitSet x)))

/-- The candidate block chosen by `chooseMinCostBlock` has cost at most that of any choice `r`. -/
theorem chooseMinCostBlock_le {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) (r : Fin c) :
    cost (totalBitsAfter (st.blocks (cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x))
        (cfg.bitSet x))
      (newBitsCount (st.blocks (cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x))
        (cfg.bitSet x)) ≤
    cost (totalBitsAfter (st.blocks (cfg.blockHash r x)) (cfg.bitSet x))
      (newBitsCount (st.blocks (cfg.blockHash r x)) (cfg.bitSet x)) := by
  exact argminFin_le hc
    (fun s => cost (totalBitsAfter (st.blocks (cfg.blockHash s x)) (cfg.bitSet x))
      (newBitsCount (st.blocks (cfg.blockHash s x)) (cfg.bitSet x))) r

/-- Two configurations/states with identical candidate block contents and bit set for `x` select
the exact same candidate index under `chooseMinCostBlock`. -/
theorem chooseMinCostBlock_congr {U : Type*} {M₁ M₂ B c : ℕ}
    (cfg₁ : BlowChocConfig U M₁ B c) (cfg₂ : BlowChocConfig U M₂ B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st₁ : BlowChocState M₁ B) (st₂ : BlowChocState M₂ B)
    (x : U) (hbits : cfg₁.bitSet x = cfg₂.bitSet x)
    (hblocks : ∀ r : Fin c, st₁.blocks (cfg₁.blockHash r x) = st₂.blocks (cfg₂.blockHash r x)) :
    chooseMinCostBlock cfg₁ cost hc st₁ x = chooseMinCostBlock cfg₂ cost hc st₂ x := by
  unfold chooseMinCostBlock
  congr 1
  funext r
  rw [hbits, hblocks r]

/-- If candidate `0` has cost at most every other candidate, `chooseMinCostBlock` returns `0`. -/
theorem chooseMinCostBlock_eq_zero_of_le {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U)
    (h : ∀ r : Fin c,
      cost (totalBitsAfter (st.blocks (cfg.blockHash ⟨0, hc⟩ x)) (cfg.bitSet x))
        (newBitsCount (st.blocks (cfg.blockHash ⟨0, hc⟩ x)) (cfg.bitSet x)) ≤
      cost (totalBitsAfter (st.blocks (cfg.blockHash r x)) (cfg.bitSet x))
        (newBitsCount (st.blocks (cfg.blockHash r x)) (cfg.bitSet x))) :
    chooseMinCostBlock cfg cost hc st x = ⟨0, hc⟩ := by
  exact argminFin_eq_zero_of_le hc _ h

/-- Insert key `x` into a BlowChoc filter using cost function `cost`: if `x` is already contained
in one of the `c` candidate blocks, leave the state unchanged (`main.tex:323`); otherwise set the
bits `F(x)` in the candidate block minimizing `cost (j, a)` (`main.tex:290`). -/
noncomputable def blowChocInsert {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U) : BlowChocState M B :=
  if blowChocContains cfg st x then
    st
  else
    let bStar := cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x
    ⟨Function.update st.blocks bStar (st.blocks bStar ∪ cfg.bitSet x)⟩

/-- If `x` is already contained in the BlowChoc filter, insertion leaves the state unchanged
(Section 3.2, `main.tex:323`). -/
theorem blowChocInsert_of_contains {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U)
    (h : blowChocContains cfg st x = true) :
    blowChocInsert cfg cost hc st x = st := by
  simp [blowChocInsert, h]

/-- If `x` is not yet contained in the BlowChoc filter, insertion updates the minimum-cost block. -/
theorem blowChocInsert_of_not_contains {U : Type*} {M B c : ℕ} (cfg : BlowChocConfig U M B c)
    (cost : ℕ → ℕ → ℝ) (hc : 0 < c) (st : BlowChocState M B) (x : U)
    (h : blowChocContains cfg st x = false) :
    blowChocInsert cfg cost hc st x =
      let bStar := cfg.blockHash (chooseMinCostBlock cfg cost hc st x) x
      ⟨Function.update st.blocks bStar (st.blocks bStar ∪ cfg.bitSet x)⟩ := by
  simp [blowChocInsert, h]

/-- Blocked Bloom filter insertion (`c = 1` without cost evaluation; Section 2.2, `main.tex:232`,
Section 3.4, `main.tex:367`). -/
def blockedBloomInsert {U : Type*} {M B : ℕ} (blockHash : U → Fin M)
    (bitSet : U → Finset (Fin B)) (st : BlowChocState M B) (x : U) : BlowChocState M B :=
  ⟨Function.update st.blocks (blockHash x) (st.blocks (blockHash x) ∪ bitSet x)⟩

@[simp]
theorem blockedBloomInsert_blocks {U : Type*} {M B : ℕ} (blockHash : U → Fin M)
    (bitSet : U → Finset (Fin B)) (st : BlowChocState M B) (x : U) :
    (blockedBloomInsert blockHash bitSet st x).blocks =
      Function.update st.blocks (blockHash x) (st.blocks (blockHash x) ∪ bitSet x) := by rfl

/-- Blocked Bloom filter query (`c = 1`; Section 2.2, `main.tex:232`). -/
def blockedBloomContains {U : Type*} {M B : ℕ} (blockHash : U → Fin M)
    (bitSet : U → Finset (Fin B)) (st : BlowChocState M B) (x : U) : Bool :=
  decide (bitSet x ⊆ st.blocks (blockHash x))

/-- A Blocked Bloom filter query returns `true` iff `bitSet x` is contained in `blockHash x`. -/
theorem blockedBloomContains_eq_true_iff {U : Type*} {M B : ℕ} (blockHash : U → Fin M)
    (bitSet : U → Finset (Fin B)) (st : BlowChocState M B) (x : U) :
    blockedBloomContains blockHash bitSet st x = true ↔ bitSet x ⊆ st.blocks (blockHash x) := by
  simp [blockedBloomContains]

/-! ### Insertion cost functions (Section 3.2 and Appendix A) -/

/-- General block-size form of the mixed FPR/new-bits cost function:
`σ * k * ((j / B)^k / (1 / 2)^k) + a` (Appendix A, `eq:cost:mix`, `main.tex:622`). -/
noncomputable def mixedCostGen (B k : ℕ) (σ j a : ℝ) : ℝ :=
  σ * (k : ℝ) * ((j / (B : ℝ)) ^ k / (1 / 2 : ℝ) ^ k) + a

/-- Mixed cost function for 512-bit blocks: `cost^{MIX}_σ(j, a) := σ k (j / 256)^k + a`
(Appendix A, `eq:cost:mix`, `main.tex:622`). -/
noncomputable def mixedCost (k : ℕ) (σ j a : ℝ) : ℝ :=
  σ * (k : ℝ) * (j / 256) ^ k + a

/-- Lookahead cost function for 512-bit blocks:
`cost^{LA}_μ(j, a) := cost^{MIX}_1(j + μ k, a) = k ((j + μ k) / 256)^k + a`
(Appendix A, `eq:cost:la`, `main.tex:632`). -/
noncomputable def lookaheadCost (k : ℕ) (μ j a : ℝ) : ℝ :=
  mixedCost k 1 (j + μ * (k : ℝ)) a

/-- Exponential cost function for 512-bit blocks:
`cost^{EXP}_β(j, a) := β^(j / 128) + a / k`
(Section 3.2, `eq:cost:exp`, `main.tex:336`; Appendix A, `eq:cost:exp:again`, `main.tex:641`). -/
noncomputable def expCost (k : ℕ) (β j a : ℝ) : ℝ :=
  β ^ (j / 128) + a / (k : ℝ)

/-- Recommended exponential cost function with golden-ratio base `β = (1 + √5) / 2`
(Section 4, `main.tex:416`; Appendix C, `main.tex:722-723`). -/
noncomputable def goldenExpCost (k : ℕ) (j a : ℝ) : ℝ :=
  expCost k Real.goldenRatio j a

/-- Evaluation formula for `mixedCostGen`. -/
theorem mixedCostGen_eq (B k : ℕ) (σ j a : ℝ) :
    mixedCostGen B k σ j a = σ * (k : ℝ) * ((j / (B : ℝ)) ^ k / (1 / 2 : ℝ) ^ k) + a := by rfl

/-- Evaluation formula for `mixedCost`. -/
theorem mixedCost_eq (k : ℕ) (σ j a : ℝ) :
    mixedCost k σ j a = σ * (k : ℝ) * (j / 256) ^ k + a := by rfl

/-- Evaluation formula for `lookaheadCost` in terms of `mixedCost`. -/
theorem lookaheadCost_eq (k : ℕ) (μ j a : ℝ) :
    lookaheadCost k μ j a = mixedCost k 1 (j + μ * (k : ℝ)) a := by rfl

/-- Evaluation formula for `expCost`. -/
theorem expCost_eq (k : ℕ) (β j a : ℝ) :
    expCost k β j a = β ^ (j / 128) + a / (k : ℝ) := by rfl

/-- Evaluation formula for `goldenExpCost` in terms of `expCost`. -/
theorem goldenExpCost_eq (k : ℕ) (j a : ℝ) :
    goldenExpCost k j a = expCost k Real.goldenRatio j a := by rfl

/-! ### Analytical FPR and block-load threshold formulas (Sections 2.1, 3.1) -/

/-- Analytical Bloom filter FPR as a function of overloading factor `γ` and hash count `k`:
`ε(γ, k) = (1 - 2^(-γ))^k` (Section 2.1, `eq:bloom:eps`, `main.tex:219`). -/
noncomputable def overloadFPR (γ : ℝ) (k : ℕ) : ℝ :=
  (1 - (2 : ℝ) ^ (-γ)) ^ k

/-- Evaluation formula for `overloadFPR`. -/
theorem overloadFPR_eq (γ : ℝ) (k : ℕ) : overloadFPR γ k = (1 - (2 : ℝ) ^ (-γ)) ^ k := by rfl

/-- Upper bound on the number of set bits per `B`-bit block under the union-bound criterion
`local FPR ≤ 2^(-k) / c` for `c` choices (`B / (2 * c^(1/k))`; Figure 3A, `main.tex:301`). -/
noncomputable def maxAllowedLoad (B c k : ℕ) : ℝ :=
  (B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ)))

/-- Evaluation formula for `maxAllowedLoad`. -/
theorem maxAllowedLoad_eq (B c k : ℕ) :
    maxAllowedLoad B c k = (B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ))) := by rfl

/-- Exact maximum number of set bits per `B`-bit block achieving independent-choice FPR
`1 - (1 - (j / B)^k)^c ≤ 2^(-k)` (Section 3.1, `main.tex:278,308`). -/
noncomputable def exactMaxAllowedLoad (B c k : ℕ) : ℝ :=
  (B : ℝ) * (1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ (1 / (k : ℝ))

/-- Evaluation formula for `exactMaxAllowedLoad`. -/
theorem exactMaxAllowedLoad_eq (B c k : ℕ) :
    exactMaxAllowedLoad B c k =
      (B : ℝ) * (1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ (1 / (k : ℝ)) := by rfl

/-! ### Distinct bit-address selection via dynamic insertion sort (Section 3.3, Appendix B) -/

/-- Single step of the Appendix B distinct bit-address insertion algorithm (`main.tex:653-654`):
given a raw hash value `r` and the strictly ascending list `acc` of previously chosen distinct
bit addresses, increments `r` past each `a ∈ acc` with `a ≤ r` and inserts the adjusted value in
sorted order, returning `(updatedSortedList, adjustedValue)`. -/
def distinctInsertStep (r : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([r], r)
  | a :: rest =>
    if a ≤ r then
      let p := distinctInsertStep (r + 1) rest
      (a :: p.1, p.2)
    else
      (r :: a :: rest, r)

@[simp]
theorem distinctInsertStep_nil (r : ℕ) : distinctInsertStep r [] = ([r], r) := by rfl

/-- Recursion equation for `distinctInsertStep` when `a ≤ r` (incrementing `r` past `a`). -/
theorem distinctInsertStep_cons_of_le {r a : ℕ} (rest : List ℕ) (h : a ≤ r) :
    distinctInsertStep r (a :: rest) =
      (a :: (distinctInsertStep (r + 1) rest).1, (distinctInsertStep (r + 1) rest).2) := by
  simp [distinctInsertStep, h]

/-- Recursion equation for `distinctInsertStep` when `r < a` (inserting `r` before `a`). -/
theorem distinctInsertStep_cons_of_lt {r a : ℕ} (rest : List ℕ) (h : r < a) :
    distinctInsertStep r (a :: rest) = (r :: a :: rest, r) := by
  simp [distinctInsertStep, not_le.mpr h]

/-- Iterated Appendix B distinct bit-address adjustment on a tuple `v : Fin k → ℕ`, returning
both the final strictly sorted list of length `k` and the tuple of adjusted bit addresses in
insertion order (`main.tex:651-658`). -/
def distinctBitAux : {k : ℕ} → (Fin k → ℕ) → List ℕ × (Fin k → ℕ)
  | 0, _ => ([], Fin.elim0)
  | k + 1, v =>
    let prev := distinctBitAux (fun i : Fin k => v i.castSucc)
    let step := distinctInsertStep (v (Fin.last k)) prev.1
    (step.1, Fin.snoc prev.2 step.2)

@[simp]
theorem distinctBitAux_zero (v : Fin 0 → ℕ) : distinctBitAux v = ([], Fin.elim0) := by rfl

/-- Step equation for `distinctBitAux` on `Fin (k + 1) → ℕ`. -/
theorem distinctBitAux_succ {k : ℕ} (v : Fin (k + 1) → ℕ) :
    distinctBitAux v =
      let prev := distinctBitAux (fun i : Fin k => v i.castSucc)
      let step := distinctInsertStep (v (Fin.last k)) prev.1
      (step.1, Fin.snoc prev.2 step.2) := by rfl

/-- Each call to `distinctInsertStep` increases the list length by `1`. -/
theorem distinctInsertStep_length (r : ℕ) (l : List ℕ) :
    (distinctInsertStep r l).1.length = l.length + 1 := by
  induction l generalizing r with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h, List.length_cons, ih]
      simp
    · rw [distinctInsertStep_cons_of_lt _ (lt_of_not_ge h)]
      simp

/-- The sorted list returned by `distinctBitAux` has length `k`. -/
theorem distinctBitAux_fst_length : ∀ {k : ℕ} (v : Fin k → ℕ), (distinctBitAux v).1.length = k
  | 0, _ => by rfl
  | k + 1, v => by
    rw [distinctBitAux_succ]
    dsimp only
    rw [distinctInsertStep_length, distinctBitAux_fst_length]

private theorem distinctInsertStep_lt_bound {B : ℕ} (r : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, x < B) (hr : r + l.length < B) :
    (distinctInsertStep r l).2 < B ∧ ∀ x ∈ (distinctInsertStep r l).1, x < B := by
  induction l generalizing r with
  | nil =>
    simp only [distinctInsertStep_nil, List.mem_singleton, forall_eq]
    exact ⟨by simpa using hr, by simpa using hr⟩
  | cons a rest ih =>
    have ha : a < B := hl a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < B := fun x hx => hl x (List.mem_cons_of_mem a hx)
    by_cases h : a ≤ r
    · rw [distinctInsertStep_cons_of_le _ h]
      have hr' : (r + 1) + rest.length < B := by
        simp only [List.length_cons] at hr
        omega
      obtain ⟨h2, h1⟩ := ih (r + 1) hrest hr'
      refine ⟨h2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact h1 x hx'
    · have hlt : r < a := lt_of_not_ge h
      rw [distinctInsertStep_cons_of_lt _ hlt]
      refine ⟨hlt.trans ha, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt.trans ha
      · exact hl x hx'

private theorem distinctBitAux_lt_bound {B : ℕ} :
    ∀ {k : ℕ} (v : Fin k → ℕ), (∀ i : Fin k, v i + i.val < B) →
      (∀ x ∈ (distinctBitAux v).1, x < B) ∧ (∀ i : Fin k, (distinctBitAux v).2 i < B)
  | 0, _, _ => ⟨fun _ hx => (List.not_mem_nil hx).elim, fun i => i.elim0⟩
  | k + 1, v, hv => by
    have hprev := distinctBitAux_lt_bound (fun i : Fin k => v i.castSucc) (fun i => hv i.castSucc)
    have hlast :
        v (Fin.last k) + (distinctBitAux (fun i : Fin k => v i.castSucc)).1.length < B := by
      rw [distinctBitAux_fst_length]
      exact hv (Fin.last k)
    have hstep := distinctInsertStep_lt_bound (v (Fin.last k)) _ hprev.1 hlast
    rw [distinctBitAux_succ]
    refine ⟨hstep.2, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simpa using hstep.1
    · intro j
      simpa using hprev.2 j

/-- The sorted list of `k` distinct bit addresses in `[B]` produced from shrinking-range hash
outputs `v : (i : Fin k) → Fin (B - i)` (Appendix B, `main.tex:651-656`). -/
def distinctBitList {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) : List ℕ :=
  (distinctBitAux (fun i => (v i).val)).1

/-- The `i`-th adjusted bit address in `Fin B` produced by the Appendix B algorithm
(`main.tex:655-656`). -/
def distinctBitFin {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) (i : Fin k) : Fin B :=
  ⟨(distinctBitAux (fun j => (v j).val)).2 i,
    (distinctBitAux_lt_bound (fun j => (v j).val) (fun j => by
      have hlt : (v j).val < B - j.val := (v j).isLt
      omega)).2 i⟩

/-- The set `F(x) ⊆ [B]` of `k` distinct bit addresses produced by the Appendix B algorithm
(Section 3.3, `main.tex:358`; Appendix B, `main.tex:655`). -/
def distinctBitSet {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) : Finset (Fin B) :=
  Finset.univ.image (distinctBitFin v)

/-- Evaluation formula for `distinctBitList`. -/
theorem distinctBitList_eq {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    distinctBitList v = (distinctBitAux (fun i => (v i).val)).1 := by rfl

/-- Underlying natural number value of `distinctBitFin v i`. -/
theorem distinctBitFin_val {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) (i : Fin k) :
    (distinctBitFin v i).val = (distinctBitAux (fun j => (v j).val)).2 i := by rfl

/-- Membership in `distinctBitSet v` characterizes the image of `distinctBitFin v`. -/
theorem mem_distinctBitSet {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) (b : Fin B) :
    b ∈ distinctBitSet v ↔ ∃ i : Fin k, distinctBitFin v i = b := by
  simp [distinctBitSet]

/-- Express `distinctBitSet v` as the `Finset.image` of `distinctBitFin v`. -/
theorem distinctBitSet_eq_image {B k : ℕ} (v : (i : Fin k) → Fin (B - i)) :
    distinctBitSet v = Finset.univ.image (distinctBitFin v) := by rfl

/-! ### Parallel sub-array partitioning & hash functions (Section 3.4, `sec:implementation`) -/

/-- Configuration of a thread-partitioned parallel BlowChoc filter with `T` sub-arrays of `M'`
blocks of `B` bits and `c` choices per sub-array (Section 3.4, `main.tex:382-388`). -/
@[ext]
structure ParallelBlowChocConfig (U : Type*) (T M' B c : ℕ) where
  /-- Sub-array assignment hash `h₀ : U → [T]`. -/
  subarrayHash : U → Fin T
  /-- Within-sub-array block hashes `h₁, ..., h_c : U → [M']`. -/
  blockHash : Fin c → U → Fin M'
  /-- Within-block bit-address selector `F : U → Finset (Fin B)`. -/
  bitSet : U → Finset (Fin B)

/-- State of a parallel BlowChoc filter: `T` independent sub-arrays each of `M'` blocks of `B`
bits (Section 3.4, `main.tex:383-386`). -/
@[ext]
structure ParallelBlowChocState (T M' B : ℕ) where
  /-- The `T` disjoint sub-array states, one per inserter thread. -/
  subarrays : Fin T → BlowChocState M' B

/-- The per-thread `BlowChocConfig` induced by a parallel BlowChoc configuration. -/
def ParallelBlowChocConfig.subarrayConfig {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) : BlowChocConfig U M' B c :=
  ⟨cfg.blockHash, cfg.bitSet⟩

@[simp]
theorem ParallelBlowChocConfig.subarrayConfig_blockHash {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) :
    cfg.subarrayConfig.blockHash = cfg.blockHash := by rfl

@[simp]
theorem ParallelBlowChocConfig.subarrayConfig_bitSet {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) :
    cfg.subarrayConfig.bitSet = cfg.bitSet := by rfl

/-- Insert key `x` into a parallel BlowChoc filter by delegating exclusively to sub-array
`h₀(x)` (Section 3.4, `main.tex:386-387`). -/
noncomputable def parallelBlowChocInsert {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (st : ParallelBlowChocState T M' B) (x : U) : ParallelBlowChocState T M' B :=
  let t := cfg.subarrayHash x
  ⟨Function.update st.subarrays t (blowChocInsert cfg.subarrayConfig cost hc (st.subarrays t) x)⟩

/-- Query key `x` in a parallel BlowChoc filter by inspecting sub-array `h₀(x)`
(Section 3.4, `main.tex:386-389`). -/
def parallelBlowChocContains {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (st : ParallelBlowChocState T M' B) (x : U) :
    Bool :=
  blowChocContains cfg.subarrayConfig (st.subarrays (cfg.subarrayHash x)) x

/-- Sub-array update equation for `parallelBlowChocInsert`. -/
theorem parallelBlowChocInsert_subarrays {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (cost : ℕ → ℕ → ℝ) (hc : 0 < c)
    (st : ParallelBlowChocState T M' B) (x : U) :
    (parallelBlowChocInsert cfg cost hc st x).subarrays =
      Function.update st.subarrays (cfg.subarrayHash x)
        (blowChocInsert cfg.subarrayConfig cost hc (st.subarrays (cfg.subarrayHash x)) x) := by
  rfl

/-- Query equation for `parallelBlowChocContains`. -/
theorem parallelBlowChocContains_eq {U : Type*} {T M' B c : ℕ}
    (cfg : ParallelBlowChocConfig U T M' B c) (st : ParallelBlowChocState T M' B) (x : U) :
    parallelBlowChocContains cfg st x =
      blowChocContains cfg.subarrayConfig (st.subarrays (cfg.subarrayHash x)) x := by rfl

/-- Linear multiplicative hash function on `u`-bit unsigned keys:
`x ↦ ((a * x) mod 2^u) mod b` (Section 3.4, `main.tex:393-394`). -/
def linearHash (u b a x : ℕ) : ℕ :=
  (a * x % 2 ^ u) % b

/-- Power-of-two shift hash extracting the `r` most significant bits of `(a * x) mod 2^u`:
`x ↦ ((a * x mod 2^u) >>> (u - r)) mod 2^r` (Section 3.4, `main.tex:396`). -/
def pow2Hash (u r a x : ℕ) : ℕ :=
  ((a * x % 2 ^ u) >>> (u - r)) % 2 ^ r

/-- XOR-shift mixer `y ↦ y ⊕ (y >>> q)` used for even non-power-of-two moduli
(Section 3.4, `main.tex:397`). -/
def xorShiftMix (q y : ℕ) : ℕ :=
  y ^^^ (y >>> q)

/-- Hash function for even non-power-of-two moduli `b` on `u`-bit keys:
`x ↦ ((a * x mod 2^u) ⊕ ((a * x mod 2^u) >>> ⌊u / 2⌋)) mod b`
(Section 3.4, `main.tex:397`). -/
def evenHash (u b a x : ℕ) : ℕ :=
  xorShiftMix (u / 2) (a * x % 2 ^ u) % b

/-- Evaluation formula for `linearHash`. -/
theorem linearHash_eq (u b a x : ℕ) : linearHash u b a x = (a * x % 2 ^ u) % b := by rfl

/-- Evaluation formula for `pow2Hash`. -/
theorem pow2Hash_eq (u r a x : ℕ) :
    pow2Hash u r a x = ((a * x % 2 ^ u) >>> (u - r)) % 2 ^ r := by rfl

/-- Evaluation formula for `xorShiftMix`. -/
theorem xorShiftMix_eq (q y : ℕ) : xorShiftMix q y = y ^^^ (y >>> q) := by rfl

/-- Evaluation formula for `evenHash`. -/
theorem evenHash_eq (u b a x : ℕ) :
    evenHash u b a x = xorShiftMix (u / 2) (a * x % 2 ^ u) % b := by rfl

end Papers.arxiv_2501_18977
