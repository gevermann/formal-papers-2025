module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11318.OccurrencePartition

/-!
# Persistent Balanced AVL Partition Tree

Implements the persistent augmented balanced binary search tree representing an occurrence
partition (Sections 4, 6, and 7 of Monteiro & dos Santos, `arXiv:2506.11318`, `main.tex:493,
508-515, 544-570, 594-621`):

* `PartTree α`: immutable (hence naturally persistent) binary tree storing `(piece, suffixRange)`
  entries with cached `height`, `numPieces`, and `totalLen`.
* `PartTree.IsAVL`: AVL height-balance and cache-consistency invariant, with proved logarithmic
  height bound `t.height ≤ 2 * Nat.log 2 (t.numPieces + 1) + 1` (`PartTree.IsAVL.height_le_log`).
* Join-based AVL primitives (`balanceL`, `balanceR`, `joinRight`, `joinLeft`, `joinWith`,
  `popMax`, `popMin`, `join`) with exact balance preservation and `O(log |P|)` step bounds.
* `splitAtCharRaw`: persistent character-index split with tight Blelloch–Ferizovic–Sun telescoping
  bound `treeSteps ≤ 5 * t.height + 1` (`O(log |P|)`), splitting an internal piece via Lemma 6
  (`removeSuffixRange` / `removePrefixRange`) when the cut falls strictly inside a piece.
* `ofEntries`: balanced bulk tree construction from a piece list in `O(n)` steps.
-/

public section

namespace Papers.arxiv_2506_11318

/-! ## Tree Structure and AVL Invariant -/

/-- Persistent augmented AVL sequence tree storing `(piece, suffixRange)` pairs with cached
subtree `height`, piece count `numPieces`, and total character length `totalLen`. -/
inductive PartTree (α : Type*) where
  /-- Empty partition tree. -/
  | nil
  /-- Internal node caching height, number of pieces, and total character length. -/
  | node (piece : List α) (sr : ℕ × ℕ) (h numPieces totalLen : ℕ)
      (left right : PartTree α)

namespace PartTree

section Basics

variable {α : Type*}

/-- Cached height of the tree (`0` for `nil`). -/
def height : PartTree α → ℕ
  | .nil => 0
  | .node _ _ h _ _ _ _ => h

/-- Cached number of pieces in the tree. -/
def numPieces : PartTree α → ℕ
  | .nil => 0
  | .node _ _ _ n _ _ _ => n

/-- Cached total character length of all pieces in the tree. -/
def totalLen : PartTree α → ℕ
  | .nil => 0
  | .node _ _ _ _ w _ _ => w

/-- Smart constructor recomputing cached `height`, `numPieces`, and `totalLen`. -/
def mkNode (piece : List α) (sr : ℕ × ℕ) (l r : PartTree α) : PartTree α :=
  .node piece sr (max l.height r.height + 1) (l.numPieces + 1 + r.numPieces)
    (l.totalLen + piece.length + r.totalLen) l r

/-- Singleton partition tree holding a single entry `(piece, sr)`. -/
def singleton (piece : List α) (sr : ℕ × ℕ) : PartTree α :=
  mkNode piece sr .nil .nil

/-- In-order sequence of `(piece, suffixRange)` entries stored in the tree. -/
def toEntries : PartTree α → List (List α × (ℕ × ℕ))
  | .nil => []
  | .node Q sr _ _ _ l r => l.toEntries ++ (Q, sr) :: r.toEntries

/-- In-order sequence of piece strings. -/
def toPieces (t : PartTree α) : List (List α) :=
  t.toEntries.map Prod.fst

/-- Underlying pattern string obtained by concatenating all pieces in order. -/
def pattern (t : PartTree α) : List α :=
  t.toPieces.flatten

/-- `O(1)` occurrence-count readout from the tree root (`main.tex:491`):
returns `|T|` if empty, `sr.2 - sr.1` if the partition has size `1`, and `0` otherwise. -/
def queryCount (T : List α) : PartTree α → ℕ
  | .nil => T.length
  | .node _ sr _ 1 _ _ _ => sr.2 - sr.1
  | .node _ _ _ _ _ _ _ => 0

/-- AVL balance and cache-consistency invariant for `PartTree`. -/
def IsAVL : PartTree α → Prop
  | .nil => True
  | .node Q _ h n w l r =>
      l.IsAVL ∧ r.IsAVL ∧
      h = max l.height r.height + 1 ∧
      n = l.numPieces + 1 + r.numPieces ∧
      w = l.totalLen + Q.length + r.totalLen ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

@[simp] theorem height_nil : (PartTree.nil : PartTree α).height = 0 := by rfl
@[simp] theorem numPieces_nil : (PartTree.nil : PartTree α).numPieces = 0 := by rfl
@[simp] theorem totalLen_nil : (PartTree.nil : PartTree α).totalLen = 0 := by rfl
@[simp] theorem toEntries_nil : (PartTree.nil : PartTree α).toEntries = [] := by rfl
@[simp] theorem toPieces_nil : (PartTree.nil : PartTree α).toPieces = [] := by rfl
@[simp] theorem pattern_nil : (PartTree.nil : PartTree α).pattern = [] := by rfl
@[simp] theorem isAVL_nil : (PartTree.nil : PartTree α).IsAVL := trivial

@[simp] theorem height_node (Q : List α) (sr : ℕ × ℕ) (h n w : ℕ) (l r : PartTree α) :
    (PartTree.node Q sr h n w l r).height = h := by rfl

@[simp] theorem numPieces_node (Q : List α) (sr : ℕ × ℕ) (h n w : ℕ) (l r : PartTree α) :
    (PartTree.node Q sr h n w l r).numPieces = n := by rfl

@[simp] theorem totalLen_node (Q : List α) (sr : ℕ × ℕ) (h n w : ℕ) (l r : PartTree α) :
    (PartTree.node Q sr h n w l r).totalLen = w := by rfl

@[simp] theorem toEntries_node (Q : List α) (sr : ℕ × ℕ) (h n w : ℕ) (l r : PartTree α) :
    (PartTree.node Q sr h n w l r).toEntries = l.toEntries ++ (Q, sr) :: r.toEntries := by rfl

@[simp] theorem height_mkNode (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) :
    (mkNode Q sr l r).height = max l.height r.height + 1 := by rfl

@[simp] theorem numPieces_mkNode (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) :
    (mkNode Q sr l r).numPieces = l.numPieces + 1 + r.numPieces := by rfl

@[simp] theorem totalLen_mkNode (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) :
    (mkNode Q sr l r).totalLen = l.totalLen + Q.length + r.totalLen := by rfl

@[simp] theorem toEntries_mkNode (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) :
    (mkNode Q sr l r).toEntries = l.toEntries ++ (Q, sr) :: r.toEntries := by rfl

@[simp] theorem height_singleton (Q : List α) (sr : ℕ × ℕ) :
    (singleton Q sr).height = 1 := by rfl

@[simp] theorem numPieces_singleton (Q : List α) (sr : ℕ × ℕ) :
    (singleton Q sr).numPieces = 1 := by rfl

@[simp] theorem totalLen_singleton (Q : List α) (sr : ℕ × ℕ) :
    (singleton Q sr).totalLen = Q.length := by
  simp [singleton]

@[simp] theorem toEntries_singleton (Q : List α) (sr : ℕ × ℕ) :
    (singleton Q sr).toEntries = [(Q, sr)] := by rfl

/-- `toPieces` is the first-projection map of `toEntries`. -/
theorem toPieces_eq_map (t : PartTree α) : t.toPieces = t.toEntries.map Prod.fst := by rfl

/-- `pattern` is the flattened list of pieces. -/
theorem pattern_eq_flatten (t : PartTree α) : t.pattern = (t.toEntries.map Prod.fst).flatten := by
  rfl

/-- Destructor for `IsAVL` on a `node` constructor across modules. -/
theorem IsAVL.node_elim {Q : List α} {sr : ℕ × ℕ} {h n w : ℕ} {l r : PartTree α}
    (havl : (PartTree.node Q sr h n w l r).IsAVL) :
    l.IsAVL ∧ r.IsAVL ∧ h = max l.height r.height + 1 ∧
      n = l.numPieces + 1 + r.numPieces ∧ w = l.totalLen + Q.length + r.totalLen ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 :=
  havl

/-- Constructor for `IsAVL` on a `node` across modules. -/
theorem isAVL_node_intro {Q : List α} {sr : ℕ × ℕ} {h n w : ℕ} {l r : PartTree α}
    (hl : l.IsAVL) (hr : r.IsAVL)
    (hh : h = max l.height r.height + 1)
    (hn : n = l.numPieces + 1 + r.numPieces)
    (hw : w = l.totalLen + Q.length + r.totalLen)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    (PartTree.node Q sr h n w l r).IsAVL :=
  ⟨hl, hr, hh, hn, hw, h1, h2⟩

/-- `mkNode` preserves `IsAVL` whenever its children are AVL with heights differing by at
most `1`. -/
theorem isAVL_mkNode {Q : List α} {sr : ℕ × ℕ} {l r : PartTree α}
    (hl : l.IsAVL) (hr : r.IsAVL)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    (mkNode Q sr l r).IsAVL :=
  ⟨hl, hr, rfl, rfl, rfl, h1, h2⟩

/-- Every singleton tree is AVL. -/
theorem isAVL_singleton (Q : List α) (sr : ℕ × ℕ) : (singleton Q sr).IsAVL :=
  isAVL_mkNode isAVL_nil isAVL_nil (by simp) (by simp)

/-- Cached `numPieces` agrees with `toEntries.length` on AVL trees. -/
theorem IsAVL.numPieces_eq {t : PartTree α} (h : t.IsAVL) :
    t.numPieces = t.toEntries.length := by
  induction t with
  | nil => rfl
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, _, hn, _, _, _⟩ := h
    rw [numPieces_node, toEntries_node, List.length_append, List.length_cons, hn, ihl hl, ihr hr]
    omega

/-- Cached `totalLen` agrees with `pattern.length` on AVL trees. -/
theorem IsAVL.totalLen_eq {t : PartTree α} (h : t.IsAVL) :
    t.totalLen = t.pattern.length := by
  induction t with
  | nil => rfl
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, _, _, hw, _, _⟩ := h
    rw [totalLen_node, hw, ihl hl, ihr hr]
    simp only [pattern, toPieces, toEntries_node, List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons, List.length_append]
    omega

/-- An AVL tree has height `0` if and only if it is `nil`. -/
theorem IsAVL.height_eq_zero_iff {t : PartTree α} (h : t.IsAVL) :
    t.height = 0 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node Q sr ht n w l r =>
    obtain ⟨_, _, hh, _, _, _, _⟩ := h
    simp only [height_node, reduceCtorEq, iff_false]
    omega

/-- An AVL tree has `numPieces = 0` if and only if it is `nil`. -/
theorem IsAVL.numPieces_eq_zero_iff {t : PartTree α} (h : t.IsAVL) :
    t.numPieces = 0 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node Q sr ht n w l r =>
    obtain ⟨_, _, _, hn, _, _, _⟩ := h
    simp only [numPieces_node, reduceCtorEq, iff_false]
    omega

/-- Minimum number of nodes in an AVL tree of height `h` (`fib (h + 2) - 1`). -/
private def avlMinNodes : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 => avlMinNodes (h + 1) + avlMinNodes h + 1

private theorem avlMinNodes_mono {a b : ℕ} (hab : a ≤ b) : avlMinNodes a ≤ avlMinNodes b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
    cases m with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hle
      subst ha
      exact Nat.zero_le 1
    | succ k =>
      calc avlMinNodes a ≤ avlMinNodes (k + 1) := ih
        _ ≤ avlMinNodes (k + 1) + avlMinNodes k + 1 := by omega

private theorem pow_two_le_avlMinNodes_add_one : ∀ h : ℕ, 2 ^ (h / 2) ≤ avlMinNodes h + 1 := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [avlMinNodes]
    | 1 => simp [avlMinNodes]
    | k + 2 =>
      have hk1 := ih k (by omega)
      have hmono : avlMinNodes k ≤ avlMinNodes (k + 1) := avlMinNodes_mono (Nat.le_succ k)
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv, Nat.pow_succ]
      simp only [avlMinNodes]
      omega

private theorem IsAVL.avlMinNodes_le {t : PartTree α} (h : t.IsAVL) :
    avlMinNodes t.height ≤ t.numPieces := by
  induction t with
  | nil => simp [avlMinNodes]
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, hh, hn, _, h1, h2⟩ := h
    have il := ihl hl
    have ir := ihr hr
    rw [height_node, numPieces_node, hh, hn]
    rcases le_total l.height r.height with hlr | hrl
    · rw [max_eq_right hlr]
      cases hrh : r.height with
      | zero => simp [avlMinNodes]; omega
      | succ k =>
        have hlk : k ≤ l.height := by omega
        have hle1 : avlMinNodes k ≤ avlMinNodes l.height := avlMinNodes_mono hlk
        simp only [avlMinNodes]
        rw [hrh] at ir
        omega
    · rw [max_eq_left hrl]
      cases hlh : l.height with
      | zero => simp [avlMinNodes]; omega
      | succ k =>
        have hrk : k ≤ r.height := by omega
        have hle1 : avlMinNodes k ≤ avlMinNodes r.height := avlMinNodes_mono hrk
        simp only [avlMinNodes]
        rw [hlh] at il
        omega

/-- **AVL logarithmic height bound**: every AVL `PartTree` satisfies
`t.height ≤ 2 * Nat.log 2 (t.numPieces + 1) + 1`. -/
theorem IsAVL.height_le_log {t : PartTree α} (h : t.IsAVL) :
    t.height ≤ 2 * Nat.log 2 (t.numPieces + 1) + 1 := by
  have h1 : 2 ^ (t.height / 2) ≤ t.numPieces + 1 :=
    (pow_two_le_avlMinNodes_add_one t.height).trans (Nat.add_le_add_right h.avlMinNodes_le 1)
  have h2 : t.height / 2 ≤ Nat.log 2 (t.numPieces + 1) :=
    Nat.le_log_of_pow_le (by decide) h1
  omega

/-- If every piece in an AVL `PartTree` is nonempty, `t.numPieces ≤ t.totalLen`, hence
`t.height ≤ 2 * Nat.log 2 (t.totalLen + 1) + 1`. -/
theorem IsAVL.numPieces_le_totalLen {t : PartTree α} (h : t.IsAVL)
    (hne : ∀ e ∈ t.toEntries, e.1 ≠ []) : t.numPieces ≤ t.totalLen := by
  induction t with
  | nil => simp
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, _, hn, hw, _, _⟩ := h
    have hQne : Q ≠ [] := hne (Q, sr) (by simp)
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
    have hl' := ihl hl (fun e he => hne e (by simp [he]))
    have hr' := ihr hr (fun e he => hne e (by simp [he]))
    rw [numPieces_node, totalLen_node, hn, hw]
    omega

/-- Logarithmic height bound in terms of pattern character length `|P|`. -/
theorem IsAVL.height_le_log_totalLen {t : PartTree α} (h : t.IsAVL)
    (hne : ∀ e ∈ t.toEntries, e.1 ≠ []) :
    t.height ≤ 2 * Nat.log 2 (t.totalLen + 1) + 1 := by
  have h1 := h.height_le_log
  have h2 : Nat.log 2 (t.numPieces + 1) ≤ Nat.log 2 (t.totalLen + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (h.numPieces_le_totalLen hne) 1)
  omega

/-- Root readout `queryCount` equals `partitionCount` whenever the tree is AVL and stores exact
suffix ranges. -/
theorem IsAVL.queryCount_eq_partitionCount [LinearOrder α] {T : List α} {t : PartTree α}
    (havl : t.IsAVL) (hranges : ∀ e ∈ t.toEntries, e.2 = suffixRange T e.1) :
    t.queryCount T = partitionCount T t.toPieces := by
  cases t with
  | nil => simp [queryCount]
  | node Q sr ht n w l r =>
    obtain ⟨hl, hr, _, hn, _, _, _⟩ := havl
    have hsr : sr = suffixRange T Q := hranges (Q, sr) (by simp)
    by_cases hn1 : n = 1
    · subst hn1
      have hl0 : l.numPieces = 0 := by omega
      have hr0 : r.numPieces = 0 := by omega
      have hlnil : l = .nil := hl.numPieces_eq_zero_iff.mp hl0
      have hrnil : r = .nil := hr.numPieces_eq_zero_iff.mp hr0
      subst hlnil; subst hrnil
      simp [queryCount, toPieces, hsr]
    · have hn_ge : 2 ≤ n := by omega
      have hlen : 2 ≤ (PartTree.node Q sr ht n w l r).toPieces.length := by
        have hlen_e : (PartTree.node Q sr ht n w l r).toEntries.length = n := by
          have := IsAVL.numPieces_eq (t := .node Q sr ht n w l r) ⟨hl, hr, ‹_›, hn, ‹_›, ‹_›, ‹_›⟩
          simpa using this.symm
        simp only [toPieces, List.length_map, hlen_e]
        exact hn_ge
      have hq0 : (PartTree.node Q sr ht n w l r).queryCount T = 0 := by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k => rfl
      rw [hq0]
      generalize hp : (PartTree.node Q sr ht n w l r).toPieces = ps at hlen
      rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp

/-! ## Join-Based AVL Rotations and Join Operations -/

/-- Rebalance when `l.height ≤ r.height + 2` and `r.height ≤ l.height + 1`. -/
def balanceL (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) : PartTree α :=
  if l.height ≤ r.height + 1 then
    mkNode Q sr l r
  else
    match l with
    | .nil => mkNode Q sr .nil r
    | .node Ql srl _ _ _ ll lr =>
      if lr.height ≤ ll.height then
        mkNode Ql srl ll (mkNode Q sr lr r)
      else
        match lr with
        | .nil => mkNode Ql srl ll (mkNode Q sr .nil r)
        | .node Qlr srlr _ _ _ lrl lrr =>
          mkNode Qlr srlr (mkNode Ql srl ll lrl) (mkNode Q sr lrr r)

/-- Mirror of `balanceL`: rebalance when `r.height ≤ l.height + 2` and `l.height ≤ r.height + 1`. -/
def balanceR (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) : PartTree α :=
  if r.height ≤ l.height + 1 then
    mkNode Q sr l r
  else
    match r with
    | .nil => mkNode Q sr l .nil
    | .node Qr srr _ _ _ rl rr =>
      if rl.height ≤ rr.height then
        mkNode Qr srr (mkNode Q sr l rl) rr
      else
        match rl with
        | .nil => mkNode Qr srr (mkNode Q sr l .nil) rr
        | .node Qrl srrl _ _ _ rll rlr =>
          mkNode Qrl srrl (mkNode Q sr l rll) (mkNode Qr srr rlr rr)

/-- `balanceL` preserves `IsAVL`, in-order entries, and tight height bounds. -/
theorem balanceL_spec {Q : List α} {sr : ℕ × ℕ} {l r : PartTree α}
    (hl : l.IsAVL) (hr : r.IsAVL)
    (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 1) :
    (balanceL Q sr l r).IsAVL ∧
      (balanceL Q sr l r).toEntries = l.toEntries ++ (Q, sr) :: r.toEntries ∧
      max l.height r.height ≤ (balanceL Q sr l r).height ∧
      (balanceL Q sr l r).height ≤ max l.height r.height + 1 := by
  dsimp only [balanceL]
  split_ifs with hbal
  · exact ⟨isAVL_mkNode hl hr hbal h2, rfl, by simp, by simp⟩
  · cases l with
    | nil => simp at hbal
    | node Ql srl hl_h hl_n hl_w ll lr =>
      obtain ⟨hll, hlr, hlh, _, _, hb1, hb2⟩ := hl
      simp only [height_node] at hbal h1 h2
      dsimp only
      split_ifs with hrot
      · refine ⟨isAVL_mkNode hll (isAVL_mkNode hlr hr (by omega) (by omega))
          (by simp; omega) (by simp; omega), ?_, ?_, ?_⟩
        · simp [List.append_assoc]
        · simp only [height_mkNode, height_node]; omega
        · simp only [height_mkNode, height_node]; omega
      · cases lr with
        | nil => simp at hrot
        | node Qlr srlr hlr_h hlr_n hlr_w lrl lrr =>
          obtain ⟨hlrl, hlrr, hlrh, _, _, hbc1, hbc2⟩ := hlr
          simp only [height_node] at hrot hlh hb1 hb2
          dsimp only
          refine ⟨isAVL_mkNode
            (isAVL_mkNode hll hlrl (by omega) (by omega))
            (isAVL_mkNode hlrr hr (by omega) (by omega))
            (by simp; omega) (by simp; omega), ?_, ?_, ?_⟩
          · simp [List.append_assoc]
          · simp only [height_mkNode, height_node]; omega
          · simp only [height_mkNode, height_node]; omega

/-- `balanceR` preserves `IsAVL`, in-order entries, and tight height bounds. -/
theorem balanceR_spec {Q : List α} {sr : ℕ × ℕ} {l r : PartTree α}
    (hl : l.IsAVL) (hr : r.IsAVL)
    (h1 : r.height ≤ l.height + 2) (h2 : l.height ≤ r.height + 1) :
    (balanceR Q sr l r).IsAVL ∧
      (balanceR Q sr l r).toEntries = l.toEntries ++ (Q, sr) :: r.toEntries ∧
      max l.height r.height ≤ (balanceR Q sr l r).height ∧
      (balanceR Q sr l r).height ≤ max l.height r.height + 1 := by
  dsimp only [balanceR]
  split_ifs with hbal
  · exact ⟨isAVL_mkNode hl hr h2 hbal, rfl, by simp, by simp⟩
  · cases r with
    | nil => simp at hbal
    | node Qr srr hr_h hr_n hr_w rl rr =>
      obtain ⟨hrl, hrr, hrh, _, _, hb1, hb2⟩ := hr
      simp only [height_node] at hbal h1 h2
      dsimp only
      split_ifs with hrot
      · refine ⟨isAVL_mkNode (isAVL_mkNode hl hrl (by omega) (by omega)) hrr
          (by simp; omega) (by simp; omega), ?_, ?_, ?_⟩
        · simp [List.append_assoc]
        · simp only [height_mkNode, height_node]; omega
        · simp only [height_mkNode, height_node]; omega
      · cases rl with
        | nil => simp at hrot
        | node Qrl srrl hrl_h hrl_n hrl_w rll rlr =>
          obtain ⟨hrll, hrlr, hrlh, _, _, hbc1, hbc2⟩ := hrl
          simp only [height_node] at hrot hrh hb1 hb2
          dsimp only
          refine ⟨isAVL_mkNode
            (isAVL_mkNode hl hrll (by omega) (by omega))
            (isAVL_mkNode hrlr hrr (by omega) (by omega))
            (by simp; omega) (by simp; omega), ?_, ?_, ?_⟩
          · simp [List.append_assoc]
          · simp only [height_mkNode, height_node]; omega
          · simp only [height_mkNode, height_node]; omega

/-- Descend the right spine of `l` (assuming `r.height ≤ l.height`) to insert `(Q, sr)` and `r`. -/
def joinRight (l : PartTree α) (Q : List α) (sr : ℕ × ℕ) (r : PartTree α) :
    PartTree α × ℕ :=
  if l.height ≤ r.height + 1 then
    (mkNode Q sr l r, 1)
  else
    match l with
    | .nil => (mkNode Q sr .nil r, 1)
    | .node Ql srl _ _ _ ll lr =>
      let (t', s) := joinRight lr Q sr r
      (balanceR Ql srl ll t', s + 1)

/-- Mirror of `joinRight`: descend the left spine of `r` (assuming `l.height ≤ r.height`). -/
def joinLeft (l : PartTree α) (Q : List α) (sr : ℕ × ℕ) (r : PartTree α) :
    PartTree α × ℕ :=
  if r.height ≤ l.height + 1 then
    (mkNode Q sr l r, 1)
  else
    match r with
    | .nil => (mkNode Q sr l .nil, 1)
    | .node Qr srr _ _ _ rl rr =>
      let (t', s) := joinLeft l Q sr rl
      (balanceL Qr srr t' rr, s + 1)

/-- Correctness, height preservation, and `≤ l.height - r.height + 1` step bound for `joinRight`. -/
theorem joinRight_spec {l r : PartTree α} {Q : List α} {sr : ℕ × ℕ}
    (hl : l.IsAVL) (hr : r.IsAVL) (hle : r.height ≤ l.height) :
    let res := joinRight l Q sr r
    res.1.IsAVL ∧
      res.1.toEntries = l.toEntries ++ (Q, sr) :: r.toEntries ∧
      l.height ≤ res.1.height ∧
      res.1.height ≤ l.height + 1 ∧
      res.2 ≤ l.height - r.height + 1 := by
  induction l with
  | nil =>
    have hr0 : r.height = 0 := by simp at hle; omega
    dsimp only [joinRight]
    rw [ite_eq_left (by simp)]
    exact ⟨isAVL_mkNode isAVL_nil hr (by simp) (by simp [hr0]), rfl,
      by simp, by simp [hr0], by simp⟩
  | node Ql srl ht n w ll lr _ ihr =>
    obtain ⟨hll, hlr, hh, _, _, hb1, hb2⟩ := hl
    dsimp only [joinRight]
    split_ifs with hbal
    · simp only [height_node] at hbal hle
      exact ⟨isAVL_mkNode ⟨hll, hlr, hh, ‹_›, ‹_›, hb1, hb2⟩ hr (by simp [hbal])
        (by simp; omega), rfl, by simp; omega, by simp; omega, by simp⟩
    · simp only [height_node] at hbal hle
      have hlr_ge : r.height ≤ lr.height := by omega
      obtain ⟨havl', hent', hlo', hhi', hs'⟩ := ihr hlr hlr_ge
      set t' := (joinRight lr Q sr r).1
      set s := (joinRight lr Q sr r).2
      have hbalR := balanceR_spec (Q := Ql) (sr := srl) hll havl' (by omega) (by omega)
      refine ⟨hbalR.1, ?_, ?_, ?_, ?_⟩
      · rw [hbalR.2.1, hent']
        simp [List.append_assoc]
      · have hlow := hbalR.2.2.1
        by_cases hcase : t'.height ≤ ll.height + 1
        · dsimp only [balanceR] at hlow ⊢
          rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node]
          omega
        · have ht_eq : t'.height = ll.height + 2 := by omega
          simp only [height_node]
          omega
      · have hup := hbalR.2.2.2
        by_cases hcase : t'.height ≤ ll.height + 1
        · dsimp only [balanceR] at hup ⊢
          rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node]
          omega
        · have ht_eq : t'.height = ll.height + 2 := by omega
          have hlr_eq : lr.height = ll.height + 1 := by omega
          simp only [height_node]
          omega
      · simp only [height_node]
        omega

/-- Correctness, height preservation, and `≤ r.height - l.height + 1` step bound for `joinLeft`. -/
theorem joinLeft_spec {l r : PartTree α} {Q : List α} {sr : ℕ × ℕ}
    (hl : l.IsAVL) (hr : r.IsAVL) (hle : l.height ≤ r.height) :
    let res := joinLeft l Q sr r
    res.1.IsAVL ∧
      res.1.toEntries = l.toEntries ++ (Q, sr) :: r.toEntries ∧
      r.height ≤ res.1.height ∧
      res.1.height ≤ r.height + 1 ∧
      res.2 ≤ r.height - l.height + 1 := by
  induction r with
  | nil =>
    have hl0 : l.height = 0 := by simp at hle; omega
    dsimp only [joinLeft]
    rw [ite_eq_left (by simp)]
    exact ⟨isAVL_mkNode hl isAVL_nil (by simp [hl0]) (by simp), rfl,
      by simp, by simp [hl0], by simp⟩
  | node Qr srr ht n w rl rr ihl _ =>
    obtain ⟨hrl, hrr, hh, _, _, hb1, hb2⟩ := hr
    dsimp only [joinLeft]
    split_ifs with hbal
    · simp only [height_node] at hbal hle
      exact ⟨isAVL_mkNode hl ⟨hrl, hrr, hh, ‹_›, ‹_›, hb1, hb2⟩ (by simp; omega)
        (by simp [hbal]), rfl, by simp; omega, by simp; omega, by simp⟩
    · simp only [height_node] at hbal hle
      have hrl_ge : l.height ≤ rl.height := by omega
      obtain ⟨havl', hent', hlo', hhi', hs'⟩ := ihl hrl hrl_ge
      set t' := (joinLeft l Q sr rl).1
      set s := (joinLeft l Q sr rl).2
      have hbalL := balanceL_spec (Q := Qr) (sr := srr) havl' hrr (by omega) (by omega)
      refine ⟨hbalL.1, ?_, ?_, ?_, ?_⟩
      · rw [hbalL.2.1, hent']
        simp [List.append_assoc]
      · have hlow := hbalL.2.2.1
        by_cases hcase : t'.height ≤ rr.height + 1
        · dsimp only [balanceL] at hlow ⊢
          rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node]
          omega
        · have ht_eq : t'.height = rr.height + 2 := by omega
          simp only [height_node]
          omega
      · have hup := hbalL.2.2.2
        by_cases hcase : t'.height ≤ rr.height + 1
        · dsimp only [balanceL] at hup ⊢
          rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node]
          omega
        · have ht_eq : t'.height = rr.height + 2 := by omega
          have hrl_eq : rl.height = rr.height + 1 := by omega
          simp only [height_node]
          omega
      · simp only [height_node]
        omega

/-- Join any two AVL trees `l` and `r` with middle entry `(Q, sr)`. -/
def joinWith (Q : List α) (sr : ℕ × ℕ) (l r : PartTree α) : PartTree α × ℕ :=
  if r.height ≤ l.height then
    joinRight l Q sr r
  else
    joinLeft l Q sr r

/-- Correctness, tight height bounds, and `≤ |l.h - r.h| + 1` step bound for `joinWith`. -/
theorem joinWith_spec {Q : List α} {sr : ℕ × ℕ} {l r : PartTree α}
    (hl : l.IsAVL) (hr : r.IsAVL) :
    let res := joinWith Q sr l r
    res.1.IsAVL ∧
      res.1.toEntries = l.toEntries ++ (Q, sr) :: r.toEntries ∧
      max l.height r.height ≤ res.1.height ∧
      res.1.height ≤ max l.height r.height + 1 ∧
      res.2 ≤ (if r.height ≤ l.height then l.height - r.height else r.height - l.height) + 1 := by
  dsimp only [joinWith]
  split_ifs with hle
  · obtain ⟨h1, h2, h3, h4, h5⟩ := joinRight_spec (Q := Q) (sr := sr) hl hr hle
    exact ⟨h1, h2, by omega, by omega, h5⟩
  · have hlt : l.height ≤ r.height := (not_le.mp hle).le
    obtain ⟨h1, h2, h3, h4, h5⟩ := joinLeft_spec (Q := Q) (sr := sr) hl hr hlt
    exact ⟨h1, h2, by omega, by omega, h5⟩

/-- Pop the rightmost (maximum-index) entry from a nonempty AVL tree. -/
def popMax : PartTree α → Option (PartTree α × (List α × (ℕ × ℕ)) × ℕ)
  | .nil => none
  | .node Q sr _ _ _ l r =>
    match popMax r with
    | none => some (l, (Q, sr), 1)
    | some (r', e, s) => some (balanceL Q sr l r', e, s + 1)

/-- Pop the leftmost (minimum-index) entry from a nonempty AVL tree. -/
def popMin : PartTree α → Option (PartTree α × (List α × (ℕ × ℕ)) × ℕ)
  | .nil => none
  | .node Q sr _ _ _ l r =>
    match popMin l with
    | none => some (r, (Q, sr), 1)
    | some (l', e, s) => some (balanceR Q sr l' r, e, s + 1)

@[simp] theorem popMax_nil : (PartTree.nil : PartTree α).popMax = none := by rfl

@[simp] theorem popMin_nil : (PartTree.nil : PartTree α).popMin = none := by rfl

/-- Specification of `popMax`: succeeds on every nonempty AVL tree in `≤ t.height` steps,
preserving `IsAVL` and decreasing height by at most `1`. -/
theorem popMax_spec {t : PartTree α} (havl : t.IsAVL) (hne : t ≠ .nil) :
    ∃ t' e s, popMax t = some (t', e, s) ∧
      t'.IsAVL ∧
      t.toEntries = t'.toEntries ++ [e] ∧
      t.height ≤ t'.height + 1 ∧
      t'.height ≤ t.height ∧
      s ≤ t.height := by
  induction t with
  | nil => exact (hne rfl).elim
  | node Q sr ht n w l r _ ihr =>
    obtain ⟨hl, hr, hh, _, _, hb1, hb2⟩ := havl
    cases r with
    | nil =>
      refine ⟨l, (Q, sr), 1, rfl, hl, by simp, ?_, ?_, ?_⟩
      · simp only [height_node, height_nil] at hh hb1 ⊢; omega
      · simp only [height_node, height_nil] at hh ⊢; omega
      · simp only [height_node, height_nil] at hh ⊢; omega
    | node Qr srr hrh hrn hrw rl rr =>
      obtain ⟨r', e, s, hpop, hr'avl, hrent, hr'lo, hr'hi, hs⟩ :=
        ihr hr (by intro h; cases h)
      have hbal := balanceL_spec (Q := Q) (sr := sr) hl hr'avl (by omega) (by omega)
      refine ⟨balanceL Q sr l r', e, s + 1, ?_, hbal.1, ?_, ?_, ?_, ?_⟩
      · conv_lhs => unfold popMax
        rw [hpop]
      · rw [toEntries_node, hbal.2.1, hrent, List.append_assoc, List.cons_append]
      · by_cases hcase : l.height ≤ r'.height + 1
        · dsimp only [balanceL]; rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node] at hh hr'lo hr'hi ⊢; omega
        · have := hbal.2.2.1
          simp only [height_node] at hh hr'lo hr'hi hb1 hb2 ⊢; omega
      · have := hbal.2.2.2; simp only [height_node] at hh hr'lo hr'hi ⊢; omega
      · simp only [height_node] at hh hs ⊢; omega

/-- Specification of `popMin`: succeeds on every nonempty AVL tree in `≤ t.height` steps,
preserving `IsAVL` and decreasing height by at most `1`. -/
theorem popMin_spec {t : PartTree α} (havl : t.IsAVL) (hne : t ≠ .nil) :
    ∃ t' e s, popMin t = some (t', e, s) ∧
      t'.IsAVL ∧
      t.toEntries = e :: t'.toEntries ∧
      t.height ≤ t'.height + 1 ∧
      t'.height ≤ t.height ∧
      s ≤ t.height := by
  induction t with
  | nil => exact (hne rfl).elim
  | node Q sr ht n w l r ihl _ =>
    obtain ⟨hl, hr, hh, _, _, hb1, hb2⟩ := havl
    cases l with
    | nil =>
      refine ⟨r, (Q, sr), 1, rfl, hr, by simp, ?_, ?_, ?_⟩
      · simp only [height_node, height_nil] at hh hb2 ⊢; omega
      · simp only [height_node, height_nil] at hh ⊢; omega
      · simp only [height_node, height_nil] at hh ⊢; omega
    | node Ql srl hlh hln hlw ll lr =>
      obtain ⟨l', e, s, hpop, hl'avl, hlent, hl'lo, hl'hi, hs⟩ :=
        ihl hl (by intro h; cases h)
      have hbal := balanceR_spec (Q := Q) (sr := sr) hl'avl hr (by omega) (by omega)
      refine ⟨balanceR Q sr l' r, e, s + 1, ?_, hbal.1, ?_, ?_, ?_, ?_⟩
      · conv_lhs => unfold popMin
        rw [hpop]
      · rw [toEntries_node, hbal.2.1, hlent, List.cons_append]
      · by_cases hcase : r.height ≤ l'.height + 1
        · dsimp only [balanceR]; rw [ite_eq_left hcase]
          simp only [height_mkNode, height_node] at hh hl'lo hl'hi ⊢; omega
        · have := hbal.2.2.1
          simp only [height_node] at hh hl'lo hl'hi hb1 hb2 ⊢; omega
      · have := hbal.2.2.2; simp only [height_node] at hh hl'lo hl'hi ⊢; omega
      · simp only [height_node] at hh hs ⊢; omega

/-- Join two arbitrary AVL trees `l` and `r` (without a middle entry) in `O(max l.h r.h)` steps. -/
def join (l r : PartTree α) : PartTree α × ℕ :=
  match popMax l with
  | none => (r, 1)
  | some (l', (Q, sr), s₁) =>
    let (res, s₂) := joinWith Q sr l' r
    (res, s₁ + s₂)

/-- Specification of `join`: preserves `IsAVL`, concatenates `toEntries`, increases height by
at most `1`, and uses at most `2 * max l.height r.height + 2` steps. -/
theorem join_spec {l r : PartTree α} (hl : l.IsAVL) (hr : r.IsAVL) :
    let res := join l r
    res.1.IsAVL ∧
      res.1.toEntries = l.toEntries ++ r.toEntries ∧
      res.1.height ≤ max l.height r.height + 1 ∧
      res.2 ≤ 2 * max l.height r.height + 2 := by
  cases l with
  | nil =>
    simp only [join, popMax]
    exact ⟨hr, rfl, by simp, by omega⟩
  | node Ql srl hlh hln hlw ll lr =>
    obtain ⟨l', ⟨Q, sr⟩, s₁, hpop, hl'avl, hlent, _, hl'hi, hs₁⟩ :=
      popMax_spec hl (by intro h; cases h)
    obtain ⟨havl, hent, _, hhi, hs₂⟩ := joinWith_spec (Q := Q) (sr := sr) hl'avl hr
    dsimp only [join]
    rw [hpop]
    dsimp only
    refine ⟨havl, ?_, by omega, ?_⟩
    · rw [hent, hlent, List.append_assoc]; rfl
    · split_ifs at hs₂ <;> omega

/-! ## Persistent Character-Index Split (`O(log |P|)` via Blelloch–Ferizovic–Sun Telescoping) -/

/-- Result of splitting a `PartTree` at character index `pos` without merging seams. -/
structure RawSplitResult (α : Type*) where
  /-- Left subtree covering `P.take pos`. -/
  left : PartTree α
  /-- Right subtree covering `P.drop pos`. -/
  right : PartTree α
  /-- Number of AVL tree operations performed. -/
  treeSteps : ℕ
  /-- Whether `pos` fell strictly inside a piece (requiring `removeSuffixRange` /
  `removePrefixRange`). -/
  didSplitPiece : Bool

/-- Persistent character-index split (`splitAtCharRaw`) on an AVL `PartTree`.
Splits an internal piece via Lemma 6 (`removeSuffixRange` and `removePrefixRange`) when `pos`
falls strictly inside a piece, without performing any seam concatenations. -/
def splitAtCharRaw [LinearOrder α] (T : List α) (t : PartTree α) (pos : ℕ) :
    RawSplitResult α :=
  match t with
  | .nil => ⟨.nil, .nil, 1, false⟩
  | .node Q sr _ _ _ l r =>
    if pos < l.totalLen then
      let res := splitAtCharRaw T l pos
      let (r', s₂) := joinWith Q sr res.right r
      ⟨res.left, r', res.treeSteps + s₂ + 1, res.didSplitPiece⟩
    else if pos = l.totalLen then
      let (r', s₂) := joinWith Q sr .nil r
      ⟨l, r', s₂ + 1, false⟩
    else if pos < l.totalLen + Q.length then
      let off := pos - l.totalLen
      let Q₁ := Q.take off
      let Q₂ := Q.drop off
      let sr₁ := removeSuffixRange T sr Q.length (Q.length - off)
      let sr₂ := removePrefixRange T sr Q.length off
      let (l', s₁) := joinWith Q₁ sr₁ l .nil
      let (r', s₂) := joinWith Q₂ sr₂ .nil r
      ⟨l', r', s₁ + s₂ + 1, true⟩
    else if pos = l.totalLen + Q.length then
      let (l', s₁) := joinWith Q sr l .nil
      ⟨l', r, s₁ + 1, false⟩
    else
      let res := splitAtCharRaw T r (pos - l.totalLen - Q.length)
      let (l', s₂) := joinWith Q sr l res.left
      ⟨l', res.right, res.treeSteps + s₂ + 1, res.didSplitPiece⟩

/-- Structural characterization of `RawSplitResult`: either the cut fell on a piece boundary
(`didSplitPiece = false`, exact partition `L ++ R = t.toEntries`), or it fell strictly inside one
piece `Q` (`didSplitPiece = true`, splitting `Q` via `removeSuffixRange`/`removePrefixRange`). -/
structure RawSplitSpec [LinearOrder α] (T : List α) (t : PartTree α) (pos : ℕ)
    (res : RawSplitResult α) : Prop where
  /-- Left subtree is AVL. -/
  left_avl : res.left.IsAVL
  /-- Right subtree is AVL. -/
  right_avl : res.right.IsAVL
  /-- Left subtree cached character length equals `pos`. -/
  left_totalLen : res.left.totalLen = pos
  /-- Left subtree pattern equals `t.pattern.take pos`. -/
  left_pattern : res.left.pattern = t.pattern.take pos
  /-- Right subtree pattern equals `t.pattern.drop pos`. -/
  right_pattern : res.right.pattern = t.pattern.drop pos
  /-- Entry-level decomposition of the split. -/
  entries_spec :
    if res.didSplitPiece then
      ∃ L₀ R₀ Q sr off, 0 < off ∧ off < Q.length ∧
        t.toEntries = L₀ ++ (Q, sr) :: R₀ ∧
        res.left.toEntries =
          L₀ ++ [(Q.take off, removeSuffixRange T sr Q.length (Q.length - off))] ∧
        res.right.toEntries = (Q.drop off, removePrefixRange T sr Q.length off) :: R₀
    else
      t.toEntries = res.left.toEntries ++ res.right.toEntries

private theorem splitAtCharRaw_inv [LinearOrder α] (T : List α) (t : PartTree α) (pos : ℕ)
    (havl : t.IsAVL) (hpos : pos ≤ t.totalLen) :
    let res := splitAtCharRaw T t pos
    RawSplitSpec T t pos res ∧
      res.left.height ≤ t.height ∧
      res.right.height ≤ t.height ∧
      res.treeSteps ≤ 3 * t.height + res.left.height + res.right.height + 1 := by
  induction t generalizing pos with
  | nil =>
    have hpos0 : pos = 0 := by simpa using hpos
    subst hpos0
    exact ⟨⟨isAVL_nil, isAVL_nil, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl, by simp [splitAtCharRaw]⟩
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, hh, _, hw, hb1, hb2⟩ := havl
    have hpat : (PartTree.node Q sr ht n w l r).pattern =
        l.pattern ++ Q ++ r.pattern := by
      simp [pattern, toPieces, toEntries, List.append_assoc]
    have hl_len : l.pattern.length = l.totalLen := hl.totalLen_eq.symm
    have hr_len : r.pattern.length = r.totalLen := hr.totalLen_eq.symm
    have hnode_len : (PartTree.node Q sr ht n w l r).totalLen =
        l.totalLen + Q.length + r.totalLen := hw
    dsimp only [splitAtCharRaw]
    split_ifs with h1 h2 h3 h4
    · obtain ⟨hspecL, hl1h, hl2h, hs₁⟩ := ihl pos hl h1.le
      obtain ⟨hl1_avl, hl2_avl, hl1_len, hl1_pat, hl2_pat, hl_split⟩ := hspecL
      set resL := splitAtCharRaw T l pos
      obtain ⟨hr'_avl, hr'_ent, hr'_lo, hr'_hi, hs₂⟩ :=
        joinWith_spec (Q := Q) (sr := sr) hl2_avl hr
      set r' := (joinWith Q sr resL.right r).1
      set s₂ := (joinWith Q sr resL.right r).2
      have htele : s₂ + resL.right.height ≤ r'.height + 2 := by
        split_ifs at hs₂ <;> omega
      have hr'_pat : r'.pattern = resL.right.pattern ++ Q ++ r.pattern := by
        simp [pattern, toPieces, hr'_ent, List.append_assoc]
      refine ⟨⟨hl1_avl, hr'_avl, hl1_len, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hpat, List.append_assoc, List.take_append_of_le_length (by omega), hl1_pat]
      · rw [hpat, List.append_assoc, List.drop_append_of_le_length (by omega),
          hr'_pat, hl2_pat, List.append_assoc]
      · cases hdid : resL.didSplitPiece
        · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hl_split ⊢
          simp only [toEntries_node, hr'_ent, hl_split, List.append_assoc]
        · simp only [hdid, ↓reduceIte] at hl_split ⊢
          obtain ⟨L₀, R₀, Q₀, sr₀, off, h0, hoff, hlent, hleft, hright⟩ := hl_split
          refine ⟨L₀, R₀ ++ (Q, sr) :: r.toEntries, Q₀, sr₀, off, h0, hoff, ?_, hleft, ?_⟩
          · simp only [toEntries_node, hlent, List.append_assoc, List.cons_append]
          · simp only [hr'_ent, hright, List.cons_append]
      · simp only [height_node]; omega
      · simp only [height_node]; omega
      · simp only [height_node]; omega
    · subst h2
      obtain ⟨hr'_avl, hr'_ent, hr'_lo, hr'_hi, hs₂⟩ :=
        joinWith_spec (Q := Q) (sr := sr) isAVL_nil hr
      set r' := (joinWith Q sr .nil r).1
      set s₂ := (joinWith Q sr .nil r).2
      have hr'_pat : r'.pattern = Q ++ r.pattern := by
        simp [pattern, toPieces, hr'_ent]
      refine ⟨⟨hl, hr'_avl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hpat, List.append_assoc, List.take_append_of_le_length (by omega),
          ← hl_len, List.take_length]
      · rw [hpat, List.append_assoc, List.drop_append_of_le_length (by omega),
          ← hl_len, List.drop_length, List.nil_append, hr'_pat]
      · simp [hr'_ent]
      · simp only [height_node]; omega
      · simp only [height_node, height_nil] at hr'_hi ⊢; omega
      · simp only [height_node, height_nil] at hr'_lo hs₂ ⊢
        split_ifs at hs₂ <;> omega
    · set off := pos - l.totalLen
      have hoff0 : 0 < off := by omega
      have hoffQ : off < Q.length := by omega
      obtain ⟨hl'_avl, hl'_ent, hl'_lo, hl'_hi, hs₁⟩ :=
        joinWith_spec (Q := Q.take off)
          (sr := removeSuffixRange T sr Q.length (Q.length - off)) hl isAVL_nil
      obtain ⟨hr'_avl, hr'_ent, hr'_lo, hr'_hi, hs₂⟩ :=
        joinWith_spec (Q := Q.drop off)
          (sr := removePrefixRange T sr Q.length off) isAVL_nil hr
      set l' := (joinWith (Q.take off)
        (removeSuffixRange T sr Q.length (Q.length - off)) l .nil).1
      set s₁ := (joinWith (Q.take off)
        (removeSuffixRange T sr Q.length (Q.length - off)) l .nil).2
      set r' := (joinWith (Q.drop off)
        (removePrefixRange T sr Q.length off) .nil r).1
      set s₂ := (joinWith (Q.drop off)
        (removePrefixRange T sr Q.length off) .nil r).2
      have hl'_pat : l'.pattern = l.pattern ++ Q.take off := by
        simp [pattern, toPieces, hl'_ent]
      have hr'_pat : r'.pattern = Q.drop off ++ r.pattern := by
        simp [pattern, toPieces, hr'_ent]
      have hl'_len : l'.totalLen = pos := by
        rw [hl'_avl.totalLen_eq, hl'_pat, List.length_append, hl_len,
          List.length_take_of_le hoffQ.le]
        omega
      refine ⟨⟨hl'_avl, hr'_avl, hl'_len, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hpat, List.take_append_of_le_length (by rw [List.length_append, hl_len]; omega),
          List.take_append, List.take_of_length_le (by omega), hl_len, hl'_pat]
      · rw [hpat, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (by omega), List.nil_append, hl_len,
          List.drop_append_of_le_length hoffQ.le, hr'_pat]
      · simp only [↓reduceIte]
        refine ⟨l.toEntries, r.toEntries, Q, sr, off, hoff0, hoffQ, rfl, ?_, ?_⟩
        · simpa using hl'_ent
        · simpa using hr'_ent
      · simp only [height_node, height_nil] at hl'_hi ⊢; omega
      · simp only [height_node, height_nil] at hr'_hi ⊢; omega
      · simp only [height_node, height_nil] at hl'_lo hr'_lo hs₁ hs₂ ⊢
        split_ifs at hs₁ hs₂ <;> omega
    · obtain ⟨hl'_avl, hl'_ent, hl'_lo, hl'_hi, hs₁⟩ :=
        joinWith_spec (Q := Q) (sr := sr) hl isAVL_nil
      set l' := (joinWith Q sr l .nil).1
      set s₁ := (joinWith Q sr l .nil).2
      have hl'_pat : l'.pattern = l.pattern ++ Q := by
        simp [pattern, toPieces, hl'_ent]
      have hl'_len : l'.totalLen = pos := by
        rw [hl'_avl.totalLen_eq, hl'_pat, List.length_append, hl_len]
        omega
      refine ⟨⟨hl'_avl, hr, hl'_len, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hpat, List.take_append_of_le_length (by rw [List.length_append, hl_len]; omega),
          show pos = (l.pattern ++ Q).length by rw [List.length_append, hl_len]; omega,
          List.take_length, hl'_pat]
      · rw [hpat, List.drop_append_of_le_length (by rw [List.length_append, hl_len]; omega),
          show pos = (l.pattern ++ Q).length by rw [List.length_append, hl_len]; omega,
          List.drop_length, List.nil_append]
      · simp [hl'_ent]
      · simp only [height_node, height_nil] at hl'_hi ⊢; omega
      · simp only [height_node]; omega
      · simp only [height_node, height_nil] at hl'_lo hs₁ ⊢
        split_ifs at hs₁ <;> omega
    · have hposR : pos - l.totalLen - Q.length ≤ r.totalLen := by omega
      obtain ⟨hspecR, hr1h, hr2h, hs₁⟩ := ihr (pos - l.totalLen - Q.length) hr hposR
      obtain ⟨hr1_avl, hr2_avl, hr1_len, hr1_pat, hr2_pat, hr_split⟩ := hspecR
      set resR := splitAtCharRaw T r (pos - l.totalLen - Q.length)
      obtain ⟨hl'_avl, hl'_ent, hl'_lo, hl'_hi, hs₂⟩ :=
        joinWith_spec (Q := Q) (sr := sr) hl hr1_avl
      set l' := (joinWith Q sr l resR.left).1
      set s₂ := (joinWith Q sr l resR.left).2
      have htele : s₂ + resR.left.height ≤ l'.height + 2 := by
        split_ifs at hs₂ <;> omega
      have hl'_pat : l'.pattern = l.pattern ++ Q ++ resR.left.pattern := by
        simp [pattern, toPieces, hl'_ent, List.append_assoc]
      have hl'_len : l'.totalLen = pos := by
        rw [hl'_avl.totalLen_eq, hl'_pat, List.length_append, List.length_append, hl_len,
          ← hr1_avl.totalLen_eq, hr1_len]
        omega
      refine ⟨⟨hl'_avl, hr2_avl, hl'_len, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hpat, List.take_append,
          List.take_of_length_le (by rw [List.length_append, hl_len]; omega),
          List.length_append, hl_len, hl'_pat, hr1_pat]
        congr 2; omega
      · rw [hpat, List.drop_append,
          List.drop_eq_nil_of_le (by rw [List.length_append, hl_len]; omega),
          List.nil_append, List.length_append, hl_len, hr2_pat]
        congr 1; omega
      · cases hdid : resR.didSplitPiece
        · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hr_split ⊢
          simp only [toEntries_node, hl'_ent, hr_split, List.append_assoc, List.cons_append]
        · simp only [hdid, ↓reduceIte] at hr_split ⊢
          obtain ⟨L₀, R₀, Q₀, sr₀, off, h0, hoff, hrent, hleft, hright⟩ := hr_split
          refine ⟨l.toEntries ++ (Q, sr) :: L₀, R₀, Q₀, sr₀, off, h0, hoff, ?_, ?_, hright⟩
          · simp only [toEntries_node, hrent, List.append_assoc, List.cons_append]
          · simp only [hl'_ent, hleft, List.append_assoc, List.cons_append]
      · simp only [height_node]; omega
      · simp only [height_node]; omega
      · simp only [height_node]; omega

/-- **Persistent character-index split theorem (`O(log |P|)` tree steps)**:
for any AVL `PartTree` `t` and `pos ≤ t.totalLen`, `splitAtCharRaw T t pos` satisfies
`RawSplitSpec`, keeps both output heights `≤ t.height`, and runs in at most `5 * t.height + 1`
tree steps. -/
theorem splitAtCharRaw_spec [LinearOrder α] (T : List α) (t : PartTree α) (pos : ℕ)
    (havl : t.IsAVL) (hpos : pos ≤ t.totalLen) :
    let res := splitAtCharRaw T t pos
    RawSplitSpec T t pos res ∧
      res.left.height ≤ t.height ∧
      res.right.height ≤ t.height ∧
      res.treeSteps ≤ 5 * t.height + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := splitAtCharRaw_inv T t pos havl hpos
  exact ⟨h1, h2, h3, by omega⟩

/-- Piece-count bound for `splitAtCharRaw`: splitting at `pos` increases the total piece count
by at most `1` (`0` if `didSplitPiece = false`, `1` if `didSplitPiece = true`). -/
theorem splitAtCharRaw_numPieces_le [LinearOrder α] (T : List α) (t : PartTree α) (pos : ℕ)
    (havl : t.IsAVL) (hpos : pos ≤ t.totalLen) :
    (splitAtCharRaw T t pos).left.numPieces + (splitAtCharRaw T t pos).right.numPieces ≤
      t.numPieces + 1 := by
  obtain ⟨⟨hl, hr, _, _, _, hsplit⟩, _, _, _⟩ := splitAtCharRaw_spec T t pos havl hpos
  rw [hl.numPieces_eq, hr.numPieces_eq, havl.numPieces_eq]
  cases hdid : (splitAtCharRaw T t pos).didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hsplit
    rw [hsplit, List.length_append]
    omega
  · simp only [hdid, ↓reduceIte] at hsplit
    obtain ⟨L₀, R₀, Q, sr, off, _, _, ht, hL, hR⟩ := hsplit
    rw [ht, hL, hR]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `splitAtCharRaw` preserves `IsWeakRangePartition` on both halves. -/
theorem splitAtCharRaw_weak [LinearOrder α] {T P : List α} {t : PartTree α} {pos : ℕ}
    (havl : t.IsAVL) (hw : IsWeakRangePartition T P t.toEntries) (hpos : pos ≤ t.totalLen) :
    IsWeakRangePartition T (P.take pos) (splitAtCharRaw T t pos).left.toEntries ∧
      IsWeakRangePartition T (P.drop pos) (splitAtCharRaw T t pos).right.toEntries := by
  obtain ⟨⟨hl, hr, _, hLpat, hRpat, hsplit⟩, _, _, _⟩ := splitAtCharRaw_spec T t pos havl hpos
  have hPeq : t.pattern = P := hw.weak.flatten_eq
  rw [hPeq] at hLpat hRpat
  cases hdid : (splitAtCharRaw T t pos).didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hsplit
    constructor
    · refine ⟨{
        nonempty := fun Q hQ =>
          hw.weak.nonempty Q (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hQ)
        flatten_eq := hLpat
        occurs_or_single := fun Q hQ =>
          hw.weak.occurs_or_single Q
            (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hQ)
      }, fun e he => hw.ranges e (by rw [hsplit]; exact List.mem_append_left _ he)⟩
    · refine ⟨{
        nonempty := fun Q hQ =>
          hw.weak.nonempty Q (by rw [hsplit, List.map_append]; exact List.mem_append_right _ hQ)
        flatten_eq := hRpat
        occurs_or_single := fun Q hQ =>
          hw.weak.occurs_or_single Q
            (by rw [hsplit, List.map_append]; exact List.mem_append_right _ hQ)
      }, fun e he => hw.ranges e (by rw [hsplit]; exact List.mem_append_right _ he)⟩
  · simp only [hdid, ↓reduceIte] at hsplit
    obtain ⟨L₀, R₀, Q, sr, off, h0, hoff, ht, hL, hR⟩ := hsplit
    have hQmem : Q ∈ t.toEntries.map Prod.fst := by
      rw [ht]; simp
    have hQocc : Occurs Q T := by
      rcases hw.weak.occurs_or_single Q hQmem with hocc | ⟨hQ1, _⟩
      · exact hocc
      · omega
    have hsrQ : sr = suffixRange T Q := hw.ranges (Q, sr) (by rw [ht]; simp)
    have hQ₁_ne : Q.take off ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_take_of_le hoff.le, List.length_nil] at this; omega
    have hQ₂_ne : Q.drop off ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at this; omega
    have hsr₁ : removeSuffixRange T sr Q.length (Q.length - off) = suffixRange T (Q.take off) := by
      rw [hsrQ]
      have h := removeSuffixRange_eq T Q hQocc (k := Q.length - off) (by omega)
      have hsub : Q.length - (Q.length - off) = off := by omega
      rwa [hsub] at h
    have hsr₂ : removePrefixRange T sr Q.length off = suffixRange T (Q.drop off) := by
      rw [hsrQ]; exact removePrefixRange_eq T Q hQocc hoff
    constructor
    · refine ⟨{
        nonempty := fun X hX => by
          rw [hL] at hX
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hX
          rcases hX with hX | rfl
          · exact hw.weak.nonempty X (by rw [ht, List.map_append]; exact List.mem_append_left _ hX)
          · exact hQ₁_ne
        flatten_eq := hLpat
        occurs_or_single := fun X hX => by
          rw [hL] at hX
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hX
          rcases hX with hX | rfl
          · exact hw.weak.occurs_or_single X
              (by rw [ht, List.map_append]; exact List.mem_append_left _ hX)
          · exact Or.inl (hQocc.of_prefix (List.take_prefix off Q))
      }, fun e he => by
        rw [hL] at he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hw.ranges e (by rw [ht]; exact List.mem_append_left _ he)
        · exact hsr₁⟩
    · refine ⟨{
        nonempty := fun X hX => by
          rw [hR] at hX
          simp only [List.map_cons, List.mem_cons] at hX
          rcases hX with rfl | hX
          · exact hQ₂_ne
          · exact hw.weak.nonempty X
              (by rw [ht, List.map_append, List.map_cons]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ hX))
        flatten_eq := hRpat
        occurs_or_single := fun X hX => by
          rw [hR] at hX
          simp only [List.map_cons, List.mem_cons] at hX
          rcases hX with rfl | hX
          · exact Or.inl (hQocc.of_suffix hQ₂_ne (List.drop_suffix off Q))
          · exact hw.weak.occurs_or_single X
              (by rw [ht, List.map_append, List.map_cons]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ hX))
      }, fun e he => by
        rw [hR] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hsr₂
        · exact hw.ranges e (by rw [ht]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he))⟩

/-! ## Balanced Bulk Tree Construction (`O(n)` from a List of Entries) -/

/-- Build a balanced AVL `PartTree` from a list of entries in `O(n)` tree steps by midpoint
divide-and-conquer. -/
def ofEntries (xs : List (List α × (ℕ × ℕ))) : PartTree α :=
  if h0 : xs.length = 0 then
    .nil
  else
    let m := xs.length / 2
    have hm : m < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    let e := xs[m]
    mkNode e.1 e.2 (ofEntries (xs.take m)) (ofEntries (xs.drop (m + 1)))
termination_by xs.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- Exact height formula for `ofEntries`: `0` if empty, `Nat.log 2 xs.length + 1` otherwise. -/
private theorem ofEntries_spec_aux (xs : List (List α × (ℕ × ℕ))) :
    (ofEntries xs).IsAVL ∧
      (ofEntries xs).toEntries = xs ∧
      (ofEntries xs).height = if xs.length = 0 then 0 else Nat.log 2 xs.length + 1 := by
  fun_induction ofEntries xs with
  | case1 xs h0 =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    exact ⟨isAVL_nil, rfl, by simp⟩
  | case2 xs h0 m hm e ihl ihr =>
    obtain ⟨hl_avl, hl_ent, hl_h⟩ := ihl
    obtain ⟨hr_avl, hr_ent, hr_h⟩ := ihr
    have hlen_l : (xs.take m).length = m := List.length_take_of_le hm.le
    have hlen_r : (xs.drop (m + 1)).length = xs.length - m - 1 := by
      rw [List.length_drop]; omega
    rw [hlen_l] at hl_h
    rw [hlen_r] at hr_h
    have hbal1 :
        (ofEntries (xs.take m)).height ≤ (ofEntries (xs.drop (m + 1))).height + 1 := by
      rw [hl_h, hr_h]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0]; omega
      · rw [ite_eq_right hm0]
        by_cases hr0 : xs.length - m - 1 = 0
        · rw [ite_eq_left hr0]
          have hm1 : m = 1 := by omega
          rw [hm1]; decide
        · rw [ite_eq_right hr0]
          have hle_2r : m ≤ 2 * (xs.length - m - 1) := by omega
          have hlog := Nat.log_mono_right (b := 2) hle_2r
          have hlog2 : Nat.log 2 (2 * (xs.length - m - 1)) = Nat.log 2 (xs.length - m - 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (b := 2) (by decide) hr0]
          omega
    have hbal2 :
        (ofEntries (xs.drop (m + 1))).height ≤ (ofEntries (xs.take m)).height + 1 := by
      rw [hl_h, hr_h]
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0]
        have hr0 : xs.length - m - 1 = 0 := by omega
        rw [ite_eq_left hr0]
        omega
      · rw [ite_eq_right hm0]
        by_cases hr0 : xs.length - m - 1 = 0
        · rw [ite_eq_left hr0]; omega
        · rw [ite_eq_right hr0]
          have hle_rm : xs.length - m - 1 ≤ m := by omega
          have hlog := Nat.log_mono_right (b := 2) hle_rm
          omega
    have hmax_h :
        max (ofEntries (xs.take m)).height (ofEntries (xs.drop (m + 1))).height + 1 =
          Nat.log 2 xs.length + 1 := by
      rw [hl_h, hr_h]
      by_cases hm0 : m = 0
      · have hr0 : xs.length - m - 1 = 0 := by omega
        rw [ite_eq_left hm0, ite_eq_left hr0]
        have hx1 : xs.length = 1 := by omega
        rw [hx1]; decide
      · rw [ite_eq_right hm0]
        by_cases hr0 : xs.length - m - 1 = 0
        · rw [ite_eq_left hr0]
          have hx2 : xs.length = 2 := by omega
          have hm1 : m = 1 := by omega
          rw [hx2, hm1]; decide
        · rw [ite_eq_right hr0]
          have hle_rm : xs.length - m - 1 ≤ m := by omega
          have hlog_le : Nat.log 2 (xs.length - m - 1) ≤ Nat.log 2 m :=
            Nat.log_mono_right hle_rm
          have hlog_div : Nat.log 2 xs.length = Nat.log 2 m + 1 := by
            rw [Nat.log_eq_iff (Or.inr ⟨by decide, h0⟩)]
            have hmlog := (Nat.log_eq_iff (b := 2) (Or.inr ⟨by decide, hm0⟩)).mp rfl
            constructor
            · rw [Nat.pow_succ]; omega
            · rw [Nat.pow_succ]; omega
          omega
    refine ⟨isAVL_mkNode hl_avl hr_avl hbal1 hbal2, ?_, ?_⟩
    · simp only [toEntries_mkNode, hl_ent, hr_ent, e]
      have hsplit := List.take_append_drop m xs
      have hdrop : xs.drop m = xs[m] :: xs.drop (m + 1) := List.drop_eq_getElem_cons hm
      rw [← hdrop]
      exact hsplit
    · rw [height_mkNode, ite_eq_right h0]
      exact hmax_h

/-- `ofEntries` constructs an AVL `PartTree` representing `xs` with exact entries and height
`≤ Nat.log 2 xs.length + 1`. -/
theorem ofEntries_spec (xs : List (List α × (ℕ × ℕ))) :
    (ofEntries xs).IsAVL ∧
      (ofEntries xs).toEntries = xs ∧
      (ofEntries xs).height ≤ Nat.log 2 xs.length + 1 := by
  obtain ⟨h1, h2, h3⟩ := ofEntries_spec_aux xs
  exact ⟨h1, h2, by rw [h3]; split_ifs <;> omega⟩

end Basics

end PartTree

end Papers.arxiv_2506_11318

end
