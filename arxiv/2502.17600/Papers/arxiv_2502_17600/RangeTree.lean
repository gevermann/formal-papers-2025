module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional `b`-ary Range Trees (`arXiv:2502.17600`, Section 4, Lemma `lem:range-report`)

This module constructs and analyzes the static `d`-dimensional `b`-ary orthogonal range reporting
tree of Mehlhorn (1984) and Smid underlying **Lemma `lem:range-report`** (`main.tex:937-939`):

1. **Boxes and parameters**: `Box d`, `memBox`, `boxPoints`, `rrHeight d ε = max 1 ⌈d / ε⌉`, and
   `rrBranch n h = max 2 ⌈n^(1/h)⌉`, proving `n ≤ b^h` and `b^d ≤ 2^d * n^ε` for all `n ≥ 1`.
2. **Functional range tree `RTree d`**: Recursive `b`-ary partitioning along coordinates
   `c, c + 1, …, d - 1` without any general-position assumption (handling arbitrary coordinate ties
   via the strict-partial interval lemma: at most 2 nodes per level are strictly partial).
3. **Exact correctness, linear space, and `O_{d,ε}(n^ε + |B ∩ S|)` work**:
   - `RTree.report`: exact duplicate-free list of reported point IDs matching `memBox B`.
   - `RTree.flatWords_le`: total serialized node/auxiliary words `≤ 10 * (h + 2)^d * n`.
   - `RTree.visitCount_le`: total visited nodes `≤ (2 + 2 * b * h)^d ≤ (8 * h)^d * n^ε`.
4. **Append-only flat serialization (`FlatRR`, `serializeRTree`)**: Converts an `RTree d` into flat
   arrays `(nodes, aux)` with exact pointer invariants for the Real-RAM engine in `RangeReporting`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Axis-parallel boxes and height/branching parameters -/

/-- An axis-parallel closed rectangular box `∏ c, [(B c).1, (B c).2]` in `ℝ^d`. -/
abbrev Box (d : ℕ) := Fin d → ℝ × ℝ

/-- Point membership in an axis-parallel box `B`. -/
@[expose] def memBox {d : ℕ} (B : Box d) (p : Point d) : Prop :=
  ∀ c : Fin d, (B c).1 ≤ p c ∧ p c ≤ (B c).2

/-- The subset `B ∩ S` of points of `S` contained in the axis-parallel box `B`. -/
noncomputable def boxPoints {d : ℕ} (S : Finset (Point d)) (B : Box d) : Finset (Point d) := by
  classical
  exact S.filter fun p ↦ memBox B p

theorem mem_boxPoints {d : ℕ} {S : Finset (Point d)} {B : Box d} {p : Point d} :
    p ∈ boxPoints S B ↔ p ∈ S ∧ memBox B p := by
  classical
  simp [boxPoints]

/-- Constant tree height `h = max 1 ⌈d / ε⌉` depending only on `d` and `ε`. -/
@[expose] noncomputable def rrHeight (d : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((d : ℝ) / ε))

/-- Branching factor `b = max 2 ⌈n^(1 / h)⌉` for `n` points at height `h`. -/
@[expose] noncomputable def rrBranch (n h : ℕ) : ℕ :=
  max 2 (Nat.ceil ((n : ℝ) ^ (1 / (h : ℝ))))

theorem rrHeight_pos (d : ℕ) (ε : ℝ) : 1 ≤ rrHeight d ε :=
  le_max_left 1 _

theorem div_rrHeight_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (d : ℝ) / (rrHeight d ε : ℝ) ≤ ε := by
  have hh_pos : (0 : ℝ) < (rrHeight d ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (rrHeight_pos d ε)
  have hceil : (d : ℝ) / ε ≤ (rrHeight d ε : ℝ) := by
    calc (d : ℝ) / ε ≤ (Nat.ceil ((d : ℝ) / ε) : ℝ) := Nat.le_ceil _
      _ ≤ (rrHeight d ε : ℝ) := by exact_mod_cast le_max_right 1 _
  rw [div_le_iff₀ hh_pos]
  rw [div_le_iff₀ hε] at hceil
  linarith

theorem rrBranch_ge_two (n h : ℕ) : 2 ≤ rrBranch n h :=
  le_max_left 2 _

theorem rrBranch_zero {h : ℕ} (hh : 1 ≤ h) : rrBranch 0 h = 2 := by
  have hinv : ((h : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  simp [rrBranch, Real.zero_rpow hinv]

theorem le_rrBranch_pow {n h : ℕ} (hh : 1 ≤ h) :
    n ≤ (rrBranch n h) ^ h := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ge : (n : ℝ) ^ (1 / (h : ℝ)) ≤ (rrBranch n h : ℝ) := by
      calc (n : ℝ) ^ (1 / (h : ℝ))
          ≤ (Nat.ceil ((n : ℝ) ^ (1 / (h : ℝ))) : ℝ) := Nat.le_ceil _
        _ ≤ (rrBranch n h : ℝ) := by
            dsimp only [rrBranch]
            exact_mod_cast le_max_right 2 (Nat.ceil ((n : ℝ) ^ (1 / (h : ℝ))))
    have hpow : ((n : ℝ) ^ (1 / (h : ℝ))) ^ h ≤ ((rrBranch n h : ℝ)) ^ h :=
      pow_le_pow_left₀ (by positivity) hb_ge h
    have heq : ((n : ℝ) ^ (1 / (h : ℝ))) ^ h = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), one_div_mul_cancel hh_ne,
        Real.rpow_one]
    rw [heq] at hpow
    exact_mod_cast hpow

theorem rrBranch_pow_le {d n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) :
    ((rrBranch n (rrHeight d ε) : ℝ) ^ d) ≤ (2 : ℝ) ^ d * (n : ℝ) ^ ε := by
  set h := rrHeight d ε
  have hh_pos : (0 : ℝ) < (h : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (rrHeight_pos d ε)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) ^ (1 / (h : ℝ))
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
  have hb_le : (rrBranch n h : ℝ) ≤ 2 * x := by
    dsimp only [rrBranch]
    rw [Nat.cast_max, Nat.cast_ofNat]
    apply max_le
    · linarith
    · have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
  calc ((rrBranch n h : ℝ) ^ d)
      ≤ (2 * x) ^ d := pow_le_pow_left₀ (by positivity) hb_le d
    _ = (2 : ℝ) ^ d * x ^ d := mul_pow 2 x d
    _ = (2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / (h : ℝ)) := by
        congr 1
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ d * (n : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (div_rrHeight_le hε)

/-! ### Part 2: Chunk splitting for sorted point lists -/

/-- Split a list into non-empty contiguous chunks of size at most `cs` (`cs > 0`). -/
private def splitChunks {α : Type*} (cs : ℕ) (hcs : 0 < cs) : List α → List (List α)
  | [] => []
  | a :: rest =>
    (a :: rest).take cs :: splitChunks cs hcs ((a :: rest).drop cs)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem splitChunks_flatten {α : Type*} (cs : ℕ) (hcs : 0 < cs) (xs : List α) :
    (splitChunks cs hcs xs).flatten = xs := by
  induction xs using splitChunks.induct cs hcs with
  | case1 => simp [splitChunks]
  | case2 a rest ih =>
    rw [splitChunks, List.flatten_cons, ih, List.take_append_drop]

private theorem splitChunks_nonempty_mem {α : Type*} (cs : ℕ) (hcs : 0 < cs) (xs : List α) :
    ∀ ch ∈ splitChunks cs hcs xs, ch ≠ [] ∧ ch.length ≤ cs := by
  induction xs using splitChunks.induct cs hcs with
  | case1 => intro ch hch; simp [splitChunks] at hch
  | case2 a rest ih =>
    intro ch hch
    rw [splitChunks, List.mem_cons] at hch
    rcases hch with rfl | hmem
    · refine ⟨?_, List.length_take_le _ _⟩
      intro hemp
      have hlen := congrArg List.length hemp
      simp only [List.length_take, List.length_cons, List.length_nil] at hlen
      omega
    · exact ih ch hmem

private theorem splitChunks_length_le {α : Type*} (cs : ℕ) (hcs : 0 < cs) (xs : List α) (b : ℕ)
    (hlen : xs.length ≤ b * cs) :
    (splitChunks cs hcs xs).length ≤ b := by
  induction b generalizing xs with
  | zero =>
    have hemp : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hemp; simp [splitChunks]
  | succ b' ih =>
    cases xs with
    | nil => simp [splitChunks]
    | cons a rest =>
      rw [splitChunks, List.length_cons]
      have hdrop : ((a :: rest).drop cs).length ≤ b' * cs := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢
        have : (b' + 1) * cs = b' * cs + cs := by ring
        omega
      exact Nat.succ_le_succ (ih _ hdrop)

private theorem splitChunks_nonempty_of_ne_nil {α : Type*} (cs : ℕ) (hcs : 0 < cs) {xs : List α}
    (hne : xs ≠ []) : splitChunks cs hcs xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest => simp [splitChunks]

/-- If `xs` is pairwise ordered by `R`, then `splitChunks` preserves `R` both within each chunk and
between every element of an earlier chunk and every element of a later chunk. -/
private theorem splitChunks_pairwise {α : Type*} {R : α → α → Prop} (cs : ℕ) (hcs : 0 < cs)
    {xs : List α} (hpw : xs.Pairwise R) :
    (∀ ch ∈ splitChunks cs hcs xs, ch.Pairwise R) ∧
    (splitChunks cs hcs xs).Pairwise (fun c₁ c₂ ↦ ∀ x ∈ c₁, ∀ y ∈ c₂, R x y) := by
  have hflat := splitChunks_flatten cs hcs xs
  rw [← hflat, List.pairwise_flatten] at hpw
  exact hpw

/-! ### Part 3: Multi-dimensional `b`-ary range tree `RTree d` -/

/-- A node of a `d`-dimensional `b`-ary orthogonal range tree.
At coordinate `c < d`:
- `mn`, `mx` are the minimum and maximum `c`-th coordinates of all points in `pts`.
- `children` partitions `pts` in sorted `c`-th coordinate order.
- When `c + 1 < d`, `assoc? = some ta` is the `(c + 1)`-dimensional range tree on `pts`.
- When `c + 1 = d`, `assoc? = none` and `ids = pts.map Prod.snd`. -/
inductive RTree (d : ℕ) where
  | node (coord : ℕ) (mn mx : ℝ) (pts : List (Point d × ℕ))
      (children : List (RTree d)) (assoc? : Option (RTree d))

/-- Coordinate axis indexed by an `RTree d` node. -/
@[expose] def RTree.coord {d : ℕ} : RTree d → ℕ
  | .node c _ _ _ _ _ => c

/-- Minimum coordinate value stored in an `RTree d` node. -/
@[expose] def RTree.mn {d : ℕ} : RTree d → ℝ
  | .node _ mn _ _ _ _ => mn

/-- Maximum coordinate value stored in an `RTree d` node. -/
@[expose] def RTree.mx {d : ℕ} : RTree d → ℝ
  | .node _ _ mx _ _ _ => mx

/-- Point-index pairs stored in an `RTree d` node. -/
@[expose] def RTree.pts {d : ℕ} : RTree d → List (Point d × ℕ)
  | .node _ _ _ pts _ _ => pts

/-- Child subtrees of an `RTree d` node. -/
@[expose] def RTree.children {d : ℕ} : RTree d → List (RTree d)
  | .node _ _ _ _ ch _ => ch

/-- Associated next-coordinate range tree of an `RTree d` node, if any. -/
@[expose] def RTree.assoc? {d : ℕ} : RTree d → Option (RTree d)
  | .node _ _ _ _ _ a => a

/-- Structural induction principle for the nested inductive type `RTree d`. -/
theorem RTree.ind {d : ℕ} {P : RTree d → Prop}
    (node : ∀ c mn mx pts ch assoc?,
      (∀ u ∈ ch, P u) → (∀ ta, assoc? = some ta → P ta) →
      P (.node c mn mx pts ch assoc?)) : ∀ t : RTree d, P t
  | .node c mn mx pts ch assoc? =>
    node c mn mx pts ch assoc?
      (fun u hu ↦
        have : sizeOf u < sizeOf (RTree.node c mn mx pts ch assoc?) := by
          have := List.sizeOf_lt_of_mem hu
          simp only [RTree.node.sizeOf_spec]
          omega
        RTree.ind node u)
      (fun ta hta ↦ by
        subst hta
        have : sizeOf ta < sizeOf (RTree.node c mn mx pts ch (some ta)) := by
          simp only [RTree.node.sizeOf_spec, Option.some.sizeOf_spec]
          omega
        exact RTree.ind node ta)
termination_by t => sizeOf t

/-- Minimum of coordinate `c` over a non-empty list of `(Point d × ℕ)` (returns `0` on `[]`). -/
private def listMinCoord {d : ℕ} (c : Fin d) : List (Point d × ℕ) → ℝ
  | [] => 0
  | [(p, _)] => p c
  | (p, _) :: b :: rest => min (p c) (listMinCoord c (b :: rest))

/-- Maximum of coordinate `c` over a non-empty list of `(Point d × ℕ)` (returns `0` on `[]`). -/
private def listMaxCoord {d : ℕ} (c : Fin d) : List (Point d × ℕ) → ℝ
  | [] => 0
  | [(p, _)] => p c
  | (p, _) :: b :: rest => max (p c) (listMaxCoord c (b :: rest))

private theorem listMinCoord_le {d : ℕ} (c : Fin d) {ps : List (Point d × ℕ)} {x : Point d × ℕ}
    (hx : x ∈ ps) : listMinCoord c ps ≤ x.1 c := by
  induction ps with
  | nil => simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; exact le_rfl
    | cons b rest' =>
      rw [listMinCoord]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hmem)

private theorem le_listMaxCoord {d : ℕ} (c : Fin d) {ps : List (Point d × ℕ)} {x : Point d × ℕ}
    (hx : x ∈ ps) : x.1 c ≤ listMaxCoord c ps := by
  induction ps with
  | nil => simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; exact le_rfl
    | cons b rest' =>
      rw [listMaxCoord]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

private theorem listMinCoord_mem {d : ℕ} (c : Fin d) {ps : List (Point d × ℕ)} (hne : ps ≠ []) :
    ∃ x ∈ ps, x.1 c = listMinCoord c ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b rest' =>
      rcases ih (by simp) with ⟨y, hy, hyEq⟩
      rw [listMinCoord]
      rcases le_total (a.1 c) (listMinCoord c (b :: rest')) with hle | hle
      · exact ⟨a, by simp, (min_eq_left hle).symm⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, by rw [min_eq_right hle, hyEq]⟩

private theorem listMaxCoord_mem {d : ℕ} (c : Fin d) {ps : List (Point d × ℕ)} (hne : ps ≠ []) :
    ∃ x ∈ ps, x.1 c = listMaxCoord c ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b rest' =>
      rcases ih (by simp) with ⟨y, hy, hyEq⟩
      rw [listMaxCoord]
      rcases le_total (a.1 c) (listMaxCoord c (b :: rest')) with hle | hle
      · exact ⟨y, List.mem_cons_of_mem _ hy, by rw [max_eq_right hle, hyEq]⟩
      · exact ⟨a, by simp, (max_eq_left hle).symm⟩

/-- Sort a list of `(Point d × ℕ)` by non-decreasing `c`-th coordinate. -/
private noncomputable def sortByCoord {d : ℕ} (c : Fin d) (ps : List (Point d × ℕ)) :
    List (Point d × ℕ) := by
  classical
  exact ps.mergeSort fun a b ↦ decide (a.1 c ≤ b.1 c)

private theorem sortByCoord_perm {d : ℕ} (c : Fin d) (ps : List (Point d × ℕ)) :
    (sortByCoord c ps).Perm ps := by
  classical
  exact List.mergeSort_perm ps _

private theorem sortByCoord_pairwise {d : ℕ} (c : Fin d) (ps : List (Point d × ℕ)) :
    (sortByCoord c ps).Pairwise fun a b ↦ a.1 c ≤ b.1 c := by
  classical
  have hpw : (sortByCoord c ps).Pairwise (fun a b ↦ decide (a.1 c ≤ b.1 c) = true) :=
    List.pairwise_mergeSort (le := fun a b ↦ decide (a.1 c ≤ b.1 c))
      (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by
        rcases le_total (a.1 c) (b.1 c) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      ps
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-- Build a 1D `b`-ary tree of height `ht` along coordinate `c` from an already-sorted list `ps`,
attaching `mkAssoc ch` at every node. -/
private noncomputable def build1D {d : ℕ} (b : ℕ) (hb : 0 < b) (c : Fin d)
    (mkAssoc : List (Point d × ℕ) → Option (RTree d)) :
    ℕ → List (Point d × ℕ) → RTree d
  | 0, ps =>
    .node c.val (listMinCoord c ps) (listMaxCoord c ps) ps [] (mkAssoc ps)
  | ht + 1, ps =>
    let chunks := splitChunks (b ^ ht) (pow_pos hb ht) ps
    let chTrees := chunks.map (build1D b hb c mkAssoc ht)
    .node c.val (listMinCoord c ps) (listMaxCoord c ps) ps chTrees (mkAssoc ps)

/-- Build a multi-dimensional `b`-ary range tree covering coordinates `c, c + 1, …, d - 1`
(indexed by `rem = d - c ≥ 1`) with uniform per-dimension height `h`. -/
noncomputable def buildRTree {d : ℕ} (b h : ℕ) (hb : 0 < b) :
    (rem : ℕ) → (hrem : 1 ≤ rem) → (hle : rem ≤ d) → List (Point d × ℕ) → RTree d
  | 1, _, hle, ps =>
    let c : Fin d := ⟨d - 1, by omega⟩
    build1D b hb c (fun _ ↦ none) h (sortByCoord c ps)
  | rem' + 2, _, hle, ps =>
    let c : Fin d := ⟨d - (rem' + 2), by omega⟩
    let mkAssoc : List (Point d × ℕ) → Option (RTree d) :=
      fun sub ↦ some (buildRTree b h hb (rem' + 1) (by omega) (by omega) sub)
    build1D b hb c mkAssoc h (sortByCoord c ps)

/-! ### Part 4: Structural well-formedness, reporting semantics, and work/space bounds -/

/-- Check if a point `p` satisfies `B` on coordinates `k, k + 1, …, d - 1`. -/
@[expose] def memBoxFrom {d : ℕ} (B : Box d) (k : ℕ) (p : Point d) : Prop :=
  ∀ c : Fin d, k ≤ c.val → (B c).1 ≤ p c ∧ p c ≤ (B c).2

theorem memBoxFrom_zero {d : ℕ} {B : Box d} {p : Point d} :
    memBoxFrom B 0 p ↔ memBox B p := by
  simp [memBoxFrom, memBox]

/-- Structural invariant for an `RTree d` node at coordinate `c = d - rem` and 1D height `ht`. -/
def RTreeWF {d : ℕ} (b h : ℕ) : (rem : ℕ) → (ht : ℕ) → RTree d → Prop
  | 0, _, _ => False
  | rem' + 1, ht, .node c mn mx pts ch assoc? =>
    ∃ (hle : rem' + 1 ≤ d) (hceq : c = d - (rem' + 1)),
    pts ≠ [] ∧ pts.length ≤ b ^ ht ∧
    (∀ x ∈ pts, mn ≤ x.1 ⟨c, by omega⟩ ∧ x.1 ⟨c, by omega⟩ ≤ mx) ∧
    (∃ x ∈ pts, x.1 ⟨c, by omega⟩ = mn) ∧
    (∃ x ∈ pts, x.1 ⟨c, by omega⟩ = mx) ∧
    (match rem' with
     | 0 => assoc? = none
     | rem'' + 1 => ∃ ta, assoc? = some ta ∧ ta.pts.Perm pts ∧ RTreeWF b h (rem'' + 1) h ta) ∧
    (match ht with
     | 0 => ch = []
     | ht' + 1 =>
       ch.length ≤ b ∧
       (ch.map RTree.pts).flatten = pts ∧
       (∀ t ∈ ch, RTreeWF b h (rem' + 1) ht' t) ∧
       ch.Pairwise fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn)

theorem RTreeWF_zero {d : ℕ} (b h ht : ℕ) (t : RTree d) :
    RTreeWF b h 0 ht t ↔ False := by
  rw [RTreeWF]

theorem RTreeWF_succ_node {d : ℕ} (b h rem' ht c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    RTreeWF b h (rem' + 1) ht (.node c mn mx pts ch assoc?) ↔
      ∃ (hle : rem' + 1 ≤ d) (hceq : c = d - (rem' + 1)),
      pts ≠ [] ∧ pts.length ≤ b ^ ht ∧
      (∀ x ∈ pts, mn ≤ x.1 ⟨c, by omega⟩ ∧ x.1 ⟨c, by omega⟩ ≤ mx) ∧
      (∃ x ∈ pts, x.1 ⟨c, by omega⟩ = mn) ∧
      (∃ x ∈ pts, x.1 ⟨c, by omega⟩ = mx) ∧
      (match rem' with
       | 0 => assoc? = none
       | rem'' + 1 => ∃ ta, assoc? = some ta ∧ ta.pts.Perm pts ∧ RTreeWF b h (rem'' + 1) h ta) ∧
      (match ht with
       | 0 => ch = []
       | ht' + 1 =>
         ch.length ≤ b ∧
         (ch.map RTree.pts).flatten = pts ∧
         (∀ t ∈ ch, RTreeWF b h (rem' + 1) ht' t) ∧
         ch.Pairwise fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn) := by
  cases ht <;> (rw [RTreeWF]; exact Iff.rfl)

/-- Exact list of point IDs reported by a query box `B` on `t` (matching DFS order). -/
noncomputable def RTree.report {d : ℕ} (B : Box d) : RTree d → List ℕ
  | .node c mn mx pts ch assoc? =>
    if hc : c < d then
      let lo := (B ⟨c, hc⟩).1
      let hi := (B ⟨c, hc⟩).2
      if mx < lo ∨ hi < mn then []
      else if lo ≤ mn ∧ mx ≤ hi then
        match assoc? with
        | none => pts.map Prod.snd
        | some ta => ta.report B
      else
        ch.flatMap (RTree.report B)
    else []

theorem RTree.report_node {d : ℕ} (B : Box d) (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    (RTree.node c mn mx pts ch assoc?).report B =
      if hc : c < d then
        let lo := (B ⟨c, hc⟩).1
        let hi := (B ⟨c, hc⟩).2
        if mx < lo ∨ hi < mn then []
        else if lo ≤ mn ∧ mx ≤ hi then
          match assoc? with
          | none => pts.map Prod.snd
          | some ta => ta.report B
        else
          ch.flatMap (RTree.report B)
      else [] := by
  rw [RTree.report.eq_def]
  rfl

/-- Exact number of nodes visited (popped as kind-0 frames) during a query on `t`. -/
noncomputable def RTree.visitCount {d : ℕ} (B : Box d) : RTree d → ℕ
  | .node c mn mx _ ch assoc? =>
    if hc : c < d then
      let lo := (B ⟨c, hc⟩).1
      let hi := (B ⟨c, hc⟩).2
      if mx < lo ∨ hi < mn then 1
      else if lo ≤ mn ∧ mx ≤ hi then
        match assoc? with
        | none => 1
        | some ta => 1 + ta.visitCount B
      else
        1 + (ch.map (RTree.visitCount B)).sum
    else 1

theorem RTree.visitCount_node {d : ℕ} (B : Box d) (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    (RTree.node c mn mx pts ch assoc?).visitCount B =
      if hc : c < d then
        let lo := (B ⟨c, hc⟩).1
        let hi := (B ⟨c, hc⟩).2
        if mx < lo ∨ hi < mn then 1
        else if lo ≤ mn ∧ mx ≤ hi then
          match assoc? with
          | none => 1
          | some ta => 1 + ta.visitCount B
        else
          1 + (ch.map (RTree.visitCount B)).sum
      else 1 := by
  rw [RTree.visitCount.eq_def]
  rfl

/-- Exact number of outer `while`-loop iterations of the 3-kind stack machine on `t`.
- Disjoint node: 1 (kind 0).
- Contained last-dim node: 1 (kind 0) + (pts.length + 1) (kind 1 steps including final `rem = 0`).
- Contained non-last-dim node: 1 (kind 0) + `ta.iterCount B`.
- Partial node: 1 (kind 0) + (ch.length + 1) (kind 2 steps) + `∑_{u ∈ ch} u.iterCount B`. -/
noncomputable def RTree.iterCount {d : ℕ} (B : Box d) : RTree d → ℕ
  | .node c mn mx pts ch assoc? =>
    if hc : c < d then
      let lo := (B ⟨c, hc⟩).1
      let hi := (B ⟨c, hc⟩).2
      if mx < lo ∨ hi < mn then 1
      else if lo ≤ mn ∧ mx ≤ hi then
        match assoc? with
        | none => 2 + pts.length
        | some ta => 1 + ta.iterCount B
      else
        2 + ch.length + (ch.map (RTree.iterCount B)).sum
    else 1

theorem RTree.iterCount_node {d : ℕ} (B : Box d) (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    (RTree.node c mn mx pts ch assoc?).iterCount B =
      if hc : c < d then
        let lo := (B ⟨c, hc⟩).1
        let hi := (B ⟨c, hc⟩).2
        if mx < lo ∨ hi < mn then 1
        else if lo ≤ mn ∧ mx ≤ hi then
          match assoc? with
          | none => 2 + pts.length
          | some ta => 1 + ta.iterCount B
        else
          2 + ch.length + (ch.map (RTree.iterCount B)).sum
      else 1 := by
  rw [RTree.iterCount.eq_def]
  rfl

/-- `iterCount + 1` is bounded by `4 * visitCount + (report B).length`. -/
theorem RTree.iterCount_add_one_le {d : ℕ} (B : Box d) (t : RTree d) :
    t.iterCount B + 1 ≤ 4 * t.visitCount B + (t.report B).length := by
  induction t using RTree.ind with
  | node c mn mx pts ch assoc? ihCh ihA =>
    rw [RTree.iterCount_node, RTree.visitCount_node, RTree.report_node]
    by_cases hc : c < d
    · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc]
      dsimp only
      split_ifs with hdisj hcont
      · omega
      · cases assoc? with
        | none => simp only [List.length_map]; omega
        | some ta =>
          have hta := ihA ta rfl
          dsimp only; omega
      · have hsum : ∀ L : List (RTree d),
            (∀ u ∈ L, u.iterCount B + 1 ≤ 4 * u.visitCount B + (u.report B).length) →
            L.length + (L.map (RTree.iterCount B)).sum ≤
              4 * (L.map (RTree.visitCount B)).sum + (L.flatMap (RTree.report B)).length := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons u rest ihR =>
            intro hL
            have hu := hL u (by simp)
            have hr := ihR (fun x hx ↦ hL x (by simp [hx]))
            simp only [List.length_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
              List.length_append]
            omega
        have := hsum ch ihCh
        omega
    · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc]; simp

/-- `iterCount` is bounded by `4 * visitCount + (report B).length`. -/
theorem RTree.iterCount_le {d : ℕ} (B : Box d) (t : RTree d) :
    t.iterCount B ≤ 4 * t.visitCount B + (t.report B).length := by
  have := t.iterCount_add_one_le B; omega

/-- Total number of `RTree` nodes in `t`. -/
def RTree.nodeCount {d : ℕ} : RTree d → ℕ
  | .node _ _ _ _ ch assoc? =>
    1 + (match assoc? with | none => 0 | some ta => ta.nodeCount) +
      (ch.map RTree.nodeCount).sum

theorem RTree.nodeCount_node {d : ℕ} (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    (RTree.node c mn mx pts ch assoc?).nodeCount =
      1 + (match assoc? with | none => 0 | some ta => ta.nodeCount) +
        (ch.map RTree.nodeCount).sum := by
  rw [RTree.nodeCount.eq_def]
  rfl

/-- Total number of auxiliary `ℕ` words (child pointers + last-dim ID slices) in `t`. -/
def RTree.auxWords {d : ℕ} : RTree d → ℕ
  | .node _ _ _ pts ch assoc? =>
    ch.length + (match assoc? with | none => pts.length | some ta => ta.auxWords) +
      (ch.map RTree.auxWords).sum

theorem RTree.auxWords_node {d : ℕ} (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    (RTree.node c mn mx pts ch assoc?).auxWords =
      ch.length + (match assoc? with | none => pts.length | some ta => ta.auxWords) +
        (ch.map RTree.auxWords).sum := by
  rw [RTree.auxWords.eq_def]
  rfl

/-- Total Real-RAM words (`8 * nodeCount + auxWords`) required by `t`. -/
@[expose] def RTree.totalWords {d : ℕ} (t : RTree d) : ℕ :=
  8 * t.nodeCount + t.auxWords

theorem RTree.totalWords_eq {d : ℕ} (t : RTree d) :
    t.totalWords = 8 * t.nodeCount + t.auxWords := rfl

/-- Helper: `build1D` produces a well-formed `RTree d`. -/
private theorem build1D_wf {d : ℕ} {b h rem' : ℕ} (hb : 0 < b) (hle : rem' + 1 ≤ d)
    {mkAssoc : List (Point d × ℕ) → Option (RTree d)}
    (hmk : ∀ ps : List (Point d × ℕ), ps ≠ [] → ps.length ≤ b ^ h →
      match rem' with
      | 0 => mkAssoc ps = none
      | rem'' + 1 =>
          ∃ ta, mkAssoc ps = some ta ∧ ta.pts.Perm ps ∧ RTreeWF b h (rem'' + 1) h ta) :
    ∀ (ht : ℕ) (ps : List (Point d × ℕ)),
      ht ≤ h → ps ≠ [] → ps.length ≤ b ^ ht →
      ps.Pairwise (fun x y ↦ x.1 ⟨d - (rem' + 1), by omega⟩ ≤ y.1 ⟨d - (rem' + 1), by omega⟩) →
      RTreeWF b h (rem' + 1) ht (build1D b hb ⟨d - (rem' + 1), by omega⟩ mkAssoc ht ps) := by
  intro ht
  induction ht with
  | zero =>
    intro ps _ hne hlen _
    dsimp only [build1D]
    rw [RTreeWF_succ_node]
    have hpow_le : b ^ 0 ≤ b ^ h := Nat.pow_le_pow_right hb (Nat.zero_le h)
    refine ⟨hle, rfl, hne, hlen,
      fun x hx ↦ ⟨listMinCoord_le _ hx, le_listMaxCoord _ hx⟩,
      listMinCoord_mem _ hne, listMaxCoord_mem _ hne,
      by cases rem' <;> exact hmk ps hne (le_trans hlen hpow_le), rfl⟩
  | succ ht' ih =>
    intro ps hht hne hlen hpw
    dsimp only [build1D]
    rw [RTreeWF_succ_node]
    have hcs_pos : 0 < b ^ ht' := pow_pos hb ht'
    set chunks := splitChunks (b ^ ht') hcs_pos ps
    have hflat : chunks.flatten = ps := splitChunks_flatten (b ^ ht') hcs_pos ps
    have hch_ne_len := splitChunks_nonempty_mem (b ^ ht') hcs_pos ps
    have hch_pw := splitChunks_pairwise (b ^ ht') hcs_pos hpw
    have hpow_eq : b ^ (ht' + 1) = b * b ^ ht' := by rw [pow_succ, mul_comm]
    have hch_len : chunks.length ≤ b := splitChunks_length_le _ hcs_pos ps b (hpow_eq ▸ hlen)
    have hpow_le : b ^ (ht' + 1) ≤ b ^ h := Nat.pow_le_pow_right hb hht
    have hpts_map :
        (chunks.map (build1D b hb ⟨d - (rem' + 1), by omega⟩ mkAssoc ht')).map RTree.pts =
          chunks := by
      rw [List.map_map]
      have hpts_id : ∀ ch, (build1D b hb ⟨d - (rem' + 1), by omega⟩ mkAssoc ht' ch).pts = ch := by
        intro ch; cases ht' <;> rfl
      simp [Function.comp_def, hpts_id]
    refine ⟨hle, rfl, hne, hlen,
      fun x hx ↦ ⟨listMinCoord_le _ hx, le_listMaxCoord _ hx⟩,
      listMinCoord_mem _ hne, listMaxCoord_mem _ hne,
      by cases rem' <;> exact hmk ps hne (le_trans hlen hpow_le),
      by simpa using hch_len, by rw [hpts_map, hflat], ?_, ?_⟩
    · intro t ht_mem
      rcases List.mem_map.mp ht_mem with ⟨ch, hch, rfl⟩
      exact ih ch (by omega) (hch_ne_len ch hch).1 (hch_ne_len ch hch).2 (hch_pw.1 ch hch)
    · rw [List.pairwise_map]
      refine hch_pw.2.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hrel ↦ ?_
      have hmx_eq : (build1D b hb ⟨d - (rem' + 1), by omega⟩ mkAssoc ht' c₁).mx =
          listMaxCoord ⟨d - (rem' + 1), by omega⟩ c₁ := by cases ht' <;> rfl
      have hmn_eq : (build1D b hb ⟨d - (rem' + 1), by omega⟩ mkAssoc ht' c₂).mn =
          listMinCoord ⟨d - (rem' + 1), by omega⟩ c₂ := by cases ht' <;> rfl
      rw [hmx_eq, hmn_eq]
      rcases listMaxCoord_mem ⟨d - (rem' + 1), by omega⟩ (hch_ne_len c₁ hc₁).1 with ⟨x, hx, hxEq⟩
      rcases listMinCoord_mem ⟨d - (rem' + 1), by omega⟩ (hch_ne_len c₂ hc₂).1 with ⟨y, hy, hyEq⟩
      rw [← hxEq, ← hyEq]
      exact hrel x hx y hy

/-- `buildRTree` satisfies `RTreeWF` and preserves `pts` up to permutation. -/
theorem buildRTree_wf {d : ℕ} {b h : ℕ} (hb : 0 < b) :
    ∀ (rem : ℕ) (hrem : 1 ≤ rem) (hle : rem ≤ d) (ps : List (Point d × ℕ)),
      ps ≠ [] → ps.length ≤ b ^ h →
      (buildRTree b h hb rem hrem hle ps).pts.Perm ps ∧
      RTreeWF b h rem h (buildRTree b h hb rem hrem hle ps) := by
  intro rem
  induction rem with
  | zero => intro hrem; omega
  | succ rem' ih =>
    cases rem' with
    | zero =>
      intro hrem hle ps hne hlen
      dsimp only [buildRTree]
      set c : Fin d := ⟨d - 1, by omega⟩
      have hperm := sortByCoord_perm c ps
      have hne' : sortByCoord c ps ≠ [] := fun h0 ↦
        hne (List.eq_nil_of_length_eq_zero (by rw [← hperm.length_eq, h0]; rfl))
      have hlen' : (sortByCoord c ps).length ≤ b ^ h := by rwa [hperm.length_eq]
      have hpts_eq : (build1D b hb c (fun _ ↦ none) h (sortByCoord c ps)).pts =
          sortByCoord c ps := by cases h <;> rfl
      refine ⟨by rw [hpts_eq]; exact hperm,
        build1D_wf (rem' := 0) hb hle (fun _ _ _ ↦ rfl) h _ le_rfl hne' hlen'
          (sortByCoord_pairwise c ps)⟩
    | succ rem'' =>
      intro hrem hle ps hne hlen
      dsimp only [buildRTree]
      set c : Fin d := ⟨d - (rem'' + 2), by omega⟩
      have hperm := sortByCoord_perm c ps
      have hne' : sortByCoord c ps ≠ [] := fun h0 ↦
        hne (List.eq_nil_of_length_eq_zero (by rw [← hperm.length_eq, h0]; rfl))
      have hlen' : (sortByCoord c ps).length ≤ b ^ h := by rwa [hperm.length_eq]
      have hpts_eq :
          (build1D b hb c
            (fun sub ↦ some (buildRTree b h hb (rem'' + 1) (by omega) (by omega) sub))
            h (sortByCoord c ps)).pts = sortByCoord c ps := by cases h <;> rfl
      refine ⟨by rw [hpts_eq]; exact hperm,
        build1D_wf (rem' := rem'' + 1) hb hle ?_ h _ le_rfl hne' hlen'
          (sortByCoord_pairwise c ps)⟩
      intro sub hsub_ne hsub_len
      rcases ih (by omega) (by omega) sub hsub_ne hsub_len with ⟨hsub_perm, hsub_wf⟩
      exact ⟨_, rfl, hsub_perm, hsub_wf⟩

/-! ### Part 5: Exactness of `RTree.report` -/

/-- `RTree.report B t` is an exact permutation of `(t.pts.filter (memBoxFrom B (d - rem))).map snd`.
-/
theorem RTree.report_perm {d : ℕ} {b h : ℕ} (B : Box d) :
    ∀ {rem ht : ℕ} {t : RTree d}, RTreeWF b h rem ht t →
      (t.report B).Perm
        ((t.pts.filter fun x ↦ by
            classical exact decide (memBoxFrom B (d - rem) x.1)).map Prod.snd) := by
  classical
  intro rem
  induction rem with
  | zero => intro _ t hwf; rw [RTreeWF_zero] at hwf; exact False.elim hwf
  | succ rem' ihRem =>
    intro ht
    induction ht using Nat.strong_induction_on with
    | _ ht ihHt =>
      intro t hwf
      cases t with
      | node c mn mx pts ch assoc? =>
        rw [RTreeWF_succ_node] at hwf
        rcases hwf with ⟨hle, rfl, hne, hlen, hbounds, ⟨xmin, hxmin, hxminEq⟩,
          ⟨xmax, hxmax, hxmaxEq⟩, hassoc, hch_spec⟩
        have hc : d - (rem' + 1) < d := by omega
        rw [RTree.report_node, dite_eq_left hc]
        dsimp only
        set cFin : Fin d := ⟨d - (rem' + 1), hc⟩
        dsimp only [RTree.pts]
        split_ifs with hdisj hcont
        · have hfilt : ∀ x ∈ pts, ¬ memBoxFrom B (d - (rem' + 1)) x.1 := by
            intro x hx hmem
            have hmc := hmem cFin le_rfl
            have hbx := hbounds x hx
            rcases hdisj with hlt | hlt <;> linarith
          rw [List.filter_eq_nil_iff.mpr fun x hx ↦ by
            simp only [decide_eq_true_eq]; exact hfilt x hx]
          simp
        · cases rem' with
          | zero =>
            rw [hassoc]
            have hfilt : ∀ x ∈ pts, memBoxFrom B (d - 1) x.1 := by
              intro x hx c' hc'
              have hclt := c'.isLt
              have heq : c' = cFin := Fin.ext (by dsimp only [cFin]; omega)
              subst heq
              have hbx := hbounds x hx
              exact ⟨le_trans hcont.1 hbx.1, le_trans hbx.2 hcont.2⟩
            rw [List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hfilt x hx)]
          | succ rem'' =>
            rcases hassoc with ⟨ta, rfl, hperm_ta, hwf_ta⟩
            have hih := ihRem hwf_ta
            have hfilt_eq :
                (pts.filter fun x ↦ by
                  classical exact decide (memBoxFrom B (d - (rem'' + 2)) x.1)) =
                (pts.filter fun x ↦ by
                  classical exact decide (memBoxFrom B (d - (rem'' + 1)) x.1)) := by
              apply List.filter_congr
              intro x hx
              simp only [decide_eq_decide]
              constructor
              · intro h c' hc'; exact h c' (by omega)
              · intro h c' hc'
                by_cases hceq : c'.val = d - (rem'' + 2)
                · have heq : c' = cFin := Fin.ext hceq
                  subst heq
                  have hbx := hbounds x hx
                  exact ⟨le_trans hcont.1 hbx.1, le_trans hbx.2 hcont.2⟩
                · exact h c' (by omega)
            rw [hfilt_eq]
            exact hih.trans ((hperm_ta.filter _).map Prod.snd)
        · cases ht with
          | zero =>
            exfalso
            have hmn_eq_mx : mn = mx := by
              cases pts with
              | nil => exact absurd rfl hne
              | cons p rest =>
                cases rest with
                | nil =>
                  have h1 := List.mem_singleton.mp hxmin
                  have h2 := List.mem_singleton.mp hxmax
                  subst h1; subst h2; linarith
                | cons q rest' =>
                  simp only [pow_zero, List.length_cons] at hlen; omega
            push Not at hdisj
            exact hcont ⟨by linarith, by linarith⟩
          | succ ht' =>
            rcases hch_spec with ⟨_, hflat, hch_wf, _⟩
            rw [← hflat, List.filter_flatten, List.map_flatten, List.map_map, List.map_map]
            have hch_perm : ∀ u ∈ ch,
                (u.report B).Perm
                  ((u.pts.filter fun x ↦ by
                    classical exact decide (memBoxFrom B (d - (rem' + 1)) x.1)).map Prod.snd) :=
              fun u hu ↦ ihHt ht' (Nat.lt_succ_self _) (hch_wf u hu)
            have haux : ∀ L : List (RTree d),
                (∀ u ∈ L, (u.report B).Perm
                  ((u.pts.filter fun x ↦ by
                    classical exact decide (memBoxFrom B (d - (rem' + 1)) x.1)).map Prod.snd)) →
                (L.flatMap (RTree.report B)).Perm
                  ((L.map ((List.map Prod.snd ∘ List.filter fun x ↦ by
                    classical exact decide (memBoxFrom B (d - (rem' + 1)) x.1)) ∘
                    RTree.pts)).flatten) := by
              intro L
              induction L with
              | nil => intro _; simp
              | cons u rest ihR =>
                intro hL
                simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, Function.comp_def]
                exact (hL u (by simp)).append (ihR fun v hv ↦ hL v (by simp [hv]))
            exact haux ch hch_perm

/-! ### Part 6: Space bound `totalWords ≤ 10 * (h + 2)^rem * pts.length` -/

/-- Exact space bound: a `rem`-dimensional `b`-ary range tree of height `ht ≤ h` on `m` points
uses at most `10 * (ht + 1) * (h + 2)^(rem - 1) * m` Real-RAM words (hence
`≤ 10 * (h + 2)^d * n` at the root). -/
theorem RTree.totalWords_le {d : ℕ} {b h : ℕ} :
    ∀ {rem ht : ℕ} {t : RTree d}, RTreeWF b h rem ht t →
      t.totalWords ≤ 10 * (ht + 1) * (h + 2) ^ (rem - 1) * t.pts.length := by
  intro rem
  induction rem with
  | zero => intro _ t hwf; rw [RTreeWF_zero] at hwf; exact False.elim hwf
  | succ rem' ihRem =>
    intro ht
    induction ht with
    | zero =>
      intro t hwf
      cases t with
      | node c mn mx pts ch assoc? =>
        rw [RTreeWF_succ_node] at hwf
        rcases hwf with ⟨_, _, hne, _, _, _, _, hassoc, rfl⟩
        have hpos : 1 ≤ pts.length := List.length_pos_of_ne_nil hne
        cases rem' with
        | zero =>
          rw [hassoc]
          simp only [RTree.totalWords, RTree.nodeCount_node, RTree.auxWords_node, RTree.pts,
            List.length_nil, List.map_nil, List.sum_nil, Nat.add_sub_cancel, pow_zero]
          omega
        | succ rem'' =>
          rcases hassoc with ⟨ta, rfl, hperm_ta, hwf_ta⟩
          have hta := ihRem hwf_ta
          rw [hperm_ta.length_eq] at hta
          simp only [RTree.totalWords, RTree.nodeCount_node, RTree.auxWords_node, RTree.pts,
            List.length_nil, List.map_nil, List.sum_nil, Nat.add_sub_cancel] at hta ⊢
          have hpow : (h + 2) ^ (rem'' + 1) = (h + 2) * (h + 2) ^ rem'' := by
            rw [pow_succ, mul_comm]
          have hge1 : 1 ≤ (h + 2) ^ rem'' := Nat.one_le_pow _ _ (by omega)
          nlinarith
    | succ ht' ihHt =>
      intro t hwf
      cases t with
      | node c mn mx pts ch assoc? =>
        rw [RTreeWF_succ_node] at hwf
        rcases hwf with ⟨_, _, hne, _, _, _, _, hassoc,
          _, hflat, hch_wf, _⟩
        have hsum_pts : (ch.map fun u ↦ u.pts.length).sum = pts.length := by
          rw [← hflat, List.length_flatten, List.map_map]
          rfl
        have hch_len_le : ch.length ≤ pts.length := by
          have h1 : ∀ u ∈ ch, 1 ≤ u.pts.length := fun u hu ↦ by
            cases u with
            | node _ _ _ upts _ _ =>
              have hwu := hch_wf _ hu
              rw [RTreeWF_succ_node] at hwu
              rcases hwu with ⟨_, _, hune, _⟩
              exact List.length_pos_of_ne_nil hune
          rw [← hsum_pts]
          have haux : ∀ L : List (RTree d), (∀ u ∈ L, 1 ≤ u.pts.length) →
              L.length ≤ (L.map fun u ↦ u.pts.length).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons u rest ihR =>
              intro hL
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := hL u (by simp)
              have := ihR fun v hv ↦ hL v (by simp [hv])
              omega
          exact haux ch h1
        have hsum_words :
            (ch.map RTree.totalWords).sum ≤
              10 * (ht' + 1) * (h + 2) ^ rem' * pts.length := by
          rw [← hsum_pts]
          have hstep : ∀ L : List (RTree d),
              (∀ u ∈ L, u.totalWords ≤ 10 * (ht' + 1) * (h + 2) ^ rem' * u.pts.length) →
              (L.map RTree.totalWords).sum ≤
                10 * (ht' + 1) * (h + 2) ^ rem' * (L.map fun u ↦ u.pts.length).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons u rest ihL =>
              intro hL
              have hu := hL u (by simp)
              have hr := ihL fun v hv ↦ hL v (by simp [hv])
              simp only [List.map_cons, List.sum_cons]
              nlinarith
          refine hstep ch fun u hu ↦ ?_
          simpa [Nat.add_sub_cancel] using ihHt (hch_wf u hu)
        have hwords_split : ∀ (a : Option (RTree d)),
            (RTree.node c mn mx pts ch a).totalWords =
              8 + ch.length +
              (match a with | none => pts.length | some ta => ta.totalWords) +
              (ch.map RTree.totalWords).sum := by
          intro a
          simp only [RTree.totalWords, RTree.nodeCount_node, RTree.auxWords_node]
          have hmap_sum : ∀ L : List (RTree d),
              8 * (L.map RTree.nodeCount).sum + (L.map RTree.auxWords).sum =
              (L.map RTree.totalWords).sum := by
            intro L
            induction L with
            | nil => simp
            | cons u rest ihR =>
              simp only [List.map_cons, List.sum_cons, RTree.totalWords]
              omega
          have := hmap_sum ch
          cases a with
          | none => simp only; omega
          | some ta => dsimp only [RTree.totalWords]; omega
        rw [hwords_split assoc?]
        dsimp only [RTree.pts]
        have hpos : 1 ≤ pts.length := List.length_pos_of_ne_nil hne
        cases rem' with
        | zero =>
          subst hassoc
          simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hsum_words ⊢
          nlinarith
        | succ rem'' =>
          rcases hassoc with ⟨ta, rfl, hperm_ta, hwf_ta⟩
          have hta := ihRem hwf_ta
          rw [hperm_ta.length_eq] at hta
          have hsub : rem'' + 1 - 1 = rem'' := by omega
          rw [hsub] at hta
          have hpow : (h + 2) ^ (rem'' + 1) = (h + 2) * (h + 2) ^ rem'' := by
            rw [pow_succ, mul_comm]
          have hge1 : 1 ≤ (h + 2) ^ rem'' := Nat.one_le_pow _ _ (by omega)
          simp only [Nat.add_sub_cancel] at hsum_words ⊢
          nlinarith

/-! ### Part 7: Query visit-count bound `visitCount ≤ (2 + 2 * b * h)^rem` -/

/-- A node at coordinate `c` is strictly partial w.r.t. `[lo, hi]` iff it is neither disjoint from
nor contained in `[lo, hi]`. -/
private def IsPartial (lo hi mn mx : ℝ) : Prop :=
  ¬(mx < lo ∨ hi < mn) ∧ ¬(lo ≤ mn ∧ mx ≤ hi)

/-- Key tie-safe lemma: in ANY pairwise ordered list `t_0.mx ≤ t_1.mn ≤ t_1.mx ≤ ...`, at most
TWO nodes are strictly partial w.r.t. `[lo, hi]` (at most one straddling `lo`, at most one
straddling `hi`), even when coordinates repeat arbitrarily. -/
private theorem count_isPartial_le_two {d : ℕ} (lo hi : ℝ) (L : List (RTree d))
    (hpw : L.Pairwise fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn) :
    (L.filter fun t ↦ by classical exact decide (IsPartial lo hi t.mn t.mx)).length ≤ 2 := by
  classical
  -- Split into those with `mn < lo ≤ mx` (at most 1) and those with `mn ≤ hi < mx` (at most 1).
  have hAtMostOne : ∀ (P : RTree d → Prop) [DecidablePred P],
      (∀ t₁ t₂, t₁.mx ≤ t₂.mn → P t₁ → P t₂ → False) →
      ∀ M : List (RTree d), M.Pairwise (fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn) →
        (M.filter fun t ↦ decide (P t)).length ≤ 1 := by
    intro P _ hmutex M hpwM
    induction M with
    | nil => simp
    | cons a rest ih =>
      rw [List.pairwise_cons] at hpwM
      rw [List.filter_cons]
      by_cases ha : P a
      · simp only [decide_eq_true ha, ↓reduceIte, List.length_cons]
        have hrest : (rest.filter fun t ↦ decide (P t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht hdec
          exact hmutex a t (hpwM.1 t ht) ha (of_decide_eq_true hdec)
        rw [hrest]; simp
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
        exact ih hpwM.2
  let PL : RTree d → Prop := fun t ↦ t.mn < lo ∧ lo ≤ t.mx
  let PR : RTree d → Prop := fun t ↦ t.mn ≤ hi ∧ hi < t.mx
  have hL1 := hAtMostOne PL (fun t₁ t₂ hle h1 h2 ↦ by linarith [h1.2, h2.1]) L hpw
  have hR1 := hAtMostOne PR (fun t₁ t₂ hle h1 h2 ↦ by linarith [h1.2, h2.1]) L hpw
  have hsub : (L.filter fun t ↦ decide (IsPartial lo hi t.mn t.mx)).length ≤
      (L.filter fun t ↦ decide (PL t)).length + (L.filter fun t ↦ decide (PR t)).length := by
    clear hL1 hR1 hpw
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons]
      by_cases hp : IsPartial lo hi a.mn a.mx
      · have hor : PL a ∨ PR a := by
          rcases hp with ⟨hnd, hnc⟩
          push Not at hnd hnc
          by_cases h1 : a.mn < lo
          · exact Or.inl ⟨h1, hnd.1⟩
          · exact Or.inr ⟨hnd.2, hnc (not_lt.mp h1)⟩
        simp only [decide_eq_true hp, ↓reduceIte, List.length_cons]
        rcases hor with hpl | hpr
        · simp only [decide_eq_true hpl, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
        · simp only [decide_eq_true hpr, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
      · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
  omega

/-- Number of visited nodes and contained nodes in a single 1D search (ignoring `assoc?`). -/
private noncomputable def visit1D {d : ℕ} (B : Box d) : RTree d → ℕ
  | .node c mn mx _ ch _ => by
    classical
    exact if hc : c < d then
      let lo := (B ⟨c, hc⟩).1
      let hi := (B ⟨c, hc⟩).2
      if IsPartial lo hi mn mx then 1 + (ch.map (visit1D B)).sum
      else 1
    else 1

private theorem visit1D_node {d : ℕ} (B : Box d) (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    visit1D B (.node c mn mx pts ch assoc?) =
      (by classical
          exact if hc : c < d then
            let lo := (B ⟨c, hc⟩).1
            let hi := (B ⟨c, hc⟩).2
            if IsPartial lo hi mn mx then 1 + (ch.map (visit1D B)).sum
            else 1
          else 1) := by
  rw [visit1D.eq_def]

/-- The list of contained canonical nodes reached in the top 1D search. -/
private noncomputable def canon1D {d : ℕ} (B : Box d) : RTree d → List (RTree d)
  | t@(.node c mn mx _ ch _) =>
    if hc : c < d then
      let lo := (B ⟨c, hc⟩).1
      let hi := (B ⟨c, hc⟩).2
      if mx < lo ∨ hi < mn then []
      else if lo ≤ mn ∧ mx ≤ hi then [t]
      else ch.flatMap (canon1D B)
    else []

private theorem canon1D_node {d : ℕ} (B : Box d) (c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    canon1D B (.node c mn mx pts ch assoc?) =
      if hc : c < d then
        let lo := (B ⟨c, hc⟩).1
        let hi := (B ⟨c, hc⟩).2
        if mx < lo ∨ hi < mn then []
        else if lo ≤ mn ∧ mx ≤ hi then [.node c mn mx pts ch assoc?]
        else ch.flatMap (canon1D B)
      else [] := by
  rw [canon1D.eq_def]

private theorem canon1D_length_le_visit1D {d : ℕ} (B : Box d) (t : RTree d) :
    (canon1D B t).length ≤ visit1D B t := by
  classical
  induction t using RTree.ind with
  | node c mn mx pts ch assoc? ihCh _ =>
    rw [canon1D_node, visit1D_node]
    by_cases hc : c < d
    · rw [dite_eq_left hc, dite_eq_left hc]
      dsimp only
      by_cases hdisj : mx < (B ⟨c, hc⟩).1 ∨ (B ⟨c, hc⟩).2 < mn
      · have hnp : ¬ IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := fun hp ↦ hp.1 hdisj
        rw [ite_eq_left hdisj, ite_eq_right hnp]; simp
      · rw [ite_eq_right hdisj]
        by_cases hcont : (B ⟨c, hc⟩).1 ≤ mn ∧ mx ≤ (B ⟨c, hc⟩).2
        · have hnp : ¬ IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := fun hp ↦ hp.2 hcont
          rw [ite_eq_left hcont, ite_eq_right hnp]; simp
        · have hp : IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := ⟨hdisj, hcont⟩
          rw [ite_eq_right hcont, ite_eq_left hp, List.length_flatMap]
          have hle : ∀ L : List (RTree d), (∀ u ∈ L, (canon1D B u).length ≤ visit1D B u) →
              (L.map fun u ↦ (canon1D B u).length).sum ≤ (L.map (visit1D B)).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons u rest ihL =>
              intro hL
              simp only [List.map_cons, List.sum_cons]
              have := hL u (by simp)
              have := ihL fun v hv ↦ hL v (by simp [hv])
              omega
          have := hle ch ihCh
          omega
    · rw [dite_eq_right hc, dite_eq_right hc]; simp

private theorem visitCount_eq_visit1D_add_canon {d : ℕ} (B : Box d) (t : RTree d) :
    t.visitCount B = visit1D B t +
      ((canon1D B t).map fun u ↦ match u.assoc? with | none => 0 | some ta => ta.visitCount B).sum
      := by
  classical
  induction t using RTree.ind with
  | node c mn mx pts ch assoc? ihCh _ =>
    rw [RTree.visitCount_node, visit1D_node, canon1D_node]
    by_cases hc : c < d
    · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc]
      dsimp only
      by_cases hdisj : mx < (B ⟨c, hc⟩).1 ∨ (B ⟨c, hc⟩).2 < mn
      · have hnp : ¬ IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := fun hp ↦ hp.1 hdisj
        simp only [ite_eq_left hdisj, ite_eq_right hnp, List.map_nil, List.sum_nil, add_zero]
      · by_cases hcont : (B ⟨c, hc⟩).1 ≤ mn ∧ mx ≤ (B ⟨c, hc⟩).2
        · have hnp : ¬ IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := fun hp ↦ hp.2 hcont
          simp only [ite_eq_right hdisj, ite_eq_left hcont, ite_eq_right hnp]
          cases assoc? <;> simp [RTree.assoc?]
        · have hp : IsPartial (B ⟨c, hc⟩).1 (B ⟨c, hc⟩).2 mn mx := ⟨hdisj, hcont⟩
          simp only [ite_eq_right hdisj, ite_eq_right hcont, ite_eq_left hp, List.map_flatMap]
          have hsum : ∀ L : List (RTree d),
              (∀ u ∈ L, u.visitCount B = visit1D B u + ((canon1D B u).map fun v ↦
                match v.assoc? with | none => 0 | some ta => ta.visitCount B).sum) →
              (L.map (RTree.visitCount B)).sum =
                (L.map (visit1D B)).sum +
                (L.map fun u ↦ ((canon1D B u).map fun v ↦
                  match v.assoc? with | none => 0 | some ta => ta.visitCount B).sum).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons u rest ihR =>
              intro hL
              simp only [List.map_cons, List.sum_cons]
              rw [hL u (by simp), ihR fun v hv ↦ hL v (by simp [hv])]
              omega
          have hsfm : ∀ (L : List (RTree d)) (f : RTree d → List ℕ),
              (L.flatMap f).sum = (L.map fun u ↦ (f u).sum).sum := fun L f ↦ by
            induction L <;> simp [*]
          rw [hsum ch ihCh, hsfm]; omega
    · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc]; simp

private theorem canon1D_mem_wf {d : ℕ} {b h rem' : ℕ} (B : Box d) :
    ∀ {ht : ℕ} {t : RTree d}, RTreeWF b h (rem' + 1) ht t →
      ∀ u ∈ canon1D B t, ∃ ht' ≤ ht, RTreeWF b h (rem' + 1) ht' u := by
  intro ht
  induction ht with
  | zero =>
    intro t hwf u hu
    cases t with
    | node c mn mx pts ch assoc? =>
      have hwf_copy := hwf
      rw [RTreeWF_succ_node] at hwf
      rcases hwf with ⟨_, _, _, _, _, _, _, _, rfl⟩
      rw [canon1D_node] at hu
      by_cases hc : c < d
      · rw [dite_eq_left hc] at hu
        dsimp only at hu
        split_ifs at hu
        · simp at hu
        · simp only [List.mem_singleton] at hu; subst hu; exact ⟨0, le_rfl, hwf_copy⟩
        · simp at hu
      · rw [dite_eq_right hc] at hu; simp at hu
  | succ ht' ih =>
    intro t hwf u hu
    cases t with
    | node c mn mx pts ch assoc? =>
      have hwf_copy := hwf
      rw [RTreeWF_succ_node] at hwf
      rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, hch_wf, _⟩
      rw [canon1D_node] at hu
      by_cases hc : c < d
      · rw [dite_eq_left hc] at hu
        dsimp only at hu
        split_ifs at hu
        · simp at hu
        · simp only [List.mem_singleton] at hu; subst hu; exact ⟨ht' + 1, le_rfl, hwf_copy⟩
        · rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
          rcases ih (hch_wf v hv) u huv with ⟨ht'', hle, hwf''⟩
          exact ⟨ht'', by omega, hwf''⟩
      · rw [dite_eq_right hc] at hu; simp at hu

/-- Key 1D search bound: for ANY pairwise-ordered list `L` of well-formed trees of height `ht`
at coordinate `c = d - (rem' + 1)`, the total 1D visits across `L` is at most
`L.length + 2 * b * ht`. -/
private theorem sum_visit1D_le {d : ℕ} {b h rem' : ℕ} (B : Box d) :
    ∀ (ht : ℕ) (L : List (RTree d)),
      (∀ t ∈ L, RTreeWF b h (rem' + 1) ht t) →
      L.Pairwise (fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn) →
      (L.map (visit1D B)).sum ≤ L.length + 2 * b * ht := by
  classical
  intro ht
  induction ht with
  | zero =>
    intro L hwf _
    have h1 : ∀ t ∈ L, visit1D B t = 1 := by
      intro t ht_mem
      cases t with
      | node c mn mx pts ch assoc? =>
        have hwt := hwf _ ht_mem
        rw [RTreeWF_succ_node] at hwt
        rcases hwt with ⟨_, _, _, _, _, _, _, _, rfl⟩
        rw [visit1D_node]
        split_ifs <;> simp
    have hsum : ∀ M : List (RTree d), (∀ t ∈ M, visit1D B t = 1) →
        (M.map (visit1D B)).sum = M.length := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons t rest ihM =>
        intro hM
        simp only [List.map_cons, List.sum_cons, List.length_cons, hM t (by simp)]
        rw [ihM fun u hu ↦ hM u (by simp [hu])]; omega
    have := hsum L h1
    omega
  | succ ht' ih =>
    intro L hwf hpw
    by_cases hL : L = []
    · subst hL; simp
    · rcases List.exists_mem_of_ne_nil L hL with ⟨t0, ht0⟩
      have hc_lt : d - (rem' + 1) < d := by
        cases t0
        have hw0 := hwf _ ht0
        rw [RTreeWF_succ_node] at hw0
        rcases hw0 with ⟨hle, _⟩
        omega
      set cFin : Fin d := ⟨d - (rem' + 1), hc_lt⟩
      set lo := (B cFin).1
      set hi := (B cFin).2
      let Lp := L.filter fun t ↦ decide (IsPartial lo hi t.mn t.mx)
      have hLp_le : Lp.length ≤ 2 := count_isPartial_le_two lo hi L hpw
      let nextL : List (RTree d) := Lp.flatMap RTree.children
      have hnext_wf : ∀ u ∈ nextL, RTreeWF b h (rem' + 1) ht' u := by
        intro u hu
        rcases List.mem_flatMap.mp hu with ⟨t, ht_mem, hut⟩
        have htL : t ∈ L := (List.mem_filter.mp ht_mem).1
        cases t with
        | node _ _ _ _ ch _ =>
          have hwt := hwf _ htL
          rw [RTreeWF_succ_node] at hwt
          rcases hwt with ⟨_, _, _, _, _, _, _, _, _, _, hch_wf, _⟩
          exact hch_wf u hut
      have hnext_len : nextL.length ≤ 2 * b := by
        have hch_b : ∀ t ∈ Lp, t.children.length ≤ b := by
          intro t ht_mem
          have htL : t ∈ L := (List.mem_filter.mp ht_mem).1
          cases t with
          | node _ _ _ _ ch _ =>
            have hwt := hwf _ htL
            rw [RTreeWF_succ_node] at hwt
            rcases hwt with ⟨_, _, _, _, _, _, _, _, hlen_b, _⟩
            exact hlen_b
        have hlen_flat : ∀ M : List (RTree d), (∀ t ∈ M, t.children.length ≤ b) →
            (M.flatMap RTree.children).length ≤ M.length * b := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons t rest ihP =>
            intro hM
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            have h1 := hM t (by simp)
            have h2 := ihP fun u hu ↦ hM u (by simp [hu])
            nlinarith
        have := hlen_flat Lp hch_b
        nlinarith
      have hnext_pw : nextL.Pairwise fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn := by
        have hflat_eq : nextL = (Lp.map RTree.children).flatten := by
          dsimp only [nextL]
          have haux : ∀ M : List (RTree d), M.flatMap RTree.children =
              (M.map RTree.children).flatten := fun M ↦ by induction M <;> simp [*]
          exact haux Lp
        rw [hflat_eq, List.pairwise_flatten]
        constructor
        · intro chs hchs
          rcases List.mem_map.mp hchs with ⟨t, ht_mem, rfl⟩
          have htL : t ∈ L := (List.mem_filter.mp ht_mem).1
          cases t with
          | node _ _ _ _ ch _ =>
            have hwt := hwf _ htL
            rw [RTreeWF_succ_node] at hwt
            rcases hwt with ⟨_, _, _, _, _, _, _, _, _, _, _, hch_pw⟩
            exact hch_pw
        · rw [List.pairwise_map]
          have hpw_p : Lp.Pairwise fun t₁ t₂ ↦ t₁.mx ≤ t₂.mn := hpw.filter _
          refine hpw_p.imp_of_mem fun {t₁ t₂} ht₁ ht₂ hrel u₁ hu₁ u₂ hu₂ ↦ ?_
          have ht₁L : t₁ ∈ L := (List.mem_filter.mp ht₁).1
          have ht₂L : t₂ ∈ L := (List.mem_filter.mp ht₂).1
          have hu₁_le : u₁.mx ≤ t₁.mx := by
            cases t₁ with
            | node c₁ mn₁ mx₁ pts₁ ch₁ a₁ =>
              have hwt₁ := hwf _ ht₁L
              rw [RTreeWF_succ_node] at hwt₁
              rcases hwt₁ with ⟨hle₁, hceq, _, _, hbd₁, _, _, _, _, hfl₁, hwf₁, _⟩
              cases u₁ with
              | node cu mnu mxu ptsu chu au =>
                have hwu₁ := hwf₁ _ hu₁
                rw [RTreeWF_succ_node] at hwu₁
                rcases hwu₁ with ⟨_, hceu, _, _, _, _, ⟨x, hx, hxEq⟩, _⟩
                have hx₁ : x ∈ pts₁ := by
                  rw [← hfl₁]
                  exact List.mem_flatten.mpr ⟨ptsu, List.mem_map.mpr ⟨_, hu₁, rfl⟩, hx⟩
                have hle_x := (hbd₁ x hx₁).2
                have hc_same : (⟨cu, by omega⟩ : Fin d) = ⟨c₁, by omega⟩ :=
                  Fin.ext (hceu.trans hceq.symm)
                rw [← hxEq, hc_same]; exact hle_x
          have ht₂_le : t₂.mn ≤ u₂.mn := by
            cases t₂ with
            | node c₂ mn₂ mx₂ pts₂ ch₂ a₂ =>
              have hwt₂ := hwf _ ht₂L
              rw [RTreeWF_succ_node] at hwt₂
              rcases hwt₂ with ⟨hle₂, hceq, _, _, hbd₂, _, _, _, _, hfl₂, hwf₂, _⟩
              cases u₂ with
              | node cu mnu mxu ptsu chu au =>
                have hwu₂ := hwf₂ _ hu₂
                rw [RTreeWF_succ_node] at hwu₂
                rcases hwu₂ with ⟨_, hceu, _, _, _, ⟨x, hx, hxEq⟩, _, _⟩
                have hx₂ : x ∈ pts₂ := by
                  rw [← hfl₂]
                  exact List.mem_flatten.mpr ⟨ptsu, List.mem_map.mpr ⟨_, hu₂, rfl⟩, hx⟩
                have hle_x := (hbd₂ x hx₂).1
                have hc_same : (⟨cu, by omega⟩ : Fin d) = ⟨c₂, by omega⟩ :=
                  Fin.ext (hceu.trans hceq.symm)
                rw [← hxEq, hc_same]; exact hle_x
          linarith
      have hsplit : (L.map (visit1D B)).sum = L.length + (nextL.map (visit1D B)).sum := by
        have hcoord : ∀ t ∈ L, t.coord = d - (rem' + 1) := fun t ht_mem ↦ by
          cases t with
          | node c _ _ _ _ _ =>
            have hwt := hwf _ ht_mem
            rw [RTreeWF_succ_node] at hwt
            rcases hwt with ⟨_, hceq, _⟩
            exact hceq
        have haux : ∀ M : List (RTree d), (∀ t ∈ M, t.coord = d - (rem' + 1)) →
            (M.map (visit1D B)).sum = M.length +
              (((M.filter fun t ↦ decide (IsPartial lo hi t.mn t.mx)).flatMap RTree.children).map
                (visit1D B)).sum := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons t rest ihL =>
            intro hM
            have htc := hM t (by simp)
            have hrc : ∀ u ∈ rest, u.coord = d - (rem' + 1) := fun u hu ↦ hM u (by simp [hu])
            cases t with
            | node c mn mx pts ch assoc? =>
              dsimp only [RTree.coord] at htc
              subst htc
              simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
              rw [visit1D_node, dite_eq_left hc_lt]
              by_cases hp : IsPartial lo hi mn mx
              · have hp' : IsPartial lo hi
                    (RTree.node (d - (rem' + 1)) mn mx pts ch assoc?).mn
                    (RTree.node (d - (rem' + 1)) mn mx pts ch assoc?).mx := hp
                rw [ite_eq_left hp, decide_eq_true hp']
                simp only [↓reduceIte, List.flatMap_cons, List.map_append, List.sum_append]
                rw [ihL hrc]; dsimp only [RTree.children]; omega
              · have hp' : ¬ IsPartial lo hi
                    (RTree.node (d - (rem' + 1)) mn mx pts ch assoc?).mn
                    (RTree.node (d - (rem' + 1)) mn mx pts ch assoc?).mx := hp
                rw [ite_eq_right hp, decide_eq_false hp']
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ihL hrc]; omega
        exact haux L hcoord
      have hih := ih nextL hnext_wf hnext_pw
      have hmul : 2 * b * (ht' + 1) = 2 * b * ht' + 2 * b := by ring
      omega

/-- Master query visit bound: `t.visitCount B ≤ (2 + 2 * b * h) ^ rem`. -/
theorem RTree.visitCount_le {d : ℕ} {b h : ℕ} (B : Box d) :
    ∀ {rem ht : ℕ} {t : RTree d}, RTreeWF b h rem ht t → ht ≤ h →
      t.visitCount B ≤ (2 + 2 * b * h) ^ rem := by
  intro rem
  induction rem with
  | zero => intro _ t hwf; rw [RTreeWF_zero] at hwf; exact False.elim hwf
  | succ rem' ihRem =>
    intro ht t hwf hht
    have hv1 : visit1D B t ≤ 1 + 2 * b * ht := by
      have h := sum_visit1D_le B ht [t] (by simpa using hwf) (List.pairwise_singleton _ _)
      simpa using h
    have hv1' : visit1D B t ≤ 1 + 2 * b * h := by
      have : 2 * b * ht ≤ 2 * b * h := Nat.mul_le_mul_left (2 * b) hht
      omega
    rw [visitCount_eq_visit1D_add_canon]
    cases rem' with
    | zero =>
      have hzero : ∀ u ∈ canon1D B t,
          (match u.assoc? with | none => 0 | some ta => ta.visitCount B) = 0 := by
        intro u hu
        rcases canon1D_mem_wf B hwf u hu with ⟨_, _, hwf_u⟩
        cases u with
        | node _ _ _ _ _ a =>
          rw [RTreeWF_succ_node] at hwf_u
          rcases hwf_u with ⟨_, _, _, _, _, _, _, ha, _⟩
          dsimp only [RTree.assoc?]; rw [ha]
      have hsum0 : ((canon1D B t).map fun u ↦
          match u.assoc? with | none => 0 | some ta => ta.visitCount B).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        exact hzero u hu
      rw [hsum0, Nat.add_zero, pow_one]
      omega
    | succ rem'' =>
      have hbound_each : ∀ u ∈ canon1D B t,
          (match u.assoc? with | none => 0 | some ta => ta.visitCount B) ≤
            (2 + 2 * b * h) ^ (rem'' + 1) := by
        intro u hu
        rcases canon1D_mem_wf B hwf u hu with ⟨_, _, hwf_u⟩
        cases u with
        | node _ _ _ _ _ a =>
          rw [RTreeWF_succ_node] at hwf_u
          rcases hwf_u with ⟨_, _, _, _, _, _, _, ⟨ta, rfl, _, hwf_ta⟩, _⟩
          exact ihRem hwf_ta le_rfl
      have hsum_le : ((canon1D B t).map fun u ↦
          match u.assoc? with | none => 0 | some ta => ta.visitCount B).sum ≤
            (canon1D B t).length * (2 + 2 * b * h) ^ (rem'' + 1) := by
        have haux : ∀ L : List (RTree d),
            (∀ u ∈ L, (match u.assoc? with | none => 0 | some ta => ta.visitCount B) ≤
              (2 + 2 * b * h) ^ (rem'' + 1)) →
            (L.map fun u ↦ match u.assoc? with | none => 0 | some ta => ta.visitCount B).sum ≤
              L.length * (2 + 2 * b * h) ^ (rem'' + 1) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons u rest ihL =>
            intro hL
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hL u (by simp)
            have h2 := ihL fun v hv ↦ hL v (by simp [hv])
            nlinarith
        exact haux _ hbound_each
      have hclen := canon1D_length_le_visit1D B t
      have hpow_ge : 2 + 2 * b * h ≤ (2 + 2 * b * h) ^ (rem'' + 1) := by
        calc 2 + 2 * b * h = (2 + 2 * b * h) ^ 1 := (pow_one _).symm
          _ ≤ (2 + 2 * b * h) ^ (rem'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_succ : (2 + 2 * b * h) ^ (rem'' + 2) =
          (2 + 2 * b * h) * (2 + 2 * b * h) ^ (rem'' + 1) := by
        rw [pow_succ, mul_comm]
      nlinarith

end Papers.arxiv_2502_17600
