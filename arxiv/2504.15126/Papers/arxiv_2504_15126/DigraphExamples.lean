module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_15126.DigraphDistance

/-!
# Line, Cyclic, and Zigzag Digraphs and Symmetric-Distance Semimetric Witnesses

This module formalizes Examples 2.8–2.9 (`\label{ex-3.3}`, `\label{ex-3.5}`) and the
symmetric-distance semimetric analysis at the opening of Section 3.1 (`\label{ssa-3.1}`) of
Shiquan Ren, *Topological persistence of configuration spaces and independence complexes for
digraphs* (`arXiv:2504.15126`), under standard Lean axioms:

1. **Line and cyclic (di)graphs (`\label{ex-3.3}`)**: `lineDigraph`, `lineGraph`, `cyclicDigraph r`,
   `cyclicGraph r`, exact directed and symmetric distance formulas, the covering quotient morphism
   `lineToCyclicMorphism r`, and the sharp `2 * n ≤ r` threshold for strong totally geodesic
   immersions of radius `n / 2`.
2. **Zigzag and segment digraphs (`\label{ex-3.5}`)**: `zigzagDigraph`, `segmentDigraph`, exact
   distances, and the folding morphism `zigzagToSegmentMorphism` demonstrating that
   path-connectedness in Proposition 2.6 (`\label{le-2.2}`) is essential.
3. **Semimetric vs. metric witnesses (`\label{ssa-3.1}`)**: both disconnected (`zigzagDigraph`) and
   finite strongly connected (`diamondCycleFinFour`) loopless digraph counterexamples to the
   triangle inequality for `symmEdist`.

## Main declarations

- `Papers.«arxiv-2504.15126».lineDigraph`, `Papers.«arxiv-2504.15126».lineGraph`,
  `Papers.«arxiv-2504.15126».cyclicDigraph`, `Papers.«arxiv-2504.15126».cyclicGraph`,
  `Papers.«arxiv-2504.15126».lineToCyclicMorphism`,
  `Papers.«arxiv-2504.15126».isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff`,
  `Papers.«arxiv-2504.15126».isStrongTotallyGeodesicImmersion_lineToCyclicGraphMorphism_iff`
- `Papers.«arxiv-2504.15126».zigzagDigraph`, `Papers.«arxiv-2504.15126».segmentDigraph`,
  `Papers.«arxiv-2504.15126».zigzagToSegmentMorphism`,
  `Papers.«arxiv-2504.15126».isStrongTotallyGeodesicImmersion_zigzagToSegmentMorphism`,
  `Papers.«arxiv-2504.15126».not_isDigraphPathConnected_zigzagDigraph_and_not_embedding`,
  `Papers.«arxiv-2504.15126».isStrongTotallyGeodesicImmersion_zigzagToSegmentGraphMorphism_iff`
- `Papers.«arxiv-2504.15126».symmEdist_zigzagDigraph_not_triangle`,
  `Papers.«arxiv-2504.15126».diamondCycleFinFour`,
  `Papers.«arxiv-2504.15126».symmEdist_diamondCycleFinFour_not_triangle`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - `\label{ex-3.3}`: `lineDigraph`, `lineGraph`, `cyclicDigraph`, `cyclicGraph`,
    `lineToCyclicMorphism`, `edist_lineDigraph`, `symmEdist_lineDigraph`, `edist_lineGraph`,
    `edist_cyclicDigraph`, `symmEdist_cyclicDigraph`, `edist_cyclicGraph`,
    `isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff`,
    `isStrongTotallyGeodesicImmersion_lineToCyclicGraphMorphism_iff`,
    `not_injective_lineToCyclicMorphism`.
  - `\label{ex-3.5}`: `zigzagDigraph`, `segmentDigraph`, `zigzagToSegmentMorphism`,
    `symmEdist_zigzagDigraph`, `isStrongTotallyGeodesicImmersion_zigzagToSegmentMorphism`,
    `not_isDigraphPathConnected_zigzagDigraph_and_not_embedding`,
    `isStrongTotallyGeodesicImmersion_zigzagToSegmentGraphMorphism_iff`.
  - `\label{ssa-3.1}`: `symmEdist_zigzagDigraph_not_triangle`, `diamondCycleFinFour`,
    `symmEdist_diamondCycleFinFour_not_triangle`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15126

open Function Relation

section ExamplesAndSemimetric

/-- Infinite directed line digraph `\vec L` on `ℤ` with arcs `k → k + 1`. -/
def lineDigraph : Digraph ℤ where Adj k l := l = k + 1
lemma lineDigraph_def : lineDigraph = ⟨fun k l : ℤ ↦ l = k + 1⟩ := rfl
@[simp] theorem lineDigraph_adj (k l : ℤ) : lineDigraph.Adj k l ↔ l = k + 1 := .rfl
theorem isLoopless_lineDigraph : lineDigraph.IsLoopless :=
  fun k hk ↦ by rw [lineDigraph_adj] at hk; omega

/-- Infinite undirected line graph `L` on `ℤ`, defined as the inclusive underlying simple graph of
`lineDigraph`. -/
def lineGraph : SimpleGraph ℤ := lineDigraph.toSimpleGraphInclusive
lemma lineGraph_def : lineGraph = lineDigraph.toSimpleGraphInclusive := rfl
@[simp] theorem lineGraph_adj (p q : ℤ) : lineGraph.Adj p q ↔ q = p + 1 ∨ p = q + 1 := by
  simp only [lineGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    lineDigraph_adj]
  exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩

private lemma lineDigraph_walk_eq {p q : ℤ} (w : TauCeti.ArrowWalk lineDigraph.AdjHom p q) :
    q = p + w.length := by
  induction w with
  | nil => simp
  | @cons x y w' e ih =>
    have hy : y = x + 1 := e.down
    change y = p + ↑(TauCeti.ArrowWalk.length w' + 1); push_cast; omega

private lemma edist_lineDigraph_add_nat (p : ℤ) (k : ℕ) :
    lineDigraph.edist p (p + k) ≤ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : lineDigraph.edist (p + m) (p + ↑(m + 1)) ≤ 1 :=
      Digraph.edist_le_of_adj (by rw [lineDigraph_adj]; push_cast; ring)
    exact (lineDigraph.edist_triangle _ _ _).trans
      (by simpa [Nat.cast_add] using add_le_add ih hstep)

/-- Exact directed distance formula on `lineDigraph`: `(q - p).natAbs` when `p ≤ q`, and `⊤` when
`q < p`. -/
theorem edist_lineDigraph (p q : ℤ) :
    lineDigraph.edist p q = if p ≤ q then ((q - p).natAbs : ℕ∞) else ⊤ := by
  split_ifs with hpq
  · refine le_antisymm ?_ ?_
    · have hq : p + ↑(q - p).natAbs = q := by omega
      have hle := edist_lineDigraph_add_nat p (q - p).natAbs
      rwa [hq] at hle
    · rw [Digraph.edist_def]
      refine le_iInf fun w ↦ ?_
      have hw := lineDigraph_walk_eq w
      exact Nat.cast_le.mpr (by omega)
  · rw [Digraph.edist_eq_top_iff_not_reflTransGen]
    intro hr
    obtain ⟨w⟩ := lineDigraph.nonempty_arrowWalk_iff_reflTransGen.mpr hr
    have hw := lineDigraph_walk_eq w; omega

/-- Symmetric distance on `lineDigraph` is `|p - q|`. -/
@[simp] theorem symmEdist_lineDigraph (p q : ℤ) :
    symmEdist lineDigraph p q = ((p - q).natAbs : ℕ∞) := by
  rw [symmEdist_def, edist_lineDigraph p q, edist_lineDigraph q p]
  by_cases hpq : p ≤ q
  · by_cases hqp : q ≤ p
    · rcases le_antisymm hpq hqp with rfl; simp
    · simp [hpq, hqp, show (q - p).natAbs = (p - q).natAbs by omega]
  · simp [hpq, show q ≤ p by omega]

/-- Graph extended distance on `lineGraph` is `|p - q|`. -/
@[simp] theorem edist_lineGraph (p q : ℤ) :
    lineGraph.edist p q = ((p - q).natAbs : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [lineGraph_def, ← symmEdist_lineDigraph p q]
    exact edist_toSimpleGraphInclusive_le_symmEdist lineDigraph p q
  · rw [SimpleGraph.edist]
    refine le_iInf fun w ↦ ?_
    induction w with
    | nil => simp
    | @cons x y z hadj w' ih =>
      have hxy : (x - y).natAbs = 1 := by
        rcases (lineGraph_adj x y).mp hadj with rfl | rfl <;> omega
      have hstep : ((x - z).natAbs : ℕ∞) ≤ 1 + ((y - z).natAbs : ℕ∞) := by
        exact_mod_cast hxy ▸ (show (x - z).natAbs ≤ (x - y).natAbs + (y - z).natAbs by omega)
      exact hstep.trans (by simpa [Nat.cast_add, add_comm] using add_le_add_left ih 1)

/-- Directed cyclic digraph `\vec C_r` on `ZMod r`, with loopless arcs `x → x + 1` (`x ≠ x + 1`).
-/
def cyclicDigraph (r : ℕ) : Digraph (ZMod r) where Adj x y := x ≠ y ∧ y = x + 1
lemma cyclicDigraph_def (r : ℕ) :
    cyclicDigraph r = ⟨fun x y : ZMod r ↦ x ≠ y ∧ y = x + 1⟩ := rfl
@[simp] theorem cyclicDigraph_adj (r : ℕ) (x y : ZMod r) :
    (cyclicDigraph r).Adj x y ↔ x ≠ y ∧ y = x + 1 := .rfl
theorem isLoopless_cyclicDigraph (r : ℕ) : (cyclicDigraph r).IsLoopless := fun _ h ↦ h.1 rfl

theorem cyclicDigraph_adj_iff_of_two_le {r : ℕ} (hr : 2 ≤ r) (x y : ZMod r) :
    (cyclicDigraph r).Adj x y ↔ y = x + 1 := by
  have : Fact (1 < r) := ⟨by omega⟩
  refine ⟨And.right, fun hy ↦ ⟨fun hxy ↦ ?_, hy⟩⟩
  have h10 : (1 : ZMod r) = 0 := add_left_cancel (by rw [← hy, ← hxy, add_zero])
  have hval := congrArg ZMod.val h10
  rw [ZMod.val_one, ZMod.val_zero] at hval; exact one_ne_zero hval

/-- Undirected cyclic graph `C_r` on `ZMod r`, defined as the inclusive underlying simple graph of
`cyclicDigraph r`. -/
def cyclicGraph (r : ℕ) : SimpleGraph (ZMod r) := (cyclicDigraph r).toSimpleGraphInclusive
lemma cyclicGraph_def (r : ℕ) : cyclicGraph r = (cyclicDigraph r).toSimpleGraphInclusive := rfl

/-- Canonical quotient morphism `k ↦ (k : ZMod r)` from `lineDigraph` to `cyclicDigraph r`. -/
def lineToCyclicMorphism (r : ℕ) : DigraphMorphism lineDigraph (cyclicDigraph r) where
  toFun k := (k : ZMod r)
  map_adj' k l hkl := by
    by_cases hne : (k : ZMod r) = (l : ZMod r)
    · exact .inr hne
    · exact .inl ⟨hne, by rw [(lineDigraph_adj k l).mp hkl]; push_cast; rfl⟩
@[simp] theorem lineToCyclicMorphism_apply (r : ℕ) (k : ℤ) :
    lineToCyclicMorphism r k = (k : ZMod r) := rfl

private lemma cyclicDigraph_walk_eq {r : ℕ} {p q : ZMod r}
    (w : TauCeti.ArrowWalk (cyclicDigraph r).AdjHom p q) :
    q = p + (w.length : ZMod r) := by
  induction w with
  | nil => simp
  | @cons x y w' e ih =>
    have hy : y = (x + 1 : ZMod r) := (cyclicDigraph_adj r x y).mp e.down |>.2
    change y = p + ↑(TauCeti.ArrowWalk.length w' + 1)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← ih, hy]

private lemma edist_cyclicDigraph_add_nat {r : ℕ} (hr : 2 ≤ r) (p : ZMod r) (k : ℕ) :
    (cyclicDigraph r).edist p (p + k) ≤ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hadj : (cyclicDigraph r).Adj (p + m) (p + ↑(m + 1)) :=
      (cyclicDigraph_adj_iff_of_two_le hr _ _).mpr (by push_cast; ring)
    exact ((cyclicDigraph r).edist_triangle _ _ _).trans
      (by simpa [Nat.cast_add] using add_le_add ih (Digraph.edist_le_of_adj hadj))

/-- For `2 ≤ r`, the directed distance on `cyclicDigraph r` from `p` to `q` equals `(q - p).val`.
-/
theorem edist_cyclicDigraph {r : ℕ} (hr : 2 ≤ r) (p q : ZMod r) :
    (cyclicDigraph r).edist p q = ((q - p).val : ℕ∞) := by
  have : NeZero r := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · have hq : p + ↑(q - p).val = q := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hle := edist_cyclicDigraph_add_nat hr p (q - p).val
    rwa [hq] at hle
  · rw [Digraph.edist_def]
    refine le_iInf fun w ↦ ?_
    have hw : q - p = (w.length : ZMod r) :=
      (congrArg (· - p) (cyclicDigraph_walk_eq w)).trans (add_sub_cancel_left _ _)
    exact Nat.cast_le.mpr (hw ▸ ZMod.val_natCast r w.length ▸ Nat.mod_le w.length r)

private lemma cyclicGraph_walk_lift {r : ℕ} {u v : ZMod r} (w : (cyclicGraph r).Walk u v)
    (a : ℤ) (ha : (a : ZMod r) = u) :
    ∃ b : ℤ, (b : ZMod r) = v ∧ (a - b).natAbs ≤ w.length := by
  induction w generalizing a with
  | nil => exact ⟨a, ha, by simp⟩
  | @cons x y z hadj w' ih =>
    rw [cyclicGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      cyclicDigraph_adj, cyclicDigraph_adj] at hadj
    rcases hadj.2 with ⟨_, hxy⟩ | ⟨_, hyx⟩
    · obtain ⟨b, hb, hlen⟩ := ih (a + 1) (by push_cast; rw [ha, hxy])
      exact ⟨b, hb, by change (a - b).natAbs ≤ w'.length + 1; omega⟩
    · obtain ⟨b, hb, hlen⟩ := ih (a - 1) (by
        have h : (a - 1 : ZMod r) = y := by rw [ha, hyx]; ring
        simpa using h)
      exact ⟨b, hb, by change (a - b).natAbs ≤ w'.length + 1; omega⟩

/-- On `cyclicDigraph r` and `cyclicGraph r`, symmetric digraph distance and underlying graph
distance coincide unconditionally for all `r : ℕ`. -/
@[simp] theorem edist_cyclicGraph_eq_symmEdist (r : ℕ) (p q : ZMod r) :
    (cyclicGraph r).edist p q = symmEdist (cyclicDigraph r) p q := by
  refine le_antisymm
    (by rw [cyclicGraph_def]; exact edist_toSimpleGraphInclusive_le_symmEdist _ p q) ?_
  rw [SimpleGraph.edist]
  refine le_iInf fun w ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (a : ZMod r) = p := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨p, Int.cast_id⟩
    · have : NeZero r := ⟨hr0⟩; exact ⟨p.val, by simp⟩
  obtain ⟨b, hb, hlen⟩ := cyclicGraph_walk_lift w a ha
  calc
    symmEdist (cyclicDigraph r) p q
        = symmEdist (cyclicDigraph r) (lineToCyclicMorphism r a) (lineToCyclicMorphism r b) := by
          simp [ha, hb]
    _ ≤ symmEdist lineDigraph a b := (lineToCyclicMorphism r).symmEdist_map_le a b
    _ = ((a - b).natAbs : ℕ∞) := symmEdist_lineDigraph a b
    _ ≤ w.length := Nat.cast_le.mpr hlen

private lemma natCast_min_enat (a b : ℕ) : min (a : ℕ∞) (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h), min_eq_left h]
  · rw [min_eq_right (Nat.cast_le.mpr h), min_eq_right h]

private lemma symmEdist_cyclicDigraph_le {r : ℕ} (hr : 2 ≤ r) {p q : ZMod r}
    (hpq : p.val ≤ q.val) :
    symmEdist (cyclicDigraph r) p q =
      (min ((p.val : ℤ) - q.val).natAbs (r - ((p.val : ℤ) - q.val).natAbs) : ℕ) := by
  have : NeZero r := ⟨by omega⟩
  have hplt : p.val < r := ZMod.val_lt p
  have hqlt : q.val < r := ZMod.val_lt q
  rw [symmEdist_def, edist_cyclicDigraph hr p q, edist_cyclicDigraph hr q p, natCast_min_enat]
  congr 1
  by_cases heq : p.val = q.val
  · have hpq_eq := ZMod.val_injective r heq
    subst hpq_eq; simp
  · have hlt : p.val < q.val := lt_of_le_of_ne hpq heq
    have h1 : (q - p).val = q.val - p.val := by
      have hcast : ((q.val - p.val : ℕ) : ZMod r) = q - p := by
        rw [Nat.cast_sub hpq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : (p - q).val = r - (q.val - p.val) := by
      have hsum : (q : ZMod r) + ((r - (q.val - p.val) : ℕ) : ZMod r) = p := by
        calc (q : ZMod r) + ((r - (q.val - p.val) : ℕ) : ZMod r)
            = (q.val : ZMod r) + ((r - (q.val - p.val) : ℕ) : ZMod r) := by
              rw [ZMod.natCast_zmod_val]
          _ = ((q.val + (r - (q.val - p.val)) : ℕ) : ZMod r) := (Nat.cast_add _ _).symm
          _ = ((p.val + r : ℕ) : ZMod r) := by
              rw [show q.val + (r - (q.val - p.val)) = p.val + r by omega]
          _ = p := by rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      rw [← eq_sub_of_add_eq' hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, show ((p.val : ℤ) - q.val).natAbs = q.val - p.val by omega]

/-- Exact circular distance formula on `cyclicDigraph r` (and `cyclicGraph r`) for `2 ≤ r`:
`min |p.val - q.val| (r - |p.val - q.val|)`. -/
theorem symmEdist_cyclicDigraph {r : ℕ} (hr : 2 ≤ r) (p q : ZMod r) :
    symmEdist (cyclicDigraph r) p q =
      (min ((p.val : ℤ) - q.val).natAbs (r - ((p.val : ℤ) - q.val).natAbs) : ℕ) := by
  rcases le_total p.val q.val with hpq | hqp
  · exact symmEdist_cyclicDigraph_le hr hpq
  · rw [symmEdist_comm, symmEdist_cyclicDigraph_le hr hqp,
      show ((q.val : ℤ) - p.val).natAbs = ((p.val : ℤ) - q.val).natAbs by omega]

/-- Exact circular distance formula on `cyclicGraph r` for `2 ≤ r`. -/
theorem edist_cyclicGraph {r : ℕ} (hr : 2 ≤ r) (p q : ZMod r) :
    (cyclicGraph r).edist p q =
      (min ((p.val : ℤ) - q.val).natAbs (r - ((p.val : ℤ) - q.val).natAbs) : ℕ) := by
  rw [edist_cyclicGraph_eq_symmEdist, symmEdist_cyclicDigraph hr]

/-- For `2 ≤ r` and `2 * n ≤ r`, `lineToCyclicMorphism r` is a directed geodesic immersion of
radius `n / 2`. -/
theorem isDirectedGeodesicImmersion_lineToCyclicMorphism_of_two_mul_le {r n : ℕ}
    (hr : 2 ≤ r) (hn : 2 * n ≤ r) :
    (lineToCyclicMorphism r).IsDirectedGeodesicImmersion n := by
  have : NeZero r := ⟨by omega⟩
  intro p q huv
  rw [symmEdist_lineDigraph, Nat.cast_le] at huv
  rw [lineToCyclicMorphism_apply, lineToCyclicMorphism_apply, edist_cyclicDigraph hr,
    edist_lineDigraph]
  by_cases hpq : p ≤ q
  · simp only [hpq, ↓reduceIte]
    let k : ℕ := (q - p).natAbs
    have hsub : (q : ZMod r) - (p : ZMod r) = (k : ZMod r) := by
      rw [show q = p + k by omega]; push_cast; ring
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · simp only [hpq, ↓reduceIte, top_inf_eq]
    let k : ℕ := (p - q).natAbs
    have hsum : (p : ZMod r) + ((r - k : ℕ) : ZMod r) = (q : ZMod r) := by
      rw [show p = q + k by omega, Int.cast_add, Int.cast_natCast, add_assoc, ← Nat.cast_add,
        show k + (r - k) = r by omega, ZMod.natCast_self, add_zero]
    rw [(eq_sub_of_add_eq' hsum).symm, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      min_eq_right (Nat.cast_le.mpr (by omega))]

/-- For `2 ≤ r`, `lineToCyclicMorphism r` is a strong totally geodesic immersion of digraphs of
radius `n / 2` if and only if `2 * n ≤ r`. -/
theorem isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff {r n : ℕ} (hr : 2 ≤ r) :
    (lineToCyclicMorphism r).IsStrongTotallyGeodesicImmersion n ↔ 2 * n ≤ r := by
  refine ⟨fun hφ ↦ ?_, fun hn ↦
    (isDirectedGeodesicImmersion_lineToCyclicMorphism_of_two_mul_le hr
      hn).isStrongTotallyGeodesicImmersion⟩
  by_contra hgt
  let q : ℕ := r / 2 + 1
  have hdistL : symmEdist lineDigraph 0 (q : ℤ) = q := by simp
  have heq := hφ 0 (q : ℤ) (by rw [hdistL]; exact Nat.cast_le.mpr (by omega))
  rw [hdistL, lineToCyclicMorphism_apply, lineToCyclicMorphism_apply, Int.cast_zero,
    Int.cast_natCast] at heq
  have hdistC : symmEdist (cyclicDigraph r) 0 (q : ZMod r) = (r - q : ℕ) := by
    have : NeZero r := ⟨by omega⟩
    by_cases hq_eq : q = r
    · rw [hq_eq, ZMod.natCast_self, symmEdist_self, Nat.sub_self, Nat.cast_zero]
    · rw [symmEdist_cyclicDigraph hr, ZMod.val_zero, ZMod.val_natCast,
        Nat.mod_eq_of_lt (lt_of_le_of_ne (by omega) hq_eq)]
      simp only [Nat.cast_zero]
      rw [show ((0 : ℤ) - (q : ℤ)).natAbs = q by omega, min_eq_right (by omega)]
  have hq_eq_sub : q = r - q := Nat.cast_injective (heq.trans hdistC)
  omega

/-- For `2 ≤ r`, the induced covering morphism `lineGraph → cyclicGraph r` is a strong totally
geodesic immersion of graphs of radius `n / 2` if and only if `2 * n ≤ r`. -/
theorem isStrongTotallyGeodesicImmersion_lineToCyclicGraphMorphism_iff {r n : ℕ} (hr : 2 ≤ r) :
    (lineToCyclicMorphism r).toGraphMorphism.IsStrongTotallyGeodesicImmersion n ↔ 2 * n ≤ r := by
  rw [← isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff hr,
    GraphMorphism.isStrongTotallyGeodesicImmersion_iff,
    DigraphMorphism.isStrongTotallyGeodesicImmersion_iff]
  refine forall₂_congr fun p q ↦ ?_
  rw [DigraphMorphism.toGraphMorphism_apply, DigraphMorphism.toGraphMorphism_apply,
    ← lineGraph_def, ← cyclicGraph_def, edist_lineGraph, edist_cyclicGraph_eq_symmEdist,
    symmEdist_lineDigraph]

/-- For `1 ≤ r`, `lineToCyclicMorphism r` is not injective (and hence not a strong totally geodesic
embedding), showing that strong totally geodesic immersions need not be injective on vertices. -/
theorem not_injective_lineToCyclicMorphism {r : ℕ} (hr : 1 ≤ r) :
    ¬ Injective (lineToCyclicMorphism r) := fun hinj ↦ by
  have heq : (0 : ℤ) = (r : ℤ) := hinj (by simp)
  omega

/-- Infinite zigzag digraph `\vec Z` on `ℤ` with arcs `2l → 2l - 1` and `2l → 2l + 1`. -/
def zigzagDigraph : Digraph ℤ where Adj p q := Even p ∧ (q = p - 1 ∨ q = p + 1)
lemma zigzagDigraph_def :
    zigzagDigraph = ⟨fun p q : ℤ ↦ Even p ∧ (q = p - 1 ∨ q = p + 1)⟩ := rfl
@[simp] theorem zigzagDigraph_adj (p q : ℤ) :
    zigzagDigraph.Adj p q ↔ Even p ∧ (q = p - 1 ∨ q = p + 1) := .rfl
theorem isLoopless_zigzagDigraph : zigzagDigraph.IsLoopless :=
  fun _ h ↦ by rw [zigzagDigraph_adj] at h; omega

/-- The inclusive underlying simple graph of `zigzagDigraph` equals `lineGraph`. -/
@[simp] theorem toSimpleGraphInclusive_zigzagDigraph :
    zigzagDigraph.toSimpleGraphInclusive = lineGraph := by
  ext p q
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, zigzagDigraph_adj,
    lineGraph_adj, Int.even_iff]
  omega

private lemma zigzagDigraph_walk_length_le_one {p q : ℤ}
    (w : TauCeti.ArrowWalk zigzagDigraph.AdjHom p q) : w.length ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le 1
  | @cons y _ w' e =>
    cases w' with
    | nil => exact le_rfl
    | @cons x _ _ e' =>
      have hx_adj := (zigzagDigraph_adj _ _).mp e'.down
      have hy_adj := (zigzagDigraph_adj _ _).mp e.down
      have hx := Int.even_iff.mp hx_adj.1
      have hy := Int.even_iff.mp hy_adj.1
      rcases hx_adj.2 with rfl | rfl <;> omega

/-- Exact symmetric distance formula on `zigzagDigraph`: `0` on the diagonal, `1` on adjacent
integers, and `⊤` at distance `≥ 2`. -/
theorem symmEdist_zigzagDigraph (p q : ℤ) :
    symmEdist zigzagDigraph p q =
      if p = q then 0 else if (p - q).natAbs = 1 then 1 else ⊤ := by
  split_ifs with hpq habs
  · subst hpq; simp
  · refine symmEdist_eq_one_iff.mpr ?_
    rw [toSimpleGraphInclusive_zigzagDigraph, lineGraph_adj]; omega
  · rw [symmEdist_def, min_eq_top]
    have htop : ∀ {a b : ℤ}, a ≠ b → (a - b).natAbs ≠ 1 → zigzagDigraph.edist a b = ⊤ := by
      intro a b hab hdiff
      by_contra hne
      obtain ⟨w, _⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hne
      have hle1 := zigzagDigraph_walk_length_le_one w
      interval_cases hlen : w.length
      · exact hab (@Quiver.Path.eq_of_length_zero ℤ ⟨zigzagDigraph.AdjHom⟩ a b w hlen)
      · cases w with
        | nil => simp at hlen
        | @cons x _ w' e =>
          have hw0 : TauCeti.ArrowWalk.length w' = 0 := by
            change TauCeti.ArrowWalk.length w' + 1 = 1 at hlen; omega
          have hax : a = x := @Quiver.Path.eq_of_length_zero ℤ ⟨zigzagDigraph.AdjHom⟩ a x w' hw0
          have hadj := (zigzagDigraph_adj _ _).mp (hax ▸ e.down)
          rcases hadj.2 with rfl | rfl <;> omega
    exact ⟨htop hpq habs, htop (Ne.symm hpq) (by omega)⟩

/-- Directed 2-vertex segment digraph `\vec I_2` on `Fin 2` with unique arc `0 → 1`. -/
def segmentDigraph : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1
lemma segmentDigraph_def : segmentDigraph = ⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ := rfl
@[simp] theorem segmentDigraph_adj (u v : Fin 2) :
    segmentDigraph.Adj u v ↔ u = 0 ∧ v = 1 := .rfl
theorem isLoopless_segmentDigraph : segmentDigraph.IsLoopless :=
  fun u h ↦ by fin_cases u <;> simp at h

@[simp] theorem toSimpleGraphInclusive_segmentDigraph :
    segmentDigraph.toSimpleGraphInclusive = ⊤ := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, segmentDigraph_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

@[simp] theorem symmEdist_segmentDigraph_zero_one : symmEdist segmentDigraph 0 1 = 1 :=
  symmEdist_eq_one_iff.mpr (by simp)

/-- Canonical folding morphism `zigzagDigraph → segmentDigraph` sending even integers to `0` and
odd integers to `1`. -/
def zigzagToSegmentMorphism : DigraphMorphism zigzagDigraph segmentDigraph where
  toFun p := if p % 2 = 0 then 0 else 1
  map_adj' p q h := by
    rw [zigzagDigraph_adj] at h
    have hp : p % 2 = 0 := Int.even_iff.mp h.1
    have hq : q % 2 ≠ 0 := by rcases h.2 with rfl | rfl <;> omega
    simp [hp, hq]

@[simp] theorem zigzagToSegmentMorphism_apply (p : ℤ) :
    zigzagToSegmentMorphism p = if p % 2 = 0 then 0 else 1 := rfl
theorem zigzagToSegmentMorphism_mul_two (l : ℤ) : zigzagToSegmentMorphism (2 * l) = 0 := by simp
theorem zigzagToSegmentMorphism_mul_two_add_one (l : ℤ) :
    zigzagToSegmentMorphism (2 * l + 1) = 1 := by simp

/-- `zigzagToSegmentMorphism` is a strong totally geodesic immersion of digraphs of radius `n / 2`
for every `n : ℕ`. -/
theorem isStrongTotallyGeodesicImmersion_zigzagToSegmentMorphism (n : ℕ) :
    zigzagToSegmentMorphism.IsStrongTotallyGeodesicImmersion n := by
  rw [DigraphMorphism.isStrongTotallyGeodesicImmersion_iff]
  intro p q hle
  rw [symmEdist_zigzagDigraph] at hle ⊢
  split_ifs at hle ⊢ with hpq habs
  · subst hpq; simp
  · have hne : zigzagToSegmentMorphism p ≠ zigzagToSegmentMorphism q := by
      simp only [zigzagToSegmentMorphism_apply]; split_ifs <;> omega
    have hadj : segmentDigraph.toSimpleGraphInclusive.Adj (zigzagToSegmentMorphism p)
        (zigzagToSegmentMorphism q) := by
      rw [toSimpleGraphInclusive_segmentDigraph]; exact hne
    exact (symmEdist_eq_one_iff.mpr hadj).symm
  · exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))

/-- `zigzagDigraph` is not digraph-path-connected, and `zigzagToSegmentMorphism` is not a strong
totally geodesic embedding despite being an immersion of radius `n / 2` for every `n : ℕ`. -/
theorem not_isDigraphPathConnected_zigzagDigraph_and_not_embedding :
    ¬ IsDigraphPathConnected zigzagDigraph ∧
      ¬ zigzagToSegmentMorphism.IsStrongTotallyGeodesicEmbedding := by
  have h02 : symmEdist zigzagDigraph 0 2 = ⊤ := by rw [symmEdist_zigzagDigraph]; decide
  refine ⟨fun hc ↦ (isDigraphPathConnected_iff.mp hc) 0 2 h02, fun hemb ↦ ?_⟩
  have h := (DigraphMorphism.isStrongTotallyGeodesicEmbedding_iff.mp hemb) 0 2
  have h0 : zigzagToSegmentMorphism 0 = 0 := by simp
  have h2 : zigzagToSegmentMorphism 2 = 0 := by simp
  rw [h02, h0, h2, symmEdist_self] at h
  exact ENat.top_ne_zero h

/-- On inclusive underlying simple graphs, `zigzagToSegmentMorphism.toGraphMorphism` is a strong
totally geodesic immersion of radius `n / 2` if and only if `n ≤ 1`. -/
theorem isStrongTotallyGeodesicImmersion_zigzagToSegmentGraphMorphism_iff (n : ℕ) :
    zigzagToSegmentMorphism.toGraphMorphism.IsStrongTotallyGeodesicImmersion n ↔ n ≤ 1 := by
  rw [GraphMorphism.isStrongTotallyGeodesicImmersion_iff]
  refine ⟨fun hψ ↦ ?_, fun hn p q hpq ↦ ?_⟩
  · by_contra hgt
    have h02 : zigzagDigraph.toSimpleGraphInclusive.edist 0 2 = ((2 : ℕ) : ℕ∞) := by simp
    have h2n : ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr (by omega)
    have heq := hψ 0 2 (h02 ▸ h2n)
    have hmap : segmentDigraph.toSimpleGraphInclusive.edist (zigzagToSegmentMorphism 0)
        (zigzagToSegmentMorphism 2) = 0 := by simp
    rw [h02, DigraphMorphism.toGraphMorphism_apply, DigraphMorphism.toGraphMorphism_apply,
      hmap] at heq
    exact absurd heq (by decide)
  · rw [DigraphMorphism.toGraphMorphism_apply, DigraphMorphism.toGraphMorphism_apply]
    rw [toSimpleGraphInclusive_zigzagDigraph, edist_lineGraph] at hpq ⊢
    rw [Nat.cast_le] at hpq
    have hpq' : (p - q).natAbs ≤ 1 := hpq.trans hn
    interval_cases habs : (p - q).natAbs
    · rcases show p = q by omega with rfl; simp
    · have hne : zigzagToSegmentMorphism p ≠ zigzagToSegmentMorphism q := by
        simp only [zigzagToSegmentMorphism_apply]; split_ifs <;> omega
      rw [toSimpleGraphInclusive_segmentDigraph, SimpleGraph.edist_eq_one_iff_adj.mpr hne,
        Nat.cast_one]

/-- Counterexample (a) to the triangle inequality for `symmEdist`: on `zigzagDigraph`,
`d(0, 1) + d(1, 2) = 1 + 1 = 2 < ⊤ = d(0, 2)`. -/
theorem symmEdist_zigzagDigraph_not_triangle :
    symmEdist zigzagDigraph 0 1 = 1 ∧
      symmEdist zigzagDigraph 1 2 = 1 ∧
      symmEdist zigzagDigraph 0 2 = ⊤ ∧
      symmEdist zigzagDigraph 0 1 + symmEdist zigzagDigraph 1 2 < symmEdist zigzagDigraph 0 2 := by
  have h01 : symmEdist zigzagDigraph 0 1 = 1 := by rw [symmEdist_zigzagDigraph]; decide
  have h12 : symmEdist zigzagDigraph 1 2 = 1 := by rw [symmEdist_zigzagDigraph]; decide
  have h02 : symmEdist zigzagDigraph 0 2 = ⊤ := by rw [symmEdist_zigzagDigraph]; decide
  exact ⟨h01, h12, h02, by rw [h01, h12, h02]; exact ENat.natCast_lt_top 2⟩

/-- Explicit 4-vertex strongly connected loopless digraph with arcs `1 → 0`, `1 → 2`, `0 → 3`,
`2 → 3`, and `3 → 1`, refuting the triangle inequality for finite-valued `symmEdist`. -/
def diamondCycleFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
lemma diamondCycleFinFour_def :
    diamondCycleFinFour =
      ⟨fun u v : Fin 4 ↦
        (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)⟩ := rfl
@[simp] theorem diamondCycleFinFour_adj (u v : Fin 4) :
    diamondCycleFinFour.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := .rfl

private lemma diamondCycleFinFour_edist_gt_two {a b : Fin 4} (hab : a ≠ b)
    (hnadj : ¬ diamondCycleFinFour.Adj a b)
    (hn2 : ∀ x : Fin 4, ¬ (diamondCycleFinFour.Adj a x ∧ diamondCycleFinFour.Adj x b)) :
    (3 : ℕ∞) ≤ diamondCycleFinFour.edist a b := by
  by_contra hlt
  have hle2 : diamondCycleFinFour.edist a b ≤ (2 : ℕ) := by
    cases hed : diamondCycleFinFour.edist a b with
    | top => exact absurd le_top (hed ▸ hlt)
    | coe k =>
      have hk : k < 3 := by exact_mod_cast lt_of_not_ge (hed ▸ hlt)
      exact Nat.cast_le.mpr (by omega)
  obtain ⟨w, hw⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hle2
  cases w with
  | nil => exact hab rfl
  | @cons x _ w₁ e₁ =>
    cases w₁ with
    | nil => exact hnadj e₁.down
    | @cons y _ w₂ e₂ =>
      have hw₂ : TauCeti.ArrowWalk.length w₂ = 0 := by
        change TauCeti.ArrowWalk.length w₂ + 1 + 1 ≤ 2 at hw; omega
      have hay : a = y := @Quiver.Path.eq_of_length_zero (Fin 4) ⟨diamondCycleFinFour.AdjHom⟩ a y
        w₂ hw₂
      exact hn2 x ⟨hay ▸ e₂.down, e₁.down⟩

/-- Counterexample (b) to the triangle inequality for finite-valued `symmEdist`:
`diamondCycleFinFour` is finite, loopless, and strongly connected, yet satisfies
`d(0, 1) = 1`, `d(1, 2) = 1`, and `d(0, 2) = 3 > 1 + 1`. -/
theorem symmEdist_diamondCycleFinFour_not_triangle :
    diamondCycleFinFour.IsLoopless ∧
      diamondCycleFinFour.IsStronglyConnected ∧
      symmEdist diamondCycleFinFour 0 1 = 1 ∧
      symmEdist diamondCycleFinFour 1 2 = 1 ∧
      symmEdist diamondCycleFinFour 0 2 = 3 ∧
      symmEdist diamondCycleFinFour 0 1 + symmEdist diamondCycleFinFour 1 2 <
        symmEdist diamondCycleFinFour 0 2 := by
  have hloop : diamondCycleFinFour.IsLoopless := fun v h ↦ by fin_cases v <;> simp at h
  have h10 : diamondCycleFinFour.Adj 1 0 := by simp
  have h12 : diamondCycleFinFour.Adj 1 2 := by simp
  have h03 : diamondCycleFinFour.Adj 0 3 := by simp
  have h23 : diamondCycleFinFour.Adj 2 3 := by simp
  have h31 : diamondCycleFinFour.Adj 3 1 := by simp
  have hto1 : ∀ u : Fin 4, ReflTransGen diamondCycleFinFour.Adj u 1 := fun u ↦ by
    fin_cases u
    exacts [(ReflTransGen.single h03).tail h31, .refl, (ReflTransGen.single h23).tail h31,
      .single h31]
  have hfrom1 : ∀ v : Fin 4, ReflTransGen diamondCycleFinFour.Adj 1 v := fun v ↦ by
    fin_cases v
    exacts [.single h10, .refl, .single h12, (ReflTransGen.single h10).tail h03]
  have hd01 : symmEdist diamondCycleFinFour 0 1 = 1 :=
    (symmEdist_eq_one_iff_adj_or_adj hloop).mpr (.inr h10)
  have hd12 : symmEdist diamondCycleFinFour 1 2 = 1 :=
    (symmEdist_eq_one_iff_adj_or_adj hloop).mpr (.inl h12)
  have he02 : diamondCycleFinFour.edist 0 2 = 3 := le_antisymm
    ((Digraph.edist_le_length ((((TauCeti.ArrowWalk.nil 0).cons ⟨h03⟩).cons ⟨h31⟩).cons
      ⟨h12⟩)).trans_eq rfl)
    (diamondCycleFinFour_edist_gt_two (by decide) (by simp) fun x ↦ by fin_cases x <;> simp)
  have he20 : diamondCycleFinFour.edist 2 0 = 3 := le_antisymm
    ((Digraph.edist_le_length ((((TauCeti.ArrowWalk.nil 2).cons ⟨h23⟩).cons ⟨h31⟩).cons
      ⟨h10⟩)).trans_eq rfl)
    (diamondCycleFinFour_edist_gt_two (by decide) (by simp) fun x ↦ by fin_cases x <;> simp)
  have hd02 : symmEdist diamondCycleFinFour 0 2 = 3 := by rw [symmEdist_def, he02, he20, min_self]
  exact ⟨hloop, fun u v ↦ (hto1 u).trans (hfrom1 v), hd01, hd12, hd02,
    by rw [hd01, hd12, hd02]; decide⟩

end ExamplesAndSemimetric

end Papers.arxiv_2504_15126
