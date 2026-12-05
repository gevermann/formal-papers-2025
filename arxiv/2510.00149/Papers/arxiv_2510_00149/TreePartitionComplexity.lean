module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2510_00149.OddTree
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Rooted Odd-Tree $P_3$-and-$K_2$ Edge Partition

This module formalizes under standard Lean axioms the deterministic polynomial-time computability
of the rooted odd-tree $P_3$-and-$K_2$ edge partition from Porte, Sandeep, and Santra, *Improved
upper bounds on color reversal by local inversions* (`arXiv:2510.00149v1`).

Given a finite graph `G` on `Fin n` and a designated root `r : Fin n`, a greedy sibling-leaf
peeling algorithm repeatedly locates two distinct non-root active leaves `u, w` sharing a common
active neighbor `c`, records the $P_3$ piece `(u, c, w)`, and deletes `u, w` from the active vertex
set; after `(n - 2) / 2` rounds, the sole remaining active neighbor `v` of `r` forms the root $K_2$
piece `{r, v}`. In any tree, every non-root leaf adjacent to `c` is automatically a child of `c`
with respect to `r`, so no breadth-first distance array is required.

## Main declarations

- `Papers.arxiv_2510_00149.RootedFinGraph` and
  `Papers.arxiv_2510_00149.encodeRootedFinGraph`: canonical carrier of finite simple graphs on
  `Fin n` with a designated root vertex and injective product encoding over `Bool ⊕ Unit`.
- `Papers.arxiv_2510_00149.FinOddTreeP3Witness`,
  `Papers.arxiv_2510_00149.encodeFinVertex`, and
  `Papers.arxiv_2510_00149.encodeFinOddTreeP3Witness`: canonical witness bundle for rooted
  $P_3$-and-$K_2$ partitions on `Fin n` and injective one-hot bit-string encoding.
- `Papers.arxiv_2510_00149.computeOddTreePartition` and
  `Papers.arxiv_2510_00149.computeOddTreeP3Partition`: total deterministic greedy sibling-leaf
  peeling maps from `RootedFinGraph` to dependent partition pairs and `FinOddTreeP3Witness`.
- `Papers.arxiv_2510_00149.computableInPolyTime_computeOddTreeP3Partition`: multi-stack Turing
  machine polynomial-time computability of `computeOddTreeP3Partition`.
- `Papers.arxiv_2510_00149.computeOddTreeP3Partition_isOddTreeP3Partition` and
  `Papers.arxiv_2510_00149.exists_computableInPolyTime_oddTreeP3Partition`: soundness of the
  computed partition on every rooted odd tree, together with the dependent-signature existence
  statement and non-vacuity verification on the 6-vertex benchmark tree `fig4Tree`.

## Source correspondence

- `\label{lem_p3_partition}` (item iv, lines 377–385 and 464–479 of `kumud.tex`):
  `computableInPolyTime_computeOddTreeP3Partition`,
  `computeOddTreeP3Partition_isOddTreeP3Partition`,
  `exists_computableInPolyTime_oddTreeP3Partition`.
- `\label{partition}` (6-vertex benchmark witness):
  `fig4Tree_computeOddTreeP3Partition_isOddTreeP3Partition`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2510_00149

@[expose] public section

/-! ### Canonical rooted finite graph carrier and injective encoding -/

/-- Canonical carrier of finite simple graphs on `Fin n` equipped with a designated root vertex
`r : Fin n`. -/
abbrev RootedFinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n) × Fin n

/-- Definitional unfolding of `RootedFinGraph`. -/
theorem rootedFinGraph_def :
    RootedFinGraph = (Σ n : ℕ, SimpleGraph (Fin n) × Fin n) := rfl

/-- Canonical encoding of `R : RootedFinGraph` as the disjoint-sum product list pairing the
$n \times n$ adjacency-matrix bit-string of `⟨R.1, R.2.1⟩` with the unary encoding of `R.2.2.val`.
Since `R.2.2.val < R.1 ≤ R.1 * R.1`, the unary root suffix is at most linear in the graph encoding
length. -/
noncomputable def encodeRootedFinGraph (R : RootedFinGraph) : List (Bool ⊕ Unit) :=
  Computability.encodeProdList SimpleGraph.encodeFinGraph Computability.unaryUnit
    (⟨R.1, R.2.1⟩, R.2.2.1)

/-- Definitional unfolding of `encodeRootedFinGraph`. -/
theorem encodeRootedFinGraph_def (R : RootedFinGraph) :
    encodeRootedFinGraph R =
      Computability.encodeProdList SimpleGraph.encodeFinGraph Computability.unaryUnit
        (⟨R.1, R.2.1⟩, R.2.2.1) := rfl

/-- Encoding length of `encodeRootedFinGraph R`. -/
@[simp, grind =]
theorem length_encodeRootedFinGraph (R : RootedFinGraph) :
    (encodeRootedFinGraph R).length = R.1 * R.1 + R.2.2.1 := by
  simp [encodeRootedFinGraph]

/-- The canonical encoding `encodeRootedFinGraph` is injective on `RootedFinGraph`. -/
theorem encodeRootedFinGraph_injective : Function.Injective encodeRootedFinGraph := by
  rintro ⟨n₁, G₁, r₁⟩ ⟨n₂, G₂, r₂⟩ h
  have hL : (encodeRootedFinGraph ⟨n₁, G₁, r₁⟩).filterMap Sum.getLeft? =
      (encodeRootedFinGraph ⟨n₂, G₂, r₂⟩).filterMap Sum.getLeft? :=
    congrArg (List.filterMap Sum.getLeft?) h
  have hR : (encodeRootedFinGraph ⟨n₁, G₁, r₁⟩).filterMap Sum.getRight? =
      (encodeRootedFinGraph ⟨n₂, G₂, r₂⟩).filterMap Sum.getRight? :=
    congrArg (List.filterMap Sum.getRight?) h
  simp only [encodeRootedFinGraph, Computability.encodeProdList_apply, List.filterMap_append,
    List.filterMap_map, Function.comp_def, Sum.getLeft?_inl, List.filterMap_some,
    Sum.getLeft?_inr, List.filterMap_none, List.append_nil,
    Sum.getRight?_inl, Sum.getRight?_inr, List.nil_append] at hL hR
  have hG := SimpleGraph.encodeFinGraph_injective hL
  have hn : n₁ = n₂ := congrArg Sigma.fst hG
  subst hn
  have hG_eq : G₁ = G₂ := eq_of_heq (Sigma.mk.inj hG).2
  subst hG_eq
  have hr_val : r₁.1 = r₂.1 := by
    simpa [Computability.length_unaryUnit] using congrArg List.length hR
  exact congrArg (fun r ↦ (⟨n₁, G₁, r⟩ : RootedFinGraph)) (Fin.ext hr_val)

/-! ### Canonical output witness carrier and injective bit-string encoding -/

/-- Bundled output witness for a rooted odd-tree $P_3$-and-$K_2$ partition on `Fin numVertices`,
recording the vertex count `numVertices`, the partner vertex `partner` forming the root $K_2$
piece `{r, partner}`, and the `(numVertices - 2) / 2` triples `(u_i, c_i, w_i)` forming the
child-pair $P_3$ pieces. -/
structure FinOddTreeP3Witness where
  /-- Number of vertices `n` of the underlying graph. -/
  numVertices : ℕ
  /-- Partner vertex `v` forming the root $K_2$ piece `{r, v}`. -/
  partner : Fin numVertices
  /-- Family of `(n - 2) / 2` child-pair $P_3$ pieces `(u_i, c_i, w_i)`. -/
  pieces : Fin ((numVertices - 2) / 2) → Fin numVertices × Fin numVertices × Fin numVertices

/-- Extensionality for `FinOddTreeP3Witness`. -/
@[ext]
theorem FinOddTreeP3Witness.ext {W₁ W₂ : FinOddTreeP3Witness}
    (hn : W₁.numVertices = W₂.numVertices)
    (hp : HEq W₁.partner W₂.partner)
    (hq : HEq W₁.pieces W₂.pieces) : W₁ = W₂ := by
  rcases W₁ with ⟨n₁, p₁, q₁⟩
  rcases W₂ with ⟨n₂, p₂, q₂⟩
  dsimp only at hn hp hq
  subst hn
  rw [eq_of_heq hp, eq_of_heq hq]

/-- Length-`n` one-hot Boolean encoding of a vertex `x : Fin n`, having `true` solely at index
`x.val`. -/
def encodeFinVertex {n : ℕ} (x : Fin n) : List Bool :=
  (List.range n).map fun j ↦ decide (j = x.1)

/-- Definitional unfolding of `encodeFinVertex`. -/
theorem encodeFinVertex_def {n : ℕ} (x : Fin n) :
    encodeFinVertex x = (List.range n).map fun j ↦ decide (j = x.1) := rfl

/-- The one-hot encoding of `x : Fin n` has length `n`. -/
@[simp, grind =]
theorem length_encodeFinVertex {n : ℕ} (x : Fin n) :
    (encodeFinVertex x).length = n := by
  simp [encodeFinVertex]

/-- The one-hot vertex encoding `encodeFinVertex` is injective on `Fin n`. -/
theorem encodeFinVertex_injective {n : ℕ} : Function.Injective (@encodeFinVertex n) := by
  intro x y h
  have hx : x.1 < (encodeFinVertex x).length := by simp
  have hget : (encodeFinVertex x)[x.1]'hx = (encodeFinVertex y)[x.1]'(h ▸ hx) := by simp [h]
  simp only [encodeFinVertex, List.getElem_map, List.getElem_range, decide_true,
    eq_comm (a := true), decide_eq_true_eq] at hget
  exact Fin.ext hget

/-- Canonical bit-string encoding of `W : FinOddTreeP3Witness` concatenating the length-`n` one-hot
block of `W.partner` with the `(n - 2) / 2` triples of length-`n` one-hot blocks for each $P_3$
piece `(u_i, c_i, w_i)` (`n = W.numVertices`). -/
def encodeFinOddTreeP3Witness (W : FinOddTreeP3Witness) : List Bool :=
  encodeFinVertex W.partner ++
    (List.finRange ((W.numVertices - 2) / 2)).flatMap fun i ↦
      encodeFinVertex (W.pieces i).1 ++
        encodeFinVertex (W.pieces i).2.1 ++
        encodeFinVertex (W.pieces i).2.2

/-- Definitional unfolding of `encodeFinOddTreeP3Witness`. -/
theorem encodeFinOddTreeP3Witness_def (W : FinOddTreeP3Witness) :
    encodeFinOddTreeP3Witness W =
      encodeFinVertex W.partner ++
        (List.finRange ((W.numVertices - 2) / 2)).flatMap fun i ↦
          encodeFinVertex (W.pieces i).1 ++
            encodeFinVertex (W.pieces i).2.1 ++
            encodeFinVertex (W.pieces i).2.2 := rfl

end

public section

private lemma encodeFinGraph_getD {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (i.1 * n + j.1) false =
      (let _ := Classical.decRel G.Adj; decide (G.Adj i j)) := by
  classical
  let f : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ decide (G.Adj a b)
  have hlen : ∀ a, (f a).length = n := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * n + j.1 - (f a).length = k * n + j.1 := by
          rw [hlen, Nat.add_one_mul]; lia
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hidx : i.1 * n + j.1 < (SimpleGraph.encodeFinGraph ⟨n, G⟩).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  rw [List.getD_eq_getElem _ _ hidx]
  simpa [SimpleGraph.encodeFinGraph_def, f] using haux (List.finRange n) i.1 (by simp)

private def encodeTriple {n : ℕ} (t : Fin n × Fin n × Fin n) : List Bool :=
  encodeFinVertex t.1 ++ encodeFinVertex t.2.1 ++ encodeFinVertex t.2.2

private lemma length_encodeTriple {n : ℕ} (t : Fin n × Fin n × Fin n) :
    (encodeTriple t).length = 3 * n := by
  simp only [encodeTriple, List.length_append, length_encodeFinVertex]
  lia

private lemma encodeTriple_injective {n : ℕ} : Function.Injective (@encodeTriple n) := by
  rintro ⟨u₁, c₁, w₁⟩ ⟨u₂, c₂, w₂⟩ h
  simp only [encodeTriple] at h
  have h12_w := List.append_inj h (by simp)
  have h1_2 := List.append_inj h12_w.1 (by simp)
  rw [encodeFinVertex_injective h1_2.1, encodeFinVertex_injective h1_2.2,
    encodeFinVertex_injective h12_w.2]

/-- Encoding length of `encodeFinOddTreeP3Witness W`. -/
@[simp, grind =]
theorem length_encodeFinOddTreeP3Witness (W : FinOddTreeP3Witness) :
    (encodeFinOddTreeP3Witness W).length =
      W.numVertices + 3 * W.numVertices * ((W.numVertices - 2) / 2) := by
  have hchunk : ∀ i : Fin ((W.numVertices - 2) / 2),
      (encodeFinVertex (W.pieces i).1 ++
        encodeFinVertex (W.pieces i).2.1 ++
        encodeFinVertex (W.pieces i).2.2).length = 3 * W.numVertices :=
    fun i ↦ length_encodeTriple (W.pieces i)
  rw [encodeFinOddTreeP3Witness, List.length_append, length_encodeFinVertex, List.length_flatMap,
    List.map_congr_left (fun i _ ↦ hchunk i), List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul, Nat.mul_comm]

private lemma strictMono_witnessLen :
    StrictMono (fun n : ℕ ↦ n + 3 * n * ((n - 2) / 2)) := by
  intro a b hab
  have h1 : 3 * a ≤ 3 * b := Nat.mul_le_mul_left 3 hab.le
  have h2 : (a - 2) / 2 ≤ (b - 2) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hab.le 2)
  exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul h1 h2)

/-- The canonical output encoding `encodeFinOddTreeP3Witness` is injective. -/
theorem encodeFinOddTreeP3Witness_injective : Function.Injective encodeFinOddTreeP3Witness := by
  rintro ⟨n₁, p₁, pcs₁⟩ ⟨n₂, p₂, pcs₂⟩ h
  have hlen : n₁ + 3 * n₁ * ((n₁ - 2) / 2) = n₂ + 3 * n₂ * ((n₂ - 2) / 2) := by
    simpa [length_encodeFinOddTreeP3Witness] using congrArg List.length h
  have hn : n₁ = n₂ := strictMono_witnessLen.injective hlen
  subst hn
  simp only [encodeFinOddTreeP3Witness] at h
  obtain ⟨hp, hflat⟩ := List.append_inj h (by simp)
  obtain rfl : p₁ = p₂ := encodeFinVertex_injective hp
  have hchunks : ∀ (L : List (Fin ((n₁ - 2) / 2))),
      L.flatMap (fun i ↦ encodeTriple (pcs₁ i)) = L.flatMap (fun i ↦ encodeTriple (pcs₂ i)) →
      ∀ i ∈ L, pcs₁ i = pcs₂ i := by
    intro L
    induction L with
    | nil => intro _ i hi; cases hi
    | cons a as ih =>
      intro hEq i hi
      simp only [List.flatMap_cons] at hEq
      obtain ⟨ha, has⟩ := List.append_inj hEq (by rw [length_encodeTriple, length_encodeTriple])
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact encodeTriple_injective ha
      · exact ih has i hmem
  have hpcs : pcs₁ = pcs₂ := funext fun i ↦ hchunks _ hflat i (List.mem_finRange i)
  rw [hpcs]

/-! ### Greedy sibling-leaf peeling algorithm and bit-state correspondence -/

/-- Bounded minimum-index search: returns the least `i < bound x` satisfying `P (x, i) = true`, or
`bound x` if no such index exists. -/
private def findLt {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) : ℕ :=
  ((List.range (bound x)).filter
    fun i ↦ (List.range (i + 1)).all fun j ↦ !P (x, j)).length

private lemma findLt_congr {α β : Type} {b₁ : α → ℕ} {b₂ : β → ℕ}
    {P₁ : α × ℕ → Bool} {P₂ : β × ℕ → Bool} {x₁ : α} {x₂ : β}
    (hb : b₁ x₁ = b₂ x₂) (hP : ∀ j < b₁ x₁, P₁ (x₁, j) = P₂ (x₂, j)) :
    findLt b₁ P₁ x₁ = findLt b₂ P₂ x₂ := by
  dsimp only [findLt]
  rw [← hb]
  congr 1
  refine List.filter_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
    rw [List.mem_range] at hj
    rw [hP j (by lia)]

private lemma count_range_lt (B m : ℕ) (hm : m ≤ B) :
    ((List.range B).filter fun i ↦ decide (i < m)).length = m := by
  induction B with
  | zero => simp [show m = 0 by lia]
  | succ B ih =>
    by_cases h : m ≤ B
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (B < m) = false by simp; lia]
      simpa using ih h
    · obtain rfl : m = B + 1 := by lia
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma findLt_spec_of_exists {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α)
    (hex : ∃ i < bound x, P (x, i) = true) :
    findLt bound P x < bound x ∧ P (x, findLt bound P x) = true := by
  classical
  have hex' : ∃ i, i < bound x ∧ P (x, i) = true :=
    let ⟨i, hi, hp⟩ := hex; ⟨i, hi, hp⟩
  let m := Nat.find hex'
  have hm : m < bound x ∧ P (x, m) = true := Nat.find_spec hex'
  have hmin : ∀ j < m, P (x, j) = false := fun j hj ↦ by
    have hnot := Nat.find_min hex' hj
    cases hpj : P (x, j)
    · rfl
    · exact False.elim (hnot ⟨by lia, hpj⟩)
  have hfilt : (List.range (bound x)).filter
        (fun i ↦ (List.range (i + 1)).all fun j ↦ !P (x, j)) =
      (List.range (bound x)).filter (fun i ↦ decide (i < m)) := by
    refine List.filter_congr fun i _ ↦ ?_
    by_cases him : i < m
    · simp only [decide_eq_true him, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact fun j hj ↦ hmin j (by lia)
    · simp only [decide_eq_false him, Bool.eq_false_iff, ne_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', not_forall]
      exact ⟨m, by lia, by simp [hm.2]⟩
  have heq : findLt bound P x = m := by
    dsimp only [findLt]
    rw [hfilt]
    exact count_range_lt (bound x) m hm.1.le
  rw [heq]
  exact hm

private noncomputable def adjBit (R : RootedFinGraph) (a b : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph ⟨R.1, R.2.1⟩).getD (a * R.1 + b) false

private noncomputable def activeDegBits (R : RootedFinGraph) (state : List Bool) (v : ℕ) : ℕ :=
  ((List.range R.1).filter fun y ↦ state.getD y false && adjBit R v y).length

private noncomputable def validTripleAt (R : RootedFinGraph) (state : List Bool) (idx : ℕ) : Bool :=
  let n := R.1
  let r := R.2.2.1
  let c := (idx / n) / n
  let u := (idx / n) % n
  let w := idx % n
  state.getD c false && state.getD u false && state.getD w false &&
    decide (u < w) && decide (u ≠ r) && decide (w ≠ r) &&
    adjBit R c u && adjBit R c w &&
    decide (activeDegBits R state u = 1) && decide (activeDegBits R state w = 1)

private noncomputable def validPartnerAt (R : RootedFinGraph) (state : List Bool) (v : ℕ) : Bool :=
  state.getD v false && decide (v ≠ R.2.2.1) && adjBit R R.2.2.1 v

private def oneHotNat (n x : ℕ) : List Bool :=
  (List.range n).map fun j ↦ decide (j = x)

private noncomputable def stepState (R : RootedFinGraph) (state : List Bool) : List Bool :=
  let n := R.1
  let r := R.2.2.1
  let B := n * n * n
  let idx := findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
    (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, state)
  if decide (idx < B) then
    let c := (idx / n) / n
    let u := (idx / n) % n
    let w := idx % n
    ((state.set u false).set w false) ++
      (oneHotNat n u ++ oneHotNat n c ++ oneHotNat n w)
  else
    state ++ (oneHotNat n r ++ oneHotNat n r ++ oneHotNat n r)

private lemma length_stepState (R : RootedFinGraph) (state : List Bool) :
    (stepState R state).length = state.length + 3 * R.1 := by
  dsimp only [stepState]
  split_ifs <;> simp only [List.length_append, List.length_set, oneHotNat, List.length_map,
    List.length_range] <;> lia

private noncomputable def rawPartitionBits (R : RootedFinGraph) : List Bool :=
  let n := R.1
  let k := (n - 2) / 2
  let finalState := Computability.iterUnary
    (fun p : (RootedFinGraph × ℕ) × List Bool ↦ stepState p.1.1 p.2)
    (fun R' ↦ List.replicate R'.1 true) R k
  let vIdx := findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
    (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, finalState)
  let partnerNat := if decide (vIdx < n) then vIdx else R.2.2.1
  oneHotNat n partnerNat ++ finalState.drop n

private def maskOfFinset {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun x ↦ decide (x ∈ S)

private lemma length_maskOfFinset {n : ℕ} (S : Finset (Fin n)) :
    (maskOfFinset S).length = n := by
  simp [maskOfFinset]

private lemma maskOfFinset_univ (n : ℕ) :
    maskOfFinset (Finset.univ : Finset (Fin n)) = List.replicate n true := by
  simp [maskOfFinset, List.map_const']

private lemma maskOfFinset_getD {n : ℕ} (S : Finset (Fin n)) {i : ℕ} (hi : i < n) :
    (maskOfFinset S).getD i false = decide ((⟨i, hi⟩ : Fin n) ∈ S) := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_maskOfFinset] using hi)]
  simp [maskOfFinset]

private lemma maskOfFinset_set_false {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (maskOfFinset S).set u.1 false = maskOfFinset (S.erase u) := by
  refine List.ext_getElem (by simp [length_maskOfFinset]) fun j h₁ _ ↦ ?_
  rw [List.length_set, length_maskOfFinset] at h₁
  rw [List.getElem_set]
  by_cases hju : u.1 = j
  · subst hju
    simp [maskOfFinset]
  · have hne : (⟨j, h₁⟩ : Fin n) ≠ u := fun h ↦ hju (congrArg Fin.val h).symm
    simp [hju, maskOfFinset, hne]

private lemma decode_triple_bounds {n idx : ℕ} (hidx : idx < n * n * n) :
    (idx / n) / n < n ∧ (idx / n) % n < n ∧ idx % n < n := by
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by lia
    subst this; simp at hidx
  have hdiv1 : idx / n < n * n := (Nat.div_lt_iff_lt_mul hn).mpr hidx
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr hdiv1, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩

private noncomputable def peelStepFinset (R : RootedFinGraph) (S : Finset (Fin R.1)) :
    Finset (Fin R.1) × (Fin R.1 × Fin R.1 × Fin R.1) :=
  let n := R.1
  let idx := findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
    (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S)
  if h : idx < n * n * n then
    let hb := decode_triple_bounds h
    let c : Fin n := ⟨(idx / n) / n, hb.1⟩
    let u : Fin n := ⟨(idx / n) % n, hb.2.1⟩
    let w : Fin n := ⟨idx % n, hb.2.2⟩
    ((S.erase u).erase w, (u, c, w))
  else
    (S, (R.2.2, R.2.2, R.2.2))

private noncomputable def peelRunFinset (R : RootedFinGraph) :
    ∀ (m : ℕ), Finset (Fin R.1) → Finset (Fin R.1) × (Fin m → Fin R.1 × Fin R.1 × Fin R.1)
  | 0, S => (S, Fin.elim0)
  | m + 1, S =>
    let step0 := peelStepFinset R S
    let rest := peelRunFinset R m step0.1
    (rest.1, Fin.cons step0.2 rest.2)

private noncomputable def findPartnerFinset (R : RootedFinGraph) (S : Finset (Fin R.1)) :
    Fin R.1 :=
  let vIdx := findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
    (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S)
  if hv : vIdx < R.1 then ⟨vIdx, hv⟩ else R.2.2

/-- Deterministic greedy sibling-leaf peeling map computing the root partner and `(n - 2) / 2`
child-pair $P_3$ pieces for any `R : RootedFinGraph`. -/
noncomputable def computeOddTreePartition (R : RootedFinGraph) :
    Fin R.1 × (Fin ((R.1 - 2) / 2) → Fin R.1 × Fin R.1 × Fin R.1) :=
  let run := peelRunFinset R ((R.1 - 2) / 2) Finset.univ
  (findPartnerFinset R run.1, run.2)

/-- Deterministic greedy sibling-leaf peeling map computing a `FinOddTreeP3Witness` for any
`R : RootedFinGraph` (with `(computeOddTreeP3Partition R).numVertices = R.1` definitionally). -/
noncomputable abbrev computeOddTreeP3Partition (R : RootedFinGraph) : FinOddTreeP3Witness :=
  ⟨R.1, (computeOddTreePartition R).1, (computeOddTreePartition R).2⟩

/-- Definitional unfolding of `computeOddTreeP3Partition`. -/
theorem computeOddTreeP3Partition_def (R : RootedFinGraph) :
    computeOddTreeP3Partition R =
      ⟨R.1, (computeOddTreePartition R).1, (computeOddTreePartition R).2⟩ := rfl

/-- The witness produced by `computeOddTreeP3Partition R` has `R.1` vertices. -/
@[simp, grind =]
theorem computeOddTreeP3Partition_numVertices (R : RootedFinGraph) :
    (computeOddTreeP3Partition R).numVertices = R.1 := rfl

private lemma getD_append_left_of_lt {L₁ L₂ : List Bool} {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i false = L₁.getD i false := by
  have hi' : i < (L₁ ++ L₂).length := by rw [List.length_append]; lia
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

private lemma validTripleAt_append (R : RootedFinGraph) (S : Finset (Fin R.1)) (acc : List Bool)
    {idx : ℕ} (hidx : idx < R.1 * R.1 * R.1) :
    validTripleAt R (maskOfFinset S ++ acc) idx = validTripleAt R (maskOfFinset S) idx := by
  obtain ⟨hc, hu, hw⟩ := decode_triple_bounds hidx
  have hlen : (maskOfFinset S).length = R.1 := length_maskOfFinset S
  have hdeg : ∀ v : ℕ, activeDegBits R (maskOfFinset S ++ acc) v =
      activeDegBits R (maskOfFinset S) v := fun v ↦ by
    dsimp only [activeDegBits]
    congr 1
    refine List.filter_congr fun y hy ↦ ?_
    rw [List.mem_range] at hy
    rw [getD_append_left_of_lt (hlen.symm ▸ hy)]
  dsimp only [validTripleAt]
  rw [getD_append_left_of_lt (hlen.symm ▸ hc), getD_append_left_of_lt (hlen.symm ▸ hu),
    getD_append_left_of_lt (hlen.symm ▸ hw), hdeg, hdeg]

private lemma validPartnerAt_append (R : RootedFinGraph) (S : Finset (Fin R.1)) (acc : List Bool)
    {v : ℕ} (hv : v < R.1) :
    validPartnerAt R (maskOfFinset S ++ acc) v = validPartnerAt R (maskOfFinset S) v := by
  dsimp only [validPartnerAt]
  rw [getD_append_left_of_lt ((length_maskOfFinset S).symm ▸ hv)]

private lemma maskOfFinset_append_set_false {n : ℕ} (S : Finset (Fin n)) (acc : List Bool)
    (u : Fin n) :
    (maskOfFinset S ++ acc).set u.1 false = maskOfFinset (S.erase u) ++ acc := by
  rw [List.set_append_left _ _ (by rw [length_maskOfFinset]; exact u.2), maskOfFinset_set_false]

private lemma stepState_mask_append (R : RootedFinGraph) (S : Finset (Fin R.1)) (acc : List Bool) :
    stepState R (maskOfFinset S ++ acc) =
      maskOfFinset (peelStepFinset R S).1 ++ (acc ++ encodeTriple (peelStepFinset R S).2) := by
  have hfind : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
      (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S ++ acc) =
    findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
      (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) :=
    findLt_congr rfl fun idx hidx ↦ validTripleAt_append R S acc hidx
  dsimp only [stepState, peelStepFinset]
  rw [hfind]
  by_cases h : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
      (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) < R.1 * R.1 * R.1
  · obtain ⟨_, hu, hw⟩ := decode_triple_bounds h
    simp only [h, decide_true, ↓reduceIte, ↓reduceDIte]
    rw [maskOfFinset_append_set_false S acc ⟨_, hu⟩,
      maskOfFinset_append_set_false _ acc ⟨_, hw⟩, List.append_assoc]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rw [List.append_assoc]
    rfl

private lemma iterate_stepState_mask_append (R : RootedFinGraph) (m : ℕ) :
    ∀ (S : Finset (Fin R.1)) (acc : List Bool),
      (stepState R)^[m] (maskOfFinset S ++ acc) =
        maskOfFinset (peelRunFinset R m S).1 ++
          (acc ++ (List.finRange m).flatMap fun i ↦ encodeTriple ((peelRunFinset R m S).2 i)) := by
  induction m with
  | zero =>
    intro S acc
    simp [peelRunFinset]
  | succ m ih =>
    intro S acc
    rw [Function.iterate_succ_apply, stepState_mask_append, ih]
    dsimp only [peelRunFinset]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.cons_zero]
    have hsucc : (fun a : Fin m ↦
          encodeTriple ((@Fin.cons m (fun _ ↦ Fin R.1 × Fin R.1 × Fin R.1)
            (peelStepFinset R S).2
            (peelRunFinset R m (peelStepFinset R S).1).2) a.succ)) =
        (fun j : Fin m ↦ encodeTriple ((peelRunFinset R m (peelStepFinset R S).1).2 j)) :=
      funext fun _ ↦ rfl
    rw [hsucc, List.append_assoc]

private lemma encodeFinOddTreeP3Witness_compute_eq_raw (R : RootedFinGraph) :
    encodeFinOddTreeP3Witness (computeOddTreeP3Partition R) = rawPartitionBits R := by
  let k := (R.1 - 2) / 2
  have hiter_eq : ∀ j,
      Computability.iterUnary (fun p : (RootedFinGraph × ℕ) × List Bool ↦ stepState p.1.1 p.2)
        (fun R' ↦ List.replicate R'.1 true) R j =
      (stepState R)^[j] (List.replicate R.1 true) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Computability.iterUnary_succ, ih, Function.iterate_succ_apply']
  let run := peelRunFinset R k Finset.univ
  have hfinal : Computability.iterUnary
        (fun p : (RootedFinGraph × ℕ) × List Bool ↦ stepState p.1.1 p.2)
        (fun R' ↦ List.replicate R'.1 true) R k =
      maskOfFinset run.1 ++
        (List.finRange k).flatMap (fun i ↦ encodeTriple (run.2 i)) := by
    rw [hiter_eq k, ← maskOfFinset_univ R.1, ← List.append_nil (maskOfFinset Finset.univ),
      iterate_stepState_mask_append R k Finset.univ []]
    simp [run]
  dsimp only [rawPartitionBits, computeOddTreeP3Partition, computeOddTreePartition]
  change encodeFinOddTreeP3Witness ⟨R.1, findPartnerFinset R run.1, run.2⟩ = _
  rw [hfinal]
  have hvfind : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
        (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2)
        (R, maskOfFinset run.1 ++ (List.finRange k).flatMap (fun i ↦ encodeTriple (run.2 i))) =
      findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
        (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset run.1) :=
    findLt_congr rfl fun v hv ↦ validPartnerAt_append R run.1 _ hv
  rw [hvfind]
  have hdrop : (maskOfFinset run.1 ++
      (List.finRange k).flatMap (fun i ↦ encodeTriple (run.2 i))).drop R.1 =
      (List.finRange k).flatMap (fun i ↦ encodeTriple (run.2 i)) :=
    List.drop_left' (length_maskOfFinset run.1)
  rw [hdrop]
  dsimp only [encodeFinOddTreeP3Witness, findPartnerFinset, encodeTriple]
  by_cases hv : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
      (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset run.1) < R.1
  · simp only [hv, decide_true, ↓reduceIte, ↓reduceDIte]; rfl
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl

/-! ### Multi-stack Turing machine polynomial-time computability -/

section PolyTimeAlgorithm

open Computability

private abbrev bId : List Bool → List Bool := id

section
variable {α αΓ : Type} {ea : α → List αΓ}

private lemma uAdd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma uSub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma uMul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma uDiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma uMod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma uLt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma uEq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma uNe {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≠ g x)) :=
  (uEq hf hg).not.of_eq fun x ↦ by by_cases h : f x = g x <;> simp [h]

private lemma bGetD {L : α → List Bool} {i : α → ℕ} (hL : ComputableInPolyTime ea bId L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma bSet {L : α → List Bool} {i : α → ℕ} {b : α → Bool}
    (hL : ComputableInPolyTime ea bId L) (hi : ComputableInPolyTime ea unaryUnit i)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea bId (fun x ↦ (L x).set (i x) (b x)) :=
  ((hL.prodMk hi).prodMk hb).comp computableInPolyTime_list_set

private lemma bAppend {L₁ L₂ : α → List Bool} (h₁ : ComputableInPolyTime ea bId L₁)
    (h₂ : ComputableInPolyTime ea bId L₂) : ComputableInPolyTime ea bId (fun x ↦ L₁ x ++ L₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append

private lemma bOneHot [Finite αΓ] {n x : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    (hx : ComputableInPolyTime ea unaryUnit x) :
    ComputableInPolyTime ea bId (fun a ↦ oneHotNat (n a) (x a)) :=
  hn.build_bool_list (uEq (computableInPolyTime_snd ea unaryUnit)
    ((computableInPolyTime_fst ea unaryUnit).comp hx))

private lemma bDrop {L : α → List Bool} {n : α → ℕ} (hL : ComputableInPolyTime ea bId L)
    (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea bId (fun x ↦ (L x).drop (n x)) := by
  let enc := encodeProdList bId unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := List.tail ∘ Prod.snd
  have htail_drop : ∀ (k : ℕ) (M : List Bool), (M.drop k).tail = M.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro M; cases M <;> rfl
    | succ _ ih => intro M; cases M with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ (p : List Bool × ℕ) (k : ℕ), iterUnary step Prod.fst p k = p.1.drop k :=
    fun ⟨M, _⟩ k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k M
  have hdrop0 : ComputableInPolyTime enc bId (fun p : List Bool × ℕ ↦ p.1.drop p.2) :=
    ((computableInPolyTime_snd bId unaryUnit).iterate_unary
      (computableInPolyTime_fst bId unaryUnit)
      ((computableInPolyTime_snd (encodeProdList enc unaryUnit) bId).comp
        computableInPolyTime_list_tail)
      Polynomial.X fun ⟨M, i⟩ j _ ↦ by
        change (iterUnary step Prod.fst (M, i) j).length ≤ _
        rw [hinv (M, i) j]
        simp only [List.length_drop, Polynomial.eval_X, length_encodeProdList, bId, id_eq,
          length_unaryUnit]
        lia).of_eq fun ⟨M, i⟩ ↦ hinv (M, i) i
  exact (hL.prodMk hn).comp hdrop0

private lemma uFindLt [Finite αΓ] {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (findLt bound P) := by
  let enc1 := encodeProdList ea unaryUnit
  have hi1 := (computableInPolyTime_snd ea unaryUnit).comp computableInPolyTime_succ_unary
  have hPj := (((computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_fst ea unaryUnit)).prodMk
      (computableInPolyTime_snd enc1 unaryUnit)).comp hP.not
  exact hbound.count_lt (hi1.forall_lt hPj)

end

private lemma poly_adjBits : ComputableInPolyTime encodeRootedFinGraph bId
    (fun R : RootedFinGraph ↦ SimpleGraph.encodeFinGraph ⟨R.1, R.2.1⟩) :=
  (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode fun R ↦ by
    simp [encodeRootedFinGraph, encodeProdList_def, Function.comp_def]

private lemma poly_rootVal :
    ComputableInPolyTime encodeRootedFinGraph unaryUnit (fun R : RootedFinGraph ↦ R.2.2.1) :=
  (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit)).reencode fun R ↦ by
    simp [encodeRootedFinGraph, encodeProdList_def, Function.comp_def]

private lemma poly_numVertices :
    ComputableInPolyTime encodeRootedFinGraph unaryUnit (fun R : RootedFinGraph ↦ R.1) :=
  ((poly_adjBits.comp (computableInPolyTime_length bId)).comp
    computableInPolyTime_isqrt_unary).of_eq fun R ↦ by
      simp [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma poly_adjBit {α αΓ : Type} {ea : α → List αΓ}
    {fR : α → RootedFinGraph} {fa fb : α → ℕ} (hR : ComputableInPolyTime ea encodeRootedFinGraph fR)
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ adjBit (fR x) (fa x) (fb x)) :=
  bGetD (hR.comp poly_adjBits) (uAdd (uMul ha (hR.comp poly_numVertices)) hb)

private lemma poly_activeDegBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fR : α → RootedFinGraph} {fSt : α → List Bool} {fv : α → ℕ}
    (hR : ComputableInPolyTime ea encodeRootedFinGraph fR)
    (hSt : ComputableInPolyTime ea bId fSt) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ activeDegBits (fR x) (fSt x) (fv x)) :=
  let p1 := computableInPolyTime_fst ea unaryUnit
  let p2 := computableInPolyTime_snd ea unaryUnit
  (hR.comp poly_numVertices).count_lt
    ((bGetD (p1.comp hSt) p2).and (poly_adjBit (p1.comp hR) (p1.comp hv) p2))

private lemma poly_validTripleAt :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeRootedFinGraph bId) unaryUnit)
      encodeBool (fun q : (RootedFinGraph × List Bool) × ℕ ↦ validTripleAt q.1.1 q.1.2 q.2) := by
  let ea0 := encodeProdList encodeRootedFinGraph bId
  let ea := encodeProdList ea0 unaryUnit
  have hR := (computableInPolyTime_fst ea0 unaryUnit).comp
    (computableInPolyTime_fst encodeRootedFinGraph bId)
  have hSt := (computableInPolyTime_fst ea0 unaryUnit).comp
    (computableInPolyTime_snd encodeRootedFinGraph bId)
  have hIdx := computableInPolyTime_snd ea0 unaryUnit
  have hn := hR.comp poly_numVertices; have hr := hR.comp poly_rootVal
  have hc := uDiv (uDiv hIdx hn) hn; have hu := uMod (uDiv hIdx hn) hn; have hw := uMod hIdx hn
  have hc1 := computableInPolyTime_const ea unaryUnit 1
  exact (((((((((bGetD hSt hc).and (bGetD hSt hu)).and (bGetD hSt hw)).and
    (uLt hu hw)).and (uNe hu hr)).and (uNe hw hr)).and
    (poly_adjBit hR hc hu)).and (poly_adjBit hR hc hw)).and
    (uEq (poly_activeDegBits hR hSt hu) hc1)).and (uEq (poly_activeDegBits hR hSt hw) hc1)

private lemma poly_stepState :
    ComputableInPolyTime (encodeProdList encodeRootedFinGraph bId) bId
      (fun p : RootedFinGraph × List Bool ↦ stepState p.1 p.2) := by
  let ea := encodeProdList encodeRootedFinGraph bId
  have hR := computableInPolyTime_fst encodeRootedFinGraph bId
  have hSt := computableInPolyTime_snd encodeRootedFinGraph bId
  have hn := hR.comp poly_numVertices; have hr := hR.comp poly_rootVal
  have hB := uMul (uMul hn hn) hn; have hIdx := uFindLt hB poly_validTripleAt
  have hc := uDiv (uDiv hIdx hn) hn; have hu := uMod (uDiv hIdx hn) hn; have hw := uMod hIdx hn
  have hF := computableInPolyTime_const ea encodeBool false
  have hThen := bAppend (bSet (bSet hSt hu hF) hw hF)
    (bAppend (bAppend (bOneHot hn hu) (bOneHot hn hc)) (bOneHot hn hw))
  have hElse := bAppend hSt (bAppend (bAppend (bOneHot hn hr) (bOneHot hn hr)) (bOneHot hn hr))
  exact ComputableInPolyTime.ite (uLt hIdx hB) hThen hElse

private lemma poly_rawPartitionBits :
    ComputableInPolyTime encodeRootedFinGraph bId rawPartitionBits := by
  have hn := poly_numVertices; have hr := poly_rootVal
  have hk := uDiv (uSub hn (computableInPolyTime_const encodeRootedFinGraph unaryUnit 2))
    (computableInPolyTime_const encodeRootedFinGraph unaryUnit 2)
  have hInit : ComputableInPolyTime encodeRootedFinGraph bId
      (fun R : RootedFinGraph ↦ List.replicate R.1 true) :=
    (hn.prodMk (computableInPolyTime_const encodeRootedFinGraph encodeBool true)).comp
      computableInPolyTime_list_replicate
  have hStepIter : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeRootedFinGraph unaryUnit) bId) bId
      (fun p : (RootedFinGraph × ℕ) × List Bool ↦ stepState p.1.1 p.2) :=
    (((computableInPolyTime_fst (encodeProdList encodeRootedFinGraph unaryUnit)
      bId).comp (computableInPolyTime_fst encodeRootedFinGraph unaryUnit)).prodMk
        (computableInPolyTime_snd (encodeProdList encodeRootedFinGraph unaryUnit) bId)).comp
      poly_stepState
  let S : Polynomial ℕ := Polynomial.X + Polynomial.C 3 * Polynomial.X * Polynomial.X
  have hFinal := hk.iterate_unary hInit hStepIter S fun R j hj ↦ by
    have hlen_j : ∀ t, (iterUnary
          (fun p : (RootedFinGraph × ℕ) × List Bool ↦ stepState p.1.1 p.2)
          (fun R' ↦ List.replicate R'.1 true) R t).length = R.1 + 3 * R.1 * t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [iterUnary_succ, length_stepState, ih]; lia
    rw [hlen_j j]
    simp only [S, length_encodeRootedFinGraph, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hn_le : R.1 ≤ R.1 * R.1 + R.2.2.1 := by nlinarith
    have hj_le : j ≤ R.1 * R.1 + R.2.2.1 := by lia
    nlinarith
  have hPR := (computableInPolyTime_fst (encodeProdList encodeRootedFinGraph bId) unaryUnit).comp
    (computableInPolyTime_fst encodeRootedFinGraph bId)
  have hPSt := (computableInPolyTime_fst (encodeProdList encodeRootedFinGraph bId) unaryUnit).comp
    (computableInPolyTime_snd encodeRootedFinGraph bId)
  have hPv := computableInPolyTime_snd (encodeProdList encodeRootedFinGraph bId) unaryUnit
  have hValidP := ((bGetD hPSt hPv).and (uNe hPv (hPR.comp poly_rootVal))).and
    (poly_adjBit hPR (hPR.comp poly_rootVal) hPv)
  have hFindP := uFindLt
    ((computableInPolyTime_fst encodeRootedFinGraph bId).comp poly_numVertices) hValidP
  have hvIdx := ((computableInPolyTime_id encodeRootedFinGraph).prodMk hFinal).comp hFindP
  exact bAppend (bOneHot hn (ComputableInPolyTime.ite (uLt hvIdx hn) hvIdx hr)) (bDrop hFinal hn)

/-- The greedy odd-tree $P_3$-and-$K_2$ partition algorithm `computeOddTreeP3Partition` is
computable in deterministic polynomial time on multi-stack Turing machines. -/
theorem computableInPolyTime_computeOddTreeP3Partition :
    Computability.ComputableInPolyTime encodeRootedFinGraph encodeFinOddTreeP3Witness
      computeOddTreeP3Partition := by
  rcases computableInPolyTime_iff.mp poly_rawPartitionBits with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with
        outputsFun := fun R ↦ by
          simpa [encodeFinOddTreeP3Witness_compute_eq_raw R] using M.outputsFun R }⟩

end PolyTimeAlgorithm

/-! ### Structural soundness of greedy sibling-leaf peeling on odd trees -/

private lemma dist_induce_eq_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {s : Set V} (hconn : (G.induce s).Connected) (x y : s) :
    (G.induce s).dist x y = G.dist x.1 y.1 := by
  obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist x y
  obtain ⟨p, hp_path, hp_len⟩ := hG.connected.exists_path_of_dist x.1 y.1
  let q' : G.Walk x.1 y.1 := q.map (SimpleGraph.Embedding.induce s).toHom
  have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.mk'
    (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce s).toHom q ▸
      hq_path.support_nodup.map Subtype.val_injective)
  have heq : q' = p := (hG.existsUnique_path x.1 y.1).unique hq'_path hp_path
  calc (G.induce s).dist x y = q.length := hq_len.symm
    _ = q'.length := (SimpleGraph.Walk.length_map _ _).symm
    _ = p.length := congrArg SimpleGraph.Walk.length heq
    _ = G.dist x.1 y.1 := hp_len

private lemma isTreeChild_of_leaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r c u : V} (hur : u ≠ r) (hadj : T.Adj c u) (hleaf : (T.neighborSet u).Subsingleton) :
    IsTreeChild T r c u := by
  refine ⟨hadj, ?_⟩
  obtain ⟨p, _, hplen⟩ := hT.connected.exists_path_of_dist r u
  have hp_pos : 0 < p.length := hplen ▸ hT.connected.pos_dist_of_ne hur.symm
  let y := p.getVert (p.length - 1)
  have hadj_yu : T.Adj y u := by
    have h1 := p.adj_getVert_succ (i := p.length - 1) (by lia)
    rwa [show p.length - 1 + 1 = p.length by lia, p.getVert_length] at h1
  have hyc : y = c := hleaf hadj_yu.symm hadj.symm
  have hle1 : T.dist r c ≤ p.length - 1 :=
    hyc ▸ (SimpleGraph.dist_le (p.take (p.length - 1))).trans_eq
      ((p.take_length (p.length - 1)).trans (inf_of_le_left (Nat.sub_le _ _)))
  obtain ⟨q, _, hqlen⟩ := hT.connected.exists_path_of_dist r c
  have hle2 : T.dist r u ≤ q.length + 1 :=
    (SimpleGraph.dist_le (q.concat hadj)).trans_eq (q.length_concat hadj)
  lia

private lemma unique_parent_in_tree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x y₁ y₂ : V} (h1 : T.Adj y₁ x) (h2 : T.Adj y₂ x)
    (hd1 : T.dist r x = T.dist r y₁ + 1) (hd2 : T.dist r x = T.dist r y₂ + 1) :
    y₁ = y₂ := by
  classical
  obtain ⟨p₁, hp₁, hp₁len⟩ := hT.connected.exists_path_of_dist r y₁
  obtain ⟨p₂, hp₂, hp₂len⟩ := hT.connected.exists_path_of_dist r y₂
  have hx₁ : x ∉ p₁.support := fun hmem ↦ by
    have := SimpleGraph.dist_le (p₁.takeUntil x hmem)
    have := p₁.length_takeUntil_le_length hmem; lia
  have hx₂ : x ∉ p₂.support := fun hmem ↦ by
    have := SimpleGraph.dist_le (p₂.takeUntil x hmem)
    have := p₂.length_takeUntil_le_length hmem; lia
  have heq : p₁.concat h1 = p₂.concat h2 :=
    (hT.existsUnique_path r x).unique (hp₁.concat hx₁ h1) (hp₂.concat hx₂ h2)
  simpa using congrArg SimpleGraph.Walk.penultimate heq

private lemma activeDegBits_maskOfFinset (R : RootedFinGraph) (S : Finset (Fin R.1))
    (v : Fin R.1) :
    activeDegBits R (maskOfFinset S) v.1 =
      (let _ := Classical.decRel R.2.1.Adj; (S.filter fun y ↦ R.2.1.Adj v y).card) := by
  classical
  have hrange : List.range R.1 = (List.finRange R.1).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  dsimp only [activeDegBits]
  rw [hrange, List.filter_map, List.length_map]
  let q : Fin R.1 → Bool := fun y ↦ decide (y ∈ S ∧ R.2.1.Adj v y)
  have hcongr : (List.finRange R.1).filter
        ((fun y ↦ (maskOfFinset S).getD y false && adjBit R v.1 y) ∘ Fin.val) =
      (List.finRange R.1).filter q :=
    List.filter_congr fun y _ ↦ by
      dsimp only [Function.comp_apply, adjBit, q]
      rw [maskOfFinset_getD S y.2, encodeFinGraph_getD R.2.1 v y, Bool.decide_and]
  rw [hcongr, ← List.toFinset_card_of_nodup ((List.nodup_finRange R.1).filter q)]
  congr 1; ext y; simp [q]

private lemma ncard_neighborSet_induce_finset {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v : (S : Set (Fin n))) :
    ((G.induce (S : Set (Fin n))).neighborSet v).ncard =
      (let _ := Classical.decRel G.Adj; (S.filter fun y ↦ G.Adj v.1 y).card) := by
  classical
  have himg : Subtype.val '' ((G.induce (S : Set (Fin n))).neighborSet v) =
      ((S.filter fun y ↦ G.Adj v.1 y) : Set (Fin n)) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists,
      Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨z, hz, hadj, hzy⟩ ↦ ⟨hzy ▸ hz, hzy ▸ hadj⟩,
      fun ⟨hy, hadj⟩ ↦ ⟨y, hy, hadj, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]

private lemma exists_validTriple_of_oddTree (R : RootedFinGraph) (S : Finset (Fin R.1))
    (hodd : IsOddTree (R.2.1.induce (S : Set (Fin R.1))))
    (hcard : 4 ≤ S.card) (hrS : R.2.2 ∈ S) :
    ∃ idx < R.1 * R.1 * R.1, validTripleAt R (maskOfFinset S) idx = true := by
  classical
  let T := R.2.1.induce (S : Set (Fin R.1))
  let r' : (S : Set (Fin R.1)) := ⟨R.2.2, hrS⟩
  have hcardT : 4 ≤ Fintype.card (S : Set (Fin R.1)) := by simpa [Fintype.card_coe] using hcard
  have hne : (Finset.univ : Finset (S : Set (Fin R.1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr hodd.isTree.connected.nonempty
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ (fun x ↦ T.dist r' x) hne
  have hd_pos : 0 < T.dist r' u₀ := by
    have : Nontrivial (S : Set (Fin R.1)) := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨x, hx⟩ := exists_ne r'
    exact lt_of_lt_of_le (hodd.isTree.connected.pos_dist_of_ne hx.symm)
      (hu₀_max x (Finset.mem_univ x))
  have hru₀ : r' ≠ u₀ := fun h ↦ by subst h; simp at hd_pos
  obtain ⟨p, _, hplen⟩ := hodd.isTree.connected.exists_path_of_dist r' u₀
  let c : (S : Set (Fin R.1)) := p.penultimate
  have hadj_cu₀ : T.Adj c u₀ := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hru₀)
  have hdist_cu₀ : T.dist r' u₀ = T.dist r' c + 1 := by
    rcases hodd.isTree.dist_eq_dist_add_one_of_adj r' hadj_cu₀ with h1 | h2
    · have := hu₀_max c (Finset.mem_univ c); lia
    · exact h2
  have hchild_deg1 : ∀ z : (S : Set (Fin R.1)), IsTreeChild T r' c z →
      z ≠ r' ∧ (T.neighborSet z).ncard = 1 := by
    intro z ⟨hadj_cz, hdist_z⟩
    have hzr : z ≠ r' := fun h ↦ by subst h; simp at hdist_z
    have hset_eq : T.neighborSet z = {c} := by
      ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun hadj_zy ↦ ?_, fun hyc ↦ hyc ▸ hadj_cz.symm⟩
      rcases hodd.isTree.dist_eq_dist_add_one_of_adj r' hadj_zy with h1 | h2
      · exact unique_parent_in_tree hodd.isTree hadj_zy.symm hadj_cz h1 hdist_z
      · have := hu₀_max y (Finset.mem_univ y); lia
    exact ⟨hzr, by rw [hset_eq, Set.ncard_singleton]⟩
  let S_parent : Set (S : Set (Fin R.1)) := {y ∈ T.neighborSet c | T.dist r' y ≠ T.dist r' c + 1}
  let S_child : Set (S : Set (Fin R.1)) := {y ∈ T.neighborSet c | T.dist r' y = T.dist r' c + 1}
  have hparent_sub : S_parent.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
    unique_parent_in_tree hodd.isTree hy₁.1.symm hy₂.1.symm
      ((hodd.isTree.dist_eq_dist_add_one_of_adj r' hy₁.1).resolve_right hy₁.2)
      ((hodd.isTree.dist_eq_dist_add_one_of_adj r' hy₂.1).resolve_right hy₂.2)
  have hunion : S_parent ∪ S_child = T.neighborSet c := by
    ext y; simp only [S_parent, S_child, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint S_parent S_child := Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hy₁.2 hy₂.2
  have hncard_sum : S_parent.ncard + S_child.ncard = (T.neighborSet c).ncard := by
    rw [← Set.ncard_union_eq hdisj, hunion]
  have htwo_le_child : 2 ≤ S_child.ncard := by
    by_cases hcr : c = r'
    · have hd1 : T.dist r' u₀ = 1 := by simpa [hcr] using hdist_cu₀
      have hall_adj : ({r'}ᶜ : Set (S : Set (Fin R.1))) ⊆ S_child := fun x hx ↦ by
        have hxr : x ≠ r' := by simpa using hx
        have hpos : 0 < T.dist r' x := hodd.isTree.connected.pos_dist_of_ne hxr.symm
        have hle1 : T.dist r' x ≤ 1 := (hu₀_max x (Finset.mem_univ x)).trans_eq hd1
        have hdx1 : T.dist r' x = 1 := by lia
        exact ⟨hcr.symm ▸ T.dist_eq_one_iff_adj.mp hdx1, by simp [hcr, hdx1]⟩
      have hcard_compl : ({r'}ᶜ : Set (S : Set (Fin R.1))).ncard = S.card - 1 := by
        simp [Nat.card_eq_fintype_card, Fintype.card_coe]
      have hle_ncard := Set.ncard_le_ncard hall_adj
      lia
    · obtain ⟨qc, _, hqclen⟩ := hodd.isTree.connected.exists_path_of_dist r' c
      have hqc_pos : 0 < qc.length := hqclen ▸ hodd.isTree.connected.pos_dist_of_ne (Ne.symm hcr)
      have hparent_ne : S_parent.Nonempty := by
        let y₁ := qc.getVert (qc.length - 1)
        have hadj₁ : T.Adj y₁ c := by
          have := qc.adj_getVert_succ (i := qc.length - 1) (by lia)
          rwa [show qc.length - 1 + 1 = qc.length by lia, qc.getVert_length] at this
        have hdist_y₁ : T.dist r' y₁ ≤ qc.length - 1 :=
          (SimpleGraph.dist_le (qc.take (qc.length - 1))).trans_eq
            ((qc.take_length (qc.length - 1)).trans (inf_of_le_left (Nat.sub_le _ _)))
        exact ⟨y₁, hadj₁.symm, by lia⟩
      have hparent_le : S_parent.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hparent_sub
      have hparent_pos : 0 < S_parent.ncard := (Set.ncard_pos).mpr hparent_ne
      have hchild_pos : 0 < S_child.ncard := (Set.ncard_pos).mpr ⟨u₀, hadj_cu₀, hdist_cu₀⟩
      rcases hodd.odd_ncard_neighborSet c with ⟨k, hk⟩
      lia
  obtain ⟨u₁, w₁, hu₁, hw₁, huw₁⟩ := (Set.one_lt_ncard_iff).mp (by lia : 1 < S_child.ncard)
  obtain ⟨u, w, hu, hw, hlt⟩ :
      ∃ u w : (S : Set (Fin R.1)), u ∈ S_child ∧ w ∈ S_child ∧ u.1.1 < w.1.1 := by
    have hval_ne : u₁.1.1 ≠ w₁.1.1 := fun h ↦ huw₁ (Subtype.ext (Fin.ext h))
    rcases lt_or_gt_of_ne hval_ne with h | h
    · exact ⟨u₁, w₁, hu₁, hw₁, h⟩
    · exact ⟨w₁, u₁, hw₁, hu₁, h⟩
  let n := R.1
  have hn : 0 < n := R.2.2.pos
  let idx := (c.1.1 * n + u.1.1) * n + w.1.1
  have hidx_lt : idx < n * n * n := by
    have h1 : c.1.1 * n + u.1.1 + 1 ≤ n * n := by
      calc c.1.1 * n + u.1.1 + 1 ≤ c.1.1 * n + n := Nat.add_le_add_left u.1.2 _
        _ = (c.1.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n c.1.2
    calc idx < (c.1.1 * n + u.1.1) * n + n := Nat.add_lt_add_left w.1.2 _
      _ = (c.1.1 * n + u.1.1 + 1) * n := by ring
      _ ≤ n * n * n := Nat.mul_le_mul_right n h1
  have hdiv1 : idx / n = c.1.1 * n + u.1.1 := by
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt w.1.2, Nat.zero_add]
  have hc_dec : (idx / n) / n = c.1.1 := by
    rw [hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt u.1.2, Nat.zero_add]
  have hu_dec : (idx / n) % n = u.1.1 := by
    rw [hdiv1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.1.2]
  have hw_dec : idx % n = w.1.1 := by
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.1.2]
  obtain ⟨hur', hudeg⟩ := hchild_deg1 u ⟨hu.1, hu.2⟩
  obtain ⟨hwr', hwdeg⟩ := hchild_deg1 w ⟨hw.1, hw.2⟩
  have hur : u.1.1 ≠ R.2.2.1 := fun h ↦ hur' (Subtype.ext (Fin.ext h))
  have hwr : w.1.1 ≠ R.2.2.1 := fun h ↦ hwr' (Subtype.ext (Fin.ext h))
  refine ⟨idx, hidx_lt, ?_⟩
  dsimp only [validTripleAt]
  rw [hc_dec, hu_dec, hw_dec, maskOfFinset_getD S c.1.2, maskOfFinset_getD S u.1.2,
    maskOfFinset_getD S w.1.2, activeDegBits_maskOfFinset R S u.1,
    activeDegBits_maskOfFinset R S w.1, ← ncard_neighborSet_induce_finset R.2.1 S u,
    ← ncard_neighborSet_induce_finset R.2.1 S w]
  change (decide (c.1 ∈ S) && decide (u.1 ∈ S) && decide (w.1 ∈ S) &&
      decide (u.1.1 < w.1.1) && decide (u.1.1 ≠ R.2.2.1) && decide (w.1.1 ≠ R.2.2.1) &&
      adjBit R c.1.1 u.1.1 && adjBit R c.1.1 w.1.1 &&
      decide ((T.neighborSet u).ncard = 1) && decide ((T.neighborSet w).ncard = 1)) = true
  dsimp only [adjBit]
  rw [encodeFinGraph_getD R.2.1 c.1 u.1, encodeFinGraph_getD R.2.1 c.1 w.1, hudeg, hwdeg]
  have hcu_adj : R.2.1.Adj c.1 u.1 := hu.1
  have hcw_adj : R.2.1.Adj c.1 w.1 := hw.1
  simp [hlt, hur, hwr, hcu_adj, hcw_adj]

private lemma isOddTree_erase_leaf_siblings {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hodd : IsOddTree (G.induce (S : Set (Fin n))))
    {c u w : (S : Set (Fin n))} (huw : u ≠ w)
    (hcu : (G.induce (S : Set (Fin n))).Adj c u) (hcw : (G.induce (S : Set (Fin n))).Adj c w)
    (huleaf : ((G.induce (S : Set (Fin n))).neighborSet u).Subsingleton)
    (hwleaf : ((G.induce (S : Set (Fin n))).neighborSet w).Subsingleton) :
    IsOddTree (G.induce (((S.erase u.1).erase w.1 : Finset (Fin n)) : Set (Fin n))) := by
  let T := G.induce (S : Set (Fin n))
  let U : Set (S : Set (Fin n)) := {u, w}ᶜ
  have hcU : c ∈ U := by simp [U, hcu.ne, hcw.ne]
  have hneU : Nonempty U := ⟨⟨c, hcU⟩⟩
  have hs_sub : ∀ z ∉ U, (T.neighborSet z).Subsingleton := fun z hz ↦ by
    simp only [U, Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  have hconn : (T.induce U).Connected :=
    ⟨hodd.isTree.connected.preconnected.induce_of_degree_eq_one hs_sub⟩
  have hT' : IsOddTree (T.induce U) := by
    refine ⟨⟨hconn, hodd.isTree.isAcyclic.induce U⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    by_cases hxc : x = c
    · subst hxc
      have himg : Subtype.val '' ((T.induce U).neighborSet ⟨x, hx⟩) = T.neighborSet x \ {u, w} := by
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hadj, rfl⟩
          exact ⟨hadj, hz⟩
        · rintro ⟨hadj, hy⟩
          exact ⟨⟨y, hy⟩, hadj, rfl⟩
      have hsub : ({u, w} : Set (S : Set (Fin n))) ⊆ T.neighborSet x := fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hzw
        · exact hcu
        · exact Set.mem_singleton_iff.mp hzw ▸ hcw
      have hcard_eq : ((T.induce U).neighborSet ⟨x, hx⟩).ncard + 2 = (T.neighborSet x).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ← Set.ncard_pair huw]
        exact Set.ncard_sdiff_add_ncard_of_subset hsub
      rcases hodd.odd_ncard_neighborSet x with ⟨k, hk⟩
      exact ⟨k - 1, by lia⟩
    · have himg : Subtype.val '' ((T.induce U).neighborSet ⟨x, hx⟩) = T.neighborSet x := by
        ext y
        constructor
        · rintro ⟨⟨z, _⟩, hadj, rfl⟩
          exact hadj
        · intro hadj
          have hyU : y ∈ U := by
            simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨fun hyu ↦ hxc (huleaf (hyu ▸ hadj).symm hcu.symm),
              fun hyw ↦ hxc (hwleaf (hyw ▸ hadj).symm hcw.symm)⟩
          exact ⟨⟨y, hyU⟩, hadj, rfl⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      exact hodd.odd_ncard_neighborSet x
  let S' : Finset (Fin n) := (S.erase u.1).erase w.1
  let e : U ≃ (S' : Set (Fin n)) :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have hzU : z.1 ≠ u ∧ z.1 ≠ w := by
          simpa only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_or] using z.2
        have hzu : z.1.1 ≠ u.1 := fun h ↦ hzU.1 (Subtype.ext h)
        have hzw : z.1.1 ≠ w.1 := fun h ↦ hzU.2 (Subtype.ext h)
        exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, z.1.2⟩⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.2)⟩, by
        have hyw : y.1 ≠ w.1 := (Finset.mem_erase.mp y.2).1
        have hyu : y.1 ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase y.2)).1
        simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hyu (congrArg Subtype.val h), fun h ↦ hyw (congrArg Subtype.val h)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : T.induce U ≃g G.induce (S' : Set (Fin n)) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact (IsOddTree.congr iso).mp hT'

private structure ActiveP3Partition {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)
    (S : Finset (Fin n)) {m : ℕ} (v : Fin n)
    (pcs : Fin m → Fin n × Fin n × Fin n) : Prop where
  mem_partner : v ∈ S
  adj_root : G.Adj r v
  pieces_valid : ∀ i : Fin m,
    (pcs i).1 ∈ S ∧ (pcs i).2.1 ∈ S ∧ (pcs i).2.2 ∈ S ∧
      (pcs i).1 ≠ (pcs i).2.2 ∧
      IsTreeChild G r (pcs i).2.1 (pcs i).1 ∧ IsTreeChild G r (pcs i).2.1 (pcs i).2.2
  edge_unique : ∀ ⦃a b : Fin n⦄, a ∈ S → b ∈ S → G.Adj a b →
    ∃! p : Option (Fin m), s(a, b) ∈ p3PartitionPieceEdges r v pcs p
  end_unique : ∀ x ∈ S, ∃! p : Option (Fin m), x ∈ p3PartitionPieceEnds r v pcs p

private lemma ActiveP3Partition.pieceEdges_mem_S {n m : ℕ} {G : SimpleGraph (Fin n)} {r v : Fin n}
    {S : Finset (Fin n)} {pcs : Fin m → Fin n × Fin n × Fin n}
    (hA : ActiveP3Partition G r S v pcs) (hrS : r ∈ S) (p : Option (Fin m))
    {e : Sym2 (Fin n)} (he : e ∈ p3PartitionPieceEdges r v pcs p) :
    ∀ z ∈ e, z ∈ S := by
  rcases p with _ | i
  · simp only [p3PartitionPieceEdges_none, Set.mem_singleton_iff] at he
    intro z hz
    rcases Sym2.mem_iff.mp (he ▸ hz) with rfl | rfl <;> [exact hrS; exact hA.mem_partner]
  · simp only [p3PartitionPieceEdges_some, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    have hp := hA.pieces_valid i
    intro z hz
    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hp.2.1
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1

private lemma ActiveP3Partition.pieceEnds_mem_S {n m : ℕ} {G : SimpleGraph (Fin n)} {r v : Fin n}
    {S : Finset (Fin n)} {pcs : Fin m → Fin n × Fin n × Fin n}
    (hA : ActiveP3Partition G r S v pcs) (hrS : r ∈ S) (p : Option (Fin m))
    {z : Fin n} (hz : z ∈ p3PartitionPieceEnds r v pcs p) : z ∈ S := by
  rcases p with _ | i
  · simp only [p3PartitionPieceEnds_none, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> [exact hrS; exact hA.mem_partner]
  · simp only [p3PartitionPieceEnds_some, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hp := hA.pieces_valid i
    rcases hz with rfl | rfl <;> [exact hp.1; exact hp.2.2.1]

private lemma peelStepFinset_spec (R : RootedFinGraph) (S : Finset (Fin R.1))
    (hex : ∃ idx < R.1 * R.1 * R.1, validTripleAt R (maskOfFinset S) idx = true) :
    ∃ c u w : Fin R.1,
      peelStepFinset R S = ((S.erase u).erase w, (u, c, w)) ∧
      c ∈ S ∧ u ∈ S ∧ w ∈ S ∧ u ≠ w ∧ u ≠ R.2.2 ∧ w ≠ R.2.2 ∧
      R.2.1.Adj c u ∧ R.2.1.Adj c w ∧
      (let _ := Classical.decRel R.2.1.Adj; (S.filter fun y ↦ R.2.1.Adj u y).card) = 1 ∧
      (let _ := Classical.decRel R.2.1.Adj; (S.filter fun y ↦ R.2.1.Adj w y).card) = 1 := by
  classical
  have hspec := findLt_spec_of_exists
    (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
    (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) hex
  have hidx_lt : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
      (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) < R.1 * R.1 * R.1 := hspec.1
  have hidx_ok : validTripleAt R (maskOfFinset S)
      (findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
        (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S)) = true := hspec.2
  have hstep0 : ∀ (idx : ℕ),
      findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
        (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) = idx →
      ∀ (h : idx < R.1 * R.1 * R.1),
        let hb := decode_triple_bounds h
        peelStepFinset R S =
          ((S.erase ⟨(idx / R.1) % R.1, hb.2.1⟩).erase ⟨idx % R.1, hb.2.2⟩,
            (⟨(idx / R.1) % R.1, hb.2.1⟩, ⟨(idx / R.1) / R.1, hb.1⟩, ⟨idx % R.1, hb.2.2⟩)) := by
    rintro idx rfl h
    dsimp only [peelStepFinset]
    simp only [h, ↓reduceDIte]
  generalize hidx_eq : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1 * p.1.1 * p.1.1)
    (fun q ↦ validTripleAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) = idx at hidx_lt hidx_ok
  obtain ⟨hc_lt, hu_lt, hw_lt⟩ := decode_triple_bounds hidx_lt
  let c : Fin R.1 := ⟨(idx / R.1) / R.1, hc_lt⟩
  let u : Fin R.1 := ⟨(idx / R.1) % R.1, hu_lt⟩
  let w : Fin R.1 := ⟨idx % R.1, hw_lt⟩
  dsimp only [validTripleAt] at hidx_ok
  rw [maskOfFinset_getD S hc_lt, maskOfFinset_getD S hu_lt, maskOfFinset_getD S hw_lt,
    activeDegBits_maskOfFinset R S u, activeDegBits_maskOfFinset R S w] at hidx_ok
  dsimp only [adjBit] at hidx_ok
  rw [encodeFinGraph_getD R.2.1 c u, encodeFinGraph_getD R.2.1 c w] at hidx_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcS, huS⟩, hwS⟩, hlt_uw⟩, hur0⟩, hwr0⟩, hcu_adj⟩, hcw_adj⟩, hudeg⟩, hwdeg⟩ :=
    hidx_ok
  exact ⟨c, u, w, hstep0 idx hidx_eq hidx_lt, hcS, huS, hwS,
    fun h ↦ hlt_uw.ne (congrArg Fin.val h), fun h ↦ hur0 (congrArg Fin.val h),
    fun h ↦ hwr0 (congrArg Fin.val h), hcu_adj, hcw_adj, hudeg, hwdeg⟩

private lemma peelRunFinset_activeP3Partition (R : RootedFinGraph) (hG : R.2.1.IsTree) :
    ∀ (m : ℕ) (S : Finset (Fin R.1)),
      IsOddTree (R.2.1.induce (S : Set (Fin R.1))) →
      S.card = 2 * (m + 1) →
      R.2.2 ∈ S →
      let run := peelRunFinset R m S
      ActiveP3Partition R.2.1 R.2.2 S (findPartnerFinset R run.1) run.2 := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hodd hcard hrS
    dsimp only [peelRunFinset]
    let r' : (S : Set (Fin R.1)) := ⟨R.2.2, hrS⟩
    have hcardT : Fintype.card (S : Set (Fin R.1)) = 2 := by simpa [Fintype.card_coe] using hcard
    have hnontriv : Nontrivial (S : Set (Fin R.1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨v₀, hrv₀⟩ := hodd.isTree.connected.preconnected.exists_adj_of_nontrivial r'
    have hadj_v₀ : R.2.1.Adj R.2.2 v₀.1 := hrv₀
    have hv₀_ne : v₀.1 ≠ R.2.2 := hadj_v₀.ne.symm
    have hS_eq : S = {R.2.2, v₀.1} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzv <;>
          [exact hrS; exact Finset.mem_singleton.mp hzv ▸ v₀.2]
      · rw [hcard, Finset.card_pair hadj_v₀.ne]
    have hexP : ∃ j < R.1, validPartnerAt R (maskOfFinset S) j = true := by
      refine ⟨v₀.1.1, v₀.1.2, ?_⟩
      dsimp only [validPartnerAt, adjBit]
      rw [maskOfFinset_getD S v₀.1.2, encodeFinGraph_getD R.2.1 R.2.2 v₀.1]
      have hne_val : v₀.1.1 ≠ R.2.2.1 := fun h ↦ hv₀_ne (Fin.ext h)
      simp [hne_val, hadj_v₀]
    have hspecP := findLt_spec_of_exists (fun p : RootedFinGraph × List Bool ↦ p.1.1)
      (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) hexP
    have hv_lt : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
        (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) < R.1 := hspecP.1
    have hv_ok : validPartnerAt R (maskOfFinset S)
        (findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
          (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S)) = true := hspecP.2
    have hfind0 : ∀ (vIdx : ℕ),
        findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
          (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) = vIdx →
        ∀ (hv : vIdx < R.1), findPartnerFinset R S = ⟨vIdx, hv⟩ := by
      rintro vIdx rfl hv; dsimp only [findPartnerFinset]; simp only [hv, ↓reduceDIte]
    generalize hv_eq : findLt (fun p : RootedFinGraph × List Bool ↦ p.1.1)
      (fun q ↦ validPartnerAt q.1.1 q.1.2 q.2) (R, maskOfFinset S) = vIdx at hv_lt hv_ok
    have hpartner_eq : findPartnerFinset R S = v₀.1 := by
      rw [hfind0 vIdx hv_eq hv_lt]
      dsimp only [validPartnerAt] at hv_ok
      rw [maskOfFinset_getD S hv_lt] at hv_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_ok
      have hmem : (⟨vIdx, hv_lt⟩ : Fin R.1) ∈ S := hv_ok.1.1
      rw [hS_eq] at hmem
      rcases Finset.mem_insert.mp hmem with heq | heq
      · exact False.elim (hv_ok.1.2 (congrArg Fin.val heq))
      · exact Finset.mem_singleton.mp heq
    rw [hpartner_eq]
    refine ⟨v₀.2, hadj_v₀, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · intro a b ha hb hab
      refine ⟨none, ?_, fun p _ ↦ by rcases p with _ | i <;> [rfl; exact Fin.elim0 i]⟩
      rw [hS_eq] at ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hab.ne rfl)
      · rw [Finset.mem_singleton.mp hb']; simp
      · rw [Finset.mem_singleton.mp ha']; simp [Sym2.eq_swap]
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
        exact False.elim (hab.ne rfl)
    · intro x hx
      refine ⟨none, ?_, fun p _ ↦ by rcases p with _ | i <;> [rfl; exact Fin.elim0 i]⟩
      rw [hS_eq] at hx; simpa using hx
  | succ m ih =>
    intro S hodd hcard hrS
    obtain ⟨c, u, w, hstep_eq, hcS, huS, hwS, huw, hur, hwr, hcu_adj, hcw_adj, hudeg, hwdeg⟩ :=
      peelStepFinset_spec R S (exists_validTriple_of_oddTree R S hodd (by lia) hrS)
    let S' : Finset (Fin R.1) := (S.erase u).erase w
    let T := R.2.1.induce (S : Set (Fin R.1))
    have huleaf : (T.neighborSet ⟨u, huS⟩).Subsingleton := by
      rw [← Set.ncard_le_one_iff_subsingleton, ncard_neighborSet_induce_finset, hudeg]
    have hwleaf : (T.neighborSet ⟨w, hwS⟩).Subsingleton := by
      rw [← Set.ncard_le_one_iff_subsingleton, ncard_neighborSet_induce_finset, hwdeg]
    have hchild_of : ∀ {z : Fin R.1} (hz : z ∈ S), z ≠ R.2.2 → R.2.1.Adj c z →
        (T.neighborSet ⟨z, hz⟩).Subsingleton → IsTreeChild R.2.1 R.2.2 c z := by
      intro z hz hzr hcz hzleaf
      have hzr' : (⟨z, hz⟩ : (S : Set (Fin R.1))) ≠ ⟨R.2.2, hrS⟩ := fun h ↦
        hzr (congrArg Subtype.val h)
      have hcz' : T.Adj ⟨c, hcS⟩ ⟨z, hz⟩ := hcz
      have hch := isTreeChild_of_leaf hodd.isTree hzr' hcz' hzleaf
      refine ⟨hcz, ?_⟩
      have hd := hch.2
      rwa [dist_induce_eq_of_isTree hG hodd.isTree.connected,
        dist_induce_eq_of_isTree hG hodd.isTree.connected] at hd
    have hcu_child : IsTreeChild R.2.1 R.2.2 c u := hchild_of huS hur hcu_adj huleaf
    have hcw_child : IsTreeChild R.2.1 R.2.2 c w := hchild_of hwS hwr hcw_adj hwleaf
    have hodd' : IsOddTree (R.2.1.induce (S' : Set (Fin R.1))) :=
      isOddTree_erase_leaf_siblings (c := ⟨c, hcS⟩) (u := ⟨u, huS⟩) (w := ⟨w, hwS⟩) hodd
        (fun h ↦ huw (congrArg Subtype.val h)) hcu_adj hcw_adj huleaf hwleaf
    have hcard' : S'.card = 2 * (m + 1) := by
      have h1 := Finset.card_erase_of_mem huS
      have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hwS⟩)
      dsimp only [S']; lia
    have hrS' : R.2.2 ∈ S' :=
      Finset.mem_erase.mpr ⟨hwr.symm, Finset.mem_erase.mpr ⟨hur.symm, hrS⟩⟩
    have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hu_not_S' : u ∉ S' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hw_not_S' : w ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hmem_S_iff : ∀ z ∈ S, z ∈ S' ∨ z = u ∨ z = w := fun z hz ↦ by
      by_cases hzw : z = w
      · exact Or.inr (Or.inr hzw)
      · by_cases hzu : z = u
        · exact Or.inr (Or.inl hzu)
        · exact Or.inl (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩)
    dsimp only [peelRunFinset]; rw [hstep_eq]
    let run' := peelRunFinset R m S'
    let v := findPartnerFinset R run'.1
    have hIH : ActiveP3Partition R.2.1 R.2.2 S' v run'.2 := ih S' hodd' hcard' hrS'
    let liftOpt : Option (Fin m) → Option (Fin (m + 1))
      | none => none
      | some j => some j.succ
    refine ⟨hS'_sub hIH.mem_partner, hIH.adj_root, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨huS, hcS, hwS, huw, hcu_child, hcw_child⟩
      · have hp := hIH.pieces_valid j
        exact ⟨hS'_sub hp.1, hS'_sub hp.2.1, hS'_sub hp.2.2.1, hp.2.2.2⟩
    · intro a b ha hb hab
      have hlf : ∀ {z y : Fin R.1} (hz : z ∈ S) (hy : y ∈ S),
          (T.neighborSet ⟨z, hz⟩).Subsingleton → R.2.1.Adj c z → R.2.1.Adj z y → y = c := by
        intro z y hz hy hsub hcz hzy
        exact congrArg Subtype.val (hsub (x := ⟨y, hy⟩) (y := ⟨c, hcS⟩) hzy hcz.symm)
      have hedge_cases : (a ∈ S' ∧ b ∈ S') ∨ s(a, b) = s(c, u) ∨ s(a, b) = s(c, w) := by
        rcases hmem_S_iff a ha with ha' | hau | haw
        · rcases hmem_S_iff b hb with hb' | hbu | hbw
          · exact Or.inl ⟨ha', hb'⟩
          · rw [hlf huS ha huleaf hcu_adj (hbu ▸ hab).symm, hbu]; exact Or.inr (Or.inl rfl)
          · rw [hlf hwS ha hwleaf hcw_adj (hbw ▸ hab).symm, hbw]; exact Or.inr (Or.inr rfl)
        · rw [hau, hlf huS hb huleaf hcu_adj (hau ▸ hab)]; exact Or.inr (Or.inl Sym2.eq_swap)
        · rw [haw, hlf hwS hb hwleaf hcw_adj (haw ▸ hab)]; exact Or.inr (Or.inr Sym2.eq_swap)
      have hmem_lift : ∀ q : Option (Fin m),
          ∀ e, e ∈ p3PartitionPieceEdges R.2.2 v (Fin.cons (u, c, w) run'.2) (liftOpt q) ↔
            e ∈ p3PartitionPieceEdges R.2.2 v run'.2 q := by rintro (_ | j) e <;> rfl
      have hnew_edge : ∀ {z : Fin R.1}, z ∉ S' →
          s(c, z) ∈ p3PartitionPieceEdges R.2.2 v (Fin.cons (u, c, w) run'.2) (some 0) →
          ∃! p, s(c, z) ∈ p3PartitionPieceEdges R.2.2 v (Fin.cons (u, c, w) run'.2) p := by
        intro z hz_not hz0
        refine ⟨some 0, hz0, fun p hp ↦ ?_⟩
        rcases p with _ | i
        · exact False.elim (hz_not (hIH.pieceEdges_mem_S hrS' none hp z (Sym2.mem_mk_right c z)))
        · refine Fin.cases (fun _ ↦ rfl) (fun j hpj ↦ ?_) i hp
          exact False.elim
            (hz_not (hIH.pieceEdges_mem_S hrS' (some j) hpj z (Sym2.mem_mk_right c z)))
      rcases hedge_cases with ⟨ha', hb'⟩ | hcu_eq | hcw_eq
      · obtain ⟨p', hp'_mem, hp'_uniq⟩ := hIH.edge_unique ha' hb' hab
        refine ⟨liftOpt p', (hmem_lift p' _).mpr hp'_mem, fun p hp ↦ ?_⟩
        rcases p with _ | i
        · exact hp'_uniq none hp ▸ rfl
        · refine Fin.cases (fun hp0 ↦ ?_) (fun j hpj ↦ ?_) i hp
          · simp only [p3PartitionPieceEdges_some, Fin.cons_zero, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hp0
            rcases hp0 with heq | heq
            · rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_right c u) with rfl | rfl <;>
                [exact (hu_not_S' ha').elim; exact (hu_not_S' hb').elim]
            · rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_right c w) with rfl | rfl <;>
                [exact (hw_not_S' ha').elim; exact (hw_not_S' hb').elim]
          · exact congrArg liftOpt (hp'_uniq (some j) hpj)
      · rw [hcu_eq]; exact hnew_edge hu_not_S' (by simp)
      · rw [hcw_eq]; exact hnew_edge hw_not_S' (by simp)
    · intro x hx
      have hnew_end : ∀ {z : Fin R.1}, z ∉ S' →
          z ∈ p3PartitionPieceEnds R.2.2 v (Fin.cons (u, c, w) run'.2) (some 0) →
          ∃! p, z ∈ p3PartitionPieceEnds R.2.2 v (Fin.cons (u, c, w) run'.2) p := by
        intro z hz_not hz0
        refine ⟨some 0, hz0, fun p hp ↦ ?_⟩
        rcases p with _ | i
        · exact False.elim (hz_not (hIH.pieceEnds_mem_S hrS' none hp))
        · refine Fin.cases (fun _ ↦ rfl) (fun j hpj ↦ ?_) i hp
          exact False.elim (hz_not (hIH.pieceEnds_mem_S hrS' (some j) hpj))
      rcases hmem_S_iff x hx with hx' | hxu | hxw
      · obtain ⟨p', hp'_mem, hp'_uniq⟩ := hIH.end_unique x hx'
        have hmem_lift : ∀ q : Option (Fin m),
            x ∈ p3PartitionPieceEnds R.2.2 v (Fin.cons (u, c, w) run'.2) (liftOpt q) ↔
              x ∈ p3PartitionPieceEnds R.2.2 v run'.2 q := by rintro (_ | j) <;> rfl
        refine ⟨liftOpt p', (hmem_lift p').mpr hp'_mem, fun p hp ↦ ?_⟩
        rcases p with _ | i
        · exact hp'_uniq none hp ▸ rfl
        · refine Fin.cases (fun hp0 ↦ ?_) (fun j hpj ↦ ?_) i hp
          · simp only [p3PartitionPieceEnds_some, Fin.cons_zero, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hp0
            rcases hp0 with rfl | rfl <;> [exact (hu_not_S' hx').elim; exact (hw_not_S' hx').elim]
          · exact congrArg liftOpt (hp'_uniq (some j) hpj)
      · rw [hxu]; exact hnew_end hu_not_S' (by simp)
      · rw [hxw]; exact hnew_end hw_not_S' (by simp)

/-- On every rooted odd tree `R : RootedFinGraph` (`IsOddTree R.2.1`), the output of
`computeOddTreeP3Partition R` forms a valid rooted $P_3$-and-$K_2$ edge partition of `R.2.1`
with respect to `R.2.2`. -/
theorem computeOddTreeP3Partition_isOddTreeP3Partition (R : RootedFinGraph)
    (hT : IsOddTree R.2.1) :
    IsOddTreeP3Partition R.2.1 R.2.2 (computeOddTreeP3Partition R).partner
      ((computeOddTreeP3Partition R).pieces ∘ finCongr (by rw [Nat.card_fin])) := by
  have h2 : 2 ≤ R.1 := by simpa using hT.two_le_card
  rcases hT.even_card with ⟨k, hk⟩
  simp only [Fintype.card_fin] at hk
  let m := (R.1 - 2) / 2
  have hcard_univ : (Finset.univ : Finset (Fin R.1)).card = 2 * (m + 1) := by
    simp only [Finset.card_univ, Fintype.card_fin, m]; lia
  let isoUniv : R.2.1 ≃g R.2.1.induce ((Finset.univ : Finset (Fin R.1)) : Set (Fin R.1)) :=
    { toEquiv := { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩, invFun := Subtype.val,
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hodd_univ : IsOddTree (R.2.1.induce ((Finset.univ : Finset (Fin R.1)) : Set (Fin R.1))) :=
    (IsOddTree.congr isoUniv).mp hT
  have hA := peelRunFinset_activeP3Partition R hT.isTree m Finset.univ hodd_univ hcard_univ
    (Finset.mem_univ R.2.2)
  let eFin : Fin ((Nat.card (Fin R.1) - 2) / 2) ≃ Fin m := finCongr (by rw [Nat.card_fin])
  let eOpt : Option (Fin ((Nat.card (Fin R.1) - 2) / 2)) ≃ Option (Fin m) :=
    Equiv.optionCongr eFin
  let v := (computeOddTreeP3Partition R).partner
  let pcs := (computeOddTreeP3Partition R).pieces
  have hedge_iff : ∀ q e, e ∈ p3PartitionPieceEdges R.2.2 v (pcs ∘ eFin) q ↔
      e ∈ p3PartitionPieceEdges R.2.2 v pcs (eOpt q) := by rintro (_ | i) e <;> rfl
  have hend_iff : ∀ q x, x ∈ p3PartitionPieceEnds R.2.2 v (pcs ∘ eFin) q ↔
      x ∈ p3PartitionPieceEnds R.2.2 v pcs (eOpt q) := by rintro (_ | i) x <;> rfl
  refine ⟨hA.adj_root, fun i ↦ (hA.pieces_valid (eFin i)).2.2.2, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · simp only [p3PartitionPieceEdges_none, Set.singleton_subset_iff, SimpleGraph.mem_edgeSet]
      exact hA.adj_root
    · simp only [p3PartitionPieceEdges_some, Function.comp_apply]
      have hp := (hA.pieces_valid (eFin i)).2.2.2
      rintro e (rfl | rfl) <;> [exact hp.2.1.1; exact hp.2.2.1]
  · intro e he
    refine Sym2.ind (fun a b (hab : s(a, b) ∈ R.2.1.edgeSet) ↦ ?_) e he
    obtain ⟨p, hp, hp_uniq⟩ := hA.edge_unique (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hp' : s(a, b) ∈ p3PartitionPieceEdges R.2.2 v pcs p := hp
    refine ⟨eOpt.symm p, ?_, fun q hq ↦ eOpt.injective ?_⟩
    · dsimp only; exact (hedge_iff (eOpt.symm p) s(a, b)).mpr (by rwa [eOpt.apply_symm_apply])
    · rw [eOpt.apply_symm_apply]; exact hp_uniq (eOpt q) ((hedge_iff q s(a, b)).mp hq)
  · intro x
    obtain ⟨p, hp, hp_uniq⟩ := hA.end_unique x (Finset.mem_univ x)
    have hp' : x ∈ p3PartitionPieceEnds R.2.2 v pcs p := hp
    refine ⟨eOpt.symm p, ?_, fun q hq ↦ eOpt.injective ?_⟩
    · dsimp only; exact (hend_iff (eOpt.symm p) x).mpr (by rwa [eOpt.apply_symm_apply])
    · rw [eOpt.apply_symm_apply]; exact hp_uniq (eOpt q) ((hend_iff q x).mp hq)

/-- Dependent-type polynomial-time existence statement for rooted odd-tree $P_3$-and-$K_2$ edge
partitions: there exists a total map `computePartition` computing, in deterministic polynomial
time on multi-stack Turing machines, a valid `IsOddTreeP3Partition` for every rooted odd tree. -/
theorem exists_computableInPolyTime_oddTreeP3Partition :
    ∃ computePartition : (R : RootedFinGraph) →
        Fin R.1 × (Fin ((R.1 - 2) / 2) → Fin R.1 × Fin R.1 × Fin R.1),
      Computability.ComputableInPolyTime encodeRootedFinGraph encodeFinOddTreeP3Witness
        (fun R ↦ ⟨R.1, (computePartition R).1, (computePartition R).2⟩) ∧
      ∀ R : RootedFinGraph, IsOddTree R.2.1 →
        IsOddTreeP3Partition R.2.1 R.2.2 (computePartition R).1
          ((computePartition R).2 ∘ finCongr (by rw [Nat.card_fin])) :=
  ⟨computeOddTreePartition, computableInPolyTime_computeOddTreeP3Partition,
    computeOddTreeP3Partition_isOddTreeP3Partition⟩

/-! ### Concrete 6-vertex benchmark non-vacuity verification -/

/-- Non-vacuity verification: instantiating `computeOddTreeP3Partition` and
`exists_computableInPolyTime_oddTreeP3Partition` on the 6-vertex rooted odd tree `⟨6, fig4Tree, 0⟩`
yields a valid rooted $P_3$-and-$K_2$ partition. -/
theorem fig4Tree_computeOddTreeP3Partition_isOddTreeP3Partition :
    IsOddTreeP3Partition fig4Tree 0
      (computeOddTreeP3Partition ⟨6, fig4Tree, 0⟩).partner
      ((computeOddTreeP3Partition ⟨6, fig4Tree, 0⟩).pieces ∘ finCongr (by rw [Nat.card_fin])) ∧
    ∃ computePartition : (R : RootedFinGraph) →
        Fin R.1 × (Fin ((R.1 - 2) / 2) → Fin R.1 × Fin R.1 × Fin R.1),
      Computability.ComputableInPolyTime encodeRootedFinGraph encodeFinOddTreeP3Witness
        (fun R ↦ ⟨R.1, (computePartition R).1, (computePartition R).2⟩) ∧
      IsOddTreeP3Partition fig4Tree 0 (computePartition ⟨6, fig4Tree, 0⟩).1
        ((computePartition ⟨6, fig4Tree, 0⟩).2 ∘ finCongr (by rw [Nat.card_fin])) := by
  refine ⟨computeOddTreeP3Partition_isOddTreeP3Partition ⟨6, fig4Tree, 0⟩ fig4Tree_isOddTree, ?_⟩
  obtain ⟨f, hf_poly, hf_spec⟩ := exists_computableInPolyTime_oddTreeP3Partition
  exact ⟨f, hf_poly, hf_spec ⟨6, fig4Tree, 0⟩ fig4Tree_isOddTree⟩

end

end Papers.arxiv_2510_00149
