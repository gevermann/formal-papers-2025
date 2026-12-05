module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

/-!
# Section 4: General Word-Representable Temporal Graphs

This module formalizes the positive structural results of Section 4 of Duncan Adamson,
*Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`), together with the static
graph analysis of the spider counterexample family `spiderWord K r`:

- **Lemma 3**: Proved in full (`gaps_adjacent`,
  `gaps_adjacent_wordProj`): adjacent vertices in $G(w)$ have symbol counts differing by at most 1.
- **Lemma 4**: Proved in full (`gaps_further`,
  `gaps_further_wordProj`): vertices at graph distance $d$ in $G(w)$ have symbol counts differing
  by at most $d$ (correcting the minor typographic print of $|\pi_{\{x\}}(w)|$ for
  $|\pi_{\{y\}}(w)|$ in the middle term on line 313 of `main.tex`).
- **Lemma 5**: Proved in full (`gaps_betwixt_symbols`,
  `gaps_betwixt_symbols_left`, `gaps_betwixt_symbols_right`): for vertices at distance $d$, the
  $i$-th occurrence of $y$ lies between the $(i - d)$-th and $(i + d)$-th occurrences of $x$.
- **Spider counterexample family (`SpiderVertex`, `spiderPeriod`, `spiderWord`)**: Exact
  adjacency (`spiderWord_adj_iff`), connectedness (`spiderWord_connected`), and diameter
  (`spiderWord_diam`: exact diameter `4` for `K ≥ 2, r ≥ 1`).

The timestep-factor decomposition, exploration lower bound, and Case-2 refutations of Corollary 2,
Lemma 6, Corollary 3, and Theorem 2 are formalized in
`Papers.arxiv_2502_07496.GeneralGraphsCounterexample`.
-/

public section

namespace Papers.arxiv_2502_07496

/-! ### 1. Positive Structural Results (Lemmas 3, 4, and 5) -/

section PositiveGeneralGraphs

variable {V : Type*}

private lemma card_filter_getElem_eq_count [DecidableEq V] (l : List V) (y : V) :
    ((Finset.univ : Finset (Fin l.length)).filter fun k ↦ l[k.val] = y).card = l.count y := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hsplit :
        ((Finset.univ : Finset (Fin (a :: as).length)).filter fun k ↦ (a :: as)[k.val] = y) =
        (if a = y then {0} else ∅) ∪
          (((Finset.univ : Finset (Fin as.length)).filter
            fun k ↦ as[k.val] = y).image Fin.succ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      cases k using Fin.cases with
      | zero =>
        split_ifs with hay
        · simp [hay]
        · simp [hay]
      | succ j =>
        split_ifs with hay
        · simp
        · simp
    rw [hsplit, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Fin.succ_injective _), ih, List.count_cons]
    · simp only [beq_iff_eq]
      split_ifs <;> simp; omega
    · split_ifs
      · simp
      · simp

private lemma occPos_lt_succ_of_alternatesIn [DecidableEq V] {w : List V} {x y : V}
    (halt : SimpleGraph.AlternatesIn w x y) {i : ℕ} (hi : i + 1 < w.count x) :
    SimpleGraph.occPos w y i < SimpleGraph.occPos w x (i + 1) := by
  set p := SimpleGraph.occPos w x (i + 1)
  have hp_lt : p < w.length := SimpleGraph.occPos_lt_length_iff.mpr hi
  have htake_len : (w.take p).length = p := by rw [List.length_take]; omega
  have hex_between : ∀ j : Fin (i + 1),
      ∃ q : ℕ, ∃ hq : q < w.length, SimpleGraph.occPos w x j.val < q ∧
        q < SimpleGraph.occPos w x (j.val + 1) ∧ w[q]'hq = y := by
    intro j
    have hj1 : j.val < w.count x := by omega
    have hj2 : j.val + 1 < w.count x := by omega
    have hp1 : SimpleGraph.occPos w x j.val < w.length := SimpleGraph.occPos_lt_length_iff.mpr hj1
    have hp2 : SimpleGraph.occPos w x (j.val + 1) < w.length :=
      SimpleGraph.occPos_lt_length_iff.mpr hj2
    have hlt12 : SimpleGraph.occPos w x j.val < SimpleGraph.occPos w x (j.val + 1) :=
      SimpleGraph.occPos_strictMono (Nat.lt_succ_self _) hj2
    have hw1 : w[SimpleGraph.occPos w x j.val]'hp1 = x := SimpleGraph.getElem_occPos hj1
    have hw2 : w[SimpleGraph.occPos w x (j.val + 1)]'hp2 = x := SimpleGraph.getElem_occPos hj2
    obtain ⟨q, hq, h1q, hq2, hwq⟩ :=
      ((SimpleGraph.alternatesIn_def w x y).mp halt).2.2.2.1 _ _ hp1 hp2 hlt12 hw1 hw2
    exact ⟨q, hq, h1q, hq2, hwq⟩
  have hq_lt_p : ∀ j : Fin (i + 1), Classical.choose (hex_between j) < (w.take p).length := by
    intro j
    obtain ⟨_, _, hq2, _⟩ := Classical.choose_spec (hex_between j)
    have hle : SimpleGraph.occPos w x (j.val + 1) ≤ p := by
      by_cases heq : j.val + 1 = i + 1
      · rw [heq]
      · exact Nat.le_of_lt (SimpleGraph.occPos_strictMono (by omega) hi)
    omega
  let f : Fin (i + 1) →
      ((Finset.univ : Finset (Fin (w.take p).length)).filter fun k ↦ (w.take p)[k.val] = y) :=
    fun j ↦ ⟨⟨Classical.choose (hex_between j), hq_lt_p j⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_take]
      exact (Classical.choose_spec (hex_between j)).choose_spec.2.2⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hq_eq : Classical.choose (hex_between j₁) = Classical.choose (hex_between j₂) :=
      congrArg (fun a ↦ a.val.val) heq
    rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
    · obtain ⟨_, h1a, h1b, _⟩ := Classical.choose_spec (hex_between j₁)
      obtain ⟨_, h2a, h2b, _⟩ := Classical.choose_spec (hex_between j₂)
      have hmid : SimpleGraph.occPos w x (j₁.val + 1) ≤ SimpleGraph.occPos w x j₂.val := by
        by_cases he : j₁.val + 1 = j₂.val
        · rw [he]
        · exact Nat.le_of_lt (SimpleGraph.occPos_strictMono (by omega) (by omega))
      omega
    · exact Fin.ext hval
    · obtain ⟨_, h1a, h1b, _⟩ := Classical.choose_spec (hex_between j₁)
      obtain ⟨_, h2a, h2b, _⟩ := Classical.choose_spec (hex_between j₂)
      have hmid : SimpleGraph.occPos w x (j₂.val + 1) ≤ SimpleGraph.occPos w x j₁.val := by
        by_cases he : j₂.val + 1 = j₁.val
        · rw [he]
        · exact Nat.le_of_lt (SimpleGraph.occPos_strictMono (by omega) (by omega))
      omega
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe, card_filter_getElem_eq_count] at hcard
  have hsplit : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
  have hocc_eq : SimpleGraph.occPos w y i = SimpleGraph.occPos (w.take p) y i := by
    conv_lhs => rw [hsplit]
    exact SimpleGraph.occPos_append_left (by omega)
  rw [hocc_eq]
  have hlt_take : SimpleGraph.occPos (w.take p) y i < (w.take p).length :=
    SimpleGraph.occPos_lt_length_iff.mpr (by omega)
  omega

private lemma occPos_le_succ_of_adj {w : List V} {x y : V}
    (hadj : (wordGraph w).Adj x y) (i : ℕ) :
    SimpleGraph.occPos w y i ≤ SimpleGraph.occPos w x (i + 1) := by
  classical
  by_cases hi : i + 1 < w.count x
  · exact Nat.le_of_lt (occPos_lt_succ_of_alternatesIn ((wordGraph_adj_iff w x y).mp hadj) hi)
  · have heq : SimpleGraph.occPos w x (i + 1) = w.length :=
      SimpleGraph.occPos_eq_length_iff.mpr (by omega)
    rw [heq]
    exact SimpleGraph.occPos_le_length w y i

/-- **Lemma 3**:
If `(x, y)` is an edge of `wordGraph w`, then the multiplicities of `x` and `y` in `w` differ by
at most `1`. -/
theorem gaps_adjacent [DecidableEq V] {w : List V} {x y : V} (hadj : (wordGraph w).Adj x y) :
    w.count x ≤ w.count y + 1 ∧ w.count y ≤ w.count x + 1 := by
  have hle : ∀ {a b : V}, (wordGraph w).Adj a b → w.count a ≤ w.count b + 1 := by
    intro a b hab
    by_contra hgt
    have hi : w.count b + 1 < w.count a := by omega
    have hlt := occPos_lt_succ_of_alternatesIn ((wordGraph_adj_iff w a b).mp hab) hi
    have hb : SimpleGraph.occPos w b (w.count b) = w.length :=
      SimpleGraph.occPos_eq_length_iff.mpr le_rfl
    have ha : SimpleGraph.occPos w a (w.count b + 1) < w.length :=
      SimpleGraph.occPos_lt_length_iff.mpr hi
    omega
  exact ⟨hle hadj, hle hadj.symm⟩

/-- **Lemma 3** (`\label{lem:gaps_adjacent}`, projection-length form):
`|\pi_{\{x\}}(w)| - 1 ≤ |\pi_{\{y\}}(w)| ≤ |\pi_{\{x\}}(w)| + 1`. -/
theorem gaps_adjacent_wordProj [DecidableEq V] {w : List V} {x y : V}
    (hadj : (wordGraph w).Adj x y) :
    (wordProj {x} w).length ≤ (wordProj {y} w).length + 1 ∧
    (wordProj {y} w).length ≤ (wordProj {x} w).length + 1 := by
  simpa only [length_wordProj_singleton] using gaps_adjacent hadj

private lemma gaps_walk [DecidableEq V] {w : List V} {x y : V}
    (p : (wordGraph w).Walk x y) :
    w.count x ≤ w.count y + p.length ∧ w.count y ≤ w.count x + p.length := by
  induction p with
  | nil => simp
  | cons hadj rest ih =>
    have hstep := gaps_adjacent hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- **Lemma 4**:
For any two vertices `x` and `y` in the same connected component of `wordGraph w` at distance
`d = (wordGraph w).dist x y`, their symbol multiplicities in `w` differ by at most `d`. -/
theorem gaps_further [DecidableEq V] {w : List V} {x y : V}
    (hreach : (wordGraph w).Reachable x y) :
    w.count x ≤ w.count y + (wordGraph w).dist x y ∧
    w.count y ≤ w.count x + (wordGraph w).dist x y := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  simpa only [hp] using gaps_walk p

/-- **Lemma 4** (`\label{lem:gaps_further}`, projection-length form):
`|\pi_{\{x\}}(w)| - d ≤ |\pi_{\{y\}}(w)| ≤ |\pi_{\{x\}}(w)| + d` for `d = dist(x, y)`. -/
theorem gaps_further_wordProj [DecidableEq V] {w : List V} {x y : V}
    (hreach : (wordGraph w).Reachable x y) :
    (wordProj {x} w).length ≤ (wordProj {y} w).length + (wordGraph w).dist x y ∧
    (wordProj {y} w).length ≤ (wordProj {x} w).length + (wordGraph w).dist x y := by
  simpa only [length_wordProj_singleton] using gaps_further hreach

private lemma occPos_le_add_walk {w : List V} {x y : V}
    (p : (wordGraph w).Walk x y) (i : ℕ) :
    SimpleGraph.occPos w y i ≤ SimpleGraph.occPos w x (i + p.length) := by
  induction p generalizing i with
  | nil => simp
  | cons hadj rest ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have h1 := ih i
    have h2 := occPos_le_succ_of_adj hadj (i + rest.length)
    exact h1.trans (by simpa [Nat.add_assoc] using h2)

/-- **Lemma 5** (`\label{lem:gaps_betwixt_symbols}`, upper inequality):
If `x` and `y` are reachable in `wordGraph w` at distance `d = (wordGraph w).dist x y`, then the
`i`-th occurrence of `y` appears at or before the `(i + d)`-th occurrence of `x`. -/
theorem gaps_betwixt_symbols_right {w : List V} {x y : V}
    (hreach : (wordGraph w).Reachable x y) (i : ℕ) :
    SimpleGraph.occPos w y i ≤ SimpleGraph.occPos w x (i + (wordGraph w).dist x y) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  simpa only [hp] using occPos_le_add_walk p i

/-- **Lemma 5** (`\label{lem:gaps_betwixt_symbols}`, lower inequality):
For `d = (wordGraph w).dist x y ≤ i`, the `(i - d)`-th occurrence of `x` appears at or before the
`i`-th occurrence of `y`. -/
theorem gaps_betwixt_symbols_left {w : List V} {x y : V}
    (hreach : (wordGraph w).Reachable x y) {i : ℕ} (hi : (wordGraph w).dist x y ≤ i) :
    SimpleGraph.occPos w x (i - (wordGraph w).dist x y) ≤ SimpleGraph.occPos w y i := by
  have h := gaps_betwixt_symbols_right hreach.symm (i - (wordGraph w).dist x y)
  have hcomm : (wordGraph w).dist y x = (wordGraph w).dist x y := SimpleGraph.dist_comm
  rw [hcomm, Nat.sub_add_cancel hi] at h
  exact h

/-- **Lemma 5** (`\label{lem:gaps_betwixt_symbols}`, combined two-sided form):
For any reachable pair `x, y` at distance `d = (wordGraph w).dist x y` and every `i ≥ d`,
`occPos w x (i - d) ≤ occPos w y i ≤ occPos w x (i + d)`. -/
theorem gaps_betwixt_symbols {w : List V} {x y : V}
    (hreach : (wordGraph w).Reachable x y) {i : ℕ} (hi : (wordGraph w).dist x y ≤ i) :
    SimpleGraph.occPos w x (i - (wordGraph w).dist x y) ≤ SimpleGraph.occPos w y i ∧
    SimpleGraph.occPos w y i ≤ SimpleGraph.occPos w x (i + (wordGraph w).dist x y) :=
  ⟨gaps_betwixt_symbols_left hreach hi, gaps_betwixt_symbols_right hreach i⟩

end PositiveGeneralGraphs

/-! ### 2. Spider Family Definitions and Static Graph Properties -/

section SpiderStatic

/-- Vertex set of the `K`-legged spider tree of leg length 2 (`2 * K + 1` vertices):
center vertex `center`, middle vertices `mid i`, and leaves `leaf i` for `i : Fin K`. -/
inductive SpiderVertex (K : ℕ) : Type
  | leaf (i : Fin K)
  | mid (i : Fin K)
  | center
  deriving DecidableEq

/-- Canonical equivalence between `SpiderVertex K` and `Fin K ⊕ Fin K ⊕ Unit`. -/
def spiderVertexEquiv (K : ℕ) : SpiderVertex K ≃ Fin K ⊕ Fin K ⊕ Unit where
  toFun
    | .leaf i => Sum.inl i
    | .mid i => Sum.inr (Sum.inl i)
    | .center => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl i => .leaf i
    | Sum.inr (Sum.inl i) => .mid i
    | Sum.inr (Sum.inr ()) => .center
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | (i | u) <;> [rfl; rfl; (cases u; rfl)]

/-- `Fintype` instance on `SpiderVertex K` with cardinality `2 * K + 1`. -/
instance instFintypeSpiderVertex (K : ℕ) : Fintype (SpiderVertex K) :=
  Fintype.ofEquiv _ (spiderVertexEquiv K).symm

/-- `Nonempty` instance on `SpiderVertex K` (witnessed by `SpiderVertex.center`). -/
instance instNonemptySpiderVertex (K : ℕ) : Nonempty (SpiderVertex K) :=
  ⟨.center⟩

/-- Cardinality of `SpiderVertex K` is `2 * K + 1`. -/
theorem card_spiderVertex (K : ℕ) : Fintype.card (SpiderVertex K) = 2 * K + 1 := by
  rw [Fintype.card_congr (spiderVertexEquiv K)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- The leg blocks `(a_0 b_0 a_0) ... (a_{K-1} b_{K-1} a_{K-1})` of `spiderPeriod K`. -/
def spiderLegs (K : ℕ) : List (SpiderVertex K) :=
  (List.finRange K).flatMap fun i ↦ [.leaf i, .mid i, .leaf i]

/-- The reversed list of middle vertices `b_{K-1} ... b_0` in `spiderPeriod K`. -/
def spiderMidsRev (K : ℕ) : List (SpiderVertex K) :=
  (List.finRange K).reverse.map .mid

/-- One period of the uniform spider word over `SpiderVertex K` (length `4 * K + 2`, every vertex
occurring twice): $(a_0 b_0 a_0)(a_1 b_1 a_1)\cdots(a_{K-1} b_{K-1} a_{K-1})\,c\,b_{K-1}\cdots
b_0\,c$. -/
def spiderPeriod (K : ℕ) : List (SpiderVertex K) :=
  spiderLegs K ++ [.center] ++ spiderMidsRev K ++ [.center]

/-- The `r`-fold periodic spider word over `SpiderVertex K` (length `r * (4 * K + 2)`). -/
def spiderWord (K r : ℕ) : List (SpiderVertex K) :=
  wordPow (spiderPeriod K) r

/-- Decomposition identity for `spiderPeriod K`. -/
theorem spiderPeriod_eq (K : ℕ) :
    spiderPeriod K = spiderLegs K ++ [.center] ++ spiderMidsRev K ++ [.center] := by
  rfl

/-- Unfolding identity for `spiderWord K r`. -/
theorem spiderWord_eq (K r : ℕ) : spiderWord K r = wordPow (spiderPeriod K) r := by
  rfl

/-- Unfolding identity for `spiderLegs K`. -/
theorem spiderLegs_eq (K : ℕ) :
    spiderLegs K = (List.finRange K).flatMap fun i ↦ [.leaf i, .mid i, .leaf i] := by
  rfl

/-- `spiderMidsRev K` has no duplicate vertices. -/
theorem nodup_spiderMidsRev (K : ℕ) : (spiderMidsRev K).Nodup :=
  List.Nodup.map (fun _ _ h ↦ SpiderVertex.mid.inj h)
    (List.nodup_reverse.mpr (List.nodup_finRange K))

/-- Membership characterization for `spiderMidsRev K`. -/
theorem mem_spiderMidsRev_iff {K : ℕ} (v : SpiderVertex K) :
    v ∈ spiderMidsRev K ↔ ∃ i : Fin K, v = .mid i := by
  simp only [spiderMidsRev, List.mem_map, List.mem_reverse, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

private lemma finRange_split {K : ℕ} (i : Fin K) :
    List.finRange K =
      (List.finRange K).take i.val ++ [i] ++ (List.finRange K).drop (i.val + 1) := by
  have hdrop : (List.finRange K).drop i.val = i :: (List.finRange K).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact i.isLt)]
    simp
  rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]

private lemma length_spiderLegs (K : ℕ) : (spiderLegs K).length = 3 * K := by
  simp only [spiderLegs, List.length_flatMap]
  have hmap : (List.finRange K).map
      (fun i : Fin K ↦ ([SpiderVertex.leaf i, .mid i, .leaf i]).length) =
      List.replicate K 3 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private lemma length_spiderMidsRev (K : ℕ) : (spiderMidsRev K).length = K := by
  simp [spiderMidsRev]

/-- Length of one spider period is `4 * K + 2`. -/
theorem length_spiderPeriod (K : ℕ) : (spiderPeriod K).length = 4 * K + 2 := by
  simp only [spiderPeriod, List.length_append, length_spiderLegs, length_spiderMidsRev,
    List.length_cons, List.length_nil]
  omega

/-- Length of `spiderWord K r` is `r * (4 * K + 2)`. -/
theorem length_spiderWord (K r : ℕ) : (spiderWord K r).length = r * (4 * K + 2) := by
  rw [spiderWord, length_wordPow, length_spiderPeriod]

private lemma count_spiderLegs_leaf {K : ℕ} (i : Fin K) :
    (spiderLegs K).count (.leaf i) = 2 := by
  rw [spiderLegs, List.count_flatMap]
  have hsum_eq :
      ((List.finRange K).map
        (List.count (SpiderVertex.leaf i) ∘ fun j ↦ [.leaf j, .mid j, .leaf j])).sum =
      ((List.finRange K).map fun j ↦ if j = i then 2 else 0).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hsum_eq, finRange_split i, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  have hzero_l : (((List.finRange K).take i.val).map fun j ↦ if j = i then 2 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
    have hj_lt : j.val < i.val := by
      rw [← hget]; simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      have hlen : idx < ((List.finRange K).take i.val).length := hidx
      rw [List.length_take, List.length_finRange] at hlen
      omega
    have hne : j ≠ i := fun h ↦ by rw [h] at hj_lt; omega
    simp [hne]
  have hzero_r :
      (((List.finRange K).drop (i.val + 1)).map fun j ↦ if j = i then 2 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
    have hj_gt : i.val < j.val := by
      rw [← hget]; simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
    have hne : j ≠ i := fun h ↦ by rw [h] at hj_gt; omega
    simp [hne]
  rw [hzero_l, hzero_r]
  simp

private lemma count_spiderLegs_mid {K : ℕ} (i : Fin K) :
    (spiderLegs K).count (.mid i) = 1 := by
  rw [spiderLegs, List.count_flatMap]
  have hsum_eq :
      ((List.finRange K).map
        (List.count (SpiderVertex.mid i) ∘ fun j ↦ [.leaf j, .mid j, .leaf j])).sum =
      ((List.finRange K).map fun j ↦ if j = i then 1 else 0).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hsum_eq]
  have hcnt : ((List.finRange K).map fun j ↦ if j = i then 1 else 0).sum =
      (List.finRange K).count i := by
    induction (List.finRange K) with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih]
      split_ifs <;> omega
  rw [hcnt]
  exact List.count_eq_one_of_mem (List.nodup_finRange K) (List.mem_finRange i)

private lemma count_spiderLegs_center (K : ℕ) :
    (spiderLegs K).count .center = 0 := by
  apply List.count_eq_zero.mpr
  simp [spiderLegs]

private lemma count_spiderMidsRev_mid {K : ℕ} (i : Fin K) :
    (spiderMidsRev K).count (.mid i) = 1 := by
  rw [spiderMidsRev, List.count_map_of_injective _ _ (fun _ _ h ↦ SpiderVertex.mid.inj h),
    List.count_reverse]
  exact List.count_eq_one_of_mem (List.nodup_finRange K) (List.mem_finRange i)

private lemma count_spiderMidsRev_leaf {K : ℕ} (i : Fin K) :
    (spiderMidsRev K).count (.leaf i) = 0 := by
  apply List.count_eq_zero.mpr
  simp [spiderMidsRev]

private lemma count_spiderMidsRev_center (K : ℕ) :
    (spiderMidsRev K).count .center = 0 := by
  apply List.count_eq_zero.mpr
  simp [spiderMidsRev]

/-- Every vertex appears exactly twice in `spiderPeriod K`. -/
theorem count_spiderPeriod (K : ℕ) (v : SpiderVertex K) :
    (spiderPeriod K).count v = 2 := by
  simp only [spiderPeriod, List.count_append]
  cases v with
  | leaf i =>
    rw [count_spiderLegs_leaf, count_spiderMidsRev_leaf]
    simp
  | mid i =>
    rw [count_spiderLegs_mid, count_spiderMidsRev_mid]
    simp
  | center =>
    rw [count_spiderLegs_center, count_spiderMidsRev_center]
    simp

private lemma spiderLegs_split {K : ℕ} (i : Fin K) :
    spiderLegs K =
      ((List.finRange K).take i.val).flatMap (fun j ↦ [.leaf j, .mid j, .leaf j]) ++
      [.leaf i, .mid i, .leaf i] ++
      ((List.finRange K).drop (i.val + 1)).flatMap (fun j ↦ [.leaf j, .mid j, .leaf j]) := by
  conv_lhs => rw [spiderLegs, finRange_split i]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma length_spiderLegs_take {K : ℕ} (i : Fin K) :
    (((List.finRange K).take i.val).flatMap
      (fun j ↦ ([SpiderVertex.leaf j, .mid j, .leaf j]))).length = 3 * i.val := by
  rw [List.length_flatMap]
  have hmap : ((List.finRange K).take i.val).map
      (fun j ↦ ([SpiderVertex.leaf j, .mid j, .leaf j]).length) = List.replicate i.val 3 := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private lemma not_mem_spiderLegs_take_leaf {K : ℕ} (i : Fin K) :
    SpiderVertex.leaf i ∉
      ((List.finRange K).take i.val).flatMap (fun j ↦ [.leaf j, .mid j, .leaf j]) := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and]
  intro j hj hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
  have hj_lt : j.val < i.val := by
    rw [← hget]; simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    have hlt := hidx
    rw [List.length_take, List.length_finRange] at hlt
    omega
  rcases hmem with h | h | h
  · have := SpiderVertex.leaf.inj h; omega
  · cases h
  · have := SpiderVertex.leaf.inj h; omega

private lemma not_mem_spiderLegs_take_mid {K : ℕ} (i : Fin K) :
    SpiderVertex.mid i ∉
      ((List.finRange K).take i.val).flatMap (fun j ↦ [.leaf j, .mid j, .leaf j]) := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and]
  intro j hj hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
  have hj_lt : j.val < i.val := by
    rw [← hget]; simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    have hlt := hidx
    rw [List.length_take, List.length_finRange] at hlt
    omega
  rcases hmem with h | h | h
  · cases h
  · have := SpiderVertex.mid.inj h; omega
  · cases h

private lemma occPos_spiderPeriod_leaf0 {K : ℕ} (i : Fin K) :
    SimpleGraph.occPos (spiderPeriod K) (.leaf i) 0 = 3 * i.val := by
  have h1 : SimpleGraph.occPos (spiderPeriod K) (.leaf i) 0 =
      SimpleGraph.occPos (spiderLegs K) (.leaf i) 0 := by
    simp only [spiderPeriod, List.append_assoc]
    rw [SimpleGraph.occPos_append_left (by rw [count_spiderLegs_leaf]; omega)]
  rw [h1, spiderLegs_split i, List.append_assoc]
  have hcnt0 : (((List.finRange K).take i.val).flatMap
      (fun j ↦ [SpiderVertex.leaf j, .mid j, .leaf j])).count (.leaf i) = 0 :=
    List.count_eq_zero.mpr (not_mem_spiderLegs_take_leaf i)
  rw [SimpleGraph.occPos_append_right (by omega), length_spiderLegs_take, hcnt0]
  simp [SimpleGraph.occPos_cons_zero]

private lemma occPos_spiderPeriod_leaf1 {K : ℕ} (i : Fin K) :
    SimpleGraph.occPos (spiderPeriod K) (.leaf i) 1 = 3 * i.val + 2 := by
  have h1 : SimpleGraph.occPos (spiderPeriod K) (.leaf i) 1 =
      SimpleGraph.occPos (spiderLegs K) (.leaf i) 1 := by
    simp only [spiderPeriod, List.append_assoc]
    rw [SimpleGraph.occPos_append_left (by rw [count_spiderLegs_leaf]; omega)]
  rw [h1, spiderLegs_split i, List.append_assoc]
  have hcnt0 : (((List.finRange K).take i.val).flatMap
      (fun j ↦ [SpiderVertex.leaf j, .mid j, .leaf j])).count (.leaf i) = 0 :=
    List.count_eq_zero.mpr (not_mem_spiderLegs_take_leaf i)
  rw [SimpleGraph.occPos_append_right (by omega), length_spiderLegs_take, hcnt0]
  simp only [Nat.sub_zero, List.cons_append]
  rw [SimpleGraph.occPos_cons_succ, SimpleGraph.occPos_cons_ne (fun h ↦ by cases h),
    SimpleGraph.occPos_cons_zero]

private lemma occPos_spiderPeriod_mid0 {K : ℕ} (i : Fin K) :
    SimpleGraph.occPos (spiderPeriod K) (.mid i) 0 = 3 * i.val + 1 := by
  have h1 : SimpleGraph.occPos (spiderPeriod K) (.mid i) 0 =
      SimpleGraph.occPos (spiderLegs K) (.mid i) 0 := by
    simp only [spiderPeriod, List.append_assoc]
    rw [SimpleGraph.occPos_append_left (by rw [count_spiderLegs_mid]; omega)]
  rw [h1, spiderLegs_split i, List.append_assoc]
  have hcnt0 : (((List.finRange K).take i.val).flatMap
      (fun j ↦ [SpiderVertex.leaf j, .mid j, .leaf j])).count (.mid i) = 0 :=
    List.count_eq_zero.mpr (not_mem_spiderLegs_take_mid i)
  rw [SimpleGraph.occPos_append_right (by omega), length_spiderLegs_take, hcnt0]
  simp only [Nat.sub_zero, List.cons_append]
  rw [SimpleGraph.occPos_cons_ne (fun h ↦ by cases h), SimpleGraph.occPos_cons_zero]

private lemma occPos_spiderPeriod_mid1 {K : ℕ} (i : Fin K) :
    SimpleGraph.occPos (spiderPeriod K) (.mid i) 1 = 4 * K - i.val := by
  have hpos_mids : SimpleGraph.occPos (spiderMidsRev K) (.mid i) 0 = K - 1 - i.val := by
    have hlt : K - 1 - i.val < (spiderMidsRev K).length := by
      rw [length_spiderMidsRev]; omega
    have hget : (spiderMidsRev K)[K - 1 - i.val]'hlt = .mid i := by
      simp only [spiderMidsRev, List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast]
      omega
    have hnd : (spiderMidsRev K).Nodup :=
      List.Nodup.map (fun _ _ h ↦ SpiderVertex.mid.inj h)
        (List.nodup_reverse.mpr (List.nodup_finRange K))
    have htake0 : ((spiderMidsRev K).take (K - 1 - i.val)).count (.mid i) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hmem
      have hj_lt : j < K - 1 - i.val := by
        have := hj; rw [List.length_take, length_spiderMidsRev] at this; omega
      have hgetj' : (spiderMidsRev K)[j]'(by rw [length_spiderMidsRev]; omega) = .mid i := by
        simpa [List.getElem_take] using hgetj
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j, by rw [length_spiderMidsRev]; omega⟩)
        (a₂ := ⟨K - 1 - i.val, hlt⟩) (hgetj'.trans hget.symm)
      have : j = K - 1 - i.val := congrArg Fin.val hinj
      omega
    exact ((SimpleGraph.occPos_eq_iff).mpr ⟨hlt, hget, htake0⟩).2
  have hmid_cnt : (spiderLegs K ++ [SpiderVertex.center]).count (SpiderVertex.mid i) = 1 := by
    rw [List.count_append, count_spiderLegs_mid]
    simp
  have hmid_len : (spiderLegs K ++ [SpiderVertex.center]).length = 3 * K + 1 := by
    rw [List.length_append, length_spiderLegs]; simp
  have h1 : SimpleGraph.occPos (spiderPeriod K) (.mid i) 1 =
      SimpleGraph.occPos
        ((spiderLegs K ++ [SpiderVertex.center]) ++ spiderMidsRev K) (.mid i) 1 := by
    rw [spiderPeriod, SimpleGraph.occPos_append_left]
    rw [List.count_append, hmid_cnt, count_spiderMidsRev_mid]
    omega
  rw [h1, SimpleGraph.occPos_append_right (by omega), hmid_len, hmid_cnt]
  simp only [Nat.sub_self, hpos_mids]
  omega

private lemma occPos_spiderPeriod_center0 (K : ℕ) :
    SimpleGraph.occPos (spiderPeriod K) .center 0 = 3 * K := by
  simp only [spiderPeriod, List.append_assoc]
  rw [SimpleGraph.occPos_append_right (by rw [count_spiderLegs_center]),
    length_spiderLegs, count_spiderLegs_center]
  simp [SimpleGraph.occPos_cons_zero]

private lemma occPos_spiderPeriod_center1 (K : ℕ) :
    SimpleGraph.occPos (spiderPeriod K) .center 1 = 4 * K + 1 := by
  have hpre_cnt :
      (spiderLegs K ++ [SpiderVertex.center] ++ spiderMidsRev K).count
        SpiderVertex.center = 1 := by
    simp only [List.count_append, count_spiderLegs_center, count_spiderMidsRev_center]
    simp
  have hpre_len :
      (spiderLegs K ++ [SpiderVertex.center] ++ spiderMidsRev K).length = 4 * K + 1 := by
    simp only [List.length_append, length_spiderLegs, length_spiderMidsRev,
      List.length_cons, List.length_nil]
    omega
  rw [spiderPeriod, SimpleGraph.occPos_append_right (by omega), hpre_len, hpre_cnt]
  simp [SimpleGraph.occPos_cons_zero]

/-- Exact adjacency characterization of `wordGraph (spiderWord K r)` (for `r ≥ 1`):
the spider tree with center `center`, middle vertices `mid i` adjacent to `center`, and leaves
`leaf i` adjacent only to `mid i`. -/
theorem spiderWord_adj_iff {K r : ℕ} (hr : 1 ≤ r) (u v : SpiderVertex K) :
    (wordGraph (spiderWord K r)).Adj u v ↔
      (∃ i : Fin K, (u = .leaf i ∧ v = .mid i) ∨ (u = .mid i ∧ v = .leaf i) ∨
        (u = .mid i ∧ v = .center) ∨ (u = .center ∧ v = .mid i)) := by
  have hunif : ∀ x y : SpiderVertex K,
      (spiderPeriod K).count x = (spiderPeriod K).count y :=
    fun x y ↦ by rw [count_spiderPeriod, count_spiderPeriod]
  rw [spiderWord, wordGraph_wordPow_eq hr hunif, wordGraph_adj_iff,
    SimpleGraph.alternatesIn_iff_occPos_two (count_spiderPeriod K u) (count_spiderPeriod K v)]
  cases u with
  | leaf i =>
    cases v with
    | leaf j =>
      rw [occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1,
        occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1]
      constructor
      · intro ⟨_, h⟩; omega
      · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
    | mid j =>
      rw [occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1,
        occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1]
      constructor
      · intro ⟨_, h⟩
        have hij : i = j := Fin.ext (by omega)
        exact ⟨i, Or.inl ⟨rfl, congrArg SpiderVertex.mid hij.symm⟩⟩
      · rintro ⟨k, ⟨h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
        · have hi := SpiderVertex.leaf.inj h1
          have hj := SpiderVertex.mid.inj h2
          subst hi hj
          refine ⟨(fun h ↦ by cases h), Or.inl ?_⟩
          omega
        · cases h
        · cases h
        · cases h
    | center =>
      rw [occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1,
        occPos_spiderPeriod_center0, occPos_spiderPeriod_center1]
      constructor
      · intro ⟨_, h⟩; omega
      · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
  | mid i =>
    cases v with
    | leaf j =>
      rw [occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1,
        occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1]
      constructor
      · intro ⟨_, h⟩
        have hij : i = j := Fin.ext (by omega)
        exact ⟨i, Or.inr (Or.inl ⟨rfl, congrArg SpiderVertex.leaf hij.symm⟩)⟩
      · rintro ⟨k, ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩
        · cases h
        · have hi := SpiderVertex.mid.inj h1
          have hj := SpiderVertex.leaf.inj h2
          subst hi hj
          refine ⟨(fun h ↦ by cases h), Or.inr ?_⟩
          omega
        · cases h
        · cases h
    | mid j =>
      rw [occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1,
        occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1]
      constructor
      · intro ⟨_, h⟩; omega
      · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩ <;> cases h
    | center =>
      rw [occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1,
        occPos_spiderPeriod_center0, occPos_spiderPeriod_center1]
      constructor
      · intro _; exact ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · intro _
        refine ⟨(fun h ↦ by cases h), Or.inl ?_⟩
        omega
  | center =>
    cases v with
    | leaf j =>
      rw [occPos_spiderPeriod_center0, occPos_spiderPeriod_center1,
        occPos_spiderPeriod_leaf0, occPos_spiderPeriod_leaf1]
      constructor
      · intro ⟨_, h⟩; omega
      · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩ <;> cases h
    | mid j =>
      rw [occPos_spiderPeriod_center0, occPos_spiderPeriod_center1,
        occPos_spiderPeriod_mid0, occPos_spiderPeriod_mid1]
      constructor
      · intro _; exact ⟨j, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · intro _
        refine ⟨(fun h ↦ by cases h), Or.inr ?_⟩
        omega
    | center =>
      constructor
      · intro ⟨hne, _⟩; exact absurd rfl hne
      · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩ <;> cases h

/-- `spiderWord K r` represents `wordGraph (spiderWord K r)` for `r ≥ 1`. -/
theorem spiderWord_represents {K r : ℕ} (hr : 1 ≤ r) :
    (wordGraph (spiderWord K r)).Represents (spiderWord K r) :=
  wordGraph_represents fun v ↦
    (mem_wordPow_iff hr).mpr (List.count_pos_iff.mp (by rw [count_spiderPeriod]; omega))

/-- `wordGraph (spiderWord K r)` is connected for all `K` and `r ≥ 1`. -/
theorem spiderWord_connected {K r : ℕ} (hr : 1 ≤ r) :
    (wordGraph (spiderWord K r)).Connected := by
  have hreach : ∀ v : SpiderVertex K, (wordGraph (spiderWord K r)).Reachable v .center := by
    intro v
    cases v with
    | leaf i =>
      have h1 : (wordGraph (spiderWord K r)).Adj (.leaf i) (.mid i) :=
        (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : (wordGraph (spiderWord K r)).Adj (.mid i) .center :=
        (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      exact h1.reachable.trans h2.reachable
    | mid i =>
      exact ((spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).reachable
    | center => exact SimpleGraph.Reachable.refl _
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm

/-- Exact diameter of `wordGraph (spiderWord K r)` is `4` for all `K ≥ 2` and `r ≥ 1`. -/
theorem spiderWord_diam {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) :
    (wordGraph (spiderWord K r)).diam = 4 := by
  set G := wordGraph (spiderWord K r)
  have hwalk_center : ∀ v : SpiderVertex K, ∃ p : G.Walk v .center, p.length ≤ 2 := by
    intro v
    cases v with
    | leaf i =>
      have h1 : G.Adj (.leaf i) (.mid i) := (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : G.Adj (.mid i) .center :=
        (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
    | mid i =>
      have h2 : G.Adj (.mid i) .center :=
        (spiderWord_adj_iff hr _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      exact ⟨.cons h2 .nil, by simp⟩
    | center => exact ⟨.nil, by simp⟩
  have hediam_le : G.ediam ≤ 4 := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨p, hp⟩ := hwalk_center u
    obtain ⟨q, hq⟩ := hwalk_center v
    have hle : G.edist u v ≤ (p.append q.reverse).length := SimpleGraph.edist_le _
    calc G.edist u v ≤ ((p.append q.reverse).length : ℕ∞) := hle
      _ ≤ (4 : ℕ) := by
        exact_mod_cast (by simp only [SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]; omega : (p.append q.reverse).length ≤ 4)
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hge4 : (4 : ℕ∞) ≤ G.edist (.leaf i0) (.leaf i1) := by
    have hconn := spiderWord_connected (K := K) hr
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.leaf i0) (.leaf i1)
    have hwalk_ge : ∀ {u v : SpiderVertex K} (q : G.Walk u v),
        u = .leaf i0 → v = .leaf i1 → 4 ≤ q.length := by
      intro u v q hu hv
      cases q with
      | nil => exact absurd (SpiderVertex.leaf.inj (hu.symm.trans hv)) hi01
      | @cons _ v₁ _ h01 q1 =>
        rw [hu] at h01
        have hv1 : v₁ = .mid i0 := by
          obtain ⟨k, ⟨h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ := (spiderWord_adj_iff hr _ _).mp h01
          · have hk := SpiderVertex.leaf.inj h1; subst hk; exact h2
          · cases h
          · cases h
          · cases h
        cases q1 with
        | nil => cases (hv1.symm.trans hv)
        | @cons _ v₂ _ h12 q2 =>
          rw [hv1] at h12
          have hv2 : v₂ = .leaf i0 ∨ v₂ = .center := by
            obtain ⟨k, ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h, _⟩⟩ :=
              (spiderWord_adj_iff hr _ _).mp h12
            · cases h
            · have hk := SpiderVertex.mid.inj h1; subst hk; exact Or.inl h2
            · exact Or.inr h2
            · cases h
          cases q2 with
          | nil =>
            rcases hv2 with h2 | h2
            · exact absurd (SpiderVertex.leaf.inj (h2.symm.trans hv)) hi01
            · cases (h2.symm.trans hv)
          | @cons _ v₃ _ h23 q3 =>
            cases q3 with
            | nil =>
              rw [hv] at h23
              rcases hv2 with h2 | h2
              · rw [h2] at h23
                obtain ⟨k, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ :=
                  (spiderWord_adj_iff hr _ _).mp h23 <;> cases h
              · rw [h2] at h23
                obtain ⟨k, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩ :=
                  (spiderWord_adj_iff hr _ _).mp h23 <;> cases h
            | cons _ _ => simp
    have hlen : 4 ≤ p.length := hwalk_ge p rfl rfl
    have hed : G.edist (.leaf i0) (.leaf i1) = (G.dist _ _ : ℕ∞) :=
      (SimpleGraph.Reachable.coe_dist_eq_edist (hconn _ _)).symm
    rw [hed, ← hp]
    exact_mod_cast hlen
  have hediam_eq : G.ediam = 4 := le_antisymm hediam_le (hge4.trans SimpleGraph.edist_le_ediam)
  have hcast : (G.diam : ℕ∞) = 4 := by
    rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr (by rw [hediam_eq]; exact ENat.natCast_ne_top _),
      hediam_eq]
  exact Nat.cast_injective hcast

end SpiderStatic

end Papers.arxiv_2502_07496
