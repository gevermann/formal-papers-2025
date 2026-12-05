module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Pagni, Gary Schmiedinghoff, Kevin
   Lively, Michael Epping, Michael Felderer, "Sublinear Classical-to-Quantum Data Encoding using
   $n$-Toffoli Gates", arXiv:2505.06054, https://arxiv.org/abs/2505.06054, DOI:
   https://doi.org/10.1109/QCE65121.2025.00034. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2505_06054.ControlStrings
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hypercube Graph Representation of MCX Decompositions

This module formalizes Section 4.2 (`ss:hypercube_view`, `main.tex:679-715`) of `arXiv:2505.06054`,
establishing the isomorphism between control strings $\mathbf{c} \in \{0, 1, \mathrm{I}\}^n$ and
sub-hypercubes of the $n$-dimensional hypercube graph $Q_n$ (`SimpleGraph.hypercubeGraph n` from
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`), the geometric interpretation of MCX joining
operations, and the Fig. 6 overlap optimality theorem (`main.tex:697-715`).

## Main definitions

* `Papers.arxiv_2505_06054.ControlString.subcubeVertices`,
  `Papers.arxiv_2505_06054.ControlString.subcubeFinset`: the vertex set of the sub-hypercube
  matched by a control string `c`.
* `Papers.arxiv_2505_06054.ControlString.subcubeIso`: graph isomorphism between the induced
  subgraph of `SimpleGraph.hypercubeGraph n` on `c.subcubeVertices` and
  `SimpleGraph.hypercubeGraph c.idCount`.
* `Papers.arxiv_2505_06054.fig6Vec`: the 4-qubit example vector `1111101000000101` from Fig. 6.

## Main results

* `Papers.arxiv_2505_06054.ControlString.card_subcubeFinset`: a control string `c` matches
  exactly `2 ^ c.idCount` vertices.
* `Papers.arxiv_2505_06054.subcubeVertices_join_partition`: joining `c[k ↦ 0]` and `c[k ↦ 1]`
  partitions `c[k ↦ I]` into two disjoint `(c.idCount - 1)`-dimensional sub-hypercubes joined by a
  perfect matching of hypercube edges along coordinate `k` (`main.tex:691`).
* `Papers.arxiv_2505_06054.source_note_line_690_counterexample`: counterexample clarifying that
  the sub-hypercube dimension is `#_I(c)` (matching `main.tex:688-689,691`), not `n - #_I(c)`
  (`main.tex:690`).
* `Papers.arxiv_2505_06054.fig6_efficient_decomp`,
  `Papers.arxiv_2505_06054.fig6_overlap_eq`,
  `Papers.arxiv_2505_06054.fig6_no_contained_decomposition_le_two`,
  `Papers.arxiv_2505_06054.fig6_mcxCost_eq_two`: rigorous proof of the Fig. 6 overlap optimality
  claim (`main.tex:697-715`): `fig6Vec` has optimal MCX cost `2` via overlapping sub-hypercubes
  `{0III, I1I1}`, whereas any decomposition using only sub-hypercubes contained in `supp(fig6Vec)`
  requires at least `3` MCX gates.
-/

public section

namespace Papers.arxiv_2505_06054

open SimpleGraph Finset

/-! ### Sub-hypercubes of `SimpleGraph.hypercubeGraph n` -/

/-- The set of vertices in $\{0, 1\}^n$ matched by a control string `c`. -/
def ControlString.subcubeVertices {n : ℕ} (c : ControlString n) : Set (Fin n → Bool) :=
  {x | c.matches x = true}

/-- The `Finset` of vertices in $\{0, 1\}^n$ matched by a control string `c`. -/
def ControlString.subcubeFinset {n : ℕ} (c : ControlString n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ c.matches x = true

/-- Membership in `c.subcubeVertices` is equivalent to `c.kroneckerVec x ≠ 0`. -/
theorem ControlString.mem_subcubeVertices_iff {n : ℕ} (c : ControlString n) (x : Fin n → Bool) :
    x ∈ c.subcubeVertices ↔ c.kroneckerVec x ≠ 0 := by
  unfold ControlString.subcubeVertices
  rw [Set.mem_ofPred_eq, ControlString.kroneckerVec_eq_ite]
  cases c.matches x <;> simp

/-- Every control string `c` matches exactly `2 ^ c.idCount` vertices of $Q_n$. -/
theorem ControlString.card_subcubeFinset {n : ℕ} (c : ControlString n) :
    c.subcubeFinset.card = 2 ^ c.idCount := by
  rw [← hammingWeight_kroneckerVec, hammingWeight_eq]
  unfold ControlString.subcubeFinset
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact c.mem_subcubeVertices_iff x

/-- Explicit graph isomorphism (`≃g`) showing that the induced subgraph of the $n$-dimensional
hypercube graph `SimpleGraph.hypercubeGraph n` on the vertices matched by `c` is isomorphic to the
`c.idCount`-dimensional hypercube graph `SimpleGraph.hypercubeGraph c.idCount`
(`main.tex:688-691`). -/
def ControlString.subcubeIso {n : ℕ} (c : ControlString n) :
    (SimpleGraph.hypercubeGraph n).induce c.subcubeVertices ≃g
      SimpleGraph.hypercubeGraph c.idCount :=
  let Iset : Finset (Fin n) := Finset.univ.filter fun i ↦ c i = .id
  let eIdx : Fin c.idCount ≃ Iset := (Iset.orderIsoOfFin c.idCount_eq.symm).toEquiv
  { toFun := fun x j ↦ x.1 (eIdx j).1
    invFun := fun f ↦
      ⟨fun i ↦
        if hi : i ∈ Iset then f (eIdx.symm ⟨i, hi⟩)
        else match c i with
          | .zero => false
          | .one  => true
          | .id   => false, by
        change ControlString.matches c _ = true
        rw [ControlString.matches_iff]
        intro i
        by_cases hi : i ∈ Iset
        · have hcid : c i = .id := (Finset.mem_filter.mp hi).2
          simp [hcid]
        · have hcid : c i ≠ .id := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          cases hc : c i with
          | zero => simp [hi]
          | one  => simp [hi]
          | id   => exact absurd hc hcid⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ Iset
      · simp [hi]
      · have hcid : c i ≠ .id := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hx' : ∀ j : Fin n, (c j).matches (x j) = true :=
          (ControlString.matches_iff c x).mp hx
        have hxi := hx' i
        cases hc : c i with
        | zero =>
          simp only [hc, ControlSymbol.matches_zero, Bool.not_eq_true'] at hxi
          simp [hi, hc, hxi]
        | one =>
          simp only [hc, ControlSymbol.matches_one] at hxi
          simp [hi, hc, hxi]
        | id => exact absurd hc hcid
    right_inv := fun f ↦ by
      funext j
      have hj : (eIdx j).1 ∈ Iset := (eIdx j).2
      simp [hj]
    map_rel_iff' := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : ∀ i : Fin n, (c i).matches (x i) = true :=
        (ControlString.matches_iff c x).mp hx
      have hy' : ∀ i : Fin n, (c i).matches (y i) = true :=
        (ControlString.matches_iff c y).mp hy
      have hagree : ∀ i : Fin n, i ∉ Iset → x i = y i := by
        intro i hi
        have hcid : c i ≠ .id := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hxi := hx' i
        have hyi := hy' i
        cases hc : c i with
        | zero =>
          simp only [hc, ControlSymbol.matches_zero, Bool.not_eq_true'] at hxi hyi
          rw [hxi, hyi]
        | one =>
          simp only [hc, ControlSymbol.matches_one] at hxi hyi
          rw [hxi, hyi]
        | id => exact absurd hc hcid
      simp only [SimpleGraph.comap_adj, SimpleGraph.hypercubeGraph_adj]
      constructor
      · rintro ⟨j, hne, hall⟩
        refine ⟨(eIdx j).1, hne, fun k hk ↦ ?_⟩
        by_cases hkI : k ∈ Iset
        · let j' : Fin c.idCount := eIdx.symm ⟨k, hkI⟩
          have hj'ne : j' ≠ j := by
            intro h
            apply hk
            have he := congrArg (fun t ↦ (eIdx t).1) h
            simpa [j'] using he
          have := hall j' hj'ne
          simpa [j'] using this
        · exact hagree k hkI
      · rintro ⟨i, hne, hall⟩
        have hiI : i ∈ Iset := by
          by_contra hnot
          exact hne (hagree i hnot)
        refine ⟨eIdx.symm ⟨i, hiI⟩, by simpa using hne, fun j hj ↦ ?_⟩
        apply hall (eIdx j).1
        intro hEq
        apply hj
        apply eIdx.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext hEq }

/-- Geometric joining law (`main.tex:691`): when `c k = .id`, replacing `k` by `0` and `1`
partitions `c.subcubeVertices` into two disjoint sub-hypercubes joined by hypercube edges along
coordinate `k`. -/
theorem subcubeVertices_join_partition {n : ℕ} (c : ControlString n) (k : Fin n)
    (hk : c k = .id) :
    Disjoint (ControlString.subcubeVertices (Function.update c k .zero))
        (ControlString.subcubeVertices (Function.update c k .one)) ∧
      ControlString.subcubeVertices (Function.update c k .zero) ∪
        ControlString.subcubeVertices (Function.update c k .one) = c.subcubeVertices ∧
      ∀ x ∈ ControlString.subcubeVertices (Function.update c k .zero),
        Function.update x k true ∈ ControlString.subcubeVertices (Function.update c k .one) ∧
          (SimpleGraph.hypercubeGraph n).Adj x (Function.update x k true) := by
  have hmem_upd (s : ControlSymbol) (x : Fin n → Bool) :
      x ∈ ControlString.subcubeVertices (Function.update c k s) ↔
        (s.matches (x k) = true ∧ ∀ i ≠ k, (c i).matches (x i) = true) := by
    simp only [ControlString.subcubeVertices, Set.mem_ofPred_eq, ControlString.matches_iff]
    constructor
    · intro h
      refine ⟨by simpa [Function.update_self] using h k, fun i hi ↦ ?_⟩
      simpa [Function.update_of_ne hi] using h i
    · rintro ⟨hk', hrest⟩ i
      by_cases hi : i = k
      · subst hi; simpa [Function.update_self] using hk'
      · simpa [Function.update_of_ne hi] using hrest i hi
  have hmem_c (x : Fin n → Bool) :
      x ∈ c.subcubeVertices ↔ ∀ i ≠ k, (c i).matches (x i) = true := by
    simp only [ControlString.subcubeVertices, Set.mem_ofPred_eq, ControlString.matches_iff]
    constructor
    · intro h i _; exact h i
    · intro h i
      by_cases hi : i = k
      · subst hi; simp [hk]
      · exact h i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx0 hx1
    have h0 := (hmem_upd .zero x).mp hx0
    have h1 := (hmem_upd .one x).mp hx1
    simp only [ControlSymbol.matches_zero, Bool.not_eq_true', ControlSymbol.matches_one] at h0 h1
    rw [h0.1] at h1
    exact Bool.false_ne_true h1.1
  · ext x
    simp only [Set.mem_union, hmem_upd, hmem_c, ControlSymbol.matches_zero,
      ControlSymbol.matches_one, Bool.not_eq_true']
    cases x k <;> simp
  · intro x hx0
    obtain ⟨hxk, hrest⟩ := (hmem_upd .zero x).mp hx0
    simp only [ControlSymbol.matches_zero, Bool.not_eq_true'] at hxk
    refine ⟨(hmem_upd .one _).mpr ⟨by simp, fun i hi ↦ ?_⟩, ?_⟩
    · simpa [Function.update_of_ne hi] using hrest i hi
    · refine SimpleGraph.adj_hypercubeGraph_update x k ?_
      rw [hxk]
      exact Bool.false_ne_true.symm

/-- Counterexample clarifying the sub-hypercube dimension formula in `main.tex:690`:
for $n = 3$ and the fully controlled string `c = 000` (with `#_I(c) = 0`), the induced
sub-hypercube is a single vertex ($Q_0$, dimension `0 = #_I(c)`, cardinality `1`), matching
`main.tex:688-689,691`, rather than dimension `n - #_I(c) = 3` (which would have `2^3 = 8`
vertices). -/
theorem source_note_line_690_counterexample :
    let c : ControlString 3 := ![.zero, .zero, .zero]
    c.idCount = 0 ∧ c.subcubeFinset.card = 2 ^ c.idCount ∧
      c.subcubeFinset.card ≠ 2 ^ (3 - c.idCount) := by
  intro c
  have hid : c.idCount = 0 := by
    rw [ControlString.idCount_eq]
    decide
  refine ⟨hid, c.card_subcubeFinset, ?_⟩
  rw [c.card_subcubeFinset, hid]
  norm_num

/-! ### Fig. 6 overlap optimality theorem (`main.tex:697-715`) -/

/-- The 4-qubit binary vector `1111101000000101` from Fig. 6 (`main.tex:697,705`), with support
`{0000, 0001, 0010, 0011, 0100, 0110, 1101, 1111}`. -/
def fig6Vec : (Fin 4 → Bool) → ZMod 2 :=
  fun x ↦
    if (x 0 = false ∧ (x 1 = false ∨ x 3 = false)) ∨
        (x 0 = true ∧ x 1 = true ∧ x 3 = true) then
      1
    else 0

/-- The direct fully-controlled decomposition of `fig6Vec` uses 8 MCX gates (`main.tex:697`). -/
theorem fig6_direct_card : (directDecomposition fig6Vec).card = 8 := by
  rw [card_directDecomposition, hammingWeight_eq]
  decide

/-- The first control string `0III` from Fig. 6 (`main.tex:697,704`). -/
def fig6Gate1 : ControlString 4 := ![.zero, .id, .id, .id]

/-- Second control string `I1I1` from Fig. 6 (`main.tex:697,704`). -/
def fig6Gate2 : ControlString 4 := ![.id, .one, .id, .one]

private theorem fig6Gate1_matches_iff (x : Fin 4 → Bool) :
    fig6Gate1.matches x = true ↔ x 0 = false := by
  rw [ControlString.matches_iff]
  constructor
  · intro h
    have h0 := h 0
    simpa [fig6Gate1] using h0
  · intro h0 i
    fin_cases i
    · simpa [fig6Gate1] using h0
    · simp [fig6Gate1]
    · simp [fig6Gate1]
    · simp [fig6Gate1]

private theorem fig6Gate2_matches_iff (x : Fin 4 → Bool) :
    fig6Gate2.matches x = true ↔ x 1 = true ∧ x 3 = true := by
  rw [ControlString.matches_iff]
  constructor
  · intro h
    exact ⟨by simpa [fig6Gate2] using h 1, by simpa [fig6Gate2] using h 3⟩
  · rintro ⟨h1, h3⟩ i
    fin_cases i
    · simp [fig6Gate2]
    · simpa [fig6Gate2] using h1
    · simp [fig6Gate2]
    · simpa [fig6Gate2] using h3

/-- The overlapping pair `{0III, I1I1}` implements `shiftGate fig6Vec` with 2 MCX gates
(`main.tex:697,704`). -/
theorem fig6_efficient_decomp :
    ([fig6Gate1, fig6Gate2].map mcxGate).prod = shiftGate fig6Vec := by
  rw [listProd_mcxGate_eq_shiftGate_iff]
  funext x
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply,
    ControlString.kroneckerVec_eq_ite]
  have h1 : (if fig6Gate1.matches x = true then (1 : ZMod 2) else 0) =
      if x 0 = false then 1 else 0 := by
    by_cases hx : x 0 = false
    · rw [ite_eq_left ((fig6Gate1_matches_iff x).mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt (fig6Gate1_matches_iff x).mp hx), ite_eq_right hx]
  have h2 : (if fig6Gate2.matches x = true then (1 : ZMod 2) else 0) =
      if x 1 = true ∧ x 3 = true then 1 else 0 := by
    by_cases hx : x 1 = true ∧ x 3 = true
    · rw [ite_eq_left ((fig6Gate2_matches_iff x).mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt (fig6Gate2_matches_iff x).mp hx), ite_eq_right hx]
  rw [h1, h2]
  unfold fig6Vec
  cases x 0 <;> cases x 1 <;> cases x 3 <;> decide

/-- The overlap of `0III` and `I1I1` consists of exactly the two cancelled states `0101` and
`0111` (`main.tex:697`). -/
theorem fig6_overlap_eq :
    fig6Gate1.subcubeFinset ∩ fig6Gate2.subcubeFinset =
      {![false, true, false, true], ![false, true, true, true]} := by
  ext x
  simp only [Finset.mem_inter, ControlString.subcubeFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, fig6Gate1_matches_iff, fig6Gate2_matches_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1, h3⟩
    cases h2 : x 2
    · left; funext i; fin_cases i <;> assumption
    · right; funext i; fin_cases i <;> assumption
  · rintro (rfl | rfl) <;> simp

private theorem fig6_match_helper {c : ControlString 4} {x : Fin 4 → Bool}
    (hx : c.matches x = true) (i : Fin 4) : (c i).matches (x i) = true :=
  (ControlString.matches_iff c x).mp hx i

private theorem fig6_zero_at_0101 : fig6Vec ![false, true, false, true] = 0 := by decide

private theorem fig6_coord_id_of_matches_both {c : ControlString 4} {x y : Fin 4 → Bool}
    (hx : c.matches x = true) (hy : c.matches y = true) {i : Fin 4}
    (h0 : x i = false) (h1 : y i = true) : c i = .id := by
  have hxi := fig6_match_helper hx i
  have hyi := fig6_match_helper hy i
  rw [h0] at hxi
  rw [h1] at hyi
  cases hci : c i with
  | zero => simp [hci] at hyi
  | one  => simp [hci] at hxi
  | id   => rfl

private theorem fig6_matches_0101_of_matches_four {c : ControlString 4}
    (h0000 : c.matches ![false, false, false, false] = true)
    (h0001 : c.matches ![false, false, false, true] = true)
    (h0010 : c.matches ![false, false, true, false] = true)
    (h0100 : c.matches ![false, true, false, false] = true) :
    c.matches ![false, true, false, true] = true := by
  have hc0 : (c 0).matches false = true := fig6_match_helper h0000 0
  have hc1 : c 1 = .id := fig6_coord_id_of_matches_both h0000 h0100 rfl rfl
  have hc2 : c 2 = .id := fig6_coord_id_of_matches_both h0000 h0010 rfl rfl
  have hc3 : c 3 = .id := fig6_coord_id_of_matches_both h0000 h0001 rfl rfl
  rw [ControlString.matches_iff]
  intro i
  fin_cases i
  · exact hc0
  · simp [hc1]
  · simp [hc2]
  · simp [hc3]

private theorem fig6_zero_at_1101_subcube {c : ControlString 4}
    (hsub : ∀ x, c.matches x = true → fig6Vec x ≠ 0)
    (h1101 : c.matches ![true, true, false, true] = true) :
    c 0 = .one := by
  have hc0 := fig6_match_helper h1101 0
  cases h : c 0 with
  | zero => simp [h] at hc0
  | one  => rfl
  | id   =>
    exfalso
    have h0101 : c.matches ![false, true, false, true] = true := by
      rw [ControlString.matches_iff]
      intro i
      fin_cases i
      · simp [h]
      · exact fig6_match_helper h1101 1
      · exact fig6_match_helper h1101 2
      · exact fig6_match_helper h1101 3
    exact hsub _ h0101 fig6_zero_at_0101

/-- Overlap optimality theorem (Fig. 6, `main.tex:711-715`): no decomposition of `fig6Vec` using
only sub-hypercubes contained inside `supp(fig6Vec)` (i.e., without exploiting overlap cancellation
`MCX(c)^2 = I`) can use fewer than `3` MCX gates. -/
theorem fig6_no_contained_decomposition_le_two (cs : List (ControlString 4))
    (hsub : ∀ c ∈ cs, ∀ x, c.matches x = true → fig6Vec x ≠ 0)
    (hdec : (cs.map mcxGate).prod = shiftGate fig6Vec) :
    3 ≤ cs.length := by
  rw [listProd_mcxGate_eq_shiftGate_iff] at hdec
  by_contra hlt
  have hle : cs.length ≤ 2 := by omega
  have hmatch_of_sum_one : ∀ (l : List (ControlString 4)) (x : Fin 4 → Bool),
      (l.map ControlString.kroneckerVec).sum x ≠ 0 → ∃ c ∈ l, c.matches x = true := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply] at hx
      by_cases ha : a.matches x = true
      · exact ⟨a, List.mem_cons_self, ha⟩
      · have ha0 : a.kroneckerVec x = 0 := by
          rw [ControlString.kroneckerVec_eq_ite, ite_eq_right ha]
        rw [ha0, zero_add] at hx
        obtain ⟨c, hc, hcm⟩ := ih hx
        exact ⟨c, List.mem_cons_of_mem a hc, hcm⟩
  match cs with
  | [] =>
    have h0 : fig6Vec ![false, false, false, false] = 1 := by decide
    have hsum := congrFun hdec ![false, false, false, false]
    simp [h0] at hsum
  | [c₁] =>
    have h1 : ∀ x, c₁.matches x = true ↔ fig6Vec x ≠ 0 := by
      intro x
      have hx := congrFun hdec x
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ControlString.kroneckerVec_eq_ite] at hx
      cases h : c₁.matches x <;> simp [h] at hx <;> simp [← hx]
    have h0101 := fig6_matches_0101_of_matches_four
      ((h1 _).mpr (by decide)) ((h1 _).mpr (by decide))
      ((h1 _).mpr (by decide)) ((h1 _).mpr (by decide))
    exact hsub c₁ List.mem_cons_self _ h0101 fig6_zero_at_0101
  | [c₁, c₂] =>
    have h1101_nz :
        (([c₁, c₂].map ControlString.kroneckerVec).sum) ![true, true, false, true] ≠ 0 := by
      rw [hdec]; decide
    obtain ⟨cA, hcA, hA1101⟩ := hmatch_of_sum_one [c₁, c₂] _ h1101_nz
    have hA_one : cA 0 = .one := fig6_zero_at_1101_subcube (hsub cA hcA) hA1101
    have hnot_match_false (x : Fin 4 → Bool) (hx0 : x 0 = false) :
        cA.kroneckerVec x = 0 := by
      rw [ControlString.kroneckerVec_eq_ite]
      have hnm : cA.matches x ≠ true := by
        intro hm
        have h0 := fig6_match_helper hm 0
        simp [hA_one, hx0] at h0
      exact ite_eq_right hnm
    have hother : ∃ cB ∈ [c₁, c₂], ∀ x : Fin 4 → Bool, x 0 = false →
        cB.kroneckerVec x = fig6Vec x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcA
      rcases hcA with rfl | rfl
      · refine ⟨c₂, by simp, fun x hx0 ↦ ?_⟩
        have hx := congrFun hdec x
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Pi.add_apply, hnot_match_false x hx0, zero_add] at hx
        exact hx
      · refine ⟨c₁, by simp, fun x hx0 ↦ ?_⟩
        have hx := congrFun hdec x
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Pi.add_apply, hnot_match_false x hx0, add_zero] at hx
        exact hx
    obtain ⟨cB, hcB, hBeq⟩ := hother
    have hB_match (x : Fin 4 → Bool) (hx0 : x 0 = false) (hfx : fig6Vec x ≠ 0) :
        cB.matches x = true := by
      have hx := hBeq x hx0
      rw [ControlString.kroneckerVec_eq_ite] at hx
      cases h : cB.matches x
      · simp [h] at hx; exact absurd hx.symm hfx
      · rfl
    have h0101 := fig6_matches_0101_of_matches_four
      (hB_match _ rfl (by decide)) (hB_match _ rfl (by decide))
      (hB_match _ rfl (by decide)) (hB_match _ rfl (by decide))
    exact hsub cB hcB _ h0101 fig6_zero_at_0101
  | _ :: _ :: _ :: _ => simp at hle

/-- The exact minimum MCX cost of `fig6Vec` is `2` (`main.tex:697,704`). -/
theorem fig6_mcxCost_eq_two : mcxCost fig6Vec = 2 := by
  apply le_antisymm
  · exact mcxCost_le_of_decomp [fig6Gate1, fig6Gate2] fig6_efficient_decomp
  · by_contra hlt
    obtain ⟨cs, hlen, hdec⟩ := exists_minimal_mcxDecomposition fig6Vec
    rw [listProd_mcxGate_eq_shiftGate_iff] at hdec
    match cs with
    | [] =>
      have h0 := congrFun hdec ![false, false, false, false]
      have hf : fig6Vec ![false, false, false, false] = 1 := by decide
      simp [hf] at h0
    | [c] =>
      have h1 : ∀ x, c.matches x = true ↔ fig6Vec x ≠ 0 := by
        intro x
        have hx := congrFun hdec x
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ControlString.kroneckerVec_eq_ite] at hx
        cases h : c.matches x <;> simp [h] at hx <;> simp [← hx]
      have h0101 := fig6_matches_0101_of_matches_four
        ((h1 _).mpr (by decide)) ((h1 _).mpr (by decide))
        ((h1 _).mpr (by decide)) ((h1 _).mpr (by decide))
      exact (h1 _).mp h0101 fig6_zero_at_0101
    | _ :: _ :: _ =>
      simp only [List.length_cons] at hlen
      omega

end Papers.arxiv_2505_06054
