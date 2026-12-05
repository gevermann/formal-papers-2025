module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00111.WindowizeJBM
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compacted Suffix Tree, Algorithm 1 (`SFTree`), and Special-Case Complexity Bounds

This module formalizes Sections 3 and 4 (Algorithm 1 and special-case complexity analyses) of
Luís Cunha and Mário Medina, *Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`):

- A genuine compacted suffix tree (`SuffixTree α`, `buildSuffixTree`, `IsCompacted`) over an
  arbitrary decidable alphabet `α`, proved to enumerate every nonempty factor of `s` exactly once
  in pre-order traversal (`buildSuffixTree_spec`).
- Algorithm 1 (`sfTreeAlgorithm`, `main.tex:702-785`), built on the compacted suffix tree of
  `rle w` (preserving the starting digit per `main.tex:654`), proved to produce the exact same
  partial table as `JBM2017` (`sfTreePartialTable_eq_jbm2017PartialTable`), return
  `(T_{max_1}, T_{max_0})` identically (`sfTreeAlgorithm_correct`), and decide every BJIP query
  (`sfTreeAlgorithm_answers_bjip`).
- Special-case complexity bounds (`main.tex:826-872`): alternating strings `(10)^k` (`O(n)`
  distinct factors for `SFTree` vs `Θ(n^2)` pairs for `JBM2017`), distinct-run-length words
  (`n ≥ ρ^2 + ρ`, so `O(n + ρ^2) = O(n)`), concrete worked examples from the paper, and the
  variance inequality `α^2 + β^2 < (α + β)^2` (`sq_add_sq_lt_add_sq`).
-/

public section

namespace Papers.arxiv_2501_00111

/-! ### Longest Common Prefix and Compacted Suffix Trees (Section 3) -/

/-- Longest common prefix of two lists, returning `(lcp, rem₁, rem₂)` with
`x = lcp ++ rem₁` and `y = lcp ++ rem₂`. -/
@[expose]
def longestCommonPrefix {α : Type*} [DecidableEq α] :
    List α → List α → List α × List α × List α
  | a :: xs, b :: ys =>
    if a = b then
      let res := longestCommonPrefix xs ys
      (a :: res.1, res.2.1, res.2.2)
    else ([], a :: xs, b :: ys)
  | xs, ys => ([], xs, ys)

/-- Decomposition and first-mismatch properties of `longestCommonPrefix`. -/
theorem longestCommonPrefix_spec {α : Type*} [DecidableEq α] (x y : List α) :
    let r := longestCommonPrefix x y
    r.1 ++ r.2.1 = x ∧ r.1 ++ r.2.2 = y ∧
      (∀ a xs b ys, r.2.1 = a :: xs → r.2.2 = b :: ys → a ≠ b) := by
  induction x generalizing y with
  | nil => simp [longestCommonPrefix]
  | cons a xs ih =>
    cases y with
    | nil => simp [longestCommonPrefix]
    | cons b ys =>
      simp only [longestCommonPrefix]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        rcases ih ys with ⟨h1, h2, h3⟩
        exact ⟨by simpa using h1, by simpa using h2, h3⟩
      · simp only [hab, ite_false]
        refine ⟨rfl, rfl, ?_⟩
        intro a' xs' b' ys' h1 h2
        rcases List.cons.inj h1 with ⟨rfl, _⟩
        rcases List.cons.inj h2 with ⟨rfl, _⟩
        exact hab

/-- A compacted suffix tree over alphabet `α` (Section 3, `main.tex:640-672`): each node stores
outgoing edges `(edgeLabel, child)` with nonempty edge labels and pairwise distinct first
characters. -/
inductive SuffixTree (α : Type*) where
  | node (edges : List (List α × SuffixTree α)) : SuffixTree α

mutual
/-- Structural compactness invariant on a `SuffixTree`: every edge label is nonempty, all
subtrees are compacted, and sibling edges have pairwise distinct first symbols. -/
def IsCompacted {α : Type*} : SuffixTree α → Prop
  | .node edges => IsCompactedEdges edges ∧ (edges.map fun e ↦ e.1.head?).Nodup

/-- Structural compactness invariant on a list of sibling suffix-tree edges. -/
def IsCompactedEdges {α : Type*} : List (List α × SuffixTree α) → Prop
  | [] => True
  | (e, child) :: rest => e ≠ [] ∧ IsCompacted child ∧ IsCompactedEdges rest
end

/-- Helper inserting a nonempty path `p` into a list of sibling edges using structural fuel `n`
for recursive descents into child subtrees. -/
@[expose]
def SuffixTree.insertIntoEdgesFuel {α : Type*} [DecidableEq α]
    (recInsert : List α → SuffixTree α → SuffixTree α) :
    List α → List (List α × SuffixTree α) → List (List α × SuffixTree α)
  | p, [] => [(p, .node [])]
  | p, (e, child) :: rest =>
    match p, e with
    | a :: ps, b :: es =>
      if a = b then
        let r := longestCommonPrefix (b :: es) (a :: ps)
        match r.2.1, r.2.2 with
        | [], [] => (b :: es, child) :: rest
        | [], p1 :: ps1 => (b :: es, recInsert (p1 :: ps1) child) :: rest
        | e1 :: es1, [] => (r.1, .node [(e1 :: es1, child)]) :: rest
        | e1 :: es1, p1 :: ps1 =>
          (r.1, .node [(e1 :: es1, child), (p1 :: ps1, .node [])]) :: rest
      else
        (b :: es, child) :: SuffixTree.insertIntoEdgesFuel recInsert (a :: ps) rest
    | _, _ => (e, child) :: rest

/-- Fuel-bounded structural path insertion into a compacted suffix tree. -/
@[expose]
def SuffixTree.insertPathFuel {α : Type*} [DecidableEq α] :
    ℕ → List α → SuffixTree α → SuffixTree α
  | 0, _, t => t
  | _ + 1, [], t => t
  | n + 1, a :: ps, .node edges =>
    .node (SuffixTree.insertIntoEdgesFuel (SuffixTree.insertPathFuel n) (a :: ps) edges)

/-- Insert a nonempty path `p` into a compacted suffix tree, splitting an edge at the longest
common prefix when needed. -/
@[expose]
def SuffixTree.insertPath {α : Type*} [DecidableEq α] (p : List α) (t : SuffixTree α) :
    SuffixTree α :=
  SuffixTree.insertPathFuel p.length p t

/-- Build the compacted suffix tree of a string `s` by inserting all nonempty suffixes
(Section 3, `main.tex:660-672`). -/
@[expose]
def buildSuffixTree {α : Type*} [DecidableEq α] (s : List α) : SuffixTree α :=
  (List.range s.length).foldl (fun t k ↦ t.insertPath (s.drop k)) (.node [])

mutual
/-- Pre-order traversal of a `SuffixTree`, emitting every nonempty path from the root by stepping
along each edge `(e, child)` from the parent prefix `pref` (Algorithm 1, `main.tex:771, 797`). -/
@[expose]
def SuffixTree.preorderFactors {α : Type*} (pref : List α) :
    SuffixTree α → List (List α)
  | .node edges => SuffixTree.preorderEdges pref edges

/-- Pre-order traversal over a list of sibling edges. -/
@[expose]
def SuffixTree.preorderEdges {α : Type*} (pref : List α) :
    List (List α × SuffixTree α) → List (List α)
  | [] => []
  | (e, child) :: rest =>
    ((List.range e.length).map fun i ↦ pref ++ e.take (i + 1)) ++
      SuffixTree.preorderFactors (pref ++ e) child ++
      SuffixTree.preorderEdges pref rest
end

/-- All nonempty factors emitted by a pre-order traversal of `t` from the root. -/
abbrev SuffixTree.factors {α : Type*} (t : SuffixTree α) : List (List α) :=
  t.preorderFactors []

mutual
/-- Pre-order traversal shifts every emitted factor by prepending `pref`. -/
private theorem preorderFactors_eq_map_append {α : Type*} (pref : List α) :
    ∀ t : SuffixTree α, t.preorderFactors pref = (t.preorderFactors []).map (pref ++ ·)
  | .node edges => preorderEdges_eq_map_append pref edges

/-- Helper: pre-order edge traversal shifts every emitted factor by prepending `pref`. -/
private theorem preorderEdges_eq_map_append {α : Type*} (pref : List α) :
    ∀ edges : List (List α × SuffixTree α),
      SuffixTree.preorderEdges pref edges =
        (SuffixTree.preorderEdges [] edges).map (pref ++ ·)
  | [] => rfl
  | (e, child) :: rest => by
    simp only [SuffixTree.preorderEdges, List.map_append, List.map_map, List.nil_append]
    rw [preorderFactors_eq_map_append (pref ++ e) child,
      preorderFactors_eq_map_append e child,
      preorderEdges_eq_map_append pref rest, List.map_map]
    simp only [Function.comp_def, List.append_assoc]
end

mutual
/-- Every factor emitted by `t.preorderFactors []` is nonempty. -/
private theorem ne_nil_of_mem_factors {α : Type*} :
    ∀ (t : SuffixTree α) {x : List α}, x ∈ t.factors → x ≠ []
  | .node edges, _, hx => ne_nil_of_mem_edges edges hx

/-- Helper: every factor emitted by `preorderEdges [] edges` is nonempty. -/
private theorem ne_nil_of_mem_edges {α : Type*} :
    ∀ (edges : List (List α × SuffixTree α)) {x : List α},
      x ∈ SuffixTree.preorderEdges [] edges → x ≠ []
  | [], _, hx => by simp [SuffixTree.preorderEdges] at hx
  | (e, child) :: rest, x, hx => by
    simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append, List.mem_map,
      List.mem_range] at hx
    rcases hx with (⟨i, hi, rfl⟩ | hchild) | hrest
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at hlen
      omega
    · rw [preorderFactors_eq_map_append e child, List.mem_map] at hchild
      rcases hchild with ⟨y, hy, rfl⟩
      intro hnil
      exact ne_nil_of_mem_factors child hy (List.append_eq_nil_iff.mp hnil).2
    · exact ne_nil_of_mem_edges rest hrest
end

/-- Every factor emitted from an edge `(e, child)` has the same first character as `e`
when `e ≠ []`. -/
private theorem head?_eq_of_mem_edge_branch {α : Type*} {e x : List α} {child : SuffixTree α}
    (he : e ≠ [])
    (hx : x ∈ ((List.range e.length).map fun i ↦ e.take (i + 1)) ++
      child.preorderFactors e) :
    x.head? = e.head? := by
  rw [List.mem_append] at hx
  rcases hx with hpref | hchild
  · rw [List.mem_map] at hpref
    rcases hpref with ⟨i, _, rfl⟩
    cases e with
    | nil => exact (he rfl).elim
    | cons a es => simp
  · rw [preorderFactors_eq_map_append e child, List.mem_map] at hchild
    rcases hchild with ⟨y, _, rfl⟩
    cases e with
    | nil => exact (he rfl).elim
    | cons a es => simp

/-- Every factor emitted by `preorderEdges [] es` (when all edge labels are nonempty) starts with
the head of some edge in `es`. -/
private theorem head?_mem_of_mem_preorderEdges {α : Type*} :
    ∀ (es : List (List α × SuffixTree α)) (_ : IsCompactedEdges es) {x : List α},
      x ∈ SuffixTree.preorderEdges [] es →
      x.head? ∈ es.map (fun ec ↦ ec.1.head?)
  | [], _, _, hx => by simp [SuffixTree.preorderEdges] at hx
  | (e, child) :: rest, ⟨he, _, hrest⟩, x, hx => by
    simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append] at hx
    rw [List.map_cons, List.mem_cons]
    rcases hx with hbr | ht
    · left
      exact head?_eq_of_mem_edge_branch he (by simpa [List.mem_append] using hbr)
    · right
      exact head?_mem_of_mem_preorderEdges rest hrest ht

/-- If `(e', c') ∈ es` with `e' ≠ []`, then `e'` itself is emitted by `preorderEdges [] es`. -/
private theorem mem_preorderEdges_of_mem {α : Type*} {e' : List α} {c' : SuffixTree α}
    (hne : e' ≠ []) :
    ∀ (es : List (List α × SuffixTree α)), (e', c') ∈ es →
      e' ∈ SuffixTree.preorderEdges [] es
  | [], hm => by simp at hm
  | (e, c) :: rest, hm => by
    simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append]
    rw [List.mem_cons] at hm
    rcases hm with hEq | ht
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      left; left
      rw [List.mem_map]
      have hpos := List.length_pos_of_ne_nil hne
      refine ⟨e'.length - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hpos, List.take_length]
    · exact Or.inr (mem_preorderEdges_of_mem hne rest ht)

/-- Every edge in a compacted edge list has a nonempty label. -/
private theorem ne_nil_of_mem_isCompactedEdges {α : Type*} :
    ∀ {es : List (List α × SuffixTree α)}, IsCompactedEdges es →
      ∀ ec ∈ es, ec.1 ≠ []
  | [], _, _, h => by simp at h
  | (e, c) :: rest, ⟨he, _, hrest⟩, ec, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | ht
    · exact he
    · exact ne_nil_of_mem_isCompactedEdges hrest ec ht

/-- Helper: `insertPathFuel` adds precisely the nonempty prefixes of `p` whenever `p.length ≤ fuel`
and preserves compactness. -/
private theorem insertPathFuel_spec {α : Type*} [DecidableEq α] :
    ∀ (fuel : ℕ) (p : List α) (t : SuffixTree α), p.length ≤ fuel → IsCompacted t →
      IsCompacted (SuffixTree.insertPathFuel fuel p t) ∧
        ∀ x, x ∈ (SuffixTree.insertPathFuel fuel p t).factors ↔
          x ∈ t.factors ∨ (x ≠ [] ∧ x <+: p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p t hp ht
    have hnil : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    subst hnil
    refine ⟨ht, fun x ↦ ?_⟩
    simp [SuffixTree.insertPathFuel]
  | succ n ihFuel =>
    intro p t hp ht
    cases p with
    | nil =>
      refine ⟨ht, fun x ↦ ?_⟩
      simp [SuffixTree.insertPathFuel]
    | cons a ps =>
      cases t with
      | node edges =>
        have hedge : ∀ (es : List (List α × SuffixTree α)),
            IsCompactedEdges es →
            (es.map fun e ↦ e.1.head?).Nodup →
            let es' := SuffixTree.insertIntoEdgesFuel (SuffixTree.insertPathFuel n) (a :: ps) es
            IsCompactedEdges es' ∧
            (es'.map fun e ↦ e.1.head?).Nodup ∧
            ∀ x, x ∈ SuffixTree.preorderEdges [] es' ↔
              x ∈ SuffixTree.preorderEdges [] es ∨ (x ≠ [] ∧ x <+: a :: ps) := by
          intro es hes hnodup
          induction es with
          | nil =>
            dsimp only [SuffixTree.insertIntoEdgesFuel]
            refine ⟨⟨List.cons_ne_nil a ps, by simp [IsCompacted, IsCompactedEdges], trivial⟩,
              by simp, fun x ↦ ?_⟩
            simp only [SuffixTree.preorderEdges, List.nil_append, SuffixTree.preorderFactors,
              List.append_nil, List.mem_map, List.mem_range, List.not_mem_nil, false_or]
            constructor
            · rintro ⟨i, hi, rfl⟩
              refine ⟨?_, List.take_prefix _ _⟩
              intro hnil
              have hlen := congrArg List.length hnil
              simp only [List.length_take, List.length_nil] at hlen
              omega
            · rintro ⟨hxne, hxpref⟩
              have hlen : x.length ≤ (a :: ps).length := hxpref.length_le
              have hxpos : 0 < x.length := List.length_pos_of_ne_nil hxne
              refine ⟨x.length - 1, by omega, ?_⟩
              rw [Nat.sub_add_cancel hxpos]
              exact (List.prefix_iff_eq_take.mp hxpref).symm
          | cons ec rest ih =>
            rcases ec with ⟨e, child⟩
            rcases hes with ⟨he_ne, hchild_c, hrest_c⟩
            have hnodup_head : e.head? ∉ rest.map (fun e' ↦ e'.1.head?) :=
              (List.nodup_cons.mp hnodup).1
            have hnodup_rest : (rest.map fun e' ↦ e'.1.head?).Nodup :=
              (List.nodup_cons.mp hnodup).2
            cases he_eq : e with
            | nil => exact (he_ne he_eq).elim
            | cons b es_tail =>
              simp only [SuffixTree.insertIntoEdgesFuel]
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte]
                set r := longestCommonPrefix (a :: es_tail) (a :: ps)
                have hspec := longestCommonPrefix_spec (a :: es_tail) (a :: ps)
                have hr1 : r.1 ++ r.2.1 = a :: es_tail := hspec.1
                have hr2 : r.1 ++ r.2.2 = a :: ps := hspec.2.1
                have hr3 : ∀ c₁ l₁ c₂ l₂, r.2.1 = c₁ :: l₁ → r.2.2 = c₂ :: l₂ → c₁ ≠ c₂ :=
                  hspec.2.2
                have hlcp_ne : r.1 ≠ [] := by
                  simp [r, longestCommonPrefix]
                have hlcp_head : r.1.head? = some a := by
                  cases hl : r.1 with
                  | nil => exact (hlcp_ne hl).elim
                  | cons c cs =>
                    rw [hl, List.cons_append] at hr1
                    rcases List.cons.inj hr1 with ⟨rfl, _⟩
                    rfl
                cases hremE : r.2.1 with
                | nil =>
                  have hlcp_eq : r.1 = a :: es_tail := by simpa [hremE] using hr1
                  cases hremP : r.2.2 with
                  | nil =>
                    have hps_eq : a :: es_tail = a :: ps := by
                      rw [← hlcp_eq]; simpa [hremP] using hr2
                    refine ⟨⟨List.cons_ne_nil _ _, hchild_c, hrest_c⟩,
                      by simpa [he_eq] using hnodup, fun x ↦ ?_⟩
                    constructor
                    · exact Or.inl
                    · rintro (hx | ⟨hxne, hxpref⟩)
                      · exact hx
                      · rw [← hps_eq] at hxpref
                        simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append,
                          List.mem_map, List.mem_range]
                        left; left
                        have hlen := hxpref.length_le
                        have hpos := List.length_pos_of_ne_nil hxne
                        refine ⟨x.length - 1, by omega, ?_⟩
                        rw [Nat.sub_add_cancel hpos]
                        exact (List.prefix_iff_eq_take.mp hxpref).symm
                  | cons p1 ps1 =>
                    have hle_n : (p1 :: ps1).length ≤ n := by
                      have hlen : r.1.length + (p1 :: ps1).length = (a :: ps).length := by
                        have := congrArg List.length hr2
                        simpa [hremP, List.length_append] using this
                      have hpos := List.length_pos_of_ne_nil hlcp_ne
                      omega
                    have ⟨hchild_ins_c, hchild_ins_mem⟩ :=
                      ihFuel (p1 :: ps1) child hle_n hchild_c
                    refine ⟨⟨List.cons_ne_nil _ _, hchild_ins_c, hrest_c⟩,
                      by simpa [he_eq] using hnodup, fun x ↦ ?_⟩
                    simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append]
                    rw [preorderFactors_eq_map_append (a :: es_tail)
                        (SuffixTree.insertPathFuel n (p1 :: ps1) child),
                      preorderFactors_eq_map_append (a :: es_tail) child]
                    constructor
                    · rintro ((h1 | h2) | h3)
                      · exact Or.inl (Or.inl (Or.inl h1))
                      · rw [List.mem_map] at h2
                        rcases h2 with ⟨y, hy, rfl⟩
                        rcases (hchild_ins_mem y).mp hy with hy_old | ⟨_, hy_pref⟩
                        · exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨y, hy_old, rfl⟩)))
                        · refine Or.inr ⟨List.append_ne_nil_of_left_ne_nil
                            (List.cons_ne_nil _ _) _, ?_⟩
                          rw [← hr2, hlcp_eq, hremP]
                          rcases hy_pref with ⟨t, ht⟩
                          exact ⟨t, by rw [List.append_assoc, ht]⟩
                      · exact Or.inl (Or.inr h3)
                    · rintro (((h1 | h2) | h3) | ⟨hxne, hxpref⟩)
                      · exact Or.inl (Or.inl h1)
                      · rw [List.mem_map] at h2
                        rcases h2 with ⟨y, hy, rfl⟩
                        exact Or.inl (Or.inr
                          (List.mem_map.mpr ⟨y, (hchild_ins_mem y).mpr (Or.inl hy), rfl⟩))
                      · exact Or.inr h3
                      · rw [← hr2, hlcp_eq, hremP] at hxpref
                        by_cases hle : x.length ≤ (a :: es_tail).length
                        · left; left
                          rw [List.mem_map]
                          have hpos := List.length_pos_of_ne_nil hxne
                          refine ⟨x.length - 1, List.mem_range.mpr (by omega), ?_⟩
                          rw [Nat.sub_add_cancel hpos]
                          have htake_x : x = (a :: es_tail ++ p1 :: ps1).take x.length :=
                            List.prefix_iff_eq_take.mp hxpref
                          rw [List.take_append_of_le_length hle] at htake_x
                          exact htake_x.symm
                        · left; right
                          rw [List.mem_map]
                          rcases hxpref with ⟨t, ht⟩
                          have htake := congrArg (List.take (a :: es_tail).length) ht
                          rw [List.take_append_of_le_length (by omega), List.take_left] at htake
                          have hdrop := congrArg (List.drop (a :: es_tail).length) ht
                          rw [List.drop_append_of_le_length (by omega), List.drop_left] at hdrop
                          refine ⟨x.drop (a :: es_tail).length, ?_, ?_⟩
                          · refine (hchild_ins_mem _).mpr (Or.inr ⟨?_, ⟨t, hdrop⟩⟩)
                            intro hnil
                            have hlen := congrArg List.length hnil
                            simp only [List.length_drop, List.length_nil] at hlen
                            omega
                          · exact (congrArg (· ++ x.drop (a :: es_tail).length) htake.symm).trans
                              (List.take_append_drop _ x)
                | cons e1 es1 =>
                  cases hremP : r.2.2 with
                  | nil =>
                    have hlcp_eq_p : r.1 = a :: ps := by simpa [hremP] using hr2
                    have hsplit_c : IsCompacted (.node [(e1 :: es1, child)]) := by
                      simp [IsCompacted, IsCompactedEdges, hchild_c]
                    have heq_e : r.1 ++ e1 :: es1 = a :: es_tail := by simpa [hremE] using hr1
                    refine ⟨⟨hlcp_ne, hsplit_c, hrest_c⟩,
                      by simpa [he_eq, hlcp_head] using hnodup, fun x ↦ ?_⟩
                    simp only [SuffixTree.preorderEdges, List.nil_append,
                      SuffixTree.preorderFactors, List.append_nil, List.mem_append, or_assoc]
                    rw [preorderFactors_eq_map_append (r.1 ++ e1 :: es1) child,
                      preorderFactors_eq_map_append (a :: es_tail) child, heq_e]
                    constructor
                    · rintro (h1 | h2 | h3 | h4)
                      · rw [List.mem_map] at h1
                        rcases h1 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        left
                        rw [List.mem_map]
                        refine ⟨i, List.mem_range.mpr (by
                          have := congrArg List.length heq_e
                          simp only [List.length_append] at this; omega), ?_⟩
                        rw [← heq_e, List.take_append_of_le_length (by omega)]
                      · rw [List.mem_map] at h2
                        rcases h2 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        left
                        rw [List.mem_map]
                        refine ⟨r.1.length + i, List.mem_range.mpr (by
                          have := congrArg List.length heq_e
                          simp only [List.length_append] at this; omega), ?_⟩
                        rw [← heq_e, Nat.add_assoc, List.take_append]
                        simp
                      · exact Or.inr (Or.inl h3)
                      · exact Or.inr (Or.inr (Or.inl h4))
                    · rintro (h1 | h2 | h3 | ⟨hxne, hxpref⟩)
                      · rw [List.mem_map] at h1
                        rcases h1 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        by_cases hle : i + 1 ≤ r.1.length
                        · left
                          rw [List.mem_map]
                          refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
                          rw [← heq_e, List.take_append_of_le_length hle]
                        · right; left
                          rw [List.mem_map]
                          have hlen_e :
                              r.1.length + (e1 :: es1).length = (a :: es_tail).length := by
                            simpa [List.length_append] using congrArg List.length heq_e
                          refine ⟨i - r.1.length, List.mem_range.mpr (by omega), ?_⟩
                          have hidx : i - r.1.length + 1 = i + 1 - r.1.length := by omega
                          rw [← heq_e, List.take_append,
                            List.take_of_length_le (l := r.1) (by omega), hidx]
                      · exact Or.inr (Or.inr (Or.inl h2))
                      · exact Or.inr (Or.inr (Or.inr h3))
                      · left
                        rw [← hlcp_eq_p] at hxpref
                        rw [List.mem_map]
                        have hpos := List.length_pos_of_ne_nil hxne
                        have hlen := hxpref.length_le
                        refine ⟨x.length - 1, List.mem_range.mpr (by omega), ?_⟩
                        rw [Nat.sub_add_cancel hpos]
                        exact (List.prefix_iff_eq_take.mp hxpref).symm
                  | cons p1 ps1 =>
                    have hne1 : e1 ≠ p1 := hr3 e1 es1 p1 ps1 hremE hremP
                    have hsplit_c :
                        IsCompacted (.node [(e1 :: es1, child), (p1 :: ps1, .node [])]) := by
                      simp [IsCompacted, IsCompactedEdges, hchild_c, hne1]
                    have heq_e : r.1 ++ e1 :: es1 = a :: es_tail := by simpa [hremE] using hr1
                    have heq_p : r.1 ++ p1 :: ps1 = a :: ps := by simpa [hremP] using hr2
                    refine ⟨⟨hlcp_ne, hsplit_c, hrest_c⟩,
                      by simpa [he_eq, hlcp_head] using hnodup, fun x ↦ ?_⟩
                    simp only [SuffixTree.preorderEdges, List.nil_append,
                      SuffixTree.preorderFactors, List.append_nil, List.mem_append, or_assoc]
                    rw [preorderFactors_eq_map_append (r.1 ++ e1 :: es1) child,
                      preorderFactors_eq_map_append (a :: es_tail) child, heq_e]
                    constructor
                    · rintro (h1 | h2 | h3 | h4 | h5)
                      · rw [List.mem_map] at h1
                        rcases h1 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        left
                        rw [List.mem_map]
                        refine ⟨i, List.mem_range.mpr (by
                          have := congrArg List.length heq_e
                          simp only [List.length_append] at this; omega), ?_⟩
                        rw [← heq_e, List.take_append_of_le_length (by omega)]
                      · rw [List.mem_map] at h2
                        rcases h2 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        left
                        rw [List.mem_map]
                        refine ⟨r.1.length + i, List.mem_range.mpr (by
                          have := congrArg List.length heq_e
                          simp only [List.length_append] at this; omega), ?_⟩
                        rw [← heq_e, Nat.add_assoc, List.take_append]
                        simp
                      · exact Or.inr (Or.inl h3)
                      · rw [List.mem_map] at h4
                        rcases h4 with ⟨i, _, rfl⟩
                        refine Or.inr (Or.inr (Or.inr ⟨List.append_ne_nil_of_left_ne_nil hlcp_ne _,
                          ?_⟩))
                        rw [← heq_p]
                        rcases List.take_prefix (i + 1) (p1 :: ps1) with ⟨t, ht⟩
                        exact ⟨t, by rw [List.append_assoc, ht]⟩
                      · exact Or.inr (Or.inr (Or.inl h5))
                    · rintro (h1 | h2 | h3 | ⟨hxne, hxpref⟩)
                      · rw [List.mem_map] at h1
                        rcases h1 with ⟨i, hi, rfl⟩
                        rw [List.mem_range] at hi
                        by_cases hle : i + 1 ≤ r.1.length
                        · left
                          rw [List.mem_map]
                          refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
                          rw [← heq_e, List.take_append_of_le_length hle]
                        · right; left
                          rw [List.mem_map]
                          have hlen_e :
                              r.1.length + (e1 :: es1).length = (a :: es_tail).length := by
                            simpa [List.length_append] using congrArg List.length heq_e
                          refine ⟨i - r.1.length, List.mem_range.mpr (by omega), ?_⟩
                          have hidx : i - r.1.length + 1 = i + 1 - r.1.length := by omega
                          rw [← heq_e, List.take_append,
                            List.take_of_length_le (l := r.1) (by omega), hidx]
                      · exact Or.inr (Or.inr (Or.inl h2))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
                      · rw [← heq_p] at hxpref
                        have hpos := List.length_pos_of_ne_nil hxne
                        have hlen := hxpref.length_le
                        by_cases hle : x.length ≤ r.1.length
                        · left
                          rw [List.mem_map]
                          refine ⟨x.length - 1, List.mem_range.mpr (by omega), ?_⟩
                          rw [Nat.sub_add_cancel hpos]
                          have htake_x : x = (r.1 ++ p1 :: ps1).take x.length :=
                            List.prefix_iff_eq_take.mp hxpref
                          rw [List.take_append_of_le_length hle] at htake_x
                          exact htake_x.symm
                        · right; right; right; left
                          rw [List.mem_map]
                          refine ⟨x.length - r.1.length - 1, List.mem_range.mpr (by
                            simp only [List.length_append] at hlen; omega), ?_⟩
                          have htake_x : x = (r.1 ++ p1 :: ps1).take x.length :=
                            List.prefix_iff_eq_take.mp hxpref
                          rw [List.take_append, List.take_of_length_le (by omega)] at htake_x
                          have hidx : x.length - r.1.length - 1 + 1 = x.length - r.1.length := by
                            omega
                          rw [hidx, ← htake_x]
              · simp only [hab, ↓reduceIte]
                obtain ⟨hrest_ins_c, hrest_ins_nd, hrest_ins_mem⟩ := ih hrest_c hnodup_rest
                have hhead_not_mem : some b ∉
                    (SuffixTree.insertIntoEdgesFuel
                      (SuffixTree.insertPathFuel n) (a :: ps) rest).map
                      (fun e' ↦ e'.1.head?) := by
                  intro hmem
                  rw [List.mem_map] at hmem
                  rcases hmem with ⟨⟨e', c'⟩, he'mem, he'head⟩
                  have he'ne : e' ≠ [] := ne_nil_of_mem_isCompactedEdges hrest_ins_c (e', c') he'mem
                  have he'in := mem_preorderEdges_of_mem he'ne _ he'mem
                  rcases (hrest_ins_mem e').mp he'in with hold | ⟨_, hpref⟩
                  · have hin := head?_mem_of_mem_preorderEdges rest hrest_c hold
                    rw [he'head] at hin
                    exact hnodup_head (by simpa [he_eq] using hin)
                  · cases he'eq : e' with
                    | nil => exact he'ne he'eq
                    | cons c cs =>
                      rw [he'eq] at he'head hpref
                      simp only [List.head?_cons, Option.some.injEq] at he'head
                      subst he'head
                      rcases hpref with ⟨t, ht⟩
                      rw [List.cons_append] at ht
                      exact hab (List.cons.inj ht).1.symm
                refine ⟨⟨List.cons_ne_nil b es_tail, hchild_c, hrest_ins_c⟩, ?_, fun x ↦ ?_⟩
                · rw [List.map_cons, List.nodup_cons]
                  exact ⟨hhead_not_mem, hrest_ins_nd⟩
                · simp only [SuffixTree.preorderEdges, List.nil_append, List.mem_append]
                  rw [hrest_ins_mem]
                  tauto
        rcases hedge edges ht.1 ht.2 with ⟨hc1, hc2, hmem⟩
        exact ⟨⟨hc1, hc2⟩, hmem⟩

/-- Exact membership characterization of `SuffixTree.insertPath`: inserting `p` adds precisely the
nonempty prefixes of `p` while preserving compactness. -/
theorem insertPath_spec {α : Type*} [DecidableEq α] (p : List α) (t : SuffixTree α)
    (ht : IsCompacted t) :
    IsCompacted (t.insertPath p) ∧
      ∀ x, x ∈ (t.insertPath p).factors ↔ x ∈ t.factors ∨ (x ≠ [] ∧ x <+: p) :=
  insertPathFuel_spec p.length p t (le_refl _) ht

mutual
/-- Every compacted suffix tree enumerates its pre-order factors with zero duplicates. -/
theorem nodup_factors_of_isCompacted {α : Type*} :
    ∀ (t : SuffixTree α), IsCompacted t → t.factors.Nodup
  | .node edges, ⟨he, hnd⟩ => nodup_edges_of_isCompacted edges he hnd

/-- Helper: sibling edges of a compacted suffix tree emit duplicate-free factor lists. -/
private theorem nodup_edges_of_isCompacted {α : Type*} :
    ∀ (edges : List (List α × SuffixTree α)),
      IsCompactedEdges edges → (edges.map fun e ↦ e.1.head?).Nodup →
      (SuffixTree.preorderEdges [] edges).Nodup
  | [], _, _ => by simp [SuffixTree.preorderEdges]
  | (e, child) :: rest, ⟨he_ne, hchild_c, hrest_c⟩, hnd => by
    have hchild_nd : child.factors.Nodup := nodup_factors_of_isCompacted child hchild_c
    have hrest_nd : (SuffixTree.preorderEdges [] rest).Nodup :=
      nodup_edges_of_isCompacted rest hrest_c (List.nodup_cons.mp hnd).2
    simp only [SuffixTree.preorderEdges, List.nil_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, hrest_nd, ?_⟩
    · refine List.nodup_range.map_on fun i hi j hj hEq ↦ ?_
      rw [List.mem_range] at hi hj
      have hlen := congrArg List.length hEq
      simp only [List.length_take] at hlen
      omega
    · rw [preorderFactors_eq_map_append e child]
      exact hchild_nd.map (List.append_right_injective e)
    · intro x hx1 y hy2 hEq
      subst hEq
      rw [List.mem_map] at hx1
      rcases hx1 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [preorderFactors_eq_map_append e child, List.mem_map] at hy2
      rcases hy2 with ⟨z, hz, hzEq⟩
      have hzne : z ≠ [] := ne_nil_of_mem_factors child hz
      have hlen := congrArg List.length hzEq
      simp only [List.length_append, List.length_take] at hlen
      have hzpos := List.length_pos_of_ne_nil hzne
      omega
    · intro x hx1 y hy2 hEq
      subst hEq
      have hxhead : x.head? = e.head? := head?_eq_of_mem_edge_branch he_ne hx1
      have hyhead := head?_mem_of_mem_preorderEdges rest hrest_c hy2
      rw [hxhead] at hyhead
      exact (List.nodup_cons.mp hnd).1 hyhead
end

/-- Fundamental suffix-tree theorem: `buildSuffixTree s` is compacted, its pre-order traversal has
zero duplicates, and it enumerates **precisely** all nonempty factors of `s` (Section 3,
`main.tex:640`; Section 4, `main.tex:823`). -/
theorem buildSuffixTree_spec {α : Type*} [DecidableEq α] (s : List α) :
    IsCompacted (buildSuffixTree s) ∧
      (buildSuffixTree s).factors.Nodup ∧
      ∀ x, x ∈ (buildSuffixTree s).factors ↔ x ≠ [] ∧ x <:+: s := by
  have hfold : ∀ (ks : List ℕ) (t0 : SuffixTree α),
      IsCompacted t0 →
      IsCompacted (ks.foldl (fun t k ↦ t.insertPath (s.drop k)) t0) ∧
        ∀ x, x ∈ (ks.foldl (fun t k ↦ t.insertPath (s.drop k)) t0).factors ↔
          x ∈ t0.factors ∨ ∃ k ∈ ks, x ≠ [] ∧ x <+: s.drop k := by
    intro ks
    induction ks with
    | nil =>
      intro t0 ht0
      simp [ht0]
    | cons k ks' ih =>
      intro t0 ht0
      simp only [List.foldl_cons]
      have ⟨hc1, hmem1⟩ := insertPath_spec (s.drop k) t0 ht0
      have ⟨hc2, hmem2⟩ := ih (t0.insertPath (s.drop k)) hc1
      refine ⟨hc2, fun x ↦ ?_⟩
      rw [hmem2, hmem1]
      constructor
      · rintro ((h | h) | ⟨k', hk', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, List.mem_cons_self, h⟩
        · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', h⟩
      · rintro (h | ⟨k', hk', h⟩)
        · exact Or.inl (Or.inl h)
        · rw [List.mem_cons] at hk'
          rcases hk' with rfl | hk'
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨k', hk', h⟩
  have h0 : IsCompacted (.node [] : SuffixTree α) := by simp [IsCompacted, IsCompactedEdges]
  have ⟨hc, hmem⟩ := hfold (List.range s.length) (.node []) h0
  refine ⟨hc, nodup_factors_of_isCompacted _ hc, fun x ↦ ?_⟩
  unfold buildSuffixTree
  rw [hmem]
  have hnil : x ∉ (SuffixTree.node ([] : List (List α × SuffixTree α))).factors := by
    simp [SuffixTree.factors, SuffixTree.preorderFactors, SuffixTree.preorderEdges]
  simp only [hnil, false_or, List.mem_range]
  constructor
  · rintro ⟨k, _, hxne, hxpref⟩
    exact ⟨hxne, hxpref.isInfix.trans (List.drop_suffix k s).isInfix⟩
  · rintro ⟨hxne, hxinfix⟩
    rcases hxinfix with ⟨pre, suf, hEq⟩
    have hpre_lt : pre.length < s.length := by
      have hpos := List.length_pos_of_ne_nil hxne
      have := congrArg List.length hEq
      simp only [List.length_append] at this
      omega
    refine ⟨pre.length, hpre_lt, hxne, ?_⟩
    rw [← hEq, List.append_assoc, List.drop_append_of_le_length (le_refl _),
      List.drop_length, List.nil_append]
    exact List.prefix_append x suf

/-! ### Algorithm 1 (`SFTree`, Section 4, `main.tex:702-785`) -/

/-- The deduplicated list of odd-length `b`-starting run-factors visited during the pre-order
traversal of `buildSuffixTree (rle w)` (Algorithm 1, `main.tex:771-778, 797-823`). -/
@[expose]
def sfTreeOddFactors (b : Bool) (w : List Bool) : List (List (Bool × ℕ)) :=
  (buildSuffixTree (rle w)).factors.filter fun f ↦
    decide (f.length % 2 = 1) && (f.head?.map Prod.fst == some b)

/-- Number of distinct odd-length `b`-starting run-factors indexed by `SFTree`. -/
@[expose]
def sfTreeIndexedCount (b : Bool) (w : List Bool) : ℕ :=
  (sfTreeOddFactors b w).length

/-- Partial table built by pre-order traversal of `buildSuffixTree (rle w)` before `windowize`
(Algorithm 1, `main.tex:714-726, 771-778`). -/
@[expose]
def sfTreePartialTable (b : Bool) (w : List Bool) (l : ℕ) : ℕ :=
  (sfTreeOddFactors b w).foldl
    (fun acc f ↦
      if (f.map Prod.snd).sum = l then
        max acc (f.map fun p ↦ if p.1 = b then p.2 else 0).sum
      else acc)
    0

/-- Algorithm 1 (`SFTree`, `main.tex:702-785`): builds `rle w` and its suffix tree, traverses it
in pre-order to populate partial tables for `1`s and `0`s, and applies `windowize` to return
`(T_{max_1}, T_{max_0})`. -/
@[expose]
def sfTreeAlgorithm (w : List Bool) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (windowize w.length (sfTreePartialTable true w),
   windowize w.length (sfTreePartialTable false w))

/-- Membership characterization for `sfTreeOddFactors`: `f ∈ sfTreeOddFactors b w` iff `f` is an
odd-length factor of `rle w` starting with bit `b`. -/
theorem mem_sfTreeOddFactors_iff {b : Bool} {w : List Bool} {f : List (Bool × ℕ)} :
    f ∈ sfTreeOddFactors b w ↔
      f <:+: rle w ∧ Odd f.length ∧ f.head?.map Prod.fst = some b := by
  unfold sfTreeOddFactors
  rw [List.mem_filter, (buildSuffixTree_spec (rle w)).2.2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, hinf⟩, hmod, hhead⟩
    exact ⟨hinf, ⟨f.length / 2, by omega⟩, hhead⟩
  · rintro ⟨hinf, ⟨m, hm⟩, hhead⟩
    have hfne : f ≠ [] := by
      intro hnil; rw [hnil] at hm; simp at hm
    exact ⟨⟨hfne, hinf⟩, by omega, hhead⟩

/-- `sfTreeOddFactors b w` contains no duplicates (every distinct run-enclosing factor is indexed
at most once; Section 3, `main.tex:640`; Section 4, `main.tex:823`). -/
theorem nodup_sfTreeOddFactors (b : Bool) (w : List Bool) :
    (sfTreeOddFactors b w).Nodup :=
  ((buildSuffixTree_spec (rle w)).2.1).filter _

/-- Equivalence between `SFTree` and `JBM2017` partial tables (Section 4, `main.tex:823`):
deduplicating factors via the suffix tree yields the exact same partial index table as `JBM2017`. -/
theorem sfTreePartialTable_eq_jbm2017PartialTable (b : Bool) (w : List Bool) (l : ℕ) :
    sfTreePartialTable b w l = jbm2017PartialTable b w l := by
  have hsf_rewrite :
      sfTreePartialTable b w l =
        (sfTreeOddFactors b w).foldl
          (fun acc f ↦ max acc
            (if (f.map Prod.snd).sum = l then
              (f.map fun p ↦ if p.1 = b then p.2 else 0).sum
            else 0)) 0 := by
    unfold sfTreePartialTable
    congr 1; funext acc f; split_ifs <;> simp
  rw [hsf_rewrite, jbm2017PartialTable_eq_foldl_max]
  apply le_antisymm
  · refine foldl_max_le _ _ (Nat.zero_le _) ?_
    intro f hf
    rcases mem_sfTreeOddFactors_iff.mp hf with ⟨hinf, hodd, hhead⟩
    rcases isInfix_iff_exists_extract.mp hinf with ⟨u, hu, hEq⟩
    have hfpos : 0 < f.length := by rcases hodd with ⟨m, hm⟩; omega
    have hu_lt : u < (rle w).length := by omega
    have hub? : ((rle w)[u]?.map Prod.fst) = some b := by
      have h0 : f[0]? = (rle w)[u]? := by
        rw [← hEq, List.getElem?_extract (rle w) (by omega)]
        simp
      rw [List.head?_eq_getElem?, h0] at hhead
      exact hhead
    have hmem : (u, u + f.length) ∈ jbm2017Pairs b w :=
      mem_jbm2017Pairs_iff.mpr ⟨by omega, hu, hub?, by simpa using hodd⟩
    have hlen_eq :
        rlePrefixLen (rle w) (u + f.length) - rlePrefixLen (rle w) u = (f.map Prod.snd).sum := by
      rw [← length_decodeRle_extract (rle w) (by omega : u ≤ u + f.length), hEq, length_decodeRle]
    have hcnt_eq : rlePrefixCount b (rle w) (u + f.length) - rlePrefixCount b (rle w) u =
        (f.map fun p ↦ if p.1 = b then p.2 else 0).sum := by
      rw [← count_decodeRle_extract b (rle w) (by omega : u ≤ u + f.length), hEq, count_decodeRle]
    have hge := (foldl_max_ge
      (fun p : ℕ × ℕ ↦
        if rlePrefixLen (rle w) p.2 - rlePrefixLen (rle w) p.1 = l then
          rlePrefixCount b (rle w) p.2 - rlePrefixCount b (rle w) p.1
        else 0)
      (jbm2017Pairs b w) 0).2 (u, u + f.length) hmem
    simpa [hlen_eq, hcnt_eq] using hge
  · refine foldl_max_le _ _ (Nat.zero_le _) ?_
    rintro ⟨u, v⟩ hp
    rcases mem_jbm2017Pairs_iff.mp hp with ⟨huv, hvlen, hub?, hodd⟩
    let f := (rle w).extract u v
    have hflen : f.length = v - u := length_extract_of_le (rle w) hvlen
    have hfhead : f.head?.map Prod.fst = some b := by
      rw [List.head?_eq_getElem?, List.getElem?_extract (rle w) (by omega), Nat.add_zero]
      exact hub?
    have hmem : f ∈ sfTreeOddFactors b w :=
      mem_sfTreeOddFactors_iff.mpr
        ⟨List.extract_isInfix (rle w) u v, by simpa [hflen] using hodd, hfhead⟩
    have hlen_eq : (f.map Prod.snd).sum = rlePrefixLen (rle w) v - rlePrefixLen (rle w) u := by
      rw [← length_decodeRle, length_decodeRle_extract (rle w) (Nat.le_of_lt huv)]
    have hcnt_eq : (f.map fun p ↦ if p.1 = b then p.2 else 0).sum =
        rlePrefixCount b (rle w) v - rlePrefixCount b (rle w) u := by
      rw [← count_decodeRle, count_decodeRle_extract b (rle w) (Nat.le_of_lt huv)]
    have hge := (foldl_max_ge
      (fun g : List (Bool × ℕ) ↦
        if (g.map Prod.snd).sum = l then
          (g.map fun p ↦ if p.1 = b then p.2 else 0).sum
        else 0)
      (sfTreeOddFactors b w) 0).2 f hmem
    simpa [hlen_eq, hcnt_eq] using hge

/-- Correctness of Algorithm 1 (`SFTree`, `main.tex:702-785, 823`): for every binary word `w` and
every length `l ≤ w.length`, `sfTreeAlgorithm w` computes `(T_{max_1}[l], T_{max_0}[l])`
exactly. -/
theorem sfTreeAlgorithm_correct (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    (sfTreeAlgorithm w).1 l = maxOnes w l ∧ (sfTreeAlgorithm w).2 l = maxZeros w l := by
  unfold sfTreeAlgorithm
  constructor
  · change windowize w.length (sfTreePartialTable true w) l = maxCount true w l
    rw [show sfTreePartialTable true w = jbm2017PartialTable true w from
      funext (sfTreePartialTable_eq_jbm2017PartialTable true w)]
    exact jbm2017Table_eq_maxCount true w hl
  · change windowize w.length (sfTreePartialTable false w) l = maxCount false w l
    rw [show sfTreePartialTable false w = jbm2017PartialTable false w from
      funext (sfTreePartialTable_eq_jbm2017PartialTable false w)]
    exact jbm2017Table_eq_maxCount false w hl

/-- End-to-end BJIP query correctness for Algorithm 1 (`SFTree`): the tables
`(T_{max_1}, T_{max_0})` returned by `sfTreeAlgorithm w` decide Parikh-set membership in `O(1)`. -/
theorem sfTreeAlgorithm_answers_bjip (w : List Bool) (a b : ℕ) :
    (a, b) ∈ parikhSet w ↔
      a + b ≤ w.length ∧
        a ≤ (sfTreeAlgorithm w).2 (a + b) ∧
        b ≤ (sfTreeAlgorithm w).1 (a + b) := by
  rw [mem_parikhSet_iff_maxTables]
  constructor
  · rintro ⟨hle, ha, hb⟩
    have ⟨h1, h0⟩ := sfTreeAlgorithm_correct w hle
    exact ⟨hle, by rw [h0]; exact ha, by rw [h1]; exact hb⟩
  · rintro ⟨hle, ha, hb⟩
    have ⟨h1, h0⟩ := sfTreeAlgorithm_correct w hle
    exact ⟨hle, by rw [← h0]; exact ha, by rw [← h1]; exact hb⟩

/-- `SFTree` never indexes more factors than `JBM2017`: `sfTreeIndexedCount b w ≤ ρ (ρ + 1) / 2`
(Section 5, `main.tex:1085`). -/
theorem sfTreeIndexedCount_le_jbm2017 (b : Bool) (w : List Bool) :
    sfTreeIndexedCount b w ≤ numRunsOf b w * (numRunsOf b w + 1) / 2 := by
  rw [← length_jbm2017Pairs b w]
  unfold sfTreeIndexedCount
  have hsub : (sfTreeOddFactors b w).toFinset ⊆
      ((jbm2017Pairs b w).map fun p ↦ (rle w).extract p.1 p.2).toFinset := by
    intro f hf
    rw [List.mem_toFinset] at hf ⊢
    rcases mem_sfTreeOddFactors_iff.mp hf with ⟨hinf, hodd, hhead⟩
    rcases isInfix_iff_exists_extract.mp hinf with ⟨u, hu, hEq⟩
    have hfpos : 0 < f.length := by rcases hodd with ⟨m, hm⟩; omega
    have hub? : ((rle w)[u]?.map Prod.fst) = some b := by
      have h0 : f[0]? = (rle w)[u]? := by
        rw [← hEq, List.getElem?_extract (rle w) (by omega)]
        simp
      rw [List.head?_eq_getElem?, h0] at hhead
      exact hhead
    rw [List.mem_map]
    exact ⟨(u, u + f.length),
      mem_jbm2017Pairs_iff.mpr ⟨by omega, hu, hub?, by simpa using hodd⟩, hEq⟩
  calc
    (sfTreeOddFactors b w).length = (sfTreeOddFactors b w).toFinset.card :=
      (List.toFinset_card_of_nodup (nodup_sfTreeOddFactors b w)).symm
    _ ≤ ((jbm2017Pairs b w).map fun p ↦ (rle w).extract p.1 p.2).toFinset.card :=
      Finset.card_le_card hsub
    _ ≤ ((jbm2017Pairs b w).map fun p ↦ (rle w).extract p.1 p.2).length :=
      List.toFinset_card_le _
    _ = (jbm2017Pairs b w).length := List.length_map _

/-! ### Special-Case Complexity Analysis (Section 4, `main.tex:826-872`) -/

/-- The alternating binary word `(10)^k` of length `2k` (Section 2.2, `main.tex:634`;
Section 4, `main.tex:828`). -/
@[expose]
def alternatingWord : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: alternatingWord k

/-- Length of `alternatingWord k` is `2 * k`. -/
@[simp]
theorem length_alternatingWord (k : ℕ) : (alternatingWord k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [alternatingWord, ih]; omega

/-- Run-length encoding of `alternatingWord k` as `k` repetitions of `[(true, 1), (false, 1)]`. -/
@[expose]
def alternatingRle : ℕ → List (Bool × ℕ)
  | 0 => []
  | k + 1 => (true, 1) :: (false, 1) :: alternatingRle k

/-- Run-length encoding of `alternatingWord k` equals `alternatingRle k`. -/
theorem rle_alternatingWord : ∀ k : ℕ, rle (alternatingWord k) = alternatingRle k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := rle_alternatingWord (k + 1)
    change rle (true :: false :: alternatingWord (k + 1)) =
      (true, 1) :: (false, 1) :: alternatingRle (k + 1)
    rw [rle_cons_cons_ne (by decide)]
    change (true, 1) :: rle (false :: true :: false :: alternatingWord k) = _
    rw [rle_cons_cons_ne (by decide)]
    exact congrArg (fun xs ↦ (true, 1) :: (false, 1) :: xs) ih

/-- Run-length encoding of `alternatingWord k ++ [true]` appends a single `(true, 1)` run. -/
theorem rle_alternatingWord_append_true :
    ∀ k : ℕ, rle (alternatingWord k ++ [true]) = alternatingRle k ++ [(true, 1)]
  | 0 => rfl
  | k + 1 => by
    have ih := rle_alternatingWord_append_true k
    change rle (true :: false :: (alternatingWord k ++ [true])) =
      (true, 1) :: (false, 1) :: (alternatingRle k ++ [(true, 1)])
    rw [rle_cons_cons_ne (by decide)]
    cases k with
    | zero => rfl
    | succ j =>
      change (true, 1) :: rle (false :: true :: (false :: alternatingWord j ++ [true])) = _
      rw [rle_cons_cons_ne (by decide)]
      exact congrArg (fun xs ↦ (true, 1) :: (false, 1) :: xs) ih

/-- `alternatingWord k` has exactly `k` runs of `1`s (`ρ = n / 2`, `main.tex:634`). -/
theorem numOneRuns_alternatingWord (k : ℕ) : numOneRuns (alternatingWord k) = k := by
  rw [numOneRuns_eq_length_filter_rle, rle_alternatingWord]
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [alternatingRle, List.filter_cons, List.filter_cons]
    have h1 : ((true == true) = true) = True := by decide
    have h2 : ((false == true) = true) = False := by decide
    simp only [h1, h2, ↓reduceIte, List.length_cons]
    exact congrArg (· + 1) ih

/-- Helper constructing the unique odd-length `true`-starting factor of length `2m + 1` in
`alternatingRle k`. -/
private def mkAltOdd : ℕ → List (Bool × ℕ)
  | 0 => [(true, 1)]
  | m + 1 => (true, 1) :: (false, 1) :: mkAltOdd m

/-- On `alternatingWord k`, Cunha et al.'s `JBM2017` examines `k (k + 1) / 2` pairs (`Θ(n^2)`),
whereas `SFTree` indexes only `k` distinct odd-length `1`-starting run-factors (`O(n)`,
Section 4, `main.tex:828`). -/
theorem alternatingWord_jbm2017_vs_sfTree (k : ℕ) :
    (jbm2017Pairs true (alternatingWord k)).length = k * (k + 1) / 2 ∧
      sfTreeIndexedCount true (alternatingWord k) = k := by
  refine ⟨?_, ?_⟩
  · rw [length_jbm2017Pairs]
    exact congrArg (fun r ↦ r * (r + 1) / 2) (numOneRuns_alternatingWord k)
  have hmk_len : ∀ m, (mkAltOdd m).length = 2 * m + 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m' ih => simp [mkAltOdd, ih]; omega
  have hmk_head : ∀ m, (mkAltOdd m).head?.map Prod.fst = some true := by
    intro m; cases m <;> rfl
  have hmem_alt : ∀ j p, p ∈ alternatingRle j → p = (true, 1) ∨ p = (false, 1) := by
    intro j p hp
    induction j with
    | zero => simp [alternatingRle] at hp
    | succ j' ih =>
      simp only [alternatingRle, List.mem_cons] at hp
      rcases hp with rfl | rfl | ht
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ih ht
  have hlen_alt : ∀ j, (alternatingRle j).length = 2 * j := by
    intro j; induction j with
    | zero => rfl
    | succ j' ih => simp [alternatingRle, ih]; omega
  have hmk_alt : ∀ (m : ℕ) (f : List (Bool × ℕ)),
      (∀ p ∈ f, p = (true, 1) ∨ p = (false, 1)) →
      f.head?.map Prod.fst = some true →
      f.IsChain (fun p q ↦ p.1 ≠ q.1) →
      f.length = 2 * m + 1 → f = mkAltOdd m := by
    intro m
    induction m with
    | zero =>
      intro f hall hhead _ hlen
      cases f with
      | nil => simp at hlen
      | cons x xs =>
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hlen; omega)
        subst hxs
        rcases hall x List.mem_cons_self with rfl | rfl
        · rfl
        · simp at hhead
    | succ m' ih =>
      intro f hall hhead hchain hlen
      cases f with
      | nil => simp at hlen
      | cons x1 rest1 =>
        cases rest1 with
        | nil => simp at hlen
        | cons x2 rest2 =>
          cases rest2 with
          | nil => simp at hlen
          | cons x3 rest3 =>
            rcases hall x1 List.mem_cons_self with rfl | rfl
            · rcases List.isChain_cons_cons.mp hchain with ⟨h12, hc2⟩
              rcases hall x2 (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
              · exact (h12 rfl).elim
              · rcases List.isChain_cons_cons.mp hc2 with ⟨h23, hc3⟩
                rcases hall x3 (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                · have hih := ih ((true, 1) :: rest3)
                    (fun p hp ↦ hall p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
                    rfl hc3 (by simp only [List.length_cons] at hlen ⊢; omega)
                  simpa [mkAltOdd] using hih
                · exact (h23 rfl).elim
            · simp at hhead
  have hmk_inf : ∀ m < k, mkAltOdd m <:+: alternatingRle k := by
    intro m hm
    have hpref : ∀ r, mkAltOdd r <+: alternatingRle (r + 1) := by
      intro r
      induction r with
      | zero => exact ⟨[(false, 1)], rfl⟩
      | succ r' ih =>
        rcases ih with ⟨t, ht⟩
        exact ⟨t, by simpa [mkAltOdd, alternatingRle] using ht⟩
    have happ : ∀ a b, alternatingRle (a + b) = alternatingRle a ++ alternatingRle b := by
      intro a b
      induction a with
      | zero => simp [alternatingRle]
      | succ a' ih =>
        rw [Nat.succ_add]
        simp [alternatingRle, ih]
    have hsum : m + 1 + (k - (m + 1)) = k := by omega
    rw [← hsum, happ]
    exact (hpref m).isInfix.trans (List.prefix_append _ _).isInfix
  have hcard_eq : (sfTreeOddFactors true (alternatingWord k)).toFinset.card = k := by
    have hEq : (sfTreeOddFactors true (alternatingWord k)).toFinset =
        (Finset.range k).image mkAltOdd := by
      ext f
      simp only [List.mem_toFinset, mem_sfTreeOddFactors_iff, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hinf, ⟨m, hm⟩, hhead⟩
        have hinf' : f <:+: alternatingRle k := by rwa [rle_alternatingWord] at hinf
        have hlen_le : f.length ≤ 2 * k := by
          rw [← hlen_alt k]; exact hinf'.length_le
        have hchain : f.IsChain (fun p q ↦ p.1 ≠ q.1) :=
          (isChain_rle (alternatingWord k)).infix hinf
        have hall : ∀ p ∈ f, p = (true, 1) ∨ p = (false, 1) :=
          fun p hp ↦ hmem_alt k p (hinf'.subset hp)
        exact ⟨m, by omega, (hmk_alt m f hall hhead hchain hm).symm⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨by rw [rle_alternatingWord]; exact hmk_inf m hm, ⟨m, hmk_len m⟩, hmk_head m⟩
    rw [hEq, Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro m₁ m₂ hEq
      have hlen := congrArg List.length hEq
      rw [hmk_len, hmk_len] at hlen
      omega
  unfold sfTreeIndexedCount
  rw [← List.toFinset_card_of_nodup (nodup_sfTreeOddFactors true (alternatingWord k))]
  exact hcard_eq

/-- Helper: the sum of `m` pairwise distinct positive natural numbers is at least
`m * (m + 1) / 2`. -/
private theorem sum_ge_triangular_of_nodup_pos {l : List ℕ}
    (hnd : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) :
    l.length * (l.length + 1) ≤ 2 * l.sum := by
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have hsum : l.sum = ∑ x ∈ l.toFinset, x := by
    rw [List.sum_toFinset _ hnd]
    simp
  rw [hsum, ← hcard]
  have hset : ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
    intro S hS
    induction hn : S.card generalizing S with
    | zero => simp
    | succ m ih =>
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let M := S.max' hSne
      have hM_mem : M ∈ S := Finset.max'_mem S hSne
      have hS_sub : S.erase M ⊆ Finset.Icc 1 (M - 1) := by
        intro x hx
        rw [Finset.mem_erase] at hx
        have hle : x ≤ M := Finset.le_max' S x hx.2
        have hpos_x : 0 < x := hS x hx.2
        exact Finset.mem_Icc.mpr ⟨hpos_x, by omega⟩
      have hcard_er : (S.erase M).card = m := by
        rw [Finset.card_erase_of_mem hM_mem, hn]; omega
      have hM_ge : m + 1 ≤ M := by
        have h1 : (S.erase M).card ≤ (Finset.Icc 1 (M - 1)).card := Finset.card_le_card hS_sub
        rw [hcard_er, Nat.card_Icc] at h1
        have hM_pos : 0 < M := hS M hM_mem
        omega
      have hih := ih (S.erase M) (fun x hx ↦ hS x (Finset.mem_of_mem_erase hx)) hcard_er
      have hsum_split : ∑ x ∈ S, x = M + ∑ x ∈ S.erase M, x :=
        (Finset.add_sum_erase S id hM_mem).symm
      rw [hsum_split]
      nlinarith
  exact hset l.toFinset (fun x hx ↦ hpos x (List.mem_toFinset.mp hx))

/-- No-repetition complexity bound (Section 4, `main.tex:830-843`): if a binary word `w` has
pairwise distinct `1`-run lengths and pairwise distinct `0`-run lengths, with `ρ = numOneRuns w`
and at least `ρ` runs of `0`s, then `w.length ≥ ρ^2 + ρ` (hence `ρ^2 ≤ w.length` and
`w.length + ρ^2 ≤ 2 * w.length = O(n)`). -/
theorem distinct_run_lengths_length_ge (w : List Bool)
    (h1_nd : (((rle w).filter fun p ↦ p.1 == true).map Prod.snd).Nodup)
    (h0_nd : (((rle w).filter fun p ↦ p.1 == false).map Prod.snd).Nodup)
    (h0_ge : numOneRuns w ≤ numRunsOf false w) :
    numOneRuns w ^ 2 + numOneRuns w ≤ w.length := by
  let l1 := (((rle w).filter fun p ↦ p.1 == true).map Prod.snd)
  let l0 := (((rle w).filter fun p ↦ p.1 == false).map Prod.snd)
  have h1_len : l1.length = numOneRuns w := by
    rw [numOneRuns_eq_length_filter_rle]
    exact List.length_map _
  have h0_len : l0.length = numRunsOf false w := by
    rw [numRunsOf_eq_length_filter_rle]
    exact List.length_map _
  have h1_pos : ∀ x ∈ l1, 0 < x := by
    intro x hx
    simp only [l1, List.mem_map, List.mem_filter] at hx
    rcases hx with ⟨p, ⟨hp, _⟩, rfl⟩
    exact pos_of_mem_rle hp
  have h0_pos : ∀ x ∈ l0, 0 < x := by
    intro x hx
    simp only [l0, List.mem_map, List.mem_filter] at hx
    rcases hx with ⟨p, ⟨hp, _⟩, rfl⟩
    exact pos_of_mem_rle hp
  have htri1 := sum_ge_triangular_of_nodup_pos h1_nd h1_pos
  have htri0 := sum_ge_triangular_of_nodup_pos h0_nd h0_pos
  rw [h1_len] at htri1
  rw [h0_len] at htri0
  have hsum_all : l1.sum + l0.sum = w.length := by
    have hlen : ((rle w).map Prod.snd).sum = w.length := by
      rw [← length_decodeRle, decodeRle_rle]
    rw [← hlen]
    have hpart : ∀ rs : List (Bool × ℕ),
        ((rs.filter fun p ↦ p.1 == true).map Prod.snd).sum +
          ((rs.filter fun p ↦ p.1 == false).map Prod.snd).sum =
        (rs.map Prod.snd).sum := by
      intro rs
      induction rs with
      | nil => rfl
      | cons p tail ih =>
        rcases p with ⟨b, k⟩
        cases b
        · have hf : ((false == true) = true) = False := by decide
          have ht : ((false == false) = true) = True := by decide
          simp only [List.filter_cons, hf, ht, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · have hf : ((true == false) = true) = False := by decide
          have ht : ((true == true) = true) = True := by decide
          simp only [List.filter_cons, hf, ht, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
    exact hpart (rle w)
  have hmono : numOneRuns w * (numOneRuns w + 1) ≤ numRunsOf false w * (numRunsOf false w + 1) :=
    Nat.mul_le_mul h0_ge (Nat.add_le_add_right h0_ge 1)
  nlinarith

/-- The sorted distinct-run-length word `1^1 0^1 1^2 0^2 ... 1^ρ 0^ρ` attaining exact length
`ρ^2 + ρ` (Section 4, `main.tex:830-837`). -/
@[expose]
def sortedDistinctRunsWord : ℕ → List Bool
  | 0 => []
  | r + 1 =>
    sortedDistinctRunsWord r ++ List.replicate (r + 1) true ++ List.replicate (r + 1) false

/-- Exact length formula `n = ∑_{i=1}^ρ 2i = ρ^2 + ρ` for `sortedDistinctRunsWord ρ`
(Section 4, `main.tex:837`). -/
theorem length_sortedDistinctRunsWord (ρ : ℕ) :
    (sortedDistinctRunsWord ρ).length = ρ ^ 2 + ρ := by
  induction ρ with
  | zero => rfl
  | succ r ih =>
    simp only [sortedDistinctRunsWord, List.length_append, List.length_replicate, ih]
    ring

/-- Variance inequality from Section 4 (`main.tex:866`): for all `α, β > 0`,
`α^2 + β^2 < (α + β)^2`. -/
theorem sq_add_sq_lt_add_sq {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    α ^ 2 + β ^ 2 < (α + β) ^ 2 := by
  nlinarith

/-! ### Verification of Worked Examples from the Paper -/

/-- Helper encoding a list of `0`/`1` digits as a `List Bool`. -/
@[expose]
def ofBits (xs : List ℕ) : List Bool :=
  xs.map fun d ↦ d ≠ 0

/-- Section 2.1 (`main.tex:554`): `T_{max_1}` and `T_{min_1}` for `11011001`. -/
theorem example_11011001 :
    let w := ofBits [1, 1, 0, 1, 1, 0, 0, 1]
    (List.range 8).map (fun i ↦ maxOnes w (i + 1)) = [1, 2, 2, 3, 4, 4, 4, 5] ∧
    (List.range 8).map (fun i ↦ minOnes w (i + 1)) = [0, 0, 1, 2, 2, 3, 4, 5] := by
  decide

/-- Section 2.1 (`main.tex:576`): `1101001` is a `1`-PNW, while its reverse `1001011` is not a
`1`-PNW and has `1101001` as its `1`-prefix normal form. -/
theorem example_pnw_1101001 :
    let w := ofBits [1, 1, 0, 1, 0, 0, 1]
    IsOnePrefixNormal w ∧
    ¬ IsOnePrefixNormal w.reverse ∧
    onePrefixNormalForm w.reverse = w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isOnePrefixNormal_iff]
    intro l hl
    have : ∀ l' : Fin (ofBits [1, 1, 0, 1, 0, 0, 1]).length.succ,
        ((ofBits [1, 1, 0, 1, 0, 0, 1]).take l'.1).count true =
          maxOnes (ofBits [1, 1, 0, 1, 0, 0, 1]) l'.1 := by decide
    exact this ⟨l, Nat.lt_succ_of_le hl⟩
  · intro h
    have h3 := (isPrefixNormal_iff.mp h) 3 (by decide)
    revert h3
    decide
  · decide

/-- Section 2.2 (`main.tex:618-626`): `T_{word}` and `T_{bit} = PNF_1` for `010101110101`. -/
theorem example_010101110101 :
    let w := ofBits [0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1]
    (List.range 12).map (fun i ↦ maxOnes w (i + 1)) = [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7] ∧
    onePrefixNormalForm w = ofBits [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] := by
  decide

/-- Section 3 (`main.tex:650, 665`): special pattern encodings of `110111001` and
`1101100110111011000110111`. -/
theorem example_special_pattern_encode :
    runLengths (ofBits [1, 1, 0, 1, 1, 1, 0, 0, 1]) = [2, 1, 3, 2, 1] ∧
    runLengths (ofBits
      [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1]) =
      [2, 1, 2, 2, 2, 1, 3, 1, 2, 3, 2, 1, 3] := by
  decide

/-- Section 4 (`main.tex:847-856`): comparison of `S_1 = 10110101` (`ρ = 4`, `10` total pairs,
`8` distinct) vs `S_2 = 10110111` (`ρ = 3`, `6` total pairs, `6` distinct). -/
theorem example_s1_vs_s2 :
    let s1 := ofBits [1, 0, 1, 1, 0, 1, 0, 1]
    let s2 := ofBits [1, 0, 1, 1, 0, 1, 1, 1]
    numOneRuns s1 = 4 ∧ (jbm2017Pairs true s1).length = 10 ∧ sfTreeIndexedCount true s1 = 8 ∧
    numOneRuns s2 = 3 ∧ (jbm2017Pairs true s2).length = 6 ∧ sfTreeIndexedCount true s2 = 6 := by
  decide

end Papers.arxiv_2501_00111

end
