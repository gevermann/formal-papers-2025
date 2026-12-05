module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_21681.Piecewise

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Real

/-!
# Sorted Polynomial Partitions and Compression

This module develops the sorted polynomial piece-list representation (`PolyPiece`,
`IsPolyPartition`, `IsCompressed`, `compressPolyPieces`) supporting the piecewise-polynomial
algorithms and switchpoint bounds in Section 5 of Laurence Boxer, *"Algorithms for Dynamic
Computational Geometry with Applications"* (`arXiv:2509.21681`).

In particular, `pieces_and_switchpoints_of_compressed` establishes that any compressed polynomial
partition determines the exact set of pieces and switchpoints of `h` over any polynomial basis
containing its pieces, while `exists_compressed_polyPartition` yields the converse representation
from any continuous function with finitely many polynomial switchpoints.
-/

public section

namespace Papers.arxiv_2509_21681

open Set

/-- A polynomial piece `(poly, [left, right])` used in algorithmic descriptions of piecewise
polynomial functions. -/
@[ext]
structure PolyPiece where
  /-- The polynomial active on `[left, right]`. -/
  poly : Polynomial ℝ
  /-- Left endpoint of the piece interval. -/
  left : ℝ
  /-- Right endpoint of the piece interval. -/
  right : ℝ

/-- Convert a `PolyPiece` to a `Piece M` by restricting its polynomial to `[0, M]`. -/
@[expose, simps]
def PolyPiece.toPiece (M : ℝ) (pp : PolyPiece) : Piece M where
  func := polyOn M pp.poly
  left := pp.left
  right := pp.right

/-- Predicate asserting that `L` is a consecutive nondegenerate partition of `[0, M]` on which
`h` agrees with each piece's polynomial. -/
def IsPolyPartition (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ) (L : List PolyPiece) : Prop :=
  ∃ hL : L ≠ [],
    (L.head hL).left = 0 ∧
    (L.getLast hL).right = M ∧
    L.IsChain (fun p q => p.right = q.left) ∧
    ∀ pp ∈ L, pp.left < pp.right ∧ EqOnSubinterval M h (polyOn M pp.poly) pp.left pp.right

/-- Characterization of `IsPolyPartition`. -/
theorem isPolyPartition_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} {L : List PolyPiece} :
    IsPolyPartition M h L ↔
      ∃ hL : L ≠ [],
        (L.head hL).left = 0 ∧
        (L.getLast hL).right = M ∧
        L.IsChain (fun p q => p.right = q.left) ∧
        ∀ pp ∈ L, pp.left < pp.right ∧ EqOnSubinterval M h (polyOn M pp.poly) pp.left pp.right :=
  Iff.rfl

/-- Predicate asserting that no two adjacent pieces in `L` carry the same polynomial. -/
def IsCompressed (L : List PolyPiece) : Prop :=
  L.IsChain (fun p q => p.poly ≠ q.poly)

/-- Characterization of `IsCompressed`. -/
theorem isCompressed_iff {L : List PolyPiece} :
    IsCompressed L ↔ L.IsChain (fun p q => p.poly ≠ q.poly) :=
  Iff.rfl

/-- Any singleton polynomial piece list is compressed. -/
theorem isCompressed_singleton (p : PolyPiece) : IsCompressed [p] :=
  List.isChain_singleton _

/-- Compress a consecutive list of `PolyPiece`s by merging adjacent intervals carrying the same
polynomial (as in the compression step of Algorithm 5.5, `main.tex:566-580`). -/
noncomputable def compressPolyPieces : List PolyPiece → List PolyPiece
  | [] => []
  | [p] => [p]
  | p :: q :: rest => by
      classical
      exact match compressPolyPieces (q :: rest) with
        | [] => [p]
        | r :: rs =>
            if p.poly = r.poly then ⟨p.poly, p.left, r.right⟩ :: rs
            else p :: r :: rs

/-- Timed version of `compressPolyPieces` in `TimeM ℕ`, charging `1` step per input piece
(matching the linear semigroup/scan compression in Algorithm 5.5, `main.tex:577-580`). -/
noncomputable def compressPolyPiecesM :
    List PolyPiece → Cslib.Algorithms.Lean.TimeM ℕ (List PolyPiece)
  | [] => ⟨[], 1⟩
  | [p] => ⟨[p], 1⟩
  | p :: q :: rest => by
      classical
      exact do
        let res ← compressPolyPiecesM (q :: rest)
        Cslib.Algorithms.Lean.TimeM.tick 1
        pure <| match res with
          | [] => [p]
          | r :: rs =>
              if p.poly = r.poly then ⟨p.poly, p.left, r.right⟩ :: rs
              else p :: r :: rs

/-- The pure value returned by `compressPolyPiecesM` equals `compressPolyPieces`. -/
@[simp]
theorem compressPolyPiecesM_ret (L : List PolyPiece) :
    (compressPolyPiecesM L).ret = compressPolyPieces L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      classical
      simp only [compressPolyPiecesM, compressPolyPieces, Cslib.Algorithms.Lean.TimeM.ret_bind,
        Cslib.Algorithms.Lean.TimeM.ret_pure, ih]

/-- The running time of `compressPolyPiecesM` is `max 1 L.length`. -/
theorem compressPolyPiecesM_time (L : List PolyPiece) :
    (compressPolyPiecesM L).time = max 1 L.length := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      simp only [compressPolyPiecesM, Cslib.Algorithms.Lean.TimeM.time_bind,
        Cslib.Algorithms.Lean.TimeM.time_tick, Cslib.Algorithms.Lean.TimeM.time_pure, ih,
        List.length_cons]
      omega

/-- Every `PolyPiece` in a valid `IsPolyPartition` lies inside `[0, M]`. -/
theorem isPolyPartition_bounds {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} {L : List PolyPiece}
    (hP : IsPolyPartition M h L) :
    ∀ pp ∈ L, 0 ≤ pp.left ∧ pp.right ≤ M := by
  obtain ⟨hL, hhead, hlast, hchain, hall⟩ := hP
  suffices ∀ (l : List PolyPiece) (hl : l ≠ []),
      l.IsChain (fun p q => p.right = q.left) →
      (∀ pp ∈ l, pp.left < pp.right) →
      ∀ pp ∈ l, (l.head hl).left ≤ pp.left ∧ pp.right ≤ (l.getLast hl).right by
    intro pp hpp
    have := this L hL hchain (fun q hq => (hall q hq).1) pp hpp
    rwa [hhead, hlast] at this
  intro l
  induction l with
  | nil => intro hl; exact (hl rfl).elim
  | cons a t ih =>
    intro _ hch hlt pp hpp
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hpp
      subst hpp
      exact ⟨le_rfl, le_rfl⟩
    | cons b t' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have hab : a.right = b.left := hch_cons.1
      have hch_t : (b :: t').IsChain (fun p q => p.right = q.left) := hch_cons.2
      have hlt_a : a.left < a.right := hlt a (List.mem_cons_self ..)
      have hlt_t : ∀ q ∈ b :: t', q.left < q.right :=
        fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      have hlast_eq : (a :: b :: t').getLast (List.cons_ne_nil _ _) =
          (b :: t').getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      have hhead_b := ih (List.cons_ne_nil _ _) hch_t hlt_t b (List.mem_cons_self ..)
      rcases List.mem_cons.mp hpp with rfl | hmem
      · rw [hlast_eq]
        exact ⟨le_rfl, (hab ▸ (hlt_t b (List.mem_cons_self ..)).le).trans hhead_b.2⟩
      · have ht := ih (List.cons_ne_nil _ _) hch_t hlt_t pp hmem
        rw [hlast_eq]
        exact ⟨(hlt_a.le.trans (hab ▸ ht.1)), ht.2⟩

/-- Every `t ∈ [0, M]` lies in some piece of a valid `IsPolyPartition M h L`. -/
theorem isPolyPartition_cover {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} {L : List PolyPiece}
    (hP : IsPolyPartition M h L) (t : Set.Icc (0 : ℝ) M) :
    ∃ pp ∈ L, t.1 ∈ Set.Icc pp.left pp.right := by
  obtain ⟨hL, hhead, hlast, hchain, hall⟩ := hP
  suffices ∀ (l : List PolyPiece) (hl : l ≠ []),
      l.IsChain (fun p q => p.right = q.left) →
      (∀ pp ∈ l, pp.left < pp.right) →
      ∀ x : ℝ, (l.head hl).left ≤ x → x ≤ (l.getLast hl).right →
      ∃ pp ∈ l, x ∈ Set.Icc pp.left pp.right by
    exact this L hL hchain (fun q hq => (hall q hq).1) t.1
      (hhead.symm ▸ t.2.1) (hlast.symm ▸ t.2.2)
  intro l
  induction l with
  | nil => intro hl; exact (hl rfl).elim
  | cons a t ih =>
    intro _ hch hlt x hxlo hxhi
    cases t with
    | nil => exact ⟨a, List.mem_cons_self .., hxlo, hxhi⟩
    | cons b t' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      by_cases hle : x ≤ a.right
      · exact ⟨a, List.mem_cons_self .., hxlo, hle⟩
      · push Not at hle
        have hlast_eq : (a :: b :: t').getLast (List.cons_ne_nil _ _) =
            (b :: t').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil _ _)
        rw [hlast_eq] at hxhi
        obtain ⟨pp, hpp, hmem⟩ := ih (List.cons_ne_nil _ _) hch_cons.2
          (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) x (hch_cons.1 ▸ hle.le) hxhi
        exact ⟨pp, List.mem_cons_of_mem _ hpp, hmem⟩

/-- A function admitting an `IsPolyPartition M h L` is continuous on `[0, M]`. -/
theorem continuous_of_isPolyPartition {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} {L : List PolyPiece}
    (hP : IsPolyPartition M h L) : Continuous h := by
  have hcov :
      (⋃ pp ∈ L, {t : Set.Icc (0 : ℝ) M | t.1 ∈ Set.Icc pp.left pp.right}) = Set.univ := by
    ext t
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨pp, hpp, ht⟩ := isPolyPartition_cover hP t
    exact ⟨pp, hpp, ht⟩
  rw [← continuousOn_univ, ← hcov]
  have hrec : ∀ (l : List PolyPiece),
      (∀ pp ∈ l, EqOnSubinterval M h (polyOn M pp.poly) pp.left pp.right) →
      ContinuousOn h (⋃ pp ∈ l, {t : Set.Icc (0 : ℝ) M | t.1 ∈ Set.Icc pp.left pp.right}) ∧
      IsClosed (⋃ pp ∈ l, {t : Set.Icc (0 : ℝ) M | t.1 ∈ Set.Icc pp.left pp.right}) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro heq
      have hU : (⋃ pp ∈ a :: t, {s : Set.Icc (0 : ℝ) M | s.1 ∈ Set.Icc pp.left pp.right}) =
          {s : Set.Icc (0 : ℝ) M | s.1 ∈ Set.Icc a.left a.right} ∪
          (⋃ pp ∈ t, {s : Set.Icc (0 : ℝ) M | s.1 ∈ Set.Icc pp.left pp.right}) := by
        ext s; simp
      rw [hU]
      have ha_closed : IsClosed {s : Set.Icc (0 : ℝ) M | s.1 ∈ Set.Icc a.left a.right} :=
        isClosed_Icc.preimage continuous_subtype_val
      have ht_res := ih (fun pp hpp => heq pp (List.mem_cons_of_mem _ hpp))
      have ha_cont : ContinuousOn h {s : Set.Icc (0 : ℝ) M | s.1 ∈ Set.Icc a.left a.right} :=
        (continuous_polyOn M a.poly).continuousOn.congr (fun s hs =>
          (heq a (List.mem_cons_self ..)).apply hs)
      exact ⟨ha_cont.union_of_isClosed ht_res.1 ha_closed ht_res.2,
        ha_closed.union ht_res.2⟩
  obtain ⟨_, _, _, _, hall⟩ := hP
  exact (hrec L (fun pp hpp => (hall pp hpp).2)).1

/-- Helper: properties of `compressPolyPieces` preserved on nonempty chained lists. -/
private theorem compressPolyPieces_aux {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} :
    ∀ (L : List PolyPiece) (hL : L ≠ []),
      L.IsChain (fun p q => p.right = q.left) →
      (∀ pp ∈ L, pp.left < pp.right ∧ EqOnSubinterval M h (polyOn M pp.poly) pp.left pp.right) →
      ∃ hC : compressPolyPieces L ≠ [],
        ((compressPolyPieces L).head hC).left = (L.head hL).left ∧
        ((compressPolyPieces L).getLast hC).right = (L.getLast hL).right ∧
        (compressPolyPieces L).IsChain (fun p q => p.right = q.left) ∧
        IsCompressed (compressPolyPieces L) ∧
        (compressPolyPieces L).length ≤ L.length ∧
        (∀ pp ∈ compressPolyPieces L,
          pp.left < pp.right ∧
          EqOnSubinterval M h (polyOn M pp.poly) pp.left pp.right ∧
          ∃ q ∈ L, pp.poly = q.poly) := by
  intro L
  induction L with
  | nil => intro hL; exact (hL rfl).elim
  | cons p rest ih =>
    intro _ hch hall
    cases rest with
    | nil =>
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _,
        List.isChain_singleton _, le_rfl, ?_⟩
      intro pp hpp
      simp only [compressPolyPieces, List.mem_singleton] at hpp
      subst hpp
      have hp := hall pp (List.mem_cons_self ..)
      exact ⟨hp.1, hp.2, pp, List.mem_cons_self .., rfl⟩
    | cons q rest' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      obtain ⟨hC, hhead, hlast, hchC, hcompC, hlenC, hallC⟩ :=
        ih (List.cons_ne_nil _ _) hch_cons.2 (fun pp hpp => hall pp (List.mem_cons_of_mem _ hpp))
      have hp := hall p (List.mem_cons_self ..)
      have hlast_eq : (p :: q :: rest').getLast (List.cons_ne_nil _ _) =
          (q :: rest').getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      cases hEq : compressPolyPieces (q :: rest') with
      | nil => exact (hC hEq).elim
      | cons r rs =>
        have hhead' : r.left = q.left := by
          have := hhead
          simp only [hEq, List.head_cons] at this
          exact this
        have hlast' : ((r :: rs).getLast (List.cons_ne_nil _ _)).right =
            ((q :: rest').getLast (List.cons_ne_nil _ _)).right := by
          have := hlast
          simp only [hEq] at this
          exact this
        rw [hEq] at hchC hcompC hlenC hallC
        have hr_lt : r.left < r.right := (hallC r (List.mem_cons_self ..)).1
        have hr_eq : EqOnSubinterval M h (polyOn M r.poly) r.left r.right :=
          (hallC r (List.mem_cons_self ..)).2.1
        have hpr : p.right = r.left := hch_cons.1.trans hhead'.symm
        classical
        have hdef : compressPolyPieces (p :: q :: rest') =
            if p.poly = r.poly then ⟨p.poly, p.left, r.right⟩ :: rs else p :: r :: rs := by
          simp [compressPolyPieces, hEq]
        rw [hdef]
        split_ifs with hpeq
        · refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · cases rs with
            | nil => simpa [hlast_eq] using hlast'
            | cons s ss =>
              rw [List.getLast_cons (List.cons_ne_nil _ _), hlast_eq]
              simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hlast'
          · cases rs with
            | nil => exact List.isChain_singleton _
            | cons s ss =>
              have hch' := List.isChain_cons_cons.mp hchC
              exact List.isChain_cons_cons.mpr ⟨hch'.1, hch'.2⟩
          · cases rs with
            | nil => exact List.isChain_singleton _
            | cons s ss =>
              have hcomp' := List.isChain_cons_cons.mp hcompC
              exact List.isChain_cons_cons.mpr ⟨hpeq.symm ▸ hcomp'.1, hcomp'.2⟩
          · simp only [List.length_cons] at hlenC ⊢; omega
          · intro pp hpp
            rcases List.mem_cons.mp hpp with rfl | hmem
            · refine ⟨hp.1.trans (hpr ▸ hr_lt), ?_, p, List.mem_cons_self .., rfl⟩
              rw [eqOnSubinterval_iff]
              intro t ht
              by_cases hle : t.1 ≤ p.right
              · exact hp.2.apply ⟨ht.1, hle⟩
              · dsimp only
                rw [hpeq]
                exact hr_eq.apply ⟨hpr ▸ le_of_not_ge hle, ht.2⟩
            · obtain ⟨hlt, heq, w, hw, hwp⟩ := hallC pp (List.mem_cons_of_mem _ hmem)
              exact ⟨hlt, heq, w, List.mem_cons_of_mem _ hw, hwp⟩
        · refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.getLast_cons (List.cons_ne_nil _ _), hlast_eq]
            exact hlast'
          · exact List.isChain_cons_cons.mpr ⟨hpr, hchC⟩
          · exact List.isChain_cons_cons.mpr ⟨hpeq, hcompC⟩
          · simp only [List.length_cons] at hlenC ⊢; omega
          · intro pp hpp
            rcases List.mem_cons.mp hpp with rfl | hmem
            · exact ⟨hp.1, hp.2, pp, List.mem_cons_self .., rfl⟩
            · obtain ⟨hlt, heq, w, hw, hwp⟩ := hallC pp hmem
              exact ⟨hlt, heq, w, List.mem_cons_of_mem _ hw, hwp⟩

/-- `compressPolyPieces` preserves `IsPolyPartition`, produces an `IsCompressed` list, does not
increase length, and preserves membership of all polynomials in any set `S`. -/
theorem compressPolyPieces_spec {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ} {L : List PolyPiece}
    (hP : IsPolyPartition M h L) :
    IsPolyPartition M h (compressPolyPieces L) ∧
    IsCompressed (compressPolyPieces L) ∧
    (compressPolyPieces L).length ≤ L.length ∧
    ∀ pp ∈ compressPolyPieces L, ∃ q ∈ L, pp.poly = q.poly := by
  obtain ⟨hL, hhead, hlast, hchain, hall⟩ := hP
  obtain ⟨hC, hheadC, hlastC, hchC, hcompC, hlenC, hallC⟩ :=
    compressPolyPieces_aux L hL hchain hall
  exact ⟨⟨hC, hheadC.trans hhead, hlastC.trans hlast, hchC,
      fun pp hpp => ⟨(hallC pp hpp).1, (hallC pp hpp).2.1⟩⟩,
    hcompC, hlenC, fun pp hpp => (hallC pp hpp).2.2⟩

/-- Helper: strictly ordered intervals in a chained positive-length list of `PolyPiece`s. -/
private theorem polyPartition_chain_order :
    ∀ (L : List PolyPiece),
      L.IsChain (fun p q => p.right = q.left) →
      (∀ pp ∈ L, pp.left < pp.right) →
      L.Pairwise (fun p q => p.right ≤ q.left) := by
  intro L
  induction L with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a t ih =>
    intro hch hlt
    rw [List.pairwise_cons]
    cases t with
    | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩
    | cons b t' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have ht := ih hch_cons.2 (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
      refine ⟨?_, ht⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hch_cons.1.le
      · have hbc : b.right ≤ c.left := (List.pairwise_cons.mp ht).1 c hmem
        have hblt : b.left < b.right :=
          hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact (hch_cons.1.le.trans hblt.le).trans hbc

/-- Helper: exact characterization of `pieces` for a compressed polynomial partition. -/
private theorem mem_of_isPolyPartition_isPiece {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {L : List PolyPiece} {S : Set (Polynomial ℝ)}
    (hP : IsPolyPartition M h L) (hC : IsCompressed L)
    (hS : ∀ pp ∈ L, pp.poly ∈ S) :
    pieces M h (polyOn M '' S) = (fun pp => pp.toPiece M) '' {pp | pp ∈ L} := by
  have hbounds := isPolyPartition_bounds hP
  obtain ⟨hLne, hhead, hlast, hchain, hall⟩ := hP
  have hP' : IsPolyPartition M h L := ⟨hLne, hhead, hlast, hchain, hall⟩
  ext p
  constructor
  · intro hp_mem
    have hp : IsPiece M h (polyOn M '' S) p := mem_pieces_iff.mp hp_mem
    obtain ⟨q, hqS, hpf⟩ := hp.func_mem
    have hqtr : (3 * p.left + p.right) / 4 ∈ Set.Icc (0 : ℝ) M :=
      ⟨by linarith [hp.left_nonneg, hp.left_lt_right],
       by linarith [hp.left_lt_right, hp.right_le]⟩
    obtain ⟨pp', hpp'L, hqtr_pp'⟩ := isPolyPartition_cover hP' ⟨(3 * p.left + p.right) / 4, hqtr⟩
    have hlt' : max p.left pp'.left < min p.right pp'.right := by
      have hp'lt := (hall pp' hpp'L).1
      simp only [lt_min_iff, max_lt_iff]
      have hq1 : p.left < (3 * p.left + p.right) / 4 := by linarith [hp.left_lt_right]
      have hq2 : (3 * p.left + p.right) / 4 < p.right := by linarith [hp.left_lt_right]
      exact ⟨⟨hp.left_lt_right, lt_of_le_of_lt hqtr_pp'.1 hq2⟩,
        ⟨lt_of_lt_of_le hq1 hqtr_pp'.2, hp'lt⟩⟩
    have hq_eq : q = pp'.poly := by
      apply polyOn_eq_of_eqOn_Icc (le_max_of_le_left hp.left_nonneg) hlt'
        (min_le_of_left_le hp.right_le)
      intro t ht
      rw [hpf, ← hp.eqOn.apply ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩]
      exact (hall pp' hpp'L).2.apply ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
    subst hq_eq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpp'L
    have hpleft : L[i].left ≤ p.left := by
      by_contra hlt; push Not at hlt
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0 : L[0].left = 0 := by rwa [List.head_eq_getElem_zero] at hhead
        linarith [hp.left_nonneg, h0]
      · have him1 : i - 1 < L.length := by omega
        have hch_adj : L[i - 1].right = L[i].left := by
          have := List.isChain_iff_getElem.mp hchain (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have hne_adj : L[i - 1].poly ≠ L[i].poly := by
          have := List.isChain_iff_getElem.mp hC (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have hlt_prev : L[i - 1].left < L[i - 1].right :=
          (hall L[i - 1] (List.getElem_mem him1)).1
        have hlo : max p.left L[i - 1].left < L[i].left :=
          max_lt hlt (hch_adj ▸ hlt_prev)
        have hpeq : L[i].poly = L[i - 1].poly := by
          apply polyOn_eq_of_eqOn_Icc (le_max_of_le_left hp.left_nonneg) hlo
            ((hall L[i] (List.getElem_mem hi)).1.le.trans (hbounds L[i] (List.getElem_mem hi)).2)
          intro t ht
          have h1 : h t = polyOn M L[i].poly t := by
            rw [hpf]
            have hle1 : L[i].left ≤ max p.left L[i].left := le_max_right _ _
            have hle2 : min p.right L[i].right ≤ p.right := min_le_left _ _
            exact hp.eqOn.apply ⟨(le_max_left _ _).trans ht.1, ht.2.trans (by linarith)⟩
          have h2 : h t = polyOn M L[i - 1].poly t :=
            (hall L[i - 1] (List.getElem_mem him1)).2.apply
              ⟨(le_max_right _ _).trans ht.1, hch_adj.symm ▸ ht.2⟩
          rw [← h1, h2]
        exact hne_adj hpeq.symm
    have hpright : p.right ≤ L[i].right := by
      by_contra hgt; push Not at hgt
      by_cases hilast : i + 1 < L.length
      · have hch_adj : L[i].right = L[i + 1].left :=
          List.isChain_iff_getElem.mp hchain i hilast
        have hne_adj : L[i].poly ≠ L[i + 1].poly :=
          List.isChain_iff_getElem.mp hC i hilast
        have hlt_next : L[i + 1].left < L[i + 1].right :=
          (hall L[i + 1] (List.getElem_mem hilast)).1
        have hhi : L[i].right < min p.right L[i + 1].right :=
          lt_min hgt (hch_adj.symm ▸ hlt_next)
        have hpeq : L[i].poly = L[i + 1].poly := by
          apply polyOn_eq_of_eqOn_Icc
            ((hbounds L[i] (List.getElem_mem hi)).1.trans
              (hall L[i] (List.getElem_mem hi)).1.le)
            hhi (min_le_of_left_le hp.right_le)
          intro t ht
          have h1 : h t = polyOn M L[i].poly t := by
            rw [hpf]
            have hle1 : p.left ≤ max p.left L[i].left := le_max_left _ _
            have hle2 : min p.right L[i].right ≤ L[i].right := min_le_right _ _
            exact hp.eqOn.apply ⟨by linarith [ht.1], ht.2.trans (min_le_left _ _)⟩
          have h2 : h t = polyOn M L[i + 1].poly t :=
            (hall L[i + 1] (List.getElem_mem hilast)).2.apply
              ⟨hch_adj ▸ ht.1, ht.2.trans (min_le_right _ _)⟩
          rw [← h1, h2]
        exact hne_adj hpeq
      · have hieq : i = L.length - 1 := by omega
        have hM : L[i].right = M := by
          rw [List.getLast_eq_getElem] at hlast
          simpa [hieq] using hlast
        linarith [hp.right_le, hM]
    have hmax := hp.maximal (hbounds L[i] (List.getElem_mem hi)).1
      hpleft hpright (hbounds L[i] (List.getElem_mem hi)).2
      (hpf ▸ (hall L[i] (List.getElem_mem hi)).2)
    refine ⟨L[i], List.getElem_mem hi, ?_⟩
    exact Piece.ext hpf hmax.1 hmax.2
  · rintro ⟨pp, hppL, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hppL
    have hb := hbounds L[i] (List.getElem_mem hi)
    have hpp := hall L[i] (List.getElem_mem hi)
    rw [mem_pieces_iff, isPiece_iff]
    refine ⟨⟨L[i].poly, hS _ (List.getElem_mem hi), rfl⟩, hb.1, hpp.1, hb.2, hpp.2, ?_⟩
    intro u v hu hule hvge hv heq
    constructor
    · by_contra hne
      have hlt : u < L[i].left := lt_of_le_of_ne hule hne
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0 : L[0].left = 0 := by rwa [List.head_eq_getElem_zero] at hhead
        linarith
      · have him1 : i - 1 < L.length := by omega
        have hch_adj : L[i - 1].right = L[i].left := by
          have := List.isChain_iff_getElem.mp hchain (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have hne_adj : L[i - 1].poly ≠ L[i].poly := by
          have := List.isChain_iff_getElem.mp hC (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have hlo : max u L[i - 1].left < L[i].left :=
          max_lt hlt (hch_adj ▸ (hall L[i - 1] (List.getElem_mem him1)).1)
        have hpeq : L[i].poly = L[i - 1].poly := by
          apply polyOn_eq_of_eqOn_Icc (le_max_of_le_left hu) hlo (hpp.1.le.trans hb.2)
          intro t ht
          have h1 : h t = polyOn M L[i].poly t :=
            heq.apply ⟨(le_max_left _ _).trans ht.1, ht.2.trans (hpp.1.le.trans hvge)⟩
          have h2 : h t = polyOn M L[i - 1].poly t :=
            (hall L[i - 1] (List.getElem_mem him1)).2.apply
              ⟨(le_max_right _ _).trans ht.1, hch_adj.symm ▸ ht.2⟩
          rw [← h1, h2]
        exact hne_adj hpeq.symm
    · by_contra hne
      have hgt : L[i].right < v := lt_of_le_of_ne hvge (Ne.symm hne)
      by_cases hilast : i + 1 < L.length
      · have hch_adj : L[i].right = L[i + 1].left :=
          List.isChain_iff_getElem.mp hchain i hilast
        have hne_adj : L[i].poly ≠ L[i + 1].poly :=
          List.isChain_iff_getElem.mp hC i hilast
        have hhi : L[i].right < min v L[i + 1].right :=
          lt_min hgt (hch_adj.symm ▸ (hall L[i + 1] (List.getElem_mem hilast)).1)
        have hpeq : L[i].poly = L[i + 1].poly := by
          apply polyOn_eq_of_eqOn_Icc (hb.1.trans hpp.1.le) hhi (min_le_of_left_le hv)
          intro t ht
          have h1 : h t = polyOn M L[i].poly t :=
            heq.apply ⟨(hule.trans hpp.1.le).trans ht.1, ht.2.trans (min_le_left _ _)⟩
          have h2 : h t = polyOn M L[i + 1].poly t :=
            (hall L[i + 1] (List.getElem_mem hilast)).2.apply
              ⟨hch_adj ▸ ht.1, ht.2.trans (min_le_right _ _)⟩
          rw [← h1, h2]
        exact hne_adj hpeq
      · have hieq : i = L.length - 1 := by omega
        have hM : L[i].right = M := by
          rw [List.getLast_eq_getElem] at hlast
          simpa [hieq] using hlast
        linarith

/-- A compressed valid polynomial partition determines the exact pieces and switchpoints of `h`
based on any polynomial basis containing its pieces, together with their exact counts. -/
theorem pieces_and_switchpoints_of_compressed {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {L : List PolyPiece} {S : Set (Polynomial ℝ)}
    (hP : IsPolyPartition M h L) (hC : IsCompressed L)
    (hS : ∀ pp ∈ L, pp.poly ∈ S) :
    IsPiecewiseBasedOn M h (polyOn M '' S) ∧
    pieces M h (polyOn M '' S) = (fun pp => pp.toPiece M) '' {pp | pp ∈ L} ∧
    (pieces M h (polyOn M '' S)).Finite ∧
    (pieces M h (polyOn M '' S)).ncard = L.length ∧
    (switchpoints M h (polyOn M '' S)).Finite ∧
    (switchpoints M h (polyOn M '' S)).ncard = L.length - 1 := by
  have hbounds := isPolyPartition_bounds hP
  obtain ⟨hLne, hhead, hlast, hchain, hall⟩ := hP
  have hP' : IsPolyPartition M h L := ⟨hLne, hhead, hlast, hchain, hall⟩
  have hM : 0 < M := by
    have hlt := (hall (L.head hLne) (List.head_mem hLne)).1
    have hle := (hbounds (L.head hLne) (List.head_mem hLne)).2
    linarith
  have hpb : IsPiecewiseBasedOn M h (polyOn M '' S) := by
    rw [isPiecewiseBasedOn_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩; exact continuous_polyOn M p
    · intro t
      obtain ⟨pp, hppL, ht⟩ := isPolyPartition_cover hP' t
      exact ⟨polyOn M pp.poly, ⟨pp.poly, hS pp hppL, rfl⟩, pp.left, pp.right,
        (hbounds pp hppL).1, (hall pp hppL).1, (hbounds pp hppL).2, ht, (hall pp hppL).2⟩
  have hpeq := mem_of_isPolyPartition_isPiece hP' hC hS
  have hpw := polyPartition_chain_order L hchain (fun q hq => (hall q hq).1)
  have hPfin : (pieces M h (polyOn M '' S)).Finite := by
    rw [hpeq]; exact L.finite_toSet.image _
  have hPcard : (pieces M h (polyOn M '' S)).ncard = L.length := by
    rw [hpeq]
    apply Set.ncard_eq_of_bijective (fun i hi => L[i].toPiece M)
    · rintro _ ⟨pp, hppL, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hppL
      exact ⟨i, hi, rfl⟩
    · intro i hi
      exact ⟨L[i], List.getElem_mem hi, rfl⟩
    · intro i j hi hj heq
      have hleft : L[i].left = L[j].left := congrArg Piece.left heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hle : L[i].right ≤ L[j].left := List.pairwise_iff_getElem.mp hpw i j hi hj hij
        linarith [(hall L[i] (List.getElem_mem hi)).1]
      · rfl
      · have hle : L[j].right ≤ L[i].left := List.pairwise_iff_getElem.mp hpw j i hj hi hji
        linarith [(hall L[j] (List.getElem_mem hj)).1]
  have hLpos : 0 < L.length := List.length_pos_iff.mpr hLne
  have hsw := (switchpoints_iff_pieces hM (continuous_of_isPolyPartition hP') hpb
    (pairwiseNoIntervalOverlap_poly M S) (L.length - 1)).mpr
    ⟨hPfin, by rw [hPcard]; omega⟩
  exact ⟨hpb, hpeq, hPfin, hPcard, hsw.1, hsw.2⟩

/-- Any continuous function piecewise based on polynomials with finitely many switchpoints admits
a compressed `IsPolyPartition` whose length equals `switchpoints.ncard + 1` and whose polynomials
all belong to the basis `S`. -/
theorem exists_compressed_polyPartition {M : ℝ} (hM : 0 < M)
    {h : Set.Icc (0 : ℝ) M → ℝ} {S : Set (Polynomial ℝ)}
    (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h (polyOn M '' S))
    (hfin : (switchpoints M h (polyOn M '' S)).Finite) :
    ∃ L : List PolyPiece,
      IsPolyPartition M h L ∧ IsCompressed L ∧
      (∀ pp ∈ L, pp.poly ∈ S) ∧
      L.length = (switchpoints M h (polyOn M '' S)).ncard + 1 := by
  classical
  have hno := pairwiseNoIntervalOverlap_poly M S
  have hBeq := pieceBoundary_eq_switchpoints_union_endpoints hM hh hpb hno hfin
  have hBfin : (pieceBoundary M h (polyOn M '' S)).Finite := by
    rw [hBeq]; exact hfin.union (Set.toFinite _)
  let pts : List ℝ := hBfin.toFinset.sort (· ≤ ·)
  have hpts_nodup : pts.Nodup := Finset.sort_nodup ..
  have hpts_sorted : pts.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort hBfin.toFinset (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hpts_nodup)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
          simp at this; omega))
  have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ pieceBoundary M h (polyOn M '' S) := by
    intro x; simp [pts]
  have h0mem : (0 : ℝ) ∈ pts := (hpts_mem 0).mpr (zero_mem_pieceBoundary hM.le h _)
  have hMmem : M ∈ pts := (hpts_mem M).mpr (right_mem_pieceBoundary hM.le h _)
  have hlen2 : 2 ≤ pts.length := by
    have h0ne : (0 : ℝ) ≠ M := ne_of_lt hM
    have hcard : 2 ≤ hBfin.toFinset.card := by
      have hsub : ({0, M} : Finset ℝ) ⊆ hBfin.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hBfin.mem_toFinset.mpr (zero_mem_pieceBoundary hM.le h _)
        · exact hBfin.mem_toFinset.mpr (right_mem_pieceBoundary hM.le h _)
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair h0ne] at this
    simpa [pts] using hcard
  have hpts_head : pts[0]'(by omega) = 0 := by
    apply le_antisymm
    · obtain ⟨i, hi, h0i⟩ := List.getElem_of_mem h0mem
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact h0i.le
      · exact (List.pairwise_iff_getElem.mp hpts_sorted 0 i (by omega) hi hipos).le.trans h0i.le
    · exact (pieceBoundary_subset_Icc M h _ ((hpts_mem (pts[0]'(by omega))).mp
        (List.getElem_mem (by omega)))).1
  have hpts_last : pts[pts.length - 1]'(by omega) = M := by
    apply le_antisymm
    · exact (pieceBoundary_subset_Icc M h _ ((hpts_mem (pts[pts.length - 1]'(by omega))).mp
        (List.getElem_mem (by omega)))).2
    · obtain ⟨i, hi, hMi⟩ := List.getElem_of_mem hMmem
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | rfl
      · exact hMi.symm.le.trans
          (List.pairwise_iff_getElem.mp hpts_sorted i (pts.length - 1) hi (by omega) hilt).le
      · exact hMi.symm.le
  have hex_piece : ∀ i : Fin (pts.length - 1),
      ∃ p : Polynomial ℝ, p ∈ S ∧
        EqOnSubinterval M h (polyOn M p) (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)) := by
    intro i
    have hab : pts[i.1]'(by omega) < pts[i.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hpts_sorted i.1 (i.1 + 1) (by omega) (by omega) (by omega)
    have ha0 : 0 ≤ pts[i.1]'(by omega) :=
      (pieceBoundary_subset_Icc M h _ ((hpts_mem (pts[i.1]'(by omega))).mp
        (List.getElem_mem (by omega)))).1
    have hbM : pts[i.1 + 1]'(by omega) ≤ M :=
      (pieceBoundary_subset_Icc M h _ ((hpts_mem (pts[i.1 + 1]'(by omega))).mp
        (List.getElem_mem (by omega)))).2
    have hdisj : Disjoint (Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)))
        (pieceBoundary M h (polyOn M '' S)) := by
      rw [Set.disjoint_left]
      intro z hz hzB
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hpts_mem z).mpr hzB)
      rcases lt_trichotomy j i.1 with hlt | rfl | hgt
      · have := List.pairwise_iff_getElem.mp hpts_sorted j i.1 hj (by omega) hlt
        linarith [hz.1]
      · linarith [hz.1]
      · have hjge : i.1 + 1 ≤ j := hgt
        rcases eq_or_lt_of_le hjge with rfl | hgt'
        · linarith [hz.2]
        · have := List.pairwise_iff_getElem.mp hpts_sorted (i.1 + 1) j (by omega) hj hgt'
          linarith [hz.2]
    obtain ⟨pc, hpc_mem, hsub⟩ := exists_piece_covering_Ioo hno ha0 hab hbM hdisj
    have hpc : IsPiece M h (polyOn M '' S) pc := mem_pieces_iff.mp hpc_mem
    obtain ⟨p, hpS, hp_eq⟩ := hpc.func_mem
    refine ⟨p, hpS, ?_⟩
    have hle_left : pc.left ≤ pts[i.1]'(by omega) := by
      by_contra hgt; push Not at hgt
      have hmin : pts[i.1]'(by omega) < min (pts[i.1 + 1]'(by omega)) pc.left := lt_min hab hgt
      have hz : (pts[i.1]'(by omega) + min (pts[i.1 + 1]'(by omega)) pc.left) / 2 ∈
          Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)) :=
        ⟨by linarith, by linarith [min_le_left (pts[i.1 + 1]'(by omega)) pc.left]⟩
      linarith [(hsub hz).1, min_le_right (pts[i.1 + 1]'(by omega)) pc.left]
    have hge_right : pts[i.1 + 1]'(by omega) ≤ pc.right := by
      by_contra hlt; push Not at hlt
      have hmax : max (pts[i.1]'(by omega)) pc.right < pts[i.1 + 1]'(by omega) := max_lt hab hlt
      have hz : (max (pts[i.1]'(by omega)) pc.right + pts[i.1 + 1]'(by omega)) / 2 ∈
          Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)) :=
        ⟨by linarith [le_max_left (pts[i.1]'(by omega)) pc.right], by linarith⟩
      linarith [(hsub hz).2, le_max_right (pts[i.1]'(by omega)) pc.right]
    rw [eqOnSubinterval_iff]
    intro t ht
    rw [hp_eq]
    exact hpc.eqOn.apply ⟨hle_left.trans ht.1, ht.2.trans hge_right⟩
  let L₀ : List PolyPiece := List.ofFn fun i : Fin (pts.length - 1) =>
    ⟨(hex_piece i).choose, pts[i.1]'(by omega), pts[i.1 + 1]'(by omega)⟩
  have hL₀_len : L₀.length = pts.length - 1 := List.length_ofFn
  have hL₀_ne : L₀ ≠ [] := by
    intro hemp
    have := congrArg List.length hemp
    rw [hL₀_len] at this
    simp at this
    omega
  have hP₀ : IsPolyPartition M h L₀ := by
    refine ⟨hL₀_ne, ?_, ?_, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero]
      simp [L₀, hpts_head]
    · rw [List.getLast_eq_getElem]
      have hidx : pts.length - 1 - 1 + 1 = pts.length - 1 := by omega
      simp only [L₀, List.length_ofFn, List.getElem_ofFn, hidx, hpts_last]
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp [L₀]
    · intro pp hpp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpp
      have hi' : i < pts.length - 1 := by omega
      simp only [L₀, List.getElem_ofFn]
      exact ⟨List.pairwise_iff_getElem.mp hpts_sorted i (i + 1) (by omega) (by omega) (by omega),
        (hex_piece ⟨i, hi'⟩).choose_spec.2⟩
  obtain ⟨hPC, hcompC, _, hmemC⟩ := compressPolyPieces_spec hP₀
  have hSC : ∀ pp ∈ compressPolyPieces L₀, pp.poly ∈ S := by
    intro pp hpp
    obtain ⟨q, hqL₀, hqp⟩ := hmemC pp hpp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqL₀
    have hi' : i < pts.length - 1 := by omega
    rw [hqp]
    simpa [L₀] using (hex_piece ⟨i, hi'⟩).choose_spec.1
  have hres := pieces_and_switchpoints_of_compressed hPC hcompC hSC
  have hCpos : 0 < (compressPolyPieces L₀).length := List.length_pos_iff.mpr hPC.1
  exact ⟨compressPolyPieces L₀, hPC, hcompC, hSC, by omega⟩

end Papers.arxiv_2509_21681

end
