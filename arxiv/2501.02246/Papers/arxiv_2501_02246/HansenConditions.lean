module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2501_02246.Defs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Hansen Edge-Realizability Necessity and Path/Cycle Structure

Necessary Hansen–Mélot edge-type conditions for chemical graphs of maximum degree at most `3`,
size and edge-type evaluations for `SimpleGraph.pathGraph` and `SimpleGraph.cycleGraph`, and
degree-`2` chain structural bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.deltaIndicator`, `MeetsHansenConditions`, `meetsHansenConditions_def`,
  `MeetsHansenConditions.card_sub_one_le`.
- `Papers.arxiv_2501_02246.IsChemicalGraph.meetsHansenConditions`.
- `Papers.arxiv_2501_02246.degree_pathGraph_eq`, `ncard_edgeSet_pathGraph`,
  `edgeCounts_pathGraph`, `isChemicalGraph_pathGraph`, `ncard_edgeSet_cycleGraph`,
  `edgeCounts_cycleGraph`, `isChemicalGraph_cycleGraph`.
- `IsChemicalGraph.nonempty_iso_pathGraph_of_ncard_eq_sub_one_of_degreeCount_three_eq_zero`,
  `IsChemicalGraph.even_x12_add_x23`, `IsChemicalGraph.x12_le_x23_of_not_iso_pathGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 3: Equations `\label{eq_n1}`–`\label{m}`, Constraints
  `\label{cond1}`–`\label{cond7}`, indicator `\delta(x)`, and equivalence of Constraint
  `\label{cond7}` with `m ≥ n - 1`.
- Section 4 & Section 5: path/cycle characterizations, parity of
  `x_{12} + x_{23}`, and bound `x_{12} ≤ x_{23}` for non-paths.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Hansen Edge-Realizability Conditions -/

/-- Positivity indicator `\delta(x) = 1` if `1 ≤ x` and `0` otherwise. -/
def deltaIndicator (x : ℕ) : ℕ := if 1 ≤ x then 1 else 0

theorem deltaIndicator_def (x : ℕ) : deltaIndicator x = if 1 ≤ x then 1 else 0 := rfl

@[simp, grind =] theorem deltaIndicator_eq_min (x : ℕ) : deltaIndicator x = min x 1 := by
  rw [deltaIndicator_def]; split_ifs <;> omega

/-- Necessary and sufficient arithmetic and degree-slot conditions for an edge-count record `x`
to be realized by a connected graph of order `n`, size `m`, and degrees in `{1, 2, 3}` without
`(1, 1)`-edges. -/
def MeetsHansenConditions (n m : ℕ) (x : EdgeCounts) : Prop :=
  ∃ n1 n2 n3 : ℕ,
    n1 = x.x12 + x.x13 ∧ 2 * n2 = x.x12 + 2 * x.x22 + x.x23 ∧
    3 * n3 = x.x13 + x.x23 + 2 * x.x33 ∧ n = n1 + n2 + n3 ∧
    m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33 ∧
    (n3 ∈ ({1, 2, 3} : Set ℕ) → 2 * x.x33 ≤ n3 * (n3 - 1)) ∧
    (n2 ∈ ({1, 2} : Set ℕ) → 2 * x.x22 ≤ n2 * (n2 - 1)) ∧
    ((n2 ∈ ({1, 2} : Set ℕ) ∧ n3 = 1) → x.x23 ≤ n2 * n3) ∧
    deltaIndicator n2 + deltaIndicator n3 ≤ x.x23 + 1 ∧
    n3 + deltaIndicator n2 ≤ x.x23 + x.x33 + 1 ∧
    n2 + deltaIndicator n3 ≤ x.x22 + x.x23 + 1 ∧
    n2 + n3 ≤ x.x22 + x.x23 + x.x33 + 1

theorem meetsHansenConditions_def (n m : ℕ) (x : EdgeCounts) :
    MeetsHansenConditions n m x ↔
      ∃ n1 n2 n3 : ℕ,
        n1 = x.x12 + x.x13 ∧ 2 * n2 = x.x12 + 2 * x.x22 + x.x23 ∧
        3 * n3 = x.x13 + x.x23 + 2 * x.x33 ∧ n = n1 + n2 + n3 ∧
        m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33 ∧
        (n3 ∈ ({1, 2, 3} : Set ℕ) → 2 * x.x33 ≤ n3 * (n3 - 1)) ∧
        (n2 ∈ ({1, 2} : Set ℕ) → 2 * x.x22 ≤ n2 * (n2 - 1)) ∧
        ((n2 ∈ ({1, 2} : Set ℕ) ∧ n3 = 1) → x.x23 ≤ n2 * n3) ∧
        deltaIndicator n2 + deltaIndicator n3 ≤ x.x23 + 1 ∧
        n3 + deltaIndicator n2 ≤ x.x23 + x.x33 + 1 ∧
        n2 + deltaIndicator n3 ≤ x.x22 + x.x23 + 1 ∧
        n2 + n3 ≤ x.x22 + x.x23 + x.x33 + 1 := Iff.rfl

/-- Constraint `n_2 + n_3 ≤ x_{22} + x_{23} + x_{33} + 1` in `MeetsHansenConditions n m x` implies
`n - 1 ≤ m`. -/
theorem MeetsHansenConditions.card_sub_one_le {n m : ℕ} {x : EdgeCounts}
    (h : MeetsHansenConditions n m x) : n - 1 ≤ m := by
  obtain ⟨n1, n2, n3, hn1, _, _, hnsum, hmsum, _, _, _, _, _, _, hc7⟩ := h
  omega

/-! ### 2. Necessity, Path and Cycle Graphs, and Degree-2 Chain Bounds -/

private lemma ncard_neighborSet_eq_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v :=
  (congrArg Set.ncard (G.coe_neighborFinset v)).symm.trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))

private lemma ncard_edgeSet_eq_card_finset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset :=
  (congrArg Set.ncard G.coe_edgeFinset).symm.trans (Set.ncard_coe_finset _)

private lemma two_mul_edgeTypeCount_diag_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    2 * edgeTypeCount G d d ≤ G.degreeCount d * (G.degreeCount d - 1) := by
  classical
  let S := Finset.univ.filter fun v : V ↦ G.degree v = d
  let D := S.offDiag.filter fun p ↦ G.Adj p.1 p.2
  let E := G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide ((G.degree u = d ∧ G.degree v = d) ∨
      (G.degree u = d ∧ G.degree v = d)), fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ e = true
  have hE : edgeTypeCount G d d = #E := edgeTypeCount_eq_card_filter G d d
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ E := fun p hp ↦ by
    obtain ⟨hpS, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hpS
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,
      by simp [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]⟩
  have hfib : ∀ e ∈ E, #(D.filter fun p ↦ s(p.1, p.2) = e) = 2 := fun e he ↦ by
    obtain ⟨heG, hed⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
      have huv : u ≠ v := G.ne_of_adj hadj
      have hd : G.degree u = d ∧ G.degree v = d := by simpa using hed
      have hset : D.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, S, D]
        exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp, fun h ↦ h.elim
          (by rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hd.1, hd.2, huv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩)
          (by rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hd.2, hd.1, huv.symm⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
      rw [hset, Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
  have hcardD : #D = 2 * #E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2)) hmaps,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hoff : #S.offDiag + #S = #S * #S := by
    rw [← Finset.card_product S S]
    have hpart := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p ↦ p.1 ≠ p.2)
    have hdiag : #((S ×ˢ S).filter fun p ↦ ¬ p.1 ≠ p.2) = #S := Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p1 hp1 p2 hp2 h ↦ Prod.ext h ((not_not.mp (Finset.mem_filter.mp hp1).2).symm.trans
        (h.trans (not_not.mp (Finset.mem_filter.mp hp2).2))))
      (fun x hx ↦ ⟨(x, x),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
    have hoff_eq : S.offDiag = (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) := by
      ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
    rw [← hoff_eq, hdiag] at hpart; exact hpart
  have hle : #D ≤ #S.offDiag := Finset.card_filter_le _ _
  have hS : #S = G.degreeCount d := (G.degreeCount_def d).symm
  have hmul : #S * (#S - 1) = #S * #S - #S := by
    rcases Nat.eq_zero_or_pos #S with h0 | _; · simp [h0]
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hE, ← hS, hmul]; omega

private lemma edgeTypeCount_two_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeTypeCount G 2 3 ≤ G.degreeCount 2 * G.degreeCount 3 := by
  classical
  let S2 := Finset.univ.filter fun v : V ↦ G.degree v = 2
  let S3 := Finset.univ.filter fun v : V ↦ G.degree v = 3
  let P := (S2 ×ˢ S3).filter fun p ↦ G.Adj p.1 p.2
  have hbij : edgeTypeCount G 2 3 = #P := by
    rw [edgeTypeCount_eq_card_filter]
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p1 hp1 p2 hp2 h ↦ ?_)
      (fun e he ↦ ?_)).symm
    · obtain ⟨hpS, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,
        by simp [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]⟩
    · have d1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).2
      have d2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2).2
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩; · exact Prod.ext h1 h2
      rw [h1] at d1; omega
    · obtain ⟨heG, hed⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
        have hadj := G.mem_edgeFinset.mp heG
        rcases (by simpa using hed : (G.degree u = 2 ∧ G.degree v = 3) ∨
            (G.degree u = 3 ∧ G.degree v = 2)) with ⟨du, dv⟩ | ⟨du, dv⟩
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, du⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, dv⟩⟩, hadj⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, dv⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, du⟩⟩, hadj.symm⟩, Sym2.eq_swap⟩
  rw [hbij]
  calc #P ≤ #(S2 ×ˢ S3) := Finset.card_filter_le _ _
    _ = #S2 * #S3 := Finset.card_product S2 S3
    _ = G.degreeCount 2 * G.degreeCount 3 := by rw [G.degreeCount_def 2, G.degreeCount_def 3]

private lemma two_le_degree_internal_of_isPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b) {z : V} (hz : z ∈ p.support) :
    2 ≤ G.degree z := by
  classical
  obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [← hi, SimpleGraph.Walk.getVert_zero]; exact ha
  rcases eq_or_lt_of_le hile with hlast | hlt
  · rw [← hi, hlast, SimpleGraph.Walk.getVert_length]; exact hb
  · rw [← hi]
    have h1 : p.getVert (i - 1) ∈ G.neighborFinset (p.getVert i) := by
      rw [G.mem_neighborFinset]
      have hsucc := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hsucc; exact hsucc.symm
    have h2 : p.getVert (i + 1) ∈ G.neighborFinset (p.getVert i) :=
      (G.mem_neighborFinset _ _).mpr (p.adj_getVert_succ hlt)
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
      have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hcard := Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hcard; exact hcard

private lemma card_le_incident_edges_of_source {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (u₀ : W)
    (T : Finset W) (hu₀ : u₀ ∉ T) :
    #T ≤ #(H.edgeFinset.filter fun e ↦ ∃ w ∈ T, w ∈ e) := by
  have hstep : ∀ w : W, ∃ y : W, w ∈ T → H.Adj w y ∧ H.dist w u₀ = H.dist y u₀ + 1 := by
    intro w; by_cases hw : w ∈ T
    · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u₀
      cases q with
      | nil => exact absurd hw hu₀
      | @cons _ y _ hadj r =>
        refine ⟨y, fun _ ↦ ⟨hadj, ?_⟩⟩
        have := H.dist_le r; have := hconn.dist_triangle (u := w) (v := y) (w := u₀)
        have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        simp only [SimpleGraph.Walk.length_cons] at hq; omega
    · exact ⟨u₀, fun h ↦ absurd h hw⟩
  choose nextVert hnext using hstep
  refine Finset.card_le_card_of_injOn (fun w ↦ s(w, nextVert w))
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨H.mem_edgeFinset.mpr (hnext w hw).1, w, hw, Sym2.mem_mk_left _ _⟩)
    (fun w1 hw1 w2 hw2 heq ↦ ?_)
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩; · exact h1
  have d1 := (hnext w1 hw1).2; have d2 := (hnext w2 hw2).2
  rw [h2] at d1; rw [← h1] at d2; omega

/-- Every chemical graph satisfies the Hansen edge-realizability conditions. -/
theorem IsChemicalGraph.meetsHansenConditions {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    MeetsHansenConditions (Fintype.card V) G.edgeSet.ncard (edgeCounts G) := by
  classical
  have hn3 : 3 ≤ Fintype.card V := by have := hG.seven_le_card; omega
  have hmax : G.maxDegree ≤ 3 := hG.maxDegree_le_three
  have _ : Nonempty V := hG.connected.nonempty
  let W := {v : V | 2 ≤ G.degree v}
  let H : SimpleGraph W := G.induce W
  have hW_card : Fintype.card W = G.degreeCount 2 + G.degreeCount 3 := by
    rw [Fintype.card_subtype, G.degreeCount_def 2, G.degreeCount_def 3,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (by omega))]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    change 2 ≤ G.degree v ↔ G.degree v = 2 ∨ G.degree v = 3
    have := hG.degree_eq_one_or_two_or_three v; omega
  have hW_pos : 1 ≤ G.degreeCount 2 + G.degreeCount 3 := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have _ : Nonempty W := ⟨⟨v, show 2 ≤ G.degree v by have := hG.two_le_maxDegree; omega⟩⟩
    have := Fintype.card_pos (α := W); omega
  have hH_conn : H.Connected := by
    have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun a b ↦ ?_⟩; obtain ⟨p, hp⟩ := hG.connected.exists_isPath a.1 b.1
    exact ⟨(p.induce W fun z hz ↦ two_le_degree_internal_of_isPath hp a.2 b.2 hz).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hH_edges : #H.edgeFinset =
      (edgeCounts G).x22 + (edgeCounts G).x23 + (edgeCounts G).x33 := by
    let E1 := G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ decide (2 ≤ G.degree u ∧ 2 ≤ G.degree v),
        fun _ _ ↦ by simp [and_comm]⟩ e = true
    let E0 := G.edgeFinset.filter fun e ↦
      ¬ (Sym2.lift ⟨fun u v ↦ decide (2 ≤ G.degree u ∧ 2 ≤ G.degree v),
        fun _ _ ↦ by simp [and_comm]⟩ e = true)
    have hbijH : #H.edgeFinset = #E1 := Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e)
      (fun e he ↦ by induction e using Sym2.ind with | _ a b =>
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (H.mem_edgeFinset.mp he), ?_⟩
        change decide (2 ≤ G.degree a.1 ∧ 2 ≤ G.degree b.1) = true
        exact decide_eq_true ⟨a.2, b.2⟩)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ by
        obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ u v =>
          have h2 : 2 ≤ G.degree u ∧ 2 ≤ G.degree v := of_decide_eq_true he2
          exact ⟨s(⟨u, h2.1⟩, ⟨v, h2.2⟩), H.mem_edgeFinset.mpr (G.mem_edgeFinset.mp heG), rfl⟩)
    have hE0 : #E0 = (edgeCounts G).x12 + (edgeCounts G).x13 := by
      rw [edgeCounts_x12, edgeCounts_x13, edgeTypeCount_eq_card_filter,
        edgeTypeCount_eq_card_filter, ← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [E0, Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨heG, hn2⟩ ↦ ?_, fun h ↦ ?_⟩
        · induction e using Sym2.ind with | _ u v =>
            have hu := hG.degree_eq_one_or_two_or_three u
            have hv := hG.degree_eq_one_or_two_or_three v
            have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
            have h11 : ¬ (G.degree u = 1 ∧ G.degree v = 1) := by
              rw [← ncard_neighborSet_eq_deg, ← ncard_neighborSet_eq_deg]
              exact hG.not_adj_deg_one_one hadj
            have hn2' : ¬ (2 ≤ G.degree u ∧ 2 ≤ G.degree v) := by simpa using hn2
            simp only [Sym2.lift_mk, decide_eq_true_eq]
            rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
              first | exact Or.inl ⟨heG, Or.inl ⟨hu, hv⟩⟩ | exact Or.inl ⟨heG, Or.inr ⟨hu, hv⟩⟩ |
                exact Or.inr ⟨heG, Or.inl ⟨hu, hv⟩⟩ | exact Or.inr ⟨heG, Or.inr ⟨hu, hv⟩⟩ |
                (exfalso; omega)
        · rcases h with ⟨heG, h1⟩ | ⟨heG, h2⟩ <;> refine ⟨heG, ?_⟩ <;>
            induction e using Sym2.ind with | _ u v =>
              simp only [Sym2.lift_mk, decide_eq_true_eq] at *; omega
      · refine Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ ?_
        induction e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2; omega
    have hpart : #E1 + #E0 = #G.edgeFinset := Finset.card_filter_add_card_filter_not _
    have hsum := hG.card_edgeFinset_eq_sum; omega
  have hcond7 : G.degreeCount 2 + G.degreeCount 3 ≤
      (edgeCounts G).x22 + (edgeCounts G).x23 + (edgeCounts G).x33 + 1 := by
    have := hH_conn.card_sub_one_le_card_edgeFinset; omega
  have hex_deg : ∀ d : ℕ, G.degreeCount d ≠ 0 → ∃ u : V, G.degree u = d := fun d hd ↦ by
    by_contra! hall; apply hd
    rw [G.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ ↦ hall x
  have hside : ∀ da db : ℕ, (da = 2 ∧ db = 3) ∨ (da = 3 ∧ db = 2) →
      G.degreeCount da ≠ 0 → G.degreeCount db ≠ 0 →
      G.degreeCount db + edgeTypeCount G da da ≤ #H.edgeFinset := fun da db hdab hna hnb ↦ by
    obtain ⟨u₀, hu₀⟩ := hex_deg da hna
    let Tb : Finset W := Finset.univ.filter fun z : W ↦ G.degree z.1 = db
    have hTb : #Tb = G.degreeCount db := by
      rw [G.degreeCount_def]
      exact Finset.card_bij (fun z _ ↦ z.1)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, show 2 ≤ G.degree x by have := (Finset.mem_filter.mp hx).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    have hle := card_le_incident_edges_of_source hH_conn ⟨u₀, show 2 ≤ G.degree u₀ by omega⟩ Tb
      (by simp [Tb, hu₀]; omega)
    have hcompl : #(H.edgeFinset.filter fun e ↦ ∃ w ∈ Tb, w ∈ e) +
        #(H.edgeFinset.filter fun e ↦ ¬ ∃ w ∈ Tb, w ∈ e) = #H.edgeFinset :=
      Finset.card_filter_add_card_filter_not _
    have hda : edgeTypeCount G da da = #(H.edgeFinset.filter fun e ↦ ¬ ∃ w ∈ Tb, w ∈ e) := by
      rw [edgeTypeCount_eq_card_filter]
      refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)).symm
      · obtain ⟨heH, hnT⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ a b =>
          refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (H.mem_edgeFinset.mp heH), ?_⟩
          have ha : G.degree a.1 = da := by
            have := hG.degree_eq_one_or_two_or_three a.1; have : 2 ≤ G.degree a.1 := a.2
            have : G.degree a.1 ≠ db := fun hb ↦ hnT
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Sym2.mem_mk_left _ _⟩
            omega
          have hb : G.degree b.1 = da := by
            have := hG.degree_eq_one_or_two_or_three b.1; have : 2 ≤ G.degree b.1 := b.2
            have : G.degree b.1 ≠ db := fun hb ↦ hnT
              ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Sym2.mem_mk_right _ _⟩
            omega
          simp [ha, hb]
      · obtain ⟨heG, hed⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ u v =>
          have hd : G.degree u = da ∧ G.degree v = da := by simpa using hed
          refine ⟨s(⟨u, show 2 ≤ G.degree u by omega⟩, ⟨v, show 2 ≤ G.degree v by omega⟩),
            Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr (G.mem_edgeFinset.mp heG), ?_⟩, rfl⟩
          rintro ⟨w, hwT, hwe⟩
          have hwb : G.degree w.1 = db := (Finset.mem_filter.mp hwT).2
          rcases Sym2.mem_iff.mp hwe with hwu | hwv
          · have h' := congrArg (fun z : W ↦ G.degree z.1) hwu; dsimp at h'; omega
          · have h' := congrArg (fun z : W ↦ G.degree z.1) hwv; dsimp at h'; omega
    omega
  refine ⟨G.degreeCount 1, G.degreeCount 2, G.degreeCount 3,
    hG.degreeCount_one_eq, hG.two_mul_degreeCount_two_eq, hG.three_mul_degreeCount_three_eq,
    card_eq_sum_degreeCount hG.connected hn3 hmax, hG.ncard_edgeSet_eq_sum,
    fun _ ↦ by simpa using two_mul_edgeTypeCount_diag_le G 3,
    fun _ ↦ by simpa using two_mul_edgeTypeCount_diag_le G 2,
    fun _ ↦ by simpa using edgeTypeCount_two_three_le G, ?_, ?_, ?_, hcond7⟩
  · simp only [deltaIndicator_eq_min]
    by_cases hn20 : G.degreeCount 2 = 0; · omega
    by_cases hn30 : G.degreeCount 3 = 0; · omega
    obtain ⟨u, hu⟩ := hex_deg 2 hn20; obtain ⟨v, hv⟩ := hex_deg 3 hn30
    obtain ⟨p⟩ := hH_conn ⟨u, show 2 ≤ G.degree u by omega⟩ ⟨v, show 2 ≤ G.degree v by omega⟩
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {z : W | G.degree z.1 = 2} hu (by simp [hv])
    have hd2' : G.degree d.snd.1 = 3 := by
      have := hG.degree_eq_one_or_two_or_three d.snd.1
      have : 2 ≤ G.degree d.snd.1 := d.snd.2
      change ¬ G.degree d.snd.1 = 2 at hd2; omega
    have hx23_pos : 0 < (edgeCounts G).x23 := by
      rw [edgeCounts_x23, edgeTypeCount_def, Set.ncard_pos (Set.toFinite _)]
      exact ⟨s(d.fst.1, d.snd.1), G.mem_edgeSet.mpr d.adj,
        (isEdgeOfDegrees_mk_iff_degree G 2 3 _ _).mpr (Or.inl ⟨hd1, hd2'⟩)⟩
    omega
  · simp only [deltaIndicator_eq_min]
    by_cases hn20 : G.degreeCount 2 = 0; · have := hG.two_mul_degreeCount_two_eq; omega
    by_cases hn30 : G.degreeCount 3 = 0; · omega
    have h23 := hside 2 3 (Or.inl ⟨rfl, rfl⟩) hn20 hn30; rw [← edgeCounts_x22] at h23; omega
  · simp only [deltaIndicator_eq_min]
    by_cases hn30 : G.degreeCount 3 = 0; · have := hG.three_mul_degreeCount_three_eq; omega
    by_cases hn20 : G.degreeCount 2 = 0; · omega
    have h32 := hside 3 2 (Or.inr ⟨rfl, rfl⟩) hn30 hn20; rw [← edgeCounts_x33] at h32; omega

/-- Vertex degrees of `SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem degree_pathGraph_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (SimpleGraph.pathGraph n).degree i = if i.1 = 0 ∨ i.1 = n - 1 then 1 else 2 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
  split_ifs with hi
  · rcases hi with hi0 | hin
    · have hset : (SimpleGraph.pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff, hi0]; omega
      rw [hset, Finset.card_singleton]
    · have hset : (SimpleGraph.pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff, hin]; omega
      rw [hset, Finset.card_singleton]
  · push Not at hi
    have hset : (SimpleGraph.pathGraph n).neighborFinset i =
        {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
      ext j; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hset, Finset.card_pair (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]

/-- Size of `SimpleGraph.pathGraph n` for `1 ≤ n`. -/
theorem ncard_edgeSet_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).edgeSet.ncard = n - 1 := by
  have htree : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have hc := htree.card_edgeFinset
  rw [Fintype.card_fin] at hc; rw [ncard_edgeSet_eq_card_finset]; omega

/-- Edge-type counts of `SimpleGraph.pathGraph n` for `3 ≤ n`. -/
theorem edgeCounts_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeCounts (SimpleGraph.pathGraph n) = ⟨2, 0, n - 3, 0, 0⟩ := by
  have hconn : (SimpleGraph.pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hmax : (SimpleGraph.pathGraph n).maxDegree ≤ 3 :=
    (SimpleGraph.pathGraph n).maxDegree_le_of_forall_degree_le 3 fun i ↦ by
      rw [degree_pathGraph_eq (by omega) i]; split_ifs <;> omega
  have hcF : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hn1 : (SimpleGraph.pathGraph n).degreeCount 1 = 2 := by
    rw [SimpleGraph.degreeCount_def]
    have hset : (Finset.univ.filter fun i : Fin n ↦ (SimpleGraph.pathGraph n).degree i = 1) =
        {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext i; rw [Finset.mem_filter, degree_pathGraph_eq (by omega) i]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
    rw [hset, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hn3 : (SimpleGraph.pathGraph n).degreeCount 3 = 0 := by
    rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [degree_pathGraph_eq (by omega) i]; split_ifs <;> omega
  have := degreeCount_one_eq hconn hcF hmax
  have := three_mul_degreeCount_three_eq hconn hcF hmax
  have hm := ncard_edgeSet_eq_sum hconn hcF fun i ↦ by
    rw [ncard_neighborSet_eq_deg, degree_pathGraph_eq (by omega) i]; split_ifs <;> omega
  rw [ncard_edgeSet_pathGraph (by omega)] at hm
  ext <;> dsimp only <;> omega

/-- For `7 ≤ n`, `SimpleGraph.pathGraph n` is a chemical graph of size `n - 1` with edge counts
`(2, 0, n - 3, 0, 0)`. -/
theorem isChemicalGraph_pathGraph {n : ℕ} (hn : 7 ≤ n) :
    IsChemicalGraph (SimpleGraph.pathGraph n) ∧
      (SimpleGraph.pathGraph n).edgeSet.ncard = n - 1 ∧
      edgeCounts (SimpleGraph.pathGraph n) = ⟨2, 0, n - 3, 0, 0⟩ := by
  refine ⟨?_, ncard_edgeSet_pathGraph (by omega), edgeCounts_pathGraph (by omega)⟩
  rw [isChemicalGraph_iff_nat, Fintype.card_fin, ncard_edgeSet_pathGraph (by omega)]
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by omega), hn, by omega, fun i ↦ ?_⟩
  rw [ncard_neighborSet_eq_deg, degree_pathGraph_eq (by omega) i]; split_ifs <;> omega

/-- Size of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem ncard_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeSet.ncard = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [ncard_edgeSet_eq_card_finset]
  have hsum := (SimpleGraph.cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum; omega

/-- Edge-type counts of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem edgeCounts_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeCounts (SimpleGraph.cycleGraph n) = ⟨0, 0, n, 0, 0⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hconn : (SimpleGraph.cycleGraph (k + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hmax : (SimpleGraph.cycleGraph (k + 3)).maxDegree ≤ 3 :=
    (SimpleGraph.cycleGraph (k + 3)).maxDegree_le_of_forall_degree_le 3 fun i ↦ by
      rw [SimpleGraph.cycleGraph_degree_three_le]; omega
  have hcF : 3 ≤ Fintype.card (Fin (k + 3)) := by simp
  have hn1 : (SimpleGraph.cycleGraph (k + 3)).degreeCount 1 = 0 := by
    rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp [SimpleGraph.cycleGraph_degree_three_le]
  have hn3 : (SimpleGraph.cycleGraph (k + 3)).degreeCount 3 = 0 := by
    rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp [SimpleGraph.cycleGraph_degree_three_le]
  have := degreeCount_one_eq hconn hcF hmax
  have := three_mul_degreeCount_three_eq hconn hcF hmax
  have hm := ncard_edgeSet_eq_sum hconn hcF fun i ↦ by
    rw [ncard_neighborSet_eq_deg, SimpleGraph.cycleGraph_degree_three_le]; omega
  rw [ncard_edgeSet_cycleGraph (by omega)] at hm
  ext <;> dsimp only <;> omega

/-- For `7 ≤ n`, `SimpleGraph.cycleGraph n` is a chemical graph of size `n` with edge counts
`(0, 0, n, 0, 0)`. -/
theorem isChemicalGraph_cycleGraph {n : ℕ} (hn : 7 ≤ n) :
    IsChemicalGraph (SimpleGraph.cycleGraph n) ∧
      (SimpleGraph.cycleGraph n).edgeSet.ncard = n ∧
      edgeCounts (SimpleGraph.cycleGraph n) = ⟨0, 0, n, 0, 0⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine ⟨?_, ncard_edgeSet_cycleGraph (by omega), edgeCounts_cycleGraph (by omega)⟩
  rw [isChemicalGraph_iff_nat, Fintype.card_fin, ncard_edgeSet_cycleGraph (by omega)]
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, hn, by omega, fun i ↦ ?_⟩
  rw [ncard_neighborSet_eq_deg, SimpleGraph.cycleGraph_degree_three_le]; omega

/-- Any chemical tree without vertices of degree `3` is isomorphic to `SimpleGraph.pathGraph n`
and has edge counts `(2, 0, m - 2, 0, 0)`. -/
theorem IsChemicalGraph.nonempty_iso_pathGraph_of_ncard_eq_sub_one_of_degreeCount_three_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsChemicalGraph G)
    (hm : G.edgeSet.ncard = Fintype.card V - 1)
    (hn3 : (edgeCounts G).x13 + (edgeCounts G).x23 + 2 * (edgeCounts G).x33 = 0) :
    Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
      edgeCounts G = ⟨2, 0, G.edgeSet.ncard - 2, 0, 0⟩ := by
  classical
  have hn7 := hG.seven_le_card
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact ⟨hG.connected, by omega⟩
  have hdeg3 : G.degreeCount 3 = 0 := by have := hG.three_mul_degreeCount_three_eq; omega
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    rcases hG.degree_eq_one_or_two_or_three v with h1 | h2 | h3; · omega
    · omega
    · rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdeg3
      exact absurd h3 (hdeg3 (Finset.mem_univ v))
  obtain ⟨iso⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg2
  refine ⟨⟨iso⟩, ?_⟩
  rw [Iso.edgeCounts_eq iso, edgeCounts_pathGraph (by omega)]
  ext <;> first | rfl | (dsimp only; omega)

/-- In every chemical graph, `x_{12} + x_{23}` is even. -/
theorem IsChemicalGraph.even_x12_add_x23 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) : Even ((edgeCounts G).x12 + (edgeCounts G).x23) := by
  classical
  have := hG.two_mul_degreeCount_two_eq
  exact ⟨G.degreeCount 2 - (edgeCounts G).x22, by omega⟩

/-- Every chemical graph not isomorphic to `SimpleGraph.pathGraph n` satisfies `x_{12} ≤ x_{23}`. -/
theorem IsChemicalGraph.x12_le_x23_of_not_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChemicalGraph G)
    (hnot : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    (edgeCounts G).x12 ≤ (edgeCounts G).x23 := by
  classical
  have hn7 := hG.seven_le_card
  by_cases hn3_zero : G.degreeCount 3 = 0
  · have := hG.three_mul_degreeCount_three_eq
    by_cases hx12_zero : (edgeCounts G).x12 = 0; · omega
    have := hG.six_mul_card_eq; have := hG.ncard_edgeSet_eq_sum
    have := hG.card_le_ncard_edgeSet_add_one
    exact absurd (hG.nonempty_iso_pathGraph_of_ncard_eq_sub_one_of_degreeCount_three_eq_zero
      (by omega) (by omega)).1 hnot
  · obtain ⟨w₃, hw₃⟩ : ∃ w₃ : V, G.degree w₃ = 3 := by
      by_contra! hall; apply hn3_zero
      rw [G.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ ↦ hall x
    let S2 := {v : V | G.degree v = 2}
    let H2 : SimpleGraph S2 := G.induce S2
    let b1 : S2 → ℕ := fun v ↦ #(G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 1)
    let b3 : S2 → ℕ := fun v ↦ #(G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 3)
    have hdeg_split : ∀ v : S2, b1 v + H2.degree v + b3 v = 2 := fun v ↦ by
      have hv2 : #(G.neighborFinset v.1) = 2 := (G.card_neighborFinset_eq_degree v.1).trans v.2
      have hb2 : H2.degree v = #(G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 2) := by
        rw [← H2.card_neighborFinset_eq_degree]
        exact Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((H2.mem_neighborFinset _ _).mp hw), w.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, (H2.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1), rfl⟩)
      rw [hb2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (by omega)),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter.mpr (by omega), Finset.disjoint_filter.mpr (by omega)⟩)]
      suffices hset : ((G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 1) ∪
          (G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 2)) ∪
          (G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = 3) = G.neighborFinset v.1 by
        rw [hset, hv2]
      ext u; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ by rcases h with (⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩ <;> exact hu, fun hu ↦ ?_⟩
      rcases hG.degree_eq_one_or_two_or_three u with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · exact Or.inl (Or.inr ⟨hu, h2⟩)
      · exact Or.inr ⟨hu, h3⟩
    have hx_eq : ∀ d : ℕ, d ≠ 2 → edgeTypeCount G d 2 =
        ∑ v : S2, #(G.neighborFinset v.1 |>.filter fun u ↦ G.degree u = d) := fun d hd2 ↦ by
      rw [edgeTypeCount_eq_card_filter, ← Finset.card_sigma]
      refine (Finset.card_bij (fun p _ ↦ s(p.2, p.1.1)) (fun p hp ↦ ?_)
        (fun p1 hp1 p2 _ h ↦ ?_) (fun e he ↦ ?_)).symm
      · obtain ⟨hadj, hud⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
        have hv2 : G.degree p.1.1 = 2 := p.1.2
        exact Finset.mem_filter.mpr
          ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hadj).symm, by simp [hud, hv2]⟩
      · have hu1d : G.degree p1.2 = d := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2
        have hv2d : G.degree p2.1.1 = 2 := p2.1.2
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext (Subtype.ext h2) (heq_of_eq h1)
        · rw [h1] at hu1d; exact absurd (hu1d.symm.trans hv2d) hd2
      · obtain ⟨heG, hed⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with | _ x y =>
          have hadj := G.mem_edgeFinset.mp heG
          rcases (by simpa using hed : (G.degree x = d ∧ G.degree y = 2) ∨
              (G.degree x = 2 ∧ G.degree y = d)) with ⟨dx, dy⟩ | ⟨dx, dy⟩
          · exact ⟨⟨⟨y, dy⟩, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, dx⟩⟩, rfl⟩
          · exact ⟨⟨⟨x, dx⟩, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, dy⟩⟩, Sym2.eq_swap⟩
    have hcomp_le : ∀ C : H2.ConnectedComponent,
        ∑ v ∈ Finset.univ.filter (fun v : S2 ↦ H2.connectedComponentMk v = C), b1 v ≤
        ∑ v ∈ Finset.univ.filter (fun v : S2 ↦ H2.connectedComponentMk v = C), b3 v := fun C ↦ by
      let FC := Finset.univ.filter fun v : S2 ↦ H2.connectedComponentMk v = C
      have hFC_card : #FC = Fintype.card C := by
        rw [← Finset.card_univ]
        exact (Finset.card_bij (fun (z : C) _ ↦ z.1)
          (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)).symm
      have hdegC : ∀ z : C, C.toSimpleGraph.degree z = H2.degree z.1 := fun z ↦ by
        rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← H2.card_neighborFinset_eq_degree]
        exact Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ (H2.mem_neighborFinset _ _).mpr
            ((C.toSimpleGraph.mem_neighborFinset _ _).mp hy)) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, C.mem_supp_of_adj_mem_supp z.2 ((H2.mem_neighborFinset _ _).mp hw)⟩,
            (C.toSimpleGraph.mem_neighborFinset _ _).mpr ((H2.mem_neighborFinset _ _).mp hw), rfl⟩)
      have hsum_deg : ∑ v ∈ FC, H2.degree v = 2 * #C.toSimpleGraph.edgeFinset := by
        rw [← C.toSimpleGraph.sum_degrees_eq_twice_card_edges]
        exact (Finset.sum_bij (fun z (_ : z ∈ (Finset.univ : Finset C)) ↦ z.1)
          (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun z _ ↦ hdegC z)).symm
      have hsum_split : (∑ v ∈ FC, b1 v) + (∑ v ∈ FC, H2.degree v) + (∑ v ∈ FC, b3 v) =
          2 * #FC := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl (fun v _ ↦ hdeg_split v), Finset.sum_const, smul_eq_mul, mul_comm]
      have hconnC : Fintype.card C ≤ #C.toSimpleGraph.edgeFinset + 1 := by
        have := C.connected_toSimpleGraph.card_sub_one_le_card_edgeFinset; omega
      have hFC_pos : 1 ≤ Fintype.card C := by
        have _ : Nonempty C := C.connected_toSimpleGraph.nonempty; exact Fintype.card_pos
      have hb3_pos : 1 ≤ ∑ v ∈ FC, b3 v := by
        obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
        let A : Set V := {x : V | (∃ z : S2, z ∈ C ∧ z.1 = x) ∨
          (G.degree x = 1 ∧ ∃ z : S2, z ∈ C ∧ G.Adj x z.1)}
        have hw₃A : w₃ ∉ A := by
          rintro (⟨z, _, rfl⟩ | ⟨h1, _⟩); · have : G.degree z.1 = 2 := z.2; omega
          omega
        obtain ⟨p⟩ := hG.connected z₀.1 w₃
        obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart A (Or.inl ⟨z₀, hz₀, rfl⟩) hw₃A
        rcases hd1 with ⟨z, hzC, hzx⟩ | ⟨hdeg1, z, hzC, hadjxz⟩
        · have hadjz : G.Adj z.1 d.snd := hzx ▸ d.adj
          have hd2_deg : G.degree d.snd = 3 := by
            rcases hG.degree_eq_one_or_two_or_three d.snd with h1 | h2 | h3
            · exact False.elim (hd2 (Or.inr ⟨h1, z, hzC, hadjz.symm⟩))
            · exact False.elim (hd2 (Or.inl
                ⟨⟨d.snd, h2⟩, C.mem_supp_of_adj_mem_supp hzC hadjz, rfl⟩))
            · exact h3
          have hpos_z : 1 ≤ b3 z := Finset.card_pos.mpr ⟨d.snd, Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hadjz, hd2_deg⟩⟩
          exact hpos_z.trans (Finset.single_le_sum (f := b3) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC⟩))
        · exfalso
          have hmem : d.snd = z.1 := by
            by_contra hyz
            have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨(G.mem_neighborFinset _ _).mpr d.adj,
               Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hadjxz)⟩)
            rw [Finset.card_pair hyz, G.card_neighborFinset_eq_degree, hdeg1] at hc; omega
          exact hd2 (Or.inl ⟨z, hzC, hmem.symm⟩)
      change ∑ v ∈ FC, b1 v ≤ ∑ v ∈ FC, b3 v; omega
    rw [edgeCounts_x12, edgeCounts_x23, edgeTypeCount_comm G 2 3,
      hx_eq 1 (by omega), hx_eq 3 (by omega)]
    change ∑ v : S2, b1 v ≤ ∑ v : S2, b3 v
    rw [← Finset.sum_fiberwise_of_maps_to (g := H2.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (g := H2.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_le_sum fun C _ ↦ hcomp_le C


end Papers.arxiv_2501_02246
