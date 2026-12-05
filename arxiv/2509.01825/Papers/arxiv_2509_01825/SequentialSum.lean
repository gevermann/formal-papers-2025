module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequence Invariants and Sequential Join Bipartite Graphs

This module formalizes the sequence invariants `f(X)` and `g(X)`, the lexicographic "beats"
order on finite sequences of nonnegative integers, and the sequential join construction
`G(X) = \overline{K}_{n_0} + \overline{K}_{n_1} + \cdots + \overline{K}_{n_d}` from Sections 2
and 3 of Mafunda (`arXiv:2509.01825`).

## Main declarations

- `Papers.arxiv_2509_01825.seqF`, `Papers.arxiv_2509_01825.seqG`: consecutive-product sum
  `\sum_{i=0}^{d-1} n_i n_{i+1}` and weighted sum `\sum_{i=0}^d i n_i`.
- `Papers.arxiv_2509_01825.SeqBeats`: lexicographic order comparing `(seqF X, seqG X)`.
- `Papers.arxiv_2509_01825.SeqGraph`: the sequential join bipartite graph `G(X)`.
- `Papers.arxiv_2509_01825.isBipartite_seqGraph`,
  `Papers.arxiv_2509_01825.card_edgeFinset_seqGraph`,
  `Papers.arxiv_2509_01825.diam_seqGraph`,
  `Papers.arxiv_2509_01825.isVertexConnected_seqGraph`,
  `Papers.arxiv_2509_01825.isEdgeConnected_seqGraph`: structural invariants of `G(X)`.

## Source correspondence

- Section 2: `seqF`, `seqG`, `SeqBeats`, sequential sum of empty graphs.
- Section 3: `SeqGraph` (`G(X)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Finite Sequence Invariants and Lexicographic Order -/

/-- The consecutive-product sum `f(X) = \sum_{i=0}^{d-1} n_i n_{i+1}` of a finite sequence
`X = (n_0, \dots, n_d)`. -/
def seqF {d : ℕ} (X : Fin (d + 1) → ℕ) : ℕ :=
  ∑ i : Fin d, X i.castSucc * X i.succ

lemma seqF_def {d : ℕ} (X : Fin (d + 1) → ℕ) :
    seqF X = ∑ i : Fin d, X i.castSucc * X i.succ := rfl

/-- The distance-weighted sum `g(X) = \sum_{i=0}^d i n_i` of a finite sequence
`X = (n_0, \dots, n_d)`. -/
def seqG {d : ℕ} (X : Fin (d + 1) → ℕ) : ℕ :=
  ∑ i : Fin (d + 1), i.val * X i

lemma seqG_def {d : ℕ} (X : Fin (d + 1) → ℕ) :
    seqG X = ∑ i : Fin (d + 1), i.val * X i := rfl

/-- Out-of-bounds-padded predecessor entry `n_{i-1}` (with `n_{-1} = 0`). -/
def seqPrev {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℕ :=
  if h : 0 < i.val then X ⟨i.val - 1, by omega⟩ else 0

lemma seqPrev_def {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    seqPrev X i = if h : 0 < i.val then X ⟨i.val - 1, by omega⟩ else 0 :=
  rfl

@[simp]
lemma seqPrev_zero {d : ℕ} (X : Fin (d + 1) → ℕ) : seqPrev X 0 = 0 := by
  simp [seqPrev]

lemma seqPrev_of_pos {d : ℕ} (X : Fin (d + 1) → ℕ) {i : Fin (d + 1)} (hi : 0 < i.val) :
    seqPrev X i = X ⟨i.val - 1, by omega⟩ := by
  simp [seqPrev, hi]

@[simp]
lemma seqPrev_succ {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin d) :
    seqPrev X i.succ = X i.castSucc := by
  simp [seqPrev]
  rfl

/-- Out-of-bounds-padded successor entry `n_{i+1}` (with `n_{d+1} = 0`). -/
def seqNext {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℕ :=
  if h : i.val + 1 < d + 1 then X ⟨i.val + 1, h⟩ else 0

lemma seqNext_def {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    seqNext X i = if h : i.val + 1 < d + 1 then X ⟨i.val + 1, h⟩ else 0 :=
  rfl

lemma seqNext_of_lt {d : ℕ} (X : Fin (d + 1) → ℕ) {i : Fin (d + 1)} (hi : i.val + 1 < d + 1) :
    seqNext X i = X ⟨i.val + 1, hi⟩ := by
  simp [seqNext, hi]

@[simp]
lemma seqNext_last {d : ℕ} (X : Fin (d + 1) → ℕ) : seqNext X (Fin.last d) = 0 := by
  simp [seqNext]

@[simp]
lemma seqNext_castSucc {d : ℕ} (X : Fin (d + 1) → ℕ) (i : Fin d) :
    seqNext X i.castSucc = X i.succ := by
  simp [seqNext]
  rfl

/-- `SeqBeats Xstar X` holds when `Xstar` beats `X` in the lexicographic order on
`(seqF, seqG)`, i.e. `f(Xstar) > f(X)` or (`f(Xstar) = f(X)` and `g(Xstar) > g(X)`). -/
def SeqBeats {d : ℕ} (Xstar X : Fin (d + 1) → ℕ) : Prop :=
  seqF X < seqF Xstar ∨ (seqF X = seqF Xstar ∧ seqG X < seqG Xstar)

lemma seqBeats_iff {d : ℕ} (Xstar X : Fin (d + 1) → ℕ) :
    SeqBeats Xstar X ↔ seqF X < seqF Xstar ∨ (seqF X = seqF Xstar ∧ seqG X < seqG Xstar) :=
  Iff.rfl

theorem seqBeats_irrefl {d : ℕ} (X : Fin (d + 1) → ℕ) : ¬ SeqBeats X X := by
  simp [SeqBeats]

theorem seqBeats_trans {d : ℕ} {X Y Z : Fin (d + 1) → ℕ}
    (hXY : SeqBeats X Y) (hYZ : SeqBeats Y Z) : SeqBeats X Z := by
  rcases hXY with hf1 | ⟨hf1, hg1⟩ <;> rcases hYZ with hf2 | ⟨hf2, hg2⟩
  · exact Or.inl (lt_trans hf2 hf1)
  · exact Or.inl (hf2 ▸ hf1)
  · exact Or.inl (hf1 ▸ hf2)
  · exact Or.inr ⟨hf2.trans hf1, lt_trans hg2 hg1⟩

/-- Combined integer potential `f(X) \cdot (d \cdot n + 1) + g(X)` strictly monotone under
`SeqBeats` on sequences summing to `n`. -/
def seqPotential {d : ℕ} (n : ℕ) (X : Fin (d + 1) → ℕ) : ℕ :=
  seqF X * (d * n + 1) + seqG X

lemma seqPotential_def {d : ℕ} (n : ℕ) (X : Fin (d + 1) → ℕ) :
    seqPotential n X = seqF X * (d * n + 1) + seqG X := rfl

lemma sum_fin_cast_eq {d d' : ℕ} (hd : d' = d) (X : Fin d' → ℕ) :
    ∑ i : Fin d, X ⟨i.val, by omega⟩ = ∑ i : Fin d', X i := by
  subst hd
  rfl

lemma seqF_fin_cast_eq {d d' : ℕ} (hd : d' = d) (X : Fin (d' + 1) → ℕ) :
    seqF (fun i : Fin (d + 1) ↦ X ⟨i.val, by omega⟩) = seqF X := by
  subst hd
  rfl

lemma seqG_le_mul_sum {d : ℕ} (X : Fin (d + 1) → ℕ) :
    seqG X ≤ d * ∑ i : Fin (d + 1), X i := by
  calc
    seqG X = ∑ i : Fin (d + 1), i.val * X i := rfl
    _ ≤ ∑ i : Fin (d + 1), d * X i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
    _ = d * ∑ i : Fin (d + 1), X i := (Finset.mul_sum _ _ _).symm

theorem seqPotential_lt_of_seqBeats {d n : ℕ} {Xstar X : Fin (d + 1) → ℕ}
    (hsum : ∑ i : Fin (d + 1), X i = n) (hbeat : SeqBeats Xstar X) :
    seqPotential n X < seqPotential n Xstar := by
  have hg : seqG X < d * n + 1 :=
    Nat.lt_succ_of_le ((seqG_le_mul_sum X).trans_eq (by rw [hsum]))
  rcases hbeat with hf | ⟨hf, hg'⟩
  · unfold seqPotential
    have hmul : (seqF X + 1) * (d * n + 1) ≤ seqF Xstar * (d * n + 1) :=
      Nat.mul_le_mul_right _ hf
    linarith
  · unfold seqPotential
    rw [hf]
    exact Nat.add_lt_add_left hg' _

/-! ### Sequential Join Graph `G(X)` -/

/-- Vertex type of the sequential join `G(X) = \overline{K}_{n_0} + \cdots + \overline{K}_{n_d}`. -/
abbrev SeqVert {d : ℕ} (X : Fin (d + 1) → ℕ) : Type :=
  Σ i : Fin (d + 1), Fin (X i)

/-- The sequential join graph `G(X) = \overline{K}_{n_0} + \overline{K}_{n_1} + \cdots +
\overline{K}_{n_d}`, joining all vertices of layer `i` to all vertices of layer `i + 1`. -/
def SeqGraph {d : ℕ} (X : Fin (d + 1) → ℕ) : SimpleGraph (SeqVert X) where
  Adj u v := u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩

@[simp]
lemma seqGraph_adj {d : ℕ} (X : Fin (d + 1) → ℕ) (u v : SeqVert X) :
    (SeqGraph X).Adj u v ↔ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val :=
  Iff.rfl

instance instDecidableRelSeqGraphAdj {d : ℕ} (X : Fin (d + 1) → ℕ) :
    DecidableRel (SeqGraph X).Adj :=
  fun u v ↦ decidable_of_iff (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
    (seqGraph_adj X u v).symm

/-- `G(X)` is bipartite via layer-parity 2-coloring. -/
theorem isBipartite_seqGraph {d : ℕ} (X : Fin (d + 1) → ℕ) :
    (SeqGraph X).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ (⟨u.1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro u v huv
  simp only [seqGraph_adj] at huv
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- The order of `G(X)` is `\sum_{i=0}^d X(i)`. -/
theorem card_seqVert {d : ℕ} (X : Fin (d + 1) → ℕ) :
    Fintype.card (SeqVert X) = ∑ i : Fin (d + 1), X i := by
  simp [SeqVert]

/-- The size (number of edges) of `G(X)` equals `seqF X`. -/
theorem card_edgeFinset_seqGraph {d : ℕ} (X : Fin (d + 1) → ℕ)
    [DecidableRel (SeqGraph X).Adj] :
    #(SeqGraph X).edgeFinset = seqF X := by
  classical
  have hbij : #(Finset.univ : Finset (Σ i : Fin d, Fin (X i.castSucc) × Fin (X i.succ))) =
      #(SeqGraph X).edgeFinset := by
    refine Finset.card_bij
      (fun p _ ↦ (s(⟨p.1.castSucc, p.2.1⟩, ⟨p.1.succ, p.2.2⟩) : Sym2 (SeqVert X)))
      ?_ ?_ ?_
    · intro p _
      rw [mem_edgeFinset]
      simp
    · rintro ⟨i, a, b⟩ _ ⟨j, a', b'⟩ _ hpq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : i = j := Fin.ext (congrArg (fun z : SeqVert X ↦ z.1.val) h1)
        subst hij
        have ha : a = a' := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        have hb : b = b' := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        subst ha hb
        rfl
      · have hv1 := congrArg (fun z : SeqVert X ↦ z.1.val) h1
        have hv2 := congrArg (fun z : SeqVert X ↦ z.1.val) h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
        omega
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, seqGraph_adj] at he
        rcases he with h | h
        · have hu : u.1.val < d := by have := v.1.isLt; omega
          let i : Fin d := ⟨u.1.val, hu⟩
          rcases v with ⟨vi, vb⟩
          have hv1 : vi = i.succ := Fin.ext (by simp [i, h])
          subst hv1
          exact ⟨⟨i, (u.2, vb)⟩, Finset.mem_univ _, rfl⟩
        · have hv : v.1.val < d := by have := u.1.isLt; omega
          let i : Fin d := ⟨v.1.val, hv⟩
          rcases u with ⟨ui, ub⟩
          have hu1 : ui = i.succ := Fin.ext (by simp [i, h])
          subst hu1
          refine ⟨⟨i, (v.2, ub)⟩, Finset.mem_univ _, ?_⟩
          exact Sym2.eq_swap
  rw [← hbij, Finset.card_univ, Fintype.card_sigma]
  simp [seqF]

/-! ### Distances, Eccentricity, and Diameter of `G(X)` -/

private lemma seqGraph_layer_diff_le_walk_length {d : ℕ} {X : Fin (d + 1) → ℕ}
    {u v : SeqVert X} (p : (SeqGraph X).Walk u v) :
    Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj _ ih =>
    simp only [seqGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_seqGraph_of_lt {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hpos : ∀ i : Fin (d + 1), 0 < X i) :
    ∀ (k : ℕ) (u v : SeqVert X), u.1.val < v.1.val → u.1.val + k = v.1.val →
      ∃ p : (SeqGraph X).Walk u v, p.length = k
  | 0, u, v, hlt, h => by
    exfalso
    omega
  | 1, u, v, _, h => by
    refine ⟨Walk.cons (Or.inl h) Walk.nil, rfl⟩
  | k + 2, u, ⟨⟨vv, vlt⟩, vb⟩, hlt, h => by
    dsimp only at h hlt
    let w : SeqVert X := ⟨⟨u.1.val + 1, by omega⟩, ⟨0, hpos _⟩⟩
    obtain ⟨q, hq⟩ := exists_walk_seqGraph_of_lt hpos (k + 1) w ⟨⟨vv, vlt⟩, vb⟩
      (by simp only [w]; omega) (by simp only [w]; omega)
    refine ⟨Walk.cons (by simp [w]) q, ?_⟩
    simp [hq]

theorem edist_seqGraph_of_ne_layer {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hpos : ∀ i : Fin (d + 1), 0 < X i) {u v : SeqVert X} (hne : u.1 ≠ v.1) :
    (SeqGraph X).edist u v = Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) := by
  apply le_antisymm
  · by_cases hlt : u.1.val < v.1.val
    · obtain ⟨p, hp⟩ :=
        exists_walk_seqGraph_of_lt hpos (v.1.val - u.1.val) u v hlt (by omega)
      calc
        (SeqGraph X).edist u v ≤ p.length := edist_le p
        _ = (v.1.val - u.1.val : ℕ) := by rw [hp]
        _ = Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) := by congr 1; omega
    · have hgt : v.1.val < u.1.val := by
        have : u.1.val ≠ v.1.val := Fin.val_ne_of_ne hne
        omega
      obtain ⟨p, hp⟩ :=
        exists_walk_seqGraph_of_lt hpos (u.1.val - v.1.val) v u hgt (by omega)
      calc
        (SeqGraph X).edist u v = (SeqGraph X).edist v u := edist_comm
        _ ≤ p.length := edist_le p
        _ = (u.1.val - v.1.val : ℕ) := by rw [hp]
        _ = Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) := by congr 1; omega
  · refine le_iInf fun p ↦ ?_
    exact Nat.cast_le.mpr (seqGraph_layer_diff_le_walk_length p)

theorem edist_seqGraph_same_layer_of_ne {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i) {u v : SeqVert X}
    (hlayer : u.1 = v.1) (hne : u ≠ v) :
    (SeqGraph X).edist u v = 2 := by
  apply le_antisymm
  · by_cases h0 : u.1.val = 0
    · let w : SeqVert X := ⟨⟨1, by omega⟩, ⟨0, hpos _⟩⟩
      have huw : (SeqGraph X).Adj u w := Or.inl (by dsimp [w]; omega)
      have hwv : (SeqGraph X).Adj w v := Or.inr (by dsimp [w]; omega)
      exact (edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by simp)
    · let w : SeqVert X := ⟨⟨u.1.val - 1, by omega⟩, ⟨0, hpos _⟩⟩
      have huw : (SeqGraph X).Adj u w := Or.inr (by dsimp [w]; omega)
      have hwv : (SeqGraph X).Adj w v := Or.inl (by dsimp [w]; omega)
      exact (edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by simp)
  · refine le_iInf fun p ↦ ?_
    match p with
    | Walk.nil => exact absurd rfl hne
    | Walk.cons hadj Walk.nil =>
      simp only [seqGraph_adj] at hadj
      omega
    | Walk.cons _ (Walk.cons _ q) =>
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      norm_cast
      omega

theorem connected_seqGraph {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i) :
    (SeqGraph X).Connected := by
  have : Nonempty (SeqVert X) := ⟨⟨0, ⟨0, hpos 0⟩⟩⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, ⟨0, hpos 0⟩⟩, fun v ↦ ?_⟩
  rw [← edist_ne_top_iff_reachable]
  by_cases hlayer : (0 : Fin (d + 1)) = v.1
  · by_cases heq : (⟨0, ⟨0, hpos 0⟩⟩ : SeqVert X) = v
    · simp [heq]
    · rw [edist_seqGraph_same_layer_of_ne hd hpos hlayer heq]
      exact ENat.natCast_ne_top 2
  · rw [edist_seqGraph_of_ne_layer hpos hlayer]
    exact ENat.natCast_ne_top _

theorem eccent_seqGraph_layer_zero {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 2 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i) (a : Fin (X 0)) :
    (SeqGraph X).eccent ⟨0, a⟩ = d := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    by_cases hlayer : (0 : Fin (d + 1)) = v.1
    · by_cases heq : (⟨0, a⟩ : SeqVert X) = v
      · simp [heq]
      · rw [edist_seqGraph_same_layer_of_ne (by omega) hpos hlayer heq]
        exact Nat.cast_le.mpr hd
    · rw [edist_seqGraph_of_ne_layer hpos hlayer]
      exact Nat.cast_le.mpr (by simp; omega)
  · let w : SeqVert X := ⟨Fin.last d, ⟨0, hpos _⟩⟩
    have hne : (0 : Fin (d + 1)) ≠ w.1 := by
      intro h
      have := congrArg Fin.val h
      simp [w] at this
      omega
    calc
      (d : ℕ∞) = (SeqGraph X).edist ⟨0, a⟩ w := by
        rw [edist_seqGraph_of_ne_layer hpos hne]
        simp [w]
      _ ≤ (SeqGraph X).eccent ⟨0, a⟩ := edist_le_eccent

theorem ediam_seqGraph {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 2 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i) :
    (SeqGraph X).ediam = d := by
  apply le_antisymm
  · rw [ediam_le_iff]
    intro u v
    by_cases hlayer : u.1 = v.1
    · by_cases heq : u = v
      · simp [heq]
      · rw [edist_seqGraph_same_layer_of_ne (by omega) hpos hlayer heq]
        exact Nat.cast_le.mpr hd
    · rw [edist_seqGraph_of_ne_layer hpos hlayer]
      exact Nat.cast_le.mpr (by omega)
  · calc
      (d : ℕ∞) = (SeqGraph X).eccent ⟨0, ⟨0, hpos 0⟩⟩ :=
        (eccent_seqGraph_layer_zero hd hpos _).symm
      _ ≤ (SeqGraph X).ediam := eccent_le_ediam

theorem diam_seqGraph {d : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 2 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i) :
    (SeqGraph X).diam = d := by
  simp [SimpleGraph.diam, ediam_seqGraph hd hpos]

/-! ### Vertex Connectivity and Edge Connectivity of `G(X)` -/

/-- `G(X)` is `κ`-vertex-connected whenever `d ≥ 3`, `X` is positive,
and every interior layer has size at least `κ`. -/
theorem isVertexConnected_seqGraph {d κ : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 3 ≤ d) (hpos : ∀ i : Fin (d + 1), 0 < X i)
    (hint : ∀ i : Fin (d + 1), 0 < i.val → i.val < d → κ ≤ X i) :
    (SeqGraph X).IsVertexConnected κ := by
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · have hsum : κ + 1 ≤ ∑ i : Fin (d + 1), X i := by
      let i1 : Fin (d + 1) := ⟨1, by omega⟩
      have hne : (0 : Fin (d + 1)) ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        simp [i1] at this
      have hsub : ({0, i1} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
      calc
        κ + 1 ≤ X i1 + X 0 :=
          Nat.add_le_add (hint i1 (by simp [i1]) (by simp [i1]; omega)) (hpos 0)
        _ = ∑ i ∈ ({0, i1} : Finset (Fin (d + 1))), X i := by
          rw [Finset.sum_pair hne, add_comm]
        _ ≤ ∑ i : Fin (d + 1), X i := Finset.sum_le_sum_of_subset hsub
    rw [ENat.card_eq_coe_fintype_card, card_seqVert]
    exact_mod_cast hsum
  · intro S hS
    have hfin : S.Finite := Set.toFinite S
    have hncard : S.ncard < κ := by
      have hcoe : (S.ncard : ℕ∞) < (κ : ℕ∞) := by
        rwa [hfin.cast_ncard_eq]
      exact Nat.cast_lt.mp hcoe
    have hex_layer : ∀ i : Fin (d + 1), 0 < i.val → i.val < d →
        ∃ w : SeqVert X, w.1 = i ∧ w ∉ S := by
      intro i hi0 hid
      let layerFin : Finset (SeqVert X) := Finset.univ.filter (fun w : SeqVert X ↦ w.1 = i)
      have hbij : #(Finset.univ : Finset (Fin (X i))) = #layerFin := by
        refine Finset.card_bij (fun (a : Fin (X i)) _ ↦ (⟨i, a⟩ : SeqVert X)) ?_ ?_ ?_
        · intro a _
          simp [layerFin]
        · intro a _ b _ h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        · intro w hw
          simp only [layerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases w with ⟨wi, wb⟩
          subst hw
          exact ⟨wb, Finset.mem_univ _, rfl⟩
      have hlayer_card : #layerFin = X i := by
        rw [← hbij, Finset.card_univ, Fintype.card_fin]
      by_contra hall
      push Not at hall
      have hsub : (layerFin : Set (SeqVert X)) ⊆ S := by
        intro w hw
        simp only [Finset.mem_coe, layerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hall w hw
      have hle : #layerFin ≤ S.ncard := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
      have hki := hint i hi0 hid
      omega
    choose spine hspine_layer hspine_notMem using hex_layer
    let spineVal : (k : ℕ) → 0 < k → k < d → ↥Sᶜ := fun k hk0 hkd ↦
      ⟨spine ⟨k, Nat.lt_succ_of_lt hkd⟩ hk0 hkd, hspine_notMem ⟨k, Nat.lt_succ_of_lt hkd⟩ hk0 hkd⟩
    have spineVal_val : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
        (spineVal k hk0 hkd).1.1.val = k := fun k hk0 hkd ↦
      congrArg Fin.val (hspine_layer ⟨k, Nat.lt_succ_of_lt hkd⟩ hk0 hkd)
    let base : ↥Sᶜ := spineVal 1 (by omega) (by omega)
    have hreach_spine : ∀ (k : ℕ) (hk0 : 1 ≤ k) (hkd : k < d),
        ((SeqGraph X).induce Sᶜ).Reachable base (spineVal k (by omega) hkd) := by
      intro k hk0 hkd
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm
          exact Reachable.refl _
        · have ih' := ih (by omega) (by omega)
          refine ih'.trans (Adj.reachable ?_)
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, seqGraph_adj]
          left
          rw [spineVal_val, spineVal_val]
    intro u v
    have hreach_base : ∀ z : ↥Sᶜ, ((SeqGraph X).induce Sᶜ).Reachable base z := by
      intro z
      rcases z with ⟨⟨⟨zv, zlt⟩, zb⟩, hzS⟩
      by_cases hz0 : zv = 0
      · refine (Adj.reachable ?_).symm
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, seqGraph_adj]
        left
        rw [spineVal_val]
        omega
      · by_cases hzd : zv = d
        · refine (hreach_spine (d - 1) (by omega) (by omega)).trans (Adj.reachable ?_)
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, seqGraph_adj]
          left
          rw [spineVal_val]
          omega
        · by_cases hz1 : zv = 1
          · refine (hreach_spine 2 (by omega) (by omega)).trans (Adj.reachable ?_)
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, seqGraph_adj]
            right
            rw [spineVal_val]
            omega
          · have hzlt : zv < d + 1 := zlt
            refine (hreach_spine (zv - 1) (by omega) (by omega)).trans (Adj.reachable ?_)
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, seqGraph_adj]
            left
            rw [spineVal_val]
            omega
    exact (hreach_base u).symm.trans (hreach_base v)

/-- `G(X)` is `λ`-edge-connected whenever `X` is positive and satisfies the cut bounds `(B4)` and
`(B5)` of Proposition 4.4. -/
theorem isEdgeConnected_seqGraph {d lam : ℕ} {X : Fin (d + 1) → ℕ}
    (hpos : ∀ i : Fin (d + 1), 0 < X i)
    (hB4 : ∀ i : Fin d, lam ≤ X i.castSucc * X i.succ)
    (hB5 : ∀ i : Fin (d + 1), lam ≤ seqPrev X i + seqNext X i) :
    (SeqGraph X).IsEdgeConnected lam := by
  classical
  intro u v F hF
  have hfin : F.Finite := Set.toFinite F
  have hncard : F.ncard < lam := by
    have hcoe : (F.ncard : ℕ∞) < (lam : ℕ∞) := by
      rwa [hfin.cast_ncard_eq]
    exact Nat.cast_lt.mp hcoe
  let G' := (SeqGraph X).deleteEdges F
  have hsame_layer : ∀ {x y : SeqVert X}, x.1 = y.1 → G'.Reachable x y := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq
      exact Reachable.refl _
    · let i := x.1
      let N : Finset (SeqVert X) :=
        Finset.univ.filter (fun z : SeqVert X ↦ z.1.val + 1 = i.val ∨ i.val + 1 = z.1.val)
      have hN_card : lam ≤ #N := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun z : SeqVert X ↦ z.1.val + 1 = i.val))
            (Finset.univ.filter (fun z : SeqVert X ↦ i.val + 1 = z.1.val)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
          omega
        have hunion : N =
            Finset.univ.filter (fun z : SeqVert X ↦ z.1.val + 1 = i.val) ∪
            Finset.univ.filter (fun z : SeqVert X ↦ i.val + 1 = z.1.val) := by
          ext z
          simp [N]
        have hprev : seqPrev X i =
            #(Finset.univ.filter (fun z : SeqVert X ↦ z.1.val + 1 = i.val)) := by
          unfold seqPrev
          split_ifs with hi0
          · have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val - 1, by omega⟩))) =
                #(Finset.univ.filter (fun z : SeqVert X ↦ z.1.val + 1 = i.val)) := by
              refine Finset.card_bij
                (fun (a : Fin (X ⟨i.val - 1, by omega⟩)) _ ↦
                  (⟨⟨i.val - 1, by omega⟩, a⟩ : SeqVert X))
                ?_ ?_ ?_
              · intro a _
                simp
                omega
              · intro a _ b _ h
                exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
              · intro z hz
                rcases z with ⟨zi, zb⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val - 1,
                    Nat.lt_trans (Nat.sub_lt hi0 Nat.one_pos) i.isLt⟩) :=
                  ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
                exact ⟨zb, Finset.mem_univ _, rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          · symm
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z _
            omega
        have hnext : seqNext X i =
            #(Finset.univ.filter (fun z : SeqVert X ↦ i.val + 1 = z.1.val)) := by
          unfold seqNext
          split_ifs with hid
          · have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val + 1, hid⟩))) =
                #(Finset.univ.filter (fun z : SeqVert X ↦ i.val + 1 = z.1.val)) := by
              refine Finset.card_bij
                (fun (a : Fin (X ⟨i.val + 1, hid⟩)) _ ↦ (⟨⟨i.val + 1, hid⟩, a⟩ : SeqVert X))
                ?_ ?_ ?_
              · intro a _
                simp
              · intro a _ b _ h
                exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
              · intro z hz
                rcases z with ⟨zi, zb⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val + 1, hid⟩) :=
                  ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
                exact ⟨zb, Finset.mem_univ _, rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          · symm
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z _
            omega
        rw [hunion, Finset.card_union_of_disjoint hdisj, ← hprev, ← hnext]
        exact hB5 i
      by_contra hnot
      have hbad : ∀ z ∈ N, s(x, z) ∈ F ∨ s(y, z) ∈ F := by
        intro z hz
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hxz : (SeqGraph X).Adj x z := hz.symm
        have hyz : (SeqGraph X).Adj y z := by
          rw [seqGraph_adj, ← hxy]
          exact hz.symm
        by_cases h1 : s(x, z) ∈ F
        · exact Or.inl h1
        · right
          by_contra h2
          have hadj1 : G'.Adj x z := by
            rw [deleteEdges_adj]
            exact ⟨hxz, h1⟩
          have hadj2 : G'.Adj z y := by
            rw [deleteEdges_adj, Sym2.eq_swap]
            exact ⟨hyz.symm, h2⟩
          exact hnot ((Adj.reachable hadj1).trans (Adj.reachable hadj2))
      let phi : SeqVert X → Sym2 (SeqVert X) :=
        fun z ↦ if s(x, z) ∈ F then s(x, z) else s(y, z)
      have hinj : Set.InjOn phi (N : Set (SeqVert X)) := by
        intro z₁ hz₁ z₂ hz₂ hp
        simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        have hzx₁ : z₁ ≠ x := fun h ↦ by subst h; omega
        have hzy₁ : z₁ ≠ y := fun h ↦ by subst h; rw [← hxy] at hz₁; omega
        have hzx₂ : z₂ ≠ x := fun h ↦ by subst h; omega
        have hzy₂ : z₂ ≠ y := fun h ↦ by subst h; rw [← hxy] at hz₂; omega
        dsimp only [phi] at hp
        split_ifs at hp with c₁ c₂
        · rcases Sym2.eq_iff.mp hp with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd h.symm hzx₂
        · rcases Sym2.eq_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h heq
          · exact absurd h.symm hzx₂
        · rcases Sym2.eq_iff.mp hp with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h (Ne.symm heq)
          · exact absurd h.symm hzy₂
        · rcases Sym2.eq_iff.mp hp with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd h.symm hzy₂
      have himg : phi '' (N : Set (SeqVert X)) ⊆ F := by
        rintro _ ⟨z, hz, rfl⟩
        dsimp only [phi]
        split_ifs with h1
        · exact h1
        · exact (hbad z (Finset.mem_coe.mp hz)).resolve_left h1
      have hle : #N ≤ F.ncard := by
        have hcard1 : (phi '' (N : Set (SeqVert X))).ncard = #N := by
          rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
        rw [← hcard1]
        exact Set.ncard_le_ncard himg hfin
      omega
  have hstep : ∀ i : Fin d,
      G'.Reachable ⟨i.castSucc, ⟨0, hpos _⟩⟩ ⟨i.succ, ⟨0, hpos _⟩⟩ := by
    intro i
    let E : Finset (Sym2 (SeqVert X)) :=
      Finset.univ.image (fun p : Fin (X i.castSucc) × Fin (X i.succ) ↦
        s((⟨i.castSucc, p.1⟩ : SeqVert X), (⟨i.succ, p.2⟩ : SeqVert X)))
    have hE_card : #E = X i.castSucc * X i.succ := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro p q hpq
        rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
            (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
        · have := congrArg (fun z : SeqVert X ↦ z.1.val) h1
          simp at this
    have hex : ∃ e ∈ E, e ∉ F := by
      by_contra hall
      push Not at hall
      have hsub : (E : Set (Sym2 (SeqVert X))) ⊆ F := fun e he ↦ hall e (Finset.mem_coe.mp he)
      have hle : #E ≤ F.ncard := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
      have hb4 := hB4 i
      omega
    obtain ⟨e, heE, heF⟩ := hex
    simp only [E, Finset.mem_image, Finset.mem_univ, true_and] at heE
    obtain ⟨⟨a, b⟩, rfl⟩ := heE
    have hadj : G'.Adj ⟨i.castSucc, a⟩ ⟨i.succ, b⟩ := by
      simp [G', heF]
    exact (hsame_layer (by rfl)).trans ((Adj.reachable hadj).trans (hsame_layer (by rfl)))
  have hreach_zero : ∀ (k : ℕ) (hk : k < d + 1),
      G'.Reachable ⟨0, ⟨0, hpos 0⟩⟩ ⟨⟨k, hk⟩, ⟨0, hpos _⟩⟩ := by
    intro k hk
    induction k with
    | zero => exact Reachable.refl _
    | succ m ih =>
      exact (ih (by omega)).trans (hstep ⟨m, by omega⟩)
  let u0 : SeqVert X := ⟨u.1, ⟨0, hpos u.1⟩⟩
  let v0 : SeqVert X := ⟨v.1, ⟨0, hpos v.1⟩⟩
  have hu : G'.Reachable u u0 := hsame_layer rfl
  have hv : G'.Reachable v0 v := hsame_layer rfl
  exact (hu.trans (hreach_zero u.1.val u.1.isLt).symm).trans
    ((hreach_zero v.1.val v.1.isLt).trans hv)

end Papers.arxiv_2509_01825
