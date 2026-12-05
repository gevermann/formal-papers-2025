module

public import Papers.arxiv_2512_17071.Gadgets
public import Papers.arxiv_2512_17071.SurgeryStubs
public import Papers.arxiv_2512_17071.WalkParity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# General Circulation Boundary Surgery Piece

Formalizes the general circulation boundary surgery piece for Kun–Tóth (`arXiv:2512.17071`,
Section 3.3.2, `\label{lemma:surgery}` and `\label{lemma:surgery2}`), attaching `(d - 1)`-ary
flow-splitting trees to the even boundary stub set `A` and matching opposing leaf inflows via
odd-walk gadget graphs `Gad(m_p)`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section FlowSurgery

universe u₁ u₂

/-- Explicit upper bound factor on the number of vertices of a flow boundary surgery piece
relative to `max L₀ 1 * A.card`, independent of `K`, `M_n`, `D_n`, `ι`, `A`, and `L₀`. -/
def flowSurgeryVertBound (d k M D cardV : ℕ) : ℕ :=
  let L := aryTreeDepth d k M D
  (L + 1) * (d - 1) ^ L + (d - 1) ^ L * (1 + 2 * cardV) * (d - 1)

lemma flowSurgeryVertBound_def (d k M D cardV : ℕ) :
    flowSurgeryVertBound d k M D cardV =
      let L := aryTreeDepth d k M D
      (L + 1) * (d - 1) ^ L + (d - 1) ^ L * (1 + 2 * cardV) * (d - 1) := by rfl

/-- Boundary surgery piece attaching `(d - 1)`-ary flow-splitting trees and odd-walk gadgets
to a boundary stub set `A`, realizing the prescribed `k`-tuple of edge flows `α` and vertex
potentials `potTarget` with bounded gradient and non-bipartiteness when `A` is nonempty. -/
structure FlowSurgeryPiece {V : Type u₁} {ι : Type u₂} (G : SimpleGraph V) (β : ι → V × V → ℚ)
    (K M_n D_n d k M D L₀ : ℕ) (lo hi : ℝ) (A : Finset (CopyStub G β K M_n D_n))
    (α : Fin k → V × V → ℝ) (potTarget : BoxVert V ι K M_n D_n → ι → ℝ) where
  /-- Vertex type of the boundary surgery piece. -/
  Vert : Type (max u₁ u₂)
  /-- Finite type instance on `Vert` (not registered as a global instance). -/
  fintypeVert : Fintype Vert
  /-- Decidable equality on `Vert` (not registered as a global instance). -/
  decEqVert : DecidableEq Vert
  /-- Underlying simple graph of the surgery piece. -/
  graph : SimpleGraph Vert
  /-- Decidable adjacency relation on `graph` (not registered as a global instance). -/
  decRelGraph : DecidableRel graph.Adj
  /-- Embedding of the boundary stub ports `↥A` as tree roots in `Vert`. -/
  port : ↥A → Vert
  /-- Distinct stubs map to distinct port vertices. -/
  port_inj : Function.Injective port
  /-- Every port vertex has degree `d - 1`. -/
  deg_port : ∀ s : ↥A,
    @SimpleGraph.degree Vert graph (port s)
      (@Subtype.fintype _ _ (fun a ↦
        @SimpleGraph.neighborSet.memDecidable Vert graph (port s) decRelGraph a) fintypeVert) =
      d - 1
  /-- Every non-port vertex has degree `d`. -/
  deg_other : ∀ u : Vert, (∀ s : ↥A, port s ≠ u) →
    @SimpleGraph.degree Vert graph u
      (@Subtype.fintype _ _ (fun a ↦
        @SimpleGraph.neighborSet.memDecidable Vert graph u decRelGraph a) fintypeVert) =
      d
  /-- Every vertex in `Vert` is reachable from some port vertex. -/
  reach_port : ∀ u : Vert, ∃ s : ↥A, graph.Reachable (port s) u
  /-- Base-graph homomorphism `graph →g G`. -/
  hom : graph →g G
  /-- Each port `port s` maps to the stub's outer base neighbor `s.1.1.2`. -/
  hom_port : ∀ s : ↥A, hom (port s) = s.1.1.2
  /-- Extension of the `k` rational circulations on `Vert × Vert`. -/
  flow : Fin k → Vert × Vert → ℝ
  /-- Each flow is antisymmetric on all pairs. -/
  flow_antisymm : ∀ i u v, flow i (v, u) = -flow i (u, v)
  /-- Each flow vanishes on non-adjacent vertex pairs. -/
  flow_eq_zero_of_not_adj : ∀ i u v, ¬ graph.Adj u v → flow i (u, v) = 0
  /-- Each flow is bounded in absolute value by `M`. -/
  flow_abs_le : ∀ i u v, |flow i (u, v)| ≤ (M : ℝ)
  /-- Each flow value has denominator dividing `D`. -/
  flow_denom : ∀ i u v, ∃ z : ℤ, flow i (u, v) = (z : ℝ) / (D : ℝ)
  /-- Net outflow at port `port s` matches `α i (s.1.1.1.1, s.1.1.2)`. -/
  flow_port_sum : ∀ i (s : ↥A),
    @finiteVertexSum Vert fintypeVert graph (flow i) (port s) = α i (s.1.1.1.1, s.1.1.2)
  /-- Net outflow vanishes at every non-port vertex. -/
  flow_other_sum : ∀ i (u : Vert), (∀ s : ↥A, port s ≠ u) →
    @finiteVertexSum Vert fintypeVert graph (flow i) u = 0
  /-- Interpolated potential functions on `Vert`. -/
  pot : ι → Vert → ℝ
  /-- Every potential value lies in `[lo, hi]`. -/
  pot_range : ∀ b u, pot b u ∈ Set.Icc lo hi
  /-- Potential at port `port s` equals `potTarget s.1.1.1 b`. -/
  pot_port : ∀ b (s : ↥A), pot b (port s) = potTarget s.1.1.1 b
  /-- Edge gradient of `pot b` is at most `M_n`. -/
  pot_grad : ∀ b u v, graph.Adj u v → |pot b v - pot b u| ≤ (M_n : ℝ)
  /-- Linear upper bound on `Fintype.card Vert` in terms of `A.card` and `max L₀ 1`. -/
  card_le : ∀ [Fintype V], @Fintype.card Vert fintypeVert ≤
    flowSurgeryVertBound d k M D (Fintype.card V) * max L₀ 1 * A.card
  /-- Whenever `A` is nonempty, `graph` is not bipartite. -/
  not_bipartite : A.Nonempty → ¬ IsBipartiteGraph graph

section Helpers

private def fsGadUnitFlow {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) : ℤ :=
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  ∑ k : Fin (2 * m + 1),
    ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
        y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0) -
     (if y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
        x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0))

private lemma fsGadUnitFlow_antisymm {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) :
    fsGadUnitFlow hd y x = -fsGadUnitFlow hd x y := by
  dsimp only [fsGadUnitFlow]; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma fsGadUnitFlow_mem {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) :
    fsGadUnitFlow hd x y ∈ ({-1, 0, 1} : Set ℤ) := by
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  have hsum01 : ∀ (P : Fin (2 * m + 1) → Prop) [DecidablePred P],
      (∀ k₁ k₂, P k₁ → P k₂ → k₁ = k₂) →
      (∑ k : Fin (2 * m + 1), if P k then (1 : ℤ) else 0) ∈ ({0, 1} : Set ℤ) := by
    intro P _ huniq
    by_cases hex : ∃ k, P k
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (huniq k k₀ h hk₀))
        (fun h ↦ absurd (Finset.mem_univ k₀) h), ite_eq_left hk₀]
      simp
    · push Not at hex; rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hex k)]; simp
  have h1 := hsum01 (fun k ↦ x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
      y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩) fun k₁ k₂ a b ↦ Fin.ext (by
    have := congrArg gadDepth (a.1.symm.trans b.1)
    simpa [gadSpineVertex_depth] using this)
  have h2 := hsum01 (fun k ↦ y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
      x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩) fun k₁ k₂ a b ↦ Fin.ext (by
    have := congrArg gadDepth (a.1.symm.trans b.1)
    simpa [gadSpineVertex_depth] using this)
  dsimp only [fsGadUnitFlow]; rw [Finset.sum_sub_distrib]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] <;> simp

private lemma abs_fsGadUnitFlow_le {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) :
    |fsGadUnitFlow hd x y| ≤ 1 := by
  rcases fsGadUnitFlow_mem hd x y with h | h | h <;> rw [h] <;> norm_num

private lemma fsGadUnitFlow_eq_zero_of_not_adj {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    {x y : GadVert d m} (hnot : ¬(gadGraph d m hm).Adj x y) :
    fsGadUnitFlow hd x y = 0 := by
  dsimp only [fsGadUnitFlow]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hadj := gadSpineVertex_adj (d := d) hm ⟨0, by omega⟩ k
  rw [ite_eq_right (fun ⟨hx, hy⟩ ↦ hnot (hx ▸ hy ▸ hadj)),
    ite_eq_right (fun ⟨hy, hx⟩ ↦ hnot (hx ▸ hy ▸ hadj.symm)), sub_zero]

private lemma fsSum_gadVert {d m : ℕ} (g : GadVert d m → ℝ) :
    ∑ z : GadVert d m, g z =
      g (gadLeft d m) + g (gadRight d m) +
        ∑ l : Fin (2 * m), ∑ j : Fin (d - 1), g (gadLayer l j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type, gadLeft_def, gadRight_def]
  simp only [gadLayer_def, add_assoc]

private lemma fsGadUnitFlow_sum {d m : ℕ} (hd : 3 ≤ d) (x : GadVert d m) :
    ∑ y : GadVert d m, fsGadUnitFlow hd x y =
      if x = gadLeft d m then 1 else if x = gadRight d m then -1 else 0 := by
  classical
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  dsimp only [fsGadUnitFlow]; rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (2 * m + 1),
      (∑ y : GadVert d m,
        ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
            y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0) -
         (if y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧
            x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0))) =
      (if x = gadSpineVertex j0 ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
      (if x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0) := fun k ↦ by
    rw [Finset.sum_sub_distrib]; congr 1
    · by_cases hx : x = gadSpineVertex j0 ⟨k.1, by omega⟩ <;> simp [hx]
    · by_cases hx : x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ <;> simp [hx]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  have htel : ∀ n (f : ℕ → ℤ), ∑ k : Fin n, (f k.1 - f (k.1 + 1)) = f 0 - f n := fun n f ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih]; ring
  have hfn := htel (2 * m + 1) (fun i ↦
    if h : i ≤ 2 * m + 1 then (if x = gadSpineVertex j0 ⟨i, by omega⟩ then (1 : ℤ) else 0) else 0)
  have hcongr : ∑ k : Fin (2 * m + 1),
      ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
       (if x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0)) =
      (if x = gadLeft d m then (1 : ℤ) else 0) -
      (if x = gadRight d m then (1 : ℤ) else 0) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hfn.trans ?_)
    · simp only [show k.1 ≤ 2 * m + 1 by omega, show k.1 + 1 ≤ 2 * m + 1 by omega, ↓reduceDIte]
    · simp only [Nat.zero_le, le_rfl, ↓reduceDIte, gadSpineVertex_zero, gadSpineVertex_last]
  rw [hcongr]
  by_cases hL : x = gadLeft d m
  · subst hL; simp [gadLeft_ne_gadRight]
  · simp [hL]; split_ifs <;> rfl

private def aryTreeLeaf (d L : ℕ) (idx : Fin ((d - 1) ^ L)) : AryTreeVert d L :=
  ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩

private lemma aryTreeLeaf_inj {d L : ℕ} : Function.Injective (aryTreeLeaf d L) := fun _ _ h ↦
  eq_of_heq (Sigma.ext_iff.mp h).2

private lemma aryTreeRootToVertWalk {d L : ℕ} :
    ∀ (t : ℕ) (ht : t < L + 1) (idx : Fin ((d - 1) ^ t)),
      ∃ w : (aryTreeGraph d L).Walk (aryTreeRoot d L) ⟨⟨t, ht⟩, idx⟩, w.length = t := by
  intro t
  induction t with
  | zero =>
    intro ht idx
    have hidx : idx = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : idx.1 < 1 := by simpa using idx.2
      dsimp; omega)
    have hrt : (⟨⟨0, ht⟩, idx⟩ : AryTreeVert d L) = aryTreeRoot d L := by
      rw [aryTreeRoot_def, hidx]; rfl
    rw [hrt]; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ t ih =>
    intro ht idx
    have hdiv : idx.1 / (d - 1) < (d - 1) ^ t :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact idx.2)
    obtain ⟨wp, hwp⟩ := ih (by omega) ⟨idx.1 / (d - 1), hdiv⟩
    have hadj : (aryTreeGraph d L).Adj ⟨⟨t, by omega⟩, ⟨idx.1 / (d - 1), hdiv⟩⟩
        ⟨⟨t + 1, ht⟩, idx⟩ :=
      (aryTreeGraph_adj_iff d L _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    exact ⟨wp.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil),
      by rw [SimpleGraph.Walk.length_append, hwp]; rfl⟩

private lemma aryTreeRootToLeafWalk {d L : ℕ} (idx : Fin ((d - 1) ^ L)) :
    ∃ w : (aryTreeGraph d L).Walk (aryTreeRoot d L) (aryTreeLeaf d L idx), w.length = L :=
  aryTreeRootToVertWalk L (Nat.lt_succ_self L) idx

private lemma gadSpineWalk {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) :
    ∃ w : (gadGraph d m hm).Walk (gadLeft d m) (gadRight d m), w.length = 2 * m + 1 := by
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  have hpre : ∀ (n : ℕ) (hn : n ≤ 2 * m + 1),
      ∃ w : (gadGraph d m hm).Walk (gadSpineVertex j0 ⟨0, by omega⟩)
        (gadSpineVertex j0 ⟨n, by omega⟩), w.length = n := fun n ↦ by
    induction n with
    | zero => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ n ih =>
      intro hn; obtain ⟨wp, hwp⟩ := ih (by omega)
      exact ⟨wp.append (SimpleGraph.Walk.cons
          (gadSpineVertex_adj (d := d) hm j0 ⟨n, by omega⟩) SimpleGraph.Walk.nil),
        by rw [SimpleGraph.Walk.length_append, hwp]; rfl⟩
  obtain ⟨w, hw⟩ := hpre (2 * m + 1) le_rfl
  exact ⟨w.copy (gadSpineVertex_zero j0) (gadSpineVertex_last j0),
    (SimpleGraph.Walk.length_copy _ _ _).trans hw⟩

private noncomputable def treeMap {V : Type*} (pick : V → V) (d : ℕ) (rootV : V) :
    ℕ → ℕ → V
  | 0, _ => rootV
  | t + 1, idx => pick (treeMap pick d rootV t (idx / (d - 1)))

private lemma treeMap_succ {V : Type*} (pick : V → V) (d : ℕ) (rootV : V)
    {t₁ t₂ idx₁ idx₂ : ℕ} (ht : t₁ = t₂ + 1) (hi : idx₁ / (d - 1) = idx₂) :
    treeMap pick d rootV t₁ idx₁ = pick (treeMap pick d rootV t₂ idx₂) := by
  subst ht hi; rfl

private noncomputable def treeHom {V : Type*} (G : SimpleGraph V) (pick : V → V)
    (hpick : ∀ u, G.Adj u (pick u)) (d L : ℕ) (rootV : V) : aryTreeGraph d L →g G where
  toFun x := treeMap pick d rootV x.1.1 x.2.1
  map_rel' {x y} hxy := by
    rw [aryTreeGraph_adj_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [treeMap_succ pick d rootV h1 h2]; exact hpick _
    · rw [treeMap_succ pick d rootV h1 h2]; exact (hpick _).symm

private lemma treeHom_root {V : Type*} (G : SimpleGraph V) (pick : V → V)
    (hpick : ∀ u, G.Adj u (pick u)) (d L : ℕ) (rootV : V) :
    treeHom G pick hpick d L rootV (aryTreeRoot d L) = rootV := by
  change treeMap pick d rootV (aryTreeRoot d L).1.1 (aryTreeRoot d L).2.1 = rootV
  rw [aryTreeRoot_def]; rfl

private abbrev FSVert (A : Type*) (d L numPairs : ℕ) (m : Fin numPairs → ℕ) : Type _ :=
  (A × AryTreeVert d L) ⊕ (Σ p : Fin numPairs, Fin (2 * m p) × Fin (d - 1))

private lemma fsPairEquiv_unique {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    {s : A} {idx : Fin ((d - 1) ^ L)} {p : Fin numPairs} :
    ((s, idx) = pairA p → (p, false) = pairEquiv.symm (s, idx)) ∧
    ((s, idx) = pairB p → (p, true) = pairEquiv.symm (s, idx)) :=
  ⟨fun h ↦ (Equiv.eq_symm_apply pairEquiv).mpr (by rw [hpA, ← h]),
   fun h ↦ (Equiv.eq_symm_apply pairEquiv).mpr (by rw [hpB, ← h])⟩

private lemma fsPairAB_ne {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (p q : Fin numPairs) : pairA p ≠ pairB q := fun h ↦ by
  rw [← hpA p, ← hpB q] at h
  exact absurd (Prod.ext_iff.mp (pairEquiv.injective h)).2 Bool.false_ne_true

private def fsGadEmbed {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (p : Fin numPairs) : GadVert d (m p) → FSVert A d L numPairs m
  | Sum.inl () => Sum.inl ((pairA p).1, aryTreeLeaf d L (pairA p).2)
  | Sum.inr (Sum.inl ()) => Sum.inl ((pairB p).1, aryTreeLeaf d L (pairB p).2)
  | Sum.inr (Sum.inr (l, j)) => Sum.inr ⟨p, l, j⟩

private lemma fsGadEmbed_left {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (p : Fin numPairs) :
    fsGadEmbed pairA pairB m p (gadLeft d (m p)) =
      Sum.inl ((pairA p).1, aryTreeLeaf d L (pairA p).2) := by rw [gadLeft_def]; rfl

private lemma fsGadEmbed_right {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (p : Fin numPairs) :
    fsGadEmbed pairA pairB m p (gadRight d (m p)) =
      Sum.inl ((pairB p).1, aryTreeLeaf d L (pairB p).2) := by rw [gadRight_def]; rfl

private lemma fsGadEmbed_layer {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (p : Fin numPairs) (l : Fin (2 * m p)) (j : Fin (d - 1)) :
    fsGadEmbed pairA pairB m p (gadLayer l j) = Sum.inr ⟨p, l, j⟩ := by rw [gadLayer_def]; rfl

private lemma fsGadEmbed_inj {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (m : Fin numPairs → ℕ) (p : Fin numPairs) :
    Function.Injective (fsGadEmbed pairA pairB m p) := fun z₁ z₂ heq ↦ by
  induction z₁ using gadVert_cases <;> induction z₂ using gadVert_cases
  · rfl
  · rw [fsGadEmbed_left, fsGadEmbed_right, Sum.inl.injEq, Prod.mk.injEq] at heq
    exact absurd (Prod.ext heq.1 (aryTreeLeaf_inj heq.2)) (fsPairAB_ne pairEquiv hpA hpB p p)
  · rw [fsGadEmbed_left, fsGadEmbed_layer] at heq; exact absurd heq Sum.inl_ne_inr
  · rw [fsGadEmbed_right, fsGadEmbed_left, Sum.inl.injEq, Prod.mk.injEq] at heq
    exact absurd (Prod.ext heq.1.symm (aryTreeLeaf_inj heq.2.symm))
      (fsPairAB_ne pairEquiv hpA hpB p p)
  · rfl
  · rw [fsGadEmbed_right, fsGadEmbed_layer] at heq; exact absurd heq Sum.inl_ne_inr
  · rw [fsGadEmbed_layer, fsGadEmbed_left] at heq; exact absurd heq Sum.inr_ne_inl
  · rw [fsGadEmbed_layer, fsGadEmbed_right] at heq; exact absurd heq Sum.inr_ne_inl
  · rw [fsGadEmbed_layer, fsGadEmbed_layer, Sum.inr.injEq, Sigma.ext_iff] at heq
    rcases Prod.ext_iff.mp (eq_of_heq heq.2) with ⟨rfl, rfl⟩; rfl

private def fsAdj {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (hm : ∀ p, 1 ≤ m p) : FSVert A d L numPairs m → FSVert A d L numPairs m → Prop
  | Sum.inl (s₁, x₁), Sum.inl (s₂, x₂) => s₁ = s₂ ∧ (aryTreeGraph d L).Adj x₁ x₂
  | Sum.inl (s, x), Sum.inr ⟨p, l, _⟩ =>
      (s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 ∧ l.1 = 0) ∨
      (s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 ∧ l.1 = 2 * m p - 1)
  | Sum.inr ⟨p, l, _⟩, Sum.inl (s, x) =>
      (s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 ∧ l.1 = 0) ∨
      (s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 ∧ l.1 = 2 * m p - 1)
  | Sum.inr ⟨p₁, l₁, j₁⟩, Sum.inr ⟨p₂, l₂, j₂⟩ =>
      ∃ h : p₁ = p₂, (gadGraph d (m p₁) (hm p₁)).Adj (gadLayer l₁ j₁) (h ▸ gadLayer l₂ j₂)

private def fsGraph {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (hm : ∀ p, 1 ≤ m p) : SimpleGraph (FSVert A d L numPairs m) where
  Adj := fsAdj pairA pairB m hm
  symm := ⟨fun u v huv ↦ by
    rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
    · exact ⟨huv.1.symm, huv.2.symm⟩
    · exact huv
    · exact huv
    · rcases huv with ⟨hp, hadj⟩; subst hp; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun u hu ↦ by
    rcases u with ⟨s, x⟩ | ⟨p, l, j⟩
    · exact (aryTreeGraph d L).loopless.irrefl x hu.2
    · rcases hu with ⟨_, hadj⟩
      exact (gadGraph d (m p) (hm p)).loopless.irrefl (gadLayer l j) hadj⟩

@[simp] private lemma fsGraph_adj_inl_inl {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)} {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) (s₁ s₂ : A) (x₁ x₂ : AryTreeVert d L) :
    (fsGraph pairA pairB m hm).Adj (Sum.inl (s₁, x₁)) (Sum.inl (s₂, x₂)) ↔
      s₁ = s₂ ∧ (aryTreeGraph d L).Adj x₁ x₂ := by rfl

@[simp] private lemma fsGraph_adj_inl_inr {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)} {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) (s : A) (x : AryTreeVert d L) (p : Fin numPairs)
    (l : Fin (2 * m p)) (j : Fin (d - 1)) :
    (fsGraph pairA pairB m hm).Adj (Sum.inl (s, x)) (Sum.inr ⟨p, l, j⟩) ↔
      (s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 ∧ l.1 = 0) ∨
      (s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 ∧ l.1 = 2 * m p - 1) := by rfl

@[simp] private lemma fsGraph_adj_inr_inl {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)} {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) (p : Fin numPairs) (l : Fin (2 * m p)) (j : Fin (d - 1))
    (s : A) (x : AryTreeVert d L) :
    (fsGraph pairA pairB m hm).Adj (Sum.inr ⟨p, l, j⟩) (Sum.inl (s, x)) ↔
      (s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 ∧ l.1 = 0) ∨
      (s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 ∧ l.1 = 2 * m p - 1) := by rfl

@[simp] private lemma fsGraph_adj_inr_inr_same {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)} {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) (p : Fin numPairs) (l₁ l₂ : Fin (2 * m p)) (j₁ j₂ : Fin (d - 1)) :
    (fsGraph pairA pairB m hm).Adj (Sum.inr ⟨p, l₁, j₁⟩) (Sum.inr ⟨p, l₂, j₂⟩) ↔
      (gadGraph d (m p) (hm p)).Adj (gadLayer l₁ j₁) (gadLayer l₂ j₂) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

private lemma fsGraph_adj_gadEmbed_iff {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p)
    (p : Fin numPairs) (z₁ z₂ : GadVert d (m p)) :
    (fsGraph pairA pairB m hm).Adj (fsGadEmbed pairA pairB m p z₁)
        (fsGadEmbed pairA pairB m p z₂) ↔
      (gadGraph d (m p) (hm p)).Adj z₁ z₂ := by
  have hleaf : ∀ i₁ i₂ : Fin ((d - 1) ^ L),
      ¬(aryTreeGraph d L).Adj (aryTreeLeaf d L i₁) (aryTreeLeaf d L i₂) := fun i₁ i₂ h ↦ by
    rw [aryTreeGraph_adj_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [aryTreeLeaf] at h
  have hne := fsPairAB_ne pairEquiv hpA hpB p p
  induction z₁ using gadVert_cases <;> induction z₂ using gadVert_cases
  · simp [fsGadEmbed_left]
  · simp only [fsGadEmbed_left, fsGadEmbed_right, fsGraph_adj_inl_inl, gadGraph_adj_left_right,
      iff_false, not_and]
    exact fun _ ↦ hleaf _ _
  · rw [fsGadEmbed_left, fsGadEmbed_layer, fsGraph_adj_inl_inr, gadGraph_adj_left_layer]
    exact ⟨fun h ↦ h.elim (fun ⟨_, _, h0⟩ ↦ h0)
      (fun ⟨h1, h2, _⟩ ↦ absurd (Prod.ext h1 (aryTreeLeaf_inj h2)) hne),
      fun h0 ↦ Or.inl ⟨rfl, rfl, h0⟩⟩
  · simp only [fsGadEmbed_right, fsGadEmbed_left, fsGraph_adj_inl_inl, gadGraph_adj_right_left,
      iff_false, not_and]
    exact fun _ ↦ hleaf _ _
  · simp [fsGadEmbed_right]
  · rw [fsGadEmbed_right, fsGadEmbed_layer, fsGraph_adj_inl_inr, gadGraph_adj_right_layer]
    exact ⟨fun h ↦ h.elim
        (fun ⟨h1, h2, _⟩ ↦ absurd (Prod.ext h1.symm (aryTreeLeaf_inj h2.symm)) hne)
      (fun ⟨_, _, h0⟩ ↦ h0), fun h0 ↦ Or.inr ⟨rfl, rfl, h0⟩⟩
  · rw [fsGadEmbed_layer, fsGadEmbed_left, fsGraph_adj_inr_inl, gadGraph_adj_layer_left]
    exact ⟨fun h ↦ h.elim (fun ⟨_, _, h0⟩ ↦ h0)
      (fun ⟨h1, h2, _⟩ ↦ absurd (Prod.ext h1 (aryTreeLeaf_inj h2)) hne),
      fun h0 ↦ Or.inl ⟨rfl, rfl, h0⟩⟩
  · rw [fsGadEmbed_layer, fsGadEmbed_right, fsGraph_adj_inr_inl, gadGraph_adj_layer_right]
    exact ⟨fun h ↦ h.elim
        (fun ⟨h1, h2, _⟩ ↦ absurd (Prod.ext h1.symm (aryTreeLeaf_inj h2.symm)) hne)
      (fun ⟨_, _, h0⟩ ↦ h0), fun h0 ↦ Or.inr ⟨rfl, rfl, h0⟩⟩
  · simp [fsGadEmbed_layer]

private def fsTreeHom {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p) (s : A) :
    aryTreeGraph d L →g fsGraph pairA pairB m hm where
  toFun x := Sum.inl (s, x)
  map_rel' h := ⟨rfl, h⟩

private def fsGadHom {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (p : Fin numPairs) :
    gadGraph d (m p) (hm p) →g fsGraph pairA pairB m hm where
  toFun := fsGadEmbed pairA pairB m p
  map_rel' h := (fsGraph_adj_gadEmbed_iff pairEquiv hpA hpB hm p _ _).mpr h

private noncomputable def fsHom {V A : Type*} {G : SimpleGraph V} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p)
    (tHom : A → aryTreeGraph d L →g G)
    (w : ∀ p : Fin numPairs,
      G.Walk (tHom (pairA p).1 (aryTreeLeaf d L (pairA p).2))
        (tHom (pairB p).1 (aryTreeLeaf d L (pairB p).2)))
    (hw : ∀ p : Fin numPairs, (w p).length = 2 * m p + 1) :
    fsGraph pairA pairB m hm →g G where
  toFun
    | Sum.inl (s, x) => tHom s x
    | Sum.inr ⟨p, l, j⟩ => gadHomOfWalk (d := d) (hm p) (w p) (hw p) (gadLayer l j)
  map_rel' {u v} huv := by
    rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
    · rcases huv with ⟨rfl, hadj⟩; exact (tHom s₁).map_rel hadj
    · rcases huv with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, htop⟩
      · have hm' := (gadHomOfWalk (d := d) (hm p₂) (w p₂) (hw p₂)).map_rel
          ((gadGraph_adj_left_layer (hm p₂) l₂ j₂).mpr h0)
        simpa [gadHomOfWalk_left] using hm'
      · have hm' := (gadHomOfWalk (d := d) (hm p₂) (w p₂) (hw p₂)).map_rel
          ((gadGraph_adj_right_layer (hm p₂) l₂ j₂).mpr htop)
        simpa [gadHomOfWalk_right] using hm'
    · rcases huv with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, htop⟩
      · have hm' := (gadHomOfWalk (d := d) (hm p₁) (w p₁) (hw p₁)).map_rel
          ((gadGraph_adj_layer_left (hm p₁) l₁ j₁).mpr h0)
        simpa [gadHomOfWalk_left] using hm'
      · have hm' := (gadHomOfWalk (d := d) (hm p₁) (w p₁) (hw p₁)).map_rel
          ((gadGraph_adj_layer_right (hm p₁) l₁ j₁).mpr htop)
        simpa [gadHomOfWalk_right] using hm'
    · rcases huv with ⟨hp, hadj⟩; subst hp
      exact (gadHomOfWalk (d := d) (hm p₁) (w p₁) (hw p₁)).map_rel hadj

private noncomputable def fsFlow {A : Type*} [DecidableEq A] {d L k numPairs : ℕ}
    (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    (m : Fin numPairs → ℕ) (i : Fin k) :
    FSVert A d L numPairs m × FSVert A d L numPairs m → ℝ
  | (Sum.inl (s₁, x₁), Sum.inl (s₂, x₂)) =>
      if s₁ = s₂ then (aryTreeFlow d L (wVec s₁) x₁ x₂ i : ℝ) / (D : ℝ) else 0
  | (Sum.inl (s, x), Sum.inr ⟨p, l, j⟩) =>
      if s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 then
        ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
          (fsGadUnitFlow hd (gadLeft d (m p)) (gadLayer l j) : ℝ)
      else if s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 then
        ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
          (fsGadUnitFlow hd (gadRight d (m p)) (gadLayer l j) : ℝ)
      else 0
  | (Sum.inr ⟨p, l, j⟩, Sum.inl (s, x)) =>
      if s = (pairA p).1 ∧ x = aryTreeLeaf d L (pairA p).2 then
        ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
          (fsGadUnitFlow hd (gadLayer l j) (gadLeft d (m p)) : ℝ)
      else if s = (pairB p).1 ∧ x = aryTreeLeaf d L (pairB p).2 then
        ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
          (fsGadUnitFlow hd (gadLayer l j) (gadRight d (m p)) : ℝ)
      else 0
  | (Sum.inr ⟨p₁, l₁, j₁⟩, Sum.inr ⟨p₂, l₂, j₂⟩) =>
      if h : p₁ = p₂ then
        ((inflow (pairA p₁) i : ℝ) / (D : ℝ)) *
          (fsGadUnitFlow hd (gadLayer l₁ j₁) (h ▸ gadLayer l₂ j₂) : ℝ)
      else 0

private lemma fsFlow_antisymm {A : Type*} [DecidableEq A] {d L k numPairs : ℕ}
    (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    (m : Fin numPairs → ℕ) (i : Fin k) (u v : FSVert A d L numPairs m) :
    fsFlow hd D wVec pairA pairB inflow m i (v, u) =
      -fsFlow hd D wVec pairA pairB inflow m i (u, v) := by
  rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
  · dsimp only [fsFlow]; by_cases hs : s₁ = s₂
    · subst hs
      rw [ite_eq_left rfl, ite_eq_left rfl, aryTreeFlow_antisymm d L (wVec s₁) x₁ x₂,
        Pi.neg_apply, Int.cast_neg, neg_div]
    · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs, neg_zero]
  · dsimp only [fsFlow]; split_ifs <;> (try rw [fsGadUnitFlow_antisymm hd]) <;> push_cast <;> ring
  · dsimp only [fsFlow]; split_ifs <;> (try rw [fsGadUnitFlow_antisymm hd]) <;> push_cast <;> ring
  · dsimp only [fsFlow]; by_cases hp : p₁ = p₂
    · subst hp; rw [dite_eq_left rfl, dite_eq_left rfl, fsGadUnitFlow_antisymm hd]
      push_cast; ring
    · rw [dite_eq_right (Ne.symm hp), dite_eq_right hp, neg_zero]

private lemma fsFlow_eq_zero_of_not_adj {A : Type*} [DecidableEq A] {d L k numPairs : ℕ}
    (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    {u v : FSVert A d L numPairs m} (hnot : ¬(fsGraph pairA pairB m hm).Adj u v) :
    fsFlow hd D wVec pairA pairB inflow m i (u, v) = 0 := by
  rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
  · dsimp only [fsFlow]; split_ifs with hs
    · have hna : ¬(aryTreeGraph d L).Adj x₁ x₂ := fun h ↦ hnot ⟨hs, h⟩
      rw [aryTreeFlow_eq_zero_of_not_adj d L (wVec s₁) hna, Pi.zero_apply, Int.cast_zero, zero_div]
    · rfl
  · dsimp only [fsFlow]; split_ifs with hA hB
    · have hna : ¬(gadGraph d (m p₂) (hm p₂)).Adj (gadLeft d (m p₂)) (gadLayer l₂ j₂) := by
        rw [gadGraph_adj_left_layer]; exact fun hl ↦ hnot (Or.inl ⟨hA.1, hA.2, hl⟩)
      rw [fsGadUnitFlow_eq_zero_of_not_adj hd (hm p₂) hna, Int.cast_zero, mul_zero]
    · have hna : ¬(gadGraph d (m p₂) (hm p₂)).Adj (gadRight d (m p₂)) (gadLayer l₂ j₂) := by
        rw [gadGraph_adj_right_layer]; exact fun hl ↦ hnot (Or.inr ⟨hB.1, hB.2, hl⟩)
      rw [fsGadUnitFlow_eq_zero_of_not_adj hd (hm p₂) hna, Int.cast_zero, mul_zero]
    · rfl
  · dsimp only [fsFlow]; split_ifs with hA hB
    · have hna : ¬(gadGraph d (m p₁) (hm p₁)).Adj (gadLayer l₁ j₁) (gadLeft d (m p₁)) := by
        rw [gadGraph_adj_layer_left]; exact fun hl ↦ hnot (Or.inl ⟨hA.1, hA.2, hl⟩)
      rw [fsGadUnitFlow_eq_zero_of_not_adj hd (hm p₁) hna, Int.cast_zero, mul_zero]
    · have hna : ¬(gadGraph d (m p₁) (hm p₁)).Adj (gadLayer l₁ j₁) (gadRight d (m p₁)) := by
        rw [gadGraph_adj_layer_right]; exact fun hl ↦ hnot (Or.inr ⟨hB.1, hB.2, hl⟩)
      rw [fsGadUnitFlow_eq_zero_of_not_adj hd (hm p₁) hna, Int.cast_zero, mul_zero]
    · rfl
  · dsimp only [fsFlow]; split_ifs with hp
    · subst hp
      have hna : ¬(gadGraph d (m p₁) (hm p₁)).Adj (gadLayer l₁ j₁) (gadLayer l₂ j₂) :=
        fun h ↦ hnot ⟨rfl, h⟩
      rw [fsGadUnitFlow_eq_zero_of_not_adj hd (hm p₁) hna, Int.cast_zero, mul_zero]
    · rfl

private lemma fsFlow_gadEmbed {A : Type*} [DecidableEq A] {d L k numPairs : ℕ}
    (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    (p : Fin numPairs) (z₁ z₂ : GadVert d (m p)) :
    fsFlow hd D wVec pairA pairB inflow m i
        (fsGadEmbed pairA pairB m p z₁, fsGadEmbed pairA pairB m p z₂) =
      ((inflow (pairA p) i : ℝ) / (D : ℝ)) * (fsGadUnitFlow hd z₁ z₂ : ℝ) := by
  have hne := fsPairAB_ne pairEquiv hpA hpB p p
  have hleaf : ∀ i₁ i₂ : Fin ((d - 1) ^ L),
      ¬(aryTreeGraph d L).Adj (aryTreeLeaf d L i₁) (aryTreeLeaf d L i₂) := fun i₁ i₂ h ↦ by
    rw [aryTreeGraph_adj_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [aryTreeLeaf] at h
  induction z₁ using gadVert_cases <;> induction z₂ using gadVert_cases
  · rw [fsGadEmbed_left]; dsimp only [fsFlow]
    rw [ite_eq_left rfl, aryTreeFlow_eq_zero_of_not_adj d L _ (hleaf _ _),
      fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_left_left (hm p))]; simp
  · rw [fsGadEmbed_left, fsGadEmbed_right]; dsimp only [fsFlow]
    split_ifs <;> simp [aryTreeFlow_eq_zero_of_not_adj d L _ (hleaf _ _),
      fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_left_right (hm p))]
  · simp [fsGadEmbed_left, fsGadEmbed_layer, fsFlow]
  · rw [fsGadEmbed_right, fsGadEmbed_left]; dsimp only [fsFlow]
    split_ifs <;> simp [aryTreeFlow_eq_zero_of_not_adj d L _ (hleaf _ _),
      fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_right_left (hm p))]
  · rw [fsGadEmbed_right]; dsimp only [fsFlow]
    rw [ite_eq_left rfl, aryTreeFlow_eq_zero_of_not_adj d L _ (hleaf _ _),
      fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_right_right (hm p))]; simp
  · rw [fsGadEmbed_right, fsGadEmbed_layer]; dsimp only [fsFlow]
    rw [ite_eq_right (fun h ↦ hne (Prod.ext h.1.symm (aryTreeLeaf_inj h.2.symm))),
      ite_eq_left ⟨rfl, rfl⟩]
  · simp [fsGadEmbed_layer, fsGadEmbed_left, fsFlow]
  · rw [fsGadEmbed_layer, fsGadEmbed_right]; dsimp only [fsFlow]
    rw [ite_eq_right (fun h ↦ hne (Prod.ext h.1.symm (aryTreeLeaf_inj h.2.symm))),
      ite_eq_left ⟨rfl, rfl⟩]
  · simp [fsGadEmbed_layer, fsFlow]

private noncomputable def fsPot {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (targetA : A → ℝ) : FSVert A d L numPairs m → ℝ
  | Sum.inl (s, _) => targetA s
  | Sum.inr ⟨p, l, j⟩ =>
      gadLinearPotential (targetA (pairA p).1) (targetA (pairB p).1) (gadLayer l j)

private lemma fsPot_gadEmbed {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)) (m : Fin numPairs → ℕ)
    (targetA : A → ℝ) (p : Fin numPairs) (z : GadVert d (m p)) :
    fsPot pairA pairB m targetA (fsGadEmbed pairA pairB m p z) =
      gadLinearPotential (targetA (pairA p).1) (targetA (pairB p).1) z := by
  induction z using gadVert_cases with
  | hL => rw [fsGadEmbed_left]; simp [fsPot, gadLinearPotential_left]
  | hR => rw [fsGadEmbed_right]; simp [fsPot, gadLinearPotential_right]
  | hM l j => rw [fsGadEmbed_layer]; rfl

private lemma fsGraph_degree_tree {A : Type*} {d L numPairs : ℕ}
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p) (s : A) {x : AryTreeVert d L} (hx : x.1.1 < L)
    [inst : Fintype ((fsGraph pairA pairB m hm).neighborSet (Sum.inl (s, x)))] :
    @SimpleGraph.degree _ (fsGraph pairA pairB m hm) (Sum.inl (s, x)) inst =
      (aryTreeGraph d L).degree x := by
  classical
  let injT : AryTreeVert d L → FSVert A d L numPairs m := fun y ↦ Sum.inl (s, y)
  have hinj : Function.Injective injT := fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2
  have hmem : (fsGraph pairA pairB m hm).neighborFinset (Sum.inl (s, x)) =
      ((aryTreeGraph d L).neighborFinset x).image injT := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    rcases v with ⟨s', y⟩ | ⟨p, l, j⟩
    · refine ⟨fun h ↦ ⟨y, h.2, congrArg Sum.inl (Prod.ext h.1 rfl)⟩, ?_⟩
      rintro ⟨y', hy', heq⟩; rcases Prod.ext_iff.mp (Sum.inl.inj heq) with ⟨rfl, rfl⟩
      exact ⟨rfl, hy'⟩
    · refine ⟨fun h ↦ ?_, fun ⟨_, _, heq⟩ ↦ absurd heq Sum.inl_ne_inr⟩
      rcases h with ⟨_, hx', _⟩ | ⟨_, hx', _⟩ <;>
        exact absurd (congrArg (fun z : AryTreeVert d L ↦ z.1.1) hx') (by simp [aryTreeLeaf]; omega)
  rw [SimpleGraph.degree, hmem, Finset.card_image_of_injective _ hinj, SimpleGraph.degree]

private lemma fsGraph_degree_leaf {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p) (s : A) (idx : Fin ((d - 1) ^ L))
    [inst : Fintype ((fsGraph pairA pairB m hm).neighborSet
      (Sum.inl (s, aryTreeLeaf d L idx)))] :
    @SimpleGraph.degree _ (fsGraph pairA pairB m hm)
      (Sum.inl (s, aryTreeLeaf d L idx)) inst =
      (aryTreeGraph d L).degree (aryTreeLeaf d L idx) +
        (gadGraph d (m (pairEquiv.symm (s, idx)).1) (hm _)).degree
          (if (pairEquiv.symm (s, idx)).2 then
            gadRight d (m (pairEquiv.symm (s, idx)).1)
          else gadLeft d (m (pairEquiv.symm (s, idx)).1)) := by
  classical
  let pb := pairEquiv.symm (s, idx); let p := pb.1; let b := pb.2
  let endZ : GadVert d (m p) := if b then gadRight d (m p) else gadLeft d (m p)
  have hpb : pairEquiv (p, b) = (s, idx) := pairEquiv.apply_symm_apply (s, idx)
  have hend : fsGadEmbed pairA pairB m p endZ = Sum.inl (s, aryTreeLeaf d L idx) := by
    cases hb : b
    · simp only [endZ, hb, Bool.false_eq_true, ↓reduceIte, fsGadEmbed_left]
      have h1 : pairA p = (s, idx) := by rw [← hpA p, ← hb, hpb]
      rw [h1]
    · simp only [endZ, hb, ↓reduceIte, fsGadEmbed_right]
      have h1 : pairB p = (s, idx) := by rw [← hpB p, ← hb, hpb]
      rw [h1]
  let injT : AryTreeVert d L → FSVert A d L numPairs m := fun y ↦ Sum.inl (s, y)
  have hinjT : Function.Injective injT := fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2
  let S₁ := ((aryTreeGraph d L).neighborFinset (aryTreeLeaf d L idx)).image injT
  let S₂ := ((gadGraph d (m p) (hm p)).neighborFinset endZ).image (fsGadEmbed pairA pairB m p)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    rcases Finset.mem_image.mp hv₁ with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨z, hz, heq⟩
    rw [SimpleGraph.mem_neighborFinset] at hz
    induction z using gadVert_cases with
    | hL =>
      cases hb : b <;> simp only [endZ, hb, ↓reduceIte, Bool.false_eq_true] at hz
      · exact absurd hz (gadGraph_adj_left_left (hm p))
      · exact absurd hz (gadGraph_adj_right_left (hm p))
    | hR =>
      cases hb : b <;> simp only [endZ, hb, ↓reduceIte, Bool.false_eq_true] at hz
      · exact absurd hz (gadGraph_adj_left_right (hm p))
      · exact absurd hz (gadGraph_adj_right_right (hm p))
    | hM l j => rw [fsGadEmbed_layer] at heq; exact absurd heq Sum.inr_ne_inl
  have hmem : (fsGraph pairA pairB m hm).neighborFinset (Sum.inl (s, aryTreeLeaf d L idx)) =
      S₁ ∪ S₂ := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, S₁, S₂]
    rcases v with ⟨s', y⟩ | ⟨p', l', j'⟩
    · constructor
      · intro h; exact Or.inl ⟨y, h.2, congrArg Sum.inl (Prod.ext h.1 rfl)⟩
      · rintro (⟨y', hy', heq⟩ | ⟨z, hz, heq⟩)
        · rcases Prod.ext_iff.mp (Sum.inl.inj heq) with ⟨rfl, rfl⟩; exact ⟨rfl, hy'⟩
        · have h1 := (fsGraph_adj_gadEmbed_iff pairEquiv hpA hpB hm p endZ z).mpr hz
          rwa [hend, heq] at h1
    · constructor
      · intro h; rw [fsGraph_adj_inl_inr] at h; right
        rcases h with ⟨h1, h2, h0⟩ | ⟨h1, h2, htop⟩
        · rcases Prod.ext_iff.mp ((fsPairEquiv_unique pairEquiv hpA hpB).1
              (Prod.ext h1 (aryTreeLeaf_inj h2))) with ⟨hp', hb'⟩
          subst hp'; have hb'' : b = false := hb'.symm
          exact ⟨gadLayer l' j', by
            dsimp only [endZ]
            simp only [hb'', Bool.false_eq_true, ↓reduceIte]
            exact (gadGraph_adj_left_layer (hm p) l' j').mpr h0,
            fsGadEmbed_layer _ _ _ _ _ _⟩
        · rcases Prod.ext_iff.mp ((fsPairEquiv_unique pairEquiv hpA hpB).2
              (Prod.ext h1 (aryTreeLeaf_inj h2))) with ⟨hp', hb'⟩
          subst hp'; have hb'' : b = true := hb'.symm
          exact ⟨gadLayer l' j', by
            dsimp only [endZ]
            simp only [hb'', ↓reduceIte]
            exact (gadGraph_adj_right_layer (hm p) l' j').mpr htop,
            fsGadEmbed_layer _ _ _ _ _ _⟩
      · rintro (⟨_, _, heq⟩ | ⟨z, hz, heq⟩)
        · exact absurd heq Sum.inl_ne_inr
        · have h1 := (fsGraph_adj_gadEmbed_iff pairEquiv hpA hpB hm p endZ z).mpr hz
          rwa [hend, heq] at h1
  rw [SimpleGraph.degree, hmem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinjT,
    Finset.card_image_of_injective _ (fsGadEmbed_inj pairEquiv hpA hpB m p),
    SimpleGraph.degree, SimpleGraph.degree]

private lemma fsGraph_degree_layer {A : Type*} {d L numPairs : ℕ}
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p)
    (p : Fin numPairs) (l : Fin (2 * m p)) (j : Fin (d - 1))
    [inst : Fintype ((fsGraph pairA pairB m hm).neighborSet (Sum.inr ⟨p, l, j⟩))] :
    @SimpleGraph.degree _ (fsGraph pairA pairB m hm) (Sum.inr ⟨p, l, j⟩) inst =
      (gadGraph d (m p) (hm p)).degree (gadLayer l j) := by
  classical
  have hmem : (fsGraph pairA pairB m hm).neighborFinset (Sum.inr ⟨p, l, j⟩) =
      ((gadGraph d (m p) (hm p)).neighborFinset (gadLayer l j)).image
        (fsGadEmbed pairA pairB m p) := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h; rcases v with ⟨s, x⟩ | ⟨p', l', j'⟩
      · rcases h with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, htop⟩
        · exact ⟨gadLeft d (m p), (gadGraph_adj_layer_left (hm p) l j).mpr h0,
            fsGadEmbed_left _ _ _ _⟩
        · exact ⟨gadRight d (m p), (gadGraph_adj_layer_right (hm p) l j).mpr htop,
            fsGadEmbed_right _ _ _ _⟩
      · rcases h with ⟨hp, hadj⟩; subst hp
        exact ⟨gadLayer l' j', hadj, fsGadEmbed_layer _ _ _ _ _ _⟩
    · rintro ⟨z, hz, rfl⟩; rw [← fsGadEmbed_layer pairA pairB m p l j]
      exact (fsGraph_adj_gadEmbed_iff pairEquiv hpA hpB hm p (gadLayer l j) z).mpr hz
  rw [SimpleGraph.degree, hmem,
    Finset.card_image_of_injective _ (fsGadEmbed_inj pairEquiv hpA hpB m p), SimpleGraph.degree]

private lemma fsFiniteVertexSum_eq_sum {A : Type*} [Fintype A] [DecidableEq A]
    {d L k numPairs : ℕ} (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    (u : FSVert A d L numPairs m) :
    finiteVertexSum (fsGraph pairA pairB m hm) (fsFlow hd D wVec pairA pairB inflow m i) u =
      ∑ v : FSVert A d L numPairs m, fsFlow hd D wVec pairA pairB inflow m i (u, v) := by
  classical
  rw [finiteVertexSum_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    split_ifs with h
    · rfl
    · exact (fsFlow_eq_zero_of_not_adj hd D wVec pairA pairB inflow hm i h).symm

private lemma fsFlow_vertexSum_tree {A : Type*} [Fintype A] [DecidableEq A]
    {d L k numPairs : ℕ} (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    (pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L))
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    (s : A) {x : AryTreeVert d L} (hx : x.1.1 < L) :
    finiteVertexSum (fsGraph pairA pairB m hm) (fsFlow hd D wVec pairA pairB inflow m i)
        (Sum.inl (s, x)) =
      (∑ y : AryTreeVert d L, aryTreeFlow d L (wVec s) x y i : ℝ) / (D : ℝ) := by
  rw [fsFiniteVertexSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  have hinl : (∑ s' : A, ∑ y : AryTreeVert d L,
      fsFlow hd D wVec pairA pairB inflow m i (Sum.inl (s, x), Sum.inl (s', y))) =
      (∑ y : AryTreeVert d L, aryTreeFlow d L (wVec s) x y i : ℝ) / (D : ℝ) := by
    rw [Finset.sum_eq_single s]
    · simp only [fsFlow, ↓reduceIte, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, ← Int.cast_sum]
    · intro s' _ hs'; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right hs'.symm
    · intro h; exact absurd (Finset.mem_univ s) h
  have hinr : (∑ p : Fin numPairs, ∑ x' : Fin (2 * m p) × Fin (d - 1),
      fsFlow hd D wVec pairA pairB inflow m i (Sum.inl (s, x), Sum.inr ⟨p, x'⟩)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun ⟨l, j⟩ _ ↦ by
      dsimp only [fsFlow]
      have hxne : ∀ idx : Fin ((d - 1) ^ L), x ≠ aryTreeLeaf d L idx := fun idx h ↦ by
        have := congrArg (fun z : AryTreeVert d L ↦ z.1.1) h
        simp only [aryTreeLeaf] at this; omega
      rw [ite_eq_right (fun h ↦ hxne _ h.2), ite_eq_right (fun h ↦ hxne _ h.2)]
  rw [hinl, hinr, add_zero]

private lemma fsFlow_vertexSum_leaf {A : Type*} [Fintype A] [DecidableEq A]
    {d L k numPairs : ℕ} (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    (hin_def : ∀ q i, inflow q i =
      ∑ y : AryTreeVert d L, aryTreeFlow d L (wVec q.1) y (aryTreeLeaf d L q.2) i)
    (hin_opp : ∀ p i, inflow (pairA p) i = -inflow (pairB p) i)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    (s : A) (idx : Fin ((d - 1) ^ L)) :
    finiteVertexSum (fsGraph pairA pairB m hm) (fsFlow hd D wVec pairA pairB inflow m i)
        (Sum.inl (s, aryTreeLeaf d L idx)) = 0 := by
  rw [fsFiniteVertexSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  have hinl : (∑ s' : A, ∑ y : AryTreeVert d L,
      fsFlow hd D wVec pairA pairB inflow m i
        (Sum.inl (s, aryTreeLeaf d L idx), Sum.inl (s', y))) =
      -((inflow (s, idx) i : ℝ) / (D : ℝ)) := by
    rw [Finset.sum_eq_single s]
    · simp only [fsFlow, ↓reduceIte]
      have hneg : ∀ y : AryTreeVert d L,
          (aryTreeFlow d L (wVec s) (aryTreeLeaf d L idx) y i : ℝ) / (D : ℝ) =
            -((aryTreeFlow d L (wVec s) y (aryTreeLeaf d L idx) i : ℝ) / (D : ℝ)) := fun y ↦ by
        rw [aryTreeFlow_antisymm, Pi.neg_apply, Int.cast_neg, neg_div]
      simp_rw [hneg, Finset.sum_neg_distrib, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Int.cast_sum, ← hin_def (s, idx) i]
    · intro s' _ hs'; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right hs'.symm
    · intro h; exact absurd (Finset.mem_univ s) h
  let pb := pairEquiv.symm (s, idx); let p := pb.1; let b := pb.2
  let endZ : GadVert d (m p) := if b then gadRight d (m p) else gadLeft d (m p)
  have hpb : pairEquiv (p, b) = (s, idx) := pairEquiv.apply_symm_apply (s, idx)
  have hend : fsGadEmbed pairA pairB m p endZ = Sum.inl (s, aryTreeLeaf d L idx) := by
    cases hb : b
    · simp only [endZ, hb, Bool.false_eq_true, ↓reduceIte, fsGadEmbed_left]
      have h1 : pairA p = (s, idx) := by rw [← hpA p, ← hb, hpb]
      rw [h1]
    · simp only [endZ, hb, ↓reduceIte, fsGadEmbed_right]
      have h1 : pairB p = (s, idx) := by rw [← hpB p, ← hb, hpb]
      rw [h1]
  have hinr : (∑ p' : Fin numPairs, ∑ x' : Fin (2 * m p') × Fin (d - 1),
      fsFlow hd D wVec pairA pairB inflow m i
        (Sum.inl (s, aryTreeLeaf d L idx), Sum.inr ⟨p', x'⟩)) =
      (inflow (s, idx) i : ℝ) / (D : ℝ) := by
    rw [Finset.sum_eq_single p]
    · rw [Fintype.sum_prod_type]
      have hterm : ∀ l' j', fsFlow hd D wVec pairA pairB inflow m i
            (Sum.inl (s, aryTreeLeaf d L idx), Sum.inr ⟨p, l', j'⟩) =
          ((inflow (pairA p) i : ℝ) / (D : ℝ)) * (fsGadUnitFlow hd endZ (gadLayer l' j') : ℝ) :=
        fun l' j' ↦ by
          rw [← hend, ← fsGadEmbed_layer pairA pairB m p l' j']
          exact fsFlow_gadEmbed hd D wVec pairEquiv hpA hpB inflow m hm i p endZ (gadLayer l' j')
      simp_rw [hterm, ← Finset.mul_sum]
      have hsub : (∑ l' : Fin (2 * m p), ∑ j' : Fin (d - 1),
            (fsGadUnitFlow hd endZ (gadLayer l' j') : ℝ)) =
          ∑ z : GadVert d (m p), (fsGadUnitFlow hd endZ z : ℝ) := by
        rw [fsSum_gadVert]
        have hL0 : fsGadUnitFlow hd endZ (gadLeft d (m p)) = 0 := by
          dsimp [endZ]; cases b
          · exact fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_left_left (hm p))
          · exact fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_right_left (hm p))
        have hR0 : fsGadUnitFlow hd endZ (gadRight d (m p)) = 0 := by
          dsimp [endZ]; cases b
          · exact fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_left_right (hm p))
          · exact fsGadUnitFlow_eq_zero_of_not_adj hd (hm p) (gadGraph_adj_right_right (hm p))
        rw [hL0, hR0]; simp
      rw [hsub, ← Int.cast_sum, fsGadUnitFlow_sum hd endZ]
      cases hb : b
      · have hA' : pairA p = (s, idx) := by rw [← hpA p, ← hb, hpb]
        simp [endZ, hb, hA']
      · have hB' : pairB p = (s, idx) := by rw [← hpB p, ← hb, hpb]
        simp only [endZ, hb, ↓reduceIte, gadRight_ne_gadLeft, Int.cast_neg, Int.cast_one, mul_neg,
          mul_one]
        rw [hin_opp p i, hB', Int.cast_neg, neg_div, neg_neg]
    · intro p' _ hp'; exact Finset.sum_eq_zero fun ⟨l', j'⟩ _ ↦ by
        dsimp only [fsFlow]
        rw [ite_eq_right fun h ↦ hp' (congrArg Prod.fst ((fsPairEquiv_unique pairEquiv hpA hpB).1
            (Prod.ext h.1 (aryTreeLeaf_inj h.2)))),
          ite_eq_right fun h ↦ hp' (congrArg Prod.fst ((fsPairEquiv_unique pairEquiv hpA hpB).2
            (Prod.ext h.1 (aryTreeLeaf_inj h.2))))]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hinl, hinr, neg_add_cancel]

private lemma fsFlow_vertexSum_layer {A : Type*} [Fintype A] [DecidableEq A]
    {d L k numPairs : ℕ} (hd : 3 ≤ d) (D : ℕ) (wVec : A → Fin k → ℤ)
    {pairA pairB : Fin numPairs → A × Fin ((d - 1) ^ L)}
    (pairEquiv : Fin numPairs × Bool ≃ A × Fin ((d - 1) ^ L))
    (hpA : ∀ p, pairEquiv (p, false) = pairA p)
    (hpB : ∀ p, pairEquiv (p, true) = pairB p)
    (inflow : A × Fin ((d - 1) ^ L) → Fin k → ℤ)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (i : Fin k)
    (p : Fin numPairs) (l : Fin (2 * m p)) (j : Fin (d - 1)) :
    finiteVertexSum (fsGraph pairA pairB m hm) (fsFlow hd D wVec pairA pairB inflow m i)
        (Sum.inr ⟨p, l, j⟩) = 0 := by
  rw [fsFiniteVertexSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_sigma]
  let qA : A × AryTreeVert d L := ((pairA p).1, aryTreeLeaf d L (pairA p).2)
  let qB : A × AryTreeVert d L := ((pairB p).1, aryTreeLeaf d L (pairB p).2)
  have hqAB : qA ≠ qB := fun h ↦ fsPairAB_ne pairEquiv hpA hpB p p
    (Prod.ext (Prod.ext_iff.mp h).1 (aryTreeLeaf_inj (Prod.ext_iff.mp h).2))
  have hinl : (∑ q : A × AryTreeVert d L,
      fsFlow hd D wVec pairA pairB inflow m i (Sum.inr ⟨p, l, j⟩, Sum.inl q)) =
      ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
        ((fsGadUnitFlow hd (gadLayer l j) (gadLeft d (m p)) : ℝ) +
          (fsGadUnitFlow hd (gadLayer l j) (gadRight d (m p)) : ℝ)) := by
    rw [← Finset.sum_subset (s₁ := {qA, qB}) (Finset.subset_univ _) (fun q _ hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        dsimp only [fsFlow]
        rw [ite_eq_right fun h ↦ hq.1 (Prod.ext h.1 h.2),
          ite_eq_right fun h ↦ hq.2 (Prod.ext h.1 h.2)]),
      Finset.sum_pair hqAB, ← fsGadEmbed_layer pairA pairB m p l j,
      ← fsGadEmbed_left pairA pairB m p, ← fsGadEmbed_right pairA pairB m p,
      fsFlow_gadEmbed hd D wVec pairEquiv hpA hpB inflow m hm i p (gadLayer l j) (gadLeft d (m p)),
      fsFlow_gadEmbed hd D wVec pairEquiv hpA hpB inflow m hm i p (gadLayer l j) (gadRight d (m p)),
      mul_add]
  have hinr : (∑ p' : Fin numPairs, ∑ x' : Fin (2 * m p') × Fin (d - 1),
      fsFlow hd D wVec pairA pairB inflow m i (Sum.inr ⟨p, l, j⟩, Sum.inr ⟨p', x'⟩)) =
      ((inflow (pairA p) i : ℝ) / (D : ℝ)) *
        ∑ l' : Fin (2 * m p), ∑ j' : Fin (d - 1),
          (fsGadUnitFlow hd (gadLayer l j) (gadLayer l' j') : ℝ) := by
    rw [Finset.sum_eq_single p]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ by dsimp only [fsFlow]; rw [dite_eq_left rfl]
    · intro p' _ hp'; exact Finset.sum_eq_zero fun ⟨l', j'⟩ _ ↦ by
        dsimp only [fsFlow]; exact dite_eq_right hp'.symm
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [hinl, hinr, ← mul_add,
    ← fsSum_gadVert (fun z ↦ (fsGadUnitFlow hd (gadLayer l j) z : ℝ)),
    ← Int.cast_sum, fsGadUnitFlow_sum hd (gadLayer l j)]
  simp [gadLayer_ne_gadLeft, gadLayer_ne_gadRight]

end Helpers

/-- Construction of a boundary surgery piece realizing `k` rational circulations `α` on `A`
and potential boundary values `potTarget`, with linear vertex bound and non-bipartiteness. -/
theorem exists_flowSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ι → V × V → ℚ}
    {K M_n D_n d k M D : ℕ} (lo hi : ℝ) (hd : 3 ≤ d)
    (hdeg : ∀ u, G.degree u = d) (hconn : G.Connected) (hnb : ¬ IsBipartiteGraph G)
    (hD : 0 < D) (A : Finset (CopyStub G β K M_n D_n)) (hA : Even A.card)
    {α : Fin k → V × V → ℝ}
    (_hα_anti : ∀ i u v, G.Adj u v → α i (v, u) = -α i (u, v))
    (hα_bound : ∀ i u v, G.Adj u v → |α i (u, v)| ≤ (M : ℝ))
    (hα_den : ∀ i u v, G.Adj u v → ∃ z : ℤ, α i (u, v) = (z : ℝ) / (D : ℝ))
    (hα_sum : ∀ i, ∑ s ∈ A, α i (s.1.1.1, s.1.2) = 0)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ) (L₀ : ℕ)
    (hpot_range : ∀ s ∈ A, ∀ b, potTarget s.1.1 b ∈ Set.Icc lo hi)
    (hpot_grad : ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ b,
      |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
    Nonempty (FlowSurgeryPiece G β K M_n D_n d k M D L₀ lo hi A α potTarget) := by
  classical
  let L : ℕ := aryTreeDepth d k M D
  have hL_two : 2 ≤ L := two_le_aryTreeDepth d k M D
  have hL_pos : 1 ≤ L := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  let wVec : ↥A → Fin k → ℤ := fun s i ↦
    Classical.choose (hα_den i s.1.1.1.1 s.1.1.2 (isCopyStub_iff.mp s.1.2).1)
  have hw_eq : ∀ (s : ↥A) (i : Fin k),
      α i (s.1.1.1.1, s.1.1.2) = (wVec s i : ℝ) / (D : ℝ) := fun s i ↦
    Classical.choose_spec (hα_den i s.1.1.1.1 s.1.1.2 (isCopyStub_iff.mp s.1.2).1)
  have hw_bound : ∀ (s : ↥A) (i : Fin k), (wVec s i).natAbs ≤ M * D := fun s i ↦ by
    have hb := hα_bound i s.1.1.1.1 s.1.1.2 (isCopyStub_iff.mp s.1.2).1
    rw [hw_eq s i, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos] at hb
    exact_mod_cast (show ((wVec s i).natAbs : ℝ) ≤ ((M * D : ℕ) : ℝ) by
      rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul]; exact hb)
  have hw_sum : ∀ i : Fin k, ∑ s : ↥A, wVec s i = 0 := fun i ↦ by
    have hs := hα_sum i
    rw [← Finset.sum_coe_sort A (fun s ↦ α i (s.1.1.1, s.1.2))] at hs
    simp_rw [hw_eq _ i, div_eq_mul_inv] at hs
    rw [← Finset.sum_mul, ← div_eq_mul_inv] at hs
    exact_mod_cast ((div_eq_zero_iff.mp hs).resolve_right hD_ne)
  have hw_l1 : ∀ s : ↥A, ∑ i : Fin k, (wVec s i).natAbs + 2 ≤ (d - 1) ^ L := fun s ↦ by
    have h1 : ∑ i : Fin k, (wVec s i).natAbs ≤ k * M * D :=
      (Finset.sum_le_sum fun i _ ↦ hw_bound s i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring)
    exact (Nat.add_le_add_right h1 2).trans (aryTreeDepth_bound hd k M D)
  obtain ⟨M_match⟩ := exists_stubLeafMatching hd rfl A hA wVec hw_bound hw_sum
  have hex_nb : ∀ u : V, ∃ v : V, G.Adj u v := fun u ↦ by
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (G.mem_neighborFinset u v).mp hv⟩
  let pick : V → V := fun u ↦ Classical.choose (hex_nb u)
  have hpick : ∀ u : V, G.Adj u (pick u) := fun u ↦ Classical.choose_spec (hex_nb u)
  let tHom : ↥A → aryTreeGraph d L →g G := fun s ↦ treeHom G pick hpick d L s.1.1.2
  have hoddw : ∀ p : Fin M_match.numPairs,
      ∃ (mp : ℕ) (wp : G.Walk (tHom (M_match.pairA p).1 (aryTreeLeaf d L (M_match.pairA p).2))
          (tHom (M_match.pairB p).1 (aryTreeLeaf d L (M_match.pairB p).2))),
        max L₀ 1 ≤ mp ∧ mp ≤ max L₀ 1 + 2 * Fintype.card V ∧ wp.length = 2 * mp + 1 :=
    fun p ↦ exists_oddWalk_boundedLen hconn hnb L₀ _ _
  let m : Fin M_match.numPairs → ℕ := fun p ↦ Classical.choose (hoddw p)
  let wWalk : ∀ p : Fin M_match.numPairs,
      G.Walk (tHom (M_match.pairA p).1 (aryTreeLeaf d L (M_match.pairA p).2))
        (tHom (M_match.pairB p).1 (aryTreeLeaf d L (M_match.pairB p).2)) :=
    fun p ↦ Classical.choose (Classical.choose_spec (hoddw p))
  have hm_ge : ∀ p, max L₀ 1 ≤ m p :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hoddw p))).1
  have hm_le : ∀ p, m p ≤ max L₀ 1 + 2 * Fintype.card V :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hoddw p))).2.1
  have hm_le_inst (instV : Fintype V) (p : Fin M_match.numPairs) :
      m p ≤ max L₀ 1 + 2 * @Fintype.card V instV := by
    convert hm_le p
  have hw_len : ∀ p, (wWalk p).length = 2 * m p + 1 :=
    fun p ↦ (Classical.choose_spec (Classical.choose_spec (hoddw p))).2.2
  have hm_pos : ∀ p, 1 ≤ m p := fun p ↦ (le_max_right L₀ 1).trans (hm_ge p)
  let Vert := FSVert (↥A) d L M_match.numPairs m
  let ftVert : Fintype Vert := inferInstance
  let decVert : DecidableEq Vert := Classical.decEq Vert
  let gr : SimpleGraph Vert := fsGraph M_match.pairA M_match.pairB m hm_pos
  let decGr : DecidableRel gr.Adj := Classical.decRel gr.Adj
  let port : ↥A → Vert := fun s ↦ Sum.inl (s, aryTreeRoot d L)
  have hport_inj : Function.Injective port := fun _ _ h ↦ congrArg Prod.fst (Sum.inl.inj h)
  let inflow : ↥A × Fin ((d - 1) ^ L) → Fin k → ℤ := fun q i ↦
    ∑ y : AryTreeVert d L, aryTreeFlow d L (wVec q.1) y (aryTreeLeaf d L q.2) i
  let fl : Fin k → Vert × Vert → ℝ :=
    fsFlow hd D wVec M_match.pairA M_match.pairB inflow m
  let pt : ι → Vert → ℝ := fun b ↦
    fsPot M_match.pairA M_match.pairB m (fun s ↦ potTarget s.1.1.1 b)
  refine ⟨{
    Vert := Vert, fintypeVert := ftVert, decEqVert := decVert, graph := gr, decRelGraph := decGr
    port := port, port_inj := hport_inj
    deg_port := fun s ↦ ?_, deg_other := fun u hu ↦ ?_, reach_port := fun u ↦ ?_,
    hom := fsHom M_match.pairA M_match.pairB hm_pos tHom wWalk hw_len
    hom_port := fun s ↦ treeHom_root G pick hpick d L s.1.1.2
    flow := fl
    flow_antisymm := fun i u v ↦
      fsFlow_antisymm hd D wVec M_match.pairA M_match.pairB inflow m i u v
    flow_eq_zero_of_not_adj := fun i u v hnot ↦
      fsFlow_eq_zero_of_not_adj hd D wVec M_match.pairA M_match.pairB inflow hm_pos i hnot
    flow_abs_le := fun i u v ↦ ?_, flow_denom := fun i u v ↦ ?_
    flow_port_sum := fun i s ↦ ?_, flow_other_sum := fun i u hu ↦ ?_
    pot := pt, pot_range := fun b u ↦ ?_, pot_port := fun _ _ ↦ rfl
    pot_grad := fun b u v huv ↦ ?_, card_le := fun {instV} ↦ ?_
    not_bipartite := fun hAne ↦ ?_
  }⟩
  · rw [fsGraph_degree_tree M_match.pairA M_match.pairB m hm_pos s
      (by rw [aryTreeRoot_def]; exact hL_pos)]
    exact aryTreeGraph_degree_root hd hL_pos
  · rcases u with ⟨s, x⟩ | ⟨p, l, j⟩
    · by_cases hxL : x.1.1 < L
      · have hx0 : 0 < x.1.1 := by
          by_contra h0; have hx0' : x.1.1 = 0 := by omega
          rcases x with ⟨t, idx⟩
          have ht0 : t = 0 := Fin.ext (by dsimp at hx0'; exact hx0')
          subst ht0
          have hidx : idx = ⟨0, by simp⟩ := Fin.ext (by
            have hlt : idx.1 < 1 := by simpa using idx.2
            dsimp; omega)
          have hrt : (⟨0, idx⟩ : AryTreeVert d L) = aryTreeRoot d L := by
            rw [aryTreeRoot_def, hidx]
          exact hu s (by dsimp [port]; rw [hrt])
        rw [fsGraph_degree_tree M_match.pairA M_match.pairB m hm_pos s hxL]
        exact aryTreeGraph_degree_internal hd hx0 hxL
      · have hxL' : x.1.1 = L := by have := x.1.2; omega
        rcases x with ⟨⟨t, ht⟩, idx⟩; dsimp only at hxL'; subst hxL'
        change @SimpleGraph.degree _ gr (Sum.inl (s, aryTreeLeaf d L idx)) _ = d
        rw [fsGraph_degree_leaf M_match.pairEquiv M_match.pairEquiv_false
          M_match.pairEquiv_true m hm_pos s idx, aryTreeGraph_degree_leaf hd hL_pos rfl]
        cases hb : (M_match.pairEquiv.symm (s, idx)).2
        · rw [ite_eq_right Bool.false_ne_true, gadGraph_degree_leftEnd]; omega
        · rw [ite_eq_left rfl, gadGraph_degree_rightEnd]; omega
    · rw [fsGraph_degree_layer M_match.pairEquiv M_match.pairEquiv_false
        M_match.pairEquiv_true m hm_pos p l j]
      exact gadGraph_degree_layer (by omega) (hm_pos p) l j
  · rcases u with ⟨s, x⟩ | ⟨p, l, j⟩
    · obtain ⟨w, _⟩ := aryTreeRootToVertWalk x.1.1 x.1.2 x.2
      exact ⟨s, ⟨w.map (fsTreeHom M_match.pairA M_match.pairB m hm_pos s)⟩⟩
    · let q := M_match.pairA p
      obtain ⟨w₁, _⟩ := aryTreeRootToLeafWalk (d := d) (L := L) q.2
      have hr₁ : gr.Reachable (port q.1) (Sum.inl (q.1, aryTreeLeaf d L q.2)) :=
        ⟨w₁.map (fsTreeHom M_match.pairA M_match.pairB m hm_pos q.1)⟩
      obtain ⟨w₂⟩ := (gadGraph_connected (by omega : 2 ≤ d) (hm_pos p))
        (gadLeft d (m p)) (gadLayer l j)
      have hr₂ : gr.Reachable (Sum.inl (q.1, aryTreeLeaf d L q.2)) (Sum.inr ⟨p, l, j⟩) := by
        rw [← fsGadEmbed_left M_match.pairA M_match.pairB m p,
          ← fsGadEmbed_layer M_match.pairA M_match.pairB m p l j]
        exact ⟨w₂.map (fsGadHom M_match.pairEquiv M_match.pairEquiv_false
          M_match.pairEquiv_true hm_pos p)⟩
      exact ⟨q.1, hr₁.trans hr₂⟩
  · have hinflow_le : ∀ q (i : Fin k), |inflow q i| ≤ M * D := fun q i ↦ by
      by_cases hM : M = 0
      · have hw0 : ∀ y, aryTreeFlow d L (wVec q.1) y (aryTreeLeaf d L q.2) i = 0 := fun y ↦ by
          have habs := abs_aryTreeFlow_le d L (wVec q.1) y (aryTreeLeaf d L q.2) i
          have hwz : wVec q.1 i = 0 :=
            Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa [hM] using hw_bound q.1 i))
          rw [hwz, abs_zero] at habs; exact abs_nonpos_iff.mp habs
        simp [inflow, hw0, hM]
      · have hMD : (1 : ℤ) ≤ M * D := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hM) hD)
        have hunit := aryTreeFlow_leaf_unit_or_zero hd hL_pos (wVec q.1)
          (by have := hw_l1 q.1; omega) (x := aryTreeLeaf d L q.2) rfl
        have h1 : |inflow q i| ≤ 1 := by
          rcases hunit with hz | ⟨i₀, h1 | h1, hoth⟩
          · simp [inflow, hz i]
          · by_cases hi : i = i₀ <;> [subst hi; simp [inflow, hoth i hi]]
            simp [inflow, h1]
          · by_cases hi : i = i₀ <;> [subst hi; simp [inflow, hoth i hi]]
            simp [inflow, h1]
        exact h1.trans hMD
    have hmul_le : ∀ p (z₁ z₂ : GadVert d (m p)),
        |((inflow (M_match.pairA p) i : ℝ) / (D : ℝ)) * (fsGadUnitFlow hd z₁ z₂ : ℝ)| ≤
          (M : ℝ) := fun p z₁ z₂ ↦ by
      rw [abs_mul, abs_div, abs_of_pos hD_pos]
      have hinf : |(inflow (M_match.pairA p) i : ℝ)| / (D : ℝ) ≤ (M : ℝ) := by
        rw [div_le_iff₀ hD_pos]; exact_mod_cast hinflow_le (M_match.pairA p) i
      have hg1 : |(fsGadUnitFlow hd z₁ z₂ : ℝ)| ≤ 1 := by
        exact_mod_cast abs_fsGadUnitFlow_le hd z₁ z₂
      calc |(inflow (M_match.pairA p) i : ℝ)| / (D : ℝ) * |(fsGadUnitFlow hd z₁ z₂ : ℝ)|
          ≤ (M : ℝ) * 1 := mul_le_mul hinf hg1 (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (M : ℝ) := mul_one _
    rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
    · dsimp only [fl, fsFlow]; split_ifs with hs
      · rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
        have h1 := abs_aryTreeFlow_le d L (wVec s₁) x₁ x₂ i
        have h2 : |wVec s₁ i| ≤ (M * D : ℕ) := by
          rw [← Int.natCast_natAbs, Int.ofNat_le]; exact hw_bound s₁ i
        exact_mod_cast h1.trans h2
      · simp
    · dsimp only [fl, fsFlow]; split_ifs <;> [exact hmul_le p₂ _ _; exact hmul_le p₂ _ _; simp]
    · dsimp only [fl, fsFlow]; split_ifs <;> [exact hmul_le p₁ _ _; exact hmul_le p₁ _ _; simp]
    · dsimp only [fl, fsFlow]; split_ifs <;> [exact hmul_le p₁ _ _; simp]
  · have hmul_den : ∀ (z₁ z₂ : ℤ),
        ∃ z : ℤ, ((z₁ : ℝ) / (D : ℝ)) * (z₂ : ℝ) = (z : ℝ) / (D : ℝ) :=
      fun z₁ z₂ ↦ ⟨z₁ * z₂, by push_cast; ring⟩
    rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
    · dsimp only [fl, fsFlow]; split_ifs
      · exact ⟨aryTreeFlow d L (wVec s₁) x₁ x₂ i, rfl⟩
      · exact ⟨0, by simp⟩
    · dsimp only [fl, fsFlow]; split_ifs
      · exact hmul_den _ _
      · exact hmul_den _ _
      · exact ⟨0, by simp⟩
    · dsimp only [fl, fsFlow]; split_ifs
      · exact hmul_den _ _
      · exact hmul_den _ _
      · exact ⟨0, by simp⟩
    · dsimp only [fl, fsFlow]; split_ifs
      · exact hmul_den _ _
      · exact ⟨0, by simp⟩
  · rw [fsFlow_vertexSum_tree hd D wVec M_match.pairA M_match.pairB inflow hm_pos i s
      (by rw [aryTreeRoot_def]; exact hL_pos), ← Int.cast_sum, ← Finset.sum_apply,
      aryTreeFlow_root_sum hd hL_pos (wVec s) (by have := hw_l1 s; omega), hw_eq s i]
  · rcases u with ⟨s, x⟩ | ⟨p, l, j⟩
    · by_cases hxL : x.1.1 < L
      · have hx0 : 0 < x.1.1 := by
          by_contra h0; have hx0' : x.1.1 = 0 := by omega
          rcases x with ⟨t, idx⟩
          have ht0 : t = 0 := Fin.ext (by dsimp at hx0'; exact hx0')
          subst ht0
          have hidx : idx = ⟨0, by simp⟩ := Fin.ext (by
            have hlt : idx.1 < 1 := by simpa using idx.2
            dsimp; omega)
          have hrt : (⟨0, idx⟩ : AryTreeVert d L) = aryTreeRoot d L := by
            rw [aryTreeRoot_def, hidx]
          exact hu s (by dsimp [port]; rw [hrt])
        rw [fsFlow_vertexSum_tree hd D wVec M_match.pairA M_match.pairB inflow hm_pos i s hxL,
          ← Int.cast_sum, ← Finset.sum_apply,
          aryTreeFlow_internal_sum hd (wVec s) (by have := hw_l1 s; omega) hx0 hxL,
          Pi.zero_apply, Int.cast_zero, zero_div]
      · have hxL' : x.1.1 = L := by have := x.1.2; omega
        rcases x with ⟨⟨t, ht⟩, idx⟩; dsimp only at hxL'; subst hxL'
        exact fsFlow_vertexSum_leaf hd D wVec M_match.pairEquiv M_match.pairEquiv_false
          M_match.pairEquiv_true inflow (fun _ _ ↦ rfl) M_match.inflow_eq_neg hm_pos i s idx
    · exact fsFlow_vertexSum_layer hd D wVec M_match.pairEquiv M_match.pairEquiv_false
        M_match.pairEquiv_true inflow hm_pos i p l j
  · rcases u with ⟨s, _⟩ | ⟨p, l, j⟩
    · exact hpot_range s.1 s.2 b
    · exact gadLinearPotential_mem_Icc
        (hpot_range (M_match.pairA p).1.1 (M_match.pairA p).1.2 b)
        (hpot_range (M_match.pairB p).1.1 (M_match.pairB p).1.2 b) (gadLayer l j)
  · have hgrad_gad : ∀ p (z₁ z₂ : GadVert d (m p)),
        (gadGraph d (m p) (hm_pos p)).Adj z₁ z₂ →
        |pt b (fsGadEmbed M_match.pairA M_match.pairB m p z₂) -
          pt b (fsGadEmbed M_match.pairA M_match.pairB m p z₁)| ≤ (M_n : ℝ) := fun p z₁ z₂ hadj ↦ by
      simp only [pt, fsPot_gadEmbed]
      have h1 := abs_gadLinearPotential_sub_le (hm_pos p)
        (potTarget (M_match.pairA p).1.1.1.1 b) (potTarget (M_match.pairB p).1.1.1.1 b) hadj
      have hden : (0 : ℝ) < (2 * (m p : ℝ) + 1) := by positivity
      have hdiff := hpot_grad (M_match.pairA p).1.1 (M_match.pairA p).1.2
        (M_match.pairB p).1.1 (M_match.pairB p).1.2 b
      have hm_real : 2 * ((max L₀ 1 : ℕ) : ℝ) + 1 ≤ 2 * (m p : ℝ) + 1 := by
        have := hm_ge p; exact_mod_cast (by omega : 2 * max L₀ 1 + 1 ≤ 2 * m p + 1)
      have h2 : |potTarget (M_match.pairB p).1.1.1.1 b -
          potTarget (M_match.pairA p).1.1.1.1 b| / (2 * (m p : ℝ) + 1) ≤ (M_n : ℝ) := by
        rw [div_le_iff₀ hden]
        calc |potTarget (M_match.pairB p).1.1.1.1 b - potTarget (M_match.pairA p).1.1.1.1 b|
            ≤ (2 * ((max L₀ 1 : ℕ) : ℝ) + 1) * (M_n : ℝ) := hdiff
          _ ≤ (2 * (m p : ℝ) + 1) * (M_n : ℝ) :=
              mul_le_mul_of_nonneg_right hm_real (Nat.cast_nonneg _)
          _ = (M_n : ℝ) * (2 * (m p : ℝ) + 1) := mul_comm _ _
      exact h1.trans h2
    rcases u with ⟨s₁, x₁⟩ | ⟨p₁, l₁, j₁⟩ <;> rcases v with ⟨s₂, x₂⟩ | ⟨p₂, l₂, j₂⟩
    · rcases huv with ⟨rfl, _⟩; simp [pt, fsPot]
    · rcases huv with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, htop⟩
      · simpa [fsGadEmbed_left, fsGadEmbed_layer] using hgrad_gad p₂ _ _
          ((gadGraph_adj_left_layer (hm_pos p₂) l₂ j₂).mpr h0)
      · simpa [fsGadEmbed_right, fsGadEmbed_layer] using hgrad_gad p₂ _ _
          ((gadGraph_adj_right_layer (hm_pos p₂) l₂ j₂).mpr htop)
    · rcases huv with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, htop⟩
      · simpa [fsGadEmbed_layer, fsGadEmbed_left] using hgrad_gad p₁ _ _
          ((gadGraph_adj_layer_left (hm_pos p₁) l₁ j₁).mpr h0)
      · simpa [fsGadEmbed_layer, fsGadEmbed_right] using hgrad_gad p₁ _ _
          ((gadGraph_adj_layer_right (hm_pos p₁) l₁ j₁).mpr htop)
    · rcases huv with ⟨hp, hadj⟩; subst hp
      simpa [fsGadEmbed_layer] using hgrad_gad p₁ _ _ hadj
  · let Mmax := max L₀ 1
    have hMmax : 1 ≤ Mmax := le_max_right _ _
    have htree_card : Fintype.card (AryTreeVert d L) ≤ (L + 1) * (d - 1) ^ L := by
      rw [Fintype.card_sigma]
      calc ∑ t : Fin (L + 1), Fintype.card (Fin ((d - 1) ^ t.1))
          = ∑ t : Fin (L + 1), (d - 1) ^ t.1 := by simp
        _ ≤ ∑ _ : Fin (L + 1), (d - 1) ^ L :=
            Finset.sum_le_sum fun t _ ↦ Nat.pow_le_pow_right (by omega) (by omega)
        _ = (L + 1) * (d - 1) ^ L := by simp
    have hpairs : 2 * M_match.numPairs = A.card * (d - 1) ^ L := by
      have hc := Fintype.card_congr M_match.pairEquiv
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hc
      linarith
    have hgad_card :
        Fintype.card (Σ p : Fin M_match.numPairs, Fin (2 * m p) × Fin (d - 1)) ≤
          (d - 1) ^ L * (1 + 2 * Fintype.card V) * (d - 1) * Mmax * A.card := by
      rw [Fintype.card_sigma]
      have hm_mul : ∀ p, m p ≤ (1 + 2 * Fintype.card V) * Mmax := fun p ↦ by
        have h1 : m p ≤ Mmax + 2 * Fintype.card V := hm_le_inst instV p
        have h2 : 2 * Fintype.card V ≤ 2 * Fintype.card V * Mmax :=
          Nat.le_mul_of_pos_right _ hMmax
        nlinarith
      calc ∑ p : Fin M_match.numPairs, Fintype.card (Fin (2 * m p) × Fin (d - 1))
          = ∑ p : Fin M_match.numPairs, 2 * m p * (d - 1) := by simp [mul_assoc]
        _ ≤ ∑ _ : Fin M_match.numPairs, 2 * ((1 + 2 * Fintype.card V) * Mmax) * (d - 1) :=
            Finset.sum_le_sum fun p _ ↦
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hm_mul p))
        _ = (2 * M_match.numPairs) * (1 + 2 * Fintype.card V) * (d - 1) * Mmax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ = (d - 1) ^ L * (1 + 2 * Fintype.card V) * (d - 1) * Mmax * A.card := by
            rw [hpairs]; ring
    have htree_mul : A.card * Fintype.card (AryTreeVert d L) ≤
        (L + 1) * (d - 1) ^ L * Mmax * A.card := by
      calc A.card * Fintype.card (AryTreeVert d L)
          ≤ A.card * ((L + 1) * (d - 1) ^ L) := Nat.mul_le_mul_left _ htree_card
        _ ≤ (A.card * ((L + 1) * (d - 1) ^ L)) * Mmax := Nat.le_mul_of_pos_right _ hMmax
        _ = (L + 1) * (d - 1) ^ L * Mmax * A.card := by ring
    change Fintype.card Vert ≤ flowSurgeryVertBound d k M D (Fintype.card V) * Mmax * A.card
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, flowSurgeryVertBound_def]
    exact (Nat.add_le_add htree_mul hgad_card).trans_eq (by dsimp only [L]; ring)
  · obtain ⟨p₀, hp₀_same, _⟩ := M_match.has_same_stub_zero_pair hAne
    let s₀ := (M_match.pairA p₀).1
    obtain ⟨wA, hwA⟩ := aryTreeRootToLeafWalk (L := L) (M_match.pairA p₀).2
    obtain ⟨wB, hwB⟩ := aryTreeRootToLeafWalk (L := L) (M_match.pairB p₀).2
    obtain ⟨wG, hwG⟩ := gadSpineWalk hd (hm_pos p₀)
    let fT := fsTreeHom M_match.pairA M_match.pairB m hm_pos s₀
    let fG := fsGadHom M_match.pairEquiv M_match.pairEquiv_false
      M_match.pairEquiv_true hm_pos p₀
    let w1 : gr.Walk (Sum.inl (s₀, aryTreeRoot d L))
        (Sum.inl (s₀, aryTreeLeaf d L (M_match.pairA p₀).2)) := wA.map fT
    have hw2_l : fG (gadLeft d (m p₀)) =
        Sum.inl (s₀, aryTreeLeaf d L (M_match.pairA p₀).2) := by
      change fsGadEmbed _ _ _ _ _ = _; exact fsGadEmbed_left _ _ _ _
    have hw2_r : fG (gadRight d (m p₀)) =
        Sum.inl (s₀, aryTreeLeaf d L (M_match.pairB p₀).2) := by
      change fsGadEmbed _ _ _ _ _ = _; rw [fsGadEmbed_right, ← hp₀_same]
    let w2 : gr.Walk (Sum.inl (s₀, aryTreeLeaf d L (M_match.pairA p₀).2))
        (Sum.inl (s₀, aryTreeLeaf d L (M_match.pairB p₀).2)) :=
      (wG.map fG).copy hw2_l hw2_r
    let w3 : gr.Walk (Sum.inl (s₀, aryTreeLeaf d L (M_match.pairB p₀).2))
        (Sum.inl (s₀, aryTreeRoot d L)) := (wB.map fT).reverse
    let cyc := (w1.append w2).append w3
    have hcyc_len : cyc.length = 2 * (L + m p₀) + 1 := by
      have hw1_len : w1.length = L := (SimpleGraph.Walk.length_map _ _).trans hwA
      have hw2_len : w2.length = 2 * m p₀ + 1 :=
        (SimpleGraph.Walk.length_copy _ _ _).trans ((SimpleGraph.Walk.length_map _ _).trans hwG)
      have hw3_len : w3.length = L :=
        (SimpleGraph.Walk.length_reverse _).trans ((SimpleGraph.Walk.length_map _ _).trans hwB)
      dsimp only [cyc]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        hw1_len, hw2_len, hw3_len]
      omega
    exact not_isBipartiteGraph_of_oddWalk cyc ⟨L + m p₀, hcyc_len⟩

end FlowSurgery

end Papers.arxiv_2512_17071
