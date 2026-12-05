module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.VertexCongestion
public import Papers.arxiv_2512_05779.HeegaardDiagram

/-!
# Kuperberg Tensor Network Graphs: Treewidth, Subcubic Degree, and Vertex Congestion

Formalization of the graph-theoretic core of Section 5 (`tensor.tex`) and Appendix E
(`app-kuperberg.tex`) of Kristóf Huszár and Clément Maria, *On Sparse Representations of
3-Manifolds* (`arXiv:2512.05779v2`), under standard Lean axioms: `OrientedHeegaardDiagram`,
$G_{\mathcal{K}}^\ast$, $G_{\mathcal{K}}$, Lemma 18 (`\label{lem:kuperberg-width}`, Eq. (3a)–(3b)),
sharpness at $\mathrm{tw} = 0$ (`s3GenusOneDiagram`), subcubic degree (`HasArcDegLeTwo`,
`maxDegree ≤ 3`), genuine `SimpleGraph.treeVertexCongestion` bounds, Theorem 15 pipeline bounds,
and checks on `oneTetTriangulation`, `twoTetTriangulation`, and
`rp3GenusOneDiagram`.

## Formalization notes

Lemma 18 (`tensor.tex` line 150, Eq. (3b)) states
$\mathrm{tw}(\mathcal{K}) \le 2\,\mathrm{tw}(\vec{\mathcal{D}})$. Appendix E
(`app-kuperberg.tex` lines 13–15) gives bags of size $2|B_i| \le 2(\mathrm{tw}(\vec{\mathcal{D}})
+ 1)$, hence width $2\,\mathrm{tw}(\vec{\mathcal{D}}) + 1$; at $\mathrm{tw}(\vec{\mathcal{D}})
= 0$, `s3GenusOneDiagram` has $\mathrm{tw}(G_{\mathcal{K}}^\ast) = 1 > 0$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. Oriented Heegaard Diagrams and Core Graph $G_{\mathcal{K}}^\ast$ -/

/-- Oriented Heegaard diagram $\vec{\mathcal{D}}$, extending `HeegaardDiagram` with crossing signs
and separated $\alpha$- and $\beta$-arc subgraphs. -/
@[ext]
structure OrientedHeegaardDiagram (Crossing AlphaCurve BetaCurve : Type*)
    [Fintype Crossing] [DecidableEq Crossing]
    [Fintype AlphaCurve] [DecidableEq AlphaCurve]
    [Fintype BetaCurve] [DecidableEq BetaCurve]
    extends HeegaardDiagram Crossing AlphaCurve BetaCurve where
  /-- Whether crossing `c` is negatively oriented (interposed $\mathsf{S}$-coupon). -/
  isNegativeCrossing : Crossing → Bool
  /-- Adjacency along $\alpha$-arcs. -/
  alphaGraph : SimpleGraph Crossing
  /-- Adjacency along $\beta$-arcs. -/
  betaGraph : SimpleGraph Crossing
  /-- Every $\alpha$-arc is an edge of `graph`. -/
  alphaGraph_le : alphaGraph ≤ graph
  /-- Every $\beta$-arc is an edge of `graph`. -/
  betaGraph_le : betaGraph ≤ graph
  /-- Endpoints of an $\alpha$-arc lie on the same $\alpha$-curve. -/
  alphaGraph_same_curve : ∀ ⦃u v : Crossing⦄, alphaGraph.Adj u v → alphaOf u = alphaOf v
  /-- Endpoints of a $\beta$-arc lie on the same $\beta$-curve. -/
  betaGraph_same_curve : ∀ ⦃u v : Crossing⦄, betaGraph.Adj u v → betaOf u = betaOf v

namespace HeegaardDiagram

/-- The doubled bag family `expandKuperbergBags B` on `Crossing × Bool`. -/
def expandKuperbergBags {Crossing I : Type*} (B : I → Set Crossing) (i : I) :
    Set (Crossing × Bool) := {x : Crossing × Bool | x.1 ∈ B i}

lemma expandKuperbergBags_def {Crossing I : Type*} (B : I → Set Crossing) (i : I) :
    expandKuperbergBags B i = {x : Crossing × Bool | x.1 ∈ B i} := by
  unfold expandKuperbergBags; rfl

@[simp, grind =] lemma mem_expandKuperbergBags_iff {Crossing I : Type*} {B : I → Set Crossing}
    {i : I} {x : Crossing × Bool} : x ∈ expandKuperbergBags B i ↔ x.1 ∈ B i := by
  rw [expandKuperbergBags_def]; rfl

@[simp] theorem ncard_expandKuperbergBags_eq_two_mul {Crossing I : Type*} [Finite Crossing]
    (B : I → Set Crossing) (i : I) : (expandKuperbergBags B i).ncard = 2 * (B i).ncard := by
  classical
  let _ : Fintype Crossing := Fintype.ofFinite Crossing
  let s : Finset Crossing := (Set.toFinite (B i)).toFinset
  have hs : (s : Set Crossing) = B i := Set.Finite.coe_toFinset _
  have hprod : expandKuperbergBags B i = ↑(s ×ˢ (Finset.univ : Finset Bool)) := by
    ext ⟨c, b⟩; simp [s]
  rw [hprod, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    ← Set.ncard_coe_finset, hs, mul_comm]

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : HeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Equip `D` with crossing signs `isNegativeCrossing`, inducing `alphaGraph` and `betaGraph`. -/
@[expose] def withCrossingSigns (isNegativeCrossing : Crossing → Bool) :
    OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve where
  toHeegaardDiagram := D
  isNegativeCrossing := isNegativeCrossing
  alphaGraph :=
    { Adj := fun u v ↦ D.graph.Adj u v ∧ D.alphaOf u = D.alphaOf v
      symm := ⟨fun _ _ ⟨ha, hα⟩ ↦ ⟨ha.symm, hα.symm⟩⟩
      loopless := ⟨fun x ⟨ha, _⟩ ↦ D.graph.loopless.irrefl x ha⟩ }
  betaGraph :=
    { Adj := fun u v ↦ D.graph.Adj u v ∧ D.betaOf u = D.betaOf v
      symm := ⟨fun _ _ ⟨hb, hβ⟩ ↦ ⟨hb.symm, hβ.symm⟩⟩
      loopless := ⟨fun x ⟨hb, _⟩ ↦ D.graph.loopless.irrefl x hb⟩ }
  alphaGraph_le _ _ h := h.1
  betaGraph_le _ _ h := h.1
  alphaGraph_same_curve _ _ h := h.2
  betaGraph_same_curve _ _ h := h.2

lemma withCrossingSigns_def (signs : Crossing → Bool) :
    (D.withCrossingSigns signs).toHeegaardDiagram = D ∧
      (D.withCrossingSigns signs).isNegativeCrossing = signs := ⟨rfl, rfl⟩

@[simp] lemma toHeegaardDiagram_withCrossingSigns (signs : Crossing → Bool) :
    (D.withCrossingSigns signs).toHeegaardDiagram = D := rfl

@[simp] lemma isNegativeCrossing_withCrossingSigns (signs : Crossing → Bool) :
    (D.withCrossingSigns signs).isNegativeCrossing = signs := rfl

@[simp, grind =] lemma alphaGraph_withCrossingSigns_adj_iff (signs : Crossing → Bool)
    {u v : Crossing} :
    (D.withCrossingSigns signs).alphaGraph.Adj u v ↔
      D.graph.Adj u v ∧ D.alphaOf u = D.alphaOf v := Iff.rfl

@[simp, grind =] lemma betaGraph_withCrossingSigns_adj_iff (signs : Crossing → Bool)
    {u v : Crossing} :
    (D.withCrossingSigns signs).betaGraph.Adj u v ↔
      D.graph.Adj u v ∧ D.betaOf u = D.betaOf v := Iff.rfl

instance instDecidableRelWithCrossingSignsAlphaGraphAdj [DecidableRel D.graph.Adj]
    (signs : Crossing → Bool) : DecidableRel (D.withCrossingSigns signs).alphaGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ (D.alphaGraph_withCrossingSigns_adj_iff signs).symm

instance instDecidableRelWithCrossingSignsBetaGraphAdj [DecidableRel D.graph.Adj]
    (signs : Crossing → Bool) : DecidableRel (D.withCrossingSigns signs).betaGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ (D.betaGraph_withCrossingSigns_adj_iff signs).symm

/-- Reduced Kuperberg core graph $G_{\mathcal{K}}^\ast$ of `D` on `Crossing × Bool`. -/
def kuperbergCoreGraph : SimpleGraph (Crossing × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = false ∧ y.2 = false ∧ D.graph.Adj x.1 y.1 ∧ D.alphaOf x.1 = D.alphaOf y.1) ∨
    (x.2 = true ∧ y.2 = true ∧ D.graph.Adj x.1 y.1 ∧ D.betaOf x.1 = D.betaOf y.1)
  symm := ⟨by rintro x y (⟨h1, h2⟩ | ⟨hx, hy, ha, hα⟩ | ⟨hx, hy, hb, hβ⟩)
              exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr (Or.inl ⟨hy, hx, ha.symm, hα.symm⟩),
                Or.inr (Or.inr ⟨hy, hx, hb.symm, hβ.symm⟩)]⟩
  loopless := ⟨by rintro x (⟨_, hne⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, hb, _⟩)
                  exacts [hne rfl, D.graph.loopless.irrefl x.1 ha,
                    D.graph.loopless.irrefl x.1 hb]⟩

@[simp, grind =] theorem kuperbergCoreGraph_adj_iff {x y : Crossing × Bool} :
    D.kuperbergCoreGraph.Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.2 = false ∧ y.2 = false ∧ D.graph.Adj x.1 y.1 ∧ D.alphaOf x.1 = D.alphaOf y.1) ∨
      (x.2 = true ∧ y.2 = true ∧ D.graph.Adj x.1 y.1 ∧ D.betaOf x.1 = D.betaOf y.1) := Iff.rfl

instance instDecidableRelKuperbergCoreGraphAdj [DecidableRel D.graph.Adj] :
    DecidableRel D.kuperbergCoreGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ D.kuperbergCoreGraph_adj_iff.symm

theorem kuperbergCoreGraph_adj_wire (c : Crossing) :
    D.kuperbergCoreGraph.Adj (c, false) (c, true) :=
  D.kuperbergCoreGraph_adj_iff.mpr (Or.inl ⟨rfl, Bool.false_ne_true⟩)

theorem isTreeDecomposition_kuperbergCoreGraph {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set Crossing} (hTD : D.graph.IsTreeDecomposition Tree B) :
    D.kuperbergCoreGraph.IsTreeDecomposition Tree (expandKuperbergBags B) := by
  refine ⟨hTD.isTree, ?_, ?_, fun ⟨c, _⟩ ↦ hTD.preconnected_fiber c⟩
  · ext ⟨c, b⟩; simp only [Set.mem_iUnion, mem_expandKuperbergBags_iff, Set.mem_univ, iff_true]
    exact hTD.exists_mem_of_vertex c
  · intro x y hadj; rw [D.kuperbergCoreGraph_adj_iff] at hadj
    rcases hadj with ⟨h1, -⟩ | ⟨-, -, hadj, -⟩ | ⟨-, -, hadj, -⟩
    · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex x.1
      exact ⟨i, hi, by rw [mem_expandKuperbergBags_iff, ← h1]; exact hi⟩
    exacts [hTD.exists_bag_of_adj hadj, hTD.exists_bag_of_adj hadj]

theorem isTreeDecompositionOfWidthLe_kuperbergCoreGraph {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set Crossing} {k : ℕ} (h : D.graph.IsTreeDecompositionOfWidthLe Tree B k) :
    D.kuperbergCoreGraph.IsTreeDecompositionOfWidthLe Tree (expandKuperbergBags B) (2 * k + 1) := by
  rcases h with ⟨hTD, hbags⟩
  refine ⟨D.isTreeDecomposition_kuperbergCoreGraph hTD, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
  rw [ncard_expandKuperbergBags_eq_two_mul]; have hle := (hbags i).2; omega

theorem treewidth_kuperbergCoreGraph_le :
    D.kuperbergCoreGraph.treewidth ≤ 2 * D.treewidth + 1 := by
  rw [HeegaardDiagram.treewidth_def, SimpleGraph.treewidth_le_iff]
  obtain ⟨m, Tree, B, hTD⟩ := D.graph.hasTreewidthLe_treewidth
  exact ⟨m, Tree, expandKuperbergBags B, D.isTreeDecompositionOfWidthLe_kuperbergCoreGraph hTD⟩

end HeegaardDiagram

/-! ### 2. Leaf Attachment and the Full Coupon Graph $G_{\mathcal{K}}$ (Lemma 18) -/

private def attachLeavesGraph {I S : Type*} (T : SimpleGraph I) (parent : S → I) :
    SimpleGraph (I ⊕ S) where
  Adj
    | .inl i, .inl j => T.Adj i j
    | .inl i, .inr s => i = parent s
    | .inr s, .inl i => i = parent s
    | .inr _, .inr _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private theorem isTree_attachLeavesGraph {I S : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (parent : S → I) : (attachLeavesGraph T parent).IsTree := by
  classical
  obtain ⟨i₀⟩ := hT.connected.nonempty; refine ⟨?_, ?_⟩
  · have to_i₀ : ∀ a : I ⊕ S, (attachLeavesGraph T parent).Reachable (.inl i₀) a
      | .inl i => let ⟨p⟩ := hT.connected i₀ i; ⟨p.map { toFun := Sum.inl, map_rel' := id }⟩
      | .inr s =>
        let ⟨p⟩ := hT.connected i₀ (parent s)
        (Reachable.map { toFun := Sum.inl, map_rel' := id } ⟨p⟩).trans
          (Adj.reachable (rfl : (attachLeavesGraph T parent).Adj (.inl (parent s)) (.inr s)))
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_i₀ a).symm.trans (to_i₀ b), ⟨.inl i₀⟩⟩
  · intro a c hc
    by_cases hleaf : ∃ s : S, Sum.inr s ∈ c.support
    · rcases hleaf with ⟨s, hs⟩
      have hc' := hc.rotate hs; let cr := c.rotate (.inr s) hs
      have h1 := cr.adj_snd hc'.not_nil; have h2 := cr.adj_penultimate hc'.not_nil
      have hsnd : cr.snd = .inl (parent s) := by
        rcases hs1 : cr.snd with i | s' <;> rw [hs1] at h1; exacts [congrArg Sum.inl h1, h1.elim]
      have hpen : cr.penultimate = .inl (parent s) := by
        rcases hp1 : cr.penultimate with i | s' <;> rw [hp1] at h2
        exacts [congrArg Sum.inl h2, h2.elim]
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · push Not at hleaf
      let L : Set (I ⊕ S) := {z | z.isLeft}
      have hsub : ∀ z ∈ c.support, z ∈ L := fun z hz ↦ by
        cases z with | inl _ => rfl | inr s => exact (hleaf s hz).elim
      let cL := c.induce L hsub
      have hcL : cL.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
      let f : (attachLeavesGraph T parent).induce L →g T :=
        { toFun := fun z ↦ z.1.getLeft z.2
          map_rel' := fun {z₁ z₂} hadj ↦ by
            rcases z₁ with ⟨i₁ | s₁, h₁⟩ <;> rcases z₂ with ⟨i₂ | s₂, h₂⟩ <;>
              cases h₁ <;> cases h₂; exact hadj }
      have hfinj : Function.Injective f := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂; exact Subtype.ext (congrArg Sum.inl heq)
      exact hT.isAcyclic (cL.map f) (hcL.map hfinj)

namespace OrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Number of crossings $|V(\vec{\mathcal{D}})|$. -/
@[expose] def numVertices : ℕ := D.toHeegaardDiagram.numVertices
lemma numVertices_def : D.numVertices = Fintype.card Crossing := rfl

/-- Treewidth $\mathrm{tw}(\vec{\mathcal{D}})$. -/
@[expose] noncomputable def treewidth : ℕ := D.toHeegaardDiagram.treewidth
lemma treewidth_def : D.treewidth = D.graph.treewidth := rfl

/-- Reduced Kuperberg core graph $G_{\mathcal{K}}^\ast$ using `D.alphaGraph` and `D.betaGraph`. -/
def kuperbergCoreGraph : SimpleGraph (Crossing × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = false ∧ y.2 = false ∧ D.alphaGraph.Adj x.1 y.1) ∨
    (x.2 = true ∧ y.2 = true ∧ D.betaGraph.Adj x.1 y.1)
  symm := ⟨by rintro x y (⟨h1, h2⟩ | ⟨hx, hy, ha⟩ | ⟨hx, hy, hb⟩)
              exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr (Or.inl ⟨hy, hx, ha.symm⟩),
                Or.inr (Or.inr ⟨hy, hx, hb.symm⟩)]⟩
  loopless := ⟨by rintro x (⟨_, hne⟩ | ⟨_, _, ha⟩ | ⟨_, _, hb⟩)
                  exacts [hne rfl, D.alphaGraph.loopless.irrefl x.1 ha,
                    D.betaGraph.loopless.irrefl x.1 hb]⟩

@[simp, grind =] theorem kuperbergCoreGraph_adj_iff {x y : Crossing × Bool} :
    D.kuperbergCoreGraph.Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.2 = false ∧ y.2 = false ∧ D.alphaGraph.Adj x.1 y.1) ∨
      (x.2 = true ∧ y.2 = true ∧ D.betaGraph.Adj x.1 y.1) := Iff.rfl

instance instDecidableRelKuperbergCoreGraphAdj
    [DecidableRel D.alphaGraph.Adj] [DecidableRel D.betaGraph.Adj] :
    DecidableRel D.kuperbergCoreGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ D.kuperbergCoreGraph_adj_iff.symm

theorem kuperbergCoreGraph_le_toHeegaardDiagram :
    D.kuperbergCoreGraph ≤ D.toHeegaardDiagram.kuperbergCoreGraph := by
  intro x y h; rw [kuperbergCoreGraph_adj_iff] at h
  rw [HeegaardDiagram.kuperbergCoreGraph_adj_iff]
  rcases h with h1 | ⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩
  exacts [Or.inl h1, Or.inr (Or.inl ⟨hx, hy, D.alphaGraph_le hadj, D.alphaGraph_same_curve hadj⟩),
    Or.inr (Or.inr ⟨hx, hy, D.betaGraph_le hadj, D.betaGraph_same_curve hadj⟩)]

theorem kuperbergCoreGraph_withCrossingSigns
    (D₀ : HeegaardDiagram Crossing AlphaCurve BetaCurve) (signs : Crossing → Bool) :
    (D₀.withCrossingSigns signs).kuperbergCoreGraph = D₀.kuperbergCoreGraph := by ext x y; simp

theorem treewidth_kuperbergCoreGraph_le :
    D.kuperbergCoreGraph.treewidth ≤ 2 * D.treewidth + 1 :=
  (SimpleGraph.treewidth_mono D.kuperbergCoreGraph_le_toHeegaardDiagram).trans
    D.toHeegaardDiagram.treewidth_kuperbergCoreGraph_le

/-- Negative crossings carrying an $\mathsf{S}$-coupon. -/
abbrev SCoupon : Type _ := {c : Crossing // D.isNegativeCrossing c = true}

/-- Vertex type $V(\mathcal{K}(\vec{\mathcal{D}}))$ of coupons in $\mathcal{K}$. -/
abbrev KuperbergCoupon : Type _ := (Crossing × Bool) ⊕ D.SCoupon

/-- Number of multiplication coupons $\#\mathsf{M}$. -/
@[expose, nolint unusedArguments]
def numMCoupons (_ : OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve) : ℕ :=
  Fintype.card Crossing
lemma numMCoupons_def : D.numMCoupons = Fintype.card Crossing := rfl

/-- Number of comultiplication coupons $\#\mathsf{\Delta}$. -/
@[expose, nolint unusedArguments]
def numDCoupons (_ : OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve) : ℕ :=
  Fintype.card Crossing
lemma numDCoupons_def : D.numDCoupons = Fintype.card Crossing := rfl

/-- Number of antipode coupons $\#\mathsf{S}$. -/
@[expose] def numSCoupons : ℕ := Fintype.card D.SCoupon
lemma numSCoupons_def : D.numSCoupons = Fintype.card D.SCoupon := rfl

/-- Total number of coupons $|V(\mathcal{K}(\vec{\mathcal{D}}))|$. -/
@[expose] def numCoupons : ℕ := Fintype.card D.KuperbergCoupon
lemma numCoupons_def : D.numCoupons = Fintype.card D.KuperbergCoupon := rfl

theorem numCoupons_eq_sum : D.numCoupons = D.numMCoupons + D.numDCoupons + D.numSCoupons := by
  rw [numCoupons_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    numMCoupons_def, numDCoupons_def, numSCoupons_def]; ring

@[simp] theorem numMAndDCoupons_eq : D.numMCoupons + D.numDCoupons = 2 * D.numVertices := by
  rw [numMCoupons_def, numDCoupons_def, numVertices_def, two_mul]

theorem numSCoupons_le : D.numSCoupons ≤ D.numVertices := Fintype.card_subtype_le _

theorem numSCoupons_eq_numVertices_iff :
    D.numSCoupons = D.numVertices ↔ ∀ c : Crossing, D.isNegativeCrossing c = true := by
  rw [numSCoupons_def, numVertices_def, Fintype.card_subtype, ← Finset.card_univ,
    Finset.card_filter_eq_iff]; simp

/-- **Equation (3a) of Lemma 18**: $|V(\mathcal{K}(\vec{\mathcal{D}}))| \le
3\,|V(\vec{\mathcal{D}})|$. -/
theorem numCoupons_le_three_mul_numVertices : D.numCoupons ≤ 3 * D.numVertices := by
  have h1 := D.numCoupons_eq_sum; have h2 := D.numMAndDCoupons_eq; have h3 := D.numSCoupons_le
  omega

theorem numCoupons_eq_three_mul_numVertices_iff :
    D.numCoupons = 3 * D.numVertices ↔ ∀ c : Crossing, D.isNegativeCrossing c = true := by
  rw [← D.numSCoupons_eq_numVertices_iff, D.numCoupons_eq_sum, D.numMAndDCoupons_eq]; omega

/-- Full Kuperberg tensor network graph $G_{\mathcal{K}}$ on `D.KuperbergCoupon`. -/
def kuperbergFullGraph : SimpleGraph D.KuperbergCoupon where
  Adj
    | .inl x, .inl y => (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ D.isNegativeCrossing x.1 = false) ∨
        (x.2 = false ∧ y.2 = false ∧ D.alphaGraph.Adj x.1 y.1) ∨
        (x.2 = true ∧ y.2 = true ∧ D.betaGraph.Adj x.1 y.1)
    | .inl x, .inr s => x.1 = s.1
    | .inr s, .inl y => s.1 = y.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | s) (y | s') h
    · rcases h with ⟨h1, h2, hp⟩ | ⟨hx, hy, ha⟩ | ⟨hx, hy, hb⟩
      exacts [Or.inl ⟨h1.symm, h2.symm, h1 ▸ hp⟩, Or.inr (Or.inl ⟨hy, hx, ha.symm⟩),
        Or.inr (Or.inr ⟨hy, hx, hb.symm⟩)]
    exacts [h.symm, h.symm, h]⟩
  loopless := ⟨by
    rintro (x | _) h
    · rcases h with ⟨_, hne, _⟩ | ⟨_, _, ha⟩ | ⟨_, _, hb⟩
      exacts [hne rfl, D.alphaGraph.loopless.irrefl x.1 ha, D.betaGraph.loopless.irrefl x.1 hb]
    · exact h⟩

@[simp, grind =] theorem kuperbergFullGraph_adj_iff {u v : D.KuperbergCoupon} :
    D.kuperbergFullGraph.Adj u v ↔
      match u, v with
      | .inl x, .inl y => (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ D.isNegativeCrossing x.1 = false) ∨
          (x.2 = false ∧ y.2 = false ∧ D.alphaGraph.Adj x.1 y.1) ∨
          (x.2 = true ∧ y.2 = true ∧ D.betaGraph.Adj x.1 y.1)
      | .inl x, .inr s => x.1 = s.1
      | .inr s, .inl y => s.1 = y.1
      | .inr _, .inr _ => False := Iff.rfl

instance instDecidableRelKuperbergFullGraphAdj
    [DecidableRel D.alphaGraph.Adj] [DecidableRel D.betaGraph.Adj] :
    DecidableRel D.kuperbergFullGraph.Adj
  | .inl x, .inl y => decidable_of_iff _
      (D.kuperbergFullGraph_adj_iff (u := .inl x) (v := .inl y)).symm
  | .inl x, .inr s => decidable_of_iff _
      (D.kuperbergFullGraph_adj_iff (u := .inl x) (v := .inr s)).symm
  | .inr s, .inl y => decidable_of_iff _
      (D.kuperbergFullGraph_adj_iff (u := .inr s) (v := .inl y)).symm
  | .inr s₁, .inr s₂ => decidable_of_iff False
      (D.kuperbergFullGraph_adj_iff (u := .inr s₁) (v := .inr s₂)).symm

/-- Underlying crossing of a Kuperberg coupon. -/
@[expose] def couponCrossing : D.KuperbergCoupon → Crossing
  | .inl x => x.1 | .inr s => s.1

@[simp] lemma couponCrossing_inl (x : Crossing × Bool) : D.couponCrossing (.inl x) = x.1 := rfl
@[simp] lemma couponCrossing_inr (s : D.SCoupon) : D.couponCrossing (.inr s) = s.1 := rfl

private def botWirePartner (c : Crossing) : D.KuperbergCoupon :=
  if hc : D.isNegativeCrossing c = true then .inr ⟨c, hc⟩ else .inl (c, true)

private lemma couponCrossing_botWirePartner (c : Crossing) :
    D.couponCrossing (D.botWirePartner c) = c := by unfold botWirePartner; split_ifs <;> rfl

private theorem hasTreewidthLe_one_kuperbergFullGraph_of_eq_bot (hbot : D.graph = ⊥) :
    D.kuperbergFullGraph.HasTreewidthLe 1 := by
  let T₁ := attachLeavesGraph (⊥ : SimpleGraph Unit) (fun (_ : Crossing) ↦ ())
  let T₂ := attachLeavesGraph T₁ (fun (c : Crossing) ↦ Sum.inr c)
  have hT₂ : T₂.IsTree :=
    isTree_attachLeavesGraph (isTree_attachLeavesGraph IsTree.of_subsingleton _) _
  let X : (Unit ⊕ Crossing) ⊕ Crossing → Set D.KuperbergCoupon
    | .inl (.inl _) => ∅
    | .inl (.inr c) => {.inl (c, false), D.botWirePartner c}
    | .inr c => {.inl (c, true), D.botWirePartner c}
  have hcross : ∀ {t} {w : D.KuperbergCoupon}, w ∈ X t →
      t = .inl (.inr (D.couponCrossing w)) ∨ t = .inr (D.couponCrossing w) := by
    rintro ((_ | c) | c) w (rfl | rfl) <;> simp [D.couponCrossing_botWirePartner c]
  apply HasTreewidthLe.of_finite (T := T₂) (X := X)
  refine ⟨⟨hT₂, ?_, ?_, ?_⟩, ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases w with ⟨c, false | true⟩ | ⟨c, hc⟩
    exacts [⟨.inl (.inr c), Or.inl rfl⟩, ⟨.inr c, Or.inl rfl⟩,
      ⟨.inl (.inr c), Or.inr (by simp [botWirePartner, hc])⟩]
  · intro u v hadj; rw [kuperbergFullGraph_adj_iff] at hadj
    rcases u with ⟨c₁, b₁⟩ | ⟨c₁, hc₁⟩ <;> rcases v with ⟨c₂, b₂⟩ | ⟨c₂, hc₂⟩
    · rcases hadj with ⟨h1, h2, hpos⟩ | ⟨-, -, ha⟩ | ⟨-, -, hb⟩
      · dsimp at h1 h2 hpos; subst h1
        have hp : D.botWirePartner c₁ = .inl (c₁, true) := by simp [botWirePartner, hpos]
        cases b₁ <;> cases b₂; exacts [(h2 rfl).elim,
          ⟨.inl (.inr c₁), Or.inl rfl, Or.inr hp.symm⟩,
          ⟨.inl (.inr c₁), Or.inr hp.symm, Or.inl rfl⟩, (h2 rfl).elim]
      · exact False.elim (by have hg := D.alphaGraph_le ha; rw [hbot] at hg; exact hg)
      · exact False.elim (by have hg := D.betaGraph_le hb; rw [hbot] at hg; exact hg)
    · dsimp at hadj; subst hadj
      have hp : D.botWirePartner c₁ = .inr ⟨c₁, hc₂⟩ := by simp [botWirePartner, hc₂]
      cases b₁; exacts [⟨.inl (.inr c₁), Or.inl rfl, Or.inr hp.symm⟩,
        ⟨.inr c₁, Or.inl rfl, Or.inr hp.symm⟩]
    · dsimp at hadj; subst hadj
      have hp : D.botWirePartner c₁ = .inr ⟨c₁, hc₁⟩ := by simp [botWirePartner, hc₁]
      cases b₂; exacts [⟨.inl (.inr c₁), Or.inr hp.symm, Or.inl rfl⟩,
        ⟨.inr c₁, Or.inr hp.symm, Or.inl rfl⟩]
    · exact hadj.elim
  · intro w ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hadj_c (c : Crossing) : T₂.Adj (.inl (.inr c)) (.inr c) := rfl
    rcases hcross ht₁ with h₁ | h₁ <;> rcases hcross ht₂ with h₂ | h₂
    · have ht : t₁ = t₂ := h₁.trans h₂.symm; subst ht; exact Reachable.refl _
    · exact Adj.reachable (show T₂.Adj t₁ t₂ by rw [h₁, h₂]; exact hadj_c _)
    · exact Adj.reachable (show T₂.Adj t₁ t₂ by rw [h₁, h₂]; exact (hadj_c _).symm)
    · have ht : t₁ = t₂ := h₁.trans h₂.symm; subst ht; exact Reachable.refl _
  · rintro ((_ | c) | c); exacts [⟨Set.finite_empty, by simp [X]⟩,
      ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by simp)⟩,
      ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by simp)⟩]

private theorem hasTreewidthLe_kuperbergFullGraph_of_pos {I : Type*} [Finite I]
    {Tree : SimpleGraph I} {B : I → Set Crossing} {k : ℕ} (hk : 1 ≤ k)
    (h : D.graph.IsTreeDecompositionOfWidthLe Tree B k) :
    D.kuperbergFullGraph.HasTreewidthLe (2 * k + 1) := by
  classical
  rcases h with ⟨hTD, hbags⟩
  let parent : D.SCoupon → I := fun s ↦ (hTD.exists_mem_of_vertex s.1).choose
  have hparent (s : D.SCoupon) : s.1 ∈ B (parent s) :=
    (hTD.exists_mem_of_vertex s.1).choose_spec
  let Tplus : SimpleGraph (I ⊕ D.SCoupon) := attachLeavesGraph Tree parent
  let Xplus : I ⊕ D.SCoupon → Set D.KuperbergCoupon
    | .inl i => .inl '' HeegaardDiagram.expandKuperbergBags B i
    | .inr s => {.inl (s.1, false), .inl (s.1, true), .inr s}
  apply HasTreewidthLe.of_finite (T := Tplus) (X := Xplus)
  refine ⟨⟨isTree_attachLeavesGraph hTD.isTree parent, ?_, ?_, ?_⟩, ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases w with ⟨c, b⟩ | s
    · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex c; exact ⟨.inl i, (c, b), hi, rfl⟩
    · exact ⟨.inr s, Or.inr (Or.inr rfl)⟩
  · intro u v hadj; rw [kuperbergFullGraph_adj_iff] at hadj
    rcases u with x | s <;> rcases v with y | s'
    · rcases hadj with ⟨h1, -, -⟩ | ⟨-, -, ha⟩ | ⟨-, -, hb⟩
      · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex x.1
        exact ⟨.inl i, ⟨x, hi, rfl⟩,
          ⟨y, by rw [HeegaardDiagram.mem_expandKuperbergBags_iff, ← h1]; exact hi, rfl⟩⟩
      · obtain ⟨i, hxB, hyB⟩ := hTD.exists_bag_of_adj (D.alphaGraph_le ha)
        exact ⟨.inl i, ⟨x, hxB, rfl⟩, ⟨y, hyB, rfl⟩⟩
      · obtain ⟨i, hxB, hyB⟩ := hTD.exists_bag_of_adj (D.betaGraph_le hb)
        exact ⟨.inl i, ⟨x, hxB, rfl⟩, ⟨y, hyB, rfl⟩⟩
    · dsimp at hadj; rcases x with ⟨c, false | true⟩ <;> subst hadj
      exacts [⟨.inr s', Or.inl rfl, Or.inr (Or.inr rfl)⟩,
        ⟨.inr s', Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩]
    · dsimp at hadj; rcases y with ⟨c, false | true⟩ <;> subst hadj
      exacts [⟨.inr s, Or.inr (Or.inr rfl), Or.inl rfl⟩,
        ⟨.inr s, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩]
    · exact hadj.elim
  · rintro (⟨c, b⟩ | s)
    · have hmem_inl (i : I) : Sum.inl (c, b) ∈ Xplus (.inl i) ↔ c ∈ B i := by simp [Xplus]
      have hmem_inr (s : D.SCoupon) : Sum.inl (c, b) ∈ Xplus (.inr s) ↔ c = s.1 := by
        cases b <;> simp [Xplus]
      have liftInl {i₁ i₂ : I} (hi₁ : Sum.inl (c, b) ∈ Xplus (.inl i₁))
          (hi₂ : Sum.inl (c, b) ∈ Xplus (.inl i₂)) :
          (Tplus.induce {z | Sum.inl (c, b) ∈ Xplus z}).Reachable
            ⟨.inl i₁, hi₁⟩ ⟨.inl i₂, hi₂⟩ := by
        obtain ⟨p⟩ := hTD.preconnected_fiber c
          ⟨i₁, (hmem_inl i₁).mp hi₁⟩ ⟨i₂, (hmem_inl i₂).mp hi₂⟩
        let φ : Tree.induce {i | c ∈ B i} →g Tplus.induce {z | Sum.inl (c, b) ∈ Xplus z} :=
          { toFun := fun u ↦ ⟨.inl u.1, (hmem_inl u.1).mpr u.2⟩, map_rel' := id }
        exact ⟨p.map φ⟩
      have stepInr (s : D.SCoupon) (hs : Sum.inl (c, b) ∈ Xplus (.inr s)) :
          ∃ hi : Sum.inl (c, b) ∈ Xplus (.inl (parent s)),
            (Tplus.induce {z | Sum.inl (c, b) ∈ Xplus z}).Reachable
              ⟨.inr s, hs⟩ ⟨.inl (parent s), hi⟩ :=
        ⟨(hmem_inl (parent s)).mpr (((hmem_inr s).mp hs) ▸ hparent s), Adj.reachable rfl⟩
      rintro ⟨i₁ | s₁, hz₁⟩ ⟨i₂ | s₂, hz₂⟩
      · exact liftInl hz₁ hz₂
      · obtain ⟨hi₂, hr₂⟩ := stepInr s₂ hz₂; exact (liftInl hz₁ hi₂).trans hr₂.symm
      · obtain ⟨hi₁, hr₁⟩ := stepInr s₁ hz₁; exact hr₁.trans (liftInl hi₁ hz₂)
      · obtain ⟨hi₁, hr₁⟩ := stepInr s₁ hz₁; obtain ⟨hi₂, hr₂⟩ := stepInr s₂ hz₂
        exact hr₁.trans ((liftInl hi₁ hi₂).trans hr₂.symm)
    · have hset : {z : I ⊕ D.SCoupon | Sum.inr s ∈ Xplus z} = {.inr s} := by
        ext (i | s') <;> simp [Xplus, eq_comm]
      change (Tplus.induce {z : I ⊕ D.SCoupon | Sum.inr s ∈ Xplus z}).Preconnected
      rw [hset]; exact Preconnected.of_subsingleton
  · rintro (i | s)
    · refine ⟨Set.toFinite _, ?_⟩
      change (Sum.inl '' HeegaardDiagram.expandKuperbergBags B i).ncard ≤ (2 * k + 1) + 1
      rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        HeegaardDiagram.ncard_expandKuperbergBags_eq_two_mul]
      have hle := (hbags i).2; omega
    · refine ⟨Set.toFinite _, ?_⟩
      have hcard3 : (Xplus (.inr s)).ncard ≤ 3 := by
        dsimp [Xplus]; exact (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      omega

/-- **Equation (3b) of Lemma 18**: $\mathrm{tw}(G_{\mathcal{K}}) \le
2\,\mathrm{tw}(\vec{\mathcal{D}}) + 1$. -/
theorem treewidth_kuperbergFullGraph_le :
    D.kuperbergFullGraph.treewidth ≤ 2 * D.treewidth + 1 := by
  rw [SimpleGraph.treewidth_le_iff]
  by_cases h0 : D.treewidth = 0
  · rw [h0, mul_zero, zero_add]
    exact D.hasTreewidthLe_one_kuperbergFullGraph_of_eq_bot
      (SimpleGraph.treewidth_eq_zero_iff.mp (D.treewidth_def.symm.trans h0))
  · have hk : 1 ≤ D.treewidth := Nat.pos_of_ne_zero h0
    obtain ⟨m, Tree, B, hTD⟩ := D.graph.hasTreewidthLe_treewidth
    rw [← D.treewidth_def] at hTD; exact D.hasTreewidthLe_kuperbergFullGraph_of_pos hk hTD

/-- **Lemma 18 (`\label{lem:kuperberg-width}`, Equations (3a) and (3b))**. -/
theorem kuperberg_vertices_and_treewidth :
    D.numCoupons ≤ 3 * D.numVertices ∧
      D.kuperbergCoreGraph.treewidth ≤ 2 * D.treewidth + 1 ∧
      D.kuperbergFullGraph.treewidth ≤ 2 * D.treewidth + 1 :=
  ⟨D.numCoupons_le_three_mul_numVertices,
    D.treewidth_kuperbergCoreGraph_le, D.treewidth_kuperbergFullGraph_le⟩

end OrientedHeegaardDiagram

/-! ### 3. Sharpness at $\mathrm{tw}(\vec{\mathcal{D}}) = 0$ -/

theorem s3GenusOneDiagram_kuperbergCoreGraph_eq_top :
    s3GenusOneDiagram.kuperbergCoreGraph = (⊤ : SimpleGraph (ZMod 1 × Bool)) := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩; have hc : c₁ = c₂ := Subsingleton.elim c₁ c₂; subst hc
  simp only [HeegaardDiagram.kuperbergCoreGraph_adj_iff, top_adj, ne_eq, Prod.mk.injEq, true_and]
  refine ⟨?_, fun hne ↦ Or.inl hne⟩
  rintro (hne | ⟨_, _, hadj, _⟩ | ⟨_, _, hadj, _⟩)
  exacts [hne, False.elim (s3GenusOneDiagram.graph.loopless.irrefl c₁ hadj),
    False.elim (s3GenusOneDiagram.graph.loopless.irrefl c₁ hadj)]

@[simp] theorem s3GenusOneDiagram_kuperbergCoreGraph_treewidth_eq_one :
    s3GenusOneDiagram.kuperbergCoreGraph.treewidth = 1 := by
  rw [s3GenusOneDiagram_kuperbergCoreGraph_eq_top, SimpleGraph.treewidth_top,
    Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem not_s3GenusOneDiagram_kuperberg_treewidth_le_two_mul :
    ¬ (s3GenusOneDiagram.kuperbergCoreGraph.treewidth ≤ 2 * s3GenusOneDiagram.treewidth) := by
  rw [s3GenusOneDiagram_kuperbergCoreGraph_treewidth_eq_one, s3GenusOneDiagram_props.2.2]; decide

/-! ### 4. Subcubic Degree ($\Delta \le 3$) and Genuine Bienstock Vertex Congestion -/

private lemma degree_le_three_of_subset_insert_image {V U : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (w : V) (f : U → V)
    (hf : Function.Injective f) {S : Set U} (hS_fin : S.Finite) (hS_card : S.ncard ≤ 2)
    (hsub : G.neighborSet v ⊆ insert w (f '' S)) : G.degree v ≤ 3 := by
  rw [← SimpleGraph.ncard_neighborSet]
  have himg : (f '' S).ncard ≤ 2 := (Set.ncard_image_of_injective S hf).symm ▸ hS_card
  exact (Set.ncard_le_ncard hsub ((hS_fin.image f).insert w)).trans
    ((Set.ncard_insert_le w (f '' S)).trans (by omega))

private lemma treeVertexCongestion_le_nine_halves_of_maxDegree_le_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 3) :
    (G.treeVertexCongestion : ℚ) ≤ (9 / 2 : ℚ) * ((G.treewidth : ℚ) + 1) := by
  have hvc := SimpleGraph.treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one
    (K := ℚ) G
  have hdegQ : (G.maxDegree : ℚ) ≤ 3 := Nat.cast_le.mpr hdeg
  have htwQ : (0 : ℚ) ≤ (G.treewidth : ℚ) + 1 := by positivity
  calc (G.treeVertexCongestion : ℚ)
      ≤ (3 / 2 : ℚ) * (G.maxDegree : ℚ) * ((G.treewidth : ℚ) + 1) := hvc
    _ ≤ (3 / 2 : ℚ) * 3 * ((G.treewidth : ℚ) + 1) := by gcongr
    _ = (9 / 2 : ℚ) * ((G.treewidth : ℚ) + 1) := by ring

private lemma treeVertexCongestion_le_nine_rat_of_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {tw : ℕ}
    (hdeg : G.maxDegree ≤ 3) (htw : G.treewidth ≤ 2 * tw + 1) :
    (G.treeVertexCongestion : ℚ) ≤ 9 * ((tw : ℚ) + 1) := by
  have hvc := treeVertexCongestion_le_nine_halves_of_maxDegree_le_three G hdeg
  have htwQ : (G.treewidth : ℚ) ≤ 2 * (tw : ℚ) + 1 := by exact_mod_cast htw
  linarith

namespace HeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : HeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Every crossing `c` has at most $2$ neighbors in `D.graph` on each curve family. -/
def HasArcDegLeTwo : Prop :=
  ∀ c : Crossing,
    {u : Crossing | D.graph.Adj c u ∧ D.alphaOf u = D.alphaOf c}.ncard ≤ 2 ∧
      {u : Crossing | D.graph.Adj c u ∧ D.betaOf u = D.betaOf c}.ncard ≤ 2

lemma hasArcDegLeTwo_def : D.HasArcDegLeTwo =
    (∀ c : Crossing, {u : Crossing | D.graph.Adj c u ∧ D.alphaOf u = D.alphaOf c}.ncard ≤ 2 ∧
      {u : Crossing | D.graph.Adj c u ∧ D.betaOf u = D.betaOf c}.ncard ≤ 2) := by
  unfold HasArcDegLeTwo; rfl

theorem hasArcDegLeTwo_iff_card [DecidableRel D.graph.Adj] :
    D.HasArcDegLeTwo ↔ ∀ c : Crossing,
      (Finset.univ.filter (fun u ↦ D.graph.Adj c u ∧ D.alphaOf u = D.alphaOf c)).card ≤ 2 ∧
        (Finset.univ.filter (fun u ↦ D.graph.Adj c u ∧ D.betaOf u = D.betaOf c)).card ≤ 2 := by
  rw [hasArcDegLeTwo_def]; simp_rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]

theorem hasArcDegLeTwo_of_card_le_three (hcard : Fintype.card Crossing ≤ 3) :
    D.HasArcDegLeTwo := by
  classical
  rw [D.hasArcDegLeTwo_iff_card]; intro c
  have hle : ∀ p : Crossing → Prop, ∀ [DecidablePred p],
      (∀ u, p u → u ≠ c) → (Finset.univ.filter p).card ≤ 2 := fun p _ hp ↦ by
    have h1 := Finset.card_le_card (s := Finset.univ.filter p) (t := Finset.univ.erase c)
      (fun u hu ↦ Finset.mem_erase.mpr ⟨hp u (Finset.mem_filter.mp hu).2, Finset.mem_univ u⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at h1; omega
  exact ⟨hle _ fun _ h ↦ (D.graph.ne_of_adj h.1).symm,
    hle _ fun _ h ↦ (D.graph.ne_of_adj h.1).symm⟩

end HeegaardDiagram

namespace OrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Every crossing `c` has degree at most $2$ in both `D.alphaGraph` and `D.betaGraph`. -/
def HasArcDegLeTwo : Prop :=
  ∀ c : Crossing, (D.alphaGraph.neighborSet c).ncard ≤ 2 ∧ (D.betaGraph.neighborSet c).ncard ≤ 2

lemma hasArcDegLeTwo_def : D.HasArcDegLeTwo =
    (∀ c : Crossing,
      (D.alphaGraph.neighborSet c).ncard ≤ 2 ∧ (D.betaGraph.neighborSet c).ncard ≤ 2) := by
  unfold HasArcDegLeTwo; rfl

theorem hasArcDegLeTwo_withCrossingSigns
    (D₀ : HeegaardDiagram Crossing AlphaCurve BetaCurve) (h : D₀.HasArcDegLeTwo)
    (signs : Crossing → Bool) : (D₀.withCrossingSigns signs).HasArcDegLeTwo := by
  rw [hasArcDegLeTwo_def]; intro c
  have h1 : (D₀.withCrossingSigns signs).alphaGraph.neighborSet c =
      {u : Crossing | D₀.graph.Adj c u ∧ D₀.alphaOf u = D₀.alphaOf c} := by
    ext u; simp [SimpleGraph.mem_neighborSet, eq_comm]
  have h2 : (D₀.withCrossingSigns signs).betaGraph.neighborSet c =
      {u : Crossing | D₀.graph.Adj c u ∧ D₀.betaOf u = D₀.betaOf c} := by
    ext u; simp [SimpleGraph.mem_neighborSet, eq_comm]
  rw [h1, h2]; exact (D₀.hasArcDegLeTwo_def ▸ h) c

theorem degree_kuperbergCoreGraph_le_three [DecidableRel D.kuperbergCoreGraph.Adj]
    (h : D.HasArcDegLeTwo) (x : Crossing × Bool) : D.kuperbergCoreGraph.degree x ≤ 3 := by
  have hc := (hasArcDegLeTwo_def D ▸ h)
  rcases x with ⟨c, false | true⟩
  · refine degree_le_three_of_subset_insert_image D.kuperbergCoreGraph (c, true)
      (fun u ↦ (u, false)) (fun _ _ heq ↦ (Prod.mk.inj heq).1) (Set.toFinite _) (hc c).1 ?_
    intro ⟨u, b⟩ hu; rw [SimpleGraph.mem_neighborSet, D.kuperbergCoreGraph_adj_iff] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨-, hb, ha⟩ | ⟨hc', -⟩
    · cases b; exacts [(h2 rfl).elim, Set.mem_insert_iff.mpr (Or.inl (Prod.ext h1.symm rfl))]
    · subst hb; exact Set.mem_insert_of_mem _ ⟨u, ha, rfl⟩
    · cases hc'
  · refine degree_le_three_of_subset_insert_image D.kuperbergCoreGraph (c, false)
      (fun u ↦ (u, true)) (fun _ _ heq ↦ (Prod.mk.inj heq).1) (Set.toFinite _) (hc c).2 ?_
    intro ⟨u, b⟩ hu; rw [SimpleGraph.mem_neighborSet, D.kuperbergCoreGraph_adj_iff] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨hc', -⟩ | ⟨-, hb, hb'⟩
    · cases b; exacts [Set.mem_insert_iff.mpr (Or.inl (Prod.ext h1.symm rfl)), (h2 rfl).elim]
    · cases hc'
    · subst hb; exact Set.mem_insert_of_mem _ ⟨u, hb', rfl⟩

theorem maxDegree_kuperbergCoreGraph_le [DecidableRel D.kuperbergCoreGraph.Adj]
    (h : D.HasArcDegLeTwo) : D.kuperbergCoreGraph.maxDegree ≤ 3 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (D.degree_kuperbergCoreGraph_le_three h)

theorem degree_kuperbergFullGraph_le_three [DecidableRel D.kuperbergFullGraph.Adj]
    (h : D.HasArcDegLeTwo) (v : D.KuperbergCoupon) : D.kuperbergFullGraph.degree v ≤ 3 := by
  have hc := (hasArcDegLeTwo_def D ▸ h)
  rcases v with ⟨c, false | true⟩ | s
  · let w : D.KuperbergCoupon :=
      if hneg : D.isNegativeCrossing c = true then .inr ⟨c, hneg⟩ else .inl (c, true)
    refine degree_le_three_of_subset_insert_image D.kuperbergFullGraph w
      (fun u ↦ .inl (u, false)) (fun _ _ heq ↦ (Prod.mk.inj (Sum.inl.inj heq)).1)
      (Set.toFinite _) (hc c).1 ?_
    intro z hz; rw [SimpleGraph.mem_neighborSet, D.kuperbergFullGraph_adj_iff] at hz
    rcases z with ⟨u, b⟩ | s
    · rcases hz with ⟨h1, h2, hpos⟩ | ⟨-, hb, ha⟩ | ⟨hc', -⟩
      · cases b; exacts [(h2 rfl).elim,
          by dsimp at h1 hpos; subst h1; exact Set.mem_insert_iff.mpr (Or.inl (by simp [w, hpos]))]
      · subst hb; exact Set.mem_insert_of_mem _ ⟨u, ha, rfl⟩
      · cases hc'
    · dsimp at hz; subst hz; exact Set.mem_insert_iff.mpr (Or.inl (by simp [w, s.2]))
  · let w : D.KuperbergCoupon :=
      if hneg : D.isNegativeCrossing c = true then .inr ⟨c, hneg⟩ else .inl (c, false)
    refine degree_le_three_of_subset_insert_image D.kuperbergFullGraph w
      (fun u ↦ .inl (u, true)) (fun _ _ heq ↦ (Prod.mk.inj (Sum.inl.inj heq)).1)
      (Set.toFinite _) (hc c).2 ?_
    intro z hz; rw [SimpleGraph.mem_neighborSet, D.kuperbergFullGraph_adj_iff] at hz
    rcases z with ⟨u, b⟩ | s
    · rcases hz with ⟨h1, h2, hpos⟩ | ⟨hc', -⟩ | ⟨-, hb, hb'⟩
      · cases b; exacts [
          by dsimp at h1 hpos; subst h1; exact Set.mem_insert_iff.mpr (Or.inl (by simp [w, hpos])),
          (h2 rfl).elim]
      · cases hc'
      · subst hb; exact Set.mem_insert_of_mem _ ⟨u, hb', rfl⟩
    · dsimp at hz; subst hz; exact Set.mem_insert_iff.mpr (Or.inl (by simp [w, s.2]))
  · rw [← SimpleGraph.ncard_neighborSet]
    have hsub : D.kuperbergFullGraph.neighborSet (.inr s) ⊆
        {.inl (s.1, false), .inl (s.1, true)} := by
      intro z hz; rw [SimpleGraph.mem_neighborSet, D.kuperbergFullGraph_adj_iff] at hz
      rcases z with ⟨u, false | true⟩ | s'
      exacts [by dsimp at hz; subst hz; exact Set.mem_insert _ _,
        by dsimp at hz; subst hz; exact Set.mem_insert_of_mem _ rfl, hz.elim]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))

theorem maxDegree_kuperbergFullGraph_le [DecidableRel D.kuperbergFullGraph.Adj]
    (h : D.HasArcDegLeTwo) : D.kuperbergFullGraph.maxDegree ≤ 3 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (D.degree_kuperbergFullGraph_le_three h)

theorem treeVertexCongestion_kuperbergCoreGraph_le_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergCoreGraph.treeVertexCongestion : ℚ) ≤
      (9 / 2 : ℚ) * ((D.kuperbergCoreGraph.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_halves_of_maxDegree_le_three
    D.kuperbergCoreGraph (D.maxDegree_kuperbergCoreGraph_le h)

theorem treeVertexCongestion_kuperbergCoreGraph_le_nine_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergCoreGraph.treeVertexCongestion : ℚ) ≤ 9 * ((D.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_rat_of_bounds D.kuperbergCoreGraph
    (D.maxDegree_kuperbergCoreGraph_le h) D.treewidth_kuperbergCoreGraph_le

theorem treeVertexCongestion_kuperbergCoreGraph_le (h : D.HasArcDegLeTwo) :
    D.kuperbergCoreGraph.treeVertexCongestion ≤ 9 * (D.treewidth + 1) := by
  exact_mod_cast D.treeVertexCongestion_kuperbergCoreGraph_le_nine_rat h

theorem treeVertexCongestion_kuperbergFullGraph_le_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergFullGraph.treeVertexCongestion : ℚ) ≤
      (9 / 2 : ℚ) * ((D.kuperbergFullGraph.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_halves_of_maxDegree_le_three
    D.kuperbergFullGraph (D.maxDegree_kuperbergFullGraph_le h)

theorem treeVertexCongestion_kuperbergFullGraph_le_nine_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergFullGraph.treeVertexCongestion : ℚ) ≤ 9 * ((D.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_rat_of_bounds D.kuperbergFullGraph
    (D.maxDegree_kuperbergFullGraph_le h) D.treewidth_kuperbergFullGraph_le

theorem treeVertexCongestion_kuperbergFullGraph_le (h : D.HasArcDegLeTwo) :
    D.kuperbergFullGraph.treeVertexCongestion ≤ 9 * (D.treewidth + 1) := by
  exact_mod_cast D.treeVertexCongestion_kuperbergFullGraph_le_nine_rat h

end OrientedHeegaardDiagram

namespace HeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : HeegaardDiagram Crossing AlphaCurve BetaCurve)

theorem maxDegree_kuperbergCoreGraph_le [DecidableRel D.kuperbergCoreGraph.Adj]
    (h : D.HasArcDegLeTwo) : D.kuperbergCoreGraph.maxDegree ≤ 3 := by
  classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  have hD := OrientedHeegaardDiagram.degree_kuperbergCoreGraph_le_three
    (D.withCrossingSigns (fun _ ↦ false))
    (OrientedHeegaardDiagram.hasArcDegLeTwo_withCrossingSigns D h _) x
  rw [← SimpleGraph.ncard_neighborSet] at hD ⊢
  rwa [OrientedHeegaardDiagram.kuperbergCoreGraph_withCrossingSigns] at hD

theorem maxDegree_kuperbergFullGraph_withCrossingSigns_le (signs : Crossing → Bool)
    [DecidableRel (D.withCrossingSigns signs).kuperbergFullGraph.Adj]
    (h : D.HasArcDegLeTwo) : (D.withCrossingSigns signs).kuperbergFullGraph.maxDegree ≤ 3 :=
  (D.withCrossingSigns signs).maxDegree_kuperbergFullGraph_le
    (OrientedHeegaardDiagram.hasArcDegLeTwo_withCrossingSigns D h signs)

theorem treeVertexCongestion_kuperbergCoreGraph_le_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergCoreGraph.treeVertexCongestion : ℚ) ≤
      (9 / 2 : ℚ) * ((D.kuperbergCoreGraph.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_halves_of_maxDegree_le_three
    D.kuperbergCoreGraph (D.maxDegree_kuperbergCoreGraph_le h)

theorem treeVertexCongestion_kuperbergCoreGraph_le_nine_rat (h : D.HasArcDegLeTwo) :
    (D.kuperbergCoreGraph.treeVertexCongestion : ℚ) ≤ 9 * ((D.treewidth : ℚ) + 1) := by
  classical
  exact treeVertexCongestion_le_nine_rat_of_bounds D.kuperbergCoreGraph
    (D.maxDegree_kuperbergCoreGraph_le h) D.treewidth_kuperbergCoreGraph_le

theorem treeVertexCongestion_kuperbergCoreGraph_le (h : D.HasArcDegLeTwo) :
    D.kuperbergCoreGraph.treeVertexCongestion ≤ 9 * (D.treewidth + 1) := by
  exact_mod_cast D.treeVertexCongestion_kuperbergCoreGraph_le_nine_rat h

theorem treeVertexCongestion_kuperbergFullGraph_withCrossingSigns_le_rat
    (signs : Crossing → Bool) (h : D.HasArcDegLeTwo) :
    ((D.withCrossingSigns signs).kuperbergFullGraph.treeVertexCongestion : ℚ) ≤
      (9 / 2 : ℚ) * (((D.withCrossingSigns signs).kuperbergFullGraph.treewidth : ℚ) + 1) :=
  (D.withCrossingSigns signs).treeVertexCongestion_kuperbergFullGraph_le_rat
    (OrientedHeegaardDiagram.hasArcDegLeTwo_withCrossingSigns D h signs)

theorem treeVertexCongestion_kuperbergFullGraph_withCrossingSigns_le_nine_rat
    (signs : Crossing → Bool) (h : D.HasArcDegLeTwo) :
    ((D.withCrossingSigns signs).kuperbergFullGraph.treeVertexCongestion : ℚ) ≤
      9 * ((D.treewidth : ℚ) + 1) :=
  (D.withCrossingSigns signs).treeVertexCongestion_kuperbergFullGraph_le_nine_rat
    (OrientedHeegaardDiagram.hasArcDegLeTwo_withCrossingSigns D h signs)

theorem treeVertexCongestion_kuperbergFullGraph_withCrossingSigns_le
    (signs : Crossing → Bool) (h : D.HasArcDegLeTwo) :
    (D.withCrossingSigns signs).kuperbergFullGraph.treeVertexCongestion ≤ 9 * (D.treewidth + 1) :=
  (D.withCrossingSigns signs).treeVertexCongestion_kuperbergFullGraph_le
    (OrientedHeegaardDiagram.hasArcDegLeTwo_withCrossingSigns D h signs)

end HeegaardDiagram

/-! #### 4.1 `TauCeti.HeegaardRegionSystem` Arc Subgraphs and `HasArcDegLeTwo` -/

private def permArcGraph {Point : Type*} (f : Point → Point) : SimpleGraph Point where
  Adj u v := u ≠ v ∧ (v = f u ∨ u = f v)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma permArcGraph_adj_iff {Point : Type*} {f : Point → Point} {u v : Point} :
    (permArcGraph f).Adj u v ↔ u ≠ v ∧ (v = f u ∨ u = f v) := by unfold permArcGraph; rfl

private lemma ncard_neighborSet_permArcGraph_le_two {Point : Type*} (f : Equiv.Perm Point)
    (p : Point) : ((permArcGraph f).neighborSet p).ncard ≤ 2 := by
  have hsub : (permArcGraph f).neighborSet p ⊆ {f p, f.symm p} := by
    intro q hq; rcases permArcGraph_adj_iff.mp hq with ⟨-, rfl | h⟩
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ((Equiv.eq_symm_apply _).mpr h.symm)]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

/-- The $\alpha$-arc simple graph on `Point` of a `TauCeti.HeegaardRegionSystem`. -/
def regionSystemAlphaGraph {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) : SimpleGraph Point :=
  permArcGraph H.alphaNext

@[simp, grind =] theorem regionSystemAlphaGraph_adj_iff {n : ℕ} {Point Region Basepoint : Type*}
    {H : TauCeti.HeegaardRegionSystem n Point Region Basepoint} {u v : Point} :
    (regionSystemAlphaGraph H).Adj u v ↔ u ≠ v ∧ (v = H.alphaNext u ∨ u = H.alphaNext v) :=
  permArcGraph_adj_iff

instance instDecidableRelRegionSystemAlphaGraphAdj {n : ℕ} {Point Region Basepoint : Type*}
    [DecidableEq Point] (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    DecidableRel (regionSystemAlphaGraph H).Adj :=
  fun _ _ ↦ decidable_of_iff _ regionSystemAlphaGraph_adj_iff.symm

/-- The $\beta$-arc simple graph on `Point` of a `TauCeti.HeegaardRegionSystem`. -/
def regionSystemBetaGraph {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) : SimpleGraph Point :=
  permArcGraph H.betaNext

@[simp, grind =] theorem regionSystemBetaGraph_adj_iff {n : ℕ} {Point Region Basepoint : Type*}
    {H : TauCeti.HeegaardRegionSystem n Point Region Basepoint} {u v : Point} :
    (regionSystemBetaGraph H).Adj u v ↔ u ≠ v ∧ (v = H.betaNext u ∨ u = H.betaNext v) :=
  permArcGraph_adj_iff

instance instDecidableRelRegionSystemBetaGraphAdj {n : ℕ} {Point Region Basepoint : Type*}
    [DecidableEq Point] (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    DecidableRel (regionSystemBetaGraph H).Adj :=
  fun _ _ ↦ decidable_of_iff _ regionSystemBetaGraph_adj_iff.symm

/-- Canonical `OrientedHeegaardDiagram` induced by a `TauCeti.HeegaardRegionSystem`. -/
@[expose] def OrientedHeegaardDiagram.ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (isNegativeCrossing : Point → Bool) :
    OrientedHeegaardDiagram Point (Fin n) (Fin n) where
  toHeegaardDiagram := HeegaardDiagram.ofRegionSystem H
  isNegativeCrossing := isNegativeCrossing
  alphaGraph := regionSystemAlphaGraph H
  betaGraph := regionSystemBetaGraph H
  alphaGraph_le _ _ h := by
    rw [regionSystemAlphaGraph_adj_iff] at h; exact ⟨h.1, h.2.elim Or.inl (Or.inr ∘ Or.inl)⟩
  betaGraph_le _ _ h := by
    rw [regionSystemBetaGraph_adj_iff] at h
    exact ⟨h.1, h.2.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)⟩
  alphaGraph_same_curve _ _ h := by
    rw [regionSystemAlphaGraph_adj_iff] at h
    rcases h with ⟨-, rfl | rfl⟩; exacts [(H.alpha_alphaNext _).symm, H.alpha_alphaNext _]
  betaGraph_same_curve _ _ h := by
    rw [regionSystemBetaGraph_adj_iff] at h
    rcases h with ⟨-, rfl | rfl⟩; exacts [(H.beta_betaNext _).symm, H.beta_betaNext _]

instance OrientedHeegaardDiagram.instDecidableRelOfRegionSystemAlphaGraphAdj
    {n : ℕ} {Point Region Basepoint : Type*} [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    DecidableRel (OrientedHeegaardDiagram.ofRegionSystem H signs).alphaGraph.Adj :=
  inferInstanceAs (DecidableRel (regionSystemAlphaGraph H).Adj)

instance OrientedHeegaardDiagram.instDecidableRelOfRegionSystemBetaGraphAdj
    {n : ℕ} {Point Region Basepoint : Type*} [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    DecidableRel (OrientedHeegaardDiagram.ofRegionSystem H signs).betaGraph.Adj :=
  inferInstanceAs (DecidableRel (regionSystemBetaGraph H).Adj)

theorem OrientedHeegaardDiagram.hasArcDegLeTwo_ofRegionSystem {n : ℕ}
    {Point Region Basepoint : Type*} [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    (OrientedHeegaardDiagram.ofRegionSystem H signs).HasArcDegLeTwo := by
  rw [OrientedHeegaardDiagram.hasArcDegLeTwo_def]
  exact fun p ↦ ⟨ncard_neighborSet_permArcGraph_le_two H.alphaNext p,
    ncard_neighborSet_permArcGraph_le_two H.betaNext p⟩

theorem HeegaardDiagram.hasArcDegLeTwo_ofRegionSystem_of_disjoint {n : ℕ}
    {Point Region Basepoint : Type*} [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (hαβ : ∀ u v : Point, (regionSystemBetaGraph H).Adj u v → H.alpha u ≠ H.alpha v)
    (hβα : ∀ u v : Point, (regionSystemAlphaGraph H).Adj u v → H.beta u ≠ H.beta v) :
    (HeegaardDiagram.ofRegionSystem H).HasArcDegLeTwo := by
  have horig := OrientedHeegaardDiagram.hasArcDegLeTwo_ofRegionSystem H (fun _ ↦ false)
  rw [OrientedHeegaardDiagram.hasArcDegLeTwo_def] at horig
  rw [HeegaardDiagram.hasArcDegLeTwo_def]; intro p
  have h1 : {u : Point | (HeegaardDiagram.ofRegionSystem H).graph.Adj p u ∧
      (HeegaardDiagram.ofRegionSystem H).alphaOf u =
        (HeegaardDiagram.ofRegionSystem H).alphaOf p} ⊆
      (regionSystemAlphaGraph H).neighborSet p := by
    intro u ⟨⟨hne, h⟩, hα⟩; rcases h with h | h | h | h
    exacts [⟨hne, Or.inl h⟩, ⟨hne, Or.inr h⟩,
      False.elim (hαβ p u ⟨hne, Or.inl h⟩ hα.symm),
      False.elim (hαβ p u ⟨hne, Or.inr h⟩ hα.symm)]
  have h2 : {u : Point | (HeegaardDiagram.ofRegionSystem H).graph.Adj p u ∧
      (HeegaardDiagram.ofRegionSystem H).betaOf u =
        (HeegaardDiagram.ofRegionSystem H).betaOf p} ⊆
      (regionSystemBetaGraph H).neighborSet p := by
    intro u ⟨⟨hne, h⟩, hβ⟩; rcases h with h | h | h | h
    exacts [False.elim (hβα p u ⟨hne, Or.inl h⟩ hβ.symm),
      False.elim (hβα p u ⟨hne, Or.inr h⟩ hβ.symm), ⟨hne, Or.inl h⟩, ⟨hne, Or.inr h⟩]
  exact ⟨(Set.ncard_le_ncard h1 (Set.toFinite _)).trans (horig p).1,
    (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (horig p).2⟩

/-! ### 5. Triangulation Pipeline Bounds -/

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- The $\alpha$-arc simple graph on `T.Crossing`. -/
def heegaardAlphaGraph : SimpleGraph T.Crossing where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ (σ : Tet) (p : TetFlag),
    T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, p.edgeFlip) = c₂
  symm := ⟨fun _ _ ⟨hne, σ, p, hp, hq⟩ ↦
    ⟨hne.symm, σ, p.edgeFlip, hq, by rw [TetFlag.edgeFlip_edgeFlip, hp]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem heegaardAlphaGraph_adj_iff {c₁ c₂ : T.Crossing} :
    T.heegaardAlphaGraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ (σ : Tet) (p : TetFlag),
      T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, p.edgeFlip) = c₂ := Iff.rfl

instance instDecidableRelHeegaardAlphaGraphAdj : DecidableRel T.heegaardAlphaGraph.Adj :=
  fun _ _ ↦ @decidable_of_iff _ _ T.heegaardAlphaGraph_adj_iff.symm
    (@instDecidableAnd _ _ inferInstance
      (@Fintype.decidableExistsFintype _ _ (fun _ ↦
        @Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) inferInstance) inferInstance))

/-- The $\beta$-arc simple graph on `T.Crossing`. -/
def heegaardBetaGraph : SimpleGraph T.Crossing where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ (σ : Tet) (p q : TetFlag),
    T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, q) = c₂ ∧ p.face = q.face
  symm := ⟨fun _ _ ⟨hne, σ, p, q, hp, hq, hf⟩ ↦ ⟨hne.symm, σ, q, p, hq, hp, hf.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem heegaardBetaGraph_adj_iff {c₁ c₂ : T.Crossing} :
    T.heegaardBetaGraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ (σ : Tet) (p q : TetFlag),
      T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, q) = c₂ ∧ p.face = q.face := Iff.rfl

instance instDecidableRelHeegaardBetaGraphAdj : DecidableRel T.heegaardBetaGraph.Adj :=
  fun _ _ ↦ @decidable_of_iff _ _ T.heegaardBetaGraph_adj_iff.symm
    (@instDecidableAnd _ _ inferInstance
      (@Fintype.decidableExistsFintype _ _ (fun _ ↦
        @Fintype.decidableExistsFintype _ _ (fun _ ↦
          @Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) inferInstance)
          inferInstance) inferInstance))

theorem heegaardAlphaGraph_le_heegaardGraph : T.heegaardAlphaGraph ≤ T.heegaardGraph := by
  rintro c₁ c₂ ⟨hne, σ, p, hp, hq⟩; exact ⟨hne, σ, p, p.edgeFlip, hp, hq, Or.inr rfl⟩

theorem heegaardBetaGraph_le_heegaardGraph : T.heegaardBetaGraph ≤ T.heegaardGraph := by
  rintro c₁ c₂ ⟨hne, σ, p, q, hp, hq, hf⟩; exact ⟨hne, σ, p, q, hp, hq, Or.inl hf⟩

theorem heegaardAlphaGraph_same_curve {c₁ c₂ : T.Crossing}
    (h : T.heegaardAlphaGraph.Adj c₁ c₂) : T.crossingAlpha c₁ = T.crossingAlpha c₂ := by
  rcases h with ⟨-, σ, p, rfl, rfl⟩; simp

theorem heegaardBetaGraph_same_curve {c₁ c₂ : T.Crossing}
    (h : T.heegaardBetaGraph.Adj c₁ c₂) : T.crossingBeta c₁ = T.crossingBeta c₂ := by
  rcases h with ⟨-, σ, p, q, rfl, rfl, hf⟩; simp [hf]

theorem ncard_neighborSet_heegaardAlphaGraph_le_two (c : T.Crossing) :
    (T.heegaardAlphaGraph.neighborSet c).ncard ≤ 2 := by
  refine Quotient.inductionOn c fun ⟨σ₀, p₀⟩ ↦ ?_
  let a₁ : T.Crossing := T.crossingQuot (σ₀, p₀.edgeFlip)
  let x' := T.flagGluing (σ₀, p₀)
  let a₂ : T.Crossing := T.crossingQuot (x'.1, x'.2.edgeFlip)
  have hsub : T.heegaardAlphaGraph.neighborSet (T.crossingQuot (σ₀, p₀)) ⊆ {a₁, a₂} := by
    intro u hu; rcases T.heegaardAlphaGraph_adj_iff.mp hu with ⟨-, σ, p, hp, rfl⟩
    rw [T.crossingQuot_eq_iff] at hp; rcases hp with h | h
    · cases h; exact Set.mem_insert _ _
    · have h' : (σ, p) = x' :=
        (T.flagGluing_involutive (σ, p)).symm.trans (congrArg T.flagGluing h.symm)
      rcases Prod.ext_iff.mp h' with ⟨hσ, hp'⟩
      exact Set.mem_insert_of_mem _ (by dsimp [a₂]; rw [← hσ, ← hp']; rfl)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

theorem ncard_neighborSet_heegaardBetaGraph_le_two (c : T.Crossing) :
    (T.heegaardBetaGraph.neighborSet c).ncard ≤ 2 := by
  let S : Finset T.Crossing := (T.inducedHeegaardDiagram.betaCrossings (T.crossingBeta c)).erase c
  have hsub : T.heegaardBetaGraph.neighborSet c ⊆ ↑S := by
    intro u hu; rcases T.heegaardBetaGraph_adj_iff.mp hu with ⟨hne, σ, p, q, hp, rfl, hf⟩
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne.symm, ?_⟩)
    rw [HeegaardDiagram.mem_betaCrossings_iff, ← hp]
    change T.crossingBeta (T.crossingQuot (σ, q)) = T.crossingBeta (T.crossingQuot (σ, p))
    simp [hf]
  have hmem : c ∈ T.inducedHeegaardDiagram.betaCrossings (T.crossingBeta c) := by
    rw [HeegaardDiagram.mem_betaCrossings_iff]; rfl
  have hcard : S.card = 2 := by
    dsimp [S]; rw [Finset.card_erase_of_mem hmem, T.card_betaCrossings_eq_three]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset, hcard])

/-- Oriented Heegaard diagram $\vec{\mathcal{D}}(\mathcal{T})$ induced by a triangulation `T`. -/
@[expose] def inducedOrientedHeegaardDiagram (isNegativeCrossing : T.Crossing → Bool) :
    OrientedHeegaardDiagram T.Crossing T.Edge T.Triangle where
  toHeegaardDiagram := T.inducedHeegaardDiagram
  isNegativeCrossing := isNegativeCrossing
  alphaGraph := T.heegaardAlphaGraph
  betaGraph := T.heegaardBetaGraph
  alphaGraph_le := T.heegaardAlphaGraph_le_heegaardGraph
  betaGraph_le := T.heegaardBetaGraph_le_heegaardGraph
  alphaGraph_same_curve := fun _ _ h ↦ T.heegaardAlphaGraph_same_curve h
  betaGraph_same_curve := fun _ _ h ↦ T.heegaardBetaGraph_same_curve h

@[simp] lemma toHeegaardDiagram_inducedOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram signs).toHeegaardDiagram = T.inducedHeegaardDiagram := rfl
@[simp] lemma alphaGraph_inducedOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram signs).alphaGraph = T.heegaardAlphaGraph := rfl
@[simp] lemma betaGraph_inducedOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram signs).betaGraph = T.heegaardBetaGraph := rfl

instance instDecidableRelInducedAlphaGraphAdj (signs : T.Crossing → Bool) :
    DecidableRel (T.inducedOrientedHeegaardDiagram signs).alphaGraph.Adj :=
  inferInstanceAs (DecidableRel T.heegaardAlphaGraph.Adj)

instance instDecidableRelInducedBetaGraphAdj (signs : T.Crossing → Bool) :
    DecidableRel (T.inducedOrientedHeegaardDiagram signs).betaGraph.Adj :=
  inferInstanceAs (DecidableRel T.heegaardBetaGraph.Adj)

theorem hasArcDegLeTwo_inducedOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram signs).HasArcDegLeTwo := by
  rw [OrientedHeegaardDiagram.hasArcDegLeTwo_def]
  exact fun c ↦
    ⟨T.ncard_neighborSet_heegaardAlphaGraph_le_two c,
      T.ncard_neighborSet_heegaardBetaGraph_le_two c⟩

theorem hasArcDegLeTwo_inducedHeegaardDiagram_of_disjoint
    (hαβ : ∀ c₁ c₂ : T.Crossing, T.heegaardBetaGraph.Adj c₁ c₂ →
      T.crossingAlpha c₁ ≠ T.crossingAlpha c₂)
    (hβα : ∀ c₁ c₂ : T.Crossing, T.heegaardAlphaGraph.Adj c₁ c₂ →
      T.crossingBeta c₁ ≠ T.crossingBeta c₂) :
    T.inducedHeegaardDiagram.HasArcDegLeTwo := by
  rw [HeegaardDiagram.hasArcDegLeTwo_def]; intro c
  have h1 : {u : T.Crossing | T.inducedHeegaardDiagram.graph.Adj c u ∧
      T.inducedHeegaardDiagram.alphaOf u = T.inducedHeegaardDiagram.alphaOf c} ⊆
      T.heegaardAlphaGraph.neighborSet c := by
    intro u ⟨hadj, hα⟩; rcases T.heegaardGraph_adj_iff.mp hadj with ⟨hne, σ, p, q, hp, hq, hf | hf⟩
    exacts [False.elim (hαβ c u ⟨hne, σ, p, q, hp, hq, hf⟩ hα.symm), ⟨hne, σ, p, hp, hf ▸ hq⟩]
  have h2 : {u : T.Crossing | T.inducedHeegaardDiagram.graph.Adj c u ∧
      T.inducedHeegaardDiagram.betaOf u = T.inducedHeegaardDiagram.betaOf c} ⊆
      T.heegaardBetaGraph.neighborSet c := by
    intro u ⟨hadj, hβ⟩; rcases T.heegaardGraph_adj_iff.mp hadj with ⟨hne, σ, p, q, hp, hq, hf | hf⟩
    exacts [⟨hne, σ, p, q, hp, hq, hf⟩, False.elim (hβα c u ⟨hne, σ, p, hp, hf ▸ hq⟩ hβ.symm)]
  exact ⟨(Set.ncard_le_ncard h1 (Set.toFinite _)).trans
      (T.ncard_neighborSet_heegaardAlphaGraph_le_two c),
    (Set.ncard_le_ncard h2 (Set.toFinite _)).trans
      (T.ncard_neighborSet_heegaardBetaGraph_le_two c)⟩

theorem numCoupons_inducedOrientedHeegaardDiagram_le (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).numCoupons ≤ 18 * T.numTetrahedra := by
  have h1 :=
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).numCoupons_le_three_mul_numVertices
  have h2 : (T.inducedOrientedHeegaardDiagram isNegativeCrossing).numVertices =
      6 * T.numTetrahedra := T.numVertices_inducedHeegaardDiagram
  omega

theorem treewidth_kuperbergCoreGraph_inducedHeegaardDiagram_le :
    T.inducedHeegaardDiagram.kuperbergCoreGraph.treewidth ≤ 24 * T.treewidth + 23 := by
  have h1 := T.inducedHeegaardDiagram.treewidth_kuperbergCoreGraph_le
  have h2 := T.treewidth_inducedHeegaardDiagram_le; rw [← T.treewidth_def] at h2; omega

theorem treewidth_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergCoreGraph.treewidth ≤
      24 * T.treewidth + 23 := by
  have h1 := (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth_kuperbergCoreGraph_le
  have h2 : (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

theorem treewidth_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergFullGraph.treewidth ≤
      24 * T.treewidth + 23 := by
  have h1 := (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth_kuperbergFullGraph_le
  have h2 : (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

theorem maxDegree_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergCoreGraph.maxDegree ≤ 3 :=
  (T.inducedOrientedHeegaardDiagram isNegativeCrossing).maxDegree_kuperbergCoreGraph_le
    (T.hasArcDegLeTwo_inducedOrientedHeegaardDiagram isNegativeCrossing)

theorem maxDegree_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergFullGraph.maxDegree ≤ 3 :=
  (T.inducedOrientedHeegaardDiagram isNegativeCrossing).maxDegree_kuperbergFullGraph_le
    (T.hasArcDegLeTwo_inducedOrientedHeegaardDiagram isNegativeCrossing)

theorem treeVertexCongestion_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergCoreGraph.treeVertexCongestion
      ≤ 108 * (T.treewidth + 1) := by
  have h1 :=
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treeVertexCongestion_kuperbergCoreGraph_le
      (T.hasArcDegLeTwo_inducedOrientedHeegaardDiagram isNegativeCrossing)
  have h2 : (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

theorem treeVertexCongestion_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le
    (isNegativeCrossing : T.Crossing → Bool) :
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).kuperbergFullGraph.treeVertexCongestion
      ≤ 108 * (T.treewidth + 1) := by
  have h1 :=
    (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treeVertexCongestion_kuperbergFullGraph_le
      (T.hasArcDegLeTwo_inducedOrientedHeegaardDiagram isNegativeCrossing)
  have h2 : (T.inducedOrientedHeegaardDiagram isNegativeCrossing).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

/-- **Theorem 15 graph bounds (`\label{thm:kuperberg-fpt}`, Figure 10 `\label{fig:pipeline}`)**:
$|V(\vec{\mathcal{D}})| = 6n$, $\mathrm{tw}(\vec{\mathcal{D}}) \le 12t + 11$,
$|V(\mathcal{K})| \le 18n$, $\mathrm{tw}(G_{\mathcal{K}}^\ast), \mathrm{tw}(G_{\mathcal{K}}) \le
24t + 23$, $\Delta(G_{\mathcal{K}}^\ast), \Delta(G_{\mathcal{K}}) \le 3$, and
$\mathrm{vc}(G_{\mathcal{K}}) \le 108(t + 1)$. -/
theorem kuperberg_fpt_graph_bounds (isNegativeCrossing : T.Crossing → Bool) :
    let D := T.inducedOrientedHeegaardDiagram isNegativeCrossing
    D.numVertices = 6 * T.numTetrahedra ∧ D.treewidth ≤ 12 * T.treewidth + 11 ∧
      D.numCoupons ≤ 18 * T.numTetrahedra ∧
      D.kuperbergCoreGraph.treewidth ≤ 24 * T.treewidth + 23 ∧
      D.kuperbergFullGraph.treewidth ≤ 24 * T.treewidth + 23 ∧
      D.kuperbergCoreGraph.maxDegree ≤ 3 ∧ D.kuperbergFullGraph.maxDegree ≤ 3 ∧
      D.kuperbergCoreGraph.treeVertexCongestion ≤ 108 * (T.treewidth + 1) ∧
      D.kuperbergFullGraph.treeVertexCongestion ≤ 108 * (T.treewidth + 1) ∧
      (D.kuperbergFullGraph.treeVertexCongestion : ℚ) ≤ 108 * ((T.treewidth : ℚ) + 1) := by
  have hvc := T.treeVertexCongestion_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le
    isNegativeCrossing
  exact ⟨T.numVertices_inducedHeegaardDiagram, T.treewidth_inducedHeegaardDiagram_le,
    T.numCoupons_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    T.treewidth_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    T.treewidth_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    T.maxDegree_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    T.maxDegree_kuperbergFullGraph_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    T.treeVertexCongestion_kuperbergCoreGraph_inducedOrientedHeegaardDiagram_le isNegativeCrossing,
    hvc, by exact_mod_cast hvc⟩

end Triangulation3D

/-! ### 6. Concrete Intended-Domain Instantiations and Sanity Checks -/

section ConcreteChecks

theorem oneTetTriangulation_kuperberg_graph_bounds
    (signs : oneTetTriangulation.Crossing → Bool) :
    let D := oneTetTriangulation.inducedOrientedHeegaardDiagram signs
    D.numVertices = 6 ∧ D.numCoupons ≤ 18 ∧
      D.kuperbergCoreGraph.treewidth ≤ 23 ∧ D.kuperbergFullGraph.treewidth ≤ 23 ∧
      D.kuperbergCoreGraph.maxDegree ≤ 3 ∧ D.kuperbergFullGraph.maxDegree ≤ 3 ∧
      D.kuperbergFullGraph.treeVertexCongestion ≤ 108 := by
  have h := oneTetTriangulation.kuperberg_fpt_graph_bounds signs
  have htw : oneTetTriangulation.treewidth = 0 := oneTetTriangulation_treewidth
  have htet : oneTetTriangulation.numTetrahedra = 1 := rfl
  rcases h with ⟨h1, _, h3, h4, h5, h6, h7, _, h9, _⟩
  rw [htet] at h1 h3; rw [htw] at h4 h5 h9; exact ⟨h1, h3, h4, h5, h6, h7, h9⟩

theorem twoTetTriangulation_kuperberg_graph_bounds
    (signs : twoTetTriangulation.Crossing → Bool) :
    let D := twoTetTriangulation.inducedOrientedHeegaardDiagram signs
    D.numVertices = 12 ∧ D.numCoupons ≤ 36 ∧
      D.kuperbergCoreGraph.treewidth ≤ 47 ∧ D.kuperbergFullGraph.treewidth ≤ 47 ∧
      D.kuperbergCoreGraph.maxDegree ≤ 3 ∧ D.kuperbergFullGraph.maxDegree ≤ 3 ∧
      D.kuperbergFullGraph.treeVertexCongestion ≤ 216 := by
  have h := twoTetTriangulation.kuperberg_fpt_graph_bounds signs
  have htw : twoTetTriangulation.treewidth = 1 := twoTetTriangulation_treewidth
  have htet : twoTetTriangulation.numTetrahedra = 2 := rfl
  rcases h with ⟨h1, _, h3, h4, h5, h6, h7, _, h9, _⟩
  rw [htet] at h1 h3; rw [htw] at h4 h5 h9; exact ⟨h1, h3, h4, h5, h6, h7, h9⟩

theorem rp3GenusOneDiagram_kuperberg_graph_bounds (signs : ZMod 2 → Bool) :
    let H := TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)
    let D := OrientedHeegaardDiagram.ofRegionSystem H signs
    rp3GenusOneDiagram.HasArcDegLeTwo ∧
      rp3GenusOneDiagram.kuperbergCoreGraph.treeVertexCongestion ≤ 18 ∧
      D.numCoupons ≤ 6 ∧
      D.kuperbergCoreGraph.treewidth ≤ 3 ∧ D.kuperbergFullGraph.treewidth ≤ 3 ∧
      D.kuperbergCoreGraph.maxDegree ≤ 3 ∧ D.kuperbergFullGraph.maxDegree ≤ 3 ∧
      D.kuperbergFullGraph.treeVertexCongestion ≤ 18 := by
  have hprops := rp3GenusOneDiagram_props
  let H := TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)
  let D := OrientedHeegaardDiagram.ofRegionSystem H signs
  have harc0 : rp3GenusOneDiagram.HasArcDegLeTwo :=
    rp3GenusOneDiagram.hasArcDegLeTwo_of_card_le_three (by rw [ZMod.card]; decide)
  have harc : D.HasArcDegLeTwo := OrientedHeegaardDiagram.hasArcDegLeTwo_ofRegionSystem H signs
  have hkw := D.kuperberg_vertices_and_treewidth
  have htw : D.treewidth = 1 := hprops.2.2; have hnv : D.numVertices = 2 := hprops.1
  have hvc0 := rp3GenusOneDiagram.treeVertexCongestion_kuperbergCoreGraph_le harc0
  rw [hprops.2.2] at hvc0
  have hvc := D.treeVertexCongestion_kuperbergFullGraph_le harc; rw [htw] at hvc
  refine ⟨harc0, hvc0, ?_, ?_, ?_, D.maxDegree_kuperbergCoreGraph_le harc,
    D.maxDegree_kuperbergFullGraph_le harc, hvc⟩
  · have h1 := hkw.1; rw [hnv] at h1; omega
  · have h2 := hkw.2.1; rw [htw] at h2; omega
  · have h3 := hkw.2.2; rw [htw] at h3; omega

end ConcreteChecks

end Papers.arxiv_2512_05779
