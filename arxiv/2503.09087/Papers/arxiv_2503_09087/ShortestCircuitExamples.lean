module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09087.ShortestCircuit

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Worked Examples for Subgraph Contraction and Algorithm 2 (`F:Contraction`, `L593--596`)

Formalizes the worked multigraph example of Section 4 of `arXiv:2503.09087v1` (*Shortest Circuits
in Homology Classes of Graphs*, Ye Luo): Figure `F:Contraction` (`L442--540`) and the accompanying
Algorithm 2 (`A:HSCDP`) example (`L593--596`).

Note on `L595`: the source prose refers to the edge of `G|_H` corresponding to `e_{34}` as being
"between `w_1` and `v_2`", a minor typographical slip for `w_1` and `w_2` since `e_{34}` links
`v_3 ∈ V(H_1)` and `v_4 ∈ V(H_2)`. We formalize the actual incidence between `w_1` and `w_2`.

## Main declarations

- `ExEdge`, `exGraph`, `exGraph_connected`: the 9-vertex, 16-edge multigraph of Figure
  `F:Contraction`(a), including the parallel pairs `h23`/`h32` on `{v_2, v_3}` and `h45`/`h54`
  on `{v_4, v_5}`.
- `exAlpha`, `exAlpha_mem_H1`, `exAlpha_ne_zero`, `exAlpha_not_isConnected`, `exAlpha_edgeNorm`:
  the disconnected circulation `α` of `L595` with `‖α‖ = 12`.
- `exH1`, `exH2`, `exH3`, `exContract`, `exW0`, `exW1`, `exW2`, `exW3`: the 3 blue components of
  `supp(α)` and the 4-vertex, 7-edge contraction `G|_H` of Figure `F:Contraction`(b).
- `exT1`, `exC1`: the 3-edge star Steiner tree at `v_1` and length-18 circuit `C_1 ∈ C_G(α)`.
- `exT2`, `exC2`, `exC2_isMinMetricCircuit`, `exC2_isMinLengthCircuit`: the 2-edge minimum Steiner
  tree `{e_{34}, e_{57}}` and shortest circuit `C_2 ∈ C_G(α)` of length `16`.

## Source correspondence

- `DCC-arxiv.tex`, Section 4, Figure `F:Contraction` (`L442--540`) and Example (`L593--596`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

/-! ### The Multigraph `G` of Figure `F:Contraction`(a) (`L442--506`) -/

/-- The 16 edges of Figure `F:Contraction`(a): 7 black edges `b*` and 9 blue directed edges `h*`,
including the parallel pairs `h23`/`h32` on `{v_2, v_3}` and `h45`/`h54` on `{v_4, v_5}`. -/
inductive ExEdge : Type
  | b12 | b34 | b26 | b61 | b57 | b68 | b91
  | h23 | h32 | h56 | h64 | h45 | h54 | h87 | h79 | h98
  deriving DecidableEq

/-- Initial vertex (`v_1..v_9` indexed as `0..8`) of each edge in Figure `F:Contraction`(a). -/
def ExEdge.src : ExEdge → Fin 9
  | .b12 => 0 | .b34 => 2 | .b26 => 1 | .b61 => 5 | .b57 => 4 | .b68 => 5 | .b91 => 8
  | .h23 => 1 | .h32 => 2 | .h56 => 4 | .h64 => 5 | .h45 => 3 | .h54 => 4
  | .h87 => 7 | .h79 => 6 | .h98 => 8

/-- Terminal vertex (`v_1..v_9` indexed as `0..8`) of each edge in Figure `F:Contraction`(a). -/
def ExEdge.tgt : ExEdge → Fin 9
  | .b12 => 1 | .b34 => 3 | .b26 => 5 | .b61 => 0 | .b57 => 6 | .b68 => 7 | .b91 => 0
  | .h23 => 2 | .h32 => 1 | .h56 => 5 | .h64 => 3 | .h45 => 4 | .h54 => 3
  | .h87 => 6 | .h79 => 8 | .h98 => 7

/-- Whether an edge belongs to the blue subgraph `H` of Figure `F:Contraction`(a). -/
def ExEdge.isBlue : ExEdge → Bool
  | .b12 | .b34 | .b26 | .b61 | .b57 | .b68 | .b91 => false
  | .h23 | .h32 | .h56 | .h64 | .h45 | .h54 | .h87 | .h79 | .h98 => true

/-- Multiplicity of each edge in the circulation `α` of Example `L595`. -/
def ExEdge.coeff : ExEdge → ℤ
  | .h23 | .h32 | .h45 => 2
  | .h56 | .h64 | .h54 | .h87 | .h79 | .h98 => 1
  | .b12 | .b34 | .b26 | .b61 | .b57 | .b68 | .b91 => 0

/-- Equivalence identifying the 16 edges of `ExEdge` with `Fin 16`. -/
def exEdgeEquivFin : ExEdge ≃ Fin 16 where
  toFun
    | .b12 => 0  | .b34 => 1  | .b26 => 2  | .b61 => 3  | .b57 => 4  | .b68 => 5  | .b91 => 6
    | .h23 => 7  | .h32 => 8  | .h56 => 9  | .h64 => 10 | .h45 => 11 | .h54 => 12 | .h87 => 13
    | .h79 => 14 | .h98 => 15
  invFun i := match i.1 with
    | 0 => .b12 | 1 => .b34 | 2 => .b26 | 3 => .b61 | 4 => .b57 | 5 => .b68 | 6 => .b91
    | 7 => .h23 | 8 => .h32 | 9 => .h56 | 10 => .h64 | 11 => .h45 | 12 => .h54 | 13 => .h87
    | 14 => .h79 | _ => .h98
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeExEdge : Fintype ExEdge :=
  Fintype.ofEquiv (Fin 16) exEdgeEquivFin.symm

theorem card_exEdge : Fintype.card ExEdge = 16 := by
  rw [Fintype.card_congr exEdgeEquivFin, Fintype.card_fin]

private theorem exEdge_src_ne_tgt (e : ExEdge) : e.src ≠ e.tgt := by cases e <;> decide

/-- The 9-vertex, 16-edge multigraph `G` of Figure `F:Contraction`(a) (`L459--506`). -/
def exGraph : Graph (Fin 9) ExEdge where
  vertexSet := Set.univ
  IsLink e x y := (x = e.src ∧ y = e.tgt) ∨ (x = e.tgt ∧ y = e.src)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦
    h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e.src, e.tgt, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem exGraph_vertexSet : V(exGraph) = Set.univ := by rw [exGraph]
@[simp] theorem exGraph_edgeSet : E(exGraph) = Set.univ := by rw [exGraph]
@[simp] theorem exGraph_isLink (e : ExEdge) (x y : Fin 9) :
    exGraph.IsLink e x y ↔ (x = e.src ∧ y = e.tgt) ∨ (x = e.tgt ∧ y = e.src) := by rw [exGraph]

private theorem exGraph_isLink_edge (e : ExEdge) : exGraph.IsLink e e.src e.tgt :=
  (exGraph_isLink e _ _).mpr (.inl ⟨rfl, rfl⟩)

/-- `exGraph` is connected. -/
theorem exGraph_connected : exGraph.Connected := by
  have h01 : exGraph.Reachable 0 1 := (exGraph_isLink_edge .b12).reachable
  have h02 := h01.trans (exGraph_isLink_edge .h23).reachable
  have h03 := h02.trans (exGraph_isLink_edge .b34).reachable
  have h04 := h03.trans (exGraph_isLink_edge .h45).reachable
  have h05 := h04.trans (exGraph_isLink_edge .h56).reachable
  have h06 := h04.trans (exGraph_isLink_edge .b57).reachable
  have h08 := h06.trans (exGraph_isLink_edge .h79).reachable
  have h07 := h08.trans (exGraph_isLink_edge .h98).reachable
  have hreach : ∀ i : Fin 9, exGraph.Reachable 0 i := fun i ↦ by
    fin_cases i <;> first
      | exact Graph.Reachable.refl (Set.mem_univ 0)
      | exact h01 | exact h02 | exact h03 | exact h04
      | exact h05 | exact h06 | exact h07 | exact h08
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ (hreach x).symm.trans (hreach y)⟩

/-! ### Serre Darts and the Circulation `α` (`L595`) -/

/-- Canonical vertex coercion `Fin 9 → V(exGraph)`. -/
@[expose] def exVert (i : Fin 9) : exGraph.toSerreGraph.V :=
  ⟨i, by rw [exGraph_vertexSet]; exact Set.mem_univ i⟩

private noncomputable def exFwdArrow (e : ExEdge) :
    Quiver.Hom (V := exGraph.toSerreGraph.V) (exVert e.src) (exVert e.tgt) :=
  exGraph.toSerreGraphArrow ⟨e, by rw [exGraph_edgeSet]; exact Set.mem_univ e⟩
    (exVert e.src) (exVert e.tgt) ((exGraph_isLink e _ _).mpr (.inl ⟨rfl, rfl⟩))

/-- Forward Serre dart `e.src → e.tgt` associated with `e : ExEdge`. -/
noncomputable def exDart (e : ExEdge) : exGraph.toSerreGraph.E := (exFwdArrow e).1

private theorem exDart_edge (e : ExEdge) : (exDart e).1.1 = e := by
  exact congrArg Subtype.val
    (exGraph.toSerreGraphArrow_edge ⟨e, by rw [exGraph_edgeSet]; exact Set.mem_univ e⟩
      (exVert e.src) (exVert e.tgt) ((exGraph_isLink e _ _).mpr (.inl ⟨rfl, rfl⟩)))

private theorem exDart_src (e : ExEdge) : exGraph.toSerreGraph.src (exDart e) = exVert e.src :=
  (exFwdArrow e).2.1
private theorem exDart_tgt (e : ExEdge) : exGraph.toSerreGraph.tgt (exDart e) = exVert e.tgt :=
  (exFwdArrow e).2.2

private theorem exDart_eq_or_rev (d : exGraph.toSerreGraph.E) :
    d = exDart d.1.1 ∨ d = exGraph.toSerreGraph.rev (exDart d.1.1) := by
  have h1 : d.1 = (exDart d.1.1).1 := Subtype.ext (exDart_edge d.1.1).symm
  cases h2 : d.2 <;> cases h3 : (exDart d.1.1).2
  · exact .inl (Prod.ext h1 (h2.trans h3.symm))
  · exact .inr (Prod.ext (by simpa using h1) (by simp [h2, h3]))
  · exact .inr (Prod.ext (by simpa using h1) (by simp [h2, h3]))
  · exact .inl (Prod.ext h1 (h2.trans h3.symm))

private theorem ex_vertexDeg_dart (e : ExEdge) (v : exGraph.toSerreGraph.V) :
    vertexDeg exGraph (dartChain exGraph (exDart e)) v =
      (if e.src = v.1 then (1 : ℤ) else 0) - (if e.tgt = v.1 then 1 else 0) := by
  have hs0 := exDart_src e; have ht0 := exDart_tgt e
  have hne : exGraph.toSerreGraph.src (exDart e) ≠ exGraph.toSerreGraph.tgt (exDart e) := by
    rw [hs0, ht0]; exact fun h ↦ exEdge_src_ne_tgt e (congrArg Subtype.val h)
  by_cases hsv : e.src = v.1
  · have htv : e.tgt ≠ v.1 := fun h ↦ exEdge_src_ne_tgt e (hsv.trans h.symm)
    rw [show vertexDeg exGraph (dartChain exGraph (exDart e)) v = 1 by
      rw [← hs0.trans (Subtype.ext hsv)]; exact vertexDeg_dartChain_src_of_ne exGraph hne]
    simp [hsv, htv]
  · by_cases htv : e.tgt = v.1
    · rw [show vertexDeg exGraph (dartChain exGraph (exDart e)) v = -1 by
        rw [← ht0.trans (Subtype.ext htv)]; exact vertexDeg_dartChain_tgt_of_ne exGraph hne]
      simp [hsv, htv]
    · rw [vertexDeg_dartChain_of_ne exGraph
        (fun h ↦ hsv (congrArg Subtype.val (hs0.symm.trans h)))
        (fun h ↦ htv (congrArg Subtype.val (ht0.symm.trans h)))]; simp [hsv, htv]

private theorem ex_dartDeg_dart (e₁ e₂ : ExEdge) :
    dartDeg exGraph (dartChain exGraph (exDart e₁)) (exDart e₂) = if e₁ = e₂ then 1 else 0 := by
  by_cases h : e₁ = e₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    refine dartDeg_dartChain_of_ne exGraph
      (fun heq ↦ h ((exDart_edge e₁).symm.trans
        ((congrArg (fun d ↦ d.1.1) heq.symm).trans (exDart_edge e₂))))
      (fun heq ↦ h ((exDart_edge e₁).symm.trans (by
        have h1 := congrArg (fun d : exGraph.toSerreGraph.E ↦ d.1.1) heq
        simpa [exDart_edge] using h1.symm)))

/-- Circulation `α = 2 e_{23} + 2 e_{32} + 2 e_{45} + e_{54} + e_{56} + e_{64} + e_{79} + e_{98}
+ e_{87}` of Example `L595`. -/
noncomputable def exAlpha : Chain1 exGraph :=
  (2 : ℤ) • dartChain exGraph (exDart .h23) + (2 : ℤ) • dartChain exGraph (exDart .h32) +
    (2 : ℤ) • dartChain exGraph (exDart .h45) + dartChain exGraph (exDart .h54) +
    dartChain exGraph (exDart .h56) + dartChain exGraph (exDart .h64) +
    dartChain exGraph (exDart .h79) + dartChain exGraph (exDart .h98) +
    dartChain exGraph (exDart .h87)

/-- `exAlpha ∈ H_1(G, ℤ)` (`L595`). -/
theorem exAlpha_mem_H1 : exAlpha ∈ H1 exGraph := by
  rw [mem_H1_iff]; intro v; rw [exAlpha]
  simp only [vertexDeg_add, vertexDeg_smul, ex_vertexDeg_dart]
  generalize v.1 = i; fin_cases i <;> decide

/-- Exact dart degrees of `exAlpha` on all 16 edges (`L595`). -/
theorem exAlpha_dartDeg (e : ExEdge) : dartDeg exGraph exAlpha (exDart e) = e.coeff := by
  rw [exAlpha]; simp only [dartDeg_add, dartDeg_smul, ex_dartDeg_dart]; cases e <;> decide

/-- `exAlpha` is nonzero (`L595`). -/
theorem exAlpha_ne_zero : exAlpha ≠ 0 := fun h ↦ by
  have h1 := exAlpha_dartDeg .h23; rw [h, dartDeg_zero] at h1; exact absurd h1 (by decide)

/-- Unweighted `L^1` norm `‖exAlpha‖ = 12` (`L595`). -/
theorem exAlpha_edgeNorm : edgeNorm exGraph exAlpha = 12 := by
  have hnat : ∀ e : canonOrient exGraph, (exAlpha e).natAbs = e.1.1.1.coeff.natAbs := fun e ↦ by
    rw [← dartDeg_pos exGraph exAlpha e]
    rcases exDart_eq_or_rev e.1 with h | h
    · conv_lhs => rw [h]
      rw [exAlpha_dartDeg]
    · conv_lhs => rw [h]
      rw [dartDeg_rev, Int.natAbs_neg, exAlpha_dartDeg]
  let eqv : canonOrient exGraph ≃ ExEdge :=
    { toFun := fun e ↦ e.1.1.1
      invFun := fun e ↦ ⟨(⟨e, by rw [exGraph_edgeSet]; exact Set.mem_univ e⟩, true), rfl⟩
      left_inv := fun ⟨⟨⟨e, _⟩, b⟩, hb⟩ ↦ by
        apply Subtype.ext; exact Prod.ext (Subtype.ext rfl) hb.symm
      right_inv := fun _ ↦ rfl }
  let _ : Fintype (canonOrient exGraph) := Fintype.ofEquiv ExEdge eqv.symm
  rw [edgeNorm_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp_rw [hnat]
  rw [Fintype.sum_equiv eqv (fun e : canonOrient exGraph ↦ e.1.1.1.coeff.natAbs)
    (fun e : ExEdge ↦ e.coeff.natAbs) (fun _ ↦ rfl)]
  decide

/-! ### Support Graph `supp(α)`, Components `H_1, H_2, H_3`, and Contraction `G|_H` -/

private theorem mem_suppEdges_exAlpha (e : ExEdge) :
    e ∈ suppEdges exGraph exAlpha ↔ e.isBlue = true := by
  rw [mem_suppEdges_iff]
  constructor
  · rintro ⟨d, rfl, hpos⟩
    have hcoeff : 0 < d.1.1.coeff ∨ 0 < -d.1.1.coeff := by
      rcases exDart_eq_or_rev d with h | h
      · exact .inl (by rw [← exAlpha_dartDeg, ← h]; exact hpos)
      · exact .inr (by rw [← exAlpha_dartDeg, ← dartDeg_rev, ← h]; exact hpos)
    generalize d.1.1 = f at hcoeff ⊢
    rcases hcoeff with hc | hc <;> (cases f <;> first | exact absurd hc (by decide) | rfl)
  · intro hb
    refine ⟨exDart e, exDart_edge e, ?_⟩
    rw [exAlpha_dartDeg]; cases e <;> simp_all [ExEdge.isBlue, ExEdge.coeff]

/-- Edge set of `supp(α)` consists precisely of the 9 blue edges (`F:Contraction`(a)). -/
theorem exSupp_edgeSet : E(suppGraph exGraph exAlpha) = {e : ExEdge | e.isBlue = true} := by
  ext e; rw [edgeSet_suppGraph, mem_suppEdges_exAlpha]; rfl

/-- Vertex set of `supp(α)` consists precisely of the 8 blue vertices `{v_2, ..., v_9}`
(`F:Contraction`(a)). -/
theorem exSupp_vertexSet : V(suppGraph exGraph exAlpha) = {v : Fin 9 | v ≠ 0} := by
  ext v; rw [vertexSet_suppGraph, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, _, hlink⟩
    rw [mem_suppEdges_exAlpha] at he; rw [exGraph_isLink] at hlink
    rcases hlink with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (cases e <;> simp_all [ExEdge.isBlue, ExEdge.src, ExEdge.tgt])
  · intro hv
    have mk (e : ExEdge) (hb : e.isBlue = true) :
        ∃ f ∈ suppEdges exGraph exAlpha, exGraph.Inc f e.src :=
      ⟨e, (mem_suppEdges_exAlpha e).mpr hb, e.tgt, exGraph_isLink_edge e⟩
    fin_cases v <;> first
      | exact absurd rfl hv | exact mk .h23 rfl | exact mk .h32 rfl | exact mk .h45 rfl
      | exact mk .h56 rfl | exact mk .h64 rfl | exact mk .h79 rfl | exact mk .h87 rfl
      | exact mk .h98 rfl

private def exCompId : Fin 9 → Fin 4
  | 0 => 0 | 1 | 2 => 1 | 3 | 4 | 5 => 2 | 6 | 7 | 8 => 3

private theorem exSupp_isLink_of_blue {e : ExEdge} (hb : e.isBlue = true) :
    (suppGraph exGraph exAlpha).IsLink e e.src e.tgt :=
  ((suppGraph_le exGraph exAlpha).isLink_iff
    (by rw [exSupp_edgeSet]; exact hb)).mpr (exGraph_isLink_edge e)

private theorem exSupp_reachable_iff (x y : Fin 9) :
    (suppGraph exGraph exAlpha).Reachable x y ↔ x ≠ 0 ∧ exCompId x = exCompId y := by
  constructor
  · intro hr
    have hx : x ≠ 0 := by have := hr.left_mem; rwa [exSupp_vertexSet] at this
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    refine ⟨hx, ?_⟩; clear hx
    induction p with
    | nil => rfl
    | @cons a b _ e he _ ih =>
      have hb : e.isBlue = true := by have := he.edge_mem; rwa [exSupp_edgeSet] at this
      have hG : exGraph.IsLink e a b := he.mono (suppGraph_le exGraph exAlpha)
      rw [exGraph_isLink] at hG
      have hsrc : exCompId e.src = exCompId e.tgt := by
        cases e <;> first | exact absurd hb (by decide) | rfl
      have hab : exCompId a = exCompId b :=
        hG.elim (fun ⟨ha, hb'⟩ ↦ ha ▸ hb' ▸ hsrc) (fun ⟨ha, hb'⟩ ↦ ha ▸ hb' ▸ hsrc.symm)
      exact hab.trans ih
  · rintro ⟨hx, hEq⟩
    have h12 := (exSupp_isLink_of_blue (e := .h23) rfl).reachable
    have h34 := (exSupp_isLink_of_blue (e := .h45) rfl).reachable
    have h45 := (exSupp_isLink_of_blue (e := .h56) rfl).reachable
    have h76 := (exSupp_isLink_of_blue (e := .h87) rfl).reachable
    have h68 := (exSupp_isLink_of_blue (e := .h79) rfl).reachable
    have hrefl : ∀ z : Fin 9, z ≠ 0 → (suppGraph exGraph exAlpha).Reachable z z := fun z hz ↦
      Graph.Reachable.refl (by rw [exSupp_vertexSet]; exact hz)
    fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl hx | exact absurd hEq (by decide) | exact hrefl _ (by decide)
      | exact h12 | exact h12.symm | exact h34 | exact h34.symm | exact h45 | exact h45.symm
      | exact h34.trans h45 | exact (h34.trans h45).symm
      | exact h76 | exact h76.symm | exact h68 | exact h68.symm
      | exact h76.trans h68 | exact (h76.trans h68).symm

/-- `exAlpha` is not connected: `supp(α)` has three disjoint components (`F:Contraction`). -/
theorem exAlpha_not_isConnected : ¬ IsConnected exGraph exAlpha := by
  rw [isConnected_def, Graph.connected_iff_forall_reachable]
  rintro ⟨-, hreach⟩
  have h1 : (1 : Fin 9) ∈ V(suppGraph exGraph exAlpha) := by rw [exSupp_vertexSet]; decide
  have h3 : (3 : Fin 9) ∈ V(suppGraph exGraph exAlpha) := by rw [exSupp_vertexSet]; decide
  exact absurd ((exSupp_reachable_iff 1 3).mp (hreach h1 h3)).2 (by decide)

/-- Blue component `H_1` with `V(H_1) = {v_2, v_3}` (`F:Contraction`, `L539`). -/
noncomputable def exH1 : (suppGraph exGraph exAlpha).ConnectedComponent :=
  (suppGraph exGraph exAlpha).connectedComponentOf 1 (by rw [exSupp_vertexSet]; decide)
/-- Blue component `H_2` with `V(H_2) = {v_4, v_5, v_6}` (`F:Contraction`, `L539`). -/
noncomputable def exH2 : (suppGraph exGraph exAlpha).ConnectedComponent :=
  (suppGraph exGraph exAlpha).connectedComponentOf 3 (by rw [exSupp_vertexSet]; decide)
/-- Blue component `H_3` with `V(H_3) = {v_7, v_8, v_9}` (`F:Contraction`, `L539`). -/
noncomputable def exH3 : (suppGraph exGraph exAlpha).ConnectedComponent :=
  (suppGraph exGraph exAlpha).connectedComponentOf 6 (by rw [exSupp_vertexSet]; decide)

theorem exH1_vertexSet : V(exH1.1) = {1, 2} := by
  ext v; rw [exH1, Graph.mem_vertexSet_connectedComponentOf_iff, exSupp_reachable_iff]
  fin_cases v <;> decide
theorem exH2_vertexSet : V(exH2.1) = {3, 4, 5} := by
  ext v; rw [exH2, Graph.mem_vertexSet_connectedComponentOf_iff, exSupp_reachable_iff]
  fin_cases v <;> decide
theorem exH3_vertexSet : V(exH3.1) = {6, 7, 8} := by
  ext v; rw [exH3, Graph.mem_vertexSet_connectedComponentOf_iff, exSupp_reachable_iff]
  fin_cases v <;> decide

theorem exH_pairwise_ne : exH1 ≠ exH2 ∧ exH1 ≠ exH3 ∧ exH2 ≠ exH3 := by
  have mk {K₁ K₂ : (suppGraph exGraph exAlpha).ConnectedComponent} (x : Fin 9)
      (h1 : x ∈ V(K₁.1)) (h2 : x ∉ V(K₂.1)) : K₁ ≠ K₂ := fun h ↦ h2 (h ▸ h1)
  exact ⟨mk 1 (by rw [exH1_vertexSet]; decide) (by rw [exH2_vertexSet]; decide),
    mk 1 (by rw [exH1_vertexSet]; decide) (by rw [exH3_vertexSet]; decide),
    mk 3 (by rw [exH2_vertexSet]; decide) (by rw [exH3_vertexSet]; decide)⟩

/-- `supp(α)` has exactly the three connected components `H_1, H_2, H_3` (`L539`). -/
theorem exSupp_eq_exH (K : (suppGraph exGraph exAlpha).ConnectedComponent) :
    K = exH1 ∨ K = exH2 ∨ K = exH3 := by
  obtain ⟨v, hv⟩ := K.property.nonempty
  have hv0 : v ≠ 0 := by have := K.property.le.vertexSet_mono hv; rwa [exSupp_vertexSet] at this
  have h1 : v ∈ V(exH1.1) → K = exH1 := Graph.ConnectedComponent.eq_of_mem_of_mem hv
  have h2 : v ∈ V(exH2.1) → K = exH2 := Graph.ConnectedComponent.eq_of_mem_of_mem hv
  have h3 : v ∈ V(exH3.1) → K = exH3 := Graph.ConnectedComponent.eq_of_mem_of_mem hv
  fin_cases v <;> first
    | exact absurd rfl hv0
    | exact .inl (h1 (by rw [exH1_vertexSet]; decide))
    | exact .inr (.inl (h2 (by rw [exH2_vertexSet]; decide)))
    | exact .inr (.inr (h3 (by rw [exH3_vertexSet]; decide)))

/-- The subgraph contraction `G|_H` of Figure `F:Contraction`(b). -/
noncomputable abbrev exContract :
    Graph (Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha))) ExEdge :=
  exGraph.contractEdges E(suppGraph exGraph exAlpha)

/-- Contraction projection `γ_H : V(G) → V(G|_H)` (`L439`, `L539`). -/
noncomputable abbrev exProj :
    Fin 9 → Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha)) :=
  exGraph.contractProj E(suppGraph exGraph exAlpha)

/-- Vertex `v_1` in `G|_H` (`F:Contraction`(b)). -/
noncomputable def exW0 : Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha)) := exProj 0
/-- Contracted vertex `w_1 = γ_H(H_1)` in `G|_H` (`F:Contraction`(b)). -/
noncomputable def exW1 : Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha)) := exProj 1
/-- Contracted vertex `w_2 = γ_H(H_2)` in `G|_H` (`F:Contraction`(b)). -/
noncomputable def exW2 : Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha)) := exProj 3
/-- Contracted vertex `w_3 = γ_H(H_3)` in `G|_H` (`F:Contraction`(b)). -/
noncomputable def exW3 : Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha)) := exProj 6

private theorem exProj_eq_iff (x y : Fin 9) : exProj x = exProj y ↔ exCompId x = exCompId y := by
  rw [contractProj_eq_iff_of_subgraph (suppGraph_le exGraph exAlpha) (Set.mem_univ x),
    exSupp_reachable_iff]
  fin_cases x <;> fin_cases y <;> decide

private theorem exProj_values :
    exProj 0 = exW0 ∧ exProj 1 = exW1 ∧ exProj 2 = exW1 ∧ exProj 3 = exW2 ∧ exProj 4 = exW2 ∧
      exProj 5 = exW2 ∧ exProj 6 = exW3 ∧ exProj 7 = exW3 ∧ exProj 8 = exW3 :=
  ⟨rfl, rfl, (exProj_eq_iff 2 1).mpr rfl, rfl, (exProj_eq_iff 4 3).mpr rfl,
    (exProj_eq_iff 5 3).mpr rfl, rfl, (exProj_eq_iff 7 6).mpr rfl, (exProj_eq_iff 8 6).mpr rfl⟩

/-- The four vertices `v_1, w_1, w_2, w_3` of `G|_H` are pairwise distinct (`F:Contraction`(b)). -/
theorem exW_pairwise_ne :
    exW0 ≠ exW1 ∧ exW0 ≠ exW2 ∧ exW0 ≠ exW3 ∧ exW1 ≠ exW2 ∧ exW1 ≠ exW3 ∧ exW2 ≠ exW3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; exact absurd ((exProj_eq_iff _ _).mp h) (by decide))

theorem compVert_exH :
    compVert exGraph exAlpha exH1 = exW1 ∧ compVert exGraph exAlpha exH2 = exW2 ∧
      compVert exGraph exAlpha exH3 = exW3 :=
  ⟨(compVert_eq_of_mem exGraph exAlpha exH1 (by rw [exH1_vertexSet]; simp)).symm,
    (compVert_eq_of_mem exGraph exAlpha exH2 (by rw [exH2_vertexSet]; simp)).symm,
    (compVert_eq_of_mem exGraph exAlpha exH3 (by rw [exH3_vertexSet]; simp)).symm⟩

/-- `G|_H` has vertex set `{v_1, w_1, w_2, w_3}` of cardinality `4` (`F:Contraction`(b)). -/
theorem exContract_vertexSet : V(exContract) = {exW0, exW1, exW2, exW3} := by
  ext u; rw [Graph.vertexSet_contractEdges, exGraph_vertexSet, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; have hv := exProj_values
    fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
  · rintro (rfl | rfl | rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ |
      exact ⟨6, rfl⟩

theorem exContract_vertexSet_ncard : V(exContract).ncard = 4 := by
  have hne := exW_pairwise_ne
  rw [exContract_vertexSet, Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hne.2.2.2.2.2]), Set.ncard_singleton]

/-- Terminal set `W = γ_H(V(supp(α))) = {w_1, w_2, w_3}` (`A:HSCDP` Step 14). -/
theorem exTerminals_eq : exProj '' V(suppGraph exGraph exAlpha) = {exW1, exW2, exW3} := by
  ext u; constructor
  · rintro ⟨i, hi, rfl⟩; rw [exSupp_vertexSet, Set.mem_ofPred_eq] at hi; have hv := exProj_values
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by rw [exSupp_vertexSet]; decide, rfl⟩
    · exact ⟨3, by rw [exSupp_vertexSet]; decide, rfl⟩
    · exact ⟨6, by rw [exSupp_vertexSet]; decide, rfl⟩

/-- `G|_H` has exactly the 7 black edges (`F:Contraction`(b)). -/
theorem exContract_edgeSet :
    E(exContract) = {.b12, .b34, .b26, .b61, .b57, .b68, .b91} := by
  ext e
  rw [Graph.edgeSet_contractEdges, exGraph_edgeSet, exSupp_edgeSet, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  cases e <;> simp [ExEdge.isBlue]

theorem exContract_edgeSet_ncard : E(exContract).ncard = 7 := by
  rw [exContract_edgeSet, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

private theorem exContract_isLink_of_black {e : ExEdge} (hb : e.isBlue = false) :
    exContract.IsLink e (exProj e.src) (exProj e.tgt) :=
  (exGraph.contractEdges_isLink _ _ _ _).mpr
    ⟨e.src, e.tgt, exGraph_isLink_edge e, by rw [exSupp_edgeSet, Set.mem_ofPred_eq, hb]; decide,
      rfl, rfl⟩

/-- Exact edge incidences of `G|_H` matching Figure `F:Contraction`(b), including the two parallel
edges `b26, b34` between `w_1` and `w_2` and the two parallel edges `b57, b68` between `w_2` and
`w_3`. -/
theorem exContract_incidences :
    exContract.IsLink .b12 exW0 exW1 ∧ exContract.IsLink .b61 exW2 exW0 ∧
      exContract.IsLink .b91 exW3 exW0 ∧ exContract.IsLink .b26 exW1 exW2 ∧
      exContract.IsLink .b34 exW1 exW2 ∧ exContract.IsLink .b57 exW2 exW3 ∧
      exContract.IsLink .b68 exW2 exW3 := by
  have hv := exProj_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ExEdge.src, ExEdge.tgt, hv.1, hv.2.1] using exContract_isLink_of_black (e := .b12) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.1, hv.2.2.2.2.2.1] using
      exContract_isLink_of_black (e := .b61) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.1, hv.2.2.2.2.2.2.2.2] using
      exContract_isLink_of_black (e := .b91) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.2.1, hv.2.2.2.2.2.1] using
      exContract_isLink_of_black (e := .b26) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.2.2.1, hv.2.2.2.1] using
      exContract_isLink_of_black (e := .b34) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1] using
      exContract_isLink_of_black (e := .b57) rfl
  · simpa [ExEdge.src, ExEdge.tgt, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1] using
      exContract_isLink_of_black (e := .b68) rfl

/-! ### Steiner Trees `T_1` (Star at `v_1`) and `T_2` (Minimum Steiner Tree) (`L595`) -/

/-- The 3-edge star Steiner tree `T_1` on `G|_H` with `V(T_1) = {v_1, w_1, w_2, w_3}` and
`E(T_1) = {b12, b61, b91}` (`L595`). -/
noncomputable def exT1 :
    Graph (Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha))) ExEdge :=
  exContract.restrict {.b12, .b61, .b91}

theorem exT1_edgeSet : E(exT1) = {.b12, .b61, .b91} := by
  ext e; rw [exT1, Graph.edgeSet_restrict, Set.mem_inter_iff, exContract_edgeSet]
  cases e <;> simp

theorem exT1_isSteinerTree :
    IsSteinerTree exContract (exProj '' V(suppGraph exGraph exAlpha)) exT1 := by
  rw [isSteinerTree_def]
  have hV : V(exT1) = {exW0, exW1, exW2, exW3} := by
    rw [exT1, Graph.vertexSet_restrict, exContract_vertexSet]
  have hVfin : Finite V(exT1) := by rw [hV]; infer_instance
  have hEfin : Finite E(exT1) := by rw [exT1_edgeSet]; infer_instance
  have hinc := exContract_incidences
  have hreach : ∀ u ∈ V(exT1), exT1.Reachable exW0 u := fun u hu ↦ by
    rw [hV] at hu; rcases hu with rfl | rfl | rfl | rfl
    · exact Graph.Reachable.refl (by rw [hV]; simp)
    · exact (by rw [exT1, Graph.restrict_isLink]; exact ⟨by simp, hinc.1⟩ :
        exT1.IsLink .b12 exW0 exW1).reachable
    · exact (by rw [exT1, Graph.restrict_isLink]; exact ⟨by simp, hinc.2.1⟩ :
        exT1.IsLink .b61 exW2 exW0).symm.reachable
    · exact (by rw [exT1, Graph.restrict_isLink]; exact ⟨by simp, hinc.2.2.1⟩ :
        exT1.IsLink .b91 exW3 exW0).symm.reachable
  have hconn : exT1.Connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨exW0, by rw [hV]; simp⟩, fun u v hu hv ↦ (hreach u hu).symm.trans (hreach v hv)⟩
  have hVcard : V(exT1).ncard = 4 := by
    rw [exT1, Graph.vertexSet_restrict]; exact exContract_vertexSet_ncard
  have hEcard : E(exT1).ncard = 3 := by
    rw [exT1_edgeSet, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  refine ⟨Graph.restrict_le,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hconn, by omega⟩, ?_⟩
  rw [exTerminals_eq, hV]; intro u hu; simp_all

theorem exT1_weight_one : subgraphWeight (fun _ ↦ (1 : ℝ)) exT1 = 3 := by
  have hfin : E(exT1).Finite := by rw [exT1_edgeSet]; exact Set.toFinite _
  rw [subgraphWeight_eq_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card E(exT1) hfin, exT1_edgeSet,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton]
  norm_num

/-- The 2-edge minimum Steiner tree `T_2` on `G|_H` with `V(T_2) = {w_1, w_2, w_3}` and
`E(T_2) = {b34, b57}` (`L595`). -/
noncomputable def exT2 :
    Graph (Quotient (exGraph.contractSetoid E(suppGraph exGraph exAlpha))) ExEdge :=
  (exContract.deleteVerts {exW0}).restrict {.b34, .b57}

theorem exT2_vertexSet : V(exT2) = {exW1, exW2, exW3} := by
  have hne := exW_pairwise_ne
  ext u; rw [exT2, Graph.vertexSet_restrict, Graph.vertexSet_deleteVerts, exContract_vertexSet]
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, h0⟩ ↦ h.resolve_left h0, fun h ↦ by
    rcases h with rfl | rfl | rfl
    · exact ⟨.inr (.inl rfl), hne.1.symm⟩
    · exact ⟨.inr (.inr (.inl rfl)), hne.2.1.symm⟩
    · exact ⟨.inr (.inr (.inr rfl)), hne.2.2.1.symm⟩⟩

theorem exT2_edgeSet : E(exT2) = {.b34, .b57} := by
  have hne := exW_pairwise_ne; have hinc := exContract_incidences
  ext e; rw [exT2, Graph.edgeSet_restrict, Set.mem_inter_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Graph.edgeSet_deleteVerts, Set.mem_ofPred_eq]
  rcases h with rfl | rfl
  · exact ⟨exW1, exW2, hinc.2.2.2.2.1, hne.1.symm, hne.2.1.symm⟩
  · exact ⟨exW2, exW3, hinc.2.2.2.2.2.1, hne.2.1.symm, hne.2.2.1.symm⟩

theorem exT2_weight_one : subgraphWeight (fun _ ↦ (1 : ℝ)) exT2 = 2 := by
  have hfin : E(exT2).Finite := by rw [exT2_edgeSet]; exact Set.toFinite _
  rw [subgraphWeight_eq_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card E(exT2) hfin, exT2_edgeSet,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  norm_num

/-- `exT2` is a minimum-weight Steiner tree for `W = {w_1, w_2, w_3}` in `G|_H` under the unit
metric `μ ≡ 1` (`L595`). -/
theorem exT2_isMinSteinerTree :
    IsMinSteinerTree exContract (fun _ ↦ (1 : ℝ))
      (exProj '' V(suppGraph exGraph exAlpha)) exT2 := by
  rw [isMinSteinerTree_def]
  have hne := exW_pairwise_ne; have hinc := exContract_incidences
  have hVfin : Finite V(exT2) := by rw [exT2_vertexSet]; infer_instance
  have hEfin : Finite E(exT2) := by rw [exT2_edgeSet]; infer_instance
  have hreach : ∀ u ∈ V(exT2), exT2.Reachable exW2 u := fun u hu ↦ by
    rw [exT2_vertexSet] at hu; rcases hu with rfl | rfl | rfl
    · exact (by
        rw [exT2, Graph.restrict_isLink, Graph.deleteVerts_isLink]
        exact ⟨by simp, hinc.2.2.2.2.1, hne.1.symm, hne.2.1.symm⟩ :
        exT2.IsLink .b34 exW1 exW2).symm.reachable
    · exact Graph.Reachable.refl (by rw [exT2_vertexSet]; simp)
    · exact (by
        rw [exT2, Graph.restrict_isLink, Graph.deleteVerts_isLink]
        exact ⟨by simp, hinc.2.2.2.2.2.1, hne.2.1.symm, hne.2.2.1.symm⟩ :
        exT2.IsLink .b57 exW2 exW3).reachable
  have hconn : exT2.Connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨exW2, by rw [exT2_vertexSet]; simp⟩, fun u v hu hv ↦ (hreach u hu).symm.trans (hreach v hv)⟩
  have hW_card : ({exW1, exW2, exW3} : Set _).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Set.ncard_insert_of_notMem (by simp [hne.2.2.2.2.2]), Set.ncard_singleton]
  have hVcard : V(exT2).ncard = 3 := by rw [exT2_vertexSet]; exact hW_card
  have hEcard : E(exT2).ncard = 2 := by
    rw [exT2_edgeSet, Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  refine ⟨(isSteinerTree_def _ _ _).mpr ⟨Graph.restrict_le.trans Graph.deleteVerts_le,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hconn, by omega⟩,
    by rw [exTerminals_eq, exT2_vertexSet]⟩, fun T' hT' ↦ ?_⟩
  rw [isSteinerTree_def] at hT'
  have hVT'_fin : V(T').Finite :=
    (by rw [exContract_vertexSet]; exact Set.toFinite _ : V(exContract).Finite).subset
      hT'.1.vertexSet_mono
  let _ : Finite V(T') := hVT'_fin.to_subtype
  have hET'_fin : E(T').Finite := hT'.2.1.finite_edgeSet
  have h3_le : 3 ≤ V(T').ncard := by
    rw [← hW_card, ← exTerminals_eq]; exact Set.ncard_le_ncard hT'.2.2 hVT'_fin
  have htree_eq := hT'.2.1.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have h2_le : 2 ≤ E(T').ncard := by omega
  rw [exT2_weight_one, subgraphWeight_eq_sum _ hET'_fin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card E(T') hET'_fin]
  exact_mod_cast h2_le

/-! ### Verification of Both Circuits in Example `L595` -/

private def stepSrc (p : ExEdge × Bool) : Fin 9 := if p.2 then p.1.src else p.1.tgt
private def stepTgt (p : ExEdge × Bool) : Fin 9 := if p.2 then p.1.tgt else p.1.src

private noncomputable def exStepDart (p : ExEdge × Bool) : exGraph.toSerreGraph.E :=
  if p.2 then exDart p.1 else exGraph.toSerreGraph.rev (exDart p.1)

private theorem exStepDart_src (p : ExEdge × Bool) :
    exGraph.toSerreGraph.src (exStepDart p) = exVert (stepSrc p) := by
  rcases p with ⟨e, _ | _⟩
  · change exGraph.toSerreGraph.src (exGraph.toSerreGraph.rev (exDart e)) = exVert e.tgt
    rw [TauCeti.SerreGraph.src_rev, exDart_tgt]
  · exact exDart_src e

private theorem exStepDart_tgt (p : ExEdge × Bool) :
    exGraph.toSerreGraph.tgt (exStepDart p) = exVert (stepTgt p) := by
  rcases p with ⟨e, _ | _⟩
  · change exGraph.toSerreGraph.tgt (exGraph.toSerreGraph.rev (exDart e)) = exVert e.src
    rw [TauCeti.SerreGraph.tgt_rev, exDart_src]
  · exact exDart_tgt e

private theorem exStepDart_edge (p : ExEdge × Bool) : (exStepDart p).1.1 = p.1 := by
  rcases p with ⟨e, _ | _⟩ <;> simp [exStepDart, exDart_edge]

private theorem exStepDart_ne_rev {p₁ p₂ : ExEdge × Bool} (hne : p₁.1 ≠ p₂.1) :
    exStepDart p₂ ≠ exGraph.toSerreGraph.rev (exStepDart p₁) := fun h ↦
  hne <| by
    have h1 := congrArg (fun d : exGraph.toSerreGraph.E ↦ d.1.1) h
    simpa [exStepDart_edge] using h1.symm

private noncomputable def exCircuitOfSteps (ps : List (ExEdge × Bool)) (hne : ps ≠ [])
    (hchain : ps.IsChain (fun p₁ p₂ ↦ stepTgt p₁ = stepSrc p₂))
    (hclose : stepTgt (ps.getLast hne) = stepSrc (ps.head hne))
    (hred : ps.IsChain (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1))
    (hnotail : (ps.getLast hne).1 ≠ (ps.head hne).1) : Circuit exGraph :=
  Circuit.ofDarts exGraph (ps.map exStepDart) (by simpa using hne)
    (List.isChain_map_of_isChain _ (fun _ _ h ↦ by
      rw [exStepDart_tgt, exStepDart_src, h]) hchain)
    (by rw [List.getLast_map, List.head_map, exStepDart_tgt, exStepDart_src, hclose])
    (List.isChain_map_of_isChain _ (fun _ _ h ↦ exStepDart_ne_rev h) hred)
    (by rw [List.head_map, List.getLast_map]; exact exStepDart_ne_rev hnotail)

private theorem exCircuitOfSteps_darts (ps : List (ExEdge × Bool)) (hne : ps ≠ [])
    (hchain : ps.IsChain (fun p₁ p₂ ↦ stepTgt p₁ = stepSrc p₂))
    (hclose : stepTgt (ps.getLast hne) = stepSrc (ps.head hne))
    (hred : ps.IsChain (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1))
    (hnotail : (ps.getLast hne).1 ≠ (ps.head hne).1) :
    (exCircuitOfSteps ps hne hchain hclose hred hnotail).darts = ps.map exStepDart := by
  dsimp only [exCircuitOfSteps]; exact Circuit.darts_ofDarts _ _ _ _ _ _ _

private theorem dartChain_exStepDart_true (e : ExEdge) :
    dartChain exGraph (exStepDart (e, true)) = dartChain exGraph (exDart e) := rfl

private theorem dartChain_exStepDart_false (e : ExEdge) :
    dartChain exGraph (exStepDart (e, false)) = -dartChain exGraph (exDart e) := by
  change dartChain exGraph (exGraph.toSerreGraph.rev (exDart e)) = _
  exact dartChain_rev exGraph (exDart e)

private def exC1Steps : List (ExEdge × Bool) :=
  [(.h23, true), (.h32, true), (.h23, true), (.h32, true), (.b12, false), (.b61, false),
   (.h64, true), (.h45, true), (.h54, true), (.h45, true), (.h56, true), (.b61, true),
   (.b91, false), (.h98, true), (.h87, true), (.h79, true), (.b91, true), (.b12, true)]

/-- First output circuit of Algorithm 2 in Example `L595` (star Steiner tree `exT1` at `v_1`):
`e_{23} e_{32} e_{23} e_{32} e_{21} e_{16} e_{64} e_{45} e_{54}` followed by
`e_{45} e_{56} e_{61} e_{19} e_{98} e_{87} e_{79} e_{91} e_{12}`. -/
noncomputable def exC1 : Circuit exGraph :=
  exCircuitOfSteps exC1Steps (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exC1_length : exC1.length = 18 := by
  rw [← exC1.length_darts, exC1, exCircuitOfSteps_darts]; decide

theorem exC1_ab : exC1.ab = exAlpha := by
  rw [Circuit.ab_def, pathAb_eq_sum_darts, ← Circuit.darts_def, exC1, exCircuitOfSteps_darts]
  dsimp only [exC1Steps]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    dartChain_exStepDart_true, dartChain_exStepDart_false, exAlpha]
  abel

/-- `exC1 ∈ C_G(α)` with `τ(exC1) = 2|E(T_1)| + ‖α‖ = 18` (`L595`). -/
theorem exC1_mem_circuitSetOfClass : exC1 ∈ circuitSetOfClass exGraph exAlpha :=
  (mem_circuitSetOfClass_iff exGraph exAlpha exC1).mpr exC1_ab

private def exC2Steps : List (ExEdge × Bool) :=
  [(.h32, true), (.h23, true), (.h32, true), (.h23, true), (.b34, true), (.h45, true),
   (.h54, true), (.h45, true), (.b57, true), (.h79, true), (.h98, true), (.h87, true),
   (.b57, false), (.h56, true), (.h64, true), (.b34, false)]

/-- Second output circuit of Algorithm 2 in Example `L595` (minimum Steiner tree `exT2` on
`{e_{34}, e_{57}}`): `e_{32} e_{23} e_{32} e_{23} e_{34} e_{45} e_{54} e_{45}` followed by
`e_{57} e_{79} e_{98} e_{87} e_{75} e_{56} e_{64} e_{43}`. -/
noncomputable def exC2 : Circuit exGraph :=
  exCircuitOfSteps exC2Steps (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exC2_length : exC2.length = 16 := by
  rw [← exC2.length_darts, exC2, exCircuitOfSteps_darts]; decide

theorem exC2_ab : exC2.ab = exAlpha := by
  rw [Circuit.ab_def, pathAb_eq_sum_darts, ← Circuit.darts_def, exC2, exCircuitOfSteps_darts]
  dsimp only [exC2Steps]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    dartChain_exStepDart_true, dartChain_exStepDart_false, exAlpha]
  abel

/-- `exC2 ∈ C_G(α)` (`L595`). -/
theorem exC2_mem_circuitSetOfClass : exC2 ∈ circuitSetOfClass exGraph exAlpha :=
  (mem_circuitSetOfClass_iff exGraph exAlpha exC2).mpr exC2_ab

/-- `exC2` achieves the HSCDP optimum `2 μ(T_2) + ‖α‖_μ = 16` under the unit metric `μ ≡ 1`
(`L595`, Theorem `T:HSCDP`). -/
theorem exC2_isMinMetricCircuit :
    IsMinMetricCircuit exGraph (fun _ ↦ (1 : ℝ)) exAlpha exC2 := by
  have hμ : IsMetric exGraph (fun _ ↦ (1 : ℝ)) := (isMetric_def _ _).mpr fun _ _ ↦ zero_lt_one
  rw [isMinMetricCircuit_iff_lengthMetric_eq exGraph exGraph_connected hμ exAlpha_ne_zero
    exAlpha_mem_H1 exT2_isMinSteinerTree exC2_mem_circuitSetOfClass,
    Circuit.lengthMetric_one, exC2_length, exT2_weight_one, l1Norm_one_eq_edgeNorm,
    exAlpha_edgeNorm]
  norm_num

/-- `exC2` is a shortest circuit (minimum edge length `16`) in `C_G(α)` (`L595`). -/
theorem exC2_isMinLengthCircuit : IsMinLengthCircuit exGraph exAlpha exC2 := by
  rw [isMinLengthCircuit_def]
  have hmin := (isMinMetricCircuit_def exGraph (fun _ ↦ (1 : ℝ)) exAlpha exC2).mp
    exC2_isMinMetricCircuit
  refine ⟨hmin.1, fun C' hC' ↦ ?_⟩
  have hle := hmin.2 C' hC'
  rw [Circuit.lengthMetric_one, Circuit.lengthMetric_one] at hle
  exact_mod_cast hle

/-- In contrast, the star-tree circuit `exC1` of length `18` is not minimum-length in `C_G(α)`. -/
theorem exC1_not_isMinLengthCircuit : ¬ IsMinLengthCircuit exGraph exAlpha exC1 := fun h ↦ by
  have hle := ((isMinLengthCircuit_def exGraph exAlpha exC1).mp h).2 exC2
    exC2_mem_circuitSetOfClass
  rw [exC1_length, exC2_length] at hle
  omega

end Papers.arxiv_2503_09087
