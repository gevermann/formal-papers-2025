module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2510_18584.ChordalGadget
public import Papers.arxiv_2510_18584.Complexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Unweighted and Weighted Treedepth on Chordal Graphs

This module proves the NP-hardness half of Theorem 1 (`thm:fpt`, `main.tex:365-370`):
unweighted **Treedepth** on chordal graphs is NP-hard (by a polynomial-time reduction from
`Cslib.Complexity.Clique` via `ChordalGadget`), and setting every vertex weight to `1` reduces
unweighted treedepth on chordal graphs to **Weighted Treedepth** on chordal graphs (including
polynomially bounded weights).

## Main definitions

* `Papers.arxiv_2510_18584.cliqueToChordalTreedepth`: polynomial-time reduction from
  `Cslib.Complexity.Clique` to `UnweightedTreedepthChordal`.
* `Papers.arxiv_2510_18584.unweightedToWeightedUnit`: unit-weight embedding from unweighted
  treedepth to weighted treedepth (`main.tex:370`).

## Main results

* `Papers.arxiv_2510_18584.UnweightedTreedepthChordal_npHard`: unweighted treedepth on chordal
  graphs is NP-hard.
* `Papers.arxiv_2510_18584.WeightedTreedepthChordal_npHard`: weighted treedepth on chordal
  graphs is NP-hard (`thm:fpt`).
* `Papers.arxiv_2510_18584.WeightedTreedepthChordalPolyBounded_npHard`: weighted treedepth on
  chordal graphs with polynomially bounded weights is NP-hard.
* `Papers.arxiv_2510_18584.WeightedTreedepth_npComplete`: general weighted treedepth is
  NP-complete.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete polynomial-time reduction `Clique → UnweightedTreedepthChordal` -/

/-- Canonical list of undirected edges `(i, j)` (`i < j < n`) between distinct vertices of `G`. -/
def undirectedEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- `choose2Unary k = k * (k - 1) / 2`, computed directly in unary. -/
def choose2Unary (k : ℕ) : ℕ :=
  ((List.range k).flatMap List.range).length

private theorem two_mul_choose2Unary (k : ℕ) : 2 * choose2Unary k = k * (k - 1) := by
  induction k with
  | zero => simp [choose2Unary]
  | succ r ih =>
    simp only [choose2Unary, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_range] at ih ⊢
    cases r with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

/-- Constant chordal YES instance of unweighted treedepth (empty graph, target 0). -/
def chordalYesInstance : TreedepthInstance := ⟨⟨[], []⟩, 0⟩

/-- Constant chordal NO instance of unweighted treedepth (single vertex, target 0). -/
def chordalNoInstance : TreedepthInstance := ⟨⟨[0], []⟩, 0⟩

/-- Build the chordal gadget `Cslib.Complexity.Graph` for parameters `(n, E, ku)`. -/
def buildChordalGadgetGraph (n : ℕ) (E : List (ℕ × ℕ)) (ku : ℕ) : Graph :=
  let m := E.length
  let n' := n + 1
  let W := m + 2
  let L1 := W * (n' - ku)
  let base := W * n'
  let N := base + m * L1
  let kEdges : List (ℕ × ℕ) :=
    (List.range base).flatMap fun a => (List.range base).map fun b => (a, b)
  let gateEdges : List (ℕ × ℕ) :=
    E.zipIdx.flatMap fun p =>
      let b := base + p.2 * L1
      ((List.range W).map fun r => (b, p.1.1 * W + r)) ++
      ((List.range W).map fun r => (b, p.1.2 * W + r))
  let payEdges : List (ℕ × ℕ) :=
    (List.range m).flatMap fun idx =>
      let off := base + idx * L1
      (List.range L1).flatMap fun a => (List.range L1).map fun b => (off + a, off + b)
  ⟨List.range N, kEdges ++ (gateEdges ++ payEdges)⟩

/-- Polynomial-time reduction from `Clique` to `UnweightedTreedepthChordal`. -/
def cliqueToChordalTreedepth (x : CliqueInstance) : TreedepthInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let E := undirectedEdgePairs x.graph
  let m := E.length
  let ku := min n x.m
  let t := choose2Unary ku
  if x.m == 0 then chordalYesInstance
  else if x.m == 1 then
    if decide (0 < n) then chordalYesInstance else chordalNoInstance
  else if decide (x.m ≤ n) && decide (t ≤ m) then
    let W := m + 2
    let D := W * (n + 1) + (m - t)
    ⟨buildChordalGadgetGraph n E ku, D⟩
  else chordalNoInstance

private theorem mem_undirectedEdgePairs {G : Graph} {p : ℕ × ℕ} :
    p ∈ undirectedEdgePairs G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  simp only [undirectedEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hadj⟩, rfl⟩
    exact ⟨hij, hj, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨p.1, Nat.lt_trans hij hj, p.2, ⟨hj, hij, hadj⟩, rfl⟩

private theorem nodup_undirectedEdgePairs (G : Graph) : (undirectedEdgePairs G).Nodup := by
  unfold undirectedEdgePairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.imp fun {a b} hne => ?_
  intro x hx1 hx2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
  obtain ⟨_, _, h2⟩ := List.mem_map.mp hx2
  exact hne (Prod.mk.inj h2).1.symm

private theorem chordalYesInstance_mem : chordalYesInstance ∈ UnweightedTreedepthChordal := by
  rw [mem_UnweightedTreedepthChordal_iff]
  refine ⟨?_, ?_⟩
  · have hbot : chordalYesInstance.graph.induced = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; simp [chordalYesInstance] at hu
    rw [hbot]; exact isChordal_bot
  · have : IsEmpty {v // v ∈ chordalYesInstance.graph.vertices} :=
      ⟨fun ⟨_, h⟩ => by simp [chordalYesInstance] at h⟩
    rw [treedepth_eq_weightedTreedepth, weightedTreedepth_of_isEmpty]
    exact Nat.zero_le _

private theorem chordalNoInstance_notMem : chordalNoInstance ∉ UnweightedTreedepthChordal := by
  rw [mem_UnweightedTreedepthChordal_iff]
  rintro ⟨-, htd⟩
  rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff] at htd
  obtain ⟨T, -, hd⟩ := htd
  have h1 := (weightedDepth_le_iff.mp hd) ⟨0, by simp [chordalNoInstance]⟩
  rw [pathWeight_eq_sum] at h1
  have hmem : (⟨0, by simp [chordalNoInstance]⟩ : {v // v ∈ chordalNoInstance.graph.vertices}) ∈
      T.closedAncestors ⟨0, by simp [chordalNoInstance]⟩ :=
    ForestOrder.mem_closedAncestors.mpr (T.le_refl _)
  have hpos : 1 ≤ ∑ _u ∈ T.closedAncestors ⟨0, by simp [chordalNoInstance]⟩, 1 := by
    simpa using Finset.card_pos.mpr ⟨_, hmem⟩
  have hk0 : chordalNoInstance.k = 0 := rfl
  omega

private theorem chordalNoInstance_isChordal : chordalNoInstance.graph.induced.IsChordal := by
  have hbot : chordalNoInstance.graph.induced = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [chordalNoInstance, Graph.induced_adj, Graph.toSimpleGraph_adj, List.not_mem_nil,
      or_self, and_false]
    exact Iff.rfl
  rw [hbot]; exact isChordal_bot

private theorem buildChordalGadgetGraph_iso {n ku : ℕ} {E : List (ℕ × ℕ)}
    (hE_lt : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n) (hk : ku ≤ n) :
    let m := E.length
    let W := m + 2
    let L := W * (n + 1 - ku) - 1
    let ep : Fin m → Fin n × Fin n := fun idx =>
      let p := E[idx.1]'idx.2
      have hp := hE_lt p (List.getElem_mem idx.2)
      (⟨p.1, Nat.lt_trans hp.1 hp.2⟩, ⟨p.2, hp.2⟩)
    Nonempty ((buildChordalGadgetGraph n E ku).induced ≃g gadgetGraph (W := W) (L := L) ep) := by
  dsimp only
  set m := E.length
  set W := m + 2
  set L1 := W * (n + 1 - ku)
  set L := L1 - 1
  set base := W * (n + 1)
  set N := base + m * L1
  have hW : 0 < W := by omega
  have hL1_pos : 0 < L1 := Nat.mul_pos hW (by omega)
  have hL_succ : L + 1 = L1 := by omega
  let ep : Fin m → Fin n × Fin n := fun idx =>
    let p := E[idx.1]'idx.2
    have hp := hE_lt p (List.getElem_mem idx.2)
    (⟨p.1, Nat.lt_trans hp.1 hp.2⟩, ⟨p.2, hp.2⟩)
  let off : Option (Fin L) → Fin L1 := fun o =>
    match o with | none => ⟨0, hL1_pos⟩ | some j => ⟨1 + j.1, by omega⟩
  let idOf : GadgetVert n m W L → ℕ := fun x =>
    match x with
    | .inl (v, r) => v.1 * W + r.1
    | .inr (idx, o) => base + idx.1 * L1 + (off o).1
  have hid_inl_lt : ∀ v r, idOf (.inl (v, r)) < base := by
    intro v r
    dsimp [idOf]
    have h1 : (v.1 + 1) * W ≤ (n + 1) * W := Nat.mul_le_mul_right W v.2
    have hcomm : (n + 1) * W = base := Nat.mul_comm _ _
    nlinarith [r.2]
  have hid_inr_ge : ∀ idx o, base ≤ idOf (.inr (idx, o)) := fun idx o => by
    dsimp [idOf]; omega
  have hid_lt : ∀ x, idOf x < N := by
    intro x
    cases x with
    | inl a =>
      rcases a with ⟨v, r⟩
      have h1 := hid_inl_lt v r; omega
    | inr a =>
      rcases a with ⟨idx, o⟩
      dsimp [idOf]
      have h1 : (idx.1 + 1) * L1 ≤ m * L1 := Nat.mul_le_mul_right L1 idx.2
      have h2 := (off o).2
      have hN : N = base + m * L1 := rfl
      nlinarith
  have hid_inj : Function.Injective idOf := by
    intro x y hxy
    cases x with
    | inl a =>
      rcases a with ⟨v₁, r₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v₂, r₂⟩
        have h := eq_of_mul_add_eq r₁.2 r₂.2 hxy
        exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      | inr b =>
        rcases b with ⟨idx, o⟩
        have h1 := hid_inl_lt v₁ r₁; have h2 := hid_inr_ge idx o; omega
    | inr a =>
      rcases a with ⟨idx₁, o₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v, r⟩
        have h1 := hid_inl_lt v r; have h2 := hid_inr_ge idx₁ o₁; omega
      | inr b =>
        rcases b with ⟨idx₂, o₂⟩
        dsimp [idOf] at hxy
        have h := eq_of_mul_add_eq (a := idx₁.1) (b := idx₂.1) (off o₁).2 (off o₂).2 (by omega)
        have ho : o₁ = o₂ := by
          cases o₁ <;> cases o₂ <;> dsimp [off] at h
          · rfl
          · omega
          · omega
          · exact congrArg some (Fin.ext (by omega))
        exact congrArg Sum.inr (Prod.ext (Fin.ext h.1) ho)
  let toVert : GadgetVert n m W L → {v // v ∈ (buildChordalGadgetGraph n E ku).vertices} :=
    fun x => ⟨idOf x, List.mem_range.mpr (hid_lt x)⟩
  have htoVert_bij : Function.Bijective toVert := by
    refine ⟨fun x y h => hid_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨u, hu⟩
    have huN : u < N := List.mem_range.mp hu
    by_cases hub : u < base
    · have hv : u / W < n + 1 := by
        rw [Nat.div_lt_iff_lt_mul hW]; rwa [Nat.mul_comm]
      refine ⟨.inl (⟨u / W, hv⟩, ⟨u % W, Nat.mod_lt u hW⟩), Subtype.ext ?_⟩
      dsimp [toVert, idOf]
      have := Nat.div_add_mod u W
      linarith
    · push Not at hub
      let rem := u - base
      have hrem : rem < m * L1 := by omega
      have hidx : rem / L1 < m := by
        rw [Nat.div_lt_iff_lt_mul hL1_pos]; exact hrem
      let q := rem % L1
      have hq : q < L1 := Nat.mod_lt rem hL1_pos
      have hdivmod : (rem / L1) * L1 + q = rem := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod rem L1
      by_cases hq0 : q = 0
      · refine ⟨.inr (⟨rem / L1, hidx⟩, none), Subtype.ext ?_⟩
        dsimp [toVert, idOf, off]; omega
      · refine ⟨.inr (⟨rem / L1, hidx⟩, some ⟨q - 1, by omega⟩), Subtype.ext ?_⟩
        dsimp [toVert, idOf, off]; omega
  let eEquiv : GadgetVert n m W L ≃ {v // v ∈ (buildChordalGadgetGraph n E ku).vertices} :=
    Equiv.ofBijective toVert htoVert_bij
  have hmem_edges : ∀ a b : ℕ, (a, b) ∈ (buildChordalGadgetGraph n E ku).edges ↔
      (a < base ∧ b < base) ∨
      (∃ idx : Fin m, ∃ r : Fin W,
        a = base + idx.1 * L1 ∧
        (b = (ep idx).1.1 * W + r.1 ∨ b = (ep idx).2.1 * W + r.1)) ∨
      (∃ idx : Fin m, ∃ x y : Fin L1,
        a = base + idx.1 * L1 + x.1 ∧ b = base + idx.1 * L1 + y.1) := by
    intro a b
    simp only [buildChordalGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨x, hx, y, hy, rfl, rfl⟩ | ⟨p, hp, hmem⟩ | ⟨idx, hidx, x, hx, y, hy, rfl, rfl⟩)
      · exact Or.inl ⟨hx, hy⟩
      · have hp_eq : E[p.2]? = some p.1 := by
          have := List.mem_zipIdx_iff_getElem?.mp hp
          simpa using this
        obtain ⟨hidx_lt, hp1⟩ := List.getElem?_eq_some_iff.mp hp_eq
        rcases hmem with ⟨r, hr, ha, hb⟩ | ⟨r, hr, ha, hb⟩
        · exact Or.inr (Or.inl ⟨⟨p.2, hidx_lt⟩, ⟨r, hr⟩, ha.symm,
            Or.inl (by dsimp [ep]; rw [hp1, hb])⟩)
        · exact Or.inr (Or.inl ⟨⟨p.2, hidx_lt⟩, ⟨r, hr⟩, ha.symm,
            Or.inr (by dsimp [ep]; rw [hp1, hb])⟩)
      · exact Or.inr (Or.inr ⟨⟨idx, hidx⟩, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩)
    · rintro (⟨ha, hb⟩ | ⟨idx, r, rfl, hb⟩ | ⟨idx, x, y, rfl, rfl⟩)
      · exact Or.inl ⟨a, ha, b, hb, rfl, rfl⟩
      · refine Or.inr (Or.inl ⟨(E[idx.1]'idx.2, idx.1), ?_, ?_⟩)
        · rw [List.mem_zipIdx_iff_getElem?]; simp
        · rcases hb with rfl | rfl
          · exact Or.inl ⟨r.1, r.2, rfl, rfl⟩
          · exact Or.inr ⟨r.1, r.2, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨idx.1, idx.2, x.1, x.2, y.1, y.2, rfl, rfl⟩)
  -- Helper: endpoint pair (base + idx*L1, u*W + r) has first ≥ base and second < base
  have hep_lt_base : ∀ (idx : Fin m) (r : Fin W),
      (ep idx).1.1 * W + r.1 < base ∧ (ep idx).2.1 * W + r.1 < base := by
    intro idx r
    have h1 : ((ep idx).1.1 + 1) * W ≤ (n + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : ((ep idx).2.1 + 1) * W ≤ (n + 1) * W := Nat.mul_le_mul_right W (by omega)
    have hcomm : (n + 1) * W = base := Nat.mul_comm _ _
    constructor <;> nlinarith [r.2]
  have hgate_match : ∀ (idx : Fin m) (o : Option (Fin L)) (v : Fin (n + 1)) (r : Fin W),
      (∃ idx' : Fin m, ∃ r' : Fin W,
        idOf (.inr (idx, o)) = base + idx'.1 * L1 ∧
        (idOf (.inl (v, r)) = (ep idx').1.1 * W + r'.1 ∨
         idOf (.inl (v, r)) = (ep idx').2.1 * W + r'.1)) ↔
      o = none ∧ (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1) := by
    intro idx o v r
    constructor
    · rintro ⟨idx', r', ha, hb⟩
      dsimp [idOf] at ha hb
      have hidx_o := eq_of_mul_add_eq (off o).2 hL1_pos (by omega : idx.1 * L1 + (off o).1 =
        idx'.1 * L1 + 0)
      have hidx_eq : idx = idx' := Fin.ext hidx_o.1
      subst hidx_eq
      have ho : o = none := by
        cases o with
        | none => rfl
        | some j => dsimp [off] at hidx_o; omega
      refine ⟨ho, ?_⟩
      rcases hb with hb | hb
      · exact Or.inl (eq_of_mul_add_eq r.2 r'.2 hb).1
      · exact Or.inr (eq_of_mul_add_eq r.2 r'.2 hb).1
    · rintro ⟨rfl, hv⟩
      refine ⟨idx, r, by simp [idOf, off], ?_⟩
      rcases hv with hv | hv
      · exact Or.inl (by dsimp [idOf]; rw [hv])
      · exact Or.inr (by dsimp [idOf]; rw [hv])
  have hadj_iff : ∀ x y : GadgetVert n m W L,
      (buildChordalGadgetGraph n E ku).induced.Adj (eEquiv x) (eEquiv y) ↔
        (gadgetGraph (W := W) (L := L) ep).Adj x y := by
    intro x y
    change (buildChordalGadgetGraph n E ku).toSimpleGraph.Adj (idOf x) (idOf y) ↔ _
    rw [Graph.toSimpleGraph_adj, hmem_edges, hmem_edges, hid_inj.ne_iff]
    cases x with
    | inl a =>
      rcases a with ⟨v₁, r₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v₂, r₂⟩
        have h1 := hid_inl_lt v₁ r₁; have h2 := hid_inl_lt v₂ r₂
        rw [gadgetGraph_adj_inl_inl]
        exact ⟨fun h heq => h.1 (congrArg Sum.inl heq),
          fun h => ⟨fun heq => h (Sum.inl.inj heq), Or.inl (Or.inl ⟨h1, h2⟩)⟩⟩
      | inr b =>
        rcases b with ⟨idx, o⟩
        have h1 := hid_inl_lt v₁ r₁; have h2 := hid_inr_ge idx o
        rw [gadgetGraph_adj_inl_inr, ← hgate_match idx o v₁ r₁]
        constructor
        · rintro ⟨-, h | h⟩
          · rcases h with ⟨_, hlt⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;> omega
          · rcases h with ⟨hlt, _⟩ | hgate | ⟨_, _, _, _, hb⟩
            · omega
            · exact hgate
            · omega
        · intro hgate
          exact ⟨by simp, Or.inr (Or.inr (Or.inl hgate))⟩
    | inr a =>
      rcases a with ⟨idx₁, o₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v₂, r₂⟩
        have h1 := hid_inr_ge idx₁ o₁; have h2 := hid_inl_lt v₂ r₂
        rw [gadgetGraph_adj_inr_inl, ← hgate_match idx₁ o₁ v₂ r₂]
        constructor
        · rintro ⟨-, h | h⟩
          · rcases h with ⟨hlt, _⟩ | hgate | ⟨_, _, _, _, hb⟩
            · omega
            · exact hgate
            · omega
          · rcases h with ⟨_, hlt⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, _, ha, _⟩ <;> omega
        · intro hgate
          exact ⟨by simp, Or.inl (Or.inr (Or.inl hgate))⟩
      | inr b =>
        rcases b with ⟨idx₂, o₂⟩
        have h1 := hid_inr_ge idx₁ o₁; have h2 := hid_inr_ge idx₂ o₂
        rw [gadgetGraph_adj_inr_inr]
        constructor
        · rintro ⟨hne, h | h⟩
          · rcases h with ⟨hlt, _⟩ | ⟨idx', r', _, hb⟩ | ⟨idx', x', y', ha, hb⟩
            · omega
            · have := hep_lt_base idx' r'; rcases hb with hb | hb <;> omega
            · dsimp [idOf] at ha hb
              have hi1 :=
                (eq_of_mul_add_eq (a := idx₁.1) (b := idx'.1) (off o₁).2 x'.2 (by omega)).1
              have hi2 :=
                (eq_of_mul_add_eq (a := idx₂.1) (b := idx'.1) (off o₂).2 y'.2 (by omega)).1
              have hidx : idx₁ = idx₂ := Fin.ext (hi1.trans hi2.symm)
              exact ⟨hidx, fun ho => hne (by rw [hidx, ho])⟩
          · rcases h with ⟨hlt, _⟩ | ⟨idx', r', _, hb⟩ | ⟨idx', x', y', ha, hb⟩
            · omega
            · have := hep_lt_base idx' r'; rcases hb with hb | hb <;> omega
            · dsimp [idOf] at ha hb
              have hi2 :=
                (eq_of_mul_add_eq (a := idx₂.1) (b := idx'.1) (off o₂).2 x'.2 (by omega)).1
              have hi1 :=
                (eq_of_mul_add_eq (a := idx₁.1) (b := idx'.1) (off o₁).2 y'.2 (by omega)).1
              have hidx : idx₁ = idx₂ := Fin.ext (hi1.trans hi2.symm)
              exact ⟨hidx, fun ho => hne (by rw [hidx, ho])⟩
        · rintro ⟨rfl, ho⟩
          refine ⟨fun h => ho (by injection h with h'; injection h'),
            Or.inl (Or.inr (Or.inr ⟨idx₁, off o₁, off o₂, rfl, rfl⟩))⟩
  exact ⟨(RelIso.symm ⟨eEquiv, fun {x y} => hadj_iff x y⟩)⟩

private theorem isChordal_of_inst_eq {y₁ y₂ : TreedepthInstance} (heq : y₁ = y₂)
    (h : y₂.graph.induced.IsChordal) : y₁.graph.induced.IsChordal :=
  heq ▸ h

/-- Every output graph of `cliqueToChordalTreedepth` is chordal. -/
theorem cliqueToChordalTreedepth_isChordal (x : CliqueInstance) :
    (cliqueToChordalTreedepth x).graph.induced.IsChordal := by
  have hyes : chordalYesInstance.graph.induced.IsChordal :=
    (mem_UnweightedTreedepthChordal_iff.mp chordalYesInstance_mem).1
  set n := x.graph.distinctVertices.length
  set E := undirectedEdgePairs x.graph
  set m := E.length
  set ku := min n x.m
  set t := choose2Unary ku
  cases h0 : (x.m == 0)
  · cases h1 : (x.m == 1)
    · cases hcond : (decide (x.m ≤ n) && decide (t ≤ m))
      · refine isChordal_of_inst_eq (y₂ := chordalNoInstance) ?_ chordalNoInstance_isChordal
        unfold cliqueToChordalTreedepth
        dsimp only [n, E, m, ku, t] at hcond
        simp only [h0, h1, hcond, Bool.false_eq_true, ↓reduceIte]
      · refine isChordal_of_inst_eq
          (y₂ := ⟨buildChordalGadgetGraph n E ku, (m + 2) * (n + 1) + (m - t)⟩) ?_ ?_
        · unfold cliqueToChordalTreedepth
          dsimp only [n, E, m, ku, t] at hcond
          simp only [h0, h1, hcond, Bool.false_eq_true, ↓reduceIte]
          rfl
        · have hE_lt : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n := fun p hp =>
            let ⟨h1', h2', _⟩ := mem_undirectedEdgePairs.mp hp
            ⟨h1', h2'⟩
          obtain ⟨iso⟩ := buildChordalGadgetGraph_iso hE_lt (Nat.min_le_left n x.m)
          exact (Iso.isChordal_iff iso).mpr (gadgetGraph_isChordal _)
    · cases hpos : decide (0 < n)
      · refine isChordal_of_inst_eq (y₂ := chordalNoInstance) ?_ chordalNoInstance_isChordal
        unfold cliqueToChordalTreedepth
        dsimp only [n] at hpos
        simp only [h0, h1, hpos, Bool.false_eq_true, ↓reduceIte]
      · refine isChordal_of_inst_eq (y₂ := chordalYesInstance) ?_ hyes
        unfold cliqueToChordalTreedepth
        dsimp only [n] at hpos
        simp only [h0, h1, hpos, Bool.false_eq_true, ↓reduceIte]
  · refine isChordal_of_inst_eq (y₂ := chordalYesInstance) ?_ hyes
    unfold cliqueToChordalTreedepth
    simp only [h0, ↓reduceIte]

/-- `cliqueToChordalTreedepth x` is a YES instance of `UnweightedTreedepthChordal` if and only if
`x ∈ Clique`. -/
theorem cliqueToChordalTreedepth_mem_iff (x : CliqueInstance) :
    cliqueToChordalTreedepth x ∈ UnweightedTreedepthChordal ↔ x ∈ Clique := by
  unfold cliqueToChordalTreedepth
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  set E := undirectedEdgePairs x.graph
  set m := E.length
  set ku := min n x.m
  set t := choose2Unary ku
  have hclique_fin : x ∈ Clique ↔
      ∃ S : Finset (Fin n), S.card = x.m ∧
        ∀ u ∈ S, ∀ v ∈ S, u < v → (u.1, v.1) ∈ E := by
    rw [mem_Clique_iff]
    let e : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
    constructor
    · rintro ⟨S, hSV, hSclique, hScard⟩
      let Sfin : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (e i : ℕ) ∈ S
      have hcard : Sfin.card = x.m := by
        rw [← hScard]
        refine Finset.card_bij (fun i _ => (e i : ℕ)) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact e.injective (Subtype.ext h)
        · intro v hv
          refine ⟨e.symm ⟨v, hSV v hv⟩, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩
      refine ⟨Sfin, hcard, fun u hu v hv huv => ?_⟩
      have huS : (e u : ℕ) ∈ S := (Finset.mem_filter.mp hu).2
      have hvS : (e v : ℕ) ∈ S := (Finset.mem_filter.mp hv).2
      have hne : (e u : ℕ) ≠ (e v : ℕ) := fun h => huv.ne (e.injective (Subtype.ext h))
      have hadj : x.graph.toSimpleGraph.Adj (e u : ℕ) (e v : ℕ) := hSclique huS hvS hne
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at hadj
      exact mem_undirectedEdgePairs.mpr ⟨huv, v.2, hadj⟩
    · rintro ⟨Sfin, hScard, hSadj⟩
      refine ⟨Sfin.image fun i => (e i : ℕ), ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact (e i).2
      · intro a ha b hb hab
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h => hab (by rw [h])
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hmem := (mem_undirectedEdgePairs.mp (hSadj i hi j hj hlt)).2.2
          rwa [← Graph.vertexEquiv_apply, ← Graph.vertexEquiv_apply] at hmem
        · have hmem := (mem_undirectedEdgePairs.mp (hSadj j hj i hi hgt)).2.2
          rw [← Graph.vertexEquiv_apply, ← Graph.vertexEquiv_apply] at hmem
          exact hmem.symm
      · rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h)), hScard]
  split_ifs with h0 h1 hpos hcond
  · have hxm : x.m = 0 := by simpa using h0
    simp only [chordalYesInstance_mem, true_iff]
    rw [hclique_fin, hxm]
    exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  · have hxm : x.m = 1 := by simpa using h1
    have hn0 : 0 < n := by simpa using hpos
    simp only [chordalYesInstance_mem, true_iff]
    rw [hclique_fin, hxm]
    exact ⟨{⟨0, hn0⟩}, Finset.card_singleton _, fun u hu v hv huv => by
      rw [Finset.mem_singleton] at hu hv; rw [hu, hv] at huv; exact False.elim (lt_irrefl _ huv)⟩
  · have hxm : x.m = 1 := by simpa using h1
    have hn0 : n = 0 := by simp at hpos; omega
    simp only [chordalNoInstance_notMem, false_iff]
    rw [hclique_fin, hxm]
    rintro ⟨S, hScard, -⟩
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hkn, htm⟩
    have hk2 : 2 ≤ x.m := by simp only [beq_iff_eq] at h0 h1; omega
    have hku_eq : ku = x.m := Nat.min_eq_right hkn
    have hE_lt : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n := fun p hp =>
      let ⟨h1, h2, _⟩ := mem_undirectedEdgePairs.mp hp
      ⟨h1, h2⟩
    obtain ⟨iso⟩ := buildChordalGadgetGraph_iso hE_lt (Nat.min_le_left n x.m)
    let ep : Fin m → Fin n × Fin n := fun idx =>
      let p := E[idx.1]'idx.2
      have hp := hE_lt p (List.getElem_mem idx.2)
      (⟨p.1, Nat.lt_trans hp.1 hp.2⟩, ⟨p.2, hp.2⟩)
    have hep_inj : Function.Injective ep := by
      intro i j hij
      have hp : E[i.1]'i.2 = E[j.1]'j.2 := Prod.ext
        (congrArg (fun q : Fin n × Fin n => q.1.1) hij)
        (congrArg (fun q : Fin n × Fin n => q.2.1) hij)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_undirectedEdgePairs x.graph)).mp hp)
    have hep_lt : ∀ idx, (ep idx).1 < (ep idx).2 := fun idx =>
      (hE_lt _ (List.getElem_mem idx.2)).1
    have hch : (buildChordalGadgetGraph n E ku).induced.IsChordal :=
      (Iso.isChordal_iff iso).mpr (gadgetGraph_isChordal ep)
    have htd_eq : treedepth (buildChordalGadgetGraph n E ku).induced =
        treedepth (gadgetGraph (W := m + 2) (L := (m + 2) * (n + 1 - ku) - 1) ep) :=
      treedepth_iso_eq iso
    rw [mem_UnweightedTreedepthChordal_iff]
    simp only [hch, true_and, htd_eq]
    have hiff := treedepth_gadgetGraph_iff ep hep_inj hep_lt (hku_eq ▸ hk2) (hku_eq ▸ hkn)
      (two_mul_choose2Unary ku) htm
    dsimp only at hiff
    rw [hiff, hclique_fin, hku_eq]
    constructor
    · rintro ⟨S, hScard, hS⟩
      refine ⟨S, hScard, fun u hu v hv huv => ?_⟩
      obtain ⟨idx, hidx⟩ := hS u hu v hv huv
      have h1 : (u.1, v.1) = E[idx.1]'idx.2 := Prod.ext
        (congrArg (fun q : Fin n × Fin n => q.1.1) hidx).symm
        (congrArg (fun q : Fin n × Fin n => q.2.1) hidx).symm
      rw [h1]; exact List.getElem_mem idx.2
    · rintro ⟨S, hScard, hS⟩
      refine ⟨S, hScard, fun u hu v hv huv => ?_⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hS u hu v hv huv)
      exact ⟨⟨idx, hidx_lt⟩, Prod.ext (Fin.ext (congrArg Prod.fst hidx_eq))
        (Fin.ext (congrArg Prod.snd hidx_eq))⟩
  · simp only [chordalNoInstance_notMem, false_iff]
    rw [hclique_fin]
    rintro ⟨S, hScard, hS⟩
    have hle_n : x.m ≤ n := by rw [← hScard]; simpa using S.card_le_univ
    have hku_eq : ku = x.m := Nat.min_eq_right hle_n
    let P_S := (S ×ˢ S).filter fun p => p.1 < p.2
    have hPS_le : P_S.card ≤ m := by
      let f : Fin n × Fin n → ℕ × ℕ := fun p => (p.1.1, p.2.1)
      have hfinj : Function.Injective f := fun _ _ h =>
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      have hsub : P_S.image f ⊆ E.toFinset := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        rcases Finset.mem_product.mp hpS with ⟨h1, h2⟩
        exact List.mem_toFinset.mpr (hS p.1 h1 p.2 h2 hlt)
      calc P_S.card = (P_S.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ E.toFinset.card := Finset.card_le_card hsub
        _ ≤ E.length := List.toFinset_card_le E
    have h2PS : 2 * P_S.card = S.card * (S.card - 1) := card_orderedPairs_fin S
    rw [hScard] at h2PS
    have h2t : 2 * t = x.m * (x.m - 1) := by
      have h := two_mul_choose2Unary ku
      change 2 * t = ku * (ku - 1) at h
      rwa [hku_eq] at h
    have htm : t ≤ m := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond ⟨hle_n, htm⟩

/-! ### Polynomial-time computability of `cliqueToChordalTreedepth` -/

private theorem computableInPolyTime_undirectedEdgePairs :
    ComputableInPolyTime undirectedEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold undirectedEdgePairs
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary := (length encNat).comp hV
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hn
  refine flatMapWithInput hrange ?_
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := fst _ _
  have hi : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
      (encPair encGraph encUnary) encUnary := snd _ _
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput (hrange.comp hG) ?_
    have hp := fst (encPair encGraph encUnary) encUnary
    have hj := snd (encPair encGraph encUnary) encUnary
    have hG2 := hG.comp hp
    have hi2 := hi.comp hp
    have hV2 := hV.comp hG2
    have hlt := unary_lt' hi2 hj
    have hvi := (listGetD (encA := encNat) 0).comp (hV2.prod hi2)
    have hvj := (listGetD (encA := encNat) 0).comp (hV2.prod hj)
    have hadj := Graph.computableInPolyTime_adjBool_comp hG2 hvi hvj
    exact bool_and.comp (hlt.prod hadj)
  refine mapWithInput hfilt ?_
  exact (hi.comp (fst _ _)).prod (snd _ _)

private theorem computableInPolyTime_choose2Unary :
    ComputableInPolyTime choose2Unary encUnary encUnary := by
  unfold choose2Unary
  exact (length encUnary).comp (flatMapWithInput range (range.comp (snd encUnary encUnary)))

private theorem computableInPolyTime_buildChordalGadgetGraph :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => buildChordalGadgetGraph p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) encGraph := by
  set encP := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hE : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      encP (encList (encPair encUnary encUnary)) :=
    (snd _ _).comp (fst _ _)
  have hku : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2) encP encUnary :=
    snd _ _
  have hm : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.length)
      encP encUnary := (length (encPair encUnary encUnary)).comp hE
  have hn' := unary_add' hn (const 1)
  have hW := unary_add' hm (const 2)
  have hL1 := unary_mul' hW (unary_sub' hn' hku)
  have hbase := unary_mul' hW hn'
  have hN := unary_add' hbase (unary_mul' hm hL1)
  have hverts : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        List.range ((p.1.2.length + 2) * (p.1.1 + 1) +
          p.1.2.length * ((p.1.2.length + 2) * (p.1.1 + 1 - p.2))))
      encP (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hN)).of_enc_eq fun _ => by simp
  have hkEdges : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range ((p.1.2.length + 2) * (p.1.1 + 1))).flatMap fun a =>
          (List.range ((p.1.2.length + 2) * (p.1.1 + 1))).map fun b => (a, b))
      encP (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hbase) ?_
    refine mapWithInput (range.comp (hbase.comp (fst _ _))) ?_
    exact (unary_to_binary.comp ((snd encP encUnary).comp (fst _ _))).prod
      (unary_to_binary.comp (snd (encPair encP encUnary) encUnary))
  have hgateEdges : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        p.1.2.zipIdx.flatMap fun q =>
          let b := (p.1.2.length + 2) * (p.1.1 + 1) +
            q.2 * ((p.1.2.length + 2) * (p.1.1 + 1 - p.2))
          ((List.range (p.1.2.length + 2)).map fun r =>
            (b, q.1.1 * (p.1.2.length + 2) + r)) ++
          ((List.range (p.1.2.length + 2)).map fun r =>
            (b, q.1.2 * (p.1.2.length + 2) + r)))
      encP (encList (encPair encNat encNat)) := by
    set encQ := encPair (encPair encUnary encUnary) encUnary
    refine flatMapWithInput ((zipIdx _).comp hE) ?_
    have hp := fst encP encQ
    have hq := snd encP encQ
    have hb_u := unary_add' (hbase.comp hp) (unary_mul' ((snd _ _).comp hq) (hL1.comp hp))
    have hW' := hW.comp hp
    have hq1 := (fst _ _).comp ((fst _ _).comp hq)
    have hq2 := (snd _ _).comp ((fst _ _).comp hq)
    have hL : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) =>
          (List.range (s.1.1.2.length + 2)).map fun r =>
            ((s.1.1.2.length + 2) * (s.1.1.1 + 1) +
                s.2.2 * ((s.1.1.2.length + 2) * (s.1.1.1 + 1 - s.1.2)),
              s.2.1.1 * (s.1.1.2.length + 2) + r))
        (encPair encP encQ) (encList (encPair encNat encNat)) := by
      refine mapWithInput (range.comp hW') ?_
      have hs := fst (encPair encP encQ) encUnary
      have hr := snd (encPair encP encQ) encUnary
      exact (unary_to_binary.comp (hb_u.comp hs)).prod
        (unary_to_binary.comp (unary_add' (unary_mul' (hq1.comp hs) (hW'.comp hs)) hr))
    have hR : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) =>
          (List.range (s.1.1.2.length + 2)).map fun r =>
            ((s.1.1.2.length + 2) * (s.1.1.1 + 1) +
                s.2.2 * ((s.1.1.2.length + 2) * (s.1.1.1 + 1 - s.1.2)),
              s.2.1.2 * (s.1.1.2.length + 2) + r))
        (encPair encP encQ) (encList (encPair encNat encNat)) := by
      refine mapWithInput (range.comp hW') ?_
      have hs := fst (encPair encP encQ) encUnary
      have hr := snd (encPair encP encQ) encUnary
      exact (unary_to_binary.comp (hb_u.comp hs)).prod
        (unary_to_binary.comp (unary_add' (unary_mul' (hq2.comp hs) (hW'.comp hs)) hr))
    exact (listAppend _).comp (hL.prod hR)
  have hpayEdges : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range p.1.2.length).flatMap fun idx =>
          let off := (p.1.2.length + 2) * (p.1.1 + 1) +
            idx * ((p.1.2.length + 2) * (p.1.1 + 1 - p.2))
          (List.range ((p.1.2.length + 2) * (p.1.1 + 1 - p.2))).flatMap fun a =>
            (List.range ((p.1.2.length + 2) * (p.1.1 + 1 - p.2))).map fun b =>
              (off + a, off + b))
      encP (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hp := fst encP encUnary
    have hidx := snd encP encUnary
    have hoff := unary_add' (hbase.comp hp) (unary_mul' hidx (hL1.comp hp))
    have hL1' := hL1.comp hp
    refine flatMapWithInput (range.comp hL1') ?_
    have hs := fst (encPair encP encUnary) encUnary
    have ha := snd (encPair encP encUnary) encUnary
    refine mapWithInput (range.comp (hL1'.comp hs)) ?_
    have ht := fst (encPair (encPair encP encUnary) encUnary) encUnary
    have hb := snd (encPair (encPair encP encUnary) encUnary) encUnary
    have hoff' := hoff.comp (hs.comp ht)
    have ha' := ha.comp ht
    exact (unary_to_binary.comp (unary_add' hoff' ha')).prod
      (unary_to_binary.comp (unary_add' hoff' hb))
  have hedges :=
    (listAppend _).comp (hkEdges.prod ((listAppend _).comp (hgateEdges.prod hpayEdges)))
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_cliqueToChordalTreedepth :
    ComputableInPolyTime cliqueToChordalTreedepth encCliqueInstance encTreedepthInstance := by
  unfold cliqueToChordalTreedepth
  have hG := encCliqueInstance_graph_polyTime (id' (encIn := encCliqueInstance))
  have hk := encCliqueInstance_m_polyTime (id' (encIn := encCliqueInstance))
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hE := computableInPolyTime_undirectedEdgePairs.comp hG
  have hm := (length (encPair encUnary encUnary)).comp hE
  have hku := binary_min_unary' hn hk
  have ht := computableInPolyTime_choose2Unary.comp hku
  have hc0 := ComputableInPolyTime.beq hk (const 0)
  have hc1 := ComputableInPolyTime.beq hk (const 1)
  have hpos := unary_lt' (const 0) hn
  have hkn := binary_le' hk (unary_to_binary.comp hn)
  have htm := unary_le' ht hm
  have hcond := bool_and.comp (hkn.prod htm)
  have hmainGraph := computableInPolyTime_buildChordalGadgetGraph.comp ((hn.prod hE).prod hku)
  have hD := unary_to_binary.comp
    (unary_add' (unary_mul' (unary_add' hm (const 2)) (unary_add' hn (const 1)))
      (unary_sub' hm ht))
  have hmain := encTreedepthInstance_mk_polyTime hmainGraph hD
  exact hc0.ite' (const chordalYesInstance)
    (hc1.ite' (hpos.ite' (const chordalYesInstance) (const chordalNoInstance))
      (hcond.ite' hmain (const chordalNoInstance)))

/-- `Clique` reduces in polynomial time to unweighted **Treedepth** on chordal graphs. -/
theorem polyTimeReducible_Clique_UnweightedTreedepthChordal :
    PolyTimeReducible encCliqueInstance encTreedepthInstance Clique UnweightedTreedepthChordal :=
  ⟨cliqueToChordalTreedepth, computableInPolyTime_cliqueToChordalTreedepth,
    fun x => (cliqueToChordalTreedepth_mem_iff x).symm⟩

/-- `Clique` reduces in polynomial time to unweighted **Treedepth**. -/
theorem polyTimeReducible_Clique_UnweightedTreedepth :
    PolyTimeReducible encCliqueInstance encTreedepthInstance Clique UnweightedTreedepth :=
  ⟨cliqueToChordalTreedepth, computableInPolyTime_cliqueToChordalTreedepth, fun x => by
    have hch := cliqueToChordalTreedepth_isChordal x
    have hiff := cliqueToChordalTreedepth_mem_iff x
    rw [mem_UnweightedTreedepthChordal_iff] at hiff
    rw [mem_UnweightedTreedepth_iff]
    exact Iff.symm (by simpa [hch] using hiff)⟩

/-- Unweighted **Treedepth** on chordal graphs is NP-hard (`main.tex:370`). -/
theorem UnweightedTreedepthChordal_npHard :
    NPHard encTreedepthInstance UnweightedTreedepthChordal :=
  Clique_npHard.trans polyTimeReducible_Clique_UnweightedTreedepthChordal

/-- Unweighted **Treedepth** is NP-hard. -/
theorem UnweightedTreedepth_npHard :
    NPHard encTreedepthInstance UnweightedTreedepth :=
  Clique_npHard.trans polyTimeReducible_Clique_UnweightedTreedepth

/-! ### Unit-weight reduction to Weighted Treedepth (`main.tex:370`) -/

/-- Assign weight `1` to every declared vertex of an unweighted treedepth instance
(`main.tex:370`). -/
def unweightedToWeightedUnit (x : TreedepthInstance) : WeightedGraphInstance :=
  ⟨x.graph, x.graph.vertices.map (fun _ => 1), x.k⟩

theorem computableInPolyTime_unweightedToWeightedUnit :
    ComputableInPolyTime unweightedToWeightedUnit encTreedepthInstance
      encWeightedGraphInstance := by
  unfold unweightedToWeightedUnit
  have hG := encTreedepthInstance_graph_polyTime (id' (encIn := encTreedepthInstance))
  have hk := encTreedepthInstance_k_polyTime (id' (encIn := encTreedepthInstance))
  have hvs := encGraph_vertices_polyTime hG
  have hw := (map (encA := encNat) (encB := encNat) (const 1)).comp hvs
  exact encWeightedGraphInstance_mk_polyTime hG hw hk

private theorem unweightedToWeightedUnit_weightFn (x : TreedepthInstance) :
    (unweightedToWeightedUnit x).weightFn = fun _ => 1 := by
  funext ⟨v, hv⟩
  rw [WeightedGraphInstance.weightFn_apply]
  dsimp [unweightedToWeightedUnit]
  exact colorOf_map hv

private theorem unweightedToWeightedUnit_posWeights (x : TreedepthInstance) :
    (unweightedToWeightedUnit x).HasPositiveWeights := by
  rw [WeightedGraphInstance.hasPositiveWeights_iff]
  intro v hv
  dsimp [unweightedToWeightedUnit] at hv ⊢
  rw [colorOf_map hv]
  exact Nat.one_pos

theorem unweightedToWeightedUnit_mem_iff (x : TreedepthInstance) :
    unweightedToWeightedUnit x ∈ WeightedTreedepth ↔ x ∈ UnweightedTreedepth := by
  rw [mem_WeightedTreedepth_iff, mem_UnweightedTreedepth_iff,
    unweightedToWeightedUnit_weightFn, treedepth_eq_weightedTreedepth]
  exact ⟨fun h => h.2, fun h => ⟨unweightedToWeightedUnit_posWeights x, h⟩⟩

theorem unweightedToWeightedUnit_mem_chordal_iff (x : TreedepthInstance) :
    unweightedToWeightedUnit x ∈ WeightedTreedepthChordal ↔ x ∈ UnweightedTreedepthChordal := by
  rw [mem_WeightedTreedepthChordal_iff, mem_UnweightedTreedepthChordal_iff,
    unweightedToWeightedUnit_mem_iff, mem_UnweightedTreedepth_iff]
  exact and_comm

theorem unweightedToWeightedUnit_mem_chordalPolyBounded_iff (c : ℕ) (x : TreedepthInstance) :
    unweightedToWeightedUnit x ∈ WeightedTreedepthChordalPolyBounded c ↔
      x ∈ UnweightedTreedepthChordal := by
  have hbound : ∀ v ∈ x.graph.vertices,
      colorOf x.graph (x.graph.vertices.map (fun _ => 1)) v ≤
        x.graph.vertices.toFinset.card ^ c := by
    intro v hv
    rw [colorOf_map hv]
    have hpos : 1 ≤ x.graph.vertices.toFinset.card :=
      Finset.card_pos.mpr ⟨v, List.mem_toFinset.mpr hv⟩
    exact Nat.one_le_pow c _ hpos
  rw [mem_WeightedTreedepthChordalPolyBounded_iff, mem_WeightedTreedepthPolyBounded_iff,
    mem_UnweightedTreedepthChordal_iff, unweightedToWeightedUnit_mem_iff,
    mem_UnweightedTreedepth_iff]
  dsimp [unweightedToWeightedUnit]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨h1, hbound⟩, h2⟩⟩

/-- Unweighted treedepth on chordal graphs reduces in polynomial time to weighted treedepth on
chordal graphs (`main.tex:370`). -/
theorem polyTimeReducible_UnweightedTreedepthChordal_WeightedTreedepthChordal :
    PolyTimeReducible encTreedepthInstance encWeightedGraphInstance
      UnweightedTreedepthChordal WeightedTreedepthChordal :=
  ⟨unweightedToWeightedUnit, computableInPolyTime_unweightedToWeightedUnit,
    fun x => (unweightedToWeightedUnit_mem_chordal_iff x).symm⟩

/-- Unweighted treedepth on chordal graphs reduces in polynomial time to polynomially-weighted
treedepth on chordal graphs. -/
theorem polyTimeReducible_UnweightedTreedepthChordal_WeightedTreedepthChordalPolyBounded (c : ℕ) :
    PolyTimeReducible encTreedepthInstance encWeightedGraphInstance
      UnweightedTreedepthChordal (WeightedTreedepthChordalPolyBounded c) :=
  ⟨unweightedToWeightedUnit, computableInPolyTime_unweightedToWeightedUnit,
    fun x => (unweightedToWeightedUnit_mem_chordalPolyBounded_iff c x).symm⟩

/-- **Theorem 1 (NP-hardness part, `thm:fpt`, `main.tex:365-370`)**: **Weighted Treedepth** is
NP-hard even on chordal graphs. -/
theorem WeightedTreedepthChordal_npHard :
    NPHard encWeightedGraphInstance WeightedTreedepthChordal :=
  UnweightedTreedepthChordal_npHard.trans
    polyTimeReducible_UnweightedTreedepthChordal_WeightedTreedepthChordal

/-- **Weighted Treedepth** with polynomially bounded weights (`w(v) ≤ |V|^c`) is NP-hard even on
chordal graphs. -/
theorem WeightedTreedepthChordalPolyBounded_npHard (c : ℕ) :
    NPHard encWeightedGraphInstance (WeightedTreedepthChordalPolyBounded c) :=
  UnweightedTreedepthChordal_npHard.trans
    (polyTimeReducible_UnweightedTreedepthChordal_WeightedTreedepthChordalPolyBounded c)

/-- General **Weighted Treedepth** is NP-hard. -/
theorem WeightedTreedepth_npHard :
    NPHard encWeightedGraphInstance WeightedTreedepth :=
  UnweightedTreedepth_npHard.trans
    ⟨unweightedToWeightedUnit, computableInPolyTime_unweightedToWeightedUnit,
      fun x => (unweightedToWeightedUnit_mem_iff x).symm⟩

/-- General **Weighted Treedepth** is NP-complete. -/
theorem WeightedTreedepth_npComplete :
    NPComplete encWeightedGraphInstance WeightedTreedepth :=
  ⟨WeightedTreedepth.mem_NP, WeightedTreedepth_npHard⟩

end Papers.arxiv_2510_18584
