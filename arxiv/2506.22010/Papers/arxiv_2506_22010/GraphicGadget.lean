module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.GraphicBridge
public import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Graphic Matroids: `Force_{k+1}` Gadget Construction and Polynomial-Time Computability

Construction, structural degree/edge-count/connectivity lemmas, and polynomial-time computability
of the `SAT → GraphicFTB k` reduction gadget graph used to prove Observation 1 (`obs:hard-k`) of
Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid
Bases* (`arXiv:2506.22010`).

## Main definitions

- `SatVert`, `parentIsClause`, `nextClause`, `satAdjDir`, `satAdj`, `satVerts`, `satBudget`,
  `satToGraphicFTB`: height-2 skeleton tree with `Force_{k+1}` simple-graph forcing gadgets and
  variable `6p`-cycles.
- `satSimpleGraph`, `satGraphIso`: abstract simple graph on `Subtype (· ∈ satVerts k φ)`
  isomorphic to `(Graph.ofAdj (satVerts k φ) (satAdj φ)).induced`.

## Main results

- `forceGadget_cut_bounds`: cut-edge lower bounds for a single `Force_{k+1}` gadget.
- `satSimpleGraph_gadget_degree`, `satSimpleGraph_gadgetEdges_card`, `satSimpleGraph_connected`:
  exact gadget vertex degrees, total gadget edge count, and connectedness.
- `computableInPolyTime_satToGraphicFTB`: polynomial-time computability of `satToGraphicFTB k`.
-/

public section

open Set Function SimpleGraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section GraphicGadgetDefs

/-- Structured vertex label `(((tag, i), (j, pos)), q)` for the `SAT → GraphicFTB k` gadget graph.
Every coordinate is a small natural number encoded in unary. -/
abbrev SatVert := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ

/-- Unary-coordinate encoding of `SatVert`. -/
abbrev encSatVert : SatVert ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary

/-- Whether leaf `(i, j, pos)` (`pos ∈ {0, ..., 5}`) attaches to clause node `a_j` rather than
the root `r`:
- `pos ∈ {1, 2}` attaches to `a_j` iff the positive literal `(vars[i], true)` occurs in `φ[j]`;
- `pos ∈ {4, 5}` attaches to `a_j` iff the negative literal `(vars[i], false)` occurs in `φ[j]`;
- `pos ∈ {0, 3}` always attaches to the root `r`. -/
@[expose] def parentIsClause (φ : CNF ℕ) (vars : List ℕ) (i j pos : ℕ) : Bool :=
  ((pos == 1 || pos == 2) && decide ((vars.getD i 0, true) ∈ φ.getD j [])) ||
  ((pos == 4 || pos == 5) && decide ((vars.getD i 0, false) ∈ φ.getD j []))

/-- Next clause index modulo `p` (without division/modulus). -/
@[expose] def nextClause (p j : ℕ) : ℕ :=
  if j + 1 == p then 0 else j + 1

/-- Directed (irreflexive) adjacency relation for the `SAT → GraphicFTB k` reduction graph. -/
@[expose] def satAdjDir (φ : CNF ℕ) (vars : List ℕ) (p : ℕ) (v₁ v₂ : SatVert) : Bool :=
  let t₁ := v₁.1.1.1; let i₁ := v₁.1.1.2; let j₁ := v₁.1.2.1; let pos₁ := v₁.1.2.2; let q₁ := v₁.2
  let t₂ := v₂.1.1.1; let i₂ := v₂.1.1.2; let j₂ := v₂.1.2.1; let pos₂ := v₂.1.2.2; let q₂ := v₂.2
  (t₁ == 0 && t₂ == 3) ||
  (t₁ == 1 && t₂ == 3 && j₁ == j₂) ||
  (t₁ == 3 && t₂ == 3 && j₁ == j₂ && q₁ != q₂) ||
  (t₁ == 2 && t₂ == 4 && i₁ == i₂ && j₁ == j₂ && pos₁ == pos₂) ||
  (t₁ == 0 && t₂ == 4 && !parentIsClause φ vars i₂ j₂ pos₂) ||
  (t₁ == 1 && t₂ == 4 && j₁ == j₂ && parentIsClause φ vars i₂ j₂ pos₂) ||
  (t₁ == 4 && t₂ == 4 && i₁ == i₂ && j₁ == j₂ && pos₁ == pos₂ && q₁ != q₂) ||
  (t₁ == 2 && t₂ == 2 && i₁ == i₂ && j₁ == j₂ &&
    ((pos₁ == 0 && pos₂ == 1) || (pos₁ == 2 && pos₂ == 3) || (pos₁ == 4 && pos₂ == 5))) ||
  (t₁ == 2 && t₂ == 2 && i₁ == i₂ &&
    ((j₁ == j₂ && ((pos₁ == 1 && pos₂ == 2) || (pos₁ == 3 && pos₂ == 4))) ||
     (pos₁ == 5 && pos₂ == 0 && j₂ == nextClause p j₁)))

/-- Symmetric irreflexive adjacency relation for the `SAT → GraphicFTB k` reduction graph. -/
@[expose] def satAdj (φ : CNF ℕ) (v₁ v₂ : SatVert) : Bool :=
  let vars := φ.distinctVars
  let p := φ.length
  satAdjDir φ vars p v₁ v₂ || satAdjDir φ vars p v₂ v₁

/-- Vertex list for the `SAT → GraphicFTB k` reduction graph (all entries distinct). -/
@[expose] def satVerts (k : ℕ) (φ : CNF ℕ) : List SatVert :=
  let p := φ.length
  let n := φ.distinctVars.length
  [(((0, 0), (0, 0)), 0)] ++
  ((List.range p).map fun j ↦ (((1, 0), (j, 0)), 0)) ++
  ((List.range n).flatMap fun i ↦
    (List.range p).flatMap fun j ↦
      (List.range 6).map fun pos ↦ (((2, i), (j, pos)), 0)) ++
  ((List.range p).flatMap fun j ↦
    (List.range k).map fun q ↦ (((3, 0), (j, 0)), q)) ++
  ((List.range n).flatMap fun i ↦
    (List.range p).flatMap fun j ↦
      (List.range 6).flatMap fun pos ↦
        (List.range k).map fun q ↦ (((4, i), (j, pos)), q))

/-- Target edge budget for the non-degenerate `SAT → GraphicFTB k` reduction instance. -/
@[expose] def satBudget (k : ℕ) (φ : CNF ℕ) : ℕ :=
  let p := φ.length
  let n := φ.distinctVars.length
  (p + 6 * n * p) * (k * (k + 3) / 2) + 3 * n * p

/-- Fixed YES-instance `K_{k+2}` with budget `(k + 1)(k + 2) / 2`. -/
@[expose] def yesGraphicFTB (k : ℕ) : Cslib.Complexity.Graph × ℕ :=
  (Cslib.Complexity.Graph.ofAdj (List.range (k + 2)) (fun u v ↦ u != v),
    (k + 1) * (k + 2) / 2)

/-- Fixed NO-instance `K_2` with budget `1`. -/
@[expose] def noGraphicFTB : Cslib.Complexity.Graph × ℕ :=
  (Cslib.Complexity.Graph.ofAdj [0, 1] (fun u v ↦ u != v), 1)

/-- Evaluation formula for `parentIsClause`. -/
theorem parentIsClause_eq (φ : CNF ℕ) (vars : List ℕ) (i j pos : ℕ) :
    parentIsClause φ vars i j pos =
      (((pos == 1 || pos == 2) && decide ((vars.getD i 0, true) ∈ φ.getD j [])) ||
       ((pos == 4 || pos == 5) && decide ((vars.getD i 0, false) ∈ φ.getD j []))) :=
  rfl

/-- Evaluation formula for `nextClause`. -/
theorem nextClause_eq (p j : ℕ) :
    nextClause p j = if j + 1 == p then 0 else j + 1 :=
  rfl

/-- Evaluation formula for `satAdjDir`. -/
theorem satAdjDir_eq (φ : CNF ℕ) (vars : List ℕ) (p : ℕ) (v₁ v₂ : SatVert) :
    satAdjDir φ vars p v₁ v₂ =
      let t₁ := v₁.1.1.1; let i₁ := v₁.1.1.2; let j₁ := v₁.1.2.1; let pos₁ := v₁.1.2.2
      let q₁ := v₁.2; let t₂ := v₂.1.1.1; let i₂ := v₂.1.1.2; let j₂ := v₂.1.2.1
      let pos₂ := v₂.1.2.2; let q₂ := v₂.2
      ((t₁ == 0 && t₂ == 3) ||
      (t₁ == 1 && t₂ == 3 && j₁ == j₂) ||
      (t₁ == 3 && t₂ == 3 && j₁ == j₂ && q₁ != q₂) ||
      (t₁ == 2 && t₂ == 4 && i₁ == i₂ && j₁ == j₂ && pos₁ == pos₂) ||
      (t₁ == 0 && t₂ == 4 && !parentIsClause φ vars i₂ j₂ pos₂) ||
      (t₁ == 1 && t₂ == 4 && j₁ == j₂ && parentIsClause φ vars i₂ j₂ pos₂) ||
      (t₁ == 4 && t₂ == 4 && i₁ == i₂ && j₁ == j₂ && pos₁ == pos₂ && q₁ != q₂) ||
      (t₁ == 2 && t₂ == 2 && i₁ == i₂ && j₁ == j₂ &&
        ((pos₁ == 0 && pos₂ == 1) || (pos₁ == 2 && pos₂ == 3) || (pos₁ == 4 && pos₂ == 5))) ||
      (t₁ == 2 && t₂ == 2 && i₁ == i₂ &&
        ((j₁ == j₂ && ((pos₁ == 1 && pos₂ == 2) || (pos₁ == 3 && pos₂ == 4))) ||
         (pos₁ == 5 && pos₂ == 0 && j₂ == nextClause p j₁)))) :=
  rfl

/-- Evaluation formula for `satAdj`. -/
theorem satAdj_eq (φ : CNF ℕ) (v₁ v₂ : SatVert) :
    satAdj φ v₁ v₂ =
      (satAdjDir φ φ.distinctVars φ.length v₁ v₂ ||
       satAdjDir φ φ.distinctVars φ.length v₂ v₁) :=
  rfl

/-- Evaluation formula for `satBudget`. -/
theorem satBudget_eq (k : ℕ) (φ : CNF ℕ) :
    satBudget k φ =
      (φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k + 3) / 2) +
        3 * φ.distinctVars.length * φ.length :=
  rfl

/-- Full polynomial-time reduction from `SAT` to `GraphicFTB k`. -/
@[expose] def satToGraphicFTB (k : ℕ) (φ : CNF ℕ) : Cslib.Complexity.Graph × ℕ :=
  if φ.isEmpty then yesGraphicFTB k
  else if φ.any List.isEmpty then noGraphicFTB
  else (Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ), satBudget k φ)

/-- Evaluation formula for `satToGraphicFTB`. -/
theorem satToGraphicFTB_eq (k : ℕ) (φ : CNF ℕ) :
    satToGraphicFTB k φ =
      if φ.isEmpty then yesGraphicFTB k
      else if φ.any List.isEmpty then noGraphicFTB
      else (Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ), satBudget k φ) :=
  rfl

/-- Helper: `yesGraphicFTB k ∈ GraphicFTB k` for every `k ≥ 1`. -/
theorem yesGraphicFTB_mem (k : ℕ) (hk : 1 ≤ k) : yesGraphicFTB k ∈ GraphicFTB k := by
  classical
  rw [mem_graphicFTB_iff]
  refine ⟨Nat.div_pos (by nlinarith) (by decide), ?_⟩
  let G := (yesGraphicFTB k).1.induced
  have hiso : G ≃g (⊤ : SimpleGraph (Fin (k + 2))) :=
    { toEquiv :=
        { toFun := fun ⟨i, hi⟩ ↦
            ⟨i, by simpa [yesGraphicFTB, Cslib.Complexity.Graph.ofAdj] using hi⟩
          invFun := fun i ↦ ⟨i.1, by simp [yesGraphicFTB, Cslib.Complexity.Graph.ofAdj]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := by
        intro ⟨i, hi⟩ ⟨j, hj⟩
        have hi' : i < k + 2 := by simpa [yesGraphicFTB, Cslib.Complexity.Graph.ofAdj] using hi
        have hj' : j < k + 2 := by simpa [yesGraphicFTB, Cslib.Complexity.Graph.ofAdj] using hj
        change (⟨i, hi'⟩ : Fin (k + 2)) ≠ ⟨j, hj'⟩ ↔ G.Adj ⟨i, hi⟩ ⟨j, hj⟩
        simp only [G, yesGraphicFTB, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.ofAdj_adj, ne_eq, Fin.mk.injEq]
        constructor
        · intro hne
          refine ⟨hne, by simpa using hi', by simpa using hj', ?_⟩
          simp [hne]
        · rintro ⟨hne, _⟩; exact hne }
  have hKconn : (⊤ : SimpleGraph (Fin (k + 2))).IsEdgeConnected (k + 1 : ℕ) := by
    rw [isEdgeConnected_iff_cut_card]
    intro S hSne hSuniv
    have ha1 : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have ha2 : S.card ≤ k + 1 := by
      have hlt : S.card < (Finset.univ : Finset (Fin (k + 2))).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
    let f : Fin (k + 2) × Fin (k + 2) → Sym2 (Fin (k + 2)) := fun p ↦ s(p.1, p.2)
    have hinj : Set.InjOn f ((S ×ˢ Sᶜ : Finset _) : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
      dsimp only [f] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp₁.1) hp₂.2
    have hsub : (S ×ˢ Sᶜ).image f ⊆
        (⊤ : SimpleGraph (Fin (k + 2))).edgeFinset.filter fun e ↦
          ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_compl] at huv
      dsimp only [f]
      rw [Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr ?_, u, huv.1, v, huv.2, rfl⟩
      change u ≠ v
      intro h; exact huv.2 (h ▸ huv.1)
    have hcard_eq : ((S ×ˢ Sᶜ).image f).card = S.card * (k + 2 - S.card) := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl, Fintype.card_fin]
    have hprod : k + 1 ≤ S.card * (k + 2 - S.card) := by
      have hle : S.card ≤ k + 2 := by omega
      have hsub1 : (S.card - 1) * (k + 1 - S.card) ≥ 0 := Nat.zero_le _
      zify [ha1, ha2, hle] at *
      nlinarith
    have hcard_le : ((S ×ˢ Sᶜ).image f).card ≤ _ := Finset.card_le_card hsub
    rw [hcard_eq] at hcard_le
    exact hprod.trans (by convert hcard_le)
  have hKfull : (⊤ : SimpleGraph (Fin (k + 2))).edgeSet.encard ≤ ((k + 1) * (k + 2) / 2 : ℕ) := by
    rw [← SimpleGraph.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    have hsum := (⊤ : SimpleGraph (Fin (k + 2))).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin (k + 2), (⊤ : SimpleGraph (Fin (k + 2))).degree v = k + 1 := fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hEq : (⊤ : SimpleGraph (Fin (k + 2))).neighborFinset v = Finset.univ.erase v := by
        ext u; simp [ne_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hmul : (k + 2) * (k + 1) = (k + 1) * (k + 2) := Nat.mul_comm _ _
    rw [hmul] at hsum
    omega
  have hKconn_g : (⊤ : SimpleGraph (Fin (k + 2))).Connected :=
    hKconn.connected (by simp)
  have : Nonempty {v // v ∈ (yesGraphicFTB k).1.vertices} :=
    ⟨⟨0, by simp [yesGraphicFTB, Cslib.Complexity.Graph.ofAdj]⟩⟩
  have hGconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hKconn_g.preconnected (hiso u) (hiso v)
    exact ⟨(w.map hiso.symm.toHom).copy (by simp) (by simp)⟩
  rw [cycleMatroid_hasFTB_le_iff_exists_isEdgeConnected hGconn]
  refine (iso_exists_isEdgeConnected_iff hiso k ((k + 1) * (k + 2) / 2)).mpr ?_
  refine ⟨(⊤ : SimpleGraph (Fin (k + 2))).edgeSet, Subset.rfl, ?_, hKfull⟩
  simpa using hKconn

/-- Helper: `noGraphicFTB ∉ GraphicFTB k` for every `k ≥ 1`. -/
theorem noGraphicFTB_not_mem (k : ℕ) (hk : 1 ≤ k) : noGraphicFTB ∉ GraphicFTB k := by
  classical
  rw [mem_graphicFTB_iff]
  rintro ⟨_, B, hB, _⟩
  let G := noGraphicFTB.1.induced
  have hv0 : 0 ∈ noGraphicFTB.1.vertices := by simp [noGraphicFTB, Cslib.Complexity.Graph.ofAdj]
  have hv1 : 1 ∈ noGraphicFTB.1.vertices := by simp [noGraphicFTB, Cslib.Complexity.Graph.ofAdj]
  let u₀ : {v // v ∈ noGraphicFTB.1.vertices} := ⟨0, hv0⟩
  let u₁ : {v // v ∈ noGraphicFTB.1.vertices} := ⟨1, hv1⟩
  have hne : u₀ ≠ u₁ := by simp [u₀, u₁]
  have hadj : G.Adj u₀ u₁ := by
    simp [G, noGraphicFTB, Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.ofAdj_adj,
      u₀, u₁]
  have : Nonempty {v // v ∈ noGraphicFTB.1.vertices} := ⟨u₀⟩
  have hGconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = u₀ ∨ a = u₁ := by
      rcases a with ⟨x, hx⟩
      simp only [noGraphicFTB, Cslib.Complexity.Graph.ofAdj, List.length_cons, List.length_nil,
        List.mem_range] at hx
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> simp [u₀, u₁]
    have hb : b = u₀ ∨ b = u₁ := by
      rcases b with ⟨x, hx⟩
      simp only [noGraphicFTB, Cslib.Complexity.Graph.ofAdj, List.length_cons, List.length_nil,
        List.mem_range] at hx
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> simp [u₀, u₁]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  obtain ⟨_, hconn⟩ :=
    (cycleMatroid_isFaultTolerantSpanning_iff_isEdgeConnected hGconn k B).mp hB.spanning
  have : Nontrivial {v // v ∈ noGraphicFTB.1.vertices} := ⟨⟨u₀, u₁, hne⟩⟩
  have hdeg := hconn.le_degree (u := u₀)
  have hdeg_le : (G.deleteEdges (G.edgeSet \ B)).degree u₀ ≤ 1 := by
    have hsub : (G.deleteEdges (G.edgeSet \ B)).neighborFinset u₀ ⊆ {u₁} := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hx
      have hx_ne : x ≠ u₀ := hx.1.ne.symm
      rcases x with ⟨v, hv⟩
      simp only [noGraphicFTB, Cslib.Complexity.Graph.ofAdj, List.length_cons, List.length_nil,
        List.mem_range] at hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact absurd (Subtype.ext rfl) hx_ne
      · exact Finset.mem_singleton.mpr (Subtype.ext rfl)
    calc (G.deleteEdges (G.edgeSet \ B)).degree u₀
        = ((G.deleteEdges (G.edgeSet \ B)).neighborFinset u₀).card :=
          (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ ({u₁} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  have hdeg_nat : k + 1 ≤ (G.deleteEdges (G.edgeSet \ B)).degree u₀ := by exact_mod_cast hdeg
  omega

/-- Helper: `satAdjDir` is irreflexive. -/
theorem satAdjDir_irrefl (φ : CNF ℕ) (vars : List ℕ) (p : ℕ) (v : SatVert) :
    satAdjDir φ vars p v v = false := by
  rcases v with ⟨⟨⟨t, i⟩, ⟨j, pos⟩⟩, q⟩
  unfold satAdjDir
  simp only [bne_self_eq_false, Bool.and_false, Bool.or_false]
  match t with
  | 0 => simp
  | 1 => simp
  | 2 =>
    match pos with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp
    | _ + 6 => simp
  | 3 => simp
  | 4 => simp
  | _ + 5 => simp

/-- Helper: `satAdj` is irreflexive. -/
theorem satAdj_irrefl (φ : CNF ℕ) (v : SatVert) : satAdj φ v v = false := by
  simp [satAdj, satAdjDir_irrefl]

/-- Helper: `satAdj` is symmetric. -/
theorem satAdj_symm (φ : CNF ℕ) (u v : SatVert) : satAdj φ u v = satAdj φ v u := by
  simp only [satAdj, Bool.or_comm]

/-- Membership characterization of `satVerts k φ`. -/
theorem mem_satVerts_iff (k : ℕ) (φ : CNF ℕ) (v : SatVert) :
    v ∈ satVerts k φ ↔
      let p := φ.length; let n := φ.distinctVars.length
      (v = (((0, 0), (0, 0)), 0)) ∨
      (∃ j < p, v = (((1, 0), (j, 0)), 0)) ∨
      (∃ i < n, ∃ j < p, ∃ pos < 6, v = (((2, i), (j, pos)), 0)) ∨
      (∃ j < p, ∃ q < k, v = (((3, 0), (j, 0)), q)) ∨
      (∃ i < n, ∃ j < p, ∃ pos < 6, ∃ q < k, v = (((4, i), (j, pos)), q)) := by
  simp only [satVerts, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ((((rfl | ⟨j, hj, rfl⟩) | ⟨i, hi, j, hj, pos, hpos, rfl⟩) |
        ⟨j, hj, q, hq, rfl⟩) | ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, q, hq, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩)))
  · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, pos, hpos, rfl⟩ | ⟨j, hj, q, hq, rfl⟩ |
        ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, hj, pos, hpos, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, hj, q, hq, rfl⟩)
    · exact Or.inr ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩

/-- Helper: `flatMap` of pairwise disjoint nodup lists is nodup. -/
private theorem nodup_flatMap_nat {β : Type} {l : List ℕ} {f : ℕ → List β}
    (hnd : l.Nodup) (hfn : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hfn a (by simp),
      ih hnd.2 (fun b hb ↦ hfn b (by simp [hb]))
        (fun b hb c hc hbc ↦ hdisj b (by simp [hb]) c (by simp [hc]) hbc),
      fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    exact hdisj a (by simp) b (by simp [hb]) (fun h ↦ hnd.1 (h ▸ hb)) x hx hxb

/-- `satVerts k φ` has no duplicates. -/
theorem nodup_satVerts (k : ℕ) (φ : CNF ℕ) : (satVerts k φ).Nodup := by
  let L0 : List SatVert := [(((0, 0), (0, 0)), 0)]
  let L1 : List SatVert := (List.range φ.length).map fun j ↦ (((1, 0), (j, 0)), 0)
  let L2 : List SatVert := (List.range φ.distinctVars.length).flatMap fun i ↦
    (List.range φ.length).flatMap fun j ↦
      (List.range 6).map fun pos ↦ (((2, i), (j, pos)), 0)
  let L3 : List SatVert := (List.range φ.length).flatMap fun j ↦
    (List.range k).map fun q ↦ (((3, 0), (j, 0)), q)
  let L4 : List SatVert := (List.range φ.distinctVars.length).flatMap fun i ↦
    (List.range φ.length).flatMap fun j ↦
      (List.range 6).flatMap fun pos ↦
        (List.range k).map fun q ↦ (((4, i), (j, pos)), q)
  have h1 : L1.Nodup := List.nodup_range.map (by intro a b h; simpa using h)
  have h2 : L2.Nodup := by
    refine nodup_flatMap_nat List.nodup_range (fun i _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
    · refine nodup_flatMap_nat List.nodup_range (fun j _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
      · exact List.nodup_range.map (by intro a b h; simpa using h)
      · simp only [List.mem_map] at hx hxb
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, heq⟩ := hxb
        exact hab (congrArg (fun z : SatVert ↦ z.1.2.1) heq).symm
    · simp only [List.mem_flatMap, List.mem_map] at hx hxb
      obtain ⟨_, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, heq⟩ := hxb
      exact hab (congrArg (fun z : SatVert ↦ z.1.1.2) heq).symm
  have h3 : L3.Nodup := by
    refine nodup_flatMap_nat List.nodup_range (fun j _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
    · exact List.nodup_range.map (by intro a b h; simpa using h)
    · simp only [List.mem_map] at hx hxb
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, heq⟩ := hxb
      exact hab (congrArg (fun z : SatVert ↦ z.1.2.1) heq).symm
  have h4 : L4.Nodup := by
    refine nodup_flatMap_nat List.nodup_range (fun i _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
    · refine nodup_flatMap_nat List.nodup_range (fun j _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
      · refine nodup_flatMap_nat List.nodup_range (fun pos _ ↦ ?_) (fun a _ b _ hab x hx hxb ↦ ?_)
        · exact List.nodup_range.map (by intro a b h; simpa using h)
        · simp only [List.mem_map] at hx hxb
          obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, heq⟩ := hxb
          exact hab (congrArg (fun z : SatVert ↦ z.1.2.2) heq).symm
      · simp only [List.mem_flatMap, List.mem_map] at hx hxb
        obtain ⟨_, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, heq⟩ := hxb
        exact hab (congrArg (fun z : SatVert ↦ z.1.2.1) heq).symm
    · simp only [List.mem_flatMap, List.mem_map] at hx hxb
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, _, _, heq⟩ := hxb
      exact hab (congrArg (fun z : SatVert ↦ z.1.1.2) heq).symm
  have ht0 : ∀ x ∈ L0, x.1.1.1 = 0 := by
    intro x hx; simp only [L0, List.mem_singleton] at hx; rw [hx]
  have ht1 : ∀ x ∈ L1, x.1.1.1 = 1 := by
    intro x hx; simp only [L1, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  have ht2 : ∀ x ∈ L2, x.1.1.1 = 2 := by
    intro x hx; simp only [L2, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; rfl
  have ht3 : ∀ x ∈ L3, x.1.1.1 = 3 := by
    intro x hx; simp only [L3, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx; rfl
  have ht4 : ∀ x ∈ L4, x.1.1.1 = 4 := by
    intro x hx; simp only [L4, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hx; rfl
  change (L0 ++ L1 ++ L2 ++ L3 ++ L4).Nodup
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨List.nodup_singleton _, h1, ?_⟩, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro x hx y hy hxy; subst hxy; have := ht0 x hx; have := ht1 x hy; omega
  · intro x hx y hy hxy; subst hxy
    have h2' := ht2 x hy
    rcases List.mem_append.mp hx with h | h
    · have := ht0 x h; omega
    · have := ht1 x h; omega
  · intro x hx y hy hxy; subst hxy
    have h3' := ht3 x hy
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h'
      · have := ht0 x h'; omega
      · have := ht1 x h'; omega
    · have := ht2 x h; omega
  · intro x hx y hy hxy; subst hxy
    have h4' := ht4 x hy
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · have := ht0 x h''; omega
        · have := ht1 x h''; omega
      · have := ht2 x h'; omega
    · have := ht3 x h; omega

/-- Abstract simple graph on `Subtype (· ∈ satVerts k φ)` isomorphic to
`(Graph.ofAdj (satVerts k φ) (satAdj φ)).induced`. -/
@[expose] def satSimpleGraph (k : ℕ) (φ : CNF ℕ) :
    SimpleGraph {v : SatVert // v ∈ satVerts k φ} where
  Adj u v := satAdj φ u.1 v.1 = true
  symm := ⟨fun u v h ↦ by rwa [satAdj_symm]⟩
  loopless := ⟨fun u h ↦ by simp [satAdj_irrefl] at h⟩

/-- Adjacency characterization of `satSimpleGraph`. -/
theorem satSimpleGraph_adj_iff (k : ℕ) (φ : CNF ℕ)
    (u v : {v : SatVert // v ∈ satVerts k φ}) :
    (satSimpleGraph k φ).Adj u v ↔ satAdj φ u.1 v.1 = true :=
  Iff.rfl

/-- Decidability of adjacency in `satSimpleGraph`. -/
instance instDecidableRelSatSimpleGraph (k : ℕ) (φ : CNF ℕ) :
    DecidableRel (satSimpleGraph k φ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (satAdj φ u.1 v.1 = true))

/-- Graph isomorphism between `(Graph.ofAdj (satVerts k φ) (satAdj φ)).induced` and
`satSimpleGraph k φ`. -/
def satGraphIso (k : ℕ) (φ : CNF ℕ) :
    (Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ)).induced ≃g satSimpleGraph k φ :=
  let vs := satVerts k φ
  let hnd := nodup_satVerts k φ
  { toEquiv :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨vs[i]'(by simpa [Cslib.Complexity.Graph.ofAdj] using hi),
          List.getElem_mem _⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨vs.idxOf v, by
          simp only [Cslib.Complexity.Graph.ofAdj, List.mem_range]
          exact List.idxOf_lt_length_of_mem hv⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          have hi' : i < vs.length := by simpa [Cslib.Complexity.Graph.ofAdj] using hi
          have hidx_lt : vs.idxOf vs[i] < vs.length :=
            List.idxOf_lt_length_of_mem (List.getElem_mem hi')
          have hget : vs[vs.idxOf vs[i]]'hidx_lt = vs[i]'hi' := List.getElem_idxOf hidx_lt
          exact Subtype.ext ((hnd.getElem_inj_iff (hi := hidx_lt) (hj := hi')).mp hget)
        right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (List.getElem_idxOf _) }
    map_rel_iff' := by
      intro ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i < vs.length := by simpa [Cslib.Complexity.Graph.ofAdj] using hi
      have hj' : j < vs.length := by simpa [Cslib.Complexity.Graph.ofAdj] using hj
      change satAdj φ vs[i] vs[j] = true ↔
        (Cslib.Complexity.Graph.ofAdj vs (satAdj φ)).induced.Adj ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.ofAdj_adj, ne_eq]
      constructor
      · intro h
        have hne : i ≠ j := fun hij ↦ by
          subst hij; simp [satAdj_irrefl] at h
        exact ⟨hne, hi', hj', by simp [h]⟩
      · rintro ⟨_, _, _, h⟩
        rw [satAdj_symm φ vs[j] vs[i], Bool.or_self] at h
        exact h }

/-- Helper: counting cut edges inside a single `Force_{k+1}(x, y)` gadget on `k` internal
vertices `Z` (disjoint from `{x, y}`). -/
theorem forceGadget_cut_bounds {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (k : ℕ) {x y : V} (hxy : x ≠ y)
    (Z : Finset V) (hZcard : Z.card = k) (hxZ : x ∉ Z) (hyZ : y ∉ Z)
    (hZcliq : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → H.Adj z₁ z₂)
    (hZx : ∀ z ∈ Z, H.Adj x z) (hZy : ∀ z ∈ Z, H.Adj y z) (S : Finset V) :
    let gadgetEdges := H.edgeFinset.filter fun e ↦
      (∃ u ∈ S, ∃ v ∉ S, e = s(u, v)) ∧ ∃ z ∈ Z, z ∈ e
    (((x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ y ∉ S)) →
      (∃ z ∈ Z, (z ∈ S) ≠ (x ∈ S)) → k + 1 ≤ gadgetEdges.card) ∧
    (((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) → k ≤ gadgetEdges.card) := by
  classical
  intro gadgetEdges
  let A := Z.filter (· ∈ S)
  let B := Z.filter (· ∉ S)
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun z hA hB ↦
    (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
  have hAB_sum : A.card + B.card = k := by
    have hunion : A ∪ B = Z := by
      ext z; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hAB_disj, hunion, hZcard]
  let eAB : Finset (Sym2 V) := (A ×ˢ B).image fun p ↦ s(p.1, p.2)
  have heAB_card : eAB.card = A.card * B.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.2) hp₂.2.2
  have heAB_sub : eAB ⊆ gadgetEdges := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, A, B, Finset.mem_filter] at hab
    have hne : a ≠ b := fun h ↦ hab.2.2 (h ▸ hab.1.2)
    rw [Finset.mem_filter]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr (hZcliq a hab.1.1 b hab.2.1 hne),
      ⟨a, hab.1.2, b, hab.2.2, rfl⟩, a, hab.1.1, Sym2.mem_mk_left a b⟩
  have hterm_edges : ∀ (t : V) (htZ : t ∉ Z) (htAdj : ∀ z ∈ Z, H.Adj t z)
      (W : Finset V) (hWZ : W ⊆ Z) (hopp : ∀ z ∈ W, (t ∈ S ∧ z ∉ S) ∨ (t ∉ S ∧ z ∈ S)),
      let eT := W.image fun z ↦ s(t, z)
      eT.card = W.card ∧ eT ⊆ gadgetEdges ∧ Disjoint eAB eT := by
    intro t htZ htAdj W hWZ hopp eT
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      intro z₁ hz₁ z₂ hz₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd (h1 ▸ hWZ hz₂) htZ
    · intro e he
      obtain ⟨z, hzW, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr (htAdj z (hWZ hzW)), ?_, z, hWZ hzW,
        Sym2.mem_mk_right t z⟩
      rcases hopp z hzW with ⟨htS, hzS⟩ | ⟨htS, hzS⟩
      · exact ⟨t, htS, z, hzS, rfl⟩
      · exact ⟨z, hzS, t, htS, Sym2.eq_swap⟩
    · rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨z, _, heq⟩ := Finset.mem_image.mp he2
      simp only [Finset.mem_product, A, B, Finset.mem_filter] at hab
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact htZ (h1 ▸ hab.1.1)
      · exact htZ (h1 ▸ hab.2.1)
  constructor
  · rintro (⟨hxS, hyS⟩ | ⟨hxS, hyS⟩) ⟨z₀, hz₀Z, hz₀opp⟩
    · have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr
        ⟨z₀, Finset.mem_filter.mpr ⟨hz₀Z, by simpa [hxS] using hz₀opp⟩⟩
      obtain ⟨hcx, hsx, hdx⟩ := hterm_edges x hxZ hZx B (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inl ⟨hxS, (Finset.mem_filter.mp hz).2⟩)
      obtain ⟨hcy, hsy, hdy⟩ := hterm_edges y hyZ hZy B (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inl ⟨hyS, (Finset.mem_filter.mp hz).2⟩)
      have hdxy : Disjoint (B.image fun z ↦ s(x, z)) (B.image fun z ↦ s(y, z)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxy h.symm
        · exact hyZ (h ▸ (Finset.mem_filter.mp hz₁).1)
      have hunion_sub : eAB ∪ (B.image fun z ↦ s(x, z)) ∪ (B.image fun z ↦ s(y, z)) ⊆
          gadgetEdges := Finset.union_subset (Finset.union_subset heAB_sub hsx) hsy
      have hcard_u : (eAB ∪ (B.image fun z ↦ s(x, z)) ∪ (B.image fun z ↦ s(y, z))).card =
          A.card * B.card + B.card + B.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdy, hdxy⟩),
          Finset.card_union_of_disjoint hdx, heAB_card, hcx, hcy]
      have hcalc : k + 1 ≤ A.card * B.card + B.card + B.card := by nlinarith
      exact hcalc.trans (hcard_u ▸ Finset.card_le_card hunion_sub)
    · have hApos : 1 ≤ A.card := Finset.one_le_card.mpr
        ⟨z₀, Finset.mem_filter.mpr ⟨hz₀Z, by simpa [hxS] using hz₀opp⟩⟩
      obtain ⟨hcx, hsx, hdx⟩ := hterm_edges x hxZ hZx A (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inr ⟨hxS, (Finset.mem_filter.mp hz).2⟩)
      obtain ⟨hcy, hsy, hdy⟩ := hterm_edges y hyZ hZy A (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inr ⟨hyS, (Finset.mem_filter.mp hz).2⟩)
      have hdxy : Disjoint (A.image fun z ↦ s(x, z)) (A.image fun z ↦ s(y, z)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxy h.symm
        · exact hyZ (h ▸ (Finset.mem_filter.mp hz₁).1)
      have hunion_sub : eAB ∪ (A.image fun z ↦ s(x, z)) ∪ (A.image fun z ↦ s(y, z)) ⊆
          gadgetEdges := Finset.union_subset (Finset.union_subset heAB_sub hsx) hsy
      have hcard_u : (eAB ∪ (A.image fun z ↦ s(x, z)) ∪ (A.image fun z ↦ s(y, z))).card =
          A.card * B.card + A.card + A.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdy, hdxy⟩),
          Finset.card_union_of_disjoint hdx, heAB_card, hcx, hcy]
      have hcalc : k + 1 ≤ A.card * B.card + A.card + A.card := by nlinarith
      exact hcalc.trans (hcard_u ▸ Finset.card_le_card hunion_sub)
  · rintro (⟨hxS, hyS⟩ | ⟨hxS, hyS⟩)
    · obtain ⟨hcx, hsx, _⟩ := hterm_edges x hxZ hZx B (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inl ⟨hxS, (Finset.mem_filter.mp hz).2⟩)
      obtain ⟨hcy, hsy, _⟩ := hterm_edges y hyZ hZy A (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inr ⟨hyS, (Finset.mem_filter.mp hz).2⟩)
      have hdxy : Disjoint (B.image fun z ↦ s(x, z)) (A.image fun z ↦ s(y, z)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxy h.symm
        · exact hyZ (h ▸ (Finset.mem_filter.mp hz₁).1)
      have hunion_sub : (B.image fun z ↦ s(x, z)) ∪ (A.image fun z ↦ s(y, z)) ⊆ gadgetEdges :=
        Finset.union_subset hsx hsy
      have hcard_u : ((B.image fun z ↦ s(x, z)) ∪ (A.image fun z ↦ s(y, z))).card =
          B.card + A.card := by
        rw [Finset.card_union_of_disjoint hdxy, hcx, hcy]
      have hcalc : k ≤ B.card + A.card := by omega
      exact hcalc.trans (hcard_u ▸ Finset.card_le_card hunion_sub)
    · obtain ⟨hcx, hsx, _⟩ := hterm_edges x hxZ hZx A (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inr ⟨hxS, (Finset.mem_filter.mp hz).2⟩)
      obtain ⟨hcy, hsy, _⟩ := hterm_edges y hyZ hZy B (Finset.filter_subset _ _)
        (fun z hz ↦ Or.inl ⟨hyS, (Finset.mem_filter.mp hz).2⟩)
      have hdxy : Disjoint (A.image fun z ↦ s(x, z)) (B.image fun z ↦ s(y, z)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxy h.symm
        · exact hyZ (h ▸ (Finset.mem_filter.mp hz₁).1)
      have hunion_sub : (A.image fun z ↦ s(x, z)) ∪ (B.image fun z ↦ s(y, z)) ⊆ gadgetEdges :=
        Finset.union_subset hsx hsy
      have hcard_u : ((A.image fun z ↦ s(x, z)) ∪ (B.image fun z ↦ s(y, z))).card =
          A.card + B.card := by
        rw [Finset.card_union_of_disjoint hdxy, hcx, hcy]
      have hcalc : k ≤ A.card + B.card := by omega
      exact hcalc.trans (hcard_u ▸ Finset.card_le_card hunion_sub)

/-- Every gadget vertex (`tag = 3` or `tag = 4`) in `satSimpleGraph k φ` has degree
exactly `k + 1`, with `2` neighbors outside `Z` and `k - 1` neighbors inside `Z`. -/
theorem satSimpleGraph_gadget_degree (k : ℕ) (φ : CNF ℕ) :
    let G := satSimpleGraph k φ
    let Z : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4
    Z.card = (φ.length + 6 * φ.distinctVars.length * φ.length) * k ∧
    (∀ z ∈ Z, (G.neighborFinset z).card = k + 1) ∧
    (∀ z ∈ Z, ((G.neighborFinset z).filter fun w ↦ w ∉ Z).card = 2) ∧
    (∀ z ∈ Z, ((G.neighborFinset z).filter fun w ↦ w ∈ Z).card = k - 1) := by
  classical
  intro G Z
  let p := φ.length
  let n := φ.distinctVars.length
  let vars := φ.distinctVars
  have hZcard : Z.card = (p + 6 * n * p) * k := by
    let Z₃ := Finset.univ.filter fun v : {v : SatVert // v ∈ satVerts k φ} ↦ v.1.1.1.1 = 3
    let Z₄ := Finset.univ.filter fun v : {v : SatVert // v ∈ satVerts k φ} ↦ v.1.1.1.1 = 4
    have hZeq : Z = Z₃ ∪ Z₄ := by ext v; simp [Z, Z₃, Z₄]
    have hdisj : Disjoint Z₃ Z₄ := Finset.disjoint_left.mpr fun v h3 h4 ↦ by
      simp only [Z₃, Z₄, Finset.mem_filter] at h3 h4; omega
    have hZ₃card : Z₃.card = p * k := by
      let f : Fin p × Fin k → {v : SatVert // v ∈ satVerts k φ} := fun ⟨j, q⟩ ↦
        ⟨(((3, 0), (j.1, 0)), q.1), (mem_satVerts_iff k φ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨j.1, j.2, q.1, q.2, rfl⟩))))⟩
      have hinj : Function.Injective f := by
        intro ⟨j₁, q₁⟩ ⟨j₂, q₂⟩ h
        have h' := congrArg Subtype.val h
        simp only [f, Prod.mk.injEq] at h'
        exact Prod.ext (Fin.ext h'.1.2.1) (Fin.ext h'.2)
      have himg : Finset.univ.image f = Z₃ := by
        ext ⟨v, hv⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Z₃, Finset.mem_filter]
        constructor
        · rintro ⟨⟨j, q⟩, h⟩
          have h' := congrArg Subtype.val h
          dsimp only [f] at h'
          rw [← h']
        · intro ht
          rcases (mem_satVerts_iff k φ v).mp hv with
            rfl | ⟨j, _, rfl⟩ | ⟨i, _, j, _, pos, _, rfl⟩ | ⟨j, hj, q, hq, rfl⟩ |
            ⟨i, _, j, _, pos, _, q, _, rfl⟩
          · simp at ht
          · simp at ht
          · simp at ht
          · exact ⟨(⟨j, hj⟩, ⟨q, hq⟩), rfl⟩
          · simp at ht
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hZ₄card : Z₄.card = 6 * n * p * k := by
      let f : (Fin n × Fin p) × (Fin 6 × Fin k) → {v : SatVert // v ∈ satVerts k φ} :=
        fun ⟨⟨i, j⟩, ⟨pos, q⟩⟩ ↦
          ⟨(((4, i.1), (j.1, pos.1)), q.1), (mem_satVerts_iff k φ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨i.1, i.2, j.1, j.2, pos.1, pos.2, q.1, q.2, rfl⟩))))⟩
      have hinj : Function.Injective f := by
        intro ⟨⟨i₁, j₁⟩, ⟨p₁, q₁⟩⟩ ⟨⟨i₂, j₂⟩, ⟨p₂, q₂⟩⟩ h
        have h' := congrArg Subtype.val h
        simp only [f, Prod.mk.injEq] at h'
        exact Prod.ext (Prod.ext (Fin.ext h'.1.1.2) (Fin.ext h'.1.2.1))
          (Prod.ext (Fin.ext h'.1.2.2) (Fin.ext h'.2))
      have himg : Finset.univ.image f = Z₄ := by
        ext ⟨v, hv⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Z₄, Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨i, j⟩, ⟨pos, q⟩⟩, h⟩
          have h' := congrArg Subtype.val h
          dsimp only [f] at h'
          rw [← h']
        · intro ht
          rcases (mem_satVerts_iff k φ v).mp hv with
            rfl | ⟨j, _, rfl⟩ | ⟨i, _, j, _, pos, _, rfl⟩ | ⟨j, _, q, _, rfl⟩ |
            ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩
          · simp at ht
          · simp at ht
          · simp at ht
          · simp at ht
          · exact ⟨((⟨i, hi⟩, ⟨j, hj⟩), (⟨pos, hpos⟩, ⟨q, hq⟩)), rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
      ring
    rw [hZeq, Finset.card_union_of_disjoint hdisj, hZ₃card, hZ₄card]
    ring
  have hnbhd : ∀ z ∈ Z,
      ((G.neighborFinset z).filter fun w ↦ w ∉ Z).card = 2 ∧
      ((G.neighborFinset z).filter fun w ↦ w ∈ Z).card = k - 1 := by
    intro ⟨z, hz⟩ hzZ
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hzZ
    rcases (mem_satVerts_iff k φ z).mp hz with
      rfl | ⟨j, _, rfl⟩ | ⟨i, _, j, _, pos, _, rfl⟩ | ⟨j, hj, q, hq, rfl⟩ |
      ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩
    · simp at hzZ
    · simp at hzZ
    · simp at hzZ
    · let rootV : {v : SatVert // v ∈ satVerts k φ} :=
        ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩
      let clsV : {v : SatVert // v ∈ satVerts k φ} :=
        ⟨(((1, 0), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩
      have hout : (G.neighborFinset ⟨(((3, 0), (j, 0)), q), hz⟩).filter (· ∉ Z) =
          {rootV, clsV} := by
        ext ⟨w, hw⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases (mem_satVerts_iff k φ w).mp hw with
          rfl | ⟨j', hj', rfl⟩ | ⟨i', _, j', _, pos', _, rfl⟩ | ⟨j', _, q', _, rfl⟩ |
          ⟨i', _, j', _, pos', _, q', _, rfl⟩
        · simp [G, satSimpleGraph, satAdj, satAdjDir, rootV]
        · constructor
          · intro h
            have hj'eq : j' = j := by
              simpa [G, satSimpleGraph, satAdj, satAdjDir] using h.1
            exact Or.inr (by simp [clsV, hj'eq])
          · rintro (h | h)
            · simp [rootV] at h
            · have hj'eq : j' = j := by simpa [clsV] using h
              subst hj'eq
              exact ⟨by simp [G, satSimpleGraph, satAdj, satAdjDir], by simp⟩
        · simp [G, satSimpleGraph, satAdj, satAdjDir, rootV, clsV]
        · simp [rootV, clsV]
        · simp [rootV, clsV]
      have hin : (G.neighborFinset ⟨(((3, 0), (j, 0)), q), hz⟩).filter (· ∈ Z) =
          ((Finset.univ : Finset (Fin k)).erase ⟨q, hq⟩).image
            (fun q' : Fin k ↦ ⟨(((3, 0), (j, 0)), q'.1), (mem_satVerts_iff k φ _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, q'.1, q'.2, rfl⟩))))⟩) := by
        ext ⟨w, hw⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ,
          true_and, Finset.mem_image, Finset.mem_erase, Subtype.mk.injEq]
        rcases (mem_satVerts_iff k φ w).mp hw with
          rfl | ⟨j', _, rfl⟩ | ⟨i', _, j', _, pos', _, rfl⟩ | ⟨j', hj', q', hq', rfl⟩ |
          ⟨i', _, j', _, pos', _, q', _, rfl⟩
        · simp
        · simp
        · simp
        · constructor
          · intro h
            have h1 : (j = j' ∧ q ≠ q') ∨ (j' = j ∧ q' ≠ q) := by
              simpa [G, satSimpleGraph, satAdj, satAdjDir] using h.1
            have h2 : j = j' ∧ q ≠ q' := by
              rcases h1 with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
              · exact ⟨rfl, hne⟩
              · exact ⟨rfl, hne.symm⟩
            refine ⟨⟨q', hq'⟩, ⟨fun heq ↦ h2.2 (congrArg Fin.val heq).symm, trivial⟩, ?_⟩
            simp [h2.1]
          · rintro ⟨⟨q'', hq''⟩, ⟨hne, _⟩, heq⟩
            have hj' : j = j' := congrArg (fun z : SatVert ↦ z.1.2.1) heq
            have hqq : q'' = q' := congrArg (fun z : SatVert ↦ z.2) heq
            subst hj'; subst hqq
            have hne' : q ≠ q'' := fun h ↦ hne (Fin.ext h.symm)
            exact ⟨by simp [G, satSimpleGraph, satAdj, satAdjDir, hne'], Or.inl rfl⟩
        · simp [G, satSimpleGraph, satAdj, satAdjDir]
      have hne_rc : rootV ≠ clsV := by simp [rootV, clsV]
      refine ⟨by rw [hout, Finset.card_pair hne_rc], ?_⟩
      rw [hin, Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro a b h; exact Fin.ext (by simpa using congrArg Subtype.val h)
    · let leafV : {v : SatVert // v ∈ satVerts k φ} :=
        ⟨(((2, i), (j, pos)), 0), (mem_satVerts_iff k φ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩)))⟩
      let parV : {v : SatVert // v ∈ satVerts k φ} :=
        if parentIsClause φ vars i j pos then
          ⟨(((1, 0), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩
        else
          ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩
      have hout : (G.neighborFinset ⟨(((4, i), (j, pos)), q), hz⟩).filter (· ∉ Z) =
          {leafV, parV} := by
        ext ⟨w, hw⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases (mem_satVerts_iff k φ w).mp hw with
          rfl | ⟨j', hj', rfl⟩ | ⟨i', _, j', _, pos', _, rfl⟩ | ⟨j', _, q', _, rfl⟩ |
          ⟨i', _, j', _, pos', _, q', _, rfl⟩
        · by_cases hpc : parentIsClause φ vars i j pos = true
          · simp [G, satSimpleGraph, satAdj, satAdjDir, leafV, parV, hpc, vars]
          · have hpcf : parentIsClause φ vars i j pos = false := Bool.eq_false_iff.mpr hpc
            simp [G, satSimpleGraph, satAdj, satAdjDir, leafV, parV, hpcf, vars]
        · by_cases hpc : parentIsClause φ vars i j pos = true
          · constructor
            · intro h
              have hj'eq : j' = j := by
                simpa [G, satSimpleGraph, satAdj, satAdjDir, hpc, vars] using h.1
              exact Or.inr (by simp [parV, hpc, hj'eq])
            · rintro (h | h)
              · simp [leafV] at h
              · have hj'eq : j' = j := by simpa [parV, hpc] using h
                subst hj'eq
                exact ⟨by simp [G, satSimpleGraph, satAdj, satAdjDir, hpc, vars], by simp⟩
          · have hpcf : parentIsClause φ vars i j pos = false := Bool.eq_false_iff.mpr hpc
            simp [G, satSimpleGraph, satAdj, satAdjDir, leafV, parV, hpcf, vars]
        · constructor
          · intro h
            have h1 : (i' = i ∧ j' = j) ∧ pos' = pos := by
              simpa [G, satSimpleGraph, satAdj, satAdjDir] using h.1
            exact Or.inl (by simp [leafV, h1.1.1, h1.1.2, h1.2])
          · rintro (h | h)
            · have hv' : (((2, i'), (j', pos')), 0) = (((2, i), (j, pos)), 0) :=
                congrArg Subtype.val h
              have hi' : i' = i := congrArg (fun z : SatVert ↦ z.1.1.2) hv'
              have hj' : j' = j := congrArg (fun z : SatVert ↦ z.1.2.1) hv'
              have hp' : pos' = pos := congrArg (fun z : SatVert ↦ z.1.2.2) hv'
              subst hi'; subst hj'; subst hp'
              exact ⟨by simp [G, satSimpleGraph, satAdj, satAdjDir], by simp⟩
            · by_cases hpc : parentIsClause φ vars i j pos = true <;> simp [parV, hpc] at h
        · by_cases hpc : parentIsClause φ vars i j pos = true <;> simp [leafV, parV, hpc]
        · by_cases hpc : parentIsClause φ vars i j pos = true <;> simp [leafV, parV, hpc]
      have hin : (G.neighborFinset ⟨(((4, i), (j, pos)), q), hz⟩).filter (· ∈ Z) =
          ((Finset.univ : Finset (Fin k)).erase ⟨q, hq⟩).image
            (fun q' : Fin k ↦ ⟨(((4, i), (j, pos)), q'.1), (mem_satVerts_iff k φ _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨i, hi, j, hj, pos, hpos, q'.1, q'.2, rfl⟩))))⟩) := by
        ext ⟨w, hw⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Z, Finset.mem_univ,
          true_and, Finset.mem_image, Finset.mem_erase, Subtype.mk.injEq]
        rcases (mem_satVerts_iff k φ w).mp hw with
          rfl | ⟨j', _, rfl⟩ | ⟨i', _, j', _, pos', _, rfl⟩ | ⟨j', _, q', _, rfl⟩ |
          ⟨i', hi', j', hj', pos', hpos', q', hq', rfl⟩
        · simp
        · simp
        · simp
        · simp [G, satSimpleGraph, satAdj, satAdjDir]
        · constructor
          · intro h
            have h1 : (((i = i' ∧ j = j') ∧ pos = pos') ∧ q ≠ q') ∨
                (((i' = i ∧ j' = j) ∧ pos' = pos) ∧ q' ≠ q) := by
              simpa [G, satSimpleGraph, satAdj, satAdjDir] using h.1
            have h2 : i = i' ∧ j = j' ∧ pos = pos' ∧ q ≠ q' := by
              rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
              · exact ⟨rfl, rfl, rfl, hne⟩
              · exact ⟨rfl, rfl, rfl, hne.symm⟩
            refine ⟨⟨q', hq'⟩, ⟨fun heq ↦ h2.2.2.2 (congrArg Fin.val heq).symm, trivial⟩, ?_⟩
            simp [h2.1, h2.2.1, h2.2.2.1]
          · rintro ⟨⟨q'', hq''⟩, ⟨hne, _⟩, heq⟩
            have hi' : i = i' := congrArg (fun z : SatVert ↦ z.1.1.2) heq
            have hj' : j = j' := congrArg (fun z : SatVert ↦ z.1.2.1) heq
            have hp' : pos = pos' := congrArg (fun z : SatVert ↦ z.1.2.2) heq
            have hqq : q'' = q' := congrArg (fun z : SatVert ↦ z.2) heq
            subst hi'; subst hj'; subst hp'; subst hqq
            have hne' : q ≠ q'' := fun h ↦ hne (Fin.ext h.symm)
            exact ⟨by simp [G, satSimpleGraph, satAdj, satAdjDir, hne'], Or.inr rfl⟩
      have hne_lp : leafV ≠ parV := by
        by_cases hpc : parentIsClause φ vars i j pos = true <;> simp [leafV, parV, hpc]
      refine ⟨by rw [hout, Finset.card_pair hne_lp], ?_⟩
      rw [hin, Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro a b h; exact Fin.ext (by simpa using congrArg Subtype.val h)
  have hdeg : ∀ z ∈ Z, (G.neighborFinset z).card = k + 1 := by
    intro z hz
    have hsplit : (G.neighborFinset z).card =
        ((G.neighborFinset z).filter (· ∈ Z)).card +
        ((G.neighborFinset z).filter (· ∉ Z)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hpos : 1 ≤ k := by
      rcases z with ⟨v, hv⟩
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases (mem_satVerts_iff k φ v).mp hv with
        rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, q, hq, rfl⟩ |
        ⟨_, _, _, _, _, _, q, hq, rfl⟩
      · simp at hz
      · simp at hz
      · simp at hz
      · omega
      · omega
    rw [hsplit, (hnbhd z hz).1, (hnbhd z hz).2]
    omega
  exact ⟨hZcard, hdeg, fun z hz ↦ (hnbhd z hz).1, fun z hz ↦ (hnbhd z hz).2⟩

/-- Exact count of gadget edges (edges with at least one endpoint in `Z`) in
`satSimpleGraph k φ`. -/
theorem satSimpleGraph_gadgetEdges_card (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) :
    let G := satSimpleGraph k φ
    let Z : Finset {v : SatVert // v ∈ satVerts k φ} :=
      Finset.univ.filter fun v ↦ v.1.1.1.1 = 3 ∨ v.1.1.1.1 = 4
    (G.edgeFinset.filter fun e ↦ ∃ z ∈ Z, z ∈ e).card =
      (φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k + 3) / 2) := by
  classical
  intro G Z
  obtain ⟨hZcard, _, hout, hin⟩ := satSimpleGraph_gadget_degree k φ
  let E_in := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ Z
  let E_cr := G.edgeFinset.filter fun e ↦ (∃ u ∈ Z, u ∈ e) ∧ (∃ v ∉ Z, v ∈ e)
  have hunion : (G.edgeFinset.filter fun e ↦ ∃ z ∈ Z, z ∈ e) = E_in ∪ E_cr := by
    ext e
    simp only [E_in, E_cr, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨he, z, hzZ, hze⟩
      by_cases hall : ∀ u ∈ e, u ∈ Z
      · exact Or.inl ⟨he, hall⟩
      · push Not at hall
        obtain ⟨v, hve, hvZ⟩ := hall
        exact Or.inr ⟨he, ⟨z, hzZ, hze⟩, ⟨v, hvZ, hve⟩⟩
    · rintro (⟨he, hall⟩ | ⟨he, hz, _⟩)
      · induction e using Sym2.ind with
        | _ a b => exact ⟨he, a, hall a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩
      · exact ⟨he, hz⟩
  have hdisj : Disjoint E_in E_cr := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [E_in, E_cr, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, v, hvZ, hve⟩ := h2
    exact hvZ (h1.2 v hve)
  have hEcr : E_cr.card = ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∉ Z)).card := by
    have hbij : E_cr.card = (Z.biUnion fun z ↦
        ((G.neighborFinset z).filter (· ∉ Z)).image fun w ↦ s(z, w)).card := by
      congr 1
      ext e
      simp only [E_cr, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨he, ⟨u, huZ, hue⟩, ⟨v, hvZ, hve⟩⟩
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hue hve
          rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
          · exact absurd huZ hvZ
          · exact ⟨u, huZ, v, ⟨SimpleGraph.mem_edgeFinset.mp he, hvZ⟩, rfl⟩
          · exact ⟨u, huZ, v, ⟨(SimpleGraph.mem_edgeFinset.mp he).symm, hvZ⟩, Sym2.eq_swap⟩
          · exact absurd huZ hvZ
      · rintro ⟨z, hzZ, w, ⟨hzw, hwZ⟩, rfl⟩
        exact ⟨SimpleGraph.mem_edgeFinset.mpr hzw,
          ⟨z, hzZ, Sym2.mem_mk_left z w⟩, ⟨w, hwZ, Sym2.mem_mk_right z w⟩⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ ↦ Finset.card_image_of_injOn fun w₁ _ w₂ _ heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro z₁ hz₁ z₂ hz₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, _⟩
      · exact hne h.symm
      · exact (Finset.mem_filter.mp hw₁).2 (h1 ▸ hz₂)
  have hEin : 2 * E_in.card = ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∈ Z)).card := by
    let P := (Z ×ˢ Z).filter fun p ↦ G.Adj p.1 p.2
    have hP_deg : P.card = ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∈ Z)).card := by
      have hP_eq : P = Z.biUnion fun z ↦
          ((G.neighborFinset z).filter (· ∈ Z)).image fun w ↦ (z, w) := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨haZ, hbZ⟩, hab⟩
          exact ⟨a, haZ, b, ⟨hab, hbZ⟩, rfl⟩
        · rintro ⟨z, hzZ, w, ⟨hzw, hwZ⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨hzZ, hwZ⟩, hzw⟩
      rw [hP_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ Finset.card_image_of_injOn fun w₁ _ w₂ _ h ↦ ?_
        exact (Prod.mk.inj h).2
      · intro z₁ _ z₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w₂, _, h⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj h).1.symm
    have hP_edges : P.card = 2 * E_in.card := by
      have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E_in := by
        intro ⟨a, b⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        simp only [E_in, Finset.mem_filter]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr hp.2, fun u hu ↦ ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ e ∈ E_in, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        simp only [E_in, Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he.1
          have haZ : a ∈ Z := he.2 a (Sym2.mem_mk_left a b)
          have hbZ : b ∈ Z := he.2 b (Sym2.mem_mk_right a b)
          have hset : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨u, v⟩
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨haZ, hbZ⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨hbZ, haZ⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          have hne : (a, b) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
          rw [hset, Finset.card_pair hne]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← hP_edges, hP_deg]
  have hsum_out : ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∉ Z)).card = 2 * Z.card := by
    calc ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∉ Z)).card
        = ∑ _z ∈ Z, 2 := Finset.sum_congr rfl fun z hz ↦ hout z hz
      _ = 2 * Z.card := by simp [Nat.mul_comm]
  have hsum_in : ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∈ Z)).card = (k - 1) * Z.card := by
    calc ∑ z ∈ Z, ((G.neighborFinset z).filter (· ∈ Z)).card
        = ∑ _z ∈ Z, (k - 1) := Finset.sum_congr rfl fun z hz ↦ hin z hz
      _ = (k - 1) * Z.card := by simp [Nat.mul_comm]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have heven : 2 ∣ k * (k + 3) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 3), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 2), by ring⟩
  have h2 : 2 * (E_in.card + E_cr.card) =
      2 * ((φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k + 3) / 2)) := by
    rw [Nat.mul_add, hEin, hsum_in, hEcr, hsum_out, hZcard]
    have hdiv : 2 * (k * (k + 3) / 2) = k * (k + 3) := Nat.mul_div_cancel' heven
    have hsub1 : k - 1 + 4 = k + 3 := by omega
    calc (k - 1) * ((φ.length + 6 * φ.distinctVars.length * φ.length) * k) +
          2 * (2 * ((φ.length + 6 * φ.distinctVars.length * φ.length) * k))
        = (φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k - 1 + 4)) := by ring
      _ = (φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k + 3)) := by rw [hsub1]
      _ = (φ.length + 6 * φ.distinctVars.length * φ.length) * (2 * (k * (k + 3) / 2)) := by
          rw [hdiv]
      _ = 2 * ((φ.length + 6 * φ.distinctVars.length * φ.length) * (k * (k + 3) / 2)) := by ring
  omega

/-- `satSimpleGraph k φ` is connected whenever `1 ≤ k`. -/
theorem satSimpleGraph_connected (k : ℕ) (hk : 1 ≤ k) (φ : CNF ℕ) :
    (satSimpleGraph k φ).Connected := by
  let G := satSimpleGraph k φ
  let rootV : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((0, 0), (0, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inl rfl)⟩
  let clsV (j : ℕ) (hj : j < φ.length) : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((1, 0), (j, 0)), 0), (mem_satVerts_iff k φ _).mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))⟩
  let gadClsV (j : ℕ) (hj : j < φ.length) (q : ℕ) (hq : q < k) :
      {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((3, 0), (j, 0)), q), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, q, hq, rfl⟩))))⟩
  let leafV (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
      (pos : ℕ) (hpos : pos < 6) : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((2, i), (j, pos)), 0), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, pos, hpos, rfl⟩)))⟩
  let gadLeafV (i : ℕ) (hi : i < φ.distinctVars.length) (j : ℕ) (hj : j < φ.length)
      (pos : ℕ) (hpos : pos < 6) (q : ℕ) (hq : q < k) : {v : SatVert // v ∈ satVerts k φ} :=
    ⟨(((4, i), (j, pos)), q), (mem_satVerts_iff k φ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩))))⟩
  have hrc : ∀ j hj, G.Reachable rootV (clsV j hj) := fun j hj ↦ by
    have h1 : G.Adj rootV (gadClsV j hj 0 hk) := by
      simp [G, satSimpleGraph, satAdj, satAdjDir, rootV, gadClsV]
    have h2 : G.Adj (gadClsV j hj 0 hk) (clsV j hj) := by
      simp [G, satSimpleGraph, satAdj, satAdjDir, clsV, gadClsV]
    exact h1.reachable.trans h2.reachable
  have hreach_root : ∀ u : {v : SatVert // v ∈ satVerts k φ}, G.Reachable rootV u := by
    intro ⟨u, hu⟩
    rcases (mem_satVerts_iff k φ u).mp hu with
      rfl | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, pos, hpos, rfl⟩ | ⟨j, hj, q, hq, rfl⟩ |
      ⟨i, hi, j, hj, pos, hpos, q, hq, rfl⟩
    · exact SimpleGraph.Reachable.refl rootV
    · exact hrc j hj
    · have h1 : G.Reachable rootV (gadLeafV i hi j hj pos hpos 0 hk) := by
        by_cases hpc : parentIsClause φ φ.distinctVars i j pos = true
        · have hadj : G.Adj (clsV j hj) (gadLeafV i hi j hj pos hpos 0 hk) := by
            simp [G, satSimpleGraph, satAdj, satAdjDir, clsV, gadLeafV, hpc]
          exact (hrc j hj).trans hadj.reachable
        · have hpcf : parentIsClause φ φ.distinctVars i j pos = false := Bool.eq_false_iff.mpr hpc
          have hadj : G.Adj rootV (gadLeafV i hi j hj pos hpos 0 hk) := by
            simp [G, satSimpleGraph, satAdj, satAdjDir, rootV, gadLeafV, hpcf]
          exact hadj.reachable
      have h2 : G.Adj (gadLeafV i hi j hj pos hpos 0 hk) (leafV i hi j hj pos hpos) := by
        simp [G, satSimpleGraph, satAdj, satAdjDir, leafV, gadLeafV]
      exact h1.trans h2.reachable
    · have hadj : G.Adj rootV (gadClsV j hj q hq) := by
        simp [G, satSimpleGraph, satAdj, satAdjDir, rootV, gadClsV]
      exact hadj.reachable
    · by_cases hpc : parentIsClause φ φ.distinctVars i j pos = true
      · have hadj : G.Adj (clsV j hj) (gadLeafV i hi j hj pos hpos q hq) := by
          simp [G, satSimpleGraph, satAdj, satAdjDir, clsV, gadLeafV, hpc]
        exact (hrc j hj).trans hadj.reachable
      · have hpcf : parentIsClause φ φ.distinctVars i j pos = false := Bool.eq_false_iff.mpr hpc
        have hadj : G.Adj rootV (gadLeafV i hi j hj pos hpos q hq) := by
          simp [G, satSimpleGraph, satAdj, satAdjDir, rootV, gadLeafV, hpcf]
        exact hadj.reachable
  have : Nonempty {v : SatVert // v ∈ satVerts k φ} := ⟨rootV⟩
  exact ⟨fun u v ↦ (hreach_root u).symm.trans (hreach_root v)⟩

/-- Polynomial-time computability of `satVerts k`. -/
private theorem computableInPolyTime_satVerts (k : ℕ) :
    ComputableInPolyTime (satVerts k) encCNF (encList encSatVert) := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have hp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    Cslib.Complexity.SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp hvars
  have hL0 : ComputableInPolyTime (fun _ : CNF ℕ ↦ ([(((0, 0), (0, 0)), 0)] : List SatVert))
      encCNF (encList encSatVert) := by fun_prop
  have hL1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).map fun j ↦ (((1, 0), (j, 0)), 0))
      encCNF (encList encSatVert) := by fun_prop
  have hL2_in : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ ↦
        (List.range 6).map fun pos ↦ (((2, p.1.2), (p.2, pos)), 0))
      (encPair (encPair encCNF encUnary) encUnary) (encList encSatVert) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (List.range 6) :
        ComputableInPolyTime _ (encPair (encPair encCNF encUnary) encUnary) (encList encUnary))
      (by fun_prop)
  have hL2_mid : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        (List.range p.1.length).flatMap fun j ↦
          (List.range 6).map fun pos ↦ (((2, p.2), (j, pos)), 0))
      (encPair encCNF encUnary) (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        (hp.comp (ComputableInPolyTime.fst encCNF encUnary)))
      hL2_in
  have hL2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap fun i ↦
        (List.range φ.length).flatMap fun j ↦
          (List.range 6).map fun pos ↦ (((2, i), (j, pos)), 0))
      encCNF (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) hL2_mid
  have hL3_in : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (List.range k).map fun q ↦ (((3, 0), (p.2, 0)), q))
      (encPair encCNF encUnary) (encList encSatVert) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (List.range k) :
        ComputableInPolyTime _ (encPair encCNF encUnary) (encList encUnary))
      (by fun_prop)
  have hL3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun j ↦
        (List.range k).map fun q ↦ (((3, 0), (j, 0)), q))
      encCNF (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hp) hL3_in
  have hL4_q : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ ↦
        (List.range k).map fun q ↦ (((4, p.1.1.2), (p.1.2, p.2)), q))
      (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) (encList encSatVert) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (List.range k) :
        ComputableInPolyTime _
          (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) (encList encUnary))
      (by fun_prop)
  have hL4_pos : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ ↦
        (List.range 6).flatMap fun pos ↦
          (List.range k).map fun q ↦ (((4, p.1.2), (p.2, pos)), q))
      (encPair (encPair encCNF encUnary) encUnary) (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (List.range 6) :
        ComputableInPolyTime _ (encPair (encPair encCNF encUnary) encUnary) (encList encUnary))
      hL4_q
  have hL4_j : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        (List.range p.1.length).flatMap fun j ↦
          (List.range 6).flatMap fun pos ↦
            (List.range k).map fun q ↦ (((4, p.2), (j, pos)), q))
      (encPair encCNF encUnary) (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        (hp.comp (ComputableInPolyTime.fst encCNF encUnary)))
      hL4_pos
  have hL4 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap fun i ↦
        (List.range φ.length).flatMap fun j ↦
          (List.range 6).flatMap fun pos ↦
            (List.range k).map fun q ↦ (((4, i), (j, pos)), q))
      encCNF (encList encSatVert) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) hL4_j
  unfold satVerts
  dsimp only
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hL0 hL1) hL2) hL3) hL4

/-- Polynomial-time computability of `satToGraphicFTB k`. -/
theorem computableInPolyTime_satToGraphicFTB (k : ℕ) :
    ComputableInPolyTime (satToGraphicFTB k) encCNF encGraphicFTBInstance := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have hp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    Cslib.Complexity.SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp hvars
  have hverts := computableInPolyTime_satVerts k
  let encD := encPair (encPair (encPair encCNF (encList encNat)) encUnary)
    (encPair encSatVert encSatVert)
  have hpar : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        parentIsClause p.1.1.1 p.1.1.2 p.2.2.1.1.2 p.2.2.1.2.1 p.2.2.1.2.2)
      encD encBool := by
    unfold parentIsClause
    fun_prop
  have hnext : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        nextClause p.1.2 p.2.1.1.2.1)
      encD encUnary := by
    unfold nextClause
    fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 0 && p.2.2.1.1.1 == 3) encD encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 1 && p.2.2.1.1.1 == 3 && p.2.1.1.2.1 == p.2.2.1.2.1)
      encD encBool := by fun_prop
  have hc3 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 3 && p.2.2.1.1.1 == 3 && p.2.1.1.2.1 == p.2.2.1.2.1 &&
          p.2.1.2 != p.2.2.2) encD encBool := by fun_prop
  have hc4 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 2 && p.2.2.1.1.1 == 4 && p.2.1.1.1.2 == p.2.2.1.1.2 &&
          p.2.1.1.2.1 == p.2.2.1.2.1 && p.2.1.1.2.2 == p.2.2.1.2.2)
      encD encBool := by fun_prop
  have hc5 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 0 && p.2.2.1.1.1 == 4 &&
          !parentIsClause p.1.1.1 p.1.1.2 p.2.2.1.1.2 p.2.2.1.2.1 p.2.2.1.2.2)
      encD encBool := by fun_prop
  have hc6 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 1 && p.2.2.1.1.1 == 4 && p.2.1.1.2.1 == p.2.2.1.2.1 &&
          parentIsClause p.1.1.1 p.1.1.2 p.2.2.1.1.2 p.2.2.1.2.1 p.2.2.1.2.2)
      encD encBool := by fun_prop
  have hc7 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 4 && p.2.2.1.1.1 == 4 && p.2.1.1.1.2 == p.2.2.1.1.2 &&
          p.2.1.1.2.1 == p.2.2.1.2.1 && p.2.1.1.2.2 == p.2.2.1.2.2 && p.2.1.2 != p.2.2.2)
      encD encBool := by fun_prop
  have hc8 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 2 && p.2.2.1.1.1 == 2 && p.2.1.1.1.2 == p.2.2.1.1.2 &&
          p.2.1.1.2.1 == p.2.2.1.2.1 &&
          ((p.2.1.1.2.2 == 0 && p.2.2.1.2.2 == 1) ||
           (p.2.1.1.2.2 == 2 && p.2.2.1.2.2 == 3) ||
           (p.2.1.1.2.2 == 4 && p.2.2.1.2.2 == 5)))
      encD encBool := by fun_prop
  have hc9 : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        p.2.1.1.1.1 == 2 && p.2.2.1.1.1 == 2 && p.2.1.1.1.2 == p.2.2.1.1.2 &&
          ((p.2.1.1.2.1 == p.2.2.1.2.1 &&
              ((p.2.1.1.2.2 == 1 && p.2.2.1.2.2 == 2) ||
               (p.2.1.1.2.2 == 3 && p.2.2.1.2.2 == 4))) ||
           (p.2.1.1.2.2 == 5 && p.2.2.1.2.2 == 0 &&
              p.2.2.1.2.1 == nextClause p.1.2 p.2.1.1.2.1)))
      encD encBool := by fun_prop
  have hadjDir : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × (SatVert × SatVert) ↦
        satAdjDir p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) encD encBool := by
    unfold satAdjDir
    dsimp only
    fun_prop
  have hadj : ComputableInPolyTime
      (fun p : CNF ℕ × (SatVert × SatVert) ↦ satAdj p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encSatVert encSatVert)) encBool := by
    have hpre1 : ComputableInPolyTime
        (fun p : CNF ℕ × (SatVert × SatVert) ↦ (((p.1, p.1.distinctVars), p.1.length), p.2))
        (encPair encCNF (encPair encSatVert encSatVert)) encD := by fun_prop
    have hpre2 : ComputableInPolyTime
        (fun p : CNF ℕ × (SatVert × SatVert) ↦
          (((p.1, p.1.distinctVars), p.1.length), (p.2.2, p.2.1)))
        (encPair encCNF (encPair encSatVert encSatVert)) encD := by fun_prop
    have hd1 := hadjDir.comp hpre1
    have hd2 := hadjDir.comp hpre2
    unfold satAdj
    dsimp only
    fun_prop
  have hgraph : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ Cslib.Complexity.Graph.ofAdj (satVerts k φ) (satAdj φ)) encCNF encGraph :=
    Cslib.Complexity.Graph.computableInPolyTime_ofAdj hverts hadj
  have hbud_unary : ComputableInPolyTime (satBudget k) encCNF encUnary := by
    let c := k * (k + 3) / 2
    have hconst_c : ComputableInPolyTime (fun _ : CNF ℕ ↦ c) encCNF encUnary :=
      ComputableInPolyTime.const c
    have hterm1 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (φ.length + 6 * φ.distinctVars.length * φ.length) * c)
        encCNF encUnary := by fun_prop
    have hterm2 : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ 3 * φ.distinctVars.length * φ.length) encCNF encUnary := by fun_prop
    unfold satBudget
    dsimp only
    fun_prop
  have hbud : ComputableInPolyTime (satBudget k) encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp hbud_unary
  unfold satToGraphicFTB
  fun_prop

end GraphicGadgetDefs

end Papers.arxiv_2506_22010
