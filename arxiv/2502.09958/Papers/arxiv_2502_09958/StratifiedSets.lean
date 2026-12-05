module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import PaperLib.Topology.Surface.PolygonalModel
public import PaperLib.Topology.Surface.SimpleEmbedding
public import Mathlib.Data.List.Rotate
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.PolygonalComplex.SingleFace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semigraphs, Combinatorial Stratified 2-Dimensional Sets, and SLW-Graphs

Formalizes Section 6 of Alexandr Prishlyak, *"Algorithms and topological invariants for dynamic
systems. III. Algorithms for Recognition and Classification of 2-Dimensional Surfaces"*
(`arXiv:2502.09958v1`, `atids3.tex:281-365`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Semigraphs (`Semigraph`, `toSerreGraph`, `eulerChar`, `Semigraph.Iso`).
2. Closed dart walks and cyclic boundary words (`IsClosedDartWalk`, `revDartWord`,
   `AreDartWordsEquivalent`, `AreDartWordsReverse`, `AreDartWordsRel`).
3. Combinatorial stratified 2D sets, SLW-graphs, Section 6 Isomorphism Extension Theorem
   (`exists_stratifiedIsomorphism_iff_slwEquiv`), and `SLWGraph.toCombinatorialStratifiedSet`.
4. Section 6.1 closed-surface SLW criterion, cellular bridge to `TauCeti.SurfaceModel`, and
   witnesses (`slwSphereTwoEdges`, `slwSphereStandaloneCircle`, `slwPinchBouquet`).

## Source correspondence
* `atids3.tex`, Section 6 (`atids3.tex:281-365`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_09958

open Equiv Equiv.Perm TauCeti

universe u v w u' v' w'

/-! ### 1. Semigraphs and Semigraph Isomorphisms (`atids3.tex:288-291`) -/

section Semigraphs
/-- **Section 6 Semigraph (`atids3.tex:288`)**: A finite disjoint union of a multigraph `graph`
(`TauCeti.SerreGraph`) and a finite type `Circle` of standalone circles. -/
structure Semigraph where
  /-- Multigraph component. -/
  graph : SerreGraph.{u, v}
  /-- Standalone circles without vertices. -/
  Circle : Type w
  /-- Finiteness of graph vertices. -/
  finite_vertex : Finite graph.V
  /-- Finiteness of graph darts. -/
  finite_dart : Finite graph.E
  /-- Finiteness of standalone circles. -/
  finite_circle : Finite Circle
attribute [local instance] Semigraph.finite_vertex Semigraph.finite_dart Semigraph.finite_circle

/-- **Semigraph-to-Graph Conversion (`atids3.tex:291`)**: Adding one vertex to each standalone
circle and turning that circle into a loop yields a `SerreGraph`. -/
@[expose] def Semigraph.toSerreGraph (G : Semigraph.{u, v, w}) :
    SerreGraph.{max u w, max v w} where
  V := G.graph.V ⊕ G.Circle
  E := G.graph.E ⊕ (G.Circle × Bool)
  src | Sum.inl e => Sum.inl (G.graph.src e) | Sum.inr ⟨c, _⟩ => Sum.inr c
  rev | Sum.inl e => Sum.inl (G.graph.rev e) | Sum.inr ⟨c, b⟩ => Sum.inr ⟨c, !b⟩
  rev_rev | Sum.inl e => congrArg Sum.inl (G.graph.rev_rev e) | Sum.inr ⟨_, b⟩ => by cases b <;> rfl
  rev_ne
    | Sum.inl e, h => G.graph.rev_ne e (Sum.inl.inj h)
    | Sum.inr ⟨c, b⟩, h => by
      change (Sum.inr (c, !b) : G.graph.E ⊕ G.Circle × Bool) = Sum.inr (c, b) at h
      cases b <;> cases h
instance instFiniteSemigraphToSerreGraphV (G : Semigraph) : Finite G.toSerreGraph.V :=
  inferInstanceAs (Finite (G.graph.V ⊕ G.Circle))
instance instFiniteSemigraphToSerreGraphE (G : Semigraph) : Finite G.toSerreGraph.E :=
  inferInstanceAs (Finite (G.graph.E ⊕ (G.Circle × Bool)))
instance instDecidableEqSemigraphToSerreGraphE (G : Semigraph)
    [DecidableEq G.graph.E] [DecidableEq G.Circle] : DecidableEq G.toSerreGraph.E :=
  inferInstanceAs (DecidableEq (G.graph.E ⊕ (G.Circle × Bool)))
/-- Embed a multigraph dart into `G.toSerreGraph`. -/
@[expose] def toSerreGraphInl (G : Semigraph) (e : G.graph.E) : G.toSerreGraph.E := Sum.inl e
/-- Embed a standalone circle dart into `G.toSerreGraph`. -/
@[expose] def toSerreGraphInr (G : Semigraph) (c : G.Circle) (b : Bool) : G.toSerreGraph.E :=
  Sum.inr (c, b)
/-- Canonical bijection between undirected edges of `G.toSerreGraph` and
`G.graph.GeomEdge ⊕ G.Circle`. -/
def Semigraph.toSerreGraphGeomEdgeEquiv (G : Semigraph) :
    G.toSerreGraph.GeomEdge ≃ G.graph.GeomEdge ⊕ G.Circle where
  toFun := SerreGraph.GeomEdge.lift G.toSerreGraph
    (fun | Sum.inl e => Sum.inl (G.graph.toGeomEdge e) | Sum.inr ⟨c, _⟩ => Sum.inr c)
    (fun | Sum.inl e => congrArg Sum.inl (G.graph.toGeomEdge_rev e) | Sum.inr _ => rfl)
  invFun
    | Sum.inl x => SerreGraph.GeomEdge.lift G.graph
        (fun e ↦ G.toSerreGraph.toGeomEdge (toSerreGraphInl G e))
        (fun e ↦ G.toSerreGraph.toGeomEdge_rev (toSerreGraphInl G e)) x
    | Sum.inr c => G.toSerreGraph.toGeomEdge (toSerreGraphInr G c true)
  left_inv x := by
    obtain ⟨d, rfl⟩ := G.toSerreGraph.toGeomEdge_surjective x
    dsimp only; rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    rcases d with e | ⟨c, _ | _⟩
    · exact SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e
    · exact (G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl)
    · rfl
  right_inv
    | Sum.inl x => by
      obtain ⟨e, rfl⟩ := G.graph.toGeomEdge_surjective x
      exact (congrArg _ (SerreGraph.GeomEdge.lift_toGeomEdge G.graph _ _ e)).trans
        (SerreGraph.GeomEdge.lift_toGeomEdge G.toSerreGraph _ _ (toSerreGraphInl G e))
    | Sum.inr c => by dsimp only; rw [SerreGraph.GeomEdge.lift_toGeomEdge]; rfl
/-- Euler characteristic `|V| - |E_undir|` of a finite semigraph (`0` per standalone circle). -/
noncomputable def Semigraph.eulerChar (G : Semigraph) : ℤ :=
  (Nat.card G.graph.V : ℤ) - (Nat.card G.graph.GeomEdge : ℤ)
theorem Semigraph.eulerChar_def (G : Semigraph) :
    G.eulerChar = (Nat.card G.graph.V : ℤ) - (Nat.card G.graph.GeomEdge : ℤ) := by rfl
/-- Converting each standalone circle into a vertex with a loop preserves Euler characteristic
(`atids3.tex:291`). -/
theorem Semigraph.toSerreGraph_eulerChar (G : Semigraph) :
    (Nat.card G.toSerreGraph.V : ℤ) - (Nat.card G.toSerreGraph.GeomEdge : ℤ) =
      G.eulerChar := by
  have _ : Finite G.graph.GeomEdge := Finite.of_surjective _ G.graph.toGeomEdge_surjective
  have hV : Nat.card G.toSerreGraph.V = Nat.card G.graph.V + Nat.card G.Circle := Nat.card_sum
  have hE : Nat.card G.toSerreGraph.GeomEdge =
      Nat.card G.graph.GeomEdge + Nat.card G.Circle := by
    rw [Nat.card_congr G.toSerreGraphGeomEdgeEquiv, Nat.card_sum]
  rw [Semigraph.eulerChar_def]; omega
/-- **Semigraph Isomorphism (`atids3.tex:288, 311, 345`)**. -/
structure Semigraph.Iso (G₁ : Semigraph.{u, v, w}) (G₂ : Semigraph.{u', v', w'}) where
  /-- Multigraph isomorphism. -/
  graphIso : G₁.graph.Iso G₂.graph
  /-- Bijection of standalone circles. -/
  circleEquiv : G₁.Circle ≃ G₂.Circle
  /-- Orientation preservation (`true`) or reversal (`false`) on each standalone circle. -/
  circleDir : G₁.Circle → Bool
/-- Identity isomorphism of a semigraph. -/
def Semigraph.Iso.refl (G : Semigraph.{u, v, w}) : G.Iso G where
  graphIso := SerreGraph.Iso.refl G.graph
  circleEquiv := Equiv.refl G.Circle
  circleDir := fun _ ↦ true
/-- Induced `SerreGraph.Iso` on `toSerreGraph` transporting multigraph and circle darts. -/
def Semigraph.Iso.toSerreGraphIso {G₁ : Semigraph.{u, v, w}} {G₂ : Semigraph.{u', v', w'}}
    (g : G₁.Iso G₂) : G₁.toSerreGraph.Iso G₂.toSerreGraph where
  equivV := Equiv.sumCongr g.graphIso.equivV g.circleEquiv
  equivE :=
    { toFun
        | Sum.inl e => Sum.inl (g.graphIso.equivE e)
        | Sum.inr ⟨c, b⟩ => Sum.inr ⟨g.circleEquiv c, b == g.circleDir c⟩
      invFun
        | Sum.inl e => Sum.inl (g.graphIso.equivE.symm e)
        | Sum.inr ⟨c, b⟩ =>
          Sum.inr ⟨g.circleEquiv.symm c, b == g.circleDir (g.circleEquiv.symm c)⟩
      left_inv
        | Sum.inl e => congrArg Sum.inl (g.graphIso.equivE.symm_apply_apply e)
        | Sum.inr ⟨c, b⟩ => by
          dsimp only; rw [g.circleEquiv.symm_apply_apply]; cases b <;> cases g.circleDir c <;> rfl
      right_inv
        | Sum.inl e => congrArg Sum.inl (g.graphIso.equivE.apply_symm_apply e)
        | Sum.inr ⟨c, b⟩ => by
          dsimp only; rw [g.circleEquiv.apply_symm_apply]
          cases b <;> cases g.circleDir (g.circleEquiv.symm c) <;> rfl }
  map_src | Sum.inl e => congrArg Sum.inl (g.graphIso.map_src e) | Sum.inr _ => rfl
  map_rev
    | Sum.inl e => congrArg Sum.inl (g.graphIso.map_rev e)
    | Sum.inr ⟨c, b⟩ => by
      change (Sum.inr (g.circleEquiv c, (!b) == g.circleDir c) : G₂.toSerreGraph.E) =
        Sum.inr (g.circleEquiv c, !(b == g.circleDir c))
      cases b <;> cases g.circleDir c <;> rfl
@[simp] theorem Semigraph.Iso.toSerreGraphIso_refl_equivE (G : Semigraph) (d : G.toSerreGraph.E) :
    (Semigraph.Iso.refl G).toSerreGraphIso.equivE d = d := by
  rcases d with e | ⟨c, _ | _⟩ <;> rfl
end Semigraphs

/-! ### 2. Closed Dart Walks and Cyclic Boundary Words (`atids3.tex:311-315`) -/

section DartWords

private theorem list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by subst h; rfl
private theorem list_getElem_fin_eq {α : Type*} {l : List α} {i : Fin l.length} {j : ℕ}
    (hj : j < l.length) (h : i.1 = j) : l[i] = l[j] := by cases i; simp only at h; subst h; rfl
private theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i] = l₂[i] := by subst h; rfl
private theorem getElem_ofFn_fin {α : Type*} {n : ℕ} (f : Fin n → α)
    (i : Fin (List.ofFn f).length) :
    (List.ofFn f)[i] = f ⟨i.1, Nat.lt_of_lt_of_eq i.2 List.length_ofFn⟩ :=
  List.getElem_ofFn (h := i.2)
private theorem getElem_map_fin {α β : Type*} (f : α → β) (l : List α)
    (i : Fin (l.map f).length) : (l.map f)[i] = f (l[i.1]'(by simpa using i.2)) :=
  List.getElem_map f
private theorem finRotate_val_congr {m n : ℕ} (h : m = n) (i : Fin m) :
    (finRotate m i).val = (finRotate n ⟨i.val, h ▸ i.2⟩).val := by subst h; rfl

/-- A nonempty closed dart walk on a `SerreGraph` `Γ` (`atids3.tex:311-313`). -/
def IsClosedDartWalk (Γ : SerreGraph) (w : List Γ.E) : Prop :=
  w ≠ [] ∧ ∀ i : Fin w.length, Γ.tgt w[i] = Γ.src w[finRotate w.length i]
theorem isClosedDartWalk_iff (Γ : SerreGraph) (w : List Γ.E) :
    IsClosedDartWalk Γ w ↔
      w ≠ [] ∧ ∀ i : Fin w.length, Γ.tgt w[i] = Γ.src w[finRotate w.length i] := Iff.rfl

/-- Reverse a dart word: reverse letter order and invert every dart (`atids3.tex:313`). -/
def revDartWord (Γ : SerreGraph) (w : List Γ.E) : List Γ.E := w.reverse.map Γ.rev
@[simp] theorem length_revDartWord (Γ : SerreGraph) (w : List Γ.E) :
    (revDartWord Γ w).length = w.length := by simp [revDartWord]
@[simp] theorem revDartWord_revDartWord (Γ : SerreGraph) (w : List Γ.E) :
    revDartWord Γ (revDartWord Γ w) = w := by
  simp [revDartWord, List.map_reverse, List.map_map, Function.comp_def, Γ.rev_rev]
theorem getElem_revDartWord (Γ : SerreGraph) (w : List Γ.E) (i : Fin w.length) :
    (revDartWord Γ w)[i.1]'(by simp) = Γ.rev w[Fin.revPerm i] := by
  have h1 : (revDartWord Γ w)[i.1]'(by simp) = Γ.rev (w[w.length - 1 - i.1]'(by omega)) := by
    simp [revDartWord]
  rw [h1]
  exact congrArg Γ.rev
    (list_getElem_fin_eq (by omega) (by rw [Fin.revPerm_apply, Fin.val_rev]; omega)).symm
theorem map_iso_revDartWord {Γ Δ : SerreGraph} (φ : Γ.Iso Δ) (w : List Γ.E) :
    (revDartWord Γ w).map φ.equivE = revDartWord Δ (w.map φ.equivE) := by
  simp [revDartWord, List.map_reverse, List.map_map, Function.comp_def, φ.map_rev]

private theorem finRotate_succ_val (m : ℕ) (x : Fin (m + 1)) :
    (finRotate (m + 1) x).val = (x.val + 1) % (m + 1) := by
  simp only [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin (m + 1)).val = 1 % (m + 1) := rfl
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `Fin.revPerm` conjugates `finRotate` to its inverse. -/
theorem finRevPerm_finRotate (n : ℕ) (i : Fin n) :
    Fin.revPerm (finRotate n i) = (finRotate n).symm (Fin.revPerm i) := by
  apply (finRotate n).injective; rw [Equiv.apply_symm_apply]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    apply Fin.ext
    rw [finRotate_succ_val, Fin.revPerm_apply, Fin.val_rev, finRotate_succ_val,
      Fin.revPerm_apply, Fin.val_rev]
    by_cases hi : i.val < m
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1),
        show m + 1 - (i.val + 1 + 1) + 1 = m + 1 - (i.val + 1) by omega,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show i.val = m by omega, Nat.mod_self]; simp

theorem isClosedDartWalk_revDartWord {Γ : SerreGraph} {w : List Γ.E}
    (hw : IsClosedDartWalk Γ w) : IsClosedDartWalk Γ (revDartWord Γ w) := by
  refine ⟨by simp [revDartWord, hw.1], fun i ↦ ?_⟩
  let i' : Fin w.length := ⟨i.1, by simpa using i.2⟩
  let j : Fin w.length := (finRotate w.length).symm (Fin.revPerm i')
  have h1 : (revDartWord Γ w)[i] = Γ.rev w[Fin.revPerm i'] := getElem_revDartWord Γ w i'
  have h2 : (revDartWord Γ w)[finRotate (revDartWord Γ w).length i] = Γ.rev w[j] := by
    rw [list_getElem_fin_eq (by simp) (finRotate_val_congr (length_revDartWord Γ w) i),
      getElem_revDartWord Γ w (finRotate w.length i')]
    exact congrArg (fun k : Fin w.length ↦ Γ.rev w[k]) (finRevPerm_finRotate w.length i')
  rw [h1, h2, Γ.tgt_rev, Γ.src_rev]
  have hcl := hw.2 j
  rw [congrArg (fun k : Fin w.length ↦ w[k]) ((finRotate w.length).apply_symm_apply _)] at hcl
  exact hcl.symm
/-- Value of `(finRotate n ^ s) k` in `ℕ`. -/
theorem finRotate_pow_val {n : ℕ} (s : ℕ) (k : Fin n) :
    ((finRotate n ^ s) k).val = (k.val + s) % n := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      rw [finRotate_succ_val, ih, Nat.mod_add_mod]; exact congrArg (· % (m + 1)) (by omega)
/-- Indexing into `w.rotate s` corresponds to applying `finRotate w.length ^ s`. -/
theorem getElem_rotate_eq_finRotate_pow {α : Type*} (w : List α) (s : ℕ) (k : Fin w.length) :
    (w.rotate s)[k.val]'(by simp) = w[(finRotate w.length ^ s) k] := by
  rw [List.getElem_rotate]; exact list_getElem_eq _ _ (finRotate_pow_val s k).symm
theorem isClosedDartWalk_rotate {Γ : SerreGraph} {w : List Γ.E}
    (hw : IsClosedDartWalk Γ w) (s : ℕ) : IsClosedDartWalk Γ (w.rotate s) := by
  refine ⟨by simp [hw.1], fun i ↦ ?_⟩
  let i' : Fin w.length := ⟨i.1, by simpa using i.2⟩
  have h1 : (w.rotate s)[i] = w[(finRotate w.length ^ s) i'] :=
    getElem_rotate_eq_finRotate_pow w s i'
  have h2 : (w.rotate s)[finRotate (w.rotate s).length i] =
      w[(finRotate w.length ^ s) (finRotate w.length i')] := by
    rw [list_getElem_fin_eq (by simp) (finRotate_val_congr (List.length_rotate w s) i),
      getElem_rotate_eq_finRotate_pow w s (finRotate w.length i')]
  have hcomm : (finRotate w.length ^ s) (finRotate w.length i') =
      finRotate w.length ((finRotate w.length ^ s) i') := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
  rw [h1, h2, congrArg (fun k : Fin w.length ↦ w[k]) hcomm]
  exact hw.2 ((finRotate w.length ^ s) i')

/-- **Equivalent Dart Words (`atids3.tex:313`)**: cyclic permutation (`List.IsRotated`). -/
def AreDartWordsEquivalent {E : Type*} (w₁ w₂ : List E) : Prop := w₁.IsRotated w₂
/-- **Reverse Dart Words (`atids3.tex:313`)**: reversal + dart inversion + cyclic permutation. -/
def AreDartWordsReverse (Γ : SerreGraph) (w₁ w₂ : List Γ.E) : Prop :=
  (revDartWord Γ w₁).IsRotated w₂
/-- Orientation-signed cyclic dart word relation: `true` for equivalent, `false` for reverse. -/
def AreDartWordsRel (Γ : SerreGraph) (dir : Bool) (w₁ w₂ : List Γ.E) : Prop :=
  if dir then AreDartWordsEquivalent w₁ w₂ else AreDartWordsReverse Γ w₁ w₂

theorem isRotated_revDartWord {Γ : SerreGraph} {w₁ w₂ : List Γ.E}
    (h : w₁.IsRotated w₂) : (revDartWord Γ w₁).IsRotated (revDartWord Γ w₂) := (h.reverse).map Γ.rev
theorem areDartWordsRel_symm {Γ : SerreGraph} {dir : Bool} {w₁ w₂ : List Γ.E}
    (h : AreDartWordsRel Γ dir w₁ w₂) : AreDartWordsRel Γ dir w₂ w₁ := by
  cases dir with
  | true => exact h.symm
  | false => have h' := isRotated_revDartWord h.symm; rwa [revDartWord_revDartWord] at h'
theorem areDartWordsRel_trans {Γ : SerreGraph} {d₁ d₂ : Bool} {w₁ w₂ w₃ : List Γ.E}
    (h₁ : AreDartWordsRel Γ d₁ w₁ w₂) (h₂ : AreDartWordsRel Γ d₂ w₂ w₃) :
    AreDartWordsRel Γ (d₁ == d₂) w₁ w₃ := by
  cases d₁ <;> cases d₂
  · have h1' := isRotated_revDartWord h₁; rw [revDartWord_revDartWord] at h1'; exact h1'.trans h₂
  · exact h₁.trans h₂
  · exact (isRotated_revDartWord h₁).trans h₂
  · exact h₁.trans h₂
theorem areDartWordsRel_map_iso {Γ Δ : SerreGraph} (φ : Γ.Iso Δ) {dir : Bool}
    {w₁ w₂ : List Γ.E} (h : AreDartWordsRel Γ dir w₁ w₂) :
    AreDartWordsRel Δ dir (w₁.map φ.equivE) (w₂.map φ.equivE) := by
  cases dir with
  | true => exact h.map φ.equivE
  | false =>
    change (revDartWord Δ (w₁.map φ.equivE)).IsRotated (w₂.map φ.equivE)
    rw [← map_iso_revDartWord φ]; exact h.map φ.equivE

/-- Every bijection `θ : Fin n ≃ Fin n` commuting with `finRotate n` is `finRotate n ^ s`. -/
theorem cyclic_pos_eq_pow_finRotate {n : ℕ} (hn : 0 < n) (θ : Fin n ≃ Fin n)
    (hθ : ∀ k : Fin n, θ (finRotate n k) = finRotate n (θ k)) :
    ∃ s : ℕ, ∀ k : Fin n, θ k = (finRotate n ^ s) k := by
  refine ⟨(θ ⟨0, hn⟩).val, fun ⟨k, hk⟩ ↦ ?_⟩
  induction k with
  | zero => exact Fin.ext <| by rw [finRotate_pow_val, Nat.zero_add, Nat.mod_eq_of_lt (θ ⟨0, hn⟩).2]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hstep : (⟨k + 1, hk⟩ : Fin n) = finRotate n ⟨k, hk'⟩ := Fin.ext <| by
      cases n with
      | zero => omega
      | succ m => rw [finRotate_succ_val, Nat.mod_eq_of_lt hk]
    rw [hstep, hθ, ih hk', ← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]

end DartWords

/-! ### 3. Combinatorial Stratified 2D Sets, SLW-Graphs, and Section 6 Theorem
(`atids3.tex:294-354`) -/

section StratifiedSets

/-- **Stratum List (`atids3.tex:315`)**: Signed genus (`+g` orientable, `-g` non-orientable) and
list of cyclic dart boundary words for a single 2-dimensional stratum. -/
structure StratumList (E : Type*) where
  /-- `+g` if orientable of genus `g`; `-g` if non-orientable of genus `g ≥ 1`. -/
  signedGenus : ℤ
  /-- Cyclic dart boundary words read along the boundary components of the stratum. -/
  boundaryWords : List (List E)

/-- Euler characteristic of a stratum list: `2 - 2g - b` (orientable) or `2 - g - b`
(non-orientable), where `b = L.boundaryWords.length`. -/
def StratumList.eulerChar {E : Type*} (L : StratumList E) : ℤ :=
  if 0 ≤ L.signedGenus then 2 - 2 * L.signedGenus - (L.boundaryWords.length : ℤ)
  else 2 + L.signedGenus - (L.boundaryWords.length : ℤ)

/-- **Equivalence of Stratum Lists under a Graph Isomorphism (`atids3.tex:315`)**. -/
def AreStratumListsEquivalent {Γ₁ Γ₂ : SerreGraph} (φ : Γ₁.Iso Γ₂)
    (L₁ : StratumList Γ₁.E) (L₂ : StratumList Γ₂.E) : Prop :=
  L₁.signedGenus = L₂.signedGenus ∧
    ∃ (hlen : L₁.boundaryWords.length = L₂.boundaryWords.length)
      (σ : Equiv.Perm (Fin L₁.boundaryWords.length))
      (dir : Fin L₁.boundaryWords.length → Bool),
      (0 ≤ L₁.signedGenus → ∃ ε : Bool, ∀ i, dir i = ε) ∧
      ∀ i : Fin L₁.boundaryWords.length,
        AreDartWordsRel Γ₂ (dir i) ((L₁.boundaryWords[i]).map φ.equivE)
          (L₂.boundaryWords[(σ i).1]'(hlen ▸ (σ i).2))

/-- **SLW-Graph (`atids3.tex:317, 351`)**: A finite semigraph `skeleton` together with a list
`strata` of stratum lists whose boundary words are nonempty closed dart walks on
`skeleton.toSerreGraph`. -/
structure SLWGraph where
  /-- The 1-skeleton semigraph. -/
  skeleton : Semigraph.{u, v, w}
  /-- The list of 2-dimensional stratum descriptions over darts of `skeleton.toSerreGraph`. -/
  strata : List (StratumList skeleton.toSerreGraph.E)
  /-- Every boundary word is a nonempty closed dart walk on `skeleton.toSerreGraph`. -/
  words_closed : ∀ L ∈ strata, ∀ w ∈ L.boundaryWords, IsClosedDartWalk skeleton.toSerreGraph w

/-- Equivalence of two SLW-graphs `S₁, S₂` under a semigraph isomorphism `g` (`atids3.tex:345`). -/
def SLWGraph.EquivUnder (S₁ S₂ : SLWGraph) (g : S₁.skeleton.Iso S₂.skeleton) : Prop :=
  ∃ (hlen : S₁.strata.length = S₂.strata.length) (τ : Equiv.Perm (Fin S₁.strata.length)),
    ∀ i : Fin S₁.strata.length,
      AreStratumListsEquivalent g.toSerreGraphIso S₁.strata[i] (S₂.strata[(τ i).1]'(hlen ▸ (τ i).2))

/-- **Isomorphism of SLW-Graphs (`atids3.tex:351`)**. -/
def SLWGraph.IsIsomorphic (S₁ S₂ : SLWGraph) : Prop :=
  ∃ g : S₁.skeleton.Iso S₂.skeleton, SLWGraph.EquivUnder S₁ S₂ g

/-- Euler characteristic of an SLW-graph: `χ(K) = χ(K.skeleton) + ∑_i χ(F_i)`. -/
noncomputable def SLWGraph.eulerChar (K : SLWGraph) : ℤ :=
  K.skeleton.eulerChar + (K.strata.map StratumList.eulerChar).sum
theorem SLWGraph.eulerChar_def (K : SLWGraph) :
    K.eulerChar = K.skeleton.eulerChar + (K.strata.map StratumList.eulerChar).sum := by rfl

theorem slwGraph_isIsomorphic_refl (S : SLWGraph) : S.IsIsomorphic S := by
  refine ⟨Semigraph.Iso.refl S.skeleton, rfl, Equiv.refl _, fun i ↦ ?_⟩
  refine ⟨rfl, rfl, Equiv.refl _, fun _ ↦ true, fun _ ↦ ⟨true, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
  have hmap : (S.strata[i].boundaryWords[j]).map
      (Semigraph.Iso.refl S.skeleton).toSerreGraphIso.equivE = S.strata[i].boundaryWords[j] := by
    rw [List.map_congr_left (fun d _ ↦ Semigraph.Iso.toSerreGraphIso_refl_equivE S.skeleton d)]
    exact List.map_id' _
  change ((S.strata[i].boundaryWords[j]).map _).IsRotated (S.strata[i].boundaryWords[j])
  rw [hmap]

/-- A boundary circle attaching map of a 2-stratum to `G` (`atids3.tex:295, 311`). -/
structure BoundaryCircleAttachment (G : Semigraph.{u, v, w}) where
  /-- Number of directed boundary arcs subdividing the boundary circle. -/
  arcCount : ℕ
  /-- Every boundary circle has at least one arc. -/
  arcCount_pos : 0 < arcCount
  /-- Attaching map sending each boundary arc to an oriented dart of `G.toSerreGraph`. -/
  attachArc : Fin arcCount → G.toSerreGraph.E
  /-- Consecutive arcs meet head-to-tail in `G.toSerreGraph`. -/
  attach_closed : ∀ k : Fin arcCount,
    G.toSerreGraph.tgt (attachArc k) = G.toSerreGraph.src (attachArc (finRotate arcCount k))

/-- Read the boundary word of `B` starting at arc `base` in direction `dir` (`atids3.tex:313`). -/
def BoundaryCircleAttachment.readWord {G : Semigraph} (B : BoundaryCircleAttachment G)
    (base : Fin B.arcCount) (dir : Bool) : List G.toSerreGraph.E :=
  let fwd := List.ofFn fun j : Fin B.arcCount ↦ B.attachArc ((finRotate B.arcCount ^ j.val) base)
  if dir then fwd else revDartWord G.toSerreGraph fwd

theorem BoundaryCircleAttachment.readWord_true_eq_rotate {G : Semigraph}
    (B : BoundaryCircleAttachment G) (base : Fin B.arcCount) :
    B.readWord base true = (List.ofFn B.attachArc).rotate base.val := by
  apply List.ext_getElem (by simp [BoundaryCircleAttachment.readWord])
  intro i h1 _; have hi : i < B.arcCount := by simpa [BoundaryCircleAttachment.readWord] using h1
  simp only [BoundaryCircleAttachment.readWord, ↓reduceIte, List.getElem_ofFn]
  rw [getElem_rotate_eq_finRotate_pow (List.ofFn B.attachArc) base.val ⟨i, by simpa using hi⟩,
    getElem_ofFn_fin]
  refine congrArg B.attachArc (Fin.ext ?_)
  rw [finRotate_pow_val, finRotate_pow_val]; simp only [List.length_ofFn]; rw [Nat.add_comm]

theorem BoundaryCircleAttachment.isClosedDartWalk_readWord {G : Semigraph}
    (B : BoundaryCircleAttachment G) (base : Fin B.arcCount) (dir : Bool) :
    IsClosedDartWalk G.toSerreGraph (B.readWord base dir) := by
  have hof : IsClosedDartWalk G.toSerreGraph (List.ofFn B.attachArc) := by
    refine ⟨fun hnil ↦ ?_, fun i ↦ ?_⟩
    · have hlen : (List.ofFn B.attachArc).length = B.arcCount := List.length_ofFn
      rw [hnil, List.length_nil] at hlen; exact (Nat.ne_of_gt B.arcCount_pos) hlen.symm
    · let i' : Fin B.arcCount := ⟨i.1, by simpa using i.2⟩
      have h2 : (List.ofFn B.attachArc)[finRotate (List.ofFn B.attachArc).length i] =
          B.attachArc (finRotate B.arcCount i') := by
        rw [getElem_ofFn_fin]
        exact congrArg B.attachArc
          (Fin.ext (finRotate_val_congr (List.length_ofFn (f := B.attachArc)) i))
      rw [getElem_ofFn_fin _ i, h2]; exact B.attach_closed i'
  have hfwd : IsClosedDartWalk G.toSerreGraph (B.readWord base true) := by
    rw [B.readWord_true_eq_rotate base]; exact isClosedDartWalk_rotate hof base.val
  cases dir with | true => exact hfwd | false => exact isClosedDartWalk_revDartWord hfwd

private theorem readWord_rel_ofFn {G : Semigraph} (B : BoundaryCircleAttachment G)
    (base : Fin B.arcCount) (dir : Bool) :
    AreDartWordsRel G.toSerreGraph dir (List.ofFn B.attachArc) (B.readWord base dir) := by
  have hrot : (List.ofFn B.attachArc).IsRotated (B.readWord base true) := by
    rw [B.readWord_true_eq_rotate base]; exact ⟨base.val, rfl⟩
  cases dir with | true => exact hrot | false => exact isRotated_revDartWord hrot

/-- A 2-stratum `F_i` over `G` (`atids3.tex:294-296, 311-315`): disk-capped closed
`TauCeti.SurfaceModel` together with `boundaryCount` boundary circles attached to `G`. -/
structure StratifiedTwoStratum (G : Semigraph.{u, v, w}) where
  /-- Closed connected surface obtained by capping each boundary circle with a 2-disk. -/
  cappedSurface : SurfaceModel.{0, 0, 0}
  /-- The capped surface is closed. -/
  isClosed_capped : cappedSurface.IsClosed
  /-- Number of boundary circles. -/
  boundaryCount : ℕ
  /-- Attaching map of each boundary circle onto `G`. -/
  boundaryAttach : Fin boundaryCount → BoundaryCircleAttachment G

/-- Signed genus of a 2-stratum (`+g` orientable, `-g` non-orientable) (`atids3.tex:315`). -/
noncomputable def StratifiedTwoStratum.signedGenus {G : Semigraph}
    (F : StratifiedTwoStratum G) : ℤ := by
  classical
  exact if F.cappedSurface.IsOrientable then (F.cappedSurface.genus : ℤ)
    else -(F.cappedSurface.genus : ℤ)

/-- Euler characteristic `χ(F) = χ(F̂) - b` of a compact 2-stratum with `b` boundary circles. -/
noncomputable def StratifiedTwoStratum.eulerChar {G : Semigraph} (F : StratifiedTwoStratum G) : ℤ :=
  F.cappedSurface.eulerChar - (F.boundaryCount : ℤ)

/-- Sign of `signedGenus` faithfully encodes orientability (`atids3.tex:315`). -/
theorem StratifiedTwoStratum.signedGenus_nonneg_iff {G : Semigraph} (F : StratifiedTwoStratum G) :
    0 ≤ F.signedGenus ↔ F.cappedSurface.IsOrientable := by
  classical
  unfold StratifiedTwoStratum.signedGenus; split_ifs with ho
  · exact ⟨fun _ ↦ ho, fun _ ↦ Nat.cast_nonneg _⟩
  · have h1 := SurfaceModel.one_le_genus_of_not_isOrientable F.isClosed_capped ho
    exact ⟨fun hge ↦ by omega, fun h ↦ absurd h ho⟩
private theorem signedGenus_natAbs {G : Semigraph} (F : StratifiedTwoStratum G) :
    F.signedGenus.natAbs = F.cappedSurface.genus := by
  classical
  unfold StratifiedTwoStratum.signedGenus; split_ifs <;> simp
/-- Equality of signed genera is equivalent to matching both orientability and genus. -/
theorem StratifiedTwoStratum.signedGenus_eq_iff {G₁ G₂ : Semigraph}
    (F₁ : StratifiedTwoStratum G₁) (F₂ : StratifiedTwoStratum G₂) :
    F₁.signedGenus = F₂.signedGenus ↔
      (F₁.cappedSurface.IsOrientable ↔ F₂.cappedSurface.IsOrientable) ∧
        F₁.cappedSurface.genus = F₂.cappedSurface.genus := by
  constructor
  · intro heq
    exact ⟨by rw [← F₁.signedGenus_nonneg_iff, ← F₂.signedGenus_nonneg_iff, heq],
      by rw [← signedGenus_natAbs F₁, ← signedGenus_natAbs F₂, heq]⟩
  · rintro ⟨hori, hgen⟩
    classical
    unfold StratifiedTwoStratum.signedGenus
    by_cases ho1 : F₁.cappedSurface.IsOrientable
    · simp [ho1, hori.mp ho1, hgen]
    · simp [ho1, mt hori.mpr ho1, hgen]

/-- **Combinatorial Stratified 2-Dimensional Set (`atids3.tex:294-296`)**: A finite 1-skeleton
semigraph with finitely many compact 2-dimensional strata attached along boundary circles. -/
structure CombinatorialStratifiedSet where
  /-- The 1-skeleton finite semigraph `G`. -/
  skeleton : Semigraph.{u, v, w}
  /-- Number of 2-dimensional strata. -/
  stratumCount : ℕ
  /-- Each 2-dimensional stratum `F_i` attached to `skeleton`. -/
  stratum : Fin stratumCount → StratifiedTwoStratum skeleton

/-- Euler characteristic of a combinatorial stratified 2D set: `χ(G) + ∑_i χ(F_i)`. -/
noncomputable def CombinatorialStratifiedSet.eulerChar (K : CombinatorialStratifiedSet) : ℤ :=
  K.skeleton.eulerChar + ∑ i : Fin K.stratumCount, (K.stratum i).eulerChar

/-- **Stratification-Preserving Isomorphism Extending `g` (`atids3.tex:302, 345-350`)**. -/
structure StratifiedIsomorphism (K₁ K₂ : CombinatorialStratifiedSet)
    (g : K₁.skeleton.Iso K₂.skeleton) where
  /-- Bijection between 2-dimensional strata. -/
  stratumEquiv : Fin K₁.stratumCount ≃ Fin K₂.stratumCount
  /-- Paired strata have the same orientability. -/
  orientable_iff : ∀ i,
    (K₁.stratum i).cappedSurface.IsOrientable ↔
      (K₂.stratum (stratumEquiv i)).cappedSurface.IsOrientable
  /-- Paired strata have the same genus. -/
  genus_eq : ∀ i,
    (K₁.stratum i).cappedSurface.genus = (K₂.stratum (stratumEquiv i)).cappedSurface.genus
  /-- Bijection between boundary circles of paired strata. -/
  boundaryEquiv : ∀ i,
    Fin (K₁.stratum i).boundaryCount ≃ Fin (K₂.stratum (stratumEquiv i)).boundaryCount
  /-- Boundary circle orientation parity (`true` preserving, `false` reversing). -/
  boundaryDir : ∀ i, Fin (K₁.stratum i).boundaryCount → Bool
  /-- On orientable strata, all boundary circles simultaneously preserve or reverse orientation. -/
  orient_coherent : ∀ i,
    (K₁.stratum i).cappedSurface.IsOrientable → ∃ ε : Bool, ∀ c, boundaryDir i c = ε
  /-- Cyclic arc bijection on each boundary circle. -/
  arcEquiv : ∀ i c,
    Fin ((K₁.stratum i).boundaryAttach c).arcCount ≃
      Fin ((K₂.stratum (stratumEquiv i)).boundaryAttach (boundaryEquiv i c)).arcCount
  /-- Each arc bijection preserves (`true`) or reverses (`false`) `finRotate`. -/
  arcEquiv_cyclic : ∀ i c k,
    if boundaryDir i c then arcEquiv i c (finRotate _ k) = finRotate _ (arcEquiv i c k)
    else arcEquiv i c (finRotate _ k) = (finRotate _).symm (arcEquiv i c k)
  /-- Boundary attaching maps intertwine with `g.toSerreGraphIso` along `arcEquiv`. -/
  attach_comm : ∀ i c k,
    let d₁ := ((K₁.stratum i).boundaryAttach c).attachArc k
    let d₂ := ((K₂.stratum (stratumEquiv i)).boundaryAttach (boundaryEquiv i c)).attachArc
      (arcEquiv i c k)
    if boundaryDir i c then d₂ = g.toSerreGraphIso.equivE d₁
    else d₂ = K₂.skeleton.toSerreGraph.rev (g.toSerreGraphIso.equivE d₁)

/-- Identity stratified isomorphism on `K`. -/
def StratifiedIsomorphism.refl (K : CombinatorialStratifiedSet) :
    StratifiedIsomorphism K K (Semigraph.Iso.refl K.skeleton) where
  stratumEquiv := Equiv.refl _
  orientable_iff _ := Iff.rfl
  genus_eq _ := rfl
  boundaryEquiv _ := Equiv.refl _
  boundaryDir _ _ := true
  orient_coherent _ _ := ⟨true, fun _ ↦ rfl⟩
  arcEquiv _ _ := Equiv.refl _
  arcEquiv_cyclic _ _ _ := rfl
  attach_comm _ _ _ := (Semigraph.Iso.toSerreGraphIso_refl_equivE K.skeleton _).symm

/-- **Isomorphism of Combinatorial Stratified 2D Sets (`atids3.tex:302`)**. -/
def CombinatorialStratifiedSet.IsIsomorphic (K₁ K₂ : CombinatorialStratifiedSet) : Prop :=
  ∃ g : K₁.skeleton.Iso K₂.skeleton, Nonempty (StratifiedIsomorphism K₁ K₂ g)

/-- Auxiliary choices made when extracting an `SLWGraph` from `K` (`atids3.tex:313`). -/
structure SLWExtractionChoice (K : CombinatorialStratifiedSet.{u, v, w}) where
  /-- Ordering of 2-dimensional strata. -/
  stratumOrder : Equiv.Perm (Fin K.stratumCount)
  /-- Ordering of boundary circles on each stratum. -/
  boundaryOrder : ∀ i, Equiv.Perm (Fin (K.stratum i).boundaryCount)
  /-- Chosen traversal orientation on each boundary circle. -/
  boundaryDir : ∀ i, Fin (K.stratum i).boundaryCount → Bool
  /-- Coherent boundary orientations on every orientable stratum. -/
  orient_coherent : ∀ i,
    (K.stratum i).cappedSurface.IsOrientable → ∃ ε : Bool, ∀ c, boundaryDir i c = ε
  /-- Chosen starting arc on each boundary circle. -/
  startArc : ∀ i c, Fin ((K.stratum i).boundaryAttach c).arcCount

/-- Canonical identity extraction choice on `K`. -/
def SLWExtractionChoice.identity (K : CombinatorialStratifiedSet) : SLWExtractionChoice K where
  stratumOrder := Equiv.refl _
  boundaryOrder _ := Equiv.refl _
  boundaryDir _ _ := true
  orient_coherent _ _ := ⟨true, fun _ ↦ rfl⟩
  startArc i c := ⟨0, ((K.stratum i).boundaryAttach c).arcCount_pos⟩

/-- Extract the `StratumList` of stratum `i` according to `ch`. -/
noncomputable abbrev CombinatorialStratifiedSet.extractStratumList (K : CombinatorialStratifiedSet)
    (ch : SLWExtractionChoice K) (i : Fin K.stratumCount) :
    StratumList K.skeleton.toSerreGraph.E where
  signedGenus := (K.stratum i).signedGenus
  boundaryWords := List.ofFn fun j : Fin (K.stratum i).boundaryCount ↦
    let c := ch.boundaryOrder i j
    ((K.stratum i).boundaryAttach c).readWord (ch.startArc i c) (ch.boundaryDir i c)

/-- Extract the `SLWGraph` of `K` with respect to extraction choice `ch` (`atids3.tex:313-317`). -/
noncomputable abbrev CombinatorialStratifiedSet.toSLWGraph (K : CombinatorialStratifiedSet)
    (ch : SLWExtractionChoice K) : SLWGraph where
  skeleton := K.skeleton
  strata := List.ofFn fun idx : Fin K.stratumCount ↦
    K.extractStratumList ch (ch.stratumOrder idx)
  words_closed := by
    intro L hL w hw; rw [List.mem_ofFn] at hL; rcases hL with ⟨idx, rfl⟩
    rw [List.mem_ofFn] at hw; rcases hw with ⟨j, rfl⟩
    exact BoundaryCircleAttachment.isClosedDartWalk_readWord _ _ _

private theorem list_sum_ofFn_int {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]
theorem CombinatorialStratifiedSet.eulerChar_eq_toSLWGraph_eulerChar
    (K : CombinatorialStratifiedSet) (ch : SLWExtractionChoice K) :
    K.eulerChar = (K.toSLWGraph ch).eulerChar := by
  have hstr : ∀ i, (K.extractStratumList ch i).eulerChar = (K.stratum i).eulerChar := fun i ↦ by
    classical
    unfold StratumList.eulerChar; split_ifs with hge
    · have ho := (K.stratum i).signedGenus_nonneg_iff.1 hge
      have hsg : (K.stratum i).signedGenus = ((K.stratum i).cappedSurface.genus : ℤ) := by
        unfold StratifiedTwoStratum.signedGenus; simp [ho]
      simp only [List.length_ofFn, hsg, StratifiedTwoStratum.eulerChar,
        SurfaceModel.eulerChar_eq_two_sub_two_mul_genus (K.stratum i).isClosed_capped ho]
    · have ho : ¬ (K.stratum i).cappedSurface.IsOrientable := by
        rwa [← (K.stratum i).signedGenus_nonneg_iff]
      have hsg : (K.stratum i).signedGenus = -((K.stratum i).cappedSurface.genus : ℤ) := by
        unfold StratifiedTwoStratum.signedGenus; simp [ho]
      simp only [List.length_ofFn, hsg, StratifiedTwoStratum.eulerChar,
        SurfaceModel.eulerChar_eq_two_sub_genus (K.stratum i).isClosed_capped ho]; ring
  rw [CombinatorialStratifiedSet.eulerChar, SLWGraph.eulerChar_def]; congr 1
  simp only [List.map_ofFn, list_sum_ofFn_int]
  have hfun : (fun idx : Fin K.stratumCount ↦
      (StratumList.eulerChar ∘ fun idx ↦ K.extractStratumList ch (ch.stratumOrder idx)) idx) =
      fun idx ↦ (K.stratum (ch.stratumOrder idx)).eulerChar := funext fun idx ↦ hstr _
  rw [hfun]; exact (Equiv.sum_comp ch.stratumOrder (fun i ↦ (K.stratum i).eulerChar)).symm

private def CyclicArcIso {G₁ G₂ : Semigraph} (g : G₁.Iso G₂)
    (B₁ : BoundaryCircleAttachment G₁) (B₂ : BoundaryCircleAttachment G₂) (dir : Bool) : Prop :=
  ∃ θ : Fin B₁.arcCount ≃ Fin B₂.arcCount,
    (∀ k, if dir then θ (finRotate _ k) = finRotate _ (θ k)
      else θ (finRotate _ k) = (finRotate _).symm (θ k)) ∧
    (∀ k, if dir then B₂.attachArc (θ k) = g.toSerreGraphIso.equivE (B₁.attachArc k)
      else B₂.attachArc (θ k) =
        G₂.toSerreGraph.rev (g.toSerreGraphIso.equivE (B₁.attachArc k)))

private theorem cyclic_arcEquiv_pos_iff {G₁ G₂ : Semigraph}
    (g : G₁.Iso G₂) (B₁ : BoundaryCircleAttachment G₁) (B₂ : BoundaryCircleAttachment G₂) :
    (∃ θ : Fin B₁.arcCount ≃ Fin B₂.arcCount,
      (∀ k, θ (finRotate _ k) = finRotate _ (θ k)) ∧
      (∀ k, B₂.attachArc (θ k) = g.toSerreGraphIso.equivE (B₁.attachArc k))) ↔
    AreDartWordsEquivalent ((List.ofFn B₁.attachArc).map g.toSerreGraphIso.equivE)
      (List.ofFn B₂.attachArc) := by
  constructor
  · rintro ⟨θ, hrot, hcomm⟩
    have hcard : B₁.arcCount = B₂.arcCount := by simpa using Fintype.card_congr θ
    let θ' : Fin B₁.arcCount ≃ Fin B₁.arcCount := θ.trans (finCongr hcard.symm)
    have hrot' : ∀ k, θ' (finRotate _ k) = finRotate _ (θ' k) := fun k ↦ Fin.ext <| by
      change (θ (finRotate _ k)).val = (finRotate _ (θ' k)).val
      rw [hrot k]; exact (finRotate_val_congr hcard (θ' k)).symm
    obtain ⟨s, hs⟩ := cyclic_pos_eq_pow_finRotate B₁.arcCount_pos θ' hrot'
    refine List.IsRotated.symm ⟨s, List.ext_getElem (by simp [hcard]) fun i h1 _ ↦ ?_⟩
    have hi2 : i < B₂.arcCount := by simpa using h1
    have hi1 : i < B₁.arcCount := hcard ▸ hi2
    rw [getElem_rotate_eq_finRotate_pow (List.ofFn B₂.attachArc) s ⟨i, by simpa using hi2⟩,
      getElem_ofFn_fin]; simp only [List.getElem_map, List.getElem_ofFn]
    have hidx : ((finRotate (List.ofFn B₂.attachArc).length ^ s) ⟨i, by simpa using hi2⟩).val =
        (θ ⟨i, hi1⟩).val := by
      rw [finRotate_pow_val]; simp only [List.length_ofFn]
      have hhs := congrArg Fin.val (hs ⟨i, hi1⟩); rw [finRotate_pow_val] at hhs
      exact (congrArg (fun m ↦ (i + s) % m) hcard.symm).trans hhs.symm
    rw [show (⟨_, _⟩ : Fin B₂.arcCount) = θ ⟨i, hi1⟩ from Fin.ext hidx]; exact hcomm ⟨i, hi1⟩
  · intro hrot; rcases hrot.symm with ⟨s, hs⟩
    have hcard : B₁.arcCount = B₂.arcCount := by simpa using (congrArg List.length hs).symm
    let θ : Fin B₁.arcCount ≃ Fin B₂.arcCount := (finRotate B₁.arcCount ^ s).trans (finCongr hcard)
    refine ⟨θ, fun k ↦ Fin.ext ?_, fun k ↦ ?_⟩
    · change ((finRotate B₁.arcCount ^ s) (finRotate _ k)).val = (finRotate B₂.arcCount (θ k)).val
      refine Eq.trans ?_ (finRotate_val_congr hcard ((finRotate B₁.arcCount ^ s) k))
      congr 1; rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    · have hk2 : k.1 < (List.ofFn B₂.attachArc).length := by simp [← hcard, k.2]
      have h0 := list_getElem_of_eq hs (i := k.1) (by simpa using hk2) (by simp)
      rw [List.getElem_map, List.getElem_ofFn,
        getElem_rotate_eq_finRotate_pow (List.ofFn B₂.attachArc) s ⟨k.1, hk2⟩,
        getElem_ofFn_fin] at h0
      have hidx : ((finRotate (List.ofFn B₂.attachArc).length ^ s) ⟨k.1, hk2⟩).val = (θ k).val := by
        rw [finRotate_pow_val]; simp only [List.length_ofFn]
        change (k.1 + s) % B₂.arcCount = ((finRotate B₁.arcCount ^ s) k).val
        rw [finRotate_pow_val]; exact congrArg (fun m ↦ (k.1 + s) % m) hcard.symm
      rwa [show (⟨_, _⟩ : Fin B₂.arcCount) = θ k from Fin.ext hidx] at h0

private theorem cyclic_arcEquiv_iff_rel {G₁ G₂ : Semigraph} (g : G₁.Iso G₂)
    (B₁ : BoundaryCircleAttachment G₁) (B₂ : BoundaryCircleAttachment G₂) (dir : Bool) :
    CyclicArcIso g B₁ B₂ dir ↔
      AreDartWordsRel G₂.toSerreGraph dir
        ((List.ofFn B₁.attachArc).map g.toSerreGraphIso.equivE) (List.ofFn B₂.attachArc) := by
  cases dir with
  | true => simpa [CyclicArcIso, AreDartWordsRel] using cyclic_arcEquiv_pos_iff g B₁ B₂
  | false =>
    let B₁rev : BoundaryCircleAttachment G₁ :=
      { arcCount := B₁.arcCount, arcCount_pos := B₁.arcCount_pos
        attachArc := fun j ↦ G₁.toSerreGraph.rev (B₁.attachArc (Fin.revPerm j))
        attach_closed := fun j ↦ by
          rw [G₁.toSerreGraph.tgt_rev, G₁.toSerreGraph.src_rev, finRevPerm_finRotate]
          have hcl := B₁.attach_closed ((finRotate B₁.arcCount).symm (Fin.revPerm j))
          simp only [Equiv.apply_symm_apply] at hcl; exact hcl.symm }
    have hof : (List.ofFn B₁rev.attachArc).map g.toSerreGraphIso.equivE =
        revDartWord G₂.toSerreGraph ((List.ofFn B₁.attachArc).map g.toSerreGraphIso.equivE) := by
      apply List.ext_getElem (by simp [B₁rev])
      intro i h1 _; have hi : i < B₁.arcCount := by simpa [B₁rev] using h1
      rw [getElem_revDartWord G₂.toSerreGraph _ ⟨i, by simpa using hi⟩, getElem_map_fin]
      simp only [List.getElem_map, List.getElem_ofFn, B₁rev, g.toSerreGraphIso.map_rev]
      refine congrArg G₂.toSerreGraph.rev (congrArg g.toSerreGraphIso.equivE
        (congrArg B₁.attachArc (Fin.ext ?_)))
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]; simp
    change CyclicArcIso g B₁ B₂ false ↔ AreDartWordsReverse G₂.toSerreGraph _ _
    rw [CyclicArcIso, AreDartWordsReverse, ← AreDartWordsEquivalent, ← hof,
      ← cyclic_arcEquiv_pos_iff g B₁rev B₂]
    constructor
    · rintro ⟨θ, hrot, hcomm⟩
      refine ⟨Fin.revPerm.trans θ, fun j ↦ ?_, fun j ↦ ?_⟩
      · simp only [Equiv.trans_apply, finRevPerm_finRotate]
        have h := hrot ((finRotate B₁.arcCount).symm (Fin.revPerm j))
        simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply] at h
        exact (finRotate B₂.arcCount).symm_apply_eq.mp h.symm
      · simp only [Equiv.trans_apply, B₁rev, g.toSerreGraphIso.map_rev]
        have hc := hcomm (Fin.revPerm j); simp only [Bool.false_eq_true, ↓reduceIte] at hc; exact hc
    · rintro ⟨ψ, hrot, hcomm⟩
      refine ⟨Fin.revPerm.trans ψ, fun k ↦ ?_, fun k ↦ ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply, finRevPerm_finRotate]
        have h := hrot ((finRotate B₁.arcCount).symm (Fin.revPerm k))
        dsimp only [B₁rev] at h; simp only [Equiv.apply_symm_apply] at h
        exact (finRotate B₂.arcCount).eq_symm_apply.mpr h.symm
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
        have hk := hcomm (Fin.revPerm k)
        change B₂.attachArc (ψ (Fin.revPerm k)) = g.toSerreGraphIso.equivE
          (G₁.toSerreGraph.rev (B₁.attachArc (Fin.revPerm (Fin.revPerm k)))) at hk
        rwa [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev, g.toSerreGraphIso.map_rev] at hk

private theorem readWord_rel_iff_ofFn_rel {G₁ G₂ : Semigraph} (g : G₁.Iso G₂)
    (B₁ : BoundaryCircleAttachment G₁) (B₂ : BoundaryCircleAttachment G₂)
    (b₁ : Fin B₁.arcCount) (b₂ : Fin B₂.arcCount) (d₁ d₂ ε : Bool) :
    AreDartWordsRel G₂.toSerreGraph ε
        ((B₁.readWord b₁ d₁).map g.toSerreGraphIso.equivE) (B₂.readWord b₂ d₂) ↔
      AreDartWordsRel G₂.toSerreGraph ((d₁ == ε) == d₂)
        ((List.ofFn B₁.attachArc).map g.toSerreGraphIso.equivE) (List.ofFn B₂.attachArc) := by
  have h1 := areDartWordsRel_map_iso g.toSerreGraphIso (readWord_rel_ofFn B₁ b₁ d₁)
  have h2 := readWord_rel_ofFn B₂ b₂ d₂
  refine ⟨fun h ↦ areDartWordsRel_trans (areDartWordsRel_trans h1 h) (areDartWordsRel_symm h2),
    fun h ↦ ?_⟩
  have hstep := areDartWordsRel_trans (areDartWordsRel_trans (areDartWordsRel_symm h1) h) h2
  have hb : ((d₁ == ((d₁ == ε) == d₂)) == d₂) = ε := by cases d₁ <;> cases d₂ <;> cases ε <;> rfl
  rwa [hb] at hstep

/-- **Section 6 Isomorphism Extension Theorem (`atids3.tex:345`)**: For any combinatorial stratified
2D sets `K₁, K₂`, any extraction choices `ch₁, ch₂`, and any semigraph isomorphism
`g : K₁.skeleton.Iso K₂.skeleton`, `g` extends to a `StratifiedIsomorphism K₁ K₂ g` iff
transporting `K₁.toSLWGraph ch₁` along `g` yields an SLW equivalent to `K₂.toSLWGraph ch₂`. -/
theorem exists_stratifiedIsomorphism_iff_slwEquiv
    (K₁ K₂ : CombinatorialStratifiedSet) (g : K₁.skeleton.Iso K₂.skeleton)
    (ch₁ : SLWExtractionChoice K₁) (ch₂ : SLWExtractionChoice K₂) :
    Nonempty (StratifiedIsomorphism K₁ K₂ g) ↔
      SLWGraph.EquivUnder (K₁.toSLWGraph ch₁) (K₂.toSLWGraph ch₂) g := by
  constructor
  · rintro ⟨Φ⟩
    have hsc : K₁.stratumCount = K₂.stratumCount := by simpa using Fintype.card_congr Φ.stratumEquiv
    have hlen : (K₁.toSLWGraph ch₁).strata.length = (K₂.toSLWGraph ch₂).strata.length := by
      simp [hsc]
    let τ : Equiv.Perm (Fin (K₁.toSLWGraph ch₁).strata.length) :=
      (finCongr List.length_ofFn).trans (ch₁.stratumOrder.trans (Φ.stratumEquiv.trans
        (ch₂.stratumOrder.symm.trans (finCongr (by rw [List.length_ofFn, hsc])))))
    refine ⟨hlen, τ, fun idx ↦ ?_⟩
    let s₁ := ch₁.stratumOrder (finCongr List.length_ofFn idx); let s₂ := Φ.stratumEquiv s₁
    have hg1 : (K₁.toSLWGraph ch₁).strata[idx] = K₁.extractStratumList ch₁ s₁ :=
      getElem_ofFn_fin _ idx
    have hg2 : (K₂.toSLWGraph ch₂).strata[(τ idx).1]'(hlen ▸ (τ idx).2) =
        K₂.extractStratumList ch₂ s₂ := by
      rw [List.getElem_ofFn]; exact congrArg _ (ch₂.stratumOrder.apply_symm_apply _)
    rw [hg1, hg2]
    have hsg := ((K₁.stratum s₁).signedGenus_eq_iff (K₂.stratum s₂)).2
      ⟨Φ.orientable_iff s₁, Φ.genus_eq s₁⟩
    have hbc : (K₁.stratum s₁).boundaryCount = (K₂.stratum s₂).boundaryCount := by
      simpa using Fintype.card_congr (Φ.boundaryEquiv s₁)
    have hblen : (K₁.extractStratumList ch₁ s₁).boundaryWords.length =
        (K₂.extractStratumList ch₂ s₂).boundaryWords.length := by simp [hbc]
    let σ : Equiv.Perm (Fin (K₁.extractStratumList ch₁ s₁).boundaryWords.length) :=
      (finCongr List.length_ofFn).trans ((ch₁.boundaryOrder s₁).trans ((Φ.boundaryEquiv s₁).trans
        ((ch₂.boundaryOrder s₂).symm.trans (finCongr (by rw [List.length_ofFn, hbc])))))
    let cOf (j : Fin (K₁.extractStratumList ch₁ s₁).boundaryWords.length) :=
      ch₁.boundaryOrder s₁ (finCongr List.length_ofFn j)
    let dir (j : Fin (K₁.extractStratumList ch₁ s₁).boundaryWords.length) : Bool :=
      (ch₁.boundaryDir s₁ (cOf j) == Φ.boundaryDir s₁ (cOf j)) ==
        ch₂.boundaryDir s₂ (Φ.boundaryEquiv s₁ (cOf j))
    refine ⟨hsg, hblen, σ, dir, ?_, fun j ↦ ?_⟩
    · intro hge
      have ho1 := (K₁.stratum s₁).signedGenus_nonneg_iff.1 hge
      rcases ch₁.orient_coherent s₁ ho1 with ⟨ε₁, hε₁⟩
      rcases Φ.orient_coherent s₁ ho1 with ⟨εΦ, hεΦ⟩
      rcases ch₂.orient_coherent s₂ ((Φ.orientable_iff s₁).1 ho1) with ⟨ε₂, hε₂⟩
      exact ⟨(ε₁ == εΦ) == ε₂, fun j ↦ by simp [dir, hε₁, hεΦ, hε₂]⟩
    · let c := cOf j
      have hw1 : (K₁.extractStratumList ch₁ s₁).boundaryWords[j] =
          ((K₁.stratum s₁).boundaryAttach c).readWord (ch₁.startArc s₁ c) (ch₁.boundaryDir s₁ c) :=
        getElem_ofFn_fin _ j
      have hw2 : (K₂.extractStratumList ch₂ s₂).boundaryWords[(σ j).1]'(hblen ▸ (σ j).2) =
          ((K₂.stratum s₂).boundaryAttach (Φ.boundaryEquiv s₁ c)).readWord
            (ch₂.startArc s₂ (Φ.boundaryEquiv s₁ c))
            (ch₂.boundaryDir s₂ (Φ.boundaryEquiv s₁ c)) := by
        rw [List.getElem_ofFn]
        have hceq : ch₂.boundaryOrder s₂
            ⟨(σ j).1, by have h := (σ j).2; simp only [List.length_ofFn] at h; omega⟩ =
            Φ.boundaryEquiv s₁ c := (ch₂.boundaryOrder s₂).apply_symm_apply _
        rw [hceq]
      rw [hw1, hw2, readWord_rel_iff_ofFn_rel]
      have hbool : ((ch₁.boundaryDir s₁ c == dir j) == ch₂.boundaryDir s₂ (Φ.boundaryEquiv s₁ c)) =
          Φ.boundaryDir s₁ c := by
        dsimp only [dir]; cases ch₁.boundaryDir s₁ c <;> cases Φ.boundaryDir s₁ c <;>
          cases ch₂.boundaryDir s₂ (Φ.boundaryEquiv s₁ c) <;> rfl
      rw [hbool]
      exact (cyclic_arcEquiv_iff_rel g _ _ _).1
        ⟨Φ.arcEquiv s₁ c, Φ.arcEquiv_cyclic s₁ c, Φ.attach_comm s₁ c⟩
  · rintro ⟨hlen, τ, hτ⟩
    have hsc : K₁.stratumCount = K₂.stratumCount := by simpa using hlen
    let sEq : Fin K₁.stratumCount ≃ Fin K₂.stratumCount :=
      ch₁.stratumOrder.symm.trans ((finCongr List.length_ofFn.symm).trans
        (τ.trans ((finCongr (by rw [List.length_ofFn, hsc])).trans ch₂.stratumOrder)))
    have hstr : ∀ i, AreStratumListsEquivalent g.toSerreGraphIso
        (K₁.extractStratumList ch₁ i) (K₂.extractStratumList ch₂ (sEq i)) := fun i ↦ by
      let idx : Fin (K₁.toSLWGraph ch₁).strata.length :=
        finCongr List.length_ofFn.symm (ch₁.stratumOrder.symm i)
      have h1 : (K₁.toSLWGraph ch₁).strata[idx] = K₁.extractStratumList ch₁ i := by
        rw [getElem_ofFn_fin]; exact congrArg _ (ch₁.stratumOrder.apply_symm_apply i)
      have h2 : (K₂.toSLWGraph ch₂).strata[(τ idx).1]'(hlen ▸ (τ idx).2) =
          K₂.extractStratumList ch₂ (sEq i) := by rw [List.getElem_ofFn]; rfl
      simpa [h1, h2] using hτ idx
    have hog := fun i ↦ ((K₁.stratum i).signedGenus_eq_iff (K₂.stratum (sEq i))).1 (hstr i).1
    have hper : ∀ i : Fin K₁.stratumCount,
        ∃ (be : Fin (K₁.stratum i).boundaryCount ≃ Fin (K₂.stratum (sEq i)).boundaryCount)
          (bdir : Fin (K₁.stratum i).boundaryCount → Bool),
          ((K₁.stratum i).cappedSurface.IsOrientable → ∃ ε : Bool, ∀ c, bdir c = ε) ∧
          ∀ c, CyclicArcIso g ((K₁.stratum i).boundaryAttach c)
            ((K₂.stratum (sEq i)).boundaryAttach (be c)) (bdir c) := fun i ↦ by
      rcases (hstr i).2 with ⟨hblen, σ, dir, hcoh, hrel⟩
      have hbc : (K₁.stratum i).boundaryCount = (K₂.stratum (sEq i)).boundaryCount := by
        simpa using hblen
      let be : Fin (K₁.stratum i).boundaryCount ≃ Fin (K₂.stratum (sEq i)).boundaryCount :=
        (ch₁.boundaryOrder i).symm.trans ((finCongr List.length_ofFn.symm).trans
          (σ.trans ((finCongr (by rw [List.length_ofFn, hbc])).trans (ch₂.boundaryOrder (sEq i)))))
      let jOf (c : Fin (K₁.stratum i).boundaryCount) :
          Fin (K₁.extractStratumList ch₁ i).boundaryWords.length :=
        finCongr List.length_ofFn.symm ((ch₁.boundaryOrder i).symm c)
      let bdir (c : Fin (K₁.stratum i).boundaryCount) : Bool :=
        (ch₁.boundaryDir i c == dir (jOf c)) == ch₂.boundaryDir (sEq i) (be c)
      refine ⟨be, bdir, ?_, fun c ↦ ?_⟩
      · intro ho1
        rcases ch₁.orient_coherent i ho1 with ⟨ε₁, hε₁⟩
        rcases hcoh ((K₁.stratum i).signedGenus_nonneg_iff.2 ho1) with ⟨εd, hεd⟩
        rcases ch₂.orient_coherent (sEq i) ((hog i).1.1 ho1) with ⟨ε₂, hε₂⟩
        exact ⟨(ε₁ == εd) == ε₂, fun c ↦ by simp [bdir, hε₁, hεd, hε₂]⟩
      · have hstep := hrel (jOf c)
        have hw1 : (K₁.extractStratumList ch₁ i).boundaryWords[jOf c] =
            ((K₁.stratum i).boundaryAttach c).readWord
              (ch₁.startArc i c) (ch₁.boundaryDir i c) := by
          rw [getElem_ofFn_fin]
          have hc : ch₁.boundaryOrder i
              ⟨(jOf c).1, by have h := (jOf c).2; simp only [List.length_ofFn] at h; exact h⟩ = c :=
            (ch₁.boundaryOrder i).apply_symm_apply c
          rw [hc]
        have hw2 : (K₂.extractStratumList ch₂ (sEq i)).boundaryWords[
            (σ (jOf c)).1]'(hblen ▸ (σ (jOf c)).2) =
            ((K₂.stratum (sEq i)).boundaryAttach (be c)).readWord
              (ch₂.startArc (sEq i) (be c)) (ch₂.boundaryDir (sEq i) (be c)) := by
          rw [List.getElem_ofFn]; rfl
        rw [hw1, hw2, readWord_rel_iff_ofFn_rel] at hstep
        exact (cyclic_arcEquiv_iff_rel g _ _ (bdir c)).2 hstep
    choose be bdir hcoh harc using hper
    exact ⟨{
      stratumEquiv := sEq, orientable_iff := fun i ↦ (hog i).1, genus_eq := fun i ↦ (hog i).2
      boundaryEquiv := be, boundaryDir := bdir, orient_coherent := hcoh
      arcEquiv := fun i c ↦ Classical.choose (harc i c)
      arcEquiv_cyclic := fun i c k ↦ (Classical.choose_spec (harc i c)).1 k
      attach_comm := fun i c k ↦ (Classical.choose_spec (harc i c)).2 k }⟩

/-- **Well-Definedness of SLW Extraction (`atids3.tex:313-317`)**: Any two extraction choices on
`K` yield equivalent SLW-graphs under `Semigraph.Iso.refl K.skeleton`. -/
theorem toSLWGraph_equivUnder_of_choices (K : CombinatorialStratifiedSet)
    (ch₁ ch₂ : SLWExtractionChoice K) :
    SLWGraph.EquivUnder (K.toSLWGraph ch₁) (K.toSLWGraph ch₂) (Semigraph.Iso.refl K.skeleton) :=
  (exists_stratifiedIsomorphism_iff_slwEquiv K K (Semigraph.Iso.refl K.skeleton) ch₁ ch₂).1
    ⟨StratifiedIsomorphism.refl K⟩
/-- Two combinatorial stratified 2D sets are isomorphic iff their extracted SLW-graphs are
isomorphic (`atids3.tex:302, 345, 351`). -/
theorem combinatorialStratifiedSet_isIsomorphic_iff_slwIsIsomorphic
    (K₁ K₂ : CombinatorialStratifiedSet)
    (ch₁ : SLWExtractionChoice K₁) (ch₂ : SLWExtractionChoice K₂) :
    K₁.IsIsomorphic K₂ ↔ (K₁.toSLWGraph ch₁).IsIsomorphic (K₂.toSLWGraph ch₂) :=
  exists_congr fun g ↦ exists_stratifiedIsomorphism_iff_slwEquiv K₁ K₂ g ch₁ ch₂

/-! #### Section 6 Remark: Every SLW-Graph Realizes a Combinatorial Stratified 2D Set
(`atids3.tex:353`) -/

/-- Canonical closed `TauCeti.SurfaceModel` realizing signed genus `n : ℤ`. -/
def surfaceModelOfSignedGenus (n : ℤ) : SurfaceModel.{0, 0, 0} :=
  if h : 0 ≤ n then SurfaceModel.orientableGenus n.toNat
  else SurfaceModel.nonorientableCrosscap (-n).toNat (by omega)
theorem isClosed_surfaceModelOfSignedGenus (n : ℤ) :
    (surfaceModelOfSignedGenus n).IsClosed := by
  unfold surfaceModelOfSignedGenus; split_ifs with h
  · exact SurfaceModel.isClosed_orientableGenus _
  · exact SurfaceModel.isClosed_nonorientableCrosscap _ _
theorem isOrientable_surfaceModelOfSignedGenus_iff (n : ℤ) :
    (surfaceModelOfSignedGenus n).IsOrientable ↔ 0 ≤ n := by
  unfold surfaceModelOfSignedGenus; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ SurfaceModel.isOrientable_orientableGenus _⟩
  · exact ⟨fun ho ↦ absurd ho (SurfaceModel.not_isOrientable_nonorientableCrosscap _ _),
      fun hle ↦ absurd hle h⟩
theorem genus_surfaceModelOfSignedGenus (n : ℤ) :
    (surfaceModelOfSignedGenus n).genus = n.natAbs := by
  have hcl := isClosed_surfaceModelOfSignedGenus n
  by_cases h : 0 ≤ n
  · have h2 := SurfaceModel.two_mul_genus_of_isOrientable hcl
      ((isOrientable_surfaceModelOfSignedGenus_iff n).2 h)
    have hχ : (surfaceModelOfSignedGenus n).eulerChar = 2 - 2 * (n.toNat : ℤ) := by
      simp [surfaceModelOfSignedGenus, h, SurfaceModel.eulerChar_orientableGenus]
    omega
  · have hno : ¬ (surfaceModelOfSignedGenus n).IsOrientable := by
      rwa [isOrientable_surfaceModelOfSignedGenus_iff]
    have hg := SurfaceModel.genus_of_not_isOrientable hcl hno
    have hχ : (surfaceModelOfSignedGenus n).eulerChar = 2 - ((-n).toNat : ℤ) := by
      simp [surfaceModelOfSignedGenus, h, SurfaceModel.eulerChar_nonorientableCrosscap]
    omega

/-- **Section 6 Remark (`atids3.tex:353`)**: Every valid `SLWGraph` canonically defines a
`CombinatorialStratifiedSet` whose 2-strata are realized by `surfaceModelOfSignedGenus`. -/
abbrev SLWGraph.toCombinatorialStratifiedSet (S : SLWGraph) : CombinatorialStratifiedSet where
  skeleton := S.skeleton
  stratumCount := S.strata.length
  stratum i :=
    { cappedSurface := surfaceModelOfSignedGenus S.strata[i].signedGenus
      isClosed_capped := isClosed_surfaceModelOfSignedGenus _
      boundaryCount := S.strata[i].boundaryWords.length
      boundaryAttach j :=
        let w := S.strata[i].boundaryWords[j]
        have hw := (isClosedDartWalk_iff _ _).1
          (S.words_closed S.strata[i] (List.getElem_mem i.2) w (List.getElem_mem j.2))
        { arcCount := w.length, arcCount_pos := List.length_pos_of_ne_nil hw.1
          attachArc := fun k ↦ w[k], attach_closed := hw.2 } }

private theorem toCombinatorialStratifiedSet_toSLWGraph_id_strata (S : SLWGraph) :
    (S.toCombinatorialStratifiedSet.toSLWGraph (SLWExtractionChoice.identity _)).strata =
      S.strata := by
  apply List.ext_getElem List.length_ofFn; intro i _ h2; rw [List.getElem_ofFn]
  have hsg : (S.toCombinatorialStratifiedSet.stratum ⟨i, h2⟩).signedGenus =
      S.strata[i].signedGenus := by
    classical
    unfold StratifiedTwoStratum.signedGenus
    rw [isOrientable_surfaceModelOfSignedGenus_iff, genus_surfaceModelOfSignedGenus]
    split_ifs with h
    · exact Int.natAbs_of_nonneg h
    · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp h)), neg_neg]; rfl
  have hbws : (List.ofFn fun j : Fin S.strata[i].boundaryWords.length ↦
      ((S.toCombinatorialStratifiedSet.stratum ⟨i, h2⟩).boundaryAttach j).readWord
        ⟨0, ((S.toCombinatorialStratifiedSet.stratum ⟨i, h2⟩).boundaryAttach j).arcCount_pos⟩
        true) = S.strata[i].boundaryWords := by
    apply List.ext_getElem List.length_ofFn; intro j _ _
    rw [List.getElem_ofFn, BoundaryCircleAttachment.readWord_true_eq_rotate]
    simp only [List.rotate_zero]
    exact List.ext_getElem List.length_ofFn fun k _ _ ↦ by rw [List.getElem_ofFn]; rfl
  have hext : ∀ {a b : StratumList S.skeleton.toSerreGraph.E},
      a.signedGenus = b.signedGenus → a.boundaryWords = b.boundaryWords → a = b := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
  exact hext hsg hbws
private theorem toCombinatorialStratifiedSet_toSLWGraph_id (S : SLWGraph) :
    S.toCombinatorialStratifiedSet.toSLWGraph (SLWExtractionChoice.identity _) = S := by
  have hst := toCombinatorialStratifiedSet_toSLWGraph_id_strata S
  rcases S with ⟨skel, strata, hcl⟩; change (⟨skel, _, _⟩ : SLWGraph) = ⟨skel, strata, hcl⟩
  congr 1
/-- Extracting the SLW-graph of `S.toCombinatorialStratifiedSet` under any choice `ch` recovers an
SLW-graph equivalent to `S` (`atids3.tex:353`). -/
theorem toCombinatorialStratifiedSet_toSLWGraph_equiv (S : SLWGraph)
    (ch : SLWExtractionChoice S.toCombinatorialStratifiedSet) :
    SLWGraph.EquivUnder (S.toCombinatorialStratifiedSet.toSLWGraph ch) S
      (Semigraph.Iso.refl S.skeleton) := by
  have hst := toCombinatorialStratifiedSet_toSLWGraph_id_strata S
  rcases toSLWGraph_equivUnder_of_choices S.toCombinatorialStratifiedSet ch
      (SLWExtractionChoice.identity _) with ⟨hlen, τ, hτ⟩
  refine ⟨hlen.trans (congrArg List.length hst), τ, fun i ↦ ?_⟩
  have h := hτ i
  have heq : (S.toCombinatorialStratifiedSet.toSLWGraph
      (SLWExtractionChoice.identity _)).strata[(τ i).1]'(hlen ▸ (τ i).2) =
      S.strata[(τ i).1]'(by rw [← hst]; exact hlen ▸ (τ i).2) := list_getElem_of_eq hst _ _
  rwa [heq] at h
theorem SLWGraph.toCombinatorialStratifiedSet_eulerChar (S : SLWGraph) :
    S.toCombinatorialStratifiedSet.eulerChar = S.eulerChar := by
  rw [S.toCombinatorialStratifiedSet.eulerChar_eq_toSLWGraph_eulerChar
    (SLWExtractionChoice.identity _), toCombinatorialStratifiedSet_toSLWGraph_id S]

end StratifiedSets

/-! ### 4. Section 6.1 Closed-Surface SLW Criterion & Bridge to `TauCeti.SurfaceModel`
(`atids3.tex:355-362`) -/

section ClosedSurfaceSLW

/-- Total appearances of darts mapping to undirected edge `e` across all boundary words of `K`. -/
noncomputable def SLWGraph.edgeMultiplicity (K : SLWGraph)
    (e : K.skeleton.toSerreGraph.GeomEdge) : ℕ := by
  classical
  exact ((K.strata.flatMap StratumList.boundaryWords).flatten.filter
    (fun d ↦ decide (K.skeleton.toSerreGraph.toGeomEdge d = e))).length
private theorem edgeMultiplicity_toGeomEdge (K : SLWGraph) (d : K.skeleton.toSerreGraph.E)
    [DecidableEq K.skeleton.toSerreGraph.E] :
    K.edgeMultiplicity (K.skeleton.toSerreGraph.toGeomEdge d) =
      ((K.strata.flatMap StratumList.boundaryWords).flatten.filter
        (fun x ↦ decide (x = d ∨ x = K.skeleton.toSerreGraph.rev d))).length := by
  classical
  unfold SLWGraph.edgeMultiplicity; congr 1; apply List.filter_congr; intro x _
  simp only [eq_comm (a := K.skeleton.toSerreGraph.toGeomEdge x),
    K.skeleton.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff]

/-- **Section 6.1 Condition 1 (`atids3.tex:359`)**: Every undirected edge appears with multiplicity
`2` across all boundary words in `K.strata`. -/
def SLWGraph.SatisfiesEdgeCriterion (K : SLWGraph) : Prop :=
  ∀ e : K.skeleton.toSerreGraph.GeomEdge, K.edgeMultiplicity e = 2
/-- Outgoing darts incident to vertex `v` in `K.skeleton.toSerreGraph`. -/
abbrev SLWGraph.OutDart (K : SLWGraph) (v : K.skeleton.toSerreGraph.V) :=
  { d : K.skeleton.toSerreGraph.E // K.skeleton.toSerreGraph.src d = v }
/-- **Corner Adjacency at a Vertex (`atids3.tex:361`)**: Two outgoing darts `d₁, d₂` at `v` are
corner-adjacent if some boundary word `w` traverses `rev d₁` followed cyclically by `d₂`, or
symmetrically `rev d₂` followed cyclically by `d₁`. -/
def SLWGraph.CornerAdjacentAtVertex (K : SLWGraph) (v : K.skeleton.toSerreGraph.V)
    (d₁ d₂ : K.OutDart v) : Prop :=
  ∃ L ∈ K.strata, ∃ w ∈ L.boundaryWords, ∃ i : Fin w.length,
    (w[i] = K.skeleton.toSerreGraph.rev d₁.1 ∧ w[finRotate w.length i] = d₂.1) ∨
    (w[i] = K.skeleton.toSerreGraph.rev d₂.1 ∧ w[finRotate w.length i] = d₁.1)
/-- **Section 6.1 Condition 2 (`atids3.tex:361`)**: Every vertex has at least one incident dart and
all outgoing darts at `v` form a single corner-adjacency equivalence class. -/
def SLWGraph.SatisfiesVertexCriterion (K : SLWGraph) : Prop :=
  ∀ v : K.skeleton.toSerreGraph.V,
    Nonempty (K.OutDart v) ∧
      ∀ d₁ d₂ : K.OutDart v, Relation.EqvGen (K.CornerAdjacentAtVertex v) d₁ d₂
/-- **Section 6.1 Closed-Surface SLW-Graph Criterion (`atids3.tex:355-362`)**. -/
def SLWGraph.IsClosedSurfaceSLW (K : SLWGraph) : Prop :=
  K.SatisfiesEdgeCriterion ∧ K.SatisfiesVertexCriterion
/-- An SLW-graph is **cellular** when every 2-stratum is a 2-disk (`signedGenus = 0`,
`boundaryWords.length = 1`). -/
def SLWGraph.IsCellular (K : SLWGraph) : Prop :=
  ∀ L ∈ K.strata, L.signedGenus = 0 ∧ L.boundaryWords.length = 1
/-- Unique boundary word of face `f` in a cellular SLW-graph. -/
@[expose] def SLWGraph.cellularFaceWord (K : SLWGraph) (hcell : K.IsCellular)
    (f : Fin K.strata.length) : List K.skeleton.toSerreGraph.E :=
  K.strata[f].boundaryWords[0]'(by
    rw [(hcell K.strata[f] (List.getElem_mem f.2)).2]; exact Nat.zero_lt_one)
/-- Underlying `TauCeti.PolygonalComplex` of a cellular SLW-graph. -/
abbrev SLWGraph.toPolygonalComplex (K : SLWGraph) (hcell : K.IsCellular) :
    PolygonalComplex where
  graph := K.skeleton.toSerreGraph
  Face := Fin K.strata.length
  sides f := (K.cellularFaceWord hcell f).length
  sides_pos f := List.length_pos_of_ne_nil ((isClosedDartWalk_iff _ _).1
    (K.words_closed K.strata[f] (List.getElem_mem f.2)
      (K.cellularFaceWord hcell f) (List.getElem_mem _))).1
  side f k := (K.cellularFaceWord hcell f)[k]
  tgt_side f k := ((isClosedDartWalk_iff _ _).1 (K.words_closed K.strata[f] (List.getElem_mem f.2)
    (K.cellularFaceWord hcell f) (List.getElem_mem _))).2 k

private theorem list_filter_length_eq_natCard {α : Type*} (w : List α) (p : α → Bool) :
    (w.filter p).length = Nat.card { i : Fin w.length // p w[i] = true } := by
  induction w with
  | nil => simp
  | cons a t ih =>
    let e : { i : Fin (a :: t).length // p (a :: t)[i] = true } ≃
        { _u : Unit // p a = true } ⊕ { j : Fin t.length // p t[j] = true } :=
      { toFun := fun ⟨i, hi⟩ ↦
          Fin.cases (fun ha ↦ Sum.inl ⟨(), ha⟩) (fun j hj ↦ Sum.inr ⟨j, hj⟩) i hi
        invFun
          | Sum.inl ⟨(), ha⟩ => ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩
          | Sum.inr ⟨j, hj⟩ => ⟨j.succ, hj⟩
        left_inv := fun ⟨i, hi⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i hi
        right_inv := fun | Sum.inl ⟨(), _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_sum, ← ih]; cases hp : p a <;> simp [hp, Nat.add_comm]

private theorem cellular_flatMap_boundaryWords (K : SLWGraph) (hcell : K.IsCellular) :
    K.strata.flatMap StratumList.boundaryWords = List.ofFn (K.cellularFaceWord hcell) := by
  suffices ∀ (ls : List (StratumList K.skeleton.toSerreGraph.E))
      (hls : ∀ L ∈ ls, L.boundaryWords.length = 1),
      ls.flatMap StratumList.boundaryWords = List.ofFn fun i : Fin ls.length ↦
        ls[i].boundaryWords[0]'(by rw [hls ls[i] (List.getElem_mem i.2)]; exact Nat.zero_lt_one)
    from this K.strata (fun L hL ↦ (hcell L hL).2)
  intro ls hls; induction ls with
  | nil => simp
  | cons L rest ih =>
    rcases L with ⟨sg, _ | ⟨x, xs⟩⟩
    · simp at hls
    · have hxs : xs = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hls _ (List.mem_cons_self ..))
      subst hxs
      rw [List.flatMap_cons, List.singleton_append,
        ih (fun M hM ↦ hls M (List.mem_cons_of_mem _ hM)), List.ofFn_succ]; rfl

/-- For a cellular SLW-graph, `PolygonalComplex.linkDegree d` equals `K.edgeMultiplicity`. -/
theorem SLWGraph.toPolygonalComplex_linkDegree (K : SLWGraph) (hcell : K.IsCellular)
    (d : K.skeleton.toSerreGraph.E) :
    (K.toPolygonalComplex hcell).linkDegree d =
      K.edgeMultiplicity (K.skeleton.toSerreGraph.toGeomEdge d) := by
  classical
  let C := K.toPolygonalComplex hcell
  rw [C.linkDegree_eq_sideCount_rev_add_sideCount d, PolygonalComplex.sideCount_def,
    PolygonalComplex.sideCount_def]
  have hsum : Nat.card { c : C.Corner // C.outgoing c = K.skeleton.toSerreGraph.rev d } +
      Nat.card { c : C.Corner // C.outgoing c = d } =
      Nat.card { c : C.Corner // K.skeleton.toSerreGraph.toGeomEdge (C.outgoing c) =
        K.skeleton.toSerreGraph.toGeomEdge d } := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun
          | Sum.inl ⟨c, hc⟩ => ⟨c, by rw [hc, K.skeleton.toSerreGraph.toGeomEdge_rev]⟩
          | Sum.inr ⟨c, hc⟩ => ⟨c, by rw [hc]⟩
        invFun := fun ⟨c, hc⟩ ↦ if h : C.outgoing c = d then Sum.inr ⟨c, h⟩
          else Sum.inl ⟨c,
            (K.skeleton.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff.1 hc.symm).resolve_left h⟩
        left_inv
          | Sum.inl ⟨c, hc⟩ => by
            have hne : C.outgoing c ≠ d := by rw [hc]; exact K.skeleton.toSerreGraph.rev_ne d
            simp [hne]
          | Sum.inr ⟨c, hc⟩ => by simp [hc]
        right_inv := fun ⟨c, _⟩ ↦ by by_cases h : C.outgoing c = d <;> simp [h] }
  rw [hsum, SLWGraph.edgeMultiplicity, cellular_flatMap_boundaryWords K hcell]
  have hflt : ∀ (n : ℕ) (ws : Fin n → List K.skeleton.toSerreGraph.E)
      (p : K.skeleton.toSerreGraph.E → Bool), ((List.ofFn ws).flatten.filter p).length =
        Nat.card { c : (f : Fin n) × Fin (ws f).length // p ((ws c.1)[c.2]) = true } := by
    intro n ws p; induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.filter_append, List.length_append,
        list_filter_length_eq_natCard, ih (fun f ↦ ws f.succ), ← Nat.card_sum]
      refine Nat.card_congr
        { toFun := fun | Sum.inl ⟨i, hi⟩ => ⟨⟨0, i⟩, hi⟩ | Sum.inr ⟨⟨f, j⟩, hj⟩ => ⟨⟨f.succ, j⟩, hj⟩
          invFun := fun ⟨⟨f, j⟩, hj⟩ ↦
            Fin.cases (fun j hj ↦ Sum.inl ⟨j, hj⟩) (fun f' j hj ↦ Sum.inr ⟨⟨f', j⟩, hj⟩) f j hj
          left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
          right_inv := fun ⟨⟨f, j⟩, hj⟩ ↦ Fin.cases (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) f j hj }
  rw [hflt K.strata.length (K.cellularFaceWord hcell)]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, by rw [C.outgoing_def] at hc; exact decide_eq_true hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, by rw [C.outgoing_def]; exact of_decide_eq_true hc⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For a cellular SLW-graph, vertex-link connectivity coincides with the Section 6.1
corner-adjacency vertex criterion (`atids3.tex:361`). -/
theorem SLWGraph.toPolygonalComplex_vertexLink_connected_iff (K : SLWGraph)
    (hcell : K.IsCellular) (v : K.skeleton.toSerreGraph.V) :
    ((K.toPolygonalComplex hcell).vertexLink v).Connected ↔
      Nonempty (K.OutDart v) ∧
        ∀ d₁ d₂ : K.OutDart v, Relation.EqvGen (K.CornerAdjacentAtVertex v) d₁ d₂ := by
  let C := K.toPolygonalComplex hcell
  rw [SerreGraph.connected_iff, SerreGraph.preconnected_iff]
  have hpath : ∀ d₁ d₂ : K.OutDart v,
      Nonempty ((C.vertexLink v).Path d₁ d₂) ↔
        Relation.EqvGen (K.CornerAdjacentAtVertex v) d₁ d₂ := fun d₁ d₂ ↦ by
    constructor
    · rintro ⟨p⟩; induction p with
      | nil => exact Relation.EqvGen.refl _
      | @cons b c p e ih =>
        refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
        rcases e with ⟨⟨⟨⟨f, j⟩, hcv⟩, dir⟩, hsrc, htgt⟩
        let w := K.cellularFaceWord hcell f; let i : Fin w.length := (finRotate w.length).symm j
        have hwrot : w[finRotate w.length i] = w[j] :=
          congrArg (fun k : Fin w.length ↦ w[k]) ((finRotate w.length).apply_symm_apply j)
        refine ⟨K.strata[f], List.getElem_mem f.2, w, List.getElem_mem _, i, ?_⟩
        cases dir with
        | true =>
          have hs : b.1 = w[j] := by
            have := (congrArg Subtype.val hsrc).symm
            rwa [PolygonalComplex.vertexLink_src_true C, C.outgoing_def] at this
          have ht : c.1 = K.skeleton.toSerreGraph.rev w[i] := by
            have := congrArg Subtype.val
              (htgt.symm.trans (C.vertexLink_tgt (v := v) (⟨⟨f, j⟩, hcv⟩, true)))
            rwa [Bool.not_true, PolygonalComplex.vertexLink_src_false C, C.incoming_def] at this
          exact Or.inr ⟨by rw [ht, K.skeleton.toSerreGraph.rev_rev], by rw [hwrot, hs]⟩
        | false =>
          have hs : b.1 = K.skeleton.toSerreGraph.rev w[i] := by
            have := (congrArg Subtype.val hsrc).symm
            rwa [PolygonalComplex.vertexLink_src_false C, C.incoming_def] at this
          have ht : c.1 = w[j] := by
            have := congrArg Subtype.val
              (htgt.symm.trans (C.vertexLink_tgt (v := v) (⟨⟨f, j⟩, hcv⟩, false)))
            rwa [Bool.not_false, PolygonalComplex.vertexLink_src_true C, C.outgoing_def] at this
          exact Or.inl ⟨by rw [hs, K.skeleton.toSerreGraph.rev_rev], by rw [hwrot, ht]⟩
    · intro h
      refine Relation.EqvGen.rec ?_ (fun _ ↦ ⟨Quiver.Path.nil⟩)
        (fun _ _ _ ⟨p⟩ ↦ ⟨p.reverse⟩) (fun _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ↦ ⟨p₁.comp p₂⟩) h
      intro a b ⟨L, hL, w, hw, i, hcase⟩
      obtain ⟨fn, hfn, rfl⟩ := List.getElem_of_mem hL; let f : Fin K.strata.length := ⟨fn, hfn⟩
      have hbw1 := (hcell K.strata[fn] (List.getElem_mem hfn)).2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hk0 : k = 0 := by omega
      subst hk0
      let j : Fin (C.sides f) := finRotate (K.cellularFaceWord hcell f).length i
      let corner : C.Corner := ⟨f, j⟩
      have hin : C.incoming corner = K.strata[fn].boundaryWords[0][i] := by
        rw [C.incoming_def]
        exact congrArg (fun idx : Fin (C.sides f) ↦ (K.cellularFaceWord hcell f)[idx])
          ((finRotate (K.cellularFaceWord hcell f).length).symm_apply_apply i)
      have hout : C.outgoing corner =
          K.strata[fn].boundaryWords[0][finRotate K.strata[fn].boundaryWords[0].length i] := by
        rw [C.outgoing_def]; rfl
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hcv : C.cornerVertex corner = v := by rw [← C.src_outgoing corner, hout, h2]; exact b.2
        rcases C.nonempty_vertexLink_path ⟨corner, hcv⟩ (a := b) (b := a)
          (by rw [hout, h2]) (by rw [hin, h1, C.graph.rev_rev]) with ⟨p⟩
        exact ⟨p.reverse⟩
      · have hcv : C.cornerVertex corner = v := by rw [← C.src_outgoing corner, hout, h2]; exact a.2
        exact C.nonempty_vertexLink_path ⟨corner, hcv⟩ (a := a) (b := b)
          (by rw [hout, h2]) (by rw [hin, h1, C.graph.rev_rev])
  exact ⟨fun ⟨hne, hpc⟩ ↦ ⟨hne, fun d₁ d₂ ↦ (hpath d₁ d₂).1 (hpc d₁ d₂)⟩,
    fun ⟨hne, heq⟩ ↦ ⟨hne, fun d₁ d₂ ↦ (hpath d₁ d₂).2 (heq d₁ d₂)⟩⟩

/-- **Section 6.1 Equivalence for Cellular SLW-Graphs (`atids3.tex:355-362`)**: A cellular
SLW-graph satisfies `IsClosedSurfaceSLW` iff its polygonal complex has surface links at every
vertex and link degree `2` on every dart. -/
theorem cellular_isClosedSurfaceSLW_iff (K : SLWGraph) (hcell : K.IsCellular) :
    K.IsClosedSurfaceSLW ↔
      (∀ v, (K.toPolygonalComplex hcell).HasSurfaceLink v) ∧
        ∀ d, (K.toPolygonalComplex hcell).linkDegree d = 2 := by
  let C := K.toPolygonalComplex hcell
  constructor
  · rintro ⟨hedge, hvert⟩
    have hdeg : ∀ d, C.linkDegree d = 2 := fun d ↦ by
      rw [K.toPolygonalComplex_linkDegree hcell d]; exact hedge _
    refine ⟨fun v ↦ ?_, hdeg⟩
    rw [PolygonalComplex.hasSurfaceLink_iff]
    exact ⟨inferInstance, (K.toPolygonalComplex_vertexLink_connected_iff hcell v).2 (hvert v),
      Or.inl fun d _ ↦ hdeg d⟩
  · rintro ⟨hlink, hdeg⟩
    refine ⟨fun e ↦ ?_, fun v ↦ (K.toPolygonalComplex_vertexLink_connected_iff hcell v).1
      ((PolygonalComplex.hasSurfaceLink_iff C v).1 (hlink v)).2.1⟩
    obtain ⟨d, rfl⟩ := K.skeleton.toSerreGraph.toGeomEdge_surjective e
    rw [← K.toPolygonalComplex_linkDegree hcell d]; exact hdeg d

/-- Bridge from a connected closed-surface cellular SLW-graph to a genuine closed
`TauCeti.SurfaceModel` (`atids3.tex:355-362`). -/
@[expose] def SLWGraph.toSurfaceModel (K : SLWGraph) (hcell : K.IsCellular)
    (hconn : K.skeleton.toSerreGraph.Connected) (hcl : K.IsClosedSurfaceSLW) :
    SurfaceModel where
  toPolygonalComplex := K.toPolygonalComplex hcell
  connected := hconn
  hasSurfaceLink := ((cellular_isClosedSurfaceSLW_iff K hcell).1 hcl).1

theorem SLWGraph.toSurfaceModel_graph (K : SLWGraph) (hcell : K.IsCellular)
    (hconn : K.skeleton.toSerreGraph.Connected) (hcl : K.IsClosedSurfaceSLW) :
    (K.toSurfaceModel hcell hconn hcl).graph = K.skeleton.toSerreGraph := rfl
theorem SLWGraph.toSurfaceModel_isClosed (K : SLWGraph) (hcell : K.IsCellular)
    (hconn : K.skeleton.toSerreGraph.Connected) (hcl : K.IsClosedSurfaceSLW) :
    (K.toSurfaceModel hcell hconn hcl).IsClosed :=
  SurfaceModel.isClosed_iff_forall_linkDegree_eq_two.2
    ((cellular_isClosedSurfaceSLW_iff K hcell).1 hcl).2
theorem SLWGraph.toSurfaceModel_eulerChar (K : SLWGraph) (hcell : K.IsCellular)
    (hconn : K.skeleton.toSerreGraph.Connected) (hcl : K.IsClosedSurfaceSLW) :
    (K.toSurfaceModel hcell hconn hcl).eulerChar = K.eulerChar := by
  rw [PolygonalComplex.eulerChar_def, SLWGraph.eulerChar_def, ← K.skeleton.toSerreGraph_eulerChar]
  have hfaces : (K.strata.map StratumList.eulerChar).sum = (K.strata.length : ℤ) := by
    have h1 : ∀ ls : List (StratumList K.skeleton.toSerreGraph.E),
        (∀ L ∈ ls, L.signedGenus = 0 ∧ L.boundaryWords.length = 1) →
        (ls.map StratumList.eulerChar).sum = (ls.length : ℤ) := fun ls hls ↦ by
      induction ls with
      | nil => simp
      | cons L rest ih =>
        rcases hls L (List.mem_cons_self ..) with ⟨hsg, hbw⟩
        have he : L.eulerChar = 1 := by simp [StratumList.eulerChar, hsg, hbw]
        simp [he, ih (fun M hM ↦ hls M (List.mem_cons_of_mem _ hM)), add_comm]
    exact h1 K.strata hcell
  rw [hfaces]
  change (Nat.card K.skeleton.toSerreGraph.V : ℤ) -
      (Nat.card K.skeleton.toSerreGraph.GeomEdge : ℤ) + (Nat.card (Fin K.strata.length) : ℤ) = _
  simp

end ClosedSurfaceSLW

/-! ### 5. Concrete Positive and Negative SLW Witnesses (`atids3.tex:355-362`) -/

section ConcreteWitnesses

private theorem eqvGen_of_two {α : Type*} {R : α → α → Prop} {a b : α}
    (hmem : ∀ x, x = a ∨ x = b) (hab : R a b) : ∀ x y, Relation.EqvGen R x y := fun x y ↦ by
  rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ hab
  · exact (Relation.EqvGen.rel _ _ hab).symm
  · exact Relation.EqvGen.refl _

/-- A 2-vertex multigraph with `m` parallel undirected edges connecting vertex `0` to vertex `1`. -/
abbrev parallelEdgesGraph (m : ℕ) : SerreGraph.{0, 0} where
  V := Fin 2; E := Fin m × Bool
  src e := if e.2 then 0 else 1; rev e := (e.1, !e.2)
  rev_rev | ⟨_, b⟩ => by cases b <;> rfl
  rev_ne | ⟨_, b⟩, h => by cases b <;> cases h

/-- **Positive Witness 1 (`S²` with 2 parallel edges)**: Two vertices joined by `e₀, e₁`, bounding
two 2-disks `[e₀⁺, e₁⁻]` and `[e₁⁺, e₀⁻]`. -/
abbrev slwSphereTwoEdges : SLWGraph.{0, 0, 0} where
  skeleton :=
    { graph := parallelEdgesGraph 2, Circle := PEmpty
      finite_vertex := inferInstance, finite_dart := inferInstance, finite_circle := inferInstance }
  strata :=
    [ { signedGenus := 0, boundaryWords := [[Sum.inl (0, true), Sum.inl (1, false)]] },
      { signedGenus := 0, boundaryWords := [[Sum.inl (1, true), Sum.inl (0, false)]] } ]
  words_closed := fun L hL w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      exact ⟨by decide, fun i ↦ by fin_cases i <;> rfl⟩
theorem slwSphereTwoEdges_isCellular : slwSphereTwoEdges.IsCellular := fun L hL ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> exact ⟨rfl, rfl⟩
theorem slwSphereTwoEdges_connected : slwSphereTwoEdges.skeleton.toSerreGraph.Connected := by
  rw [SerreGraph.connected_iff]
  refine ⟨⟨Sum.inl 0⟩, slwSphereTwoEdges.skeleton.toSerreGraph.preconnected_of_forall_nonempty_path
    (Sum.inl 0) fun | Sum.inl v => ?_ | Sum.inr c => PEmpty.elim c⟩
  fin_cases v
  · exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Path.nil.cons (slwSphereTwoEdges.skeleton.toSerreGraph.dart (Sum.inl (0, true)))⟩
theorem slwSphereTwoEdges_isClosedSurfaceSLW : slwSphereTwoEdges.IsClosedSurfaceSLW := by
  refine ⟨fun e ↦ ?_, fun | Sum.inl v => ?_ | Sum.inr c => PEmpty.elim c⟩
  · obtain ⟨d, rfl⟩ := slwSphereTwoEdges.skeleton.toSerreGraph.toGeomEdge_surjective e
    rw [edgeMultiplicity_toGeomEdge]
    rcases d with ⟨k, b⟩ | ⟨c, _⟩
    · fin_cases k <;> cases b <;> decide
    · exact PEmpty.elim c
  · fin_cases v
    · refine ⟨⟨⟨Sum.inl (0, true), rfl⟩⟩,
        eqvGen_of_two (a := ⟨Sum.inl (1, true), rfl⟩) (b := ⟨Sum.inl (0, true), rfl⟩) ?_
          ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      rintro ⟨⟨k, b⟩ | ⟨c, _⟩, hd⟩
      · fin_cases k <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hd
      · exact PEmpty.elim c
    · refine ⟨⟨⟨Sum.inl (0, false), rfl⟩⟩,
        eqvGen_of_two (a := ⟨Sum.inl (0, false), rfl⟩) (b := ⟨Sum.inl (1, false), rfl⟩) ?_
          ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., ⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      rintro ⟨⟨k, b⟩ | ⟨c, _⟩, hd⟩
      · fin_cases k <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hd
      · exact PEmpty.elim c
theorem slwSphereTwoEdges_eulerChar : slwSphereTwoEdges.eulerChar = 2 := by
  have hE : Nat.card (parallelEdgesGraph 2).GeomEdge = 2 := by
    have heq : (parallelEdgesGraph 2).GeomEdge ≃ Fin 2 :=
      { toFun := SerreGraph.GeomEdge.lift (parallelEdgesGraph 2) Prod.fst (fun _ ↦ rfl)
        invFun := fun k ↦ (parallelEdgesGraph 2).toGeomEdge (k, true)
        left_inv := fun x ↦ by
          obtain ⟨⟨k, _ | _⟩, rfl⟩ := (parallelEdgesGraph 2).toGeomEdge_surjective x
          · dsimp only; rw [SerreGraph.GeomEdge.lift_toGeomEdge]
            exact (SerreGraph.toGeomEdge_eq_toGeomEdge_iff _).2 (Or.inr rfl)
          · dsimp only; rw [SerreGraph.GeomEdge.lift_toGeomEdge]
        right_inv := fun k ↦ SerreGraph.GeomEdge.lift_toGeomEdge (parallelEdgesGraph 2)
          Prod.fst (fun _ ↦ rfl) (k, true) }
    rw [Nat.card_congr heq]; simp
  rw [SLWGraph.eulerChar_def, Semigraph.eulerChar_def, hE]; simp [StratumList.eulerChar]
theorem slwSphereTwoEdges_surfaceModel_isSphere :
    let S := slwSphereTwoEdges.toSurfaceModel slwSphereTwoEdges_isCellular
      slwSphereTwoEdges_connected slwSphereTwoEdges_isClosedSurfaceSLW
    S.IsClosed ∧ S.eulerChar = 2 ∧ S.IsOrientable ∧ S.genus = 0 := by
  let S := slwSphereTwoEdges.toSurfaceModel slwSphereTwoEdges_isCellular
    slwSphereTwoEdges_connected slwSphereTwoEdges_isClosedSurfaceSLW
  have hcl := slwSphereTwoEdges.toSurfaceModel_isClosed slwSphereTwoEdges_isCellular
    slwSphereTwoEdges_connected slwSphereTwoEdges_isClosedSurfaceSLW
  have hχ : S.eulerChar = 2 :=
    (slwSphereTwoEdges.toSurfaceModel_eulerChar _ _ _).trans slwSphereTwoEdges_eulerChar
  have ho := SurfaceModel.isOrientable_of_eulerChar_eq_two S hcl hχ
  have h2 := SurfaceModel.two_mul_genus_of_isOrientable hcl ho
  rw [hχ] at h2; exact ⟨hcl, hχ, ho, by omega⟩

/-- **Positive Witness 2 (`S²` cut along a standalone equator circle)**: Empty multigraph plus one
standalone circle `PUnit`, bounding two 2-disks `[c⁺]` and `[c⁻]`. -/
abbrev slwSphereStandaloneCircle : SLWGraph.{0, 0, 0} where
  skeleton :=
    { graph := { V := PEmpty, E := PEmpty, src := PEmpty.elim, rev := PEmpty.elim
                 rev_rev := fun x ↦ PEmpty.elim x, rev_ne := fun x ↦ PEmpty.elim x }
      Circle := PUnit
      finite_vertex := inferInstance, finite_dart := inferInstance, finite_circle := inferInstance }
  strata :=
    [ { signedGenus := 0, boundaryWords := [[Sum.inr (PUnit.unit, true)]] },
      { signedGenus := 0, boundaryWords := [[Sum.inr (PUnit.unit, false)]] } ]
  words_closed := fun L hL w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      exact ⟨by decide, fun i ↦ by fin_cases i; rfl⟩
theorem slwSphereStandaloneCircle_isClosedSurfaceSLW :
    slwSphereStandaloneCircle.IsClosedSurfaceSLW := by
  refine ⟨fun e ↦ ?_, fun | Sum.inl e => PEmpty.elim e | Sum.inr ⟨⟩ => ?_⟩
  · obtain ⟨d, rfl⟩ := slwSphereStandaloneCircle.skeleton.toSerreGraph.toGeomEdge_surjective e
    rw [edgeMultiplicity_toGeomEdge]
    rcases d with e | ⟨⟨⟩, b⟩
    · exact PEmpty.elim e
    · cases b <;> decide
  · refine ⟨⟨⟨Sum.inr (PUnit.unit, true), rfl⟩⟩,
      eqvGen_of_two (a := ⟨Sum.inr (PUnit.unit, false), rfl⟩)
        (b := ⟨Sum.inr (PUnit.unit, true), rfl⟩) ?_
        ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., ⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    rintro ⟨e | ⟨⟨⟩, _ | _⟩, _⟩
    · exact PEmpty.elim e
    · exact Or.inl rfl
    · exact Or.inr rfl
theorem slwSphereStandaloneCircle_eulerChar : slwSphereStandaloneCircle.eulerChar = 2 := by
  have _ : IsEmpty slwSphereStandaloneCircle.skeleton.graph.GeomEdge :=
    ⟨fun x ↦ PEmpty.elim (slwSphereStandaloneCircle.skeleton.graph.toGeomEdge_surjective x).choose⟩
  rw [SLWGraph.eulerChar_def, Semigraph.eulerChar_def, Nat.card_of_isEmpty]
  simp [StratumList.eulerChar]

/-- **Negative Witness (Pinch-Point Bouquet of Two Planes, `atids3.tex:361`)**:
Four parallel edges `e₀, e₁, e₂, e₃` between vertices `0, 1` with three 2-disk faces
`[e₀⁺, e₁⁻, e₃⁺, e₂⁻]`, `[e₁⁺, e₃⁻]`, `[e₂⁺, e₀⁻]`. Satisfies `SatisfiesEdgeCriterion` while
splitting vertex `0` into two disjoint sheets `{e₀⁺, e₂⁺}` and `{e₁⁺, e₃⁺}`, so
`¬ IsClosedSurfaceSLW`. -/
abbrev slwPinchBouquet : SLWGraph.{0, 0, 0} where
  skeleton :=
    { graph := parallelEdgesGraph 4, Circle := PEmpty
      finite_vertex := inferInstance, finite_dart := inferInstance, finite_circle := inferInstance }
  strata :=
    [ { signedGenus := 0
        boundaryWords :=
          [[Sum.inl (0, true), Sum.inl (1, false), Sum.inl (3, true), Sum.inl (2, false)]] },
      { signedGenus := 0, boundaryWords := [[Sum.inl (1, true), Sum.inl (3, false)]] },
      { signedGenus := 0, boundaryWords := [[Sum.inl (2, true), Sum.inl (0, false)]] } ]
  words_closed := fun L hL w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      exact ⟨by decide, fun i ↦ by fin_cases i <;> rfl⟩
theorem slwPinchBouquet_satisfiesEdgeCriterion : slwPinchBouquet.SatisfiesEdgeCriterion := by
  intro e
  obtain ⟨d, rfl⟩ := slwPinchBouquet.skeleton.toSerreGraph.toGeomEdge_surjective e
  rw [edgeMultiplicity_toGeomEdge]
  rcases d with ⟨k, b⟩ | ⟨c, _⟩
  · fin_cases k <;> cases b <;> decide
  · exact PEmpty.elim c
theorem slwPinchBouquet_not_isClosedSurfaceSLW : ¬ slwPinchBouquet.IsClosedSurfaceSLW := by
  intro hcl
  have hrel := (hcl.2 (Sum.inl 0)).2 ⟨Sum.inl (0, true), rfl⟩ ⟨Sum.inl (1, true), rfl⟩
  let inSheet0 : slwPinchBouquet.OutDart (Sum.inl 0) → Prop := fun d ↦
    d.1 = Sum.inl (0, true) ∨ d.1 = Sum.inl (2, true)
  have hinv : ∀ a b : slwPinchBouquet.OutDart (Sum.inl 0),
      slwPinchBouquet.CornerAdjacentAtVertex (Sum.inl 0) a b → (inSheet0 a ↔ inSheet0 b) := by
    intro a b ⟨L, hL, w, hw, i, hcase⟩
    have hrev : ∀ (x : slwPinchBouquet.OutDart (Sum.inl 0)) y,
        y = slwPinchBouquet.skeleton.toSerreGraph.rev x.1 →
        x.1 = slwPinchBouquet.skeleton.toSerreGraph.rev y := fun x y hy ↦ by
      rw [hy, slwPinchBouquet.skeleton.toSerreGraph.rev_rev]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      fin_cases i <;> rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals first
        | (have ha1 := hrev a _ h1; have hb1 := h2.symm
           simp only [inSheet0, ha1, hb1, Semigraph.toSerreGraph]; decide)
        | (have hb1 := hrev b _ h1; have ha1 := h2.symm
           simp only [inSheet0, ha1, hb1, Semigraph.toSerreGraph]; decide)
  have hpres : ∀ a b, Relation.EqvGen (slwPinchBouquet.CornerAdjacentAtVertex (Sum.inl 0)) a b →
      (inSheet0 a ↔ inSheet0 b) := fun a b h ↦
    Relation.EqvGen.rec hinv (fun _ ↦ Iff.rfl) (fun _ _ _ h ↦ h.symm)
      (fun _ _ _ _ _ h1 h2 ↦ h1.trans h2) h
  rcases (hpres _ _ hrel).1 (Or.inl rfl) with h | h <;> cases h

end ConcreteWitnesses

end Papers.arxiv_2502_09958
