module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Combinatorics.MatrixTree.Laplacian
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Serre Graphs, Branched Covers, Euler Characteristic, and the Laplacian Operator

Formalizes §3.1–§3.3 of Gambheera and Vallières (`arXiv:2508.07373v1`) on `TauCeti.SerreGraph`:
vertex valency, orientations, branched covers and their degree, the cellular chain complex
`0 → C₁(Y) → C₀(Y) → 0`, the Euler characteristic `χ(Y)` and the Baker–Norine Riemann–Hurwitz
formula, the valency, adjacency, and Laplacian operators and matrices, the spanning-tree cofactor
theorem for multigraphs with loops, and the short exact sequence for the Laplacian on a finite
connected graph.

## Main declarations

- `Papers.arxiv_2508_07373.outgoingDarts`, `Papers.arxiv_2508_07373.valency`: outgoing dart
  finsets `𝐄_{Y,w}` and vertex valency `val_Y(w) = |𝐄_{Y,w}|`.
- `Papers.arxiv_2508_07373.exists_isOrientation`,
  `Papers.arxiv_2508_07373.isOrientationGeomEdgeEquiv`,
  `Papers.arxiv_2508_07373.isOrientationDartEquiv`: existence of orientations and bijections
  `O ≃ E_Y` and `O ⊕ O ≃ 𝐄_Y`.
- `Papers.arxiv_2508_07373.BranchedCover`, `Papers.arxiv_2508_07373.BranchedCover.degree`:
  branched covers `f : Y → X` of Serre graphs with positive ramification indices `m_w` and
  degree `[Y : X] = ∑_{w ∈ f⁻¹(v)} m_w`.
- `Papers.arxiv_2508_07373.Chain0`, `Papers.arxiv_2508_07373.Chain1`,
  `Papers.arxiv_2508_07373.boundaryMap`, `Papers.arxiv_2508_07373.eulerChar`: cellular chains,
  boundary map `∂ : C₁(Y) → C₀(Y)`, and Euler characteristic `χ(Y)`.
- `Papers.arxiv_2508_07373.eul_form`, `Papers.arxiv_2508_07373.riemann_hurwitz`: combinatorial
  Euler-characteristic formula `χ(Y) = |V_Y| - |E_Y|` and Baker–Norine Riemann–Hurwitz formula.
- `Papers.arxiv_2508_07373.valencyOp`, `Papers.arxiv_2508_07373.adjOp`,
  `Papers.arxiv_2508_07373.laplacianOp`, `Papers.arxiv_2508_07373.PrincipalDivisors`:
  operators `𝓓`, `𝓐`, `𝓛 = 𝓓 - 𝓐` on `C₀(Y)` and principal divisors `Pr(Y) = 𝓛(C₀(Y))`.
- `Papers.arxiv_2508_07373.degMatrix`, `Papers.arxiv_2508_07373.adjMatrix`,
  `Papers.arxiv_2508_07373.laplacianMatrix`, `Papers.arxiv_2508_07373.spanningTreeCount`,
  `Papers.arxiv_2508_07373.adjugate_laplacianMatrix_eq_spanningTreeCount`: degree, adjacency,
  and Laplacian matrices, spanning-tree count `κ(Y)`, and Kirchhoff's cofactor identity.
- `Papers.arxiv_2508_07373.ses_laplacian`, `Papers.arxiv_2508_07373.det_laplacianOp_eq_zero`:
  short exact sequence `0 → K ∑_{w ∈ V_Y} w → C₀(Y) → Pr(Y) → 0` and singularity `det(𝓛) = 0`.

## Source correspondence

- §3.1: `outgoingDarts`, `valency`, `exists_isOrientation`,
  `BranchedCover`, `BranchedCover.fiber_sum_eq`, `BranchedCover.degree`,
  `BranchedCover.sum_fiber_ramIdx_eq_degree`, `BranchedCover.degree_pos`.
- §3.2:
  - Equation `(3.1)`: `Chain0`, `Chain1`, `boundaryMap`.
  - Definition 3.1: `eulerCharField`, `eulerChar`.
  - Proposition 3.2: `eulerCharField_eq`, `eul_form`.
  - Theorem 3.3: `riemann_hurwitz_field`, `riemann_hurwitz` (proved
    for any branched cover `f : Y → X` of finite Serre graphs with `X` connected, together with
    `BranchedCover.degree_pos` when `Y` is also connected).
- §3.3:
  - Valency, adjacency, and Laplacian operators/matrices: `valencyOp`, `adjOp`, `laplacianOp`,
    `degMatrix`, `adjMatrix`, `laplacianMatrix`, `PrincipalDivisors`.
  - Equation `(3.2)`: `ker_laplacianOp_eq_span`, `ses_laplacian`.
  - Equation `(3.3)`: `det_laplacianMatrix_eq_zero`,
    `det_laplacianOp_eq_zero`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2508_07373
open TauCeti TauCeti.SerreGraph

/-! ### §3.1 Basic Definitions, Orientations, and Branched Covers -/

/-- The finite set `𝐄_{Y,w}` of darts of `Y` with origin `w`. -/
def outgoingDarts (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (w : Y.V) : Finset Y.E :=
  Finset.univ.filter fun e ↦ Y.src e = w

@[simp] theorem mem_outgoingDarts (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (w : Y.V) (e : Y.E) : e ∈ outgoingDarts Y w ↔ Y.src e = w :=
  Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

/-- The valency `val_Y(w) = |𝐄_{Y,w}|` of a vertex `w` in a Serre graph `Y`. -/
noncomputable def valency (Y : SerreGraph) (w : Y.V) : ℕ := Nat.card {e : Y.E // Y.src e = w}

/-- Unfolding equation for `valency`. -/
theorem valency_def (Y : SerreGraph) (w : Y.V) :
    valency Y w = Nat.card {e : Y.E // Y.src e = w} := by rfl

@[simp] theorem valency_eq_card_outgoingDarts (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (w : Y.V) : valency Y w = (outgoingDarts Y w).card := by
  rw [valency_def, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype (outgoingDarts Y w) (mem_outgoingDarts Y w)

/-- Dart reversal identifies darts of `Y` with terminus `w` and darts of `Y` with origin `w`. -/
def incomingEquivOutgoing (Y : SerreGraph) (w : Y.V) :
    {e : Y.E // Y.tgt e = w} ≃ {e : Y.E // Y.src e = w} where
  toFun e := ⟨Y.rev e.1, by rw [Y.src_rev, e.2]⟩
  invFun e := ⟨Y.rev e.1, by rw [Y.tgt_rev, e.2]⟩
  left_inv e := Subtype.ext (Y.rev_rev e.1)
  right_inv e := Subtype.ext (Y.rev_rev e.1)

/-- The sum of vertex valencies over a finite Serre graph `Y` equals the dart count `|𝐄_Y|`. -/
theorem sum_valency_eq_card_darts (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] :
    ∑ w : Y.V, valency Y w = Fintype.card Y.E := by
  classical
  simp_rw [valency_eq_card_outgoingDarts, outgoingDarts]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := Y.src) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm

/-- Every Serre graph admits an orientation choosing one dart from each reverse pair. -/
theorem exists_isOrientation (Y : SerreGraph) : ∃ O : Set Y.E, Y.IsOrientation O := by
  let s : Y.GeomEdge → Y.E := Function.surjInv Y.toGeomEdge_surjective
  have hs : ∀ g, Y.toGeomEdge (s g) = g := Function.surjInv_eq Y.toGeomEdge_surjective
  refine ⟨Set.range s, (Y.isOrientation_iff _).mpr fun e ↦ ⟨?_, fun hnot ↦ ?_⟩⟩
  · rintro ⟨g, rfl⟩ ⟨g', hg'⟩
    have hgg : g' = g := by rw [← hs g', hg', Y.toGeomEdge_rev, hs g]
    exact Y.rev_ne (s g) (hg'.symm.trans (congrArg s hgg))
  · rcases (Y.toGeomEdge_eq_toGeomEdge_iff).mp (hs (Y.toGeomEdge e)) with heq | hrev
    · exact ⟨Y.toGeomEdge e, heq.symm⟩
    · exact absurd ⟨Y.toGeomEdge e, by conv_rhs => rw [hrev, Y.rev_rev]⟩ hnot

/-- An orientation of `Y` is in bijection with its geometric edges. -/
noncomputable def isOrientationGeomEdgeEquiv (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) : O ≃ Y.GeomEdge :=
  Equiv.ofBijective (fun x : O ↦ Y.toGeomEdge x.1) ⟨fun x y hxy ↦ by
    rcases (Y.toGeomEdge_eq_toGeomEdge_iff).mp hxy with h | h
    · exact Subtype.ext h.symm
    · exact absurd (h ▸ y.2) (IsOrientation.rev_notMem_of_mem Y hO x.1 x.2), fun g ↦ by
    obtain ⟨e, rfl⟩ := Y.toGeomEdge_surjective g
    by_cases he : e ∈ O
    · exact ⟨⟨e, he⟩, rfl⟩
    · exact ⟨⟨Y.rev e, (IsOrientation.mem_rev_iff Y hO e).mpr he⟩, Y.toGeomEdge_rev e⟩⟩

/-- Any orientation `O` of `Y` partitions `Y.E` into `O` and `Y.rev '' O`. -/
noncomputable def isOrientationDartEquiv (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) : O ⊕ O ≃ Y.E where
  toFun := Sum.elim Subtype.val (fun x : O ↦ Y.rev x.1)
  invFun e := by
    classical
    exact if he : e ∈ O then Sum.inl ⟨e, he⟩
      else Sum.inr ⟨Y.rev e, (IsOrientation.mem_rev_iff Y hO e).mpr he⟩
  left_inv := by
    rintro (⟨e, he⟩ | ⟨e, he⟩)
    · simp [he]
    · by_cases h : Y.rev e ∈ O
      · exact absurd h (IsOrientation.rev_notMem_of_mem Y hO e he)
      · simp [h, Y.rev_rev]
  right_inv e := by by_cases he : e ∈ O <;> simp [he, Y.rev_rev]

@[simp] theorem isOrientationDartEquiv_inl (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) (x : O) : isOrientationDartEquiv Y hO (Sum.inl x) = x.1 := by
  simp [isOrientationDartEquiv]

@[simp] theorem isOrientationDartEquiv_inr (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) (x : O) :
    isOrientationDartEquiv Y hO (Sum.inr x) = Y.rev x.1 := by
  simp [isOrientationDartEquiv]

/-- Every orientation of `Y` has the same `Nat.card` as `Y.GeomEdge`. -/
theorem card_isOrientation_eq_card_geomEdge (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) : Nat.card O = Nat.card Y.GeomEdge :=
  Nat.card_congr (isOrientationGeomEdgeEquiv Y hO)

/-- For a Serre graph `Y` with finitely many darts, `2 |E_Y| = |𝐄_Y|`. -/
theorem two_mul_card_geomEdge (Y : SerreGraph) [Fintype Y.E] :
    2 * Nat.card Y.GeomEdge = Fintype.card Y.E := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation Y
  rw [← card_isOrientation_eq_card_geomEdge Y hO, Nat.card_eq_fintype_card]
  simpa [Fintype.card_sum, two_mul] using Fintype.card_congr (isOrientationDartEquiv Y hO)

/-- A branched cover `f : Y → X` of Serre graphs with positive ramification indices `m_w`. -/
structure BranchedCover (Y X : SerreGraph) extends Y.Hom X where
  /-- The ramification index `m_w` at a vertex `w ∈ V_Y`. -/
  ramIdx : Y.V → ℕ
  /-- Every vertex `w ∈ V_Y` has positive ramification index `0 < m_w`. -/
  ramIdx_pos : ∀ w : Y.V, 0 < ramIdx w
  /-- For each vertex `w ∈ V_Y` and dart `s ∈ 𝐄_{X,f(w)}`, precisely `m_w` darts in `𝐄_{Y,w}`
  map to `s`. -/
  card_dart_fiber : ∀ (w : Y.V) (s : X.E), X.src s = toHom.mapV w →
    Nat.card {e : Y.E // Y.src e = w ∧ toHom.mapE e = s} = ramIdx w

namespace BranchedCover

/-- For any dart `s ∈ 𝐄_X`, the number of darts in `Y` above `s` equals the sum of `m_w` over
vertices `w` above `o(s)`. -/
theorem card_mapE_fiber_eq_fiber_sum {Y X : SerreGraph} [Finite Y.V] [Finite Y.E]
    (f : BranchedCover Y X) (s : X.E) :
    Nat.card {e : Y.E // f.mapE e = s} =
      (Set.toFinite {w : Y.V | f.mapV w = X.src s}).toFinset.sum f.ramIdx := by
  classical
  let _ := Fintype.ofFinite Y.V; let _ := Fintype.ofFinite Y.E
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun e : Y.E ↦ f.mapE e = s)
      (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)]
  have hsub : ∀ e ∈ Finset.univ.filter (fun e : Y.E ↦ f.mapE e = s),
      Y.src e ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = X.src s) := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← f.map_src, (Finset.mem_filter.mp he).2]⟩
  rw [Finset.card_eq_sum_card_fiberwise hsub, show (Set.toFinite {w : Y.V |
      f.mapV w = X.src s}).toFinset = Finset.univ.filter (fun w ↦ f.mapV w = X.src s) by
    ext w; simp]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← f.card_dart_fiber w s (Finset.mem_filter.mp hw).2.symm, Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ fun e ↦ by simp [and_comm]).symm

/-- Over a connected base graph `X`, the fiber sum `∑_{w ∈ f⁻¹(v)} m_w` is independent of
`v ∈ V_X`. -/
theorem fiber_sum_eq {Y X : SerreGraph} [Finite Y.V] [Finite Y.E] (f : BranchedCover Y X)
    (hX : X.Connected) (v₁ v₂ : X.V) :
    (Set.toFinite {w : Y.V | f.mapV w = v₁}).toFinset.sum f.ramIdx =
      (Set.toFinite {w : Y.V | f.mapV w = v₂}).toFinset.sum f.ramIdx := by
  obtain ⟨p⟩ := X.preconnected_iff.mp (X.connected_iff.mp hX).2 v₁ v₂
  induction p with
  | nil => rfl
  | @cons b c p s ih =>
    have hsrc := f.card_mapE_fiber_eq_fiber_sum s.1
    have htgt := f.card_mapE_fiber_eq_fiber_sum (X.rev s.1)
    rw [X.src_rev, s.2.2] at htgt; rw [s.2.1] at hsrc
    exact ih.trans (hsrc.symm.trans ((Nat.card_congr
      ⟨fun e ↦ ⟨Y.rev e.1, by rw [f.map_rev, e.2]⟩,
        fun e ↦ ⟨Y.rev e.1, by rw [f.map_rev, e.2, X.rev_rev]⟩,
        fun e ↦ Subtype.ext (Y.rev_rev e.1),
        fun e ↦ Subtype.ext (Y.rev_rev e.1)⟩).trans htgt))

/-- The degree `[Y : X] = ∑_{w ∈ f⁻¹(v)} m_w` of a branched cover `f : Y → X` of finite Serre
graphs (defined as `0` if `V_X` is empty). -/
noncomputable def degree {Y X : SerreGraph} [Finite Y.V] (f : BranchedCover Y X) : ℕ := by
  classical
  exact if h : Nonempty X.V then
    (Set.toFinite {w : Y.V | f.mapV w = @Classical.arbitrary X.V h}).toFinset.sum f.ramIdx
  else 0

/-- Over a connected base graph `X`, `∑_{w ∈ f⁻¹(v)} m_w = [Y : X]` for every `v ∈ V_X`. -/
theorem sum_fiber_ramIdx_eq_degree {Y X : SerreGraph} [Finite Y.V] [Finite Y.E]
    (f : BranchedCover Y X) (hX : X.Connected) (v : X.V) :
    (Set.toFinite {w : Y.V | f.mapV w = v}).toFinset.sum f.ramIdx = f.degree := by
  have hne : Nonempty X.V := (X.connected_iff.mp hX).1
  simp only [degree, hne, ↓reduceDIte]
  exact f.fiber_sum_eq hX v (@Classical.arbitrary X.V hne)

/-- Finset filter form of `∑_{w ∈ f⁻¹(v)} m_w = [Y : X]` over a connected base graph `X`. -/
theorem sum_filter_ramIdx_eq_degree {Y X : SerreGraph} [Fintype Y.V] [Finite Y.E]
    [DecidableEq X.V] (f : BranchedCover Y X) (hX : X.Connected) (v : X.V) :
    (∑ w ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = v), f.ramIdx w) = f.degree := by
  rw [← f.sum_fiber_ramIdx_eq_degree hX v]
  congr 1; ext w; simp

/-- Summing ramification indices over all `w ∈ V_Y` yields `[Y : X] · |V_X|`. -/
theorem sum_ramIdx_eq_degree_mul_card {Y X : SerreGraph} [Fintype Y.V] [Finite Y.E]
    [Fintype X.V] (f : BranchedCover Y X) (hX : X.Connected) :
    (∑ w : Y.V, f.ramIdx w) = f.degree * Fintype.card X.V := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f.mapV) (f := f.ramIdx) (s := Finset.univ)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  simp_rw [f.sum_filter_ramIdx_eq_degree hX, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- A branched cover `f : Y → X` from a nonempty finite graph `Y` to a connected graph `X` has
positive degree `0 < [Y : X]`. -/
theorem degree_pos_of_nonempty {Y X : SerreGraph} [Finite Y.V] [Finite Y.E] [Nonempty Y.V]
    (f : BranchedCover Y X) (hX : X.Connected) : 0 < f.degree := by
  obtain ⟨w₀⟩ := ‹Nonempty Y.V›
  rw [← f.sum_fiber_ramIdx_eq_degree hX (f.mapV w₀)]
  exact lt_of_lt_of_le (f.ramIdx_pos w₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp))

/-- A branched cover `f : Y → X` of finite connected graphs has positive degree `0 < [Y : X]`. -/
theorem degree_pos {Y X : SerreGraph} [Finite Y.V] [Finite Y.E] (f : BranchedCover Y X)
    (hY : Y.Connected) (hX : X.Connected) : 0 < f.degree := by
  have : Nonempty Y.V := (Y.connected_iff.mp hY).1
  exact f.degree_pos_of_nonempty hX

/-- Every branched cover `f : Y → X` from a nonempty finite graph `Y` to a connected graph `X`
is surjective on vertices. -/
theorem mapV_surjective {Y X : SerreGraph} [Finite Y.V] [Finite Y.E] [Nonempty Y.V]
    (f : BranchedCover Y X) (hX : X.Connected) : Function.Surjective f.mapV := by
  intro v
  have hpos : 0 < (Set.toFinite {w : Y.V | f.mapV w = v}).toFinset.sum f.ramIdx := by
    rw [f.sum_fiber_ramIdx_eq_degree hX v]; exact f.degree_pos_of_nonempty hX
  obtain ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨w, (Set.Finite.mem_toFinset _).mp hw⟩

/-- At every vertex `w ∈ V_Y`, `val_Y(w) = m_w · val_X(f(w))`. -/
theorem valency_eq_ramIdx_mul {Y X : SerreGraph} [Finite Y.E] [Finite X.E]
    (f : BranchedCover Y X) (w : Y.V) :
    valency Y w = f.ramIdx w * valency X (f.mapV w) := by
  classical
  let _ := Fintype.ofFinite Y.E; let _ := Fintype.ofFinite X.E
  rw [valency_eq_card_outgoingDarts, valency_eq_card_outgoingDarts, outgoingDarts, outgoingDarts,
    Finset.card_eq_sum_card_fiberwise (f := f.mapE)
      (t := Finset.univ.filter fun s : X.E ↦ X.src s = f.mapV w) fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [f.map_src, (Finset.mem_filter.mp he).2]⟩]
  have hc : ∀ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = f.mapV w),
      ((Finset.univ.filter fun e : Y.E ↦ Y.src e = w).filter fun e ↦ f.mapE e = s).card =
        f.ramIdx w := fun s hs ↦ by
    rw [Finset.filter_filter, ← f.card_dart_fiber w s (Finset.mem_filter.mp hs).2,
      Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ fun e ↦ by simp).symm
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Over a connected base graph `X`, `|𝐄_Y| = [Y : X] · |𝐄_X|`. -/
theorem card_darts_eq_degree_mul {Y X : SerreGraph} [Finite Y.V] [Fintype Y.E]
    [Fintype X.E] (f : BranchedCover Y X) (hX : X.Connected) :
    Fintype.card Y.E = f.degree * Fintype.card X.E := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f.mapE) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  have hs : ∀ s : X.E, (Finset.univ.filter fun e : Y.E ↦ f.mapE e = s).card = f.degree :=
    fun s ↦ by
      rw [← Fintype.card_of_subtype (Finset.univ.filter fun e : Y.E ↦ f.mapE e = s)
        (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩),
        ← Nat.card_eq_fintype_card, f.card_mapE_fiber_eq_fiber_sum s,
        f.sum_fiber_ramIdx_eq_degree hX]
  simp_rw [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Over a connected base graph `X`, `|E_Y| = [Y : X] · |E_X|`. -/
theorem card_geomEdge_eq_degree_mul {Y X : SerreGraph} [Finite Y.V] [Finite Y.E]
    [Finite X.E] (f : BranchedCover Y X) (hX : X.Connected) :
    Nat.card Y.GeomEdge = f.degree * Nat.card X.GeomEdge := by
  classical
  let _ := Fintype.ofFinite Y.E; let _ := Fintype.ofFinite X.E
  have h := f.card_darts_eq_degree_mul hX
  rw [← two_mul_card_geomEdge Y, ← two_mul_card_geomEdge X, mul_left_comm f.degree 2] at h
  omega

end BranchedCover

/-! ### §3.2 Cellular Chain Complex, Euler Characteristic, and Riemann–Hurwitz -/

/-- The `0`-chain module `C₀(Y) = K V_Y` of formal `K`-linear combinations of vertices of `Y`. -/
abbrev Chain0 (K : Type*) [CommRing K] (Y : SerreGraph) : Type _ := Y.V →₀ K

/-- The complex `0`-chain space `C₀(Y) = ℂ V_Y` of a Serre graph `Y`. -/
abbrev Chain0C (Y : SerreGraph) : Type _ := Chain0 ℂ Y

/-- The free `K`-module `K 𝐄_Y` on the directed edges (darts) of `Y`. -/
abbrev DartSpace (K : Type*) [CommRing K] (Y : SerreGraph) : Type _ := Y.E →₀ K

/-- The complex vector space `ℂ 𝐄_Y` spanned by the directed edges of `Y`. -/
abbrev DartSpaceC (Y : SerreGraph) : Type _ := DartSpace ℂ Y

/-- The reversal submodule `W = span_K {ε + ε̄ : ε ∈ 𝐄_Y} ≤ K 𝐄_Y`. -/
noncomputable def reversalSubmodule (K : Type*) [CommRing K] (Y : SerreGraph) :
    Submodule K (DartSpace K Y) :=
  Submodule.span K (Set.range fun e : Y.E ↦ Finsupp.single e (1 : K) + Finsupp.single (Y.rev e) 1)

/-- The complex reversal subspace `W = span_ℂ {ε + ε̄ : ε ∈ 𝐄_Y} ≤ ℂ 𝐄_Y`. -/
noncomputable abbrev reversalSubmoduleC (Y : SerreGraph) : Submodule ℂ (DartSpaceC Y) :=
  reversalSubmodule ℂ Y

/-- The `1`-chain module `C₁(Y) = K 𝐄_Y / W` of a Serre graph `Y` over `K`. -/
abbrev Chain1 (K : Type*) [CommRing K] (Y : SerreGraph) : Type _ :=
  DartSpace K Y ⧸ reversalSubmodule K Y

/-- The complex `1`-chain space `C₁(Y) = ℂ 𝐄_Y / W` of a Serre graph `Y`. -/
abbrev Chain1C (Y : SerreGraph) : Type _ := Chain1 ℂ Y

/-- Unquotiented boundary map `∂ : K 𝐄_Y →ₗ[K] C₀(Y)` sending `ε ↦ t(ε) - o(ε)`. -/
noncomputable def boundaryDart (K : Type*) [CommRing K] (Y : SerreGraph) :
    DartSpace K Y →ₗ[K] Chain0 K Y :=
  Finsupp.linearCombination K fun e ↦ Finsupp.single (Y.tgt e) (1 : K) - Finsupp.single (Y.src e) 1

@[simp] theorem boundaryDart_single (K : Type*) [CommRing K] (Y : SerreGraph) (e : Y.E) :
    boundaryDart K Y (Finsupp.single e 1) =
      Finsupp.single (Y.tgt e) 1 - Finsupp.single (Y.src e) 1 := by simp [boundaryDart]

/-- Every reversal sum `ε + ε̄` lies in the kernel of `boundaryDart`. -/
theorem reversalSubmodule_le_ker_boundaryDart (K : Type*) [CommRing K] (Y : SerreGraph) :
    reversalSubmodule K Y ≤ LinearMap.ker (boundaryDart K Y) := by
  rw [reversalSubmodule, Submodule.span_le]
  rintro _ ⟨e, rfl⟩; simp [LinearMap.mem_ker, map_add, sub_add_sub_cancel]

/-- The cellular boundary map `∂ : C₁(Y) →ₗ[K] C₀(Y)` induced on `K 𝐄_Y / W`. -/
noncomputable def boundaryMap (K : Type*) [CommRing K] (Y : SerreGraph) :
    Chain1 K Y →ₗ[K] Chain0 K Y :=
  Submodule.liftQ _ (boundaryDart K Y) (reversalSubmodule_le_ker_boundaryDart K Y)

@[simp] theorem boundaryMap_mk (K : Type*) [CommRing K] (Y : SerreGraph) (x : DartSpace K Y) :
    boundaryMap K Y (Submodule.Quotient.mk x) = boundaryDart K Y x := by
  rw [boundaryMap, Submodule.liftQ_apply]

/-- The complex cellular boundary map `∂ : C₁(Y) →ₗ[ℂ] C₀(Y)`. -/
noncomputable abbrev boundaryMapC (Y : SerreGraph) : Chain1C Y →ₗ[ℂ] Chain0C Y := boundaryMap ℂ Y

/-- Given an orientation `O` of `Y`, `Chain1 K Y` is `K`-linearly isomorphic to `O →₀ K`. -/
noncomputable def chain1EquivOrientation (K : Type*) [CommRing K] (Y : SerreGraph) {O : Set Y.E}
    (hO : Y.IsOrientation O) : Chain1 K Y ≃ₗ[K] (O →₀ K) := by
  classical
  let pf : Y.E → (O →₀ K) := fun e ↦ if he : e ∈ O then Finsupp.single ⟨e, he⟩ 1
    else -Finsupp.single ⟨Y.rev e, (IsOrientation.mem_rev_iff Y hO e).mpr he⟩ 1
  have hpf_pos : ∀ {e : Y.E} (he : e ∈ O), pf e = Finsupp.single ⟨e, he⟩ 1 :=
    fun he ↦ by dsimp only [pf]; split_ifs; rfl
  have hpf_neg : ∀ {e : Y.E} (he : e ∉ O),
      pf e = -Finsupp.single ⟨Y.rev e, (IsOrientation.mem_rev_iff Y hO e).mpr he⟩ 1 :=
    fun he ↦ by dsimp only [pf]; split_ifs; rfl
  have hker : reversalSubmodule K Y ≤ LinearMap.ker (Finsupp.linearCombination K pf) := by
    rw [reversalSubmodule, Submodule.span_le]; rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul]
    by_cases he : e ∈ O
    · rw [hpf_pos he, hpf_neg (IsOrientation.rev_notMem_of_mem Y hO e he)]; simp
    · rw [hpf_neg he, hpf_pos ((IsOrientation.mem_rev_iff Y hO e).mpr he)]; simp
  let desc : Chain1 K Y →ₗ[K] (O →₀ K) := Submodule.liftQ _ (Finsupp.linearCombination K pf) hker
  let sec : (O →₀ K) →ₗ[K] Chain1 K Y :=
    Finsupp.linearCombination K fun x : O ↦ Submodule.Quotient.mk (Finsupp.single x.1 (1 : K))
  have h1 : (sec.comp desc).comp (reversalSubmodule K Y).mkQ = (reversalSubmodule K Y).mkQ := by
    refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply, desc,
      Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
    by_cases he : e ∈ O
    · rw [hpf_pos he]; simp [sec]
    · rw [hpf_neg he]; simp only [map_neg, sec, Finsupp.linearCombination_single, one_smul]
      exact eq_of_sub_eq_zero (by
        rw [neg_sub_left, ← Submodule.Quotient.mk_add, neg_eq_zero, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨Y.rev e, by dsimp; rw [Y.rev_rev, add_comm]⟩)
  have h2 : desc.comp sec = LinearMap.id := Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_comp,
      desc, sec, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
    exact hpf_pos x.2)
  exact LinearEquiv.ofLinearMap desc sec h2
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q (DFunLike.congr_fun h1))

/-- The Euler characteristic `χ_K(Y) = dim_K C₀(Y) - dim_K C₁(Y)` of `Y` over a field `K`. -/
noncomputable def eulerCharField (K : Type*) [Field K] (Y : SerreGraph) : ℤ :=
  (Module.finrank K (Chain0 K Y) : ℤ) - (Module.finrank K (Chain1 K Y) : ℤ)

/-- Unfolding equation for `eulerCharField`. -/
theorem eulerCharField_def (K : Type*) [Field K] (Y : SerreGraph) :
    eulerCharField K Y =
      (Module.finrank K (Chain0 K Y) : ℤ) - (Module.finrank K (Chain1 K Y) : ℤ) := by rfl

/-- The Euler characteristic `χ(Y) = dim_ℂ C₀(Y) - dim_ℂ C₁(Y)` of a Serre graph `Y`. -/
noncomputable def eulerChar (Y : SerreGraph) : ℤ :=
  eulerCharField ℂ Y

/-- Unfolding equation for `eulerChar`. -/
theorem eulerChar_def (Y : SerreGraph) :
    eulerChar Y = eulerCharField ℂ Y := by rfl

/-- Over any field `K`, `dim_K C₀(Y) = |V_Y|`. -/
theorem finrank_chain0 (K : Type*) [Field K] (Y : SerreGraph) [Fintype Y.V] :
    Module.finrank K (Chain0 K Y) = Fintype.card Y.V :=
  Module.finrank_eq_card_basis (Finsupp.basisSingleOne (ι := Y.V) (R := K))

/-- Over any field `K`, `dim_K C₁(Y) = |E_Y|`. -/
theorem finrank_chain1 (K : Type*) [Field K] (Y : SerreGraph) [Finite Y.E] :
    Module.finrank K (Chain1 K Y) = Nat.card Y.GeomEdge := by
  classical
  let _ := Fintype.ofFinite Y.E; obtain ⟨O, hO⟩ := exists_isOrientation Y
  rw [(chain1EquivOrientation K Y hO).finrank_eq,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (ι := O) (R := K)),
    ← Nat.card_eq_fintype_card, card_isOrientation_eq_card_geomEdge Y hO]

/-- Over any field `K`, `χ_K(Y) = |V_Y| - |E_Y|`. -/
theorem eulerCharField_eq (K : Type*) [Field K] (Y : SerreGraph) [Fintype Y.V] [Finite Y.E] :
    eulerCharField K Y = (Fintype.card Y.V : ℤ) - (Nat.card Y.GeomEdge : ℤ) := by
  rw [eulerCharField, finrank_chain0, finrank_chain1]

/-- Combinatorial formula `χ(Y) = |V_Y| - |E_Y|` for the Euler characteristic of a finite graph. -/
theorem eul_form (Y : SerreGraph) [Fintype Y.V] [Finite Y.E] :
    eulerChar Y = (Fintype.card Y.V : ℤ) - (Nat.card Y.GeomEdge : ℤ) := eulerCharField_eq ℂ Y

/-- Baker–Norine Riemann–Hurwitz formula over any field `K` for a branched cover `f : Y → X` of
finite Serre graphs with `X` connected:
`χ_K(Y) = [Y : X] · χ_K(X) - ∑_{w ∈ V_Y} (m_w - 1)`. -/
theorem riemann_hurwitz_field (K : Type*) [Field K] {Y X : SerreGraph}
    [Fintype Y.V] [Finite Y.E] [Finite X.V] [Finite X.E]
    (f : BranchedCover Y X) (hX : X.Connected) :
    eulerCharField K Y =
      (f.degree : ℤ) * eulerCharField K X - ∑ w : Y.V, ((f.ramIdx w : ℤ) - 1) := by
  classical
  let _ := Fintype.ofFinite X.V
  have hram : (∑ w : Y.V, ((f.ramIdx w : ℤ) - 1)) =
      (f.degree : ℤ) * (Fintype.card X.V : ℤ) - (Fintype.card Y.V : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.cast_sum,
      f.sum_ramIdx_eq_degree_mul_card hX, Nat.cast_mul]
  rw [eulerCharField_eq, eulerCharField_eq, f.card_geomEdge_eq_degree_mul hX, Nat.cast_mul, hram]
  ring

/-- Baker–Norine Riemann–Hurwitz formula for a branched cover `f : Y → X` of finite Serre graphs
with `X` connected: `χ(Y) = [Y : X] · χ(X) - ∑_{w ∈ V_Y} (m_w - 1)`. -/
theorem riemann_hurwitz {Y X : SerreGraph} [Fintype Y.V] [Finite Y.E] [Finite X.V] [Finite X.E]
    (f : BranchedCover Y X) (hX : X.Connected) :
    eulerChar Y = (f.degree : ℤ) * eulerChar X - ∑ w : Y.V, ((f.ramIdx w : ℤ) - 1) :=
  riemann_hurwitz_field ℂ f hX

/-! ### §3.3 Valency, Adjacency, and Laplacian Operators and Matrices -/

/-- The valency operator `𝓓 : C₀(Y) →ₗ[K] C₀(Y)` sending `w ↦ val_Y(w) · w`. -/
noncomputable def valencyOp (K : Type*) [CommRing K] (Y : SerreGraph) :
    Chain0 K Y →ₗ[K] Chain0 K Y :=
  Finsupp.linearCombination K fun w : Y.V ↦ (valency Y w : K) • Finsupp.single w 1

@[simp] theorem valencyOp_single (K : Type*) [CommRing K] (Y : SerreGraph) (w : Y.V) :
    valencyOp K Y (Finsupp.single w 1) = (valency Y w : K) • Finsupp.single w 1 := by
  simp [valencyOp]

/-- The complex valency operator `𝓓 : C₀(Y) →ₗ[ℂ] C₀(Y)`. -/
noncomputable abbrev valencyOpC (Y : SerreGraph) : Chain0C Y →ₗ[ℂ] Chain0C Y := valencyOp ℂ Y

/-- The adjacency operator `𝓐 : C₀(Y) →ₗ[K] C₀(Y)` sending `w ↦ ∑_{ε ∈ 𝐄_{Y,w}} t(ε)`. -/
noncomputable def adjOp (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Chain0 K Y →ₗ[K] Chain0 K Y :=
  Finsupp.linearCombination K fun w : Y.V ↦
    (Set.toFinite {e : Y.E | Y.src e = w}).toFinset.sum fun e ↦ Finsupp.single (Y.tgt e) (1 : K)

/-- Action of `adjOp` on a basis vertex `w` of a locally finite Serre graph `Y`. -/
theorem adjOp_single (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] (w : Y.V) :
    adjOp K Y (Finsupp.single w 1) = (Set.toFinite {e : Y.E | Y.src e = w}).toFinset.sum
      fun e ↦ Finsupp.single (Y.tgt e) (1 : K) := by simp [adjOp]

@[simp] theorem adjOp_single_outgoingDarts (K : Type*) [CommRing K] (Y : SerreGraph)
    [Fintype Y.E] [DecidableEq Y.V] (w : Y.V) :
    adjOp K Y (Finsupp.single w 1) =
      ∑ e ∈ outgoingDarts Y w, Finsupp.single (Y.tgt e) (1 : K) := by
  rw [adjOp_single]; congr 1; ext e; simp [outgoingDarts]

/-- The complex adjacency operator `𝓐 : C₀(Y) →ₗ[ℂ] C₀(Y)`. -/
noncomputable abbrev adjOpC (Y : SerreGraph) [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] :
    Chain0C Y →ₗ[ℂ] Chain0C Y := adjOp ℂ Y

/-- The combinatorial Laplacian operator `𝓛 = 𝓓 - 𝓐 : C₀(Y) →ₗ[K] C₀(Y)`. -/
noncomputable def laplacianOp (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Chain0 K Y →ₗ[K] Chain0 K Y :=
  valencyOp K Y - adjOp K Y

/-- Unfolding equation `𝓛 = 𝓓 - 𝓐` for `laplacianOp`. -/
theorem laplacianOp_def (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] :
    laplacianOp K Y = valencyOp K Y - adjOp K Y := by rfl

/-- Pointwise evaluation of `laplacianOp` as `valencyOp - adjOp`. -/
theorem laplacianOp_apply (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] (x : Chain0 K Y) :
    laplacianOp K Y x = valencyOp K Y x - adjOp K Y x := by rfl

/-- The complex combinatorial Laplacian operator `𝓛 = 𝓓 - 𝓐 : C₀(Y) →ₗ[ℂ] C₀(Y)`. -/
noncomputable abbrev laplacianOpC (Y : SerreGraph) [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] :
    Chain0C Y →ₗ[ℂ] Chain0C Y := laplacianOp ℂ Y

/-- The submodule `Pr(Y) = 𝓛(C₀(Y))` of principal divisors with coefficients in `K`. -/
noncomputable def PrincipalDivisors (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Submodule K (Chain0 K Y) :=
  LinearMap.range (laplacianOp K Y)

/-- Unfolding equation for `PrincipalDivisors`. -/
theorem principalDivisors_def (K : Type*) [CommRing K] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] :
    PrincipalDivisors K Y = LinearMap.range (laplacianOp K Y) := by rfl

/-- The complex subspace `Pr(Y) = 𝓛(C₀(Y))` of principal divisors. -/
noncomputable abbrev PrincipalDivisorsC (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Submodule ℂ (Chain0C Y) :=
  PrincipalDivisors ℂ Y

/-- The degree matrix `D` of `Y` over `R`, diagonal with `(D)_{w,w} = val_Y(w)`. -/
noncomputable def degMatrix (Y : SerreGraph) [DecidableEq Y.V] (R : Type*) [CommRing R] :
    Matrix Y.V Y.V R := Matrix.diagonal fun w ↦ (valency Y w : R)

/-- Unfolding equation for `degMatrix`. -/
theorem degMatrix_def (Y : SerreGraph) [DecidableEq Y.V] (R : Type*) [CommRing R] :
    degMatrix Y R = Matrix.diagonal fun w ↦ (valency Y w : R) := by rfl

@[simp] theorem degMatrix_apply_eq (Y : SerreGraph) [DecidableEq Y.V] (R : Type*) [CommRing R]
    (w : Y.V) : degMatrix Y R w w = (valency Y w : R) := by
  exact Matrix.diagonal_apply_eq _ w

@[simp] theorem degMatrix_apply_ne (Y : SerreGraph) [DecidableEq Y.V] (R : Type*) [CommRing R]
    {v w : Y.V} (h : v ≠ w) : degMatrix Y R v w = 0 := by
  exact Matrix.diagonal_apply_ne _ h

/-- The adjacency matrix `A` over `R`, with `(A)_{v,w} = |{ε ∈ 𝐄_Y : o(ε) = w ∧ t(ε) = v}|`. -/
def adjMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (R : Type*) [CommRing R] :
    Matrix Y.V Y.V R :=
  Matrix.of fun v w ↦ ((Finset.univ.filter fun e : Y.E ↦ Y.src e = w ∧ Y.tgt e = v).card : R)

/-- Unfolding equation for `adjMatrix`. -/
theorem adjMatrix_def (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (R : Type*) [CommRing R] :
    adjMatrix Y R = Matrix.of fun v w ↦
      ((Finset.univ.filter fun e : Y.E ↦ Y.src e = w ∧ Y.tgt e = v).card : R) := by rfl

@[simp] theorem adjMatrix_apply (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (R : Type*)
    [CommRing R] (v w : Y.V) :
    adjMatrix Y R v w =
      ((Finset.univ.filter fun e : Y.E ↦ Y.src e = w ∧ Y.tgt e = v).card : R) := by rfl

/-- The Laplacian matrix `L = D - A` of `Y` over `R`. -/
noncomputable def laplacianMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (R : Type*) [CommRing R] : Matrix Y.V Y.V R := degMatrix Y R - adjMatrix Y R

/-- Unfolding equation `L = D - A` for `laplacianMatrix`. -/
theorem laplacianMatrix_def (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (R : Type*) [CommRing R] : laplacianMatrix Y R = degMatrix Y R - adjMatrix Y R := by rfl

/-- Entrywise formula for `laplacianMatrix`. -/
theorem laplacianMatrix_apply (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (R : Type*) [CommRing R] (v w : Y.V) :
    laplacianMatrix Y R v w = degMatrix Y R v w - adjMatrix Y R v w := by rfl

/-- The adjacency matrix of a Serre graph `Y` is symmetric. -/
theorem isSymm_adjMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    (R : Type*) [CommRing R] : (adjMatrix Y R).IsSymm := by
  ext v w; simp only [Matrix.transpose_apply, adjMatrix_apply]; congr 1
  refine Finset.card_bij (fun e _ ↦ Y.rev e) ?_ (fun _ _ _ _ h ↦ Y.rev_injective h) ?_ <;>
    (intro e he; obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp he)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht, hs]⟩
  · exact ⟨Y.rev e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht, hs]⟩, Y.rev_rev e⟩

/-- The matrix of `valencyOp K Y` in the standard vertex basis is `degMatrix Y K`. -/
theorem toMatrix_valencyOp (K : Type*) [CommRing K] (Y : SerreGraph) [Fintype Y.V]
    [DecidableEq Y.V] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (valencyOp K Y) =
      degMatrix Y K := by
  ext v w; by_cases h : v = w <;> simp [LinearMap.toMatrix_apply, h]

/-- The matrix of `adjOp K Y` in the standard vertex basis is `adjMatrix Y K`. -/
theorem toMatrix_adjOp (K : Type*) [CommRing K] (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (adjOp K Y) =
      adjMatrix Y K := by
  ext v w
  rw [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, Finsupp.basisSingleOne_repr,
    LinearEquiv.refl_apply, adjOp_single_outgoingDarts,
    ← Finsupp.lapply_apply (R := K) v, map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.single_apply, adjMatrix_apply, outgoingDarts]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The matrix of `laplacianOp K Y` in the standard vertex basis is `laplacianMatrix Y K`. -/
theorem toMatrix_laplacianOp (K : Type*) [CommRing K] (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (laplacianOp K Y) =
      laplacianMatrix Y K := by
  rw [laplacianOp, map_sub, toMatrix_valencyOp, toMatrix_adjOp, laplacianMatrix]

/-- Applying any ring homomorphism entrywise to `degMatrix Y R` yields `degMatrix Y S`. -/
theorem map_degMatrix (Y : SerreGraph) [DecidableEq Y.V] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : (degMatrix Y R).map φ = degMatrix Y S := by
  ext v w; by_cases h : v = w <;> simp [h]

/-- Applying any ring homomorphism entrywise to `adjMatrix Y R` yields `adjMatrix Y S`. -/
theorem map_adjMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) : (adjMatrix Y R).map φ = adjMatrix Y S := by
  ext v w; simp

/-- Applying any ring homomorphism entrywise to `laplacianMatrix Y R` gives
`laplacianMatrix Y S`. -/
theorem map_laplacianMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) :
    (laplacianMatrix Y R).map φ = laplacianMatrix Y S := by
  ext v w; by_cases h : v = w <;> simp [laplacianMatrix_apply, h]

/-- The number `κ(Y)` of spanning trees of a Serre graph `Y`. -/
noncomputable def spanningTreeCount (Y : SerreGraph) : ℕ :=
  Nat.card Y.SpanningTree

/-- Unfolding equation for `spanningTreeCount`. -/
theorem spanningTreeCount_def (Y : SerreGraph) :
    spanningTreeCount Y = Nat.card Y.SpanningTree := by rfl

/-- A Serre graph with finitely many darts has finitely many spanning trees. -/
scoped instance instFiniteSerreSpanningTree (Y : SerreGraph) [Finite Y.E] : Finite Y.SpanningTree :=
  Finite.of_injective (fun T : Y.SpanningTree ↦ T.darts) fun _ _ h ↦ SpanningTree.ext h

/-- Two paths between the same endpoints in a Serre graph `Y` with identical dart lists coincide. -/
theorem path_ext_of_darts (Y : SerreGraph) {a b : Y.V} {p q : Y.Path a b}
    (h : Path.darts Y p = Path.darts Y q) : p = q := by
  induction p with
  | nil => cases q with | nil => rfl | cons _ _ => simp at h
  | cons p e ih => cases q with
    | nil => simp at h
    | cons q f =>
      rw [Path.darts_cons, Path.darts_cons] at h; obtain ⟨hpq, hef⟩ := List.append_inj' h rfl
      have hef' : e.1 = f.1 := List.singleton_injective hef
      have hsrc := e.2.1.symm.trans ((congrArg Y.src hef').trans f.2.1); subst hsrc
      exact congrArg₂ Quiver.Path.cons (ih hpq) (Subtype.ext hef')

private def underlyingSimpleGraph (Y : SerreGraph) : SimpleGraph Y.V where
  Adj u v := u ≠ v ∧ ∃ e : Y.E, Y.src e = u ∧ Y.tgt e = v
  symm := ⟨fun _ _ ⟨hne, e, hs, ht⟩ ↦ ⟨hne.symm, Y.rev e, by simp [ht], by simp [hs]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def edgeMultWeight (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (R : Type*)
    [CommRing R] (u v : Y.V) : R := if u = v then 0 else adjMatrix Y R u v

private lemma edgeMultWeight_symm (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] (R : Type*)
    [CommRing R] (u v : Y.V) : edgeMultWeight Y R u v = edgeMultWeight Y R v u := by
  by_cases h : u = v; · subst h; rfl
  simpa [edgeMultWeight, h, Ne.symm h] using congrFun (congrFun (isSymm_adjMatrix Y R).eq v) u

private lemma laplacianMatrix_eq_weightedLapMatrix (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] (R : Type*) [CommRing R] : laplacianMatrix Y R =
      (underlyingSimpleGraph Y).weightedLapMatrix (edgeMultWeight Y R) := by
  classical
  ext u v; by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.weightedLapMatrix_apply_same, laplacianMatrix_apply, degMatrix_apply_eq,
      valency_eq_card_outgoingDarts, outgoingDarts,
      Finset.card_eq_sum_card_fiberwise (f := Y.tgt) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      Nat.cast_add, Nat.cast_sum, adjMatrix_apply, Finset.filter_filter,
      add_sub_cancel_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      show (if (underlyingSimpleGraph Y).Adj u u then edgeMultWeight Y R u u else 0) = 0 by simp,
      zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hku := Finset.ne_of_mem_erase hk
    rw [Finset.filter_filter]
    split_ifs with hadj
    · simp [edgeMultWeight, hku]
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ he ↦
        hadj ⟨hku, Y.rev e, by simp [he.2], by simp [he.1]⟩), Nat.cast_zero]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv, laplacianMatrix_apply,
      degMatrix_apply_ne _ _ huv, zero_sub]
    split_ifs with hadj
    · simp [edgeMultWeight, huv]
    · rw [adjMatrix_apply, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun e _ he ↦ hadj ⟨huv, Y.rev e, by simp [he.2], by simp [he.1]⟩), Nat.cast_zero, neg_zero]

section SpanningTreeBijection
variable (Y : SerreGraph)

private noncomputable def walkToSerrePath {S : Set Y.E} {H : SimpleGraph Y.V}
    (hex : ∀ ⦃u v : Y.V⦄, H.Adj u v → ∃ d ∈ S, Y.src d = u ∧ Y.tgt d = v) :
    ∀ {a b : Y.V}, H.Walk a b → Y.Path a b
  | _, _, .nil => .nil
  | _, _, .cons hadj w =>
    let hd := (hex hadj).choose_spec
    ((Y.dart (hex hadj).choose).toPath.cast hd.2.1 hd.2.2).comp (walkToSerrePath hex w)

private lemma map_darts_walkToSerrePath {S : Set Y.E} {H : SimpleGraph Y.V}
    (hex : ∀ ⦃u v : Y.V⦄, H.Adj u v → ∃ d ∈ S, Y.src d = u ∧ Y.tgt d = v)
    {a b : Y.V} (w : H.Walk a b) : (∀ d ∈ Path.darts Y (walkToSerrePath Y hex w), d ∈ S) ∧
      (Path.darts Y (walkToSerrePath Y hex w)).map (fun d ↦ s(Y.src d, Y.tgt d)) = w.edges := by
  induction w with
  | nil => simp [walkToSerrePath]
  | cons hadj w ih =>
    have hd := (hex hadj).choose_spec
    simp only [walkToSerrePath, Path.darts_comp, Path.darts_cast, Path.darts_toPath, dart_val,
      List.singleton_append, List.mem_cons, List.map_cons, SimpleGraph.Walk.edges_cons, hd.2.1,
      hd.2.2, ih.2, and_true]
    rintro d (rfl | h); exacts [hd.1, ih.1 d h]

private lemma isChain_rev_of_map_nodup :
    ∀ l : List Y.E, (l.map fun d ↦ s(Y.src d, Y.tgt d)).Nodup →
      l.IsChain fun d₁ d₂ ↦ d₂ ≠ Y.rev d₁
  | [], _ | [_], _ => by simp
  | d₁ :: d₂ :: t, hnd => List.isChain_cons_cons.mpr ⟨fun hrev ↦ (List.nodup_cons.mp hnd).1
      (List.mem_cons.mpr (.inl (by dsimp; rw [hrev, Y.src_rev, Y.tgt_rev, Sym2.eq_swap]))),
      isChain_rev_of_map_nodup (d₂ :: t) (List.nodup_cons.mp hnd).2⟩

private def serrePathToRevWalk {S : Set Y.E} {H : SimpleGraph Y.V}
    (hadjS : ∀ d ∈ S, H.Adj (Y.src d) (Y.tgt d)) {a : Y.V} :
    ∀ {b : Y.V}, (p : Y.Path a b) → (∀ d ∈ Path.darts Y p, d ∈ S) → H.Walk b a
  | _, .nil, _ => .nil
  | _, .cons p e, hpS => .cons (e.2.1 ▸ e.2.2 ▸ hadjS e.1 (hpS e.1 (by simp))).symm
      (serrePathToRevWalk hadjS p fun d hd ↦
        hpS d (by rw [Path.darts_cons]; exact List.mem_append_left _ hd))

private lemma edges_serrePathToRevWalk_isChain {S : Set Y.E} (hS : ∀ d ∈ S, Y.rev d ∈ S)
    {H : SimpleGraph Y.V} (hadjS : ∀ d ∈ S, H.Adj (Y.src d) (Y.tgt d))
    (huniq : ∀ ⦃u v : Y.V⦄ {d₁ d₂ : Y.E}, d₁ ∈ S → d₂ ∈ S →
      Y.src d₁ = u → Y.tgt d₁ = v → Y.src d₂ = u → Y.tgt d₂ = v → d₁ = d₂)
    {a b : Y.V} (p : Y.Path a b) (hp : Path.IsReduced Y p) (hpS : ∀ d ∈ Path.darts Y p, d ∈ S) :
    List.IsChain (· ≠ ·) (serrePathToRevWalk Y hadjS p hpS).edges := by
  induction p with
  | nil => simp [serrePathToRevWalk]
  | @cons b c p f ih => cases p with
    | nil => simp [serrePathToRevWalk]
    | @cons x _ q e =>
      obtain ⟨hpe, hfe⟩ := (Path.isReduced_cons_cons Y q e f).mp hp
      have hpS' : ∀ d ∈ Path.darts Y (q.cons e), d ∈ S :=
        fun d hd ↦ hpS d (by rw [Path.darts_cons]; exact List.mem_append_left _ hd)
      have hrec := ih hpe hpS'; rw [serrePathToRevWalk, SimpleGraph.Walk.edges_cons]
      have hstep : (serrePathToRevWalk Y hadjS (q.cons e) hpS').edges =
          s(b, x) :: (serrePathToRevWalk Y hadjS q fun d hd ↦
            hpS' d (by rw [Path.darts_cons]; exact List.mem_append_left _ hd)).edges := rfl
      rw [hstep] at hrec ⊢; refine List.isChain_cons_cons.mpr ⟨fun hsym ↦ ?_, hrec⟩
      have hfS := hpS f.1 (by simp); have heS := hpS e.1 (by simp)
      have hbc : c ≠ b := (f.2.1 ▸ f.2.2 ▸ hadjS f.1 hfS).ne.symm
      have hcx : c = x := (Sym2.eq_iff.mp hsym).elim (fun h ↦ absurd h.1 hbc) And.left
      subst hcx
      exact hfe (huniq hfS (hS e.1 heS) f.2.1 f.2.2 (by simp [e.2.2]) (by simp [e.2.1]))

private lemma dart_unique_in_spanningTree (T : Y.SpanningTree) {d₁ d₂ : Y.E}
    (hd₁ : d₁ ∈ T.darts) (hd₂ : d₂ ∈ T.darts)
    (hs : Y.src d₁ = Y.src d₂) (ht : Y.tgt d₁ = Y.tgt d₂) : d₁ = d₂ := by
  simpa using congrArg (Path.darts Y) (T.eq_of_isReduced (Path.isReduced_toPath Y _)
    (by simp) (by simpa using hd₁) (by simpa using hd₂) :
      (Y.dart d₁).toPath = (Y.dart d₂).toPath.cast hs.symm ht.symm)

private abbrev DartLiftChoice [Fintype Y.V] (F : (underlyingSimpleGraph Y).SpanningTree) : Type _ :=
  ∀ e₀ : F.toSimpleGraph.edgeFinsetClassical,
    {d : Y.E // Y.src d = e₀.1.out.2 ∧ Y.tgt d = e₀.1.out.1}

private def choiceDartSet [Fintype Y.V] (F : (underlyingSimpleGraph Y).SpanningTree)
    (ch : DartLiftChoice Y F) : Set Y.E :=
  {d | ∃ e₀ : F.toSimpleGraph.edgeFinsetClassical, d = (ch e₀).1 ∨ d = Y.rev (ch e₀).1}

private lemma choiceDartSet_adj_iff [Fintype Y.V] (F : (underlyingSimpleGraph Y).SpanningTree)
    (ch : DartLiftChoice Y F) (u v : Y.V) :
    F.toSimpleGraph.Adj u v ↔ ∃ d ∈ choiceDartSet Y F ch, Y.src d = u ∧ Y.tgt d = v := by
  refine ⟨fun huv ↦ ?_, ?_⟩
  · let e₀ : F.toSimpleGraph.edgeFinsetClassical :=
      ⟨s(u, v), (SimpleGraph.mem_edgeFinsetClassical _ _).mpr huv⟩
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e₀.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Y.rev (ch e₀).1, ⟨e₀, Or.inr rfl⟩, by rw [Y.src_rev, (ch e₀).2.2, h1],
        by rw [Y.tgt_rev, (ch e₀).2.1, h2]⟩
    · exact ⟨(ch e₀).1, ⟨e₀, Or.inl rfl⟩, by rw [(ch e₀).2.1, h2], by rw [(ch e₀).2.2, h1]⟩
  · rintro ⟨_, ⟨e₀, rfl | rfl⟩, rfl, rfl⟩ <;>
      have hm := (SimpleGraph.mem_edgeFinsetClassical _ _).mp e₀.2 <;>
      rw [← Sym2.mk_fst_out_snd_out e₀.1, SimpleGraph.mem_edgeSet] at hm
    · rw [(ch e₀).2.1, (ch e₀).2.2]; exact hm.symm
    · rw [Y.src_rev, Y.tgt_rev, (ch e₀).2.1, (ch e₀).2.2]; exact hm

private noncomputable def simpleToSpanningTree [Fintype Y.V]
    (x : Σ F : (underlyingSimpleGraph Y).SpanningTree, DartLiftChoice Y F) : Y.SpanningTree := by
  rcases x with ⟨F, ch⟩; let S := choiceDartSet Y F ch
  have hS : ∀ d ∈ S, Y.rev d ∈ S := by
    rintro _ ⟨e₀, rfl | rfl⟩; exacts [⟨e₀, Or.inr rfl⟩, ⟨e₀, Or.inl (Y.rev_rev _)⟩]
  have hadjS : ∀ d ∈ S, F.toSimpleGraph.Adj (Y.src d) (Y.tgt d) := fun d hd ↦
    (choiceDartSet_adj_iff Y F ch _ _).mpr ⟨d, hd, rfl, rfl⟩
  have hex : ∀ ⦃u v : Y.V⦄, F.toSimpleGraph.Adj u v → ∃ d ∈ S, Y.src d = u ∧ Y.tgt d = v :=
    fun _ _ huv ↦ (choiceDartSet_adj_iff Y F ch _ _).mp huv
  have huniq : ∀ ⦃u v : Y.V⦄ {d₁ d₂ : Y.E}, d₁ ∈ S → d₂ ∈ S →
      Y.src d₁ = u → Y.tgt d₁ = v → Y.src d₂ = u → Y.tgt d₂ = v → d₁ = d₂ := by
    intro u v d₁ d₂ ⟨e₁, h1⟩ ⟨e₂, h2⟩ hs₁ ht₁ hs₂ ht₂
    have huv : u ≠ v := (hs₁ ▸ ht₁ ▸ hadjS d₁ ⟨e₁, h1⟩).ne
    have hsym_of : ∀ {d : Y.E} {e₀ : F.toSimpleGraph.edgeFinsetClassical},
        (d = (ch e₀).1 ∨ d = Y.rev (ch e₀).1) → s(Y.src d, Y.tgt d) = e₀.1 := by
      rintro d e₀ (rfl | rfl)
      · rw [(ch e₀).2.1, (ch e₀).2.2, Sym2.eq_swap]; exact Sym2.mk_fst_out_snd_out e₀.1
      · rw [Y.src_rev, Y.tgt_rev, (ch e₀).2.2, (ch e₀).2.1]; exact Sym2.mk_fst_out_snd_out e₀.1
    have he₁₂ : e₁ = e₂ := Subtype.ext (by rw [← hsym_of h1, ← hsym_of h2, hs₁, ht₁, hs₂, ht₂])
    subst he₁₂; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · exact absurd (hs₂.symm.trans ((Y.src_rev _).trans ht₁)) huv
    · exact absurd (hs₁.symm.trans ((Y.src_rev _).trans ht₂)) huv
    · rfl
  refine ⟨S, hS, (isTree_iff _).mpr ⟨(connected_iff _).mpr ⟨F.nonempty,
    (Y.preconnected_restrict_iff S hS).mpr fun a b ↦ let ⟨w⟩ := F.isTree.connected a b
      ⟨walkToSerrePath Y hex w, (map_darts_walkToSerrePath Y hex w).1⟩⟩,
    (Y.isAcyclic_restrict_iff S hS).mpr fun u p hp hpS ↦ ?_⟩⟩
  have hpath : (serrePathToRevWalk Y hadjS p hpS).IsPath :=
    (F.isTree.isAcyclic.isPath_iff_isChain _).mpr
      (edges_serrePathToRevWalk_isChain Y hS hadjS huniq p hp hpS)
  cases p with
  | nil => rfl
  | cons q e =>
    have hnd := hpath.support_nodup
    simp only [serrePathToRevWalk, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd (SimpleGraph.Walk.end_mem_support _) hnd.1

private noncomputable def serreSpanningTreeEquiv [Fintype Y.V] :
    (Σ F : (underlyingSimpleGraph Y).SpanningTree, DartLiftChoice Y F) ≃ Y.SpanningTree :=
  Equiv.ofBijective (simpleToSpanningTree Y) ⟨by
    rintro ⟨F₁, ch₁⟩ ⟨F₂, ch₂⟩ hEq
    have hS : choiceDartSet Y F₁ ch₁ = choiceDartSet Y F₂ ch₂ := congrArg SpanningTree.darts hEq
    have hF : F₁ = F₂ := SimpleGraph.SpanningTree.ext (SimpleGraph.ext (funext fun u ↦
      funext fun v ↦ propext ((choiceDartSet_adj_iff Y F₁ ch₁ u v).trans
        (by rw [hS]; exact (choiceDartSet_adj_iff Y F₂ ch₂ u v).symm))))
    subst hF; congr 1; funext e₀; apply Subtype.ext
    exact dart_unique_in_spanningTree Y (simpleToSpanningTree Y ⟨F₁, ch₁⟩) ⟨e₀, Or.inl rfl⟩
      (by change (ch₂ e₀).1 ∈ choiceDartSet Y F₁ ch₁; rw [hS]; exact ⟨e₀, Or.inl rfl⟩)
      ((ch₁ e₀).2.1.trans (ch₂ e₀).2.1.symm) ((ch₁ e₀).2.2.trans (ch₂ e₀).2.2.symm), fun T ↦ by
    let H : SimpleGraph Y.V :=
      { Adj := fun u v ↦ ∃ d ∈ T.darts, Y.src d = u ∧ Y.tgt d = v
        symm := ⟨fun _ _ ⟨d, hd, hs, ht⟩ ↦ ⟨Y.rev d, T.rev_mem d hd, by simp [ht], by simp [hs]⟩⟩
        loopless := ⟨fun _ ⟨d, hd, hs, ht⟩ ↦ T.src_ne_tgt hd (hs.trans ht.symm)⟩ }
    let _ : Nonempty Y.V := ((Y.restrict T.darts T.rev_mem).connected_iff.mp T.isTree.connected).1
    have hconn : H.Connected := ⟨fun a b ↦ ⟨serrePathToRevWalk Y (H := H)
      (fun d hd ↦ ⟨d, hd, rfl, rfl⟩) (T.path b a) fun _ ↦ T.mem_of_mem_darts_path⟩⟩
    have hacyc : H.IsAcyclic := fun v c hc ↦ by
      obtain ⟨hm, he⟩ := map_darts_walkToSerrePath Y (H := H) (fun _ _ h ↦ h) c
      have hp0 : walkToSerrePath Y (H := H) (fun _ _ h ↦ h) c = .nil :=
        T.eq_of_isReduced ((Path.isReduced_iff_isChain Y _).mpr
          (isChain_rev_of_map_nodup Y _ (he.symm ▸ hc.1.1.edges_nodup)))
          (Path.isReduced_nil Y v) hm (by simp)
      rw [hp0, Path.darts_nil, List.map_nil] at he
      cases c with | nil => exact hc.1.2 rfl | cons _ _ => cases he
    let F : (underlyingSimpleGraph Y).SpanningTree :=
      ⟨H, fun _ _ ⟨d, hd, hs, ht⟩ ↦ ⟨hs ▸ ht ▸ T.src_ne_tgt hd, d, hs, ht⟩, ⟨hconn, hacyc⟩⟩
    have hex_ch : ∀ e₀ : F.toSimpleGraph.edgeFinsetClassical,
        ∃ d ∈ T.darts, Y.src d = e₀.1.out.2 ∧ Y.tgt d = e₀.1.out.1 := fun e₀ ↦ by
      have hm := (SimpleGraph.mem_edgeFinsetClassical H e₀.1).mp e₀.2
      rw [← Sym2.mk_fst_out_snd_out e₀.1, SimpleGraph.mem_edgeSet] at hm; exact hm.symm
    let ch : DartLiftChoice Y F := fun e₀ ↦
      ⟨(hex_ch e₀).choose, (hex_ch e₀).choose_spec.2.1, (hex_ch e₀).choose_spec.2.2⟩
    refine ⟨⟨F, ch⟩, SpanningTree.ext (Set.ext fun d ↦ ⟨?_, fun hd ↦ ?_⟩)⟩
    · rintro ⟨e₀, rfl | rfl⟩
      exacts [(hex_ch e₀).choose_spec.1, T.rev_mem _ (hex_ch e₀).choose_spec.1]
    · have hadj_d : H.Adj (Y.src d) (Y.tgt d) := ⟨d, hd, rfl, rfl⟩
      let e₀ : F.toSimpleGraph.edgeFinsetClassical :=
        ⟨s(Y.src d, Y.tgt d), (SimpleGraph.mem_edgeFinsetClassical H _).mpr hadj_d⟩
      have hc := (hex_ch e₀).choose_spec
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e₀.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e₀, Or.inr (dart_unique_in_spanningTree Y T hd (T.rev_mem _ hc.1)
          (by rw [Y.src_rev, hc.2.2, h1]) (by rw [Y.tgt_rev, hc.2.1, h2]))⟩
      · exact ⟨e₀, Or.inl (dart_unique_in_spanningTree Y T hd hc.1
          (by rw [hc.2.1, h2]) (by rw [hc.2.2, h1]))⟩⟩

end SpanningTreeBijection

/-- Every cofactor of `laplacianMatrix Y R` over any commutative ring `R` equals `κ(Y)`. -/
theorem adjugate_laplacianMatrix_eq_spanningTreeCount (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] (R : Type*) [CommRing R] (u v : Y.V) :
    (laplacianMatrix Y R).adjugate u v = (spanningTreeCount Y : R) := by
  classical
  suffices hℤ : (laplacianMatrix Y ℤ).adjugate u v = (spanningTreeCount Y : ℤ) by
    have hmap := (Int.castRingHom R).map_adjugate (laplacianMatrix Y ℤ)
    simp only [RingHom.mapMatrix_apply, map_laplacianMatrix] at hmap
    rw [← hmap, Matrix.map_apply, hℤ, eq_intCast, Int.cast_natCast]
  rw [laplacianMatrix_eq_weightedLapMatrix Y ℤ,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree (underlyingSimpleGraph Y)
      (edgeMultWeight_symm Y ℤ) u v,
    spanningTreeCount, ← Nat.card_congr (serreSpanningTreeEquiv Y), Nat.card_eq_fintype_card,
    Fintype.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun e₀ _ ↦ ?_
  have hne : e₀.1.out.1 ≠ e₀.1.out.2 := by
    have hm := (SimpleGraph.mem_edgeFinsetClassical _ _).mp e₀.2
    rw [← Sym2.mk_fst_out_snd_out e₀.1, SimpleGraph.mem_edgeSet] at hm; exact hm.ne
  rw [SimpleGraph.sym2Weight_def, edgeMultWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    adjMatrix_apply]
  exact congrArg Nat.cast (Fintype.card_of_subtype _ (by simp)).symm

/-- The Laplacian operator annihilates the sum `∑_{w ∈ V_Y} w` over all vertices of a finite
Serre graph `Y`. -/
theorem laplacianOp_sum_single_eq_zero (K : Type*) [CommRing K] (Y : SerreGraph)
    [Fintype Y.V] [Finite Y.E] :
    laplacianOp K Y (∑ w : Y.V, Finsupp.single w (1 : K)) = 0 := by
  classical
  let _ := Fintype.ofFinite Y.E
  have h1 : (⇑((Finsupp.basisSingleOne (ι := Y.V) (R := K)).repr
      (∑ w : Y.V, Finsupp.single w (1 : K))) : Y.V → K) = fun _ ↦ 1 := by
    funext v
    rw [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, ← Finsupp.lapply_apply (R := K) v,
      map_sum]
    simp [Finsupp.single_apply]
  have h := LinearMap.toMatrix_mulVec_repr (Finsupp.basisSingleOne (ι := Y.V) (R := K))
    Finsupp.basisSingleOne (laplacianOp K Y) (∑ w : Y.V, Finsupp.single w (1 : K))
  rw [toMatrix_laplacianOp, h1] at h
  ext v; change (Finsupp.basisSingleOne.repr (laplacianOp K Y _)) v = 0
  rw [← h, Matrix.mulVec, dotProduct]; simp only [mul_one, laplacianMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.sum_row_weightedLapMatrix_eq_zero _ (edgeMultWeight_symm Y K) v

/-- For a finite connected Serre graph `Y` over a characteristic-zero field `K`,
`ker(𝓛) = K · ∑_{w ∈ V_Y} w`. -/
theorem ker_laplacianOp_eq_span (K : Type*) [Field K] [CharZero K] (Y : SerreGraph)
    [Fintype Y.V] [Finite Y.E] (hY : Y.Connected) : LinearMap.ker (laplacianOp K Y) =
      K ∙ (∑ w : Y.V, Finsupp.single w (1 : K)) := by
  classical
  let _ := Fintype.ofFinite Y.E; set u₀ : Chain0 K Y := ∑ w : Y.V, Finsupp.single w (1 : K)
  refine le_antisymm ?_ (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (laplacianOp_sum_single_eq_zero K Y)))
  obtain ⟨v₀⟩ := (Y.connected_iff.mp hY).1; obtain ⟨T⟩ := Y.exists_spanningTree hY
  have hpos : 0 < spanningTreeCount Y := @Nat.card_pos Y.SpanningTree ⟨T⟩ _
  let L : Matrix Y.V Y.V K := laplacianMatrix Y K
  let M : Matrix Y.V Y.V K := L.updateRow v₀ (Pi.single v₀ 1)
  have hMdet : M.det ≠ 0 := by
    rw [(Matrix.adjugate_apply L v₀ v₀).symm, adjugate_laplacianMatrix_eq_spanningTreeCount]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  intro y hy; set x : Chain0 K Y := y - (y v₀) • u₀
  have hx_ker : laplacianOp K Y x = 0 := by
    rw [map_sub, map_smul, LinearMap.mem_ker.mp hy, laplacianOp_sum_single_eq_zero, smul_zero,
      sub_zero]
  have hLx : L *ᵥ (fun w ↦ x w) = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne Finsupp.basisSingleOne
      (laplacianOp K Y) x
    rw [toMatrix_laplacianOp, hx_ker, map_zero] at h
    dsimp only [L]; exact funext fun v ↦ by simpa using congrFun h v
  have hxv₀ : x v₀ = 0 := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, ← Finsupp.lapply_apply (R := K) v₀ u₀,
      show u₀ = ∑ w : Y.V, Finsupp.single w (1 : K) from rfl, map_sum]
    simp
  have hMx : M *ᵥ (fun w ↦ x w) = 0 := by
    ext v; by_cases hv : v = v₀
    · subst hv; simp [M, Matrix.mulVec, dotProduct, Pi.single_apply, hxv₀]
    · simpa [M, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hv] using congrFun hLx v
  have hx0_vec : (fun w ↦ x w) = 0 := by
    have h := congrArg (M.adjugate *ᵥ ·) hMx
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h; exact (smul_eq_zero.mp h).resolve_left hMdet
  rw [sub_eq_zero.mp (Finsupp.ext fun w ↦ congrFun hx0_vec w)]
  exact Submodule.mem_span_singleton.mpr ⟨y v₀, rfl⟩

/-- Exactness of `0 → K · ∑_{w ∈ V_Y} w → C₀(Y) →^𝓛 Pr(Y) → 0` for a finite connected Serre
graph `Y` over a characteristic-zero field `K`. -/
theorem ses_laplacian (K : Type*) [Field K] [CharZero K] (Y : SerreGraph) [Fintype Y.V]
    [Finite Y.E] (hY : Y.Connected) :
    Function.Injective (Submodule.subtype (K ∙ (∑ w : Y.V, Finsupp.single w (1 : K)))) ∧
      Function.Exact (Submodule.subtype (K ∙ (∑ w : Y.V, Finsupp.single w (1 : K))))
        (laplacianOp K Y).rangeRestrict ∧
      Function.Surjective (laplacianOp K Y).rangeRestrict :=
  ⟨Submodule.subtype_injective _, LinearMap.exact_iff.mpr (by
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype, ker_laplacianOp_eq_span K Y hY]),
    LinearMap.surjective_rangeRestrict _⟩

/-- Over any commutative ring `R`, the Laplacian matrix of a nonempty finite Serre graph `Y` has
determinant zero. -/
theorem det_laplacianMatrix_eq_zero (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V]
    [Nonempty Y.V] (R : Type*) [CommRing R] : (laplacianMatrix Y R).det = 0 := by
  rw [laplacianMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.det_weightedLapMatrix_eq_zero (underlyingSimpleGraph Y) (edgeMultWeight Y R)

/-- For a finite connected Serre graph `Y` over a field `K`, `det_K(𝓛) = 0`. -/
theorem det_laplacianOp_eq_zero (K : Type*) [Field K] (Y : SerreGraph) [Finite Y.V] [Finite Y.E]
    (hY : Y.Connected) : LinearMap.det (laplacianOp K Y) = 0 := by
  classical
  let _ := Fintype.ofFinite Y.V; let _ := Fintype.ofFinite Y.E
  have : Nonempty Y.V := (Y.connected_iff.mp hY).1
  rw [← LinearMap.det_toMatrix Finsupp.basisSingleOne, toMatrix_laplacianOp]
  exact det_laplacianMatrix_eq_zero Y K

end Papers.arxiv_2508_07373
