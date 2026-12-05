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

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Papers.arxiv_2503_09087.Hierholzer

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Weighted Laplacians and the Generalized BEST Theorem

Formalizes Section 3.2 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology Classes of
Graphs*, Ye Luo): weighted Laplacians (`D:laplacian`), digraph Laplacian equivalence
(`L:laplacian`), BEST fiber bijection and Generalized BEST (`T:BEST`), support restriction
`supp(α)` (`Remark`, `L425--427`), and the `K_4` counting example (`L429--431`).

## Source correspondence

`DCC-arxiv.tex`, Section 3.2 (`L388--431`): `D:laplacian`, `L:laplacian`, `T:BEST`, Remark,
and `K_4` count (`L429--431`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open DirectedMultigraph (tourEdgeEquiv tourEdgeEquiv_apply tourEdgeEquiv_zero isBalanced_iff
  tourEdgeEquiv_permCongr_finRotate isEulerianCycle_iff arborescenceWeightSum_one mem_outEdges
  card_eulerianCycle det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum outEdges_def
  outLaplacianMatrix_apply outdeg_def indeg_def inEdges_def)
open TauCeti.SerreGraph (Hom Path)
open scoped BigOperators Graph Matrix

universe u v

private noncomputable abbrev CSet {α : Type u} {β : Type v} (G : Graph α β) (c : Chain1 G) :=
  circuitSetOfClassLen G c (edgeNorm G c)
private abbrev PPerm {α : Type u} {β : Type v} {G : Graph α β} (c : Chain1 G) :=
  (e : c.support) → Equiv.Perm (Fin (c e.1).natAbs)

/-! ### Weighted Laplacian and Lifted Digraph Equivalence (`D:laplacian`, `L:laplacian`) -/

section Laplacian
variable {α : Type u} {β : Type v} (G : Graph α β)
private theorem memF {γ : Type*} {p : γ → Prop} {s : Finset γ} {x : γ} :
    x ∈ @Finset.filter γ p (Classical.decPred p) s ↔ x ∈ s ∧ p x := by rw [@Finset.mem_filter]
private theorem srcFalse (G' : Graph α β) (e : G'.edgeSet) :
    G'.toSerreGraph.src (e, false) = G'.toSerreGraph.tgt (e, true) := by
  rw [show (e, false) = G'.toSerreGraph.rev (e, true) by simp, TauCeti.SerreGraph.src_rev]
private theorem leExt {c : Chain1 G} {a b : LiftedEdge G c}
    (hd : a.dart = b.dart) (hc : a.copy.1 = b.copy.1) : a = b :=
  LiftedEdge.ext hd ((Fin.heq_ext_iff (by rw [hd])).mpr hc)
private theorem dartDeg_true (c : Chain1 G) (e : G.edgeSet) :
    dartDeg G c (e, true) = c ⟨(e, true), rfl⟩ := dartDeg_pos G c ⟨(e, true), rfl⟩
private theorem dartDeg_false (c : Chain1 G) (e : G.edgeSet) :
    dartDeg G c (e, false) = -c ⟨(e, true), rfl⟩ := by
  rw [show (e, false) = G.toSerreGraph.rev (e, true) by simp, dartDeg_rev, dartDeg_true]

/-- Weighted Laplacian matrix `L_α(G)` indexed by `G.toSerreGraph.V` (`D:laplacian`). -/
noncomputable def weightedLaplacian [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) : Matrix G.toSerreGraph.V G.toSerreGraph.V ℤ := Matrix.of fun u v ↦
  if u = v then ∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
    G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d ≠ u) (Classical.decPred _)
      (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d
  else -∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
    G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d = v) (Classical.decPred _)
      (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d
theorem weightedLaplacian_def [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet] (c : Chain1 G) :
    weightedLaplacian G c = Matrix.of fun u v ↦
      if u = v then ∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
        G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d ≠ u) (Classical.decPred _)
          (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d
      else -∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
        G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d = v) (Classical.decPred _)
      (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d := by rw [weightedLaplacian]
theorem weightedLaplacian_apply_self [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) (u : G.toSerreGraph.V) : weightedLaplacian G c u u =
    ∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
      G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d ≠ u) (Classical.decPred _)
      (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d := by
  rw [weightedLaplacian_def, Matrix.of_apply]; simp only [ite_true]
theorem weightedLaplacian_apply_ne [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) {u v : G.toSerreGraph.V} (huv : u ≠ v) : weightedLaplacian G c u v =
    -∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧
      G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d = v) (Classical.decPred _)
      (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d := by
  rw [weightedLaplacian_def, Matrix.of_apply]; simp only [huv, ite_false]

/-- Reduced weighted Laplacian `L_α^{red(w)}(G)` (`D:laplacian`, `L400`). -/
noncomputable def reducedWeightedLaplacian [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) (w : G.toSerreGraph.V) :
    Matrix {v : G.toSerreGraph.V // v ≠ w} {v : G.toSerreGraph.V // v ≠ w} ℤ :=
  (weightedLaplacian G c).submatrix Subtype.val Subtype.val
theorem reducedWeightedLaplacian_def [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) (w : G.toSerreGraph.V) : reducedWeightedLaplacian G c w =
    (weightedLaplacian G c).submatrix Subtype.val Subtype.val := by rw [reducedWeightedLaplacian]
@[simp] theorem reducedWeightedLaplacian_apply [DecidableEq G.toSerreGraph.V]
    [Fintype G.edgeSet] (c : Chain1 G) (w : G.toSerreGraph.V)
    (x y : {v : G.toSerreGraph.V // v ≠ w}) : reducedWeightedLaplacian G c w x y =
    weightedLaplacian G c x.1 y.1 := by rw [reducedWeightedLaplacian_def, Matrix.submatrix_apply]
private theorem sumDartFilt [Fintype G.edgeSet] (c : Chain1 G) (P : G.toSerreGraph.E → Prop) :
    ∑ d ∈ @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧ P d)
        (Classical.decPred _) (@Finset.univ (G.edgeSet × Bool) inferInstance), dartDeg G c d =
      ((@Finset.filter (LiftedEdge G c) (fun l ↦ P l.dart)
        (Classical.decPred _) Finset.univ).card : ℤ) := by
  classical
  let S := @Finset.filter G.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient G c).darts ∧ P d)
    (Classical.decPred _) (@Finset.univ (G.edgeSet × Bool) inferInstance)
  have hm {d} (hd : d ∈ S) := (memF.mp hd).2
  rw [← Fintype.card_subtype, Fintype.card_congr (show {l : LiftedEdge G c // P l.dart} ≃
    Σ d : S, Fin (dartDeg G c d.1).toNat from ⟨fun ⟨l, hl⟩ ↦ ⟨⟨l.dart, memF.mpr
      ⟨@Finset.mem_univ (G.edgeSet × Bool) inferInstance _, (mem_alphaOrient_darts_iff G c _).mpr
        l.pos, hl⟩⟩, l.copy⟩, fun ⟨⟨d, hd⟩, k⟩ ↦ ⟨⟨d, (mem_alphaOrient_darts_iff G c d).mp
      (hm hd).1, k⟩, (hm hd).2⟩, fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩), Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum, Finset.sum_coe_sort S fun d ↦
    ((dartDeg G c d).toNat : ℤ)]
  exact Finset.sum_congr rfl fun d hd ↦ by
    have := (mem_alphaOrient_darts_iff G c d).mp (hm hd).1; omega

/-- `L_α(G)` equals the unit-weight Laplacian of `univLiftDigraph G c` (`L:laplacian`). -/
theorem weightedLaplacian_eq_outLaplacianMatrix [DecidableEq G.toSerreGraph.V]
    [Fintype G.edgeSet] (c : Chain1 G) :
    weightedLaplacian G c = (univLiftDigraph G c).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) := by
  classical
  ext u v; rw [outLaplacianMatrix_apply]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf (Q : G.toSerreGraph.V → Prop) [DecidablePred Q] :
      (((univLiftDigraph G c).outEdges u).filter fun l ↦ Q ((univLiftDigraph G c).tgt l)).card =
      (@Finset.filter (LiftedEdge G c) (fun l ↦ G.toSerreGraph.src l.dart = u ∧
        Q (G.toSerreGraph.tgt l.dart)) (Classical.decPred _) Finset.univ).card :=
    congrArg Finset.card (Finset.ext fun l ↦ by rw [Finset.mem_filter, memF, mem_outEdges]; simp)
  by_cases huv : u = v
  · subst huv; rw [weightedLaplacian_apply_self]; simp only [ite_true]
    rw [← Finset.card_filter_add_card_filter_not (s := (univLiftDigraph G c).outEdges u)
      (fun l ↦ (univLiftDigraph G c).tgt l = u), Nat.cast_add, add_sub_cancel_left, hf (· ≠ u)]
    exact sumDartFilt G c _
  · rw [weightedLaplacian_apply_ne G c huv]; simp only [huv, ite_false, zero_sub, hf (· = v)]
    exact congrArg Neg.neg (sumDartFilt G c _)

/-- `L_α^{red(w)}(G)` equals the `(w, w)` submatrix of `univLiftDigraph G c`'s Laplacian. -/
theorem reducedWeightedLaplacian_eq_submatrix [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet]
    (c : Chain1 G) (w : G.toSerreGraph.V) : reducedWeightedLaplacian G c w =
    ((univLiftDigraph G c).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix Subtype.val
      Subtype.val := by rw [reducedWeightedLaplacian_def, weightedLaplacian_eq_outLaplacianMatrix]

/-- Vertex identification `V(G) ≃ V(supp(α))` when `α` is universal on `G`. -/
def IsUniversal.vertexEquiv {G : Graph α β} {c : Chain1 G} (hc : IsUniversal G c) :
    G.toSerreGraph.V ≃ V(suppGraph G c) :=
  ⟨fun v ↦ ⟨v.1, by rw [isUniversal_def] at hc; rw [hc]; exact v.2⟩,
   fun v ↦ ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Vertex equivalence removing `w` for `L_α^{red(w)}(G)`. -/
def IsUniversal.subVertexEquiv {G : Graph α β} {c : Chain1 G} (hc : IsUniversal G c)
    (w : G.toSerreGraph.V) :
    {v : G.toSerreGraph.V // v ≠ w} ≃ {v : V(suppGraph G c) // v ≠ hc.vertexEquiv w} :=
  Equiv.subtypeEquiv hc.vertexEquiv fun _ ↦ hc.vertexEquiv.injective.ne_iff.symm

/-- When `α` is universal, `L_α(G)` matches the outgoing Laplacian of `liftDigraph G α`. -/
theorem IsUniversal.weightedLaplacian_eq_liftDigraph {c : Chain1 G} (hc : IsUniversal G c)
    [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet] [DecidableEq α] :
    weightedLaplacian G c = ((liftDigraph G c).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      hc.vertexEquiv hc.vertexEquiv := by
  rw [weightedLaplacian_eq_outLaplacianMatrix]; ext u v; simp only [Matrix.submatrix_apply,
    outLaplacianMatrix_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    hc.vertexEquiv.injective.eq_iff]
  have hs l : (univLiftDigraph G c).src l = u ↔ (liftDigraph G c).src l = hc.vertexEquiv u := by
    rw [univLiftDigraph_src, Subtype.ext_iff, Subtype.ext_iff, liftDigraph_src_val]; rfl
  have ht l : (univLiftDigraph G c).tgt l = v ↔ (liftDigraph G c).tgt l = hc.vertexEquiv v := by
    rw [univLiftDigraph_tgt, Subtype.ext_iff, Subtype.ext_iff, liftDigraph_tgt_val]; rfl
  congr 1 <;> [split_ifs <;> [congr 2; rfl]; congr 2] <;>
    exact Finset.ext fun l ↦ by simp only [Finset.mem_filter, mem_outEdges, hs, ht]

/-- `L_α^{red(w)}(G) = L^{red(w)}(\widetilde{G(α)})` (`L:laplacian`). -/
theorem IsUniversal.reducedWeightedLaplacian_eq_liftDigraph {c : Chain1 G} (hc : IsUniversal G c)
    [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet] [DecidableEq α] (w : G.toSerreGraph.V) :
    reducedWeightedLaplacian G c w = (((liftDigraph G c).outLaplacianMatrix (fun _ ↦ (1 : ℤ)))
      |>.submatrix Subtype.val Subtype.val).submatrix (hc.subVertexEquiv w)
        (hc.subVertexEquiv w) := by
  rw [reducedWeightedLaplacian_def, hc.weightedLaplacian_eq_liftDigraph]; rfl
theorem IsUniversal.det_reducedWeightedLaplacian_eq_liftDigraph {c : Chain1 G}
    (hc : IsUniversal G c) [Fintype G.toSerreGraph.V] [DecidableEq G.toSerreGraph.V]
    [Fintype G.edgeSet] [Fintype V(suppGraph G c)] [DecidableEq α] (w : G.toSerreGraph.V) :
    (reducedWeightedLaplacian G c w).det = (((liftDigraph G c).outLaplacianMatrix
      (fun _ ↦ (1 : ℤ))).submatrix (Subtype.val (p := (· ≠ hc.vertexEquiv w)))
        Subtype.val).det := by
  rw [hc.reducedWeightedLaplacian_eq_liftDigraph, Matrix.det_submatrix_equiv_self]
theorem isFlow_iff_liftDigraph_isBalanced [DecidableEq α] (c : Chain1 G) :
    IsFlow G c ↔ IsUniversal G c ∧ (liftDigraph G c).IsBalanced :=
  by rw [isFlow_iff, liftDigraph_isBalanced_iff]
theorem isFlow_iff_univLiftDigraph_isBalanced [DecidableEq G.toSerreGraph.V] (c : Chain1 G) :
    IsFlow G c ↔ IsUniversal G c ∧ (univLiftDigraph G c).IsBalanced :=
  by rw [isFlow_iff, univLiftDigraph_isBalanced_iff]
theorem IsUniversal.isFlow_iff_isBalanced [DecidableEq α] {c : Chain1 G} (hc : IsUniversal G c) :
    IsFlow G c ↔ (liftDigraph G c).IsBalanced :=
  by rw [isFlow_iff_liftDigraph_isBalanced, and_iff_right hc]
theorem IsFlow.univLiftDigraph_outdeg_pos {G : Graph α β} [DecidableEq G.toSerreGraph.V]
    {c : Chain1 G} (hc : IsFlow G c) (v : G.toSerreGraph.V) :
    0 < (univLiftDigraph G c).outdeg v := by
  rcases (isFlow_iff G c).mp hc with ⟨huniv, hH1⟩; rw [← Int.natCast_pos, univLiftDigraph_outdeg]
  exact alphaOutDeg_pos_of_mem_H1 G hH1 (by rw [(isUniversal_def G c).mp huniv]; exact v.2)
theorem IsFlow.liftDigraph_outdeg_pos {G : Graph α β} [DecidableEq α] {c : Chain1 G}
    (hc : IsFlow G c) (v : V(suppGraph G c)) : 0 < (liftDigraph G c).outdeg v :=
  liftDigraph_outdeg_pos_of_mem_H1 G ((isFlow_iff G c).mp hc).2 v
theorem liftDigraph_isEulerianCycle_iff (c : Chain1 G) (σ : Equiv.Perm (LiftedEdge G c)) :
    (liftDigraph G c).IsEulerianCycle σ ↔ (univLiftDigraph G c).IsEulerianCycle σ := by
  rw [isEulerianCycle_iff, isEulerianCycle_iff]; refine and_congr Iff.rfl (forall_congr' fun _ ↦
    by rw [Subtype.ext_iff, Subtype.ext_iff, liftDigraph_tgt_val, liftDigraph_src_val,
      univLiftDigraph_tgt, univLiftDigraph_src])
end Laplacian

/-! ### Explicit BEST Fiber Bijection and Generalized BEST Theorem (`T:BEST`) -/

section BestFiber
section
variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Number of Eulerian cycles `ec(\widetilde{G(α)}, \widetilde{\mfrako(α)})` (`T:BEST`). -/
noncomputable def liftEulerianCycleCount (c : Chain1 G) : ℕ :=
  Fintype.card {σ : Equiv.Perm (LiftedEdge G c) // (liftDigraph G c).IsEulerianCycle σ}
theorem liftEulerianCycleCount_def (c : Chain1 G) : liftEulerianCycleCount G c =
    Fintype.card {σ : Equiv.Perm (LiftedEdge G c) // (liftDigraph G c).IsEulerianCycle σ} :=
  by rw [liftEulerianCycleCount]
theorem liftEulerianCycleCount_eq_univ (c : Chain1 G) : liftEulerianCycleCount G c =
    Fintype.card {σ : Equiv.Perm (LiftedEdge G c) // (univLiftDigraph G c).IsEulerianCycle σ} :=
  Fintype.card_congr (Equiv.subtypeEquivRight (liftDigraph_isEulerianCycle_iff G c))
end

section
variable {α : Type u} {β : Type v} {G : Graph α β}

private def finCast {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
private theorem finRotLast {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : k.1 = N - 1) :
    finRotate N k = ⟨0, hN⟩ := have _ : NeZero N := ⟨hN.ne'⟩
  Fin.ext (by rw [finRotate_apply]; simp [Fin.val_add, hk, Nat.sub_add_cancel hN])
private theorem finRotLt {N : ℕ} (k : Fin N) (hk : k.1 + 1 < N) :
    finRotate N k = ⟨k.1 + 1, hk⟩ := have _ : NeZero N := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  Fin.ext (by rw [finRotate_apply]; simp [Fin.val_add, Nat.mod_eq_of_lt hk])
private theorem finRotPow {N : ℕ} (hN : 0 < N) :
    ∀ m (hm : m < N), (finRotate N ^ m) ⟨0, hN⟩ = ⟨m, hm⟩
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pow_succ', Equiv.Perm.mul_apply, finRotPow hN m (by omega)]; exact finRotLt _ hm
private noncomputable def posD (c : Chain1 G) (e : c.support) : G.toSerreGraph.E :=
  if 0 < c e.1 then e.1.1 else G.toSerreGraph.rev e.1.1
private theorem posDDeg (c : Chain1 G) (e : c.support) :
    dartDeg G c (posD c e) = ((c e.1).natAbs : ℤ) ∧ 0 < dartDeg G c (posD c e) := by
  have hne := Finsupp.mem_support_iff.mp e.2; dsimp only [posD]
  split_ifs <;> [rw [dartDeg_pos]; rw [dartDeg_rev, dartDeg_pos]] <;> exact ⟨by omega, by omega⟩
private theorem posDInj (c : Chain1 G) : Function.Injective (posD c) := fun e₁ e₂ h ↦
  have hp (e : c.support) : (posD c e).1 = e.1.1.1 := by dsimp [posD]; split_ifs <;> simp
  Subtype.ext (Subtype.ext (Prod.ext ((hp e₁).symm.trans ((congrArg (·.1) h).trans (hp e₂)))
    (e₁.1.2.trans e₂.1.2.symm)))
private noncomputable def suppD (c : Chain1 G) (d : G.toSerreGraph.E) (hd : 0 < dartDeg G c d) :
    c.support := ⟨⟨(d.1, true), rfl⟩, Finsupp.mem_support_iff.mpr fun h0 ↦ by
  rcases d with ⟨e, _ | _⟩ <;> simp only [dartDeg_false, dartDeg_true, h0] at hd <;> omega⟩
private theorem posSuppD (c : Chain1 G) (d : G.toSerreGraph.E) (hd : 0 < dartDeg G c d) :
    posD c (suppD c d hd) = d := by rcases d with ⟨e, _ | _⟩ <;> dsimp only [suppD, posD]
  <;> split_ifs <;> [rw [dartDeg_false] at hd; rfl; rfl; rw [dartDeg_true] at hd] <;> omega
private noncomputable def edgeSig (c : Chain1 G) :
    LiftedEdge G c ≃ Σ e : c.support, Fin (c e.1).natAbs where
  toFun l := ⟨suppD c l.dart l.pos, l.copy.cast
    (by have h := (posDDeg c (suppD c l.dart l.pos)).1; rw [posSuppD] at h; omega)⟩
  invFun s := ⟨posD c s.1, (posDDeg c s.1).2, s.2.cast (by rw [(posDDeg c s.1).1]; omega)⟩
  left_inv l := leExt G (posSuppD c l.dart l.pos) rfl
  right_inv s := let he := posDInj c (posSuppD c _ (posDDeg c s.1).2)
    Sigma.ext he ((Fin.heq_ext_iff (congrArg (fun e : c.support ↦ (c e.1).natAbs) he)).mpr rfl)
private theorem dartSmul (c : Chain1 G) :
    ∀ e : c.support, (c e.1).natAbs • dartChain G (posD c e) = Finsupp.single e.1 (c e.1)
  | ⟨⟨⟨e₀, _⟩, rfl⟩, hm⟩ => by
    have := Finsupp.mem_support_iff.mp hm; dsimp only [posD]; split_ifs
    · rw [dartChain_pos, Finsupp.smul_single, nsmul_eq_mul, mul_one]; congr 1; omega
    · rw [show G.toSerreGraph.rev (e₀, true) = (e₀, false) by simp, dartChain_neg, smul_neg,
        Finsupp.smul_single, nsmul_eq_mul, mul_one, ← Finsupp.single_neg]; congr 1; omega
private theorem pathDeg [DecidableEq G.toSerreGraph.E] {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (d : G.toSerreGraph.E) : dartDeg G (pathAb G p) d =
      ((Path.darts G.toSerreGraph p).count d : ℤ) -
        ((Path.darts G.toSerreGraph p).count (G.toSerreGraph.rev d) : ℤ) := by
  induction p with | nil => simp | @cons _ _ p' f ih =>
    rw [pathAb_cons, dartDeg_add, ih, Path.darts_cons, List.count_append, List.count_append]
    (by_cases h1 : d = f.1 <;> [rw [h1, dartDeg_dartChain_self, List.count_cons_self,
        List.count_cons_of_ne (G.toSerreGraph.rev_ne f.1).symm];
      (by_cases h2 : d = G.toSerreGraph.rev f.1 <;> [rw [h2, dartDeg_dartChain_rev,
          G.toSerreGraph.rev_rev, List.count_cons_self,
          List.count_cons_of_ne (by rw [← h2]; exact Ne.symm h1)];
        rw [dartDeg_dartChain_of_ne G h1 h2, List.count_cons_of_ne (Ne.symm h1),
          List.count_cons_of_ne fun h ↦ h2 (by rw [h, G.toSerreGraph.rev_rev])]])]) <;>
      (simp only [List.count_nil]; push_cast; omega)
private theorem countFilt {γ : Type*} [DecidableEq γ] (ds : List γ) {L : ℕ} (hl : ds.length = L)
    (x : γ) : (Finset.univ.filter fun k : Fin L ↦ ds[k.1]'(k.2.trans_eq hl.symm) = x).card =
      ds.count x := by
  subst hl; rw [Finset.card_filter]; induction ds with | nil => simp | cons a t ih =>
    change (∑ i : Fin (t.length + 1), if (a :: t)[i.1] = x then 1 else 0) = (a :: t).count x
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, ih]; by_cases ha : a = x <;> simp [ha, Nat.add_comm]
private theorem cLen {c : Chain1 G} (C : CSet G c) : C.1.length = edgeNorm G c :=
  ((mem_circuitSetOfClassLen_iff G c (edgeNorm G c) C.1).mp C.2).1
private theorem cAb {c : Chain1 G} (C : CSet G c) : C.1.ab = c :=
  ((mem_circuitSetOfClassLen_iff G c (edgeNorm G c) C.1).mp C.2).2
private noncomputable def cDart {c : Chain1 G} (C : CSet G c) (k : Fin (edgeNorm G c)) :
    G.toSerreGraph.E := C.1.darts[k.1]'(by rw [C.1.length_darts, cLen C]; exact k.2)
private theorem cDartPos {c : Chain1 G} (C : CSet G c) (k : Fin (edgeNorm G c)) :
    0 < dartDeg G c (cDart C k) := (mem_alphaOrient_darts_iff G c _).mp ((isAdmissible_def G _
  _).mp (isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G C.2) _
    (C.1.darts_def ▸ List.getElem_mem _))
private theorem neRev {c : Chain1 G} {d₁ d₂ : G.toSerreGraph.E} (h1 : 0 < dartDeg G c d₁)
    (h2 : 0 < dartDeg G c d₂) : d₂ ≠ G.toSerreGraph.rev d₁ :=
  fun h ↦ by rw [h, dartDeg_rev] at h2; omega
private noncomputable def toCirc {c : Chain1 G} (hN : 0 < edgeNorm G c)
    (t : (liftDigraph G c).RootedEulerianTour) : CSet G c :=
  let hN_eq := card_liftedEdge G c; have hN_pos : 0 < Fintype.card _ := hN_eq.symm ▸ hN
  let φ := tourEdgeEquiv t.isEulerianCycle t.start; let ds := List.ofFn fun k ↦ (φ k).dart
  have hne : ds ≠ [] := by rw [← List.length_pos_iff, List.length_ofFn]; exact hN_pos
  have hstep {a b} (h : t.perm a = b) : G.toSerreGraph.tgt a.dart = G.toSerreGraph.src b.dart :=
    Subtype.ext ((liftDigraph_tgt_val G c _).symm.trans ((congrArg Subtype.val
      (h ▸ t.isEulerianCycle.2 _)).trans (liftDigraph_src_val G c _)))
  have hgl : ds.getLast hne = (φ ⟨_, Nat.sub_lt hN_pos Nat.one_pos⟩).dart ∧ ds.head hne =
      (φ ⟨0, hN_pos⟩).dart := by simp [ds, List.getLast_eq_getElem, List.head_eq_getElem]
  let C := Circuit.ofDarts G ds hne (List.isChain_iff_getElem.mpr fun _ _ ↦ by
      simpa [ds] using hstep (by simp [φ, tourEdgeEquiv_apply, pow_succ']))
    (hgl.1 ▸ hgl.2 ▸ hstep (by rw [← tourEdgeEquiv_permCongr_finRotate t.isEulerianCycle
      t.start, Equiv.permCongr_apply, Equiv.symm_apply_apply, finRotLast hN_pos _ rfl]))
    (List.isChain_iff_getElem.mpr fun _ _ ↦ by simpa [ds] using neRev (φ _).pos (φ _).pos)
    (hgl.1 ▸ hgl.2 ▸ neRev (φ _).pos (φ _).pos)
  ⟨C, (mem_circuitSetOfClassLen_iff G c (edgeNorm G c) C).mpr ⟨by simp [C, ds, hN_eq], by
    rw [Circuit.ab_def, pathAb_eq_sum_darts, ← Circuit.darts_def]
    simp only [C, ds, Circuit.darts_ofDarts, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    rw [Fintype.sum_equiv φ _ (fun l ↦ dartChain G l.dart) (fun _ ↦ rfl), Fintype.sum_equiv
      (edgeSig c) _ (fun s ↦ dartChain G (posD c s.1)) fun _ ↦ by dsimp [edgeSig]; rw [posSuppD]]
    simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, dartSmul]
    rw [Finset.sum_coe_sort c.support fun e ↦ Finsupp.single e (c e)]
    exact Finsupp.sum_single c⟩⟩
private theorem toCirc_darts {c : Chain1 G} (hN : 0 < edgeNorm G c)
    (t : (liftDigraph G c).RootedEulerianTour) : (toCirc hN t).1.darts = List.ofFn fun m ↦
      (tourEdgeEquiv t.isEulerianCycle t.start m).dart := Circuit.darts_ofDarts _ _ _ _ _ _ _
private theorem tourDart {c : Chain1 G} (hN : 0 < edgeNorm G c)
    (t : (liftDigraph G c).RootedEulerianTour) (k : Fin (edgeNorm G c)) :
    (tourEdgeEquiv t.isEulerianCycle t.start (k.cast (card_liftedEdge G c).symm)).dart =
      cDart (toCirc hN t) k := by simp only [cDart, toCirc_darts, List.getElem_ofFn]; rfl
private noncomputable def posFin {c : Chain1 G} (C : CSet G c) (e : c.support) :
    Finset (Fin (edgeNorm G c)) :=
  @Finset.filter _ (fun k ↦ cDart C k = posD c e) (Classical.decPred _) Finset.univ
private theorem memPos {c : Chain1 G} (C : CSet G c) (e : c.support) (k : Fin (edgeNorm G c)) :
    k ∈ posFin C e ↔ cDart C k = posD c e := memF.trans (and_iff_right (Finset.mem_univ k))
private theorem cardPos {c : Chain1 G} (C : CSet G c) (e : c.support) :
    (posFin C e).card = (c e.1).natAbs := by
  classical
  have hr0 : C.1.darts.count (G.toSerreGraph.rev (posD c e)) = 0 := List.count_eq_zero.mpr fun
    hm ↦ by obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; have hd := cDartPos C ⟨k, by
      rw [← cLen C, ← C.1.length_darts]; exact hk⟩; dsimp [cDart] at hd; rw [heq,
      dartDeg_rev] at hd; have := (posDDeg c e).2; omega
  have hdeg := pathDeg C.1.path (posD c e); rw [← C.1.darts_def, ← C.1.ab_def, cAb C, hr0,
    Int.ofNat_zero, sub_zero, (posDDeg c e).1, ← countFilt C.1.darts (by rw [C.1.length_darts,
    cLen])] at hdeg; exact Int.ofNat.inj hdeg.symm
private noncomputable def cIso {c : Chain1 G} (C : CSet G c) (e : c.support) :
    Fin (c e.1).natAbs ≃o posFin C e := (posFin C e).orderIsoOfFin (cardPos C e)
private theorem suppDartEq {c : Chain1 G} (C : CSet G c) {e : c.support}
    {k : Fin (edgeNorm G c)} (hk : cDart C k = posD c e) :
    suppD c (cDart C k) (cDartPos C k) = e := posDInj c ((posSuppD c _ _).trans hk)
private noncomputable def cSig {c : Chain1 G} (C : CSet G c) :
    Fin (edgeNorm G c) ≃ Σ e : c.support, posFin C e :=
  ⟨fun k ↦ ⟨_, ⟨k, (memPos C _ k).mpr (posSuppD c _ (cDartPos C k)).symm⟩⟩,
   (·.2.1), fun _ ↦ rfl, fun s ↦ have he := suppDartEq C ((memPos C s.1 s.2.1).mp s.2.2)
     Sigma.ext he ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [he])).mpr rfl)⟩
private noncomputable def toPerm {c : Chain1 G} (hN : 0 < edgeNorm G c)
    (t : (liftDigraph G c).RootedEulerianTour) (e : c.support) :
    Equiv.Perm (Fin (c e.1).natAbs) :=
  let C := toCirc hN t; let hN_eq := card_liftedEdge G c
  let φ := tourEdgeEquiv t.isEulerianCycle t.start
  let fwd (k : posFin C e) : Fin (c e.1).natAbs := (φ (k.1.cast hN_eq.symm)).copy.cast (by
    have h := (posDDeg c e).1; rw [← (memPos C e k.1).mp k.2, ← tourDart hN t k.1] at h
    rw [h, Int.toNat_natCast])
  let bwd (j : Fin (c e.1).natAbs) : posFin C e := ⟨(φ.symm ((edgeSig c).symm ⟨e, j⟩)).cast
    hN_eq, by rw [memPos, ← tourDart hN t _, Fin.cast_cast, Fin.cast_refl, id_eq,
    Equiv.apply_symm_apply]; rfl⟩
  (cIso C e).toEquiv.trans ⟨fwd, bwd, fun k ↦ Subtype.ext (Fin.ext (by
    have h : (edgeSig c).symm ⟨e, fwd k⟩ = φ (k.1.cast hN_eq.symm) := leExt G
      (((memPos C e k.1).mp k.2).symm.trans (tourDart hN t k.1).symm) rfl
    dsimp only [bwd]; rw [h, φ.symm_apply_apply]; rfl)), fun j ↦ Fin.ext (congrArg
    (·.copy.1) ((congrArg φ (Fin.ext rfl)).trans (φ.apply_symm_apply _)))⟩
private noncomputable def pEdge {c : Chain1 G} (C : CSet G c) (π : PPerm c) :
    Fin (edgeNorm G c) ≃ LiftedEdge G c :=
  (cSig C).trans ((Equiv.sigmaCongrRight fun e ↦ (cIso C e).toEquiv.symm.trans (π e)).trans
    (edgeSig c).symm)
private theorem pEdgeD {c : Chain1 G} (C : CSet G c) (π : PPerm c) (k : Fin (edgeNorm G c)) :
    (pEdge C π k).dart = cDart C k := by dsimp only [pEdge, Equiv.trans_apply,
  Equiv.sigmaCongrRight_apply, edgeSig, cSig]; exact posSuppD c _ (cDartPos C k)
private noncomputable def pTour {c : Chain1 G} (hN : 0 < edgeNorm G c) (C : CSet G c)
    (π : PPerm c) : (liftDigraph G c).RootedEulerianTour :=
  let N := Fintype.card (LiftedEdge G c); let hN_eq : N = edgeNorm G c := card_liftedEdge G c
  have hN_pos : 0 < N := hN_eq.symm ▸ hN; let φ' := (finCast hN_eq).trans (pEdge C π)
  { start := φ' ⟨0, hN_pos⟩, perm := φ'.permCongr (finRotate N), isEulerianCycle := by
      rw [isEulerianCycle_iff]; constructor
      · rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]; simp [hN_pos.ne']
      · intro l; obtain ⟨k, rfl⟩ := φ'.surjective l; rw [Equiv.permCongr_apply,
          Equiv.symm_apply_apply, Subtype.ext_iff, liftDigraph_tgt_val, liftDigraph_src_val]
        apply congrArg Subtype.val; dsimp only [φ', Equiv.trans_apply, finCast, Equiv.coe_fn_mk]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt k.2) with hlast | hlt
        · rw [finRotLast hN_pos k hlast, pEdgeD, pEdgeD]; simpa only [cDart, Fin.val_cast,
            Fin.val_zero, hlast, List.head_eq_getElem C.1.darts_ne_nil, List.getLast_eq_getElem
            C.1.darts_ne_nil, C.1.length_darts, cLen C, ← hN_eq] using
            C.1.getLast_tgt_eq_base.trans C.1.head_src_eq_base.symm
        · rw [finRotLt k (by omega), pEdgeD, pEdgeD]; exact (List.isChain_iff_getElem.mp
            C.1.isChain_darts) k.1 (by rw [C.1.length_darts, cLen C, ← hN_eq]; omega) }
private theorem tourPTour {c : Chain1 G} (hN : 0 < edgeNorm G c) (C : CSet G c) (π : PPerm c) :
    tourEdgeEquiv (pTour hN C π).isEulerianCycle (pTour hN C π).start =
      (finCast (card_liftedEdge G c)).trans (pEdge C π) := by
  let N := Fintype.card (LiftedEdge G c); let hN_eq : N = edgeNorm G c := card_liftedEdge G c
  have hN_pos : 0 < N := hN_eq.symm ▸ hN; let φ' := (finCast hN_eq).trans (pEdge C π)
  have hpow m x : (φ'.permCongr (finRotate N) ^ m) (φ' x) = φ' ((finRotate N ^ m) x) := by
    induction m with | zero => simp | succ m ih => simp [pow_succ', ih]
  exact Equiv.ext fun k ↦ (tourEdgeEquiv_apply _ _ k).trans
    ((hpow k.1 ⟨0, hN_pos⟩).trans (congrArg φ' (finRotPow hN_pos k.1 k.2)))
private theorem tourLeft {c : Chain1 G} (hN : 0 < edgeNorm G c)
    (t : (liftDigraph G c).RootedEulerianTour) : pTour hN (toCirc hN t) (toPerm hN t) = t := by
  let hN_eq := card_liftedEdge G c; let C := toCirc hN t
  have hN_pos : 0 < Fintype.card (LiftedEdge G c) := hN_eq.symm ▸ hN
  have hφ : (finCast hN_eq).trans (pEdge C (toPerm hN t)) =
      tourEdgeEquiv t.isEulerianCycle t.start := Equiv.ext fun k ↦ by
    simp only [Equiv.trans_apply, finCast, Equiv.coe_fn_mk, pEdge,
      Equiv.sigmaCongrRight_apply, toPerm]; set s := cSig C (k.cast hN_eq)
    rw [(cIso C s.1).toEquiv.apply_symm_apply s.2]
    exact leExt G ((posSuppD c _ (cDartPos C s.2.1)).trans (tourDart hN t s.2.1).symm) rfl
  have h0 := tourEdgeEquiv_zero t.isEulerianCycle t.start hN_pos
  have hp := tourEdgeEquiv_permCongr_finRotate t.isEulerianCycle t.start
  rw [← hφ] at h0 hp; exact DirectedMultigraph.RootedEulerianTour.ext h0 hp
private theorem tourRight {c : Chain1 G} (hN : 0 < edgeNorm G c) (p : CSet G c × PPerm c) :
    (toCirc hN (pTour hN p.1 p.2), toPerm hN (pTour hN p.1 p.2)) = p := by
  rcases p with ⟨C, π⟩; have hφ := tourPTour hN C π
  have hC : toCirc hN (pTour hN C π) = C := Subtype.ext (Circuit.ext_darts (by
    rw [toCirc_darts, hφ]; exact List.ext_getElem (by simp [C.1.length_darts, cLen C,
      card_liftedEdge G c]) fun i _ _ ↦ by simp [finCast, pEdgeD, cDart]))
  refine Prod.ext hC ?_; funext e; ext i; let t' := pTour hN C π
  dsimp only [toPerm, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Equiv.coe_fn_mk]
  rw [Fin.val_cast, show tourEdgeEquiv t'.isEulerianCycle t'.start ((cIso (toCirc hN t')
    e i).1.cast (card_liftedEdge G c).symm) = pEdge C π (cIso C e i).1 from by
      rw [hφ, Equiv.trans_apply, congrArg (fun C₀ ↦ (cIso C₀ e i).1) hC]; rfl]
  simp only [pEdge, Equiv.trans_apply, cSig, edgeSig, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Fin.val_cast]
  rw [Equiv.sigmaCongrRight_apply, Equiv.trans_apply]; dsimp only
  exact (show ∀ {e₁} (_ : e₁ = e) (x : posFin C e₁), x.1 = (cIso C e i).1 →
      ((π e₁) ((cIso C e₁).toEquiv.symm x)).1 = (π e i).1 from fun {e₁} _ x hx ↦ by
    subst e₁; exact congrArg (fun z ↦ (π e z).1) ((cIso C e).toEquiv.symm_apply_eq.mpr
      (Subtype.ext hx))) (suppDartEq C ((memPos C e _).mp (cIso C e i).2)) _ rfl
private theorem emptyZero (c : Chain1 G) (hN0 : edgeNorm G c = 0) : IsEmpty (CSet G c) :=
  ⟨fun C ↦ by have h := C.1.nonempty; rw [← C.1.length_eq_path_length, cLen C, hN0] at h; omega⟩
end

section
variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Explicit BEST fiber equivalence
`(liftDigraph G α).RootedEulerianTour ≃ C_G(α, ‖α‖) × ∏ S_{|α(e)|}` (`T:BEST`, `L422`). -/
noncomputable def rootedEulerianTourEquivCircuitPerm (c : Chain1 G) :
    (liftDigraph G c).RootedEulerianTour ≃ circuitSetOfClassLen G c (edgeNorm G c) ×
      ((e : c.support) → Equiv.Perm (Fin (c e.1).natAbs)) := by
  by_cases hN : 0 < edgeNorm G c
  · exact ⟨fun t ↦ (toCirc hN t, toPerm hN t), fun p ↦ pTour hN p.1 p.2, tourLeft hN,
      tourRight hN⟩
  · have _ : IsEmpty (liftDigraph G c).RootedEulerianTour := ⟨fun t ↦ hN ((card_liftedEdge G c)
      ▸ Fintype.card_pos_iff.mpr t.isEulerianCycle.nonempty_edge)⟩
    have _ := emptyZero c (Nat.eq_zero_of_not_pos hN); exact Equiv.equivOfIsEmpty _ _
noncomputable instance instFiniteCircuitSetOfClassLen (c : Chain1 G) :
    Finite (circuitSetOfClassLen G c (edgeNorm G c)) :=
  Finite.of_injective (fun C : CSet G c ↦ (rootedEulerianTourEquivCircuitPerm G c).symm
    (C, fun _ ↦ 1)) fun _ _ h ↦ congrArg Prod.fst
      ((rootedEulerianTourEquivCircuitPerm G c).symm.injective h)
noncomputable instance instFintypeCircuitSetOfClassLen (c : Chain1 G) :
    Fintype (circuitSetOfClassLen G c (edgeNorm G c)) := Fintype.ofFinite _

/-- Natural-number BEST product formula without division (`T:BEST`, `L422`). -/
theorem card_circuitSetOfClassLen_mul_prod_factorial (c : Chain1 G) :
    Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) * ∏ e : c.support,
      (c e.1).natAbs.factorial = edgeNorm G c * liftEulerianCycleCount G c := by
  classical
  have h := (Fintype.card_congr (rootedEulerianTourEquivCircuitPerm G c)).symm.trans
    (Fintype.card_congr (DirectedMultigraph.RootedEulerianTour.equivProd (liftDigraph G c)))
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_prod, card_liftedEdge,
    ← liftEulerianCycleCount_def] at h; simpa only [Fintype.card_perm, Fintype.card_fin] using h
private theorem prodEdgeEq [Fintype G.edgeSet] (c : Chain1 G) :
    ∏ e : G.edgeSet, (c ((canonOrientEquiv G).symm e)).natAbs.factorial =
      ∏ e : c.support, (c e.1).natAbs.factorial := by
  let _ : Fintype (canonOrient G) := Fintype.ofEquiv G.edgeSet (canonOrientEquiv G).symm
  rw [Fintype.prod_equiv (canonOrientEquiv G).symm _ (fun e : canonOrient G ↦
    (c e).natAbs.factorial) fun _ ↦ rfl, Finset.prod_coe_sort c.support fun e ↦
    (c e).natAbs.factorial, ← Finset.prod_subset (Finset.subset_univ c.support) fun e _ he ↦ by
    rw [Finsupp.notMem_support_iff.mp he, Int.natAbs_zero, Nat.factorial_zero]]

/-- Natural-number BEST product formula indexed over `G.edgeSet` (`T:BEST`, `L422`). -/
theorem card_circuitSetOfClassLen_mul_prod_factorial_edgeSet [Fintype G.edgeSet] (c : Chain1 G) :
    Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) *
        ∏ e : G.edgeSet, (c ((canonOrientEquiv G).symm e)).natAbs.factorial =
      edgeNorm G c * liftEulerianCycleCount G c :=
  by rw [prodEdgeEq G c]; exact card_circuitSetOfClassLen_mul_prod_factorial G c

/-- Eulerian cycle count on `liftDigraph G α` via `det(L_α^{red(w)}(G))` (`T:BEST`). -/
theorem liftEulerianCycleCount_eq_det_mul_prod [Fintype G.toSerreGraph.V]
    [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet] {c : Chain1 G}
    (hc : IsFlow G c) (w : G.toSerreGraph.V) :
    (liftEulerianCycleCount G c : ℤ) = (reducedWeightedLaplacian G c w).det *
      ∏ v : G.toSerreGraph.V, (((alphaOutDeg G c v).toNat - 1).factorial : ℤ) := by
  classical
  rw [liftEulerianCycleCount_eq_univ, card_eulerianCycle (univLiftDigraph G c)
    ((isFlow_iff_univLiftDigraph_isBalanced G c).mp hc).2 hc.univLiftDigraph_outdeg_pos w,
    Nat.cast_mul, Nat.cast_prod, ← arborescenceWeightSum_one (univLiftDigraph G c),
    ← det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum _ _ w,
    ← reducedWeightedLaplacian_eq_submatrix]
  simp_rw [← univLiftDigraph_outdeg, Int.toNat_natCast]

/-- Division-free integer form of the Generalized BEST Theorem (`T:BEST`, `L415`). -/
theorem int_card_circuitSetOfClassLen_mul_prod_factorial [Fintype G.toSerreGraph.V]
    [DecidableEq G.toSerreGraph.V] [Fintype G.edgeSet] {c : Chain1 G}
    (hc : IsFlow G c) (w : G.toSerreGraph.V) :
    (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℤ) *
        ∏ e : G.edgeSet, ((c ((canonOrientEquiv G).symm e)).natAbs.factorial : ℤ) =
      (edgeNorm G c : ℤ) * (reducedWeightedLaplacian G c w).det *
        ∏ v : G.toSerreGraph.V, (((alphaOutDeg G c v).toNat - 1).factorial : ℤ) := by
  have h := congrArg ((↑) : ℕ → ℤ) (card_circuitSetOfClassLen_mul_prod_factorial_edgeSet G c)
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, liftEulerianCycleCount_eq_det_mul_prod G hc w]
    at h; rw [h]; ring

/-- First equality of the Generalized BEST Theorem (`T:BEST`, `L414`), indexed by `c.support`. -/
theorem card_circuitSetOfClassLen_eq_mul_eulerianCycleCount_support (c : Chain1 G) :
    (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℝ) =
      (edgeNorm G c : ℝ) * (liftEulerianCycleCount G c : ℝ) *
        ∏ e : c.support, (((c e.1).natAbs.factorial : ℝ))⁻¹ := by
  rw [Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ (Finset.prod_pos fun _ _ ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  exact_mod_cast card_circuitSetOfClassLen_mul_prod_factorial G c

/-- First equality of the Generalized BEST Theorem (`T:BEST`, `L414`). -/
theorem card_circuitSetOfClassLen_eq_mul_eulerianCycleCount [Fintype G.edgeSet] (c : Chain1 G) :
    (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℝ) =
      (edgeNorm G c : ℝ) * (liftEulerianCycleCount G c : ℝ) *
        ∏ e : G.edgeSet, (((c ((canonOrientEquiv G).symm e)).natAbs.factorial : ℝ))⁻¹ := by
  rw [card_circuitSetOfClassLen_eq_mul_eulerianCycleCount_support G c, Finset.prod_inv_distrib,
    Finset.prod_inv_distrib]; congr 2; exact_mod_cast (prodEdgeEq G c).symm

/-- **Generalized BEST Theorem (`T:BEST`, `L411--423`)**: for a flow `α` on `G` and `w ∈ V(G)`,
`|C_G(α, ‖α‖)| = ‖α‖ · det(L_α^{red(w)}(G)) · ∏_v (deg^+_α(v) - 1)! · ∏_e (deg_α(e)!)⁻¹`. -/
theorem generalized_best_theorem [Fintype G.toSerreGraph.V] [DecidableEq G.toSerreGraph.V]
    [Fintype G.edgeSet] {c : Chain1 G} (hc : IsFlow G c) (w : G.toSerreGraph.V) :
    (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℝ) =
      (edgeNorm G c : ℝ) * ((reducedWeightedLaplacian G c w).det : ℝ) *
        (∏ v : G.toSerreGraph.V, (((alphaOutDeg G c v).toNat - 1).factorial : ℝ)) *
        (∏ e : G.edgeSet, (((c ((canonOrientEquiv G).symm e)).natAbs.factorial : ℝ))⁻¹) := by
  rw [Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ (Finset.prod_pos fun _ _ ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  exact_mod_cast int_card_circuitSetOfClassLen_mul_prod_factorial G hc w
end
end BestFiber

/-! ### Restriction to `supp(α)` for Connected Non-Universal Circulations (`L425--427`) -/

section SupportRestriction
variable {α : Type u} {β : Type v}
private noncomputable abbrev SG (G : Graph α β) (c : Chain1 G) := suppGraph G c
private noncomputable def toGEdge {G : Graph α β} {c : Chain1 G} (e : (SG G c).edgeSet) :
    G.edgeSet := ⟨e.1, suppEdges_subset_edgeSet G c (edgeSet_suppGraph G c ▸ e.2)⟩
private def sameOrient {G : Graph α β} (c : Chain1 G) (e : (SG G c).edgeSet) : Prop :=
  (G.toSerreGraph.src (toGEdge e, true)).1 = ((SG G c).toSerreGraph.src (e, true)).1 ∧
    (G.toSerreGraph.tgt (toGEdge e, true)).1 = ((SG G c).toSerreGraph.tgt (e, true)).1
private theorem circuitRed {G' : Graph α β} (C : Circuit G') :
    C.darts.IsChain fun d₁ d₂ ↦ d₂ ≠ G'.toSerreGraph.rev d₁ :=
  C.darts_def ▸ (Path.isReduced_iff_isChain _ C.path).mp C.isReduced

/-- Canonical injective Serre-graph embedding `(suppGraph G c).toSerreGraph → G.toSerreGraph`. -/
noncomputable def suppGraphSerreHom (G : Graph α β) (c : Chain1 G) :
    (suppGraph G c).toSerreGraph.Hom G.toSerreGraph where
  mapV v := ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩
  mapE d := @ite G.toSerreGraph.E (sameOrient c d.1) (Classical.propDecidable _)
    (toGEdge d.1, d.2) (toGEdge d.1, !d.2)
  map_src := fun ⟨e, b⟩ ↦ by
    have hdisj := (G.toSerreGraph_isLink (toGEdge e, true)
      ⟨_, (suppGraph_le G c).vertexSet_mono ((SG G c).toSerreGraph.src (e, true)).2⟩
      ⟨_, (suppGraph_le G c).vertexSet_mono ((SG G c).toSerreGraph.tgt (e, true)).2⟩).mp
      ((suppGraph_le G c).isLink_mono (((SG G c).toSerreGraph_isLink (e, true) _ _).mpr
        (.inl ⟨rfl, rfl⟩)))
    apply Subtype.ext; dsimp only; split_ifs with hs
    · cases b <;> [rw [srcFalse G _, srcFalse (SG G c) e]; skip] <;> [exact hs.2; exact hs.1]
    · exact hdisj.elim (fun hs' ↦ absurd ⟨congrArg (·.1) hs'.1, congrArg (·.1) hs'.2⟩ hs)
        fun hf ↦ by cases b <;> [rw [Bool.not_false, srcFalse _ e]; rw [Bool.not_true,
          srcFalse G _]] <;> [exact congrArg (·.1) hf.1; exact congrArg (·.1) hf.2]
  map_rev := fun _ ↦ by simp only [Graph.toSerreGraph_rev]; split_ifs <;> simp
theorem suppGraphSerreHom_mapV (G : Graph α β) (c : Chain1 G)
    (v : (suppGraph G c).toSerreGraph.V) : ((suppGraphSerreHom G c).mapV v).1 = v.1 := by
  rw [suppGraphSerreHom]
theorem suppGraphSerreHom_mapE_edge (G : Graph α β) (c : Chain1 G)
    (d : (suppGraph G c).toSerreGraph.E) : ((suppGraphSerreHom G c).mapE d).1.1 = d.1.1 := by
  rw [suppGraphSerreHom]; dsimp; split_ifs <;> rfl
theorem suppGraphSerreHom_injective_mapV (G : Graph α β) (c : Chain1 G) :
    Function.Injective (suppGraphSerreHom G c).mapV := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
theorem suppGraphSerreHom_injective_mapE (G : Graph α β) (c : Chain1 G) :
    Function.Injective (suppGraphSerreHom G c).mapE := fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ heq ↦ by
  have he : e₁ = e₂ := Subtype.ext ((suppGraphSerreHom_mapE_edge G c (e₁, b₁)).symm.trans
    ((congrArg (·.1.1) heq).trans (suppGraphSerreHom_mapE_edge G c (e₂, b₂))))
  subst he; rw [suppGraphSerreHom] at heq; dsimp at heq; have h' := congrArg Prod.snd heq
  split_ifs at h' <;> cases b₁ <;> cases b₂ <;> simp_all
private noncomputable def preD {G : Graph α β} (c : Chain1 G) {d : G.toSerreGraph.E}
    (hd : d.1.1 ∈ suppEdges G c) : (SG G c).toSerreGraph.E :=
  let eH : (SG G c).edgeSet := ⟨d.1.1, edgeSet_suppGraph G c ▸ hd⟩
  (eH, @ite Bool (sameOrient c eH) (Classical.propDecidable _) d.2 (!d.2))
private theorem preDSpec {G : Graph α β} (c : Chain1 G) {d : G.toSerreGraph.E}
    (hd : d.1.1 ∈ suppEdges G c) : (suppGraphSerreHom G c).mapE (preD c hd) = d := by
  rw [suppGraphSerreHom, preD]; dsimp; split_ifs <;> exact Prod.ext (Subtype.ext rfl) (by simp)
theorem exists_suppGraphSerreHom_mapE_of_mem (G : Graph α β) (c : Chain1 G) {d : G.toSerreGraph.E}
    (hd : d.1.1 ∈ suppEdges G c) : ∃ dH : (suppGraph G c).toSerreGraph.E,
    (suppGraphSerreHom G c).mapE dH = d := ⟨preD c hd, preDSpec c hd⟩
private theorem memSuppOfEdge {G : Graph α β} {c : Chain1 G} (e : (SG G c).edgeSet) :
    ⟨(toGEdge e, true), rfl⟩ ∈ c.support := Finsupp.mem_support_iff.mpr fun h0 ↦ by
  obtain ⟨⟨e', b⟩, he', hp⟩ := (mem_suppEdges_iff G c e.1).mp (edgeSet_suppGraph G c ▸ e.2)
  have he : e' = toGEdge e := Subtype.ext he'
  cases b <;> [rw [dartDeg_false, he, h0] at hp; rw [dartDeg_true, he, h0] at hp] <;> omega

/-- Restriction of `α ∈ C_1(G, ℤ)` to its support subgraph `supp(α)` (`L425--427`). -/
noncomputable def restrictChainToSupp (G : Graph α β) (c : Chain1 G) :
    Chain1 (suppGraph G c) := by
  classical
  exact Finsupp.onFinset (c.support.attach.image fun x ↦ ⟨(⟨x.1.1.1.1, edgeSet_suppGraph G c ▸
    (mem_suppEdges_iff G c x.1.1.1.1).mpr ⟨posD c x, by dsimp only [posD]; split_ifs <;> simp,
      (posDDeg c x).2⟩⟩, true), rfl⟩) (fun eH ↦ dartDeg G c ((suppGraphSerreHom G c).mapE eH.1))
    fun eH _ ↦ Finset.mem_image.mpr ⟨⟨⟨(toGEdge eH.1.1, true), rfl⟩, memSuppOfEdge eH.1.1⟩,
      Finset.mem_attach _ _, Subtype.ext (Prod.ext (Subtype.ext rfl) eH.2.symm)⟩
private noncomputable abbrev RC (G : Graph α β) (c : Chain1 G) := restrictChainToSupp G c
@[simp] theorem restrictChainToSupp_apply (G : Graph α β) (c : Chain1 G)
    (eH : canonOrient (suppGraph G c)) :
    restrictChainToSupp G c eH = dartDeg G c ((suppGraphSerreHom G c).mapE eH.1) := by
  rw [restrictChainToSupp, Finsupp.onFinset_apply]
theorem dartDeg_restrictChainToSupp (G : Graph α β) (c : Chain1 G)
    (dH : (suppGraph G c).toSerreGraph.E) : dartDeg (suppGraph G c) (restrictChainToSupp G c)
      dH = dartDeg G c ((suppGraphSerreHom G c).mapE dH) := by
  rcases dH with ⟨eH, _ | _⟩ <;> [rw [show (eH, false) = (SG G c).toSerreGraph.rev (eH, true) by
    simp, (suppGraphSerreHom G c).map_rev, dartDeg_rev, dartDeg_rev]; skip]
  all_goals rw [dartDeg_true, restrictChainToSupp_apply]

/-- Equivalence between lifted edges on `supp(α)` and on `G`. -/
noncomputable def liftedEdgeSuppEquiv (G : Graph α β) (c : Chain1 G) :
    LiftedEdge (suppGraph G c) (restrictChainToSupp G c) ≃ LiftedEdge G c where
  toFun lH := ⟨(suppGraphSerreHom G c).mapE lH.dart, dartDeg_restrictChainToSupp G c lH.dart ▸
    lH.pos, lH.copy.cast (by rw [dartDeg_restrictChainToSupp])⟩
  invFun lG := ⟨preD c ((mem_suppEdges_iff G c lG.dart.1.1).mpr ⟨lG.dart, rfl, lG.pos⟩),
    by rw [dartDeg_restrictChainToSupp, preDSpec]; exact lG.pos,
    lG.copy.cast (by rw [dartDeg_restrictChainToSupp, preDSpec])⟩
  left_inv lH := LiftedEdge.ext (suppGraphSerreHom_injective_mapE G c (by rw [preDSpec]))
    ((Fin.heq_ext_iff (by simp only [dartDeg_restrictChainToSupp, preDSpec])).mpr rfl)
  right_inv lG := leExt G (by dsimp; exact preDSpec c _) rfl
theorem edgeNorm_restrictChainToSupp (G : Graph α β) (c : Chain1 G) : edgeNorm (suppGraph G c)
    (restrictChainToSupp G c) = edgeNorm G c := (card_liftedEdge _ _).symm.trans
  ((Fintype.card_congr (liftedEdgeSuppEquiv G c)).trans (card_liftedEdge G c))

/-- Restricting `α` to `supp(α)` always yields a universal `1`-chain (`L425--427`). -/
theorem restrictChainToSupp_isUniversal (G : Graph α β) (c : Chain1 G) :
    IsUniversal (suppGraph G c) (restrictChainToSupp G c) := by
  rw [isUniversal_def]
  have hmem e (he : e ∈ E(SG G c)) : e ∈ suppEdges (SG G c) (RC G c) := by
    obtain ⟨_, hde, hpos⟩ := (mem_suppEdges_iff G c e).mp (edgeSet_suppGraph G c ▸ he)
    exact (mem_suppEdges_iff (SG G c) (RC G c) e).mpr ⟨preD c (hde ▸ edgeSet_suppGraph G c ▸ he),
      (suppGraphSerreHom_mapE_edge G c _).symm.trans ((congrArg (·.1.1) (preDSpec c _)).trans
        hde), by rw [dartDeg_restrictChainToSupp, preDSpec]; exact hpos⟩
  apply Graph.Compatible.ext _ _ (Graph.Compatible.of_le (suppGraph_le (SG G c) (RC G c)))
  · refine Set.Subset.antisymm (suppGraph_le (SG G c) (RC G c)).vertexSet_mono fun v hv ↦ ?_
    obtain ⟨e, he⟩ := (noIsolatedVertices_def (SG G c)).mp (suppGraph_noIsolated G c) v hv
    have hinc := ((SG G c).mem_incidenceSet v e).mp he
    rw [vertexSet_suppGraph]; exact ⟨e, hmem e hinc.edge_mem, hinc⟩
  · rw [edgeSet_suppGraph]; exact Set.Subset.antisymm (suppEdges_subset_edgeSet _ _) hmem
theorem restrictChainToSupp_mem_H1_iff (G : Graph α β) (c : Chain1 G) :
    restrictChainToSupp G c ∈ H1 (suppGraph G c) ↔ c ∈ H1 G := by
  classical
  rw [← univLiftDigraph_isBalanced_iff (SG G c) (RC G c), ← liftDigraph_isBalanced_iff G c,
    isBalanced_iff, isBalanced_iff]; refine forall_congr' fun v ↦ ?_
  have hc (fH : LiftedEdge (SG G c) (RC G c) → (SG G c).toSerreGraph.V)
      (fG : LiftedEdge G c → V(SG G c))
      (hf : ∀ l, (fH l).1 = (fG (liftedEdgeSuppEquiv G c l)).1) :
      (Finset.univ.filter (fH · = v)).card = (Finset.univ.filter (fG · = v)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr
      (Equiv.subtypeEquiv (liftedEdgeSuppEquiv G c) fun _ ↦ by
        rw [Subtype.ext_iff, Subtype.ext_iff, hf])
  simp only [outdeg_def, outEdges_def, indeg_def, inEdges_def]
  rw [hc (univLiftDigraph _ _).src (liftDigraph G c).src fun l ↦ by
      rw [univLiftDigraph_src, liftDigraph_src_val]
      exact congrArg (·.1) ((suppGraphSerreHom G c).map_src l.dart).symm,
    hc (univLiftDigraph _ _).tgt (liftDigraph G c).tgt fun l ↦ by
      rw [univLiftDigraph_tgt, liftDigraph_tgt_val]
      exact congrArg (·.1) (Hom.map_tgt _ (suppGraphSerreHom G c) l.dart).symm]
theorem restrictChainToSupp_isFlow (G : Graph α β) {c : Chain1 G} (hc : c ∈ H1 G) : IsFlow
    (suppGraph G c) (restrictChainToSupp G c) := (isFlow_iff _ _).mpr
  ⟨restrictChainToSupp_isUniversal G c, (restrictChainToSupp_mem_H1_iff G c).mpr hc⟩
private theorem abEq {G : Graph α β} {c : Chain1 G} (C : Circuit G)
    (CH : Circuit (SG G c)) (hmap : CH.darts.map (suppGraphSerreHom G c).mapE = C.darts) :
    (C.ab = c → CH.ab = RC G c) ∧ (CH.ab = RC G c → C.ab = c) := by
  classical
  let hom := suppGraphSerreHom G c; have hinj := suppGraphSerreHom_injective_mapE G c
  have hdeg dH : dartDeg (SG G c) CH.ab dH = dartDeg G C.ab (hom.mapE dH) := by
    rw [CH.ab_def, C.ab_def, pathDeg, pathDeg, ← CH.darts_def, ← C.darts_def, ← hmap,
      List.count_map_of_injective _ _ hinj, ← hom.map_rev, List.count_map_of_injective _ _ hinj]
  refine ⟨fun hC ↦ ext_dartDeg _ fun dH ↦ by rw [hdeg dH, hC, dartDeg_restrictChainToSupp],
    fun hCH ↦ ext_dartDeg G fun dG ↦ ?_⟩
  by_cases hd : dG.1.1 ∈ suppEdges G c
  · obtain ⟨dH, rfl⟩ := exists_suppGraphSerreHom_mapE_of_mem G c hd
    rw [← hdeg dH, hCH, dartDeg_restrictChainToSupp]
  · have hnot (d : G.toSerreGraph.E) (he : d.1.1 = dG.1.1) (hm : d ∈ C.darts) : False := by
      obtain ⟨dH, _, rfl⟩ := List.mem_map.mp (hmap ▸ hm)
      exact hd (he ▸ suppGraphSerreHom_mapE_edge G c dH ▸ (edgeSet_suppGraph G c ▸ dH.1.2))
    rw [C.ab_def, pathDeg, ← C.darts_def, List.count_eq_zero.mpr (hnot dG rfl),
      List.count_eq_zero.mpr (hnot _ (by rw [G.toSerreGraph_rev])), Int.ofNat_zero, sub_zero]
    by_contra h0; exact hd ((mem_suppEdges_iff G c dG.1.1).mpr ((lt_or_gt_of_ne h0).elim
      (fun h ↦ ⟨dG, rfl, h⟩) fun _ ↦ ⟨G.toSerreGraph.rev dG, by rw [G.toSerreGraph_rev],
        by rw [dartDeg_rev]; omega⟩))
private noncomputable def toSuppCirc {G : Graph α β} (c : Chain1 G) (C : CSet G c) :
    {CH : CSet (SG G c) (RC G c) // CH.1.darts.map (suppGraphSerreHom G c).mapE = C.1.darts} :=
  let hom := suppGraphSerreHom G c; let hinjV := suppGraphSerreHom_injective_mapV G c
  let dsH := C.1.darts.pmap (fun _ hd ↦ preD c hd) fun d hd ↦ (mem_suppEdges_iff G c d.1.1).mpr
    ⟨d, rfl, (mem_alphaOrient_darts_iff G c d).mp ((isAdmissible_def G _ _).mp
      (isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G C.2) d (C.1.darts_def ▸ hd))⟩
  have hmap : dsH.map hom.mapE = C.1.darts := List.ext_getElem (by simp [dsH]) fun _ _ _ ↦ by
    simp only [dsH, List.getElem_map, List.getElem_pmap]; exact preDSpec c _
  have hneH : dsH ≠ [] := fun h ↦ C.1.darts_ne_nil (by rw [← hmap, h, List.map_nil])
  have h12 : hom.mapE (dsH.head hneH) = C.1.darts.head C.1.darts_ne_nil ∧
      hom.mapE (dsH.getLast hneH) = C.1.darts.getLast C.1.darts_ne_nil := by simp [← hmap]
  let CH := Circuit.ofDarts (SG G c) dsH hneH (((List.isChain_map (f := hom.mapE)).mp
      (hmap ▸ C.1.isChain_darts)).imp fun _ _ h ↦ hinjV ((Hom.map_tgt _ hom _).symm.trans
      (h.trans (hom.map_src _)))) (hinjV (by
      rw [← Hom.map_tgt _ hom, ← hom.map_src, h12.2, h12.1]
      exact C.1.getLast_tgt_eq_base.trans C.1.head_src_eq_base.symm))
    (((List.isChain_map (f := hom.mapE)).mp (hmap ▸ circuitRed C.1)).imp fun _ _ h r ↦
      h (by rw [r, hom.map_rev])) fun r ↦ C.1.head_ne_rev_getLast (by
      rw [← h12.1, ← h12.2, r, hom.map_rev])
  have hCH : CH.darts.map hom.mapE = C.1.darts := by simp [CH, hmap]
  ⟨⟨CH, (mem_circuitSetOfClassLen_iff (SG G c) (RC G c) _ CH).mpr ⟨by simp [CH, dsH, cLen C,
    edgeNorm_restrictChainToSupp], (abEq C.1 CH hCH).1 (cAb C)⟩⟩, hCH⟩
private noncomputable def ofSuppCirc {G : Graph α β} (c : Chain1 G)
    (CH : CSet (SG G c) (RC G c)) :
    {C : CSet G c // C.1.darts = CH.1.darts.map (suppGraphSerreHom G c).mapE} :=
  let hom := suppGraphSerreHom G c; let dsG := CH.1.darts.map hom.mapE
  let C := Circuit.ofDarts G dsG (mt List.map_eq_nil_iff.mp CH.1.darts_ne_nil)
    ((List.isChain_map (f := hom.mapE)).mpr (CH.1.isChain_darts.imp fun _ _ h ↦
      (Hom.map_tgt _ hom _).trans ((congrArg hom.mapV h).trans (hom.map_src _).symm)))
    (by simp only [dsG, List.getLast_map, List.head_map, Hom.map_tgt _ hom, hom.map_src,
          CH.1.getLast_tgt_eq_base, CH.1.head_src_eq_base])
    ((List.isChain_map (f := hom.mapE)).mpr ((circuitRed CH.1).imp fun _ _ h hrev ↦
      h (suppGraphSerreHom_injective_mapE G c (by rw [hom.map_rev]; exact hrev))))
    fun h ↦ CH.1.head_ne_rev_getLast (suppGraphSerreHom_injective_mapE G c (by
      simpa only [dsG, List.head_map, List.getLast_map, ← hom.map_rev] using h))
  have hC : C.darts = dsG := by simp [C]
  ⟨⟨C, (mem_circuitSetOfClassLen_iff G c (edgeNorm G c) C).mpr ⟨by simp [C, dsG, cLen CH,
    edgeNorm_restrictChainToSupp], (abEq C CH.1 hC.symm).2 (cAb CH)⟩⟩, hC⟩

/-- Equivalence `C_G(α, ‖α‖) ≃ C_{supp(α)}(α|_{supp(α)}, ‖α|_{supp(α)}‖)` (`Remark`, `L425`). -/
noncomputable def circuitSetOfClassLenSuppEquiv (G : Graph α β) (c : Chain1 G) :
    circuitSetOfClassLen G c (edgeNorm G c) ≃ circuitSetOfClassLen (suppGraph G c)
      (restrictChainToSupp G c) (edgeNorm (suppGraph G c) (restrictChainToSupp G c)) where
  toFun C := (toSuppCirc c C).1; invFun CH := (ofSuppCirc c CH).1
  left_inv C := Subtype.ext (Circuit.ext_darts ((ofSuppCirc c (toSuppCirc c C).1).2.trans
    (toSuppCirc c C).2))
  right_inv CH := Subtype.ext (Circuit.ext_darts ((List.map_injective_iff.mpr
    (suppGraphSerreHom_injective_mapE G c)) ((toSuppCirc c (ofSuppCirc c CH).1).2.trans
      (ofSuppCirc c CH).2)))
theorem card_circuitSetOfClassLen_eq_suppGraph (G : Graph α β) (c : Chain1 G) :
    Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) = Fintype.card (circuitSetOfClassLen
      (suppGraph G c) (restrictChainToSupp G c) (edgeNorm (suppGraph G c)
        (restrictChainToSupp G c))) := Fintype.card_congr (circuitSetOfClassLenSuppEquiv G c)

/-- `suppGraph G c` always has finitely many edges (even when `G` is infinite). -/
theorem suppGraph_finite_edgeSet (G : Graph α β) (c : Chain1 G) : Finite (suppGraph G c).edgeSet
    := Finite.of_injective (fun e ↦ (⟨⟨(toGEdge e, true), rfl⟩, memSuppOfEdge e⟩ : c.support))
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : c.support ↦ x.1.1.1.1) h)

/-- `suppGraph G c` always has finitely many vertices (even when `G` is infinite). -/
theorem suppGraph_finite_vertexSet (G : Graph α β) (c : Chain1 G) :
    Finite (suppGraph G c).toSerreGraph.V := by
  have _ : Finite (SG G c).edgeSet := suppGraph_finite_edgeSet G c
  have _ : Finite (SG G c).toSerreGraph.E := inferInstanceAs (Finite ((SG G c).edgeSet × Bool))
  refine Finite.of_surjective (SG G c).toSerreGraph.src fun v ↦ ?_
  obtain ⟨e, he⟩ := (noIsolatedVertices_def (SG G c)).mp (suppGraph_noIsolated G c) v.1 v.2
  obtain ⟨w, hw⟩ := ((SG G c).mem_incidenceSet v.1 e).mp he
  rcases ((SG G c).toSerreGraph_isLink (⟨e, hw.edge_mem⟩, true) v ⟨w, hw.right_mem⟩).mp hw with
    ⟨hs, _⟩ | ⟨_, ht⟩ <;> [exact ⟨(_, true), hs⟩; exact ⟨(_, false), (srcFalse _ _).trans ht⟩]

/-- **Remark (`L425--427`)**: applying Generalized BEST to `supp(c)` for `c ∈ H_1(G, ℤ)`. -/
theorem card_circuitSetOfClassLen_eq_best_on_suppGraph (G : Graph α β) {c : Chain1 G}
    [Fintype (suppGraph G c).toSerreGraph.V] [DecidableEq (suppGraph G c).toSerreGraph.V]
    [Fintype (suppGraph G c).edgeSet] (hc : c ∈ H1 G) (w : (suppGraph G c).toSerreGraph.V) :
    (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℝ) = (edgeNorm G c : ℝ) *
      ((reducedWeightedLaplacian (suppGraph G c) (restrictChainToSupp G c) w).det : ℝ) *
      (∏ v : (suppGraph G c).toSerreGraph.V,
        (((alphaOutDeg (suppGraph G c) (restrictChainToSupp G c) v).toNat - 1).factorial : ℝ)) *
      (∏ e : (suppGraph G c).edgeSet, (((restrictChainToSupp G c
        ((canonOrientEquiv (suppGraph G c)).symm e)).natAbs.factorial : ℝ))⁻¹) := by
  rw [card_circuitSetOfClassLen_eq_suppGraph G c, generalized_best_theorem (suppGraph G c)
    (restrictChainToSupp_isFlow G hc) w, edgeNorm_restrictChainToSupp]

/-- Existence form of Remark (`L425--427`) for any connected nonzero `c ∈ H_1(G, ℤ)`. -/
theorem exists_best_on_suppGraph_of_isConnected (G : Graph α β) {c : Chain1 G}
    [Fintype (suppGraph G c).toSerreGraph.V] [DecidableEq (suppGraph G c).toSerreGraph.V]
    [Fintype (suppGraph G c).edgeSet] (hc : c ∈ H1 G) (hconn : IsConnected G c) :
    IsFlow (suppGraph G c) (restrictChainToSupp G c) ∧ ∃ w : (suppGraph G c).toSerreGraph.V,
      (Fintype.card (circuitSetOfClassLen G c (edgeNorm G c)) : ℝ) = (edgeNorm G c : ℝ) *
        ((reducedWeightedLaplacian (suppGraph G c) (restrictChainToSupp G c) w).det : ℝ) *
        (∏ v : (suppGraph G c).toSerreGraph.V, (((alphaOutDeg (suppGraph G c)
          (restrictChainToSupp G c) v).toNat - 1).factorial : ℝ)) *
        (∏ e : (suppGraph G c).edgeSet, (((restrictChainToSupp G c
          ((canonOrientEquiv (suppGraph G c)).symm e)).natAbs.factorial : ℝ))⁻¹) :=
  let ⟨w, hw⟩ := ((isConnected_def G c).mp hconn).nonempty; ⟨restrictChainToSupp_isFlow G hc,
    ⟨w, hw⟩, card_circuitSetOfClassLen_eq_best_on_suppGraph G hc ⟨w, hw⟩⟩
end SupportRestriction

/-! ### Concrete `K_4` Example (`L429--431`): `‖α‖ = 10`, `ec = 48`, `|C_{K_4}(α, 10)| = 20` -/

section K4BestExample
private noncomputable def k4Vert4 : Fin 4 → k4Graph.toSerreGraph.V :=
  ![k4Vert 0, k4Graph.toSerreGraph.tgt k4Dart12, k4Graph.toSerreGraph.tgt k4Dart43, k4Vert 3]
private noncomputable def k4Darts6 : Fin 6 → k4Graph.toSerreGraph.E :=
  ![k4Dart12, k4Dart14, k4Dart24, k4Dart31, k4Dart32, k4Dart43]
private def k4SrcIdx : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]
private def k4TgtIdx : Fin 6 → Fin 4 := ![1, 3, 3, 0, 1, 2]
private def k4Deg6 : Fin 6 → ℤ := ![1, 1, 2, 2, 1, 3]
private theorem k4Darts6_endpoints :
    (∀ i, k4Graph.toSerreGraph.src (k4Darts6 i) = k4Vert4 (k4SrcIdx i)) ∧
      (∀ i, k4Graph.toSerreGraph.tgt (k4Darts6 i) = k4Vert4 (k4TgtIdx i)) := by
  have hP1 := k4P1.isChain_darts; have hC := k4C.isChain_darts
  simp only [k4P1_darts, k4C_darts, List.isChain_cons_cons, List.isChain_singleton, and_true]
    at hP1 hC; rcases hP1 with ⟨h14_43, h43_31, h31_12, h12_24, h24_43, _⟩
  rcases hC with ⟨_, _, _, _, _, _, _, h43_32, h32_24⟩
  have ⟨h0s, h0t⟩ : k4Graph.toSerreGraph.src k4Dart14 = k4Vert 0 ∧
      k4Graph.toSerreGraph.tgt k4Dart31 = k4Vert 0 :=
    ⟨by rw [← k4P1_base, ← k4P1.head_src_eq_base]; simp [k4P1_darts],
     by rw [← k4P1_base, ← k4P1.getLast_tgt_eq_base]; simp [k4P1_darts]⟩
  have h3s : k4Graph.toSerreGraph.src k4Dart43 = k4Vert 3 :=
    k4P2_base ▸ ((PartialOrient.mem_outDarts_iff _ _ _).mp k4Dart43_mem_k4Rem_outDarts).2
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> first
    | rfl | exact h31_12.symm.trans h0t | exact h0s | exact h12_24.symm | exact h43_31.symm
    | exact h43_32.symm | exact h3s | exact h14_43.trans h3s | exact h24_43.trans h3s
    | exact h0t | exact h32_24.trans h12_24.symm
private theorem k4Darts6_deg : ∀ i : Fin 6, dartDeg k4Graph k4Alpha (k4Darts6 i) = k4Deg6 i
  | 0 => k4Alpha_dartDeg_12 | 1 => k4Alpha_dartDeg_14 | 2 => k4Alpha_dartDeg_24
  | 3 => k4Alpha_dartDeg_31 | 4 => k4Alpha_dartDeg_32 | 5 => k4Alpha_dartDeg_43
private theorem k4_src_ne_tgt (d : k4Graph.toSerreGraph.E) :
    k4Graph.toSerreGraph.src d ≠ k4Graph.toSerreGraph.tgt d := fun h ↦ ((k4Graph_isLink _ _ _).mp
  ((k4Graph.toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩))).1 (congrArg Subtype.val h)
private theorem k4Vert4_inj : Function.Injective k4Vert4 := by
  have h (k : Fin 6) : k4Vert4 (k4SrcIdx k) ≠ k4Vert4 (k4TgtIdx k) := by
    rw [← k4Darts6_endpoints.1 k, ← k4Darts6_endpoints.2 k]; exact k4_src_ne_tgt _
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [k4SrcIdx, k4TgtIdx]
noncomputable instance instFintypeK4Vert : Fintype k4Graph.toSerreGraph.V :=
  Fintype.ofEquiv (Fin 4) ⟨k4Vert, (·.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instDecidableEqK4Vert : DecidableEq k4Graph.toSerreGraph.V := Subtype.instDecidableEq
/-- Vertex enumeration `(k4Vert 0, tgt k4Dart12, tgt k4Dart43, k4Vert 3)` of `K_4`. -/
noncomputable def k4VertEquiv : Fin 4 ≃ k4Graph.toSerreGraph.V := Equiv.ofBijective k4Vert4
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨k4Vert4_inj, (Fintype.card_fin 4).trans
    (Fintype.card_congr ⟨k4Vert, (·.1), fun _ ↦ rfl, fun _ ↦ rfl⟩).symm⟩)
private theorem k4Darts6_edge_inj : Function.Injective fun i ↦ (k4Darts6 i).1 := by
  have hsym i : (k4Darts6 i).1.1 = s((k4Vert4 (k4SrcIdx i)).1, (k4Vert4 (k4TgtIdx i)).1) := by
    have hl := (k4Graph.toSerreGraph_isLink (k4Darts6 i) _ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [k4Graph_isLink] at hl; rw [hl.2, k4Darts6_endpoints.1, k4Darts6_endpoints.2]
  intro i j hij; rcases Sym2.eq_iff.mp ((hsym i).symm.trans ((congrArg (·.1) hij).trans
    (hsym j))) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [have := k4Vert4_inj (Subtype.ext h1);
      have := k4Vert4_inj (Subtype.ext h1)] <;> have := k4Vert4_inj (Subtype.ext h2) <;>
    fin_cases i <;> fin_cases j <;> simp_all [k4SrcIdx, k4TgtIdx]
noncomputable instance instFintypeK4Edge : Fintype k4Graph.edgeSet :=
  Fintype.ofEquiv {e : Sym2 (Fin 4) // ¬ e.IsDiag}
    (Equiv.subtypeEquivRight fun _ ↦ by rw [k4Graph_edgeSet]; rfl)
private noncomputable def k4EdgeEquiv : Fin 6 ≃ k4Graph.edgeSet := Equiv.ofBijective
  (fun i ↦ (k4Darts6 i).1) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨k4Darts6_edge_inj,
    by rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeEquivRight fun (e : Sym2 _) ↦
      show e ∈ k4Graph.edgeSet ↔ ¬e.IsDiag by rw [k4Graph_edgeSet]; rfl)]; decide⟩)
private theorem k4_mem_alphaOrient_iff (d : k4Graph.toSerreGraph.E) :
    d ∈ (alphaOrient k4Graph k4Alpha).darts ↔ ∃ i : Fin 6, d = k4Darts6 i := by
  refine ⟨fun hd ↦ ?_, fun ⟨i, hi⟩ ↦ by
    rw [hi, mem_alphaOrient_darts_iff, k4Darts6_deg]; fin_cases i <;> decide⟩
  obtain ⟨i, hi⟩ := k4EdgeEquiv.surjective d.1; refine (Bool.eq_or_eq_not d.2
    (k4Darts6 i).2).elim (fun hb ↦ ⟨i, Prod.ext hi.symm hb⟩) fun hb ↦ False.elim (by
      rw [show d = k4Graph.toSerreGraph.rev (k4Darts6 i) from Prod.ext hi.symm
        (by simp [Graph.toSerreGraph_rev, hb]), mem_alphaOrient_darts_iff, dartDeg_rev,
          k4Darts6_deg] at hd
      fin_cases i <;> revert hd <;> decide)
private theorem sumK4Filt (P : k4Graph.toSerreGraph.E → Prop) [DecidablePred P] :
    ∑ d ∈ @Finset.filter k4Graph.toSerreGraph.E (fun d ↦ d ∈ (alphaOrient k4Graph k4Alpha).darts
        ∧ P d) (Classical.decPred _) (@Finset.univ (k4Graph.edgeSet × Bool) inferInstance),
      dartDeg k4Graph k4Alpha d = ∑ i : Fin 6, if P (k4Darts6 i) then k4Deg6 i else 0 := by
  rw [← Finset.sum_filter]; exact (Finset.sum_bij (fun i _ ↦ k4Darts6 i) (fun i hi ↦ memF.mpr
    ⟨@Finset.mem_univ (k4Graph.edgeSet × Bool) inferInstance _, (k4_mem_alphaOrient_iff _).mpr
      ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ k4Darts6_edge_inj
    (congrArg (·.1) h)) (fun d hd ↦ by
      obtain ⟨i, rfl⟩ := (k4_mem_alphaOrient_iff d).mp (memF.mp hd).2.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (memF.mp hd).2.2⟩, rfl⟩)
    fun i _ ↦ (k4Darts6_deg i).symm).symm
private theorem weightedLaplacian_k4Alpha_entry (i j : Fin 4) :
    weightedLaplacian k4Graph k4Alpha (k4VertEquiv i) (k4VertEquiv j) =
      (!![2, -1, 0, -1; 0, 2, 0, -2; -2, -1, 3, 0; 0, 0, -3, 3] : Matrix (Fin 4) (Fin 4) ℤ)
        i j := by
  by_cases hij : i = j <;> [(subst hij; rw [weightedLaplacian_apply_self]);
    rw [weightedLaplacian_apply_ne _ _ (k4VertEquiv.injective.ne hij)]] <;>
    (rw [sumK4Filt]; simp only [k4Darts6_endpoints.1, k4Darts6_endpoints.2, show ∀ k,
      k4VertEquiv k = k4Vert4 k from fun _ ↦ rfl, k4Vert4_inj.eq_iff, k4Vert4_inj.ne_iff,
      Fin.sum_univ_six]) <;> [fin_cases i; (fin_cases i <;> fin_cases j)] <;>
    first | exact absurd rfl hij | decide

/-- Directed out-degree of `k4Alpha` equals the diagonal entry of `L_α(K_4)` (`L430`). -/
theorem alphaOutDeg_k4Alpha_eq_weightedLaplacian (v : k4Graph.toSerreGraph.V) :
    alphaOutDeg k4Graph k4Alpha v = weightedLaplacian k4Graph k4Alpha v v := by
  rw [← univLiftDigraph_outdeg, weightedLaplacian_eq_outLaplacianMatrix, outLaplacianMatrix_apply]
  simp only [ite_true, Finset.sum_const, nsmul_eq_mul, mul_one, outdeg_def]
  rw [Finset.filter_eq_empty_iff.mpr fun l hl h ↦ k4_src_ne_tgt l.dart (by simp_all
    [mem_outEdges, univLiftDigraph_src, univLiftDigraph_tgt]), Finset.card_empty]; simp

/-- Out-degrees of `k4Alpha` on `k4VertEquiv` are `2, 2, 3, 3` (`L430`). -/
theorem alphaOutDeg_k4Alpha_apply (i : Fin 4) : alphaOutDeg k4Graph k4Alpha (k4VertEquiv i)
    = (![2, 2, 3, 3] : Fin 4 → ℤ) i := (alphaOutDeg_k4Alpha_eq_weightedLaplacian _).trans
  ((weightedLaplacian_k4Alpha_entry i i).trans (by fin_cases i <;> rfl))

/-- Vertex out-degree factorial product `∏_v (deg^+_α(v) - 1)! = 4` for `k4Alpha` (`L430`). -/
theorem prod_outDeg_factorial_k4Alpha :
    ∏ v : k4Graph.toSerreGraph.V, ((alphaOutDeg k4Graph k4Alpha v).toNat - 1).factorial = 4 := by
  rw [← Fintype.prod_equiv k4VertEquiv _ _ fun _ ↦ rfl]
  simp only [alphaOutDeg_k4Alpha_apply, Fin.prod_univ_four]; decide

/-- Edge multiplicity factorial product `∏_e deg_α(e)! = 24` for `k4Alpha` (`L430`). -/
theorem prod_edge_factorial_k4Alpha : ∏ e : k4Graph.edgeSet,
    (k4Alpha ((canonOrientEquiv k4Graph).symm e)).natAbs.factorial = 24 := by
  rw [← Fintype.prod_equiv k4EdgeEquiv _ _ fun _ ↦ rfl]
  have hdeg (i : Fin 6) : (k4Alpha ((canonOrientEquiv k4Graph).symm (k4EdgeEquiv i))).natAbs =
      (k4Deg6 i).natAbs := by
    rw [← dartDeg_pos k4Graph k4Alpha, canonOrientEquiv_symm_apply, ← k4Darts6_deg i]
    cases hb : (k4Darts6 i).2 <;> [rw [← Int.natAbs_neg, ← dartDeg_rev]; skip] <;>
      exact congrArg Int.natAbs (congrArg _ (Prod.ext rfl (by simp [hb])))
  simp only [hdeg, Fin.prod_univ_six]; decide
private noncomputable def k4SubVertEquiv :
    Fin 3 ≃ {v : k4Graph.toSerreGraph.V // v ≠ k4Vert 0} :=
  have hne {v : k4Graph.toSerreGraph.V} (hv : v ≠ k4Vert 0) : k4VertEquiv.symm v ≠ 0 :=
    k4VertEquiv.symm_apply_eq.not.mpr hv
  ⟨fun k ↦ ⟨k4VertEquiv k.succ, k4VertEquiv.injective.ne (Fin.succ_ne_zero k)⟩,
   fun v ↦ ⟨(k4VertEquiv.symm v.1).1 - 1, by have := hne v.2; omega⟩, fun k ↦ Fin.ext (by simp),
   fun v ↦ Subtype.ext (by have := hne v.2; exact
     (congrArg k4VertEquiv (Fin.ext (by dsimp; omega))).trans (Equiv.apply_symm_apply _ _))⟩

/-- Reduced weighted Laplacian determinant `det(L_α^{red(v_1)}(K_4)) = 12` (`L430`). -/
theorem det_reducedWeightedLaplacian_k4Alpha :
    (reducedWeightedLaplacian k4Graph k4Alpha (k4Vert 0)).det = 12 := by
  rw [← Matrix.det_submatrix_equiv_self k4SubVertEquiv]
  have hm : (reducedWeightedLaplacian k4Graph k4Alpha (k4Vert 0)).submatrix k4SubVertEquiv
      k4SubVertEquiv = !![2, 0, -2; -1, 3, 0; 0, -3, 3] := by
    ext i j; simp only [Matrix.submatrix_apply, reducedWeightedLaplacian_apply]
    change weightedLaplacian k4Graph k4Alpha (k4VertEquiv i.succ) (k4VertEquiv j.succ) = _
    rw [weightedLaplacian_k4Alpha_entry]; fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.det_fin_three]; decide
private theorem prod_outDeg_z :
    ∏ v : k4Graph.toSerreGraph.V, (((alphaOutDeg k4Graph k4Alpha v).toNat - 1).factorial : ℤ) =
      4 := by exact_mod_cast prod_outDeg_factorial_k4Alpha

/-- `ec(\widetilde{K_4(α)}, \widetilde{\mfrako(α)}) = 48` (`Example`, `L430`). -/
theorem liftEulerianCycleCount_k4Alpha_eq_48 : liftEulerianCycleCount k4Graph k4Alpha = 48 := by
  have h := liftEulerianCycleCount_eq_det_mul_prod k4Graph k4Alpha_isFlow (k4Vert 0)
  rw [det_reducedWeightedLaplacian_k4Alpha, prod_outDeg_z] at h; omega
noncomputable instance instFintypeK4CircuitSet10 :
    Fintype (circuitSetOfClassLen k4Graph k4Alpha 10) := k4Alpha_edgeNorm ▸ inferInstance

/-- **Example (`L429--431`)**: `|C_{K_4}(α, 10)| = 20` via Generalized BEST (`T:BEST`). -/
theorem card_circuitSetOfClassLen_k4Alpha_eq_20 :
    Fintype.card (circuitSetOfClassLen k4Graph k4Alpha 10) = 20 := by
  have h := int_card_circuitSetOfClassLen_mul_prod_factorial k4Graph k4Alpha_isFlow (k4Vert 0)
  have he : ∏ e, ((k4Alpha ((canonOrientEquiv k4Graph).symm e)).natAbs.factorial : ℤ) = 24 := by
    exact_mod_cast prod_edge_factorial_k4Alpha
  rw [show (edgeNorm k4Graph k4Alpha : ℤ) = 10 from by rw [k4Alpha_edgeNorm]; rfl,
    det_reducedWeightedLaplacian_k4Alpha, he, prod_outDeg_z] at h
  rw [show Fintype.card (circuitSetOfClassLen k4Graph k4Alpha 10) = Fintype.card
    (circuitSetOfClassLen k4Graph k4Alpha (edgeNorm k4Graph k4Alpha)) from
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [k4Alpha_edgeNorm])]; omega
end K4BestExample
end Papers.arxiv_2503_09087
