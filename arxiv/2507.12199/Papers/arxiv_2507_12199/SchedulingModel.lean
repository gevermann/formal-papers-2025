module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2507_12199.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stage-2 Gate Scheduling Integer Program and Vizing Layer Sufficiency

This module formalizes the second stage of the two-step commuting-gate qubit routing procedure from
Section 2 and Section 5.3 of `arXiv:2507.12199v1`: converting a Token Meeting Problem (TMP) swap
solution `S : Solution H A` into a depth-minimal routed quantum circuit `FullSolution H A` by
scheduling every algorithm gate into either an existing swap layer or an inserted gate-only layer.

## Main declarations

- `Papers.arxiv_2507_12199.executableSubgraph`: hardware subgraph `H_t ≤ H` of gates executable
  under token allocation `f_t`.
- `Papers.arxiv_2507_12199.candNewSteps`, `candSwapSteps`: candidate step sets `T_{pq}` and
  `T^s_{pq}` for scheduling gate `e` into a new layer or swap layer.
- `Papers.arxiv_2507_12199.vizingLayerBound`, `edgeColorClass`, `isMatchingSet_edgeColorClass`,
  `exists_properEdgeColoring_le_executableSubgraph`, `exists_properEdgeColoring_active_le_min`:
  Vizing `Δ(H_t) + 1` edge-coloring sufficiency and hardware-matching color classes.
- `Papers.arxiv_2507_12199.IsFeasibleSchedule`, `IsFeasibleScheduleLiteral`,
  `IsFeasibleScheduleUnsorted`, `scheduleAddedLayers`: Stage-2 scheduling integer program `(9)` and
  symmetry-breaking equivalence (`exists_isFeasibleSchedule_of_unsorted`).
- `Papers.arxiv_2507_12199.exists_isFeasibleSchedule`: unconditional feasibility of `(9)` for
  every finite swap solution `S`.
- `Papers.arxiv_2507_12199.scheduleToFullSolution`, `IsScheduledExtension`,
  `exists_isFeasibleSchedule_of_isScheduledExtension`, `minScheduledDepth_eq`: circuit conversion,
  swap-optimality preservation, and exact depth optimality among scheduled extensions.

## Source correspondence

- Two-stage routing overview, swap-count optimality preservation, and minimum-depth conversion
  (`content.tex` lines 234–240): `scheduleToFullSolution`, `numSwaps_scheduleToFullSolution`,
  `numSwaps_scheduleToFullSolution_eq_minSwaps`, `minScheduledDepth_eq`.
- Executable subgraphs `H_t`, candidate step sets `T_{pq}`, `T^s_{pq}`, and Vizing's `Δ(H_t) + 1`
  empty-layer bound (`content.tex` lines 1015–1026): `executableSubgraph`, `candNewSteps`,
  `candSwapSteps`, `candNewSteps_nonempty_of_mem_edgeSet`, `vizingLayerBound`,
  `exists_properEdgeColoring_le_executableSubgraph`.
- Scheduling integer program `model:4model` (`(9a)–(9h)`, `content.tex` lines 1027–1066):
  `IsFeasibleSchedule`, `IsFeasibleScheduleLiteral` (recording literal `t ∈ [T]` in `(9e)` on line
  1048 alongside `[T + 1]` in `IsFeasibleSchedule` and proving identical feasibility and optimal
  objective values via `exists_isFeasibleSchedule_of_unsorted`), `scheduleAddedLayers`,
  `exists_isFeasibleSchedule`, `IsScheduledExtension`,
  `exists_isFeasibleSchedule_of_isScheduledExtension`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open SimpleGraph

/-! ### Executable Hardware Subgraphs and Candidate Step Sets -/

section ExecutableSubgraph

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

/-- The hardware subgraph `H_t ≤ H` of physical edges `{i, j}` that are both edges of `H` and pull
back under the evolved token allocation `f_t` to algorithm gates of `A`. -/
def executableSubgraph (S : Solution H A) (t : Fin (S.numSteps + 1)) : SimpleGraph V where
  Adj i j := H.Adj i j ∧
    A.Adj ((stepBijection S.init S.matchings t.1).symm i)
      ((stepBijection S.init S.matchings t.1).symm j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `executableSubgraph`. -/
theorem executableSubgraph_def (S : Solution H A) (t : Fin (S.numSteps + 1)) :
    executableSubgraph S t =
      { Adj := fun i j ↦ H.Adj i j ∧
          A.Adj ((stepBijection S.init S.matchings t.1).symm i)
            ((stepBijection S.init S.matchings t.1).symm j)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.1⟩ } := by rfl

/-- Adjacency characterization in `executableSubgraph S t`. -/
@[simp, grind =]
theorem executableSubgraph_adj (S : Solution H A) (t : Fin (S.numSteps + 1)) (i j : V) :
    (executableSubgraph S t).Adj i j ↔ H.Adj i j ∧
      A.Adj ((stepBijection S.init S.matchings t.1).symm i)
        ((stepBijection S.init S.matchings t.1).symm j) := by rfl

/-- Every executable subgraph `executableSubgraph S t` is a spanning subgraph of `H`. -/
theorem executableSubgraph_le (S : Solution H A) (t : Fin (S.numSteps + 1)) :
    executableSubgraph S t ≤ H :=
  fun _ _ h ↦ h.1

/-- Adjacency in `executableSubgraph S t` on images under
`stepBijection S.init S.matchings t.1`. -/
theorem executableSubgraph_adj_map_iff (S : Solution H A) (t : Fin (S.numSteps + 1)) (p q : Q) :
    (executableSubgraph S t).Adj (stepBijection S.init S.matchings t.1 p)
        (stepBijection S.init S.matchings t.1 q) ↔
      H.Adj (stepBijection S.init S.matchings t.1 p)
        (stepBijection S.init S.matchings t.1 q) ∧ A.Adj p q := by
  simp

/-- Edge-set membership in `executableSubgraph S t` for a mapped token pair `e : Sym2 Q`. -/
theorem mem_edgeSet_executableSubgraph_map_iff (S : Solution H A) (t : Fin (S.numSteps + 1))
    (e : Sym2 Q) :
    Sym2.map (stepBijection S.init S.matchings t.1) e ∈ (executableSubgraph S t).edgeSet ↔
      Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet ∧ e ∈ A.edgeSet := by
  induction e using Sym2.ind with | _ p q => simp

/-- Candidate step indices `t : Fin (S.numSteps + 1)` at which `e : Sym2 Q` maps onto a hardware
edge of `H` and can be scheduled in an inserted gate-only layer at block `t`. -/
noncomputable def candNewSteps (S : Solution H A) (e : Sym2 Q) : Finset (Fin (S.numSteps + 1)) :=
  @Finset.filter (Fin (S.numSteps + 1))
    (fun t ↦ Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional expansion of `candNewSteps`. -/
theorem candNewSteps_def (S : Solution H A) (e : Sym2 Q) :
    candNewSteps S e = @Finset.filter (Fin (S.numSteps + 1))
      (fun t ↦ Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

/-- Membership characterization for `candNewSteps`. -/
@[simp, grind =]
theorem mem_candNewSteps_iff (S : Solution H A) (e : Sym2 Q) (t : Fin (S.numSteps + 1)) :
    t ∈ candNewSteps S e ↔ Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet := by
  simp [candNewSteps]

/-- Candidate swap-step indices `t : Fin S.numSteps` at which `e : Sym2 Q` maps onto an edge of
`H` that is vertex-disjoint from every swap edge in `S.matchings[t.1]`. -/
noncomputable def candSwapSteps (S : Solution H A) (e : Sym2 Q) : Finset (Fin S.numSteps) :=
  @Finset.filter (Fin S.numSteps)
    (fun t ↦ Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet ∧
      ∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
        ∀ v ∈ m, v ∉ Sym2.map (stepBijection S.init S.matchings t.1) e)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional expansion of `candSwapSteps`. -/
theorem candSwapSteps_def (S : Solution H A) (e : Sym2 Q) :
    candSwapSteps S e = @Finset.filter (Fin S.numSteps)
      (fun t ↦ Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet ∧
        ∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
          ∀ v ∈ m, v ∉ Sym2.map (stepBijection S.init S.matchings t.1) e)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

/-- Membership characterization for `candSwapSteps`. -/
@[simp, grind =]
theorem mem_candSwapSteps_iff (S : Solution H A) (e : Sym2 Q) (t : Fin S.numSteps) :
    t ∈ candSwapSteps S e ↔
      Sym2.map (stepBijection S.init S.matchings t.1) e ∈ H.edgeSet ∧
        ∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
          ∀ v ∈ m, v ∉ Sym2.map (stepBijection S.init S.matchings t.1) e := by
  simp [candSwapSteps]

/-- Every candidate swap step `t ∈ candSwapSteps S e` gives a candidate new-layer step
`t.castSucc ∈ candNewSteps S e`. -/
theorem castSucc_mem_candNewSteps_of_mem_candSwapSteps (S : Solution H A) {e : Sym2 Q}
    {t : Fin S.numSteps} (ht : t ∈ candSwapSteps S e) : t.castSucc ∈ candNewSteps S e :=
  (mem_candNewSteps_iff S e t.castSucc).mpr ((mem_candSwapSteps_iff S e t).mp ht).1

/-- Every algorithm gate `e ∈ A.edgeSet` has at least one executable step `t ∈ candNewSteps S e`. -/
theorem candNewSteps_nonempty_of_mem_edgeSet (S : Solution H A) {e : Sym2 Q} (he : e ∈ A.edgeSet) :
    (candNewSteps S e).Nonempty := by
  induction e using Sym2.ind with
  | _ p q =>
    obtain ⟨t, ht, hadj⟩ := S.adj_cond ((A.mem_edgeSet).mp he)
    have ht' : t < S.numSteps + 1 := by rw [S.numSteps_def]; omega
    exact ⟨⟨t, ht'⟩, (mem_candNewSteps_iff S s(p, q) ⟨t, ht'⟩).mpr (by simpa using hadj)⟩

end ExecutableSubgraph

/-! ### Vizing's Theorem Sufficiency of `Δ(H_t) + 1` Empty Layers -/

section VizingLayers

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

private theorem maxDegree_congr_dec [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    (let _ := d₁; G.maxDegree) = (let _ := d₂; G.maxDegree) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

/-- Vizing's upper bound `Δ(H_t) + 1` on the number of gate-only layers needed at block `t`. -/
noncomputable def vizingLayerBound [Fintype V] (S : Solution H A)
    (t : Fin (S.numSteps + 1)) : ℕ :=
  let _ : DecidableRel (executableSubgraph S t).Adj := Classical.decRel _
  (executableSubgraph S t).maxDegree + 1

/-- Agreement of `vizingLayerBound S t` with `(executableSubgraph S t).maxDegree + 1` for any
`DecidableRel` instance on `(executableSubgraph S t).Adj`. -/
theorem vizingLayerBound_def [Fintype V] (S : Solution H A) (t : Fin (S.numSteps + 1))
    [inst : DecidableRel (executableSubgraph S t).Adj] :
    vizingLayerBound S t = (executableSubgraph S t).maxDegree + 1 := by
  dsimp only [vizingLayerBound]
  rw [maxDegree_congr_dec (executableSubgraph S t) _ inst]

/-- The Vizing layer bound `Δ(H_t) + 1` is always strictly positive. -/
theorem vizingLayerBound_pos [Fintype V] (S : Solution H A) (t : Fin (S.numSteps + 1)) :
    0 < vizingLayerBound S t :=
  Nat.succ_pos _

/-- Finite edge set of color class `b` of an edge labeling `c : G.EdgeLabeling α` on a finite
vertex type `V`. -/
noncomputable def edgeColorClass [Fintype V] (G : SimpleGraph V) {α : Type*}
    (c : G.EdgeLabeling α) (b : α) : Finset (Sym2 V) :=
  let _ : DecidableEq V := Classical.decEq V
  @Finset.filter (Sym2 V) (fun e ↦ ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = b)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional expansion of `edgeColorClass`. -/
theorem edgeColorClass_def [Fintype V] (G : SimpleGraph V) {α : Type*}
    (c : G.EdgeLabeling α) (b : α) :
    edgeColorClass G c b =
      (let _ : DecidableEq V := Classical.decEq V
       @Finset.filter (Sym2 V) (fun e ↦ ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = b)
         (fun _ ↦ Classical.propDecidable _) Finset.univ) := by rfl

/-- Membership characterization for `edgeColorClass G c b`. -/
@[simp, grind =]
theorem mem_edgeColorClass_iff [Fintype V] (G : SimpleGraph V) {α : Type*}
    (c : G.EdgeLabeling α) (b : α) (e : Sym2 V) :
    e ∈ edgeColorClass G c b ↔ ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = b := by
  let _ : DecidableEq V := Classical.decEq V
  change e ∈ @Finset.filter (Sym2 V) (fun e ↦ ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = b)
    (fun _ ↦ Classical.propDecidable _) Finset.univ ↔ _
  simp

/-- Nonemptiness of `edgeColorClass G c b` characterizes active colors of `c`. -/
@[simp, grind =]
theorem edgeColorClass_nonempty_iff [Fintype V] (G : SimpleGraph V) {α : Type*}
    (c : G.EdgeLabeling α) (b : α) :
    (edgeColorClass G c b).Nonempty ↔ ∃ e : G.edgeSet, c e = b := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨heG, hc⟩ := (mem_edgeColorClass_iff G c b e).mp he
    exact ⟨⟨e, heG⟩, hc⟩
  · rintro ⟨⟨e, heG⟩, hc⟩
    exact ⟨e, (mem_edgeColorClass_iff G c b e).mpr ⟨heG, hc⟩⟩

/-- Every color class of a proper edge coloring of `G ≤ H` is a valid edge matching in `H`. -/
theorem isMatchingSet_edgeColorClass [Fintype V] {G : SimpleGraph V} {α : Type*} (hGH : G ≤ H)
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (b : α) :
    IsMatchingSet H (edgeColorClass G c b) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · obtain ⟨heG, _⟩ := (mem_edgeColorClass_iff G c b e).mp he
    exact SimpleGraph.edgeSet_mono hGH heG
  · obtain ⟨he₁G, hc₁⟩ := (mem_edgeColorClass_iff G c b e₁).mp he₁
    obtain ⟨he₂G, hc₂⟩ := (mem_edgeColorClass_iff G c b e₂).mp he₂
    have hne' : (⟨e₁, he₁G⟩ : G.edgeSet) ≠ ⟨e₂, he₂G⟩ := fun h ↦ hne (congrArg Subtype.val h)
    exact hc (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne', v, hv₁, hv₂⟩) (hc₁.trans hc₂.symm)

/-- By Vizing's theorem, every spanning subgraph `G ≤ executableSubgraph S t` admits a proper edge
coloring with `vizingLayerBound S t = Δ(H_t) + 1` colors whose color classes are matchings in `H`.
-/
theorem exists_properEdgeColoring_le_executableSubgraph [Fintype V] (S : Solution H A)
    (t : Fin (S.numSteps + 1)) {G : SimpleGraph V} (hG : G ≤ executableSubgraph S t) :
    ∃ c : G.EdgeLabeling (Fin (vizingLayerBound S t)),
      G.IsProperEdgeColoring c ∧
        ∀ b : Fin (vizingLayerBound S t), IsMatchingSet H (edgeColorClass G c b) := by
  let _ : DecidableRel (executableSubgraph S t).Adj := Classical.decRel _
  have hcol : (executableSubgraph S t).lineGraph.Colorable (vizingLayerBound S t) := by
    rw [vizingLayerBound_def]
    exact (executableSubgraph S t).colorable_lineGraph_maxDegree_add_one
  obtain ⟨c₀, hc₀⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  exact ⟨c₀.pullback (SimpleGraph.Hom.ofLE hG), hc₀.mono hG,
    fun b ↦ isMatchingSet_edgeColorClass (hG.trans (executableSubgraph_le S t)) (hc₀.mono hG) b⟩

/-- If `G ≤ executableSubgraph S t` admits a proper `k`-edge-coloring, then `G` also admits a
proper `Fin (vizingLayerBound S t)`-edge-coloring with at most `min k (vizingLayerBound S t)`
nonempty color classes. -/
theorem exists_properEdgeColoring_active_le_min [Fintype V] (S : Solution H A)
    (t : Fin (S.numSteps + 1)) {G : SimpleGraph V} (hG : G ≤ executableSubgraph S t) {k : ℕ}
    {c₀ : G.EdgeLabeling (Fin k)} (hc₀ : G.IsProperEdgeColoring c₀) :
    ∃ c : G.EdgeLabeling (Fin (vizingLayerBound S t)),
      G.IsProperEdgeColoring c ∧
        (Finset.univ.filter fun b : Fin (vizingLayerBound S t) ↦
          (edgeColorClass G c b).Nonempty).card ≤ min k (vizingLayerBound S t) := by
  by_cases hk : k ≤ vizingLayerBound S t
  · refine ⟨c₀.compRight (Fin.castLE hk), hc₀.compRight_of_injective (Fin.castLE_injective hk), ?_⟩
    rw [min_eq_left hk]
    have hsub : (Finset.univ.filter fun b : Fin (vizingLayerBound S t) ↦
          (edgeColorClass G (c₀.compRight (Fin.castLE hk)) b).Nonempty) ⊆
        Finset.univ.image (Fin.castLE hk) := fun b hb ↦ by
      rcases (edgeColorClass_nonempty_iff G _ b).mp (Finset.mem_filter.mp hb).2 with ⟨e, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · obtain ⟨c, hc, _⟩ := exists_properEdgeColoring_le_executableSubgraph S t hG
    refine ⟨c, hc, ?_⟩
    rw [min_eq_right (by omega)]
    exact (Finset.card_le_univ _).trans (by simp)

end VizingLayers

/-! ### Stage-2 Gate Scheduling Integer Program -/

section SchedulingIP

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

/-- Core feasibility predicate for the Stage-2 gate scheduling integer program prior to imposing
the symmetry-breaking layer ordering on `u`. -/
def IsFeasibleScheduleUnsorted [Fintype V] [Fintype Q] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aSwap : A.edgeSet → Fin S.numSteps → ℤ) : Prop :=
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  (∀ (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)), u t b = 0 ∨ u t b = 1) ∧
  (∀ (e : A.edgeSet) (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)),
    (aNew e t b = 0 ∨ aNew e t b = 1) ∧ (aNew e t b = 1 → t ∈ candNewSteps S e.1)) ∧
  (∀ (e : A.edgeSet) (t : Fin S.numSteps),
    (aSwap e t = 0 ∨ aSwap e t = 1) ∧ (aSwap e t = 1 → t ∈ candSwapSteps S e.1)) ∧
  (∀ e : A.edgeSet,
    (∑ t ∈ candSwapSteps S e.1, aSwap e t) +
      (∑ t ∈ candNewSteps S e.1, ∑ b : Fin (vizingLayerBound S t), aNew e t b) = 1) ∧
  (∀ (p : Q) (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)),
    (∑ e ∈ Finset.univ.filter (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candNewSteps S e.1),
      aNew e t b) ≤ u t b) ∧
  (∀ (t : Fin S.numSteps) (p : Q),
    (∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
      stepBijection S.init S.matchings t.1 p ∉ m) →
      (∑ e ∈ Finset.univ.filter (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1),
        aSwap e t) ≤ 1)

/-- Stage-2 scheduling feasibility predicate imposing the symmetry-breaking ordering
`u_{t, b+1} ≤ u_{t, b}` across the first `S.numSteps` blocks (`t < S.numSteps`). -/
def IsFeasibleScheduleLiteral [Fintype V] [Fintype Q] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aSwap : A.edgeSet → Fin S.numSteps → ℤ) : Prop :=
  IsFeasibleScheduleUnsorted S u aNew aSwap ∧
    ∀ (t : Fin S.numSteps) (b : ℕ) (hb : b + 1 < vizingLayerBound S t.castSucc),
      u t.castSucc ⟨b + 1, hb⟩ ≤ u t.castSucc ⟨b, Nat.lt_of_succ_lt hb⟩

/-- Feasibility predicate for the Stage-2 gate scheduling integer program, including binary
domains, candidate-step support conditions, exact single-layer gate assignment, hardware matching
and layer-usage linking in new and swap layers, and symmetry-breaking ordering on `u`. -/
def IsFeasibleSchedule [Fintype V] [Fintype Q] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aSwap : A.edgeSet → Fin S.numSteps → ℤ) : Prop :=
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  (∀ (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)), u t b = 0 ∨ u t b = 1) ∧
  (∀ (e : A.edgeSet) (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)),
    (aNew e t b = 0 ∨ aNew e t b = 1) ∧ (aNew e t b = 1 → t ∈ candNewSteps S e.1)) ∧
  (∀ (e : A.edgeSet) (t : Fin S.numSteps),
    (aSwap e t = 0 ∨ aSwap e t = 1) ∧ (aSwap e t = 1 → t ∈ candSwapSteps S e.1)) ∧
  (∀ e : A.edgeSet,
    (∑ t ∈ candSwapSteps S e.1, aSwap e t) +
      (∑ t ∈ candNewSteps S e.1, ∑ b : Fin (vizingLayerBound S t), aNew e t b) = 1) ∧
  (∀ (p : Q) (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)),
    (∑ e ∈ Finset.univ.filter (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candNewSteps S e.1),
      aNew e t b) ≤ u t b) ∧
  (∀ (t : Fin S.numSteps) (p : Q),
    (∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
      stepBijection S.init S.matchings t.1 p ∉ m) →
      (∑ e ∈ Finset.univ.filter (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1),
        aSwap e t) ≤ 1) ∧
  (∀ (t : Fin (S.numSteps + 1)) (b : ℕ) (hb : b + 1 < vizingLayerBound S t),
    u t ⟨b + 1, hb⟩ ≤ u t ⟨b, Nat.lt_of_succ_lt hb⟩)

/-- Decomposition of `IsFeasibleSchedule` into `IsFeasibleScheduleUnsorted` and symmetry-breaking
ordering across all `S.numSteps + 1` blocks. -/
theorem isFeasibleSchedule_iff_unsorted_and_ordered [Fintype V] [Fintype Q] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (aSwap : A.edgeSet → Fin S.numSteps → ℤ) :
    IsFeasibleSchedule S u aNew aSwap ↔
      IsFeasibleScheduleUnsorted S u aNew aSwap ∧
        ∀ (t : Fin (S.numSteps + 1)) (b : ℕ) (hb : b + 1 < vizingLayerBound S t),
          u t ⟨b + 1, hb⟩ ≤ u t ⟨b, Nat.lt_of_succ_lt hb⟩ := by
  simp only [IsFeasibleSchedule, IsFeasibleScheduleUnsorted]
  tauto

/-- Every `IsFeasibleSchedule` satisfies `IsFeasibleScheduleLiteral`. -/
theorem IsFeasibleSchedule.to_literal [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (h : IsFeasibleSchedule S u aNew aSwap) :
    IsFeasibleScheduleLiteral S u aNew aSwap := by
  obtain ⟨huns, hord⟩ := (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp h
  exact ⟨huns, fun t b hb ↦ hord t.castSucc b hb⟩

/-- Every `IsFeasibleScheduleLiteral` satisfies `IsFeasibleScheduleUnsorted`. -/
theorem IsFeasibleScheduleLiteral.to_unsorted [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (h : IsFeasibleScheduleLiteral S u aNew aSwap) :
    IsFeasibleScheduleUnsorted S u aNew aSwap :=
  h.1

/-- Total number of newly inserted gate-only layers `∑_t ∑_b u_{t, b}` of a schedule `u`. -/
noncomputable def scheduleAddedLayers [Fintype V] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ) : ℕ :=
  ∑ t : Fin (S.numSteps + 1), ∑ b : Fin (vizingLayerBound S t), (u t b).toNat

/-- Definitional expansion of `scheduleAddedLayers`. -/
theorem scheduleAddedLayers_def [Fintype V] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ) :
    scheduleAddedLayers S u =
      ∑ t : Fin (S.numSteps + 1), ∑ b : Fin (vizingLayerBound S t), (u t b).toNat := by rfl

/-- For binary layer variables `u_{t, b} ∈ {0, 1}`, casting `scheduleAddedLayers S u` to `ℤ`
recovers the exact integer linear objective `∑_t ∑_b u_{t, b}` without truncation. -/
theorem coe_scheduleAddedLayers_eq_sum [Fintype V] (S : Solution H A)
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    (hu : ∀ t b, u t b = 0 ∨ u t b = 1) :
    (scheduleAddedLayers S u : ℤ) =
      ∑ t : Fin (S.numSteps + 1), ∑ b : Fin (vizingLayerBound S t), u t b := by
  rw [scheduleAddedLayers_def]
  push_cast
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases hu t b with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Permuting layer indices within each block `t` via `Tuple.sortDesc` converts any unsorted
feasible schedule into a symmetry-broken `IsFeasibleSchedule` with identical `scheduleAddedLayers`.
-/
theorem exists_isFeasibleSchedule_of_unsorted [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (h : IsFeasibleScheduleUnsorted S u aNew aSwap) :
    ∃ (u' : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
      (aNew' : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ),
      IsFeasibleSchedule S u' aNew' aSwap ∧ scheduleAddedLayers S u' = scheduleAddedLayers S u := by
  let π : ∀ t : Fin (S.numSteps + 1), Equiv.Perm (Fin (vizingLayerBound S t)) :=
    fun t ↦ Tuple.sortDesc (u t)
  let u' : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ := fun t b ↦ u t (π t b)
  let aNew' : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ :=
    fun e t b ↦ aNew e t (π t b)
  obtain ⟨hu, haNew, haSwap, hgate, hnewM, hswapM⟩ := h
  refine ⟨u', aNew', (isFeasibleSchedule_iff_unsorted_and_ordered S u' aNew' aSwap).mpr
    ⟨⟨fun t b ↦ hu t (π t b), fun e t b ↦ haNew e t (π t b), haSwap, ?_,
      fun p t b ↦ hnewM p t (π t b), hswapM⟩, ?_⟩, ?_⟩
  · intro e
    have hsum : ∀ t ∈ candNewSteps S e.1,
        (∑ b : Fin (vizingLayerBound S t), aNew' e t b) =
          ∑ b : Fin (vizingLayerBound S t), aNew e t b :=
      fun t _ ↦ Equiv.sum_comp (π t) (aNew e t)
    rw [Finset.sum_congr rfl hsum]
    exact hgate e
  · intro t b hb
    exact Tuple.antitone_sortDesc (u t) (Fin.mk_le_mk.mpr (Nat.le_succ b))
  · rw [scheduleAddedLayers_def, scheduleAddedLayers_def]
    exact Finset.sum_congr rfl fun t _ ↦ Equiv.sum_comp (π t) (fun b ↦ (u t b).toNat)

end SchedulingIP

/-! ### Unconditional Feasibility, Circuit Reconstruction, and Depth Optimality -/

section FeasibilityAndOptimality

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

private def buildCircuitLayers :
    (ms : List (Finset (Sym2 V))) →
    (Fin (ms.length + 1) → List (Finset (Sym2 V))) →
    (Fin ms.length → Finset (Sym2 V)) →
    List (Finset (Sym2 V) × Finset (Sym2 V))
  | [], pre, _ => (pre 0).map (fun C ↦ (∅, C))
  | M :: ms, pre, atSwap =>
      (pre 0).map (fun C ↦ (∅, C)) ++ [(M, atSwap 0)] ++
        buildCircuitLayers ms (fun t ↦ pre t.succ) (fun t ↦ atSwap t.succ)

private theorem length_buildCircuitLayers (ms : List (Finset (Sym2 V)))
    (pre : Fin (ms.length + 1) → List (Finset (Sym2 V)))
    (atSwap : Fin ms.length → Finset (Sym2 V)) :
    (buildCircuitLayers ms pre atSwap).length =
      ms.length + ∑ t : Fin (ms.length + 1), (pre t).length := by
  induction ms with
  | nil => simp [buildCircuitLayers]
  | cons M ms ih =>
    have hsum : (∑ t : Fin ((M :: ms).length + 1), (pre t).length) =
        (pre 0).length + ∑ t : Fin (ms.length + 1), (pre t.succ).length :=
      Fin.sum_univ_succ (fun t ↦ (pre t).length)
    simp only [buildCircuitLayers, List.length_append, List.length_map, ih]
    rw [hsum]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem sum_card_fst_buildCircuitLayers (ms : List (Finset (Sym2 V)))
    (pre : Fin (ms.length + 1) → List (Finset (Sym2 V)))
    (atSwap : Fin ms.length → Finset (Sym2 V)) :
    ((buildCircuitLayers ms pre atSwap).map fun L ↦ L.1.card).sum =
      (ms.map Finset.card).sum := by
  induction ms with
  | nil => simp [buildCircuitLayers, List.map_map, Function.comp_def]
  | cons M ms ih =>
    simp only [buildCircuitLayers, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil]
    have hzero : (((pre 0).map fun C ↦ ((∅ : Finset (Sym2 V)), C)).map fun L ↦ L.1.card).sum = 0 :=
      by simp [List.map_map, Function.comp_def]
    omega

private theorem mem_buildCircuitLayers_iff (ms : List (Finset (Sym2 V)))
    (pre : Fin (ms.length + 1) → List (Finset (Sym2 V)))
    (atSwap : Fin ms.length → Finset (Sym2 V)) (L : Finset (Sym2 V) × Finset (Sym2 V)) :
    L ∈ buildCircuitLayers ms pre atSwap ↔
      (∃ (t : Fin (ms.length + 1)) (C : Finset (Sym2 V)), C ∈ pre t ∧ L = (∅, C)) ∨
        ∃ t : Fin ms.length, L = (ms[t.1], atSwap t) := by
  induction ms with
  | nil =>
    simp only [buildCircuitLayers, List.mem_map]
    exact ⟨fun ⟨C, hC, hL⟩ ↦ Or.inl ⟨0, C, hC, hL.symm⟩,
      fun h ↦ h.elim (fun ⟨t, C, hC, hL⟩ ↦ ⟨C, Fin.eq_zero t ▸ hC, hL.symm⟩)
        (fun ⟨t, _⟩ ↦ Fin.elim0 t)⟩
  | cons M ms ih =>
    simp only [buildCircuitLayers, List.append_assoc, List.mem_append, List.mem_map,
      List.mem_singleton, ih]
    constructor
    · rintro (⟨C, hC, rfl⟩ | rfl | (⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩))
      · exact Or.inl ⟨0, C, hC, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨t.succ, C, hC, rfl⟩
      · exact Or.inr ⟨t.succ, rfl⟩
    · rintro (⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩)
      · exact Fin.cases (fun hC₀ ↦ Or.inl ⟨C, hC₀, rfl⟩)
          (fun t' hCt' ↦ Or.inr (Or.inr (Or.inl ⟨t', C, hCt', rfl⟩))) t hC
      · exact Fin.cases (Or.inr (Or.inl rfl)) (fun t' ↦ Or.inr (Or.inr (Or.inr ⟨t', rfl⟩))) t

private theorem stepBijection_replicate_empty_append_of_le (f₁ : Q ≃ V) (d : ℕ)
    (rest : List (Finset (Sym2 V))) {n : ℕ} (hn : n ≤ d) :
    stepBijection f₁ (List.replicate d ∅ ++ rest) n = f₁ := by
  rw [stepBijection_append_of_le f₁ (List.replicate d ∅) rest (by simpa using hn)]
  simpa using stepBijection_append_replicate_empty f₁ [] d n

private theorem stepBijection_replicate_empty_append_add (f₁ : Q ≃ V) (d : ℕ)
    (rest : List (Finset (Sym2 V))) (m : ℕ) :
    stepBijection f₁ (List.replicate d ∅ ++ rest) (d + m) = stepBijection f₁ rest m := by
  induction d generalizing f₁ with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, stepBijection_cons_succ,
      matchingPerm_empty]
    have hf : f₁.trans (1 : Equiv.Perm V) = f₁ := by ext; rfl
    rw [hf, ih]

private theorem transport_gate_cov {f₁ f₂ : Q ≃ V} (hf : f₁ = f₂)
    {L₁ L₂ : List (Finset (Sym2 V) × Finset (Sym2 V))} (hL : L₁ = L₂) {p q : Q} :
    (∃ idx : Fin L₁.length,
      s(stepBijection f₁ (L₁.map Prod.fst) idx.1 p,
        stepBijection f₁ (L₁.map Prod.fst) idx.1 q) ∈ (L₁[idx.1]).2) →
    (∃ idx : Fin L₂.length,
      s(stepBijection f₂ (L₂.map Prod.fst) idx.1 p,
        stepBijection f₂ (L₂.map Prod.fst) idx.1 q) ∈ (L₂[idx.1]).2) := by
  subst hf; subst hL; exact id

private theorem exists_gate_prefix_cons_iff (f₁ : Q ≃ V) (g₀ : List (Finset (Sym2 V)))
    (M C₀ : Finset (Sym2 V)) (L' : List (Finset (Sym2 V) × Finset (Sym2 V))) (p q : Q) :
    (∃ idx : Fin (g₀.map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++ ((M, C₀) :: L')).length,
      s(stepBijection f₁
          ((g₀.map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++ ((M, C₀) :: L')).map Prod.fst) idx.1 p,
        stepBijection f₁
          ((g₀.map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++ ((M, C₀) :: L')).map Prod.fst) idx.1 q)
          ∈ ((g₀.map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++ ((M, C₀) :: L'))[idx.1]).2) ↔
      (∃ C ∈ g₀, s(f₁ p, f₁ q) ∈ C) ∨ s(f₁ p, f₁ q) ∈ C₀ ∨
        ∃ idx' : Fin L'.length,
          s(stepBijection (f₁.trans (matchingPerm M)) (L'.map Prod.fst) idx'.1 p,
            stepBijection (f₁.trans (matchingPerm M)) (L'.map Prod.fst) idx'.1 q) ∈
            (L'[idx'.1]).2 := by
  set L := g₀.map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++ ((M, C₀) :: L')
  have hL₀ : (g₀.map fun C ↦ ((∅ : Finset (Sym2 V)), C)).length = g₀.length := List.length_map _
  have hlen : L.length = g₀.length + 1 + L'.length := by simp [L]; omega
  have hfst : L.map Prod.fst = List.replicate g₀.length ∅ ++ (M :: L'.map Prod.fst) := by
    simp [L, List.map_map, Function.comp_def, List.map_const']
  have hleft : ∀ i (hi : i < g₀.length),
      stepBijection f₁ (L.map Prod.fst) i = f₁ ∧ (L[i]'(by omega)).2 = g₀[i] := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · rw [hfst]; exact stepBijection_replicate_empty_append_of_le f₁ g₀.length _ (le_of_lt hi)
    · have hi' : i < (g₀.map fun C ↦ ((∅ : Finset (Sym2 V)), C)).length := hL₀.symm ▸ hi
      simp only [L, List.getElem_append_left hi', List.getElem_map]
  have hmid : stepBijection f₁ (L.map Prod.fst) g₀.length = f₁ ∧
      (L[g₀.length]'(by omega)).2 = C₀ := by
    refine ⟨?_, ?_⟩
    · rw [hfst]; exact stepBijection_replicate_empty_append_of_le f₁ g₀.length _ le_rfl
    · have hle' : (g₀.map fun C ↦ ((∅ : Finset (Sym2 V)), C)).length ≤ g₀.length := hL₀.le
      simp only [L, List.getElem_append_right hle', hL₀, Nat.sub_self, List.getElem_cons_zero]
  have hright : ∀ j (hj : j < L'.length),
      stepBijection f₁ (L.map Prod.fst) (g₀.length + (j + 1)) =
        stepBijection (f₁.trans (matchingPerm M)) (L'.map Prod.fst) j ∧
      (L[g₀.length + (j + 1)]'(by omega)).2 = (L'[j]).2 := fun j hj ↦ by
    refine ⟨?_, ?_⟩
    · rw [hfst, stepBijection_replicate_empty_append_add, stepBijection_cons_succ]
    · have hle' : (g₀.map fun C ↦ ((∅ : Finset (Sym2 V)), C)).length ≤ g₀.length + (j + 1) := by
        omega
      have hsub : g₀.length + (j + 1) - (g₀.map fun C ↦ ((∅ : Finset (Sym2 V)), C)).length =
          j + 1 := by omega
      simp only [L, List.getElem_append_right hle', hsub, List.getElem_cons_succ]
  constructor
  · rintro ⟨⟨idx, hidx⟩, hmem⟩
    have hidx' : idx < g₀.length + 1 + L'.length := hlen ▸ hidx
    by_cases h1 : idx < g₀.length
    · have hl := hleft idx h1
      have hmem' : s(stepBijection f₁ (L.map Prod.fst) idx p,
          stepBijection f₁ (L.map Prod.fst) idx q) ∈ (L[idx]'(by omega)).2 := hmem
      rw [hl.1, hl.2] at hmem'
      exact Or.inl ⟨g₀[idx], List.getElem_mem _, hmem'⟩
    · by_cases h2 : idx = g₀.length
      · subst h2
        have hmem' : s(stepBijection f₁ (L.map Prod.fst) g₀.length p,
            stepBijection f₁ (L.map Prod.fst) g₀.length q) ∈
            (L[g₀.length]'(by omega)).2 := hmem
        rw [hmid.1, hmid.2] at hmem'
        exact Or.inr (Or.inl hmem')
      · let j := idx - (g₀.length + 1)
        have hj_eq : idx = g₀.length + (j + 1) := by omega
        have hj_lt : j < L'.length := by omega
        have hr := hright j hj_lt
        have hmem' : s(stepBijection f₁ (L.map Prod.fst) (g₀.length + (j + 1)) p,
            stepBijection f₁ (L.map Prod.fst) (g₀.length + (j + 1)) q) ∈
            (L[g₀.length + (j + 1)]'(by omega)).2 := by
          change s(stepBijection f₁ (L.map Prod.fst) idx p,
            stepBijection f₁ (L.map Prod.fst) idx q) ∈ (L[idx]'hidx).2 at hmem
          simpa [← hj_eq] using hmem
        rw [hr.1, hr.2] at hmem'
        exact Or.inr (Or.inr ⟨⟨j, hj_lt⟩, hmem'⟩)
  · rintro (⟨C, hC, hm⟩ | hm | ⟨⟨j, hj⟩, hm⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
      exact ⟨⟨i, hlen ▸ (by omega)⟩, by rw [(hleft i hi).1, (hleft i hi).2]; exact hm⟩
    · exact ⟨⟨g₀.length, hlen ▸ (by omega)⟩, by rw [hmid.1, hmid.2]; exact hm⟩
    · exact ⟨⟨g₀.length + (j + 1), hlen ▸ (by omega)⟩,
        by rw [(hright j hj).1, (hright j hj).2]; exact hm⟩

private theorem exists_gate_buildCircuitLayers_iff (f₁ : Q ≃ V) (ms : List (Finset (Sym2 V)))
    (pre : Fin (ms.length + 1) → List (Finset (Sym2 V)))
    (atSwap : Fin ms.length → Finset (Sym2 V)) (p q : Q) :
    (∃ idx : Fin (buildCircuitLayers ms pre atSwap).length,
      s(stepBijection f₁ ((buildCircuitLayers ms pre atSwap).map Prod.fst) idx.1 p,
        stepBijection f₁ ((buildCircuitLayers ms pre atSwap).map Prod.fst) idx.1 q) ∈
        ((buildCircuitLayers ms pre atSwap)[idx.1]).2) ↔
      (∃ (t : Fin (ms.length + 1)) (C : Finset (Sym2 V)),
        C ∈ pre t ∧ s(stepBijection f₁ ms t.1 p, stepBijection f₁ ms t.1 q) ∈ C) ∨
      (∃ t : Fin ms.length,
        s(stepBijection f₁ ms t.1 p, stepBijection f₁ ms t.1 q) ∈ atSwap t) := by
  induction ms generalizing f₁ with
  | nil =>
    have hfst : ((buildCircuitLayers [] pre atSwap).map Prod.fst) =
        List.replicate (pre 0).length ∅ := by
      simp [buildCircuitLayers, List.map_map, Function.comp_def, List.map_const']
    constructor
    · rintro ⟨⟨i, hi⟩, hmem⟩
      have hlt : i < (pre 0).length := by simpa [buildCircuitLayers] using hi
      have hbij : stepBijection f₁ ((buildCircuitLayers [] pre atSwap).map Prod.fst) i = f₁ := by
        rw [hfst]; simpa using stepBijection_append_replicate_empty f₁ [] (pre 0).length i
      have hget : ((buildCircuitLayers [] pre atSwap)[i]).2 = (pre 0)[i] := by
        simp [buildCircuitLayers]
      rw [hbij, hget] at hmem
      exact Or.inl ⟨0, (pre 0)[i], List.getElem_mem _, by simpa using hmem⟩
    · rintro (⟨t, C, hC, hmem⟩ | ⟨t, _⟩)
      · rw [Fin.eq_zero t] at hC hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
        have hi' : i < (buildCircuitLayers [] pre atSwap).length := by
          simpa [buildCircuitLayers] using hi
        refine ⟨⟨i, hi'⟩, ?_⟩
        have hbij : stepBijection f₁ ((buildCircuitLayers [] pre atSwap).map Prod.fst) i = f₁ := by
          rw [hfst]; simpa using stepBijection_append_replicate_empty f₁ [] (pre 0).length i
        have hget : ((buildCircuitLayers [] pre atSwap)[i]'hi').2 = (pre 0)[i] := by
          simp [buildCircuitLayers]
        rw [hbij, hget]
        simpa using hmem
      · exact Fin.elim0 t
  | cons M ms ih =>
    have hlay : buildCircuitLayers (M :: ms) pre atSwap =
        (pre 0).map (fun C ↦ ((∅ : Finset (Sym2 V)), C)) ++
          ((M, atSwap 0) :: buildCircuitLayers ms (fun t ↦ pre t.succ) (fun t ↦ atSwap t.succ)) :=
      by simp [buildCircuitLayers]
    refine Iff.trans ⟨transport_gate_cov rfl hlay, transport_gate_cov rfl hlay.symm⟩ ?_
    rw [exists_gate_prefix_cons_iff, ih (f₁.trans (matchingPerm M))]
    constructor
    · rintro (⟨C, hC, hm⟩ | hm | (⟨t', C, hC, hm⟩ | ⟨t', hm⟩))
      · exact Or.inl ⟨0, C, hC, by simpa using hm⟩
      · exact Or.inr ⟨0, by simpa using hm⟩
      · exact Or.inl ⟨t'.succ, C, hC, by simpa using hm⟩
      · exact Or.inr ⟨t'.succ, by simpa using hm⟩
    · rintro (⟨t, C, hC, hm⟩ | ⟨t, hm⟩)
      · exact Fin.cases (fun hC₀ hm₀ ↦ Or.inl ⟨C, hC₀, by simpa using hm₀⟩)
          (fun t' hCt' hmt' ↦ Or.inr (Or.inr (Or.inl ⟨t', C, hCt', by simpa using hmt'⟩))) t hC hm
      · exact Fin.cases (fun hm₀ ↦ Or.inr (Or.inl (by simpa using hm₀)))
          (fun t' hmt' ↦ Or.inr (Or.inr (Or.inr ⟨t', by simpa using hmt'⟩))) t hm

/-- Assemble the routed circuit layers obtained from `S : Solution H A` by inserting the gate-only
layers `newGates t` before swap step `t` (`0 ≤ t ≤ S.numSteps`) and placing `swapGates t` into swap
layer `t` (`0 ≤ t < S.numSteps`). -/
def assembleScheduledLayers (S : Solution H A)
    (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
    (swapGates : Fin S.numSteps → Finset (Sym2 V)) :
    List (Finset (Sym2 V) × Finset (Sym2 V)) :=
  buildCircuitLayers S.matchings
    (fun t ↦ newGates (Fin.cast (congrArg (· + 1) S.numSteps_def.symm) t))
    (fun t ↦ swapGates (Fin.cast S.numSteps_def.symm t))

private theorem length_assembleScheduledLayers (S : Solution H A)
    (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
    (swapGates : Fin S.numSteps → Finset (Sym2 V)) :
    (assembleScheduledLayers S newGates swapGates).length =
      S.numSteps + ∑ t : Fin (S.numSteps + 1), (newGates t).length := by
  rw [assembleScheduledLayers, length_buildCircuitLayers]
  have h2 : (∑ t : Fin (S.matchings.length + 1),
      (newGates (Fin.cast (congrArg (· + 1) S.numSteps_def.symm) t)).length) =
      ∑ t : Fin (S.numSteps + 1), (newGates t).length :=
    Equiv.sum_comp (finCongr (congrArg (· + 1) S.numSteps_def.symm)) (fun t ↦ (newGates t).length)
  rw [h2, ← S.numSteps_def]

private theorem mem_assembleScheduledLayers_iff (S : Solution H A)
    (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
    (swapGates : Fin S.numSteps → Finset (Sym2 V))
    (L : Finset (Sym2 V) × Finset (Sym2 V)) :
    L ∈ assembleScheduledLayers S newGates swapGates ↔
      (∃ (t : Fin (S.numSteps + 1)) (C : Finset (Sym2 V)), C ∈ newGates t ∧ L = (∅, C)) ∨
        ∃ t : Fin S.numSteps, L = (S.matchings[t.1]'(S.numSteps_def ▸ t.isLt), swapGates t) := by
  unfold assembleScheduledLayers
  rw [mem_buildCircuitLayers_iff]
  constructor
  · rintro (⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl ⟨Fin.cast (congrArg (· + 1) S.numSteps_def.symm) t, C, hC, rfl⟩
    · exact Or.inr ⟨Fin.cast S.numSteps_def.symm t, rfl⟩
  · rintro (⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inl ⟨Fin.cast (congrArg (· + 1) S.numSteps_def) t, C, by simpa using hC, rfl⟩
    · exact Or.inr ⟨Fin.cast S.numSteps_def t, by simp⟩

private theorem exists_gate_assembleScheduledLayers_iff (S : Solution H A)
    (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
    (swapGates : Fin S.numSteps → Finset (Sym2 V)) (p q : Q) :
    (∃ idx : Fin (assembleScheduledLayers S newGates swapGates).length,
      s(stepBijection S.init ((assembleScheduledLayers S newGates swapGates).map Prod.fst) idx.1 p,
        stepBijection S.init ((assembleScheduledLayers S newGates swapGates).map Prod.fst) idx.1 q)
          ∈ ((assembleScheduledLayers S newGates swapGates)[idx.1]).2) ↔
      (∃ (t : Fin (S.numSteps + 1)) (C : Finset (Sym2 V)),
        C ∈ newGates t ∧
          s(stepBijection S.init S.matchings t.1 p, stepBijection S.init S.matchings t.1 q) ∈ C) ∨
      (∃ t : Fin S.numSteps,
        s(stepBijection S.init S.matchings t.1 p, stepBijection S.init S.matchings t.1 q) ∈
          swapGates t) := by
  unfold assembleScheduledLayers
  rw [exists_gate_buildCircuitLayers_iff]
  constructor
  · rintro (⟨t, C, hC, hm⟩ | ⟨t, hm⟩)
    · exact Or.inl ⟨Fin.cast (congrArg (· + 1) S.numSteps_def.symm) t, C, hC, hm⟩
    · exact Or.inr ⟨Fin.cast S.numSteps_def.symm t, hm⟩
  · rintro (⟨t, C, hC, hm⟩ | ⟨t, hm⟩)
    · exact Or.inl ⟨Fin.cast (congrArg (· + 1) S.numSteps_def) t, C, by simpa using hC, hm⟩
    · exact Or.inr ⟨Fin.cast S.numSteps_def t, by simpa using hm⟩

/-- A full routed circuit `F : FullSolution H A` is a scheduled extension of `S : Solution H A` if
`F` retains `S.init`, inserts blocks `newGates t` of gate-only layers `(∅, G_{t, r})` around the
swap layers `(S.matchings[t], swapGates t)`, and in every circuit layer `L ∈ F.layers` all
scheduled swap and algorithm gates together form a single hardware matching `L.1 ∪ L.2` in `H`. -/
def IsScheduledExtension (S : Solution H A) (F : FullSolution H A) : Prop :=
  let _ : DecidableEq V := Classical.decEq V
  F.init = S.init ∧
    (∀ L ∈ F.layers, IsMatchingSet H (L.1 ∪ L.2)) ∧
    ∃ (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
      (swapGates : Fin S.numSteps → Finset (Sym2 V)),
      F.layers = assembleScheduledLayers S newGates swapGates

/-- Definitional expansion of `IsScheduledExtension`. -/
theorem isScheduledExtension_def (S : Solution H A) (F : FullSolution H A) :
    IsScheduledExtension S F =
      (let _ : DecidableEq V := Classical.decEq V
       F.init = S.init ∧
        (∀ L ∈ F.layers, IsMatchingSet H (L.1 ∪ L.2)) ∧
        ∃ (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
          (swapGates : Fin S.numSteps → Finset (Sym2 V)),
          F.layers = assembleScheduledLayers S newGates swapGates) := by rfl

private theorem union_matching_congr (H : SimpleGraph V) (M₁ M₂ : Finset (Sym2 V))
    (d₁ d₂ : DecidableEq V) :
    (let _ := d₁; IsMatchingSet H (M₁ ∪ M₂)) ↔ (let _ := d₂; IsMatchingSet H (M₁ ∪ M₂)) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

/-- Characterization of `IsScheduledExtension` for any `DecidableEq V` instance. -/
theorem isScheduledExtension_iff [inst : DecidableEq V] (S : Solution H A)
    (F : FullSolution H A) :
    IsScheduledExtension S F ↔
      F.init = S.init ∧
        (∀ L ∈ F.layers, IsMatchingSet H (L.1 ∪ L.2)) ∧
        ∃ (newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)))
          (swapGates : Fin S.numSteps → Finset (Sym2 V)),
          F.layers = assembleScheduledLayers S newGates swapGates := by
  rw [isScheduledExtension_def]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun L _ ↦
    union_matching_congr H L.1 L.2 _ inst

/-- Every scheduled extension `F` of `S` preserves the swap count `F.numSwaps = S.numSwaps`. -/
theorem IsScheduledExtension.numSwaps_eq {S : Solution H A} {F : FullSolution H A}
    (hF : IsScheduledExtension S F) : F.numSwaps = S.numSwaps := by
  obtain ⟨_, _, newGates, swapGates, hlay⟩ := hF
  rw [F.numSwaps_def, S.numSwaps_def, hlay, assembleScheduledLayers,
    sum_card_fst_buildCircuitLayers]

private noncomputable def schedNewLayerSet [Fintype V] [Fintype Q] (S : Solution H A)
    (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (t : Fin (S.numSteps + 1)) (b : Fin (vizingLayerBound S t)) : Finset (Sym2 V) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  (Finset.univ.filter fun e : A.edgeSet ↦ aNew e t b = 1).image
    (fun e ↦ Sym2.map (stepBijection S.init S.matchings t.1) e.1)

private noncomputable def schedSwapLayerSet [Fintype Q] (S : Solution H A)
    (aSwap : A.edgeSet → Fin S.numSteps → ℤ) (t : Fin S.numSteps) : Finset (Sym2 V) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  (Finset.univ.filter fun e : A.edgeSet ↦ aSwap e t = 1).image
    (fun e ↦ Sym2.map (stepBijection S.init S.matchings t.1) e.1)

private noncomputable def schedActiveBlocks [Fintype V] (S : Solution H A)
    (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
    (t : Fin (S.numSteps + 1)) : List (Fin (vizingLayerBound S t)) :=
  (List.finRange (vizingLayerBound S t)).filter (fun b ↦ decide (u t b = 1))

private theorem length_schedActiveBlocks [Fintype V] (S : Solution H A)
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    (hu : ∀ t b, u t b = 0 ∨ u t b = 1) (t : Fin (S.numSteps + 1)) :
    (schedActiveBlocks S u t).length =
      ∑ b : Fin (vizingLayerBound S t), (u t b).toNat := by
  have h1 : ∀ l : List (Fin (vizingLayerBound S t)),
      (l.filter (fun b ↦ decide (u t b = 1))).length =
        (l.map (fun b ↦ if u t b = 1 then (1 : ℕ) else 0)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hx : u t x = 1 <;> simp [hx, ih, Nat.add_comm]
  have hperm : Finset.univ.toList.Perm (List.finRange (vizingLayerBound S t)) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp)
  rw [schedActiveBlocks, h1, ← (hperm.map _).sum_eq, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases hu t b with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem symm_mem_of_mem_map (f : Q ≃ V) {e : Sym2 Q} {v : V}
    (hv : v ∈ Sym2.map f e) : f.symm v ∈ e := by
  rcases Sym2.mem_map.mp hv with ⟨q, hq, rfl⟩
  simpa using hq

private theorem two_le_sum_of_one_of_ne {α : Type*} {s : Finset α}
    {f : α → ℤ} (hnn : ∀ x ∈ s, 0 ≤ f x) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (fa : f a = 1) (fb : f b = 1) : 2 ≤ ∑ x ∈ s, f x := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact (Finset.mem_singleton.mp hx) ▸ hb
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hnn x hx
  rw [Finset.sum_pair hne, fa, fb] at hle
  omega

/-- Reconstruct a full routed quantum circuit `FullSolution H A` from any feasible solution
`(u, aNew, aSwap)` of the Stage-2 gate scheduling integer program. -/
noncomputable def scheduleToFullSolution [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    FullSolution H A where
  init := S.init
  layers := assembleScheduledLayers S
    (fun t ↦ (schedActiveBlocks S u t).map (schedNewLayerSet S aNew t))
    (schedSwapLayerSet S aSwap)
  isMatching_swaps L hL := by
    rw [mem_assembleScheduledLayers_iff] at hL
    rcases hL with ⟨_, _, _, rfl⟩ | ⟨t, rfl⟩
    · exact isMatchingSet_empty H
    · exact S.isMatching _ (List.getElem_mem _)
  isMatching_gates L hL := by
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableEq Q := Classical.decEq Q
    let _ : DecidableRel A.Adj := Classical.decRel A.Adj
    obtain ⟨⟨hu, haNew, haSwap, _, hnewM, hswapM⟩, _⟩ :=
      (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp hsch
    rw [mem_assembleScheduledLayers_iff] at hL
    rcases hL with ⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩
    · rcases List.mem_map.mp hC with ⟨b, _, rfl⟩
      rw [isMatchingSet_iff]
      refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne v hv₁ hv₂ ↦ ?_⟩
      · rcases Finset.mem_image.mp he' with ⟨e, he_filt, rfl⟩
        exact (mem_candNewSteps_iff S e.1 t).mp ((haNew e t b).2 (Finset.mem_filter.mp he_filt).2)
      · rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁_filt, rfl⟩
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂_filt, rfl⟩
        have he₁_1 : aNew e₁ t b = 1 := (Finset.mem_filter.mp he₁_filt).2
        have he₂_1 : aNew e₂ t b = 1 := (Finset.mem_filter.mp he₂_filt).2
        have he_ne : e₁ ≠ e₂ := fun heq ↦ hne (congrArg
          (fun e : A.edgeSet ↦ Sym2.map (stepBijection S.init S.matchings t.1) e.1) heq)
        let p := (stepBijection S.init S.matchings t.1).symm v
        have h2 := two_le_sum_of_one_of_ne
          (s := Finset.univ.filter fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candNewSteps S e.1)
          (f := fun e ↦ aNew e t b)
          (fun e _ ↦ by rcases (haNew e t b).1 with h0 | h1 <;> omega)
          (by simp [p, symm_mem_of_mem_map _ hv₁, (haNew e₁ t b).2 he₁_1])
          (by simp [p, symm_mem_of_mem_map _ hv₂, (haNew e₂ t b).2 he₂_1])
          he_ne he₁_1 he₂_1
        have hle := hnewM p t b
        rcases hu t b with h0 | h1 <;> omega
    · rw [isMatchingSet_iff]
      refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne v hv₁ hv₂ ↦ ?_⟩
      · rcases Finset.mem_image.mp he' with ⟨e, he_filt, rfl⟩
        exact ((mem_candSwapSteps_iff S e.1 t).mp
          ((haSwap e t).2 (Finset.mem_filter.mp he_filt).2)).1
      · rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁_filt, rfl⟩
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂_filt, rfl⟩
        have he₁_1 : aSwap e₁ t = 1 := (Finset.mem_filter.mp he₁_filt).2
        have he₂_1 : aSwap e₂ t = 1 := (Finset.mem_filter.mp he₂_filt).2
        have he_ne : e₁ ≠ e₂ := fun heq ↦ hne (congrArg
          (fun e : A.edgeSet ↦ Sym2.map (stepBijection S.init S.matchings t.1) e.1) heq)
        let p := (stepBijection S.init S.matchings t.1).symm v
        have hc₁ := (mem_candSwapSteps_iff S e₁.1 t).mp ((haSwap e₁ t).2 he₁_1)
        have hnot_swap : ∀ m ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
            stepBijection S.init S.matchings t.1 p ∉ m :=
          fun m hm hfp ↦ hc₁.2 m hm _ hfp (by simpa [p] using hv₁)
        have h2 := two_le_sum_of_one_of_ne
          (s := Finset.univ.filter fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1)
          (f := fun e ↦ aSwap e t)
          (fun e _ ↦ by rcases (haSwap e t).1 with h0 | h1 <;> omega)
          (by simp [p, symm_mem_of_mem_map _ hv₁, (haSwap e₁ t).2 he₁_1])
          (by simp [p, symm_mem_of_mem_map _ hv₂, (haSwap e₂ t).2 he₂_1])
          he_ne he₁_1 he₂_1
        have hle := hswapM t p hnot_swap
        omega
  disjoint_layers L hL := by
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableEq Q := Classical.decEq Q
    let _ : DecidableRel A.Adj := Classical.decRel A.Adj
    obtain ⟨⟨_, _, haSwap, _, _, _⟩, _⟩ :=
      (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp hsch
    rw [mem_assembleScheduledLayers_iff] at hL
    rcases hL with ⟨_, _, _, rfl⟩ | ⟨t, rfl⟩
    · simp
    · refine Finset.disjoint_left.mpr fun e' heM heC ↦ ?_
      rcases Finset.mem_image.mp heC with ⟨⟨e₀, he₀⟩, he_filt, rfl⟩
      have hc := (mem_candSwapSteps_iff S e₀ t).mp
        ((haSwap ⟨e₀, he₀⟩ t).2 (Finset.mem_filter.mp he_filt).2)
      induction e₀ using Sym2.ind with
      | _ p q =>
        exact hc.2 _ heM (stepBijection S.init S.matchings t.1 p)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  gate_coverage p q := by
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableEq Q := Classical.decEq Q
    let _ : DecidableRel A.Adj := Classical.decRel A.Adj
    obtain ⟨⟨hu, haNew, haSwap, hgate, hnewM, _⟩, _⟩ :=
      (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp hsch
    rw [exists_gate_assembleScheduledLayers_iff]
    constructor
    · intro hpq
      let e : A.edgeSet := ⟨s(p, q), (A.mem_edgeSet).mpr hpq⟩
      have hg := hgate e
      by_cases hsw : ∃ t ∈ candSwapSteps S e.1, aSwap e t = 1
      · rcases hsw with ⟨t, _, ht1⟩
        exact Or.inr ⟨t, Finset.mem_image.mpr ⟨e, by simp [ht1], rfl⟩⟩
      · push Not at hsw
        have hsw0 : (∑ t ∈ candSwapSteps S e.1, aSwap e t) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by
            have hne1 := hsw t ht; rcases (haSwap e t).1 with h0 | h1 <;> omega
        rw [hsw0, zero_add] at hg
        have hex_new : ∃ t ∈ candNewSteps S e.1, ∃ b : Fin (vizingLayerBound S t),
            aNew e t b = 1 := by
          by_contra hall; push Not at hall
          have h0 : (∑ t ∈ candNewSteps S e.1, ∑ b : Fin (vizingLayerBound S t), aNew e t b) = 0 :=
            Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun b _ ↦ by
              have hne1 := hall t ht b; rcases (haNew e t b).1 with h0 | h1 <;> omega
          omega
        rcases hex_new with ⟨t, ht_mem, b, hb1⟩
        have hu1 : u t b = 1 := by
          have h1le : 1 ≤ ∑ e' ∈ Finset.univ.filter
              (fun e' : A.edgeSet ↦ p ∈ e'.1 ∧ t ∈ candNewSteps S e'.1), aNew e' t b := by
            have hle' := Finset.single_le_sum (s := Finset.univ.filter
                fun e' : A.edgeSet ↦ p ∈ e'.1 ∧ t ∈ candNewSteps S e'.1)
              (f := fun e' ↦ aNew e' t b)
              (fun e' _ ↦ by rcases (haNew e' t b).1 with h0 | h1 <;> omega)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left p q, ht_mem⟩)
            omega
          have hle := hnewM p t b
          rcases hu t b with h0 | h1 <;> omega
        exact Or.inl ⟨t, schedNewLayerSet S aNew t b,
          List.mem_map_of_mem (by simp [schedActiveBlocks, hu1]),
          Finset.mem_image.mpr ⟨e, by simp [hb1], rfl⟩⟩
    · rintro (⟨t, C, hC, hmem⟩ | ⟨t, hmem⟩)
      · rcases List.mem_map.mp hC with ⟨b, _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩
        have hmap : Sym2.map (stepBijection S.init S.matchings t.1) e.1 =
            Sym2.map (stepBijection S.init S.matchings t.1) s(p, q) := heq
        exact (A.mem_edgeSet).mp
          ((Sym2.map.injective (stepBijection S.init S.matchings t.1).injective hmap) ▸ e.2)
      · rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩
        have hmap : Sym2.map (stepBijection S.init S.matchings t.1) e.1 =
            Sym2.map (stepBijection S.init S.matchings t.1) s(p, q) := heq
        exact (A.mem_edgeSet).mp
          ((Sym2.map.injective (stepBijection S.init S.matchings t.1).injective hmap) ▸ e.2)

/-- Initial qubit allocation of `scheduleToFullSolution hsch` equals `S.init`. -/
@[simp, grind =]
theorem init_scheduleToFullSolution [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    (scheduleToFullSolution hsch).init = S.init := by rfl

/-- Total swap count of `scheduleToFullSolution hsch` equals `S.numSwaps`. -/
@[simp, grind =]
theorem numSwaps_scheduleToFullSolution [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    (scheduleToFullSolution hsch).numSwaps = S.numSwaps := by
  simp [scheduleToFullSolution, assembleScheduledLayers, S.numSwaps_def,
    sum_card_fst_buildCircuitLayers]

/-- Circuit depth of `scheduleToFullSolution hsch` equals `S.numSteps + scheduleAddedLayers S u`. -/
@[simp, grind =]
theorem depth_scheduleToFullSolution [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    (scheduleToFullSolution hsch).depth = S.numSteps + scheduleAddedLayers S u := by
  obtain ⟨huns, _⟩ := (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp hsch
  simp [scheduleToFullSolution, length_assembleScheduledLayers, length_schedActiveBlocks S huns.1,
    scheduleAddedLayers_def]

/-- Whenever `S` is a swap-optimal TMP solution (`S.numSwaps = minSwaps H A`), converting `S` via
any feasible Stage-2 schedule produces a full routed circuit achieving global minimum swap count
`minSwaps H A`. -/
theorem numSwaps_scheduleToFullSolution_eq_minSwaps [Fintype V] [Fintype Q] {S : Solution H A}
    (hopt : (S.numSwaps : ℕ∞) = minSwaps H A)
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    ((scheduleToFullSolution hsch).numSwaps : ℕ∞) = minSwaps H A := by
  rw [numSwaps_scheduleToFullSolution, hopt]

/-- Every full circuit constructed by `scheduleToFullSolution` is a valid scheduled extension of
`S` (`IsScheduledExtension S (scheduleToFullSolution hsch)`). -/
theorem isScheduledExtension_scheduleToFullSolution [Fintype V] [Fintype Q] {S : Solution H A}
    {u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ}
    {aSwap : A.edgeSet → Fin S.numSteps → ℤ} (hsch : IsFeasibleSchedule S u aNew aSwap) :
    IsScheduledExtension S (scheduleToFullSolution hsch) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  let F := scheduleToFullSolution hsch
  have hlay : F.layers = assembleScheduledLayers S
      (fun t ↦ (schedActiveBlocks S u t).map (schedNewLayerSet S aNew t))
      (schedSwapLayerSet S aSwap) := rfl
  refine (isScheduledExtension_iff S F).mpr
    ⟨rfl, ?_, (fun t ↦ (schedActiveBlocks S u t).map (schedNewLayerSet S aNew t)),
      schedSwapLayerSet S aSwap, hlay⟩
  intro L hL
  have hM₁ : IsMatchingSet H L.1 := F.isMatching_swaps L hL
  have hM₂ : IsMatchingSet H L.2 := F.isMatching_gates L hL
  obtain ⟨⟨_, _, haSwap, _, _, _⟩, _⟩ :=
    (isFeasibleSchedule_iff_unsorted_and_ordered S u aNew aSwap).mp hsch
  rw [hlay, mem_assembleScheduledLayers_iff] at hL
  rcases hL with ⟨_, _, _, rfl⟩ | ⟨t, rfl⟩
  · simpa using hM₂
  · have hvd : ∀ e₁ ∈ S.matchings[t.1]'(S.numSteps_def ▸ t.isLt),
        ∀ e₂ ∈ schedSwapLayerSet S aSwap t, ∀ v ∈ e₁, v ∉ e₂ := by
      intro m hm e₂ he₂ v hvm
      rcases Finset.mem_image.mp he₂ with ⟨e, he_filt, rfl⟩
      exact ((mem_candSwapSteps_iff S e.1 t).mp
        ((haSwap e t).2 (Finset.mem_filter.mp he_filt).2)).2 m hm v hvm
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ (Finset.mem_union.mp he).elim hM₁.mem_edgeSet hM₂.mem_edgeSet,
      fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp he₂ with h2 | h2
    · exact hM₁.disjoint_of_ne h1 h2 hne hv₁ hv₂
    · exact hvd e₁ h1 e₂ h2 v hv₁ hv₂
    · exact hvd e₂ h2 e₁ h1 v hv₂ hv₁
    · exact hM₂.disjoint_of_ne h1 h2 hne hv₁ hv₂

private theorem edgeLabel_val_congr [Fintype V] {S : Solution H A}
    {G : Fin (S.numSteps + 1) → SimpleGraph V}
    (c : ∀ t, (G t).EdgeLabeling (Fin (vizingLayerBound S t)))
    {e : Fin (S.numSteps + 1) → Sym2 V} {t₀ t₁ : Fin (S.numSteps + 1)} (ht : t₀ = t₁)
    (h₀ : e t₀ ∈ (G t₀).edgeSet) (h₁ : e t₁ ∈ (G t₁).edgeSet) :
    (c t₀ ⟨e t₀, h₀⟩).1 = (c t₁ ⟨e t₁, h₁⟩).1 := by
  subst ht; rfl

/-- **Vizing Completeness and Depth Optimality of Stage-2 Scheduling.** For every scheduled
extension `F : FullSolution H A` of `S : Solution H A`, there exists a feasible integer solution
`(u, aNew, aSwap)` with `S.numSteps + scheduleAddedLayers S u ≤ F.depth`. -/
theorem exists_isFeasibleSchedule_of_isScheduledExtension [Fintype V] [Fintype Q]
    {S : Solution H A} {F : FullSolution H A} (hF : IsScheduledExtension S F) :
    ∃ (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
      (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
      (aSwap : A.edgeSet → Fin S.numSteps → ℤ),
      IsFeasibleSchedule S u aNew aSwap ∧ S.numSteps + scheduleAddedLayers S u ≤ F.depth := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  obtain ⟨hinit, hunion, newGates, swapGates, hlay⟩ := (isScheduledExtension_iff S F).mp hF
  have hdepth : F.depth = S.numSteps + ∑ t : Fin (S.numSteps + 1), (newGates t).length := by
    rw [F.depth_def, hlay, length_assembleScheduledLayers]
  have hmem_new : ∀ (t : Fin (S.numSteps + 1)) (C : Finset (Sym2 V)),
      C ∈ newGates t → (∅, C) ∈ F.layers := fun t C hC ↦ by
    rw [hlay, mem_assembleScheduledLayers_iff]; exact Or.inl ⟨t, C, hC, rfl⟩
  have hmem_swap : ∀ t : Fin S.numSteps,
      (S.matchings[t.1]'(S.numSteps_def ▸ t.isLt), swapGates t) ∈ F.layers := fun t ↦ by
    rw [hlay, mem_assembleScheduledLayers_iff]; exact Or.inr ⟨t, rfl⟩
  have hcov : ∀ e : A.edgeSet,
      (∃ t : Fin S.numSteps,
        Sym2.map (stepBijection S.init S.matchings t.1) e.1 ∈ swapGates t) ∨
      (∃ (t : Fin (S.numSteps + 1)) (r : Fin (newGates t).length),
        Sym2.map (stepBijection S.init S.matchings t.1) e.1 ∈ (newGates t)[r.1]) := by
    rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ p q =>
      have hg' := transport_gate_cov hinit hlay (F.gate_coverage.mp ((A.mem_edgeSet).mp he₀))
      rcases (exists_gate_assembleScheduledLayers_iff S newGates swapGates p q).mp hg' with
        ⟨t, C, hC, hm⟩ | ⟨t, hm⟩
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hC
        exact Or.inr ⟨t, ⟨r, hr⟩, by simpa using hm⟩
      · exact Or.inl ⟨t, by simpa using hm⟩
  let inSwap : A.edgeSet → Prop := fun e ↦
    ∃ t : Fin S.numSteps, Sym2.map (stepBijection S.init S.matchings t.1) e.1 ∈ swapGates t
  have hinNew_of_not : ∀ e : A.edgeSet, ¬ inSwap e →
      ∃ (t : Fin (S.numSteps + 1)) (r : Fin (newGates t).length),
        Sym2.map (stepBijection S.init S.matchings t.1) e.1 ∈ (newGates t)[r.1] :=
    fun e hn ↦ (hcov e).resolve_left hn
  let isChosenSwap : A.edgeSet → Fin S.numSteps → Prop :=
    fun e t ↦ ∃ hs : inSwap e, t = hs.choose
  let aSwap : A.edgeSet → Fin S.numSteps → ℤ := fun e t ↦
    @ite ℤ (isChosenSwap e t) (Classical.propDecidable _) 1 0
  have haSwap_cand : ∀ (e : A.edgeSet) (t : Fin S.numSteps),
      aSwap e t = 1 → t ∈ candSwapSteps S e.1 := by
    intro e t h1
    have hc : isChosenSwap e t := by by_contra h; simp [aSwap, h] at h1
    rcases hc with ⟨hs, rfl⟩
    have hmemSG := hs.choose_spec
    have hL := hmem_swap hs.choose
    rw [mem_candSwapSteps_iff]
    refine ⟨(F.isMatching_gates _ hL).mem_edgeSet hmemSG, fun m hm v hvm hve ↦ ?_⟩
    exact (hunion _ hL).disjoint_of_ne (Finset.mem_union_left _ hm)
      (Finset.mem_union_right _ hmemSG)
      (fun heq ↦ Finset.disjoint_left.mp (F.disjoint_layers _ hL) hm (heq ▸ hmemSG)) hvm hve
  let newStep : A.edgeSet → Fin (S.numSteps + 1) := fun e ↦
    @dite _ (¬ inSwap e) (Classical.propDecidable _) (fun hn ↦ (hinNew_of_not e hn).choose)
      (fun _ ↦ 0)
  have hnew_mem : ∀ (e : A.edgeSet), ¬ inSwap e →
      ∃ r : Fin (newGates (newStep e)).length,
        Sym2.map (stepBijection S.init S.matchings (newStep e).1) e.1 ∈
          (newGates (newStep e))[r.1] := by
    intro e hn
    have hstep : (hinNew_of_not e hn).choose = newStep e := by
      dsimp only [newStep]; split_ifs; rfl
    obtain ⟨r, hr⟩ := (hinNew_of_not e hn).choose_spec
    exact ⟨Fin.cast (congrArg (fun t ↦ (newGates t).length) hstep) r, by
      simpa [hstep] using hr⟩
  let Gblock : Fin (S.numSteps + 1) → SimpleGraph V := fun t ↦
    SimpleGraph.fromEdgeSet
      {e' : Sym2 V | ∃ e : A.edgeSet,
        ¬ inSwap e ∧ newStep e = t ∧ Sym2.map (stepBijection S.init S.matchings t.1) e.1 = e'}
  have hmem_new_cand : ∀ (e : A.edgeSet), ¬ inSwap e →
      Sym2.map (stepBijection S.init S.matchings (newStep e).1) e.1 ∈ H.edgeSet := by
    intro e hn
    obtain ⟨r, hr⟩ := hnew_mem e hn
    exact (F.isMatching_gates _ (hmem_new (newStep e) _ (List.getElem_mem _))).mem_edgeSet hr
  have hGblock_le : ∀ t : Fin (S.numSteps + 1), Gblock t ≤ executableSubgraph S t := by
    intro t u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨⟨e, hn, rfl, heq⟩, _⟩ := huv
    have heH : s(u, v) ∈ H.edgeSet := heq ▸ hmem_new_cand e hn
    have heExec : s(u, v) ∈ (executableSubgraph S (newStep e)).edgeSet :=
      heq ▸ (mem_edgeSet_executableSubgraph_map_iff S (newStep e) e.1).mpr
        ⟨heq.symm ▸ heH, e.2⟩
    exact ((executableSubgraph S (newStep e)).mem_edgeSet).mp heExec
  have hex_col : ∀ t : Fin (S.numSteps + 1),
      ∃ c : (Gblock t).EdgeLabeling (Fin (vizingLayerBound S t)),
        (Gblock t).IsProperEdgeColoring c ∧
          (Finset.univ.filter fun b : Fin (vizingLayerBound S t) ↦
            (edgeColorClass (Gblock t) c b).Nonempty).card ≤ (newGates t).length := by
    intro t
    have hex_edge : ∀ e' : (Gblock t).edgeSet,
        ∃ r : Fin (newGates t).length, e'.1 ∈ (newGates t)[r.1] := by
      rintro ⟨e', he'⟩
      have he'' : e' ∈ (SimpleGraph.fromEdgeSet _).edgeSet := he'
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he''
      obtain ⟨⟨e, hn, rfl, hmap⟩, _⟩ := he''
      obtain ⟨r, hr⟩ := hnew_mem e hn
      exact ⟨r, hmap ▸ hr⟩
    let pickR : (Gblock t).edgeSet → Fin (newGates t).length := fun e' ↦ (hex_edge e').choose
    let c₀ : (Gblock t).EdgeLabeling (Fin (newGates t).length) := pickR
    have hc₀ : (Gblock t).IsProperEdgeColoring c₀ := by
      intro e₁' e₂' hadj hceq
      obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      have hr₁ : e₁'.1 ∈ (newGates t)[(pickR e₁').1] := (hex_edge e₁').choose_spec
      have hidx : (pickR e₁').1 = (pickR e₂').1 := congrArg Fin.val hceq
      have hr₂ : e₂'.1 ∈ (newGates t)[(pickR e₁').1] := by
        simp only [hidx]; exact (hex_edge e₂').choose_spec
      exact (F.isMatching_gates _ (hmem_new t _ (List.getElem_mem _))).disjoint_of_ne
        hr₁ hr₂ (fun h ↦ hne (Subtype.ext h)) hv₁ hv₂
    obtain ⟨c, hc, hcard⟩ := exists_properEdgeColoring_active_le_min S t (hGblock_le t) hc₀
    exact ⟨c, hc, hcard.trans (min_le_left _ _)⟩
  choose c hc hcard_le using hex_col
  have hmemG : ∀ (e : A.edgeSet), ¬ inSwap e →
      Sym2.map (stepBijection S.init S.matchings (newStep e).1) e.1 ∈
        (Gblock (newStep e)).edgeSet := fun e hn ↦ by
    change _ ∈ (SimpleGraph.fromEdgeSet _).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨e, hn, rfl, rfl⟩, H.not_isDiag_of_mem_edgeSet (hmem_new_cand e hn)⟩
  let colNat : A.edgeSet → ℕ := fun e ↦
    @dite _ (¬ inSwap e) (Classical.propDecidable _)
      (fun hn ↦ (c (newStep e) ⟨_, hmemG e hn⟩).1) (fun _ ↦ 0)
  have hcolNat_eq : ∀ (e : A.edgeSet) (hn : ¬ inSwap e),
      colNat e = (c (newStep e) ⟨_, hmemG e hn⟩).1 := fun e hn ↦ by
    dsimp only [colNat]; split_ifs; rfl
  let aNew₀ : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ :=
    fun e t b ↦ @ite ℤ (¬ inSwap e ∧ t = newStep e ∧ b.1 = colNat e)
      (Classical.propDecidable _) 1 0
  let u₀ : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ :=
    fun t b ↦ if (edgeColorClass (Gblock t) (c t) b).Nonempty then 1 else 0
  have huns : IsFeasibleScheduleUnsorted S u₀ aNew₀ aSwap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t b; dsimp only [u₀]; split_ifs <;> omega
    · intro e t b
      refine ⟨by dsimp only [aNew₀]; split_ifs <;> omega, fun h1 ↦ ?_⟩
      have hcond : ¬ inSwap e ∧ t = newStep e ∧ b.1 = colNat e := by
        by_contra h; simp [aNew₀, h] at h1
      rw [hcond.2.1, mem_candNewSteps_iff]; exact hmem_new_cand e hcond.1
    · intro e t; exact ⟨by dsimp only [aSwap]; split_ifs <;> omega, haSwap_cand e t⟩
    · intro e
      by_cases hs : inSwap e
      · have hnew0 : (∑ t ∈ candNewSteps S e.1, ∑ b : Fin (vizingLayerBound S t), aNew₀ e t b) =
            0 := Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [aNew₀, hs]
        rw [hnew0, add_zero, Finset.sum_eq_single hs.choose]
        · have hc_true : isChosenSwap e hs.choose := ⟨hs, rfl⟩
          simp [aSwap, hc_true]
        · intro t _ hne
          have hc_false : ¬ isChosenSwap e t := fun ⟨_, ht⟩ ↦ hne ht
          simp [aSwap, hc_false]
        · intro habs
          have hc_true : isChosenSwap e hs.choose := ⟨hs, rfl⟩
          exact absurd (haSwap_cand e hs.choose (by simp [aSwap, hc_true])) habs
      · have hswap0 : (∑ t ∈ candSwapSteps S e.1, aSwap e t) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            have hc_false : ¬ isChosenSwap e t := fun ⟨hs', _⟩ ↦ hs hs'
            simp [aSwap, hc_false]
        rw [hswap0, zero_add, Finset.sum_eq_single (newStep e)]
        · let b₀ := c (newStep e) ⟨_, hmemG e hs⟩
          rw [Finset.sum_eq_single b₀]
          · have hval_b₀ : b₀.1 = colNat e := (hcolNat_eq e hs).symm
            simp [aNew₀, hs, hval_b₀]
          · intro b _ hne
            have hne_val : b.1 ≠ colNat e :=
              fun hv ↦ hne (Fin.ext (hv.trans (hcolNat_eq e hs)))
            simp [aNew₀, hs, hne_val]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro t _ hne; simp [aNew₀, hs, hne]
        · intro habs
          exact absurd ((mem_candNewSteps_iff S e.1 (newStep e)).mpr (hmem_new_cand e hs)) habs
    · intro p t b
      by_cases hex : ∃ e ∈ Finset.univ.filter
          (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candNewSteps S e.1), aNew₀ e t b = 1
      · rcases hex with ⟨e₀, he₀_mem, he₀_1⟩
        have hc₀ : ¬ inSwap e₀ ∧ t = newStep e₀ ∧ b.1 = colNat e₀ := by
          by_contra h; simp [aNew₀, h] at he₀_1
        obtain ⟨hn₀, rfl, hb₀⟩ := hc₀
        have hcol₀ : c (newStep e₀) ⟨_, hmemG e₀ hn₀⟩ = b :=
          Fin.ext ((hcolNat_eq e₀ hn₀).symm.trans hb₀.symm)
        have hne_cc : (edgeColorClass (Gblock (newStep e₀)) (c (newStep e₀)) b).Nonempty :=
          (edgeColorClass_nonempty_iff _ _ b).mpr ⟨⟨_, hmemG e₀ hn₀⟩, hcol₀⟩
        have hu1 : u₀ (newStep e₀) b = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hne_cc h
        have hsingle : (∑ e ∈ Finset.univ.filter
              (fun e : A.edgeSet ↦ p ∈ e.1 ∧ newStep e₀ ∈ candNewSteps S e.1),
              aNew₀ e (newStep e₀) b) = aNew₀ e₀ (newStep e₀) b := by
          refine Finset.sum_eq_single e₀ (fun e₁ he₁_mem hne ↦ ?_)
            (fun habs ↦ absurd he₀_mem habs)
          by_contra hnz
          have hc₁ : ¬ inSwap e₁ ∧ newStep e₀ = newStep e₁ ∧ b.1 = colNat e₁ := by
            by_contra h; simp [aNew₀, h] at hnz
          obtain ⟨hn₁, ht₁, hb₁⟩ := hc₁
          have hmemG₁ : Sym2.map (stepBijection S.init S.matchings (newStep e₀).1) e₁.1 ∈
              (Gblock (newStep e₀)).edgeSet := ht₁.symm ▸ hmemG e₁ hn₁
          have hne_map : (⟨_, hmemG e₀ hn₀⟩ : (Gblock (newStep e₀)).edgeSet) ≠
              ⟨_, hmemG₁⟩ := fun heq ↦
            hne (Subtype.ext (Sym2.map.injective
              (stepBijection S.init S.matchings (newStep e₀).1).injective
              (congrArg Subtype.val heq).symm))
          have hp₀ := Sym2.mem_map.mpr ⟨p, (Finset.mem_filter.mp he₀_mem).2.1,
            (rfl : stepBijection S.init S.matchings (newStep e₀).1 p = _)⟩
          have hp₁ := Sym2.mem_map.mpr ⟨p, (Finset.mem_filter.mp he₁_mem).2.1,
            (rfl : stepBijection S.init S.matchings (newStep e₀).1 p = _)⟩
          have hcol₁ : c (newStep e₀) ⟨_, hmemG₁⟩ = b := by
            apply Fin.ext
            have hval := edgeLabel_val_congr c
              (e := fun s ↦ Sym2.map (stepBijection S.init S.matchings s.1) e₁.1)
              ht₁ hmemG₁ (hmemG e₁ hn₁)
            have hd₁ := hcolNat_eq e₁ hn₁
            omega
          exact hc (newStep e₀) (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne_map, _, hp₀, hp₁⟩)
            (hcol₀.trans hcol₁.symm)
        omega
      · push Not at hex
        have hsum0 : (∑ e ∈ Finset.univ.filter
            (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candNewSteps S e.1), aNew₀ e t b) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hne1 := hex e he
            dsimp only [aNew₀] at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
        have hu_nn : 0 ≤ u₀ t b := by dsimp only [u₀]; split_ifs <;> omega
        omega
    · intro t p _
      by_cases hex : ∃ e ∈ Finset.univ.filter
          (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1), aSwap e t = 1
      · rcases hex with ⟨e₀, he₀_mem, he₀_1⟩
        have hc₀ : isChosenSwap e₀ t := by by_contra h; simp [aSwap, h] at he₀_1
        rcases hc₀ with ⟨hs₀, ht₀⟩
        have hsingle : (∑ e ∈ Finset.univ.filter
              (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1), aSwap e t) =
              aSwap e₀ t := by
          refine Finset.sum_eq_single e₀ (fun e₁ he₁_mem hne ↦ ?_)
            (fun habs ↦ absurd he₀_mem habs)
          by_contra hnz
          have hc₁ : isChosenSwap e₁ t := by by_contra h; simp [aSwap, h] at hnz
          rcases hc₁ with ⟨hs₁, ht₁⟩
          have hm₀ : Sym2.map (stepBijection S.init S.matchings t.1) e₀.1 ∈ swapGates t :=
            ht₀ ▸ hs₀.choose_spec
          have hm₁ : Sym2.map (stepBijection S.init S.matchings t.1) e₁.1 ∈ swapGates t :=
            ht₁ ▸ hs₁.choose_spec
          have hne_map : Sym2.map (stepBijection S.init S.matchings t.1) e₀.1 ≠
              Sym2.map (stepBijection S.init S.matchings t.1) e₁.1 := fun heq ↦
            hne (Subtype.ext (Sym2.map.injective
              (stepBijection S.init S.matchings t.1).injective heq.symm))
          have hp₀ := Sym2.mem_map.mpr ⟨p, (Finset.mem_filter.mp he₀_mem).2.1,
            (rfl : stepBijection S.init S.matchings t.1 p = _)⟩
          have hp₁ := Sym2.mem_map.mpr ⟨p, (Finset.mem_filter.mp he₁_mem).2.1,
            (rfl : stepBijection S.init S.matchings t.1 p = _)⟩
          exact (F.isMatching_gates _ (hmem_swap t)).disjoint_of_ne hm₀ hm₁ hne_map hp₀ hp₁
        omega
      · push Not at hex
        have hsum0 : (∑ e ∈ Finset.univ.filter
            (fun e : A.edgeSet ↦ p ∈ e.1 ∧ t ∈ candSwapSteps S e.1), aSwap e t) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hne1 := hex e he
            dsimp only [aSwap] at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
        omega
  obtain ⟨u, aNew, hfeas, hadded⟩ := exists_isFeasibleSchedule_of_unsorted huns
  refine ⟨u, aNew, aSwap, hfeas, ?_⟩
  rw [hadded, hdepth]
  refine Nat.add_le_add_left ?_ _
  rw [scheduleAddedLayers_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hsum_card : (∑ b : Fin (vizingLayerBound S t), (u₀ t b).toNat) =
      (Finset.univ.filter fun b : Fin (vizingLayerBound S t) ↦
        (edgeColorClass (Gblock t) (c t) b).Nonempty).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : (edgeColorClass (Gblock t) (c t) b).Nonempty <;> simp only [u₀, hb, ↓reduceIte]
    · rfl
    · rfl
  rw [hsum_card]
  exact hcard_le t

/-- Every TMP swap solution `S : Solution H A` on a finite algorithm graph admits at least one
scheduled extension `F : FullSolution H A` (scheduling each algorithm gate into its own singleton
gate-only layer). -/
theorem exists_isScheduledExtension [Finite Q] (S : Solution H A) :
    ∃ F : FullSolution H A, IsScheduledExtension S F := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : DecidableRel A.Adj := Classical.decRel A.Adj
  have _ : Fintype Q := Fintype.ofFinite Q
  let chosenStep : A.edgeSet → Fin (S.numSteps + 1) :=
    fun e ↦ (candNewSteps_nonempty_of_mem_edgeSet S e.2).choose
  have hchosen : ∀ e : A.edgeSet, chosenStep e ∈ candNewSteps S e.1 :=
    fun e ↦ (candNewSteps_nonempty_of_mem_edgeSet S e.2).choose_spec
  let newGates : Fin (S.numSteps + 1) → List (Finset (Sym2 V)) := fun t ↦
    ((Finset.univ.filter fun e : A.edgeSet ↦ chosenStep e = t).toList).map
      (fun e ↦ {Sym2.map (stepBijection S.init S.matchings t.1) e.1})
  let swapGates : Fin S.numSteps → Finset (Sym2 V) := fun _ ↦ ∅
  have hmatch_new : ∀ (t : Fin (S.numSteps + 1)) (C : Finset (Sym2 V)),
      C ∈ newGates t → IsMatchingSet H C := by
    intro t C hC
    rcases List.mem_map.mp hC with ⟨⟨e₀, he₀⟩, he_mem, rfl⟩
    have ht : chosenStep ⟨e₀, he₀⟩ = t :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp he_mem)).2
    have heH : Sym2.map (stepBijection S.init S.matchings t.1) e₀ ∈ H.edgeSet :=
      ht ▸ (mem_candNewSteps_iff S e₀ _).mp (hchosen ⟨e₀, he₀⟩)
    induction e₀ using Sym2.ind with | _ p q => simpa using (H.mem_edgeSet).mp heH
  let F : FullSolution H A :=
    { init := S.init
      layers := assembleScheduledLayers S newGates swapGates
      isMatching_swaps := fun L hL ↦ by
        rw [mem_assembleScheduledLayers_iff] at hL
        rcases hL with ⟨_, _, _, rfl⟩ | ⟨t, rfl⟩
        · exact isMatchingSet_empty H
        · exact S.isMatching _ (List.getElem_mem _)
      isMatching_gates := fun L hL ↦ by
        rw [mem_assembleScheduledLayers_iff] at hL
        rcases hL with ⟨t, C, hC, rfl⟩ | ⟨_, rfl⟩
        · exact hmatch_new t C hC
        · exact isMatchingSet_empty H
      disjoint_layers := fun L hL ↦ by
        rw [mem_assembleScheduledLayers_iff] at hL
        rcases hL with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [swapGates]
      gate_coverage := fun p q ↦ by
        rw [exists_gate_assembleScheduledLayers_iff]
        constructor
        · intro hpq
          let e : A.edgeSet := ⟨s(p, q), (A.mem_edgeSet).mpr hpq⟩
          exact Or.inl ⟨chosenStep e,
            {Sym2.map (stepBijection S.init S.matchings (chosenStep e).1) e.1},
            List.mem_map_of_mem (by simp), by simp [e]⟩
        · rintro (⟨t, C, hC, hmem⟩ | ⟨t, hmem⟩)
          · rcases List.mem_map.mp hC with ⟨e, _, rfl⟩
            have heq : Sym2.map (stepBijection S.init S.matchings t.1) s(p, q) =
                Sym2.map (stepBijection S.init S.matchings t.1) e.1 :=
              Finset.mem_singleton.mp hmem
            exact (A.mem_edgeSet).mp
              ((Sym2.map.injective (stepBijection S.init S.matchings t.1).injective heq) ▸ e.2)
          · simp [swapGates] at hmem }
  refine ⟨F, (isScheduledExtension_iff S F).mpr ⟨rfl, ?_, newGates, swapGates, rfl⟩⟩
  intro L hL
  have hL' : L ∈ assembleScheduledLayers S newGates swapGates := hL
  rw [mem_assembleScheduledLayers_iff] at hL'
  rcases hL' with ⟨t, C, hC, rfl⟩ | ⟨t, rfl⟩
  · simpa using hmatch_new t C hC
  · simpa [swapGates] using S.isMatching _ (List.getElem_mem _)

/-- Unconditional feasibility of the Stage-2 gate scheduling integer program: every TMP swap
solution `S : Solution H A` on finite graphs admits a feasible `(u, aNew, aSwap)`. -/
theorem exists_isFeasibleSchedule [Fintype V] [Fintype Q] (S : Solution H A) :
    ∃ (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
      (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
      (aSwap : A.edgeSet → Fin S.numSteps → ℤ),
      IsFeasibleSchedule S u aNew aSwap := by
  obtain ⟨F, hF⟩ := exists_isScheduledExtension S
  obtain ⟨u, aNew, aSwap, hsch, _⟩ := exists_isFeasibleSchedule_of_isScheduledExtension hF
  exact ⟨u, aNew, aSwap, hsch⟩

/-- Minimum circuit depth over all scheduled extensions `FullSolution H A` of `S`. -/
noncomputable def minScheduledDepth (S : Solution H A) : ℕ∞ :=
  ⨅ (F : FullSolution H A) (_ : IsScheduledExtension S F), (F.depth : ℕ∞)

/-- Definitional expansion of `minScheduledDepth`. -/
theorem minScheduledDepth_def (S : Solution H A) :
    minScheduledDepth S = ⨅ (F : FullSolution H A) (_ : IsScheduledExtension S F), (F.depth : ℕ∞) :=
  by rfl

/-- Solving the Stage-2 gate scheduling integer program computes the exact minimum circuit depth
over all scheduled extensions `IsScheduledExtension S F` of `S`. -/
theorem minScheduledDepth_eq [Fintype V] [Fintype Q] (S : Solution H A) :
    minScheduledDepth S =
      ⨅ (u : ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
        (aNew : A.edgeSet → ∀ t : Fin (S.numSteps + 1), Fin (vizingLayerBound S t) → ℤ)
        (aSwap : A.edgeSet → Fin S.numSteps → ℤ)
        (_ : IsFeasibleSchedule S u aNew aSwap),
        ((S.numSteps + scheduleAddedLayers S u : ℕ) : ℕ∞) := by
  rw [minScheduledDepth_def]
  apply le_antisymm
  · refine le_iInf₂ fun u aNew ↦ le_iInf₂ fun aSwap hsch ↦ ?_
    refine (iInf₂_le (scheduleToFullSolution hsch)
      (isScheduledExtension_scheduleToFullSolution hsch)).trans ?_
    simp [depth_scheduleToFullSolution hsch]
  · refine le_iInf₂ fun F hF ↦ ?_
    obtain ⟨u, aNew, aSwap, hsch, hle⟩ := exists_isFeasibleSchedule_of_isScheduledExtension hF
    exact (iInf₂_le u aNew).trans ((iInf₂_le aSwap hsch).trans (Nat.cast_le.mpr hle))

end FeasibilityAndOptimality

end Papers.arxiv_2507_12199
