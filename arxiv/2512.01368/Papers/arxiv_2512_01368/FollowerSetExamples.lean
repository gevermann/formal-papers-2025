module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.RegularityExamples
public import Papers.arxiv_2512_01368.UniversalCovers
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Follower-Set Graph and Future-Cover Separation Example (§3.3)

Concrete example `\label{16-10-25}` / Fig. `\label{16-10-25c}` from §3.3 of Klaus Thomsen,
*On the future cover of a sofic shift* (`arXiv:2512.01368v4`, `futurecover3.tex:1399–1461`),
under standard Lean axioms:

* `ex16MinimalGraph` (minimal right-resolving `5`-vertex, `8`-edge presentation) and
  `ex16MinimalGraph_presentedShift_isTopologicallyMixing` (topological mixing),
* `ex16FollowerGraph` (`7`-vertex, `15`-edge graph isomorphic to the follower-set graph),
* non-regularity of vertex `5` (`10`) and regularity of the remaining `6` vertices,
* `ex16_futureCover_equiv_regularSubgraph` and `natCard_regularVertices_ex16FollowerGraph`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift

private theorem not_mem_vFS {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {v : V} {a : A} (h : ∀ e : E, G.src e = v → G.label e ≠ a)
    {w : ℕ → A} (hw : w 0 = a) : w ∉ G.vertexFollowerSet v := fun hm ↦ by
  obtain ⟨γ, _, hs, hl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hm
  exact h (γ 0) hs ((congrFun hl 0).trans hw)

private theorem mem_vFS_of_edgeShift {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {x : ℤ → E} (hx : x ∈ G.edgeShift) {v : V} (hv : G.src (x 0) = v)
    {w : ℕ → A} (hw : ∀ n : ℕ, G.label (x (n : ℤ)) = w n) : w ∈ G.vertexFollowerSet v :=
  LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ x (n : ℤ),
    LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using LabeledGraph.mem_edgeShift_iff.mp hx (n : ℤ),
    hv, funext fun n ↦ by simpa [oneBlockCode_apply] using hw n⟩


private theorem seqLeftQuotient_vFS_of_edge {V E A : Type*} [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} (hrr : G.IsRightResolving) (e : E) :
    seqLeftQuotient (G.label e) (G.vertexFollowerSet (G.src e)) =
      G.vertexFollowerSet (G.tgt e) := by
  ext w; rw [mem_seqLeftQuotient_iff, LabeledGraph.mem_vertexFollowerSet_iff,
    LabeledGraph.mem_vertexFollowerSet_iff]
  refine ⟨fun ⟨γ, hγ, hsrc, hlbl⟩ ↦ ?_, fun ⟨γ, hγ, hsrc, hlbl⟩ ↦ ?_⟩
  · have h0 : G.label (γ 0) = G.label e := by
      simpa [oneBlockCode_apply, PiNat.prependWord_apply_of_lt] using congrFun hlbl 0
    have he0 : γ 0 = e := (LabeledGraph.isRightResolving_iff.mp hrr) (γ 0) e hsrc h0
    refine ⟨fun n ↦ γ (n + 1), LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦
      LabeledGraph.mem_oneSidedShift_iff.mp hγ (n + 1),
      by simpa [he0] using (LabeledGraph.mem_oneSidedShift_iff.mp hγ 0).symm, funext fun n ↦ ?_⟩
    simpa [oneBlockCode_apply, PiNat.prependWord_apply_of_le (by simp : [G.label e].length ≤ n + 1)]
      using congrFun hlbl (n + 1)
  · refine ⟨fun n ↦ if n = 0 then e else γ (n - 1), LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦
      by cases n <;> simp [hsrc, LabeledGraph.mem_oneSidedShift_iff.mp hγ], by simp, funext fun n ↦
      ?_⟩
    cases n with
    | zero => simp [oneBlockCode_apply, PiNat.prependWord_apply_of_lt]
    | succ m =>
      simpa [oneBlockCode_apply, PiNat.prependWord_apply_of_le
        (by simp : [G.label e].length ≤ m + 1)] using congrFun hlbl m


private theorem isRegularVertex_of_equiv {V₁ E₁ V₂ E₂ A : Type*}
    [TopologicalSpace E₁] [DiscreteTopology E₁] [Finite E₁]
    [TopologicalSpace E₂] [DiscreteTopology E₂] [Finite E₂] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A}
    (e : LabeledGraphEquiv G H) {v : V₁} (hv : IsRegularVertex G v) :
    IsRegularVertex H (e.vertEquiv v) := by
  have hp : H.presentedShift = G.presentedShift :=
    le_antisymm e.symm.toHom.presentedShift_le e.toHom.presentedShift_le
  obtain ⟨z, hz, hztgt, hzeq⟩ := isRegularVertex_iff.mp hv
  exact isRegularVertex_iff.mpr ⟨(e.toHom.edgeShiftMap ⟨z, hz⟩).1,
    (e.toHom.edgeShiftMap ⟨z, hz⟩).2,
    by rw [LabeledGraphHom.coe_edgeShiftMap_apply, e.toHom.map_tgt, hztgt,
        LabeledGraphEquiv.toHom_vertMap],
    by rw [e.vertexFollowerSet_vertEquiv, hzeq, hp, e.toHom.oneBlockCode_label_edgeShiftMap]⟩

private def regularSubgraphEquiv {V₁ E₁ V₂ E₂ A : Type*}
    [TopologicalSpace E₁] [DiscreteTopology E₁] [Finite E₁]
    [TopologicalSpace E₂] [DiscreteTopology E₂] [Finite E₂] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ A}
    (e : LabeledGraphEquiv G H) : LabeledGraphEquiv (regularSubgraph G) (regularSubgraph H) where
  vertEquiv :=
    { toFun := fun v ↦ ⟨e.vertEquiv v.1,
        mem_regularVertices_iff.mpr (isRegularVertex_of_equiv e (mem_regularVertices_iff.mp v.2))⟩
      invFun := fun v ↦ ⟨e.vertEquiv.symm v.1, mem_regularVertices_iff.mpr <| by
        simpa [LabeledGraphEquiv.symm_vertEquiv] using
          isRegularVertex_of_equiv e.symm (mem_regularVertices_iff.mp v.2)⟩
      left_inv := fun v ↦ Subtype.ext (e.vertEquiv.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (e.vertEquiv.apply_symm_apply v.1) }
  edgeEquiv :=
    { toFun := fun ex ↦ ⟨e.edgeEquiv ex.1,
        ⟨mem_regularVertices_iff.mpr (e.map_src ex.1 ▸
          isRegularVertex_of_equiv e (mem_regularVertices_iff.mp ex.2.1)),
         mem_regularVertices_iff.mpr (e.map_tgt ex.1 ▸
          isRegularVertex_of_equiv e (mem_regularVertices_iff.mp ex.2.2))⟩⟩
      invFun := fun ex ↦ ⟨e.edgeEquiv.symm ex.1,
        ⟨mem_regularVertices_iff.mpr <| by
          rw [show G.src (e.edgeEquiv.symm ex.1) = e.symm.vertEquiv (H.src ex.1) by
            simpa [LabeledGraphEquiv.symm_edgeEquiv] using e.symm.map_src ex.1]
          exact isRegularVertex_of_equiv e.symm (mem_regularVertices_iff.mp ex.2.1),
         mem_regularVertices_iff.mpr <| by
          rw [show G.tgt (e.edgeEquiv.symm ex.1) = e.symm.vertEquiv (H.tgt ex.1) by
            simpa [LabeledGraphEquiv.symm_edgeEquiv] using e.symm.map_tgt ex.1]
          exact isRegularVertex_of_equiv e.symm (mem_regularVertices_iff.mp ex.2.2)⟩⟩
      left_inv := fun ex ↦ Subtype.ext (e.edgeEquiv.symm_apply_apply ex.1)
      right_inv := fun ex ↦ Subtype.ext (e.edgeEquiv.apply_symm_apply ex.1) }
  map_src ex := Subtype.ext <| by simp [e.map_src]
  map_tgt ex := Subtype.ext <| by simp [e.map_tgt]
  map_label ex := by simp [e.map_label]

private theorem isTopologicallyMixing_presentedShift_of_pos_pow {V E A : Type*}
    [Fintype E] [DecidableEq E] [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] [T2Space A] {G : LabeledGraph V E A} (hG : G.IsEssential)
    {K : ℕ} (hK : 1 ≤ K)
    (hpos : ∀ e₁ e₂ : E, 0 < ((edgeTransitionMatrix G.src G.tgt) ^ K) e₁ e₂) :
    Dynamics.IsTopologicallyMixing (G.presentedShift.restrictShift 1) := by
  have hess :
      (∀ e : E, ∃ e' : E, edgeTransitionMatrix G.src G.tgt e e' = 1) ∧
        (∀ e : E, ∃ e' : E, edgeTransitionMatrix G.src G.tgt e' e = 1) :=
    ⟨fun e ↦ let ⟨e', he'⟩ := LabeledGraph.hasNoSinks_iff.mp hG.hasNoSinks (G.tgt e)
      ⟨e', edgeTransitionMatrix_apply_eq_one_iff.mpr he'.symm⟩,
     fun e ↦ let ⟨e', he'⟩ := LabeledGraph.hasNoSources_iff.mp hG.hasNoSources (G.src e)
      ⟨e', edgeTransitionMatrix_apply_eq_one_iff.mpr he'⟩⟩
  have hmix : Dynamics.IsTopologicallyMixing (G.edgeShift.restrictShift 1) := by
    rw [LabeledGraph.edgeShift_def, twoSidedEdgeShift_def]
    exact (isTopologicallyMixing_twoSidedMarkovShift_iff
      (isZeroOne_edgeTransitionMatrix G.src G.tgt) hess).mpr
      (Matrix.isPrimitiveNat_iff_pow.mpr ⟨K, hK, hpos⟩)
  obtain ⟨hmor, hsurj⟩ := Subshift.isFactorMap_iff.mp G.isFactorMap_labelMap
  obtain ⟨hcont, hcomm⟩ := Subshift.isMorphism_iff.mp hmor
  exact hmix.of_semiconjugate hcont hsurj (fun x ↦ hcomm 1 x)

section Ex16Follower

/-- Fig. `\label{16-10-25}`: `5`-vertex, `8`-edge minimal right-resolving presentation over
`Fin 5` (`a = 0, b = 1, c = 2, d = 3, e = 4`) of a mixing sofic shift whose follower-set graph is
strictly larger than its future cover. -/
def ex16MinimalGraph : LabeledGraph (Fin 5) (Fin 8) (Fin 5) where
  src := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4
  tgt := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0
  label := fun | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1
theorem ex16MinimalGraph_def : ex16MinimalGraph =
    ⟨fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4,
     fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0,
     fun | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1⟩ := by rfl
@[simp, grind =] theorem ex16MinimalGraph_src (e : Fin 8) :
    ex16MinimalGraph.src e = match e with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4 := by rfl
@[simp, grind =] theorem ex16MinimalGraph_tgt (e : Fin 8) :
    ex16MinimalGraph.tgt e = match e with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0 := by rfl
@[simp, grind =] theorem ex16MinimalGraph_label (e : Fin 8) :
    ex16MinimalGraph.label e = match e with
      | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1 := by rfl

theorem ex16MinimalGraph_isStronglyConnected : ex16MinimalGraph.IsStronglyConnected := by
  refine LabeledGraph.isStronglyConnected_iff.mpr ⟨⟨0⟩, fun u v ↦ ?_⟩
  have p := fun e : Fin 8 ↦ LabeledGraph.HasPosPath.of_edge (G := ex16MinimalGraph) e
  simp only [ex16MinimalGraph_src, ex16MinimalGraph_tgt] at p
  have hto0 : ∀ w : Fin 5, ex16MinimalGraph.HasPosPath w 0 := fun w ↦ by
    fin_cases w <;> first
      | exact p 0 | exact p 7 | exact (p 6).trans (p 7)
      | exact (p 4).trans ((p 6).trans (p 7)) | exact ((p 3).trans (p 4)).trans ((p 6).trans (p 7))
  have hfrom0 : ∀ w : Fin 5, ex16MinimalGraph.HasPosPath 0 w := fun w ↦ by
    fin_cases w <;> first
      | exact p 0 | exact p 1 | exact (p 1).trans (p 3)
      | exact ((p 1).trans (p 3)).trans (p 4)
      | exact (((p 1).trans (p 3)).trans (p 4)).trans (p 6)
  exact (hto0 u).trans (hfrom0 v)

theorem ex16MinimalGraph_isEssential : ex16MinimalGraph.IsEssential :=
  ex16MinimalGraph_isStronglyConnected.isEssential

theorem ex16MinimalGraph_isRightResolving : ex16MinimalGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr (by decide)

private def ex16Witness2 : ℕ → Fin 5 := fun n ↦ if n = 0 then 2 else 0
private def ex16Witness3 : ℕ → Fin 5 := fun n ↦ if n = 0 then 3 else if n = 1 then 1 else 0
private def ex16Witness4 : ℕ → Fin 5 := fun n ↦ if n = 0 then 4 else if n = 1 then 1 else 0
private def ex16Witness12 : ℕ → Fin 5 := fun n ↦ if n = 0 then 1 else if n = 1 then 2 else 0

private theorem ex16Min_witnesses :
    ex16Witness2 ∈ ex16MinimalGraph.vertexFollowerSet 0 ∧
      ex16Witness3 ∈ ex16MinimalGraph.vertexFollowerSet 1 ∧
      ex16Witness4 ∈ ex16MinimalGraph.vertexFollowerSet 3 ∧
      ex16Witness12 ∈ ex16MinimalGraph.vertexFollowerSet 4 ∧
      ex16Witness12 ∉ ex16MinimalGraph.vertexFollowerSet 2 := by
  have mk (v : Fin 5) (e₀ e₁ e₂ : Fin 8) (w : ℕ → Fin 5)
      (hs : ex16MinimalGraph.src e₀ = v) (h01 : ex16MinimalGraph.tgt e₀ = ex16MinimalGraph.src e₁)
      (h12 : ex16MinimalGraph.tgt e₁ = ex16MinimalGraph.src e₂)
      (h22 : ex16MinimalGraph.tgt e₂ = ex16MinimalGraph.src e₂)
      (hl : ex16MinimalGraph.label e₀ = w 0 ∧ ex16MinimalGraph.label e₁ = w 1 ∧
        ∀ k : ℕ, ex16MinimalGraph.label e₂ = w (k + 2)) :
      w ∈ ex16MinimalGraph.vertexFollowerSet v :=
    LabeledGraph.mem_vertexFollowerSet_iff.mpr
      ⟨fun n ↦ if n = 0 then e₀ else if n = 1 then e₁ else e₂,
       LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
         rcases n with _ | _ | k
         · exact h01
         · exact h12
         · exact h22,
       hs, funext fun n ↦ by
         rcases n with _ | _ | k
         · exact hl.1
         · exact hl.2.1
         · exact hl.2.2 k⟩
  refine ⟨mk 0 1 2 2 ex16Witness2 rfl rfl rfl rfl ⟨rfl, rfl, fun _ ↦ rfl⟩,
    mk 1 3 4 5 ex16Witness3 rfl rfl rfl rfl ⟨rfl, rfl, fun _ ↦ rfl⟩,
    mk 3 6 7 0 ex16Witness4 rfl rfl rfl rfl ⟨rfl, rfl, fun _ ↦ rfl⟩,
    mk 4 7 1 2 ex16Witness12 rfl rfl rfl rfl ⟨rfl, rfl, fun _ ↦ rfl⟩, fun hm ↦ ?_⟩
  obtain ⟨γ, hγ, hs, hl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hm
  have h1 : ex16MinimalGraph.label (γ 1) = 2 := by simpa [ex16Witness12] using congrFun hl 1
  have ha := LabeledGraph.mem_oneSidedShift_iff.mp hγ 0
  revert hs ha h1; generalize γ 0 = e₀; generalize γ 1 = e₁; decide +revert

theorem ex16MinimalGraph_isFollowerSeparated : ex16MinimalGraph.IsFollowerSeparated := by
  obtain ⟨hr2, hr3, hr4, hr12, hn12⟩ := ex16Min_witnesses
  have hn2 : ∀ v : Fin 5, v ≠ 0 → ex16Witness2 ∉ ex16MinimalGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 2) (by decide +revert) rfl
  have hn3 : ∀ v : Fin 5, v ≠ 1 → ex16Witness3 ∉ ex16MinimalGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 3) (by decide +revert) rfl
  have hn4 : ∀ v : Fin 5, v ≠ 3 → ex16Witness4 ∉ ex16MinimalGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 4) (by decide +revert) rfl
  rw [LabeledGraph.isFollowerSeparated_iff]; intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact (hn2 _ (by decide) (huv ▸ hr2)).elim
    | exact (hn3 _ (by decide) (huv ▸ hr3)).elim
    | exact (hn4 _ (by decide) (huv ▸ hr4)).elim
    | exact (hn12 (huv ▸ hr12)).elim

theorem ex16MinimalGraph_isMinimalRightResolvingPresentation :
    IsMinimalRightResolvingPresentation ex16MinimalGraph ex16MinimalGraph.presentedShift :=
  isMinimalRightResolvingPresentation_iff.mpr
    ⟨ex16MinimalGraph_isStronglyConnected, ex16MinimalGraph_isRightResolving,
      ex16MinimalGraph_isFollowerSeparated, rfl⟩

/-- Fig. `\label{16-10-25}`: the sofic shift presented by `ex16MinimalGraph` is topologically
mixing. -/
theorem ex16MinimalGraph_presentedShift_isTopologicallyMixing :
    Dynamics.IsTopologicallyMixing (ex16MinimalGraph.presentedShift.restrictShift 1) := by
  have pow_step : ∀ {k : ℕ} {a b c : Fin 8},
      0 < ((edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt) ^ k) a b →
      ex16MinimalGraph.tgt b = ex16MinimalGraph.src c →
      0 < ((edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt) ^ (k + 1)) a c := by
    intro k a b c hab hbc
    rw [pow_succ, Matrix.mul_apply]
    have h1 :
        0 < ((edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt) ^ k) a b *
          edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt b c := by
      rw [edgeTransitionMatrix_apply_eq_one_iff.mpr hbc, mul_one]; exact hab
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun j ↦
        ((edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt) ^ k) a j *
          edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt j c)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
  let w5 : Fin 5 → Fin 5 → Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
    | 0, 0 => (0, 0, 0, 0, 0) | 0, 1 => (0, 0, 0, 0, 1) | 0, 2 => (0, 0, 0, 1, 3)
    | 0, 3 => (0, 0, 1, 3, 4) | 0, 4 => (0, 1, 3, 4, 6)
    | 1, 0 => (2, 3, 4, 6, 7) | 1, 1 => (2, 2, 2, 2, 2) | 1, 2 => (2, 2, 2, 2, 3)
    | 1, 3 => (2, 2, 2, 3, 4) | 1, 4 => (2, 2, 3, 4, 6)
    | 2, 0 => (4, 5, 5, 6, 7) | 2, 1 => (4, 6, 7, 0, 1) | 2, 2 => (4, 6, 7, 1, 3)
    | 2, 3 => (4, 5, 5, 5, 5) | 2, 4 => (4, 5, 5, 5, 6)
    | 3, 0 => (5, 5, 5, 6, 7) | 3, 1 => (5, 5, 6, 7, 1) | 3, 2 => (5, 6, 7, 1, 3)
    | 3, 3 => (5, 5, 5, 5, 5) | 3, 4 => (5, 5, 5, 5, 6)
    | 4, 0 => (7, 0, 0, 0, 0) | 4, 1 => (7, 0, 0, 0, 1) | 4, 2 => (7, 0, 0, 1, 3)
    | 4, 3 => (7, 0, 1, 3, 4) | 4, 4 => (7, 1, 3, 4, 6)
  have hw : ∀ u v : Fin 5,
      ex16MinimalGraph.src (w5 u v).1 = u ∧
      ex16MinimalGraph.tgt (w5 u v).1 = ex16MinimalGraph.src (w5 u v).2.1 ∧
      ex16MinimalGraph.tgt (w5 u v).2.1 = ex16MinimalGraph.src (w5 u v).2.2.1 ∧
      ex16MinimalGraph.tgt (w5 u v).2.2.1 = ex16MinimalGraph.src (w5 u v).2.2.2.1 ∧
      ex16MinimalGraph.tgt (w5 u v).2.2.2.1 = ex16MinimalGraph.src (w5 u v).2.2.2.2 ∧
      ex16MinimalGraph.tgt (w5 u v).2.2.2.2 = v := by decide
  refine isTopologicallyMixing_presentedShift_of_pos_pow ex16MinimalGraph_isEssential
    (K := 6) (by omega) fun e₁ e₂ ↦ ?_
  rcases hw (ex16MinimalGraph.tgt e₁) (ex16MinimalGraph.src e₂) with
    ⟨h0, h1, h2, h3, h4, h5⟩
  have hbase :
      0 < ((edgeTransitionMatrix ex16MinimalGraph.src ex16MinimalGraph.tgt) ^ 0) e₁ e₁ := by
    rw [pow_zero, Matrix.one_apply_eq]; exact Nat.one_pos
  exact pow_step (pow_step (pow_step (pow_step (pow_step (pow_step hbase h0.symm)
    h1) h2) h3) h4) h5

/-- Fig. `\label{16-10-25c}`: `7`-vertex, `15`-edge follower-set graph of
`ex16MinimalGraph.presentedShift` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = v_{10}, 6 = v_0`). -/
def ex16FollowerGraph : LabeledGraph (Fin 7) (Fin 15) (Fin 5) where
  src := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4
             | 8 => 5 | 9 => 5 | 10 => 5 | 11 => 6 | 12 => 6 | 13 => 6 | 14 => 6
  tgt := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0
             | 8 => 1 | 9 => 4 | 10 => 5 | 11 => 1 | 12 => 2 | 13 => 4 | 14 => 6
  label := fun | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1
               | 8 => 2 | 9 => 4 | 10 => 0 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 0
theorem ex16FollowerGraph_def : ex16FollowerGraph =
    ⟨fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4
         | 8 => 5 | 9 => 5 | 10 => 5 | 11 => 6 | 12 => 6 | 13 => 6 | 14 => 6,
     fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0
         | 8 => 1 | 9 => 4 | 10 => 5 | 11 => 1 | 12 => 2 | 13 => 4 | 14 => 6,
     fun | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1
         | 8 => 2 | 9 => 4 | 10 => 0 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 0⟩ := by rfl
@[simp, grind =] theorem ex16FollowerGraph_src (e : Fin 15) :
    ex16FollowerGraph.src e = match e with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4
      | 8 => 5 | 9 => 5 | 10 => 5 | 11 => 6 | 12 => 6 | 13 => 6 | 14 => 6 := by rfl
@[simp, grind =] theorem ex16FollowerGraph_tgt (e : Fin 15) :
    ex16FollowerGraph.tgt e = match e with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 0
      | 8 => 1 | 9 => 4 | 10 => 5 | 11 => 1 | 12 => 2 | 13 => 4 | 14 => 6 := by rfl
@[simp, grind =] theorem ex16FollowerGraph_label (e : Fin 15) :
    ex16FollowerGraph.label e = match e with
      | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 0 | 6 => 4 | 7 => 1
      | 8 => 2 | 9 => 4 | 10 => 0 | 11 => 2 | 12 => 3 | 13 => 4 | 14 => 0 := by rfl

theorem ex16FollowerGraph_isEssential : ex16FollowerGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
       ⟨match v with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 10 | 6 => 14,
        by fin_cases v <;> rfl⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
       ⟨match v with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 6 | 5 => 10 | 6 => 14,
        by fin_cases v <;> rfl⟩⟩

theorem ex16FollowerGraph_isRightResolving : ex16FollowerGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr (by decide)

private def ex16MinToFolHom : LabeledGraphHom ex16MinimalGraph ex16FollowerGraph where
  vertMap v := ⟨v.1, by omega⟩; edgeMap e := ⟨e.1, by omega⟩
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl
  map_label e := by fin_cases e <;> rfl

private def ex16CastEdge (e : Fin 15) : Fin 8 := if h : e.1 < 8 then ⟨e.1, h⟩ else 0

private theorem ex16CastEdge_spec (e : Fin 15) (he : e.1 < 8) :
    (ex16MinimalGraph.src (ex16CastEdge e)).1 = (ex16FollowerGraph.src e).1 ∧
      (ex16MinimalGraph.tgt (ex16CastEdge e)).1 = (ex16FollowerGraph.tgt e).1 ∧
      ex16MinimalGraph.label (ex16CastEdge e) = ex16FollowerGraph.label e := by decide +revert

private theorem ex16_lt8_step {e₁ e₂ : Fin 15} (h1 : e₁.1 < 8)
    (ha : ex16FollowerGraph.tgt e₁ = ex16FollowerGraph.src e₂) : e₂.1 < 8 := by decide +revert

private theorem ex16FollowerGraph_vFS_cast (v : Fin 5) :
    ex16FollowerGraph.vertexFollowerSet ⟨v.1, by omega⟩ =
      ex16MinimalGraph.vertexFollowerSet v := by
  refine Subset.antisymm ?_ (ex16MinToFolHom.vertexFollowerSet_subset v)
  intro w hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
  have hlt : ∀ n : ℕ, (γ n).1 < 8 := fun n ↦ by
    induction n with
    | zero =>
      have hv : (ex16FollowerGraph.src (γ 0)).1 < 5 := by rw [hsrc]; exact v.2
      revert hv; generalize γ 0 = e; decide +revert
    | succ m ih => exact ex16_lt8_step ih (LabeledGraph.mem_oneSidedShift_iff.mp hγ m)
  refine LabeledGraph.mem_vertexFollowerSet_iff.mpr
    ⟨fun n ↦ ex16CastEdge (γ n), LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ Fin.ext <| by
      rw [(ex16CastEdge_spec _ (hlt n)).2.1, (ex16CastEdge_spec _ (hlt (n + 1))).1,
        LabeledGraph.mem_oneSidedShift_iff.mp hγ n],
     Fin.ext <| by rw [(ex16CastEdge_spec _ (hlt 0)).1, hsrc],
     funext fun n ↦ by
      rw [oneBlockCode_apply, (ex16CastEdge_spec _ (hlt n)).2.2]; exact congrFun hlbl n⟩

private theorem ex16_lift_min_to_fol (v₀ : Fin 5) (eL eM : Fin 8) (vf : Fin 7) (eLf eMf : Fin 15)
    (h_out : ∀ e : Fin 8, ex16MinimalGraph.src e = v₀ → e = eL ∨ e = eM)
    (htL : ex16MinimalGraph.tgt eL = v₀) (hlL : ex16MinimalGraph.label eL = 0)
    (hsLf : ex16FollowerGraph.src eLf = vf) (htLf : ex16FollowerGraph.tgt eLf = vf)
    (hlLf : ex16FollowerGraph.label eLf = 0) (hsMf : ex16FollowerGraph.src eMf = vf)
    (htMf : ex16FollowerGraph.tgt eMf = ex16MinToFolHom.vertMap (ex16MinimalGraph.tgt eM))
    (hlMf : ex16FollowerGraph.label eMf = ex16MinimalGraph.label eM) :
    ex16MinimalGraph.vertexFollowerSet v₀ ⊆ ex16FollowerGraph.vertexFollowerSet vf := by
  intro w hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
  by_cases hL : ∃ n : ℕ, γ n ≠ eL
  · let n₀ := Nat.find hL; have hn₀ := Nat.find_spec hL
    have hpre : ∀ k < n₀, γ k = eL := fun k hk ↦ not_not.mp (Nat.find_min hL hk)
    have hsrc0 : ex16MinimalGraph.src (γ n₀) = v₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
      · rwa [h0]
      · have h := LabeledGraph.mem_oneSidedShift_iff.mp hγ (n₀ - 1)
        rw [hpre (n₀ - 1) (by omega), show n₀ - 1 + 1 = n₀ by omega, htL] at h; exact h.symm
    have hM : γ n₀ = eM := (h_out (γ n₀) hsrc0).resolve_left hn₀
    let γ' : ℕ → Fin 15 := fun k ↦
      if k < n₀ then eLf else if k = n₀ then eMf else ex16MinToFolHom.edgeMap (γ k)
    refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ',
      LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ ?_, ?_, funext fun k ↦ ?_⟩
    · rcases lt_trichotomy (k + 1) n₀ with hk1 | hk1 | hk1
      · simp only [γ', show k < n₀ by omega, hk1, ↓reduceIte, htLf, hsLf]
      · simp only [γ', show k < n₀ by omega, hk1, lt_irrefl, ↓reduceIte, htLf, hsMf]
      · by_cases hk0 : k = n₀
        · simp only [γ', hk0, lt_irrefl, ↓reduceIte, show ¬ n₀ + 1 < n₀ by omega,
            show n₀ + 1 ≠ n₀ by omega, htMf, ex16MinToFolHom.map_src, ← hM,
            LabeledGraph.mem_oneSidedShift_iff.mp hγ n₀]
        · simp only [γ', show ¬ k < n₀ by omega, hk0, show ¬ k + 1 < n₀ by omega,
            show k + 1 ≠ n₀ by omega, ↓reduceIte, ex16MinToFolHom.map_tgt,
            ex16MinToFolHom.map_src, LabeledGraph.mem_oneSidedShift_iff.mp hγ k]
    · by_cases hn₀ : 0 < n₀
      · simp only [γ', hn₀, ↓reduceIte, hsLf]
      · have h0 : n₀ = 0 := by omega
        simp only [γ', h0, lt_irrefl, ↓reduceIte, hsMf]
    · rw [← congrFun hlbl k, oneBlockCode_apply, oneBlockCode_apply]; dsimp only [γ']; split_ifs
      · rw [hpre k (by omega)]; exact hlLf.trans hlL.symm
      · rw [show k = n₀ by omega, hM]; exact hlMf
      · exact ex16MinToFolHom.map_label _
  · push Not at hL
    exact LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ eLf,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ htLf.trans hsLf.symm, hsLf,
      funext fun n ↦ by rw [← congrFun hlbl n, oneBlockCode_apply, oneBlockCode_apply, hL n]
                        exact hlLf.trans hlL.symm⟩

private theorem ex16_drop_fol_to_min {γ : ℕ → Fin 15} {w : ℕ → Fin 5}
    (hγ : γ ∈ ex16FollowerGraph.oneSidedShift) (hlbl : oneBlockCode ex16FollowerGraph.label γ = w)
    (n₀ : ℕ) (hpre : ∀ k < n₀, ex16FollowerGraph.label (γ k) = 0)
    (htail : (ex16FollowerGraph.tgt (γ n₀)).1 < 5) (eL eM : Fin 8) (v₀ : Fin 5)
    (hsL : ex16MinimalGraph.src eL = v₀) (htL : ex16MinimalGraph.tgt eL = v₀)
    (hlL : ex16MinimalGraph.label eL = 0) (hsM : ex16MinimalGraph.src eM = v₀)
    (htM : (ex16MinimalGraph.tgt eM).1 = (ex16FollowerGraph.tgt (γ n₀)).1)
    (hlM : ex16MinimalGraph.label eM = ex16FollowerGraph.label (γ n₀)) :
    w ∈ ex16MinimalGraph.vertexFollowerSet v₀ := by
  have hlt : ∀ d : ℕ, (γ (n₀ + 1 + d)).1 < 8 := fun d ↦ by
    induction d with
    | zero =>
      have hs : (ex16FollowerGraph.src (γ (n₀ + 1))).1 < 5 := by
        rw [← LabeledGraph.mem_oneSidedShift_iff.mp hγ n₀]; exact htail
      revert hs; generalize γ (n₀ + 1) = e; decide +revert
    | succ d ih =>
      rw [show n₀ + 1 + (d + 1) = n₀ + 1 + d + 1 by omega]
      exact ex16_lt8_step ih (LabeledGraph.mem_oneSidedShift_iff.mp hγ (n₀ + 1 + d))
  have hlt_gt : ∀ k > n₀, (γ k).1 < 8 := fun k hk ↦ by
    have h := hlt (k - n₀ - 1); rwa [show n₀ + 1 + (k - n₀ - 1) = k by omega] at h
  let γ' : ℕ → Fin 8 := fun k ↦ if k < n₀ then eL else if k = n₀ then eM else ex16CastEdge (γ k)
  refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ',
    LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ ?_, ?_, funext fun k ↦ ?_⟩
  · dsimp only [γ']; split_ifs <;> first
      | omega
      | (rw [show k = n₀ by omega]; apply Fin.ext
         rw [htM, (ex16CastEdge_spec _ (hlt_gt (n₀ + 1) (by omega))).1,
           LabeledGraph.mem_oneSidedShift_iff.mp hγ n₀])
      | (apply Fin.ext
         rw [(ex16CastEdge_spec _ (hlt_gt k (by omega))).2.1,
           (ex16CastEdge_spec _ (hlt_gt (k + 1) (by omega))).1,
           LabeledGraph.mem_oneSidedShift_iff.mp hγ k])
  · dsimp only [γ']; split_ifs <;> omega
  · rw [← congrFun hlbl k, oneBlockCode_apply, oneBlockCode_apply]; dsimp only [γ']; split_ifs
    · exact hlL.trans (hpre k (by omega)).symm
    · rw [show k = n₀ by omega]; exact hlM
    · exact (ex16CastEdge_spec _ (hlt_gt k (by omega))).2.2

private theorem ex16_first_nonloop {γ : ℕ → Fin 15} (hγ : γ ∈ ex16FollowerGraph.oneSidedShift)
    {v : Fin 7} {eL : Fin 15} (hsrc : ex16FollowerGraph.src (γ 0) = v)
    (htL : ex16FollowerGraph.tgt eL = v) (h : ∃ n : ℕ, γ n ≠ eL) :
    let n₀ := Nat.find h
    (∀ k < n₀, γ k = eL) ∧ ex16FollowerGraph.src (γ n₀) = v ∧ γ n₀ ≠ eL := by
  refine ⟨fun k hk ↦ not_not.mp (Nat.find_min h hk), ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · rwa [h0]
  · have ha := LabeledGraph.mem_oneSidedShift_iff.mp hγ (Nat.find h - 1)
    rw [not_not.mp (Nat.find_min h (by omega)), htL,
      show Nat.find h - 1 + 1 = Nat.find h by omega] at ha
    exact ha.symm

private theorem ex16FollowerGraph_vFS_five :
    ex16FollowerGraph.vertexFollowerSet 5 =
      ex16MinimalGraph.vertexFollowerSet 0 ∪ ex16MinimalGraph.vertexFollowerSet 3 := by
  ext w; constructor
  · intro hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
    by_cases h10 : ∃ n : ℕ, γ n ≠ 10
    · obtain ⟨hpre, hsrc0, hn₀⟩ := ex16_first_nonloop hγ hsrc rfl h10
      have h89 : γ (Nat.find h10) = 8 ∨ γ (Nat.find h10) = 9 := by
        revert hsrc0 hn₀; generalize γ (Nat.find h10) = e; decide +revert
      rcases h89 with h | h
      · exact Or.inl (ex16_drop_fol_to_min hγ hlbl (Nat.find h10)
          (fun k hk ↦ by simp [hpre k hk]) (by simp [h]) 0 1 0 rfl rfl rfl rfl (by simp [h])
          (by simp [h]))
      · exact Or.inr (ex16_drop_fol_to_min hγ hlbl (Nat.find h10)
          (fun k hk ↦ by simp [hpre k hk]) (by simp [h]) 5 6 3 rfl rfl rfl rfl (by simp [h])
          (by simp [h]))
    · push Not at h10
      exact Or.inl (LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 0,
        LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl,
        funext fun n ↦ by simpa [oneBlockCode_apply, h10 n] using congrFun hlbl n⟩)
  · rintro (hw | hw)
    · exact ex16_lift_min_to_fol 0 0 1 5 10 8 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hw
    · exact ex16_lift_min_to_fol 3 5 6 5 10 9 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hw

private theorem ex16FollowerGraph_vFS_six :
    ex16FollowerGraph.vertexFollowerSet 6 =
      ex16MinimalGraph.vertexFollowerSet 0 ∪ ex16MinimalGraph.vertexFollowerSet 1 ∪
        ex16MinimalGraph.vertexFollowerSet 3 := by
  ext w; constructor
  · intro hw; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw
    by_cases h14 : ∃ n : ℕ, γ n ≠ 14
    · obtain ⟨hpre, hsrc0, hn₀⟩ := ex16_first_nonloop hγ hsrc rfl h14
      have h123 : γ (Nat.find h14) = 11 ∨ γ (Nat.find h14) = 12 ∨ γ (Nat.find h14) = 13 := by
        revert hsrc0 hn₀; generalize γ (Nat.find h14) = e; decide +revert
      rcases h123 with h | h | h
      · exact Or.inl (Or.inl (ex16_drop_fol_to_min hγ hlbl (Nat.find h14)
          (fun k hk ↦ by simp [hpre k hk]) (by simp [h]) 0 1 0 rfl rfl rfl rfl (by simp [h])
          (by simp [h])))
      · exact Or.inl (Or.inr (ex16_drop_fol_to_min hγ hlbl (Nat.find h14)
          (fun k hk ↦ by simp [hpre k hk]) (by simp [h]) 2 3 1 rfl rfl rfl rfl (by simp [h])
          (by simp [h])))
      · exact Or.inr (ex16_drop_fol_to_min hγ hlbl (Nat.find h14)
          (fun k hk ↦ by simp [hpre k hk]) (by simp [h]) 5 6 3 rfl rfl rfl rfl (by simp [h])
          (by simp [h]))
    · push Not at h14
      exact Or.inl (Or.inl (LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 0,
        LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl,
        funext fun n ↦ by simpa [oneBlockCode_apply, h14 n] using congrFun hlbl n⟩))
  · rintro ((hw | hw) | hw)
    · exact ex16_lift_min_to_fol 0 0 1 6 14 11 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hw
    · exact ex16_lift_min_to_fol 1 2 3 6 14 12 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hw
    · exact ex16_lift_min_to_fol 3 5 6 6 14 13 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hw

theorem ex16FollowerGraph_isFollowerSeparated : ex16FollowerGraph.IsFollowerSeparated := by
  obtain ⟨hr2, hr3, hr4, hr12, hn12⟩ := ex16Min_witnesses
  have hf2 : ∀ v ∈ ({0, 5, 6} : Finset (Fin 7)),
      ex16Witness2 ∈ ex16FollowerGraph.vertexFollowerSet v := fun v hv ↦ by
    fin_cases v <;> first
      | exact absurd hv (by decide) | exact ex16FollowerGraph_vFS_cast 0 ▸ hr2
      | exact ex16FollowerGraph_vFS_five ▸ Or.inl hr2
      | exact ex16FollowerGraph_vFS_six ▸ Or.inl (Or.inl hr2)
  have hf3 : ∀ v ∈ ({1, 6} : Finset (Fin 7)),
      ex16Witness3 ∈ ex16FollowerGraph.vertexFollowerSet v := fun v hv ↦ by
    fin_cases v <;> first
      | exact absurd hv (by decide) | exact ex16FollowerGraph_vFS_cast 1 ▸ hr3
      | exact ex16FollowerGraph_vFS_six ▸ Or.inl (Or.inr hr3)
  have hf4 : ∀ v ∈ ({3, 5, 6} : Finset (Fin 7)),
      ex16Witness4 ∈ ex16FollowerGraph.vertexFollowerSet v := fun v hv ↦ by
    fin_cases v <;> first
      | exact absurd hv (by decide) | exact ex16FollowerGraph_vFS_cast 3 ▸ hr4
      | exact ex16FollowerGraph_vFS_five ▸ Or.inr hr4
      | exact ex16FollowerGraph_vFS_six ▸ Or.inr hr4
  have hn2 : ∀ v ∉ ({0, 5, 6} : Finset (Fin 7)),
      ex16Witness2 ∉ ex16FollowerGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 2) (by decide +revert) rfl
  have hn3 : ∀ v ∉ ({1, 6} : Finset (Fin 7)),
      ex16Witness3 ∉ ex16FollowerGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 3) (by decide +revert) rfl
  have hn4 : ∀ v ∉ ({3, 5, 6} : Finset (Fin 7)),
      ex16Witness4 ∉ ex16FollowerGraph.vertexFollowerSet v :=
    fun v hv ↦ not_mem_vFS (a := 4) (by decide +revert) rfl
  have hf12 : ex16Witness12 ∈ ex16FollowerGraph.vertexFollowerSet 4 :=
    ex16FollowerGraph_vFS_cast 4 ▸ hr12
  have hnf12 : ex16Witness12 ∉ ex16FollowerGraph.vertexFollowerSet 2 :=
    ex16FollowerGraph_vFS_cast 2 ▸ hn12
  rw [LabeledGraph.isFollowerSeparated_iff]; intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact (hn2 _ (by decide) (huv ▸ hf2 _ (by decide))).elim
    | exact (hn2 _ (by decide) (huv.symm ▸ hf2 _ (by decide))).elim
    | exact (hn3 _ (by decide) (huv ▸ hf3 _ (by decide))).elim
    | exact (hn3 _ (by decide) (huv.symm ▸ hf3 _ (by decide))).elim
    | exact (hn4 _ (by decide) (huv ▸ hf4 _ (by decide))).elim
    | exact (hn4 _ (by decide) (huv.symm ▸ hf4 _ (by decide))).elim
    | exact (hnf12 (huv ▸ hf12)).elim

theorem ex16FollowerGraph_presentedShift_eq :
    ex16FollowerGraph.presentedShift = ex16MinimalGraph.presentedShift := by
  refine le_antisymm (Subshift.le_iff_biLanguage_subset.mpr fun u hu ↦ ?_)
    ex16MinToFolHom.presentedShift_le
  rcases eq_or_ne u [] with rfl | hu_ne
  · exact nil_mem_biLanguage_iff.mpr ⟨_, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl, rfl⟩⟩
  · obtain ⟨y, hy, hyu⟩ := mem_biLanguage_iff.mp hu
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    have hmem_fol := mem_vFS_of_edgeShift hx rfl (w := fun n ↦ ex16FollowerGraph.label (x (n : ℤ)))
      fun _ ↦ rfl
    have hmem_min : ∃ v : Fin 5, (fun n : ℕ ↦ ex16FollowerGraph.label (x (n : ℤ))) ∈
        ex16MinimalGraph.vertexFollowerSet v := by
      generalize ex16FollowerGraph.src (x 0) = s at hmem_fol
      fin_cases s
      · exact ⟨0, (ex16FollowerGraph_vFS_cast 0).subset hmem_fol⟩
      · exact ⟨1, (ex16FollowerGraph_vFS_cast 1).subset hmem_fol⟩
      · exact ⟨2, (ex16FollowerGraph_vFS_cast 2).subset hmem_fol⟩
      · exact ⟨3, (ex16FollowerGraph_vFS_cast 3).subset hmem_fol⟩
      · exact ⟨4, (ex16FollowerGraph_vFS_cast 4).subset hmem_fol⟩
      · exact ((ex16FollowerGraph_vFS_five).subset hmem_fol).elim
          (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨3, h⟩)
      · exact ((ex16FollowerGraph_vFS_six).subset hmem_fol).elim
          (fun h ↦ h.elim (fun h' ↦ ⟨0, h'⟩) (fun h' ↦ ⟨1, h'⟩)) (fun h ↦ ⟨3, h⟩)
    obtain ⟨v, hv⟩ := hmem_min
    obtain ⟨γ, hγ, _, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hv
    refine (ex16MinimalGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mpr
      ⟨LabeledGraph.Walk.ofOneSidedShift hγ u.length,
       (List.ext_getElem (by simp) fun i hi _ ↦ by
         rw [LabeledGraph.Walk.getElem_label, LabeledGraph.Walk.ofOneSidedShift_def]
         simpa [oneBlockCode_apply] using congrFun hlbl i).trans hyu⟩

private theorem ex16_walk1_iff (a : Fin 5) (v : Fin 5) :
    (∃ p : ex16MinimalGraph.Walk [a].length,
      p.label = [a] ∧ p.tgt (List.length_pos_iff.mpr (List.cons_ne_nil a [])) = v) ↔
      ∃ e : Fin 8, ex16MinimalGraph.label e = a ∧ ex16MinimalGraph.tgt e = v := by
  refine ⟨fun ⟨p, hl, ht⟩ ↦ ⟨p.edges 0, ?_, by simpa [LabeledGraph.Walk.tgt_apply] using ht⟩,
    fun ⟨e, hl, ht⟩ ↦ ⟨LabeledGraph.Walk.single ex16MinimalGraph e,
      by rw [LabeledGraph.Walk.label_single, hl],
      by rw [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.edges_single]; exact ht⟩⟩
  have h0 := congrArg (fun l : List (Fin 5) ↦ l[0]?) hl
  simpa [LabeledGraph.Walk.label_def] using h0

private theorem ex16_twoSidedWordFollowerSet_singleton (a : Fin 5) :
    twoSidedWordFollowerSet (ex16MinimalGraph.presentedShift : Set (ℤ → Fin 5)) [a] =
      ex16FollowerGraph.vertexFollowerSet
        (match a with | 0 => 6 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 4) := by
  rw [ex16MinimalGraph_isEssential.twoSidedWordFollowerSet_presentedShift_eq_biUnion
    (List.cons_ne_nil a [])]
  ext z; simp only [mem_iUnion, Set.mem_ofPred_eq, ex16_walk1_iff]
  fin_cases a
  · rw [ex16FollowerGraph_vFS_six, mem_union, mem_union]
    have hd : ∀ (e : Fin 8) (v : Fin 5), ex16MinimalGraph.label e = 0 →
        ex16MinimalGraph.tgt e = v → v = 0 ∨ v = 1 ∨ v = 3 := by decide
    refine ⟨fun ⟨v, ⟨e, hl, ht⟩, hz⟩ ↦ by rcases hd e v hl ht with rfl | rfl | rfl <;> simp [hz],
      fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ ⟨0, ⟨0, rfl, rfl⟩, h⟩)
        (fun h ↦ ⟨1, ⟨2, rfl, rfl⟩, h⟩)) (fun h ↦ ⟨3, ⟨5, rfl, rfl⟩, h⟩)⟩
  · rw [ex16FollowerGraph_vFS_five, mem_union]
    have hd : ∀ (e : Fin 8) (v : Fin 5), ex16MinimalGraph.label e = 1 →
        ex16MinimalGraph.tgt e = v → v = 0 ∨ v = 3 := by decide
    refine ⟨fun ⟨v, ⟨e, hl, ht⟩, hz⟩ ↦ by rcases hd e v hl ht with rfl | rfl <;> simp [hz],
      fun h ↦ h.elim (fun h ↦ ⟨0, ⟨7, rfl, rfl⟩, h⟩) (fun h ↦ ⟨3, ⟨4, rfl, rfl⟩, h⟩)⟩
  · rw [show (1 : Fin 7) = ⟨(1 : Fin 5).1, by omega⟩ from rfl, ex16FollowerGraph_vFS_cast]
    have hd : ∀ (e : Fin 8) (v : Fin 5), ex16MinimalGraph.label e = 2 →
        ex16MinimalGraph.tgt e = v → v = 1 := by decide
    exact ⟨fun ⟨v, ⟨e, hl, ht⟩, hz⟩ ↦ hd e v hl ht ▸ hz, fun h ↦ ⟨1, ⟨1, rfl, rfl⟩, h⟩⟩
  · rw [show (2 : Fin 7) = ⟨(2 : Fin 5).1, by omega⟩ from rfl, ex16FollowerGraph_vFS_cast]
    have hd : ∀ (e : Fin 8) (v : Fin 5), ex16MinimalGraph.label e = 3 →
        ex16MinimalGraph.tgt e = v → v = 2 := by decide
    exact ⟨fun ⟨v, ⟨e, hl, ht⟩, hz⟩ ↦ hd e v hl ht ▸ hz, fun h ↦ ⟨2, ⟨3, rfl, rfl⟩, h⟩⟩
  · rw [show (4 : Fin 7) = ⟨(4 : Fin 5).1, by omega⟩ from rfl, ex16FollowerGraph_vFS_cast]
    have hd : ∀ (e : Fin 8) (v : Fin 5), ex16MinimalGraph.label e = 4 →
        ex16MinimalGraph.tgt e = v → v = 4 := by decide
    exact ⟨fun ⟨v, ⟨e, hl, ht⟩, hz⟩ ↦ hd e v hl ht ▸ hz, fun h ↦ ⟨4, ⟨6, rfl, rfl⟩, h⟩⟩

/-- Example `\label{16-10-25}` / Fig. `\label{16-10-25c}`: `ex16FollowerGraph` is isomorphic as a
labeled graph to the follower-set graph of `ex16MinimalGraph.presentedShift`. -/
theorem ex16FollowerGraph_equiv_followerSetGraph :
    Nonempty (LabeledGraphEquiv ex16FollowerGraph
      (followerSetGraph (ex16MinimalGraph.presentedShift : Set (ℤ → Fin 5)))) := by
  let S : Set (ℤ → Fin 5) := (ex16MinimalGraph.presentedShift : Set (ℤ → Fin 5))
  have hmem_single (e : Fin 8) : [ex16MinimalGraph.label e] ∈ biLanguage S :=
    (ex16MinimalGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil
      (List.cons_ne_nil _ [])).mpr
      ⟨LabeledGraph.Walk.single ex16MinimalGraph e, LabeledGraph.Walk.label_single _ _⟩
  have hmem_two (e₁ e₂ : Fin 8) (hadj : ex16MinimalGraph.tgt e₁ = ex16MinimalGraph.src e₂) :
      [ex16MinimalGraph.label e₁, ex16MinimalGraph.label e₂] ∈ biLanguage S :=
    (ex16MinimalGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil
      (List.cons_ne_nil _ [_])).mpr ⟨⟨fun i ↦ if i.1 = 0 then e₁ else e₂, fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hadj⟩, List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [LabeledGraph.Walk.getElem_label]
        rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl⟩
  have htwo_eq (a b : Fin 5) (e : Fin 15) (h : ex16FollowerGraph.label e = b)
      (hsrc : ex16FollowerGraph.src e =
        (match a with | 0 => 6 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 4)) :
      twoSidedWordFollowerSet S [a, b] =
        ex16FollowerGraph.vertexFollowerSet (ex16FollowerGraph.tgt e) := by
    change twoSidedWordFollowerSet S ([a] ++ [b]) = _
    rw [twoSidedWordFollowerSet_append, wordSeqLeftQuotient_singleton,
      ex16_twoSidedWordFollowerSet_singleton a, ← h, ← hsrc]
    exact seqLeftQuotient_vFS_of_edge ex16FollowerGraph_isRightResolving e
  have hv_mem (v : Fin 7) : ∃ w ∈ biLanguage S, w ≠ [] ∧
      twoSidedWordFollowerSet S w = ex16FollowerGraph.vertexFollowerSet v := by
    fin_cases v
    · exact ⟨[4, 1], hmem_two 6 7 rfl, List.cons_ne_nil _ _, htwo_eq 4 1 7 rfl rfl⟩
    · exact ⟨[2], hmem_single 1, List.cons_ne_nil _ _, ex16_twoSidedWordFollowerSet_singleton 2⟩
    · exact ⟨[3], hmem_single 3, List.cons_ne_nil _ _, ex16_twoSidedWordFollowerSet_singleton 3⟩
    · exact ⟨[3, 1], hmem_two 3 4 rfl, List.cons_ne_nil _ _, htwo_eq 3 1 4 rfl rfl⟩
    · exact ⟨[4], hmem_single 6, List.cons_ne_nil _ _, ex16_twoSidedWordFollowerSet_singleton 4⟩
    · exact ⟨[1], hmem_single 4, List.cons_ne_nil _ _, ex16_twoSidedWordFollowerSet_singleton 1⟩
    · exact ⟨[0], hmem_single 0, List.cons_ne_nil _ _, ex16_twoSidedWordFollowerSet_singleton 0⟩
  have hsurj_w : ∀ w : List (Fin 5), w ∈ biLanguage S → w ≠ [] →
      ∃ v : Fin 7, twoSidedWordFollowerSet S w = ex16FollowerGraph.vertexFollowerSet v := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => intro _ h; exact (h rfl).elim
    | append_singleton u a ih =>
      intro hua _
      rcases eq_or_ne u [] with rfl | hu_ne
      · exact ⟨_, ex16_twoSidedWordFollowerSet_singleton a⟩
      · have hu : u ∈ biLanguage S := by
          obtain ⟨y, hy, hyu⟩ := mem_biLanguage_iff.mp hua
          refine mem_biLanguage_iff.mpr ⟨y, hy, List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩
          have h1 := congrArg (fun l : List (Fin 5) ↦ l[i]?) hyu
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn,
            List.getElem?_eq_getElem (by simp; omega),
            List.getElem_append_left (by simpa using hi)] at h1
          rw [List.getElem_ofFn]; exact Option.some.inj h1
        obtain ⟨v, hv⟩ := ih hu hu_ne
        have hne := twoSidedWordFollowerSet_nonempty_iff.mpr hua
        rw [twoSidedWordFollowerSet_append, wordSeqLeftQuotient_singleton, hv] at hne ⊢
        obtain ⟨r, hr⟩ := hne
        rw [mem_seqLeftQuotient_iff, LabeledGraph.mem_vertexFollowerSet_iff] at hr
        obtain ⟨γ, _, hsrc, hlbl⟩ := hr
        have ha : ex16FollowerGraph.label (γ 0) = a := by
          simpa [oneBlockCode_apply, PiNat.prependWord_apply_of_lt] using congrFun hlbl 0
        exact ⟨ex16FollowerGraph.tgt (γ 0),
          by rw [← ha, ← hsrc, seqLeftQuotient_vFS_of_edge ex16FollowerGraph_isRightResolving]⟩
  let φ : LabeledGraphHom ex16FollowerGraph (followerSetGraph S) :=
    ⟨fun v ↦ ⟨ex16FollowerGraph.vertexFollowerSet v, hv_mem v⟩,
     fun e ↦ ⟨⟨ex16FollowerGraph.vertexFollowerSet (ex16FollowerGraph.src e), hv_mem _⟩,
       ex16FollowerGraph.label e,
       ⟨ex16FollowerGraph.vertexFollowerSet (ex16FollowerGraph.tgt e), hv_mem _⟩,
       (seqLeftQuotient_vFS_of_edge ex16FollowerGraph_isRightResolving e).symm⟩,
     fun _ ↦ followerSetGraph_src S _, fun _ ↦ followerSetGraph_tgt S _,
     fun _ ↦ followerSetGraph_label S _⟩
  refine ⟨LabeledGraphEquiv.ofRightResolvingBijective φ ex16FollowerGraph_isRightResolving
    (followerSetGraph_isRightResolving S)
    ⟨fun u v h ↦ (LabeledGraph.isFollowerSeparated_iff.mp ex16FollowerGraph_isFollowerSeparated)
        (congrArg Subtype.val h),
     fun U ↦ by
        obtain ⟨w, hw, hw_ne, hw_eq⟩ := U.2; obtain ⟨v, hv⟩ := hsurj_w w hw hw_ne
        exact ⟨v, Subtype.ext (hv.symm.trans hw_eq)⟩⟩ fun v e' hs ↦ ?_⟩
  obtain ⟨r, hr⟩ := e'.tgt.nonempty_coe
  have hsr : e'.src.1 = ex16FollowerGraph.vertexFollowerSet v := by
    simpa [followerSetGraph_src] using congrArg Subtype.val hs
  rw [e'.tgt_eq, hsr, mem_seqLeftQuotient_iff] at hr
  obtain ⟨γ, _, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hr
  exact ⟨γ 0, hsrc, by
    rw [followerSetGraph_label]
    simpa [oneBlockCode_apply, PiNat.prependWord_apply_of_lt] using congrFun hlbl 0⟩

/-- In Fig. `\label{16-10-25c}`, vertex `5` (`10`) is not regular. -/
theorem not_isRegularVertex_ex16FollowerGraph_v10 : ¬ IsRegularVertex ex16FollowerGraph 5 := by
  intro hreg; obtain ⟨z, hz, hztgt, hzeq⟩ := isRegularVertex_iff.mp hreg
  have h10 : ∀ k : ℕ, z (-1 - (k : ℤ)) = 10 := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]; revert hztgt; generalize z (-1) = e; decide +revert
    | succ m ih =>
      have h := LabeledGraph.mem_edgeShift_iff.mp hz (-1 - ((m + 1 : ℕ) : ℤ))
      rw [show -1 - ((m + 1 : ℕ) : ℤ) + 1 = -1 - (m : ℤ) by omega, ih] at h
      revert h; generalize z (-1 - ((m + 1 : ℕ) : ℤ)) = e; decide +revert
  let x' : ℤ → Fin 15 := fun i ↦ if i ≤ -1 then 2 else if i = 0 then 3 else if i = 1 then 4 else 5
  exact not_mem_vFS (w := fun n : ℕ ↦ ex16FollowerGraph.label (x' (n : ℤ))) (a := 3)
    (by decide) rfl <|
    hzeq ▸ mem_rayFollowerSet_iff.mpr ⟨oneBlockCode ex16FollowerGraph.label x',
      LabeledGraph.mem_presentedShift_iff.mpr ⟨x', LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
        dsimp only [x']; split_ifs <;> first | rfl | omega, rfl⟩,
      fun i hi ↦ by
        have hzi : z i = 10 := by rw [show i = -1 - ((-1 - i).toNat : ℤ) by omega]; exact h10 _
        simp [oneBlockCode_apply, x', hi, hzi],
      fun _ ↦ rfl⟩

/-- In Fig. `\label{16-10-25c}`, every vertex other than `5` (`10`) is regular. -/
theorem isRegularVertex_ex16FollowerGraph_of_ne_five (v : Fin 7) (hv : v ≠ 5) :
    IsRegularVertex ex16FollowerGraph v := by
  have hv6 : IsRegularVertex ex16FollowerGraph 6 := by
    refine isRegularVertex_iff_superset.mpr
      ⟨fun _ ↦ 14, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl, rfl, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, hyneg, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    rw [ex16FollowerGraph_presentedShift_eq] at hy
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    have hl : ex16MinimalGraph.label (x (-1)) = 0 := by
      simpa [oneBlockCode_apply] using hyneg (-1) le_rfl
    have hsrc0 : ex16MinimalGraph.src (x 0) = 0 ∨ ex16MinimalGraph.src (x 0) = 1 ∨
        ex16MinimalGraph.src (x 0) = 3 := by
      rw [← (by simpa using LabeledGraph.mem_edgeShift_iff.mp hx (-1) :
        ex16MinimalGraph.tgt (x (-1)) = ex16MinimalGraph.src (x 0))]
      revert hl; generalize x (-1) = e; decide +revert
    have hmem := mem_vFS_of_edgeShift hx rfl fun n ↦ by simpa [oneBlockCode_apply] using hypos n
    rw [ex16FollowerGraph_vFS_six]
    rcases hsrc0 with h | h | h <;> rw [h] at hmem <;> simp [hmem]
  have p := fun e : Fin 15 ↦ LabeledGraph.HasPosPath.of_edge (G := ex16FollowerGraph) e
  have hreg {u : Fin 7} (hp : ex16FollowerGraph.HasPosPath 6 u) :
      IsRegularVertex ex16FollowerGraph u :=
    isRegularVertex_of_hasPosPath ex16FollowerGraph_isEssential.hasNoSinks
      ex16FollowerGraph_isRightResolving hp hv6
  fin_cases v <;> first
    | exact (hv rfl).elim | exact hv6 | exact hreg (p 11) | exact hreg (p 12)
    | exact hreg (p 13) | exact hreg ((p 13).trans (p 7)) | exact hreg ((p 12).trans (p 4))

/-- The future cover of `ex16MinimalGraph.presentedShift` is isomorphic to
`regularSubgraph ex16FollowerGraph`, which has `6` vertices (strictly fewer than the `7` vertices
of the follower-set graph). -/
theorem ex16_futureCover_equiv_regularSubgraph :
    Nonempty (LabeledGraphEquiv
      (futureCoverGraph (ex16MinimalGraph.presentedShift : Set (ℤ → Fin 5)))
      (regularSubgraph ex16FollowerGraph)) := by
  have hY := ex16MinimalGraph.presentedShift_isSofic; let _ := hY.finite_followerSetEdge
  obtain ⟨e₁⟩ := prop_16_10_25e hY; obtain ⟨e₂⟩ := ex16FollowerGraph_equiv_followerSetGraph
  exact ⟨e₁.trans (regularSubgraphEquiv e₂.symm)⟩

/-- `regularVertices ex16FollowerGraph` has cardinality `6`, and hence
`FutureCoverVertex ex16MinimalGraph.presentedShift` has cardinality `6 < 7`. -/
theorem natCard_regularVertices_ex16FollowerGraph :
    Nat.card {v : Fin 7 // IsRegularVertex ex16FollowerGraph v} = 6 ∧
      Nat.card (FutureCoverVertex (ex16MinimalGraph.presentedShift : Set (ℤ → Fin 5))) = 6 := by
  let f : {v : Fin 7 // IsRegularVertex ex16FollowerGraph v} ≃ {v : Fin 7 // v ≠ 5} :=
    ⟨fun v ↦ ⟨v.1, fun h ↦ not_isRegularVertex_ex16FollowerGraph_v10 (h ▸ v.2)⟩,
     fun v ↦ ⟨v.1, isRegularVertex_ex16FollowerGraph_of_ne_five v.1 v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : regularVertices ex16FollowerGraph ≃ {v : Fin 7 // IsRegularVertex ex16FollowerGraph v} :=
    ⟨fun v ↦ ⟨v.1, mem_regularVertices_iff.mp v.2⟩,
     fun v ↦ ⟨v.1, mem_regularVertices_iff.mpr v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h6 : Nat.card {v : Fin 7 // IsRegularVertex ex16FollowerGraph v} = 6 := by
    rw [Nat.card_congr f, Nat.card_eq_fintype_card]; decide
  obtain ⟨e⟩ := ex16_futureCover_equiv_regularSubgraph
  exact ⟨h6, (Nat.card_congr (e.vertEquiv.trans g)).trans h6⟩

end Ex16Follower

end Papers.arxiv_2512_01368
