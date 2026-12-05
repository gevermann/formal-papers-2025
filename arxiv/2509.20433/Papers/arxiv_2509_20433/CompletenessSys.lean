module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.CompletenessDir
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Independence-System Completeness and Theorem 1 for Observe&Do Equivalence

This module proves the negative Observe&Do dominance lemmas for differing marginalization and
selection independence systems (`le_diff_marginal_structure`, `le_diff_selected_structure`) and
combines them with the canonicalization lift and directed-edge lemmas from `CompletenessDir` to
establish Theorem 1 (`thm:diff-slp-implies-diff-model`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».not_obsAndDoDominates_of_margSys_diff`
- `Papers.«arxiv-2509.20433».not_obsAndDoDominates_of_selSys_diff`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_of_slp_eq`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_iff_slp_eq`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_forall_iff_slp_eq`
- `Papers.«arxiv-2509.20433».not_obsAndDoEquiv_of_slp_ne`

## Source correspondence

- `arXiv:2509.20433`, `supp_arXiv.tex`, Section `app_diff_slp_diff_model`:
  `le_diff_marginal_structure` and `le_diff_selected_structure`.
- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_smDG_captures_everything`:
  Theorem `thm:diff-slp-implies-diff-model` (Observe&Do equivalence characterizes equality of
  selected-latent projections `slp D = slp D'`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

private lemma visChildrenMarg_mem_margSys {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) (m : (G.canDAG hLift).M) :
    (G.canDAG hLift).visChildrenMarg m ∈ G.margSys := by
  have hmem : (G.canDAG hLift).visChildrenMarg m ∈ (slpOfGraph G.canGraph).margSys :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨_, ⟨m, rfl⟩, Set.Subset.rfl⟩)
  rwa [slpOfGraph_canGraph_eq G] at hmem

private lemma visParentsSel_mem_selSys {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) (s : (G.canDAG hLift).S) :
    (G.canDAG hLift).visParentsSel s ∈ G.selSys := by
  have hmem : (G.canDAG hLift).visParentsSel s ∈ (slpOfGraph G.canGraph).selSys :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨_, ⟨s, rfl⟩, Set.Subset.rfl⟩)
  rwa [slpOfGraph_canGraph_eq G] at hmem

private lemma exists_not_adj_marg_of_not_mem {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) {A : Set V} (hnot : A ∉ G.margSys) (m : (G.canDAG hLift).M) :
    ∃ w ∈ A, ¬ (G.canDAG hLift).graph.Adj (.marg m) (.vis w) := by
  by_contra hAll; push Not at hAll
  apply hnot
  exact G.margSys.subset_mem (visChildrenMarg_mem_margSys G hLift m) fun w hw ↦
    CausalGraph.mem_visChildrenMarg_iff.mpr (hAll w hw)

private lemma exists_not_adj_sel_of_not_mem {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) {A : Set V} (hnot : A ∉ G.selSys) (s : (G.canDAG hLift).S) :
    ∃ v ∈ A, ¬ (G.canDAG hLift).graph.Adj (.vis v) (.sel s) := by
  by_contra hAll; push Not at hAll
  apply hnot
  exact G.selSys.subset_mem (visParentsSel_mem_selSys G hLift s) fun v hv ↦
    CausalGraph.mem_visParentsSel_iff.mpr (hAll v hv)

/-! ### `le_diff_marginal_structure` -/

private lemma fin2_cases_sys (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma unique_marg_of_adj_sel {V : Type u} [Fintype V] (G : SmDG V) (hLift : G.IsLiftable)
    {m₁ m₂ : (G.canDAG hLift).M} {s : (G.canDAG hLift).S}
    (h₁ : (G.canDAG hLift).graph.Adj (.marg m₁) (.sel s))
    (h₂ : (G.canDAG hLift).graph.Adj (.marg m₂) (.sel s)) : m₁ = m₂ := by
  rcases m₁ with e₁ | _ <;> rcases m₂ with e₂ | _ <;> rcases s with e | _ <;>
    first | exact congrArg Sum.inl (h₁.trans h₂.symm) | exact h₁.elim | exact h₂.elim

private lemma ofKernels_visFun {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {αM : G.M → Type (max u v)} [∀ m, Fintype (αM m)]
    [∀ m, Nonempty (αM m)] {αS : G.S → Type (max u v)} [∀ s, Fintype (αS s)]
    (zeroS : ∀ s, αS s) (visF margK selK hMarg hSel) (c : V)
    (pa : ∀ u : G.graph.inNeighborSet (.vis c), causalSpaceFamily α αM αS u.1) :
    (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).visFun
      c pa = visF c pa := by
  have h := (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg
    hSel).K_vis_apply c pa (ULift.up (visF c pa))
  rw [show (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg
    hSel).K (.vis c) pa (ULift.up (visF c pa)) = indEq (visF c pa) (visF c pa) from
      CausalParam.ofKernelsK_vis visF margK selK c pa (ULift.up (visF c pa)), indEq_self] at h
  by_contra hne
  rw [indEq_of_ne (Ne.symm hne)] at h
  exact one_ne_zero h

private lemma exists_witness_margSys {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) {A : Set V} [DecidablePred (· ∈ A)] (hA : A ∈ G.margSys)
    (hAne : A.Nonempty) (α : V → Type v) [∀ c, Fintype (α c)] (z0 z1 : ∀ c, α c) :
    ∃ P : CausalParam (G.canDAG hLift).toCausalGraph α,
      let Q₀ := pointDist z0
      let z1A : ∀ c, α c := fun c ↦ if c ∈ A then z1 c else z0 c
      0 < smiSelProb P Q₀ ∧
      0 < smiJointWeight P Q₀ z0 z0 ∧
      0 < smiJointWeight P Q₀ z0 z1A ∧
      (∀ xFlat, 0 < smiJointWeight P Q₀ z0 xFlat →
        (∀ v ∈ A, xFlat v = z0 v) ∨ (∀ v ∈ A, xFlat v = z1 v)) := by
  classical
  let D := G.canDAG hLift
  obtain ⟨MA, hMA, hSub⟩ := G.margSys.exists_nonemptyMaxFaces_superset hA hAne
  let m₀ : D.M := .inr ⟨MA, hMA⟩
  have hadj : ∀ c ∈ A, D.graph.Adj (.marg m₀) (.vis c) := fun c hc ↦ hSub hc
  let αM : D.M → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let visF : ∀ c : V, (∀ u : D.graph.inNeighborSet (.vis c),
      causalSpaceFamily α αM αS u.1) → α c := fun c pa ↦
    if hc : c ∈ A then
      if (pa ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr (hadj c hc)⟩).down = 1
      then z1 c else z0 c
    else z0 c
  let margK : ∀ m : D.M, (∀ u : D.graph.inNeighborSet (.marg m),
      causalSpaceFamily α αM αS u.1) → αM m → ℝ := fun m _ ↦
    if m = m₀ then bernoulliULift (1 / 2) else bernoulliULift 1
  let selK : ∀ s : D.S, (∀ u : D.graph.inNeighborSet (.sel s),
      causalSpaceFamily α αM αS u.1) → αS s → ℝ := fun _ _ ↦ bernoulliULift 1
  let P : CausalParam D.toCausalGraph α :=
    CausalParam.ofKernels αM αS (fun _ ↦ ULift.up 0) visF margK selK
      (fun m _ ↦ by
        dsimp only [margK]; split_ifs
        · exact isProbDist_bernoulliULift (by norm_num) (by norm_num)
        · exact isProbDist_bernoulliULift zero_le_one le_rfl)
      (fun _ _ ↦ isProbDist_bernoulliULift zero_le_one le_rfl)
  have hK_marg : ∀ m pa y, P.K (.marg m) pa y = margK m pa y := fun m pa y ↦
    CausalParam.ofKernelsK_marg visF margK selK m pa y
  have hK_sel : ∀ s pa y, P.K (.sel s) pa y = selK s pa y := fun s pa y ↦
    CausalParam.ofKernelsK_sel visF margK selK s pa y
  let z1A : ∀ c, α c := fun c ↦ if c ∈ A then z1 c else z0 c
  let Q₀ := pointDist z0
  have hPt : ∀ (t₀ : Fin 2) (target : ∀ c, α c),
      (∀ c ∈ A, target c = if t₀ = 1 then z1 c else z0 c) → (∀ c ∉ A, target c = z0 c) →
      0 < smiJointWeight P Q₀ z0 target := by
    intro t₀ target htA htN
    let xM₀ : ∀ m : D.M, P.αM m := fun m ↦ if m = m₀ then ULift.up t₀ else ULift.up 0
    refine smiJointWeight_pos_of_fullJoint_pos P (isProbMass_pointDist z0) (xM := xM₀)
      (smiFullJoint_pos_of_factors (by simp [indEq_self]) (fun c ↦ ?_) (fun m ↦ ?_)
        (fun s ↦ ?_))
    · dsimp only [P]; rw [ofKernels_visFun]
      by_cases hc : c ∈ A
      · dsimp only [visF]; rw [dite_eq_left_of_eq_true (eq_true hc)]
        simp only [CausalParam.mkAssign_marg, xM₀, ↓reduceIte]; exact htA c hc
      · dsimp only [visF]; rw [dite_eq_right_of_eq_false (eq_false hc)]; exact htN c hc
    · rw [hK_marg]; dsimp only [margK]
      by_cases hm : m = m₀
      · subst hm; simp only [↓reduceIte, xM₀]
        rcases fin2_cases_sys t₀ with rfl | rfl
        · rw [bernoulliULift_zero]; norm_num
        · rw [bernoulliULift_one]; norm_num
      · simp only [hm, ↓reduceIte, xM₀, bernoulliULift_zero, zero_lt_one]
    · rw [hK_sel, show P.zeroS s = ULift.up 0 from rfl]; dsimp only [selK]
      rw [bernoulliULift_zero]; exact zero_lt_one
  have hJW0 : 0 < smiJointWeight P Q₀ z0 z0 :=
    hPt 0 z0 (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  have hJW1 : 0 < smiJointWeight P Q₀ z0 z1A :=
    hPt 1 z1A (fun c hc ↦ by simp [z1A, hc]) (fun c hc ↦ by simp [z1A, hc])
  have hSel : 0 < smiSelProb P Q₀ := by
    rw [smiSelProb_pointDist]
    exact Finset.sum_pos' (fun y _ ↦ smiJointWeight_nonneg P (isProbMass_pointDist z0) z0 y)
      ⟨z0, Finset.mem_univ _, hJW0⟩
  refine ⟨P, hSel, hJW0, hJW1, fun xFlat hx ↦ ?_⟩
  obtain ⟨xM, hxM⟩ := exists_xM_pos_of_smiJointWeight_pos hx
  obtain ⟨_, hVis, _, _⟩ := fullJoint_pos_factors (isProbMass_pointDist z0) hxM
  rcases fin2_cases_sys (xM m₀).down with h0 | h1
  · left; intro v hv
    have hv' := hVis v
    dsimp only [P] at hv'; rw [ofKernels_visFun] at hv'; dsimp only [visF] at hv'
    rw [dite_eq_left_of_eq_true (eq_true hv)] at hv'
    simp only [CausalParam.mkAssign_marg, h0] at hv'
    simpa using hv'
  · right; intro v hv
    have hv' := hVis v
    dsimp only [P] at hv'; rw [ofKernels_visFun] at hv'; dsimp only [visF] at hv'
    rw [dite_eq_left_of_eq_true (eq_true hv)] at hv'
    simp only [CausalParam.mkAssign_marg, h1] at hv'
    simpa using hv'

/-- If `A ∈ (slp D).margSys` is nonempty and `A ∉ (slp D').margSys`, then `D'` cannot
Observe&Do dominate `D` (`supp_arXiv.tex`, Lemma `le_diff_marginal_structure`). -/
theorem not_obsAndDoDominates_of_margSys_diff {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)]
    {A : Set V} (hA : A ∈ (slp D).margSys) (hAne : A.Nonempty) (hnot : A ∉ (slp D').margSys) :
    ¬ ObsAndDoDominates D D' α := by
  classical
  intro hDom
  let hLift := isLiftable_slp D; let hLift' := isLiftable_slp D'
  have hDomCan := obsAndDoDominates_canDAG_slp hLift hLift' hDom
  obtain ⟨z0, z1, hz01⟩ := exists_pair_ne_pi (α := α)
  obtain ⟨P, hSel, hJW0, hJW1, hSupp⟩ := exists_witness_margSys (slp D) hLift hA hAne α z0 z1
  let Q₀ := pointDist z0
  let z1A : ∀ c, α c := fun c ↦ if c ∈ A then z1 c else z0 c
  have hmem : (Q₀, smiDist P Q₀) ∈ smiPairs P :=
    mem_smiPairs_iff.mpr ⟨isProbMass_pointDist z0, hSel, rfl⟩
  obtain ⟨P', _, hPairs⟩ := mem_smiModel_iff.mp ((obsAndDoDominates_iff.mp hDomCan)
    (mem_smiModel_iff.mpr ⟨P, ⟨_, hmem⟩, rfl⟩))
  obtain ⟨_, hSel', hDistEq⟩ := mem_smiPairs_iff.mp (hPairs ▸ hmem)
  dsimp only at hSel' hDistEq
  have hJW0' : 0 < smiJointWeight P' Q₀ z0 z0 := by
    have hD0 : smiDist P' Q₀ (z0, z0) = smiDist P Q₀ (z0, z0) := (congrFun hDistEq (z0, z0)).symm
    rw [smiDist_apply, smiDist_apply] at hD0; dsimp only at hD0
    exact (div_pos_iff_of_pos_right hSel').mp (hD0 ▸ div_pos hJW0 hSel)
  have hJW1' : 0 < smiJointWeight P' Q₀ z0 z1A := by
    have hD1 : smiDist P' Q₀ (z0, z1A) = smiDist P Q₀ (z0, z1A) :=
      (congrFun hDistEq (z0, z1A)).symm
    rw [smiDist_apply, smiDist_apply] at hD1; dsimp only at hD1
    exact (div_pos_iff_of_pos_right hSel').mp (hD1 ▸ div_pos hJW1 hSel)
  obtain ⟨xM0, hxM0⟩ := exists_xM_pos_of_smiJointWeight_pos hJW0'
  obtain ⟨xM1, hxM1⟩ := exists_xM_pos_of_smiJointWeight_pos hJW1'
  obtain ⟨_, hVis0, hMarg0, hSel0⟩ := fullJoint_pos_factors (isProbMass_pointDist z0) hxM0
  obtain ⟨_, hVis1, hMarg1, hSel1⟩ := fullJoint_pos_factors (isProbMass_pointDist z0) hxM1
  let D'_can := (slp D').canDAG hLift'
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D'_can.toCausalGraph).mp
    (isExogTerm_canGraph (slp D'))
  let xMix : Finset D'_can.M → (∀ m : D'_can.M, P'.αM m) :=
    fun T m ↦ if m ∈ T then xM1 m else xM0 m
  let visAt : (∀ m : D'_can.M, P'.αM m) → (∀ c, α c) :=
    fun xM c ↦ P'.visFun c (fun u ↦ P'.mkAssign z0 xM P'.zeroS u.1)
  have hMix_same : ∀ T : Finset D'_can.M,
      ∀ v ∈ A, ∀ w ∈ A, visAt (xMix T) v = z0 v ↔ visAt (xMix T) w = z0 w := by
    intro T
    have hFJ : 0 < smiFullJoint P' Q₀ z0 (visAt (xMix T)) (xMix T) P'.zeroS := by
      refine smiFullJoint_pos_of_factors
        (by dsimp only [Q₀]; rw [pointDist_apply, indEq_self]; exact zero_lt_one)
        (fun _ ↦ rfl) (fun m ↦ ?_) (fun s ↦ ?_)
      · have hPa0 : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
            P'.mkAssign z0 (xMix T) P'.zeroS u.1) =
            fun ⟨u, _⟩ ↦ P'.mkAssign z0 xM0 P'.zeroS u :=
          funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
        have hPa1 : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
            P'.mkAssign z0 (xMix T) P'.zeroS u.1) =
            fun ⟨u, _⟩ ↦ P'.mkAssign z0 xM1 P'.zeroS u :=
          funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
        by_cases hm : m ∈ T
        · have hmx : xMix T m = xM1 m := ite_eq_left_iff.mpr fun h ↦ (h hm).elim
          rw [hPa1, hmx]; exact hMarg1 m
        · have hmx : xMix T m = xM0 m := ite_eq_right_iff.mpr fun h ↦ (hm h).elim
          rw [hPa0, hmx]; exact hMarg0 m
      · by_cases hs : ∃ m : D'_can.M, D'_can.graph.Adj (.marg m) (.sel s) ∧ m ∈ T
        · obtain ⟨m₀, hm₀, hm₀T⟩ := hs
          have hPa : (fun u : D'_can.graph.inNeighborSet (.sel s) ↦
                P'.mkAssign z0 (xMix T) P'.zeroS u.1) =
              fun ⟨u, _⟩ ↦ P'.mkAssign z0 xM1 P'.zeroS u := by
            funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s''
            · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
            · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
              have hm : m = m₀ := unique_marg_of_adj_sel (slp D') hLift'
                (Digraph.mem_inNeighborSet_iff.mp hu) hm₀
              exact ite_eq_left_iff.mpr fun h ↦ (h (hm ▸ hm₀T)).elim
            · exact (hNoOutS s'' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
          rw [hPa]; exact hSel1 s
        · have hPa : (fun u : D'_can.graph.inNeighborSet (.sel s) ↦
                P'.mkAssign z0 (xMix T) P'.zeroS u.1) =
              fun ⟨u, _⟩ ↦ P'.mkAssign z0 xM0 P'.zeroS u := by
            funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s''
            · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
            · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
              have hmT : m ∉ T := fun hT ↦ hs ⟨m, Digraph.mem_inNeighborSet_iff.mp hu, hT⟩
              exact ite_eq_right_iff.mpr fun h ↦ (hmT h).elim
            · exact (hNoOutS s'' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
          rw [hPa]; exact hSel0 s
    have hPos' : 0 < smiJointWeight P' Q₀ z0 (visAt (xMix T)) :=
      smiJointWeight_pos_of_fullJoint_pos P' (isProbMass_pointDist z0) hFJ
    have hPos : 0 < smiJointWeight P Q₀ z0 (visAt (xMix T)) := by
      have hD : smiDist P Q₀ (z0, visAt (xMix T)) = smiDist P' Q₀ (z0, visAt (xMix T)) :=
        congrFun hDistEq (z0, visAt (xMix T))
      rw [smiDist_apply, smiDist_apply] at hD; dsimp only at hD
      exact (div_pos_iff_of_pos_right hSel).mp (hD ▸ div_pos hPos' hSel')
    rcases hSupp (visAt (xMix T)) hPos with hall0 | hall1
    · exact fun v hv w hw ↦ by simp [hall0 v hv, hall0 w hw]
    · exact fun v hv w hw ↦ by simp [hall1 v hv, hall1 w hw, (hz01 v).symm, (hz01 w).symm]
  have hInd : ∀ T : Finset D'_can.M, ∀ v ∈ A, visAt (xMix T) v = z0 v := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro v _
      have hx0 : xMix ∅ = xM0 := funext fun m ↦ by simp [xMix]
      rw [hx0]; exact (hVis0 v).symm
    | @insert m T hm ih =>
      obtain ⟨w, hwA, hnotAdj⟩ := exists_not_adj_marg_of_not_mem (slp D') hLift' hnot m
      have hw_eq : visAt (xMix (insert m T)) w = visAt (xMix T) w := by
        dsimp only [visAt]; congr 1; funext ⟨u, hu⟩; dsimp only; rcases u with c | m' | s'
        · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
        · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
          have hmne : m' ≠ m := fun heq ↦
            hnotAdj (heq ▸ Digraph.mem_inNeighborSet_iff.mp hu)
          simp [xMix, hmne]
        · exact (hNoOutS s' (.vis w) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
      have hw_z0 : visAt (xMix (insert m T)) w = z0 w := hw_eq.trans (ih w hwA)
      intro v hvA
      exact (hMix_same (insert m T) v hvA w hwA).mpr hw_z0
  obtain ⟨v₀, hv₀⟩ := hAne
  have hAll : xMix Finset.univ = xM1 := funext fun m ↦ by simp [xMix]
  have h0 : visAt xM1 v₀ = z0 v₀ := hAll ▸ hInd Finset.univ v₀ hv₀
  have h1 : visAt xM1 v₀ = z1 v₀ := by
    have h := (hVis1 v₀).symm; simpa [z1A, hv₀] using h
  exact hz01 v₀ (h0.symm.trans h1)

/-! ### `le_diff_selected_structure` -/

private lemma exists_witness_selSys {V : Type u} [Fintype V] [DecidableEq V] (G : SmDG V)
    (hLift : G.IsLiftable) {A : Set V} (hA : A ∈ G.selSys) (hAne : A.Nonempty)
    (α : V → Type v) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]
    (z0 z1 : ∀ c, α c) (hz01 : ∀ c, z0 c ≠ z1 c) :
    ∃ (P : CausalParam (G.canDAG hLift).toCausalGraph α) (Q_un : (∀ c, α c) → ℝ)
      (xOdd : ∀ c, α c),
      IsProbMass Q_un ∧ 0 < smiSelProb P Q_un ∧ 0 < Q_un xOdd ∧
      (∀ xFlat, smiJointWeight P Q_un xOdd xFlat = 0) ∧
      (∀ v ∈ A, 0 < smiJointWeight P Q_un
        (fun c ↦ if c = v then (if xOdd c = z0 c then z1 c else z0 c) else xOdd c) z0) := by
  classical
  let D := G.canDAG hLift
  obtain ⟨MA, hMA, hSub⟩ := G.selSys.exists_nonemptyMaxFaces_superset hA hAne
  let s₀ : D.S := .inr ⟨MA, hMA⟩
  let A_fin : Finset V := Finset.univ.filter (· ∈ A)
  have hadj : ∀ v ∈ A_fin, D.graph.Adj (.vis v) (.sel s₀) := fun v hv ↦
    hSub (Finset.mem_filter.mp hv).2
  let q (c : V) (x : α c) : ℝ :=
    if c ∈ A then (if x = z0 c then 1 / 2 else if x = z1 c then 1 / 2 else 0)
    else indEq x (z0 c)
  have hq : ∀ c, IsProbDist (q c) := fun c ↦ by
    by_cases hc : c ∈ A
    · rw [isProbDist_iff]
      refine ⟨fun x ↦ by dsimp only [q]; simp only [hc, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
      have hsub : ∀ x : α c, q c x =
          (if x = z0 c then (1 / 2 : ℝ) else 0) + (if x = z1 c then 1 / 2 else 0) := fun x ↦ by
        dsimp only [q]; simp only [hc, ↓reduceIte]; split_ifs with h0 h1
        · exact (hz01 c (h0.symm.trans h1)).elim
        · norm_num
        · norm_num
        · norm_num
      simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    · rw [isProbDist_iff]
      refine ⟨fun x ↦ by dsimp only [q]; simp only [hc, ↓reduceIte]; exact indEq_nonneg _ _, ?_⟩
      have hsub : ∀ x : α c, q c x = indEq x (z0 c) := fun x ↦ by
        dsimp only [q]; simp only [hc, ↓reduceIte]
      simp [hsub, indEq_eq_ite]
  let Q_un : (∀ c, α c) → ℝ := fun x ↦ ∏ c : V, q c (x c)
  have hQ_un : IsProbMass Q_un := isProbMass_iff_isProbDist.mpr (isProbDist_pi hq)
  have hQ_pos : ∀ x : ∀ c, α c, (∀ c ∈ A, x c = z0 c ∨ x c = z1 c) → (∀ c ∉ A, x c = z0 c) →
      0 < Q_un x := fun x hxA hxN ↦ Finset.prod_pos fun c _ ↦ by
    by_cases hc : c ∈ A
    · dsimp only [q]; simp only [hc, ↓reduceIte]
      rcases hxA c hc with h0 | h1
      · simp [h0]
      · simp [h1, (hz01 c).symm]
    · dsimp only [q]; simp [hc, hxN c hc, indEq_self]
  let αM : D.M → Type (max u v) := fun _ ↦ ULift.{max u v} PUnit
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let visF : ∀ c : V, (∀ u : D.graph.inNeighborSet (.vis c),
      causalSpaceFamily α αM αS u.1) → α c := fun c _ ↦ z0 c
  let margK : ∀ m : D.M, (∀ u : D.graph.inNeighborSet (.marg m),
      causalSpaceFamily α αM αS u.1) → αM m → ℝ := fun _ _ _ ↦ 1
  let countPa (pa : ∀ u : D.graph.inNeighborSet (.sel s₀),
      causalSpaceFamily α αM αS u.1) : ℕ :=
    ∑ v ∈ A_fin.attach,
      if (pa ⟨.vis v.1, Digraph.mem_inNeighborSet_iff.mpr (hadj v.1 v.2)⟩).down = z1 v.1
      then 1 else 0
  let selK : ∀ s : D.S, (∀ u : D.graph.inNeighborSet (.sel s),
      causalSpaceFamily α αM αS u.1) → αS s → ℝ := fun s pa ↦
    if hs : s = s₀ then bernoulliULift (if Even (countPa (hs ▸ pa)) then 1 else 0)
    else bernoulliULift 1
  let P : CausalParam D.toCausalGraph α :=
    CausalParam.ofKernels αM αS (fun _ ↦ ULift.up 0) visF margK selK
      (fun _ _ ↦ isProbDist_const_one)
      (fun s _ ↦ by
        dsimp only [selK]; split_ifs <;>
          exact isProbDist_bernoulliULift (by norm_num) (by norm_num))
  have hK_marg : ∀ m pa y, P.K (.marg m) pa y = margK m pa y := fun m pa y ↦
    CausalParam.ofKernelsK_marg visF margK selK m pa y
  have hK_sel : ∀ s pa y, P.K (.sel s) pa y = selK s pa y := fun s pa y ↦
    CausalParam.ofKernelsK_sel visF margK selK s pa y
  let countX (x : ∀ c, α c) : ℕ := ∑ v ∈ A_fin, if x v = z1 v then 1 else 0
  have hCount : ∀ x xM, countPa (fun u ↦ P.mkAssign x xM P.zeroS u.1) = countX x := fun x xM ↦ by
    dsimp only [countPa, countX]
    trans (∑ v ∈ A_fin.attach, if x v.1 = z1 v.1 then 1 else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hx : x v.1 = z1 v.1 <;> simp [CausalParam.mkAssign_vis, hx]
    · exact Finset.sum_attach A_fin (fun v ↦ if x v = z1 v then 1 else 0)
  have hJW_even : ∀ x, 0 < Q_un x → Even (countX x) → 0 < smiJointWeight P Q_un x z0 := by
    intro x hQx hEv
    refine smiJointWeight_pos_of_fullJoint_pos P hQ_un (xM := fun _ ↦ ULift.up PUnit.unit)
      (smiFullJoint_pos_of_factors hQx (fun _ ↦ by dsimp only [P]; rw [ofKernels_visFun])
        (fun m ↦ ?_) (fun s ↦ ?_))
    · rw [hK_marg]; exact zero_lt_one
    · rw [hK_sel, show P.zeroS s = ULift.up 0 from rfl]; dsimp only [selK]
      by_cases hs : s = s₀
      · subst hs; rw [dite_eq_left_of_eq_true (eq_true rfl), hCount]; simp [hEv]
      · rw [dite_eq_right_of_eq_false (eq_false hs), bernoulliULift_zero]; exact zero_lt_one
  have hJW_odd : ∀ x xFlat, ¬ Even (countX x) → smiJointWeight P Q_un x xFlat = 0 := by
    intro x xFlat hOdd
    rw [smiJointWeight_def, tsum_fintype]
    refine Finset.sum_eq_zero fun xM _ ↦ ?_
    rw [smiFullJoint_def, prod_causalVertex]
    have hKs0 : P.K (.sel s₀) (fun u ↦ P.mkAssign x xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS (.sel s₀)) = 0 := by
      rw [CausalParam.mkAssign_sel, hK_sel, show P.zeroS s₀ = ULift.up 0 from rfl]
      dsimp only [selK]
      rw [dite_eq_left_of_eq_true (eq_true rfl), hCount]; simp [hOdd]
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hKs0, mul_zero, mul_zero]
  obtain ⟨v₀, hv₀⟩ := hAne
  let xOdd : ∀ c, α c := fun c ↦ if c = v₀ then z1 c else z0 c
  have hQ_z0 : 0 < Q_un z0 := hQ_pos z0 (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ rfl)
  have hC_z0 : countX z0 = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [hz01 v]
  have hSel : 0 < smiSelProb P Q_un := by
    rw [smiSelProb_def, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        smiJointWeight_nonneg P hQ_un x y)
      ⟨z0, Finset.mem_univ _, Finset.sum_pos' (fun y _ ↦ smiJointWeight_nonneg P hQ_un z0 y)
        ⟨z0, Finset.mem_univ _, hJW_even z0 hQ_z0 (hC_z0 ▸ ⟨0, rfl⟩)⟩⟩
  have hQ_odd : 0 < Q_un xOdd := hQ_pos xOdd
    (fun c _ ↦ by by_cases hc : c = v₀ <;> simp [xOdd, hc])
    (fun c hc ↦ by
      have hne : c ≠ v₀ := fun h ↦ hc (h ▸ hv₀)
      simp [xOdd, hne])
  have hC_odd : countX xOdd = 1 := by
    have hv₀_fin : v₀ ∈ A_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
    dsimp only [countX]
    rw [← Finset.add_sum_erase _ _ hv₀_fin]
    have h0 : (if xOdd v₀ = z1 v₀ then 1 else 0) = 1 := by simp [xOdd]
    have h1 : (∑ v ∈ A_fin.erase v₀, if xOdd v = z1 v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        simp [xOdd, hne, hz01 v]
    rw [h0, h1, add_zero]
  refine ⟨P, Q_un, xOdd, hQ_un, hSel, hQ_odd,
    fun xFlat ↦ hJW_odd xOdd xFlat (hC_odd ▸ Nat.not_even_one), fun v hv ↦ ?_⟩
  let xFl := fun c ↦ if c = v then (if xOdd c = z0 c then z1 c else z0 c) else xOdd c
  have hQ_fl : 0 < Q_un xFl := hQ_pos xFl
    (fun c _ ↦ by
      dsimp only [xFl]
      split_ifs with hcv hc0
      · right; rfl
      · left; rfl
      · dsimp only [xOdd]; split_ifs <;> simp)
    (fun c hc ↦ by
      have hne1 : c ≠ v := fun h ↦ hc (h ▸ hv)
      have hne0 : c ≠ v₀ := fun h ↦ hc (h ▸ hv₀)
      simp [xFl, hne1, xOdd, hne0])
  have hEv_fl : Even (countX xFl) := by
    by_cases hvv₀ : v = v₀
    · have hxEq : xFl = z0 := funext fun c ↦ by
        by_cases hc : c = v₀
        · subst hvv₀; simp [xFl, hc, xOdd, (hz01 c).symm]
        · subst hvv₀; simp [xFl, hc, xOdd]
      rw [show countX xFl = countX z0 from by rw [hxEq], hC_z0]; exact ⟨0, rfl⟩
    · have hv_fin : v ∈ A_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hv₀_fin : v₀ ∈ A_fin.erase v :=
        Finset.mem_erase.mpr ⟨Ne.symm hvv₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
      dsimp only [countX]
      rw [← Finset.add_sum_erase _ _ hv_fin, ← Finset.add_sum_erase _ _ hv₀_fin]
      have h1 : (if xFl v = z1 v then 1 else 0) = 1 := by
        simp [xFl, hvv₀, xOdd]
      have h2 : (if xFl v₀ = z1 v₀ then 1 else 0) = 1 := by
        simp [xFl, Ne.symm hvv₀, xOdd]
      have h3 : (∑ w ∈ (A_fin.erase v).erase v₀, if xFl w = z1 w then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hw0 : w ≠ v₀ := (Finset.mem_erase.mp hw).1
          have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [xFl, hwv, xOdd, hw0, hz01 w]
      rw [h1, h2, h3, add_zero]; exact ⟨1, rfl⟩
  exact hJW_even xFl hQ_fl hEv_fl

/-- If `A ∈ (slp D).selSys` is nonempty and `A ∉ (slp D').selSys`, then `D'` cannot
Observe&Do dominate `D` (`supp_arXiv.tex`, Lemma `le_diff_selected_structure`). -/
theorem not_obsAndDoDominates_of_selSys_diff {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)]
    {A : Set V} (hA : A ∈ (slp D).selSys) (hAne : A.Nonempty) (hnot : A ∉ (slp D').selSys) :
    ¬ ObsAndDoDominates D D' α := by
  classical
  intro hDom
  let hLift := isLiftable_slp D; let hLift' := isLiftable_slp D'
  have hDomCan := obsAndDoDominates_canDAG_slp hLift hLift' hDom
  obtain ⟨z0, z1, hz01⟩ := exists_pair_ne_pi (α := α)
  obtain ⟨P, Q_un, xOdd, hQ_un, hSel, hQ_odd, hOdd0, hFlipPos⟩ :=
    exists_witness_selSys (slp D) hLift hA hAne α z0 z1 hz01
  have hmem : (Q_un, smiDist P Q_un) ∈ smiPairs P :=
    mem_smiPairs_iff.mpr ⟨hQ_un, hSel, rfl⟩
  obtain ⟨P', _, hPairs⟩ := mem_smiModel_iff.mp ((obsAndDoDominates_iff.mp hDomCan)
    (mem_smiModel_iff.mpr ⟨P, ⟨_, hmem⟩, rfl⟩))
  obtain ⟨_, hSel', hDistEq⟩ := mem_smiPairs_iff.mp (hPairs ▸ hmem)
  dsimp only at hSel' hDistEq
  let D'_can := (slp D').canDAG hLift'
  have hTS' := SmDG.canGraph_isToSpecial (slp D')
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D'_can.toCausalGraph).mp hTS'.1.1.1
  have hSS' : ∀ s₁ s₂ : D'_can.S, D'_can.toCausalGraph.SharesMargParent s₁ s₂ → s₁ = s₂ :=
    hTS'.1.1.2.2
  have hExists_xM0 : ∃ xM₀ : ∀ m : D'_can.M, P'.αM m, ∀ m,
      0 < P'.K (.marg m) (fun u ↦ P'.mkAssign xOdd xM₀ P'.zeroS u.1) (xM₀ m) := by
    obtain ⟨v₀, hv₀⟩ := hAne
    let xFl0 := fun c ↦ if c = v₀ then (if xOdd c = z0 c then z1 c else z0 c) else xOdd c
    have hJW0' : 0 < smiJointWeight P' Q_un xFl0 z0 := by
      have hD0 : smiDist P' Q_un (xFl0, z0) = smiDist P Q_un (xFl0, z0) :=
        (congrFun hDistEq (xFl0, z0)).symm
      rw [smiDist_apply, smiDist_apply] at hD0; dsimp only at hD0
      exact (div_pos_iff_of_pos_right hSel').mp (hD0 ▸ div_pos (hFlipPos v₀ hv₀) hSel)
    obtain ⟨xM₀, hxM₀⟩ := exists_xM_pos_of_smiJointWeight_pos hJW0'
    obtain ⟨_, _, hMarg₀, _⟩ := fullJoint_pos_factors hQ_un hxM₀
    refine ⟨xM₀, fun m ↦ ?_⟩
    have hPa : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
          P'.mkAssign xOdd xM₀ P'.zeroS u.1) =
        fun u : D'_can.graph.inNeighborSet (.marg m) ↦ P'.mkAssign xFl0 xM₀ P'.zeroS u.1 :=
      funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
    rw [hPa]; exact hMarg₀ m
  obtain ⟨xM₀, hxM₀⟩ := hExists_xM0
  have hForS : ∀ s' : D'_can.S, ∃ xMs : ∀ m : D'_can.M, P'.αM m,
      (∀ m, 0 < P'.K (.marg m) (fun u ↦ P'.mkAssign xOdd xMs P'.zeroS u.1) (xMs m)) ∧
      0 < P'.K (.sel s') (fun u ↦ P'.mkAssign xOdd xMs P'.zeroS u.1) (P'.zeroS s') := by
    intro s'
    obtain ⟨v, hvA, hnotAdj⟩ := exists_not_adj_sel_of_not_mem (slp D') hLift' hnot s'
    let xFl := fun c ↦ if c = v then (if xOdd c = z0 c then z1 c else z0 c) else xOdd c
    have hJW' : 0 < smiJointWeight P' Q_un xFl z0 := by
      have hD : smiDist P' Q_un (xFl, z0) = smiDist P Q_un (xFl, z0) :=
        (congrFun hDistEq (xFl, z0)).symm
      rw [smiDist_apply, smiDist_apply] at hD; dsimp only at hD
      exact (div_pos_iff_of_pos_right hSel').mp (hD ▸ div_pos (hFlipPos v hvA) hSel)
    obtain ⟨xMs, hxMs⟩ := exists_xM_pos_of_smiJointWeight_pos hJW'
    obtain ⟨_, _, hMarg_s, hSel_s⟩ := fullJoint_pos_factors hQ_un hxMs
    refine ⟨xMs, fun m ↦ ?_, ?_⟩
    · have hPa : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
            P'.mkAssign xOdd xMs P'.zeroS u.1) =
          fun u : D'_can.graph.inNeighborSet (.marg m) ↦ P'.mkAssign xFl xMs P'.zeroS u.1 :=
        funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
      rw [hPa]; exact hMarg_s m
    · have hPa : (fun u : D'_can.graph.inNeighborSet (.sel s') ↦
            P'.mkAssign xOdd xMs P'.zeroS u.1) =
          fun u : D'_can.graph.inNeighborSet (.sel s') ↦ P'.mkAssign xFl xMs P'.zeroS u.1 := by
        funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s''
        · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
          have hne : c ≠ v := fun hcv ↦ hnotAdj (hcv ▸ Digraph.mem_inNeighborSet_iff.mp hu)
          simp [xFl, hne]
        · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
        · exact (hNoOutS s'' (.sel s') (Digraph.mem_inNeighborSet_iff.mp hu)).elim
      rw [hPa]; exact hSel_s s'
  choose xMs hxMs_marg hxMs_sel using hForS
  let xM : ∀ m : D'_can.M, P'.αM m := fun m ↦
    if h : ∃ s' : D'_can.S, D'_can.graph.Adj (.marg m) (.sel s') then xMs h.choose m else xM₀ m
  let xFlatOdd : ∀ c, α c := fun c ↦ P'.visFun c (fun u ↦ P'.mkAssign xOdd xM P'.zeroS u.1)
  have hFJ : 0 < smiFullJoint P' Q_un xOdd xFlatOdd xM P'.zeroS := by
    refine smiFullJoint_pos_of_factors hQ_odd (fun _ ↦ rfl) (fun m ↦ ?_) (fun s' ↦ ?_)
    · by_cases h : ∃ s' : D'_can.S, D'_can.graph.Adj (.marg m) (.sel s')
      · have hPa : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
            P'.mkAssign xOdd xM P'.zeroS u.1) =
            fun ⟨u, _⟩ ↦ P'.mkAssign xOdd (xMs h.choose) P'.zeroS u :=
          funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
        rw [hPa]; simpa [xM, h] using hxMs_marg h.choose m
      · have hPa : (fun u : D'_can.graph.inNeighborSet (.marg m) ↦
            P'.mkAssign xOdd xM P'.zeroS u.1) =
            fun ⟨u, _⟩ ↦ P'.mkAssign xOdd xM₀ P'.zeroS u :=
          funext fun ⟨u, hu⟩ ↦ (hNoInM u m (Digraph.mem_inNeighborSet_iff.mp hu)).elim
        rw [hPa]; simpa [xM, h] using hxM₀ m
    · have hPa : (fun u : D'_can.graph.inNeighborSet (.sel s') ↦
          P'.mkAssign xOdd xM P'.zeroS u.1) =
          fun ⟨u, _⟩ ↦ P'.mkAssign xOdd (xMs s') P'.zeroS u := by
        funext ⟨u, hu⟩; dsimp only; rcases u with c | m | s''
        · rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
        · rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
          have hex : ∃ s₁ : D'_can.S, D'_can.graph.Adj (.marg m) (.sel s₁) :=
            ⟨s', Digraph.mem_inNeighborSet_iff.mp hu⟩
          have heq : hex.choose = s' :=
            hSS' hex.choose s' ⟨m, hex.choose_spec, Digraph.mem_inNeighborSet_iff.mp hu⟩
          simp [xM, hex, heq]
        · exact (hNoOutS s'' (.sel s') (Digraph.mem_inNeighborSet_iff.mp hu)).elim
      rw [hPa]; exact hxMs_sel s'
  have hPos' : 0 < smiJointWeight P' Q_un xOdd xFlatOdd :=
    smiJointWeight_pos_of_fullJoint_pos P' hQ_un hFJ
  have hEq : smiDist P' Q_un (xOdd, xFlatOdd) = smiDist P Q_un (xOdd, xFlatOdd) :=
    (congrFun hDistEq (xOdd, xFlatOdd)).symm
  rw [smiDist_apply, smiDist_apply] at hEq; dsimp only at hEq
  rw [hOdd0 xFlatOdd, zero_div] at hEq
  exact (div_pos hPos' hSel').ne' hEq

/-! ### Theorem 1 (`thm:diff-slp-implies-diff-model`) -/

private lemma smiModel_canDAG_eq_of_smDG_eq {V : Type u} [Fintype V] {G₁ G₂ : SmDG V}
    (h : G₁ = G₂) (hL₁ : G₁.IsLiftable) (hL₂ : G₂.IsLiftable)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    smiModel (G₁.canDAG hL₁) α = smiModel (G₂.canDAG hL₂) α := by
  subst h; rfl

/-- If two causal DAGs share the same selected-latent projection `slp D = slp D'`, then they
are Observe&Do equivalent for every finite variable space `α`. -/
theorem obsAndDoEquiv_of_slp_eq {V : Type u} [Fintype V] {D D' : CausalDAG V}
    (h : slp D = slp D') (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D D' α := by
  obtain ⟨hL, hEq⟩ := obsAndDoEquiv_canDAG_slp D α
  obtain ⟨hL', hEq'⟩ := obsAndDoEquiv_canDAG_slp D' α
  rw [obsAndDoEquiv_iff] at hEq hEq' ⊢
  exact hEq.trans ((smiModel_canDAG_eq_of_smDG_eq h hL hL' α).trans hEq'.symm)

/-- Theorem 1 (`smdag_arXiv.tex`, `thm:diff-slp-implies-diff-model`): on any nontrivial finite
domains `[∀ a, Nontrivial (α a)]`, two causal DAGs are Observe&Do equivalent if and only if
they have the same selected-latent projection `slp`. -/
theorem obsAndDoEquiv_iff_slp_eq {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)] :
    ObsAndDoEquiv D D' α ↔ slp D = slp D' := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ obsAndDoEquiv_of_slp_eq h α⟩
  have hDom₁ : ObsAndDoDominates D D' α :=
    obsAndDoDominates_iff.mpr (obsAndDoEquiv_iff.mp hEq).subset
  have hDom₂ : ObsAndDoDominates D' D α :=
    obsAndDoDominates_iff.mpr (obsAndDoEquiv_iff.mp hEq).symm.subset
  refine SmDG.ext (Digraph.ext (funext fun a ↦ funext fun b ↦ propext ⟨fun hab ↦ ?_,
    fun hab ↦ ?_⟩)) (IndependenceSystem.ext (Set.ext fun A ↦ ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩))
    (IndependenceSystem.ext (Set.ext fun A ↦ ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩))
  · by_contra hnot; exact not_obsAndDoDominates_of_dirEdge_diff D D' α hab hnot hDom₁
  · by_contra hnot; exact not_obsAndDoDominates_of_dirEdge_diff D' D α hab hnot hDom₂
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact (slp D').margSys.empty_mem
    · by_contra hnot; exact not_obsAndDoDominates_of_margSys_diff D D' α hA hne hnot hDom₁
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact (slp D).margSys.empty_mem
    · by_contra hnot; exact not_obsAndDoDominates_of_margSys_diff D' D α hA hne hnot hDom₂
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact (slp D').selSys.empty_mem
    · by_contra hnot; exact not_obsAndDoDominates_of_selSys_diff D D' α hA hne hnot hDom₁
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact (slp D).selSys.empty_mem
    · by_contra hnot; exact not_obsAndDoDominates_of_selSys_diff D' D α hA hne hnot hDom₂

/-- Universe-polymorphic quantification form of Theorem 1: two causal DAGs are Observe&Do
equivalent across all finite outcome spaces `α : V → Type v` iff `slp D = slp D'`. -/
theorem obsAndDoEquiv_forall_iff_slp_eq {V : Type u} [Fintype V] (D D' : CausalDAG V) :
    (∀ (α : V → Type v) [∀ a, Fintype (α a)], ObsAndDoEquiv D D' α) ↔ slp D = slp D' :=
  ⟨fun h ↦ (obsAndDoEquiv_iff_slp_eq D D' (fun _ ↦ ULift.{v} (Fin 2))).mp (h _),
   fun h α _ ↦ obsAndDoEquiv_of_slp_eq h α⟩

/-- Contrapositive form of Theorem 1 (`thm:diff-slp-implies-diff-model`): distinct selected-latent
projections induce distinct Observe&Do models on every nontrivial finite domain family. -/
theorem not_obsAndDoEquiv_of_slp_ne {V : Type u} [Fintype V] (D D' : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] [∀ a, Nontrivial (α a)]
    (hne : slp D ≠ slp D') : ¬ ObsAndDoEquiv D D' α :=
  fun h ↦ hne ((obsAndDoEquiv_iff_slp_eq D D' α).mp h)

end Papers.arxiv_2509_20433
