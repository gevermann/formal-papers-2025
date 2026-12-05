module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02346.AdjacencyOrder

/-!
# Linear-Time Computation of the Adjacency Order (Appendix A)

This module formalizes Appendix A (`appendix:LinearTeo1`, lines 634–650) of Alejandro-Soto,
Trejo-Sanchez, and Segura (*A Practical Linear Time Algorithm for Optimal Tree Decomposition of
Halin Graphs*, `arXiv:2506.02346`):

- `climbAssignX`: iterates through leaves in increasing order of `x`-value and climbs toward the
  root `r`, setting the `x`-value of each unassigned ancestor once and stopping as soon as an
  already-assigned ancestor is reached (`≤ 2 |V_T|` total climb steps).
- `climbBuildChildren`: clears the children lists and uses the exact same increasing-leaf climb to
  append each newly encountered non-root vertex to the end of its parent's children list
  (`≤ 2 |V_T|` total climb steps), reproducing `AdjacencyOrder.sortedChildren` exactly.

## Main definitions

- `Papers.arxiv_2506_02346.AdjacencyOrder.ClimbXState`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.climbXFrom`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.climbAssignX`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ClimbChildrenState`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.climbChildrenFrom`,
  `Papers.arxiv_2506_02346.AdjacencyOrder.climbBuildChildren`.

## Main results

- `Papers.arxiv_2506_02346.AdjacencyOrder.climbAssignX_correct_and_linear`
- `Papers.arxiv_2506_02346.AdjacencyOrder.climbBuildChildren_correct_and_linear`
-/

public section

namespace Papers.arxiv_2506_02346.AdjacencyOrder

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {H : HalinGraph V}

private theorem list_take_succ_finRange (n : ℕ) {m : ℕ} (hm : m < n) :
    (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.succ_le_of_lt hm),
      Nat.min_eq_left hm.le]
  · intro i h1 h2
    simp only [List.length_take, List.length_finRange] at h1
    by_cases hlt : i < m
    · rw [List.getElem_take,
        List.getElem_append_left (by simp [List.length_take, Nat.min_eq_left hm.le, hlt]),
        List.getElem_take]
    · have him : i = m := by omega
      subst him
      rw [List.getElem_take,
        List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left hm.le])]
      simp [List.length_take, Nat.min_eq_left hm.le]

/-! ### Climbing Assignment of Internal `x`-Values -/

/-- State of the Appendix A climbing procedure that computes `x_y` for every vertex `y` in linear
amortized time (`main.tex:643-646`). -/
structure ClimbXState (V : Type*) where
  /-- Assigned `x`-values (`none` if not yet visited). -/
  xMap : V → Option ℕ
  /-- Cumulative number of elementary climb steps performed. -/
  steps : ℕ

/-- Climb from `y` toward `O.root` with fuel `fuel`, assigning `val` to every unassigned ancestor
and stopping immediately upon hitting an already-assigned vertex. -/
noncomputable def climbXFrom (O : AdjacencyOrder H) (val : ℕ) :
    ℕ → V → ClimbXState V → ClimbXState V
  | 0, _, st => st
  | fuel + 1, y, st =>
    match st.xMap y with
    | some _ => ⟨st.xMap, st.steps + 1⟩
    | none =>
      let st1 : ClimbXState V := ⟨Function.update st.xMap y (some val), st.steps + 1⟩
      if y = O.root then st1
      else climbXFrom O val fuel (H.isTree.treeParent O.root y) st1

/-- Full Appendix A procedure: iterate leaves in increasing order of `x`-value and climb to assign
`x_y` for all vertices (`main.tex:643-646`). -/
noncomputable def climbAssignX (O : AdjacencyOrder H) : ClimbXState V :=
  (List.finRange O.leafOrder.length).foldl
    (fun st i ↦ O.climbXFrom i.1 (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
    ⟨fun _ ↦ none, 0⟩

private noncomputable def assignedCount (st : ClimbXState V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ (st.xMap v).isSome).card

private theorem climbXFrom_steps_bound (O : AdjacencyOrder H) (val fuel : ℕ) (y : V)
    (st : ClimbXState V) :
    (O.climbXFrom val fuel y st).steps - st.steps ≤
      (assignedCount (O.climbXFrom val fuel y st) - assignedCount st) + 1 ∧
    st.steps ≤ (O.climbXFrom val fuel y st).steps ∧
    assignedCount st ≤ assignedCount (O.climbXFrom val fuel y st) := by
  classical
  induction fuel generalizing y st with
  | zero => simp [climbXFrom]
  | succ fuel ih =>
    unfold climbXFrom
    cases hx : st.xMap y with
    | some v =>
      dsimp only
      exact ⟨by omega, by omega, le_rfl⟩
    | none =>
      set st1 : ClimbXState V := ⟨Function.update st.xMap y (some val), st.steps + 1⟩
      have hcnt1 : assignedCount st1 = assignedCount st + 1 := by
        have hset : (Finset.univ.filter fun v ↦ (st1.xMap v).isSome) =
            insert y (Finset.univ.filter fun v ↦ (st.xMap v).isSome) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1]
          by_cases hvy : v = y
          · subst hvy; simp [Function.update_self]
          · simp only [Function.update_of_ne hvy, hvy, false_or]
        have hnot : y ∉ Finset.univ.filter fun v ↦ (st.xMap v).isSome := by
          simp [hx]
        rw [assignedCount, hset, Finset.card_insert_of_notMem hnot, assignedCount]
      by_cases hyr : y = O.root
      · simp only [hyr, ↓reduceIte]
        have hst1 : st1.steps = st.steps + 1 := rfl
        exact ⟨by omega, by omega, by omega⟩
      · simp only [hyr, ↓reduceIte]
        have hrec := ih (H.isTree.treeParent O.root y) st1
        have hst1 : st1.steps = st.steps + 1 := rfl
        exact ⟨by omega, by omega, by omega⟩

private theorem climbXFrom_spec (O : AdjacencyOrder H) (val fuel : ℕ) (y : V)
    (st : ClimbXState V)
    (hfuel : H.skeleton.vertexLength O.root y + 1 ≤ fuel)
    (hup : ∀ u, (st.xMap u).isSome → H.isTree.IsAncestor O.root u y →
      ∀ a, H.isTree.IsAncestor O.root a u → (st.xMap a).isSome) :
    (∀ u, (st.xMap u).isSome → (O.climbXFrom val fuel y st).xMap u = st.xMap u) ∧
    (∀ a, H.isTree.IsAncestor O.root a y → st.xMap a = none →
      (O.climbXFrom val fuel y st).xMap a = some val) ∧
    (∀ u, ¬ H.isTree.IsAncestor O.root u y → (O.climbXFrom val fuel y st).xMap u = st.xMap u) := by
  induction fuel generalizing y st with
  | zero => omega
  | succ fuel ih =>
    unfold climbXFrom
    cases hx : st.xMap y with
    | some v =>
      refine ⟨fun _ _ ↦ rfl, fun a hay hnone ↦ ?_, fun _ _ ↦ rfl⟩
      have hsome := hup y (by simp [hx]) (H.isTree.isAncestor_refl O.root y) a hay
      simp [hnone] at hsome
    | none =>
      set st1 : ClimbXState V := ⟨Function.update st.xMap y (some val), st.steps + 1⟩
      by_cases hyr : y = O.root
      · subst hyr
        simp only [↓reduceIte]
        refine ⟨fun u hu ↦ ?_, fun a hay _ ↦ ?_, fun u hnot ↦ ?_⟩
        · have huy : u ≠ O.root := fun h ↦ by subst h; simp [hx] at hu
          exact Function.update_of_ne huy _ _
        · have hay_eq : a = O.root := (H.isTree.isAncestor_root_iff).mp hay
          rw [hay_eq]
          exact Function.update_self _ _ _
        · have huy : u ≠ O.root := fun h ↦ hnot (h ▸ H.isTree.isAncestor_refl O.root O.root)
          exact Function.update_of_ne huy _ _
      · simp only [hyr, ↓reduceIte]
        set p := H.isTree.treeParent O.root y
        have hlen : H.skeleton.vertexLength O.root p + 1 = H.skeleton.vertexLength O.root y :=
          H.isTree.vertexLength_treeParent_add_one hyr
        have hy_not_anc_p : ¬ H.isTree.IsAncestor O.root y p := by
          intro hanc
          have := H.isTree.vertexLength_le_of_isAncestor hanc
          omega
        have hup1 : ∀ u, (st1.xMap u).isSome → H.isTree.IsAncestor O.root u p →
            ∀ a, H.isTree.IsAncestor O.root a u → (st1.xMap a).isSome := by
          intro u hu hup_anc a hau
          have huy : u ≠ y := fun h ↦ hy_not_anc_p (h ▸ hup_anc)
          simp only [st1, Function.update_of_ne huy] at hu
          have hay : a ≠ y := fun h ↦ hy_not_anc_p (h ▸ H.isTree.isAncestor_trans hau hup_anc)
          simp only [st1, Function.update_of_ne hay]
          exact hup u hu (H.isTree.isAncestor_trans hup_anc (H.isTree.treeParent_isAncestor hyr))
            a hau
        have hrec := ih p st1 (by omega) hup1
        refine ⟨fun u hu ↦ ?_, fun a hay hnone ↦ ?_, fun u hnu ↦ ?_⟩
        · have huy : u ≠ y := fun h ↦ by subst h; simp [hx] at hu
          have hu1 : (st1.xMap u).isSome := by simp [st1, Function.update_of_ne huy, hu]
          rw [hrec.1 u hu1]
          exact Function.update_of_ne huy _ _
        · rcases (H.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp hay with ha_eq | hup'
          · rw [ha_eq, hrec.2.2 y hy_not_anc_p]
            exact Function.update_self _ _ _
          · have hay' : a ≠ y := fun h ↦ hy_not_anc_p (h ▸ hup')
            have hnone1 : st1.xMap a = none := by simp [st1, Function.update_of_ne hay', hnone]
            exact hrec.2.1 a hup' hnone1
        · have huy : u ≠ y := fun h ↦ hnu (h ▸ H.isTree.isAncestor_refl O.root y)
          have hup' : ¬ H.isTree.IsAncestor O.root u p :=
            fun h ↦ hnu (H.isTree.isAncestor_trans h (H.isTree.treeParent_isAncestor hyr))
          rw [hrec.2.2 u hup']
          exact Function.update_of_ne huy _ _

/-- **Appendix A (`appendix:LinearTeo1`, `main.tex:643-646`)**: `climbAssignX` computes
`some (O.xMin y)` for every vertex `y ∈ V_T` and performs at most `2 * Fintype.card V` elementary
climb steps. -/
theorem climbAssignX_correct_and_linear (O : AdjacencyOrder H) :
    (∀ y : V, O.climbAssignX.xMap y = some (O.xMin y)) ∧
    O.climbAssignX.steps ≤ 2 * Fintype.card V := by
  classical
  have hfuel : ∀ y : V, H.skeleton.vertexLength O.root y + 1 ≤ Fintype.card V := by
    intro y
    rw [← H.isTree.card_ancestorFinset O.root y]
    exact Finset.card_le_univ _
  have hfold : ∀ (m : ℕ) (hm : m ≤ O.leafOrder.length),
      let st := ((List.finRange O.leafOrder.length).take m).foldl
        (fun st i ↦ O.climbXFrom i.1 (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
        ⟨fun _ ↦ none, 0⟩
      (∀ y : V, st.xMap y = if O.xMin y < m then some (O.xMin y) else none) ∧
      st.steps ≤ assignedCount st + m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ihm =>
      intro hm
      have hm_lt : m < O.leafOrder.length := by omega
      obtain ⟨hprev_map, hprev_steps⟩ := ihm (by omega)
      set st₀ := ((List.finRange O.leafOrder.length).take m).foldl
        (fun st i ↦ O.climbXFrom i.1 (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
        ⟨fun _ ↦ none, 0⟩
      set l := O.leafOrder[m]'hm_lt
      have hl_leaf : IsLeaf H.skeleton l := (O.mem_leafOrder_iff l).mp (List.getElem_mem hm_lt)
      have hl_x : O.leafX l = m := O.leafX_getElem hm_lt
      have hup0 : ∀ u, (st₀.xMap u).isSome → H.isTree.IsAncestor O.root u l →
          ∀ a, H.isTree.IsAncestor O.root a u → (st₀.xMap a).isSome := by
        intro u hu _ a hau
        rw [hprev_map u] at hu
        rw [hprev_map a]
        have hu_lt : O.xMin u < m := by
          by_contra hge; simp [hge] at hu
        have ha_le : O.xMin a ≤ O.xMin u := by
          obtain ⟨l', hl', hxl'⟩ := O.exists_leaf_xMin u
          have ⟨h1, h2⟩ := (mem_subtreeLeaves_iff H.isTree).mp hl'
          exact hxl' ▸ O.xMin_le_leafX
            ((mem_subtreeLeaves_iff H.isTree).mpr ⟨H.isTree.isAncestor_trans hau h1, h2⟩)
        have ha_lt : O.xMin a < m := lt_of_le_of_lt ha_le hu_lt
        simp only [ha_lt, ↓reduceIte, Option.isSome_some]
      have hsp := O.climbXFrom_spec m (Fintype.card V) l st₀ (hfuel l) hup0
      have hbd := O.climbXFrom_steps_bound m (Fintype.card V) l st₀
      dsimp only
      rw [list_take_succ_finRange O.leafOrder.length hm_lt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change (∀ y : V, (O.climbXFrom m (Fintype.card V) l st₀).xMap y =
          if O.xMin y < m + 1 then some (O.xMin y) else none) ∧
        (O.climbXFrom m (Fintype.card V) l st₀).steps ≤
          assignedCount (O.climbXFrom m (Fintype.card V) l st₀) + (m + 1)
      refine ⟨fun y ↦ ?_, by omega⟩
      by_cases hlt : O.xMin y < m
      · have hsome : (st₀.xMap y).isSome := by rw [hprev_map y]; simp [hlt]
        have hlt1 : O.xMin y < m + 1 := by omega
        rw [hsp.1 y hsome, hprev_map y]
        simp only [hlt, hlt1, ↓reduceIte]
      · by_cases heq : O.xMin y = m
        · have hanc : H.isTree.IsAncestor O.root y l := by
            have hmem : l ∈ subtreeLeaves H.isTree O.root y :=
              (O.mem_subtreeLeaves_iff_xMin_le_le_xMax y hl_leaf).mpr
                ⟨by omega, by rw [hl_x, ← heq]; exact O.xMin_le_xMax y⟩
            exact ((mem_subtreeLeaves_iff H.isTree).mp hmem).1
          have hnone : st₀.xMap y = none := by rw [hprev_map y]; simp [hlt]
          rw [hsp.2.1 y hanc hnone, heq]
          simp only [show m < m + 1 by omega, ↓reduceIte]
        · have hnot_anc : ¬ H.isTree.IsAncestor O.root y l := by
            intro hanc
            have hmem : l ∈ subtreeLeaves H.isTree O.root y :=
              (mem_subtreeLeaves_iff H.isTree).mpr ⟨hanc, hl_leaf⟩
            have hle := O.xMin_le_leafX hmem
            omega
          have hlt1 : ¬ O.xMin y < m + 1 := by omega
          rw [hsp.2.2 y hnot_anc, hprev_map y]
          simp only [hlt, hlt1, ↓reduceIte]
  have hall := hfold O.leafOrder.length le_rfl
  rw [show (List.finRange O.leafOrder.length).take O.leafOrder.length =
      List.finRange O.leafOrder.length from by simp] at hall
  have heq_def : ((List.finRange O.leafOrder.length).foldl
      (fun st i ↦ O.climbXFrom i.1 (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
      ⟨fun _ ↦ none, 0⟩) = O.climbAssignX := rfl
  rw [heq_def] at hall
  refine ⟨fun y ↦ ?_, ?_⟩
  · have h := hall.1 y
    have hlt := O.xMin_lt_length y
    simpa only [hlt, ↓reduceIte] using h
  · have hcnt : assignedCount O.climbAssignX ≤ Fintype.card V := Finset.card_le_univ _
    have hlen : O.leafOrder.length ≤ Fintype.card V := by
      rw [O.length_leafOrder_eq]; exact Finset.card_le_univ _
    have hs := hall.2
    omega

/-! ### Climbing Construction of Sorted Children Lists -/

/-- State of the Appendix A climbing procedure that builds the sorted children lists in linear
amortized time (`main.tex:648-650`). -/
structure ClimbChildrenState (V : Type*) where
  /-- Set of non-root vertices already inserted into their parent's adjacency list. -/
  inserted : Finset V
  /-- Accumulated children list for each vertex. -/
  childrenOf : V → List V
  /-- Cumulative number of elementary climb steps performed. -/
  steps : ℕ

/-- Climb from `y` toward `O.root`, appending each newly encountered non-root vertex `y` to the end
of `childrenOf (parent y)` and stopping immediately when `y = root` or `y ∈ inserted`. -/
noncomputable def climbChildrenFrom (O : AdjacencyOrder H) :
    ℕ → V → ClimbChildrenState V → ClimbChildrenState V
  | 0, _, st => st
  | fuel + 1, y, st =>
    if y = O.root then ⟨st.inserted, st.childrenOf, st.steps + 1⟩
    else if y ∈ st.inserted then ⟨st.inserted, st.childrenOf, st.steps + 1⟩
    else
      let p := H.isTree.treeParent O.root y
      let st1 : ClimbChildrenState V :=
        ⟨insert y st.inserted,
         Function.update st.childrenOf p (st.childrenOf p ++ [y]),
         st.steps + 1⟩
      climbChildrenFrom O fuel p st1

/-- Full Appendix A procedure: iterate leaves in increasing `x`-order and climb to build the sorted
children lists (`main.tex:648-650`). -/
noncomputable def climbBuildChildren (O : AdjacencyOrder H) : ClimbChildrenState V :=
  (List.finRange O.leafOrder.length).foldl
    (fun st i ↦ O.climbChildrenFrom (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
    ⟨∅, fun _ ↦ [], 0⟩

private theorem climbChildrenFrom_steps_bound (O : AdjacencyOrder H) (fuel : ℕ) (y : V)
    (st : ClimbChildrenState V) :
    (O.climbChildrenFrom fuel y st).steps - st.steps ≤
      ((O.climbChildrenFrom fuel y st).inserted.card - st.inserted.card) + 1 ∧
    st.steps ≤ (O.climbChildrenFrom fuel y st).steps ∧
    st.inserted.card ≤ (O.climbChildrenFrom fuel y st).inserted.card := by
  induction fuel generalizing y st with
  | zero => simp [climbChildrenFrom]
  | succ fuel ih =>
    unfold climbChildrenFrom
    by_cases hyr : y = O.root
    · simp only [hyr, ↓reduceIte]
      exact ⟨by omega, by omega, le_rfl⟩
    · simp only [hyr, ↓reduceIte]
      by_cases hmem : y ∈ st.inserted
      · simp only [hmem, ↓reduceIte]
        exact ⟨by omega, by omega, le_rfl⟩
      · simp only [hmem, ↓reduceIte]
        set p := H.isTree.treeParent O.root y
        set st1 : ClimbChildrenState V :=
          ⟨insert y st.inserted, Function.update st.childrenOf p (st.childrenOf p ++ [y]),
            st.steps + 1⟩
        have hcard1 : st1.inserted.card = st.inserted.card + 1 :=
          Finset.card_insert_of_notMem hmem
        have hrec := ih p st1
        have hst1 : st1.steps = st.steps + 1 := rfl
        exact ⟨by omega, by omega, by omega⟩

private theorem climbChildrenFrom_spec (O : AdjacencyOrder H) (fuel : ℕ) (y : V)
    (st : ClimbChildrenState V)
    [∀ a b, Decidable (H.isTree.IsAncestor O.root a b)]
    (hfuel : H.skeleton.vertexLength O.root y + 1 ≤ fuel)
    (hup : ∀ u ∈ st.inserted, H.isTree.IsAncestor O.root u y →
      ∀ a, a ≠ O.root → H.isTree.IsAncestor O.root a u → a ∈ st.inserted) :
    (∀ u, u ∈ (O.climbChildrenFrom fuel y st).inserted ↔
      u ∈ st.inserted ∨ (u ≠ O.root ∧ H.isTree.IsAncestor O.root u y)) ∧
    (∀ q : V, (O.climbChildrenFrom fuel y st).childrenOf q =
      st.childrenOf q ++ (O.sortedChildren q).filter
        (fun c ↦ decide (c ∉ st.inserted ∧ H.isTree.IsAncestor O.root c y))) := by
  have hfilter_eq_singleton : ∀ (L : List V) (c : V) (r : V → Bool),
      L.Nodup → c ∈ L → r c = true → (∀ x ∈ L, r x = true → x = c) → L.filter r = [c] := by
    intro L c r hnd hc hrc huniq
    induction L with
    | nil => simp at hc
    | cons a rest ihL =>
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons]
      rcases List.mem_cons.mp hc with hca | hrest
      · subst hca
        rw [hrc]
        have hnil : rest.filter r = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hrx
          exact hnd.1 ((huniq x (List.mem_cons_of_mem c hx) hrx) ▸ hx)
        simp [hnil]
      · have hra : r a = false := by
          cases h : r a
          · rfl
          · exfalso
            have hac : a = c := huniq a List.mem_cons_self h
            exact hnd.1 (hac ▸ hrest)
        simp only [hra, Bool.false_eq_true, ↓reduceIte]
        exact ihL hnd.2 hrest (fun x hx hrx ↦ huniq x (List.mem_cons_of_mem a hx) hrx)
  induction fuel generalizing y st with
  | zero => omega
  | succ fuel ih =>
    unfold climbChildrenFrom
    by_cases hyr : y = O.root
    · subst hyr
      simp only [↓reduceIte]
      refine ⟨fun u ↦ ?_, fun q ↦ ?_⟩
      · simp only [iff_self_or]
        rintro ⟨hur, hanc⟩
        exact absurd ((H.isTree.isAncestor_root_iff).mp hanc) hur
      · have hnil : (O.sortedChildren q).filter
            (fun c ↦ decide (c ∉ st.inserted ∧ H.isTree.IsAncestor O.root c O.root)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc hcond
          simp only [decide_eq_true_eq] at hcond
          exact (O.mem_sortedChildren_iff.mp hc).ne_root ((H.isTree.isAncestor_root_iff).mp hcond.2)
        rw [hnil, List.append_nil]
    · simp only [hyr, ↓reduceIte]
      by_cases hy_in : y ∈ st.inserted
      · simp only [hy_in, ↓reduceIte]
        refine ⟨fun u ↦ ?_, fun q ↦ ?_⟩
        · simp only [iff_self_or]
          rintro ⟨hur, hanc⟩
          exact hup y hy_in (H.isTree.isAncestor_refl O.root y) u hur hanc
        · have hnil : (O.sortedChildren q).filter
              (fun c ↦ decide (c ∉ st.inserted ∧ H.isTree.IsAncestor O.root c y)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro c hc hcond
            simp only [decide_eq_true_eq] at hcond
            exact hcond.1 (hup y hy_in (H.isTree.isAncestor_refl O.root y) c
              (O.mem_sortedChildren_iff.mp hc).ne_root hcond.2)
          rw [hnil, List.append_nil]
      · simp only [hy_in, ↓reduceIte]
        set p := H.isTree.treeParent O.root y
        set st1 : ClimbChildrenState V :=
          ⟨insert y st.inserted, Function.update st.childrenOf p (st.childrenOf p ++ [y]),
            st.steps + 1⟩
        have hlen : H.skeleton.vertexLength O.root p + 1 = H.skeleton.vertexLength O.root y :=
          H.isTree.vertexLength_treeParent_add_one hyr
        have hy_not_anc_p : ¬ H.isTree.IsAncestor O.root y p := by
          intro hanc
          have := H.isTree.vertexLength_le_of_isAncestor hanc
          omega
        have hup1 : ∀ u ∈ st1.inserted, H.isTree.IsAncestor O.root u p →
            ∀ a, a ≠ O.root → H.isTree.IsAncestor O.root a u → a ∈ st1.inserted := by
          intro u hu hup_anc a har hau
          have huy : u ≠ y := fun h ↦ hy_not_anc_p (h ▸ hup_anc)
          have hu_st : u ∈ st.inserted := by
            simp only [st1, Finset.mem_insert] at hu
            exact hu.resolve_left huy
          exact Finset.mem_insert_of_mem
            (hup u hu_st (H.isTree.isAncestor_trans hup_anc (H.isTree.treeParent_isAncestor hyr))
              a har hau)
        have hrec := ih p st1 (by omega) hup1
        refine ⟨fun u ↦ ?_, fun q ↦ ?_⟩
        · rw [hrec.1 u]
          simp only [st1, Finset.mem_insert]
          rw [H.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hyr]
          constructor
          · rintro ((rfl | hu) | ⟨hur, hup'⟩)
            · exact Or.inr ⟨hyr, Or.inl rfl⟩
            · exact Or.inl hu
            · exact Or.inr ⟨hur, Or.inr hup'⟩
          · rintro (hu | ⟨hur, rfl | hup'⟩)
            · exact Or.inl (Or.inr hu)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hur, hup'⟩
        · rw [hrec.2 q]
          by_cases hqp : q = p
          · subst hqp
            simp only [st1, Function.update_self]
            have hnil_p : (O.sortedChildren p).filter
                (fun c ↦ decide (c ∉ insert y st.inserted ∧ H.isTree.IsAncestor O.root c p)) =
                [] := by
              rw [List.filter_eq_nil_iff]
              intro c hc hcond
              simp only [decide_eq_true_eq] at hcond
              exact H.isTree.notMem_sector_of_isChild (O.mem_sortedChildren_iff.mp hc) hcond.2
            have hsing_y : (O.sortedChildren p).filter
                (fun c ↦ decide (c ∉ st.inserted ∧ H.isTree.IsAncestor O.root c y)) = [y] := by
              refine hfilter_eq_singleton _ y _ (O.nodup_sortedChildren p)
                (O.mem_sortedChildren_iff.mpr (H.isTree.isChild_treeParent hyr)) ?_ ?_
              · simp [hy_in]
              · intro c hc hcond
                simp only [decide_eq_true_eq] at hcond
                by_contra hne
                exact Set.disjoint_left.mp
                  (H.isTree.disjoint_sector_of_isChild_ne (O.mem_sortedChildren_iff.mp hc)
                    (H.isTree.isChild_treeParent hyr) hne)
                  hcond.2 (H.isTree.isAncestor_refl O.root y)
            rw [hnil_p, List.append_nil, hsing_y]
          · simp only [st1, Function.update_of_ne hqp]
            congr 1
            apply List.filter_congr
            intro c hc
            have hqc : H.isTree.IsChild O.root q c := O.mem_sortedChildren_iff.mp hc
            have hcy : c ≠ y := by
              rintro rfl
              exact hqp (H.isTree.isAncestor_treeParent_of_isChild hqc).symm
            simp only [Finset.mem_insert, hcy, false_or, decide_eq_decide]
            rw [H.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hyr]
            simp only [hcy, false_or]
            rfl

/-- **Appendix A (`appendix:LinearTeo1`, `main.tex:648-650`)**: `climbBuildChildren` produces the
exact sorted children list `O.sortedChildren q` for every vertex `q ∈ V_T` and performs at most
`2 * Fintype.card V` elementary climb steps. -/
theorem climbBuildChildren_correct_and_linear (O : AdjacencyOrder H) :
    (∀ q : V, O.climbBuildChildren.childrenOf q = O.sortedChildren q) ∧
    O.climbBuildChildren.steps ≤ 2 * Fintype.card V := by
  classical
  have hfuel : ∀ y : V, H.skeleton.vertexLength O.root y + 1 ≤ Fintype.card V := by
    intro y
    rw [← H.isTree.card_ancestorFinset O.root y]
    exact Finset.card_le_univ _
  have hfilter_succ : ∀ (L : List V) (m : ℕ),
      L.Pairwise (fun a b ↦ O.xMin a < O.xMin b) →
      L.filter (fun c ↦ decide (O.xMin c < m)) ++ L.filter (fun c ↦ decide (O.xMin c = m)) =
        L.filter (fun c ↦ decide (O.xMin c < m + 1)) := by
    intro L m hpw
    induction L with
    | nil => simp
    | cons a rest ihL =>
      rw [List.pairwise_cons] at hpw
      simp only [List.filter_cons]
      by_cases hlt : O.xMin a < m
      · have hne : ¬ O.xMin a = m := by omega
        have hlt1 : O.xMin a < m + 1 := by omega
        simp only [hlt, hne, hlt1, decide_true, decide_false, ↓reduceIte, List.cons_append]
        exact congrArg (a :: ·) (ihL hpw.2)
      · by_cases heq : O.xMin a = m
        · have hnil_lt : rest.filter (fun c ↦ decide (O.xMin c < m)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb hbm
            have := hpw.1 b hb
            simp only [decide_eq_true_eq] at hbm
            omega
          have hnil_eq : rest.filter (fun c ↦ decide (O.xMin c = m)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb hbm
            have := hpw.1 b hb
            simp only [decide_eq_true_eq] at hbm
            omega
          have hnil_lt1 : rest.filter (fun c ↦ decide (O.xMin c < m + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb hbm
            have := hpw.1 b hb
            simp only [decide_eq_true_eq] at hbm
            omega
          have hmlt : ¬ m < m := Nat.lt_irrefl m
          have hmlt1 : m < m + 1 := Nat.lt_succ_self m
          simp only [heq, hmlt, hmlt1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            hnil_lt, hnil_eq, hnil_lt1, List.nil_append]
        · have hgt : ¬ O.xMin a < m + 1 := by omega
          simp only [hlt, heq, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ihL hpw.2
  have hfold : ∀ (m : ℕ) (hm : m ≤ O.leafOrder.length),
      let st := ((List.finRange O.leafOrder.length).take m).foldl
        (fun st i ↦ O.climbChildrenFrom (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
        ⟨∅, fun _ ↦ [], 0⟩
      (∀ u : V, u ∈ st.inserted ↔ u ≠ O.root ∧ O.xMin u < m) ∧
      (∀ q : V, st.childrenOf q = (O.sortedChildren q).filter (fun c ↦ decide (O.xMin c < m))) ∧
      st.steps ≤ st.inserted.card + m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ihm =>
      intro hm
      have hm_lt : m < O.leafOrder.length := by omega
      obtain ⟨hprev_ins, hprev_ch, hprev_steps⟩ := ihm (by omega)
      set st₀ := ((List.finRange O.leafOrder.length).take m).foldl
        (fun st i ↦ O.climbChildrenFrom (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
        ⟨∅, fun _ ↦ [], 0⟩
      set l := O.leafOrder[m]'hm_lt
      have hl_leaf : IsLeaf H.skeleton l := (O.mem_leafOrder_iff l).mp (List.getElem_mem hm_lt)
      have hl_x : O.leafX l = m := O.leafX_getElem hm_lt
      have hup0 : ∀ u ∈ st₀.inserted, H.isTree.IsAncestor O.root u l →
          ∀ a, a ≠ O.root → H.isTree.IsAncestor O.root a u → a ∈ st₀.inserted := by
        intro u hu _ a har hau
        rw [hprev_ins] at hu ⊢
        refine ⟨har, lt_of_le_of_lt ?_ hu.2⟩
        obtain ⟨l', hl', hxl'⟩ := O.exists_leaf_xMin u
        have ⟨h1, h2⟩ := (mem_subtreeLeaves_iff H.isTree).mp hl'
        exact hxl' ▸ O.xMin_le_leafX
          ((mem_subtreeLeaves_iff H.isTree).mpr ⟨H.isTree.isAncestor_trans hau h1, h2⟩)
      have hsp := O.climbChildrenFrom_spec (Fintype.card V) l st₀ (hfuel l) hup0
      have hbd := O.climbChildrenFrom_steps_bound (Fintype.card V) l st₀
      dsimp only
      rw [list_take_succ_finRange O.leafOrder.length hm_lt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change (∀ u : V, u ∈ (O.climbChildrenFrom (Fintype.card V) l st₀).inserted ↔
          u ≠ O.root ∧ O.xMin u < m + 1) ∧
        (∀ q : V, (O.climbChildrenFrom (Fintype.card V) l st₀).childrenOf q =
          (O.sortedChildren q).filter (fun c ↦ decide (O.xMin c < m + 1))) ∧
        (O.climbChildrenFrom (Fintype.card V) l st₀).steps ≤
          (O.climbChildrenFrom (Fintype.card V) l st₀).inserted.card + (m + 1)
      refine ⟨fun u ↦ ?_, fun q ↦ ?_, by omega⟩
      · rw [hsp.1 u, hprev_ins u]
        constructor
        · rintro (⟨hur, hlt⟩ | ⟨hur, hanc⟩)
          · exact ⟨hur, by omega⟩
          · have hmem : l ∈ subtreeLeaves H.isTree O.root u :=
              (mem_subtreeLeaves_iff H.isTree).mpr ⟨hanc, hl_leaf⟩
            have hle := O.xMin_le_leafX hmem
            exact ⟨hur, by omega⟩
        · rintro ⟨hur, hlt⟩
          by_cases hlt' : O.xMin u < m
          · exact Or.inl ⟨hur, hlt'⟩
          · refine Or.inr ⟨hur, ?_⟩
            have heq : O.xMin u = m := by omega
            have hmem : l ∈ subtreeLeaves H.isTree O.root u :=
              (O.mem_subtreeLeaves_iff_xMin_le_le_xMax u hl_leaf).mpr
                ⟨by omega, by rw [hl_x, ← heq]; exact O.xMin_le_xMax u⟩
            exact ((mem_subtreeLeaves_iff H.isTree).mp hmem).1
      · rw [hsp.2 q, hprev_ch q]
        have hfilt_eq : (O.sortedChildren q).filter
            (fun c ↦ decide (c ∉ st₀.inserted ∧ H.isTree.IsAncestor O.root c l)) =
            (O.sortedChildren q).filter (fun c ↦ decide (O.xMin c = m)) := by
          apply List.filter_congr
          intro c hc
          have hcr : c ≠ O.root := (O.mem_sortedChildren_iff.mp hc).ne_root
          have hnot_ins : c ∉ st₀.inserted ↔ m ≤ O.xMin c := by
            have hmem : c ∈ st₀.inserted ↔ c ≠ O.root ∧ O.xMin c < m := hprev_ins c
            simp [hmem, hcr]
          rw [decide_eq_decide, hnot_ins]
          constructor
          · rintro ⟨hge, hanc⟩
            have hmem : l ∈ subtreeLeaves H.isTree O.root c :=
              (mem_subtreeLeaves_iff H.isTree).mpr ⟨hanc, hl_leaf⟩
            have hle := O.xMin_le_leafX hmem
            omega
          · intro heq
            refine ⟨by omega, ?_⟩
            have hmem : l ∈ subtreeLeaves H.isTree O.root c :=
              (O.mem_subtreeLeaves_iff_xMin_le_le_xMax c hl_leaf).mpr
                ⟨by omega, by rw [hl_x, ← heq]; exact O.xMin_le_xMax c⟩
            exact ((mem_subtreeLeaves_iff H.isTree).mp hmem).1
        rw [hfilt_eq]
        exact hfilter_succ (O.sortedChildren q) m (O.pairwise_xMin_lt_sortedChildren q)
  have hall := hfold O.leafOrder.length le_rfl
  rw [show (List.finRange O.leafOrder.length).take O.leafOrder.length =
      List.finRange O.leafOrder.length from by simp] at hall
  have heq_def : ((List.finRange O.leafOrder.length).foldl
      (fun st i ↦ O.climbChildrenFrom (Fintype.card V) (O.leafOrder[i.1]'i.2) st)
      ⟨∅, fun _ ↦ [], 0⟩) = O.climbBuildChildren := rfl
  rw [heq_def] at hall
  refine ⟨fun q ↦ ?_, ?_⟩
  · rw [hall.2.1 q, List.filter_eq_self]
    intro c _
    simp only [decide_eq_true_eq]
    exact O.xMin_lt_length c
  · have hcnt : O.climbBuildChildren.inserted.card ≤ Fintype.card V := Finset.card_le_univ _
    have hlen : O.leafOrder.length ≤ Fintype.card V := by
      rw [O.length_leafOrder_eq]; exact Finset.card_le_univ _
    have hs := hall.2.2
    omega

end Papers.arxiv_2506_02346.AdjacencyOrder
