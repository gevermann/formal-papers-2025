module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.ModelCounting
public import Papers.arxiv_2502_00434.FastTransforms

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Fast Model Counting via Bottom-Up DP and Multidimensional FFT

Formalization of the bottom-up dynamic programming model-counting algorithm and the one-sided CSTS
multidimensional FFT join-node acceleration from Section 5 (and Section 1 Theorem 2) of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 171 and 1113–1294):

1. **General CSTS model-counting algorithm (`dynamic-brute-force-time`)**: generic bottom-up DP
   engine `computeDPTableWithJoin`, brute-force specialization `computeDPTable`, exact correctness
   `computeDPTable_eq_dpCount`, elementary operation counters `bruteForceNodeOps` and
   `bruteForceTotalOps`, and `dynamic_brute_force_model_counting`.
2. **One-sided CSTS acceleration via multidimensional FFT (`theorem:one-sided`)**: canonical minimal
   reachable-state index `oneSidedRepIndex`, FFT tensor convolution join evaluator
   `oneSidedJoinEval`, accelerated DP algorithm `oneSidedDPTable`, exact correctness
   `oneSidedDPTable_eq_dpCount`, elementary operation counters `oneSidedNodeOps` and
   `oneSidedTotalOps`, and `one_sided_model_counting` (`O((2w)^{k+1} (k+1) log w · |J|)`).

The clauses-and-modulo acceleration (`theorem:modulo`, Equation `join_node`, XOR corollary, and
concrete end-to-end witnesses) is formalized in `ModuloModelCounting.lean`.

## Source correspondence

- `\label{dynamic-brute-force-time}` (and Section 1 Theorem 2): `computeDPTable`,
  `bruteForceNodeOps`, `bruteForceTotalOps`, `dynamic_brute_force_model_counting`.
- `\label{theorem:one-sided}`: `oneSidedJoinEval`, `oneSidedDPTable`, `oneSidedNodeOps`,
  `oneSidedTotalOps`, `one_sided_model_counting`.

## Formalization notes

- Throughout Section 5 (`arXiv:2502.00434`, lines 1113–1294), treewidth `k` allows bag size
  `|b(t)| ≤ k + 1` in the standard convention (`SimpleGraph.IsTreeDecompositionOfWidthLe`);
  explicit complexity bounds are stated in terms of `k + 1` (matching `O(w^{2k})` and
  `O((2w)^k k log w)` for fixed `w ≥ 2`).
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Generic Bottom-Up DP Engine and Theorem `dynamic-brute-force-time` -/

section DPAlgorithm
section DPCompute
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] {S : I → Type*}

/-- Strict monotonicity of rooted-tree sector cardinality from parent to child. -/
theorem ncard_sector_lt_of_isChild [Finite J] {T : SimpleGraph J} (hT : T.IsTree)
    {r t c : J} (hc : hT.IsChild r t c) :
    (hT.sector r c).ncard < (hT.sector r t).ncard :=
  Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ hT.isAncestor_trans hc.isAncestor hx,
      fun heq ↦ hT.notMem_sector_of_isChild hc (heq.symm ▸ hT.self_mem_sector r t)⟩)
    (Set.toFinite _)

/-- Introduce-node DP transition evaluator from child table `childTab`. -/
noncomputable def evalIntroduceStep (A : ∀ c : I, STS (S c)) {X : J → Set (V ⊕ I)}
    {t t' : J} (u : V ⊕ I) (hX : X t = insert u (X t'))
    (childTab : (bagVars X t' → Bool) → StateTuple A (bagCons X t') → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ := by
  classical
  exact match u, hX with
  | .inl _, hX =>
    childTab
      (fun w ↦ α ⟨w.1, mem_bagVars_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp w.2))⟩)
      (recastTuple (fun _ hc' ↦ mem_bagCons_iff.mpr
        (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))) sbar)
  | .inr con, hX =>
    if (sbar ⟨con, mem_bagCons_iff.mpr (hX ▸ Set.mem_insert _ _)⟩).1 = (A con).start then
      childTab
        (fun w ↦ α ⟨w.1, mem_bagVars_iff.mpr
          (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp w.2))⟩)
        (recastTuple (fun _ hc' ↦ mem_bagCons_iff.mpr
          (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))) sbar)
    else 0

/-- Forget-node DP transition evaluator from child table `childTab`. -/
noncomputable def evalForgetStep (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {X : J → Set (V ⊕ I)} {t t' : J} (u : V ⊕ I) (hX' : X t' = insert u (X t))
    (childTab : (bagVars X t' → Bool) → StateTuple A (bagCons X t') → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ := by
  classical
  exact match u, hX' with
  | .inl v, hX' =>
    let hC_sub : bagCons X t ⊆ bagCons X t' := fun _ hm ↦
      mem_bagCons_iff.mpr (hX' ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hm))
    (∑ s' ∈ preimageStep F A φ hcomm hC_sub false v sbar, childTab (extendVar α v false) s') +
    (∑ s' ∈ preimageStep F A φ hcomm hC_sub true v sbar, childTab (extendVar α v true) s')
  | .inr con, hX' =>
    let hC_sub' : bagCons X t' ⊆ insert con (bagCons X t) := fun _ hm ↦ by
      have h := mem_bagCons_iff.mp hm; rw [hX', Set.mem_insert_iff] at h
      exact h.elim (fun he ↦ (Sum.inr.inj he) ▸ Finset.mem_insert_self _ _)
        (fun he ↦ Finset.mem_insert_of_mem (mem_bagCons_iff.mpr he))
    let α' : bagVars X t' → Bool := fun w ↦ α ⟨w.1, mem_bagVars_iff.mpr
      (by have hm := mem_bagVars_iff.mp w.2; rw [hX', Set.mem_insert_iff] at hm
          exact hm.resolve_left fun h ↦ by cases h)⟩
    ∑ s ∈ acceptingForgetStates F A φ hcomm con α, childTab α' (extendTuple hC_sub' sbar s)

/-- Fuel-bounded bottom-up DP recursion over rooted-tree sector cardinality. -/
noncomputable def computeDPTableAux (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (joinEval : ∀ (t t₁ t₂ : J), t₁ ≠ t₂ →
      (∀ c, hNice.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂) →
      X t = X t₁ → X t = X t₂ →
      ((bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ) →
      ((bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ) →
      (bagVars X t → Bool) → StateTuple A (bagCons X t) → ℕ) :
    (n : ℕ) → ∀ t : J, (hNice.isTree.sector r t).ncard ≤ n →
      (bagVars X t → Bool) → StateTuple A (bagCons X t) → ℕ
  | 0, t, hn, _, _ =>
      False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le
        ((Set.ncard_pos (Set.toFinite _)).2 ⟨t, hNice.isTree.self_mem_sector r t⟩) hn))
  | n + 1, t, hn, α, sbar => by
      classical
      exact if hBase : IsBaseNode hNice.isTree r X t then
        if (∀ c : bagCons X t, (sbar c).1 = (A c.1).start) then 1 else 0
      else if hIntro : IsIntroduceNode hNice.isTree r X t then
        let hI := (isIntroduceNode_iff hNice.isTree r X t).mp hIntro
        have hlt : (hNice.isTree.sector r hI.choose).ncard ≤ n := Nat.le_of_lt_succ
          ((ncard_sector_lt_of_isChild hNice.isTree ((hI.choose_spec.1 _).mpr rfl)).trans_le hn)
        evalIntroduceStep A hI.choose_spec.2.choose hI.choose_spec.2.choose_spec.2
          (computeDPTableAux F A φ hcomm hNice joinEval n hI.choose hlt) α sbar
      else if hForget : IsForgetNode hNice.isTree r X t then
        let hF := (isForgetNode_iff hNice.isTree r X t).mp hForget
        have hlt : (hNice.isTree.sector r hF.choose).ncard ≤ n := Nat.le_of_lt_succ
          ((ncard_sector_lt_of_isChild hNice.isTree ((hF.choose_spec.1 _).mpr rfl)).trans_le hn)
        evalForgetStep F A φ hcomm hF.choose_spec.2.choose hF.choose_spec.2.choose_spec.2
          (computeDPTableAux F A φ hcomm hNice joinEval n hF.choose hlt) α sbar
      else
        have hJoin : IsJoinNode hNice.isTree r X t := by
          rcases hNice.node_cases t with hb | hi | hf | hj
          exacts [absurd hb hBase, absurd hi hIntro, absurd hf hForget, hj]
        let hJ := (isJoinNode_iff hNice.isTree r X t).mp hJoin
        let t₁ := hJ.choose; let t₂ := hJ.choose_spec.choose
        have hspec := hJ.choose_spec.choose_spec
        have hlt₁ : (hNice.isTree.sector r t₁).ncard ≤ n := Nat.le_of_lt_succ
          ((ncard_sector_lt_of_isChild hNice.isTree ((hspec.2.1 t₁).mpr (Or.inl rfl))).trans_le hn)
        have hlt₂ : (hNice.isTree.sector r t₂).ncard ≤ n := Nat.le_of_lt_succ
          ((ncard_sector_lt_of_isChild hNice.isTree ((hspec.2.1 t₂).mpr (Or.inr rfl))).trans_le hn)
        joinEval t t₁ t₂ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
          (computeDPTableAux F A φ hcomm hNice joinEval n t₁ hlt₁)
          (computeDPTableAux F A φ hcomm hNice joinEval n t₂ hlt₂) α sbar

/-- Generic bottom-up DP computation over a nice tree decomposition parameterized by an arbitrary
join-node evaluator `joinEval`. -/
noncomputable def computeDPTableWithJoin (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (joinEval : ∀ (t t₁ t₂ : J), t₁ ≠ t₂ →
      (∀ c, hNice.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂) →
      X t = X t₁ → X t = X t₂ →
      ((bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ) →
      ((bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ) →
      (bagVars X t → Bool) → StateTuple A (bagCons X t) → ℕ)
    (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ :=
  computeDPTableAux F A φ hcomm hNice joinEval ((hNice.isTree.sector r t).ncard) t le_rfl α sbar

/-- Exactness of `computeDPTableWithJoin`: whenever `joinEval` computes `dpCount` at join nodes
from child tables, `computeDPTableWithJoin` computes `dpCount` at every node `t`. -/
theorem computeDPTableWithJoin_eq_dpCount (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (joinEval : ∀ (t t₁ t₂ : J), t₁ ≠ t₂ →
      (∀ c, hNice.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂) →
      X t = X t₁ → X t = X t₂ →
      ((bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ) →
      ((bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ) →
      (bagVars X t → Bool) → StateTuple A (bagCons X t) → ℕ)
    (hjoin_ok : ∀ t t₁ t₂ hne hc hX₁ hX₂ α sbar,
      joinEval t t₁ t₂ hne hc hX₁ hX₂
        (dpCount F A φ hNice.isTree r X t₁) (dpCount F A φ hNice.isTree r X t₂) α sbar =
        dpCount F A φ hNice.isTree r X t α sbar) :
    ∀ (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)),
      computeDPTableWithJoin F A φ hcomm hNice joinEval t α sbar =
        dpCount F A φ hNice.isTree r X t α sbar := by
  classical
  have haux : ∀ (n : ℕ) (t : J) (hn : (hNice.isTree.sector r t).ncard ≤ n)
      (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)),
      computeDPTableAux F A φ hcomm hNice joinEval n t hn α sbar =
        dpCount F A φ hNice.isTree r X t α sbar := by
    intro n; induction n with
    | zero =>
      intro t hn; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le
        ((Set.ncard_pos (Set.toFinite _)).2 ⟨t, hNice.isTree.self_mem_sector r t⟩) hn))
    | succ n ih =>
      intro t hn α sbar; rw [computeDPTableAux]
      by_cases hBase : IsBaseNode hNice.isTree r X t
      · rw [dite_eq_left hBase]
        exact (dpCount_leaf F A φ hNice.isTreeDecomposition hBase.2.1 α sbar).symm
      · rw [dite_eq_right hBase]
        by_cases hIntro : IsIntroduceNode hNice.isTree r X t
        · rw [dite_eq_left hIntro]
          let hI := (isIntroduceNode_iff hNice.isTree r X t).mp hIntro
          have hlt : (hNice.isTree.sector r hI.choose).ncard ≤ n := Nat.le_of_lt_succ
            ((ncard_sector_lt_of_isChild hNice.isTree ((hI.choose_spec.1 _).mpr rfl)).trans_le hn)
          have htab : computeDPTableAux F A φ hcomm hNice joinEval n hI.choose hlt =
              dpCount F A φ hNice.isTree r X hI.choose :=
            funext fun α' ↦ funext fun s' ↦ ih hI.choose hlt α' s'
          change evalIntroduceStep A hI.choose_spec.2.choose hI.choose_spec.2.choose_spec.2
              (computeDPTableAux F A φ hcomm hNice joinEval n hI.choose hlt) α sbar = _
          rw [htab]
          have hstep_intro : ∀ (t' : J) (hc' : ∀ c', hNice.isTree.IsChild r t c' ↔ c' = t')
              (u : V ⊕ I) (hu : u ∉ X t') (hX : X t = insert u (X t')),
              evalIntroduceStep A u hX (dpCount F A φ hNice.isTree r X t') α sbar =
                dpCount F A φ hNice.isTree r X t α sbar := by
            intro t' hc' u hu hX; rcases u with v | con
            · dsimp only [evalIntroduceStep]
              have hα : extendVar (fun w : bagVars X t' ↦ α ⟨w.1, mem_bagVars_iff.mpr
                  (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp w.2))⟩)
                  v (α ⟨v, mem_bagVars_iff.mpr (hX ▸ Set.mem_insert _ _)⟩) = α := funext fun w ↦ by
                by_cases hwv : w.1 = v
                · have hwe : w = ⟨v, mem_bagVars_iff.mpr (hX ▸ Set.mem_insert _ _)⟩ :=
                    Subtype.ext hwv
                  rw [hwe, extendVar_self]
                · have hm := mem_bagVars_iff.mp w.2; rw [hX, Set.mem_insert_iff] at hm
                  exact extendVar_of_ne (w := w) _ v _ hwv
                    (mem_bagVars_iff.mpr (hm.resolve_left fun h ↦ hwv (Sum.inl.inj h)))
              conv_rhs => rw [← hα]
              exact (dpCount_introduce_var F A φ hNice.isTreeDecomposition hc' hu hX _ _ sbar).symm
            · exact (dpCount_introduce_con F A φ hNice.isTreeDecomposition hc' hu hX α sbar).symm
          exact hstep_intro hI.choose hI.choose_spec.1 hI.choose_spec.2.choose
            hI.choose_spec.2.choose_spec.1 hI.choose_spec.2.choose_spec.2
        · rw [dite_eq_right hIntro]
          by_cases hForget : IsForgetNode hNice.isTree r X t
          · rw [dite_eq_left hForget]
            let hF := (isForgetNode_iff hNice.isTree r X t).mp hForget
            have hlt : (hNice.isTree.sector r hF.choose).ncard ≤ n := Nat.le_of_lt_succ
              ((ncard_sector_lt_of_isChild hNice.isTree ((hF.choose_spec.1 _).mpr rfl)).trans_le hn)
            have htab : computeDPTableAux F A φ hcomm hNice joinEval n hF.choose hlt =
                dpCount F A φ hNice.isTree r X hF.choose :=
              funext fun α' ↦ funext fun s' ↦ ih hF.choose hlt α' s'
            change evalForgetStep F A φ hcomm hF.choose_spec.2.choose
                hF.choose_spec.2.choose_spec.2
                (computeDPTableAux F A φ hcomm hNice joinEval n hF.choose hlt) α sbar = _
            rw [htab]
            have hu : hF.choose_spec.2.choose ∉ X t := hF.choose_spec.2.choose_spec.1
            generalize hF.choose_spec.2.choose = u, hF.choose_spec.2.choose_spec.2 = hX' at hu ⊢
            rcases u with v | con
            · exact (dpCount_forget_var F A φ hcomm hNice.isTreeDecomposition
                hF.choose_spec.1 hu hX' α sbar).symm
            · let _ : DecidableEq I := Classical.decEq I
              exact (dpCount_forget_con F A φ hcomm hNice.isTreeDecomposition
                hF.choose_spec.1 hu hX' α sbar).symm
          · rw [dite_eq_right hForget]
            have hJoin : IsJoinNode hNice.isTree r X t := by
              rcases hNice.node_cases t with hb | hi | hf | hj
              exacts [absurd hb hBase, absurd hi hIntro, absurd hf hForget, hj]
            let hJ := (isJoinNode_iff hNice.isTree r X t).mp hJoin
            let t₁ := hJ.choose; let t₂ := hJ.choose_spec.choose
            have hspec := hJ.choose_spec.choose_spec
            have hlt₁ : (hNice.isTree.sector r t₁).ncard ≤ n := Nat.le_of_lt_succ
              ((ncard_sector_lt_of_isChild hNice.isTree
                ((hspec.2.1 t₁).mpr (Or.inl rfl))).trans_le hn)
            have hlt₂ : (hNice.isTree.sector r t₂).ncard ≤ n := Nat.le_of_lt_succ
              ((ncard_sector_lt_of_isChild hNice.isTree
                ((hspec.2.1 t₂).mpr (Or.inr rfl))).trans_le hn)
            change joinEval t t₁ t₂ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
                (computeDPTableAux F A φ hcomm hNice joinEval n t₁ hlt₁)
                (computeDPTableAux F A φ hcomm hNice joinEval n t₂ hlt₂) α sbar = _
            have ht₁ : computeDPTableAux F A φ hcomm hNice joinEval n t₁ hlt₁ =
                dpCount F A φ hNice.isTree r X t₁ :=
              funext fun α₁ ↦ funext fun s₁ ↦ ih t₁ hlt₁ α₁ s₁
            have ht₂ : computeDPTableAux F A φ hcomm hNice joinEval n t₂ hlt₂ =
                dpCount F A φ hNice.isTree r X t₂ :=
              funext fun α₂ ↦ funext fun s₂ ↦ ih t₂ hlt₂ α₂ s₂
            rw [ht₁, ht₂]; exact hjoin_ok t t₁ t₂ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2 α sbar
  exact fun t α sbar ↦ haux _ t le_rfl α sbar

/-- Root reading for `computeDPTableWithJoin`: at the root `r` of a nice tree decomposition,
the returned entry equals `F.modelCount`. -/
theorem computeDPTableWithJoin_root_eq_modelCount (F : ConstraintSystem V I)
    (A : ∀ c : I, STS (S c)) (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative)
    [∀ c, Finite (S c)]
    (hdesc : ∀ c : I, ∀ α : V → Bool,
      F.eval c α = true ↔ (A c).deltaPartial (F.scope c) (φ c) α (F.scope c) ∈ (A c).accepting)
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (joinEval : ∀ (t t₁ t₂ : J), t₁ ≠ t₂ →
      (∀ c, hNice.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂) →
      X t = X t₁ → X t = X t₂ →
      ((bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ) →
      ((bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ) →
      (bagVars X t → Bool) → StateTuple A (bagCons X t) → ℕ)
    (hjoin_ok : ∀ t t₁ t₂ hne hc hX₁ hX₂ α sbar,
      joinEval t t₁ t₂ hne hc hX₁ hX₂
        (dpCount F A φ hNice.isTree r X t₁) (dpCount F A φ hNice.isTree r X t₂) α sbar =
        dpCount F A φ hNice.isTree r X t α sbar)
    (α₀ : bagVars X r → Bool) (sbar₀ : StateTuple A (bagCons X r)) :
    computeDPTableWithJoin F A φ hcomm hNice joinEval r α₀ sbar₀ = F.modelCount := by
  rw [computeDPTableWithJoin_eq_dpCount F A φ hcomm hNice joinEval hjoin_ok]
  exact dpCount_root_eq_modelCount F A φ hdesc hNice.isTreeDecomposition
    hNice.bag_root_eq_empty α₀ sbar₀

/-- Brute-force join evaluator computing the convolution over `joinPairs`. -/
noncomputable def bruteForceJoinEval (A : ∀ c : I, STS (S c))
    (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J} {hT : T.IsTree}
    (t t₁ t₂ : J) (_ : t₁ ≠ t₂) (_ : ∀ c, hT.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂)
    (tab₁ : (bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ)
    (tab₂ : (bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ :=
  let hC₁ : bagCons X t ⊆ bagCons X t₁ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
  let hC₂ : bagCons X t ⊆ bagCons X t₂ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
  ∑ p ∈ joinPairs hcomm hC₁ hC₂ sbar, tab₁ α₁ p.1 * tab₂ α₂ p.2

/-- General CSTS bottom-up DP algorithm (`dynamic-brute-force-time`). -/
noncomputable def computeDPTable (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ :=
  computeDPTableWithJoin F A φ hcomm hNice (bruteForceJoinEval A hcomm (hT := hNice.isTree))
    t α sbar

/-- Exactness of `computeDPTable`: it computes `dpCount` at every node `t`. -/
theorem computeDPTable_eq_dpCount (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    computeDPTable F A φ hcomm hNice t α sbar = dpCount F A φ hNice.isTree r X t α sbar :=
  computeDPTableWithJoin_eq_dpCount F A φ hcomm hNice
    (bruteForceJoinEval A hcomm (hT := hNice.isTree))
    (fun _ _ _ hne hc hX₁ hX₂ α sbar ↦
      (dpCount_join F A φ hcomm hNice.isTreeDecomposition hne hc hX₁ hX₂ α sbar).symm)
    t α sbar
end DPCompute

section OperationCounts
section OpsBounds
variable {V I J : Type*} [Fintype V] [Fintype I] {S : I → Type*}

/-- Number of DP table rows `2^|b_V(t)| * |S(b_F(t))|` at node `t`. -/
noncomputable def tableRows (A : ∀ c : I, STS (S c)) (X : J → Set (V ⊕ I)) (t : J) : ℕ :=
  2 ^ (bagVars X t).card * Nat.card (StateTuple A (bagCons X t))

lemma tableRows_le (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)]
    {w B : ℕ} (hw : ∀ c : I, Nat.card (S c) ≤ w) (hw2 : 2 ≤ w)
    (X : J → Set (V ⊕ I)) (t : J) (hfin : (X t).Finite) (hB : (X t).ncard ≤ B) :
    tableRows A X t ≤ w ^ B := by
  have h1 : 1 ≤ w := le_trans (by decide) hw2
  calc
    tableRows A X t ≤ w ^ (bagVars X t).card * w ^ (bagCons X t).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hw2 _) (card_stateTuple_le A hw (bagCons X t))
    _ = w ^ ((bagVars X t).card + (bagCons X t).card) := (pow_add w _ _).symm
    _ ≤ w ^ B := Nat.pow_le_pow_right h1 ((card_bagVars_add_bagCons_le X t hfin).trans hB)

/-- Unit-cost elementary operation count at a non-join node `t` (leaf, introduce, or forget). -/
noncomputable def nonJoinNodeOps {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (A : ∀ c : I, STS (S c)) (X : J → Set (V ⊕ I)) (t : J) : ℕ := by
  classical
  exact if IsBaseNode hT r X t then tableRows A X t
  else if IsIntroduceNode hT r X t then tableRows A X t
  else if hForget : IsForgetNode hT r X t then
    tableRows A X t + 2 * tableRows A X hForget.choose
  else 0

lemma nonJoinNodeOps_le {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)] {w B : ℕ}
    (hw : ∀ c : I, Nat.card (S c) ≤ w) (hw2 : 2 ≤ w)
    (X : J → Set (V ⊕ I)) (hB : ∀ s : J, (X s).Finite ∧ (X s).ncard ≤ B) (t : J) :
    nonJoinNodeOps hT r A X t ≤ 3 * w ^ B := by
  classical
  dsimp only [nonJoinNodeOps]; split_ifs with hBase hIntro hForget
  · exact (tableRows_le A hw hw2 X t (hB t).1 (hB t).2).trans (by omega)
  · exact (tableRows_le A hw hw2 X t (hB t).1 (hB t).2).trans (by omega)
  · have h1 := tableRows_le A hw hw2 X t (hB t).1 (hB t).2
    have h2 := tableRows_le A hw hw2 X hForget.choose (hB _).1 (hB _).2; omega
  · exact Nat.zero_le _

/-- Unit-cost elementary operation count at node `t` in the brute-force DP algorithm:
`nonJoinNodeOps` on leaf/introduce/forget nodes, and table initialization plus `2` operations per
`(α, s₁, s₂)` triple on join nodes. -/
noncomputable def bruteForceNodeOps {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (A : ∀ c : I, STS (S c)) (X : J → Set (V ⊕ I)) (t : J) : ℕ := by
  classical
  exact if IsJoinNode hT r X t then
    tableRows A X t + 2 * 2 ^ (bagVars X t).card * (Nat.card (StateTuple A (bagCons X t))) ^ 2
  else nonJoinNodeOps hT r A X t

/-- Total unit-cost elementary operations across all nodes `t : J` in the brute-force DP. -/
noncomputable def bruteForceTotalOps [Fintype J] {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (A : ∀ c : I, STS (S c)) (X : J → Set (V ⊕ I)) : ℕ :=
  ∑ t : J, bruteForceNodeOps hT r A X t

lemma bruteForceNodeOps_le {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)] {w B : ℕ}
    (hw : ∀ c : I, Nat.card (S c) ≤ w) (hw2 : 2 ≤ w)
    (X : J → Set (V ⊕ I)) (hB : ∀ s : J, (X s).Finite ∧ (X s).ncard ≤ B) (t : J) :
    bruteForceNodeOps hT r A X t ≤ 3 * w ^ (2 * B) := by
  classical
  have h1 : 1 ≤ w := le_trans (by decide) hw2
  have hpow : w ^ B ≤ w ^ (2 * B) := Nat.pow_le_pow_right h1 (by omega)
  dsimp only [bruteForceNodeOps]; split_ifs
  · have hrow := (tableRows_le A hw hw2 X t (hB t).1 (hB t).2).trans hpow
    have hsum := (card_bagVars_add_bagCons_le X t (hB t).1).trans (hB t).2
    have h2w2 : 2 ≤ w ^ 2 := by simpa [sq] using Nat.mul_le_mul hw2 h1
    have hjoin : 2 ^ (bagVars X t).card * (Nat.card (StateTuple A (bagCons X t))) ^ 2 ≤
        w ^ (2 * B) := calc
      2 ^ (bagVars X t).card * (Nat.card (StateTuple A (bagCons X t))) ^ 2
        ≤ (w ^ 2) ^ (bagVars X t).card * (w ^ (bagCons X t).card) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2w2 _)
            (Nat.pow_le_pow_left (card_stateTuple_le A hw (bagCons X t)) 2)
      _ = w ^ (2 * ((bagVars X t).card + (bagCons X t).card)) := by
          rw [← pow_mul, ← pow_mul, mul_comm (bagCons X t).card 2, ← pow_add, ← Nat.mul_add]
      _ ≤ w ^ (2 * B) := Nat.pow_le_pow_right h1 (Nat.mul_le_mul_left 2 hsum)
    calc
      tableRows A X t + 2 * 2 ^ (bagVars X t).card * (Nat.card (StateTuple A (bagCons X t))) ^ 2
        = tableRows A X t +
            2 * (2 ^ (bagVars X t).card * (Nat.card (StateTuple A (bagCons X t))) ^ 2) := by ring
      _ ≤ w ^ (2 * B) + 2 * w ^ (2 * B) := Nat.add_le_add hrow (Nat.mul_le_mul_left 2 hjoin)
      _ = 3 * w ^ (2 * B) := by ring
  · exact (nonJoinNodeOps_le hT r A hw hw2 X hB t).trans (Nat.mul_le_mul_left 3 hpow)
end OpsBounds

/-- **Theorem `dynamic-brute-force-time` (and Section 1 Theorem 2)**: given a constraint system `F`
whose constraints are described modulo literal-flipping by finite CSTSs of state size at most
`w ≥ 2`, and a nice width-`≤ k` tree decomposition `(T, X, r)` of `F.incidenceGraph` on `J`,
`computeDPTable` computes `F.modelCount` in at most `3 * w ^ (2 * (k + 1)) * Fintype.card J`
elementary unit-cost operations. -/
theorem dynamic_brute_force_model_counting {V I J : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J]
    (F : ConstraintSystem V I) (numStates : I → ℕ) (A : ∀ c : I, STS (Fin (numStates c)))
    (hcomm : ∀ c : I, (A c).IsCommutative) (φ : I → V → Bool)
    (hdesc : ∀ c : I, ∀ α : V → Bool,
      F.eval c α = true ↔ (A c).deltaPartial (F.scope c) (φ c) α (F.scope c) ∈ (A c).accepting)
    {w k : ℕ} (hw : ∀ c : I, numStates c ≤ w) (hw2 : 2 ≤ w)
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (hWidth : F.incidenceGraph.IsTreeDecompositionOfWidthLe T X k)
    (α₀ : bagVars X r → Bool) (sbar₀ : StateTuple A (bagCons X r)) :
    computeDPTable F A φ hcomm hNice r α₀ sbar₀ = F.modelCount ∧
      bruteForceTotalOps hNice.isTree r A X ≤ 3 * w ^ (2 * (k + 1)) * Fintype.card J := by
  refine ⟨?_, ?_⟩
  · rw [computeDPTable_eq_dpCount]
    exact dpCount_root_eq_modelCount F A φ hdesc hNice.isTreeDecomposition
      hNice.bag_root_eq_empty α₀ sbar₀
  · have hw_card : ∀ c : I, Nat.card (Fin (numStates c)) ≤ w := fun c ↦ by
      simpa [Nat.card_fin] using hw c
    calc
      bruteForceTotalOps hNice.isTree r A X = ∑ t : J, bruteForceNodeOps hNice.isTree r A X t := by
        rfl
      _ ≤ ∑ _t : J, (3 * w ^ (2 * (k + 1))) :=
          Finset.sum_le_sum fun t _ ↦ bruteForceNodeOps_le hNice.isTree r A hw_card hw2 X hWidth.2 t
      _ = 3 * w ^ (2 * (k + 1)) * Fintype.card J := by simp [mul_comm]
end OperationCounts
end DPAlgorithm

/-! ### 2. One-Sided CSTS Acceleration via Multidimensional FFT (`theorem:one-sided`) -/

section OneSidedModelCounting

section OneSidedOrbit

/-- The active transition map of a one-sided STS (`f1` if `1`-only, otherwise `f0`). -/
noncomputable def oneSidedActive {S₀ : Type*} (A : STS S₀) : S₀ → S₀ := by
  classical
  exact if A.IsOneOnly then A.f1 else A.f0

/-- State `c(m)` reached after applying the active transition of `A` `m` times from `A.start`. -/
noncomputable def oneSidedStateAt {S₀ : Type*} (A : STS S₀) (m : ℕ) : S₀ :=
  (oneSidedActive A)^[m] A.start

lemma oneSidedStateAt_eq_delta {S₀ : Type*} {A : STS S₀} (h1s : A.IsOneSided) (m : ℕ) :
    ∃ l : List Bool, A.delta l = oneSidedStateAt A m := by
  classical
  dsimp only [oneSidedStateAt, oneSidedActive]
  by_cases h1 : A.IsOneOnly
  · rw [ite_eq_left h1]
    exact ⟨List.replicate m true, by rw [h1.delta_eq_iterate, List.count_replicate_self]⟩
  · rw [ite_eq_right h1]
    have h0 : A.IsZeroOnly := h1s.resolve_left h1
    exact ⟨List.replicate m false, by rw [h0.delta_eq_iterate, List.count_replicate_self]⟩

lemma oneSidedStateAt_mem_reachable {S₀ : Type*} {A : STS S₀} (h1s : A.IsOneSided) (m : ℕ) :
    oneSidedStateAt A m ∈ A.Reachable :=
  oneSidedStateAt_eq_delta h1s m

/-- Bundled reachable state `c(m)` of a one-sided STS after `m` active steps. -/
noncomputable def oneSidedReachableAt {S₀ : Type*} {A : STS S₀} (h1s : A.IsOneSided) (m : ℕ) :
    {s : S₀ // s ∈ A.Reachable} :=
  ⟨oneSidedStateAt A m, oneSidedStateAt_mem_reachable h1s m⟩

lemma oneSidedReachableAt_add {S₀ : Type*} {A : STS S₀} (h1s : A.IsOneSided) (a b : ℕ) :
    A.addState h1s.isCommutative (oneSidedReachableAt h1s a) (oneSidedReachableAt h1s b) =
      oneSidedReachableAt h1s (a + b) := by
  classical
  by_cases h1 : A.IsOneOnly
  · have hAt : ∀ k, oneSidedReachableAt h1s k =
        ⟨A.delta (List.replicate k true), A.delta_mem_reachable _⟩ := fun k ↦ by
      apply Subtype.ext
      dsimp only [oneSidedReachableAt, oneSidedStateAt, oneSidedActive]
      rw [ite_eq_left h1, h1.delta_eq_iterate, List.count_replicate_self]
    rw [hAt a, hAt b, hAt (a + b), STS.addState_delta]
    exact Subtype.ext (by rw [← List.replicate_add])
  · have h0 : A.IsZeroOnly := h1s.resolve_left h1
    have hAt : ∀ k, oneSidedReachableAt h1s k =
        ⟨A.delta (List.replicate k false), A.delta_mem_reachable _⟩ := fun k ↦ by
      apply Subtype.ext
      dsimp only [oneSidedReachableAt, oneSidedStateAt, oneSidedActive]
      rw [ite_eq_right h1, h0.delta_eq_iterate, List.count_replicate_self]
    rw [hAt a, hAt b, hAt (a + b), STS.addState_delta]
    exact Subtype.ext (by rw [← List.replicate_add])

lemma exists_lt_oneSidedStateAt {n : ℕ} {A : STS (Fin n)} (h1s : A.IsOneSided)
    (s : {x : Fin n // x ∈ A.Reachable}) :
    ∃ r < n, oneSidedStateAt A r = s.1 := by
  classical
  have hreach : ∃ m : ℕ, oneSidedStateAt A m = s.1 := by
    obtain ⟨l, hl⟩ := s.2
    dsimp only [oneSidedStateAt, oneSidedActive]
    by_cases h1 : A.IsOneOnly
    · rw [ite_eq_left h1]; exact ⟨l.count true, by rw [← h1.delta_eq_iterate, hl]⟩
    · rw [ite_eq_right h1]; have h0 := h1s.resolve_left h1
      exact ⟨l.count false, by rw [← h0.delta_eq_iterate, hl]⟩
  let m₀ := Nat.find hreach
  have hm₀_eq : oneSidedStateAt A m₀ = s.1 := Nat.find_spec hreach
  by_cases hlt : m₀ < n
  · exact ⟨m₀, hlt, hm₀_eq⟩
  · exfalso
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ oneSidedStateAt A k.val) hcard
    wlog hij_lt : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hij_lt)
        (fun h ↦ hij.symm (Fin.ext h)))
    have hj_le : j.val ≤ m₀ := by have := j.isLt; omega
    let m₁ := i.val + (m₀ - j.val)
    have hm₁_lt : m₁ < m₀ := by omega
    have hm₁_eq : oneSidedStateAt A m₁ = s.1 := by
      have hsplit1 : m₁ = (m₀ - j.val) + i.val := by omega
      have hsplit2 : m₀ = (m₀ - j.val) + j.val := by omega
      dsimp only [oneSidedStateAt] at heq hm₀_eq ⊢
      rw [hsplit1, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← hsplit2, hm₀_eq]
    exact Nat.find_min hreach hm₁_lt hm₁_eq

/-- Canonical minimal step index `r < n` reaching `s` in a one-sided STS on `Fin n`. -/
noncomputable def oneSidedRepIndex {n : ℕ} {A : STS (Fin n)} (h1s : A.IsOneSided)
    (s : {x : Fin n // x ∈ A.Reachable}) : Fin n := by
  have hex : ∃ r : ℕ, oneSidedStateAt A r = s.1 :=
    let ⟨r, _, hr⟩ := exists_lt_oneSidedStateAt h1s s; ⟨r, hr⟩
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨r, hr_lt, hr_eq⟩ := exists_lt_oneSidedStateAt h1s s
  exact Nat.lt_of_le_of_lt (Nat.find_min' hex hr_eq) hr_lt

@[simp]
lemma oneSidedStateAt_repIndex {n : ℕ} {A : STS (Fin n)} (h1s : A.IsOneSided)
    (s : {x : Fin n // x ∈ A.Reachable}) :
    oneSidedStateAt A (oneSidedRepIndex h1s s).val = s.1 := by
  dsimp only [oneSidedRepIndex]
  exact Nat.find_spec (let ⟨r, _, hr⟩ := exists_lt_oneSidedStateAt h1s s; ⟨r, hr⟩)

@[simp]
lemma oneSidedReachableAt_repIndex {n : ℕ} {A : STS (Fin n)} (h1s : A.IsOneSided)
    (s : {x : Fin n // x ∈ A.Reachable}) :
    oneSidedReachableAt h1s (oneSidedRepIndex h1s s).val = s :=
  Subtype.ext (oneSidedStateAt_repIndex h1s s)

lemma oneSidedRepIndex_injective {n : ℕ} {A : STS (Fin n)} (h1s : A.IsOneSided) :
    Function.Injective (oneSidedRepIndex h1s) := fun s₁ s₂ heq ↦ by
  rw [← oneSidedReachableAt_repIndex h1s s₁, ← oneSidedReachableAt_repIndex h1s s₂, heq]

end OneSidedOrbit

section OneSidedJoin

/-- Canonical `Fin`-indexing equivalence of a finite constraint subset `F' : Finset I`. -/
noncomputable def finsetFinEquiv {I : Type*} (F' : Finset I) : Fin F'.card ≃ F' :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe F')).symm

/-- Sparse `d`-dimensional child tensor `A_t[m]` placing `tab s` at the unique minimal step-index
tuple `m i = oneSidedRepIndex (s i)` and `0` elsewhere. -/
noncomputable def oneSidedChildTensor {I : Type*} {numStates : I → ℕ}
    {A : ∀ c : I, STS (Fin (numStates c))} (h1s : ∀ c : I, (A c).IsOneSided) {F' : Finset I}
    (e : Fin F'.card ≃ F') (tab : StateTuple A F' → ℕ)
    (m : ∀ i : Fin F'.card, Fin (numStates (e i).1)) : ℂ := by
  classical
  exact ∑ s : StateTuple A F',
    if (∀ i : Fin F'.card, m i = oneSidedRepIndex (h1s (e i).1) (s (e i))) then (tab s : ℂ) else 0

/-- Exact recovery of the join-node convolution over `StateTuple` from `tensorConv` of
`oneSidedChildTensor`s. -/
theorem sum_tensorConv_oneSidedChildTensor {I : Type*} {numStates : I → ℕ}
    {A : ∀ c : I, STS (Fin (numStates c))} (h1s : ∀ c : I, (A c).IsOneSided)
    {F' : Finset I} (e : Fin F'.card ≃ F')
    (tab₁ tab₂ : StateTuple A F' → ℕ) (sbar : StateTuple A F') :
    let hcomm : ∀ c : I, (A c).IsCommutative := fun c ↦ (h1s c).isCommutative
    (∑ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
      if (∀ i : Fin F'.card, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
        tensorConv (oneSidedChildTensor h1s e tab₁) (oneSidedChildTensor h1s e tab₂) n
      else 0) =
    ((∑ p ∈ joinPairs hcomm Finset.Subset.rfl Finset.Subset.rfl sbar,
      tab₁ p.1 * tab₂ p.2 : ℕ) : ℂ) := by
  classical
  intro hcomm
  let repTuple (s : StateTuple A F') : ∀ i : Fin F'.card, Fin (numStates (e i).1) :=
    fun i ↦ oneSidedRepIndex (h1s (e i).1) (s (e i))
  have hrep_inj : Function.Injective repTuple := fun s₁ s₂ heq ↦ funext fun c ↦ by
    obtain ⟨i, rfl⟩ := e.surjective c
    exact oneSidedRepIndex_injective (h1s (e i).1) (congr_fun heq i)
  have htensor_val : ∀ (tab : StateTuple A F' → ℕ) (s : StateTuple A F'),
      oneSidedChildTensor h1s e tab (repTuple s) = (tab s : ℂ) := fun tab s ↦ by
    dsimp only [oneSidedChildTensor]
    have hcond : ∀ s' : StateTuple A F',
        (∀ i : Fin F'.card, repTuple s i = oneSidedRepIndex (h1s (e i).1) (s' (e i))) ↔ s' = s :=
      fun s' ↦ ⟨fun h ↦ hrep_inj (funext fun i ↦ (h i).symm), fun h ↦ h ▸ fun _ ↦ rfl⟩
    simp_rw [hcond]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)]
  have htensor_zero : ∀ (tab : StateTuple A F' → ℕ)
      (m : ∀ i : Fin F'.card, Fin (numStates (e i).1)),
      (¬ ∃ s, m = repTuple s) → oneSidedChildTensor h1s e tab m = 0 := fun tab m hnot ↦ by
    dsimp only [oneSidedChildTensor]
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun hm ↦ hnot ⟨s, funext hm⟩
  have hconv_sum : ∀ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
      tensorConv (oneSidedChildTensor h1s e tab₁) (oneSidedChildTensor h1s e tab₂) n =
        ∑ s₁ : StateTuple A F', ∑ s₂ : StateTuple A F',
          if (∀ i, (repTuple s₁ i).val + (repTuple s₂ i).val = (n i).val) then
            (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ)
          else 0 := by
    intro n
    rw [tensorConv_apply]
    have h1 : ∀ a : (∀ i : Fin F'.card, Fin (numStates (e i).1)),
        (∑ b : (∀ i : Fin F'.card, Fin (numStates (e i).1)),
          if (∀ i, (a i).val + (b i).val = (n i).val) then
            oneSidedChildTensor h1s e tab₁ a * oneSidedChildTensor h1s e tab₂ b else 0) =
        ∑ s₂ : StateTuple A F',
          if (∀ i, (a i).val + (repTuple s₂ i).val = (n i).val) then
            oneSidedChildTensor h1s e tab₁ a * (tab₂ s₂ : ℂ) else 0 := by
      intro a
      rw [← Fintype.sum_subset (s := Finset.univ.image repTuple) (fun b hb ↦ by
        by_contra hmem
        have hz := htensor_zero tab₂ b fun ⟨s₂, hs₂⟩ ↦
          hmem (Finset.mem_image.mpr ⟨s₂, Finset.mem_univ _, hs₂.symm⟩)
        apply hb; rw [hz, mul_zero, ite_self])]
      rw [Finset.sum_image fun _ _ _ _ h ↦ hrep_inj h]
      exact Finset.sum_congr rfl fun s₂ _ ↦ by rw [htensor_val]
    simp_rw [h1]
    rw [← Fintype.sum_subset (s := Finset.univ.image repTuple) (fun a ha ↦ by
      by_contra hmem
      have hz := htensor_zero tab₁ a fun ⟨s₁, hs₁⟩ ↦
        hmem (Finset.mem_image.mpr ⟨s₁, Finset.mem_univ _, hs₁.symm⟩)
      apply ha; simp_rw [hz, zero_mul, ite_self, Finset.sum_const_zero])]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hrep_inj h]
    exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by rw [htensor_val]
  have hpush_ite : ∀ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
      (if (∀ i : Fin F'.card, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
        tensorConv (oneSidedChildTensor h1s e tab₁) (oneSidedChildTensor h1s e tab₂) n
      else 0) =
      ∑ s₁ : StateTuple A F', ∑ s₂ : StateTuple A F',
        if (∀ i, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
          if (∀ i, (repTuple s₁ i).val + (repTuple s₂ i).val = (n i).val) then
            (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ)
          else 0
        else 0 := fun n ↦ by
    rw [hconv_sum n]
    split_ifs <;> simp
  simp_rw [hpush_ite]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext s₁
    rw [Finset.sum_comm]
  have hinner : ∀ (s₁ s₂ : StateTuple A F'),
      (∑ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
        if (∀ i, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
          if (∀ i, (repTuple s₁ i).val + (repTuple s₂ i).val = (n i).val) then
            (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ)
          else 0
        else 0) =
      if addTuple hcomm s₁ s₂ = sbar then (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ) else 0 := by
    intro s₁ s₂
    let n₀ : ∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1) :=
      fun i ↦ ⟨(repTuple s₁ i).val + (repTuple s₂ i).val,
        Nat.add_lt_add (repTuple s₁ i).isLt (repTuple s₂ i).isLt⟩
    have hn_uniq : ∀ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
        (∀ i, (repTuple s₁ i).val + (repTuple s₂ i).val = (n i).val) ↔ n = n₀ := fun n ↦
      ⟨fun h ↦ funext fun i ↦ Fin.ext (h i).symm, fun h i ↦ by rw [h]⟩
    have hcollapse : ∀ n : (∀ i : Fin F'.card, Fin (numStates (e i).1 + numStates (e i).1)),
        (if (∀ i, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
          if (∀ i, (repTuple s₁ i).val + (repTuple s₂ i).val = (n i).val) then
            (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ)
          else 0
        else 0) =
        if n = n₀ then
          if (∀ i, oneSidedReachableAt (h1s (e i).1) (n₀ i).val = sbar (e i)) then
            (tab₁ s₁ : ℂ) * (tab₂ s₂ : ℂ)
          else 0
        else 0 := by
      intro n; simp_rw [hn_uniq n]
      by_cases hn : n = n₀
      · subst hn; split_ifs <;> rfl
      · simp [hn]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ n₀)]
    have hiff : (∀ i, oneSidedReachableAt (h1s (e i).1) (n₀ i).val = sbar (e i)) ↔
        addTuple hcomm s₁ s₂ = sbar := by
      constructor
      · intro h; funext c
        obtain ⟨i, rfl⟩ := e.surjective c
        rw [addTuple_apply, ← oneSidedReachableAt_repIndex (h1s (e i).1) (s₁ (e i)),
          ← oneSidedReachableAt_repIndex (h1s (e i).1) (s₂ (e i)),
          oneSidedReachableAt_add]
        exact h i
      · intro h i
        rw [← h, addTuple_apply, ← oneSidedReachableAt_repIndex (h1s (e i).1) (s₁ (e i)),
          ← oneSidedReachableAt_repIndex (h1s (e i).1) (s₂ (e i)),
          oneSidedReachableAt_add]
    simp_rw [hiff]
  simp_rw [hinner]
  push_cast
  have hjp : joinPairs hcomm Finset.Subset.rfl Finset.Subset.rfl sbar =
      (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ addTuple hcomm p.1 p.2 = sbar) := by
    ext p
    rw [mem_joinPairs_iff, Finset.mem_filter]
    have h1 : recastTuple Finset.Subset.rfl p.1 = p.1 := funext fun _ ↦ recastTuple_apply ..
    have h2 : recastTuple Finset.Subset.rfl p.2 = p.2 := funext fun _ ↦ recastTuple_apply ..
    rw [h1, h2]
    simp
  rw [hjp, Finset.sum_filter, ← Finset.sum_product']

section JoinEval

variable {V I J : Type*} [Fintype V] [Fintype I]

/-- Accelerated join-node evaluator for one-sided CSTSs using zero-padded multidimensional
`fftMulti` and `invFftMulti`. -/
noncomputable def oneSidedJoinEval {numStates : I → ℕ} {A : ∀ c : I, STS (Fin (numStates c))}
    (h1s : ∀ c : I, (A c).IsOneSided) [∀ c, NeZero (numStates c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J} {hT : T.IsTree}
    (t t₁ t₂ : J) (_ : t₁ ≠ t₂) (_ : ∀ c, hT.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂)
    (tab₁ : (bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ)
    (tab₂ : (bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ := by
  classical
  let F' := bagCons X t
  let e : Fin F'.card ≃ F' := finsetFinEquiv F'
  let M : Fin F'.card → ℕ := fun i ↦ numStates (e i).1
  let N : Fin F'.card → ℕ := fun i ↦ M i + M i
  let _ : ∀ i, NeZero (N i) := fun i ↦
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne (M i))) _)⟩
  let hC₁ : bagCons X t₁ ⊆ F' := fun _ hm ↦ mem_bagCons_iff.mpr (hX₁.symm ▸ mem_bagCons_iff.mp hm)
  let hC₂ : bagCons X t₂ ⊆ F' := fun _ hm ↦ mem_bagCons_iff.mpr (hX₂.symm ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let A_t := oneSidedChildTensor h1s e (fun s ↦ tab₁ α₁ (recastTuple hC₁ s))
  let B_t := oneSidedChildTensor h1s e (fun s ↦ tab₂ α₂ (recastTuple hC₂ s))
  let convHat := invFftMulti (N := N)
    (fun k ↦ fftMulti (N := N) (zeroPad N A_t) k * fftMulti (N := N) (zeroPad N B_t) k)
  let valC : ℂ :=
    ∑ n : (∀ i : Fin F'.card, Fin (M i + M i)),
      if (∀ i : Fin F'.card, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
        convHat (fun i ↦ ((n i).val : ZMod (N i)))
      else 0
  exact ⌊valC.re⌋₊

lemma oneSidedJoinEval_eq_bruteForce {numStates : I → ℕ} {A : ∀ c : I, STS (Fin (numStates c))}
    (h1s : ∀ c : I, (A c).IsOneSided) [∀ c, NeZero (numStates c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J} {hT : T.IsTree}
    (t t₁ t₂ : J) (hne : t₁ ≠ t₂) (hc : ∀ c, hT.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂)
    (tab₁ : (bagVars X t₁ → Bool) → StateTuple A (bagCons X t₁) → ℕ)
    (tab₂ : (bagVars X t₂ → Bool) → StateTuple A (bagCons X t₂) → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    oneSidedJoinEval h1s t t₁ t₂ hne hc hX₁ hX₂ tab₁ tab₂ α sbar =
      bruteForceJoinEval A (fun c ↦ (h1s c).isCommutative) t t₁ t₂ hne hc hX₁ hX₂ tab₁ tab₂
        α sbar := by
  classical
  dsimp only [oneSidedJoinEval]
  let F' := bagCons X t
  let e : Fin F'.card ≃ F' := finsetFinEquiv F'
  let M : Fin F'.card → ℕ := fun i ↦ numStates (e i).1
  let N : Fin F'.card → ℕ := fun i ↦ M i + M i
  let _ : ∀ i, NeZero (N i) := fun i ↦
    ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne (M i))) _)⟩
  let hC₁' : bagCons X t₁ ⊆ F' := fun _ hm ↦ mem_bagCons_iff.mpr (hX₁.symm ▸ mem_bagCons_iff.mp hm)
  let hC₂' : bagCons X t₂ ⊆ F' := fun _ hm ↦ mem_bagCons_iff.mpr (hX₂.symm ▸ mem_bagCons_iff.mp hm)
  let hC₁ : F' ⊆ bagCons X t₁ := fun _ hm ↦ mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
  let hC₂ : F' ⊆ bagCons X t₂ := fun _ hm ↦ mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let A_t := oneSidedChildTensor h1s e (fun s ↦ tab₁ α₁ (recastTuple hC₁' s))
  let B_t := oneSidedChildTensor h1s e (fun s ↦ tab₂ α₂ (recastTuple hC₂' s))
  have hsum_eq :
      (∑ n : (∀ i : Fin F'.card, Fin (M i + M i)),
        if (∀ i : Fin F'.card, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
          invFftMulti (N := N)
            (fun k ↦ fftMulti (N := N) (zeroPad N A_t) k * fftMulti (N := N) (zeroPad N B_t) k)
            (fun i ↦ ((n i).val : ZMod (N i)))
        else 0) =
      (∑ n : (∀ i : Fin F'.card, Fin (M i + M i)),
        if (∀ i : Fin F'.card, oneSidedReachableAt (h1s (e i).1) (n i).val = sbar (e i)) then
          tensorConv A_t B_t n
        else 0) :=
    Finset.sum_congr rfl fun n _ ↦ by
      split_ifs
      · exact ((tensorConv_fft_theorem (fun _ ↦ rfl) A_t B_t).1 n).symm
      · rfl
  rw [hsum_eq, sum_tensorConv_oneSidedChildTensor h1s e]
  have hcast_re : (((∑ p ∈ joinPairs (fun c ↦ (h1s c).isCommutative) Finset.Subset.rfl
      Finset.Subset.rfl sbar,
      tab₁ α₁ (recastTuple hC₁' p.1) * tab₂ α₂ (recastTuple hC₂' p.2) : ℕ) : ℂ)).re =
      ((∑ p ∈ joinPairs (fun c ↦ (h1s c).isCommutative) Finset.Subset.rfl
        Finset.Subset.rfl sbar,
        tab₁ α₁ (recastTuple hC₁' p.1) * tab₂ α₂ (recastTuple hC₂' p.2) : ℕ) : ℝ) :=
    Complex.natCast_re _
  rw [hcast_re, Nat.floor_natCast]
  dsimp only [bruteForceJoinEval]
  refine Finset.sum_bij (fun p _ ↦ (recastTuple hC₁' p.1, recastTuple hC₂' p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_joinPairs_iff] at hp ⊢
    rw [← hp]
    congr 1 <;> funext c <;> simp [recastTuple_apply]
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    refine Prod.ext (funext fun c ↦ ?_) (funext fun c ↦ ?_)
    · have := congr_fun h1 ⟨c.1, hC₁ c.2⟩; simpa [recastTuple_apply] using this
    · have := congr_fun h2 ⟨c.1, hC₂ c.2⟩; simpa [recastTuple_apply] using this
  · intro q hq
    rw [mem_joinPairs_iff] at hq
    refine ⟨(recastTuple hC₁ q.1, recastTuple hC₂ q.2), ?_, ?_⟩
    · rw [mem_joinPairs_iff]
      rw [← hq]
      congr 1 <;> funext c <;> simp [recastTuple_apply]
    · exact Prod.ext (funext fun _ ↦ by simp [recastTuple_apply])
        (funext fun _ ↦ by simp [recastTuple_apply])
  · intro _ _; rfl

/-- Elementary unit-cost operation count at node `t` in `oneSidedDPTable`:
`nonJoinNodeOps` on leaf/introduce/forget nodes, and for join nodes `2^|b_V(t)|` invocations of
`tensorConvFftOps` plus `∏ (2 * numStates c)` accumulation additions per `α`. -/
noncomputable def oneSidedNodeOps {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (numStates : I → ℕ) (A : ∀ c : I, STS (Fin (numStates c))) (X : J → Set (V ⊕ I))
    (t : J) : ℕ := by
  classical
  exact if IsJoinNode hT r X t then
    let F' := bagCons X t
    let e := finsetFinEquiv F'
    let M : Fin F'.card → ℕ := fun i ↦ numStates (e i).1
    2 ^ (bagVars X t).card * (tensorConvFftOps M M + ∏ i : Fin F'.card, (M i + M i))
  else nonJoinNodeOps hT r A X t

/-- Total elementary operations across all nodes `t : J` in `oneSidedDPTable`. -/
noncomputable def oneSidedTotalOps [Fintype J] {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (numStates : I → ℕ) (A : ∀ c : I, STS (Fin (numStates c))) (X : J → Set (V ⊕ I)) : ℕ :=
  ∑ t : J, oneSidedNodeOps hT r numStates A X t

lemma oneSidedNodeOps_le {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (numStates : I → ℕ) [∀ c, NeZero (numStates c)] (A : ∀ c : I, STS (Fin (numStates c)))
    {w B : ℕ} (hw : ∀ c : I, numStates c ≤ w) (hw2 : 2 ≤ w)
    (X : J → Set (V ⊕ I)) (hB : ∀ s : J, (X s).Finite ∧ (X s).ncard ≤ B) (t : J) :
    oneSidedNodeOps hT r numStates A X t ≤
      57 * (2 * w) ^ B * (B + 1) * (Nat.clog 2 (4 * w) + 1) := by
  classical
  have hw1 : 1 ≤ 2 * w := by omega
  have hlog1 : 1 ≤ Nat.clog 2 (4 * w) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  dsimp only [oneSidedNodeOps]
  split_ifs
  · set F' := bagCons X t
    set e := finsetFinEquiv F'
    let M : Fin F'.card → ℕ := fun i ↦ numStates (e i).1
    let N : Fin F'.card → ℕ := fun i ↦ M i + M i
    let _ : ∀ i, NeZero (N i) := fun i ↦
      ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne (M i))) _)⟩
    have hN_le : ∀ i, N i ≤ 2 * w := fun i ↦ by have := hw (e i).1; dsimp [N, M]; omega
    have hprod_le : (∏ i : Fin F'.card, N i) ≤ (2 * w) ^ F'.card := by
      calc
        (∏ i : Fin F'.card, N i) ≤ ∏ _i : Fin F'.card, (2 * w) :=
          Finset.prod_le_prod fun i _ ↦ hN_le i
        _ = (2 * w) ^ F'.card := by simp
    have hsum_bag : (bagVars X t).card + F'.card ≤ B :=
      (card_bagVars_add_bagCons_le X t (hB t).1).trans (hB t).2
    have hF_le : F'.card ≤ B := le_trans (Nat.le_add_left _ _) hsum_bag
    have hclog_sum : (∑ i : Fin F'.card, (Nat.clog 2 (2 * N i) + 1)) ≤
        B * (Nat.clog 2 (4 * w) + 1) := by
      calc
        (∑ i : Fin F'.card, (Nat.clog 2 (2 * N i) + 1))
          ≤ ∑ _i : Fin F'.card, (Nat.clog 2 (4 * w) + 1) := by
            refine Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right ?_ 1
            exact Nat.clog_mono_right 2 (by have := hN_le i; omega)
        _ = F'.card * (Nat.clog 2 (4 * w) + 1) := by simp
        _ ≤ B * (Nat.clog 2 (4 * w) + 1) := Nat.mul_le_mul_right _ hF_le
    have hfft_ops : tensorConvFftOps M M ≤
        54 * (∏ i, N i) * ∑ i, (Nat.clog 2 (2 * N i) + 1) + 2 * (∏ i, N i) :=
      (tensorConv_fft_theorem (N := N) (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ 0)).2
    have htot_inner : tensorConvFftOps M M + (∏ i, N i) ≤
        57 * (2 * w) ^ F'.card * (B + 1) * (Nat.clog 2 (4 * w) + 1) := by
      have hp1 : 3 * (∏ i, N i) ≤ 3 * (2 * w) ^ F'.card * (Nat.clog 2 (4 * w) + 1) := by
        calc
          3 * (∏ i, N i) ≤ 3 * (2 * w) ^ F'.card * 1 := by
            rw [mul_one]; exact Nat.mul_le_mul_left 3 hprod_le
          _ ≤ 3 * (2 * w) ^ F'.card * (Nat.clog 2 (4 * w) + 1) :=
            Nat.mul_le_mul_left _ hlog1
      have hp2 : 54 * (∏ i, N i) * (∑ i, (Nat.clog 2 (2 * N i) + 1)) ≤
          54 * (2 * w) ^ F'.card * B * (Nat.clog 2 (4 * w) + 1) := by
        calc
          54 * (∏ i, N i) * (∑ i, (Nat.clog 2 (2 * N i) + 1))
            ≤ 54 * (2 * w) ^ F'.card * (B * (Nat.clog 2 (4 * w) + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 54 hprod_le) hclog_sum
          _ = 54 * (2 * w) ^ F'.card * B * (Nat.clog 2 (4 * w) + 1) := by ring
      calc
        tensorConvFftOps M M + (∏ i, N i)
          ≤ 54 * (∏ i, N i) * (∑ i, (Nat.clog 2 (2 * N i) + 1)) + 3 * (∏ i, N i) := by omega
        _ ≤ 54 * (2 * w) ^ F'.card * B * (Nat.clog 2 (4 * w) + 1) +
            3 * (2 * w) ^ F'.card * (Nat.clog 2 (4 * w) + 1) := Nat.add_le_add hp2 hp1
        _ ≤ 57 * (2 * w) ^ F'.card * B * (Nat.clog 2 (4 * w) + 1) +
            57 * (2 * w) ^ F'.card * 1 * (Nat.clog 2 (4 * w) + 1) := by
            refine Nat.add_le_add ?_ ?_
            · gcongr; decide
            · rw [mul_one]; gcongr; decide
        _ = 57 * (2 * w) ^ F'.card * (B + 1) * (Nat.clog 2 (4 * w) + 1) := by ring
    have hpow_combine : 2 ^ (bagVars X t).card * (2 * w) ^ F'.card ≤ (2 * w) ^ B := by
      have h2le : 2 ≤ 2 * w := by omega
      calc
        2 ^ (bagVars X t).card * (2 * w) ^ F'.card
          ≤ (2 * w) ^ (bagVars X t).card * (2 * w) ^ F'.card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2le _)
        _ = (2 * w) ^ ((bagVars X t).card + F'.card) := (pow_add (2 * w) _ _).symm
        _ ≤ (2 * w) ^ B := Nat.pow_le_pow_right hw1 hsum_bag
    calc
      2 ^ (bagVars X t).card * (tensorConvFftOps M M + ∏ i, N i)
        ≤ 2 ^ (bagVars X t).card *
            (57 * (2 * w) ^ F'.card * (B + 1) * (Nat.clog 2 (4 * w) + 1)) :=
          Nat.mul_le_mul_left _ htot_inner
      _ = 57 * (2 ^ (bagVars X t).card * (2 * w) ^ F'.card) *
            (B + 1) * (Nat.clog 2 (4 * w) + 1) := by ring
      _ ≤ 57 * (2 * w) ^ B * (B + 1) * (Nat.clog 2 (4 * w) + 1) := by gcongr
  · have hw_card : ∀ c : I, Nat.card (Fin (numStates c)) ≤ w := fun c ↦ by
      simpa [Nat.card_fin] using hw c
    have hnj := nonJoinNodeOps_le hT r A hw_card hw2 X hB t
    have hw_le_2w : w ^ B ≤ (2 * w) ^ B := Nat.pow_le_pow_left (by omega) B
    calc
      nonJoinNodeOps hT r A X t ≤ 3 * w ^ B := hnj
      _ ≤ 57 * (2 * w) ^ B * 1 * 1 := by rw [mul_one, mul_one]; gcongr; decide
      _ ≤ 57 * (2 * w) ^ B * (B + 1) * (Nat.clog 2 (4 * w) + 1) := by
          gcongr; exact Nat.succ_pos B

end JoinEval

section MainOneSided

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Accelerated bottom-up DP algorithm for one-sided CSTSs (`theorem:one-sided`). -/
noncomputable def oneSidedDPTable (F : ConstraintSystem V I) {numStates : I → ℕ}
    {A : ∀ c : I, STS (Fin (numStates c))} (h1s : ∀ c : I, (A c).IsOneSided)
    [∀ c, NeZero (numStates c)] (φ : I → V → Bool)
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ :=
  computeDPTableWithJoin F A φ (fun c ↦ (h1s c).isCommutative) hNice
    (oneSidedJoinEval h1s (hT := hNice.isTree)) t α sbar

/-- Exactness of `oneSidedDPTable`: it computes `dpCount` at every node `t`. -/
theorem oneSidedDPTable_eq_dpCount (F : ConstraintSystem V I) {numStates : I → ℕ}
    {A : ∀ c : I, STS (Fin (numStates c))} (h1s : ∀ c : I, (A c).IsOneSided)
    [∀ c, NeZero (numStates c)] (φ : I → V → Bool)
    [Finite J] {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (t : J) (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    oneSidedDPTable F h1s φ hNice t α sbar = dpCount F A φ hNice.isTree r X t α sbar := by
  refine computeDPTableWithJoin_eq_dpCount F A φ (fun c ↦ (h1s c).isCommutative) hNice
    (oneSidedJoinEval h1s (hT := hNice.isTree)) (fun t₀ t₁ t₂ hne hc hX₁ hX₂ α₀ sbar₀ ↦ ?_)
    t α sbar
  rw [oneSidedJoinEval_eq_bruteForce]
  exact (dpCount_join F A φ (fun c ↦ (h1s c).isCommutative) hNice.isTreeDecomposition
    hne hc hX₁ hX₂ α₀ sbar₀).symm

/-- **Theorem `theorem:one-sided`**: given a constraint system `F` of one-sided constraints of
maximal state size `w ≥ 2` and a nice width-`≤ k` tree decomposition `(T, X, r)` of
`F.incidenceGraph` on `J`, `oneSidedDPTable` computes `F.modelCount` in at most
`57 * (2 * w) ^ (k + 1) * (k + 2) * (Nat.clog 2 (4 * w) + 1) * Fintype.card J` elementary
operations (`O((2w)^k * k * log w * |J|)` for fixed `w ≥ 2`). -/
theorem one_sided_model_counting [Fintype J]
    (F : ConstraintSystem V I) (numStates : I → ℕ) [∀ c, NeZero (numStates c)]
    (A : ∀ c : I, STS (Fin (numStates c))) (h1s : ∀ c : I, (A c).IsOneSided)
    (φ : I → V → Bool)
    (hdesc : ∀ c : I, ∀ α : V → Bool,
      F.eval c α = true ↔ (A c).deltaPartial (F.scope c) (φ c) α (F.scope c) ∈ (A c).accepting)
    {w k : ℕ} (hw : ∀ c : I, numStates c ≤ w) (hw2 : 2 ≤ w)
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph T X r)
    (hWidth : F.incidenceGraph.IsTreeDecompositionOfWidthLe T X k)
    (α₀ : bagVars X r → Bool) (sbar₀ : StateTuple A (bagCons X r)) :
    oneSidedDPTable F h1s φ hNice r α₀ sbar₀ = F.modelCount ∧
      oneSidedTotalOps hNice.isTree r numStates A X ≤
        57 * (2 * w) ^ (k + 1) * (k + 2) * (Nat.clog 2 (4 * w) + 1) * Fintype.card J := by
  refine ⟨?_, ?_⟩
  · rw [oneSidedDPTable_eq_dpCount]
    exact dpCount_root_eq_modelCount F A φ hdesc hNice.isTreeDecomposition
      hNice.bag_root_eq_empty α₀ sbar₀
  · calc
      oneSidedTotalOps hNice.isTree r numStates A X
        = ∑ t : J, oneSidedNodeOps hNice.isTree r numStates A X t := by rfl
      _ ≤ ∑ _t : J, (57 * (2 * w) ^ (k + 1) * (k + 2) * (Nat.clog 2 (4 * w) + 1)) :=
          Finset.sum_le_sum fun t _ ↦
            oneSidedNodeOps_le hNice.isTree r numStates A hw hw2 X hWidth.2 t
      _ = 57 * (2 * w) ^ (k + 1) * (k + 2) * (Nat.clog 2 (4 * w) + 1) * Fintype.card J := by
          simp [mul_comm]

end MainOneSided
end OneSidedJoin
end OneSidedModelCounting

end Papers.arxiv_2502_00434
