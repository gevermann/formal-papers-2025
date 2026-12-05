module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16799.NonSimultaneousMax
public import Papers.arxiv_2511_16799.SpecificSim

import all Papers.arxiv_2511_16799.Bifurcatization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Ring

/-!
# Maximally Probable At-Most-$r$-Furcating Topologies (Simultaneous)

This module formalizes Section 3.2.3 and the accompanying Discussion of Dickey and Rosenberg
(`arXiv:2511.16799v1`), proving that bifurcatization strictly increases the number of
tie-permitting (simultaneous) labeled histories (Lemma 12), establishing the sharp repaired
reduction to strictly bifurcating trees together with the `(n = 3, r ≥ 3)` corolla counterexample
(Theorem 13), proving that Conjecture 14(ii) implies Conjecture 14(i) and the Discussion
Corollary, and verifying Figure 4 along with its infinite `(2^k - 3, k)` (`k ≥ 4`) non-uniqueness
family.

## Main declarations

- `posetTopHeight`, `exists_strictMono_surjective_of_card_le_of_chain_lt`: general finite strict
  poset surjection lemma onto `Fin m`.
- `strictBifurcatizationTieInj`, `eventHistoriesCount_lt_of_strictBifurcatizationPosetData`,
  `numTiePermittingHistories_lt_of_isStrictBifurcatizationStep`,
  `numTiePermittingHistories_lt_of_transGen_isStrictBifurcatizationStep`: Lemma 12.
- `graftCherryLeft`, `exists_strictlyBifurcating_sim_maximizer`,
  `isStrictlyBifurcating_of_sim_maximizer`, `corolla_three_sim_erratum_counterexample`:
  cherry-grafting monotonicity, sharp repaired Theorem 13, and erratum.
- `simultaneousBifurcatingMaxEventConjecture_imp_total`,
  `numTiePermittingHistories_le_hammersleyTree_of_conjecture`: Conjecture 14 implication and
  Discussion Corollary.
- `nonUniqueFamilyHG`, `nonUniqueFamilyAlt`, `nonUniqueFamily_spec`, `fig4_spec`: Figure 4 and
  infinite non-uniqueness family `(2^k - 3, k)`.

## Source correspondence

Corresponds to Section 3.2.3 and Section 4 (Discussion) of Emily H. Dickey and Noah A. Rosenberg,
*Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 419–482, Figure 4
`fig4opt_thirteen_leaf_level.eps`). All results rely solely on standard Lean axioms.

## Formalization Notes

Theorem 13 (`\label{thm:sim_max_bi}`, `mainForArxiv.tex`, lines 433–436) asserts that for all
$r \ge 2$ and $n \ge 1$, every at-most-$r$-furcating tree maximizing the total number of
tie-permitting labeled histories is strictly bifurcating. For $n = 3$ and $r \ge 3$, the
3-leaf corolla `ReducedPlanarTree.corolla 1` also attains the maximum
`1 = N_sim(hammersleyTree 3)` while failing to be strictly bifurcating. The theorem holds
sharply under `r = 2 ∨ n ≠ 3`, and a strictly bifurcating maximizer exists for all
`2 ≤ r` and `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Finite Strict-Poset Surjection Lemma -/

private lemma filter_lt_card_lt {Q : Type*} [Fintype Q]
    (lt : Q → Q → Prop) [DecidableRel lt] [IsStrictOrder Q lt] {x y : Q} (hxy : lt x y) :
    (Finset.univ.filter (lt y)).card < (Finset.univ.filter (lt x)).card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact trans_of lt hxy hz
  · have hy : y ∈ Finset.univ.filter (lt x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rw [← heq] at hy
    exact irrefl_of lt y (Finset.mem_filter.mp hy).2

private noncomputable def posetTopHeightAux {Q : Type*} [Fintype Q]
    (lt : Q → Q → Prop) [DecidableRel lt] [IsStrictOrder Q lt] (q : Q) : ℕ :=
  Finset.univ.sup fun y ↦ if h : lt q y then posetTopHeightAux lt y + 1 else 0
termination_by (Finset.univ.filter (lt q)).card
decreasing_by exact filter_lt_card_lt lt h

/-- Maximum number of strict edges in a chain `q = x₀ < x₁ < ⋯ < xₖ` above `q` in a finite
strict order `(Q, lt)`. -/
noncomputable def posetTopHeight {Q : Type*} [Fintype Q]
    (lt : Q → Q → Prop) [IsStrictOrder Q lt] (q : Q) : ℕ :=
  @posetTopHeightAux Q _ lt (Classical.decRel lt) _ q

private lemma posetTopHeightAux_add_one_le_of_lt {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [DecidableRel lt] [IsStrictOrder Q lt] {x y : Q} (hxy : lt x y) :
    posetTopHeightAux lt y + 1 ≤ posetTopHeightAux lt x := by
  conv_rhs => rw [posetTopHeightAux]
  have hle := Finset.le_sup
    (f := fun z ↦ if h : lt x z then posetTopHeightAux lt z + 1 else 0) (Finset.mem_univ y)
  simp only [hxy, ↓reduceDIte] at hle
  exact hle

private lemma posetTopHeight_add_one_le_of_lt {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [IsStrictOrder Q lt] {x y : Q} (hxy : lt x y) :
    posetTopHeight lt y + 1 ≤ posetTopHeight lt x :=
  @posetTopHeightAux_add_one_le_of_lt Q _ lt (Classical.decRel lt) _ x y hxy

private lemma exists_lt_posetTopHeightAux_eq {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [DecidableRel lt] [IsStrictOrder Q lt] {x : Q}
    (hx : 0 < posetTopHeightAux lt x) :
    ∃ y : Q, lt x y ∧ posetTopHeightAux lt y = posetTopHeightAux lt x - 1 := by
  have hne : (Finset.univ : Finset Q).Nonempty := ⟨x, Finset.mem_univ x⟩
  rw [posetTopHeightAux] at hx ⊢
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Q) hne
    (fun z ↦ if h : lt x z then posetTopHeightAux lt z + 1 else 0)
  by_cases hxy : lt x y
  · refine ⟨y, hxy, ?_⟩
    rw [hy]; simp only [hxy, ↓reduceDIte]; omega
  · rw [hy] at hx; simp only [hxy, ↓reduceDIte] at hx; omega

private lemma exists_lt_posetTopHeight_eq {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [IsStrictOrder Q lt] {x : Q} (hx : 0 < posetTopHeight lt x) :
    ∃ y : Q, lt x y ∧ posetTopHeight lt y = posetTopHeight lt x - 1 :=
  @exists_lt_posetTopHeightAux_eq Q _ lt (Classical.decRel lt) _ x hx

private lemma exists_chain_step_posetTopHeight {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [IsStrictOrder Q lt] :
    ∀ {j : ℕ} {x : Q}, 0 < j → j ≤ posetTopHeight lt x →
      ∃ y : Q, lt x y ∧ posetTopHeight lt y = posetTopHeight lt x - j
  | 0, _, hj, _ => by omega
  | 1, x, _, hx => exists_lt_posetTopHeight_eq (lt := lt) (by omega : 0 < posetTopHeight lt x)
  | j + 2, x, _, hx => by
    obtain ⟨y₁, hxy₁, hy₁⟩ :=
      exists_chain_step_posetTopHeight (lt := lt) (j := j + 1) (x := x) (by omega) (by omega)
    obtain ⟨y₂, hy₁₂, hy₂⟩ :=
      exists_lt_posetTopHeight_eq (lt := lt) (by omega : 0 < posetTopHeight lt y₁)
    exact ⟨y₂, trans_of lt hxy₁ hy₁₂, by omega⟩

private lemma posetTopHeight_add_le_of_strictMono {Q : Type*} [Fintype Q]
    {lt : Q → Q → Prop} [IsStrictOrder Q lt] (score : Q → ℕ) {N : ℕ}
    (hbnd : ∀ q : Q, score q ≤ N) (hmono : ∀ x y : Q, lt x y → score x < score y) :
    ∀ q : Q, posetTopHeight lt q + score q ≤ N := by
  classical
  have hind : ∀ (n : ℕ) (q : Q), (Finset.univ.filter (lt q)).card = n →
      posetTopHeight lt q + score q ≤ N := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hcard
      rcases Nat.eq_zero_or_pos (posetTopHeight lt q) with h0 | hpos
      · rw [h0, zero_add]; exact hbnd q
      · obtain ⟨y, hqy, hy⟩ := exists_lt_posetTopHeight_eq hpos
        have ihy := ih _ (hcard ▸ filter_lt_card_lt lt hqy) y rfl
        have hsc := hmono q y hqy
        omega
  exact fun q ↦ hind _ q rfl

/-- Any finite strict order `(Q, lt)` with `m ≤ Fintype.card Q` and every strict chain above each
element having length `< m` admits a strictly monotone surjection `Q → Fin m`. -/
theorem exists_strictMono_surjective_of_card_le_of_chain_lt {Q : Type*} [Fintype Q]
    (lt : Q → Q → Prop) [IsStrictOrder Q lt] {m : ℕ}
    (hm_card : m ≤ Fintype.card Q) (hchain : ∀ q : Q, posetTopHeight lt q < m) :
    ∃ g : Q → Fin m, Function.Surjective g ∧ ∀ q₁ q₂ : Q, lt q₁ q₂ → g q₁ < g q₂ := by
  classical
  let leQ (a b : Q) : Prop := a = b ∨ lt a b
  have instPO : IsPartialOrder Q leQ :=
    { refl := fun _ ↦ Or.inl rfl
      trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
        exacts [Or.inl rfl, Or.inr hbc, Or.inr hab, Or.inr (trans_of lt hab hbc)]
      antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact False.elim (irrefl_of lt a (trans_of lt hab hba)) }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder Q leQ instPO
  have : IsLinearOrder Q s := hs
  let instLin : LinearOrder Q :=
    { le := s, le_refl := refl_of s, le_trans := fun _ _ _ ↦ trans_of s,
      le_antisymm := fun _ _ ↦ antisymm_of s, le_total := total_of s,
      toDecidableLE := Classical.decRel s }
  let lin : Q ≃o Fin (Fintype.card Q) :=
    (@Fintype.orderIsoFinOfCardEq Q instLin _ (Fintype.card Q) rfl).symm
  have hlin_lt : ∀ q₁ q₂ : Q, lt q₁ q₂ → lin q₁ < lin q₂ := fun q₁ q₂ hlt ↦
    lin.strictMono (lt_of_le_of_ne (hrs q₁ q₂ (Or.inr hlt)) fun h ↦ irrefl_of lt q₁ (h ▸ hlt))
  let g : Q → Fin m := fun q ↦
    ⟨min (lin q).1 (m - 1 - posetTopHeight lt q),
      lt_of_le_of_lt (min_le_right _ _) (by have := hchain q; omega)⟩
  refine ⟨g, fun k ↦ ?_, fun q₁ q₂ hlt ↦ ?_⟩
  · have hk : k.1 < Fintype.card Q := lt_of_lt_of_le k.isLt hm_card
    let q₀ : Q := lin.symm ⟨k.1, hk⟩
    have hq₀_lin : (lin q₀).1 = k.1 := by
      change (lin (lin.symm ⟨k.1, hk⟩)).1 = k.1; simp
    by_cases hle : k.1 ≤ m - 1 - posetTopHeight lt q₀
    · refine ⟨q₀, Fin.ext ?_⟩
      change min (lin q₀).1 (m - 1 - posetTopHeight lt q₀) = k.1
      rw [hq₀_lin]; exact min_eq_left hle
    · have hq₀_chain := hchain q₀
      set j := k.1 - (m - 1 - posetTopHeight lt q₀)
      obtain ⟨q, hqq, hqh⟩ := exists_chain_step_posetTopHeight (lt := lt)
        (by omega : 0 < j) (by have := k.isLt; omega : j ≤ posetTopHeight lt q₀)
      have hlin_lt' : (lin q₀).1 < (lin q).1 := hlin_lt q₀ q hqq
      refine ⟨q, Fin.ext ?_⟩
      change min (lin q).1 (m - 1 - posetTopHeight lt q) = k.1
      rw [hqh, show m - 1 - (posetTopHeight lt q₀ - j) = k.1 by have := k.isLt; omega]
      exact min_eq_right (by omega)
  · have h1 : (lin q₁).1 < (lin q₂).1 := hlin_lt q₁ q₂ hlt
    have h2 : posetTopHeight lt q₂ + 1 ≤ posetTopHeight lt q₁ :=
      posetTopHeight_add_one_le_of_lt hlt
    have hq₁ := hchain q₁
    change min (lin q₁).1 (m - 1 - posetTopHeight lt q₁) <
      min (lin q₂).1 (m - 1 - posetTopHeight lt q₂)
    omega

/-! ### 2. Lemma 12: Bifurcatization Increases `N_sim(T)` -/

private noncomputable def posetDataOfStep {t t' : ReducedPlanarTree}
    (h : IsStrictBifurcatizationStep t t') : StrictBifurcatizationPosetData t t' :=
  strictBifurcatizationPosetData (Classical.choose h) (Classical.choose_spec h)

private lemma numInternal_eq_add_one_of_posetData {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') : t'.numInternal = t.numInternal + 1 := by
  rw [← card_internalNode t', ← card_internalNode t, ← Fintype.card_option]
  exact Fintype.card_congr d.equiv.symm

/-- Explicit injection `TiePermittingHistory t z ↪ TiePermittingHistory t' (z + 1)` across any
bifurcatization poset decomposition `d : StrictBifurcatizationPosetData t t'`, placing
`d.equiv none` alone in event `(f.toFun d.parent).castSucc` and shifting all original events via
`Fin.succAbove`. -/
def strictBifurcatizationTieInj {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (z : ℕ) :
    TiePermittingHistory t z ↪ TiePermittingHistory t' (z + 1) where
  toFun f :=
    let k : Fin (z + 1) := (f.toFun d.parent).castSucc
    { toFun := fun w ↦ match d.equiv.symm w with
        | none => k
        | some u => k.succAbove (f.toFun u)
      surjective := fun y ↦ by
        by_cases hy : y = k
        · exact ⟨d.equiv none, by simp [hy, k]⟩
        · obtain ⟨u, hu⟩ := f.surjective ((f.toFun d.parent).predAbove y)
          refine ⟨d.equiv (some u), ?_⟩
          simp only [Equiv.symm_apply_apply]; rw [hu]; exact Fin.succAbove_predAbove hy
      strictMono_ancestor := fun a b hab hne ↦ by
        obtain ⟨oa, rfl⟩ := d.equiv.surjective a; obtain ⟨ob, rfl⟩ := d.equiv.surjective b
        simp only [Equiv.symm_apply_apply]
        rcases oa with _ | u <;> rcases ob with _ | w
        · exact False.elim (hne rfl)
        · have hpw : IsAncestor d.parent w := (d.isAncestor_none_some w).mp hab
          have hle : f.toFun d.parent ≤ f.toFun w := by
            by_cases hw : w = d.parent
            · subst hw; exact le_rfl
            · exact (f.strictMono_ancestor d.parent w hpw (Ne.symm hw)).le
          change k < k.succAbove (f.toFun w)
          rw [Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff]; exact hle
        · have hu := (d.isAncestor_some_none u).mp hab
          have hup : IsAncestor u d.parent := by
            rcases hu with h1 | h2
            · exact isAncestor_trans h1 d.child₁_anc_parent
            · exact isAncestor_trans h2 d.child₂_anc_parent
          have hne' : u ≠ d.parent := fun h ↦ by
            subst h
            rcases hu with h1 | h2
            · exact d.child₁_ne_parent (isAncestor_antisymm d.child₁_anc_parent h1)
            · exact d.child₂_ne_parent (isAncestor_antisymm d.child₂_anc_parent h2)
          change k.succAbove (f.toFun u) < k
          rw [Fin.succAbove_lt_iff_castSucc_lt, Fin.castSucc_lt_castSucc_iff]
          exact f.strictMono_ancestor u d.parent hup hne'
        · have huw := (d.isAncestor_some_some u w).mp hab
          exact (Fin.strictMono_succAbove k).lt_iff_lt.mpr
            (f.strictMono_ancestor u w huw fun h ↦ hne (congrArg (d.equiv ∘ some) h)) }
  inj' f₁ f₂ h := by
    have hnone := congrArg (fun g : TiePermittingHistory t' (z + 1) ↦ g.toFun (d.equiv none)) h
    simp only [Equiv.symm_apply_apply] at hnone
    have hp : f₁.toFun d.parent = f₂.toFun d.parent := Fin.castSucc_inj.mp hnone
    refine TiePermittingHistory.ext (funext fun u ↦ ?_)
    have hu := congrArg (fun g : TiePermittingHistory t' (z + 1) ↦ g.toFun (d.equiv (some u))) h
    simp only [Equiv.symm_apply_apply] at hu
    rw [← hp] at hu
    exact (Fin.strictMono_succAbove _).injective hu

@[simp]
theorem strictBifurcatizationTieInj_apply_none {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (z : ℕ) (f : TiePermittingHistory t z) :
    (strictBifurcatizationTieInj d z f).toFun (d.equiv none) =
      (f.toFun d.parent).castSucc := by
  change (match d.equiv.symm (d.equiv none) with
    | none => (f.toFun d.parent).castSucc
    | some u => (f.toFun d.parent).castSucc.succAbove (f.toFun u)) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem strictBifurcatizationTieInj_apply_some {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (z : ℕ) (f : TiePermittingHistory t z)
    (u : InternalNode t) :
    (strictBifurcatizationTieInj d z f).toFun (d.equiv (some u)) =
      (f.toFun d.parent).castSucc.succAbove (f.toFun u) := by
  change (match d.equiv.symm (d.equiv (some u)) with
    | none => (f.toFun d.parent).castSucc
    | some v => (f.toFun d.parent).castSucc.succAbove (f.toFun v)) = _
  rw [Equiv.symm_apply_apply]

theorem strictBifurcatizationTieInj_some_ne_none {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (z : ℕ) (f : TiePermittingHistory t z)
    (u : InternalNode t) :
    (strictBifurcatizationTieInj d z f).toFun (d.equiv (some u)) ≠
      (strictBifurcatizationTieInj d z f).toFun (d.equiv none) := by
  rw [strictBifurcatizationTieInj_apply_some, strictBifurcatizationTieInj_apply_none]
  exact Fin.succAbove_ne _ _

private def internalDepth : {t : ReducedPlanarTree} → InternalNode t → ℕ
  | .leaf, u => u.elim
  | .node _ _, .inl () => 0
  | .node _ _, .inr ⟨_, u⟩ => internalDepth u + 1

private lemma internalDepth_add_one_le_treeHeight :
    ∀ {t : ReducedPlanarTree} (u : InternalNode t), internalDepth u + 1 ≤ treeHeight t
  | .leaf, u => u.elim
  | .node _ _, .inl () => by rw [internalDepth, treeHeight_node]; omega
  | .node _ children, .inr ⟨i, u⟩ => by
    rw [internalDepth, treeHeight_node]
    have ih := internalDepth_add_one_le_treeHeight u
    have hsup := Finset.le_sup (f := fun j ↦ treeHeight (children j)) (Finset.mem_univ i)
    omega

private lemma internalDepth_le_and_lt_of_isAncestor :
    ∀ {t : ReducedPlanarTree} {u v : InternalNode t}, IsAncestor u v →
      internalDepth v ≤ internalDepth u ∧ (u ≠ v → internalDepth v < internalDepth u)
  | .leaf, u, _, _ => u.elim
  | .node _ _, .inl (), .inl (), _ => ⟨le_rfl, fun h ↦ False.elim (h rfl)⟩
  | .node _ _, .inr ⟨_, _⟩, .inl (), _ => by
    rw [internalDepth, internalDepth]; exact ⟨Nat.zero_le _, fun _ ↦ Nat.succ_pos _⟩
  | .node _ _, .inl (), .inr p, h => False.elim ((isAncestor_root_left_inr p).mp h)
  | .node _ _, .inr ⟨i, u⟩, .inr ⟨j, v⟩, h => by
    obtain ⟨hij, huv⟩ := (isAncestor_inr_inr ⟨i, u⟩ ⟨j, v⟩).mp h
    dsimp only at hij; subst hij; dsimp only at huv
    obtain ⟨hle, hlt⟩ := internalDepth_le_and_lt_of_isAncestor huv
    rw [internalDepth, internalDepth]
    exact ⟨Nat.add_le_add_right hle 1, fun hne ↦
      Nat.add_lt_add_right (hlt fun heq ↦ hne (by subst heq; rfl)) 1⟩

private lemma exists_strict_anc_of_internalDepth_pos :
    ∀ {t : ReducedPlanarTree} (u : InternalNode t),
      0 < internalDepth u → ∃ w : InternalNode t, IsAncestor u w ∧ w ≠ u
  | .leaf, u, _ => u.elim
  | .node _ _, .inl (), h => by rw [internalDepth] at h; omega
  | .node _ _, .inr ⟨_, _⟩, _ =>
    ⟨.inl (), (isAncestor_root_right _).mpr trivial, fun h ↦ nomatch h⟩

private lemma internalDepth_le_add_one_of_immediate :
    ∀ {t : ReducedPlanarTree} {u p : InternalNode t},
      IsAncestor u p → u ≠ p → (∀ w : InternalNode t, IsAncestor u w → w ≠ u → IsAncestor p w) →
      internalDepth u ≤ internalDepth p + 1
  | .leaf, u, _, _, _, _ => u.elim
  | .node _ _, .inl (), p, hup, hne, _ => by
    cases p with
    | inl => exact False.elim (hne rfl)
    | inr q => exact False.elim ((isAncestor_root_left_inr q).mp hup)
  | .node _ children, .inr ⟨i, u⟩, .inl (), _, _, himm => by
    rcases Nat.eq_zero_or_pos (internalDepth u) with hz | hpos
    · rw [internalDepth, internalDepth, hz]
    · obtain ⟨w₀, hw₀, hne₀⟩ := exists_strict_anc_of_internalDepth_pos u hpos
      have hw := himm (.inr ⟨i, w₀⟩) ((isAncestor_inr_inr _ _).mpr ⟨rfl, hw₀⟩)
        (fun heq ↦ hne₀ (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2))
      exact False.elim ((isAncestor_root_left_inr _).mp hw)
  | .node _ children, .inr ⟨i, u⟩, .inr ⟨j, p⟩, hup, hne, himm => by
    obtain ⟨hij, huv⟩ := (isAncestor_inr_inr ⟨i, u⟩ ⟨j, p⟩).mp hup
    dsimp only at hij; subst hij; dsimp only at huv
    have ih := internalDepth_le_add_one_of_immediate huv (fun heq ↦ hne (by subst heq; rfl))
      fun w hw hwu ↦
        ((isAncestor_inr_inr ⟨i, p⟩ ⟨i, w⟩).mp (himm (.inr ⟨i, w⟩)
          ((isAncestor_inr_inr _ _).mpr ⟨rfl, hw⟩)
          (fun heq ↦ hwu (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)))).2
    rw [internalDepth, internalDepth]; omega

private def bifurcPosetRel {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (a b : InternalNode t) : Prop :=
  (a ≠ b ∧ IsAncestor a b) ∨
    ((IsAncestor a d.child₁ ∨ IsAncestor a d.child₂) ∧ IsAncestor d.child₃ b)

private lemma bifurcPosetRel_irrefl {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (a : InternalNode t) : ¬ bifurcPosetRel d a a := by
  rintro (⟨hne, _⟩ | ⟨ha, h3a⟩)
  · exact hne rfl
  · rcases ha with h1 | h2
    · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans h3a h1)
    · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans h3a h2)

private lemma bifurcPosetRel_trans {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') {a b c : InternalNode t}
    (hab : bifurcPosetRel d a b) (hbc : bifurcPosetRel d b c) : bifurcPosetRel d a c := by
  rcases hab with ⟨hne1, ha1⟩ | ⟨ha, h3b⟩
  · rcases hbc with ⟨hne2, hb2⟩ | ⟨hb, h3c⟩
    · refine Or.inl ⟨fun heq ↦ ?_, isAncestor_trans ha1 hb2⟩
      subst heq; exact hne1 (isAncestor_antisymm ha1 hb2)
    · refine Or.inr ⟨?_, h3c⟩
      rcases hb with h1 | h2
      · exact Or.inl (isAncestor_trans ha1 h1)
      · exact Or.inr (isAncestor_trans ha1 h2)
  · rcases hbc with ⟨_, hb2⟩ | ⟨hb, _⟩
    · exact Or.inr ⟨ha, isAncestor_trans h3b hb2⟩
    · exfalso; rcases hb with h1 | h2
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans h3b h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans h3b h2)

private noncomputable def bifurcPosetScore {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (u : InternalNode t) : ℕ := by
  classical
  exact if IsAncestor u d.child₁ ∨ IsAncestor u d.child₂ then
    treeHeight t - 1 - internalDepth u
  else treeHeight t - internalDepth u

private lemma bifurcPosetScore_le {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (u : InternalNode t) :
    bifurcPosetScore d u ≤ treeHeight t := by
  classical
  rw [bifurcPosetScore]
  split_ifs <;> omega

private lemma bifurcPosetScore_lt {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') {u v : InternalNode t}
    (huv : bifurcPosetRel d u v) : bifurcPosetScore d u < bifurcPosetScore d v := by
  classical
  have hdu := internalDepth_add_one_le_treeHeight u
  have hdv := internalDepth_add_one_le_treeHeight v
  have hd3_le := internalDepth_le_add_one_of_immediate d.child₃_anc_parent d.child₃_ne_parent
    d.parent_anc_of_child₃_strict_anc
  have hdp1 := (internalDepth_le_and_lt_of_isAncestor d.child₁_anc_parent).2 d.child₁_ne_parent
  have hdp2 := (internalDepth_le_and_lt_of_isAncestor d.child₂_anc_parent).2 d.child₂_ne_parent
  have hbelow_depth : ∀ x : InternalNode t, IsAncestor x d.child₁ ∨ IsAncestor x d.child₂ →
      internalDepth d.child₃ ≤ internalDepth x := fun x hx ↦ by
    rcases hx with h1 | h2
    · have := (internalDepth_le_and_lt_of_isAncestor h1).1; omega
    · have := (internalDepth_le_and_lt_of_isAncestor h2).1; omega
  rw [bifurcPosetScore, bifurcPosetScore]
  rcases huv with ⟨hne, hanc⟩ | ⟨hu_below, h3v⟩
  · have hlt_d := (internalDepth_le_and_lt_of_isAncestor hanc).2 hne
    by_cases hu : IsAncestor u d.child₁ ∨ IsAncestor u d.child₂ <;>
      by_cases hv : IsAncestor v d.child₁ ∨ IsAncestor v d.child₂ <;>
      simp only [hu, hv, ↓reduceIte]
    · omega
    · omega
    · exfalso; rcases hv with hv1 | hv2
      · exact hu (Or.inl (isAncestor_trans hanc hv1))
      · exact hu (Or.inr (isAncestor_trans hanc hv2))
    · omega
  · have hnot_v : ¬ (IsAncestor v d.child₁ ∨ IsAncestor v d.child₂) := by
      rintro (h1 | h2)
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans h3v h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans h3v h2)
    have hdv3 := (internalDepth_le_and_lt_of_isAncestor h3v).1
    have h3u := hbelow_depth u hu_below
    simp only [hu_below, hnot_v, ↓reduceIte]; omega

private lemma posetTopHeight_bifurcPosetRel_le_treeHeight {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t')
    [IsStrictOrder (InternalNode t) (bifurcPosetRel d)] (q : InternalNode t) :
    posetTopHeight (bifurcPosetRel d) q ≤ treeHeight t := by
  have hle := posetTopHeight_add_le_of_strictMono (bifurcPosetScore d)
    (bifurcPosetScore_le d) (fun _ _ h ↦ bifurcPosetScore_lt d h) q
  omega

/-- For every `treeHeight t ≤ z ≤ t.numInternal`, there exists a `(z + 1)`-event tie-permitting
labeled history of `t'` outside the range of `strictBifurcatizationTieInj d z`. -/
theorem exists_tiePermittingHistory_notMem_range_bifurcatizationInj {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') {z : ℕ}
    (hlo : treeHeight t ≤ z) (hhi : z ≤ t.numInternal) :
    ∃ g : TiePermittingHistory t' (z + 1),
      g ∉ Set.range (strictBifurcatizationTieInj d z) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · let _ : IsStrictOrder (InternalNode t) (bifurcPosetRel d) :=
      { irrefl := bifurcPosetRel_irrefl d, trans := fun _ _ _ ↦ bifurcPosetRel_trans d }
    obtain ⟨h, hsurj, hmono⟩ := exists_strictMono_surjective_of_card_le_of_chain_lt
      (bifurcPosetRel d) (m := z + 1) (by rw [card_internalNode t]; omega)
      fun q ↦ lt_of_le_of_lt (posetTopHeight_bifurcPosetRel_le_treeHeight d q) (by omega)
    let π : InternalNode t' → InternalNode t := fun w ↦ (d.equiv.symm w).getD d.child₃
    let g : TiePermittingHistory t' (z + 1) :=
      { toFun := h ∘ π
        surjective := hsurj.comp fun u ↦ ⟨d.equiv (some u), by
          simp only [π, Equiv.symm_apply_apply, Option.getD_some]⟩
        strictMono_ancestor := fun a b hab hne ↦ by
          obtain ⟨oa, rfl⟩ := d.equiv.surjective a; obtain ⟨ob, rfl⟩ := d.equiv.surjective b
          apply hmono
          rcases oa with _ | u <;> rcases ob with _ | w
          · exact False.elim (hne rfl)
          · have hpw := (d.isAncestor_none_some w).mp hab
            have hne3 : d.child₃ ≠ w := fun h ↦ d.child₃_ne_parent
              (isAncestor_antisymm d.child₃_anc_parent (h ▸ hpw))
            simp only [π, Equiv.symm_apply_apply, Option.getD_none, Option.getD_some]
            exact Or.inl ⟨hne3, isAncestor_trans d.child₃_anc_parent hpw⟩
          · simp only [π, Equiv.symm_apply_apply, Option.getD_none, Option.getD_some]
            exact Or.inr ⟨(d.isAncestor_some_none u).mp hab, isAncestor_refl d.child₃⟩
          · simp only [π, Equiv.symm_apply_apply, Option.getD_some]
            exact Or.inl ⟨fun h ↦ hne (congrArg (d.equiv ∘ some) h),
              (d.isAncestor_some_some u w).mp hab⟩ }
    refine ⟨g, fun ⟨f, hf⟩ ↦ ?_⟩
    have h1 := congrArg (fun k : TiePermittingHistory t' (z + 1) ↦
      k.toFun (d.equiv (some d.child₃))) hf
    have h2 := congrArg (fun k : TiePermittingHistory t' (z + 1) ↦ k.toFun (d.equiv none)) hf
    have h3 : g.toFun (d.equiv (some d.child₃)) = g.toFun (d.equiv none) := by simp [g, π]
    exact strictBifurcatizationTieInj_some_ne_none d z f d.child₃ (h1.trans (h3.trans h2.symm))
  · obtain ⟨h₁, hnot⟩ := exists_history_notMem_range_bifurcatizationInj d
    have hw := numInternal_eq_add_one_of_posetData d
    let g : TiePermittingHistory t' (t.numInternal + 1) :=
      { toFun := fun w ↦ finCongr hw (h₁.toEquiv w)
        surjective := (finCongr hw).surjective.comp h₁.toEquiv.surjective
        strictMono_ancestor := fun u v huv hne ↦ by
          rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def]
          exact h₁.strictMono_ancestor u v huv hne }
    refine ⟨g, fun ⟨f, hf⟩ ↦ ?_⟩
    let f₀ : LabeledHistory t := ⟨Equiv.ofBijective f.toFun
      ((Fintype.bijective_iff_surjective_and_card f.toFun).mpr
        ⟨f.surjective, by rw [card_internalNode, Fintype.card_fin]⟩), f.strictMono_ancestor⟩
    apply hnot; refine ⟨f₀, LabeledHistory.ext (Equiv.ext fun w ↦ Fin.ext ?_)⟩
    obtain ⟨ow, rfl⟩ := d.equiv.surjective w
    have hval := congrArg (fun k : TiePermittingHistory t' (t.numInternal + 1) ↦
      (k.toFun (d.equiv ow)).1) hf
    rcases ow with _ | u <;> simpa [g, f₀] using hval

/-- Strict event-wise inequality `eventHistoriesCount t z < eventHistoriesCount t' (z + 1)`
across `StrictBifurcatizationPosetData` for all `treeHeight t ≤ z ≤ t.numInternal`. -/
theorem eventHistoriesCount_lt_of_strictBifurcatizationPosetData {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') {z : ℕ}
    (hlo : treeHeight t ≤ z) (hhi : z ≤ t.numInternal) :
    eventHistoriesCount t z < eventHistoriesCount t' (z + 1) := by
  obtain ⟨g, hg⟩ := exists_tiePermittingHistory_notMem_range_bifurcatizationInj d hlo hhi
  rw [eventHistoriesCount_def, eventHistoriesCount_def]
  exact Fintype.card_lt_of_injective_of_notMem (strictBifurcatizationTieInj d z)
    (strictBifurcatizationTieInj d z).injective hg

/-- Strict total tie-permitting history increase across any `StrictBifurcatizationPosetData`. -/
theorem numTiePermittingHistories_lt_of_strictBifurcatizationPosetData {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    numTiePermittingHistories t < numTiePermittingHistories t' := by
  have hw : t'.numInternal = t.numInternal + 1 := numInternal_eq_add_one_of_posetData d
  rw [numTiePermittingHistories_eq_sum_range, numTiePermittingHistories_eq_sum_range, hw]
  conv_rhs => rw [Finset.sum_range_succ']
  have hle : ∀ z : ℕ, eventHistoriesCount t z ≤ eventHistoriesCount t' (z + 1) := fun z ↦ by
    rw [eventHistoriesCount_def, eventHistoriesCount_def]
    exact Fintype.card_le_of_injective (strictBifurcatizationTieInj d z)
      (strictBifurcatizationTieInj d z).injective
  have hsum_lt :
      ∑ z ∈ Finset.range (t.numInternal + 1), eventHistoriesCount t z <
        ∑ z ∈ Finset.range (t.numInternal + 1), eventHistoriesCount t' (z + 1) :=
    Finset.sum_lt_sum (fun z _ ↦ hle z)
      ⟨t.numInternal, Finset.mem_range.mpr (Nat.lt_succ_self _),
        eventHistoriesCount_lt_of_strictBifurcatizationPosetData d
          (treeHeight_le_numInternal t) le_rfl⟩
  omega

/-- Event-wise remark for Lemma 12: across any non-trivial
bifurcatization step `t → t'`, `eventHistoriesCount t z < eventHistoriesCount t' (z + 1)` for
every `treeHeight t ≤ z ≤ t.numInternal`. -/
theorem eventHistoriesCount_lt_of_isStrictBifurcatizationStep {t t' : ReducedPlanarTree}
    (h : IsStrictBifurcatizationStep t t') {z : ℕ}
    (hlo : treeHeight t ≤ z) (hhi : z ≤ t.numInternal) :
    eventHistoriesCount t z < eventHistoriesCount t' (z + 1) :=
  eventHistoriesCount_lt_of_strictBifurcatizationPosetData (posetDataOfStep h) hlo hhi

/-- **Lemma 12**: every non-trivial bifurcatization step
strictly increases the total number of tie-permitting labeled histories, $N(T) < N(T')$. -/
theorem numTiePermittingHistories_lt_of_isStrictBifurcatizationStep {t t' : ReducedPlanarTree}
    (h : IsStrictBifurcatizationStep t t') :
    numTiePermittingHistories t < numTiePermittingHistories t' :=
  numTiePermittingHistories_lt_of_strictBifurcatizationPosetData (posetDataOfStep h)

/-- Iterated Lemma 12: any sequence of one or more non-trivial bifurcatization steps strictly
increases `numTiePermittingHistories`. -/
theorem numTiePermittingHistories_lt_of_transGen_isStrictBifurcatizationStep
    {t t' : ReducedPlanarTree} (h : Relation.TransGen IsStrictBifurcatizationStep t t') :
    numTiePermittingHistories t < numTiePermittingHistories t' := by
  induction h with
  | single hstep => exact numTiePermittingHistories_lt_of_isStrictBifurcatizationStep hstep
  | tail _ hstep ih =>
    exact lt_trans ih (numTiePermittingHistories_lt_of_isStrictBifurcatizationStep hstep)

/-! ### 3. Cherry Grafting, Theorem 13, and Erratum -/

/-- Grafts a cherry `.corolla 0` onto the leftmost leaf of `t`. -/
def graftCherryLeft : ReducedPlanarTree → ReducedPlanarTree
  | .leaf => .node 0 (fun _ ↦ .leaf)
  | .node k children =>
    .node k (Fin.cases (graftCherryLeft (children 0)) (fun j ↦ children j.succ))

@[simp, grind =]
theorem graftCherryLeft_leaf : graftCherryLeft .leaf = .corolla 0 :=
  (ReducedPlanarTree.corolla_def 0).symm

@[simp, grind =]
theorem graftCherryLeft_node (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    graftCherryLeft (.node k children) =
      .node k (Fin.cases (graftCherryLeft (children 0)) (fun j ↦ children j.succ)) := by rfl

/-- Grafting a cherry increases `numLeaves` by `1`. -/
theorem numLeaves_graftCherryLeft :
    ∀ t : ReducedPlanarTree, (graftCherryLeft t).numLeaves = t.numLeaves + 1
  | .leaf => by simp [ReducedPlanarTree.numLeaves_corolla]
  | .node k children => by
    rw [graftCherryLeft_node, ReducedPlanarTree.numLeaves_node, ReducedPlanarTree.numLeaves_node]
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, numLeaves_graftCherryLeft (children 0)]
    omega

/-- Grafting a cherry preserves `IsStrictlyBifurcating`. -/
theorem isStrictlyBifurcating_graftCherryLeft :
    ∀ {t : ReducedPlanarTree}, IsStrictlyBifurcating t → IsStrictlyBifurcating (graftCherryLeft t)
  | .leaf, _ => by
    rw [graftCherryLeft_leaf, ReducedPlanarTree.corolla_def]
    exact (isStrictlyRFurcating_node 2 0 _).mpr
      ⟨rfl, fun _ ↦ (isStrictlyRFurcating_leaf 2).mpr trivial⟩
  | .node k children, ht => by
    obtain ⟨hk, hc⟩ := (isStrictlyRFurcating_node 2 k children).mp ht
    rw [graftCherryLeft_node]
    exact (isStrictlyRFurcating_node 2 k _).mpr
      ⟨hk, Fin.cases (isStrictlyBifurcating_graftCherryLeft (hc 0)) fun j ↦ hc j.succ⟩

private noncomputable def graftCherryNodeEquiv :
    ∀ t : ReducedPlanarTree, Option (InternalNode t) ≃ InternalNode (graftCherryLeft t)
  | .leaf =>
    { toFun := fun _ ↦ .inl ()
      invFun := fun _ ↦ none
      left_inv := fun | none => rfl | some x => x.elim
      right_inv := fun | .inl () => rfl | .inr ⟨_, x⟩ => x.elim }
  | .node k children =>
    let e0 := graftCherryNodeEquiv (children 0)
    let toF : Option (InternalNode (.node k children)) →
        InternalNode (graftCherryLeft (.node k children)) := fun
      | none => .inr ⟨0, e0 none⟩
      | some (.inl ()) => .inl ()
      | some (.inr ⟨i, u⟩) =>
        Fin.cases (motive := fun i ↦ InternalNode (children i) →
            InternalNode (graftCherryLeft (.node k children)))
          (fun u₀ ↦ .inr ⟨0, e0 (some u₀)⟩) (fun j u₀ ↦ .inr ⟨j.succ, u₀⟩) i u
    let invF : InternalNode (graftCherryLeft (.node k children)) →
        Option (InternalNode (.node k children)) := fun
      | .inl () => some (.inl ())
      | .inr ⟨i, u⟩ =>
        Fin.cases (motive := fun i ↦
            InternalNode (Fin.cases (graftCherryLeft (children 0))
              (fun j ↦ children j.succ) i) → Option (InternalNode (.node k children)))
          (fun u₀ ↦ match e0.symm u₀ with
            | none => none
            | some u₁ => some (.inr ⟨0, u₁⟩))
          (fun j u₀ ↦ some (.inr ⟨j.succ, u₀⟩)) i u
    have h_none : invF (Sum.inr ⟨0, e0 none⟩) = none := by
      change (match e0.symm (e0 none) with
        | none => (none : Option (InternalNode (.node k children)))
        | some u₁ => some (Sum.inr ⟨0, u₁⟩)) = none
      rw [Equiv.symm_apply_apply]
    have h_some : ∀ u : InternalNode (children 0),
        invF (Sum.inr ⟨0, e0 (some u)⟩) = some (Sum.inr ⟨0, u⟩) := fun u ↦ by
      change (match e0.symm (e0 (some u)) with
        | none => (none : Option (InternalNode (.node k children)))
        | some u₁ => some (Sum.inr ⟨0, u₁⟩)) = some (Sum.inr ⟨0, u⟩)
      rw [Equiv.symm_apply_apply]
    { toFun := toF
      invFun := invF
      left_inv := fun
        | none => h_none
        | some (.inl ()) => rfl
        | some (.inr ⟨i, u⟩) => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact h_some u
          · rfl
      right_inv := fun
        | .inl () => rfl
        | .inr ⟨i, u⟩ => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · obtain ⟨o, ho⟩ := e0.surjective u
            rw [← ho]
            rcases o with _ | u₁
            · change toF (invF (Sum.inr ⟨0, e0 none⟩)) = Sum.inr ⟨0, e0 none⟩
              rw [h_none]
            · change toF (invF (Sum.inr ⟨0, e0 (some u₁)⟩)) = Sum.inr ⟨0, e0 (some u₁)⟩
              rw [h_some]; rfl
          · rfl }

private lemma graftCherryNodeEquiv_node_some_inl {k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree) :
    graftCherryNodeEquiv (.node k children) (some (Sum.inl ())) =
      (Sum.inl () : InternalNode (graftCherryLeft (.node k children))) := rfl

private lemma graftCherryNodeEquiv_node_some_inr_zero {k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree) (u₀ : InternalNode (children 0)) :
    graftCherryNodeEquiv (.node k children) (some (Sum.inr ⟨0, u₀⟩)) =
      (Sum.inr ⟨0, graftCherryNodeEquiv (children 0) (some u₀)⟩ :
        InternalNode (graftCherryLeft (.node k children))) := rfl

private lemma graftCherryNodeEquiv_node_some_inr_succ {k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree) (j : Fin (k + 1))
    (u₀ : InternalNode (children j.succ)) :
    graftCherryNodeEquiv (.node k children) (some (Sum.inr ⟨j.succ, u₀⟩)) =
      (Sum.inr ⟨j.succ, u₀⟩ : InternalNode (graftCherryLeft (.node k children))) := rfl

private lemma graftCherryNodeEquiv_none_minimal :
    ∀ (t : ReducedPlanarTree) (x : InternalNode (graftCherryLeft t)),
      IsAncestor x (graftCherryNodeEquiv t none) → x = graftCherryNodeEquiv t none
  | .leaf, x, _ => by
    rcases x with ⟨⟩ | ⟨_, y⟩
    · rfl
    · exact y.elim
  | .node k children, x, hx => by
    rcases x with ⟨⟩ | ⟨i, x₀⟩
    · exact False.elim ((isAncestor_root_left_inr _).mp hx)
    · obtain ⟨hi, hanc⟩ := (isAncestor_inr_inr _ _).mp hx
      dsimp only at hi; subst hi; dsimp only at hanc
      congr 1; refine Sigma.ext rfl (heq_of_eq ?_)
      exact graftCherryNodeEquiv_none_minimal (children 0) x₀ hanc

private lemma graftCherryNodeEquiv_isAncestor_some_some :
    ∀ (t : ReducedPlanarTree) (u w : InternalNode t),
      IsAncestor (graftCherryNodeEquiv t (some u)) (graftCherryNodeEquiv t (some w)) →
        IsAncestor u w
  | .leaf, u, _, _ => u.elim
  | .node k children, u, w, h => by
    rcases u with ⟨⟩ | ⟨i, u₀⟩ <;> rcases w with ⟨⟩ | ⟨j, w₀⟩
    · exact (isAncestor_root_right _).mpr trivial
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rw [graftCherryNodeEquiv_node_some_inl, graftCherryNodeEquiv_node_some_inr_zero] at h
        exact False.elim ((isAncestor_root_left_inr _).mp h)
      · rw [graftCherryNodeEquiv_node_some_inl, graftCherryNodeEquiv_node_some_inr_succ] at h
        exact False.elim ((isAncestor_root_left_inr _).mp h)
    · exact (isAncestor_root_right _).mpr trivial
    · let gc : Fin (k + 2) → ReducedPlanarTree :=
        Fin.cases (graftCherryLeft (children 0)) (fun m ↦ children m.succ)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rw [graftCherryNodeEquiv_node_some_inr_zero,
          graftCherryNodeEquiv_node_some_inr_zero] at h
        have ha : IsAncestor (graftCherryNodeEquiv (children 0) (some u₀))
            (graftCherryNodeEquiv (children 0) (some w₀)) :=
          ((isAncestor_inr_inr (k := k) (children := gc)
            ⟨0, graftCherryNodeEquiv (children 0) (some u₀)⟩
            ⟨0, graftCherryNodeEquiv (children 0) (some w₀)⟩).mp h).2
        exact (isAncestor_inr_inr ⟨0, u₀⟩ ⟨0, w₀⟩).mpr ⟨rfl,
          graftCherryNodeEquiv_isAncestor_some_some (children 0) u₀ w₀ ha⟩
      · rw [graftCherryNodeEquiv_node_some_inr_zero,
          graftCherryNodeEquiv_node_some_inr_succ] at h
        exact False.elim (Fin.succ_ne_zero j ((isAncestor_inr_inr _ _).mp h).1.symm)
      · rw [graftCherryNodeEquiv_node_some_inr_succ,
          graftCherryNodeEquiv_node_some_inr_zero] at h
        exact False.elim (Fin.succ_ne_zero i ((isAncestor_inr_inr _ _).mp h).1)
      · rw [graftCherryNodeEquiv_node_some_inr_succ,
          graftCherryNodeEquiv_node_some_inr_succ] at h
        obtain ⟨hij, ha⟩ := (isAncestor_inr_inr (k := k) (children := gc)
          ⟨i.succ, u₀⟩ ⟨j.succ, w₀⟩).mp h
        dsimp only at hij
        have hij' : i = j := Fin.succ_inj.mp hij
        subst hij'
        exact (isAncestor_inr_inr (k := k) (children := children)
          ⟨i.succ, u₀⟩ ⟨i.succ, w₀⟩).mpr ⟨rfl, ha⟩

private lemma treeHeight_subtreeAt_pos :
    ∀ {t : ReducedPlanarTree} (u : InternalNode t), 0 < treeHeight (subtreeAt t u)
  | .leaf, u => u.elim
  | .node _ _, .inl () => by rw [subtreeAt_root, treeHeight_node]; omega
  | .node _ _, .inr ⟨_, u⟩ => by rw [subtreeAt_child]; exact treeHeight_subtreeAt_pos u

private lemma treeHeight_subtreeAt_le :
    ∀ {t : ReducedPlanarTree} (u : InternalNode t), treeHeight (subtreeAt t u) ≤ treeHeight t
  | .leaf, u => u.elim
  | .node _ _, .inl () => by rw [subtreeAt_root]
  | .node _ children, .inr ⟨i, u⟩ => by
    rw [subtreeAt_child, treeHeight_node]
    have ih := treeHeight_subtreeAt_le u
    have hsup := Finset.le_sup (f := fun j ↦ treeHeight (children j)) (Finset.mem_univ i)
    omega

private lemma treeHeight_subtreeAt_lt_of_isAncestor :
    ∀ {t : ReducedPlanarTree} {u v : InternalNode t}, IsAncestor u v → u ≠ v →
      treeHeight (subtreeAt t u) < treeHeight (subtreeAt t v)
  | .leaf, u, _, _, _ => u.elim
  | .node _ _, .inl (), .inl (), _, hne => False.elim (hne rfl)
  | .node _ children, .inr ⟨i, u⟩, .inl (), _, _ => by
    rw [subtreeAt_root, subtreeAt_child, treeHeight_node]
    have hle := treeHeight_subtreeAt_le u
    have hsup := Finset.le_sup (f := fun j ↦ treeHeight (children j)) (Finset.mem_univ i)
    omega
  | .node _ _, .inl (), .inr p, h, _ => False.elim ((isAncestor_root_left_inr p).mp h)
  | .node _ _, .inr ⟨i, u⟩, .inr ⟨j, v⟩, h, hne => by
    obtain ⟨hij, huv⟩ := (isAncestor_inr_inr ⟨i, u⟩ ⟨j, v⟩).mp h
    dsimp only at hij; subst hij; dsimp only at huv
    rw [subtreeAt_child, subtreeAt_child]
    exact treeHeight_subtreeAt_lt_of_isAncestor huv fun heq ↦ hne (by subst heq; rfl)

private lemma exists_internalNode_treeHeight_subtreeAt_eq :
    ∀ {t : ReducedPlanarTree} {k : ℕ}, k < treeHeight t →
      ∃ u : InternalNode t, treeHeight (subtreeAt t u) = k + 1
  | .leaf, k, hk => by rw [treeHeight_leaf] at hk; omega
  | .node m children, k, hk => by
    rw [treeHeight_node] at hk
    let S := Finset.univ.sup fun i : Fin (m + 2) ↦ treeHeight (children i)
    rcases (show k = S ∨ k < S by omega) with rfl | hklt
    · exact ⟨.inl (), by rw [subtreeAt_root, treeHeight_node]; dsimp only [S]; omega⟩
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (m + 2)))
        ⟨0, Finset.mem_univ 0⟩ (fun i ↦ treeHeight (children i))
      have hk' : k < treeHeight (children i₀) := by
        change k < Finset.univ.sup (fun i ↦ treeHeight (children i)) at hklt
        rw [hi₀] at hklt
        exact hklt
      obtain ⟨u₀, hu₀⟩ := exists_internalNode_treeHeight_subtreeAt_eq hk'
      exact ⟨.inr ⟨i₀, u₀⟩, by rw [subtreeAt_child, hu₀]⟩

private lemma numTiePermittingHistories_lt_graftCherryLeft_node0
    {l r : ReducedPlanarTree} (hr : r ≠ .leaf) :
    numTiePermittingHistories (.node 0 (Fin.cases l fun _ ↦ r)) <
      numTiePermittingHistories (graftCherryLeft (.node 0 (Fin.cases l fun _ ↦ r))) := by
  let t₀ := ReducedPlanarTree.node 0 (Fin.cases l fun _ ↦ r)
  let t' := graftCherryLeft t₀
  let e' := graftCherryNodeEquiv t₀
  have hw' : t'.numInternal = t₀.numInternal + 1 := by
    rw [← card_internalNode t', ← card_internalNode t₀, ← Fintype.card_option]
    exact Fintype.card_congr e'.symm
  let inj : TiePermittingHistoryTotal t₀ ↪ TiePermittingHistoryTotal t' :=
    { toFun := fun ⟨z, f⟩ ↦
        ⟨⟨z.1 + 1, by omega⟩,
          { toFun := fun w ↦ match e'.symm w with
              | none => ⟨0, Nat.succ_pos z.1⟩
              | some u => (f.toFun u).succ
            surjective := fun y ↦ by
              rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
              · exact ⟨e' none, by simp⟩
              · obtain ⟨u, hu⟩ := f.surjective j; exact ⟨e' (some u), by simp [hu]⟩
            strictMono_ancestor := fun a b hab hne ↦ by
              obtain ⟨oa, rfl⟩ := e'.surjective a; obtain ⟨ob, rfl⟩ := e'.surjective b
              simp only [Equiv.symm_apply_apply]
              rcases oa with _ | u <;> rcases ob with _ | w
              · exact False.elim (hne rfl)
              · exact Fin.succ_pos (f.toFun w)
              · exact False.elim (hne (graftCherryNodeEquiv_none_minimal t₀ (e' (some u)) hab))
              · have huw := graftCherryNodeEquiv_isAncestor_some_some t₀ u w hab
                exact Fin.succ_lt_succ_iff.mpr
                  (f.strictMono_ancestor u w huw fun h ↦ hne (congrArg (e' ∘ some) h)) }⟩
      inj' := by
        rintro ⟨z₁, f₁⟩ ⟨z₂, f₂⟩ h
        have hz : z₁ = z₂ := Fin.ext (by
          have := congrArg (fun p : TiePermittingHistoryTotal t' ↦ p.1.1) h; dsimp at this; omega)
        subst hz; congr 1
        refine TiePermittingHistory.ext (funext fun u ↦ ?_)
        have hu := congrArg (fun p : TiePermittingHistoryTotal t' ↦
          (p.2.toFun (e' (some u))).1) h
        dsimp only at hu; simp only [Equiv.symm_apply_apply, Fin.val_succ] at hu
        exact Fin.ext (by omega) }
  have hH_pos : 0 < treeHeight t' :=
    (treeHeight_pos_iff t').mpr (by dsimp only [t']; rw [graftCherryLeft_node]; simp)
  have hH_le : treeHeight t' ≤ t'.numInternal := treeHeight_le_numInternal t'
  let g : TiePermittingHistory t' (treeHeight t') :=
    { toFun := fun w ↦ ⟨treeHeight (subtreeAt t' w) - 1, by
        have := treeHeight_subtreeAt_le w; omega⟩
      surjective := fun k ↦ by
        obtain ⟨w, hw⟩ := exists_internalNode_treeHeight_subtreeAt_eq k.isLt
        exact ⟨w, Fin.ext (by dsimp; rw [hw]; omega)⟩
      strictMono_ancestor := fun u v huv hne ↦ by
        have hpos := treeHeight_subtreeAt_pos u
        have hlt := treeHeight_subtreeAt_lt_of_isAncestor huv hne
        change treeHeight (subtreeAt t' u) - 1 < treeHeight (subtreeAt t' v) - 1
        omega }
  let gTot : TiePermittingHistoryTotal t' := ⟨⟨treeHeight t', Nat.lt_succ_of_le hH_le⟩, g⟩
  have hgNot : gTot ∉ Set.range inj := by
    rintro ⟨⟨z, f⟩, hf⟩
    obtain ⟨u_r, hu_r⟩ :=
      exists_internalNode_treeHeight_subtreeAt_eq ((treeHeight_pos_iff r).mpr hr)
    let w_r : InternalNode t' := e' (some (Sum.inr ⟨(0 : Fin 1).succ, u_r⟩))
    have hval := congrArg (fun p : TiePermittingHistoryTotal t' ↦ (p.2.toFun w_r).1) hf
    have hsub : e'.symm w_r = some (Sum.inr ⟨(0 : Fin 1).succ, u_r⟩) := e'.symm_apply_apply _
    have hf_val : ((inj ⟨z, f⟩).2.toFun w_r).1 =
        (f.toFun (Sum.inr ⟨(0 : Fin 1).succ, u_r⟩)).1 + 1 := by
      change (match e'.symm w_r with
        | none => (⟨0, Nat.succ_pos z.1⟩ : Fin (z.1 + 1))
        | some u => (f.toFun u).succ).1 = _
      rw [hsub]
      rfl
    have hg_val : (gTot.2.toFun w_r).1 = 0 := by
      have hw_eq : w_r = (Sum.inr ⟨(0 : Fin 1).succ, u_r⟩ : InternalNode t') := rfl
      change treeHeight (subtreeAt t' w_r) - 1 = 0
      rw [hw_eq]
      dsimp only [t', t₀, graftCherryLeft]
      erw [subtreeAt_child]
      change treeHeight (subtreeAt r u_r) - 1 = 0
      rw [hu_r]
    omega
  rw [numTiePermittingHistories_def, numTiePermittingHistories_def]
  exact Fintype.card_lt_of_injective_of_notMem inj inj.injective hgNot

/-- Grafting a cherry onto `l` in `binaryNode l r` strictly increases
`numTiePermittingHistories` whenever `r ≠ .leaf`. -/
theorem numTiePermittingHistories_lt_graftCherryLeft_binaryNode
    {l r : ReducedPlanarTree} (hr : r ≠ .leaf) :
    numTiePermittingHistories (binaryNode l r) <
      numTiePermittingHistories (graftCherryLeft (binaryNode l r)) := by
  rw [binaryNode_def]
  exact numTiePermittingHistories_lt_graftCherryLeft_node0 hr

/-- Every strictly bifurcating tree on `3 ≤ n` leaves extends to a strictly bifurcating tree on
`n + 1` leaves with strictly more tie-permitting labeled histories. -/
theorem exists_isStrictlyBifurcating_succ_numTiePermittingHistories_lt {n : ℕ} (hn : 3 ≤ n)
    {t : ReducedPlanarTree} (hbi : IsStrictlyBifurcating t) (hl : t.numLeaves = n) :
    ∃ t' : ReducedPlanarTree,
      IsStrictlyBifurcating t' ∧ t'.numLeaves = n + 1 ∧
      numTiePermittingHistories t < numTiePermittingHistories t' := by
  have hne : t ≠ .leaf := fun h ↦ by rw [h, ReducedPlanarTree.numLeaves_leaf] at hl; omega
  obtain ⟨l₀, r₀, rfl, hl₀, hr₀⟩ := exists_binaryNode_of_isStrictlyBifurcating hne hbi
  rw [numLeaves_binaryNode] at hl
  by_cases hr_leaf : r₀ = .leaf
  · have hl_ne : l₀ ≠ .leaf := fun h ↦ by
      rw [hr_leaf, h, ReducedPlanarTree.numLeaves_leaf] at hl; omega
    refine ⟨graftCherryLeft (binaryNode r₀ l₀),
      isStrictlyBifurcating_graftCherryLeft ((isStrictlyBifurcating_binaryNode_iff r₀ l₀).mpr
        ⟨hr₀, hl₀⟩), ?_, ?_⟩
    · rw [numLeaves_graftCherryLeft, numLeaves_binaryNode]; omega
    · rw [numTiePermittingHistories_eq_of_toCanonTree_eq (toCanonTree_binaryNode_comm l₀ r₀)]
      exact numTiePermittingHistories_lt_graftCherryLeft_binaryNode hl_ne
  · refine ⟨graftCherryLeft (binaryNode l₀ r₀),
      isStrictlyBifurcating_graftCherryLeft ((isStrictlyBifurcating_binaryNode_iff l₀ r₀).mpr
        ⟨hl₀, hr₀⟩), ?_, numTiePermittingHistories_lt_graftCherryLeft_binaryNode hr_leaf⟩
    rw [numLeaves_graftCherryLeft, numLeaves_binaryNode]; omega

private lemma treeHeight_hammersleyTree_three : treeHeight (hammersleyTree 3) = 2 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_three, show 3 - 1 = 2 by decide,
    hammersleyTree_one, hammersleyTree_of_ge_two (by decide), hammersleySplit_two,
    show 2 - 1 = 1 by decide, hammersleyTree_one, treeHeight_binaryNode, treeHeight_binaryNode,
    treeHeight_leaf]
  simp

private lemma numTiePermittingHistories_eq_one_of_numLeaves_eq_three {s : ReducedPlanarTree}
    (hl : s.numLeaves = 3) : numTiePermittingHistories s = 1 := by
  have hb : IsBifurcatable s := IsBifurcatable.of_numLeaves_le_five (by omega)
  have hpr := isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll
    (isPendantPrunedAll_pendantPruneAll s) hb
  have hN := numTiePermittingHistories_pendantPruneAll s
  have hge2 := two_le_numLeaves_pendantPruneAll (by omega : 2 ≤ s.numLeaves)
  have hle3 : (pendantPruneAll s).numLeaves ≤ 3 := hpr.2.1.trans hl.le
  rcases (show (pendantPruneAll s).numLeaves = 2 ∨ (pendantPruneAll s).numLeaves = 3 by omega)
      with h2 | h3
  · have hcor := (ReducedPlanarTree.numLeaves_eq_two_iff _).mp h2
    rw [← hN, hcor, numTiePermittingHistories_eq_sum_Icc, ReducedPlanarTree.numInternal_corolla,
      show treeHeight (.corolla 0) = 1 by
        rw [ReducedPlanarTree.corolla_def, treeHeight_node]; simp]
    simp
  · have hne : pendantPruneAll s ≠ .leaf := fun h ↦ by
      rw [h, ReducedPlanarTree.numLeaves_leaf] at h3; omega
    obtain ⟨l, r, heq, _, _⟩ := exists_binaryNode_of_isStrictlyBifurcating hne hpr.1
    have hsum : l.numLeaves + r.numLeaves = 3 := by rw [← numLeaves_binaryNode, ← heq, h3]
    have hl1 := l.numLeaves_pos; have hr1 := r.numLeaves_pos
    have hh3 : hammersleyTree 3 = binaryNode .leaf (.corolla 0) := by
      rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_three, show 3 - 1 = 2 by decide,
        hammersleyTree_one, hammersleyTree_of_ge_two (by decide), hammersleySplit_two,
        show 2 - 1 = 1 by decide, hammersleyTree_one]
      simp only [binaryNode_def, ReducedPlanarTree.corolla_def]
      congr 1; funext i; fin_cases i
      · rfl
      · change ReducedPlanarTree.node 0 (Fin.cases .leaf fun _ ↦ .leaf) =
          ReducedPlanarTree.node 0 (fun _ ↦ .leaf)
        congr 1; funext j; fin_cases j <;> rfl
    have hcan : toCanonTree (pendantPruneAll s) = toCanonTree (hammersleyTree 3) := by
      rw [heq, hh3, toCanonTree_binaryNode_eq_iff]
      rcases (show (l.numLeaves = 1 ∧ r.numLeaves = 2) ∨
          (l.numLeaves = 2 ∧ r.numLeaves = 1) by omega) with ⟨hl', hr'⟩ | ⟨hl', hr'⟩
      · exact Or.inl ⟨congrArg toCanonTree ((ReducedPlanarTree.numLeaves_eq_one_iff l).mp hl'),
          congrArg toCanonTree ((ReducedPlanarTree.numLeaves_eq_two_iff r).mp hr')⟩
      · exact Or.inr ⟨congrArg toCanonTree ((ReducedPlanarTree.numLeaves_eq_two_iff l).mp hl'),
          congrArg toCanonTree ((ReducedPlanarTree.numLeaves_eq_one_iff r).mp hr')⟩
    rw [← hN, numTiePermittingHistories_eq_of_toCanonTree_eq hcan,
      numTiePermittingHistories_eq_sum_Icc, treeHeight_hammersleyTree_three,
      numInternal_hammersleyTree (by decide)]
    simp

/-- Iterated cherry-grafting growth: for every `4 ≤ n` and any strictly bifurcating `t*` with
`2 ≤ t*.numLeaves < n`, there exists a strictly bifurcating tree `B` with `n` leaves and
`numTiePermittingHistories t* < numTiePermittingHistories B`. -/
theorem exists_isStrictlyBifurcating_of_lt_numTiePermittingHistories_lt {n : ℕ} (hn : 4 ≤ n)
    {t : ReducedPlanarTree} (hbi : IsStrictlyBifurcating t)
    (hlo : 2 ≤ t.numLeaves) (hlt : t.numLeaves < n) :
    ∃ B : ReducedPlanarTree,
      IsStrictlyBifurcating B ∧ B.numLeaves = n ∧
      numTiePermittingHistories t < numTiePermittingHistories B := by
  have hstep : ∀ {m : ℕ}, 3 ≤ m → ∀ {s : ReducedPlanarTree},
      IsStrictlyBifurcating s → s.numLeaves = m → ∀ d : ℕ,
      ∃ B : ReducedPlanarTree,
        IsStrictlyBifurcating B ∧ B.numLeaves = m + d + 1 ∧
        numTiePermittingHistories s < numTiePermittingHistories B := by
    intro m hm s hs hsl d
    induction d generalizing m s with
    | zero => exact exists_isStrictlyBifurcating_succ_numTiePermittingHistories_lt hm hs hsl
    | succ d ih =>
      obtain ⟨s₁, hs₁, hl₁, hlt₁⟩ :=
        exists_isStrictlyBifurcating_succ_numTiePermittingHistories_lt hm hs hsl
      obtain ⟨B, hB, hlB, hltB⟩ := ih (by omega) hs₁ hl₁
      exact ⟨B, hB, by omega, hlt₁.trans hltB⟩
  rcases (show t.numLeaves = 2 ∨ 3 ≤ t.numLeaves by omega) with ht2 | ht3
  · have ht_cor : t = .corolla 0 := (ReducedPlanarTree.numLeaves_eq_two_iff t).mp ht2
    have hN_t : numTiePermittingHistories t = 1 := by
      rw [ht_cor, numTiePermittingHistories_eq_sum_Icc, ReducedPlanarTree.numInternal_corolla,
        show treeHeight (.corolla 0) = 1 by
          rw [ReducedPlanarTree.corolla_def, treeHeight_node]; simp]
      simp
    have hN_3 : numTiePermittingHistories (hammersleyTree 3) = 1 :=
      numTiePermittingHistories_eq_one_of_numLeaves_eq_three
        (numLeaves_hammersleyTree (by decide))
    obtain ⟨B, hB, hlB, hltB⟩ :=
      hstep (m := 3) (by omega) (isStrictlyBifurcating_hammersleyTree 3)
        (numLeaves_hammersleyTree (by decide)) (n - 4)
    exact ⟨B, hB, by omega, by omega⟩
  · obtain ⟨B, hB, hlB, hltB⟩ := hstep ht3 hbi rfl (n - t.numLeaves - 1)
    exact ⟨B, hB, by omega, hltB⟩

/-- Sharp strict-improvement lemma for Theorem 13: for `2 ≤ r`,
`1 ≤ n`, and `r = 2 ∨ n ≠ 3`, every `n`-leaf at-most-$r$-furcating tree that is not strictly
bifurcating has strictly fewer tie-permitting labeled histories than some `n`-leaf strictly
bifurcating tree. -/
theorem lt_strictlyBifurcating_of_not_isStrictlyBifurcating_sim {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hsharp : r = 2 ∨ n ≠ 3) {t : ReducedPlanarTree}
    (ht : IsAtMostRFurcating r t) (hl : t.numLeaves = n) (hnot : ¬ IsStrictlyBifurcating t) :
    ∃ B : ReducedPlanarTree,
      IsStrictlyBifurcating B ∧ B.numLeaves = n ∧
      numTiePermittingHistories t < numTiePermittingHistories B := by
  rcases hsharp with rfl | hne3
  · exact False.elim (hnot ((isStrictlyBifurcating_iff_isAtMostRFurcating_two t).mpr ht))
  · have hn4 : 4 ≤ n := by
      rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | hn4
      · exact False.elim (hnot (by
          rw [(ReducedPlanarTree.numLeaves_eq_one_iff t).mp hl]
          exact (isStrictlyRFurcating_leaf 2).mpr trivial))
      · exact False.elim (hnot (by
          rw [(ReducedPlanarTree.numLeaves_eq_two_iff t).mp hl, ReducedPlanarTree.corolla_def]
          exact (isStrictlyRFurcating_node 2 0 _).mpr
            ⟨rfl, fun _ ↦ (isStrictlyRFurcating_leaf 2).mpr trivial⟩))
      · exact False.elim (hne3 rfl)
      · exact hn4
    have from_bifurcatable : ∀ (u : ReducedPlanarTree), IsBifurcatable u →
        u.numLeaves = n → ¬ IsStrictlyBifurcating u →
        ∃ B : ReducedPlanarTree, IsStrictlyBifurcating B ∧ B.numLeaves = n ∧
          numTiePermittingHistories u < numTiePermittingHistories B :=
      fun u hu hul hunot ↦ by
        obtain ⟨B, hB, hlB, hltB⟩ :=
          exists_isStrictlyBifurcating_of_lt_numTiePermittingHistories_lt
            hn4 (isStrictlyBifurcating_pendantPruneAll hu)
          (two_le_numLeaves_pendantPruneAll (by omega : 2 ≤ u.numLeaves))
          (hul ▸ numLeaves_pendantPruneAll_lt hu hunot)
        exact ⟨B, hB, hlB, (numTiePermittingHistories_pendantPruneAll u) ▸ hltB⟩
    by_cases hb : IsBifurcatable t
    · exact from_bifurcatable t hb hl hnot
    · obtain ⟨t', htr, hb', _, hl'⟩ := exists_bifurcatable_transGen hr ht hb
      have hlt1 := numTiePermittingHistories_lt_of_transGen_isStrictBifurcatizationStep htr
      by_cases hbi' : IsStrictlyBifurcating t'
      · exact ⟨t', hbi', hl'.trans hl, hlt1⟩
      · obtain ⟨B, hB, hlB, hlt2⟩ := from_bifurcatable t' hb' (hl'.trans hl) hbi'
        exact ⟨B, hB, hlB, hlt1.trans hlt2⟩

/-- **Theorem 13 (sharp uniqueness repair)**: for `2 ≤ r`, `1 ≤ n`,
and `r = 2 ∨ n ≠ 3`, every `n`-leaf at-most-$r$-furcating tree maximizing
`numTiePermittingHistories` is strictly bifurcating. -/
theorem isStrictlyBifurcating_of_sim_maximizer {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hsharp : r = 2 ∨ n ≠ 3) {t : ReducedPlanarTree}
    (ht : IsAtMostRFurcating r t) (hl : t.numLeaves = n)
    (hmax : ∀ s : ReducedPlanarTree,
      IsAtMostRFurcating r s → s.numLeaves = n →
      numTiePermittingHistories s ≤ numTiePermittingHistories t) :
    IsStrictlyBifurcating t := by
  by_contra hnot
  obtain ⟨B, hB, hlB, hlt⟩ :=
    lt_strictlyBifurcating_of_not_isStrictlyBifurcating_sim hr hn hsharp ht hl hnot
  have hle := hmax B ((isAtMostRFurcating_of_isStrictlyRFurcating hB).mono hr) hlB
  omega

/-- Existence of a strictly bifurcating maximizer of `numTiePermittingHistories` among all
`n`-leaf at-most-$r$-furcating trees for every `2 ≤ r` and `1 ≤ n`. -/
theorem exists_strictlyBifurcating_sim_maximizer {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ t : ReducedPlanarTree,
      IsStrictlyBifurcating t ∧ t.numLeaves = n ∧
      ∀ s : ReducedPlanarTree,
        IsAtMostRFurcating r s → s.numLeaves = n →
        numTiePermittingHistories s ≤ numTiePermittingHistories t := by
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨hammersleyTree 3, isStrictlyBifurcating_hammersleyTree 3,
      numLeaves_hammersleyTree (by decide), fun s _ hs ↦ ?_⟩
    rw [numTiePermittingHistories_eq_one_of_numLeaves_eq_three hs,
      numTiePermittingHistories_eq_one_of_numLeaves_eq_three
        (numLeaves_hammersleyTree (by decide))]
  · have hne : (Finset.univ : Finset (AtMostRFurcatingTopology r n)).Nonempty :=
      ⟨canonicalAtMostRTopology (hammersleyTree n) (numLeaves_hammersleyTree hn)
        ((isAtMostRFurcating_of_isStrictlyRFurcating
          (isStrictlyBifurcating_hammersleyTree n)).mono hr), Finset.mem_univ _⟩
    obtain ⟨T₀, _, hT₀_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (AtMostRFurcatingTopology r n))
      (fun T ↦ numTiePermittingHistories T.1.1.forgetLabels) hne
    have hmax : ∀ s : ReducedPlanarTree, IsAtMostRFurcating r s → s.numLeaves = n →
        numTiePermittingHistories s ≤ numTiePermittingHistories T₀.1.1.forgetLabels :=
      fun s hsr hsl ↦ by
        simpa using hT₀_max (canonicalAtMostRTopology s hsl hsr) (Finset.mem_univ _)
    exact ⟨T₀.1.1.forgetLabels,
      isStrictlyBifurcating_of_sim_maximizer hr hn (Or.inr hn3) T₀.2
        (numLeaves_forgetLabels_leafLabeledTopology T₀.1) hmax,
      numLeaves_forgetLabels_leafLabeledTopology T₀.1, hmax⟩

/-- Lifted Theorem 13 existence of a strictly bifurcating maximizer on
`AtMostRFurcatingTopology r n` for all `2 ≤ r` and `1 ≤ n`. -/
theorem atMostRFurcatingTopology_exists_strictlyBifurcating_sim_maximizer {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ T : AtMostRFurcatingTopology r n,
      IsStrictlyBifurcating T.1.1.forgetLabels ∧
      ∀ S : AtMostRFurcatingTopology r n,
        numTiePermittingHistories S.1.1.forgetLabels ≤
          numTiePermittingHistories T.1.1.forgetLabels := by
  obtain ⟨t, hbi, hl, hmax⟩ := exists_strictlyBifurcating_sim_maximizer hr hn
  refine ⟨canonicalAtMostRTopology t hl
      ((isAtMostRFurcating_of_isStrictlyRFurcating hbi).mono hr),
    by simpa using hbi, fun S ↦ ?_⟩
  simpa using hmax S.1.1.forgetLabels S.2 (numLeaves_forgetLabels_leafLabeledTopology S.1)

/-- Lifted Theorem 13 sharp repair on `AtMostRFurcatingTopology r n` for `r = 2 ∨ n ≠ 3`. -/
theorem atMostRFurcatingTopology_isStrictlyBifurcating_of_sim_maximizer {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hsharp : r = 2 ∨ n ≠ 3)
    (T : AtMostRFurcatingTopology r n)
    (hmax : ∀ S : AtMostRFurcatingTopology r n,
      numTiePermittingHistories S.1.1.forgetLabels ≤
        numTiePermittingHistories T.1.1.forgetLabels) :
    IsStrictlyBifurcating T.1.1.forgetLabels :=
  isStrictlyBifurcating_of_sim_maximizer hr hn hsharp T.2
    (numLeaves_forgetLabels_leafLabeledTopology T.1) fun s hsr hsl ↦ by
      simpa using hmax (canonicalAtMostRTopology s hsl hsr)

/-- Compiled erratum counterexample for Theorem 13: at `n = 3` and
every `3 ≤ r`, the non-bifurcating 3-leaf corolla `ReducedPlanarTree.corolla 1` maximizes
`numTiePermittingHistories` among all at-most-$r$-furcating 3-leaf trees (`= 1`), yet
`¬ IsStrictlyBifurcating (.corolla 1)`. -/
theorem corolla_three_sim_erratum_counterexample {r : ℕ} (hr : 3 ≤ r) :
    IsAtMostRFurcating r (.corolla 1) ∧
    (ReducedPlanarTree.corolla 1).numLeaves = 3 ∧
    ¬ IsStrictlyBifurcating (.corolla 1) ∧
    toCanonTree (.corolla 1) ≠ toCanonTree (hammersleyTree 3) ∧
    numTiePermittingHistories (.corolla 1) = numTiePermittingHistories (hammersleyTree 3) ∧
    numTiePermittingHistories (.corolla 1) = 1 ∧
    ∀ s : ReducedPlanarTree, IsAtMostRFurcating r s → s.numLeaves = 3 →
      numTiePermittingHistories s ≤ numTiePermittingHistories (.corolla 1) := by
  have hex := corolla_three_erratum_counterexample hr
  have hc1 := numTiePermittingHistories_eq_one_of_numLeaves_eq_three hex.2.1
  have hh1 := numTiePermittingHistories_eq_one_of_numLeaves_eq_three
    (numLeaves_hammersleyTree (by decide))
  refine ⟨hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.1, hc1.trans hh1.symm, hc1, fun s _ hs ↦ ?_⟩
  rw [numTiePermittingHistories_eq_one_of_numLeaves_eq_three hs, hc1]

/-- Lifted Theorem 13 erratum counterexample on `AtMostRFurcatingTopology r 3` for `3 ≤ r`. -/
theorem corolla_three_sim_atMostRTopology_erratum {r : ℕ} (hr : 3 ≤ r) :
    let c : AtMostRFurcatingTopology r 3 :=
      canonicalAtMostRTopology (ReducedPlanarTree.corolla 1)
        (ReducedPlanarTree.numLeaves_corolla 1)
        (corolla_three_sim_erratum_counterexample hr).1
    ¬ IsStrictlyBifurcating c.1.1.forgetLabels ∧
    ∀ S : AtMostRFurcatingTopology r 3,
      numTiePermittingHistories S.1.1.forgetLabels ≤
        numTiePermittingHistories c.1.1.forgetLabels := by
  intro c
  have hex := corolla_three_sim_erratum_counterexample hr
  refine ⟨by simpa [c] using hex.2.2.1, fun S ↦ ?_⟩
  simpa [c] using hex.2.2.2.2.2.2 S.1.1.forgetLabels S.2
    (numLeaves_forgetLabels_leafLabeledTopology S.1)

/-! ### 4. Conjecture 14 and Discussion Corollary -/

/-- **Conjecture 14**: part (ii)
(`SimultaneousBifurcatingMaxEventConjecture`) together with Theorem 7
implies part (i) (`SimultaneousBifurcatingMaxTotalConjecture`). -/
theorem simultaneousBifurcatingMaxEventConjecture_imp_total :
    SimultaneousBifurcatingMaxEventConjecture → SimultaneousBifurcatingMaxTotalConjecture := by
  rw [simultaneousBifurcatingMaxEventConjecture_iff,
    simultaneousBifurcatingMaxTotalConjecture_iff]
  intro hE n hn t hl hbi
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · have ht1 : t = .leaf := (ReducedPlanarTree.numLeaves_eq_one_iff t).mp hl
    subst ht1; rw [hammersleyTree_one]; exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hwt : t.numInternal = n - 1 := by
      have h := numLeaves_eq_of_isStrictlyRFurcating hbi; omega
    have hwh : (hammersleyTree n).numInternal = n - 1 := numInternal_hammersleyTree hn
    have hsum_t : numTiePermittingHistories t =
        ∑ z ∈ Finset.range n, eventHistoriesCount t z := by
      rw [numTiePermittingHistories_eq_sum_range, hwt, show n - 1 + 1 = n by omega]
    have hsum_h : numTiePermittingHistories (hammersleyTree n) =
        ∑ z ∈ Finset.range n, eventHistoriesCount (hammersleyTree n) z := by
      rw [numTiePermittingHistories_eq_sum_range, hwh, show n - 1 + 1 = n by omega]
    have hterm : ∀ z ∈ Finset.range n,
        eventHistoriesCount t z ≤ eventHistoriesCount (hammersleyTree n) z := fun z hz ↦ by
      rw [Finset.mem_range] at hz
      by_cases hlog : z < Nat.clog 2 n
      · have hht : Nat.clog 2 n ≤ treeHeight t := hl ▸ clog_numLeaves_le_treeHeight hbi
        rw [eventHistoriesCount_eq_zero_of_lt_treeHeight (lt_of_lt_of_le hlog hht)]
        exact Nat.zero_le _
      · exact hE hn2 (Nat.le_of_not_lt hlog) (by omega) t hl hbi
    refine ⟨?_, ⟨fun heq ↦ ?_, fun hcan ↦ numTiePermittingHistories_eq_of_toCanonTree_eq hcan⟩⟩
    · rw [hsum_t, hsum_h]; exact Finset.sum_le_sum hterm
    · rw [hsum_t, hsum_h] at heq
      have hlast : eventHistoriesCount t (n - 1) =
          eventHistoriesCount (hammersleyTree n) (n - 1) := by
        by_contra hne
        have hlt := lt_of_le_of_ne (hterm (n - 1) (Finset.mem_range.mpr (by omega))) hne
        have hsum_lt := Finset.sum_lt_sum hterm ⟨n - 1, Finset.mem_range.mpr (by omega), hlt⟩
        omega
      conv_lhs at hlast => rw [← hwt, eventHistoriesCount_numInternal_eq_numLabeledHistories]
      conv_rhs at hlast => rw [← hwh, eventHistoriesCount_numInternal_eq_numLabeledHistories]
      exact (numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating hn hbi hl).2.mp hlast

/-- **Discussion Corollary** (Section 4, L481): assuming
`SimultaneousBifurcatingMaxTotalConjecture`, for all `2 ≤ r` and `1 ≤ n`, `hammersleyTree n`
maximizes `numTiePermittingHistories` among all `n`-leaf at-most-$r$-furcating trees; when
`r = 2 ∨ n ≠ 3`, the maximizer is uniquely `hammersleyTree n` up to `toCanonTree` and strict
bifurcation. -/
theorem numTiePermittingHistories_le_hammersleyTree_of_conjecture
    (hConj : SimultaneousBifurcatingMaxTotalConjecture) {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {t : ReducedPlanarTree} (ht : IsAtMostRFurcating r t) (hl : t.numLeaves = n) :
    numTiePermittingHistories t ≤ numTiePermittingHistories (hammersleyTree n) ∧
      (r = 2 ∨ n ≠ 3 →
        (numTiePermittingHistories t = numTiePermittingHistories (hammersleyTree n) ↔
          toCanonTree t = toCanonTree (hammersleyTree n) ∧ IsStrictlyBifurcating t)) := by
  rw [simultaneousBifurcatingMaxTotalConjecture_iff] at hConj
  obtain ⟨B, hB, hlB, hB_max⟩ := exists_strictlyBifurcating_sim_maximizer hr hn
  have hle_B := hB_max t ht hl
  have hB_le := (hConj hn B hlB hB).1
  refine ⟨hle_B.trans hB_le, fun hsharp ↦ ⟨fun heq ↦ ?_, fun ⟨hcan, _⟩ ↦
    numTiePermittingHistories_eq_of_toCanonTree_eq hcan⟩⟩
  have hmax : ∀ s : ReducedPlanarTree, IsAtMostRFurcating r s → s.numLeaves = n →
      numTiePermittingHistories s ≤ numTiePermittingHistories t := fun s hsr hsl ↦ by
    have hsB := hB_max s hsr hsl; omega
  have hbi := isStrictlyBifurcating_of_sim_maximizer hr hn hsharp ht hl hmax
  exact ⟨(hConj hn t hl hbi).2.mp heq, hbi⟩

/-- Lifted Discussion Corollary on `AtMostRFurcatingTopology r n`. -/
theorem atMostRFurcatingTopology_numTiePermittingHistories_eq_iff_of_conjecture
    (hConj : SimultaneousBifurcatingMaxTotalConjecture) {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (T : AtMostRFurcatingTopology r n) :
    numTiePermittingHistories T.1.1.forgetLabels ≤ numTiePermittingHistories (hammersleyTree n) ∧
      (r = 2 ∨ n ≠ 3 →
        (numTiePermittingHistories T.1.1.forgetLabels =
            numTiePermittingHistories (hammersleyTree n) ↔
          toCanonTree T.1.1.forgetLabels = toCanonTree (hammersleyTree n) ∧
            IsStrictlyBifurcating T.1.1.forgetLabels)) :=
  numTiePermittingHistories_le_hammersleyTree_of_conjecture hConj hr hn T.2
    (numLeaves_forgetLabels_leafLabeledTopology T.1)

/-! ### 5. Figure 4 and Infinite `(2^k - 3, k)` Family -/

private lemma eventHistoriesCount_binaryNode_succ_of_treeHeight_eq
    {l u : ReducedPlanarTree} {m : ℕ} (hl : treeHeight l = m) (hu : treeHeight u = m) :
    eventHistoriesCount (binaryNode l u) (m + 1) =
      eventHistoriesCount l m * eventHistoriesCount u m := by
  have hli := treeHeight_le_numInternal l
  have hui := treeHeight_le_numInternal u
  rw [eventHistoriesCount_binaryNode]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hl, hu,
    min_eq_right (hl ▸ hli), min_eq_right (hu ▸ hui), Finset.Icc_self, Finset.sum_singleton,
    Nat.le_add_right, ↓reduceIte, Nat.choose_self, mul_one]

private lemma hammersleyTree_two_pow_spec :
    ∀ j : ℕ,
      treeHeight (hammersleyTree (2 ^ j)) = j ∧
      eventHistoriesCount (hammersleyTree (2 ^ j)) j = 1
  | 0 => by simp [hammersleyTree_one]
  | j + 1 => by
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hsplit : hammersleySplit (2 ^ (j + 1)) = 2 ^ j :=
      (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
    have ih := hammersleyTree_two_pow_spec j
    rw [hammersleyTree_of_ge_two (by omega), hsplit, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by omega]
    exact ⟨by rw [treeHeight_binaryNode, ih.1, max_self]; omega,
      by rw [eventHistoriesCount_binaryNode_succ_of_treeHeight_eq ih.1 ih.1, ih.2, mul_one]⟩

private lemma hammersleyTree_two_pow_sub_one_spec :
    ∀ {j : ℕ}, 2 ≤ j →
      treeHeight (hammersleyTree (2 ^ j - 1)) = j ∧
      eventHistoriesCount (hammersleyTree (2 ^ j - 1)) j = 1
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, _ => by
    rw [show 2 ^ 2 - 1 = 3 by decide]
    exact ⟨treeHeight_hammersleyTree_three, by simp⟩
  | j + 3, _ => by
    have hp : 4 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ j + 2)
    have hpow : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
    have hsplit : hammersleySplit (2 ^ (j + 3) - 1) = 2 ^ (j + 2) :=
      (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
    have ih1 := hammersleyTree_two_pow_spec (j + 2)
    have ih2 := hammersleyTree_two_pow_sub_one_spec (j := j + 2) (by omega)
    rw [hammersleyTree_of_ge_two (by omega), hsplit,
      show 2 ^ (j + 3) - 1 - 2 ^ (j + 2) = 2 ^ (j + 2) - 1 by omega]
    exact ⟨by rw [treeHeight_binaryNode, ih1.1, ih2.1, max_self]; omega,
      by rw [eventHistoriesCount_binaryNode_succ_of_treeHeight_eq ih1.1 ih2.1, ih1.2, ih2.2,
        mul_one]⟩

private lemma hammersleyTree_two_pow_sub_two_spec :
    ∀ {j : ℕ}, 3 ≤ j →
      treeHeight (hammersleyTree (2 ^ j - 2)) = j ∧
      eventHistoriesCount (hammersleyTree (2 ^ j - 2)) j = 2
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, hj => by omega
  | 3, _ => by
    have h2 : treeHeight (hammersleyTree 2) = 1 := (hammersleyTree_two_pow_spec 1).1
    have h4 : treeHeight (hammersleyTree 4) = 2 := (hammersleyTree_two_pow_spec 2).1
    have hsplit6 : hammersleySplit 6 = 2 :=
      (hammersleySplit_eq_two_pow_iff (j := 1) (by decide)).mpr (by decide)
    rw [show 2 ^ 3 - 2 = 6 by decide, hammersleyTree_of_ge_two (by decide), hsplit6,
      show 6 - 2 = 4 by decide]
    refine ⟨by rw [treeHeight_binaryNode, h2, h4]; decide, ?_⟩
    rw [eventHistoriesCount_binaryNode]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, h2, h4,
      numInternal_hammersleyTree (n := 2) (by decide),
      numInternal_hammersleyTree (n := 4) (by decide)]
    simp [eventHistoriesCount_hammersleyTree_two, eventHistoriesCount_hammersleyTree_four_two]
  | j + 4, _ => by
    have hp : 8 ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3 ≤ j + 3)
    have hpow : 2 ^ (j + 4) = 2 * 2 ^ (j + 3) := by ring
    have hsplit : hammersleySplit (2 ^ (j + 4) - 2) = 2 ^ (j + 3) :=
      (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
    have ih1 := hammersleyTree_two_pow_spec (j + 3)
    have ih2 := hammersleyTree_two_pow_sub_two_spec (j := j + 3) (by omega)
    rw [hammersleyTree_of_ge_two (by omega), hsplit,
      show 2 ^ (j + 4) - 2 - 2 ^ (j + 3) = 2 ^ (j + 3) - 2 by omega]
    exact ⟨by rw [treeHeight_binaryNode, ih1.1, ih2.1, max_self]; omega,
      by rw [eventHistoriesCount_binaryNode_succ_of_treeHeight_eq ih1.1 ih2.1, ih1.2, ih2.2,
        one_mul]⟩

private lemma hammersleyTree_two_pow_sub_three_spec :
    ∀ {j : ℕ}, 3 ≤ j →
      treeHeight (hammersleyTree (2 ^ j - 3)) = j ∧
      eventHistoriesCount (hammersleyTree (2 ^ j - 3)) j = 2
  | 0, hj => by omega
  | 1, hj => by omega
  | 2, hj => by omega
  | 3, _ => by
    have h2 : treeHeight (hammersleyTree 2) = 1 := (hammersleyTree_two_pow_spec 1).1
    have hsplit5 : hammersleySplit 5 = 2 :=
      (hammersleySplit_eq_two_pow_iff (j := 1) (by decide)).mpr (by decide)
    rw [show 2 ^ 3 - 3 = 5 by decide]
    refine ⟨?_, eventHistoriesCount_hammersleyTree_five_three⟩
    rw [hammersleyTree_of_ge_two (by decide), hsplit5, show 5 - 2 = 3 by decide,
      treeHeight_binaryNode, h2, treeHeight_hammersleyTree_three]
    decide
  | j + 4, _ => by
    have hp : 8 ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3 ≤ j + 3)
    have hpow : 2 ^ (j + 4) = 2 * 2 ^ (j + 3) := by ring
    have hsplit : hammersleySplit (2 ^ (j + 4) - 3) = 2 ^ (j + 3) :=
      (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
    have ih1 := hammersleyTree_two_pow_spec (j + 3)
    have ih2 := hammersleyTree_two_pow_sub_three_spec (j := j + 3) (by omega)
    rw [hammersleyTree_of_ge_two (by omega), hsplit,
      show 2 ^ (j + 4) - 3 - 2 ^ (j + 3) = 2 ^ (j + 3) - 3 by omega]
    exact ⟨by rw [treeHeight_binaryNode, ih1.1, ih2.1, max_self]; omega,
      by rw [eventHistoriesCount_binaryNode_succ_of_treeHeight_eq ih1.1 ih2.1, ih1.2, ih2.2,
        one_mul]⟩

/-- The Hammersley--Grimmett family member $T_2 = U_{2^k - 3}^*$ of the infinite non-uniqueness
family at $(n, z) = (2^k - 3, k)$ for $k \ge 4$. -/
def nonUniqueFamilyHG (k : ℕ) : ReducedPlanarTree :=
  hammersleyTree (2 ^ k - 3)

theorem nonUniqueFamilyHG_def (k : ℕ) :
    nonUniqueFamilyHG k = hammersleyTree (2 ^ k - 3) := by rfl

/-- The alternative strictly bifurcating tree $T_1 = U_{2^{k-1}-1}^* \oplus U_{2^{k-1}-2}^*$
in the infinite non-uniqueness family at $(n, z) = (2^k - 3, k)$ for $k \ge 4$. -/
def nonUniqueFamilyAlt (k : ℕ) : ReducedPlanarTree :=
  binaryNode (hammersleyTree (2 ^ (k - 1) - 1)) (hammersleyTree (2 ^ (k - 1) - 2))

theorem nonUniqueFamilyAlt_def (k : ℕ) :
    nonUniqueFamilyAlt k =
      binaryNode (hammersleyTree (2 ^ (k - 1) - 1)) (hammersleyTree (2 ^ (k - 1) - 2)) := by rfl

/-- Binary root decomposition of `nonUniqueFamilyHG k` for `4 ≤ k`. -/
theorem nonUniqueFamilyHG_eq_binaryNode {k : ℕ} (hk : 4 ≤ k) :
    nonUniqueFamilyHG k =
      binaryNode (hammersleyTree (2 ^ (k - 1))) (hammersleyTree (2 ^ (k - 1) - 3)) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hp : 8 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3 ≤ k - 1)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [hk_eq, Nat.pow_succ]
    ring
  have hsplit : hammersleySplit (2 ^ k - 3) = 2 ^ (k - 1) :=
    (hammersleySplit_eq_two_pow_iff (by omega)).mpr ⟨by omega, by omega⟩
  rw [nonUniqueFamilyHG_def, hammersleyTree_of_ge_two (by omega), hsplit,
    show 2 ^ k - 3 - 2 ^ (k - 1) = 2 ^ (k - 1) - 3 by omega]

/-- Infinite non-uniqueness family (`mainForArxiv.tex`, L456–458): for every `4 ≤ k`, both
`nonUniqueFamilyHG k` and `nonUniqueFamilyAlt k` are strictly bifurcating on `2 ^ k - 3` leaves,
have distinct canonical shapes `toCanonTree`, have height `k`, and both produce `2`
tie-permitting labeled histories with `k` events. -/
theorem nonUniqueFamily_spec {k : ℕ} (hk : 4 ≤ k) :
    IsStrictlyBifurcating (nonUniqueFamilyHG k) ∧
    IsStrictlyBifurcating (nonUniqueFamilyAlt k) ∧
    (nonUniqueFamilyHG k).numLeaves = 2 ^ k - 3 ∧
    (nonUniqueFamilyAlt k).numLeaves = 2 ^ k - 3 ∧
    toCanonTree (nonUniqueFamilyAlt k) ≠ toCanonTree (nonUniqueFamilyHG k) ∧
    treeHeight (nonUniqueFamilyHG k) = k ∧
    treeHeight (nonUniqueFamilyAlt k) = k ∧
    eventHistoriesCount (nonUniqueFamilyHG k) k = 2 ∧
    eventHistoriesCount (nonUniqueFamilyAlt k) k = 2 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hp : 8 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3 ≤ k - 1)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [hk_eq, Nat.pow_succ]
    ring
  have hbi_hg : IsStrictlyBifurcating (nonUniqueFamilyHG k) := by
    rw [nonUniqueFamilyHG_def]; exact isStrictlyBifurcating_hammersleyTree _
  have hbi_alt : IsStrictlyBifurcating (nonUniqueFamilyAlt k) := by
    rw [nonUniqueFamilyAlt_def, isStrictlyBifurcating_binaryNode_iff]
    exact ⟨isStrictlyBifurcating_hammersleyTree _, isStrictlyBifurcating_hammersleyTree _⟩
  have hl_hg : (nonUniqueFamilyHG k).numLeaves = 2 ^ k - 3 := by
    rw [nonUniqueFamilyHG_def]; exact numLeaves_hammersleyTree (by omega)
  have hl_alt : (nonUniqueFamilyAlt k).numLeaves = 2 ^ k - 3 := by
    rw [nonUniqueFamilyAlt_def, numLeaves_binaryNode,
      numLeaves_hammersleyTree (by omega), numLeaves_hammersleyTree (by omega)]
    omega
  have hcan_ne : toCanonTree (nonUniqueFamilyAlt k) ≠ toCanonTree (nonUniqueFamilyHG k) := by
    intro hcan
    rw [nonUniqueFamilyAlt_def, nonUniqueFamilyHG_eq_binaryNode hk,
      toCanonTree_binaryNode_eq_iff] at hcan
    rcases hcan with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      · have hL := numLeaves_eq_of_toCanonTree_eq h1
        rw [numLeaves_hammersleyTree (by omega), numLeaves_hammersleyTree (by omega)] at hL
        omega
  have hhg := hammersleyTree_two_pow_sub_three_spec (j := k) (by omega)
  have h1 := hammersleyTree_two_pow_sub_one_spec (j := k - 1) (by omega)
  have h2 := hammersleyTree_two_pow_sub_two_spec (j := k - 1) (by omega)
  have halt_ht : treeHeight (nonUniqueFamilyAlt k) = k := by
    rw [nonUniqueFamilyAlt_def, treeHeight_binaryNode, h1.1, h2.1, max_self]; omega
  have halt_E : eventHistoriesCount (nonUniqueFamilyAlt k) k = 2 := by
    rw [nonUniqueFamilyAlt_def]
    conv_lhs => arg 2; rw [hk_eq]
    rw [eventHistoriesCount_binaryNode_succ_of_treeHeight_eq h1.1 h2.1, h1.2, h2.2]
  exact ⟨hbi_hg, hbi_alt, hl_hg, hl_alt, hcan_ne, hhg.1, halt_ht, hhg.2, halt_E⟩

/-- Verification of Figure 4: at `(n, z) = (13, 4)`, Figure 4(A)
(`hammersleyTree 13 = nonUniqueFamilyHG 4`) and Figure 4(B)
(`binaryNode (hammersleyTree 7) (hammersleyTree 6) = nonUniqueFamilyAlt 4`) are strictly
bifurcating `13`-leaf trees with distinct canonical shapes, both producing `2` tie-permitting
labeled histories with `4` events. -/
theorem fig4_spec :
    IsStrictlyBifurcating (hammersleyTree 13) ∧
    IsStrictlyBifurcating (binaryNode (hammersleyTree 7) (hammersleyTree 6)) ∧
    (hammersleyTree 13).numLeaves = 13 ∧
    (binaryNode (hammersleyTree 7) (hammersleyTree 6)).numLeaves = 13 ∧
    toCanonTree (binaryNode (hammersleyTree 7) (hammersleyTree 6)) ≠
      toCanonTree (hammersleyTree 13) ∧
    eventHistoriesCount (hammersleyTree 13) 4 = 2 ∧
    eventHistoriesCount (binaryNode (hammersleyTree 7) (hammersleyTree 6)) 4 = 2 := by
  rcases nonUniqueFamily_spec (k := 4) (by decide) with
    ⟨h1, h2, h3, h4, h5, _, _, h8, h9⟩
  simp only [nonUniqueFamilyHG_def, nonUniqueFamilyAlt_def,
    show 2 ^ 4 - 3 = 13 by decide,
    show 2 ^ (4 - 1) - 1 = 7 by decide,
    show 2 ^ (4 - 1) - 2 = 6 by decide] at h1 h2 h3 h4 h5 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h8, h9⟩

end Papers.arxiv_2511_16799
