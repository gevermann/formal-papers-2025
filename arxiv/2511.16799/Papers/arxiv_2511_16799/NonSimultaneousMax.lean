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

public import Papers.arxiv_2511_16799.HammersleyArithmetic
public import Papers.arxiv_2511_16799.Bifurcatization
import all Papers.arxiv_2511_16799.Bifurcatization
public import Papers.arxiv_2511_16799.LabeledTopology
public import Papers.arxiv_2511_16799.SpecificNonSim

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Maximally Probable At-Most-$r$-Furcating Topologies (Non-Simultaneous)

This module formalizes Section 3.1.3 of Dickey and Rosenberg (`arXiv:2511.16799v1`), proving
that bifurcatization strictly increases the number of non-simultaneous labeled histories
(Lemma 6, Figure 3), identifying the Hammersley--Grimmett tree $U_n^*$ as the unique maximally
probable strictly bifurcating topology (Theorem 7), proving strict monotonicity of $N(U_n^*)$
for $n \ge 3$ (Proposition 8), and establishing the sharp optimality and uniqueness theorem for
at-most-$r$-furcating topologies together with the compiled $n = 3, r \ge 3$ uniqueness erratum
(Theorem 9).

## Main declarations

- `strictBifurcatizationHistoryInj`, `exists_linearExtension_child_lt_child₃`,
  `exists_history_notMem_range_bifurcatizationInj`,
  `numLabeledHistories_lt_of_isStrictBifurcatizationStep`,
  `numLabeledHistories_lt_of_transGen_isStrictBifurcatizationStep`: Lemma 6.
- `fig3A`, `fig3B`, `fig3HistoryA`, `fig3HistoryB`, `fig3_spec`: Figure 3.
- `numLabeledHistories_hammersleyTree`,
  `numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating`,
  `leafLabeledTopology_numLabeledHistories_le_hammersleyTree`: Theorem 7.
- `strictMonoOn_numLabeledHistories_hammersleyTree`: Proposition 8.
- `numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating`,
  `numLabeledHistories_eq_hammersleyTree_iff_of_isAtMostRFurcating`,
  `corolla_three_erratum_counterexample`: Theorem 9 and erratum.

## Source correspondence

Corresponds to Section 3.1.3 of Emily H. Dickey and Noah A. Rosenberg, *Labeled histories and
maximally probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`,
`mainForArxiv.tex`, lines 231–327, Figure 3 `fig3More_LH.eps`). All results rely solely on
standard Lean axioms.

## Formalization Notes

Theorem 9 (`\label{thm:bi_max_prob}`, `mainForArxiv.tex`, lines 311–326) asserts uniqueness of
the maximally probable at-most-$r$-furcating topology for all $r \ge 2$ and $n \ge 1$. For
$n = 3$ and $r \ge 3$, the 3-leaf corolla `ReducedPlanarTree.corolla 1` has
`numLabeledHistories (.corolla 1) = 1 = numLabeledHistories (hammersleyTree 3)`, violating
uniqueness; the proof step (ii) relies on Proposition 8, which holds only for $n^* \ge 3$ whereas
pendant-pruning `.corolla 1` yields $n^* = 2$. Uniqueness holds sharply for $r = 2 \lor n \ne 3$.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Lemma 6: Bifurcatization Increases `N(T)` -/

private lemma numInternal_eq_add_one_of_posetData {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    t'.numInternal = t.numInternal + 1 := by
  rw [← card_internalNode t', ← card_internalNode t, ← Fintype.card_option]
  exact Fintype.card_congr d.equiv.symm

private def optionFinInsertEquiv {n : ℕ} (p : Fin n) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => p.castSucc
    | some i => p.castSucc.succAbove i
  invFun j := if j = p.castSucc then none else some (p.predAbove j)
  left_inv o := by
    rcases o with _ | i
    · simp
    · simp [Fin.succAbove_ne]
  right_inv j := by
    by_cases hj : j = p.castSucc
    · simp [hj]
    · simp [hj]

private def optionHistoryToEquiv {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t)
    (p : Fin t.numInternal) : InternalNode t' ≃ Fin t'.numInternal :=
  d.equiv.symm.trans
    ((Equiv.optionCongr f.toEquiv).trans
      ((optionFinInsertEquiv p).trans (finCongr (numInternal_eq_add_one_of_posetData d).symm)))

private lemma optionHistoryToEquiv_none {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) (p : Fin t.numInternal) :
    optionHistoryToEquiv d f p (d.equiv none) =
      finCongr (numInternal_eq_add_one_of_posetData d).symm p.castSucc := by
  simp [optionHistoryToEquiv, optionFinInsertEquiv]

private lemma optionHistoryToEquiv_some {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) (p : Fin t.numInternal)
    (u : InternalNode t) :
    optionHistoryToEquiv d f p (d.equiv (some u)) =
      finCongr (numInternal_eq_add_one_of_posetData d).symm
        (p.castSucc.succAbove (f.toEquiv u)) := by
  simp [optionHistoryToEquiv, optionFinInsertEquiv]

private def buildBifurcatizedHistory {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) (p : Fin t.numInternal)
    (h_none_some : ∀ w : InternalNode t, IsAncestor d.parent w → p ≤ f.toEquiv w)
    (h_some_none : ∀ u : InternalNode t,
      IsAncestor u d.child₁ ∨ IsAncestor u d.child₂ → f.toEquiv u < p) :
    LabeledHistory t' where
  toEquiv := optionHistoryToEquiv d f p
  strictMono_ancestor a b hab hne := by
    obtain ⟨oa, rfl⟩ := d.equiv.surjective a
    obtain ⟨ob, rfl⟩ := d.equiv.surjective b
    rcases oa with _ | u <;> rcases ob with _ | w
    · exact False.elim (hne rfl)
    · rw [optionHistoryToEquiv_none, optionHistoryToEquiv_some, Fin.lt_def,
        finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def, Fin.lt_succAbove_iff_le_castSucc,
        Fin.castSucc_le_castSucc_iff]
      exact h_none_some w ((d.isAncestor_none_some w).mp hab)
    · rw [optionHistoryToEquiv_some, optionHistoryToEquiv_none, Fin.lt_def,
        finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def, Fin.succAbove_lt_iff_castSucc_lt,
        Fin.castSucc_lt_castSucc_iff]
      exact h_some_none u ((d.isAncestor_some_none u).mp hab)
    · rw [optionHistoryToEquiv_some, optionHistoryToEquiv_some, Fin.lt_def,
        finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def,
        (Fin.strictMono_succAbove _).lt_iff_lt]
      have huw : IsAncestor u w := (d.isAncestor_some_some u w).mp hab
      have hne' : u ≠ w := fun h ↦ hne (congrArg (d.equiv ∘ some) h)
      exact f.strictMono_ancestor u w huw hne'

/-- Explicit injection `LabeledHistory t ↪ LabeledHistory t'` for any bifurcatization poset
decomposition `d : StrictBifurcatizationPosetData t t'`. Places the newly created node
`d.equiv none` at rank `(f.toEquiv d.parent).castSucc` and shifts all original nodes with rank
`≥ f.toEquiv d.parent` up by `1` via `Fin.succAbove`. -/
def strictBifurcatizationHistoryInj {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    LabeledHistory t ↪ LabeledHistory t' where
  toFun f :=
    buildBifurcatizedHistory d f (f.toEquiv d.parent)
      (fun w hpw ↦ by
        by_cases hw : w = d.parent
        · subst hw; exact le_rfl
        · exact (f.strictMono_ancestor d.parent w hpw (Ne.symm hw)).le)
      (fun u hu ↦ by
        have hup : IsAncestor u d.parent := by
          rcases hu with h1 | h2
          · exact isAncestor_trans h1 d.child₁_anc_parent
          · exact isAncestor_trans h2 d.child₂_anc_parent
        have hne : u ≠ d.parent := by
          intro h
          subst h
          rcases hu with h1 | h2
          · exact d.child₁_ne_parent (isAncestor_antisymm d.child₁_anc_parent h1)
          · exact d.child₂_ne_parent (isAncestor_antisymm d.child₂_anc_parent h2)
        exact f.strictMono_ancestor u d.parent hup hne)
  inj' f₁ f₂ h := by
    have hnone := congrArg (fun g : LabeledHistory t' ↦ (g.toEquiv (d.equiv none)).1) h
    dsimp only [buildBifurcatizedHistory] at hnone
    rw [optionHistoryToEquiv_none, optionHistoryToEquiv_none, finCongr_apply_coe,
      finCongr_apply_coe, Fin.val_castSucc, Fin.val_castSucc] at hnone
    have hp : f₁.toEquiv d.parent = f₂.toEquiv d.parent := Fin.ext hnone
    refine LabeledHistory.ext (Equiv.ext fun u ↦ ?_)
    have hu := congrArg (fun g : LabeledHistory t' ↦ (g.toEquiv (d.equiv (some u))).1) h
    dsimp only [buildBifurcatizedHistory] at hu
    rw [optionHistoryToEquiv_some, optionHistoryToEquiv_some, finCongr_apply_coe,
      finCongr_apply_coe, ← hp] at hu
    exact (Fin.strictMono_succAbove _).injective (Fin.ext hu)

@[simp]
theorem strictBifurcatizationHistoryInj_apply_none {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) :
    ((strictBifurcatizationHistoryInj d f).toEquiv (d.equiv none)).1 =
      (f.toEquiv d.parent).1 := by
  simp [strictBifurcatizationHistoryInj, buildBifurcatizedHistory, optionHistoryToEquiv_none]

@[simp]
theorem strictBifurcatizationHistoryInj_apply_some {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) (u : InternalNode t) :
    ((strictBifurcatizationHistoryInj d f).toEquiv (d.equiv (some u))).1 =
      ((f.toEquiv d.parent).castSucc.succAbove (f.toEquiv u)).1 := by
  simp [strictBifurcatizationHistoryInj, buildBifurcatizedHistory, optionHistoryToEquiv_some]

theorem strictBifurcatizationHistoryInj_parent_eq_none_add_one {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') (f : LabeledHistory t) :
    ((strictBifurcatizationHistoryInj d f).toEquiv (d.equiv (some d.parent))).1 =
      ((strictBifurcatizationHistoryInj d f).toEquiv (d.equiv none)).1 + 1 := by
  simp [Fin.succAbove_castSucc_self]

/-- Existence of a linear extension `f₀ : LabeledHistory t` placing both merged non-leaf children
`d.child₁` and `d.child₂` strictly before the unmerged non-leaf sibling `d.child₃`, constructed
via `extend_partialOrder` (`Mathlib.Order.Extension.Linear`) and `Fintype.orderIsoFinOfCardEq`. -/
theorem exists_linearExtension_child_lt_child₃ {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    ∃ f₀ : LabeledHistory t,
      f₀.toEquiv d.child₁ < f₀.toEquiv d.child₃ ∧
      f₀.toEquiv d.child₂ < f₀.toEquiv d.child₃ := by
  let r (u v : InternalNode t) : Prop :=
    IsAncestor u v ∨ ((IsAncestor u d.child₁ ∨ IsAncestor u d.child₂) ∧ IsAncestor d.child₃ v)
  have hr_refl : ∀ u, r u u := fun u ↦ Or.inl (isAncestor_refl u)
  have hr_trans : ∀ u v w, r u v → r v w → r u w := by
    rintro u v w (huv | ⟨hu, hv3⟩) (hvw | ⟨hv, hw3⟩)
    · exact Or.inl (isAncestor_trans huv hvw)
    · refine Or.inr ⟨?_, hw3⟩
      rcases hv with h1 | h2
      · exact Or.inl (isAncestor_trans huv h1)
      · exact Or.inr (isAncestor_trans huv h2)
    · exact Or.inr ⟨hu, isAncestor_trans hv3 hvw⟩
    · exfalso
      rcases hv with h1 | h2
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans hv3 h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans hv3 h2)
  have hr_antisymm : ∀ u v, r u v → r v u → u = v := by
    rintro u v (huv | ⟨hu, hv3⟩) (hvu | ⟨hv, hu3⟩)
    · exact isAncestor_antisymm huv hvu
    · exfalso
      rcases hv with h1 | h2
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans (isAncestor_trans hu3 huv) h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans (isAncestor_trans hu3 huv) h2)
    · exfalso
      rcases hu with h1 | h2
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans (isAncestor_trans hv3 hvu) h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans (isAncestor_trans hv3 hvu) h2)
    · exfalso
      rcases hv with h1 | h2
      · exact d.not_isAncestor_child₃_child₁ (isAncestor_trans hv3 h1)
      · exact d.not_isAncestor_child₃_child₂ (isAncestor_trans hv3 h2)
  have instPO : IsPartialOrder (InternalNode t) r :=
    { refl := hr_refl, trans := hr_trans, antisymm := hr_antisymm }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder (InternalNode t) r instPO
  have : IsLinearOrder (InternalNode t) s := hs
  let instLin : LinearOrder (InternalNode t) :=
    { le := s
      le_refl := fun a ↦ refl_of s a
      le_trans := fun a b c hab hbc ↦ trans_of s hab hbc
      le_antisymm := fun a b hab hba ↦ antisymm_of s hab hba
      le_total := fun a b ↦ total_of s a b
      toDecidableLE := Classical.decRel s }
  let iso : InternalNode t ≃o Fin t.numInternal :=
    (@Fintype.orderIsoFinOfCardEq (InternalNode t) instLin _ t.numInternal
      (card_internalNode t)).symm
  have hlt_of_r : ∀ u v : InternalNode t, r u v → u ≠ v → iso u < iso v := fun u v huv hne ↦ by
    refine iso.strictMono ?_
    exact lt_of_le_of_ne (hrs u v huv) hne
  refine ⟨⟨iso.toEquiv, fun u v huv hne ↦ hlt_of_r u v (Or.inl huv) hne⟩, ?_, ?_⟩
  · exact hlt_of_r d.child₁ d.child₃
      (Or.inr ⟨Or.inl (isAncestor_refl _), isAncestor_refl _⟩) d.child₁_ne_child₃
  · exact hlt_of_r d.child₂ d.child₃
      (Or.inr ⟨Or.inr (isAncestor_refl _), isAncestor_refl _⟩) d.child₂_ne_child₃

/-- Witness `h₁ : LabeledHistory t'` lying strictly outside the range of
`strictBifurcatizationHistoryInj d`, built from `f₀` by inserting `d.equiv none` immediately
below `d.equiv (some d.child₃)` so that
`h₁ (equiv none) < h₁ (equiv (some child₃)) < h₁ (equiv (some parent))`. -/
theorem exists_history_notMem_range_bifurcatizationInj {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    ∃ h₁ : LabeledHistory t', h₁ ∉ Set.range (strictBifurcatizationHistoryInj d) := by
  obtain ⟨f₀, h13, h23⟩ := exists_linearExtension_child_lt_child₃ d
  let h₁ : LabeledHistory t' :=
    buildBifurcatizedHistory d f₀ (f₀.toEquiv d.child₃)
      (fun w hpw ↦ by
        have hcw : IsAncestor d.child₃ w := isAncestor_trans d.child₃_anc_parent hpw
        have hne : d.child₃ ≠ w := by
          rintro rfl
          exact d.child₃_ne_parent (isAncestor_antisymm d.child₃_anc_parent hpw)
        exact (f₀.strictMono_ancestor d.child₃ w hcw hne).le)
      (fun u hu ↦ by
        rcases hu with hu1 | hu2
        · by_cases huc : u = d.child₁
          · subst huc; exact h13
          · exact (f₀.strictMono_ancestor u d.child₁ hu1 huc).trans h13
        · by_cases huc : u = d.child₂
          · subst huc; exact h23
          · exact (f₀.strictMono_ancestor u d.child₂ hu2 huc).trans h23)
  refine ⟨h₁, ?_⟩
  rintro ⟨f, hf⟩
  have hnone := congrArg (fun g : LabeledHistory t' ↦ (g.toEquiv (d.equiv none)).1) hf
  have hpar := congrArg (fun g : LabeledHistory t' ↦ (g.toEquiv (d.equiv (some d.parent))).1) hf
  have hpar_f := strictBifurcatizationHistoryInj_parent_eq_none_add_one d f
  have h1_none : (h₁.toEquiv (d.equiv none)).1 = (f₀.toEquiv d.child₃).1 := by
    simp [h₁, buildBifurcatizedHistory, optionHistoryToEquiv_none]
  have hcp : f₀.toEquiv d.child₃ < f₀.toEquiv d.parent :=
    f₀.strictMono_ancestor d.child₃ d.parent d.child₃_anc_parent d.child₃_ne_parent
  have h1_par : (h₁.toEquiv (d.equiv (some d.parent))).1 = (f₀.toEquiv d.parent).1 + 1 := by
    simp only [h₁, buildBifurcatizedHistory, optionHistoryToEquiv_some, finCongr_apply_coe]
    rw [Fin.succAbove_castSucc_of_le _ _ hcp.le, Fin.val_succ]
  have hc_lt : (f₀.toEquiv d.child₃).1 < (f₀.toEquiv d.parent).1 := hcp
  omega

/-- Strict history-count increase across any `StrictBifurcatizationPosetData`. -/
theorem numLabeledHistories_lt_of_strictBifurcatizationPosetData {t t' : ReducedPlanarTree}
    (d : StrictBifurcatizationPosetData t t') :
    numLabeledHistories t < numLabeledHistories t' := by
  obtain ⟨h₁, hnot⟩ := exists_history_notMem_range_bifurcatizationInj d
  rw [numLabeledHistories_def, numLabeledHistories_def]
  exact Fintype.card_lt_of_injective_of_notMem (strictBifurcatizationHistoryInj d)
    (strictBifurcatizationHistoryInj d).injective hnot

/-- **Lemma 6**: every non-trivial bifurcatization step
strictly increases the number of non-simultaneous labeled histories, $N(T) < N(T')$. -/
theorem numLabeledHistories_lt_of_isStrictBifurcatizationStep {t t' : ReducedPlanarTree}
    (h : IsStrictBifurcatizationStep t t') :
    numLabeledHistories t < numLabeledHistories t' := by
  obtain ⟨v, hv⟩ := h
  exact numLabeledHistories_lt_of_strictBifurcatizationPosetData
    (strictBifurcatizationPosetData v hv)

/-- Iterated Lemma 6: any sequence of one or more non-trivial bifurcatization steps strictly
increases `numLabeledHistories`. -/
theorem numLabeledHistories_lt_of_transGen_isStrictBifurcatizationStep {t t' : ReducedPlanarTree}
    (h : Relation.TransGen IsStrictBifurcatizationStep t t') :
    numLabeledHistories t < numLabeledHistories t' := by
  induction h with
  | single hstep => exact numLabeledHistories_lt_of_isStrictBifurcatizationStep hstep
  | tail _ hstep ih =>
    exact lt_trans ih (numLabeledHistories_lt_of_isStrictBifurcatizationStep hstep)

/-! ### 2. Figure 3 -/

/-- Figure 3(A) tree $T$, matching Figure 2(A) (`fig2A`). -/
@[expose]
def fig3A : ReducedPlanarTree :=
  .node 1 fun i ↦ match i with
    | ⟨0, _⟩ => .node 1 fun _ ↦ .node 0 fun _ ↦ .leaf
    | ⟨1, _⟩ => .node 0 fun _ ↦ .leaf
    | ⟨_ + 2, _⟩ => .node 1 fun _ ↦ .leaf

/-- Figure 3(B) tree $T'$, matching Figure 2(B) (`fig2B`) obtained by bifurcatization at the node
labeled `5`. -/
@[expose]
def fig3B : ReducedPlanarTree :=
  .node 1 fun i ↦ match i with
    | ⟨0, _⟩ => .node 0 fun j ↦ match j with
      | ⟨0, _⟩ => .node 0 fun k ↦ match k with
        | ⟨0, _⟩ => .node 0 fun _ ↦ .leaf
        | ⟨_ + 1, _⟩ => .node 0 fun _ ↦ .leaf
      | ⟨_ + 1, _⟩ => .node 0 fun _ ↦ .leaf
    | ⟨1, _⟩ => .node 0 fun _ ↦ .leaf
    | ⟨_ + 2, _⟩ => .node 1 fun _ ↦ .leaf

private lemma numLeaves_fig3A : fig3A.numLeaves = 11 := by
  simp [fig3A, ReducedPlanarTree.numLeaves_node, ReducedPlanarTree.numLeaves_leaf,
    Fin.sum_univ_succ]

private lemma numLeaves_fig3B : fig3B.numLeaves = 11 := by
  simp [fig3B, ReducedPlanarTree.numLeaves_node, ReducedPlanarTree.numLeaves_leaf,
    Fin.sum_univ_succ]

private lemma numInternal_fig3A : fig3A.numInternal = 7 := by
  simp [fig3A, ReducedPlanarTree.numInternal_node, ReducedPlanarTree.numInternal_leaf,
    Fin.sum_univ_succ]

private lemma numInternal_fig3B : fig3B.numInternal = 8 := by
  simp [fig3B, ReducedPlanarTree.numInternal_node, ReducedPlanarTree.numInternal_leaf,
    Fin.sum_univ_succ]

private def fig3RankA : InternalNode fig3A → Fin 7
  | .inl () => 6
  | .inr ⟨⟨0, _⟩, .inl ()⟩ => 4
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inl ()⟩⟩ => 3
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨_, x⟩⟩⟩ => x.elim
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inl ()⟩⟩ => 1
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inr ⟨_, x⟩⟩⟩ => x.elim
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨2, _⟩, .inl ()⟩⟩ => 2
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨2, _⟩, .inr ⟨_, x⟩⟩⟩ => x.elim
  | .inr ⟨⟨1, _⟩, .inl ()⟩ => 0
  | .inr ⟨⟨1, _⟩, .inr ⟨_, x⟩⟩ => x.elim
  | .inr ⟨⟨2, _⟩, .inl ()⟩ => 5
  | .inr ⟨⟨2, _⟩, .inr ⟨_, x⟩⟩ => x.elim

private def fig3NodeA : Fin 7 → InternalNode fig3A
  | ⟨0, _⟩ => .inr ⟨1, .inl ()⟩
  | ⟨1, _⟩ => .inr ⟨0, .inr ⟨1, .inl ()⟩⟩
  | ⟨2, _⟩ => .inr ⟨0, .inr ⟨2, .inl ()⟩⟩
  | ⟨3, _⟩ => .inr ⟨0, .inr ⟨0, .inl ()⟩⟩
  | ⟨4, _⟩ => .inr ⟨0, .inl ()⟩
  | ⟨5, _⟩ => .inr ⟨2, .inl ()⟩
  | ⟨6, _⟩ => .inl ()

private def fig3RankB : InternalNode fig3B → Fin 8
  | .inl () => 7
  | .inr ⟨⟨0, _⟩, .inl ()⟩ => 5
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inl ()⟩⟩ => 4
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inl ()⟩⟩⟩ => 1
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨_, x⟩⟩⟩⟩ => x.elim
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inl ()⟩⟩⟩ => 2
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inr ⟨_, x⟩⟩⟩⟩ => x.elim
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inl ()⟩⟩ => 3
  | .inr ⟨⟨0, _⟩, .inr ⟨⟨1, _⟩, .inr ⟨_, x⟩⟩⟩ => x.elim
  | .inr ⟨⟨1, _⟩, .inl ()⟩ => 0
  | .inr ⟨⟨1, _⟩, .inr ⟨_, x⟩⟩ => x.elim
  | .inr ⟨⟨2, _⟩, .inl ()⟩ => 6
  | .inr ⟨⟨2, _⟩, .inr ⟨_, x⟩⟩ => x.elim

private def fig3NodeB : Fin 8 → InternalNode fig3B
  | ⟨0, _⟩ => .inr ⟨1, .inl ()⟩
  | ⟨1, _⟩ => .inr ⟨0, .inr ⟨0, .inr ⟨0, .inl ()⟩⟩⟩
  | ⟨2, _⟩ => .inr ⟨0, .inr ⟨0, .inr ⟨1, .inl ()⟩⟩⟩
  | ⟨3, _⟩ => .inr ⟨0, .inr ⟨1, .inl ()⟩⟩
  | ⟨4, _⟩ => .inr ⟨0, .inr ⟨0, .inl ()⟩⟩
  | ⟨5, _⟩ => .inr ⟨0, .inl ()⟩
  | ⟨6, _⟩ => .inr ⟨2, .inl ()⟩
  | ⟨7, _⟩ => .inl ()

private lemma fig3NodeA_fig3RankA (u : InternalNode fig3A) : fig3NodeA (fig3RankA u) = u := by
  rcases u with ⟨⟩ | ⟨i, u⟩
  · rfl
  · fin_cases i
    · rcases u with ⟨⟩ | ⟨j, v⟩
      · rfl
      · fin_cases j <;>
          · rcases v with ⟨⟩ | ⟨_, x⟩
            · rfl
            · exact x.elim
    · rcases u with ⟨⟩ | ⟨_, x⟩
      · rfl
      · exact x.elim
    · rcases u with ⟨⟩ | ⟨_, x⟩
      · rfl
      · exact x.elim

private lemma fig3RankA_fig3NodeA (i : Fin 7) : fig3RankA (fig3NodeA i) = i := by
  fin_cases i <;> rfl

private lemma fig3NodeB_fig3RankB (w : InternalNode fig3B) : fig3NodeB (fig3RankB w) = w := by
  rcases w with ⟨⟩ | ⟨i, w⟩
  · rfl
  · fin_cases i
    · rcases w with ⟨⟩ | ⟨j, v⟩
      · rfl
      · fin_cases j
        · rcases v with ⟨⟩ | ⟨k, z⟩
          · rfl
          · fin_cases k <;>
              · rcases z with ⟨⟩ | ⟨_, x⟩
                · rfl
                · exact x.elim
        · rcases v with ⟨⟩ | ⟨_, x⟩
          · rfl
          · exact x.elim
    · rcases w with ⟨⟩ | ⟨_, x⟩
      · rfl
      · exact x.elim
    · rcases w with ⟨⟩ | ⟨_, x⟩
      · rfl
      · exact x.elim

private lemma fig3RankB_fig3NodeB (i : Fin 8) : fig3RankB (fig3NodeB i) = i := by
  fin_cases i <;> rfl

private lemma isAncestor_fig3A_iff (i j : Fin 7) :
    IsAncestor (fig3NodeA i) (fig3NodeA j) ↔
      i = j ∨ j = 6 ∨ (j = 4 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) := by
  constructor
  · intro h
    fin_cases i <;> fin_cases j <;>
      first | decide | simp [fig3A, fig3NodeA] at h
  · rintro (rfl | rfl | ⟨rfl, rfl | rfl | rfl⟩)
    · exact isAncestor_refl _
    · exact (isAncestor_root_right _).mpr trivial
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩

private lemma isAncestor_fig3B_iff (i j : Fin 8) :
    IsAncestor (fig3NodeB i) (fig3NodeB j) ↔
      i = j ∨ j = 7 ∨ (j = 5 ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4)) ∨
        (j = 4 ∧ (i = 1 ∨ i = 2)) := by
  constructor
  · intro h
    fin_cases i <;> fin_cases j <;>
      first | decide | simp [fig3B, fig3NodeB] at h
  · rintro (rfl | rfl | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact isAncestor_refl _
    · exact (isAncestor_root_right _).mpr trivial
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_root_right _).mpr trivial⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_inr_inr _ _).mpr
        ⟨rfl, (isAncestor_root_right _).mpr trivial⟩⟩
    · exact (isAncestor_inr_inr _ _).mpr ⟨rfl, (isAncestor_inr_inr _ _).mpr
        ⟨rfl, (isAncestor_root_right _).mpr trivial⟩⟩

/-- Labeled history of `fig3A` matching the 1-based labels `1..7` in Figure 3(A)
(`fig3More_LH.eps`). -/
def fig3HistoryA : LabeledHistory fig3A where
  toEquiv :=
    let e : InternalNode fig3A ≃ Fin 7 :=
      { toFun := fig3RankA
        invFun := fig3NodeA
        left_inv := fig3NodeA_fig3RankA
        right_inv := fig3RankA_fig3NodeA }
    e.trans (finCongr numInternal_fig3A.symm)
  strictMono_ancestor u v huv hne := by
    rw [← fig3NodeA_fig3RankA u, ← fig3NodeA_fig3RankA v] at huv hne ⊢
    generalize fig3RankA u = i at huv hne ⊢
    generalize fig3RankA v = j at huv hne ⊢
    have hanc := (isAncestor_fig3A_iff i j).mp huv
    have hij : i ≠ j := fun h ↦ hne (congrArg fig3NodeA h)
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def,
      fig3RankA_fig3NodeA, fig3RankA_fig3NodeA]
    rcases hanc with rfl | rfl | ⟨rfl, h1 | h2 | h3⟩
    · exact False.elim (hij rfl)
    · exact lt_of_le_of_ne (Fin.le_last i) hij
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide

/-- Labeled history of `fig3B` matching the 1-based labels `1..8` in Figure 3(B)
(`fig3More_LH.eps`), with the newly added internal node $k$ labeled `5` (`4 : Fin 8`). -/
def fig3HistoryB : LabeledHistory fig3B where
  toEquiv :=
    let e : InternalNode fig3B ≃ Fin 8 :=
      { toFun := fig3RankB
        invFun := fig3NodeB
        left_inv := fig3NodeB_fig3RankB
        right_inv := fig3RankB_fig3NodeB }
    e.trans (finCongr numInternal_fig3B.symm)
  strictMono_ancestor u v huv hne := by
    rw [← fig3NodeB_fig3RankB u, ← fig3NodeB_fig3RankB v] at huv hne ⊢
    generalize fig3RankB u = i at huv hne ⊢
    generalize fig3RankB v = j at huv hne ⊢
    have hanc := (isAncestor_fig3B_iff i j).mp huv
    have hij : i ≠ j := fun h ↦ hne (congrArg fig3NodeB h)
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe, ← Fin.lt_def,
      fig3RankB_fig3NodeB, fig3RankB_fig3NodeB]
    rcases hanc with rfl | rfl | ⟨rfl, h1 | h2 | h3 | h4⟩ | ⟨rfl, h1 | h2⟩
    · exact False.elim (hij rfl)
    · exact lt_of_le_of_ne (Fin.le_last i) hij
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h1]; decide
    · rw [h2]; decide

private lemma predAbove_4_succAbove_4 (i : Fin 7) :
    (4 : Fin 7).predAbove ((4 : Fin 8).succAbove i) = i := by
  fin_cases i <;> decide

private lemma succAbove_4_predAbove_4 {j : Fin 8} (hj : j ≠ 4) :
    (4 : Fin 8).succAbove ((4 : Fin 7).predAbove j) = j := by
  revert j hj
  decide

private def fig3EquivTo : Option (InternalNode fig3A) → InternalNode fig3B
  | none => fig3NodeB 4
  | some u => fig3NodeB ((4 : Fin 8).succAbove (fig3RankA u))

private def fig3EquivInv : InternalNode fig3B → Option (InternalNode fig3A)
  | w => if fig3RankB w = 4 then none else some (fig3NodeA ((4 : Fin 7).predAbove (fig3RankB w)))

private lemma fig3Equiv_left_inv (o : Option (InternalNode fig3A)) :
    fig3EquivInv (fig3EquivTo o) = o := by
  rcases o with _ | u
  · simp [fig3EquivTo, fig3EquivInv, fig3RankB_fig3NodeB]
  · rw [← fig3NodeA_fig3RankA u]
    generalize fig3RankA u = i
    have hne : (4 : Fin 8).succAbove i ≠ 4 := Fin.succAbove_ne 4 i
    simp [fig3EquivTo, fig3EquivInv, fig3RankB_fig3NodeB, fig3RankA_fig3NodeA, hne,
      predAbove_4_succAbove_4]

private lemma fig3Equiv_right_inv (w : InternalNode fig3B) :
    fig3EquivTo (fig3EquivInv w) = w := by
  rw [← fig3NodeB_fig3RankB w]
  generalize fig3RankB w = j
  by_cases hj : j = 4
  · rw [hj]; simp [fig3EquivInv, fig3EquivTo, fig3RankB_fig3NodeB]
  · simp [fig3EquivInv, fig3EquivTo, fig3RankB_fig3NodeB, fig3RankA_fig3NodeA, hj,
      succAbove_4_predAbove_4 hj]

/-- Ancestor-poset decomposition of the Figure 3 bifurcatization step `fig3A → fig3B` matching
the choice of merged cherries (`2` and `3` merged under `5`, leaving `4` unmerged). -/
def fig3PosetData : StrictBifurcatizationPosetData fig3A fig3B where
  equiv :=
    { toFun := fig3EquivTo
      invFun := fig3EquivInv
      left_inv := fig3Equiv_left_inv
      right_inv := fig3Equiv_right_inv }
  parent := fig3NodeA 4
  child₁ := fig3NodeA 1
  child₂ := fig3NodeA 2
  child₃ := fig3NodeA 3
  isAncestor_some_some u w := by
    rw [← fig3NodeA_fig3RankA u, ← fig3NodeA_fig3RankA w]
    generalize fig3RankA u = i
    generalize fig3RankA w = j
    dsimp only [Equiv.coe_fn_mk, fig3EquivTo]
    rw [fig3RankA_fig3NodeA, fig3RankA_fig3NodeA]
    fin_cases i <;> fin_cases j <;>
      simp [isAncestor_fig3A_iff, isAncestor_fig3B_iff, Fin.succAbove]
  isAncestor_none_some w := by
    rw [← fig3NodeA_fig3RankA w]
    generalize fig3RankA w = j
    dsimp only [Equiv.coe_fn_mk, fig3EquivTo]
    rw [fig3RankA_fig3NodeA]
    fin_cases j <;> simp [isAncestor_fig3A_iff, isAncestor_fig3B_iff, Fin.succAbove]
  isAncestor_some_none u := by
    rw [← fig3NodeA_fig3RankA u]
    generalize fig3RankA u = i
    dsimp only [Equiv.coe_fn_mk, fig3EquivTo]
    rw [fig3RankA_fig3NodeA]
    fin_cases i <;> simp [isAncestor_fig3A_iff, isAncestor_fig3B_iff, Fin.succAbove]
  child₁_anc_parent := (isAncestor_fig3A_iff 1 4).mpr (by decide)
  child₂_anc_parent := (isAncestor_fig3A_iff 2 4).mpr (by decide)
  child₃_anc_parent := (isAncestor_fig3A_iff 3 4).mpr (by decide)
  child₁_ne_parent := fun h ↦ by have := congrArg fig3RankA h; simp [fig3RankA_fig3NodeA] at this
  child₂_ne_parent := fun h ↦ by have := congrArg fig3RankA h; simp [fig3RankA_fig3NodeA] at this
  child₃_ne_parent := fun h ↦ by have := congrArg fig3RankA h; simp [fig3RankA_fig3NodeA] at this
  child₁_ne_child₃ := fun h ↦ by have := congrArg fig3RankA h; simp [fig3RankA_fig3NodeA] at this
  child₂_ne_child₃ := fun h ↦ by have := congrArg fig3RankA h; simp [fig3RankA_fig3NodeA] at this
  parent_anc_of_child₃_strict_anc w hanc hne := by
    rw [← fig3NodeA_fig3RankA w] at hanc hne ⊢
    generalize fig3RankA w = j at hanc hne ⊢
    rw [isAncestor_fig3A_iff] at hanc ⊢
    rcases hanc with h3 | rfl | ⟨rfl, _⟩
    · exact False.elim (hne (congrArg fig3NodeA h3.symm))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  not_isAncestor_child₃_child₁ := by rw [isAncestor_fig3A_iff]; decide
  not_isAncestor_child₃_child₂ := by rw [isAncestor_fig3A_iff]; decide
  not_isAncestor_child₁_child₃ := by rw [isAncestor_fig3A_iff]; decide
  not_isAncestor_child₂_child₃ := by rw [isAncestor_fig3A_iff]; decide

private lemma val_succAbove_finCongr {m n : ℕ} (h : m = n) (p x : Fin m) :
    ((finCongr h p).castSucc.succAbove (finCongr h x)).1 = (p.castSucc.succAbove x).1 := by
  subst h
  rfl

/-- Verification of Figure 3: `fig3HistoryB` is
the exact image of `fig3HistoryA` under the Lemma 6 injection `strictBifurcatizationHistoryInj`,
with `numLabeledHistories fig3A < numLabeledHistories fig3B`. -/
theorem fig3_spec :
    fig3A = fig2A ∧
    fig3B = fig2B ∧
    fig3A.numLeaves = 11 ∧
    fig3B.numLeaves = 11 ∧
    fig3A.numInternal = 7 ∧
    fig3B.numInternal = 8 ∧
    IsStrictBifurcatizationStep fig3A fig3B ∧
    strictBifurcatizationHistoryInj fig3PosetData fig3HistoryA = fig3HistoryB ∧
    numLabeledHistories fig3A < numLabeledHistories fig3B := by
  have hA : fig3A = fig2A := by
    refine congrArg (ReducedPlanarTree.node 1) (funext fun i ↦ ?_)
    fin_cases i
    · refine congrArg (ReducedPlanarTree.node 1) (funext fun _ ↦ ?_)
      change ReducedPlanarTree.node 0 (fun _ ↦ .leaf) = _
      rw [← ReducedPlanarTree.corolla_def 0]
      rfl
    · change ReducedPlanarTree.node 0 (fun _ ↦ .leaf) = _
      rw [← ReducedPlanarTree.corolla_def 0]
      rfl
    · change ReducedPlanarTree.node 1 (fun _ ↦ .leaf) = _
      rw [← ReducedPlanarTree.corolla_def 1]
      rfl
  have hB : fig3B = fig2B := by
    refine congrArg (ReducedPlanarTree.node 1) (funext fun i ↦ ?_)
    fin_cases i
    · refine congrArg (ReducedPlanarTree.node 0) (funext fun j ↦ ?_)
      fin_cases j
      · refine congrArg (ReducedPlanarTree.node 0) (funext fun k ↦ ?_)
        fin_cases k <;>
          · change ReducedPlanarTree.node 0 (fun _ ↦ .leaf) = _
            rw [← ReducedPlanarTree.corolla_def 0]
            rfl
      · change ReducedPlanarTree.node 0 (fun _ ↦ .leaf) = _
        rw [← ReducedPlanarTree.corolla_def 0]
        rfl
    · change ReducedPlanarTree.node 0 (fun _ ↦ .leaf) = _
      rw [← ReducedPlanarTree.corolla_def 0]
      rfl
    · change ReducedPlanarTree.node 1 (fun _ ↦ .leaf) = _
      rw [← ReducedPlanarTree.corolla_def 1]
      rfl
  have hstep : IsStrictBifurcatizationStep fig3A fig3B := by
    rw [hA, hB]
    exact fig2_spec.2.2.2.2.2.2.2.2.2.2.2.1
  have hinj : strictBifurcatizationHistoryInj fig3PosetData fig3HistoryA = fig3HistoryB := by
    refine LabeledHistory.ext (Equiv.ext fun w ↦ Fin.ext ?_)
    rw [← fig3NodeB_fig3RankB w]
    generalize fig3RankB w = j
    by_cases hj : j = 4
    · rw [hj]
      have hnone : fig3NodeB 4 = fig3PosetData.equiv none := rfl
      rw [hnone, strictBifurcatizationHistoryInj_apply_none]
      simp only [fig3PosetData, fig3HistoryA, fig3HistoryB, Equiv.trans_apply, Equiv.coe_fn_mk,
        finCongr_apply_coe, fig3RankA_fig3NodeA]
      rfl
    · have hsome : fig3NodeB j =
          fig3PosetData.equiv (some (fig3NodeA ((4 : Fin 7).predAbove j))) := by
        dsimp only [fig3PosetData, Equiv.coe_fn_mk, fig3EquivTo]
        rw [fig3RankA_fig3NodeA,
          show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl, Fin.succAbove_predAbove hj]
      rw [hsome, strictBifurcatizationHistoryInj_apply_some]
      simp only [fig3PosetData, fig3HistoryA, fig3HistoryB, Equiv.trans_apply, Equiv.coe_fn_mk,
        fig3RankA_fig3NodeA]
      rw [val_succAbove_finCongr]
      dsimp only [fig3EquivTo]
      rw [finCongr_apply_coe, fig3RankB_fig3NodeB, fig3RankA_fig3NodeA]
      rfl
  refine ⟨hA, hB, numLeaves_fig3A, numLeaves_fig3B, numInternal_fig3A, numInternal_fig3B,
    hstep, hinj, numLabeledHistories_lt_of_isStrictBifurcatizationStep hstep⟩

/-! ### 3. Theorem 7: Maximally Probable Strictly Bifurcating Trees -/

/-- For every `1 ≤ n`, the number of non-simultaneous labeled histories of `hammersleyTree n`
equals `hgHistoryCount n`. -/
theorem numLabeledHistories_hammersleyTree :
    ∀ {n : ℕ}, 1 ≤ n → numLabeledHistories (hammersleyTree n) = hgHistoryCount n
  | 0, hn => by omega
  | 1, _ => by rw [hammersleyTree_one, numLabeledHistories_leaf, hgHistoryCount_one]
  | n + 2, _ => by
    have hm2 : 2 ≤ n + 2 := by omega
    have ha1 : 1 ≤ hammersleySplit (n + 2) := one_le_hammersleySplit hm2
    have ha_lt : hammersleySplit (n + 2) < n + 2 := hammersleySplit_lt_of_ge_two hm2
    have hb1 : 1 ≤ n + 2 - hammersleySplit (n + 2) := sub_hammersleySplit_pos_of_ge_two hm2
    have hb_lt : n + 2 - hammersleySplit (n + 2) < n + 2 := by omega
    have iha : numLabeledHistories (hammersleyTree (hammersleySplit (n + 2))) =
        hgHistoryCount (hammersleySplit (n + 2)) :=
      numLabeledHistories_hammersleyTree ha1
    have ihb : numLabeledHistories (hammersleyTree (n + 2 - hammersleySplit (n + 2))) =
        hgHistoryCount (n + 2 - hammersleySplit (n + 2)) :=
      numLabeledHistories_hammersleyTree hb1
    rw [hammersleyTree_of_ge_two hm2, numLabeledHistories_binaryNode,
      numInternal_hammersleyTree ha1, numInternal_hammersleyTree hb1, iha, ihb,
      hgHistoryCount_of_ge_two hm2]
    have hsum :
        hammersleySplit (n + 2) - 1 + (n + 2 - hammersleySplit (n + 2) - 1) = n + 2 - 2 := by
      omega
    rw [hsum]
termination_by n => n

/-- **Theorem 7**: for every `1 ≤ n`, `hammersleyTree n` uniquely
maximizes `numLabeledHistories` (up to `toCanonTree` equality) among all `n`-leaf strictly
bifurcating trees. -/
theorem numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ReducedPlanarTree},
      IsStrictlyBifurcating t → t.numLeaves = n →
      numLabeledHistories t ≤ numLabeledHistories (hammersleyTree n) ∧
        (numLabeledHistories t = numLabeledHistories (hammersleyTree n) ↔
          toCanonTree t = toCanonTree (hammersleyTree n))
  | 0, hn, _, _, _ => by omega
  | 1, hn, t, _, hl => by
    have ht1 : t = .leaf := (ReducedPlanarTree.numLeaves_eq_one_iff t).mp hl
    subst ht1
    rw [hammersleyTree_one]
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  | 2, hn, t, _, hl => by
    have ht2 : t = .corolla 0 := (ReducedPlanarTree.numLeaves_eq_two_iff t).mp hl
    have hh2 : hammersleyTree 2 = .corolla 0 := by
      rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_two,
        hammersleyTree_one, binaryNode_def, ReducedPlanarTree.corolla_def]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [ht2, hh2]
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  | n + 3, hn, t, ht, hl => by
    set m := n + 3
    have hm3 : 3 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hne : t ≠ .leaf := by
      intro h
      rw [h, ReducedPlanarTree.numLeaves_leaf] at hl
      omega
    obtain ⟨l, r, rfl, hbl, hbr⟩ := exists_binaryNode_of_isStrictlyBifurcating hne ht
    rw [numLeaves_binaryNode] at hl
    have ha1 : 1 ≤ l.numLeaves := l.numLeaves_pos
    have hb1 : 1 ≤ r.numLeaves := r.numLeaves_pos
    have ha_lt : l.numLeaves < m := by omega
    have hb_lt : r.numLeaves < m := by omega
    have ihl := numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating ha1 hbl rfl
    have ihr := numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating hb1 hbr rfl
    rw [numLabeledHistories_hammersleyTree ha1] at ihl
    rw [numLabeledHistories_hammersleyTree hb1] at ihr
    have hwl : l.numInternal = l.numLeaves - 1 := by
      have h := numLeaves_eq_of_isStrictlyRFurcating hbl
      omega
    have hwr : r.numInternal = r.numLeaves - 1 := by
      have h := numLeaves_eq_of_isStrictlyRFurcating hbr
      omega
    have hN : numLabeledHistories (binaryNode l r) =
        Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l *
          numLabeledHistories r := by
      rw [numLabeledHistories_binaryNode, hwl, hwr,
        show l.numLeaves - 1 + (r.numLeaves - 1) = m - 2 by omega]
    have h_mul_le :
        numLabeledHistories (binaryNode l r) ≤
          Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
            hgHistoryCount r.numLeaves := by
      rw [hN]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ihl.1) ihr.1
    have h_split_le := hgHistoryCount_split_le (by omega : 2 ≤ m) ha1 hb1 hl
    rw [numLabeledHistories_hammersleyTree hn]
    refine ⟨h_mul_le.trans h_split_le, ?_⟩
    constructor
    · intro heq
      have heq_mid :
          Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
              hgHistoryCount r.numLeaves = hgHistoryCount m := by omega
      have hsplit_eq :
          (l.numLeaves = hammersleySplit m ∧ r.numLeaves = m - hammersleySplit m) ∨
            (l.numLeaves = m - hammersleySplit m ∧ r.numLeaves = hammersleySplit m) := by
        by_contra hnot
        have hlt := hgHistoryCount_split_lt_of_ne_split hm3 ha1 hb1 hl hnot
        omega
      have hprod_eq :
          Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l * numLabeledHistories r =
            Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
              hgHistoryCount r.numLeaves := by omega
      have hC_pos : 0 < Nat.choose (m - 2) (l.numLeaves - 1) := Nat.choose_pos (by omega)
      have ha_pos : 0 < hgHistoryCount l.numLeaves := hgHistoryCount_pos l.numLeaves
      have hb_pos : 0 < hgHistoryCount r.numLeaves := hgHistoryCount_pos r.numLeaves
      have hl_eq : numLabeledHistories l = hgHistoryCount l.numLeaves := by
        by_contra hne_l
        have hl_lt : numLabeledHistories l < hgHistoryCount l.numLeaves :=
          lt_of_le_of_ne ihl.1 hne_l
        have h1 :
            Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l <
              Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves :=
          Nat.mul_lt_mul_of_pos_left hl_lt hC_pos
        have h2 :
            Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l *
                numLabeledHistories r <
              Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
                hgHistoryCount r.numLeaves := by
          calc Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l *
                  numLabeledHistories r
              ≤ Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l *
                  hgHistoryCount r.numLeaves :=
                Nat.mul_le_mul_left _ ihr.1
            _ < Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
                  hgHistoryCount r.numLeaves :=
                Nat.mul_lt_mul_of_pos_right h1 hb_pos
        omega
      have hr_eq : numLabeledHistories r = hgHistoryCount r.numLeaves := by
        by_contra hne_r
        have hr_lt : numLabeledHistories r < hgHistoryCount r.numLeaves :=
          lt_of_le_of_ne ihr.1 hne_r
        have hpos_left :
            0 < Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves :=
          Nat.mul_pos hC_pos ha_pos
        have h2 :
            Nat.choose (m - 2) (l.numLeaves - 1) * numLabeledHistories l *
                numLabeledHistories r <
              Nat.choose (m - 2) (l.numLeaves - 1) * hgHistoryCount l.numLeaves *
                hgHistoryCount r.numLeaves := by
          rw [hl_eq]
          exact Nat.mul_lt_mul_of_pos_left hr_lt hpos_left
        omega
      have hcan_l := ihl.2.mp hl_eq
      have hcan_r := ihr.2.mp hr_eq
      rw [hammersleyTree_of_ge_two (by omega : 2 ≤ m), toCanonTree_binaryNode_eq_iff]
      rcases hsplit_eq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
      · have hb_eq' : r.numLeaves = m - l.numLeaves := by omega
        rw [← ha_eq, ← hb_eq']
        exact Or.inl ⟨hcan_l, hcan_r⟩
      · have hb_eq' : r.numLeaves = hammersleySplit m := hb_eq
        have ha_eq' : l.numLeaves = m - hammersleySplit m := ha_eq
        rw [← ha_eq', ← hb_eq']
        exact Or.inr ⟨hcan_l, hcan_r⟩
    · intro hcan
      rw [← numLabeledHistories_hammersleyTree hm1]
      exact numLabeledHistories_eq_of_toCanonTree_eq hcan
termination_by n => n

/-- Theorem 7 lifted to `LeafLabeledTopology n`. -/
theorem leafLabeledTopology_numLabeledHistories_le_hammersleyTree {n : ℕ} (hn : 1 ≤ n)
    (T : LeafLabeledTopology n) (hT : IsStrictlyBifurcating T.1.forgetLabels) :
    numLabeledHistories T.1.forgetLabels ≤ numLabeledHistories (hammersleyTree n) ∧
      (numLabeledHistories T.1.forgetLabels = numLabeledHistories (hammersleyTree n) ↔
        toCanonTree T.1.forgetLabels = toCanonTree (hammersleyTree n)) :=
  numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating hn hT
    (numLeaves_forgetLabels_leafLabeledTopology T)

/-! ### 4. Proposition 8: Strict Monotonicity of $N(U_n^*)$ -/

/-- Stepwise strict monotonicity of $N(U_n^*)$ for `3 ≤ n`. -/
theorem numLabeledHistories_hammersleyTree_lt_succ {n : ℕ} (hn : 3 ≤ n) :
    numLabeledHistories (hammersleyTree n) < numLabeledHistories (hammersleyTree (n + 1)) := by
  rw [numLabeledHistories_hammersleyTree (by omega),
    numLabeledHistories_hammersleyTree (by omega)]
  exact hgHistoryCount_lt_succ hn

/-- **Proposition 8**: `fun n ↦ numLabeledHistories (hammersleyTree n)`
is strictly monotonically increasing for `3 ≤ n`. -/
theorem strictMonoOn_numLabeledHistories_hammersleyTree :
    StrictMonoOn (fun n ↦ numLabeledHistories (hammersleyTree n)) (Set.Ici 3) := by
  intro a ha b hb hab
  dsimp only
  rw [numLabeledHistories_hammersleyTree (le_trans (by decide) ha),
    numLabeledHistories_hammersleyTree (le_trans (by decide) hb)]
  exact strictMonoOn_hgHistoryCount ha hb hab

private lemma hgHistoryCount_lt_of_lt_of_ge_four {a b : ℕ}
    (ha : 2 ≤ a) (hb : 4 ≤ b) (hab : a < b) :
    hgHistoryCount a < hgHistoryCount b := by
  rcases (show a = 2 ∨ 3 ≤ a by omega) with rfl | ha3
  · rw [hgHistoryCount_two]
    have h4 : hgHistoryCount 4 ≤ hgHistoryCount b :=
      strictMonoOn_hgHistoryCount.monotoneOn (by decide) (by change 3 ≤ b; omega) hb
    rw [hgHistoryCount_four] at h4
    omega
  · exact strictMonoOn_hgHistoryCount ha3 (by change 3 ≤ b; omega) hab

/-! ### 5. Theorem 9 and the $n = 3, r \ge 3$ Uniqueness Erratum -/

private lemma numLabeledHistories_le_hammersleyTree_of_isBifurcatable {n : ℕ} (hn : 1 ≤ n)
    {t : ReducedPlanarTree} (hb : IsBifurcatable t) (hl : t.numLeaves = n) :
    numLabeledHistories t ≤ numLabeledHistories (hammersleyTree n) ∧
      (¬ IsStrictlyBifurcating t → n ≠ 3 →
        numLabeledHistories t < numLabeledHistories (hammersleyTree n)) := by
  by_cases hbi : IsStrictlyBifurcating t
  · refine ⟨(numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating hn hbi hl).1,
      fun hnot _ ↦ False.elim (hnot hbi)⟩
  · have hn3 : 3 ≤ n := by
      by_contra hlt
      rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
      · exact hbi (by
          change IsStrictlyRFurcating 2 t
          rw [(ReducedPlanarTree.numLeaves_eq_one_iff t).mp hl, isStrictlyRFurcating_leaf]
          trivial)
      · exact hbi (by
          change IsStrictlyRFurcating 2 t
          rw [(ReducedPlanarTree.numLeaves_eq_two_iff t).mp hl, ReducedPlanarTree.corolla_def,
            isStrictlyRFurcating_node]
          exact ⟨rfl, fun _ ↦ (isStrictlyRFurcating_leaf 2).mpr trivial⟩)
    obtain ⟨t', hpr, hbi', _, hlt_leaves, hN_eq, _⟩ :=
      exists_pendantPruned_bifurcating_of_isBifurcatable hb
    have hnot_lt := hlt_leaves hbi
    have ht'_ne : t' ≠ .leaf := by
      have hw_eq := (histories_eq_of_isPendantPrunedAll hpr).1
      intro ht'_leaf
      rw [ht'_leaf, ReducedPlanarTree.numInternal_leaf] at hw_eq
      cases ht_eq : t with
      | leaf => rw [ht_eq, ReducedPlanarTree.numLeaves_leaf] at hl; omega
      | node k cs => rw [ht_eq, ReducedPlanarTree.numInternal_node] at hw_eq; omega
    have ht'_ge2 : 2 ≤ t'.numLeaves := by
      cases ht'_eq : t' with
      | leaf => exact False.elim (ht'_ne ht'_eq)
      | node k cs =>
        have h := ReducedPlanarTree.arity_le_numLeaves_node k cs
        omega
    have hle_t' := (numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating
      (by omega : 1 ≤ t'.numLeaves) hbi' rfl).1
    rw [numLabeledHistories_hammersleyTree (by omega : 1 ≤ t'.numLeaves)] at hle_t'
    rw [numLabeledHistories_hammersleyTree hn, ← hN_eq]
    refine ⟨?_, fun _ hne3 ↦ ?_⟩
    · rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
      · have h2 : t'.numLeaves = 2 := by omega
        rw [h2, hgHistoryCount_two] at hle_t'
        rw [hgHistoryCount_three]
        exact hle_t'
      · exact le_of_lt (lt_of_le_of_lt hle_t'
          (hgHistoryCount_lt_of_lt_of_ge_four ht'_ge2 hn4 (by omega)))
    · have hn4 : 4 ≤ n := by omega
      exact lt_of_le_of_lt hle_t' (hgHistoryCount_lt_of_lt_of_ge_four ht'_ge2 hn4 (by omega))

/-- **Theorem 9 (optimality)**: for all $r \ge 2$ and $n \ge 1$,
every at-most-$r$-furcating tree `t` with `n` leaves has at most
`numLabeledHistories (hammersleyTree n)` non-simultaneous labeled histories, with strict
inequality whenever `t` is non-bifurcatable. -/
theorem numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) {t : ReducedPlanarTree}
    (ht : IsAtMostRFurcating r t) (hl : t.numLeaves = n) :
    numLabeledHistories t ≤ numLabeledHistories (hammersleyTree n) ∧
      (¬ IsBifurcatable t → numLabeledHistories t < numLabeledHistories (hammersleyTree n)) := by
  by_cases hb : IsBifurcatable t
  · exact ⟨(numLabeledHistories_le_hammersleyTree_of_isBifurcatable hn hb hl).1,
      fun hnot ↦ False.elim (hnot hb)⟩
  · obtain ⟨t', htr, hb', _, hl'⟩ := exists_bifurcatable_transGen hr ht hb
    have hlt := numLabeledHistories_lt_of_transGen_isStrictBifurcatizationStep htr
    have hle := (numLabeledHistories_le_hammersleyTree_of_isBifurcatable hn hb' (hl'.trans hl)).1
    exact ⟨(lt_of_lt_of_le hlt hle).le, fun _ ↦ lt_of_lt_of_le hlt hle⟩

/-- **Theorem 9 (sharp uniqueness repair)**: for $r \ge 2$, $n \ge 1$,
and $r = 2 \lor n \ne 3$, an $n$-leaf at-most-$r$-furcating tree attains the maximum
`numLabeledHistories (hammersleyTree n)` if and only if it is strictly bifurcating and has the
canonical unlabeled shape `toCanonTree (hammersleyTree n)`. -/
theorem numLabeledHistories_eq_hammersleyTree_iff_of_isAtMostRFurcating {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hsharp : r = 2 ∨ n ≠ 3) {t : ReducedPlanarTree}
    (ht : IsAtMostRFurcating r t) (hl : t.numLeaves = n) :
    numLabeledHistories t = numLabeledHistories (hammersleyTree n) ↔
      toCanonTree t = toCanonTree (hammersleyTree n) ∧ IsStrictlyBifurcating t := by
  constructor
  · intro heq
    have hbi : IsStrictlyBifurcating t := by
      rcases hsharp with rfl | hne3
      · exact (isStrictlyBifurcating_iff_isAtMostRFurcating_two t).mpr ht
      · by_cases hb : IsBifurcatable t
        · by_contra hnot
          have hlt := (numLabeledHistories_le_hammersleyTree_of_isBifurcatable hn hb hl).2
            hnot hne3
          omega
        · have hlt :=
            (numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating hr hn ht hl).2 hb
          omega
    exact ⟨(numLabeledHistories_le_hammersleyTree_of_isStrictlyBifurcating hn hbi hl).2.mp heq,
      hbi⟩
  · rintro ⟨hcan, _⟩
    exact numLabeledHistories_eq_of_toCanonTree_eq hcan

/-- Lifted Theorem 9 optimality on `AtMostRFurcatingTopology r n` for all `2 ≤ r` and `1 ≤ n`. -/
theorem atMostRFurcatingTopology_numLabeledHistories_le_hammersleyTree {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (T : AtMostRFurcatingTopology r n) :
    numLabeledHistories T.1.1.forgetLabels ≤ numLabeledHistories (hammersleyTree n) :=
  (numLabeledHistories_le_hammersleyTree_of_isAtMostRFurcating hr hn T.2
    (numLeaves_forgetLabels_leafLabeledTopology T.1)).1

/-- Lifted Theorem 9 sharp uniqueness on `AtMostRFurcatingTopology r n` for `r = 2 ∨ n ≠ 3`. -/
theorem atMostRFurcatingTopology_numLabeledHistories_eq_iff {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hsharp : r = 2 ∨ n ≠ 3)
    (T : AtMostRFurcatingTopology r n) :
    numLabeledHistories T.1.1.forgetLabels = numLabeledHistories (hammersleyTree n) ↔
      toCanonTree T.1.1.forgetLabels = toCanonTree (hammersleyTree n) ∧
        IsStrictlyBifurcating T.1.1.forgetLabels :=
  numLabeledHistories_eq_hammersleyTree_iff_of_isAtMostRFurcating hr hn hsharp T.2
    (numLeaves_forgetLabels_leafLabeledTopology T.1)

/-- Compiled erratum counterexample for Theorem 9: at `n = 3` and
every `3 ≤ r`, the non-bifurcating 3-leaf corolla `ReducedPlanarTree.corolla 1` achieves the same
maximum labeled-history count `1` as `hammersleyTree 3`. -/
theorem corolla_three_erratum_counterexample {r : ℕ} (hr : 3 ≤ r) :
    IsAtMostRFurcating r (.corolla 1) ∧
    (ReducedPlanarTree.corolla 1).numLeaves = 3 ∧
    ¬ IsStrictlyBifurcating (.corolla 1) ∧
    toCanonTree (.corolla 1) ≠ toCanonTree (hammersleyTree 3) ∧
    numLabeledHistories (.corolla 1) = numLabeledHistories (hammersleyTree 3) ∧
    numLabeledHistories (.corolla 1) = 1 := by
  have hr_c : IsAtMostRFurcating r (.corolla 1) := by
    rw [ReducedPlanarTree.corolla_def, isAtMostRFurcating_node]
    exact ⟨hr, fun _ ↦ (isAtMostRFurcating_leaf r).mpr trivial⟩
  have hl_c : (ReducedPlanarTree.corolla 1).numLeaves = 3 := ReducedPlanarTree.numLeaves_corolla 1
  have hnot_bi : ¬ IsStrictlyBifurcating (.corolla 1) := by
    change ¬ IsStrictlyRFurcating 2 (.corolla 1)
    rw [ReducedPlanarTree.corolla_def, isStrictlyRFurcating_node]
    omega
  have hcan_ne : toCanonTree (.corolla 1) ≠ toCanonTree (hammersleyTree 3) := by
    intro hcan
    have hw := numInternal_eq_of_toCanonTree_eq hcan
    rw [ReducedPlanarTree.numInternal_corolla, numInternal_hammersleyTree (by decide)] at hw
    omega
  have hN_c : numLabeledHistories (.corolla 1) = 1 := numLabeledHistories_corolla 1
  have hN_h : numLabeledHistories (hammersleyTree 3) = 1 := by
    rw [numLabeledHistories_hammersleyTree (by decide), hgHistoryCount_three]
  exact ⟨hr_c, hl_c, hnot_bi, hcan_ne, hN_c.trans hN_h.symm, hN_c⟩

/-- Lifted erratum counterexample on `AtMostRFurcatingTopology r 3` via
`canonicalAtMostRTopology`. -/
theorem corolla_three_atMostRTopology_erratum {r : ℕ} (hr : 3 ≤ r) :
    let c : AtMostRFurcatingTopology r 3 :=
      canonicalAtMostRTopology (ReducedPlanarTree.corolla 1)
        (ReducedPlanarTree.numLeaves_corolla 1)
        (corolla_three_erratum_counterexample hr).1
    let u : AtMostRFurcatingTopology r 3 :=
      canonicalAtMostRTopology (hammersleyTree 3) (numLeaves_hammersleyTree (by decide))
        ((isAtMostRFurcating_of_isStrictlyRFurcating
          (isStrictlyBifurcating_hammersleyTree 3)).mono (by omega))
    c ≠ u ∧
    ¬ IsStrictlyBifurcating c.1.1.forgetLabels ∧
    toCanonTree c.1.1.forgetLabels ≠ toCanonTree u.1.1.forgetLabels ∧
    numLabeledHistories c.1.1.forgetLabels = numLabeledHistories u.1.1.forgetLabels := by
  intro c u
  have hex := corolla_three_erratum_counterexample hr
  have hcan_ne : toCanonTree c.1.1.forgetLabels ≠ toCanonTree u.1.1.forgetLabels := by
    simpa [c, u] using hex.2.2.2.1
  refine ⟨fun hcu ↦ hcan_ne (congrArg (fun x ↦ toCanonTree x.1.1.forgetLabels) hcu), ?_,
    hcan_ne, ?_⟩
  · simpa [c] using hex.2.2.1
  · simpa [c, u] using hex.2.2.2.2.1

end Papers.arxiv_2511_16799
