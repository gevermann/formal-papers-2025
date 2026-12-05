module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.SubcubeConversion
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander closure, lower bound against subcube-like protocols, and bipartite CNF refutation

This module formalizes Section 3.4, Section 3.5, and Appendix B of arXiv:2507.12124:

## Main definitions

* `LabeledTree`: rooted finite-branching tree with node labels (`lem:tech-exp-closure`).
* `ClosureTree`: tree of monotone expander closures on a `ProtocolTree`.

## Main results

* `exists_tree_expander_closure`: tree-monotone expander closure lemma (`lem:tech-exp-closure`,
  Appendix B).
* `exists_protocol_expander_closure`: paired expander closures `Cl^X`, `Cl^Y` on a subcube-like
  protocol (`lem:expander-closure`, Section 3.4).
* `clause_falsify_prob_le_of_not_mem_closure`: single-leaf bound when a clause lies outside
  `J_ℓ` (`cl:not-in-intersection`).
* `subcube_protocol_error_bound`: lower bound against `γ`-subcube-like protocols on bipartite
  expander CNFs (`lemma:subcube_protocol_error`, Section 3.4).
* `bipartite_cnf_communication_bound`: main theorem for bipartite expander CNFs
  (`thm:bipartite-main`, Sections 3 and 3.5).
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Communication Cslib.Probability

/-! ### Core single-step maximum-cardinality expander closure (`appendix.tex:86-127`) -/

section SingleClosure

/-- Single-step maximum-cardinality closure extending `T_u` to a subset `T_v ⊆ Fin m` of size at
most `r` satisfying `|N_G(T_v) \ S_v| ≤ β Δ |T_v|`. -/
private theorem exists_next_closure {m n r Δ : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    {T_u : Finset (Fin m)} {S_v : Finset (Fin n)}
    (hTu_card : T_u.card ≤ r)
    (hTu_nb : ((G.neighborsSet T_u \ S_v).card : ℝ) ≤ β * Δ * T_u.card) :
    ∃ T_v : Finset (Fin m),
      T_u ⊆ T_v ∧ T_v.card ≤ r ∧
      ((G.neighborsSet T_v \ S_v).card : ℝ) ≤ β * Δ * T_v.card ∧
      (α - β) * Δ * T_v.card ≤ S_v.card ∧
      ∀ T' : Finset (Fin m), T_u ⊆ T' → T'.card ≤ r →
        ((G.neighborsSet T' \ S_v).card : ℝ) ≤ β * Δ * T'.card → T'.card ≤ T_v.card := by
  classical
  let C : Finset (Finset (Fin m)) := Finset.univ.filter fun T ↦
    T_u ⊆ T ∧ T.card ≤ r ∧ ((G.neighborsSet T \ S_v).card : ℝ) ≤ β * Δ * T.card
  have hCne : C.Nonempty :=
    ⟨T_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl, hTu_card, hTu_nb⟩⟩
  obtain ⟨T_v, hTv_mem, hTv_max⟩ := Finset.exists_max_image C Finset.card hCne
  obtain ⟨hsub, hcard, hnb⟩ := (Finset.mem_filter.mp hTv_mem).2
  have hexp := hG.card_neighborsSet_ge hcard
  have hcover : (G.neighborsSet T_v).card ≤ (G.neighborsSet T_v \ S_v).card + S_v.card := by
    calc (G.neighborsSet T_v).card
        ≤ (G.neighborsSet T_v \ S_v ∪ S_v).card :=
          Finset.card_le_card fun x hx ↦ by
            by_cases hxS : x ∈ S_v
            · exact Finset.mem_union_right _ hxS
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      _ ≤ (G.neighborsSet T_v \ S_v).card + S_v.card := Finset.card_union_le _ _
  have hcoverR : ((G.neighborsSet T_v).card : ℝ) ≤
      (G.neighborsSet T_v \ S_v).card + S_v.card := by exact_mod_cast hcover
  have hsize : (α - β) * Δ * T_v.card ≤ S_v.card := by linarith
  refine ⟨T_v, hsub, hcard, hnb, hsize, fun T' h1 h2 h3 ↦
    hTv_max T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)⟩

/-- Full `(r, Δ, βΔ)`-expansion of `G - T_v - N_G(T_v) - S_v` for a maximal closure `T_v` when
`|S_v| ≤ ((α - β)^2 / (2α - β)) * r * Δ`. -/
private theorem isExpander_deleteClosure_of_max {m n r Δ : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α)
    {T_u T_v : Finset (Fin m)} {S_v : Finset (Fin n)}
    (hsub : T_u ⊆ T_v)
    (hnb : ((G.neighborsSet T_v \ S_v).card : ℝ) ≤ β * Δ * T_v.card)
    (hsize : (α - β) * Δ * T_v.card ≤ S_v.card)
    (hmax : ∀ T' : Finset (Fin m), T_u ⊆ T' → T'.card ≤ r →
      ((G.neighborsSet T' \ S_v).card : ℝ) ≤ β * Δ * T'.card → T'.card ≤ T_v.card)
    (hS : (S_v.card : ℝ) ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ) :
    (G.deleteClosure T_v S_v).IsExpander r Δ β := by
  rw [BipartiteGraph.isExpander_iff]
  refine ⟨fun u ↦ ?_, fun U hU ↦ ?_⟩
  · rw [BipartiteGraph.deleteClosure_neighbors]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hG.card_neighbors_le u.1)
  by_contra hlt
  push Not at hlt
  set T : Finset (Fin m) := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTcard : T.card = U.card := Finset.card_map _
  have hTle : T.card ≤ r := hTcard ▸ hU
  have hdisj : Disjoint T_v T := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.2
  have hTne : T.Nonempty := by
    by_contra hemp
    have h0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    rw [← hTcard, h0, Nat.cast_zero, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) ((G.deleteClosure T_v S_v).neighborsSet U).card]
  have hdel_eq : (G.deleteClosure T_v S_v).neighborsSet U =
      G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v) :=
    BipartiteGraph.neighborsSet_deleteClosure G T_v S_v U
  rw [hdel_eq, ← hTcard] at hlt
  have hG_T : α * Δ * T.card ≤ (G.neighborsSet T).card := hG.card_neighborsSet_ge hTle
  have hcov_T : (G.neighborsSet T).card ≤
      (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card +
      (G.neighborsSet T_v \ S_v).card + S_v.card := by
    have hsub1 : G.neighborsSet T ⊆
        (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)) ∪ (G.neighborsSet T_v \ S_v) ∪ S_v := by
      intro x hx
      by_cases hxS : x ∈ S_v
      · exact Finset.mem_union_right _ hxS
      · by_cases hxTv : x ∈ G.neighborsSet T_v
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxTv, hxS⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hx, by simp [hxTv, hxS]⟩))
    exact (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcov_TR : ((G.neighborsSet T).card : ℝ) ≤
      (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card +
      (G.neighborsSet T_v \ S_v).card + S_v.card := by exact_mod_cast hcov_T
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have h2αβ : 0 < 2 * α - β := by linarith
  have hΔ_pos : (0 : ℝ) < Δ := by
    by_contra hΔ0
    have hΔeq : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp hΔ0) (Nat.cast_nonneg Δ)
    rw [hΔeq, mul_zero, zero_mul] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card]
  have hT_bound : (α - β) * Δ * T.card < β * Δ * T_v.card + S_v.card := by linarith
  have hTv_mul : β * Δ * T_v.card ≤ (β / (α - β)) * S_v.card := by
    have h1 := mul_le_mul_of_nonneg_left hsize (div_nonneg hβ0.le hαβ.le)
    have h2 : β / (α - β) * ((α - β) * Δ * T_v.card) = β * Δ * T_v.card := by
      field_simp [hαβ.ne']
    linarith
  have hT_strict : (α - β) ^ 2 * Δ * T.card < α * S_v.card := by
    have h1 : (α - β) * Δ * T.card < (α / (α - β)) * S_v.card := by
      have h2 : β / (α - β) * S_v.card + S_v.card = α / (α - β) * S_v.card := by
        field_simp [hαβ.ne']; ring
      linarith
    have h3 := mul_lt_mul_of_pos_left h1 hαβ
    have h4 : (α - β) * (α / (α - β) * S_v.card) = α * S_v.card := by
      field_simp [hαβ.ne']
    nlinarith
  have hTv_strict : (α - β) ^ 2 * Δ * T_v.card ≤ (α - β) * S_v.card := by
    have h1 := mul_le_mul_of_nonneg_left hsize hαβ.le
    nlinarith
  have hunion_lt : (α - β) ^ 2 * Δ * ((T_v ∪ T).card : ℝ) < (2 * α - β) * S_v.card := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    linarith
  have hS_mul : (2 * α - β) * S_v.card ≤ (α - β) ^ 2 * Δ * r := by
    have h1 := mul_le_mul_of_nonneg_left hS h2αβ.le
    have h2 : (2 * α - β) * ((α - β) ^ 2 / (2 * α - β) * r * Δ) = (α - β) ^ 2 * Δ * r := by
      field_simp [h2αβ.ne']
    linarith
  have hunion_card_lt : ((T_v ∪ T).card : ℝ) < r := by
    have hpos : 0 < (α - β) ^ 2 * Δ := by positivity
    nlinarith
  have hunion_card_le : (T_v ∪ T).card ≤ r := by
    exact_mod_cast hunion_card_lt.le
  -- Bound `|N_G(T_v ∪ T) \ S_v| ≤ β Δ |T_v ∪ T|`
  have hnb_union : ((G.neighborsSet (T_v ∪ T) \ S_v).card : ℝ) ≤ β * Δ * (T_v ∪ T).card := by
    have hsub_nb : G.neighborsSet (T_v ∪ T) \ S_v ⊆
        (G.neighborsSet T_v \ S_v) ∪ (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)) := by
      intro x hx
      rw [BipartiteGraph.neighborsSet_union, Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx with ⟨hxTv | hxT, hxS⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv, hxS⟩)
      · by_cases hxTv' : x ∈ G.neighborsSet T_v
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv', hxS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxT, by simp [hxTv', hxS]⟩)
    have hc : ((G.neighborsSet (T_v ∪ T) \ S_v).card : ℝ) ≤
        (G.neighborsSet T_v \ S_v).card + (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card := by
      exact_mod_cast (Finset.card_le_card hsub_nb).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    linarith
  have hle_max := hmax (T_v ∪ T) (hsub.trans Finset.subset_union_left) hunion_card_le hnb_union
  rw [Finset.card_union_of_disjoint hdisj] at hle_max
  have hTpos : 0 < T.card := hTne.card_pos
  omega

/-- Singleton `(1, Δ, βΔ)`-expansion of `G - T_v - N_G(T_v) - S_v` for a maximal closure `T_v`
under the weaker size condition `|S_v| ≤ (α - β) * (r / 2) * Δ` (with `r ≥ 1`), which in
particular covers `d ≤ α ^ 2 * r * Δ / 4` at `β = α / 2` for all `0 < α ≤ 1`. -/
private theorem isExpander_one_deleteClosure_of_max {m n r Δ : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hr : 1 ≤ r)
    (hβα : β < α)
    {T_u T_v : Finset (Fin m)} {S_v : Finset (Fin n)}
    (hsub : T_u ⊆ T_v)
    (hnb : ((G.neighborsSet T_v \ S_v).card : ℝ) ≤ β * Δ * T_v.card)
    (hsize : (α - β) * Δ * T_v.card ≤ S_v.card)
    (hmax : ∀ T' : Finset (Fin m), T_u ⊆ T' → T'.card ≤ r →
      ((G.neighborsSet T' \ S_v).card : ℝ) ≤ β * Δ * T'.card → T'.card ≤ T_v.card)
    (hS : (S_v.card : ℝ) ≤ (α - β) * (r : ℝ) / 2 * Δ) :
    ∀ i : Fin m, i ∉ T_v → β * Δ ≤ (G.neighbors i \ (G.neighborsSet T_v ∪ S_v)).card := by
  intro i hi
  by_contra hlt
  push Not at hlt
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have hΔ_pos : (0 : ℝ) < Δ := by
    by_contra hΔ0
    have hΔeq : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp hΔ0) (Nat.cast_nonneg Δ)
    rw [hΔeq, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) (G.neighbors i \ (G.neighborsSet T_v ∪ S_v)).card]
  have hTv_half : (T_v.card : ℝ) ≤ (r : ℝ) / 2 := by
    have h1 : (α - β) * Δ * T_v.card ≤ (α - β) * Δ * ((r : ℝ) / 2) := by linarith
    have hpos : 0 < (α - β) * Δ := mul_pos hαβ hΔ_pos
    nlinarith
  have hTv_succ : (T_v ∪ {i}).card ≤ r := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hi),
      Finset.card_singleton]
    have h2Tv : 2 * T_v.card ≤ r := by
      have : (2 * T_v.card : ℝ) ≤ r := by linarith
      exact_mod_cast this
    omega
  have hnb_union : ((G.neighborsSet (T_v ∪ {i}) \ S_v).card : ℝ) ≤ β * Δ * (T_v ∪ {i}).card := by
    have hsub_nb : G.neighborsSet (T_v ∪ {i}) \ S_v ⊆
        (G.neighborsSet T_v \ S_v) ∪ (G.neighbors i \ (G.neighborsSet T_v ∪ S_v)) := by
      intro x hx
      rw [BipartiteGraph.neighborsSet_union, BipartiteGraph.neighborsSet_singleton,
        Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx with ⟨hxTv | hxi, hxS⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv, hxS⟩)
      · by_cases hxTv' : x ∈ G.neighborsSet T_v
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv', hxS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxi, by simp [hxTv', hxS]⟩)
    have hc : ((G.neighborsSet (T_v ∪ {i}) \ S_v).card : ℝ) ≤
        (G.neighborsSet T_v \ S_v).card + (G.neighbors i \ (G.neighborsSet T_v ∪ S_v)).card := by
      exact_mod_cast (Finset.card_le_card hsub_nb).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hi),
      Finset.card_singleton, Nat.cast_add, Nat.cast_one]
    linarith
  have hle_max := hmax (T_v ∪ {i}) (hsub.trans Finset.subset_union_left) hTv_succ hnb_union
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hi),
    Finset.card_singleton] at hle_max
  omega

end SingleClosure

/-! ### Tree-monotone expander closure (`lem:tech-exp-closure` & `lem:expander-closure`) -/

section TreeClosure

/-- A finite-branching rooted tree whose nodes carry labels of type `α` (`lem:tech-exp-closure`). -/
inductive LabeledTree (α : Type*) where
  /-- A tree node with label `label` and child subtrees `children`. -/
  | node (label : α) (children : List (LabeledTree α))

namespace LabeledTree

/-- The label at the root of a `LabeledTree`. -/
def rootLabel {α : Type*} : LabeledTree α → α
  | node a _ => a

/-- A `LabeledTree (Finset (Fin n))` is monotone with bound `d` when every child's label contains
its parent's label and every node has cardinality at most `d` (`appendix.tex:93-97`). -/
def IsMonotoneBound {n : ℕ} (d : ℕ) : LabeledTree (Finset (Fin n)) → Prop
  | node S cs =>
      S.card ≤ d ∧ ∀ c ∈ cs, S ⊆ c.rootLabel ∧ c.IsMonotoneBound d

/-- Structural validity of a closure tree `T_tree : LabeledTree (Finset (Fin m))` aligned 1-to-1
with a label tree `S_tree : LabeledTree (Finset (Fin n))`, satisfying all conditions of
`lem:tech-exp-closure`: (a) `(r, Δ, βΔ)`-expansion of `G - T_u - N_G(T_u) - S_u`, (b) monotonicity
`T_u ⊆ T_v` (with `S_u = S_v → T_u = T_v`), and (c) `(α - β) * Δ * |T_u| ≤ d`. -/
def IsClosureFor {m n : ℕ} (G : BipartiteGraph (Fin m) (Fin n)) (r Δ d : ℕ) (α β : ℝ) :
    LabeledTree (Finset (Fin n)) → LabeledTree (Finset (Fin m)) → Prop
  | node S csS, node T csT =>
      (G.deleteClosure T S).IsExpander r Δ β ∧
      (α - β) * Δ * T.card ≤ d ∧
      csS.length = csT.length ∧
      ∀ (i : ℕ) (hiS : i < csS.length) (hiT : i < csT.length),
        let cS := csS[i]'hiS
        let cT := csT[i]'hiT
        T ⊆ cT.rootLabel ∧ (cS.rootLabel = S → cT.rootLabel = T) ∧
        IsClosureFor G r Δ d α β cS cT
termination_by tS _ => sizeOf tS
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hiS)
  simp only [node.sizeOf_spec]
  omega

/-- Helper: inductive construction of a closure tree starting from any valid parent state
`(S_u, T_u)`. -/
private theorem exists_closure_from {m n r Δ d : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (hd : (d : ℝ) ≤ (α - β) ^ 2 * r * Δ / 4)
    (tS : LabeledTree (Finset (Fin n))) : tS.IsMonotoneBound d →
      ∀ (T_prev : Finset (Fin m)),
        T_prev.card ≤ r →
        ((G.neighborsSet T_prev \ tS.rootLabel).card : ℝ) ≤ β * Δ * T_prev.card →
        ∃ tT : LabeledTree (Finset (Fin m)),
          T_prev ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_prev tS.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_prev.card ≤ d) → tT.rootLabel = T_prev) ∧
          IsClosureFor G r Δ d α β tS tT := by
  classical
  match tS with
  | node S csS =>
    intro hmono T_prev hTcard hTnb
    rw [IsMonotoneBound] at hmono
    obtain ⟨hSd, hcs_mono⟩ := hmono
    have hαβ : 0 < α - β := sub_pos.mpr hβα
    have h2αβ : 0 < 2 * α - β := by linarith
    have hd_sharp : (S.card : ℝ) ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ := by
      have hS_le_d : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
      have hcoef : (α - β) ^ 2 / 4 ≤ (α - β) ^ 2 / (2 * α - β) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) h2αβ
        linarith
      calc (S.card : ℝ) ≤ d := hS_le_d
        _ ≤ (α - β) ^ 2 * r * Δ / 4 := hd
        _ = ((α - β) ^ 2 / 4) * r * Δ := by ring
        _ ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg r)) (Nat.cast_nonneg Δ)
    by_cases hkeep : (G.deleteClosure T_prev S).IsExpander r Δ β ∧ (α - β) * Δ * T_prev.card ≤ d
    · -- Keep `T_prev` unchanged at this node and recurse on children
      have hrec : ∀ c ∈ csS, ∃ tT : LabeledTree (Finset (Fin m)),
          T_prev ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_prev c.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_prev.card ≤ d) → tT.rootLabel = T_prev) ∧
          IsClosureFor G r Δ d α β c tT := by
        intro c hc
        have hnb_c : ((G.neighborsSet T_prev \ c.rootLabel).card : ℝ) ≤ β * Δ * T_prev.card := by
          have hsub : G.neighborsSet T_prev \ c.rootLabel ⊆ G.neighborsSet T_prev \ S :=
            Finset.sdiff_subset_sdiff subset_rfl (hcs_mono c hc).1
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hTnb
        exact exists_closure_from hG hβ0 hβα hα1 hd c (hcs_mono c hc).2 T_prev hTcard hnb_c
      choose fT hfT using hrec
      let csT : List (LabeledTree (Finset (Fin m))) := csS.attach.map fun ⟨c, hc⟩ ↦ fT c hc
      refine ⟨node T_prev csT, subset_rfl, fun _ ↦ rfl, ?_⟩
      rw [IsClosureFor]
      refine ⟨hkeep.1, hkeep.2, by simp [csT], fun i hiS hiT ↦ ?_⟩
      have hci : csT[i]'hiT = fT (csS[i]'hiS) (List.getElem_mem hiS) := by
        simp [csT]
      rw [hci]
      obtain ⟨hsub_i, hkeep_i, hcl_i⟩ := hfT (csS[i]'hiS) (List.getElem_mem hiS)
      exact ⟨hsub_i, fun heq ↦ hkeep_i (heq ▸ hkeep), hcl_i⟩
    · -- Compute new maximal closure `T_v ⊇ T_prev`
      obtain ⟨T_v, hsub_v, hcard_v, hnb_v, hsize_v, hmax_v⟩ :=
        exists_next_closure hG hTcard hTnb
      have hexp_v : (G.deleteClosure T_v S).IsExpander r Δ β :=
        isExpander_deleteClosure_of_max hG hβ0 hβα hsub_v hnb_v hsize_v hmax_v hd_sharp
      have hsize_d : (α - β) * Δ * T_v.card ≤ d := hsize_v.trans (by exact_mod_cast hSd)
      have hrec : ∀ c ∈ csS, ∃ tT : LabeledTree (Finset (Fin m)),
          T_v ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_v c.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_v.card ≤ d) → tT.rootLabel = T_v) ∧
          IsClosureFor G r Δ d α β c tT := by
        intro c hc
        have hnb_c : ((G.neighborsSet T_v \ c.rootLabel).card : ℝ) ≤ β * Δ * T_v.card := by
          have hsub : G.neighborsSet T_v \ c.rootLabel ⊆ G.neighborsSet T_v \ S :=
            Finset.sdiff_subset_sdiff subset_rfl (hcs_mono c hc).1
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hnb_v
        exact exists_closure_from hG hβ0 hβα hα1 hd c (hcs_mono c hc).2 T_v hcard_v hnb_c
      choose fT hfT using hrec
      let csT : List (LabeledTree (Finset (Fin m))) := csS.attach.map fun ⟨c, hc⟩ ↦ fT c hc
      refine ⟨node T_v csT, hsub_v, fun h ↦ (hkeep h).elim, ?_⟩
      rw [IsClosureFor]
      refine ⟨hexp_v, hsize_d, by simp [csT], fun i hiS hiT ↦ ?_⟩
      have hci : csT[i]'hiT = fT (csS[i]'hiS) (List.getElem_mem hiS) := by
        simp [csT]
      rw [hci]
      obtain ⟨hsub_i, hkeep_i, hcl_i⟩ := hfT (csS[i]'hiS) (List.getElem_mem hiS)
      exact ⟨hsub_i, fun heq ↦ hkeep_i (heq ▸ ⟨hexp_v, hsize_d⟩), hcl_i⟩
termination_by sizeOf tS
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [node.sizeOf_spec]
    omega

end LabeledTree

/-- **Technical expander closure lemma (`lem:tech-exp-closure`, Appendix B)**:
Let `G` be an `(r, Δ, αΔ)`-expander with `0 < β < α ≤ 1`, and let `tS` be a monotone rooted tree
of subsets of `Fin n` with root label `∅` and all labels of size at most
`d ≤ (α - β) ^ 2 * r * Δ / 4`. Then there exists a matching closure tree `tT` with root `∅` such
that for every node `u`:
(a) `G - T_u - N_G(T_u) - S_u` is an `(r, Δ, βΔ)`-expander,
(b) `T_u ⊆ T_v` along every parent-child edge (and `T_v = T_u` whenever `S_v = S_u`), and
(c) `(α - β) * Δ * |T_u| ≤ d` (so `|T_u| ≤ d / ((α - β) * Δ)` when `Δ > 0`). -/
theorem exists_tree_expander_closure {m n r Δ d : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (hd : (d : ℝ) ≤ (α - β) ^ 2 * r * Δ / 4)
    (tS : LabeledTree (Finset (Fin n))) (hroot : tS.rootLabel = ∅)
    (hmono : tS.IsMonotoneBound d) :
    ∃ tT : LabeledTree (Finset (Fin m)),
      tT.rootLabel = ∅ ∧ LabeledTree.IsClosureFor G r Δ d α β tS tT := by
  have h0_card : (∅ : Finset (Fin m)).card ≤ r := Nat.zero_le r
  have h0_nb :
      ((G.neighborsSet ∅ \ tS.rootLabel).card : ℝ) ≤ β * Δ * (∅ : Finset (Fin m)).card := by
    simp
  obtain ⟨tT, _, hkeep, hcl⟩ :=
    LabeledTree.exists_closure_from hG hβ0 hβα hα1 hd tS hmono ∅ h0_card h0_nb
  refine ⟨tT, hkeep ⟨?_, by simp⟩, hcl⟩
  rw [hroot, BipartiteGraph.isExpander_iff]
  refine ⟨fun u ↦ ?_, fun U hU ↦ ?_⟩
  · rw [BipartiteGraph.deleteClosure_neighbors]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hG.card_neighbors_le u.1)
  rw [BipartiteGraph.neighborsSet_deleteClosure, BipartiteGraph.neighborsSet_empty,
    Finset.empty_union, Finset.sdiff_empty]
  have hcard : (U.map ⟨Subtype.val, Subtype.val_injective⟩).card = U.card := Finset.card_map _
  have h1 := (hG.mono_alpha hβα.le).card_neighborsSet_ge (hcard ▸ hU)
  rwa [hcard] at h1

/-- Extract the label tree of Alice's fixed sets `fix(X_v)` from a `ProtocolTree`. -/
def ProtocolTree.aliceFixedTree {n : ℕ} {S : Type*} :
    ProtocolTree n S → LabeledTree (Finset (Fin n))
  | leaf X _ _ => .node (fixedCoords X) []
  | alice X _ cs => .node (fixedCoords X) (cs.map aliceFixedTree)
  | bob X _ cs => .node (fixedCoords X) (cs.map aliceFixedTree)

/-- Extract the label tree of Bob's fixed sets `fix(Y_v)` from a `ProtocolTree`. -/
def ProtocolTree.bobFixedTree {n : ℕ} {S : Type*} :
    ProtocolTree n S → LabeledTree (Finset (Fin n))
  | leaf _ Y _ => .node (fixedCoords Y) []
  | alice _ Y cs => .node (fixedCoords Y) (cs.map bobFixedTree)
  | bob _ Y cs => .node (fixedCoords Y) (cs.map bobFixedTree)

private theorem ProtocolTree.rootLabel_aliceFixedTree {n : ℕ} {S : Type*} (t : ProtocolTree n S) :
    t.aliceFixedTree.rootLabel = fixedCoords t.rectX := by
  cases t <;> simp [aliceFixedTree, LabeledTree.rootLabel]

private theorem ProtocolTree.rootLabel_bobFixedTree {n : ℕ} {S : Type*} (t : ProtocolTree n S) :
    t.bobFixedTree.rootLabel = fixedCoords t.rectY := by
  cases t <;> simp [bobFixedTree, LabeledTree.rootLabel]

private theorem ProtocolTree.isMonotoneBound_aliceFixedTree {n : ℕ} {S : Type*} {d : ℕ} :
    ∀ {t : ProtocolTree n S}, t.Valid → t.codim ≤ d → t.aliceFixedTree.IsMonotoneBound d := by
  intro t hv hcd
  match t with
  | leaf X Y out =>
    rw [aliceFixedTree, LabeledTree.IsMonotoneBound]
    have h1 := ProtocolTree.nodeCodim_le_codim (leaf X Y out)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_leaf,
      ProtocolTree.rectY_leaf] at h1
    exact ⟨by omega, by simp⟩
  | alice X Y cs =>
    rw [aliceFixedTree, LabeledTree.IsMonotoneBound]
    rw [ProtocolTree.valid_alice_iff] at hv
    have h1 := ProtocolTree.nodeCodim_le_codim (alice X Y cs)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_alice,
      ProtocolTree.rectY_alice] at h1
    refine ⟨by omega, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [rootLabel_aliceFixedTree]
    exact ⟨fixedCoords_anti (hv.2.2.1 c hc).2.1,
      isMonotoneBound_aliceFixedTree (hv.2.2.1 c hc).1
        ((ProtocolTree.codim_le_of_mem_children_alice hc).trans hcd)⟩
  | bob X Y cs =>
    rw [aliceFixedTree, LabeledTree.IsMonotoneBound]
    rw [ProtocolTree.valid_bob_iff] at hv
    have h1 := ProtocolTree.nodeCodim_le_codim (bob X Y cs)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_bob, ProtocolTree.rectY_bob] at h1
    refine ⟨by omega, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [rootLabel_aliceFixedTree, (hv.2.2.1 c hc).2.1]
    exact ⟨subset_rfl,
      isMonotoneBound_aliceFixedTree (hv.2.2.1 c hc).1
        ((ProtocolTree.codim_le_of_mem_children_bob hc).trans hcd)⟩

private theorem ProtocolTree.isMonotoneBound_bobFixedTree {n : ℕ} {S : Type*} {d : ℕ} :
    ∀ {t : ProtocolTree n S}, t.Valid → t.codim ≤ d → t.bobFixedTree.IsMonotoneBound d := by
  intro t hv hcd
  match t with
  | leaf X Y out =>
    rw [bobFixedTree, LabeledTree.IsMonotoneBound]
    have h1 := ProtocolTree.nodeCodim_le_codim (leaf X Y out)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_leaf,
      ProtocolTree.rectY_leaf] at h1
    exact ⟨by omega, by simp⟩
  | alice X Y cs =>
    rw [bobFixedTree, LabeledTree.IsMonotoneBound]
    rw [ProtocolTree.valid_alice_iff] at hv
    have h1 := ProtocolTree.nodeCodim_le_codim (alice X Y cs)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_alice,
      ProtocolTree.rectY_alice] at h1
    refine ⟨by omega, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [rootLabel_bobFixedTree, (hv.2.2.1 c hc).2.2]
    exact ⟨subset_rfl,
      isMonotoneBound_bobFixedTree (hv.2.2.1 c hc).1
        ((ProtocolTree.codim_le_of_mem_children_alice hc).trans hcd)⟩
  | bob X Y cs =>
    rw [bobFixedTree, LabeledTree.IsMonotoneBound]
    rw [ProtocolTree.valid_bob_iff] at hv
    have h1 := ProtocolTree.nodeCodim_le_codim (bob X Y cs)
    simp only [ProtocolTree.nodeCodim_eq_add, ProtocolTree.rectX_bob, ProtocolTree.rectY_bob] at h1
    refine ⟨by omega, fun c' hc' ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [rootLabel_bobFixedTree]
    exact ⟨fixedCoords_anti (hv.2.2.1 c hc).2.2,
      isMonotoneBound_bobFixedTree (hv.2.2.1 c hc).1
        ((ProtocolTree.codim_le_of_mem_children_bob hc).trans hcd)⟩

/-- **Protocol expander closure lemma (`lem:expander-closure`, Section 3.4)**:
For `0 < β < α ≤ 1`, a valid protocol tree `Π` with root `{0, 1}^n × {0, 1}^n` and codimension
`d ≤ (α - β) ^ 2 * r * Δ / 4`, and two `(r, Δ, αΔ)`-expanders `G₁, G₂`, there exist closure
trees `Cl^X` and `Cl^Y` satisfying conditions (1)–(3) of Lemma 15. -/
theorem exists_protocol_expander_closure {m n r Δ : ℕ} {S : Type*} {α β : ℝ}
    {G₁ G₂ : BipartiteGraph (Fin m) (Fin n)} (hG₁ : G₁.IsExpander r Δ α)
    (hG₂ : G₂.IsExpander r Δ α) (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (t : ProtocolTree n S) (hX : t.rectX = Finset.univ) (hY : t.rectY = Finset.univ)
    (hv : t.Valid) (hd : (t.codim : ℝ) ≤ (α - β) ^ 2 * r * Δ / 4) :
    ∃ (clX clY : LabeledTree (Finset (Fin m))),
      clX.rootLabel = ∅ ∧ clY.rootLabel = ∅ ∧
      LabeledTree.IsClosureFor G₁ r Δ t.codim α β t.aliceFixedTree clX ∧
      LabeledTree.IsClosureFor G₂ r Δ t.codim α β t.bobFixedTree clY := by
  obtain ⟨clX, hX0, hclX⟩ := exists_tree_expander_closure hG₁ hβ0 hβα hα1 hd t.aliceFixedTree
    (by rw [ProtocolTree.rootLabel_aliceFixedTree, hX, fixedCoords_univ])
    (t.isMonotoneBound_aliceFixedTree hv le_rfl)
  obtain ⟨clY, hY0, hclY⟩ := exists_tree_expander_closure hG₂ hβ0 hβα hα1 hd t.bobFixedTree
    (by rw [ProtocolTree.rootLabel_bobFixedTree, hY, fixedCoords_univ])
    (t.isMonotoneBound_bobFixedTree hv le_rfl)
  exact ⟨clX, clY, hX0, hY0, hclX, hclY⟩

end TreeClosure

/-! ### Lower bound against subcube-like protocols (`lemma:subcube_protocol_error`) -/

section SubcubeLowerBound

/-- **Single-rectangle clause falsification bound (`cl:not-in-intersection`, Section 3.4)**:
If `X × Y` is `γ`-subcube-like and clause `i` has at least `β Δ` neighbors in `G₁` outside
`fix(X)` (or symmetrically in `G₂` outside `fix(Y)`), then at most a `2 ^ (-γ β Δ)` fraction of
pairs `(x, y) ∈ X × Y` falsify `C_i`. -/
theorem clause_falsify_card_le_of_left_deg {m n Δ : ℕ} {γ β : ℝ}
    (φ : BipartiteCNF m n) {X Y : Finset (BitString n)}
    (hrect : IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ)
    (hγ0 : 0 ≤ γ) {i : Fin m}
    (hdeg : β * Δ ≤ (φ.G₁.neighbors i \ fixedCoords X).card) :
    (((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
      (2 : ℝ) ^ (-(γ * β * Δ)) * (X.card * Y.card) := by
  obtain ⟨hX, _, hstructX, _⟩ := isSubcubeLikeRect_iff.mp hrect
  set A : Finset (Fin n) := φ.G₁.neighbors i \ fixedCoords X
  have hA_sub : A ⊆ (fixedCoords X)ᶜ := fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
  let τ : A → Bool := fun j ↦ !φ.sign₁ i j.1
  have hspread := (isSpreadOn_uniformOfFinset_iff hX).mp hstructX.isSpreadOn A hA_sub τ
  have hsub : ((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false) ⊆
      (X.filter fun x ↦ A.restrict x = τ) ×ˢ Y := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hmem, hfalse⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, ?_⟩, hy⟩
    have h1 := (φ.clauseEval_eq_false_iff i x y).mp hfalse
    funext ⟨j, hj⟩
    exact h1.1 j (Finset.mem_sdiff.mp hj).1
  have hpow_le : (2 : ℝ) ^ (-(γ * A.card)) ≤ (2 : ℝ) ^ (-(γ * β * Δ)) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have : γ * (β * Δ) ≤ γ * A.card := mul_le_mul_of_nonneg_left hdeg hγ0
    linarith
  calc (((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
      ≤ (((X.filter fun x ↦ A.restrict x = τ) ×ˢ Y).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((X.filter fun x ↦ A.restrict x = τ).card : ℝ) * Y.card := by
        rw [Finset.card_product, Nat.cast_mul]
    _ ≤ ((2 : ℝ) ^ (-(γ * A.card)) * X.card) * Y.card :=
        mul_le_mul_of_nonneg_right hspread (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ (-(γ * β * Δ)) * X.card) * Y.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ (-(γ * β * Δ)) * (X.card * Y.card) := by ring

/-- Symmetric right-hand version of `clause_falsify_card_le_of_left_deg` using `G₂` and `Y`. -/
theorem clause_falsify_card_le_of_right_deg {m n Δ : ℕ} {γ β : ℝ}
    (φ : BipartiteCNF m n) {X Y : Finset (BitString n)}
    (hrect : IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ)
    (hγ0 : 0 ≤ γ) {i : Fin m}
    (hdeg : β * Δ ≤ (φ.G₂.neighbors i \ fixedCoords Y).card) :
    (((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
      (2 : ℝ) ^ (-(γ * β * Δ)) * (X.card * Y.card) := by
  obtain ⟨_, hY, _, hstructY⟩ := isSubcubeLikeRect_iff.mp hrect
  set B : Finset (Fin n) := φ.G₂.neighbors i \ fixedCoords Y
  have hB_sub : B ⊆ (fixedCoords Y)ᶜ := fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
  let τ : B → Bool := fun j ↦ !φ.sign₂ i j.1
  have hspread := (isSpreadOn_uniformOfFinset_iff hY).mp hstructY.isSpreadOn B hB_sub τ
  have hsub : ((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false) ⊆
      X ×ˢ (Y.filter fun y ↦ B.restrict y = τ) := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hmem, hfalse⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    refine Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    have h1 := (φ.clauseEval_eq_false_iff i x y).mp hfalse
    funext ⟨j, hj⟩
    exact h1.2 j (Finset.mem_sdiff.mp hj).1
  have hpow_le : (2 : ℝ) ^ (-(γ * B.card)) ≤ (2 : ℝ) ^ (-(γ * β * Δ)) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have : γ * (β * Δ) ≤ γ * B.card := mul_le_mul_of_nonneg_left hdeg hγ0
    linarith
  calc (((X ×ˢ Y).filter fun xy ↦ φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
      ≤ ((X ×ˢ (Y.filter fun y ↦ B.restrict y = τ)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = (X.card : ℝ) * ((Y.filter fun y ↦ B.restrict y = τ).card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ (-(γ * B.card)) * Y.card) :=
        mul_le_mul_of_nonneg_left hspread (Nat.cast_nonneg _)
    _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ (-(γ * β * Δ)) * Y.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ (-(γ * β * Δ)) * (X.card * Y.card) := by ring

/-- **Claim 1 (`cl:not-in-intersection`)** phrased directly on probability over a leaf rectangle:
if `i ∉ Cl^X(ℓ)` (in particular `i ∉ J_ℓ`) and `G₁ - Cl^X(ℓ) - N(Cl^X(ℓ)) - fix(X_ℓ)` is a
`(1, Δ, (α / 2) Δ)`-expander, then `Pr_{(x, y) ~ R_ℓ}[C_i(x, y) = 0] ≤ 2 ^ (-γ α Δ / 2)`. -/
theorem clause_falsify_prob_le_of_not_mem_closure {m n Δ : ℕ} {γ α : ℝ}
    (φ : BipartiteCNF m n) {X Y : Finset (BitString n)}
    (hrect : IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ)
    (hγ0 : 0 ≤ γ) {T_X : Finset (Fin m)} {i : Fin m} (hi : i ∉ T_X)
    (hexp : (φ.G₁.deleteClosure T_X (fixedCoords X)).IsExpander 1 Δ (α / 2)) :
    ((PMF.uniformOfFinset (X ×ˢ Y)
        (hrect.nonempty_left.product hrect.nonempty_right)).toOuterMeasure
      { xy | φ.clauseEval i xy.1 xy.2 = false }).toReal ≤
      (2 : ℝ) ^ (-(γ * α * Δ / 2)) := by
  classical
  have hdeg_del := hexp.card_neighborsSet_ge (S := {⟨i, hi⟩}) (by simp)
  rw [BipartiteGraph.neighborsSet_singleton, BipartiteGraph.deleteClosure_neighbors,
    Finset.card_singleton, Nat.cast_one, mul_one] at hdeg_del
  have hsub : φ.G₁.neighbors i \ (φ.G₁.neighborsSet T_X ∪ fixedCoords X) ⊆
      φ.G₁.neighbors i \ fixedCoords X :=
    Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_right
  have hdeg : (α / 2) * Δ ≤ (φ.G₁.neighbors i \ fixedCoords X).card :=
    hdeg_del.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hcard := clause_falsify_card_le_of_left_deg φ hrect hγ0 hdeg
  rw [PMF.toOuterMeasure_uniformOfFinset_toReal, Finset.card_product, Nat.cast_mul]
  have hpos : (0 : ℝ) < X.card * Y.card :=
    mul_pos (Nat.cast_pos.mpr hrect.nonempty_left.card_pos)
      (Nat.cast_pos.mpr hrect.nonempty_right.card_pos)
  rw [div_le_iff₀ hpos]
  have hexp_eq : -(γ * (α / 2) * Δ) = -(γ * α * Δ / 2) := by ring
  rw [hexp_eq] at hcard
  convert hcard using 2

/-- Helper: sum of sizes of pairwise-disjoint subsets of `U` is at most `|U|`. -/
private theorem sum_card_le_of_pairwise_disjoint {α : Type*} {U : Finset α}
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ U) (hpw : l.Pairwise Disjoint) :
    (l.map fun A ↦ (A.card : ℝ)).sum ≤ U.card := by
  classical
  induction l generalizing U with
  | nil => simp
  | cons A tl ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have hAU : A ⊆ U := hsub A List.mem_cons_self
    have htl := ih (U := U \ A) (fun B hB ↦ Finset.subset_sdiff.mpr
      ⟨hsub B (List.mem_cons_of_mem _ hB), (hpw_c.1 B hB).symm⟩) hpw_c.2
    rw [Finset.card_sdiff_of_subset hAU, Nat.cast_sub (Finset.card_le_card hAU)] at htl
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem list_mul_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a ↦ c * f a).sum := by
  induction l with | nil => simp | cons a t ih => simp [mul_add, ih]

private theorem list_sum_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map f).sum * c = (l.map fun a ↦ f a * c).sum := by
  induction l with | nil => simp | cons a t ih => simp [add_mul, ih]

private theorem list_map_sum_le {α : Type*} {l : List α} {f g : α → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- Joint inductive core proving `cl:not-in-intersection` + Claim 2 simultaneously via potential
function telescoping on a valid `γ`-subcube-like `ProtocolTree`:
for any subtree `t` with parent closures `(TX, TY)` satisfying `|TX|, |TY| ≤ M / 2` and
singleton `(1, Δ, (α/2)Δ)`-expansion,
`#{(x, y) ∈ R_t | t.run x y = some i ∧ C_i(x, y) = 0 ∧ i ∉ TX ∪ TY}`
(more generally, counting all falsified outputs + newly entered closures) is bounded by
`2 ^ (-γ α Δ / 2) * (1 + M - |TX ∪ TY|) * |R_t|`. -/
private theorem subcube_tree_falsify_core {m n r Δ d : ℕ} {γ α : ℝ}
    (φ : BipartiteCNF m n) (hG₁ : φ.G₁.IsExpander r Δ α) (hG₂ : φ.G₂.IsExpander r Δ α)
    (hr : 1 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (hd : (d : ℝ) ≤ α ^ 2 * r * Δ / 4)
    {M : ℝ} (hM : ∀ (TX TY : Finset (Fin m)),
      (α / 2) * Δ * TX.card ≤ d → (α / 2) * Δ * TY.card ≤ d → ((TX ∪ TY).card : ℝ) ≤ M)
    (t : ProtocolTree n (Fin m)) :
      t.Valid → t.IsSubcubeLike γ → t.codim ≤ d →
      ∀ (TX TY : Finset (Fin m)),
        TX.card ≤ r → TY.card ≤ r →
        ((φ.G₁.neighborsSet TX \ fixedCoords t.rectX).card : ℝ) ≤ (α / 2) * Δ * TX.card →
        ((φ.G₂.neighborsSet TY \ fixedCoords t.rectY).card : ℝ) ≤ (α / 2) * Δ * TY.card →
        (α / 2) * Δ * TX.card ≤ d → (α / 2) * Δ * TY.card ≤ d →
        (∀ i : Fin m, i ∉ TX →
          (α / 2) * Δ ≤ (φ.G₁.neighbors i \ (φ.G₁.neighborsSet TX ∪ fixedCoords t.rectX)).card) →
        (∀ i : Fin m, i ∉ TY →
          (α / 2) * Δ ≤ (φ.G₂.neighbors i \ (φ.G₂.neighborsSet TY ∪ fixedCoords t.rectY)).card) →
        (((t.rectX ×ˢ t.rectY).filter fun xy ↦
            ∃ i, t.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (t.rectX.card * t.rectY.card) := by
  classical
  have hβ0 : 0 < α / 2 := by linarith
  have hβα : α / 2 < α := by linarith
  have hS_bound : ∀ k : ℕ, k ≤ d → (k : ℝ) ≤ (α - α / 2) * (r : ℝ) / 2 * Δ := by
    intro k hk
    have hkR : (k : ℝ) ≤ d := by exact_mod_cast hk
    have h1 : (α - α / 2) * (r : ℝ) / 2 * Δ = α * r * Δ / 4 := by ring
    have h2 : α ^ 2 * r * Δ / 4 ≤ α * r * Δ / 4 := by
      have hαsq : α ^ 2 ≤ α := by nlinarith
      have hrΔ : 0 ≤ (r : ℝ) * Δ := by positivity
      nlinarith
    linarith
  match t with
  | .leaf X Y out =>
    intro hv hsc hcd TX TY _ _ _ _ hTXd hTYd hexpX _
    simp only [ProtocolTree.rectX_leaf, ProtocolTree.rectY_leaf] at hexpX ⊢
    rw [ProtocolTree.isSubcubeLike_leaf_iff] at hsc
    have hM_ge : ((TX ∪ TY).card : ℝ) ≤ M := hM TX TY hTXd hTYd
    by_cases hout : out ∈ TX ∪ TY
    · have hemp : ((X ×ˢ Y).filter fun xy ↦
          ∃ i, (ProtocolTree.leaf X Y out).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false) = ∅ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists, not_and]
        intro hmem i hrun hi _
        rw [ProtocolTree.run_leaf] at hrun
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
        simp only [hx, hy, and_self, ↓reduceIte, Option.some.injEq] at hrun
        exact hi (hrun ▸ hout)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hnonneg : 0 ≤ 1 + M - ((TX ∪ TY).card : ℝ) := by linarith
      positivity
    · have hiX : out ∉ TX := fun h ↦ hout (Finset.mem_union_left _ h)
      have hsub : φ.G₁.neighbors out \ (φ.G₁.neighborsSet TX ∪ fixedCoords X) ⊆
          φ.G₁.neighbors out \ fixedCoords X :=
        Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_right
      have hdeg : (α / 2) * Δ ≤ (φ.G₁.neighbors out \ fixedCoords X).card :=
        (hexpX out hiX).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
      have hcard := clause_falsify_card_le_of_left_deg φ hsc hγ0 hdeg
      have hfeq : ((X ×ˢ Y).filter fun xy ↦
          ∃ i, (ProtocolTree.leaf X Y out).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false) ⊆
          (X ×ˢ Y).filter fun xy ↦ φ.clauseEval out xy.1 xy.2 = false := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hmem, i, hrun, _, hfalse⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
        rw [ProtocolTree.run_leaf] at hrun
        simp only [hx, hy, and_self, ↓reduceIte, Option.some.injEq] at hrun
        exact Finset.mem_filter.mpr ⟨hmem, hrun ▸ hfalse⟩
      have hpow_eq : -(γ * (α / 2) * Δ) = -(γ * α * Δ / 2) := by ring
      rw [hpow_eq] at hcard
      calc (((X ×ˢ Y).filter fun xy ↦
            ∃ i, (ProtocolTree.leaf X Y out).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
          ≤ (((X ×ˢ Y).filter fun xy ↦ φ.clauseEval out xy.1 xy.2 = false).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hfeq)
        _ ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (X.card * Y.card) := hcard
        _ ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) * (X.card * Y.card) := by
            have h1 : (1 : ℝ) ≤ 1 + M - ((TX ∪ TY).card : ℝ) := by linarith
            have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) := by positivity
            have hpos2 : (0 : ℝ) ≤ (X.card : ℝ) * Y.card := by positivity
            nlinarith
  | .alice X Y cs =>
    intro hv hsc hcd TX TY hTXc hTYc hTXnb hTYnb hTXd hTYd _ hexpY
    simp only [ProtocolTree.rectX_alice, ProtocolTree.rectY_alice] at hTXnb hTYnb hexpY ⊢
    rw [ProtocolTree.valid_alice_iff] at hv
    rw [ProtocolTree.isSubcubeLike_alice_iff] at hsc
    obtain ⟨_, _, hcs, hpw⟩ := hv
    -- Split the filtered pairs across the pairwise-disjoint children `c ∈ cs`
    have hchild_bd : ∀ c ∈ cs,
        (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card) := by
      intro c hc
      obtain ⟨hcv, hsubX, heqY⟩ := hcs c hc
      have hccod : c.codim ≤ d := (ProtocolTree.codim_le_of_mem_children_alice hc).trans hcd
      have hfixX_sub : fixedCoords X ⊆ fixedCoords c.rectX := fixedCoords_anti hsubX
      have hfixX_le_d : (fixedCoords c.rectX).card ≤ d := by
        have h1 := c.nodeCodim_le_codim.trans hccod
        simp only [ProtocolTree.nodeCodim_eq_add] at h1
        omega
      have hTXnb_c :
          ((φ.G₁.neighborsSet TX \ fixedCoords c.rectX).card : ℝ) ≤ (α / 2) * Δ * TX.card :=
        (Nat.cast_le.mpr (Finset.card_le_card
          (Finset.sdiff_subset_sdiff subset_rfl hfixX_sub))).trans hTXnb
      obtain ⟨TX_c, hTX_sub, hTX_c_card, hTX_c_nb, hTX_c_size, hTX_c_max⟩ :=
        exists_next_closure hG₁ hTXc hTXnb_c
      have hTX_c_d : (α / 2) * Δ * TX_c.card ≤ d := by
        have h1 : α - α / 2 = α / 2 := by ring
        rw [h1] at hTX_c_size
        exact hTX_c_size.trans (by exact_mod_cast hfixX_le_d)
      have hexpX_c := isExpander_one_deleteClosure_of_max hr hβα hTX_sub hTX_c_nb hTX_c_size
        hTX_c_max (hS_bound _ hfixX_le_d)
      have hih := subcube_tree_falsify_core φ hG₁ hG₂ hr hα0 hα1 hγ0 hd hM c hcv (hsc.2 c hc)
        hccod TX_c TY hTX_c_card hTYc hTX_c_nb (heqY.symm ▸ hTYnb) hTX_c_d hTYd hexpX_c
        (heqY.symm ▸ hexpY)
      -- Split `i ∉ TX ∪ TY` into `i ∈ (TX_c ∪ TY) \ (TX ∪ TY)` and `i ∉ TX_c ∪ TY`
      set newSet : Finset (Fin m) := (TX_c ∪ TY) \ (TX ∪ TY)
      have hsplit : ((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧ φ.clauseEval i xy.1 xy.2 = false) ⊆
          ((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX_c ∪ TY ∧ φ.clauseEval i xy.1 xy.2 = false) ∪
          newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false := by
        intro xy hxy
        obtain ⟨hmem, i, hrun, hi_old, hfalse⟩ := Finset.mem_filter.mp hxy
        by_cases hi_new : i ∈ TX_c ∪ TY
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨hi_new, hi_old⟩, Finset.mem_filter.mpr ⟨hmem, hfalse⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, i, hrun, hi_new, hfalse⟩)
      have hnew_bd : ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (newSet.card : ℝ) * ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) := by
        have hrect_c := (hsc.2 c hc).rootRect
        calc ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
                φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
            ≤ ∑ i ∈ newSet, (((c.rectX ×ˢ c.rectY).filter fun xy ↦
                φ.clauseEval i xy.1 xy.2 = false).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ newSet, (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiY : i ∉ TY := fun h ↦
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
              have hsub_nb : φ.G₂.neighbors i \ (φ.G₂.neighborsSet TY ∪ fixedCoords Y) ⊆
                  φ.G₂.neighbors i \ fixedCoords Y :=
                Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_right
              have hdeg : (α / 2) * Δ ≤ (φ.G₂.neighbors i \ fixedCoords c.rectY).card := by
                rw [heqY]
                exact (hexpY i hiY).trans (Nat.cast_le.mpr (Finset.card_le_card hsub_nb))
              have hcard := clause_falsify_card_le_of_right_deg φ hrect_c hγ0 hdeg
              have hpow_eq : -(γ * (α / 2) * Δ) = -(γ * α * Δ / 2) := by ring
              rwa [hpow_eq] at hcard
          _ = (newSet.card : ℝ) *
                ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) := by simp
      have hcard_new : (newSet.card : ℝ) = ((TX_c ∪ TY).card : ℝ) - ((TX ∪ TY).card : ℝ) := by
        have hsub_u : TX ∪ TY ⊆ TX_c ∪ TY := Finset.union_subset_union_left hTX_sub
        rw [Finset.card_sdiff_of_subset hsub_u, Nat.cast_sub (Finset.card_le_card hsub_u)]
      have hle_sum : (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX_c ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) +
          ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      rw [hcard_new] at hnew_bd
      have hcomb : (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX_c ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card) +
          (((TX_c ∪ TY).card : ℝ) - ((TX ∪ TY).card : ℝ)) *
            ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) =
          (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card) := by ring
      linarith [hih, hnew_bd, hle_sum, hcomb]
    -- Cover `(alice X Y cs).run` by its children and sum `hchild_bd`
    have hcover_filter : (((X ×ˢ Y).filter fun xy ↦
          ∃ i, (ProtocolTree.alice X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
        (cs.map fun c ↦ (((c.rectX ×ˢ c.rectY).filter fun xy ↦
          ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ)).sum := by
      have hsub_bi : ((X ×ˢ Y).filter fun xy ↦
            ∃ i, (ProtocolTree.alice X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false) ⊆
          cs.toFinset.biUnion fun c ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧ φ.clauseEval i xy.1 xy.2 = false := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hmem, i, hrun, hi, hfalse⟩ := Finset.mem_filter.mp hxy
        obtain ⟨_, hy⟩ := Finset.mem_product.mp hmem
        obtain ⟨_, _, c, hcm, hcx, hrun_c⟩ := ProtocolTree.exists_child_of_run_alice_eq_some hrun
        exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hcm,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcx, (hcs c hcm).2.2.symm ▸ hy⟩,
            i, hrun_c, hi, hfalse⟩⟩
      have hbi_list : ∀ (l : List (ProtocolTree n (Fin m)))
          (f : ProtocolTree n (Fin m) → Finset (BitString n × BitString n)),
          ((l.toFinset.biUnion f).card : ℝ) ≤ (l.map fun c ↦ ((f c).card : ℝ)).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons a l ihl =>
          rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons]
          have h1 : ((f a ∪ l.toFinset.biUnion f).card : ℝ) ≤
              (f a).card + (l.toFinset.biUnion f).card := by
            exact_mod_cast Finset.card_union_le _ _
          linarith
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_bi)).trans (hbi_list cs _)
    have hsum_X : (cs.map fun c ↦ (c.rectX.card : ℝ)).sum ≤ X.card := by
      have h1 := sum_card_le_of_pairwise_disjoint (cs.map ProtocolTree.rectX)
        (fun A hA ↦ by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA; exact (hcs c hc).2.1)
        (List.pairwise_map.mpr hpw)
      simpa only [List.map_map, Function.comp_def] using h1
    have hM_ge : ((TX ∪ TY).card : ℝ) ≤ M := hM TX TY hTXd hTYd
    have hcoef_nonneg : 0 ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) := by
      have : 0 ≤ 1 + M - ((TX ∪ TY).card : ℝ) := by linarith
      positivity
    calc (((X ×ˢ Y).filter fun xy ↦
            ∃ i, (ProtocolTree.alice X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
        ≤ (cs.map fun c ↦ (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ)).sum := hcover_filter
      _ ≤ (cs.map fun c ↦ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card)).sum := list_map_sum_le hchild_bd
      _ = (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            ((cs.map fun c ↦ (c.rectX.card : ℝ)).sum * Y.card) := by
          rw [list_sum_mul, list_mul_sum]
          congr 1
          refine List.map_congr_left fun c hc ↦ ?_
          rw [(hcs c hc).2.2]
      _ ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) * (X.card * Y.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_X (Nat.cast_nonneg _))
            hcoef_nonneg
  | .bob X Y cs =>
    intro hv hsc hcd TX TY hTXc hTYc hTXnb hTYnb hTXd hTYd hexpX _
    simp only [ProtocolTree.rectX_bob, ProtocolTree.rectY_bob] at hTXnb hTYnb hexpX ⊢
    rw [ProtocolTree.valid_bob_iff] at hv
    rw [ProtocolTree.isSubcubeLike_bob_iff] at hsc
    obtain ⟨_, _, hcs, hpw⟩ := hv
    have hchild_bd : ∀ c ∈ cs,
        (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card) := by
      intro c hc
      obtain ⟨hcv, heqX, hsubY⟩ := hcs c hc
      have hccod : c.codim ≤ d := (ProtocolTree.codim_le_of_mem_children_bob hc).trans hcd
      have hfixY_sub : fixedCoords Y ⊆ fixedCoords c.rectY := fixedCoords_anti hsubY
      have hfixY_le_d : (fixedCoords c.rectY).card ≤ d := by
        have h1 := c.nodeCodim_le_codim.trans hccod
        simp only [ProtocolTree.nodeCodim_eq_add] at h1
        omega
      have hTYnb_c :
          ((φ.G₂.neighborsSet TY \ fixedCoords c.rectY).card : ℝ) ≤ (α / 2) * Δ * TY.card :=
        (Nat.cast_le.mpr (Finset.card_le_card
          (Finset.sdiff_subset_sdiff subset_rfl hfixY_sub))).trans hTYnb
      obtain ⟨TY_c, hTY_sub, hTY_c_card, hTY_c_nb, hTY_c_size, hTY_c_max⟩ :=
        exists_next_closure hG₂ hTYc hTYnb_c
      have hTY_c_d : (α / 2) * Δ * TY_c.card ≤ d := by
        have h1 : α - α / 2 = α / 2 := by ring
        rw [h1] at hTY_c_size
        exact hTY_c_size.trans (by exact_mod_cast hfixY_le_d)
      have hexpY_c := isExpander_one_deleteClosure_of_max hr hβα hTY_sub hTY_c_nb hTY_c_size
        hTY_c_max (hS_bound _ hfixY_le_d)
      have hih := subcube_tree_falsify_core φ hG₁ hG₂ hr hα0 hα1 hγ0 hd hM c hcv (hsc.2 c hc)
        hccod TX TY_c hTXc hTY_c_card (heqX.symm ▸ hTXnb) hTY_c_nb hTXd hTY_c_d
        (heqX.symm ▸ hexpX) hexpY_c
      set newSet : Finset (Fin m) := (TX ∪ TY_c) \ (TX ∪ TY)
      have hsplit : ((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧ φ.clauseEval i xy.1 xy.2 = false) ⊆
          ((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY_c ∧ φ.clauseEval i xy.1 xy.2 = false) ∪
          newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false := by
        intro xy hxy
        obtain ⟨hmem, i, hrun, hi_old, hfalse⟩ := Finset.mem_filter.mp hxy
        by_cases hi_new : i ∈ TX ∪ TY_c
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨hi_new, hi_old⟩, Finset.mem_filter.mpr ⟨hmem, hfalse⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, i, hrun, hi_new, hfalse⟩)
      have hnew_bd : ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (newSet.card : ℝ) * ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) := by
        have hrect_c := (hsc.2 c hc).rootRect
        calc ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
                φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
            ≤ ∑ i ∈ newSet, (((c.rectX ×ˢ c.rectY).filter fun xy ↦
                φ.clauseEval i xy.1 xy.2 = false).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ newSet, (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiX : i ∉ TX := fun h ↦
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
              have hsub_nb : φ.G₁.neighbors i \ (φ.G₁.neighborsSet TX ∪ fixedCoords X) ⊆
                  φ.G₁.neighbors i \ fixedCoords X :=
                Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_right
              have hdeg : (α / 2) * Δ ≤ (φ.G₁.neighbors i \ fixedCoords c.rectX).card := by
                rw [heqX]
                exact (hexpX i hiX).trans (Nat.cast_le.mpr (Finset.card_le_card hsub_nb))
              have hcard := clause_falsify_card_le_of_left_deg φ hrect_c hγ0 hdeg
              have hpow_eq : -(γ * (α / 2) * Δ) = -(γ * α * Δ / 2) := by ring
              rwa [hpow_eq] at hcard
          _ = (newSet.card : ℝ) *
                ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) := by simp
      have hcard_new : (newSet.card : ℝ) = ((TX ∪ TY_c).card : ℝ) - ((TX ∪ TY).card : ℝ) := by
        have hsub_u : TX ∪ TY ⊆ TX ∪ TY_c := Finset.union_subset_union_right hTY_sub
        rw [Finset.card_sdiff_of_subset hsub_u, Nat.cast_sub (Finset.card_le_card hsub_u)]
      have hle_sum : (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
          (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY_c ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ) +
          ((newSet.biUnion fun i ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      rw [hcard_new] at hnew_bd
      have hcomb : (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY_c).card : ℝ)) *
            (c.rectX.card * c.rectY.card) +
          (((TX ∪ TY_c).card : ℝ) - ((TX ∪ TY).card : ℝ)) *
            ((2 : ℝ) ^ (-(γ * α * Δ / 2)) * (c.rectX.card * c.rectY.card)) =
          (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card) := by ring
      linarith [hih, hnew_bd, hle_sum, hcomb]
    have hcover_filter : (((X ×ˢ Y).filter fun xy ↦
          ∃ i, (ProtocolTree.bob X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ) ≤
        (cs.map fun c ↦ (((c.rectX ×ˢ c.rectY).filter fun xy ↦
          ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
            φ.clauseEval i xy.1 xy.2 = false).card : ℝ)).sum := by
      have hsub_bi : ((X ×ˢ Y).filter fun xy ↦
            ∃ i, (ProtocolTree.bob X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false) ⊆
          cs.toFinset.biUnion fun c ↦ (c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧ φ.clauseEval i xy.1 xy.2 = false := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hmem, i, hrun, hi, hfalse⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hx, _⟩ := Finset.mem_product.mp hmem
        obtain ⟨_, _, c, hcm, hcy, hrun_c⟩ := ProtocolTree.exists_child_of_run_bob_eq_some hrun
        exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hcm,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hcs c hcm).2.1.symm ▸ hx, hcy⟩,
            i, hrun_c, hi, hfalse⟩⟩
      have hbi_list : ∀ (l : List (ProtocolTree n (Fin m)))
          (f : ProtocolTree n (Fin m) → Finset (BitString n × BitString n)),
          ((l.toFinset.biUnion f).card : ℝ) ≤ (l.map fun c ↦ ((f c).card : ℝ)).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons a l ihl =>
          rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons]
          have h1 : ((f a ∪ l.toFinset.biUnion f).card : ℝ) ≤
              (f a).card + (l.toFinset.biUnion f).card := by
            exact_mod_cast Finset.card_union_le _ _
          linarith
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_bi)).trans (hbi_list cs _)
    have hsum_Y : (cs.map fun c ↦ (c.rectY.card : ℝ)).sum ≤ Y.card := by
      have h1 := sum_card_le_of_pairwise_disjoint (cs.map ProtocolTree.rectY)
        (fun A hA ↦ by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA; exact (hcs c hc).2.2)
        (List.pairwise_map.mpr hpw)
      simpa only [List.map_map, Function.comp_def] using h1
    have hM_ge : ((TX ∪ TY).card : ℝ) ≤ M := hM TX TY hTXd hTYd
    have hcoef_nonneg : 0 ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) := by
      have : 0 ≤ 1 + M - ((TX ∪ TY).card : ℝ) := by linarith
      positivity
    calc (((X ×ˢ Y).filter fun xy ↦
            ∃ i, (ProtocolTree.bob X Y cs).run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ)
        ≤ (cs.map fun c ↦ (((c.rectX ×ˢ c.rectY).filter fun xy ↦
            ∃ i, c.run xy.1 xy.2 = some i ∧ i ∉ TX ∪ TY ∧
              φ.clauseEval i xy.1 xy.2 = false).card : ℝ)).sum := hcover_filter
      _ ≤ (cs.map fun c ↦ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (c.rectX.card * c.rectY.card)).sum := list_map_sum_le hchild_bd
      _ = (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) *
            (X.card * (cs.map fun c ↦ (c.rectY.card : ℝ)).sum) := by
          rw [list_mul_sum, list_mul_sum]
          congr 1
          refine List.map_congr_left fun c hc ↦ ?_
          rw [(hcs c hc).2.1]
      _ ≤ (2 : ℝ) ^ (-(γ * α * Δ / 2)) * (1 + M - ((TX ∪ TY).card : ℝ)) * (X.card * Y.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_Y (Nat.cast_nonneg _))
            hcoef_nonneg
termination_by sizeOf t
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem hc
    simp only [ProtocolTree.alice.sizeOf_spec]
    omega
  · have hlt := List.sizeOf_lt_of_mem hc
    simp only [ProtocolTree.bob.sizeOf_spec]
    omega

/-- **Lower bound against subcube-like protocols (`lemma:subcube_protocol_error`, Section 3.4)**:
Let `G₁, G₂` be `(r, Δ, αΔ)`-expanders (`0 < α ≤ 1`, `r ≥ 1`, `Δ ≥ 1`) and let `Π` be a valid
`γ`-subcube-like protocol tree (`0 ≤ γ`) of codimension `d ≤ α ^ 2 * r * Δ / 4`. Then
`Pr_{(x, y)}[∃ i, Π(x, y) = some i ∧ C_i(x, y) = 0] ≤ (1 + 4 d / (α Δ)) * 2 ^ (-γ α Δ / 2)`.
In particular, whenever `4 ≤ α Δ` this is at most `(1 + d) * 2 ^ (-γ α Δ / 2)`. -/
theorem subcube_protocol_error_bound {m n r Δ : ℕ} {γ α : ℝ}
    (φ : BipartiteCNF m n) (hG₁ : φ.G₁.IsExpander r Δ α) (hG₂ : φ.G₂.IsExpander r Δ α)
    (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (t : ProtocolTree n (Fin m)) (hX : t.rectX = Finset.univ) (hY : t.rectY = Finset.univ)
    (hv : t.Valid) (hsc : t.IsSubcubeLike γ)
    (hd : (t.codim : ℝ) ≤ α ^ 2 * r * Δ / 4) :
    ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
      { xy | ∃ i, t.run xy.1 xy.2 = some i ∧ φ.clauseEval i xy.1 xy.2 = false }).toReal ≤
      (1 + 4 * t.codim / (α * Δ)) * (2 : ℝ) ^ (-(γ * α * Δ / 2)) := by
  classical
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hM : ∀ (TX TY : Finset (Fin m)),
      (α / 2) * Δ * TX.card ≤ t.codim → (α / 2) * Δ * TY.card ≤ t.codim →
      ((TX ∪ TY).card : ℝ) ≤ 4 * t.codim / (α * Δ) := by
    intro TX TY hTX hTY
    have hpos : 0 < α * Δ := mul_pos hα0 hΔpos
    have h1 : (TX.card : ℝ) ≤ 2 * t.codim / (α * Δ) := by
      rw [le_div_iff₀ hpos]; linarith
    have h2 : (TY.card : ℝ) ≤ 2 * t.codim / (α * Δ) := by
      rw [le_div_iff₀ hpos]; linarith
    have hu : ((TX ∪ TY).card : ℝ) ≤ TX.card + TY.card := by
      exact_mod_cast Finset.card_union_le TX TY
    have hadd : 2 * (t.codim : ℝ) / (α * Δ) + 2 * (t.codim : ℝ) / (α * Δ) =
        4 * (t.codim : ℝ) / (α * Δ) := by ring
    linarith
  have hexp1 : ∀ i : Fin m, i ∉ (∅ : Finset (Fin m)) →
      (α / 2) * Δ ≤ (φ.G₁.neighbors i \ (φ.G₁.neighborsSet ∅ ∪ fixedCoords t.rectX)).card := by
    intro i _
    rw [hX, fixedCoords_univ, BipartiteGraph.neighborsSet_empty, Finset.empty_union,
      Finset.sdiff_empty]
    have h1 := hG₁.card_neighborsSet_ge (S := {i}) (by simpa using hr)
    rw [BipartiteGraph.neighborsSet_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at h1
    nlinarith
  have hexp2 : ∀ i : Fin m, i ∉ (∅ : Finset (Fin m)) →
      (α / 2) * Δ ≤ (φ.G₂.neighbors i \ (φ.G₂.neighborsSet ∅ ∪ fixedCoords t.rectY)).card := by
    intro i _
    rw [hY, fixedCoords_univ, BipartiteGraph.neighborsSet_empty, Finset.empty_union,
      Finset.sdiff_empty]
    have h1 := hG₂.card_neighborsSet_ge (S := {i}) (by simpa using hr)
    rw [BipartiteGraph.neighborsSet_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at h1
    nlinarith
  have hcore := subcube_tree_falsify_core φ hG₁ hG₂ hr hα0 hα1 hγ0 hd hM t hv hsc le_rfl ∅ ∅
    (Nat.zero_le r) (Nat.zero_le r) (by simp) (by simp) (by simp) (by simp) hexp1 hexp2
  rw [hX, hY, Finset.univ_product_univ, Finset.union_empty, Finset.card_empty, Nat.cast_zero,
    sub_zero] at hcore
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) =
      ((Finset.univ : Finset (BitString n)).card : ℝ) *
        ((Finset.univ : Finset (BitString n)).card : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, Finset.card_univ]
  rw [hcard_prod]
  have hpos : (0 : ℝ) < ((Finset.univ : Finset (BitString n)).card : ℝ) *
      ((Finset.univ : Finset (BitString n)).card : ℝ) := by
    have : 0 < (Finset.univ : Finset (BitString n)).card := Finset.univ_nonempty.card_pos
    positivity
  rw [div_le_iff₀ hpos]
  have hfeq : (Finset.univ.filter fun xy : BitString n × BitString n ↦
        xy ∈ { xy | ∃ i, t.run xy.1 xy.2 = some i ∧ φ.clauseEval i xy.1 xy.2 = false }) =
      (Finset.univ.filter fun xy : BitString n × BitString n ↦
        ∃ i, t.run xy.1 xy.2 = some i ∧ i ∉ (∅ : Finset (Fin m)) ∧
          φ.clauseEval i xy.1 xy.2 = false) := by
    ext xy; simp
  rw [hfeq]
  linarith

end SubcubeLowerBound

/-! ### Main theorem for bipartite expander CNFs (`thm:bipartite-main`) -/

section BipartiteMain

/-- **Refuting bipartite expander CNFs (`thm:bipartite-main`, Sections 3 and 3.5)**:
Let `α > 0` be a constant, `G₁, G₂` be `(r, Δ, αΔ)`-expanders, and `φ` be a bipartite CNF over
`G₁, G₂` with arbitrary signs. Let `α' := min α 1`. Then for every binary deterministic
communication protocol `Π : {0, 1}^n × {0, 1}^n → Fin m` of depth
`d ≤ (α' ^ 2 / 56) * r * Δ`:
`Pr_{(x, y)}[C_{Π(x, y)}(x, y) = 0] ≤ (1 + 56 / α') * d * 2 ^ (-α' * Δ / 4) + exp (-d)`. -/
theorem bipartite_cnf_communication_bound {m n r Δ : ℕ} {α : ℝ} (hα : 0 < α)
    (φ : BipartiteCNF m n) (hG₁ : φ.G₁.IsExpander r Δ α) (hG₂ : φ.G₂.IsExpander r Δ α)
    (p : Protocol (BitString n) (BitString n) (Fin m))
    (hd : (p.depth : ℝ) ≤ ((min α 1) ^ 2 / 56) * r * Δ) :
    ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
      { xy | φ.clauseEval (p.run xy.1 xy.2) xy.1 xy.2 = false }).toReal ≤
      (1 + 56 / min α 1) * p.depth * (2 : ℝ) ^ (-(min α 1 * Δ / 4)) +
        Real.exp (-(p.depth : ℝ)) := by
  classical
  set α' : ℝ := min α 1
  have hα'0 : 0 < α' := lt_min hα zero_lt_one
  have hα'1 : α' ≤ 1 := min_le_right α 1
  have hG₁' : φ.G₁.IsExpander r Δ α' := hG₁.mono_alpha (min_le_left α 1)
  have hG₂' : φ.G₂.IsExpander r Δ α' := hG₂.mono_alpha (min_le_left α 1)
  let μ := PMF.uniformOfFintype (BitString n × BitString n)
  rcases Nat.eq_zero_or_pos p.depth with hd0 | hdpos
  · -- When `d = 0`, `exp (-0) = 1`, which trivially bounds any probability
    have hle1 : (μ.toOuterMeasure
        { xy | φ.clauseEval (p.run xy.1 xy.2) xy.1 xy.2 = false }).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)
    rw [hd0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, zero_add]
    exact hle1
  · -- Since `p.depth ≥ 1`, we necessarily have `r ≥ 1` and `Δ ≥ 1`
    have hr : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      rw [hr_eq, Nat.cast_zero, mul_zero, zero_mul] at hd
      have : (1 : ℝ) ≤ p.depth := by exact_mod_cast hdpos
      linarith
    have hΔ : 1 ≤ Δ := by
      by_contra hΔ0
      have hΔ_eq : Δ = 0 := by omega
      rw [hΔ_eq, Nat.cast_zero, mul_zero] at hd
      have : (1 : ℝ) ≤ p.depth := by exact_mod_cast hdpos
      linarith
    obtain ⟨t, hX, hY, hv, hsc, hcod, herr⟩ :=
      exists_subcube_protocol_exp_error p (γ := 1 / 2) (by norm_num) (by norm_num)
    have hcod14 : (t.codim : ℝ) ≤ 14 * p.depth := by
      have : (7 : ℝ) / (1 - 1 / 2) = 14 := by norm_num
      rwa [this] at hcod
    have hcod_bound : (t.codim : ℝ) ≤ α' ^ 2 * r * Δ / 4 := by
      calc (t.codim : ℝ) ≤ 14 * p.depth := hcod14
        _ ≤ 14 * ((α' ^ 2 / 56) * r * Δ) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ = α' ^ 2 * r * Δ / 4 := by ring
    have hsub_err := subcube_protocol_error_bound φ hG₁' hG₂' hr hΔ hα'0 hα'1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) t hX hY hv hsc hcod_bound
    -- Union bound: `C_{p.run} = 0` gives `t.run ≠ some (p.run)` or `∃ i, t.run = some i ∧ C_i = 0`
    have hunion :
        { xy : BitString n × BitString n | φ.clauseEval (p.run xy.1 xy.2) xy.1 xy.2 = false } ⊆
        { xy | ∃ i, t.run xy.1 xy.2 = some i ∧ φ.clauseEval i xy.1 xy.2 = false } ∪
        { xy | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) } := by
      intro xy hxy
      by_cases heq : t.run xy.1 xy.2 = some (p.run xy.1 xy.2)
      · exact Or.inl ⟨p.run xy.1 xy.2, heq, hxy⟩
      · exact Or.inr heq
    have hmeas : (μ.toOuterMeasure
          { xy | φ.clauseEval (p.run xy.1 xy.2) xy.1 xy.2 = false }).toReal ≤
        (μ.toOuterMeasure
          { xy | ∃ i, t.run xy.1 xy.2 = some i ∧ φ.clauseEval i xy.1 xy.2 = false }).toReal +
        (μ.toOuterMeasure
          { xy | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) }).toReal := by
      have h1 := (μ.toOuterMeasure.mono hunion).trans
        (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h2
    have hcoef : 1 + 4 * (t.codim : ℝ) / (α' * Δ) ≤ (1 + 56 / α') * p.depth := by
      have hd1 : (1 : ℝ) ≤ p.depth := by exact_mod_cast hdpos
      have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      have hΔpos : (0 : ℝ) < Δ := by linarith
      have h1 : 4 * (t.codim : ℝ) / (α' * Δ) ≤ (56 / α') * p.depth := by
        calc 4 * (t.codim : ℝ) / (α' * Δ)
            ≤ 4 * (14 * p.depth) / (α' * Δ) := by gcongr
          _ ≤ 4 * (14 * p.depth) / (α' * 1) := by
              gcongr
          _ = (56 / α') * p.depth := by ring
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 56) hα'0.le]
    have hexp_eq : -((1 / 2 : ℝ) * α' * Δ / 2) = -(α' * Δ / 4) := by ring
    rw [hexp_eq] at hsub_err
    have hterm1 : (1 + 4 * (t.codim : ℝ) / (α' * Δ)) * (2 : ℝ) ^ (-(α' * Δ / 4)) ≤
        (1 + 56 / α') * p.depth * (2 : ℝ) ^ (-(α' * Δ / 4)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith [hmeas, hsub_err, herr, hterm1]

end BipartiteMain

end Papers.arxiv_2507_12124
