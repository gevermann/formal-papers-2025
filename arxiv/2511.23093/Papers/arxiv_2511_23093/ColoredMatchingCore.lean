module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2511_23093.ColoredIntervalEqv
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.IntervalEqv
public import Papers.arxiv_2511_23093.MatchingCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Edge-Colored Ordered Matching Core Algorithm and Corollary 5

Formalizes colored collapsible blocks, `coloredMatchingCoreOpt`, `findColoredMatchingCore`, and
Section 6 Corollary 5 of Čertík, Feldmann, Nešetřil, and Rzążewski,
*On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main results

* `coloredMatchingCoreOpt_spec`, `coloredMatchingCoreOpt_eq_some_of_core`: exact characterization
  of the canonical colored ordered matching core.
* `corollary_5_find_colored_matching_core_in_P`, `colored_matching_core_problem_in_P`,
  `graphs_with_colored_matching_core_problem_in_P`: Section 6 Corollary 5.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Colored collapsible blocks and single-pass core equivalence -/

/-- Colored collapsible left-endpoint block test on a colored ordered matching `H`. -/
@[expose]
def isColoredCollapsibleBlockBool (H : ColoredOrderedGraph) (i j : ℕ) : Bool :=
  let m := H.numVertices
  isCollapsibleBlockBool H.toOrderedGraph i j &&
    (List.range m).all fun x => (List.range m).all fun y =>
      (List.range m).all fun r₁ => (List.range m).all fun r₂ =>
        !(decide (i ≤ x) && decide (x ≤ j) && decide (i ≤ y) && decide (y ≤ j)) ||
          (H.colorOpt x r₁).elim true fun c₁ =>
            (H.colorOpt y r₂).elim true fun c₂ => decide (c₁ = c₂)

/-- Canonical colored core equivalence relation on a colored ordered matching `H`. -/
@[expose]
def coloredMatchingCoreEqv (H : ColoredOrderedGraph) : List Bool :=
  let m := H.numVertices
  mkRel m fun u v =>
    ((List.range m).any fun i => (List.range m).any fun j =>
      decide (i ≤ u) && decide (u ≤ j) && decide (i ≤ v) && decide (v ≤ j) &&
        isColoredCollapsibleBlockBool H i j) ||
    ((List.range m).any fun u' => (List.range m).any fun v' =>
      H.toOrderedGraph.adjBool u u' && H.toOrderedGraph.adjBool v v' &&
        (List.range m).any fun i => (List.range m).any fun j =>
          decide (i ≤ u') && decide (u' ≤ j) && decide (i ≤ v') && decide (v' ≤ j) &&
            isColoredCollapsibleBlockBool H i j)

private theorem isColoredCollapsibleBlockBool_eq_true_iff (H : ColoredOrderedGraph) (i j : ℕ) :
    isColoredCollapsibleBlockBool H i j = true ↔
      isCollapsibleBlockBool H.toOrderedGraph i j = true ∧
      ∀ x y r₁ r₂ : Fin H.numVertices, ∀ c₁ c₂ : ℕ,
        i ≤ x.val → x.val ≤ j → i ≤ y.val → y.val ≤ j →
        H.colorOpt x.val r₁.val = some c₁ → H.colorOpt y.val r₂.val = some c₂ → c₁ = c₂ := by
  simp only [isColoredCollapsibleBlockBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x y r₁ r₂ c₁ c₂ hx1 hx2 hy1 hy2 hc1 hc2
    have h' := h x.val x.isLt y.val y.isLt r₁.val r₁.isLt r₂.val r₂.isLt
    simp only [hx1, hx2, hy1, hy2, and_self, not_true_eq_false, false_or, hc1, hc2,
      Option.elim_some, decide_eq_true_eq] at h'
    exact h'
  · intro h x hx y hy r₁ hr₁ r₂ hr₂
    by_cases hcond : ((i ≤ x ∧ x ≤ j) ∧ i ≤ y) ∧ y ≤ j
    · right
      cases hc1 : H.colorOpt x r₁ with
      | none => simp
      | some c₁ =>
        cases hc2 : H.colorOpt y r₂ with
        | none => simp
        | some c₂ =>
          simp only [Option.elim_some, decide_eq_true_eq]
          exact h ⟨x, hx⟩ ⟨y, hy⟩ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ c₁ c₂
            hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2 hc1 hc2
    · left; exact hcond

private theorem isColoredCollapsibleBlock_singleton {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) {x r : Fin H.numVertices}
    (hxr : x < r) (hadj : H.toSimpleGraph.Adj x r) :
    isColoredCollapsibleBlockBool H x.val x.val = true := by
  rw [isColoredCollapsibleBlockBool_eq_true_iff H]
  refine ⟨?_, fun u y r₁ r₂ c₁ c₂ hu1 hu2 hy1 hy2 hc1 hc2 => ?_⟩
  · rw [isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph]
    refine ⟨le_rfl, x.isLt, fun u h1 h2 => ?_,
      fun u z r₁ r₂ y hu1 hu2 hz1 hz2 hur₁ hzr₂ h1 h2 => ?_⟩
    · have hux : u = x := Fin.ext (le_antisymm h2 h1)
      subst hux; exact ⟨r, hxr, hadj⟩
    · have hux : u = x := Fin.ext (le_antisymm hu2 hu1)
      have hzx : z = x := Fin.ext (le_antisymm hz2 hz1)
      subst u; subst z
      obtain ⟨_, _, huniq⟩ := hH x
      have hr1 : r₁ = r := (huniq r₁ hur₁).trans (huniq r hadj).symm
      have hr2 : r₂ = r := (huniq r₂ hzr₂).trans (huniq r hadj).symm
      subst r₁; subst r₂
      have hyr : y = r := le_antisymm h2 h1
      subst y; exact ⟨x, le_rfl, le_rfl, hadj⟩
  · have hux : u = x := Fin.ext (le_antisymm hu2 hu1)
    have hyx : y = x := Fin.ext (le_antisymm hy2 hy1)
    subst u; subst y
    have hr1 : r₁ = r :=
      ((hH x).choose_spec.2 r₁ ((H.colorOpt_isSome_iff x r₁).mp (by rw [hc1]; rfl))).trans
      ((hH x).choose_spec.2 r hadj).symm
    have hr2 : r₂ = r :=
      ((hH x).choose_spec.2 r₂ ((H.colorOpt_isSome_iff x r₂).mp (by rw [hc2]; rfl))).trans
      ((hH x).choose_spec.2 r hadj).symm
    subst r₁; subst r₂
    exact Option.some.inj (hc1.symm.trans hc2)

private theorem isColoredCollapsibleBlock_union {H : ColoredOrderedGraph} {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : isColoredCollapsibleBlockBool H i₁ j₁ = true)
    (h2 : isColoredCollapsibleBlockBool H i₂ j₂ = true)
    {u : Fin H.numVertices} (hu1 : i₁ ≤ u.val) (hu1' : u.val ≤ j₁)
    (hu2 : i₂ ≤ u.val) (hu2' : u.val ≤ j₂) :
    isColoredCollapsibleBlockBool H (min i₁ i₂) (max j₁ j₂) = true := by
  obtain ⟨hb1, hc1⟩ := (isColoredCollapsibleBlockBool_eq_true_iff H i₁ j₁).mp h1
  obtain ⟨hb2, hc2⟩ := (isColoredCollapsibleBlockBool_eq_true_iff H i₂ j₂).mp h2
  obtain ⟨hi1, hj1, hl1, hint1⟩ :=
    (isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i₁ j₁).mp hb1
  obtain ⟨hi2, hj2, hl2, hint2⟩ :=
    (isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i₂ j₂).mp hb2
  rw [isColoredCollapsibleBlockBool_eq_true_iff H]
  have hmem : ∀ x : ℕ, min i₁ i₂ ≤ x → x ≤ max j₁ j₂ → (i₁ ≤ x ∧ x ≤ j₁) ∨ (i₂ ≤ x ∧ x ≤ j₂) := by
    intro x hlo hhi; omega
  refine ⟨?_, fun x y r₁ r₂ c₁ c₂ hx1 hx2 hy1 hy2 hcx hcy => ?_⟩
  · rw [isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph]
    refine ⟨by omega, by omega, fun x hlo hhi => ?_,
      fun x z r₁ r₂ y hx1 hx2 hz1 hz2 hxr₁ hzr₂ hr₁y hyr₂ => ?_⟩
    · rcases hmem x.val hlo hhi with ⟨a, b⟩ | ⟨a, b⟩
      · exact hl1 x a b
      · exact hl2 x a b
    · obtain ⟨ru, -, huru⟩ := hl1 u hu1 hu1'
      rcases hmem x.val hx1 hx2 with ⟨hx_a, hx_b⟩ | ⟨hx_a, hx_b⟩ <;>
        rcases hmem z.val hz1 hz2 with ⟨hz_a, hz_b⟩ | ⟨hz_a, hz_b⟩
      · obtain ⟨w, hw1, hw2, hwy⟩ := hint1 x z r₁ r₂ y hx_a hx_b hz_a hz_b hxr₁ hzr₂ hr₁y hyr₂
        exact ⟨w, by omega, by omega, hwy⟩
      · rcases le_total y ru with hyru | hruy
        · obtain ⟨w, hw1, hw2, hwy⟩ := hint1 x u r₁ ru y hx_a hx_b hu1 hu1' hxr₁ huru hr₁y hyru
          exact ⟨w, by omega, by omega, hwy⟩
        · obtain ⟨w, hw1, hw2, hwy⟩ := hint2 u z ru r₂ y hu2 hu2' hz_a hz_b huru hzr₂ hruy hyr₂
          exact ⟨w, by omega, by omega, hwy⟩
      · rcases le_total y ru with hyru | hruy
        · obtain ⟨w, hw1, hw2, hwy⟩ := hint2 x u r₁ ru y hx_a hx_b hu2 hu2' hxr₁ huru hr₁y hyru
          exact ⟨w, by omega, by omega, hwy⟩
        · obtain ⟨w, hw1, hw2, hwy⟩ := hint1 u z ru r₂ y hu1 hu1' hz_a hz_b huru hzr₂ hruy hyr₂
          exact ⟨w, by omega, by omega, hwy⟩
      · obtain ⟨w, hw1, hw2, hwy⟩ := hint2 x z r₁ r₂ y hx_a hx_b hz_a hz_b hxr₁ hzr₂ hr₁y hyr₂
        exact ⟨w, by omega, by omega, hwy⟩
  · obtain ⟨ru, -, huru⟩ := hl1 u hu1 hu1'
    obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp ((H.colorOpt_isSome_iff u ru).mpr huru)
    rcases hmem x.val hx1 hx2 with ⟨hx_a, hx_b⟩ | ⟨hx_a, hx_b⟩ <;>
      rcases hmem y.val hy1 hy2 with ⟨hy_a, hy_b⟩ | ⟨hy_a, hy_b⟩
    · exact hc1 x y r₁ r₂ c₁ c₂ hx_a hx_b hy_a hy_b hcx hcy
    · exact (hc1 x u r₁ ru c₁ cu hx_a hx_b hu1 hu1' hcx hcu).trans
        (hc2 u y ru r₂ cu c₂ hu2 hu2' hy_a hy_b hcu hcy)
    · exact (hc2 x u r₁ ru c₁ cu hx_a hx_b hu2 hu2' hcx hcu).trans
        (hc1 u y ru r₂ cu c₂ hu1 hu1' hy_a hy_b hcu hcy)
    · exact hc2 x y r₁ r₂ c₁ c₂ hx_a hx_b hy_a hy_b hcx hcy

private theorem eqvGet_coloredMatchingCoreEqv_iff (H : ColoredOrderedGraph)
    (u v : Fin H.numVertices) :
    eqvGet H.numVertices (coloredMatchingCoreEqv H) u.val v.val = true ↔
      (∃ i j, i ≤ u.val ∧ u.val ≤ j ∧ i ≤ v.val ∧ v.val ≤ j ∧
        isColoredCollapsibleBlockBool H i j = true) ∨
      (∃ u' v' : Fin H.numVertices, H.toSimpleGraph.Adj u u' ∧ H.toSimpleGraph.Adj v v' ∧
        ∃ i j, i ≤ u'.val ∧ u'.val ≤ j ∧ i ≤ v'.val ∧ v'.val ≤ j ∧
          isColoredCollapsibleBlockBool H i j = true) := by
  rw [coloredMatchingCoreEqv, eqvGet_mkRel u.isLt v.isLt]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨i, _, j, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩ |
      ⟨u', hu', v', hv', ⟨ha1, ha2⟩, ⟨i, _, j, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩⟩)
    · exact Or.inl ⟨i, j, h1, h2, h3, h4, hcb⟩
    · exact Or.inr ⟨⟨u', hu'⟩, ⟨v', hv'⟩, (H.toOrderedGraph.adjBool_eq_true_iff u ⟨u', hu'⟩).mp ha1,
        (H.toOrderedGraph.adjBool_eq_true_iff v ⟨v', hv'⟩).mp ha2, i, j, h1, h2, h3, h4, hcb⟩
  · rintro (⟨i, j, h1, h2, h3, h4, hcb⟩ | ⟨u', v', ha1, ha2, i, j, h1, h2, h3, h4, hcb⟩)
    · have hb := ((isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hcb).1
      have hjm := ((isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb).2.1
      have him : i < H.numVertices := by
        have := ((isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb).1; omega
      exact Or.inl ⟨i, him, j, hjm, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩
    · have hb := ((isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hcb).1
      have hjm := ((isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb).2.1
      have him : i < H.numVertices := by
        have := ((isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb).1; omega
      exact Or.inr ⟨u'.val, u'.isLt, v'.val, v'.isLt,
        ⟨(H.toOrderedGraph.adjBool_eq_true_iff u u').mpr ha1,
         (H.toOrderedGraph.adjBool_eq_true_iff v v').mpr ha2⟩,
        i, him, j, hjm, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩

private theorem colored_left_not_right {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) {x r : Fin H.numVertices}
    (hxr : H.toSimpleGraph.Adj x r) (hcb : ∃ i j, i ≤ x.val ∧ x.val ≤ j ∧
      isColoredCollapsibleBlockBool H i j = true) : x < r := by
  obtain ⟨i, j, hix, hxj, hblk⟩ := hcb
  obtain ⟨hb, _⟩ := (isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hblk
  obtain ⟨_, _, hleft, _⟩ := (isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb
  obtain ⟨r', hxr', hadj'⟩ := hleft x hix hxj
  obtain ⟨_, _, huniq⟩ := hH x
  have : r = r' := (huniq r hxr).trans (huniq r' hadj').symm
  rwa [this]

/-- `coloredMatchingCoreEqv H` is an interval equivalence relation on any colored matching. -/
theorem isIntervalEqv_coloredMatchingCoreEqv {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    IsIntervalEqv H.numVertices (coloredMatchingCoreEqv H) := by
  refine ⟨length_mkRel H.numVertices _, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [eqvGet_coloredMatchingCoreEqv_iff H]
    obtain ⟨w, huw, _⟩ := hH u
    have hne : u ≠ w := fun h => H.toSimpleGraph.loopless.irrefl u (h ▸ huw)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨u.val, u.val, le_rfl, le_rfl, le_rfl, le_rfl,
        isColoredCollapsibleBlock_singleton hH hlt huw⟩
    · exact Or.inr ⟨w, w, huw, huw, w.val, w.val, le_rfl, le_rfl, le_rfl, le_rfl,
        isColoredCollapsibleBlock_singleton hH hgt huw.symm⟩
  · intro u v h
    rw [eqvGet_coloredMatchingCoreEqv_iff H] at h ⊢
    rcases h with ⟨i, j, h1, h2, h3, h4, hcb⟩ | ⟨u', v', ha1, ha2, i, j, h1, h2, h3, h4, hcb⟩
    · exact Or.inl ⟨i, j, h3, h4, h1, h2, hcb⟩
    · exact Or.inr ⟨v', u', ha2, ha1, i, j, h3, h4, h1, h2, hcb⟩
  · intro u v w huv hvw
    rw [eqvGet_coloredMatchingCoreEqv_iff H] at huv hvw ⊢
    rcases huv with ⟨i₁, j₁, hu1, hu1', hv1, hv1', hcb1⟩ |
        ⟨u', v', hau, hav, i₁, j₁, hu1, hu1', hv1, hv1', hcb1⟩
    · rcases hvw with ⟨i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩ |
          ⟨v', w', hav, haw, i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩
      · exact Or.inl ⟨min i₁ i₂, max j₁ j₂, by omega, by omega, by omega, by omega,
          isColoredCollapsibleBlock_union hcb1 hcb2 hv1 hv1' hv2 hv2'⟩
      · exfalso
        have h1 := colored_left_not_right hH hav ⟨i₁, j₁, hv1, hv1', hcb1⟩
        have h2 := colored_left_not_right hH hav.symm ⟨i₂, j₂, hv2, hv2', hcb2⟩
        exact lt_asymm h1 h2
    · rcases hvw with ⟨i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩ |
          ⟨v₂, w', hav2, haw, i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩
      · exfalso
        have h1 := colored_left_not_right hH hav.symm ⟨i₁, j₁, hv1, hv1', hcb1⟩
        have h2 := colored_left_not_right hH hav ⟨i₂, j₂, hv2, hv2', hcb2⟩
        exact lt_asymm h1 h2
      · obtain ⟨_, _, huniq⟩ := hH v
        have hv_eq : v' = v₂ := (huniq v' hav).trans (huniq v₂ hav2).symm
        subst hv_eq
        exact Or.inr ⟨u', w', hau, haw, min i₁ i₂, max j₁ j₂,
          by omega, by omega, by omega, by omega,
          isColoredCollapsibleBlock_union hcb1 hcb2 hv1 hv1' hv2 hv2'⟩
  · intro a b u hab hau hub
    rw [eqvGet_coloredMatchingCoreEqv_iff H] at hab ⊢
    rcases hab with ⟨i, j, ha1, ha2, hb1, hb2, hcb⟩ |
        ⟨a', b', haa', hbb', i, j, ha1, ha2, hb1, hb2, hcb⟩
    · exact Or.inl ⟨i, j, ha1, ha2, le_trans ha1 (Fin.le_iff_val_le_val.mp hau),
        le_trans (Fin.le_iff_val_le_val.mp hub) hb2, hcb⟩
    · obtain ⟨hb, _⟩ := (isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hcb
      obtain ⟨_, _, _, hint⟩ := (isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph i j).mp hb
      obtain ⟨w, hiw, hwj, hwu⟩ := hint a' b' a b u ha1 ha2 hb1 hb2 haa'.symm hbb'.symm hau hub
      exact Or.inr ⟨a', w, haa', hwu.symm, i, j, ha1, ha2, hiw, hwj, hcb⟩

/-- `coloredMatchingCoreEqv H` is valid (independent and color-uniform) on any colored matching. -/
theorem coloredEqvValid_coloredMatchingCoreEqv {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    coloredEqvValid H (coloredMatchingCoreEqv H) = true := by
  rw [coloredEqvValid_eq_true_iff]
  refine ⟨?_, ?_⟩
  · rw [eqvIsIndependent_eq_true_iff]
    intro u v huv
    by_contra htrue
    have h := (eqvGet_coloredMatchingCoreEqv_iff H u v).mp (Bool.eq_true_of_not_eq_false htrue)
    rcases h with ⟨i, j, hu1, hu2, hv1, hv2, hcb⟩ |
        ⟨u', v', huu', hvv', i, j, hu1, hu2, hv1, hv2, hcb⟩
    · exact lt_asymm (colored_left_not_right hH huv ⟨i, j, hu1, hu2, hcb⟩)
        (colored_left_not_right hH huv.symm ⟨i, j, hv1, hv2, hcb⟩)
    · obtain ⟨_, _, hu⟩ := hH u; have hv_u' : v = u' := (hu v huv).trans (hu u' huu').symm
      obtain ⟨_, _, hv⟩ := hH v; have hu_v' : u = v' := (hv u huv.symm).trans (hv v' hvv').symm
      subst hv_u'; subst hu_v'
      exact lt_asymm (colored_left_not_right hH huv ⟨i, j, hv1, hv2, hcb⟩)
        (colored_left_not_right hH huv.symm ⟨i, j, hu1, hu2, hcb⟩)
  · intro u a v b c₁ c₂ heq hc1 hc2
    rcases (eqvGet_coloredMatchingCoreEqv_iff H u a).mp heq with
      ⟨i, j, hu1, hu2, ha1, ha2, hcb⟩ | ⟨u', a', huu', haa', i, j, hu1, hu2, ha1, ha2, hcb⟩
    · exact ((isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hcb).2 u a v b c₁ c₂
        hu1 hu2 ha1 ha2 hc1 hc2
    · have huv : H.toSimpleGraph.Adj u v := (H.colorOpt_isSome_iff u v).mp (by rw [hc1]; rfl)
      have hab : H.toSimpleGraph.Adj a b := (H.colorOpt_isSome_iff a b).mp (by rw [hc2]; rfl)
      have hv_u' : v = u' := ((hH u).choose_spec.2 v huv).trans ((hH u).choose_spec.2 u' huu').symm
      have hb_a' : b = a' := ((hH a).choose_spec.2 b hab).trans ((hH a).choose_spec.2 a' haa').symm
      subst hv_u'; subst hb_a'
      exact ((isColoredCollapsibleBlockBool_eq_true_iff H i j).mp hcb).2 v b u a c₁ c₂
        hu1 hu2 ha1 ha2 ((H.colorOpt_symm v u).trans hc1) ((H.colorOpt_symm b a).trans hc2)

/-- `coloredQuotientGraph H (coloredMatchingCoreEqv H)` is an ordered matching. -/
theorem isOrderedMatching_coloredMatchingCore {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    IsOrderedMatching (coloredQuotientGraph H (coloredMatchingCoreEqv H)).toSimpleGraph := by
  have heqv := isIntervalEqv_coloredMatchingCoreEqv hH
  have hvalid := coloredEqvValid_coloredMatchingCoreEqv hH
  intro i
  let u : Fin H.numVertices :=
    ⟨(eqvReps H.numVertices (coloredMatchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  obtain ⟨v, huv, _⟩ := hH u
  have hrep_u : repOf heqv u = i := repOf_reps heqv i
  have hq : (coloredQuotientGraph H (coloredMatchingCoreEqv H)).toSimpleGraph.Adj i (repOf heqv v)
    :=
    hrep_u ▸ (coloredQuotientHom heqv hvalid).toOrderedHom.map_rel' huv
  refine ⟨repOf heqv v, hq, fun j hj => ?_⟩
  obtain ⟨_, u', v', hu', hv', hu'v'⟩ := (coloredQuotientGraph_adj_iff heqv hvalid i j).mp hj
  have heqv_uu' : eqvGet H.numVertices (coloredMatchingCoreEqv H) u.val u'.val = true :=
    (repOf_eq_iff heqv u u').mp (hrep_u.trans hu'.symm)
  have heqv_vv' : eqvGet H.numVertices (coloredMatchingCoreEqv H) v.val v'.val = true := by
    rw [eqvGet_coloredMatchingCoreEqv_iff H] at heqv_uu' ⊢
    rcases heqv_uu' with ⟨i0, j0, h1, h2, h3, h4, hcb⟩ |
        ⟨a', b', ha', hb', i0, j0, h1, h2, h3, h4, hcb⟩
    · exact Or.inr ⟨u, u', huv.symm, hu'v'.symm, i0, j0, h1, h2, h3, h4, hcb⟩
    · have hv_a' : v = a' := ((hH u).choose_spec.2 v huv).trans ((hH u).choose_spec.2 a' ha').symm
      have hv'_b' : v' = b' :=
        ((hH u').choose_spec.2 v' hu'v').trans ((hH u').choose_spec.2 b' hb').symm
      subst hv_a'; subst hv'_b'
      exact Or.inl ⟨i0, j0, h1, h2, h3, h4, hcb⟩
  exact hv'.symm.trans ((repOf_eq_iff heqv v v').mpr heqv_vv').symm

/-- `coloredQuotientGraph H (coloredMatchingCoreEqv H)` embeds into `H` as a colored ordered
retract. -/
theorem coloredMatchingCore_retract {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    ∃ emb : ColoredOrderedSubgraphEmb (coloredQuotientGraph H (coloredMatchingCoreEqv H)) H,
      ∀ i, repOf (isIntervalEqv_coloredMatchingCoreEqv hH) (emb i) = i := by
  classical
  have heqv := isIntervalEqv_coloredMatchingCoreEqv hH
  have hvalid := coloredEqvValid_coloredMatchingCoreEqv hH
  have hG' := isOrderedMatching_coloredMatchingCore hH
  let G' := coloredQuotientGraph H (coloredMatchingCoreEqv H)
  let repU : Fin G'.numVertices → Fin H.numVertices := fun i =>
    ⟨(eqvReps H.numVertices (coloredMatchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  have hrepU : ∀ i, repOf heqv (repU i) = i := repOf_reps heqv
  let mateH : Fin H.numVertices → Fin H.numVertices := fun u => (hH u).choose
  have hmateH_adj : ∀ u, H.toSimpleGraph.Adj u (mateH u) := fun u => (hH u).choose_spec.1
  let mateQ : Fin G'.numVertices → Fin G'.numVertices := fun i => (hG' i).choose
  have hmateQ_adj : ∀ i, G'.toSimpleGraph.Adj i (mateQ i) := fun i => (hG' i).choose_spec.1
  have hmateQ_rep : ∀ u, repOf heqv (mateH u) = mateQ (repOf heqv u) := fun u =>
    (hG' (repOf heqv u)).choose_spec.2 _
      ((coloredQuotientHom heqv hvalid).toOrderedHom.map_rel' (hmateH_adj u))
  have hmateQ_invol : ∀ i, mateQ (mateQ i) = i := fun i =>
    ((hG' (mateQ i)).choose_spec.2 i (hmateQ_adj i).symm).symm
  let embFun : Fin G'.numVertices → Fin H.numVertices := fun i =>
    if i < mateQ i then repU i else mateH (repU (mateQ i))
  have hemb_rep : ∀ i, repOf heqv (embFun i) = i := by
    intro i; dsimp [embFun]; split_ifs
    · exact hrepU i
    · rw [hmateQ_rep, hrepU, hmateQ_invol]
  have hemb_strict : StrictMono embFun := by
    intro i j hij; by_contra hge
    have hmon := repOf_monotone heqv (le_of_not_gt hge)
    rw [hemb_rep, hemb_rep] at hmon; exact not_lt_of_ge hmon hij
  have hemb_color : ∀ {i j : Fin G'.numVertices} {c : ℕ},
      G'.colorOpt i.val j.val = some c → H.colorOpt (embFun i).val (embFun j).val = some c := by
    intro i j c hc
    have hij : G'.toSimpleGraph.Adj i j := (G'.colorOpt_isSome_iff i j).mp (by rw [hc]; rfl)
    have hj_eq : j = mateQ i := (hG' i).choose_spec.2 j hij
    have hi_eq : i = mateQ j := (hG' j).choose_spec.2 i hij.symm
    have hne : i ≠ mateQ i := fun h => by
      have h' := hmateQ_adj i; rw [← h] at h'; exact G'.toSimpleGraph.loopless.irrefl i h'
    have hH_adj : H.toSimpleGraph.Adj (embFun i) (embFun j) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬(j < mateQ j) := by rw [hj_eq, hmateQ_invol]; exact not_lt_of_gt hlt
        simp only [embFun, hlt, hnot, ↓reduceIte]; rw [← hi_eq]; exact hmateH_adj (repU i)
      · have hnot : ¬(i < mateQ i) := not_lt_of_gt hgt
        have hjlt : j < mateQ j := by rwa [hj_eq, hmateQ_invol]
        simp only [embFun, hnot, hjlt, ↓reduceIte]; rw [← hj_eq]; exact (hmateH_adj (repU j)).symm
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((H.colorOpt_isSome_iff _ _).mpr hH_adj)
    have hq' : G'.colorOpt (repOf heqv (embFun i)).val (repOf heqv (embFun j)).val = some c' :=
      (coloredQuotientHom heqv hvalid).map_color' hc'
    rw [hemb_rep, hemb_rep] at hq'
    rwa [Option.some.inj (hq'.symm.trans hc)] at hc'
  exact ⟨⟨embFun, hemb_strict, hemb_color⟩, hemb_rep⟩

/-- Every colored ordered homomorphism from `G' = coloredQuotientGraph H (coloredMatchingCoreEqv H)`
to ANY colored ordered matching `M` is injective. -/
theorem coloredMatchingCore_hom_injective {H M : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) (hM : IsOrderedMatching M.toSimpleGraph)
    (f : ColoredOrderedHom (coloredQuotientGraph H (coloredMatchingCoreEqv H)) M) :
    Function.Injective f := by
  classical
  have heqv := isIntervalEqv_coloredMatchingCoreEqv hH
  have hvalid := coloredEqvValid_coloredMatchingCoreEqv hH
  have hG' := isOrderedMatching_coloredMatchingCore hH
  let G' := coloredQuotientGraph H (coloredMatchingCoreEqv H)
  let rep : Fin H.numVertices → Fin G'.numVertices := repOf heqv
  have hrep_surj : Function.Surjective rep := fun i =>
    ⟨⟨(eqvReps H.numVertices (coloredMatchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩, repOf_reps heqv i⟩
  let g : ColoredOrderedHom H M := f.comp (coloredQuotientHom heqv hvalid)
  intro a b hab
  by_contra hne
  let w0 := f a
  obtain ⟨w0', hw0', huniq_w0⟩ := hM w0
  have hw0_ne : w0 ≠ w0' := fun h => M.toSimpleGraph.loopless.irrefl w0 (h ▸ hw0')
  have hcontra : ∀ (w w' : Fin M.numVertices), M.toSimpleGraph.Adj w w' → w < w' →
      ∀ (a₁ b₁ : Fin G'.numVertices), a₁ < b₁ → f a₁ = w → f b₁ = w → False := by
    intro w w' hww' hlt_w a₁ b₁ hab₁ hfa₁ hfb₁
    obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.mp ((M.colorOpt_isSome_iff w w').mpr hww')
    let S : Finset (Fin H.numVertices) := Finset.univ.filter fun u => g u = w
    obtain ⟨ua, hua⟩ := hrep_surj a₁
    obtain ⟨ub, hub⟩ := hrep_surj b₁
    have hua_S : ua ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change f (rep ua) = w; rw [hua, hfa₁]⟩
    have hub_S : ub ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change f (rep ub) = w; rw [hub, hfb₁]⟩
    let i0 : Fin H.numVertices := S.min' ⟨ua, hua_S⟩
    let j0 : Fin H.numVertices := S.max' ⟨ub, hub_S⟩
    have hi0_S : i0 ∈ S := Finset.min'_mem S _
    have hj0_S : j0 ∈ S := Finset.max'_mem S _
    have hi0_le_j0 : i0 ≤ j0 := le_trans (Finset.min'_le S ua hua_S) (Finset.le_max' S ua hua_S)
    have hS_eq : ∀ u : Fin H.numVertices, (i0 ≤ u ∧ u ≤ j0) ↔ g u = w := by
      intro u
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun hg => ⟨Finset.min'_le S u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩),
        Finset.le_max' S u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)⟩⟩
      exact le_antisymm ((Finset.mem_filter.mp hj0_S).2 ▸ g.monotone' h2)
        ((Finset.mem_filter.mp hi0_S).2 ▸ g.monotone' h1)
    have hblk : isColoredCollapsibleBlockBool H i0.val j0.val = true := by
      rw [isColoredCollapsibleBlockBool_eq_true_iff H]
      refine ⟨?_, fun x y r₁ r₂ c₁ c₂ hx1 hx2 hy1 hy2 hcx hcy => ?_⟩
      · rw [isCollapsibleBlockBool_eq_true_iff H.toOrderedGraph]
        refine ⟨hi0_le_j0, j0.isLt, fun x hix hxj => ?_,
          fun x z r₁ r₂ y hix hxj hiz hzj hxr₁ hzr₂ hr₁y hyr₂ => ?_⟩
        · obtain ⟨r, hxr, _⟩ := hH x
          have hgx : g x = w := (hS_eq x).mp ⟨hix, hxj⟩
          have hgr : g r = w' := by
            have hadj : M.toSimpleGraph.Adj (g x) (g r) := g.toOrderedHom.map_rel' hxr
            rw [hgx] at hadj
            exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
          have hlt_xr : x < r := by
            by_contra hge
            have hmon : g r ≤ g x := g.monotone' (le_of_not_gt hge)
            rw [hgx, hgr] at hmon; exact not_lt_of_ge hmon hlt_w
          exact ⟨r, hlt_xr, hxr⟩
        · have hgx : g x = w := (hS_eq x).mp ⟨hix, hxj⟩
          have hgz : g z = w := (hS_eq z).mp ⟨hiz, hzj⟩
          have hgr₁ : g r₁ = w' := by
            have hadj : M.toSimpleGraph.Adj (g x) (g r₁) := g.toOrderedHom.map_rel' hxr₁
            rw [hgx] at hadj
            exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
          have hgr₂ : g r₂ = w' := by
            have hadj : M.toSimpleGraph.Adj (g z) (g r₂) := g.toOrderedHom.map_rel' hzr₂
            rw [hgz] at hadj
            exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
          have hgy : g y = w' := le_antisymm (hgr₂ ▸ g.monotone' hyr₂) (hgr₁ ▸ g.monotone' hr₁y)
          obtain ⟨u_mate, hyu, _⟩ := hH y
          have hgu : g u_mate = w := by
            have hadj : M.toSimpleGraph.Adj (g y) (g u_mate) := g.toOrderedHom.map_rel' hyu
            rw [hgy] at hadj
            exact ((hM w').choose_spec.2 _ hadj).trans ((hM w').choose_spec.2 w hww'.symm).symm
          have hu_mem := (hS_eq u_mate).mpr hgu
          exact ⟨u_mate, hu_mem.1, hu_mem.2, hyu.symm⟩
      · have hgx : g x = w := (hS_eq x).mp ⟨hx1, hx2⟩
        have hgy : g y = w := (hS_eq y).mp ⟨hy1, hy2⟩
        have hxr₁ : H.toSimpleGraph.Adj x r₁ := (H.colorOpt_isSome_iff x r₁).mp (by rw [hcx]; rfl)
        have hyr₂ : H.toSimpleGraph.Adj y r₂ := (H.colorOpt_isSome_iff y r₂).mp (by rw [hcy]; rfl)
        have hgr₁ : g r₁ = w' := by
          have hadj : M.toSimpleGraph.Adj (g x) (g r₁) := g.toOrderedHom.map_rel' hxr₁
          rw [hgx] at hadj
          exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
        have hgr₂ : g r₂ = w' := by
          have hadj : M.toSimpleGraph.Adj (g y) (g r₂) := g.toOrderedHom.map_rel' hyr₂
          rw [hgy] at hadj
          exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
        have hm1 : M.colorOpt (g x).val (g r₁).val = some c₁ := g.map_color' hcx
        rw [hgx, hgr₁] at hm1
        have hm2 : M.colorOpt (g y).val (g r₂).val = some c₂ := g.map_color' hcy
        rw [hgy, hgr₂] at hm2
        exact Option.some.inj (hm1.symm.trans hm2)
    have hua_b := (hS_eq ua).mpr (by change f (rep ua) = w; rw [hua, hfa₁])
    have hub_b := (hS_eq ub).mpr (by change f (rep ub) = w; rw [hub, hfb₁])
    have heqv_ab : eqvGet H.numVertices (coloredMatchingCoreEqv H) ua.val ub.val = true :=
      (eqvGet_coloredMatchingCoreEqv_iff H ua ub).mpr
        (Or.inl ⟨i0.val, j0.val, hua_b.1, hua_b.2, hub_b.1, hub_b.2, hblk⟩)
    have hrep_eq : rep ua = rep ub := (repOf_eq_iff heqv ua ub).mpr heqv_ab
    rw [hua, hub] at hrep_eq
    exact ne_of_lt hab₁ hrep_eq
  rcases lt_or_gt_of_ne hw0_ne with hlt | hgt
  · rcases lt_or_gt_of_ne hne with hab_lt | hba_lt
    · exact hcontra w0 w0' hw0' hlt a b hab_lt rfl hab.symm
    · exact hcontra w0 w0' hw0' hlt b a hba_lt hab.symm rfl
  · obtain ⟨a', haa', _⟩ := hG' a
    obtain ⟨b', hbb', _⟩ := hG' b
    have hfa' : f a' = w0' :=
      (huniq_w0 (f a') (f.toOrderedHom.map_rel' haa')).trans (huniq_w0 w0' hw0').symm
    have hfb' : f b' = w0' := by
      have hbb_m : M.toSimpleGraph.Adj (f b) (f b') := f.toOrderedHom.map_rel' hbb'
      rw [← hab] at hbb_m
      exact (huniq_w0 (f b') hbb_m).trans (huniq_w0 w0' hw0').symm
    have hne' : a' ≠ b' := fun heq => by
      subst heq; obtain ⟨_, _, hu⟩ := hG' a'
      exact hne ((hu a haa'.symm).trans (hu b hbb'.symm).symm)
    rcases lt_or_gt_of_ne hne' with hlt' | hgt'
    · exact hcontra w0' w0 hw0'.symm hgt a' b' hlt' hfa' hfb'
    · exact hcontra w0' w0 hw0'.symm hgt b' a' hgt' hfb' hfa'

/-- `coloredQuotientGraph H (coloredMatchingCoreEqv H)` is a colored ordered core. -/
theorem isColoredOrderedCore_coloredMatchingCore {H : ColoredOrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    IsColoredOrderedCore (coloredQuotientGraph H (coloredMatchingCoreEqv H)) := fun f =>
  Finite.injective_iff_surjective.mp
    (coloredMatchingCore_hom_injective hH (isOrderedMatching_coloredMatchingCore hH) f)

/-! ### Full colored matching core finder (`coloredMatchingCoreOpt`, `findColoredMatchingCore`) -/

/-- Compute `some G'` (the canonical colored ordered matching core of `G`) when it exists. -/
@[expose]
def coloredMatchingCoreOpt (G : ColoredOrderedGraph) : Option ColoredOrderedGraph :=
  if G.numVertices == 0 then some ⟨0, []⟩
  else
    let G₁ := G.removeIsolated
    if G₁.numVertices == 0 then none
    else
      let eqv₁ := finestMatchingEqv G₁.toOrderedGraph
      if !coloredEqvValid G₁ eqv₁ then none
      else
        let G₀ := coloredQuotientGraph G₁ eqv₁
        some (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀))

/-- Total polynomial-time colored matching-core finder (Section 6, Corollary 5). -/
@[expose]
def findColoredMatchingCore (G : ColoredOrderedGraph) : ColoredOrderedGraph :=
  (coloredMatchingCoreOpt G).getD ⟨0, []⟩

/-- Specification of `coloredMatchingCoreOpt`. -/
theorem coloredMatchingCoreOpt_spec {G G' : ColoredOrderedGraph}
    (h : coloredMatchingCoreOpt G = some G') :
    IsOrderedMatching G'.toSimpleGraph ∧
      IsColoredOrderedCoreOf G' G ∧
      ∀ M : ColoredOrderedGraph, IsOrderedMatching M.toSimpleGraph →
        (HasColoredOrderedHom G M ↔ HasColoredOrderedSubgraph G' M) := by
  unfold coloredMatchingCoreOpt at h
  by_cases h0 : G.numVertices = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨fun v => Fin.elim0 v, ⟨fun _ y => y.elim0,
      ⟨⟨fun v => (h0 ▸ v).elim0, fun u => (h0 ▸ u).elim0, fun {u} => (h0 ▸ u).elim0⟩⟩,
      ⟨⟨fun v => v.elim0, fun u => u.elim0, fun {u} => u.elim0⟩⟩⟩, ?_⟩
    intro M _
    exact ⟨fun _ => ⟨⟨fun v => v.elim0, fun a => a.elim0, fun {u} => u.elim0⟩⟩,
      fun _ => ⟨⟨fun v => (h0 ▸ v).elim0, fun u => (h0 ▸ u).elim0, fun {u} => (h0 ▸ u).elim0⟩⟩⟩
  · have h0b : (G.numVertices == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
    set G₁ := G.removeIsolated
    by_cases h1 : G₁.numVertices = 0
    · simp [h1] at h
    · have h1b : (G₁.numVertices == 0) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
      set eqv₁ := finestMatchingEqv G₁.toOrderedGraph
      by_cases hvalid : coloredEqvValid G₁ eqv₁ = true
      · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at h
        subst h
        set G₀ := coloredQuotientGraph G₁ eqv₁
        have heqv₁ := isIntervalEqv_finestMatchingEqv G₁.toOrderedGraph
        have hnoiso : ∀ u : Fin G₁.numVertices, ∃ v : Fin G₁.numVertices,
          G₁.toSimpleGraph.Adj u v := by
          intro i
          obtain ⟨j, hj⟩ := G.toOrderedGraph.removeIsolated_no_isolated i
          exact ⟨j, (G.removeIsolated_toSimpleGraph_adj i j).mpr
            ((G.toOrderedGraph.removeIsolated_adj_iff i j).mp hj)⟩
        have hG₀ : IsOrderedMatching G₀.toSimpleGraph := by
          intro i
          let u : Fin G₁.numVertices :=
            ⟨(eqvReps G₁.numVertices eqv₁)[i.val], lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
          obtain ⟨v, huv⟩ := hnoiso u
          have hrep_u : repOf heqv₁ u = i := repOf_reps heqv₁ i
          have hq : G₀.toSimpleGraph.Adj i (repOf heqv₁ v) :=
            hrep_u ▸ (coloredQuotientHom heqv₁ hvalid).toOrderedHom.map_rel' huv
          refine ⟨repOf heqv₁ v, hq, fun j hj => ?_⟩
          obtain ⟨_, u', v', hu', hv', hu'v'⟩ :=
            (coloredQuotientGraph_adj_iff heqv₁ hvalid i j).mp hj
          have heqv_uu' : eqvGet G₁.numVertices eqv₁ u.val u'.val = true :=
            (repOf_eq_iff heqv₁ u u').mp (hrep_u.trans hu'.symm)
          have heqv_vv' := finestMatchingEqv_neighbor_closed G₁.toOrderedGraph heqv_uu' huv hu'v'
          exact hv'.symm.trans ((repOf_eq_iff heqv₁ v v').mpr heqv_vv').symm
        have hG' := isOrderedMatching_coloredMatchingCore hG₀
        have hcore := isColoredOrderedCore_coloredMatchingCore hG₀
        obtain ⟨emb, _⟩ := coloredMatchingCore_retract hG₀
        have hG_G₀ : HasColoredOrderedHom G G₀ :=
          (G.hasColoredOrderedHom_removeIsolated_iff (Nat.pos_of_ne_zero h1)).mpr
            ⟨coloredQuotientHom heqv₁ hvalid⟩
        have hG₀_G' : HasColoredOrderedHom G₀ (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀))
          :=
          ⟨coloredQuotientHom (isIntervalEqv_coloredMatchingCoreEqv hG₀)
            (coloredEqvValid_coloredMatchingCoreEqv hG₀)⟩
        have hG_G' : HasColoredOrderedHom G (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀))
          := by
          obtain ⟨f1⟩ := hG_G₀; obtain ⟨f2⟩ := hG₀_G'; exact ⟨f2.comp f1⟩
        have hG₀_G₁ : HasColoredOrderedHom G₀ G₁ := by
          classical
          let mate0 : Fin G₀.numVertices → Fin G₀.numVertices := fun i => (hG₀ i).choose
          have hmate0_adj : ∀ i, G₀.toSimpleGraph.Adj i (mate0 i) := fun i => (hG₀ i).choose_spec.1
          have hmate0_invol : ∀ i, mate0 (mate0 i) = i := fun i =>
            ((hG₀ (mate0 i)).choose_spec.2 i (hmate0_adj i).symm).symm
          have hex_edge : ∀ i : Fin G₀.numVertices, i < mate0 i →
              ∃ u v : Fin G₁.numVertices, repOf heqv₁ u = i ∧ repOf heqv₁ v = mate0 i ∧
                G₁.toSimpleGraph.Adj u v := fun i _ => by
            obtain ⟨_, u, v, hu, hv, huv⟩ :=
              (coloredQuotientGraph_adj_iff heqv₁ hvalid i (mate0 i)).mp
              (hmate0_adj i)
            exact ⟨u, v, hu, hv, huv⟩
          let pickFun : Fin G₀.numVertices → Fin G₁.numVertices := fun i =>
            if hlt : i < mate0 i then (hex_edge i hlt).choose
            else
              have hlt' : mate0 i < mate0 (mate0 i) := by
                rw [hmate0_invol]
                exact lt_of_le_of_ne (le_of_not_gt hlt) (fun heq =>
                  G₀.toSimpleGraph.loopless.irrefl _ (heq ▸ hmate0_adj i))
              (hex_edge (mate0 i) hlt').choose_spec.choose
          have hpick_rep : ∀ i, repOf heqv₁ (pickFun i) = i := by
            intro i; dsimp [pickFun]; split_ifs with hlt
            · exact (hex_edge i hlt).choose_spec.choose_spec.1
            · have hlt' : mate0 i < mate0 (mate0 i) := by
                rw [hmate0_invol]
                exact lt_of_le_of_ne (le_of_not_gt hlt) (fun heq =>
                  G₀.toSimpleGraph.loopless.irrefl _ (heq ▸ hmate0_adj i))
              have h := (hex_edge (mate0 i) hlt').choose_spec.choose_spec.2.1
              exact h.trans (hmate0_invol i)
          have hpick_mono : Monotone pickFun := by
            intro i j hij
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact le_rfl
            · by_contra hge
              have hmon := repOf_monotone heqv₁ (le_of_not_ge hge)
              rw [hpick_rep, hpick_rep] at hmon
              exact not_lt_of_ge hmon hlt
          have hpick_color : ∀ {i j : Fin G₀.numVertices} {c : ℕ},
              G₀.colorOpt i.val j.val = some c →
                G₁.colorOpt (pickFun i).val (pickFun j).val = some c := by
            intro i j c hc
            have hij : G₀.toSimpleGraph.Adj i j := (G₀.colorOpt_isSome_iff i j).mp (by rw [hc]; rfl)
            have hj_eq : j = mate0 i := (hG₀ i).choose_spec.2 j hij
            have hi_eq : i = mate0 j := (hG₀ j).choose_spec.2 i hij.symm
            have hne : i ≠ mate0 i := fun h => by
              have h' := hmate0_adj i; rw [← h] at h'; exact G₀.toSimpleGraph.loopless.irrefl i h'
            have hadj1 : G₁.toSimpleGraph.Adj (pickFun i) (pickFun j) := by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hnot : ¬(j < mate0 j) := by rw [hj_eq, hmate0_invol]; exact not_lt_of_gt hlt
                simp only [pickFun, hlt, hnot, ↓reduceDIte]
                have h2 := (hex_edge i hlt).choose_spec.choose_spec.2.2
                simpa [hi_eq] using h2
              · have hnot : ¬(i < mate0 i) := not_lt_of_gt hgt
                have hjlt : j < mate0 j := by rwa [hj_eq, hmate0_invol]
                simp only [pickFun, hnot, hjlt, ↓reduceDIte]
                have h2 := (hex_edge j hjlt).choose_spec.choose_spec.2.2
                simpa [hj_eq] using h2.symm
            obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((G₁.colorOpt_isSome_iff _ _).mpr hadj1)
            have hq' : G₀.colorOpt (repOf heqv₁ (pickFun i)).val (repOf heqv₁ (pickFun j)).val =
                some c' := (coloredQuotientHom heqv₁ hvalid).map_color' hc'
            rw [hpick_rep, hpick_rep] at hq'
            rwa [Option.some.inj (hq'.symm.trans hc)] at hc'
          exact ⟨⟨pickFun, hpick_mono, hpick_color⟩⟩
        have hG'_G :
            HasColoredOrderedHom (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀)) G := by
          obtain ⟨f2⟩ := hG₀_G₁
          exact ⟨G.removeIsolatedEmb.toColoredOrderedHom.comp (f2.comp emb.toColoredOrderedHom)⟩
        refine ⟨hG', ⟨hcore, hG_G', hG'_G⟩, fun M hM => ?_⟩
        constructor
        · rintro ⟨f⟩
          have hf1 := f.comp G.removeIsolatedEmb.toColoredOrderedHom
          have hf0 := coloredQuotientFactor heqv₁ hvalid hf1
            (finestMatchingEqv_kernel_bound G₁.toOrderedGraph hM hf1.toOrderedHom)
          have hf' := hf0.comp emb.toColoredOrderedHom
          have hinj := coloredMatchingCore_hom_injective hG₀ hM hf'
          exact ⟨⟨hf'.toFun, hf'.monotone'.strictMono_of_injective hinj, hf'.map_color'⟩⟩
        · rintro ⟨f⟩
          obtain ⟨g⟩ := hG_G'
          exact ⟨f.toColoredOrderedHom.comp g⟩
      · simp [hvalid] at h

/-- If `G` admits a colored ordered matching core `M`, `coloredMatchingCoreOpt G` returns `some G'`
with `G' ≃ₒ M` as colored ordered graphs. -/
theorem coloredMatchingCoreOpt_eq_some_of_core {G M : ColoredOrderedGraph}
    (hM : IsOrderedMatching M.toSimpleGraph) (hcore : IsColoredOrderedCoreOf M G) :
    ∃ G' : ColoredOrderedGraph, coloredMatchingCoreOpt G = some G' ∧
      HasColoredOrderedIso G' M := by
  by_cases h0 : G.numVertices = 0
  · refine ⟨⟨0, []⟩, by simp [coloredMatchingCoreOpt, h0], ?_⟩
    have hG_0 : HasColoredOrderedHom G ⟨0, []⟩ :=
      ⟨⟨fun v => (h0 ▸ v).elim0, fun u => (h0 ▸ u).elim0, fun {u} => (h0 ▸ u).elim0⟩⟩
    have h0_G' : HasColoredOrderedHom ⟨0, []⟩ G :=
      ⟨⟨fun v => v.elim0, fun u => u.elim0, fun {u} => u.elim0⟩⟩
    exact coloredOrderedCore_unique (fun _ y => y.elim0) hcore.1
      ⟨hcore.2.1.some.comp h0_G'.some⟩ ⟨hG_0.some.comp hcore.2.2.some⟩
  · have h1 : G.removeIsolated.numVertices ≠ 0 := by
      intro hzero
      obtain ⟨fGM⟩ := hcore.2.1; obtain ⟨fMG⟩ := hcore.2.2
      have hM_pos : 0 < M.numVertices := by
        by_contra hM0; have hM0' : M.numVertices = 0 := by omega
        exact (hM0' ▸ fGM ⟨0, Nat.pos_of_ne_zero h0⟩).elim0
      obtain ⟨w, hmw, _⟩ := hM ⟨0, hM_pos⟩
      have hadj := fMG.toOrderedHom.map_rel' hmw
      have hmem : (fMG ⟨0, hM_pos⟩).val ∈ G.toOrderedGraph.nonIsolatedVertices :=
        OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨(fMG ⟨0, hM_pos⟩).isLt, fMG w, hadj⟩
      have hlen : G.toOrderedGraph.nonIsolatedVertices.length = 0 := hzero
      rw [List.length_eq_zero_iff.mp hlen] at hmem
      simp at hmem
    have hvalid : coloredEqvValid G.removeIsolated
        (finestMatchingEqv G.removeIsolated.toOrderedGraph) = true := by
      rw [coloredEqvValid_eq_true_iff]
      obtain ⟨fGM⟩ := hcore.2.1
      have hf₁ := fGM.comp G.removeIsolatedEmb.toColoredOrderedHom
      refine ⟨?_, ?_⟩
      · rw [eqvIsIndependent_eq_true_iff]
        intro u v huv
        by_contra hnot
        let u' : Fin G.removeIsolated.numVertices := u
        let v' : Fin G.removeIsolated.numVertices := v
        have huv' : G.removeIsolated.toSimpleGraph.Adj u' v' := huv
        have heq : hf₁.toOrderedHom u' = hf₁.toOrderedHom v' := finestMatchingEqv_kernel_bound
          G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u' v'
          (Bool.eq_true_of_not_eq_false hnot)
        have hadj : M.toSimpleGraph.Adj (hf₁.toOrderedHom u') (hf₁.toOrderedHom v') :=
          hf₁.toOrderedHom.map_rel' huv'
        rw [heq] at hadj
        exact M.toSimpleGraph.loopless.irrefl _ hadj
      · intro u a v b c₁ c₂ heq hc1 hc2
        have hfa : hf₁ u = hf₁ a :=
          finestMatchingEqv_kernel_bound G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u a heq
        have hm1 : M.colorOpt (hf₁ u).val (hf₁ v).val = some c₁ := hf₁.map_color' hc1
        have hm2 : M.colorOpt (hf₁ a).val (hf₁ b).val = some c₂ := hf₁.map_color' hc2
        have huv : M.toSimpleGraph.Adj (hf₁ u) (hf₁ v) :=
          (M.colorOpt_isSome_iff _ _).mp (by rw [hm1]; rfl)
        have hab : M.toSimpleGraph.Adj (hf₁ u) (hf₁ b) := by
          have h' : M.toSimpleGraph.Adj (hf₁ a) (hf₁ b) :=
            (M.colorOpt_isSome_iff _ _).mp (by rw [hm2]; rfl)
          rwa [← hfa] at h'
        have hvb : hf₁ v = hf₁ b := ((hM (hf₁ u)).choose_spec.2 _ huv).trans
          ((hM (hf₁ u)).choose_spec.2 _ hab).symm
        rw [hfa, hvb] at hm1
        exact Option.some.inj (hm1.symm.trans hm2)
    have hsome : coloredMatchingCoreOpt G = some (coloredQuotientGraph
        (coloredQuotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated.toOrderedGraph))
        (coloredMatchingCoreEqv (coloredQuotientGraph G.removeIsolated
          (finestMatchingEqv G.removeIsolated.toOrderedGraph)))) := by
      simp [coloredMatchingCoreOpt, beq_false_of_ne h0, beq_false_of_ne h1, hvalid]
    refine ⟨_, hsome, ?_⟩
    obtain ⟨_, hcore', _⟩ := coloredMatchingCoreOpt_spec hsome
    obtain ⟨fGM⟩ := hcore.2.1; obtain ⟨fMG⟩ := hcore.2.2
    obtain ⟨fGG'⟩ := hcore'.2.1; obtain ⟨fG'G⟩ := hcore'.2.2
    exact coloredOrderedCore_unique hcore'.1 hcore.1 ⟨fGM.comp fG'G⟩ ⟨fGG'.comp fMG⟩

/-- Explicit value of `coloredMatchingCoreOpt G` on a non-degenerate graph with valid finest
colored matching closure. -/
theorem coloredMatchingCoreOpt_of_valid {G : ColoredOrderedGraph}
    (h0 : G.numVertices ≠ 0) (h1 : G.removeIsolated.numVertices ≠ 0)
    (hvalid : coloredEqvValid G.removeIsolated
      (finestMatchingEqv G.removeIsolated.toOrderedGraph) = true) :
    coloredMatchingCoreOpt G =
      some (coloredQuotientGraph
        (coloredQuotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated.toOrderedGraph))
        (coloredMatchingCoreEqv (coloredQuotientGraph G.removeIsolated
          (finestMatchingEqv G.removeIsolated.toOrderedGraph)))) := by
  simp [coloredMatchingCoreOpt, beq_false_of_ne h0, beq_false_of_ne h1, hvalid]

/-! ### Polynomial-time certificates for `ColoredMatchingCore` -/

@[fun_prop]
private theorem computableInPolyTime_isColoredCollapsibleBlockBool :
    ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ℕ) × ℕ => isColoredCollapsibleBlockBool p.1.1 p.1.2 p.2)
      (encPair (encPair encColoredOrderedGraph encUnary) encUnary) encBool := by
  unfold isColoredCollapsibleBlockBool
  have h1 : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ℕ) × ℕ =>
        isCollapsibleBlockBool p.1.1.toOrderedGraph p.1.2 p.2)
      (encPair (encPair encColoredOrderedGraph encUnary) encUnary) encBool :=
    computableInPolyTime_isCollapsibleBlockBool.comp
      (((ColoredOrderedGraph.computableInPolyTime_toOrderedGraph.comp
        ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))
  have h2 : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ℕ) × ℕ =>
        (List.range p.1.1.numVertices).all fun x => (List.range p.1.1.numVertices).all fun y =>
          (List.range p.1.1.numVertices).all fun r₁ => (List.range p.1.1.numVertices).all fun r₂ =>
            !(decide (p.1.2 ≤ x) && decide (x ≤ p.2) && decide (p.1.2 ≤ y) && decide (y ≤ p.2)) ||
              (p.1.1.colorOpt x r₁).elim true fun c₁ =>
                (p.1.1.colorOpt y r₂).elim true fun c₂ => decide (c₁ = c₂))
      (encPair (encPair encColoredOrderedGraph encUnary) encUnary) encBool := by
    refine allWithInput (by fun_prop) (allWithInput (by fun_prop)
      (allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_)))
    refine bool_or' (bool_not.comp (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_))
      (optionElimWithInput
        (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
          (by fun_prop) (by fun_prop) (by fun_prop))
        (const true)
        (optionElimWithInput
          (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
            (by fun_prop) (by fun_prop) (by fun_prop))
          (const true)
          ((((snd _ _).comp (fst _ _)).beq (snd _ _)).of_enc_eq
            fun _ => by simp [beq_eq_decide])))
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
  exact bool_and' h1 h2

private theorem computableInPolyTime_coloredMatchingCoreBlock
    {γ : Type} {enc : γ ↪ List Bool} {H : γ → ColoredOrderedGraph} {a b : γ → ℕ}
    (hH : ComputableInPolyTime H enc encColoredOrderedGraph)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x =>
      (List.range (H x).numVertices).any fun i => (List.range (H x).numVertices).any fun j =>
        decide (i ≤ a x) && decide (a x ≤ j) && decide (i ≤ b x) && decide (b x ≤ j) &&
          isColoredCollapsibleBlockBool (H x) i j) enc encBool := by
  refine anyWithInput (range.comp (encColoredOrderedGraph_numVertices_polyTime hH))
    (anyWithInput (range.comp (encColoredOrderedGraph_numVertices_polyTime
      (hH.comp (fst _ _)))) ?_)
  have h1 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => decide (r.1.2 ≤ a r.1.1))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    unary_le' ((snd _ _).comp (fst _ _)) (ha.comp ((fst _ _).comp (fst _ _)))
  have h2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => decide (a r.1.1 ≤ r.2))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    unary_le' (ha.comp ((fst _ _).comp (fst _ _))) (snd _ _)
  have h3 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => decide (r.1.2 ≤ b r.1.1))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    unary_le' ((snd _ _).comp (fst _ _)) (hb.comp ((fst _ _).comp (fst _ _)))
  have h4 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => decide (b r.1.1 ≤ r.2))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    unary_le' (hb.comp ((fst _ _).comp (fst _ _))) (snd _ _)
  have h5 : ComputableInPolyTime
      (fun r : (γ × ℕ) × ℕ => isColoredCollapsibleBlockBool (H r.1.1) r.1.2 r.2)
      (encPair (encPair enc encUnary) encUnary) encBool :=
    computableInPolyTime_isColoredCollapsibleBlockBool.comp
      (((hH.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

private theorem computableInPolyTime_coloredMatchingCoreEqv :
    ComputableInPolyTime coloredMatchingCoreEqv encColoredOrderedGraph encBits := by
  unfold coloredMatchingCoreEqv
  dsimp only
  refine computableInPolyTime_mkRel (encColoredOrderedGraph_numVertices_polyTime id') ?_
  let enc₃ := encPair (encPair encColoredOrderedGraph encUnary) encUnary
  let enc₄ := encPair enc₃ encUnary
  let enc₅ := encPair enc₄ encUnary
  have hH₃ : ComputableInPolyTime (fun p : (ColoredOrderedGraph × ℕ) × ℕ => p.1.1)
      enc₃ encColoredOrderedGraph := (fst _ _).comp (fst _ _)
  have hu₃ : ComputableInPolyTime (fun p : (ColoredOrderedGraph × ℕ) × ℕ => p.1.2)
      enc₃ encUnary := (snd _ _).comp (fst _ _)
  have hv₃ : ComputableInPolyTime (fun p : (ColoredOrderedGraph × ℕ) × ℕ => p.2)
      enc₃ encUnary := snd _ _
  have hH₄ : ComputableInPolyTime (fun p : ((ColoredOrderedGraph × ℕ) × ℕ) × ℕ => p.1.1.1)
      enc₄ encColoredOrderedGraph := hH₃.comp (fst _ _)
  have hH₅ : ComputableInPolyTime (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      enc₅ encColoredOrderedGraph := hH₄.comp (fst _ _)
  have hO₅ : ComputableInPolyTime
      (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.toOrderedGraph)
      enc₅ encOrderedGraph := ColoredOrderedGraph.computableInPolyTime_toOrderedGraph.comp hH₅
  have hu₅ : ComputableInPolyTime (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      enc₅ encUnary := hu₃.comp ((fst _ _).comp (fst _ _))
  have hv₅ : ComputableInPolyTime (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      enc₅ encUnary := hv₃.comp ((fst _ _).comp (fst _ _))
  have hu'₅ : ComputableInPolyTime (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      enc₅ encUnary := (snd _ _).comp (fst _ _)
  have hv'₅ : ComputableInPolyTime (fun p : (((ColoredOrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      enc₅ encUnary := snd _ _
  refine bool_or' (computableInPolyTime_coloredMatchingCoreBlock hH₃ hu₃ hv₃) ?_
  exact anyWithInput (range.comp (encColoredOrderedGraph_numVertices_polyTime hH₃))
    (anyWithInput (range.comp (encColoredOrderedGraph_numVertices_polyTime hH₄))
      (bool_and' (bool_and'
        (OrderedGraph.computableInPolyTime_adjBool_unary hO₅ hu₅ hu'₅)
        (OrderedGraph.computableInPolyTime_adjBool_unary hO₅ hv₅ hv'₅))
        (computableInPolyTime_coloredMatchingCoreBlock hH₅ hu'₅ hv'₅)))

private theorem computableInPolyTime_coloredMatchingCoreFinal :
    ComputableInPolyTime
      (fun G₀ : ColoredOrderedGraph =>
        some (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀)))
      encColoredOrderedGraph (encOption encColoredOrderedGraph) := by
  have hpair : ComputableInPolyTime
      (fun G₀ : ColoredOrderedGraph => (G₀, coloredMatchingCoreEqv G₀))
      encColoredOrderedGraph (encPair encColoredOrderedGraph encBits) :=
    id'.prod computableInPolyTime_coloredMatchingCoreEqv
  have hq : ComputableInPolyTime
      (fun G₀ : ColoredOrderedGraph => coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀))
      encColoredOrderedGraph encColoredOrderedGraph := by
    have h := computableInPolyTime_coloredQuotientGraph.comp' hpair
    convert h using 1
  exact (optionSome encColoredOrderedGraph).comp' hq

private theorem computableInPolyTime_coloredMatchingCoreStep2 :
    ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool =>
        if !coloredEqvValid p.1 p.2 then none
        else some (coloredQuotientGraph (coloredQuotientGraph p.1 p.2)
          (coloredMatchingCoreEqv (coloredQuotientGraph p.1 p.2))))
      (encPair encColoredOrderedGraph encBits) (encOption encColoredOrderedGraph) := by
  have hc2 : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool => !coloredEqvValid p.1 p.2)
      (encPair encColoredOrderedGraph encBits) encBool :=
    bool_not.comp' computableInPolyTime_coloredEqvValid
  have hres : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × List Bool =>
        some (coloredQuotientGraph (coloredQuotientGraph p.1 p.2)
          (coloredMatchingCoreEqv (coloredQuotientGraph p.1 p.2))))
      (encPair encColoredOrderedGraph encBits) (encOption encColoredOrderedGraph) :=
    computableInPolyTime_coloredMatchingCoreFinal.comp' computableInPolyTime_coloredQuotientGraph
  exact hc2.ite (const none) hres

private theorem computableInPolyTime_coloredMatchingCoreStep1 :
    ComputableInPolyTime
      (fun G₁ : ColoredOrderedGraph =>
        if G₁.numVertices == 0 then none
        else
          let eqv₁ := finestMatchingEqv G₁.toOrderedGraph
          if !coloredEqvValid G₁ eqv₁ then none
          else
            let G₀ := coloredQuotientGraph G₁ eqv₁
            some (coloredQuotientGraph G₀ (coloredMatchingCoreEqv G₀)))
      encColoredOrderedGraph (encOption encColoredOrderedGraph) := by
  have hc1 : ComputableInPolyTime (fun G₁ : ColoredOrderedGraph => G₁.numVertices == 0)
      encColoredOrderedGraph encBool :=
    unary_beq (encColoredOrderedGraph_numVertices_polyTime id') (const 0)
  have heqv₁ : ComputableInPolyTime
      (fun G₁ : ColoredOrderedGraph => finestMatchingEqv G₁.toOrderedGraph)
      encColoredOrderedGraph encBits :=
    computableInPolyTime_finestMatchingEqv.comp'
      ColoredOrderedGraph.computableInPolyTime_toOrderedGraph
  have hbr := computableInPolyTime_coloredMatchingCoreStep2.comp' (id'.prod heqv₁)
  exact (hc1.ite (const none) hbr).of_enc_eq fun _ => rfl

/-- `coloredMatchingCoreOpt` is computable in polynomial time. -/
theorem computableInPolyTime_coloredMatchingCoreOpt :
    ComputableInPolyTime coloredMatchingCoreOpt encColoredOrderedGraph
      (encOption encColoredOrderedGraph) := by
  have hc0 : ComputableInPolyTime (fun G : ColoredOrderedGraph => G.numVertices == 0)
      encColoredOrderedGraph encBool :=
    unary_beq (encColoredOrderedGraph_numVertices_polyTime id') (const 0)
  have h := hc0.ite (const (some (⟨0, []⟩ : ColoredOrderedGraph)))
    (computableInPolyTime_coloredMatchingCoreStep1.comp'
      computableInPolyTime_coloredRemoveIsolated)
  exact h.of_enc_eq fun G => by unfold coloredMatchingCoreOpt; dsimp only

/-- `findColoredMatchingCore` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_findColoredMatchingCore :
    ComputableInPolyTime findColoredMatchingCore encColoredOrderedGraph encColoredOrderedGraph := by
  unfold findColoredMatchingCore
  exact optionGetDWithInput computableInPolyTime_coloredMatchingCoreOpt
    (const (⟨0, []⟩ : ColoredOrderedGraph))

/-! ### Section 6, Corollary 5: Finding and deciding colored matching cores in `P` -/

/-- **Corollary 5 (Section 6, core-finding part)**: `findColoredMatchingCore` runs in polynomial
time and computes the unique colored ordered core of every colored ordered graph whose core is an
ordered matching. -/
theorem corollary_5_find_colored_matching_core_in_P :
    ComputableInPolyTime findColoredMatchingCore encColoredOrderedGraph encColoredOrderedGraph ∧
    ∀ (G M : ColoredOrderedGraph), IsOrderedMatching M.toSimpleGraph →
      IsColoredOrderedCoreOf M G →
      IsOrderedMatching (findColoredMatchingCore G).toSimpleGraph ∧
        IsColoredOrderedCoreOf (findColoredMatchingCore G) G ∧
        HasColoredOrderedIso (findColoredMatchingCore G) M := by
  refine ⟨computableInPolyTime_findColoredMatchingCore, fun G M hM hcore => ?_⟩
  obtain ⟨G', hsome, hiso⟩ := coloredMatchingCoreOpt_eq_some_of_core hM hcore
  have hfind : findColoredMatchingCore G = G' := by simp [findColoredMatchingCore, hsome]
  rw [hfind]
  obtain ⟨hM', hcore', _⟩ := coloredMatchingCoreOpt_spec hsome
  exact ⟨hM', hcore', hiso⟩

/-- A colored ordered graph `G` with colored core `C` fails to be a core iff
`C.numVertices < G.numVertices`. -/
theorem coloredOrderedCoreProblem_iff_lt_of_core {G C : ColoredOrderedGraph}
    (hcore : IsColoredOrderedCoreOf C G) :
    G ∈ ColoredOrderedCoreProblem ↔ C.numVertices < G.numVertices := by
  obtain ⟨hC, ⟨r⟩, ⟨i⟩⟩ := hcore
  have hri : r.comp i = ColoredOrderedHom.id C :=
    coloredOrderedHom_eq_id_of_surjective (r.comp i) (hC (r.comp i))
  have hr_surj : Function.Surjective r := fun y =>
    ⟨i y, congrArg (fun h : ColoredOrderedHom C C => h y) hri⟩
  have hm_le : C.numVertices ≤ G.numVertices := by
    have := Fintype.card_le_of_surjective r hr_surj; simpa using this
  constructor
  · rintro ⟨f, hnsurj⟩
    by_contra hge
    have hm_eq : C.numVertices = G.numVertices := le_antisymm hm_le (Nat.le_of_not_lt hge)
    have hbij : Function.Bijective r := by
      have hcard : Fintype.card (Fin G.numVertices) = Fintype.card (Fin C.numVertices) := by
        simp [hm_eq]
      exact (Fintype.bijective_iff_surjective_and_card r).mpr ⟨hr_surj, hcard⟩
    have hsurj_f : Function.Surjective f := by
      have hid := coloredOrderedHom_eq_id_of_surjective (r.comp (f.comp i)) (hC _)
      intro v
      refine ⟨i (r v), hbij.1 (congrArg (fun h : ColoredOrderedHom C C => h (r v)) hid)⟩
    exact hnsurj hsurj_f
  · intro hlt
    refine ⟨i.comp r, fun hsurj => ?_⟩
    have h1 : Function.Surjective i := fun v => by
      obtain ⟨u, hu⟩ := hsurj v; exact ⟨r u, hu⟩
    have hle := Fintype.card_le_of_surjective i h1
    simp at hle; omega

/-- **Corollary 5 (Section 6, `ColCORE_<` on colored ordered matchings)**: Deciding `ColCORE_<`
on colored ordered matchings is in `P`. -/
theorem colored_matching_core_problem_in_P :
    {G : ColoredOrderedGraph | IsOrderedMatching G.toSimpleGraph ∧ G ∈ ColoredOrderedCoreProblem} ∈
      P encColoredOrderedGraph := by
  let dec : ColoredOrderedGraph → Bool := fun G =>
    G.toOrderedGraph.isMatchingBool &&
      decide ((findColoredMatchingCore G).numVertices < G.numVertices)
  refine ⟨dec, ?_, ?_⟩
  · dsimp [dec]
    have hlt : ComputableInPolyTime
        (fun G : ColoredOrderedGraph =>
          decide ((findColoredMatchingCore G).numVertices < G.numVertices))
        encColoredOrderedGraph encBool :=
      unary_lt' (encColoredOrderedGraph_numVertices_polyTime
        computableInPolyTime_findColoredMatchingCore)
        (encColoredOrderedGraph_numVertices_polyTime id')
    exact bool_and'
      (OrderedGraph.computableInPolyTime_isMatchingBool.comp
        ColoredOrderedGraph.computableInPolyTime_toOrderedGraph) hlt
  · intro G
    simp only [Set.mem_ofPred_eq, dec, Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff,
      decide_eq_true_eq]
    refine and_congr_right fun hM => ?_
    have hcore_self : ∃ G', coloredMatchingCoreOpt G = some G' := by
      cases h : coloredMatchingCoreOpt G with
      | some G' => exact ⟨G', rfl⟩
      | none =>
        exfalso
        unfold coloredMatchingCoreOpt at h
        by_cases h0 : G.numVertices = 0
        · simp [h0] at h
        · have h0b : (G.numVertices == 0) = false := beq_false_of_ne h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
          have h1 : G.removeIsolated.numVertices ≠ 0 := by
            intro hz
            obtain ⟨w, hw, _⟩ := hM ⟨0, Nat.pos_of_ne_zero h0⟩
            have hmem : (0 : ℕ) ∈ G.toOrderedGraph.nonIsolatedVertices :=
              OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨Nat.pos_of_ne_zero h0, w, hw⟩
            rw [List.length_eq_zero_iff.mp hz] at hmem; simp at hmem
          have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
          simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
          have hvalid : coloredEqvValid G.removeIsolated
              (finestMatchingEqv G.removeIsolated.toOrderedGraph) = true := by
            rw [coloredEqvValid_eq_true_iff]
            have hf₁ := G.removeIsolatedEmb.toColoredOrderedHom
            refine ⟨?_, ?_⟩
            · rw [eqvIsIndependent_eq_true_iff]
              intro u v huv; by_contra hnot
              let u' : Fin G.removeIsolated.numVertices := u
              let v' : Fin G.removeIsolated.numVertices := v
              have huv' : G.removeIsolated.toSimpleGraph.Adj u' v' := huv
              have heq : hf₁.toOrderedHom u' = hf₁.toOrderedHom v' := finestMatchingEqv_kernel_bound
                G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u' v'
                (Bool.eq_true_of_not_eq_false hnot)
              have hadj : G.toSimpleGraph.Adj (hf₁.toOrderedHom u') (hf₁.toOrderedHom v') :=
                hf₁.toOrderedHom.map_rel' huv'
              rw [heq] at hadj
              exact G.toSimpleGraph.loopless.irrefl _ hadj
            · intro u a v b c₁ c₂ heq hc1 hc2
              have hfa : hf₁ u = hf₁ a := finestMatchingEqv_kernel_bound
                G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u a heq
              have hm1 : G.colorOpt (hf₁ u).val (hf₁ v).val = some c₁ := hf₁.map_color' hc1
              have hm2 : G.colorOpt (hf₁ a).val (hf₁ b).val = some c₂ := hf₁.map_color' hc2
              have huv : G.toSimpleGraph.Adj (hf₁ u) (hf₁ v) :=
                (G.colorOpt_isSome_iff _ _).mp (by rw [hm1]; rfl)
              have hab : G.toSimpleGraph.Adj (hf₁ u) (hf₁ b) := by
                have h' : G.toSimpleGraph.Adj (hf₁ a) (hf₁ b) :=
                  (G.colorOpt_isSome_iff _ _).mp (by rw [hm2]; rfl)
                rwa [← hfa] at h'
              have hvb : hf₁ v = hf₁ b := ((hM (hf₁ u)).choose_spec.2 _ huv).trans
                ((hM (hf₁ u)).choose_spec.2 _ hab).symm
              rw [hfa, hvb] at hm1; exact Option.some.inj (hm1.symm.trans hm2)
          simp [hvalid] at h
    obtain ⟨G', hsome⟩ := hcore_self
    obtain ⟨_, hcore', _⟩ := coloredMatchingCoreOpt_spec hsome
    simp only [findColoredMatchingCore, hsome, Option.getD_some]
    exact coloredOrderedCoreProblem_iff_lt_of_core hcore'

/-- **Corollary 5 (Section 6, `ColCORE_<` on colored graphs whose core is an ordered matching)**:
Deciding whether `G` has a colored ordered matching core and belongs to `ColCORE_<` is in `P`. -/
theorem graphs_with_colored_matching_core_problem_in_P :
    {G : ColoredOrderedGraph |
      (∃ M : ColoredOrderedGraph, IsOrderedMatching M.toSimpleGraph ∧
        IsColoredOrderedCoreOf M G) ∧
      G ∈ ColoredOrderedCoreProblem} ∈ P encColoredOrderedGraph := by
  let dec : ColoredOrderedGraph → Bool := fun G =>
    (coloredMatchingCoreOpt G).isSome &&
      decide ((findColoredMatchingCore G).numVertices < G.numVertices)
  refine ⟨dec, ?_, ?_⟩
  · dsimp [dec]
    have hlt : ComputableInPolyTime
        (fun G : ColoredOrderedGraph =>
          decide ((findColoredMatchingCore G).numVertices < G.numVertices))
        encColoredOrderedGraph encBool :=
      unary_lt' (encColoredOrderedGraph_numVertices_polyTime
        computableInPolyTime_findColoredMatchingCore)
        (encColoredOrderedGraph_numVertices_polyTime id')
    exact bool_and' (optionIsSome computableInPolyTime_coloredMatchingCoreOpt) hlt
  · intro G
    simp only [Set.mem_ofPred_eq, dec, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨M, hM, hcore⟩, hprob⟩
      obtain ⟨G', hsome, _⟩ := coloredMatchingCoreOpt_eq_some_of_core hM hcore
      obtain ⟨_, hcore', _⟩ := coloredMatchingCoreOpt_spec hsome
      refine ⟨by simp [hsome], ?_⟩
      simp only [findColoredMatchingCore, hsome, Option.getD_some]
      exact (coloredOrderedCoreProblem_iff_lt_of_core hcore').mp hprob
    · rintro ⟨hsome_b, hlt⟩
      obtain ⟨G', hsome⟩ := Option.isSome_iff_exists.mp hsome_b
      obtain ⟨hM', hcore', _⟩ := coloredMatchingCoreOpt_spec hsome
      simp only [findColoredMatchingCore, hsome, Option.getD_some] at hlt
      exact ⟨⟨G', hM', hcore'⟩, (coloredOrderedCoreProblem_iff_lt_of_core hcore').mpr hlt⟩

end Papers.arxiv_2511_23093
