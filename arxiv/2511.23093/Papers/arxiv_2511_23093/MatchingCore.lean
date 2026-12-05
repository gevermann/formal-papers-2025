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
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.IntervalEqv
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
# Polynomial-Time Uncolored Ordered Matching Core Algorithm and Corollary 4

Formalizes the single-pass collapsible-block core equivalence relation on ordered matchings,
`matchingCoreOpt`, `findMatchingCore`, and Section 6 Corollary 4 of Čertík, Feldmann, Nešetřil, and
Rzążewski, *On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main results

* `matchingCoreOpt_spec`, `matchingCoreOpt_eq_some_of_core`, `matchingCoreOpt_eq_none_iff`:
  exact characterization of the canonical ordered matching core.
* `corollary_4_find_matching_core_in_P`, `matching_core_problem_in_P`,
  `graphs_with_matching_core_problem_in_P`: Section 6 Corollary 4.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Step B: Single-pass canonical core equivalence on an ordered matching -/

/-- Test whether `[i, j]` is a collapsible left-endpoint block in an ordered matching `H`:
every vertex in `[i, j]` has its neighbor strictly to its right, and the neighbor set of `[i, j]`
forms a contiguous interval. -/
@[expose]
def isCollapsibleBlockBool (H : OrderedGraph) (i j : ℕ) : Bool :=
  let m := H.numVertices
  decide (i ≤ j) && decide (j < m) &&
    ((List.range m).all fun x =>
      !(decide (i ≤ x) && decide (x ≤ j)) ||
        (List.range m).any fun r => decide (x < r) && H.adjBool x r) &&
    ((List.range m).all fun x => (List.range m).all fun z =>
      (List.range m).all fun r₁ => (List.range m).all fun r₂ =>
        (List.range m).all fun y =>
          !(decide (i ≤ x) && decide (x ≤ j) && decide (i ≤ z) && decide (z ≤ j) &&
            H.adjBool x r₁ && H.adjBool z r₂ && decide (r₁ ≤ y) && decide (y ≤ r₂)) ||
          (List.range m).any fun w => decide (i ≤ w) && decide (w ≤ j) && H.adjBool w y)

/-- Canonical core equivalence relation on an ordered matching `H`: two left vertices are
equivalent iff they lie in a common collapsible block, and two right vertices are equivalent iff
their mates are. -/
@[expose]
def matchingCoreEqv (H : OrderedGraph) : List Bool :=
  let m := H.numVertices
  mkRel m fun u v =>
    ((List.range m).any fun i => (List.range m).any fun j =>
      decide (i ≤ u) && decide (u ≤ j) && decide (i ≤ v) && decide (v ≤ j) &&
        isCollapsibleBlockBool H i j) ||
    ((List.range m).any fun u' => (List.range m).any fun v' =>
      H.adjBool u u' && H.adjBool v v' &&
        (List.range m).any fun i => (List.range m).any fun j =>
          decide (i ≤ u') && decide (u' ≤ j) && decide (i ≤ v') && decide (v' ≤ j) &&
            isCollapsibleBlockBool H i j)

/-- Characterization of `isCollapsibleBlockBool`. -/
theorem isCollapsibleBlockBool_eq_true_iff (H : OrderedGraph) (i j : ℕ) :
    isCollapsibleBlockBool H i j = true ↔
      i ≤ j ∧ j < H.numVertices ∧
      (∀ x : Fin H.numVertices, i ≤ x.val → x.val ≤ j →
        ∃ r : Fin H.numVertices, x < r ∧ H.toSimpleGraph.Adj x r) ∧
      (∀ x z r₁ r₂ y : Fin H.numVertices,
        i ≤ x.val → x.val ≤ j → i ≤ z.val → z.val ≤ j →
        H.toSimpleGraph.Adj x r₁ → H.toSimpleGraph.Adj z r₂ →
        r₁ ≤ y → y ≤ r₂ →
        ∃ w : Fin H.numVertices, i ≤ w.val ∧ w.val ≤ j ∧ H.toSimpleGraph.Adj w y) := by
  simp only [isCollapsibleBlockBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true]
  simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hij, hjm⟩, hleft⟩, hint⟩
    refine ⟨hij, hjm, ?_, ?_⟩
    · intro x hix hxj
      have h := hleft x.val x.isLt
      simp only [hix, hxj, and_self, not_true_eq_false, false_or] at h
      obtain ⟨r, hr, hxr, hadj⟩ := h
      exact ⟨⟨r, hr⟩, hxr, (H.adjBool_eq_true_iff x ⟨r, hr⟩).mp hadj⟩
    · intro x z r₁ r₂ y hix hxj hiz hzj hxr₁ hzr₂ hr₁y hyr₂
      have h := hint x.val x.isLt z.val z.isLt r₁.val r₁.isLt r₂.val r₂.isLt y.val y.isLt
      have ha1 := (H.adjBool_eq_true_iff x r₁).mpr hxr₁
      have ha2 := (H.adjBool_eq_true_iff z r₂).mpr hzr₂
      simp only [hix, hxj, hiz, hzj, ha1, ha2, Fin.le_iff_val_le_val.mp hr₁y,
        Fin.le_iff_val_le_val.mp hyr₂, and_self, not_true_eq_false, false_or] at h
      obtain ⟨w, hw, ⟨hiw, hwj⟩, hwy⟩ := h
      exact ⟨⟨w, hw⟩, hiw, hwj, (H.adjBool_eq_true_iff ⟨w, hw⟩ y).mp hwy⟩
  · rintro ⟨hij, hjm, hleft, hint⟩
    refine ⟨⟨⟨hij, hjm⟩, fun x hx => ?_⟩,
      fun x hx z hz r₁ hr₁ r₂ hr₂ y hy => ?_⟩
    · by_cases hmem : i ≤ x ∧ x ≤ j
      · right
        obtain ⟨r, hxr, hadj⟩ := hleft ⟨x, hx⟩ hmem.1 hmem.2
        exact ⟨r.val, r.isLt, hxr, (H.adjBool_eq_true_iff ⟨x, hx⟩ r).mpr hadj⟩
      · left; exact hmem
    · by_cases hcond : ((((((i ≤ x ∧ x ≤ j) ∧ i ≤ z) ∧ z ≤ j) ∧
          H.adjBool x r₁ = true) ∧ H.adjBool z r₂ = true) ∧ r₁ ≤ y) ∧ y ≤ r₂
      · right
        obtain ⟨⟨⟨⟨⟨⟨⟨hix, hxj⟩, hiz⟩, hzj⟩, ha1⟩, ha2⟩, hr₁y⟩, hyr₂⟩ := hcond
        obtain ⟨w, hiw, hwj, hwy⟩ := hint ⟨x, hx⟩ ⟨z, hz⟩ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ⟨y, hy⟩
          hix hxj hiz hzj ((H.adjBool_eq_true_iff _ _).mp ha1)
          ((H.adjBool_eq_true_iff _ _).mp ha2) hr₁y hyr₂
        exact ⟨w.val, w.isLt, ⟨hiw, hwj⟩, (H.adjBool_eq_true_iff w ⟨y, hy⟩).mpr hwy⟩
      · left; exact hcond

private theorem isCollapsibleBlock_singleton {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) {x r : Fin H.numVertices}
    (hxr : x < r) (hadj : H.toSimpleGraph.Adj x r) :
    isCollapsibleBlockBool H x.val x.val = true := by
  rw [isCollapsibleBlockBool_eq_true_iff H]
  refine ⟨le_rfl, x.isLt, fun u h1 h2 => ?_, fun u z r₁ r₂ y hu1 hu2 hz1 hz2 hur₁ hzr₂ h1 h2 => ?_⟩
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

private theorem isCollapsibleBlock_union {H : OrderedGraph} {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : isCollapsibleBlockBool H i₁ j₁ = true) (h2 : isCollapsibleBlockBool H i₂ j₂ = true)
    {u : Fin H.numVertices} (hu1 : i₁ ≤ u.val) (hu1' : u.val ≤ j₁)
    (hu2 : i₂ ≤ u.val) (hu2' : u.val ≤ j₂) :
    isCollapsibleBlockBool H (min i₁ i₂) (max j₁ j₂) = true := by
  obtain ⟨hi1, hj1, hl1, hint1⟩ := (isCollapsibleBlockBool_eq_true_iff H i₁ j₁).mp h1
  obtain ⟨hi2, hj2, hl2, hint2⟩ := (isCollapsibleBlockBool_eq_true_iff H i₂ j₂).mp h2
  rw [isCollapsibleBlockBool_eq_true_iff H]
  have hmem : ∀ x : ℕ, min i₁ i₂ ≤ x → x ≤ max j₁ j₂ → (i₁ ≤ x ∧ x ≤ j₁) ∨ (i₂ ≤ x ∧ x ≤ j₂) := by
    intro x hlo hhi; omega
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

private theorem eqvGet_matchingCoreEqv_iff (H : OrderedGraph) (u v : Fin H.numVertices) :
    eqvGet H.numVertices (matchingCoreEqv H) u.val v.val = true ↔
      (∃ i j, i ≤ u.val ∧ u.val ≤ j ∧ i ≤ v.val ∧ v.val ≤ j ∧
        isCollapsibleBlockBool H i j = true) ∨
      (∃ u' v' : Fin H.numVertices, H.toSimpleGraph.Adj u u' ∧ H.toSimpleGraph.Adj v v' ∧
        ∃ i j, i ≤ u'.val ∧ u'.val ≤ j ∧ i ≤ v'.val ∧ v'.val ≤ j ∧
          isCollapsibleBlockBool H i j = true) := by
  rw [matchingCoreEqv, eqvGet_mkRel u.isLt v.isLt]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨i, _, j, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩ |
      ⟨u', hu', v', hv', ⟨ha1, ha2⟩, ⟨i, _, j, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩⟩)
    · exact Or.inl ⟨i, j, h1, h2, h3, h4, hcb⟩
    · exact Or.inr ⟨⟨u', hu'⟩, ⟨v', hv'⟩, (H.adjBool_eq_true_iff u ⟨u', hu'⟩).mp ha1,
        (H.adjBool_eq_true_iff v ⟨v', hv'⟩).mp ha2, i, j, h1, h2, h3, h4, hcb⟩
  · rintro (⟨i, j, h1, h2, h3, h4, hcb⟩ | ⟨u', v', ha1, ha2, i, j, h1, h2, h3, h4, hcb⟩)
    · have hjm := ((isCollapsibleBlockBool_eq_true_iff H i j).mp hcb).2.1
      have him : i < H.numVertices := by
        have := ((isCollapsibleBlockBool_eq_true_iff H i j).mp hcb).1; omega
      exact Or.inl ⟨i, him, j, hjm, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩
    · have hjm := ((isCollapsibleBlockBool_eq_true_iff H i j).mp hcb).2.1
      have him : i < H.numVertices := by
        have := ((isCollapsibleBlockBool_eq_true_iff H i j).mp hcb).1; omega
      exact Or.inr ⟨u'.val, u'.isLt, v'.val, v'.isLt,
        ⟨(H.adjBool_eq_true_iff u u').mpr ha1, (H.adjBool_eq_true_iff v v').mpr ha2⟩,
        i, him, j, hjm, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hcb⟩⟩

/-- Every vertex in an ordered matching lies in `V_L` (`x < mate x`) or `V_R` (`mate x < x`),
never both. -/
private theorem matching_left_not_right {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) {x r : Fin H.numVertices}
    (hxr : H.toSimpleGraph.Adj x r) (hcb : ∃ i j, i ≤ x.val ∧ x.val ≤ j ∧
      isCollapsibleBlockBool H i j = true) : x < r := by
  obtain ⟨i, j, hix, hxj, hblk⟩ := hcb
  obtain ⟨_, _, hleft, _⟩ := (isCollapsibleBlockBool_eq_true_iff H i j).mp hblk
  obtain ⟨r', hxr', hadj'⟩ := hleft x hix hxj
  obtain ⟨_, _, huniq⟩ := hH x
  have : r = r' := (huniq r hxr).trans (huniq r' hadj').symm
  rwa [this]

/-- `matchingCoreEqv H` is an interval equivalence relation on any ordered matching `H`. -/
theorem isIntervalEqv_matchingCoreEqv {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    IsIntervalEqv H.numVertices (matchingCoreEqv H) := by
  refine ⟨length_mkRel H.numVertices _, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [eqvGet_matchingCoreEqv_iff H]
    obtain ⟨w, huw, _⟩ := hH u
    have hne : u ≠ w := fun h => H.toSimpleGraph.loopless.irrefl u (h ▸ huw)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨u.val, u.val, le_rfl, le_rfl, le_rfl, le_rfl,
        isCollapsibleBlock_singleton hH hlt huw⟩
    · exact Or.inr ⟨w, w, huw, huw, w.val, w.val, le_rfl, le_rfl, le_rfl, le_rfl,
        isCollapsibleBlock_singleton hH hgt huw.symm⟩
  · intro u v h
    rw [eqvGet_matchingCoreEqv_iff H] at h ⊢
    rcases h with ⟨i, j, h1, h2, h3, h4, hcb⟩ | ⟨u', v', ha1, ha2, i, j, h1, h2, h3, h4, hcb⟩
    · exact Or.inl ⟨i, j, h3, h4, h1, h2, hcb⟩
    · exact Or.inr ⟨v', u', ha2, ha1, i, j, h3, h4, h1, h2, hcb⟩
  · intro u v w huv hvw
    rw [eqvGet_matchingCoreEqv_iff H] at huv hvw ⊢
    rcases huv with ⟨i₁, j₁, hu1, hu1', hv1, hv1', hcb1⟩ |
        ⟨u', v', hau, hav, i₁, j₁, hu1, hu1', hv1, hv1', hcb1⟩
    · rcases hvw with ⟨i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩ |
          ⟨v', w', hav, haw, i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩
      · exact Or.inl ⟨min i₁ i₂, max j₁ j₂, by omega, by omega, by omega, by omega,
          isCollapsibleBlock_union hcb1 hcb2 hv1 hv1' hv2 hv2'⟩
      · exfalso
        have hlt1 := matching_left_not_right hH hav ⟨i₁, j₁, hv1, hv1', hcb1⟩
        have hlt2 := matching_left_not_right hH hav.symm ⟨i₂, j₂, hv2, hv2', hcb2⟩
        exact lt_asymm hlt1 hlt2
    · rcases hvw with ⟨i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩ |
          ⟨v₂, w', hav2, haw, i₂, j₂, hv2, hv2', hw2, hw2', hcb2⟩
      · exfalso
        have hlt1 := matching_left_not_right hH hav.symm ⟨i₁, j₁, hv1, hv1', hcb1⟩
        have hlt2 := matching_left_not_right hH hav ⟨i₂, j₂, hv2, hv2', hcb2⟩
        exact lt_asymm hlt1 hlt2
      · obtain ⟨_, _, huniq⟩ := hH v
        have hv_eq : v' = v₂ := (huniq v' hav).trans (huniq v₂ hav2).symm
        subst hv_eq
        exact Or.inr ⟨u', w', hau, haw, min i₁ i₂, max j₁ j₂,
          by omega, by omega, by omega, by omega,
          isCollapsibleBlock_union hcb1 hcb2 hv1 hv1' hv2 hv2'⟩
  · intro a b u hab hau hub
    rw [eqvGet_matchingCoreEqv_iff H] at hab ⊢
    rcases hab with ⟨i, j, ha1, ha2, hb1, hb2, hcb⟩ |
        ⟨a', b', haa', hbb', i, j, ha1, ha2, hb1, hb2, hcb⟩
    · exact Or.inl ⟨i, j, ha1, ha2, le_trans ha1 (Fin.le_iff_val_le_val.mp hau),
        le_trans (Fin.le_iff_val_le_val.mp hub) hb2, hcb⟩
    · obtain ⟨_, _, _, hint⟩ := (isCollapsibleBlockBool_eq_true_iff H i j).mp hcb
      obtain ⟨w, hiw, hwj, hwu⟩ := hint a' b' a b u ha1 ha2 hb1 hb2 haa'.symm hbb'.symm hau hub
      exact Or.inr ⟨a', w, haa', hwu.symm, i, j, ha1, ha2, hiw, hwj, hcb⟩

/-- `matchingCoreEqv H` is independent on any ordered matching `H`. -/
theorem eqvIsIndependent_matchingCoreEqv {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    eqvIsIndependent H (matchingCoreEqv H) = true := by
  rw [eqvIsIndependent_eq_true_iff]
  intro u v huv
  by_contra htrue
  have h := (eqvGet_matchingCoreEqv_iff H u v).mp (Bool.eq_true_of_not_eq_false htrue)
  rcases h with ⟨i, j, hu1, hu2, hv1, hv2, hcb⟩ |
      ⟨u', v', huu', hvv', i, j, hu1, hu2, hv1, hv2, hcb⟩
  · have h1 := matching_left_not_right hH huv ⟨i, j, hu1, hu2, hcb⟩
    have h2 := matching_left_not_right hH huv.symm ⟨i, j, hv1, hv2, hcb⟩
    exact lt_asymm h1 h2
  · obtain ⟨_, _, huniq_u⟩ := hH u
    have hv_u' : v = u' := (huniq_u v huv).trans (huniq_u u' huu').symm
    obtain ⟨_, _, huniq_v⟩ := hH v
    have hu_v' : u = v' := (huniq_v u huv.symm).trans (huniq_v v' hvv').symm
    subst hv_u'; subst hu_v'
    have h1 := matching_left_not_right hH huv ⟨i, j, hv1, hv2, hcb⟩
    have h2 := matching_left_not_right hH huv.symm ⟨i, j, hu1, hu2, hcb⟩
    exact lt_asymm h1 h2

/-- `matchingCoreEqv H` is neighbor-closed on any ordered matching `H`. -/
theorem matchingCoreEqv_neighbor_closed {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) {a b u v : Fin H.numVertices}
    (hab : eqvGet H.numVertices (matchingCoreEqv H) a.val b.val = true)
    (hau : H.toSimpleGraph.Adj a u) (hbv : H.toSimpleGraph.Adj b v) :
    eqvGet H.numVertices (matchingCoreEqv H) u.val v.val = true := by
  rw [eqvGet_matchingCoreEqv_iff H] at hab ⊢
  rcases hab with ⟨i, j, ha1, ha2, hb1, hb2, hcb⟩ |
      ⟨a', b', haa', hbb', i, j, ha1, ha2, hb1, hb2, hcb⟩
  · exact Or.inr ⟨a, b, hau.symm, hbv.symm, i, j, ha1, ha2, hb1, hb2, hcb⟩
  · obtain ⟨_, _, huniq_a⟩ := hH a
    have hu_a' : u = a' := (huniq_a u hau).trans (huniq_a a' haa').symm
    obtain ⟨_, _, huniq_b⟩ := hH b
    have hv_b' : v = b' := (huniq_b v hbv).trans (huniq_b b' hbb').symm
    subst hu_a'; subst hv_b'
    exact Or.inl ⟨i, j, ha1, ha2, hb1, hb2, hcb⟩

/-- `quotientGraph H (matchingCoreEqv H)` is an ordered matching whenever `H` is. -/
theorem isOrderedMatching_matchingCore {H : OrderedGraph}
    (hH : IsOrderedMatching H.toSimpleGraph) :
    IsOrderedMatching (quotientGraph H (matchingCoreEqv H)).toSimpleGraph := by
  have heqv := isIntervalEqv_matchingCoreEqv hH
  have hind := eqvIsIndependent_matchingCoreEqv hH
  intro i
  let u : Fin H.numVertices :=
    ⟨(eqvReps H.numVertices (matchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  obtain ⟨v, huv, _⟩ := hH u
  have hrep_u : repOf heqv u = i := repOf_reps heqv i
  have hq : (quotientGraph H (matchingCoreEqv H)).toSimpleGraph.Adj i (repOf heqv v) :=
    hrep_u ▸ (quotientHom heqv hind).map_rel' huv
  refine ⟨repOf heqv v, hq, fun j hj => ?_⟩
  obtain ⟨_, u', v', hu', hv', hu'v'⟩ := (quotientGraph_adj_iff heqv i j).mp hj
  have heqv_uu' : eqvGet H.numVertices (matchingCoreEqv H) u.val u'.val = true :=
    (repOf_eq_iff heqv u u').mp (hrep_u.trans hu'.symm)
  have heqv_vv' := matchingCoreEqv_neighbor_closed hH heqv_uu' huv hu'v'
  exact hv'.symm.trans ((repOf_eq_iff heqv v v').mpr heqv_vv').symm

/-- `quotientGraph H (matchingCoreEqv H)` embeds as an ordered subgraph of `H` and retracts `H`. -/
theorem matchingCore_retract {H : OrderedGraph} (hH : IsOrderedMatching H.toSimpleGraph) :
    ∃ emb : OrderedSubgraphEmb (quotientGraph H (matchingCoreEqv H)).toSimpleGraph H.toSimpleGraph,
      ∀ i, repOf (isIntervalEqv_matchingCoreEqv hH) (emb i) = i := by
  classical
  have heqv := isIntervalEqv_matchingCoreEqv hH
  have hind := eqvIsIndependent_matchingCoreEqv hH
  have hG' := isOrderedMatching_matchingCore hH
  let repU : Fin (quotientGraph H (matchingCoreEqv H)).numVertices → Fin H.numVertices := fun i =>
    ⟨(eqvReps H.numVertices (matchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  have hrepU : ∀ i, repOf heqv (repU i) = i := repOf_reps heqv
  let mateH : Fin H.numVertices → Fin H.numVertices := fun u => (hH u).choose
  have hmateH_adj : ∀ u, H.toSimpleGraph.Adj u (mateH u) := fun u => (hH u).choose_spec.1
  let mateQ : Fin (quotientGraph H (matchingCoreEqv H)).numVertices →
      Fin (quotientGraph H (matchingCoreEqv H)).numVertices := fun i => (hG' i).choose
  have hmateQ_adj : ∀ i, (quotientGraph H (matchingCoreEqv H)).toSimpleGraph.Adj i (mateQ i) :=
    fun i => (hG' i).choose_spec.1
  have hmateQ_rep : ∀ u, repOf heqv (mateH u) = mateQ (repOf heqv u) := by
    intro u
    have hadj := (quotientHom heqv hind).map_rel' (hmateH_adj u)
    exact ((hG' (repOf heqv u)).choose_spec.2 _ hadj).trans rfl
  have hmateQ_invol : ∀ i, mateQ (mateQ i) = i := by
    intro i
    exact ((hG' (mateQ i)).choose_spec.2 i (hmateQ_adj i).symm).symm
  let embFun : Fin (quotientGraph H (matchingCoreEqv H)).numVertices → Fin H.numVertices := fun i =>
    if i < mateQ i then repU i else mateH (repU (mateQ i))
  have hemb_rep : ∀ i, repOf heqv (embFun i) = i := by
    intro i
    dsimp [embFun]
    split_ifs
    · exact hrepU i
    · rw [hmateQ_rep, hrepU, hmateQ_invol]
  have hemb_strict : StrictMono embFun := by
    intro i j hij
    by_contra hge
    have hle : embFun j ≤ embFun i := le_of_not_gt hge
    have hmon := repOf_monotone heqv hle
    rw [hemb_rep, hemb_rep] at hmon
    exact not_lt_of_ge hmon hij
  have hemb_adj : ∀ {i j}, (quotientGraph H (matchingCoreEqv H)).toSimpleGraph.Adj i j →
      H.toSimpleGraph.Adj (embFun i) (embFun j) := by
    intro i j hij
    have hj_eq : j = mateQ i := (hG' i).choose_spec.2 j hij
    have hi_eq : i = mateQ j := (hG' j).choose_spec.2 i hij.symm
    have hne : i ≠ mateQ i := fun h => by
      have h' := hmateQ_adj i
      rw [← h] at h'
      exact (quotientGraph H (matchingCoreEqv H)).toSimpleGraph.loopless.irrefl i h'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬(j < mateQ j) := by rw [hj_eq, hmateQ_invol]; exact not_lt_of_gt hlt
      simp only [embFun, hlt, hnot, ↓reduceIte]
      rw [← hi_eq]
      exact hmateH_adj (repU i)
    · have hnot : ¬(i < mateQ i) := not_lt_of_gt hgt
      have hjlt : j < mateQ j := by rwa [hj_eq, hmateQ_invol]
      simp only [embFun, hnot, hjlt, ↓reduceIte]
      rw [← hj_eq]
      exact (hmateH_adj (repU j)).symm
  exact ⟨⟨embFun, hemb_strict, hemb_adj⟩, hemb_rep⟩

/-- **Key Core Lemma**: Every ordered homomorphism from `G' = quotientGraph H (matchingCoreEqv H)`
to ANY ordered matching `M` is injective (hence strictly monotone, i.e., an ordered subgraph
embedding). -/
theorem matchingCore_hom_injective {H : OrderedGraph} (hH : IsOrderedMatching H.toSimpleGraph)
    {W : Type*} [LinearOrder W] {M : SimpleGraph W} (hM : IsOrderedMatching M)
    (f : OrderedHom (quotientGraph H (matchingCoreEqv H)).toSimpleGraph M) :
    Function.Injective f := by
  classical
  have heqv := isIntervalEqv_matchingCoreEqv hH
  have hind := eqvIsIndependent_matchingCoreEqv hH
  have hG' := isOrderedMatching_matchingCore hH
  let G' := quotientGraph H (matchingCoreEqv H)
  let rep : Fin H.numVertices → Fin G'.numVertices := repOf heqv
  have hrep_surj : Function.Surjective rep := fun i =>
    ⟨⟨(eqvReps H.numVertices (matchingCoreEqv H))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩, repOf_reps heqv i⟩
  let g : OrderedHom H.toSimpleGraph M := f.comp (quotientHom heqv hind)
  intro a b hab
  by_contra hne
  -- Ensure WLOG we take the full fiber of a vertex `w` with `w < mate_M w`!
  let w0 : W := f a
  obtain ⟨w0', hw0', huniq_w0⟩ := hM w0
  have hw0_ne : w0 ≠ w0' := fun h => M.loopless.irrefl w0 (h ▸ hw0')
  -- Helper: given `w < w'` in `M` with `M.Adj w w'` and `a₁ < b₁` in `G'` with `f a₁ = f b₁ = w`,
  -- derive `False` by constructing a collapsible block in `H`!
  have hcontra : ∀ (w w' : W), M.Adj w w' → w < w' →
      ∀ (a₁ b₁ : Fin G'.numVertices), a₁ < b₁ → f a₁ = w → f b₁ = w → False := by
    intro w w' hww' hlt_w a₁ b₁ hab₁ hfa₁ hfb₁
    let S : Finset (Fin H.numVertices) := Finset.univ.filter fun u => g u = w
    have ha₁_pre : ∃ ua : Fin H.numVertices, rep ua = a₁ := hrep_surj a₁
    have hb₁_pre : ∃ ub : Fin H.numVertices, rep ub = b₁ := hrep_surj b₁
    obtain ⟨ua, hua⟩ := ha₁_pre
    obtain ⟨ub, hub⟩ := hb₁_pre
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
      have hgi0 : g i0 = w := (Finset.mem_filter.mp hi0_S).2
      have hgj0 : g j0 = w := (Finset.mem_filter.mp hj0_S).2
      exact le_antisymm (hgj0 ▸ g.monotone' h2) (hgi0 ▸ g.monotone' h1)
    have hblk : isCollapsibleBlockBool H i0.val j0.val = true := by
      rw [isCollapsibleBlockBool_eq_true_iff H]
      refine ⟨hi0_le_j0, j0.isLt, fun x hix hxj => ?_,
        fun x z r₁ r₂ y hix hxj hiz hzj hxr₁ hzr₂ hr₁y hyr₂ => ?_⟩
      · obtain ⟨r, hxr, _⟩ := hH x
        have hgx : g x = w := (hS_eq x).mp ⟨hix, hxj⟩
        have hgr : g r = w' := by
          have hadj : M.Adj (g x) (g r) := g.map_rel' hxr
          rw [hgx] at hadj
          exact (hM w).choose_spec.2 (g r) hadj |>.trans
            ((hM w).choose_spec.2 w' hww').symm
        have hlt_xr : x < r := by
          by_contra hge
          have hmon : g r ≤ g x := g.monotone' (le_of_not_gt hge)
          rw [hgx, hgr] at hmon
          exact not_lt_of_ge hmon hlt_w
        exact ⟨r, hlt_xr, hxr⟩
      · have hgx : g x = w := (hS_eq x).mp ⟨hix, hxj⟩
        have hgz : g z = w := (hS_eq z).mp ⟨hiz, hzj⟩
        have hgr₁ : g r₁ = w' := by
          have hadj : M.Adj (g x) (g r₁) := g.map_rel' hxr₁
          rw [hgx] at hadj
          exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
        have hgr₂ : g r₂ = w' := by
          have hadj : M.Adj (g z) (g r₂) := g.map_rel' hzr₂
          rw [hgz] at hadj
          exact ((hM w).choose_spec.2 _ hadj).trans ((hM w).choose_spec.2 w' hww').symm
        have hgy : g y = w' := le_antisymm (hgr₂ ▸ g.monotone' hyr₂) (hgr₁ ▸ g.monotone' hr₁y)
        obtain ⟨u_mate, hyu, _⟩ := hH y
        have hgu : g u_mate = w := by
          have hadj : M.Adj (g y) (g u_mate) := g.map_rel' hyu
          rw [hgy] at hadj
          exact ((hM w').choose_spec.2 _ hadj).trans ((hM w').choose_spec.2 w hww'.symm).symm
        have hu_mem := (hS_eq u_mate).mpr hgu
        exact ⟨u_mate, hu_mem.1, hu_mem.2, hyu.symm⟩
    have hua_bounds := (hS_eq ua).mpr (by change f (rep ua) = w; rw [hua, hfa₁])
    have hub_bounds := (hS_eq ub).mpr (by change f (rep ub) = w; rw [hub, hfb₁])
    have heqv_ab : eqvGet H.numVertices (matchingCoreEqv H) ua.val ub.val = true :=
      (eqvGet_matchingCoreEqv_iff H ua ub).mpr
        (Or.inl ⟨i0.val, j0.val, hua_bounds.1, hua_bounds.2, hub_bounds.1, hub_bounds.2, hblk⟩)
    have hrep_eq : rep ua = rep ub := (repOf_eq_iff heqv ua ub).mpr heqv_ab
    rw [hua, hub] at hrep_eq
    exact ne_of_lt hab₁ hrep_eq
  -- Split into `w0 < w0'` vs `w0' < w0` (using mates of `a, b` in the second case).
  rcases lt_or_gt_of_ne hw0_ne with hlt | hgt
  · rcases lt_or_gt_of_ne hne with hab_lt | hba_lt
    · exact hcontra w0 w0' hw0' hlt a b hab_lt rfl hab.symm
    · exact hcontra w0 w0' hw0' hlt b a hba_lt hab.symm rfl
  · obtain ⟨a', haa', _⟩ := hG' a
    obtain ⟨b', hbb', _⟩ := hG' b
    have hfa' : f a' = w0' :=
      (huniq_w0 (f a') (f.map_rel' haa')).trans (huniq_w0 w0' hw0').symm
    have hfb' : f b' = w0' := by
      have hbb_m : M.Adj (f b) (f b') := f.map_rel' hbb'
      rw [← hab] at hbb_m
      exact (huniq_w0 (f b') hbb_m).trans (huniq_w0 w0' hw0').symm
    have hne' : a' ≠ b' := fun heq => by
      subst heq
      obtain ⟨_, _, huniq⟩ := hG' a'
      exact hne ((huniq a haa'.symm).trans (huniq b hbb'.symm).symm)
    rcases lt_or_gt_of_ne hne' with hlt' | hgt'
    · exact hcontra w0' w0 hw0'.symm hgt a' b' hlt' hfa' hfb'
    · exact hcontra w0' w0 hw0'.symm hgt b' a' hgt' hfb' hfa'

/-- `quotientGraph H (matchingCoreEqv H)` is an ordered core whenever `H` is an ordered matching. -/
theorem isOrderedCore_matchingCore {H : OrderedGraph} (hH : IsOrderedMatching H.toSimpleGraph) :
    IsOrderedCore (quotientGraph H (matchingCoreEqv H)).toSimpleGraph := by
  intro f
  exact Finite.injective_iff_surjective.mp
    (matchingCore_hom_injective hH (isOrderedMatching_matchingCore hH) f)

/-! ### Full matching core finder (`matchingCoreOpt`, `findMatchingCore`) -/

/-- Compute `some G'` (the canonical ordered matching core of `G`) when `G` has an ordered
matching core, and `none` otherwise. -/
@[expose]
def matchingCoreOpt (G : OrderedGraph) : Option OrderedGraph :=
  if G.numVertices == 0 then some ⟨0, []⟩
  else
    let G₁ := G.removeIsolated
    if G₁.numVertices == 0 then none
    else
      let eqv₁ := finestMatchingEqv G₁
      if !eqvIsIndependent G₁ eqv₁ then none
      else
        let G₀ := quotientGraph G₁ eqv₁
        some (quotientGraph G₀ (matchingCoreEqv G₀))

/-- Total polynomial-time matching-core finder (Section 6, Corollary 4). -/
@[expose]
def findMatchingCore (G : OrderedGraph) : OrderedGraph :=
  (matchingCoreOpt G).getD ⟨0, []⟩

/-- Specification of `matchingCoreOpt`: if it returns `some G'`, then `G'` is an ordered matching
core of `G`, and `G → M ↔ G' ↪ₒ M` for every ordered matching `M`. -/
theorem matchingCoreOpt_spec {G G' : OrderedGraph} (h : matchingCoreOpt G = some G') :
    IsOrderedMatching G'.toSimpleGraph ∧
      IsOrderedCoreOf G'.toSimpleGraph G.toSimpleGraph ∧
      ∀ M : OrderedGraph, IsOrderedMatching M.toSimpleGraph →
        (HasOrderedHom G.toSimpleGraph M.toSimpleGraph ↔
          HasOrderedSubgraph G'.toSimpleGraph M.toSimpleGraph) := by
  unfold matchingCoreOpt at h
  by_cases h0 : G.numVertices = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨fun v => Fin.elim0 v, ⟨fun _ y => y.elim0,
      ⟨⟨fun v => (h0 ▸ v).elim0, fun {u} => (h0 ▸ u).elim0, fun u => (h0 ▸ u).elim0⟩⟩,
      ⟨⟨fun v => v.elim0, fun {u} => u.elim0, fun u => u.elim0⟩⟩⟩, ?_⟩
    intro M _
    exact ⟨fun _ => ⟨⟨fun v => v.elim0, fun a => a.elim0, fun {u} => u.elim0⟩⟩,
      fun _ => ⟨⟨fun v => (h0 ▸ v).elim0, fun {u} => (h0 ▸ u).elim0, fun u => (h0 ▸ u).elim0⟩⟩⟩
  · have h0b : (G.numVertices == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
    set G₁ := G.removeIsolated
    by_cases h1 : G₁.numVertices = 0
    · simp [h1] at h
    · have h1b : (G₁.numVertices == 0) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
      set eqv₁ := finestMatchingEqv G₁
      by_cases hind : eqvIsIndependent G₁ eqv₁ = true
      · simp only [hind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        set G₀ := quotientGraph G₁ eqv₁
        have hG₀ : IsOrderedMatching G₀.toSimpleGraph :=
          isOrderedMatching_quotientGraph_finestMatchingEqv
            (OrderedGraph.removeIsolated_no_isolated G) hind
        have hG' : IsOrderedMatching (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph :=
          isOrderedMatching_matchingCore hG₀
        have hcore : IsOrderedCore (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph :=
          isOrderedCore_matchingCore hG₀
        obtain ⟨emb, _⟩ := matchingCore_retract hG₀
        have hG_G₀ : HasOrderedHom G.toSimpleGraph G₀.toSimpleGraph :=
          (OrderedGraph.hasOrderedHom_removeIsolated_iff (Nat.pos_of_ne_zero h1)).mpr
            ⟨quotientHom (isIntervalEqv_finestMatchingEqv G₁) hind⟩
        have hG₀_G' : HasOrderedHom G₀.toSimpleGraph
            (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph :=
          ⟨quotientHom (isIntervalEqv_matchingCoreEqv hG₀)
            (eqvIsIndependent_matchingCoreEqv hG₀)⟩
        have hG_G' : HasOrderedHom G.toSimpleGraph
            (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph := by
          obtain ⟨f1⟩ := hG_G₀; obtain ⟨f2⟩ := hG₀_G'; exact ⟨f2.comp f1⟩
        have hG'_G₀ : HasOrderedHom (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph
            G₀.toSimpleGraph := ⟨emb.toOrderedHom⟩
        -- For each edge `i — j` of the matching `G₀`, pick one edge of `G₁` between the disjoint
        -- intervals `class i` and `class j`; monotonicity holds automatically because the classes
        -- are disjoint intervals.
        have hG₀_G₁ : HasOrderedHom G₀.toSimpleGraph G₁.toSimpleGraph := by
          classical
          have heqv₁ := isIntervalEqv_finestMatchingEqv G₁
          let mate0 : Fin G₀.numVertices → Fin G₀.numVertices := fun i => (hG₀ i).choose
          have hmate0_adj : ∀ i, G₀.toSimpleGraph.Adj i (mate0 i) := fun i => (hG₀ i).choose_spec.1
          have hmate0_invol : ∀ i, mate0 (mate0 i) = i := fun i =>
            ((hG₀ (mate0 i)).choose_spec.2 i (hmate0_adj i).symm).symm
          have hex_edge : ∀ i : Fin G₀.numVertices, i < mate0 i →
              ∃ u v : Fin G₁.numVertices, repOf heqv₁ u = i ∧ repOf heqv₁ v = mate0 i ∧
                G₁.toSimpleGraph.Adj u v := fun i _ => by
            obtain ⟨_, u, v, hu, hv, huv⟩ := (quotientGraph_adj_iff heqv₁ i (mate0 i)).mp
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
            intro i
            dsimp [pickFun]
            split_ifs with hlt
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
          have hpick_adj : ∀ {i j}, G₀.toSimpleGraph.Adj i j →
              G₁.toSimpleGraph.Adj (pickFun i) (pickFun j) := by
            intro i j hij
            have hj_eq : j = mate0 i := (hG₀ i).choose_spec.2 j hij
            have hi_eq : i = mate0 j := (hG₀ j).choose_spec.2 i hij.symm
            have hne : i ≠ mate0 i := fun h => by
              have h' := hmate0_adj i; rw [← h] at h'; exact G₀.toSimpleGraph.loopless.irrefl i h'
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
          exact ⟨⟨pickFun, hpick_adj, hpick_mono⟩⟩
        have hG'_G : HasOrderedHom (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph
            G.toSimpleGraph := by
          obtain ⟨f1⟩ := hG'_G₀
          obtain ⟨f2⟩ := hG₀_G₁
          exact ⟨G.removeIsolatedEmb.toOrderedHom.comp (f2.comp f1)⟩
        refine ⟨hG', ⟨hcore, hG_G', hG'_G⟩, fun M hM => ?_⟩
        constructor
        · rintro ⟨f⟩
          have hf1 : OrderedHom G₁.toSimpleGraph M.toSimpleGraph :=
            f.comp G.removeIsolatedEmb.toOrderedHom
          have hf0 : OrderedHom G₀.toSimpleGraph M.toSimpleGraph :=
            quotientFactor (isIntervalEqv_finestMatchingEqv G₁) hf1
              (finestMatchingEqv_kernel_bound G₁ hM hf1)
          have hf' : OrderedHom (quotientGraph G₀ (matchingCoreEqv G₀)).toSimpleGraph
              M.toSimpleGraph := hf0.comp emb.toOrderedHom
          have hinj := matchingCore_hom_injective hG₀ hM hf'
          exact ⟨⟨hf'.toFun, hf'.monotone'.strictMono_of_injective hinj, hf'.map_rel'⟩⟩
        · rintro ⟨f⟩
          obtain ⟨g⟩ := hG_G'
          exact ⟨f.toOrderedHom.comp g⟩
      · simp [hind] at h

/-- If `G` admits an ordered matching core `M`, then `matchingCoreOpt G` returns `some G'` with
`G' ≃ₒ M`. -/
theorem matchingCoreOpt_eq_some_of_core {G M : OrderedGraph}
    (hM : IsOrderedMatching M.toSimpleGraph)
    (hcore : IsOrderedCoreOf M.toSimpleGraph G.toSimpleGraph) :
    ∃ G' : OrderedGraph, matchingCoreOpt G = some G' ∧
      HasOrderedIso G'.toSimpleGraph M.toSimpleGraph := by
  by_cases h0 : G.numVertices = 0
  · refine ⟨⟨0, []⟩, by simp [matchingCoreOpt, h0], ?_⟩
    have h0_G : HasOrderedIso (⟨0, []⟩ : OrderedGraph).toSimpleGraph G.toSimpleGraph :=
      ⟨⟨⟨⟨fun v => v.elim0, fun v => (h0 ▸ v).elim0, fun v => v.elim0,
        fun v => (h0 ▸ v).elim0⟩, fun {u} => u.elim0⟩, fun {u} => u.elim0⟩⟩
    exact orderedCore_unique (fun _ y => y.elim0) hcore.1
      ⟨hcore.2.1.some.comp h0_G.some.toOrderedHom⟩
      ⟨h0_G.some.symm.toOrderedHom.comp hcore.2.2.some⟩
  · have h1 : G.removeIsolated.numVertices ≠ 0 := by
      intro hzero
      -- `G` has vertices and no edges, so `G` maps to `K₁` (`⟨1, []⟩`), hence `M → K₁`!
      obtain ⟨fGM⟩ := hcore.2.1
      obtain ⟨fMG⟩ := hcore.2.2
      have hM_nonempty : 0 < M.numVertices := by
        by_contra hM0
        have hM0' : M.numVertices = 0 := by omega
        exact (hM0' ▸ fGM ⟨0, Nat.pos_of_ne_zero h0⟩).elim0
      have hG_no_adj : ∀ u v : Fin G.numVertices, ¬G.toSimpleGraph.Adj u v := by
        intro u v huv
        have hu_mem : u.val ∈ G.nonIsolatedVertices :=
          OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨u.isLt, v, huv⟩
        have hlen : G.nonIsolatedVertices.length = 0 := hzero
        rw [List.length_eq_zero_iff.mp hlen] at hu_mem
        simp at hu_mem
      -- `M` has an edge, which maps to an edge of `G`, contradiction!
      obtain ⟨w, hmw, _⟩ := hM ⟨0, hM_nonempty⟩
      exact hG_no_adj _ _ (fMG.map_rel' hmw)
    have hind : eqvIsIndependent G.removeIsolated (finestMatchingEqv G.removeIsolated) = true := by
      rw [eqvIsIndependent_eq_true_iff]
      intro u v huv
      obtain ⟨fGM⟩ := hcore.2.1
      have hf₁ := fGM.comp G.removeIsolatedEmb.toOrderedHom
      by_contra hnot
      have heq := finestMatchingEqv_kernel_bound G.removeIsolated hM hf₁ u v
        (Bool.eq_true_of_not_eq_false hnot)
      have hadj : M.toSimpleGraph.Adj (hf₁ u) (hf₁ v) := hf₁.map_rel' huv
      rw [heq] at hadj
      exact M.toSimpleGraph.loopless.irrefl _ hadj
    have hsome : matchingCoreOpt G = some (quotientGraph
        (quotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated))
        (matchingCoreEqv (quotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated))))
          := by
      simp [matchingCoreOpt, beq_false_of_ne h0, beq_false_of_ne h1, hind]
    refine ⟨_, hsome, ?_⟩
    obtain ⟨_, hcore', _⟩ := matchingCoreOpt_spec hsome
    obtain ⟨fGM⟩ := hcore.2.1
    obtain ⟨fMG⟩ := hcore.2.2
    obtain ⟨fGG'⟩ := hcore'.2.1
    obtain ⟨fG'G⟩ := hcore'.2.2
    exact orderedCore_unique hcore'.1 hcore.1 ⟨fGM.comp fG'G⟩ ⟨fGG'.comp fMG⟩

/-- Explicit value of `matchingCoreOpt G` on a non-degenerate graph with independent finest
matching closure. -/
theorem matchingCoreOpt_of_valid {G : OrderedGraph}
    (h0 : G.numVertices ≠ 0) (h1 : G.removeIsolated.numVertices ≠ 0)
    (hind : eqvIsIndependent G.removeIsolated (finestMatchingEqv G.removeIsolated) = true) :
    matchingCoreOpt G =
      some (quotientGraph
        (quotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated))
        (matchingCoreEqv
          (quotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated)))) := by
  simp [matchingCoreOpt, beq_false_of_ne h0, beq_false_of_ne h1, hind]

/-- `matchingCoreOpt G = none` iff `G` has no ordered matching core. -/
theorem matchingCoreOpt_eq_none_iff (G : OrderedGraph) :
    matchingCoreOpt G = none ↔
      ¬∃ M : OrderedGraph, IsOrderedMatching M.toSimpleGraph ∧
        IsOrderedCoreOf M.toSimpleGraph G.toSimpleGraph := by
  constructor
  · rintro hnone ⟨M, hM, hcore⟩
    obtain ⟨G', hsome, _⟩ := matchingCoreOpt_eq_some_of_core hM hcore
    simp [hnone] at hsome
  · intro hno
    cases h : matchingCoreOpt G with
    | none => rfl
    | some G' =>
      obtain ⟨hM, hcore, _⟩ := matchingCoreOpt_spec h
      exact absurd ⟨G', hM, hcore⟩ hno


/-! ### Polynomial-time certificates for `MatchingCore` -/

/-- `isCollapsibleBlockBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isCollapsibleBlockBool :
    ComputableInPolyTime (fun p : (OrderedGraph × ℕ) × ℕ => isCollapsibleBlockBool p.1.1 p.1.2 p.2)
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool := by
  unfold isCollapsibleBlockBool
  have h1 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool :=
    unary_le' ((snd _ _).comp (fst _ _)) (snd _ _)
  have h2 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ => decide (p.2 < p.1.1.numVertices))
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool :=
    unary_lt' (snd _ _) (encOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))
  have h3 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ =>
        (List.range p.1.1.numVertices).all fun x =>
          !(decide (p.1.2 ≤ x) && decide (x ≤ p.2)) ||
            (List.range p.1.1.numVertices).any fun r =>
              decide (x < r) && p.1.1.adjBool x r)
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool := by
    refine allWithInput (by fun_prop) (bool_or' (bool_not.comp (bool_and' ?_ ?_))
      (anyWithInput (by fun_prop) (bool_and' ?_ (OrderedGraph.computableInPolyTime_adjBool_unary
        (by fun_prop) (by fun_prop) (by fun_prop)))))
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_lt' (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ =>
        (List.range p.1.1.numVertices).all fun x => (List.range p.1.1.numVertices).all fun z =>
          (List.range p.1.1.numVertices).all fun r₁ => (List.range p.1.1.numVertices).all fun r₂ =>
            (List.range p.1.1.numVertices).all fun y =>
              !(decide (p.1.2 ≤ x) && decide (x ≤ p.2) && decide (p.1.2 ≤ z) && decide (z ≤ p.2) &&
                p.1.1.adjBool x r₁ && p.1.1.adjBool z r₂ &&
                decide (r₁ ≤ y) && decide (y ≤ r₂)) ||
              (List.range p.1.1.numVertices).any fun w =>
                decide (p.1.2 ≤ w) && decide (w ≤ p.2) && p.1.1.adjBool w y)
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool := by
    refine allWithInput (by fun_prop) (allWithInput (by fun_prop) (allWithInput (by fun_prop)
      (allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_))))
    refine bool_or' (bool_not.comp
      (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_)
        ?_) ?_)
        (OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)))
        (OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)))
        ?_) ?_)) ?_
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · exact unary_le' (by fun_prop) (by fun_prop)
    · refine anyWithInput (by fun_prop) (bool_and' (bool_and' ?_ ?_)
        (OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)))
      · exact unary_le' (by fun_prop) (by fun_prop)
      · exact unary_le' (by fun_prop) (by fun_prop)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

private theorem computableInPolyTime_matchingCoreBlock
    {γ : Type} {enc : γ ↪ List Bool} {H : γ → OrderedGraph} {a b : γ → ℕ}
    (hH : ComputableInPolyTime H enc encOrderedGraph)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x =>
      (List.range (H x).numVertices).any fun i => (List.range (H x).numVertices).any fun j =>
        decide (i ≤ a x) && decide (a x ≤ j) && decide (i ≤ b x) && decide (b x ≤ j) &&
          isCollapsibleBlockBool (H x) i j) enc encBool := by
  refine anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime hH))
    (anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime (hH.comp (fst _ _)))) ?_)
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
      (fun r : (γ × ℕ) × ℕ => isCollapsibleBlockBool (H r.1.1) r.1.2 r.2)
      (encPair (encPair enc encUnary) encUnary) encBool :=
    computableInPolyTime_isCollapsibleBlockBool.comp
      (((hH.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

private theorem computableInPolyTime_matchingCoreEqv :
    ComputableInPolyTime matchingCoreEqv encOrderedGraph encBits := by
  unfold matchingCoreEqv
  dsimp only
  refine computableInPolyTime_mkRel (encOrderedGraph_numVertices_polyTime id') ?_
  let enc₃ := encPair (encPair encOrderedGraph encUnary) encUnary
  let enc₄ := encPair enc₃ encUnary
  let enc₅ := encPair enc₄ encUnary
  have hH₃ : ComputableInPolyTime (fun p : (OrderedGraph × ℕ) × ℕ => p.1.1) enc₃ encOrderedGraph :=
    (fst _ _).comp (fst _ _)
  have hu₃ : ComputableInPolyTime (fun p : (OrderedGraph × ℕ) × ℕ => p.1.2) enc₃ encUnary :=
    (snd _ _).comp (fst _ _)
  have hv₃ : ComputableInPolyTime (fun p : (OrderedGraph × ℕ) × ℕ => p.2) enc₃ encUnary :=
    snd _ _
  have hleft : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ =>
        (List.range p.1.1.numVertices).any fun i => (List.range p.1.1.numVertices).any fun j =>
          decide (i ≤ p.1.2) && decide (p.1.2 ≤ j) && decide (i ≤ p.2) && decide (p.2 ≤ j) &&
            isCollapsibleBlockBool p.1.1 i j) enc₃ encBool :=
    computableInPolyTime_matchingCoreBlock hH₃ hu₃ hv₃
  have hH₄ : ComputableInPolyTime (fun p : ((OrderedGraph × ℕ) × ℕ) × ℕ => p.1.1.1)
      enc₄ encOrderedGraph := hH₃.comp (fst _ _)
  have hH₅ : ComputableInPolyTime (fun p : (((OrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      enc₅ encOrderedGraph := hH₄.comp (fst _ _)
  have hu₅ : ComputableInPolyTime (fun p : (((OrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      enc₅ encUnary := hu₃.comp ((fst _ _).comp (fst _ _))
  have hv₅ : ComputableInPolyTime (fun p : (((OrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      enc₅ encUnary := hv₃.comp ((fst _ _).comp (fst _ _))
  have hu'₅ : ComputableInPolyTime (fun p : (((OrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      enc₅ encUnary := (snd _ _).comp (fst _ _)
  have hv'₅ : ComputableInPolyTime (fun p : (((OrderedGraph × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      enc₅ encUnary := snd _ _
  have hright : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ =>
        (List.range p.1.1.numVertices).any fun u' => (List.range p.1.1.numVertices).any fun v' =>
          p.1.1.adjBool p.1.2 u' && p.1.1.adjBool p.2 v' &&
            (List.range p.1.1.numVertices).any fun i => (List.range p.1.1.numVertices).any fun j =>
              decide (i ≤ u') && decide (u' ≤ j) && decide (i ≤ v') && decide (v' ≤ j) &&
                isCollapsibleBlockBool p.1.1 i j) enc₃ encBool :=
    anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime hH₃))
      (anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime hH₄))
        (bool_and' (bool_and'
          (OrderedGraph.computableInPolyTime_adjBool_unary hH₅ hu₅ hu'₅)
          (OrderedGraph.computableInPolyTime_adjBool_unary hH₅ hv₅ hv'₅))
          (computableInPolyTime_matchingCoreBlock hH₅ hu'₅ hv'₅)))
  exact bool_or' hleft hright

private theorem computableInPolyTime_matchingCoreFinal :
    ComputableInPolyTime
      (fun G₀ : OrderedGraph => some (quotientGraph G₀ (matchingCoreEqv G₀)))
      encOrderedGraph (encOption encOrderedGraph) := by
  have hpair : ComputableInPolyTime (fun G₀ : OrderedGraph => (G₀, matchingCoreEqv G₀))
      encOrderedGraph (encPair encOrderedGraph encBits) :=
    id'.prod computableInPolyTime_matchingCoreEqv
  have hq : ComputableInPolyTime (fun G₀ : OrderedGraph => quotientGraph G₀ (matchingCoreEqv G₀))
      encOrderedGraph encOrderedGraph := by
    have h := computableInPolyTime_quotientGraph.comp' hpair
    convert h using 1
  exact (optionSome encOrderedGraph).comp' hq

private theorem computableInPolyTime_matchingCoreStep2 :
    ComputableInPolyTime
      (fun p : OrderedGraph × List Bool =>
        if !eqvIsIndependent p.1 p.2 then none
        else some (quotientGraph (quotientGraph p.1 p.2)
          (matchingCoreEqv (quotientGraph p.1 p.2))))
      (encPair encOrderedGraph encBits) (encOption encOrderedGraph) := by
  have hc2 : ComputableInPolyTime (fun p : OrderedGraph × List Bool => !eqvIsIndependent p.1 p.2)
      (encPair encOrderedGraph encBits) encBool :=
    bool_not.comp' computableInPolyTime_eqvIsIndependent
  have hres : ComputableInPolyTime
      (fun p : OrderedGraph × List Bool =>
        some (quotientGraph (quotientGraph p.1 p.2) (matchingCoreEqv (quotientGraph p.1 p.2))))
      (encPair encOrderedGraph encBits) (encOption encOrderedGraph) :=
    computableInPolyTime_matchingCoreFinal.comp' computableInPolyTime_quotientGraph
  exact hc2.ite (const none) hres

private theorem computableInPolyTime_matchingCoreStep1 :
    ComputableInPolyTime
      (fun G₁ : OrderedGraph =>
        if G₁.numVertices == 0 then none
        else
          let eqv₁ := finestMatchingEqv G₁
          if !eqvIsIndependent G₁ eqv₁ then none
          else
            let G₀ := quotientGraph G₁ eqv₁
            some (quotientGraph G₀ (matchingCoreEqv G₀)))
      encOrderedGraph (encOption encOrderedGraph) := by
  have hc1 : ComputableInPolyTime (fun G₁ : OrderedGraph => G₁.numVertices == 0)
      encOrderedGraph encBool :=
    unary_beq (encOrderedGraph_numVertices_polyTime id') (const 0)
  have hbr := computableInPolyTime_matchingCoreStep2.comp'
    (id'.prod computableInPolyTime_finestMatchingEqv)
  exact (hc1.ite (const none) hbr).of_enc_eq fun _ => rfl

/-- `matchingCoreOpt` is computable in polynomial time. -/
theorem computableInPolyTime_matchingCoreOpt :
    ComputableInPolyTime matchingCoreOpt encOrderedGraph (encOption encOrderedGraph) := by
  have hc0 : ComputableInPolyTime (fun G : OrderedGraph => G.numVertices == 0)
      encOrderedGraph encBool :=
    unary_beq (encOrderedGraph_numVertices_polyTime id') (const 0)
  have h := hc0.ite (const (some (⟨0, []⟩ : OrderedGraph)))
    (computableInPolyTime_matchingCoreStep1.comp' computableInPolyTime_removeIsolated)
  exact h.of_enc_eq fun G => by unfold matchingCoreOpt; dsimp only

/-- `findMatchingCore` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_findMatchingCore :
    ComputableInPolyTime findMatchingCore encOrderedGraph encOrderedGraph := by
  unfold findMatchingCore
  exact optionGetDWithInput computableInPolyTime_matchingCoreOpt
    (const (⟨0, []⟩ : OrderedGraph))

/-! ### Section 6, Corollary 4: Finding and deciding ordered matching cores in `P` -/

/-- **Corollary 4 (Section 6, core-finding part)**: `findMatchingCore` runs in polynomial time and
computes the unique ordered core of every ordered graph whose core is an ordered matching. -/
theorem corollary_4_find_matching_core_in_P :
    ComputableInPolyTime findMatchingCore encOrderedGraph encOrderedGraph ∧
    ∀ (G M : OrderedGraph), IsOrderedMatching M.toSimpleGraph →
      IsOrderedCoreOf M.toSimpleGraph G.toSimpleGraph →
      IsOrderedMatching (findMatchingCore G).toSimpleGraph ∧
        IsOrderedCoreOf (findMatchingCore G).toSimpleGraph G.toSimpleGraph ∧
        HasOrderedIso (findMatchingCore G).toSimpleGraph M.toSimpleGraph := by
  refine ⟨computableInPolyTime_findMatchingCore, fun G M hM hcore => ?_⟩
  obtain ⟨G', hsome, hiso⟩ := matchingCoreOpt_eq_some_of_core hM hcore
  have hfind : findMatchingCore G = G' := by simp [findMatchingCore, hsome]
  rw [hfind]
  obtain ⟨hM', hcore', _⟩ := matchingCoreOpt_spec hsome
  exact ⟨hM', hcore', hiso⟩

/-- For any ordered graph `G` with an ordered core `C` on `Fin m`, `G` fails to be an ordered core
iff `m < G.numVertices`. -/
theorem orderedCoreProblem_iff_lt_of_core {G : OrderedGraph} {m : ℕ} {C : SimpleGraph (Fin m)}
    (hcore : IsOrderedCoreOf C G.toSimpleGraph) :
    G ∈ OrderedCoreProblem ↔ m < G.numVertices := by
  obtain ⟨hC, ⟨r⟩, ⟨i⟩⟩ := hcore
  have hri : r.comp i = OrderedHom.id C :=
    orderedHom_eq_id_of_surjective (r.comp i) (hC (r.comp i))
  have hr_surj : Function.Surjective r := fun y =>
    ⟨i y, congrArg (fun h : OrderedHom C C => h y) hri⟩
  have hm_le : m ≤ G.numVertices := by
    have := Fintype.card_le_of_surjective r hr_surj
    simpa using this
  constructor
  · rintro ⟨f, hnsurj⟩
    by_contra hge
    have hm_eq : m = G.numVertices := le_antisymm hm_le (Nat.le_of_not_lt hge)
    have hbij : Function.Bijective r := by
      have hinj : Function.Injective r := by
        have hcard : Fintype.card (Fin G.numVertices) = Fintype.card (Fin m) := by simp [hm_eq]
        exact (Fintype.bijective_iff_surjective_and_card r).mpr ⟨hr_surj, hcard⟩ |>.1
      exact ⟨hinj, hr_surj⟩
    have hsurj_f : Function.Surjective f := by
      have hsurj_rfi := hC (r.comp (f.comp i))
      have hid := orderedHom_eq_id_of_surjective (r.comp (f.comp i)) hsurj_rfi
      intro v
      refine ⟨i (r v), ?_⟩
      have h1 : r (f (i (r v))) = r v :=
        congrArg (fun h : OrderedHom C C => h (r v)) hid
      exact hbij.1 h1
    exact hnsurj hsurj_f
  · intro hlt
    refine ⟨i.comp r, fun hsurj => ?_⟩
    have hle_m : G.numVertices ≤ m := by
      have h1 : Function.Surjective i := fun v => by
        obtain ⟨u, hu⟩ := hsurj v
        exact ⟨r u, hu⟩
      have := Fintype.card_le_of_surjective i h1
      simpa using this
    omega

/-- **Corollary 4 (Section 6, `CORE_<` on ordered matchings)**: Deciding `CORE_<` on ordered
matchings is in `P`. -/
theorem matching_core_problem_in_P :
    {G : OrderedGraph | IsOrderedMatching G.toSimpleGraph ∧ G ∈ OrderedCoreProblem} ∈
      P encOrderedGraph := by
  let dec : OrderedGraph → Bool := fun G =>
    G.isMatchingBool && decide ((findMatchingCore G).numVertices < G.numVertices)
  refine ⟨dec, ?_, ?_⟩
  · dsimp [dec]
    have hlt : ComputableInPolyTime
        (fun G : OrderedGraph => decide ((findMatchingCore G).numVertices < G.numVertices))
        encOrderedGraph encBool :=
      unary_lt' (encOrderedGraph_numVertices_polyTime computableInPolyTime_findMatchingCore)
        (encOrderedGraph_numVertices_polyTime id')
    exact bool_and' OrderedGraph.computableInPolyTime_isMatchingBool hlt
  · intro G
    simp only [Set.mem_ofPred_eq, dec, Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff,
      decide_eq_true_eq]
    refine and_congr_right fun hM => ?_
    -- Since `G` is an ordered matching, `G` admits an ordered hom to itself, hence has a matching
    -- core!
    have hcore_self : ∃ G', matchingCoreOpt G = some G' := by
      cases h : matchingCoreOpt G with
      | some G' => exact ⟨G', rfl⟩
      | none =>
        exfalso
        -- Wait: every ordered matching `G` has an ordered matching core!
        -- Prove directly: either `G.numVertices = 0` or `G.removeIsolated = G` and
        -- `finestMatchingEqv`
        -- is independent because `id : G → G`!
        unfold matchingCoreOpt at h
        by_cases h0 : G.numVertices = 0
        · simp [h0] at h
        · have h0b : (G.numVertices == 0) = false := beq_false_of_ne h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
          have h1 : G.removeIsolated.numVertices ≠ 0 := by
            intro hz
            obtain ⟨w, hw, _⟩ := hM ⟨0, Nat.pos_of_ne_zero h0⟩
            have hmem : (0 : ℕ) ∈ G.nonIsolatedVertices :=
              OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨Nat.pos_of_ne_zero h0, w, hw⟩
            rw [List.length_eq_zero_iff.mp hz] at hmem
            simp at hmem
          have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
          simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
          have hind : eqvIsIndependent G.removeIsolated (finestMatchingEqv G.removeIsolated) =
            true := by
            rw [eqvIsIndependent_eq_true_iff]
            intro u v huv
            by_contra hnot
            have heq := finestMatchingEqv_kernel_bound G.removeIsolated hM
              G.removeIsolatedEmb.toOrderedHom u v (Bool.eq_true_of_not_eq_false hnot)
            have hadj : G.toSimpleGraph.Adj (G.removeIsolatedEmb.toOrderedHom u)
                (G.removeIsolatedEmb.toOrderedHom v) :=
              G.removeIsolatedEmb.toOrderedHom.map_rel' huv
            rw [heq] at hadj
            exact G.toSimpleGraph.loopless.irrefl _ hadj
          simp [hind] at h
    obtain ⟨G', hsome⟩ := hcore_self
    obtain ⟨_, hcore', _⟩ := matchingCoreOpt_spec hsome
    simp only [findMatchingCore, hsome, Option.getD_some]
    exact orderedCoreProblem_iff_lt_of_core hcore'

/-- **Corollary 4 (Section 6, `CORE_<` on graphs whose core is an ordered matching)**: Deciding
whether an ordered graph `G` has an ordered matching core and belongs to `CORE_<` is in `P`. -/
theorem graphs_with_matching_core_problem_in_P :
    {G : OrderedGraph |
      (∃ M : OrderedGraph, IsOrderedMatching M.toSimpleGraph ∧
        IsOrderedCoreOf M.toSimpleGraph G.toSimpleGraph) ∧
      G ∈ OrderedCoreProblem} ∈ P encOrderedGraph := by
  let dec : OrderedGraph → Bool := fun G =>
    (matchingCoreOpt G).isSome && decide ((findMatchingCore G).numVertices < G.numVertices)
  refine ⟨dec, ?_, ?_⟩
  · dsimp [dec]
    have hlt : ComputableInPolyTime
        (fun G : OrderedGraph => decide ((findMatchingCore G).numVertices < G.numVertices))
        encOrderedGraph encBool :=
      unary_lt' (encOrderedGraph_numVertices_polyTime computableInPolyTime_findMatchingCore)
        (encOrderedGraph_numVertices_polyTime id')
    exact bool_and' (optionIsSome computableInPolyTime_matchingCoreOpt) hlt
  · intro G
    simp only [Set.mem_ofPred_eq, dec, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨M, hM, hcore⟩, hprob⟩
      obtain ⟨G', hsome, _⟩ := matchingCoreOpt_eq_some_of_core hM hcore
      obtain ⟨_, hcore', _⟩ := matchingCoreOpt_spec hsome
      refine ⟨by simp [hsome], ?_⟩
      simp only [findMatchingCore, hsome, Option.getD_some]
      exact (orderedCoreProblem_iff_lt_of_core hcore').mp hprob
    · rintro ⟨hsome_b, hlt⟩
      obtain ⟨G', hsome⟩ := Option.isSome_iff_exists.mp hsome_b
      obtain ⟨hM', hcore', _⟩ := matchingCoreOpt_spec hsome
      simp only [findMatchingCore, hsome, Option.getD_some] at hlt
      exact ⟨⟨G', hM', hcore'⟩, (orderedCoreProblem_iff_lt_of_core hcore').mpr hlt⟩

end Papers.arxiv_2511_23093
