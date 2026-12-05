module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11320.ClosureUniqueness
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Order.Group

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rough `c`-Limit Sets of Nets in Riesz Spaces

This module formalizes the Dedekind-complete order `limsup` characterization of rough convergence
from Section 2 and all definitions, propositions, theorems, remarks, and statement-discrepancy
counterexamples from Section 4 ("Rough $\mathbb{c}$-limit points of nets") of Abdullah Aydın,
Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces* (`arXiv:2508.11320v1`).

## Main declarations

- `Papers.arxiv_2508_11320.IsOrderLimsup`,
  `Papers.arxiv_2508_11320.roughConverges_veryStrongOrder_iff_isOrderLimsup`,
  `Papers.arxiv_2508_11320.roughConverges_not_iff_isOrderLimsup`
- `Papers.arxiv_2508_11320.roughLimitSet`, `Papers.arxiv_2508_11320.roughLimitSet_mono`,
  `Papers.arxiv_2508_11320.roughLimitSet_abs_sub_le`,
  `Papers.arxiv_2508_11320.roughLimitSet_zero_subsingleton`,
  `Papers.arxiv_2508_11320.hasUniqueRoughLimits_zero`,
  `Papers.arxiv_2508_11320.roughLimitSet_sSup_le`,
  `Papers.arxiv_2508_11320.roughLimitSet_eq_orderBall_of_converges`,
  `Papers.arxiv_2508_11320.roughLimitSet_const_eq`,
  `Papers.arxiv_2508_11320.roughLimitSet_bound_sharp`,
  `Papers.arxiv_2508_11320.roughLimitSet_bound_fails_without_closed_cone`
- `Papers.arxiv_2508_11320.roughLimitSet_subset_of_isSubnet`,
  `Papers.arxiv_2508_11320.exists_roughLimitSet_nonempty_of_isOrderBoundedSet`,
  `Papers.arxiv_2508_11320.isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty`
- `Papers.arxiv_2508_11320.not_isCClosed_roughLimitSet_of_linear_lattice`,
  `Papers.arxiv_2508_11320.isClosed_roughLimitSet_locallySolid`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_locallySolid`
- `Papers.arxiv_2508_11320.roughLimitSet_convex_comb`,
  `Papers.arxiv_2508_11320.roughLimitSet_convex`,
  `Papers.arxiv_2508_11320.roughLimitSet_not_convex_without_linearity`,
  `Papers.arxiv_2508_11320.subset_roughLimitSet_of_abs_le`,
  `Papers.arxiv_2508_11320.exists_subset_roughLimitSet_of_isOrderBoundedSet`
- `Papers.arxiv_2508_11320.mem_roughLimitSet_of_orderConverges`,
  `Papers.arxiv_2508_11320.mem_roughLimitSet_of_orderTendsto`,
  `Papers.arxiv_2508_11320.mem_roughLimitSet_of_veryStrongOrderTendsto`
- `Papers.arxiv_2508_11320.roughLimitSet_eq_of_abs_sub_converges`,
  `Papers.arxiv_2508_11320.roughLimitSet_eq_of_abs_sub_converges_of_linear`,
  `Papers.arxiv_2508_11320.map_mem_roughLimitSet_of_positiveLinearMap`,
  `Papers.arxiv_2508_11320.intendedDomain_banachLattice_witness`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 2, `limsup` characterization (lines 127–130): `IsOrderLimsup`,
    `roughConverges_veryStrongOrder_iff_isOrderLimsup`, `roughConverges_not_iff_isOrderLimsup`
  - Section 4, Definition (line 379) & Proposition `\label{the inclusion about r}` (lines 382–384):
    `roughLimitSet`, `roughLimitSet_mono`
  - Section 4, Theorem `\label{order 2r}` & `r = 0` corollary (lines 386–409):
    `roughLimitSet_abs_sub_le`, `roughLimitSet_zero_subsingleton`, `hasUniqueRoughLimits_zero`,
    `roughLimitSet_sSup_le`, `roughLimitSet_eq_orderBall_of_converges`, `roughLimitSet_const_eq`,
    `roughLimitSet_bound_sharp`, `roughLimitSet_bound_fails_without_closed_cone`
  - Section 4, Theorem `\label{suset inclusion}` (lines 411–413) & Theorem `\label{two properties}`
    (lines 417–433): `roughLimitSet_subset_of_isSubnet`,
    `exists_roughLimitSet_nonempty_of_isOrderBoundedSet`,
    `isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty`
  - Section 4, Proposition `\label{closedness}` (lines 435–449):
    `not_isCClosed_roughLimitSet_of_linear_lattice`, `isClosed_roughLimitSet_locallySolid`,
    `isCClosed_roughLimitSet_locallySolid`
  - Section 4, Theorem (lines 451–471) & Remark (lines 473–479): `roughLimitSet_convex_comb`,
    `roughLimitSet_convex`, `roughLimitSet_not_convex_without_linearity`,
    `subset_roughLimitSet_of_abs_le`, `exists_subset_roughLimitSet_of_isOrderBoundedSet`
  - Section 4, Theorem `\label{order convergence}` (lines 482–488), Theorem (lines 490–500), &
    Theorem (lines 503–513): `mem_roughLimitSet_of_orderConverges`,
    `mem_roughLimitSet_of_orderTendsto`, `mem_roughLimitSet_of_veryStrongOrderTendsto`,
    `roughLimitSet_eq_of_abs_sub_converges`, `roughLimitSet_eq_of_abs_sub_converges_of_linear`,
    `map_mem_roughLimitSet_of_positiveLinearMap`

## Formalization Notes

See `README.md#formalization-notes` for Section 2 `limsup` characterization (lines 127–130),
Theorem `\ref{order 2r}` (line 386), Proposition `\ref{closedness}` (line 435), and the unlabelled
convexity theorem (line 451).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology PaperLib
open scoped PaperLib.Order

universe u w

private lemma tendsto_fst_atTop {A B : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] :
    Tendsto (Prod.fst : A × B → A) atTop atTop :=
  tendsto_atTop.mpr fun α ↦
    Filter.eventually_atTop.mpr ⟨(α, Classical.arbitrary B), fun _ hp ↦ hp.1⟩

private lemma tendsto_snd_atTop {A B : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] :
    Tendsto (Prod.snd : A × B → B) atTop atTop :=
  tendsto_atTop.mpr fun β ↦
    Filter.eventually_atTop.mpr ⟨(Classical.arbitrary A, β), fun _ hp ↦ hp.2⟩

/-! ### Order `limsup` Characterization in Dedekind Complete Riesz Spaces -/

/-- An element `l : E` is the order limit superior (`limsup`) of a net `u : A → E` in a preordered
space if there exists a family `s : A → E` of tail least upper bounds `IsLUB (u '' Set.Ici α) (s α)`
whose range has greatest lower bound `l`. -/
def IsOrderLimsup {A : Type u} [Preorder A] {E : Type w} [Preorder E] (u : A → E) (l : E) : Prop :=
  ∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l

lemma isOrderLimsup_def {A : Type u} [Preorder A] {E : Type w} [Preorder E] (u : A → E) (l : E) :
    IsOrderLimsup u l =
      (∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isOrderLimsup_iff {A : Type u} [Preorder A] {E : Type w} [Preorder E] {u : A → E} {l : E} :
    IsOrderLimsup u l ↔
      ∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- For any net `x : A → E` in a Dedekind complete Riesz space `E`, rough convergence with respect
to very strong order convergence holds if and only if the order `limsup` of `fun α ↦ |x α - a|` is
at most `r`. -/
theorem roughConverges_veryStrongOrder_iff_isOrderLimsup
    {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [VectorLattice.IsDedekindComplete E] {A : Type u} [Preorder A] [Nonempty A]
    {x : A → E} (r a : E) :
    (∃ y : A → E, VectorLattice.VeryStrongOrderTendsto y 0 ∧ ∀ α : A, |x α - a| ≤ y α + r) ↔
      ∃ l : E, IsOrderLimsup (fun α : A ↦ |x α - a|) l ∧ l ≤ r := by
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun ⟨l, hlim, hlr⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hyz⟩ := VectorLattice.veryStrongOrderTendsto_iff.mp hy
    have hub : ∀ α : A, z α + r ∈ upperBounds ((fun β : A ↦ |x β - a|) '' Set.Ici α) := by
      intro α; rintro _ ⟨β, hαβ, rfl⟩
      have hyβ : y β ≤ z α := (le_abs_self (y β)).trans
        ((by simpa only [sub_zero] using hyz β : |y β| ≤ z β).trans (hz.antitone hαβ))
      exact (hxy β).trans (add_le_add_left hyβ r)
    have htail : ∀ α : A, ∃ t : E, IsLUB ((fun β : A ↦ |x β - a|) '' Set.Ici α) t := fun α ↦
      VectorLattice.IsDedekindComplete.exists_isLUB ⟨|x α - a|, α, Set.self_mem_Ici, rfl⟩
        ⟨z α + r, hub α⟩
    choose s hs using htail
    obtain ⟨l, hl⟩ := VectorLattice.IsDedekindComplete.exists_isGLB (Set.range_nonempty s)
      ⟨0, by
        rintro _ ⟨α, rfl⟩; exact (abs_nonneg (x α - a)).trans ((hs α).1 ⟨α, Set.self_mem_Ici, rfl⟩)⟩
    refine ⟨l, isOrderLimsup_iff.mpr ⟨s, hs, hl⟩, sub_nonpos.mp (hz.isGLB.2 ?_)⟩
    rintro _ ⟨α, rfl⟩
    exact sub_le_iff_le_add.mpr ((hl.1 ⟨α, rfl⟩).trans ((hs α).2 (hub α)))
  · obtain ⟨s, hs, hl⟩ := isOrderLimsup_iff.mp hlim
    have htd : VectorLattice.TendstoDown (fun α ↦ (s α - r)⁺) 0 := by
      refine VectorLattice.tendstoDown_iff.mpr ⟨fun α₁ α₂ hα ↦ ?_, ?_, fun b hb ↦ ?_⟩
      · have hsub_s : s α₂ ≤ s α₁ :=
          (hs α₂).2 fun _ hw ↦ (hs α₁).1 (Set.image_mono (Set.Ici_subset_Ici.mpr hα) hw)
        exact sup_le_sup_right (sub_le_sub_right hsub_s r) 0
      · rintro _ ⟨α, rfl⟩; exact posPart_nonneg (s α - r)
      · refine add_le_iff_nonpos_left.mp (hl.2 ?_)
        rintro _ ⟨α, rfl⟩
        have hpos := sup_le (sub_le_sub_left hlr (s α)) (sub_nonneg.mpr (hl.1 ⟨α, rfl⟩))
        exact le_sub_iff_add_le.mp ((hb ⟨α, rfl⟩).trans hpos)
    refine ⟨fun α ↦ (s α - r)⁺, VectorLattice.VeryStrongOrderTendsto.of_tendstoDown htd, fun α ↦ ?_⟩
    exact sub_le_iff_le_add.mp ((sub_le_sub_right ((hs α).1 ⟨α, Set.self_mem_Ici, rfl⟩) r).trans
      (le_posPart (s α - r)))

/-- On the Dedekind complete Riesz space `ℝ`, the order `limsup` bound `limsup |x_n - a| ≤ r` does
not characterize `RoughConverges c r x a` for arbitrary net convergences `c` (such as discrete net
convergence, which is additive, full, and lattice), even for `r = 1 > 0`. -/
theorem roughConverges_not_iff_isOrderLimsup :
    ∃ (c : NetConvergence.{0} ℝ) (x : ℕ → ℝ),
      IsAdditiveConvergence c ∧ IsFullConvergence c ∧ IsLatticeConvergence c ∧
        (∃ l : ℝ, IsOrderLimsup (fun n : ℕ ↦ |x n - 0|) l ∧ l ≤ 1) ∧
        ¬ RoughConverges c 1 x 0 := by
  let c : NetConvergence.{0} ℝ := {
    Converges := fun {A _ _ _} u b ↦ ∃ α₀ : A, ∀ α : A, α₀ ≤ α → u α = b
    converges_const := fun {A _ _ _} b ↦ ⟨Classical.arbitrary A, fun _ _ ↦ rfl⟩
    converges_subnet := fun {A B _ _ _ _ _ _ _ _ φ _} ⟨α₀, hα₀⟩ hφ ↦
      let ⟨β₀, hβ₀⟩ := (isSubnet_iff.mp hφ).2 α₀
      ⟨β₀, fun β hβ ↦ ((isSubnet_iff.mp hφ).1 β).trans (hα₀ (φ β) (hβ₀ β hβ))⟩
    converges_of_tail := fun _ ⟨ξ₀, hξ₀⟩ ↦ ⟨ξ₀.1, fun α hα ↦ hξ₀ ⟨α, ξ₀.2.trans hα⟩ hα⟩ }
  let x : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hx_abs : (fun n : ℕ ↦ |x n - 0|) = x := funext fun n ↦ by
    rw [sub_zero, abs_of_pos (by dsimp [x]; positivity)]
  have hx_anti : Antitone x := fun m n hmn ↦ by dsimp [x]; gcongr
  refine ⟨c, x,
    ⟨fun ⟨α₀, hα⟩ ⟨β₀, hβ⟩ ↦ ⟨(α₀, β₀), fun p hp ↦ by simp [hα p.1 hp.1, hβ p.2 hp.2]⟩,
     fun ⟨α₀, hα⟩ ⟨β₀, hβ⟩ ↦ ⟨(α₀, β₀), fun p hp ↦ by simp [hα p.1 hp.1, hβ p.2 hp.2]⟩⟩,
    isFullConvergence_iff.mpr fun ⟨α₀, hα⟩ huv ↦
      ⟨α₀, fun α hα' ↦ le_antisymm ((huv α).2.trans_eq (hα α hα')) (huv α).1⟩,
    isLatticeConvergence_iff.mpr fun ⟨α₀, hα⟩ ↦ ⟨α₀, fun α hα' ↦ congrArg abs (hα α hα')⟩,
    ⟨1, ?_, le_rfl⟩, fun hrc ↦ ?_⟩
  · rw [hx_abs, isOrderLimsup_iff]
    refine ⟨x, fun n ↦ ⟨by rintro _ ⟨k, hnk, rfl⟩; exact hx_anti hnk,
      fun b hb ↦ hb ⟨n, Set.self_mem_Ici, rfl⟩⟩,
      ⟨by rintro _ ⟨n, rfl⟩; dsimp [x]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
       fun b hb ↦ ?_⟩⟩
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    linarith [hb ⟨n, rfl⟩]
  · obtain ⟨y, ⟨n₀, hn₀⟩, hxy⟩ := roughConverges_iff.mp hrc
    have hb := hxy n₀
    rw [congr_fun hx_abs n₀, hn₀ n₀ le_rfl, zero_add] at hb
    linarith [show (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) by positivity]

/-! ### Rough `c`-Limit Sets, Monotonicity, Diameter Bound `2 • r`, and Sharpness -/

section BasicLimitSet

variable {E : Type w} [AddCommGroup E] [Lattice E]

/-- The set `roughLimitSet c r x` of all rough `c`-limit points of a net `x : A → E` with roughness
degree `r : E`. -/
def roughLimitSet (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) : Set E :=
  {a : E | RoughConverges c r x a}

lemma roughLimitSet_def (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    roughLimitSet c r x = {a : E | RoughConverges c r x a} := by
  ext a; exact ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma mem_roughLimitSet_iff {c : NetConvergence.{u} E} {r : E}
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E} :
    a ∈ roughLimitSet c r x ↔ RoughConverges c r x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- If `y` is a subnet of `x`, then `roughLimitSet c r x ⊆ roughLimitSet c r y`. -/
theorem roughLimitSet_subset_of_isSubnet (c : NetConvergence.{u} E) (r : E)
    {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {φ : B → A} (hφ : IsSubnet y x φ) :
    roughLimitSet c r x ⊆ roughLimitSet c r y := by
  intro a ha
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨z, hz, hxz⟩ := ha; obtain ⟨hyx, hcof⟩ := isSubnet_iff.mp hφ
  refine ⟨fun β ↦ z (φ β), c.converges_subnet hz (isSubnet_iff.mpr ⟨fun _ ↦ rfl, hcof⟩), fun β ↦ ?_⟩
  rw [hyx β]; exact hxz (φ β)

end BasicLimitSet

section OrderedGroup

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- If a sequence `x : ℕ → E` admits a rough limit point `a : E` with respect to monotonically
decreasing convergence `VectorLattice.TendstoDown y 0`, then `Set.range x` is order bounded. -/
theorem isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty {r : E} {x : ℕ → E}
    (hne : ∃ (a : E) (y : ℕ → E),
      VectorLattice.TendstoDown y 0 ∧ ∀ n : ℕ, |x n - a| ≤ y n + r) :
    VectorLattice.IsOrderBoundedSet (Set.range x) := by
  obtain ⟨a, y, hy, hbound⟩ := hne
  have hall : ∀ n : ℕ, |x n| ≤ (y 0 + r) + |a| := fun n ↦ by
    calc |x n| = |(x n - a) + a| := by rw [sub_add_cancel]
      _ ≤ |x n - a| + |a| := abs_add_le _ _
      _ ≤ (y n + r) + |a| := add_le_add_left (hbound n) |a|
      _ ≤ (y 0 + r) + |a| := add_le_add_left (add_le_add_left (hy.antitone (Nat.zero_le n)) r) |a|
  refine VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mpr
    ⟨(y 0 + r) + |a|, (abs_nonneg (x 0)).trans (hall 0), ?_⟩
  rintro _ ⟨n, rfl⟩; exact hall n

section DirectedNet

variable {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]

/-- Monotonicity of the rough `c`-limit set in the roughness degree: if `r₁ ≤ r₂`, then
`roughLimitSet c r₁ x ⊆ roughLimitSet c r₂ x`. -/
theorem roughLimitSet_mono (c : NetConvergence.{u} E) {r₁ r₂ : E} (hr : r₁ ≤ r₂) (x : A → E) :
    roughLimitSet c r₁ x ⊆ roughLimitSet c r₂ x := by
  intro a ha; rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨y, hy, hxy⟩ := ha; exact ⟨y, hy, fun α ↦ (hxy α).trans (add_le_add_right hr (y α))⟩

/-- When `c` is an additive convergence and the positive cone `{z : E | 0 ≤ z}` is `c`-closed,
every pair `a, b ∈ roughLimitSet c r x` satisfies `|a - b| ≤ 2 • r`. -/
theorem roughLimitSet_abs_sub_le {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (r : E) {x : A → E} {a b : E}
    (ha : a ∈ roughLimitSet c r x) (hb : b ∈ roughLimitSet c r x) :
    |a - b| ≤ 2 • r := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha hb
  obtain ⟨u, hu, hxu⟩ := ha; obtain ⟨v, hv, hxv⟩ := hb
  have hsum : c.Converges (fun α : A ↦ u α + v α) 0 := by simpa using hadd.add_converges_same hu hv
  have hnonneg : ∀ α : A, 0 ≤ (u α + v α) - (|a - b| - 2 • r) := fun α ↦ by
    rw [sub_nonneg, sub_le_iff_le_add]
    calc |a - b| = |(a - x α) + (x α - b)| := by abel_nf
      _ ≤ |a - x α| + |x α - b| := abs_add_le _ _
      _ = |x α - a| + |x α - b| := by rw [abs_sub_comm]
      _ ≤ (u α + r) + (v α + r) := add_le_add (hxu α) (hxv α)
      _ = (u α + v α) + 2 • r := by rw [two_nsmul]; ac_rfl
  have hmem : 0 ≤ 0 - (|a - b| - 2 • r) := isCClosed_iff.mp hcone _ _ hnonneg
    (hadd.sub_converges_same hsum (c.converges_const (|a - b| - 2 • r)))
  rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem

/-- When `r = 0` under an additive convergence `c` with `c`-closed positive cone,
`roughLimitSet c 0 x` is empty or a singleton (`Subsingleton`). -/
theorem roughLimitSet_zero_subsingleton {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (x : A → E) :
    (roughLimitSet c 0 x).Subsingleton := fun a ha b hb ↦ by
  have hle := roughLimitSet_abs_sub_le hadd hcone 0 ha hb
  rw [nsmul_zero] at hle
  exact sub_eq_zero.mp
    (le_antisymm ((le_abs_self _).trans hle) (neg_nonpos.mp ((neg_le_abs _).trans hle)))

/-- Whenever `{|a - b| : a, b ∈ roughLimitSet c r x}` admits a least upper bound `w` under an
additive convergence `c` with `c`-closed positive cone, `w ≤ 2 • r`. -/
theorem roughLimitSet_sSup_le {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (r : E) (x : A → E) {w : E}
    (hw : IsLUB {d : E | ∃ a ∈ roughLimitSet c r x, ∃ b ∈ roughLimitSet c r x, d = |a - b|} w) :
    w ≤ 2 • r :=
  hw.2 fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ roughLimitSet_abs_sub_le hadd hcone r ha hb

/-- For an additive lattice convergence `c` with `c`-closed positive cone, the rough `c`-limit set
of any net `z : A → E` `c`-converging to `z₀` equals the order ball `{w : E | |w - z₀| ≤ r}`. -/
theorem roughLimitSet_eq_orderBall_of_converges {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hlat : IsLatticeConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) (r : E) {z : A → E} {z₀ : E} (hz : c.Converges z z₀) :
    roughLimitSet c r z = {w : E | |w - z₀| ≤ r} := by
  have hsub0 : c.Converges (fun α : A ↦ z α - z₀) 0 := by
    simpa using hadd.sub_converges_same hz (c.converges_const z₀)
  have habs0 : c.Converges (fun α : A ↦ |z α - z₀|) 0 := by
    simpa using isLatticeConvergence_iff.mp hlat hsub0
  ext w; rw [mem_roughLimitSet_iff, roughConverges_iff]
  change (∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |z α - w| ≤ y α + r) ↔ |w - z₀| ≤ r
  refine ⟨fun ⟨y, hy, hzw⟩ ↦ ?_, fun hw ↦ ⟨fun α ↦ |z α - z₀|, habs0, fun α ↦ ?_⟩⟩
  · have hsum : c.Converges (fun α : A ↦ y α + |z α - z₀|) 0 := by
      simpa using hadd.add_converges_same hy habs0
    have hnonneg : ∀ α : A, 0 ≤ (y α + |z α - z₀|) - (|w - z₀| - r) := fun α ↦ by
      rw [sub_nonneg, sub_le_iff_le_add]
      calc |w - z₀| = |(w - z α) + (z α - z₀)| := by abel_nf
        _ ≤ |w - z α| + |z α - z₀| := abs_add_le _ _
        _ = |z α - w| + |z α - z₀| := by rw [abs_sub_comm]
        _ ≤ (y α + r) + |z α - z₀| := add_le_add_left (hzw α) _
        _ = (y α + |z α - z₀|) + r := by ac_rfl
    have hmem : 0 ≤ 0 - (|w - z₀| - r) := isCClosed_iff.mp hcone _ _ hnonneg
      (hadd.sub_converges_same hsum (c.converges_const (|w - z₀| - r)))
    rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem
  · calc |z α - w| = |(z α - z₀) + (z₀ - w)| := by abel_nf
      _ ≤ |z α - z₀| + |z₀ - w| := abs_add_le _ _
      _ = |z α - z₀| + |w - z₀| := by rw [abs_sub_comm z₀ w]
      _ ≤ |z α - z₀| + r := add_le_add_right hw _

variable (A) in
/-- For an additive convergence `c` with `c`-closed positive cone, the rough `c`-limit set of a
constant net `fun _ : A ↦ z` equals the order ball `{w : E | |w - z| ≤ r}` without requiring
`IsLatticeConvergence c`. -/
theorem roughLimitSet_const_eq {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) (r z : E) :
    roughLimitSet c r (fun _ : A ↦ z) = {w : E | |w - z| ≤ r} := by
  ext w; rw [mem_roughLimitSet_iff, roughConverges_iff]
  change (∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |z - w| ≤ y α + r) ↔ |w - z| ≤ r
  refine ⟨fun ⟨y, hy, hzy⟩ ↦ ?_, fun hw ↦
    ⟨fun _ ↦ 0, c.converges_const 0, fun _ ↦ by rw [abs_sub_comm, zero_add]; exact hw⟩⟩
  have hnonneg : ∀ α : A, 0 ≤ y α - (|w - z| - r) := fun α ↦ by
    rw [sub_nonneg, sub_le_iff_le_add, abs_sub_comm]; exact hzy α
  have hmem : 0 ≤ 0 - (|w - z| - r) := isCClosed_iff.mp hcone _ _ hnonneg
    (hadd.sub_converges_same hy (c.converges_const (|w - z| - r)))
  rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem

variable (A) in
/-- Sharpness of the `2 • r` diameter bound: on any constant net `fun _ : A ↦ z` with `0 ≤ r`
under an additive convergence `c` with `c`-closed positive cone, `z + r` and `z - r` belong to
`roughLimitSet c r (fun _ : A ↦ z)`, satisfy `|(z + r) - (z - r)| = 2 • r`, and `2 • r` is the
least upper bound of all pairwise moduli `{|a - b| : a, b ∈ roughLimitSet c r (fun _ : A ↦ z)}`. -/
theorem roughLimitSet_bound_sharp {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) {r : E} (hr : 0 ≤ r) (z : E) :
    (z + r ∈ roughLimitSet c r (fun _ : A ↦ z)) ∧
      (z - r ∈ roughLimitSet c r (fun _ : A ↦ z)) ∧
      |(z + r) - (z - r)| = 2 • r ∧
      IsLUB {d : E | ∃ a ∈ roughLimitSet c r (fun _ : A ↦ z),
        ∃ b ∈ roughLimitSet c r (fun _ : A ↦ z), d = |a - b|} (2 • r) := by
  have hzr_pos : z + r ∈ roughLimitSet c r (fun _ : A ↦ z) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    exact ⟨fun _ ↦ 0, c.converges_const 0,
      fun _ ↦ by rw [show z - (z + r) = -r by abel, abs_neg, abs_of_nonneg hr, zero_add]⟩
  have hzr_neg : z - r ∈ roughLimitSet c r (fun _ : A ↦ z) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    exact ⟨fun _ ↦ 0, c.converges_const 0,
      fun _ ↦ by rw [show z - (z - r) = r by abel, abs_of_nonneg hr, zero_add]⟩
  have hdist : |(z + r) - (z - r)| = 2 • r := by
    rw [show (z + r) - (z - r) = 2 • r by rw [two_nsmul]; abel, abs_of_nonneg (nsmul_nonneg hr 2)]
  exact ⟨hzr_pos, hzr_neg, hdist,
    ⟨fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ roughLimitSet_abs_sub_le hadd hcone r ha hb,
      fun u hu ↦ hu ⟨z + r, hzr_pos, z - r, hzr_neg, hdist.symm⟩⟩⟩

/-- If a net `x : A → E` has order-bounded range in a Dedekind complete Riesz space `E`, then
there exists `0 ≤ r` such that `roughLimitSet c r x` is nonempty for every net convergence `c` on
`E`. -/
theorem exists_roughLimitSet_nonempty_of_isOrderBoundedSet [VectorLattice.IsDedekindComplete E]
    {x : A → E} (hbdd : VectorLattice.IsOrderBoundedSet (Set.range x)) :
    ∃ r : E, 0 ≤ r ∧ ∀ c : NetConvergence.{u} E, (roughLimitSet c r x).Nonempty := by
  obtain ⟨M, _, hM⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  obtain ⟨r, hrLUB⟩ := VectorLattice.IsDedekindComplete.exists_isLUB
    (Set.range_nonempty (fun α : A ↦ |x α|))
    ⟨M, by rintro _ ⟨α, rfl⟩; exact hM (x α) ⟨α, rfl⟩⟩
  let α₀ : A := Classical.arbitrary A
  refine ⟨r, (abs_nonneg (x α₀)).trans (hrLUB.1 ⟨α₀, rfl⟩), fun c ↦ ⟨0, ?_⟩⟩
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨fun _ ↦ 0, c.converges_const 0, fun α ↦ by rw [sub_zero, zero_add]; exact hrLUB.1 ⟨α, rfl⟩⟩

/-- If `∀ z ∈ B, |z| ≤ e` and `2 • e ≤ r`, then every net `x : A → E` taking values in `B`
satisfies `B ⊆ roughLimitSet c r x`. -/
theorem subset_roughLimitSet_of_abs_le (c : NetConvergence.{u} E) {B : Set E} {e r : E}
    (hB : ∀ z ∈ B, |z| ≤ e) (hr : 2 • e ≤ r) {x : A → E} (hx : ∀ α : A, x α ∈ B) :
    B ⊆ roughLimitSet c r x := by
  intro z hz; rw [mem_roughLimitSet_iff, roughConverges_iff]
  refine ⟨fun _ ↦ 0, c.converges_const 0, fun α ↦ ?_⟩
  rw [zero_add]
  calc |x α - z| = |x α + (-z)| := by rw [sub_eq_add_neg]
    _ ≤ |x α| + |-z| := abs_add_le _ _
    _ = |x α| + |z| := by rw [abs_neg]
    _ ≤ e + e := add_le_add (hB (x α) (hx α)) (hB z hz)
    _ ≤ r := (two_nsmul e).symm.trans_le hr

/-- If `x : A → E` order-converges to `a` in the sense of `Order.OrderConverges`, then
`a ∈ roughLimitSet (NetConvergence.ofOrder E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_orderConverges {x : A → E} {a : E}
    (hx : Order.OrderConverges x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrder.{u} E) r x := by
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  refine ⟨fun α ↦ |x α - a|, ?_, fun _ ↦ le_add_of_nonneg_right hr⟩
  rw [NetConvergence.ofOrder_converges_iff, Order.orderConverges_iff]
  rcases Order.orderConverges_iff.mp hx with ⟨M, N, ⟨m₀, hm₀⟩, hMdir, hMLUB, ⟨n₀, hn₀⟩,
    hNdir, hNGLB, hconv⟩
  refine ⟨{0}, {d : E | ∃ m ∈ M, ∃ n ∈ N, d = n - m}, Set.singleton_nonempty 0,
    fun _ h₁ _ h₂ ↦ ⟨0, Set.mem_singleton 0, h₁.le, h₂.le⟩, isLUB_singleton,
    ⟨n₀ - m₀, m₀, hm₀, n₀, hn₀, rfl⟩, ?_, ⟨?_, fun b hb ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
  · rintro _ ⟨m₁, hm₁, n₁, hn₁, rfl⟩ _ ⟨m₂, hm₂, n₂, hn₂, rfl⟩
    obtain ⟨m, hm, hm₁m, hm₂m⟩ := hMdir m₁ hm₁ m₂ hm₂
    obtain ⟨n, hn, hnn₁, hnn₂⟩ := hNdir n₁ hn₁ n₂ hn₂
    exact ⟨n - m, ⟨m, hm, n, hn, rfl⟩, sub_le_sub hnn₁ hm₁m, sub_le_sub hnn₂ hm₂m⟩
  · rintro _ ⟨m, hm, n, hn, rfl⟩; exact sub_nonneg.mpr ((hMLUB.1 hm).trans (hNGLB.1 hn))
  · have ha_upper : ∀ n ∈ N, a + b ≤ n := fun n hn ↦
      le_sub_iff_add_le.mp (hMLUB.2 fun m hm ↦ le_sub_iff_add_le.mpr
        (by simpa only [add_comm] using le_sub_iff_add_le.mp (hb ⟨m, hm, n, hn, rfl⟩)))
    exact le_of_add_le_add_left (a := a) (by simpa only [add_zero] using hNGLB.2 ha_upper)
  · rw [Set.mem_singleton_iff] at hu; subst hu
    rcases hv with ⟨m, hm, n, hn, rfl⟩
    obtain ⟨α₀, hα₀⟩ := hconv m hm n hn
    refine ⟨α₀, fun α hα ↦ ⟨abs_nonneg _, ?_⟩⟩
    obtain ⟨hmα, hαn⟩ := hα₀ α hα
    exact sup_le (sub_le_sub hαn (hMLUB.1 hm))
      (by rw [neg_sub]; exact sub_le_sub (hNGLB.1 hn) hmα)

/-- If `x : A → E` order-converges to `a` in the sense of `VectorLattice.OrderTendsto`, then
`a ∈ roughLimitSet (NetConvergence.ofOrderTendsto E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_orderTendsto {x : A → E} {a : E}
    (hx : VectorLattice.OrderTendsto x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x := by
  have hsub : VectorLattice.OrderTendsto (fun α : A ↦ x α - a) 0 := by
    simpa using hx.sub (VectorLattice.orderTendsto_const a)
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨fun α ↦ |x α - a|,
    NetConvergence.ofOrderTendsto_converges_iff.mpr (by simpa using hsub.abs),
    fun _ ↦ le_add_of_nonneg_right hr⟩

/-- If `x : A → E` very strongly order-converges to `a` (`VectorLattice.VeryStrongOrderTendsto`),
then `a ∈ roughLimitSet (NetConvergence.ofOrderTendsto E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_veryStrongOrderTendsto {x : A → E} {a : E}
    (hx : VectorLattice.VeryStrongOrderTendsto x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x :=
  mem_roughLimitSet_of_orderTendsto hx.orderTendsto hr

/-- Under an additive convergence `c`, if `|x α - w α| →^c 0`, then
`roughLimitSet c r x = roughLimitSet c r w`. -/
theorem roughLimitSet_eq_of_abs_sub_converges {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (r : E) {x w : A → E}
    (hxw : c.Converges (fun α : A ↦ |x α - w α|) 0) :
    roughLimitSet c r x = roughLimitSet c r w := by
  have hsub : ∀ u v : A → E, c.Converges (fun α : A ↦ |u α - v α|) 0 →
      roughLimitSet c r u ⊆ roughLimitSet c r v := fun u v huv a ha ↦ by
    rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
    obtain ⟨y, hy, huy⟩ := ha
    have huv' : c.Converges (fun α : A ↦ |v α - u α|) 0 := by simpa only [abs_sub_comm] using huv
    have hsum : c.Converges (fun α : A ↦ |v α - u α| + y α) 0 := by
      simpa using hadd.add_converges_same huv' hy
    refine ⟨fun α : A ↦ |v α - u α| + y α, hsum, fun α ↦ ?_⟩
    calc |v α - a| = |(v α - u α) + (u α - a)| := by rw [sub_add_sub_cancel]
      _ ≤ |v α - u α| + |u α - a| := abs_add_le _ _
      _ ≤ |v α - u α| + (y α + r) := add_le_add_right (huy α) _
      _ = (|v α - u α| + y α) + r := by ac_rfl
  exact Set.Subset.antisymm (hsub x w hxw) (hsub w x (by simpa only [abs_sub_comm] using hxw))

end DirectedNet

/-- For every order-bounded subset `B` of a Riesz space `E`, there exists `0 ≤ e` such that
whenever `2 • e ≤ r`, every net `x : A → E` in `B` satisfies `B ⊆ roughLimitSet c r x` for every
net convergence `c` on `E`. -/
theorem exists_subset_roughLimitSet_of_isOrderBoundedSet {B : Set E}
    (hB : VectorLattice.IsOrderBoundedSet B) :
    ∃ e : E, 0 ≤ e ∧ ∀ {r : E}, 2 • e ≤ r → ∀ (c : NetConvergence.{u} E)
      {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E},
      (∀ α : A, x α ∈ B) → B ⊆ roughLimitSet c r x := by
  obtain ⟨e, he0, he⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hB
  exact ⟨e, he0, fun hr c _ _ _ _ _ hx ↦ subset_roughLimitSet_of_abs_le c he hr hx⟩

/-- When `r = 0` under an additive convergence `c` with `c`-closed positive cone, `0c`-limits are
unique (`HasUniqueRoughLimits c 0`). -/
theorem hasUniqueRoughLimits_zero {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) :
    HasUniqueRoughLimits c 0 :=
  hasUniqueRoughLimits_iff.mpr fun x _ _ ha hb ↦
    roughLimitSet_zero_subsingleton hadd hcone x (mem_roughLimitSet_iff.mpr ha)
      (mem_roughLimitSet_iff.mpr hb)

end OrderedGroup

/-- Without assuming that the positive cone `{z : ℝ | 0 ≤ z}` is `c`-closed, the `2 • r` upper
bound on `roughLimitSet` can fail even for a linear additive convergence `c` on `ℝ`: for the
indiscrete convergence and `r = 0`, both `0` and `1` lie in `roughLimitSet c 0 (fun _ : ℕ ↦ 0)`
while `2 • 0 < |0 - 1|`. -/
theorem roughLimitSet_bound_fails_without_closed_cone :
    ∃ c : NetConvergence.{0} ℝ,
      IsLinearConvergence c ∧ IsAdditiveConvergence c ∧ ¬ IsCClosed c {z : ℝ | 0 ≤ z} ∧
        (0 : ℝ) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ)) ∧
        (1 : ℝ) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ)) ∧
        2 • (0 : ℝ) < |(0 : ℝ) - 1| := by
  let c : NetConvergence.{0} ℝ := ⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ trivial⟩
  have hlin : IsLinearConvergence c := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  refine ⟨c, hlin, hlin.isAdditiveConvergence, ?_, ?_, ?_, by norm_num⟩
  · intro hclosed
    have hmem : (-1 : ℝ) ∈ {z : ℝ | 0 ≤ z} :=
      isCClosed_iff.mp hclosed (fun _ : ℕ ↦ (0 : ℝ)) (-1) (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) trivial
    change (0 : ℝ) ≤ -1 at hmem; linarith
  · rw [mem_roughLimitSet_iff, roughConverges_iff]; exact ⟨fun _ ↦ 0, trivial, fun _ ↦ by norm_num⟩
  · rw [mem_roughLimitSet_iff, roughConverges_iff]; exact ⟨fun _ ↦ 1, trivial, fun _ ↦ by norm_num⟩

/-! ### Closedness: Co-Countable Pointwise Counterexample and Locally Solid Repair -/

private def coCountableConvergence : NetConvergence.{0} (ℝ → ℝ) where
  Converges u a := ∃ S : Set ℝ, S.Countable ∧ ∀ t : ℝ, t ∉ S →
    Tendsto (fun α ↦ u α t) atTop (𝓝 (a t))
  converges_const _ := ⟨∅, Set.countable_empty, fun _ _ ↦ tendsto_const_nhds⟩
  converges_subnet {A B _ _ _ _ _ _ u v φ a} hu hφ := by
    obtain ⟨S, hScnt, hS⟩ := hu; obtain ⟨hvu, hcof⟩ := isSubnet_iff.mp hφ
    refine ⟨S, hScnt, fun t ht ↦ ?_⟩
    rw [show (fun β : B ↦ v β t) = (fun α : A ↦ u α t) ∘ φ from funext fun β ↦ congr_fun (hvu β) t]
    exact (hS t ht).comp (tendsto_atTop.mpr fun α ↦
      let ⟨β₀, hβ₀⟩ := hcof α; Filter.eventually_atTop.mpr ⟨β₀, hβ₀⟩)
  converges_of_tail {A _ _ _ u a} α₀ htail := by
    obtain ⟨S, hScnt, hS⟩ := htail
    exact ⟨S, hScnt, fun t ht ↦ NetConvergence.ofTopologicalSpace_converges_iff.mp <|
      (NetConvergence.ofTopologicalSpace.{0} ℝ).converges_of_tail α₀
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr (hS t ht))⟩

private lemma isLinearConvergence_coCountableConvergence :
    IsLinearConvergence coCountableConvergence where
  add_converges hx hy := by
    obtain ⟨Sx, hSx_cnt, hSx⟩ := hx; obtain ⟨Sy, hSy_cnt, hSy⟩ := hy
    exact ⟨Sx ∪ Sy, hSx_cnt.union hSy_cnt, fun t ht ↦
      ((hSx t fun h ↦ ht (Or.inl h)).comp tendsto_fst_atTop).add
        ((hSy t fun h ↦ ht (Or.inr h)).comp tendsto_snd_atTop)⟩
  smul_converges hs hx := by
    obtain ⟨Sx, hSx_cnt, hSx⟩ := hx
    exact ⟨Sx, hSx_cnt, fun t ht ↦
      (hs.comp tendsto_fst_atTop).smul ((hSx t ht).comp tendsto_snd_atTop)⟩

/-- On the Riesz space `ℝ → ℝ`, there exists a linear, full, lattice net convergence `c` (namely
co-countable pointwise convergence) for which `roughLimitSet c 0 (fun _ : ℕ ↦ 0)` is not
`c`-closed. -/
theorem not_isCClosed_roughLimitSet_of_linear_lattice :
    ∃ c : NetConvergence.{0} (ℝ → ℝ),
      IsLinearConvergence c ∧ IsLatticeConvergence c ∧ IsFullConvergence c ∧
        ¬ IsCClosed c (roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ → ℝ))) := by
  classical
  refine ⟨coCountableConvergence, isLinearConvergence_coCountableConvergence, ?_, ?_, ?_⟩
  · rw [isLatticeConvergence_iff]
    intro A _ _ _ x a ⟨S, hScnt, hS⟩; exact ⟨S, hScnt, fun t ht ↦ (hS t ht).abs⟩
  · rw [isFullConvergence_iff]
    intro A _ _ _ x y ⟨S, hScnt, hS⟩ hy
    exact ⟨S, hScnt, fun t ht ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hS t ht) (fun α ↦ (hy α).1 t) (fun α ↦ (hy α).2 t)⟩
  · intro hclosed
    let B := {F : Set ℝ // F.Countable}
    let _ : Nonempty B := ⟨⟨∅, Set.countable_empty⟩⟩
    let _ : IsDirectedOrder B := ⟨fun F₁ F₂ ↦
      ⟨⟨F₁.1 ∪ F₂.1, F₁.2.union F₂.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
    let z : B → ℝ → ℝ := fun F t ↦ if t ∈ F.1 then 1 else 0
    have hz_mem : ∀ F : B, z F ∈ roughLimitSet coCountableConvergence 0
        (fun _ : ℕ ↦ (0 : ℝ → ℝ)) := fun F ↦ by
      rw [mem_roughLimitSet_iff, roughConverges_iff]
      refine ⟨fun _ ↦ z F, ⟨F.1, F.2, fun t ht ↦ ?_⟩, fun _ t ↦ ?_⟩
      · simp only [z, ht, ↓reduceIte, Pi.zero_apply]; exact tendsto_const_nhds
      · dsimp only [z, Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.abs_apply]
        split_ifs <;> norm_num
    have hz_conv : coCountableConvergence.Converges z (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine ⟨∅, Set.countable_empty, fun t _ ↦ tendsto_const_nhds.congr' ?_⟩
      refine Filter.eventually_atTop.mpr ⟨⟨{t}, Set.countable_singleton t⟩, fun F hF ↦ ?_⟩
      have htF : t ∈ F.1 := hF (Set.mem_singleton t)
      simp only [z, htF, ↓reduceIte]
    have hone_mem := isCClosed_iff.mp hclosed z (fun _ ↦ 1) hz_mem hz_conv
    rw [mem_roughLimitSet_iff, roughConverges_iff] at hone_mem
    obtain ⟨y, ⟨S, hScnt, hS⟩, hy_le⟩ := hone_mem
    have hex_outside : ∃ t₀ : ℝ, t₀ ∉ S := by
      by_contra hall; push Not at hall
      exact Cardinal.not_countable_real (Set.eq_univ_of_forall hall ▸ hScnt)
    obtain ⟨t₀, ht₀⟩ := hex_outside
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ y n t₀ := fun n ↦ by
      have h := hy_le n t₀
      dsimp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.abs_apply] at h
      linarith [abs_of_neg (by norm_num : (0 : ℝ) - 1 < 0)]
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' (hS t₀ ht₀) hge1
    norm_num at h10

/-- In any locally solid topological vector lattice `E`, the rough limit set
`roughLimitSet (NetConvergence.ofTopologicalSpace E) r x` is topologically closed. -/
theorem isClosed_roughLimitSet_locallySolid {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsClosed (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  rw [Set.mem_compl_iff, mem_roughLimitSet_iff, roughConverges_iff] at ha; push Not at ha
  let u : A → E := fun α ↦ (|x α - a| - r)⁺
  have hnot_tendsto : ¬ Tendsto u atTop (𝓝 0) := fun hu ↦
    let ⟨α, hα⟩ := ha u (NetConvergence.ofTopologicalSpace_converges_iff.mpr hu)
    hα (sub_le_iff_le_add.mp (le_posPart (|x α - a| - r)))
  have hexU : ∃ U ∈ 𝓝 (0 : E), ∀ α₀ : A, ∃ α : A, α₀ ≤ α ∧ u α ∉ U := by
    by_contra hall; push Not at hall
    exact hnot_tendsto (Filter.tendsto_def.mpr fun U hU ↦ Filter.eventually_atTop.mpr (hall U hU))
  obtain ⟨U, hU, hU_cofinal⟩ := hexU
  obtain ⟨V, hV, hVs, hVU⟩ := IsLocallySolid.exists_isSolid_nhds_zero hU
  obtain ⟨W₀, hW₀, hW₀_add⟩ := exists_nhds_zero_half hV
  obtain ⟨W, hW, hWs, hWW₀⟩ := IsLocallySolid.exists_isSolid_nhds_zero hW₀
  have hnhds : {z : E | a - z ∈ W} ∈ 𝓝 a :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset hnhds fun z hz ↦ ?_
  rw [Set.mem_compl_iff, mem_roughLimitSet_iff, roughConverges_iff]
  rintro ⟨w, hw, hxw⟩
  rw [NetConvergence.ofTopologicalSpace_converges_iff] at hw
  obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp (hw.eventually_mem hW)
  obtain ⟨α, hα_ge, hα_notU⟩ := hU_cofinal α₀
  apply hα_notU
  have h1 : u α ≤ |w α| + |a - z| := by
    have hsub_le : |x α - a| - r ≤ |w α| + |a - z| := by
      rw [sub_le_iff_le_add]
      calc |x α - a| = |(x α - z) + (z - a)| := by rw [sub_add_sub_cancel]
        _ ≤ |x α - z| + |z - a| := abs_add_le _ _
        _ ≤ (w α + r) + |a - z| := by rw [abs_sub_comm z a]; exact add_le_add_left (hxw α) _
        _ ≤ (|w α| + r) + |a - z| := add_le_add_left (add_le_add_left (le_abs_self _) r) _
        _ = (|w α| + |a - z|) + r := by ac_rfl
    exact sup_le hsub_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have habs_w : |w α| ∈ W₀ := hWW₀ (hWs (hα₀ α hα_ge) (by rw [abs_abs]))
  have habs_az : |a - z| ∈ W₀ := hWW₀ (hWs hz (by rw [abs_abs]))
  refine hVU (hVs (hW₀_add _ habs_w _ habs_az) ?_)
  rw [abs_of_nonneg (posPart_nonneg (|x α - a| - r)),
    abs_of_nonneg (add_nonneg (abs_nonneg (w α)) (abs_nonneg (a - z)))]
  exact h1

/-- In any locally solid topological vector lattice `E`, the rough limit set is `c`-closed with
respect to `NetConvergence.ofTopologicalSpace E`. -/
theorem isCClosed_roughLimitSet_locallySolid {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsCClosed (NetConvergence.ofTopologicalSpace.{u} E)
      (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) := by
  rw [isCClosed_iff]; intro B _ _ _ z a hz hza
  exact (isClosed_roughLimitSet_locallySolid r x).mem_of_tendsto
    (NetConvergence.ofTopologicalSpace_converges_iff.mp hza) (Filter.Eventually.of_forall hz)

/-! ### Convexity, Linear Operators, and Counterexample Without Linearity -/

section RealRiesz

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]

/-- Under a linear convergence `c` on a Riesz space `E`, if `w₁ ∈ roughLimitSet c r₁ x`,
`w₂ ∈ roughLimitSet c r₂ x`, and `0 ≤ γ ≤ 1`, then
`γ • w₁ + (1 - γ) • w₂ ∈ roughLimitSet c (γ • r₁ + (1 - γ) • r₂) x`. -/
theorem roughLimitSet_convex_comb [PosSMulMono ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) {r₁ r₂ : E} {x : A → E} {w₁ w₂ : E}
    (hw₁ : w₁ ∈ roughLimitSet c r₁ x) (hw₂ : w₂ ∈ roughLimitSet c r₂ x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ • w₁ + (1 - γ) • w₂ ∈ roughLimitSet c (γ • r₁ + (1 - γ) • r₂) x := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at hw₁ hw₂ ⊢
  obtain ⟨u, hu, hxu⟩ := hw₁; obtain ⟨v, hv, hxv⟩ := hw₂
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hu' : c.Converges (fun α : A ↦ γ • u α) 0 := by
    simpa using c.converges_subnet
      (hlin.smul_converges (t := fun _ : A ↦ γ) tendsto_const_nhds hu)
      (isSubnet_diag (fun p : A × A ↦ γ • u p.2))
  have hv' : c.Converges (fun α : A ↦ (1 - γ) • v α) 0 := by
    simpa using c.converges_subnet
      (hlin.smul_converges (t := fun _ : A ↦ 1 - γ) tendsto_const_nhds hv)
      (isSubnet_diag (fun p : A × A ↦ (1 - γ) • v p.2))
  have huv : c.Converges (fun α : A ↦ γ • u α + (1 - γ) • v α) 0 := by
    simpa using hlin.isAdditiveConvergence.add_converges_same hu' hv'
  refine ⟨fun α : A ↦ γ • u α + (1 - γ) • v α, huv, fun α ↦ ?_⟩
  have hdecomp : x α - (γ • w₁ + (1 - γ) • w₂) = γ • (x α - w₁) + (1 - γ) • (x α - w₂) := by
    nth_rw 1 [show x α = γ • x α + (1 - γ) • x α by rw [← add_smul, add_sub_cancel, one_smul]]
    rw [smul_sub, smul_sub]; abel
  calc |x α - (γ • w₁ + (1 - γ) • w₂)|
      = |γ • (x α - w₁) + (1 - γ) • (x α - w₂)| := by rw [hdecomp]
    _ ≤ |γ • (x α - w₁)| + |(1 - γ) • (x α - w₂)| := abs_add_le _ _
    _ = γ • |x α - w₁| + (1 - γ) • |x α - w₂| := by
          rw [VectorLattice.abs_smul, VectorLattice.abs_smul, abs_of_nonneg hγ0, abs_of_nonneg h1γ]
    _ ≤ γ • (u α + r₁) + (1 - γ) • (v α + r₂) :=
          add_le_add (smul_le_smul_of_nonneg_left (hxu α) hγ0)
            (smul_le_smul_of_nonneg_left (hxv α) h1γ)
    _ = (γ • u α + (1 - γ) • v α) + (γ • r₁ + (1 - γ) • r₂) := by rw [smul_add, smul_add]; ac_rfl

/-- Under a linear convergence `c` on a Riesz space `E`, `roughLimitSet c r x` is convex. -/
theorem roughLimitSet_convex [PosSMulMono ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (r : E) (x : A → E) :
    Convex ℝ (roughLimitSet c r x) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
  have hcomb := roughLimitSet_convex_comb hlin hw₁ hw₂ ha (by linarith)
  rwa [show a • r + (1 - a) • r = r by rw [← add_smul, add_sub_cancel, one_smul]] at hcomb

/-- Under a linear convergence `c` on a Riesz space `E`, if `|x α - w α| →^c 0`, then
`roughLimitSet c r x = roughLimitSet c r w`. -/
theorem roughLimitSet_eq_of_abs_sub_converges_of_linear {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (r : E) {x w : A → E}
    (hxw : c.Converges (fun α : A ↦ |x α - w α|) 0) :
    roughLimitSet c r x = roughLimitSet c r w :=
  roughLimitSet_eq_of_abs_sub_converges hlin.isAdditiveConvergence r hxw

end RealRiesz

/-- If `T : E →ₚ[ℝ] F` is a positive `(cE, cF)`-continuous linear operator between Riesz spaces and
`a ∈ roughLimitSet cE r x`, then `T a ∈ roughLimitSet cF (T r) (fun α ↦ T (x α))`. -/
theorem map_mem_roughLimitSet_of_positiveLinearMap
    {E : Type w} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    {cE : NetConvergence.{u} E} {cF : NetConvergence.{u} F}
    (T : E →ₚ[ℝ] F) (hT : IsCContinuous cE cF T) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} (ha : a ∈ roughLimitSet cE r x) :
    T a ∈ roughLimitSet cF (T r) (fun α : A ↦ T (x α)) := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨y, hy, hxy⟩ := ha
  have hTy : cF.Converges (fun α : A ↦ T (y α)) 0 := by
    have hmap := isCContinuous_iff.mp hT hy; rwa [map_zero] at hmap
  refine ⟨fun α : A ↦ T (y α), hTy, fun α ↦ ?_⟩
  have habs : |T (x α - a)| ≤ T |x α - a| :=
    sup_le (T.monotone (le_abs_self _)) ((map_neg T _).symm.trans_le (T.monotone (neg_le_abs _)))
  calc |T (x α) - T a| = |T (x α - a)| := by rw [← map_sub]
    _ ≤ T |x α - a| := habs
    _ ≤ T (y α + r) := T.monotone (hxy α)
    _ = T (y α) + T r := map_add T (y α) r

/-- Without linearity of `c`, `roughLimitSet c r x` need not be convex: on the Riesz space `ℝ × ℝ`,
there exists a net convergence `c` such that `(1, 0)` and `(0, 1)` belong to
`roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0))` while their midpoint `(1 / 2) • (1, 0) + (1 / 2) • (0, 1)`
does not. -/
theorem roughLimitSet_not_convex_without_linearity :
    ∃ c : NetConvergence.{0} (ℝ × ℝ),
      ((1 : ℝ), (0 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        ((0 : ℝ), (1 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) ∉
          roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        ¬ Convex ℝ (roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0))) := by
  let c : NetConvergence.{0} (ℝ × ℝ) := {
    Converges := fun {A _ _ _} u a ↦ ∃ α₀ : A, ∀ α : A, α₀ ≤ α →
      u α - a = (0, 0) ∨ u α - a = (1, 0) ∨ u α - a = (0, 1)
    converges_const := fun {A _ _ _} a ↦ ⟨Classical.arbitrary A, fun _ _ ↦ Or.inl (sub_self a)⟩
    converges_subnet := fun {A B _ _ _ _ _ _ u v φ a} ⟨α₀, hα₀⟩ hφ ↦ by
      obtain ⟨hvu, hcof⟩ := isSubnet_iff.mp hφ; obtain ⟨β₀, hβ₀⟩ := hcof α₀
      exact ⟨β₀, fun β hβ ↦ by rw [hvu β]; exact hα₀ (φ β) (hβ₀ β hβ)⟩
    converges_of_tail := fun _ ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ ↦
      ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩
  }
  have habs (p : ℝ × ℝ) : |p| = (|p.1|, |p.2|) := rfl
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    refine ⟨fun _ ↦ (1, 0), ⟨0, fun _ _ ↦ Or.inr (Or.inl (sub_zero _))⟩, fun _ ↦ ?_⟩
    rw [habs]; constructor <;> norm_num
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    refine ⟨fun _ ↦ (0, 1), ⟨0, fun _ _ ↦ Or.inr (Or.inr (sub_zero _))⟩, fun _ ↦ ?_⟩
    rw [habs]; constructor <;> norm_num
  have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) ∉
      roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    rintro ⟨y, ⟨n₀, hn₀⟩, hy_le⟩
    have hle := hy_le n₀; rw [habs] at hle
    have h1 : (1 / 2 : ℝ) ≤ (y n₀).1 := by have := hle.1; norm_num at this; linarith
    have h2 : (1 / 2 : ℝ) ≤ (y n₀).2 := by have := hle.2; norm_num at this; linarith
    rcases hn₀ n₀ le_rfl with hcase | hcase | hcase <;> rw [sub_zero] at hcase
    · rw [hcase] at h1; norm_num at h1
    · rw [hcase] at h2; norm_num at h2
    · rw [hcase] at h1; norm_num at h1
  exact ⟨c, h10, h01, hmid, fun hconv ↦ hmid (hconv h10 h01 (by norm_num) (by norm_num)
    (by norm_num))⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint intended-domain witness on the two-dimensional Banach lattice `Fin 2 → ℝ` equipped with
`NetConvergence.ofTopologicalSpace (Fin 2 → ℝ)`, strictly positive roughness `fun _ ↦ 1`, and the
non-constant convergent sequence `fun n _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹`, simultaneously inhabiting
linearity, fullness, lattice continuity, closedness of the positive cone, local solidity, Dedekind
completeness, and a closed, convex, nontrivial rough limit set. -/
theorem intendedDomain_banachLattice_witness :
    IsLinearConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsFullConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsCClosed (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) {z : Fin 2 → ℝ | 0 ≤ z} ∧
      (IsLocallySolid (Fin 2 → ℝ) ∧ VectorLattice.IsDedekindComplete (Fin 2 → ℝ)) ∧
      (IsClosed (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
          (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹)) ∧
        Convex ℝ (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
          (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹))) ∧
      (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
        (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹)).Nontrivial := by
  have hlin : IsLinearConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) :=
    ⟨fun hx hy ↦ NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
        ((NetConvergence.ofTopologicalSpace_converges_iff.mp hx).comp tendsto_fst_atTop).add
          ((NetConvergence.ofTopologicalSpace_converges_iff.mp hy).comp tendsto_snd_atTop),
      fun ht hx ↦ NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
        (ht.comp tendsto_fst_atTop).smul
          ((NetConvergence.ofTopologicalSpace_converges_iff.mp hx).comp tendsto_snd_atTop)⟩
  have hfull : IsFullConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) := by
    rw [isFullConvergence_iff]; intro A _ _ _ x y hx hy
    rw [NetConvergence.ofTopologicalSpace_converges_iff] at hx ⊢
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_pi_nhds.mp hx i) (fun α ↦ (hy α).1 i) (fun α ↦ (hy α).2 i)
  have hlat : IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) := by
    rw [isLatticeConvergence_iff]; intro A _ _ _ x a hx
    exact NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
      IsLocallySolid.continuous_abs.continuousAt.tendsto.comp
        (NetConvergence.ofTopologicalSpace_converges_iff.mp hx)
  have hcone : IsCClosed (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
      {z : Fin 2 → ℝ | 0 ≤ z} := by
    rw [isCClosed_iff]; intro A _ _ _ x a hx hxa
    exact IsLocallySolid.isClosed_nonneg.mem_of_tendsto
      (NetConvergence.ofTopologicalSpace_converges_iff.mp hxa) (Filter.Eventually.of_forall hx)
  refine ⟨hlin, hfull, hlat, hcone, ⟨inferInstance, inferInstance⟩,
    ⟨isClosed_roughLimitSet_locallySolid _ _, roughLimitSet_convex hlin _ _⟩, ?_⟩
  have hx0 : (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)).Converges
      (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 :=
    NetConvergence.ofTopologicalSpace_converges_iff.mpr <| tendsto_pi_nhds.mpr fun _ ↦
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [roughLimitSet_eq_orderBall_of_converges hlin.isAdditiveConvergence hlat hcone
    (fun _ : Fin 2 ↦ (1 : ℝ)) hx0]
  refine ⟨fun i ↦ if i = 0 then 1 else -1, fun i ↦ by fin_cases i <;> simp,
    fun i ↦ if i = 0 then -1 else 1, fun i ↦ by fin_cases i <;> simp, ?_⟩
  intro heq; have h0 := congr_fun heq 0; norm_num at h0

end Papers.arxiv_2508_11320
