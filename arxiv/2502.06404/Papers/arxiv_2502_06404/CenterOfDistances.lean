module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mateusz Kula, "Center of distances and Bernstein sets",
arXiv:2502.06404 (2025-02-10), https://arxiv.org/abs/2502.06404. Original paper
copyright (c) 2025 Mateusz Kula, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_06404/README.md. -/

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Center of Distances and the Average Operator

This module formalizes the center of distances `Metric.centerOfDistances` of a subset of a
pseudometric space together with the average operator `Real.avgOp`, its iterates
`Real.avgOpIter`, its limit `Real.avgOpOmega`, and the binary-tree representation of elements
in `Real.avgOpIter C n Y`.

## Main declarations

- `Metric.centerOfDistances`: the center of distances
  `{a : ℝ | 0 ≤ a ∧ ∀ x ∈ X, ∃ y ∈ X, dist x y = a}` of a subset `X` of a pseudometric space.
- `Metric.mem_centerOfDistances_real_iff`: characterization of `Metric.centerOfDistances X` for
  `X : Set ℝ`.
- `Real.avgOp`, `Real.avgOpIter`, `Real.avgOpOmega`: the average operator excluding `C`, its
  `n`-fold iterate, and the union of all iterates.
- `Real.avgOp_avgOpOmega`: fixed-point identity `Real.avgOp C (Real.avgOpOmega C Y) =
  Real.avgOpOmega C Y` when `Disjoint C Y`.
- `Real.exists_binaryTree_of_mem_avgOpIter`: binary-tree representation of elements of
  `Real.avgOpIter C n Y` along finite binary sequences of length at most `n`, together with the
  sum-of-leaves formula `Real.eq_average_sum_of_binaryTree` and the constant-tree lemma
  `Real.binaryTree_const_of_subset_pair`.

## Source correspondence

- `main.tex` (`arXiv:2502.06404`, dated 2025-02-10):
  - Section 1 (`S(X)`): `Metric.centerOfDistances`, `Metric.centerOfDistances_def`,
    `Metric.mem_centerOfDistances_iff`, `Metric.mem_centerOfDistances_real_iff`,
    `Metric.zero_mem_centerOfDistances`, `Metric.centerOfDistances_subset_Ici`.
  - Section 2 (`T_C`, `T_C^n`, `T_C^\infty`, `\eqref{eq1}`): `Real.avgOp`, `Real.avgOp_def`,
    `Real.mem_avgOp_iff`, `Real.avgOpIter`, `Real.avgOpIter_def`, `Real.avgOpOmega`,
    `Real.avgOpOmega_def`, `Real.mem_avgOpOmega_iff`, `Real.subset_avgOpOmega`,
    `Real.disjoint_avgOpOmega`, `Real.avgOp_avgOpOmega`.
  - `\label{lem1}`: `Real.exists_binaryTree_of_mem_avgOpIter`,
    `Real.binaryTree_const_of_subset_pair`, `Real.eq_average_sum_of_binaryTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Metric

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- The **center of distances** of a subset `X` of a pseudometric space `E` is the set of all
nonnegative real numbers `a` such that every `x ∈ X` has some `y ∈ X` at distance `a`. -/
def centerOfDistances (X : Set E) : Set ℝ :=
  {a : ℝ | 0 ≤ a ∧ ∀ x ∈ X, ∃ y ∈ X, dist x y = a}

/-- Definitional unfolding of `Metric.centerOfDistances`. -/
lemma centerOfDistances_def (X : Set E) :
    centerOfDistances X = {a : ℝ | 0 ≤ a ∧ ∀ x ∈ X, ∃ y ∈ X, dist x y = a} :=
  rfl

/-- Membership characterization for `Metric.centerOfDistances`. -/
@[simp, grind =]
theorem mem_centerOfDistances_iff {X : Set E} {a : ℝ} :
    a ∈ centerOfDistances X ↔ 0 ≤ a ∧ ∀ x ∈ X, ∃ y ∈ X, dist x y = a :=
  Iff.rfl

/-- Every center of distances is contained in `[0, ∞)`. -/
theorem centerOfDistances_subset_Ici (X : Set E) : centerOfDistances X ⊆ Set.Ici 0 :=
  fun _ ha ↦ ha.1

/-- Zero always belongs to the center of distances of any subset `X`. -/
theorem zero_mem_centerOfDistances (X : Set E) : (0 : ℝ) ∈ centerOfDistances X :=
  ⟨le_rfl, fun x hx ↦ ⟨x, hx, dist_self x⟩⟩

end PseudoMetricSpace

section Real

/-- For a subset `X ⊆ ℝ` and `a : ℝ`, `a` belongs to the center of distances of `X` if and only if
`0 ≤ a` and every `x ∈ X` satisfies `x + a ∈ X` or `x - a ∈ X`. -/
theorem mem_centerOfDistances_real_iff {X : Set ℝ} {a : ℝ} :
    a ∈ centerOfDistances X ↔ 0 ≤ a ∧ ∀ x ∈ X, x + a ∈ X ∨ x - a ∈ X := by
  refine ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun x hx ↦ ?_⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := h x hx
    rw [Real.dist_eq, abs_sub_comm] at hxy
    rcases abs_eq ha |>.mp hxy with hsub | hsub
    · exact Or.inl (by convert hy using 1; linarith)
    · exact Or.inr (by convert hy using 1; linarith)
  · rcases h x hx with hplus | hminus
    · refine ⟨x + a, hplus, ?_⟩
      rw [Real.dist_eq, show x - (x + a) = -a by ring, abs_neg, abs_of_nonneg ha]
    · refine ⟨x - a, hminus, ?_⟩
      rw [Real.dist_eq, show x - (x - a) = a by ring, abs_of_nonneg ha]

/-- The center of distances of `Set.univ : Set ℝ` is `[0, ∞)`. -/
@[simp]
theorem centerOfDistances_univ_real :
    centerOfDistances (Set.univ : Set ℝ) = Set.Ici 0 := by
  ext a
  rw [mem_centerOfDistances_real_iff]
  simp

end Real

end Metric

namespace Real

open Set

/-- The average operator `Real.avgOp C Y` sends `Y ⊆ ℝ` to the set of all midpoints
`(y + y') / 2` with `y, y' ∈ Y` that lie outside `C`. -/
def avgOp (C Y : Set ℝ) : Set ℝ :=
  {z : ℝ | ∃ y ∈ Y, ∃ y' ∈ Y, z = (y + y') / 2} \ C

/-- Definitional unfolding of `Real.avgOp`. -/
lemma avgOp_def (C Y : Set ℝ) :
    avgOp C Y = {z : ℝ | ∃ y ∈ Y, ∃ y' ∈ Y, z = (y + y') / 2} \ C :=
  rfl

/-- Membership characterization for `Real.avgOp`. -/
@[simp, grind =]
theorem mem_avgOp_iff {C Y : Set ℝ} {z : ℝ} :
    z ∈ avgOp C Y ↔ (∃ y ∈ Y, ∃ y' ∈ Y, z = (y + y') / 2) ∧ z ∉ C :=
  Iff.rfl

/-- The `n`-fold iterate of `Real.avgOp C` applied to `Y`. -/
def avgOpIter (C : Set ℝ) (n : ℕ) (Y : Set ℝ) : Set ℝ :=
  (avgOp C)^[n] Y

/-- Definitional unfolding of `Real.avgOpIter`. -/
lemma avgOpIter_def (C : Set ℝ) (n : ℕ) (Y : Set ℝ) :
    avgOpIter C n Y = (avgOp C)^[n] Y :=
  rfl

/-- Base step of `Real.avgOpIter` at `n = 0`. -/
@[simp]
theorem avgOpIter_zero (C Y : Set ℝ) : avgOpIter C 0 Y = Y :=
  rfl

/-- Inductive step of `Real.avgOpIter` at `n + 1`. -/
@[simp]
theorem avgOpIter_succ (C : Set ℝ) (n : ℕ) (Y : Set ℝ) :
    avgOpIter C (n + 1) Y = avgOp C (avgOpIter C n Y) :=
  Function.iterate_succ_apply' (avgOp C) n Y

/-- The union `Real.avgOpOmega C Y` of all finite iterates `Real.avgOpIter C n Y`. -/
def avgOpOmega (C Y : Set ℝ) : Set ℝ :=
  ⋃ n : ℕ, avgOpIter C n Y

/-- Definitional unfolding of `Real.avgOpOmega`. -/
lemma avgOpOmega_def (C Y : Set ℝ) : avgOpOmega C Y = ⋃ n : ℕ, avgOpIter C n Y :=
  rfl

/-- Membership characterization for `Real.avgOpOmega`. -/
@[simp, grind =]
theorem mem_avgOpOmega_iff {C Y : Set ℝ} {z : ℝ} :
    z ∈ avgOpOmega C Y ↔ ∃ n : ℕ, z ∈ avgOpIter C n Y :=
  mem_iUnion

/-- Every set `Y` is contained in `Real.avgOpOmega C Y`. -/
theorem subset_avgOpOmega (C Y : Set ℝ) : Y ⊆ avgOpOmega C Y :=
  fun _ hz ↦ mem_avgOpOmega_iff.mpr ⟨0, hz⟩

/-- Every iterate `Real.avgOpIter C n Y` is contained in `Real.avgOpOmega C Y`. -/
theorem avgOpIter_subset_avgOpOmega (C : Set ℝ) (n : ℕ) (Y : Set ℝ) :
    avgOpIter C n Y ⊆ avgOpOmega C Y :=
  subset_iUnion (fun k ↦ avgOpIter C k Y) n

/-- If `C` and `Y` are disjoint, then `C` is disjoint from every iterate `Real.avgOpIter C n Y`. -/
theorem disjoint_avgOpIter {C Y : Set ℝ} (hCY : Disjoint C Y) :
    ∀ n : ℕ, Disjoint C (avgOpIter C n Y)
  | 0 => hCY
  | n + 1 => by
    rw [avgOpIter_succ, disjoint_left]
    intro x hxC hx
    exact (mem_avgOp_iff.mp hx).2 hxC

/-- If `C` and `Y` are disjoint, then `C` is disjoint from `Real.avgOpOmega C Y`. -/
theorem disjoint_avgOpOmega {C Y : Set ℝ} (hCY : Disjoint C Y) :
    Disjoint C (avgOpOmega C Y) := by
  rw [avgOpOmega_def, disjoint_iUnion_right]
  exact disjoint_avgOpIter hCY

/-- If `C` and `Y` are disjoint, then `Real.avgOpIter C n Y ⊆ Real.avgOpIter C (n + 1) Y`. -/
theorem avgOpIter_subset_succ {C Y : Set ℝ} (hCY : Disjoint C Y) (n : ℕ) :
    avgOpIter C n Y ⊆ avgOpIter C (n + 1) Y := by
  intro x hx
  rw [avgOpIter_succ, mem_avgOp_iff]
  refine ⟨⟨x, hx, x, hx, by ring⟩, fun hxC ↦ disjoint_left.mp (disjoint_avgOpIter hCY n) hxC hx⟩

/-- Monotonicity of `Real.avgOpIter` in the iteration index when `C` and `Y` are disjoint. -/
theorem avgOpIter_mono {C Y : Set ℝ} (hCY : Disjoint C Y) {m n : ℕ} (hmn : m ≤ n) :
    avgOpIter C m Y ⊆ avgOpIter C n Y := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (avgOpIter_subset_succ hCY _)

/-- Fixed-point identity `Real.avgOp C (Real.avgOpOmega C Y) = Real.avgOpOmega C Y` when `C` and
`Y` are disjoint. -/
theorem avgOp_avgOpOmega {C Y : Set ℝ} (hCY : Disjoint C Y) :
    avgOp C (avgOpOmega C Y) = avgOpOmega C Y := by
  ext v
  constructor
  · intro hv
    rw [mem_avgOp_iff] at hv
    rcases hv with ⟨⟨u, hu, u', hu', hvu⟩, hvC⟩
    obtain ⟨n₁, hu₁⟩ := mem_avgOpOmega_iff.mp hu
    obtain ⟨n₂, hu₂⟩ := mem_avgOpOmega_iff.mp hu'
    let n := max n₁ n₂
    have hu_n : u ∈ avgOpIter C n Y := avgOpIter_mono hCY (le_max_left n₁ n₂) hu₁
    have hu'_n : u' ∈ avgOpIter C n Y := avgOpIter_mono hCY (le_max_right n₁ n₂) hu₂
    refine mem_avgOpOmega_iff.mpr ⟨n + 1, ?_⟩
    rw [avgOpIter_succ, mem_avgOp_iff]
    exact ⟨⟨u, hu_n, u', hu'_n, hvu⟩, hvC⟩
  · intro hv
    rw [mem_avgOp_iff]
    refine ⟨⟨v, hv, v, hv, by ring⟩, ?_⟩
    exact fun hvC ↦ disjoint_left.mp (disjoint_avgOpOmega hCY) hvC hv

/-- Every iterate `Real.avgOpIter C n Y` is contained in the `ℚ`-linear span of `Y`. -/
theorem avgOpIter_subset_span_rat (C : Set ℝ) (n : ℕ) (Y : Set ℝ) :
    avgOpIter C n Y ⊆ (Submodule.span ℚ Y : Set ℝ) := by
  induction n with
  | zero =>
    rw [avgOpIter_zero]
    exact Submodule.subset_span
  | succ n ih =>
    intro z hz
    rw [avgOpIter_succ, mem_avgOp_iff] at hz
    rcases hz with ⟨⟨y, hy, y', hy', rfl⟩, _⟩
    have hy_span : y ∈ Submodule.span ℚ Y := ih hy
    have hy'_span : y' ∈ Submodule.span ℚ Y := ih hy'
    have havg : (y + y') / 2 = ((2 : ℚ)⁻¹ : ℚ) • (y + y') := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [havg]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hy_span hy'_span)

/-- `Real.avgOpOmega C Y` is contained in the `ℚ`-linear span of `Y`. -/
theorem avgOpOmega_subset_span_rat (C Y : Set ℝ) :
    avgOpOmega C Y ⊆ (Submodule.span ℚ Y : Set ℝ) := by
  intro z hz
  obtain ⟨n, hn⟩ := mem_avgOpOmega_iff.mp hz
  exact avgOpIter_subset_span_rat C n Y hn

section BinaryTree

/-- A finite binary sequence of length at most `n`. -/
abbrev BinSeqLe (n : ℕ) : Type := {s : List Bool // s.length ≤ n}

private lemma exists_list_binaryTree_of_mem_avgOpIter {C Y : Set ℝ} (hCY : Disjoint C Y) :
    ∀ (n : ℕ) (v : ℝ), v ∈ avgOpIter C n Y →
      ∃ d : List Bool → ℝ,
        d [] = v ∧
        (∀ s : List Bool, s.length < n → d s = (d (s ++ [false]) + d (s ++ [true])) / 2) ∧
        (∀ s : List Bool, s.length = n → d s ∈ Y) ∧
        (∀ s : List Bool, s.length ≤ n → d s ∉ C)
  | 0, v, hv => by
    refine ⟨fun _ ↦ v, rfl, ?_, ?_, ?_⟩
    · intro s hs; simp at hs
    · intro s _; exact hv
    · intro s _ hvC; exact disjoint_left.mp hCY hvC hv
  | n + 1, v, hv => by
    rw [avgOpIter_succ, mem_avgOp_iff] at hv
    rcases hv with ⟨⟨v₀, hv₀, v₁, hv₁, hvv⟩, hvC⟩
    obtain ⟨d₀, hd₀_root, hd₀_mid, hd₀_leaf, hd₀_avoid⟩ :=
      exists_list_binaryTree_of_mem_avgOpIter hCY n v₀ hv₀
    obtain ⟨d₁, hd₁_root, hd₁_mid, hd₁_leaf, hd₁_avoid⟩ :=
      exists_list_binaryTree_of_mem_avgOpIter hCY n v₁ hv₁
    let d : List Bool → ℝ
      | [] => v
      | false :: t => d₀ t
      | true :: t => d₁ t
    refine ⟨d, rfl, ?_, ?_, ?_⟩
    · intro s hs
      cases s with
      | nil =>
        simp [d, hd₀_root, hd₁_root, hvv]
      | cons b t =>
        have ht : t.length < n := Nat.succ_lt_succ_iff.mp hs
        cases b with
        | false =>
          simpa [d] using hd₀_mid t ht
        | true =>
          simpa [d] using hd₁_mid t ht
    · intro s hs
      cases s with
      | nil => simp at hs
      | cons b t =>
        have ht : t.length = n := Nat.succ_inj.mp hs
        cases b with
        | false => exact hd₀_leaf t ht
        | true => exact hd₁_leaf t ht
    · intro s hs
      cases s with
      | nil => exact hvC
      | cons b t =>
        have ht : t.length ≤ n := Nat.succ_le_succ_iff.mp hs
        cases b with
        | false => exact hd₀_avoid t ht
        | true => exact hd₁_avoid t ht

/-- Any function `d : BinSeqLe n → ℝ` satisfying the midpoint condition on `2^{<n}`, avoiding `C`
on `2^{\le n}`, and mapping `2^n` into `{x - b, x + b}` with `x ∈ C` is constant on `2^{\le n}`,
taking either the value `x - b` everywhere or `x + b` everywhere. -/
theorem binaryTree_const_of_subset_pair {C : Set ℝ} {n : ℕ} {x b : ℝ} (hx : x ∈ C)
    {d : BinSeqLe n → ℝ}
    (hmid : ∀ (s : List Bool) (hs : s.length < n),
      d ⟨s, hs.le⟩ =
        (d ⟨s ++ [false], by simpa using hs⟩ + d ⟨s ++ [true], by simpa using hs⟩) / 2)
    (hleaf : ∀ (s : List Bool) (hs : s.length = n),
      d ⟨s, hs.le⟩ = x - b ∨ d ⟨s, hs.le⟩ = x + b)
    (havoid : ∀ s : BinSeqLe n, d s ∉ C) :
    (∀ s : BinSeqLe n, d s = x - b) ∨ (∀ s : BinSeqLe n, d s = x + b) := by
  have hmem_pair : ∀ k (hk : k ≤ n) (s : List Bool) (hs : s.length = n - k),
      d ⟨s, by omega⟩ = x - b ∨ d ⟨s, by omega⟩ = x + b := by
    intro k
    induction k with
    | zero =>
      intro hk s hs
      rw [Nat.sub_zero] at hs
      exact hleaf s hs
    | succ k ih =>
      intro hk s hs
      have hslt : s.length < n := by omega
      have hs0 : (s ++ [false]).length = n - k := by simp; omega
      have hs1 : (s ++ [true]).length = n - k := by simp; omega
      have h0 := ih (Nat.le_of_succ_le hk) (s ++ [false]) hs0
      have h1 := ih (Nat.le_of_succ_le hk) (s ++ [true]) hs1
      have hm := hmid s hslt
      have hav := havoid ⟨s, hslt.le⟩
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · left; linarith
      · exfalso; apply hav; convert hx using 1; linarith
      · exfalso; apply hav; convert hx using 1; linarith
      · right; linarith
  have hroot : d ⟨[], Nat.zero_le n⟩ = x - b ∨ d ⟨[], Nat.zero_le n⟩ = x + b :=
    hmem_pair n le_rfl [] (by simp)
  have hchildren : ∀ (s : List Bool) (hs : s.length < n),
      d ⟨s ++ [false], by simpa using hs⟩ = d ⟨s, hs.le⟩ ∧
      d ⟨s ++ [true], by simpa using hs⟩ = d ⟨s, hs.le⟩ := by
    intro s hs
    have h0 := hmem_pair (n - (s.length + 1)) (by omega) (s ++ [false]) (by simp; omega)
    have h1 := hmem_pair (n - (s.length + 1)) (by omega) (s ++ [true]) (by simp; omega)
    have hm := hmid s hs
    have hav := havoid ⟨s, hs.le⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · constructor <;> linarith
    · exfalso; apply hav; convert hx using 1; linarith
    · exfalso; apply hav; convert hx using 1; linarith
    · constructor <;> linarith
  have hconst_root : ∀ (s : List Bool) (hs : s.length ≤ n),
      d ⟨s, hs⟩ = d ⟨[], Nat.zero_le n⟩ := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton t c ih =>
      intro htc
      have ht : t.length < n := by simpa using htc
      have hch := hchildren t ht
      rw [← ih ht.le]
      cases c with
      | false => exact hch.1
      | true => exact hch.2
  rcases hroot with hr | hr
  · left; intro ⟨s, hs⟩; exact (hconst_root s hs).trans hr
  · right; intro ⟨s, hs⟩; exact (hconst_root s hs).trans hr

/-- Binary-tree representation of an element `v ∈ Real.avgOpIter C n Y`: there exists
`d : BinSeqLe n → ℝ` mapping `[]` to `v`, satisfying the midpoint rule on sequences of length
`< n`, landing in `Y` on sequences of length `n`, avoiding `C` on all sequences of length `≤ n`,
and constant whenever `Y = {x - b, x + b}` with `x ∈ C`. -/
theorem exists_binaryTree_of_mem_avgOpIter {C Y : Set ℝ} (hCY : Disjoint C Y)
    {n : ℕ} {v : ℝ} (hv : v ∈ avgOpIter C n Y) :
    ∃ d : BinSeqLe n → ℝ,
      d ⟨[], Nat.zero_le n⟩ = v ∧
      (∀ (s : List Bool) (hs : s.length < n),
        d ⟨s, hs.le⟩ =
          (d ⟨s ++ [false], by simpa using hs⟩ + d ⟨s ++ [true], by simpa using hs⟩) / 2) ∧
      (∀ (s : List Bool) (hs : s.length = n), d ⟨s, hs.le⟩ ∈ Y) ∧
      (∀ s : BinSeqLe n, d s ∉ C) ∧
      (∀ x b : ℝ, Y = {x - b, x + b} → x ∈ C →
        (∀ s : BinSeqLe n, d s = x - b) ∨ (∀ s : BinSeqLe n, d s = x + b)) := by
  obtain ⟨d₀, hroot, hmid, hleaf, havoid⟩ :=
    exists_list_binaryTree_of_mem_avgOpIter hCY n v hv
  let d : BinSeqLe n → ℝ := fun s ↦ d₀ s.1
  refine ⟨d, hroot, fun s hs ↦ hmid s hs, fun s hs ↦ hleaf s hs, fun s ↦ havoid s.1 s.2, ?_⟩
  intro x b hY hx
  refine binaryTree_const_of_subset_pair hx (fun s hs ↦ hmid s hs) ?_ (fun s ↦ havoid s.1 s.2)
  intro s hs
  have hmem : d₀ s ∈ ({x - b, x + b} : Set ℝ) := hY ▸ hleaf s hs
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hmem

private lemma sum_fin_bool_eq {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ f : Fin (n + 1) → Bool, g f) =
      (∑ f : Fin n → Bool, g (Fin.cons false f)) +
        (∑ f : Fin n → Bool, g (Fin.cons true f)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, Fin.tail f)
      left_inv := fun ⟨b, f⟩ ↦ by simp
      right_inv := fun f ↦ Fin.cons_self_tail f }
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_prod_type, add_comm, e]

/-- If `d : BinSeqLe n → ℝ` maps `[]` to `v` and satisfies the midpoint rule on `2^{<n}`, then
`v = (1 / 2 ^ n) * ∑ f : Fin n → Bool, d (List.ofFn f)` (equivalently
`(2 : ℝ) ^ n * v = ∑ f : Fin n → Bool, d (List.ofFn f)`). -/
theorem eq_average_sum_of_binaryTree :
    ∀ (n : ℕ) (d : BinSeqLe n → ℝ),
      (∀ (s : List Bool) (hs : s.length < n),
        d ⟨s, hs.le⟩ =
          (d ⟨s ++ [false], by simpa using hs⟩ + d ⟨s ++ [true], by simpa using hs⟩) / 2) →
      d ⟨[], Nat.zero_le n⟩ =
        (1 / (2 : ℝ) ^ n) *
          ∑ f : Fin n → Bool, d ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩
  | 0, d, _ => by
    simp
  | n + 1, d, hmid => by
    let d₀ : BinSeqLe n → ℝ := fun s ↦ d ⟨false :: s.1, Nat.succ_le_succ s.2⟩
    let d₁ : BinSeqLe n → ℝ := fun s ↦ d ⟨true :: s.1, Nat.succ_le_succ s.2⟩
    have hd₀ : d₀ ⟨[], Nat.zero_le n⟩ =
        (1 / (2 : ℝ) ^ n) *
          ∑ f : Fin n → Bool, d₀ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩ :=
      eq_average_sum_of_binaryTree n d₀ fun s hs ↦ by
        simpa [d₀] using hmid (false :: s) (Nat.succ_lt_succ hs)
    have hd₁ : d₁ ⟨[], Nat.zero_le n⟩ =
        (1 / (2 : ℝ) ^ n) *
          ∑ f : Fin n → Bool, d₁ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩ :=
      eq_average_sum_of_binaryTree n d₁ fun s hs ↦ by
        simpa [d₁] using hmid (true :: s) (Nat.succ_lt_succ hs)
    have hroot : d ⟨[], Nat.zero_le (n + 1)⟩ =
        (d₀ ⟨[], Nat.zero_le n⟩ + d₁ ⟨[], Nat.zero_le n⟩) / 2 := by
      simpa [d₀, d₁] using hmid [] (Nat.zero_lt_succ n)
    have hsum : (∑ f : Fin (n + 1) → Bool,
        d ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩) =
        (∑ f : Fin n → Bool, d₀ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩) +
          (∑ f : Fin n → Bool, d₁ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩) := by
      rw [sum_fin_bool_eq]
      congr 1 <;> refine Finset.sum_congr rfl fun f _ ↦ ?_ <;>
        simp [d₀, d₁, List.ofFn_succ]
    rw [hsum, hroot, hd₀, hd₁]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp
    ring

end BinaryTree

end Real
