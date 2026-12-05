module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmiloud Chil, "About the relatively
   uniform completion of a principal ideal", arXiv:2507.01507, https://arxiv.org/abs/2507.01507.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_01507/README.md.
-/

public import PaperLib.Algebra.VectorLattice.RelativelyUniform
public import PaperLib.Algebra.VectorLattice.Subspace
public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice
public import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Continuous Piecewise Linear Riesz Space on the Unit Interval

This module formalizes the Archimedean vector lattice `PiecewiseLinearUnit` of continuous
piecewise linear real-valued functions on `[0, 1]`, together with its order-theoretic properties
inside `C([0, 1], ℝ)`:

1. **Carrier and lattice-subspace structure**: `UnitInterval := Set.Icc (0 : ℝ) 1`, the predicate
   `IsPiecewiseLinearOnUnit`, the Riesz subspace `piecewiseLinearSubmodule`, and the bundled
   Archimedean vector lattice `PiecewiseLinearUnit` with canonical `RieszHom` embedding
   `subtypeRieszHom` into `C(UnitInterval, ℝ)`.
2. **Coordinate element `u(t) = t`**: `idContUnit` and `idUnit` (`0 ≤ idUnit`, `idUnit ≠ 0`).
3. **Majorizing property and order density**: `majorizes_piecewiseLinearSubmodule` and
   `isOrderDense_piecewiseLinearSubmodule` (via piecewise-linear hat functions).

## Main declarations

- `UnitInterval`, `unitZero`, `unitOne`, `IsPiecewiseLinearOnUnit`
- `piecewiseLinearSubmodule`, `PiecewiseLinearUnit`, `subtypeRieszHom`
- `idContUnit`, `idUnit`, `zero_le_idUnit`, `idUnit_ne_zero`
- `majorizes_piecewiseLinearSubmodule`, `isOrderDense_piecewiseLinearSubmodule`

## Source correspondence

Corresponds to the introductory setup and order-density properties of the piecewise linear
Riesz space `E` in Section 1 of Elmiloud Chil,
*About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`).
-/

namespace Papers.arxiv_2507_01507

open PaperLib
open scoped Topology

public section

/-! ### Section 1: Unit Interval and Continuous Piecewise Linear Carrier -/

/-- The closed unit interval `[0, 1] ⊆ ℝ`. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

scoped instance instPosSMulMonoContinuousMapUnit : PosSMulMono ℝ C(UnitInterval, ℝ) where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg t := mul_le_mul_of_nonneg_left (hfg t) hr

/-- The left endpoint `0 : UnitInterval`. -/
@[expose] def unitZero : UnitInterval := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

lemma unitZero_def : unitZero = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := rfl

@[simp, grind =]
lemma coe_unitZero : (unitZero : ℝ) = 0 := rfl

/-- The right endpoint `1 : UnitInterval`. -/
@[expose] def unitOne : UnitInterval := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

lemma unitOne_def : unitOne = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := rfl

@[simp, grind =]
lemma coe_unitOne : (unitOne : ℝ) = 1 := rfl

/-- A continuous function `f : C(UnitInterval, ℝ)` is piecewise linear if there exists a strictly
increasing partition `0 = t₀ < t₁ < ⋯ < tₙ = 1` (`n ≥ 1`) such that `f` restricts to an affine
function `s ↦ aᵢ * s + bᵢ` on each subinterval `[tᵢ, tᵢ₊₁]`. -/
@[expose] def IsPiecewiseLinearOnUnit (f : C(UnitInterval, ℝ)) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (t : Fin (n + 1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
    ∀ i : Fin n, ∃ a b : ℝ, ∀ s : UnitInterval,
      t i.castSucc ≤ s.1 → s.1 ≤ t i.succ → f s = a * s.1 + b

lemma isPiecewiseLinearOnUnit_def (f : C(UnitInterval, ℝ)) :
    IsPiecewiseLinearOnUnit f =
      ∃ (n : ℕ) (_ : 0 < n) (t : Fin (n + 1) → ℝ),
        StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
        ∀ i : Fin n, ∃ a b : ℝ, ∀ s : UnitInterval,
          t i.castSucc ≤ s.1 → s.1 ≤ t i.succ → f s = a * s.1 + b := rfl

section GridHelpers

private lemma exists_grid_of_finset (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hsub : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (m : ℕ) (_ : 0 < m) (u : Fin (m + 1) → ℝ),
      StrictMono u ∧ u 0 = 0 ∧ u (Fin.last m) = 1 ∧ Set.range u = (S : Set ℝ) := by
  have hpair : ({0, 1} : Finset ℝ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : 2 ≤ S.card := by
    simpa using Finset.card_le_card hpair
  let m : ℕ := S.card - 1
  have hm : 0 < m := by omega
  have hcard : S.card = m + 1 := by omega
  let u : Fin (m + 1) → ℝ := S.orderEmbOfFin hcard
  have hne : S.Nonempty := ⟨0, h0⟩
  have hu0 : u 0 = 0 := by
    have hz : u 0 = S.min' hne := Finset.orderEmbOfFin_zero hcard (Nat.succ_pos m)
    rw [hz]
    exact le_antisymm (Finset.min'_le S 0 h0) (hsub _ (Finset.min'_mem S hne)).1
  have hu1 : u (Fin.last m) = 1 := by
    have hl : u (Fin.last m) = S.max' hne := Finset.orderEmbOfFin_last hcard (Nat.succ_pos m)
    rw [hl]
    exact le_antisymm (hsub _ (Finset.max'_mem S hne)).2 (Finset.le_max' S 1 h1)
  exact ⟨m, hm, u, (S.orderEmbOfFin hcard).strictMono, hu0, hu1,
    Finset.range_orderEmbOfFin S hcard⟩

private lemma exists_subinterval_containing {n m : ℕ} (hn : 0 < n)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    {u : Fin (m + 1) → ℝ} (hu_mono : StrictMono u) (hu0 : u 0 = 0) (hu1 : u (Fin.last m) = 1)
    (hsub : Set.range t ⊆ Set.range u) (j : Fin m) :
    ∃ i : Fin n, t i.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t i.succ := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t i.castSucc ≤ u j.castSucc
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((⟨0, hn⟩ : Fin n).castSucc) = (0 : Fin (n + 1)) := rfl
    rw [hcast, ht0, ← hu0]
    exact hu_mono.monotone (Fin.zero_le _)
  have hAne : A.Nonempty := ⟨⟨0, hn⟩, h0_mem⟩
  let i₀ : Fin n := A.max' hAne
  have hi₀_mem : i₀ ∈ A := Finset.max'_mem A hAne
  have hlo : t i₀.castSucc ≤ u j.castSucc := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, hlo, ?_⟩
  by_cases hlast : i₀.1 + 1 = n
  · have hisucc : i₀.succ = Fin.last n := Fin.ext hlast
    rw [hisucc, ht1, ← hu1]
    exact hu_mono.monotone (Fin.le_last _)
  · have hlt_n : i₀.1 + 1 < n := by omega
    let i₁ : Fin n := ⟨i₀.1 + 1, hlt_n⟩
    have hi₁_not : i₁ ∉ A := by
      intro hmem
      have hle : i₁ ≤ i₀ := Finset.le_max' A i₁ hmem
      exact Nat.not_succ_le_self i₀.1 hle
    have hcast₁ : i₁.castSucc = i₀.succ := Fin.ext rfl
    have hgt : u j.castSucc < t i₀.succ := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le, hcast₁] at hi₁_not
      exact hi₁_not
    obtain ⟨k, hk⟩ := hsub ⟨i₀.succ, rfl⟩
    rw [← hk] at hgt ⊢
    have hjk : j.castSucc < k := hu_mono.lt_iff_lt.mp hgt
    exact hu_mono.monotone (Nat.succ_le_of_lt hjk)

private lemma isPiecewiseLinearOnUnit_on_refinement {f : C(UnitInterval, ℝ)} {n m : ℕ}
    (hn : 0 < n) {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (hf : ∀ i : Fin n, ∃ a b : ℝ, ∀ s : UnitInterval,
      t i.castSucc ≤ s.1 → s.1 ≤ t i.succ → f s = a * s.1 + b)
    {u : Fin (m + 1) → ℝ} (hu_mono : StrictMono u) (hu0 : u 0 = 0) (hu1 : u (Fin.last m) = 1)
    (hsub : Set.range t ⊆ Set.range u) :
    ∀ j : Fin m, ∃ a b : ℝ, ∀ s : UnitInterval,
      u j.castSucc ≤ s.1 → s.1 ≤ u j.succ → f s = a * s.1 + b := by
  intro j
  obtain ⟨i, hlo, hhi⟩ := exists_subinterval_containing hn ht0 ht1 hu_mono hu0 hu1 hsub j
  obtain ⟨a, b, hab⟩ := hf i
  exact ⟨a, b, fun s hs1 hs2 ↦ hab s (hlo.trans hs1) (hs2.trans hhi)⟩

theorem isPiecewiseLinearOnUnit_zero :
    IsPiecewiseLinearOnUnit (0 : C(UnitInterval, ℝ)) := by
  refine ⟨1, Nat.one_pos, ![0, 1], ?_, rfl, rfl, fun i ↦ ⟨0, 0, fun s _ _ ↦ by simp⟩⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

theorem isPiecewiseLinearOnUnit_one :
    IsPiecewiseLinearOnUnit (1 : C(UnitInterval, ℝ)) := by
  refine ⟨1, Nat.one_pos, ![0, 1], ?_, rfl, rfl, fun i ↦ ⟨0, 1, fun s _ _ ↦ by simp⟩⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

theorem isPiecewiseLinearOnUnit_smul (c : ℝ) {f : C(UnitInterval, ℝ)}
    (hf : IsPiecewiseLinearOnUnit f) : IsPiecewiseLinearOnUnit (c • f) := by
  obtain ⟨n, hn, t, ht_mono, ht0, ht1, hpieces⟩ := hf
  refine ⟨n, hn, t, ht_mono, ht0, ht1, fun i ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hpieces i
  refine ⟨c * a, c * b, fun s hs1 hs2 ↦ ?_⟩
  simp only [ContinuousMap.smul_apply, smul_eq_mul, hab s hs1 hs2]
  ring

theorem isPiecewiseLinearOnUnit_add {f g : C(UnitInterval, ℝ)}
    (hf : IsPiecewiseLinearOnUnit f) (hg : IsPiecewiseLinearOnUnit g) :
    IsPiecewiseLinearOnUnit (f + g) := by
  obtain ⟨n₁, hn₁, t₁, ht₁_mono, ht₁0, ht₁1, hp₁⟩ := hf
  obtain ⟨n₂, hn₂, t₂, ht₂_mono, ht₂0, ht₂1, hp₂⟩ := hg
  let S : Finset ℝ := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have h0 : (0 : ℝ) ∈ S := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have h1 : (1 : ℝ) ∈ S := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last n₁, Finset.mem_univ _, ht₁1⟩)
  have hsub : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨ht₁0 ▸ ht₁_mono.monotone (Fin.zero_le k),
        ht₁1 ▸ ht₁_mono.monotone (Fin.le_last k)⟩
    · exact ⟨ht₂0 ▸ ht₂_mono.monotone (Fin.zero_le k),
        ht₂1 ▸ ht₂_mono.monotone (Fin.le_last k)⟩
  obtain ⟨m, hm, u, hu_mono, hu0, hu1, hrange⟩ := exists_grid_of_finset S h0 h1 hsub
  have hsub₁ : Set.range t₁ ⊆ Set.range u := by
    rw [hrange]; rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hsub₂ : Set.range t₂ ⊆ Set.range u := by
    rw [hrange]; rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hp₁' := isPiecewiseLinearOnUnit_on_refinement hn₁ ht₁0 ht₁1 hp₁ hu_mono hu0 hu1 hsub₁
  have hp₂' := isPiecewiseLinearOnUnit_on_refinement hn₂ ht₂0 ht₂1 hp₂ hu_mono hu0 hu1 hsub₂
  refine ⟨m, hm, u, hu_mono, hu0, hu1, fun j ↦ ?_⟩
  obtain ⟨a₁, b₁, hab₁⟩ := hp₁' j
  obtain ⟨a₂, b₂, hab₂⟩ := hp₂' j
  refine ⟨a₁ + a₂, b₁ + b₂, fun s hs1 hs2 ↦ ?_⟩
  simp only [ContinuousMap.add_apply, hab₁ s hs1 hs2, hab₂ s hs1 hs2]
  ring

theorem isPiecewiseLinearOnUnit_sup {f g : C(UnitInterval, ℝ)}
    (hf : IsPiecewiseLinearOnUnit f) (hg : IsPiecewiseLinearOnUnit g) :
    IsPiecewiseLinearOnUnit (f ⊔ g) := by
  classical
  obtain ⟨n₁, hn₁, t₁, ht₁_mono, ht₁0, ht₁1, hp₁⟩ := hf
  obtain ⟨n₂, hn₂, t₂, ht₂_mono, ht₂0, ht₂1, hp₂⟩ := hg
  let S₀ : Finset ℝ := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have h0₀ : (0 : ℝ) ∈ S₀ := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have h1₀ : (1 : ℝ) ∈ S₀ := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last n₁, Finset.mem_univ _, ht₁1⟩)
  have hsub₀ : ∀ x ∈ S₀, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨ht₁0 ▸ ht₁_mono.monotone (Fin.zero_le k),
        ht₁1 ▸ ht₁_mono.monotone (Fin.le_last k)⟩
    · exact ⟨ht₂0 ▸ ht₂_mono.monotone (Fin.zero_le k),
        ht₂1 ▸ ht₂_mono.monotone (Fin.le_last k)⟩
  obtain ⟨m, hm, u, hu_mono, hu0, hu1, hrange₀⟩ := exists_grid_of_finset S₀ h0₀ h1₀ hsub₀
  have hsub₁ : Set.range t₁ ⊆ Set.range u := by
    rw [hrange₀]; rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hsub₂ : Set.range t₂ ⊆ Set.range u := by
    rw [hrange₀]; rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hp₁' := isPiecewiseLinearOnUnit_on_refinement hn₁ ht₁0 ht₁1 hp₁ hu_mono hu0 hu1 hsub₁
  have hp₂' := isPiecewiseLinearOnUnit_on_refinement hn₂ ht₂0 ht₂1 hp₂ hu_mono hu0 hu1 hsub₂
  choose a₁ b₁ hab₁ using hp₁'
  choose a₂ b₂ hab₂ using hp₂'
  let mid : Fin m → ℝ := fun j ↦
    if a₁ j = a₂ j then u j.castSucc
    else max (u j.castSucc) (min (u j.succ) ((b₂ j - b₁ j) / (a₁ j - a₂ j)))
  have hmid_icc : ∀ j : Fin m, mid j ∈ Set.Icc (u j.castSucc) (u j.succ) := by
    intro j
    dsimp [mid]
    split_ifs
    · exact ⟨le_rfl, hu_mono.monotone (Fin.castSucc_le_succ j)⟩
    · refine ⟨le_max_left _ _,
        max_le (hu_mono.monotone (Fin.castSucc_le_succ j)) (min_le_left _ _)⟩
  let S₁ : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image mid
  have h0₁ : (0 : ℝ) ∈ S₁ := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hu0⟩)
  have h1₁ : (1 : ℝ) ∈ S₁ := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, hu1⟩)
  have hsub₁_icc : ∀ x ∈ S₁, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨hu0 ▸ hu_mono.monotone (Fin.zero_le k), hu1 ▸ hu_mono.monotone (Fin.le_last k)⟩
    · have hj := hmid_icc j
      exact ⟨(hu0 ▸ hu_mono.monotone (Fin.zero_le j.castSucc)).trans hj.1,
        hj.2.trans (hu1 ▸ hu_mono.monotone (Fin.le_last j.succ))⟩
  obtain ⟨k, hk, w, hw_mono, hw0, hw1, hrange₁⟩ := exists_grid_of_finset S₁ h0₁ h1₁ hsub₁_icc
  have hsub_uw : Set.range u ⊆ Set.range w := by
    rw [hrange₁]; rintro _ ⟨r, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  refine ⟨k, hk, w, hw_mono, hw0, hw1, fun r ↦ ?_⟩
  obtain ⟨j, hlo, hhi⟩ := exists_subinterval_containing hm hu0 hu1 hw_mono hw0 hw1 hsub_uw r
  have hmid_mem_w : mid j ∈ Set.range w := by
    rw [hrange₁]
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hmid_not_between : ¬ (w r.castSucc < mid j ∧ mid j < w r.succ) := by
    rintro ⟨h1, h2⟩
    obtain ⟨idx, hidx⟩ := hmid_mem_w
    rw [← hidx] at h1 h2
    have hidx1 : r.castSucc < idx := hw_mono.lt_iff_lt.mp h1
    have hidx2 : idx < r.succ := hw_mono.lt_iff_lt.mp h2
    exact Nat.not_lt_of_ge (Nat.succ_le_of_lt hidx1) hidx2
  by_cases ha : a₁ j = a₂ j
  · by_cases hb : b₂ j ≤ b₁ j
    · refine ⟨a₁ j, b₁ j, fun s hs1 hs2 ↦ ?_⟩
      rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
        hab₂ j s (hlo.trans hs1) (hs2.trans hhi), ha]
      exact sup_eq_left.mpr (by linarith)
    · refine ⟨a₂ j, b₂ j, fun s hs1 hs2 ↦ ?_⟩
      rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
        hab₂ j s (hlo.trans hs1) (hs2.trans hhi), ha]
      exact sup_eq_right.mpr (by linarith)
  · set sStar : ℝ := (b₂ j - b₁ j) / (a₁ j - a₂ j)
    have hmid_eq : mid j = max (u j.castSucc) (min (u j.succ) sStar) := by
      simp [mid, ha, sStar]
    have hcases : sStar ≤ w r.castSucc ∨ w r.succ ≤ sStar := by
      by_contra hnot
      push Not at hnot
      have hs_lo : u j.castSucc < sStar := lt_of_le_of_lt hlo hnot.1
      have hs_hi : sStar < u j.succ := lt_of_lt_of_le hnot.2 hhi
      have hmid_s : mid j = sStar := by
        rw [hmid_eq, min_eq_right hs_hi.le, max_eq_right hs_lo.le]
      exact hmid_not_between (hmid_s ▸ hnot)
    have hdiff_id : ∀ x : ℝ,
        (a₁ j * x + b₁ j) - (a₂ j * x + b₂ j) = (a₁ j - a₂ j) * (x - sStar) := by
      intro x
      have hne : a₁ j - a₂ j ≠ 0 := sub_ne_zero.mpr ha
      dsimp [sStar]
      field_simp
      ring
    rcases hcases with hleft | hright
    · by_cases hslope : 0 ≤ a₁ j - a₂ j
      · refine ⟨a₁ j, b₁ j, fun s hs1 hs2 ↦ ?_⟩
        rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
          hab₂ j s (hlo.trans hs1) (hs2.trans hhi)]
        refine sup_eq_left.mpr (sub_nonneg.mp ?_)
        rw [hdiff_id]
        exact mul_nonneg hslope (sub_nonneg.mpr (hleft.trans hs1))
      · refine ⟨a₂ j, b₂ j, fun s hs1 hs2 ↦ ?_⟩
        rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
          hab₂ j s (hlo.trans hs1) (hs2.trans hhi)]
        refine sup_eq_right.mpr (sub_nonpos.mp ?_)
        rw [hdiff_id]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hslope)
          (sub_nonneg.mpr (hleft.trans hs1))
    · by_cases hslope : 0 ≤ a₁ j - a₂ j
      · refine ⟨a₂ j, b₂ j, fun s hs1 hs2 ↦ ?_⟩
        rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
          hab₂ j s (hlo.trans hs1) (hs2.trans hhi)]
        refine sup_eq_right.mpr (sub_nonpos.mp ?_)
        rw [hdiff_id]
        exact mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr (hs2.trans hright))
      · refine ⟨a₁ j, b₁ j, fun s hs1 hs2 ↦ ?_⟩
        rw [ContinuousMap.sup_apply, hab₁ j s (hlo.trans hs1) (hs2.trans hhi),
          hab₂ j s (hlo.trans hs1) (hs2.trans hhi)]
        refine sup_eq_left.mpr (sub_nonneg.mp ?_)
        rw [hdiff_id]
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hslope)
          (sub_nonpos.mpr (hs2.trans hright))

end GridHelpers

/-- The Riesz subspace of continuous piecewise linear functions on `[0, 1]`. -/
@[expose] def piecewiseLinearSubmodule : Submodule ℝ C(UnitInterval, ℝ) where
  carrier := {f : C(UnitInterval, ℝ) | IsPiecewiseLinearOnUnit f}
  zero_mem' := isPiecewiseLinearOnUnit_zero
  add_mem' hf hg := isPiecewiseLinearOnUnit_add hf hg
  smul_mem' c _ hf := isPiecewiseLinearOnUnit_smul c hf

lemma piecewiseLinearSubmodule_def :
    (piecewiseLinearSubmodule : Set C(UnitInterval, ℝ)) =
      {f : C(UnitInterval, ℝ) | IsPiecewiseLinearOnUnit f} := rfl

@[simp, grind =]
lemma mem_piecewiseLinearSubmodule_iff {f : C(UnitInterval, ℝ)} :
    f ∈ piecewiseLinearSubmodule ↔ IsPiecewiseLinearOnUnit f := Iff.rfl

/-- The constant function `1` belongs to `piecewiseLinearSubmodule`. -/
theorem one_mem_piecewiseLinearSubmodule :
    (1 : C(UnitInterval, ℝ)) ∈ piecewiseLinearSubmodule :=
  isPiecewiseLinearOnUnit_one

/-- `piecewiseLinearSubmodule` is closed under binary suprema. -/
theorem sup_mem_piecewiseLinearSubmodule {f g : C(UnitInterval, ℝ)}
    (hf : f ∈ piecewiseLinearSubmodule) (hg : g ∈ piecewiseLinearSubmodule) :
    f ⊔ g ∈ piecewiseLinearSubmodule :=
  isPiecewiseLinearOnUnit_sup hf hg

/-- `piecewiseLinearSubmodule` is closed under binary infima. -/
theorem inf_mem_piecewiseLinearSubmodule {f g : C(UnitInterval, ℝ)}
    (hf : f ∈ piecewiseLinearSubmodule) (hg : g ∈ piecewiseLinearSubmodule) :
    f ⊓ g ∈ piecewiseLinearSubmodule := by
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by
    ext t; simp [neg_sup]
  rw [heq]
  exact piecewiseLinearSubmodule.neg_mem
    (sup_mem_piecewiseLinearSubmodule (piecewiseLinearSubmodule.neg_mem hf)
      (piecewiseLinearSubmodule.neg_mem hg))

/-- `piecewiseLinearSubmodule` is closed under lattice modulus `|f|`. -/
theorem abs_mem_piecewiseLinearSubmodule {f : C(UnitInterval, ℝ)}
    (hf : f ∈ piecewiseLinearSubmodule) : |f| ∈ piecewiseLinearSubmodule :=
  sup_mem_piecewiseLinearSubmodule hf (piecewiseLinearSubmodule.neg_mem hf)

/-- The Archimedean real vector lattice of continuous piecewise linear functions on `[0, 1]`. -/
@[expose] def PiecewiseLinearUnit := piecewiseLinearSubmodule

namespace PiecewiseLinearUnit

instance instAddCommGroup : AddCommGroup PiecewiseLinearUnit :=
  inferInstanceAs (AddCommGroup ↥piecewiseLinearSubmodule)

instance instModule : Module ℝ PiecewiseLinearUnit :=
  inferInstanceAs (Module ℝ ↥piecewiseLinearSubmodule)

instance instPartialOrder : PartialOrder PiecewiseLinearUnit :=
  inferInstanceAs (PartialOrder ↥piecewiseLinearSubmodule)

instance instMax : Max PiecewiseLinearUnit :=
  ⟨fun f g ↦ ⟨f.1 ⊔ g.1, sup_mem_piecewiseLinearSubmodule f.2 g.2⟩⟩

instance instMin : Min PiecewiseLinearUnit :=
  ⟨fun f g ↦ ⟨f.1 ⊓ g.1, inf_mem_piecewiseLinearSubmodule f.2 g.2⟩⟩

instance instLattice : Lattice PiecewiseLinearUnit :=
  Subtype.val_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid PiecewiseLinearUnit :=
  inferInstanceAs (IsOrderedAddMonoid ↥piecewiseLinearSubmodule)

instance instPosSMulMono : PosSMulMono ℝ PiecewiseLinearUnit where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg t := mul_le_mul_of_nonneg_left (hfg t) hr

instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup PiecewiseLinearUnit where
  eq_zero_of_forall_nsmul_le a b ha hb h := by
    ext t
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (ha t) (hb t) (fun n ↦ h n t)

instance instOne : One PiecewiseLinearUnit := ⟨⟨1, one_mem_piecewiseLinearSubmodule⟩⟩

@[ext]
theorem ext {f g : PiecewiseLinearUnit} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp, grind =] lemma val_zero : ((0 : PiecewiseLinearUnit).1) = 0 := rfl
@[simp, grind =] lemma val_one : ((1 : PiecewiseLinearUnit).1) = 1 := rfl
@[simp, grind =] lemma val_add (f g : PiecewiseLinearUnit) : (f + g).1 = f.1 + g.1 := rfl
@[simp, grind =] lemma val_neg (f : PiecewiseLinearUnit) : (-f).1 = -f.1 := rfl
@[simp, grind =] lemma val_sub (f g : PiecewiseLinearUnit) : (f - g).1 = f.1 - g.1 := rfl
@[simp, grind =] lemma val_smul (r : ℝ) (f : PiecewiseLinearUnit) : (r • f).1 = r • f.1 := rfl
@[simp, grind =] lemma val_sup (f g : PiecewiseLinearUnit) : (f ⊔ g).1 = f.1 ⊔ g.1 := rfl
@[simp, grind =] lemma val_inf (f g : PiecewiseLinearUnit) : (f ⊓ g).1 = f.1 ⊓ g.1 := rfl
@[simp, grind =] lemma val_abs (f : PiecewiseLinearUnit) : (|f|).1 = |f.1| := rfl
lemma val_le_val {f g : PiecewiseLinearUnit} : f ≤ g ↔ f.1 ≤ g.1 := Iff.rfl
lemma val_lt_val {f g : PiecewiseLinearUnit} : f < g ↔ f.1 < g.1 := Iff.rfl

end PiecewiseLinearUnit

/-- Canonical injective Riesz homomorphism embedding `PiecewiseLinearUnit` into
`C(UnitInterval, ℝ)`. -/
@[expose] def subtypeRieszHom : RieszHom ℝ PiecewiseLinearUnit C(UnitInterval, ℝ) where
  toFun f := f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl

lemma subtypeRieszHom_def :
    subtypeRieszHom =
      { toFun := fun f : PiecewiseLinearUnit ↦ f.1,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_sup' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
lemma subtypeRieszHom_apply (f : PiecewiseLinearUnit) : subtypeRieszHom f = f.1 := rfl

theorem subtypeRieszHom_injective : Function.Injective subtypeRieszHom := Subtype.val_injective

/-! ### Section 2: Coordinate Element `u(t) = t` -/

/-- The coordinate function `t ↦ t` on `[0, 1]` as an element of `C(UnitInterval, ℝ)`. -/
@[expose] def idContUnit : C(UnitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

lemma idContUnit_def : idContUnit = ⟨Subtype.val, continuous_subtype_val⟩ := rfl

@[simp, grind =]
lemma idContUnit_apply (t : UnitInterval) : idContUnit t = t.1 := rfl

/-- The coordinate function `t ↦ t` belongs to `piecewiseLinearSubmodule`. -/
theorem idContUnit_mem_piecewiseLinearSubmodule :
    idContUnit ∈ piecewiseLinearSubmodule := by
  refine ⟨1, Nat.one_pos, ![0, 1], ?_, rfl, rfl, fun i ↦ ⟨1, 0, fun s _ _ ↦ by simp⟩⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- The coordinate element `u(t) = t` inside `PiecewiseLinearUnit`. -/
@[expose] def idUnit : PiecewiseLinearUnit := ⟨idContUnit, idContUnit_mem_piecewiseLinearSubmodule⟩

lemma idUnit_def : idUnit = ⟨idContUnit, idContUnit_mem_piecewiseLinearSubmodule⟩ := rfl

@[simp, grind =]
lemma idUnit_val : idUnit.1 = idContUnit := rfl

@[simp, grind =]
lemma idUnit_apply (t : UnitInterval) : idUnit.1 t = t.1 := rfl

theorem zero_le_idUnit : (0 : PiecewiseLinearUnit) ≤ idUnit := fun t ↦ t.2.1

theorem idUnit_ne_zero : idUnit ≠ 0 := by
  intro h
  have h1 : idUnit.1 unitOne = (0 : PiecewiseLinearUnit).1 unitOne := by rw [h]
  simp at h1

/-! ### Section 3: Majorizing Property and Order Density -/

/-- `piecewiseLinearSubmodule` is majorizing in `C(UnitInterval, ℝ)` since it contains the
constant functions. -/
theorem majorizes_piecewiseLinearSubmodule :
    VectorLattice.Majorizes (piecewiseLinearSubmodule : Set C(UnitInterval, ℝ)) := by
  intro f
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn
    ⟨unitZero, Set.mem_univ _⟩ f.continuous.continuousOn
  refine ⟨(f t₀) • (1 : C(UnitInterval, ℝ)),
    piecewiseLinearSubmodule.smul_mem (f t₀) one_mem_piecewiseLinearSubmodule, fun t ↦ ?_⟩
  simpa using ht₀ (Set.mem_univ t)

/-- `piecewiseLinearSubmodule` is an order-dense subspace of `C(UnitInterval, ℝ)` via piecewise
linear hat functions. -/
theorem isOrderDense_piecewiseLinearSubmodule :
    VectorLattice.IsOrderDense piecewiseLinearSubmodule := by
  intro f hf
  obtain ⟨t₀, ht₀⟩ := (ContinuousMap.lt_def.mp hf).2
  have hf_zero : (0 : C(UnitInterval, ℝ)) t₀ = 0 := rfl
  rw [hf_zero] at ht₀
  set c : ℝ := f t₀ / 2
  have hc : 0 < c := half_pos ht₀
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t₀)) c hc
  let φ : C(UnitInterval, ℝ) :=
    (0 : C(UnitInterval, ℝ)) ⊔
      (c • ((1 : C(UnitInterval, ℝ)) -
        (2 / δ) • |idContUnit - (t₀.1) • (1 : C(UnitInterval, ℝ))|))
  have hφ_mem : φ ∈ piecewiseLinearSubmodule := by
    refine sup_mem_piecewiseLinearSubmodule piecewiseLinearSubmodule.zero_mem ?_
    refine piecewiseLinearSubmodule.smul_mem c
      (piecewiseLinearSubmodule.sub_mem one_mem_piecewiseLinearSubmodule ?_)
    refine piecewiseLinearSubmodule.smul_mem (2 / δ) (abs_mem_piecewiseLinearSubmodule ?_)
    exact piecewiseLinearSubmodule.sub_mem idContUnit_mem_piecewiseLinearSubmodule
      (piecewiseLinearSubmodule.smul_mem t₀.1 one_mem_piecewiseLinearSubmodule)
  have hφ_nonneg : (0 : C(UnitInterval, ℝ)) ≤ φ := le_sup_left
  have hφ_t₀ : φ t₀ = c := by
    simp [φ, max_eq_right hc.le]
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_nonneg fun h0 ↦ by
    have ht : (0 : C(UnitInterval, ℝ)) t₀ = φ t₀ := by rw [h0]
    rw [hf_zero, hφ_t₀] at ht
    linarith
  refine ⟨φ, hφ_mem, hφ_pos, fun t ↦ ?_⟩
  by_cases hdist : |t.1 - t₀.1| < δ / 2
  · have hlt : dist t t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      linarith
    have hft : c < f t := by
      have habs := hcont hlt
      rw [Real.dist_eq, abs_lt] at habs
      dsimp [c] at habs ⊢
      linarith
    have hφ_le_c : φ t ≤ c := by
      simp only [φ, ContinuousMap.sup_apply, ContinuousMap.zero_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.abs_apply, idContUnit_apply,
        smul_eq_mul]
      refine max_le hc.le ?_
      have hsub_le : 1 - 2 / δ * |t.1 - t₀.1 * 1| ≤ 1 := by
        have hpos : 0 ≤ 2 / δ * |t.1 - t₀.1 * 1| := by positivity
        linarith
      nlinarith
    exact hφ_le_c.trans hft.le
  · push Not at hdist
    have hφ_zero : φ t = 0 := by
      simp only [φ, ContinuousMap.sup_apply, ContinuousMap.zero_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.abs_apply, idContUnit_apply,
        smul_eq_mul, max_eq_left_iff]
      have hge : 1 ≤ 2 / δ * |t.1 - t₀.1 * 1| := by
        have hmul : 2 / δ * (δ / 2) ≤ 2 / δ * |t.1 - t₀.1| :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        have hcancel : 2 / δ * (δ / 2) = 1 := by field_simp
        simpa [hcancel] using hmul
      nlinarith
    change φ t ≤ f t
    rw [hφ_zero]
    exact hf.le t

end

end Papers.arxiv_2507_01507
