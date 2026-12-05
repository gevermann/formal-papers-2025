module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Leibniz rings: some basic and structural results", arXiv:2508.17319,
   https://arxiv.org/abs/2508.17319v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17319.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Ideals, Central Series, Leibniz Kernel, Anticenter, and Centers

This module formalizes the structural ideal-theoretic and central-series results from Section 1
of Kurdachenko, Pypka, and Semko (`arXiv:2508.17319v1`) under standard Lean axioms.

## Main declarations

- `prop4_i`–`prop4_viii`, `prop4_vii_top`: Proposition 4 (`LRings.tex`) on sums of
  ideals and subrings, derived subgroups of ideals, lower central series inclusions, and ideal
  persistence of finite lower central series terms.
- `isLeftIdeal_lowerCentralSeriesOrd`, `lowerCentralSeriesOrd_antitone`,
  `lowerCentralSeriesOrd_nat`, `isIdeal_lowerCentralSeriesOrd_nat`,
  `isIdeal_lowerCentralSeriesOrd_omega0`, `isIdeal_lowerCentralSeriesOrd_of_isSymmetricLeibniz`,
  `exists_lowerCentralSeriesOrd_stabilizes`: transfinite lower central series properties and
  hypocenter stabilization (`LRings.tex` lines 160-169). Note that `γ_{ω+1}(L)` need not be a
  two-sided ideal for an arbitrary non-symmetric left Leibniz ring, though it is always a left
  ideal and a subring, and every `γ_α(L)` is a two-sided ideal when `L` is symmetric.
- `prop5_isIdeal_leibnizKernel`, `prop5_quotient_lie_self`, `prop5_quotient_lieRing`,
  `prop5_liezation_equiv`, `prop5_leibnizKernel_le_of_quotient_lie`: Proposition 5
  and comparison with `LeftLeibnizAlgebra.Liezation ℤ L`.
- `prop6_bracket_leibnizKernel_top`, `prop6_isAbelianLeibniz_leibnizKernel`: Proposition 6.
- `prop14_isIdeal_anticenter`: Proposition 14.
- `cor15_derivedIdeal_le_anticenter`, `cor15_lie_of_derivedIdeal_eq_top_of_two_torsionFree`,
  `CounterexampleC15`: Corollary 15, the 2-torsion-free hypothesis needed for
  the Lie-ring conclusion, and the 16-element characteristic-2 counterexample showing necessity.
- `prop16_isLeibnizSubring_rightCenter`, `prop16_isIdeal_leftCenter`, `prop16_isIdeal_center`:
  Proposition 16.
- `prop17_isIdeal_rightCenter`, `prop17_rightCenter_quotient_le_center`,
  `prop17_leftCenter_quotient_le_center`: Proposition 17.

## Formalization Notes

- In `\label{C15}`, the unconditional claim that `L = [L, L]` implies `L` is a Lie ring for a
  symmetric Leibniz ring fails in characteristic `2`, as witnessed by `CounterexampleC15`.
- In the proof of `\label{P4}`(iv), the source text prints `[L, H]` instead of `[H, L]`.
-/

public section

namespace Papers.arxiv_2508_17319

universe u

section IdealsAndLowerCentralSeries

variable {L : Type u} [LeftLeibnizRing L]

/-- The sum `H ⊔ S` of a two-sided ideal `H` and a subring `S` is a subring of `L`. -/
theorem prop4_i {H S : AddSubgroup L} (hH : IsIdeal H) (hS : IsLeibnizSubring S) :
    IsLeibnizSubring (H ⊔ S) := by
  rw [isLeibnizSubring_iff_forall]
  intro x hx y hy
  obtain ⟨h₁, hh₁, s₁, hs₁, rfl⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨h₂, hh₂, s₂, hs₂, rfl⟩ := AddSubgroup.mem_sup.mp hy
  rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add]
  have ha : ⁅h₁, h₂⁆ ∈ H ⊔ S := AddSubgroup.mem_sup_left (hH.lie_mem_right hh₁ h₂)
  have hb : ⁅h₁, s₂⁆ ∈ H ⊔ S := AddSubgroup.mem_sup_left (hH.lie_mem_right hh₁ s₂)
  have hc : ⁅s₁, h₂⁆ ∈ H ⊔ S := AddSubgroup.mem_sup_left (hH.lie_mem_left s₁ hh₂)
  have hd : ⁅s₁, s₂⁆ ∈ H ⊔ S := AddSubgroup.mem_sup_right (hS.lie_mem hs₁ hs₂)
  exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ha hb) (AddSubgroup.add_mem _ hc hd)

/-- If `H` is a two-sided ideal of `L`, then `[H, H]` is a two-sided ideal of `L`. -/
theorem prop4_ii {H : AddSubgroup L} (hH : IsIdeal H) : IsIdeal (subgroupBracket H H) := by
  rw [isIdeal_iff_forall]
  intro z w hw
  refine subgroupBracket_induction (A := H) (B := H)
    (P := fun w ↦ ⁅z, w⁆ ∈ subgroupBracket H H ∧ ⁅w, z⁆ ∈ subgroupBracket H H)
    ?_ ?_ ?_ ?_ hw
  · intro x hx y hy
    constructor
    · rw [LeftLeibnizRing.leibniz_lie]
      exact AddSubgroup.add_mem _
        (lie_mem_subgroupBracket (hH.lie_mem_left z hx) hy)
        (lie_mem_subgroupBracket hx (hH.lie_mem_left z hy))
    · have hrel : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
        eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
      rw [hrel]
      exact AddSubgroup.sub_mem _
        (lie_mem_subgroupBracket hx (hH.lie_mem_right hy z))
        (lie_mem_subgroupBracket hy (hH.lie_mem_right hx z))
  · simp
  · intro u hu
    rw [LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie]
    exact ⟨AddSubgroup.neg_mem _ hu.1, AddSubgroup.neg_mem _ hu.2⟩
  · intro u v hu hv
    rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
    exact ⟨AddSubgroup.add_mem _ hu.1 hv.1, AddSubgroup.add_mem _ hu.2 hv.2⟩

/-- If `H` is a two-sided ideal of `L`, then `[L, H]` is a subring of `L`. -/
theorem prop4_iii {H : AddSubgroup L} (hH : IsIdeal H) :
    IsLeibnizSubring (subgroupBracket ⊤ H) := by
  rw [isLeibnizSubring_iff_forall]
  intro u _ v hv
  exact lie_mem_subgroupBracket trivial ((isLeftIdeal_def H).mp hH.isLeftIdeal hv)

/-- If `H` is a two-sided ideal of `L`, then `[H, L]` is a subring of `L`. -/
theorem prop4_iv {H : AddSubgroup L} (hH : IsIdeal H) :
    IsLeibnizSubring (subgroupBracket H ⊤) := by
  rw [isLeibnizSubring_iff_forall]
  intro u hu v _
  exact lie_mem_subgroupBracket ((isRightIdeal_def H).mp hH.isRightIdeal hu) trivial

/-- If `H` is a two-sided ideal of `L`, then `[L, H] ⊔ [H, L]` is a two-sided ideal of `L`. -/
theorem prop4_v {H : AddSubgroup L} (hH : IsIdeal H) :
    IsIdeal (subgroupBracket ⊤ H ⊔ subgroupBracket H ⊤) := by
  have hle : subgroupBracket ⊤ H ⊔ subgroupBracket H ⊤ ≤ H :=
    sup_le ((isLeftIdeal_def H).mp hH.isLeftIdeal) ((isRightIdeal_def H).mp hH.isRightIdeal)
  rw [isIdeal_iff_forall]
  intro z w hw
  have hwH : w ∈ H := hle hw
  exact ⟨AddSubgroup.mem_sup_left (lie_mem_subgroupBracket trivial hwH),
    AddSubgroup.mem_sup_right (lie_mem_subgroupBracket hwH trivial)⟩

private lemma subLowerCentralSeries_bracket_le :
    ∀ (S : AddSubgroup L) (j k : ℕ), 0 < j → 0 < k →
      subgroupBracket (subLowerCentralSeries L S j) (subLowerCentralSeries L S k) ≤
        subLowerCentralSeries L S (j + k)
  | _, 0, _, hj, _ => (Nat.lt_irrefl 0 hj).elim
  | S, 1, k, _, hk => by
    rw [subLowerCentralSeries_one, Nat.add_comm 1 k, subLowerCentralSeries_succ L S hk]
  | S, j + 2, k, _, hk => by
    have ih := subLowerCentralSeries_bracket_le S (j + 1)
    rw [subLowerCentralSeries_succ L S (Nat.succ_pos j), subgroupBracket_le_iff]
    intro u hu z hz
    refine subgroupBracket_induction (A := S) (B := subLowerCentralSeries L S (j + 1))
      (P := fun u ↦ ⁅u, z⁆ ∈ subLowerCentralSeries L S (j + 2 + k)) ?_ ?_ ?_ ?_ hu
    · intro x hx y hy
      have hrel : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
        eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
      rw [hrel]
      have h1 : ⁅y, z⁆ ∈ subLowerCentralSeries L S (j + 1 + k) :=
        ih k (Nat.succ_pos j) hk (lie_mem_subgroupBracket hy hz)
      have hm1 : ⁅x, ⁅y, z⁆⁆ ∈ subLowerCentralSeries L S (j + 2 + k) := by
        have hpos : 0 < j + 1 + k := Nat.add_pos_left (Nat.succ_pos j) k
        have hsucc : j + 2 + k = (j + 1 + k) + 1 := by omega
        rw [hsucc, subLowerCentralSeries_succ L S hpos]
        exact lie_mem_subgroupBracket hx h1
      have hxz : ⁅x, z⁆ ∈ subLowerCentralSeries L S (k + 1) := by
        rw [subLowerCentralSeries_succ L S hk]
        exact lie_mem_subgroupBracket hx hz
      have hm2 : ⁅y, ⁅x, z⁆⁆ ∈ subLowerCentralSeries L S (j + 2 + k) := by
        have heq : j + 2 + k = j + 1 + (k + 1) := by omega
        rw [heq]
        exact ih (k + 1) (Nat.succ_pos j) (Nat.succ_pos k) (lie_mem_subgroupBracket hy hxz)
      exact AddSubgroup.sub_mem _ hm1 hm2
    · rw [LeftLeibnizRing.zero_lie]; exact AddSubgroup.zero_mem _
    · intro v hv; rw [LeftLeibnizRing.neg_lie]; exact AddSubgroup.neg_mem _ hv
    · intro v w hv hw; rw [LeftLeibnizRing.add_lie]; exact AddSubgroup.add_mem _ hv hw

/-- Bracket inclusion `[γ_j(H), γ_k(H)] ≤ γ_{j+k}(H)` for the lower central series of an
additive subgroup `H`. -/
theorem prop4_vi (H : AddSubgroup L) :
    ∀ j k : ℕ, 0 < j → 0 < k →
      subgroupBracket (subLowerCentralSeries L H j) (subLowerCentralSeries L H k) ≤
        subLowerCentralSeries L H (j + k) :=
  subLowerCentralSeries_bracket_le H

/-- The ambient subgroup lower central series `subLowerCentralSeries L H j` of a subring `H`
coincides with the image in `L` of the intrinsic `lowerCentralSeries H j`. -/
theorem subLowerCentralSeries_eq_map_lowerCentralSeries {H : AddSubgroup L}
    (hH : IsLeibnizSubring H) :
    ∀ j : ℕ, subLowerCentralSeries L H j =
      AddSubgroup.map H.subtype (@lowerCentralSeries H hH.toLeftLeibnizRing j)
  | 0 => by
    let _ : LeftLeibnizRing H := hH.toLeftLeibnizRing
    rw [subLowerCentralSeries_zero, lowerCentralSeries_zero]
    ext x
    simp [AddSubgroup.mem_map]
  | 1 => by
    let _ : LeftLeibnizRing H := hH.toLeftLeibnizRing
    rw [subLowerCentralSeries_one, lowerCentralSeries_one]
    ext x
    simp [AddSubgroup.mem_map]
  | j + 2 => by
    let _ : LeftLeibnizRing H := hH.toLeftLeibnizRing
    have hj1 : 0 < j + 1 := Nat.succ_pos j
    have ih := subLowerCentralSeries_eq_map_lowerCentralSeries hH (j + 1)
    rw [subLowerCentralSeries_succ L H hj1, lowerCentralSeries_succ H hj1, ih]
    refine le_antisymm ?_ ?_
    · rw [subgroupBracket_le_iff]
      intro a ha b hb
      obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.mp hb
      exact AddSubgroup.mem_map.mpr
        ⟨⁅(⟨a, ha⟩ : H), b'⁆, lie_mem_subgroupBracket trivial hb', rfl⟩
    · rintro x ⟨u, hu, rfl⟩
      refine subgroupBracket_induction (A := (⊤ : AddSubgroup H))
        (B := lowerCentralSeries H (j + 1))
        (P := fun u : H ↦ (u : L) ∈ subgroupBracket H
          (AddSubgroup.map H.subtype (lowerCentralSeries H (j + 1)))) ?_ ?_ ?_ ?_ hu
      · intro a _ b hb
        exact lie_mem_subgroupBracket a.2 (AddSubgroup.mem_map_of_mem _ hb)
      · exact AddSubgroup.zero_mem _
      · intro v hv; exact AddSubgroup.neg_mem _ hv
      · intro v w hv hw; exact AddSubgroup.add_mem _ hv hw

/-- Every finite term `subLowerCentralSeries L H j` (`j > 0`) of a two-sided ideal `H` is a
two-sided ideal of `L`. -/
theorem prop4_vii {H : AddSubgroup L} (hH : IsIdeal H) :
    ∀ j : ℕ, 0 < j → IsIdeal (subLowerCentralSeries L H j)
  | 0, hj => (Nat.lt_irrefl 0 hj).elim
  | 1, _ => by rw [subLowerCentralSeries_one]; exact hH
  | j + 2, _ => by
    have hj1 : 0 < j + 1 := Nat.succ_pos j
    have ih : IsIdeal (subLowerCentralSeries L H (j + 1)) := prop4_vii hH (j + 1) hj1
    rw [subLowerCentralSeries_succ L H hj1, isIdeal_iff_forall]
    intro z w hw
    refine subgroupBracket_induction (A := H) (B := subLowerCentralSeries L H (j + 1))
      (P := fun w ↦
        ⁅z, w⁆ ∈ subgroupBracket H (subLowerCentralSeries L H (j + 1)) ∧
          ⁅w, z⁆ ∈ subgroupBracket H (subLowerCentralSeries L H (j + 1)))
      ?_ ?_ ?_ ?_ hw
    · intro x hx y hy
      constructor
      · rw [LeftLeibnizRing.leibniz_lie]
        exact AddSubgroup.add_mem _
          (lie_mem_subgroupBracket (hH.lie_mem_left z hx) hy)
          (lie_mem_subgroupBracket hx (ih.lie_mem_left z hy))
      · have hrel : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
          eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
        rw [hrel]
        have hm1 : ⁅x, ⁅y, z⁆⁆ ∈ subgroupBracket H (subLowerCentralSeries L H (j + 1)) :=
          lie_mem_subgroupBracket hx (ih.lie_mem_right hy z)
        have hm2 : ⁅y, ⁅x, z⁆⁆ ∈ subgroupBracket H (subLowerCentralSeries L H (j + 1)) := by
          rw [← subLowerCentralSeries_succ L H hj1]
          have hxz : ⁅x, z⁆ ∈ subLowerCentralSeries L H 1 := by
            rw [subLowerCentralSeries_one]; exact hH.lie_mem_right hx z
          have hvi := prop4_vi H (j + 1) 1 hj1 Nat.one_pos
          exact hvi (lie_mem_subgroupBracket hy hxz)
        exact AddSubgroup.sub_mem _ hm1 hm2
    · simp
    · intro u hu
      rw [LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie]
      exact ⟨AddSubgroup.neg_mem _ hu.1, AddSubgroup.neg_mem _ hu.2⟩
    · intro u v hu hv
      rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
      exact ⟨AddSubgroup.add_mem _ hu.1 hv.1, AddSubgroup.add_mem _ hu.2 hv.2⟩

variable (L) in
/-- Every positive finite term `lowerCentralSeries L j` is a two-sided ideal of `L`. -/
theorem prop4_vii_top (j : ℕ) (hj : 0 < j) : IsIdeal (lowerCentralSeries L j) := by
  rw [← subLowerCentralSeries_top L j]
  exact prop4_vii (isIdeal_top L) j hj

/-- Iterated lower central series inclusion `γ_j(γ_k(H)) ≤ γ_{j*k}(H)` for an additive subgroup
`H` and positive `j, k`. -/
theorem prop4_viii (H : AddSubgroup L) :
    ∀ j k : ℕ, 0 < j → 0 < k →
      subLowerCentralSeries L (subLowerCentralSeries L H k) j ≤
        subLowerCentralSeries L H (j * k)
  | 0, _, hj, _ => (Nat.lt_irrefl 0 hj).elim
  | 1, k, _, _ => by rw [subLowerCentralSeries_one, Nat.one_mul]
  | j + 2, k, _, hk => by
    have hj1 : 0 < j + 1 := Nat.succ_pos j
    have ih := prop4_viii H (j + 1) k hj1 hk
    rw [subLowerCentralSeries_succ L _ hj1]
    have hmul : (j + 2) * k = k + (j + 1) * k := by ring
    rw [hmul]
    exact (subgroupBracket_mono le_rfl ih).trans
      (prop4_vi H k ((j + 1) * k) hk (Nat.mul_pos hj1 hk))

/-! ### Transfinite lower central series and hypocenter stabilization -/

private lemma isLeftIdeal_subgroupBracket_top {H : AddSubgroup L} (hH : IsLeftIdeal H) :
    IsLeftIdeal (subgroupBracket ⊤ H) := by
  rw [isLeftIdeal_iff_forall]
  intro z w hw
  refine subgroupBracket_induction (A := ⊤) (B := H)
    (P := fun w ↦ ⁅z, w⁆ ∈ subgroupBracket ⊤ H) ?_ ?_ ?_ ?_ hw
  · intro x _ y hy
    rw [LeftLeibnizRing.leibniz_lie]
    exact AddSubgroup.add_mem _ (lie_mem_subgroupBracket trivial hy)
      (lie_mem_subgroupBracket trivial (hH.lie_mem_left z hy))
  · rw [LeftLeibnizRing.lie_zero]; exact AddSubgroup.zero_mem _
  · intro u hu; rw [LeftLeibnizRing.lie_neg]; exact AddSubgroup.neg_mem _ hu
  · intro u v hu hv; rw [LeftLeibnizRing.lie_add]; exact AddSubgroup.add_mem _ hu hv

variable (L) in
/-- Every transfinite term `lowerCentralSeriesOrd L α` is a left ideal of `L`. -/
theorem isLeftIdeal_lowerCentralSeriesOrd (α : Ordinal.{u}) :
    IsLeftIdeal (lowerCentralSeriesOrd L α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [lowerCentralSeriesOrd_zero]; exact (isIdeal_top L).isLeftIdeal
  | add_one o ih =>
    by_cases ho : o = 0
    · subst ho; rw [zero_add, lowerCentralSeriesOrd_one]; exact (isIdeal_top L).isLeftIdeal
    · rw [lowerCentralSeriesOrd_add_one L ho]; exact isLeftIdeal_subgroupBracket_top ih
  | limit o hlim ih =>
    rw [lowerCentralSeriesOrd_limit L hlim, isLeftIdeal_iff_forall]
    intro z x hx
    rw [AddSubgroup.mem_iInf] at hx ⊢
    intro ⟨μ, hμ⟩
    exact (ih μ hμ).lie_mem_left z (hx ⟨μ, hμ⟩)

variable (L) in
/-- Every transfinite term `lowerCentralSeriesOrd L α` is a Leibniz subring of `L`. -/
theorem isLeibnizSubring_lowerCentralSeriesOrd (α : Ordinal.{u}) :
    IsLeibnizSubring (lowerCentralSeriesOrd L α) :=
  (isLeftIdeal_lowerCentralSeriesOrd L α).isLeibnizSubring

variable (L) in
/-- Successor step containment `γ_{α+1}(L) ≤ γ_α(L)`. -/
theorem lowerCentralSeriesOrd_add_one_le (α : Ordinal.{u}) :
    lowerCentralSeriesOrd L (α + 1) ≤ lowerCentralSeriesOrd L α := by
  by_cases hα : α = 0
  · subst hα; rw [zero_add, lowerCentralSeriesOrd_one, lowerCentralSeriesOrd_zero]
  · rw [lowerCentralSeriesOrd_add_one L hα]
    rw [← isLeftIdeal_def]
    exact isLeftIdeal_lowerCentralSeriesOrd L α

variable (L) in
/-- The transfinite lower central series `lowerCentralSeriesOrd L` is antitone. -/
theorem lowerCentralSeriesOrd_antitone : Antitone (lowerCentralSeriesOrd L) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn generalizing α with
  | zero =>
    have hα : α = 0 := le_antisymm hαβ (bot_le : 0 ≤ α)
    subst hα; exact le_rfl
  | add_one o ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · have hαo : α ≤ o := Order.lt_add_one_iff.mp hlt
      exact (lowerCentralSeriesOrd_add_one_le L o).trans (ih hαo)
  | limit o hlim _ =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · rw [lowerCentralSeriesOrd_limit L hlim]
      exact iInf_le _ (⟨α, hlt⟩ : Set.Iio o)

variable (L) in
/-- The transfinite lower central series agrees with `lowerCentralSeries L` on `ℕ`. -/
theorem lowerCentralSeriesOrd_nat (n : ℕ) :
    lowerCentralSeriesOrd L n = lowerCentralSeries L n := by
  induction n with
  | zero => simp [lowerCentralSeriesOrd_zero, lowerCentralSeries_zero]
  | succ k ih =>
    cases k with
    | zero => simp [lowerCentralSeriesOrd_one, lowerCentralSeries_one]
    | succ m =>
      have hk0 : ((m + 1 : ℕ) : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [Nat.cast_succ, lowerCentralSeriesOrd_add_one L hk0, ih,
        lowerCentralSeries_succ L (Nat.succ_pos m)]

variable (L) in
/-- Every finite term `lowerCentralSeriesOrd L n` (`n : ℕ`) is a two-sided ideal of `L`. -/
theorem isIdeal_lowerCentralSeriesOrd_nat (n : ℕ) :
    IsIdeal (lowerCentralSeriesOrd L n) := by
  rw [lowerCentralSeriesOrd_nat]
  cases n with
  | zero => rw [lowerCentralSeries_zero]; exact isIdeal_top L
  | succ k => exact prop4_vii_top L (k + 1) (Nat.succ_pos k)

variable (L) in
/-- Any limit term `lowerCentralSeriesOrd L α` whose predecessors are two-sided ideals is itself
a two-sided ideal of `L`. -/
theorem isIdeal_lowerCentralSeriesOrd_limit {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α)
    (hprev : ∀ μ < α, IsIdeal (lowerCentralSeriesOrd L μ)) :
    IsIdeal (lowerCentralSeriesOrd L α) := by
  rw [lowerCentralSeriesOrd_limit L hlim, isIdeal_iff_forall]
  intro x h hh
  rw [AddSubgroup.mem_iInf] at hh
  exact ⟨AddSubgroup.mem_iInf.mpr fun ⟨μ, hμ⟩ ↦ (hprev μ hμ).lie_mem_left x (hh ⟨μ, hμ⟩),
    AddSubgroup.mem_iInf.mpr fun ⟨μ, hμ⟩ ↦ (hprev μ hμ).lie_mem_right (hh ⟨μ, hμ⟩) x⟩

variable (L) in
/-- The first infinite term `lowerCentralSeriesOrd L ω` is a two-sided ideal of `L`. -/
theorem isIdeal_lowerCentralSeriesOrd_omega0 :
    IsIdeal (lowerCentralSeriesOrd L Ordinal.omega0) :=
  isIdeal_lowerCentralSeriesOrd_limit L Ordinal.isSuccLimit_omega0 fun μ hμ ↦ by
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hμ
    exact isIdeal_lowerCentralSeriesOrd_nat L n

variable (L) in
/-- In a symmetric left Leibniz ring, every transfinite term `lowerCentralSeriesOrd L α` is a
two-sided ideal of `L`. -/
theorem isIdeal_lowerCentralSeriesOrd_of_isSymmetricLeibniz (hsym : IsSymmetricLeibniz L)
    (α : Ordinal.{u}) : IsIdeal (lowerCentralSeriesOrd L α) := by
  rw [isIdeal_iff]
  refine ⟨isLeftIdeal_lowerCentralSeriesOrd L α, ?_⟩
  rw [isRightIdeal_iff_forall]
  intro a ha x
  cases eq_or_ne α 0 with
  | inl h0 => subst h0; rw [lowerCentralSeriesOrd_zero]; trivial
  | inr hne =>
    rcases eq_or_ne α 1 with rfl | hne1
    · rw [lowerCentralSeriesOrd_one]; trivial
    · have hle : lowerCentralSeriesOrd L α ≤ subgroupBracket ⊤ ⊤ := by
        have h0lt : (0 : Ordinal.{u}) < α := pos_iff_ne_zero.mpr hne
        have h1lt : (1 : Ordinal.{u}) < α :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr h0lt) hne1.symm
        have h2le : (2 : Ordinal.{u}) ≤ α := by
          rw [show (2 : Ordinal.{u}) = 1 + 1 from one_add_one_eq_two.symm]
          exact Order.add_one_le_of_lt h1lt
        have hant := lowerCentralSeriesOrd_antitone L h2le
        have h2 : lowerCentralSeriesOrd L (2 : ℕ) = subgroupBracket ⊤ ⊤ := by
          rw [lowerCentralSeriesOrd_nat, lowerCentralSeries_two, derivedIdeal_def]
        exact hant.trans (by simpa using h2.le)
      have ha_der : a ∈ subgroupBracket ⊤ ⊤ := hle ha
      have hcomm : ⁅a, x⁆ = -⁅x, a⁆ := by
        refine subgroupBracket_induction (A := ⊤) (B := ⊤)
          (P := fun a ↦ ⁅a, x⁆ = -⁅x, a⁆) ?_ ?_ ?_ ?_ ha_der
        · intro u _ v _
          rw [prop1_isSymmetricLeibniz_iff.mp hsym u x v, neg_neg]
        · simp
        · intro w hw; simp [LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, hw]
        · intro u v hu hv
          simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, hu, hv]
          abel
      rw [hcomm]
      exact AddSubgroup.neg_mem _ ((isLeftIdeal_lowerCentralSeriesOrd L α).lie_mem_left x ha)

variable (L) in
/-- Stabilization of the transfinite lower central series (existence of the lower hypocenter):
there exists an ordinal `δ ≥ 1` such that `γ_{δ + 1}(L) = γ_δ(L)`. -/
theorem exists_lowerCentralSeriesOrd_stabilizes :
    ∃ δ : Ordinal.{u}, 1 ≤ δ ∧
      lowerCentralSeriesOrd L (δ + 1) = lowerCentralSeriesOrd L δ := by
  let g : Ordinal.{u} → AddSubgroup L := fun α ↦ lowerCentralSeriesOrd L (1 + α)
  let κ : Cardinal.{u} := Order.succ (Cardinal.mk (AddSubgroup L))
  have hnot : ¬ Set.InjOn g (Set.Iio (Cardinal.ord κ)) :=
    Cardinal.not_injective_limitation_set g
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hnot
  obtain ⟨⟨a, _⟩, ⟨b, _⟩, hgab, hne⟩ := hnot
  have hne' : a ≠ b := fun h ↦ hne (Subtype.ext h)
  rcases lt_trichotomy a b with hab | rfl | hba
  · refine ⟨1 + a, le_add_of_nonneg_right (bot_le : 0 ≤ a),
        le_antisymm (lowerCentralSeriesOrd_add_one_le L _) ?_⟩
    have hle : (1 + a) + 1 ≤ 1 + b := by
      rw [add_assoc]
      exact add_le_add_right (Order.add_one_le_of_lt hab) 1
    calc
      lowerCentralSeriesOrd L (1 + a) = lowerCentralSeriesOrd L (1 + b) := hgab
      _ ≤ lowerCentralSeriesOrd L ((1 + a) + 1) := lowerCentralSeriesOrd_antitone L hle
  · exact absurd rfl hne'
  · refine ⟨1 + b, le_add_of_nonneg_right (bot_le : 0 ≤ b),
        le_antisymm (lowerCentralSeriesOrd_add_one_le L _) ?_⟩
    have hle : (1 + b) + 1 ≤ 1 + a := by
      rw [add_assoc]
      exact add_le_add_right (Order.add_one_le_of_lt hba) 1
    calc
      lowerCentralSeriesOrd L (1 + b) = lowerCentralSeriesOrd L (1 + a) := hgab.symm
      _ ≤ lowerCentralSeriesOrd L ((1 + b) + 1) := lowerCentralSeriesOrd_antitone L hle

variable (L) in
/-- The lower hypocenter satisfies `γ_δ(L) = [L, γ_δ(L)]`. -/
theorem exists_lowerCentralSeriesOrd_eq_bracket :
    ∃ δ : Ordinal.{u}, 1 ≤ δ ∧
      lowerCentralSeriesOrd L δ = subgroupBracket ⊤ (lowerCentralSeriesOrd L δ) := by
  obtain ⟨δ, h1δ, hstab⟩ := exists_lowerCentralSeriesOrd_stabilizes L
  have hδ0 : δ ≠ 0 := (zero_lt_one.trans_le h1δ).ne'
  refine ⟨δ, h1δ, ?_⟩
  rw [← lowerCentralSeriesOrd_add_one L hδ0]
  exact hstab.symm

end IdealsAndLowerCentralSeries

/-! ### Propositions 5 and 6: the Leibniz kernel -/

section Kernel

variable {L : Type u} [LeftLeibnizRing L]

/-- **Proposition 5**: the Leibniz kernel `leibnizKernel L` is a two-sided ideal of `L`. -/
theorem prop5_isIdeal_leibnizKernel : IsIdeal (leibnizKernel L) := by
  rw [isIdeal_iff_forall]
  intro x w hw
  rw [leibnizKernel_eq_closure] at hw
  induction hw using AddSubgroup.closure_induction with
  | mem _ ha =>
    rcases ha with ⟨a, rfl⟩
    have hl : ⁅⁅a, a⁆, x⁆ = 0 := LeftLeibnizRing.lie_self_lie a x
    have hr : ⁅x, ⁅a, a⁆⁆ = ⁅x + ⁅a, a⁆, x + ⁅a, a⁆⁆ - ⁅x, x⁆ := by
      have hexp : ⁅x + ⁅a, a⁆, x + ⁅a, a⁆⁆ =
          ⁅x, x⁆ + ⁅x, ⁅a, a⁆⁆ + (⁅⁅a, a⁆, x⁆ + ⁅⁅a, a⁆, ⁅a, a⁆⁆) := by
        simp [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]
      rw [hl, LeftLeibnizRing.lie_self_lie, add_zero, add_zero] at hexp
      exact (eq_sub_of_add_eq' hexp.symm)
    refine ⟨?_, ?_⟩
    · rw [hr]
      exact AddSubgroup.sub_mem _ (lie_self_mem_leibnizKernel _) (lie_self_mem_leibnizKernel _)
    · rw [hl]; exact AddSubgroup.zero_mem _
  | zero => simp
  | add _ _ _ _ hu hv =>
    rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
    exact ⟨AddSubgroup.add_mem _ hu.1 hv.1, AddSubgroup.add_mem _ hu.2 hv.2⟩
  | neg _ _ hu =>
    rw [LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie]
    exact ⟨AddSubgroup.neg_mem _ hu.1, AddSubgroup.neg_mem _ hu.2⟩

/-- In the quotient `L ⧸ leibnizKernel L`, every diagonal bracket vanishes. -/
theorem prop5_quotient_lie_self :
    ∀ q : L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal, ⁅q, q⁆ = 0 := by
  intro q
  induction q using _root_.Quotient.inductionOn' with | _ a =>
  rw [← Quotient.mk_bracket]
  have hmem : ⁅a, a⁆ ∈ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup := by
    rw [IsIdeal.toLeibnizIdeal_toAddSubgroup]
    exact lie_self_mem_leibnizKernel a
  exact (QuotientAddGroup.eq_zero_iff
    (N := (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup) ⁅a, a⁆).mpr hmem

/-- **Proposition 5**: `L ⧸ leibnizKernel L` carries a `LieRing` structure. -/
@[instance_reducible]
def prop5_quotient_lieRing :
    LieRing (L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal) :=
  prop3_toLieRing prop5_quotient_lie_self

private lemma leibnizKernel_ideal_le_ker_mkLiezation :
    (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup ≤
      (LeftLeibnizAlgebra.mkLiezation ℤ L).toLinearMap.toAddMonoidHom.ker := by
  intro x hx
  rw [IsIdeal.toLeibnizIdeal_toAddSubgroup, leibnizKernel_def] at hx
  change LeftLeibnizAlgebra.mkLiezation ℤ L x = 0
  exact LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mpr hx

private lemma leibnizKernel_le_ker_mkQ :
    LeftLeibnizAlgebra.leibnizKernel ℤ L ≤
      LinearMap.ker ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ).toLinearMap := by
  intro x hx
  change (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ x = 0
  rw [LeibnizIdeal.mkQ_apply]
  have hmem : x ∈ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup := by
    rw [IsIdeal.toLeibnizIdeal_toAddSubgroup, leibnizKernel_def]
    exact hx
  exact (QuotientAddGroup.eq_zero_iff
    (N := (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup) x).mpr hmem

/-- Additive equivalence identifying `L ⧸ leibnizKernel L` with `LeftLeibnizAlgebra.Liezation ℤ L`.
-/
def prop5_liezation_equiv :
    (L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal) ≃+
      LeftLeibnizAlgebra.Liezation ℤ L where
  toFun := QuotientAddGroup.lift
    (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup
    (LeftLeibnizAlgebra.mkLiezation ℤ L).toLinearMap.toAddMonoidHom
    leibnizKernel_ideal_le_ker_mkLiezation
  invFun := Submodule.liftQ (LeftLeibnizAlgebra.leibnizKernel ℤ L)
    ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ).toLinearMap
    leibnizKernel_le_ker_mkQ
  left_inv q := by
    induction q using _root_.Quotient.inductionOn' with | _ x =>
    change Submodule.liftQ (LeftLeibnizAlgebra.leibnizKernel ℤ L)
      ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ).toLinearMap
      leibnizKernel_le_ker_mkQ
      (QuotientAddGroup.lift
        (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup
        (LeftLeibnizAlgebra.mkLiezation ℤ L).toLinearMap.toAddMonoidHom
        leibnizKernel_ideal_le_ker_mkLiezation (QuotientAddGroup.mk x)) = _
    rw [QuotientAddGroup.lift_mk]
    change Submodule.liftQ (LeftLeibnizAlgebra.leibnizKernel ℤ L)
      ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ).toLinearMap
      leibnizKernel_le_ker_mkQ (Submodule.Quotient.mk x) = _
    rw [Submodule.liftQ_apply]
    exact LeibnizIdeal.mkQ_apply _ x
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [Submodule.liftQ_apply]
    change QuotientAddGroup.lift _ _ _
      ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ x) = _
    rw [LeibnizIdeal.mkQ_apply]
    rfl
  map_add' q₁ q₂ := map_add _ q₁ q₂

@[simp] theorem prop5_liezation_equiv_apply (x : L) :
    prop5_liezation_equiv
        (Quotient.mk x : L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal) =
      LeftLeibnizAlgebra.mkLiezation ℤ L x := by
  change QuotientAddGroup.lift
    (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.toAddSubgroup
    (LeftLeibnizAlgebra.mkLiezation ℤ L).toLinearMap.toAddMonoidHom
    leibnizKernel_ideal_le_ker_mkLiezation (Quotient.mk x) = _
  rfl

@[simp] theorem prop5_liezation_equiv_symm_apply (x : L) :
    (prop5_liezation_equiv (L := L)).symm (LeftLeibnizAlgebra.mkLiezation ℤ L x) =
      (Quotient.mk x : L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal) := by
  change Submodule.liftQ (LeftLeibnizAlgebra.leibnizKernel ℤ L)
    ((prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ).toLinearMap
    leibnizKernel_le_ker_mkQ (Submodule.Quotient.mk x) = _
  rw [Submodule.liftQ_apply]
  exact LeibnizIdeal.mkQ_apply _ x

@[simp] theorem prop5_liezation_equiv_map_lie
    (q₁ q₂ : L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal) :
    prop5_liezation_equiv ⁅q₁, q₂⁆ = ⁅prop5_liezation_equiv q₁, prop5_liezation_equiv q₂⁆ := by
  induction q₁ using _root_.Quotient.inductionOn' with | _ x =>
  induction q₂ using _root_.Quotient.inductionOn' with | _ y =>
  rw [← Quotient.mk_bracket, prop5_liezation_equiv_apply, prop5_liezation_equiv_apply,
    prop5_liezation_equiv_apply]
  exact (LeftLeibnizAlgebra.mkLiezation ℤ L).map_lie x y

/-- **Proposition 5 (minimality)**: if `H` is an ideal such that `L ⧸ H` satisfies `⁅q, q⁆ = 0`,
then `leibnizKernel L ≤ H`. -/
theorem prop5_leibnizKernel_le_of_quotient_lie {H : AddSubgroup L} (hH : IsIdeal H)
    (hlie : ∀ q : L ⧸ hH.toLeibnizIdeal, ⁅q, q⁆ = 0) :
    leibnizKernel L ≤ H := by
  rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  have hq := hlie (Quotient.mk a)
  rw [← Quotient.mk_bracket] at hq
  rw [← IsIdeal.toLeibnizIdeal_toAddSubgroup (hH := hH)]
  exact (QuotientAddGroup.eq_zero_iff (N := hH.toLeibnizIdeal.toAddSubgroup) ⁅a, a⁆).mp hq

/-- The Leibniz kernel is contained in the left center of `L`. -/
theorem prop6_leibnizKernel_le_leftCenter : leibnizKernel L ≤ leftCenter L := by
  intro u hu
  rw [mem_leftCenter_iff]
  intro y
  rw [leibnizKernel_def] at hu
  exact LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hu y

/-- **Proposition 6**: `[leibnizKernel L, L] = ⊥`. -/
theorem prop6_bracket_leibnizKernel_top : subgroupBracket (leibnizKernel L) ⊤ = ⊥ := by
  rw [eq_bot_iff, subgroupBracket_le_iff]
  intro u hu y _
  rw [AddSubgroup.mem_bot]
  exact mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hu) y

/-- **Proposition 6**: `leibnizKernel L` is an abelian Leibniz ring. -/
theorem prop6_isAbelianLeibniz_leibnizKernel :
    @IsAbelianLeibniz (leibnizKernel L)
      prop5_isIdeal_leibnizKernel.isLeibnizSubring.toLeftLeibnizRing := by
  let _ : LeftLeibnizRing (leibnizKernel L) :=
    prop5_isIdeal_leibnizKernel.isLeibnizSubring.toLeftLeibnizRing
  rw [isAbelianLeibniz_iff]
  intro ⟨a, ha⟩ ⟨b, _⟩
  apply Subtype.ext
  exact mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter ha) b

end Kernel

/-! ### Propositions 14, 16, 17 and Corollary 15 -/

section AnticenterAndCenters

variable {L : Type u} [LeftLeibnizRing L]

/-- **Proposition 14**: the anticenter `anticenter L` is a two-sided ideal of `L`. -/
theorem prop14_isIdeal_anticenter : IsIdeal (anticenter L) := by
  rw [isIdeal_iff_forall]
  intro y a ha
  have hay : ⁅a, y⁆ ∈ anticenter L := by
    rw [mem_anticenter_iff]
    intro x
    have ha' := mem_anticenter_iff.mp ha
    have h1 : ⁅⁅a, y⁆, x⁆ = ⁅a, ⁅y, x⁆⁆ - ⁅y, ⁅a, x⁆⁆ :=
      eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie a y x).symm
    have h2 : -⁅⁅y, x⁆, a⁆ = -⁅y, ⁅x, a⁆⁆ + ⁅x, ⁅y, a⁆⁆ := by
      have hyx := LeftLeibnizRing.leibniz_lie y x a
      have heq : ⁅⁅y, x⁆, a⁆ = ⁅y, ⁅x, a⁆⁆ - ⁅x, ⁅y, a⁆⁆ := eq_sub_of_add_eq hyx.symm
      rw [heq, neg_sub, sub_eq_add_neg, add_comm]
    have h3 : ⁅⁅a, y⁆, x⁆ = -⁅x, ⁅a, y⁆⁆ := by
      calc
        ⁅⁅a, y⁆, x⁆ = ⁅a, ⁅y, x⁆⁆ - ⁅y, ⁅a, x⁆⁆ := h1
        _ = -⁅⁅y, x⁆, a⁆ - ⁅y, ⁅a, x⁆⁆ := by rw [ha' ⁅y, x⁆, neg_neg]
        _ = (-⁅y, ⁅x, a⁆⁆ + ⁅x, ⁅y, a⁆⁆) - ⁅y, ⁅a, x⁆⁆ := by rw [h2]
        _ = -⁅y, ⁅x, a⁆⁆ - ⁅x, ⁅a, y⁆⁆ + ⁅y, ⁅x, a⁆⁆ := by
          rw [ha' y, LeftLeibnizRing.lie_neg, ha' x, LeftLeibnizRing.lie_neg]
          abel
        _ = -⁅x, ⁅a, y⁆⁆ := by abel
    exact neg_eq_iff_eq_neg.mp h3.symm
  have hya : ⁅y, a⁆ ∈ anticenter L := by
    rw [mem_anticenter_iff.mp ha y]
    exact AddSubgroup.neg_mem _ hay
  exact ⟨hya, hay⟩

/-- **Corollary 15 (part 1)**: in a symmetric left Leibniz ring, `[L, L] ≤ anticenter L`. -/
theorem cor15_derivedIdeal_le_anticenter (hsym : IsSymmetricLeibniz L) :
    derivedIdeal L ≤ anticenter L := by
  rw [derivedIdeal_def, subgroupBracket_le_iff]
  intro a _ c _
  rw [mem_anticenter_iff]
  intro b
  exact prop1_isSymmetricLeibniz_iff.mp hsym a b c

/-- **Corollary 15 (part 2, 2-torsion-free case)**: if `L` is symmetric, `derivedIdeal L = ⊤`,
and `L` has no `2`-torsion, then `⁅a, a⁆ = 0` for all `a : L` (hence `L` is a Lie ring). -/
theorem cor15_lie_of_derivedIdeal_eq_top_of_two_torsionFree (hsym : IsSymmetricLeibniz L)
    (hder : derivedIdeal L = ⊤) (htors : ∀ x : L, 2 • x = 0 → x = 0) (a : L) :
    ⁅a, a⁆ = 0 := by
  have ha : a ∈ anticenter L := cor15_derivedIdeal_le_anticenter hsym (hder ▸ AddSubgroup.mem_top a)
  have hneg : ⁅a, a⁆ = -⁅a, a⁆ := mem_anticenter_iff.mp ha a
  have htwo : 2 • ⁅a, a⁆ = 0 := by
    calc
      2 • ⁅a, a⁆ = ⁅a, a⁆ + ⁅a, a⁆ := two_nsmul ⁅a, a⁆
      _ = -⁅a, a⁆ + ⁅a, a⁆ := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel ⁅a, a⁆
  exact htors ⁅a, a⁆ htwo

/-- **Proposition 16(i)**: the right center `rightCenter L` is a subring of `L`. -/
theorem prop16_isLeibnizSubring_rightCenter : IsLeibnizSubring (rightCenter L) := by
  rw [isLeibnizSubring_iff_forall]
  intro a _ b hb
  rw [mem_rightCenter_iff.mp hb a]
  exact AddSubgroup.zero_mem _

/-- **Proposition 16(ii)**: the left center `leftCenter L` is a two-sided ideal of `L`. -/
theorem prop16_isIdeal_leftCenter : IsIdeal (leftCenter L) := by
  rw [isIdeal_iff_forall]
  intro x z hz
  have hz' := mem_leftCenter_iff.mp hz
  constructor
  · rw [mem_leftCenter_iff]
    intro y
    have hrel : ⁅⁅x, z⁆, y⁆ = ⁅x, ⁅z, y⁆⁆ - ⁅z, ⁅x, y⁆⁆ :=
      eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x z y).symm
    rw [hrel, hz' y, hz' ⁅x, y⁆, LeftLeibnizRing.lie_zero, sub_zero]
  · rw [hz' x]
    exact AddSubgroup.zero_mem _

/-- **Proposition 16(iii)**: the two-sided center `center L` is a two-sided ideal of `L`. -/
theorem prop16_isIdeal_center : IsIdeal (center L) := by
  rw [isIdeal_iff_forall]
  intro x z hz
  have hz' := mem_center_iff.mp hz
  rw [(hz' x).2, (hz' x).1]
  exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩

/-- **Proposition 17(i)**: in a symmetric left Leibniz ring, `rightCenter L` is a two-sided
ideal of `L`. -/
theorem prop17_isIdeal_rightCenter (hsym : IsSymmetricLeibniz L) : IsIdeal (rightCenter L) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  have ha' := mem_rightCenter_iff.mp ha
  constructor
  · rw [ha' x]; exact AddSubgroup.zero_mem _
  · rw [mem_rightCenter_iff]
    intro y
    rw [LeftLeibnizRing.leibniz_lie, ha' y, LeftLeibnizRing.zero_lie, zero_add,
      prop1_isSymmetricLeibniz_iff.mp hsym y a x, ha' ⁅y, x⁆, neg_zero]

/-- **Proposition 17(ii)**: in a symmetric left Leibniz ring, `rightCenter L / center L` lies in
`center (L / center L)`. -/
theorem prop17_rightCenter_quotient_le_center (hsym : IsSymmetricLeibniz L) :
    AddSubgroup.map ((prop16_isIdeal_center (L := L)).toLeibnizIdeal.mkQ.toLinearMap.toAddMonoidHom)
        (rightCenter L) ≤
      center (L ⧸ (prop16_isIdeal_center (L := L)).toLeibnizIdeal) := by
  let Z := (prop16_isIdeal_center (L := L)).toLeibnizIdeal
  intro q hq
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hq
  rw [mem_center_iff]
  intro yq
  induction yq using _root_.Quotient.inductionOn' with | _ x =>
  change ⁅(Z.mkQ a : L ⧸ Z), Quotient.mk x⁆ = 0 ∧
    ⁅Quotient.mk x, (Z.mkQ a : L ⧸ Z)⁆ = 0
  rw [LeibnizIdeal.mkQ_apply, ← Quotient.mk_bracket, ← Quotient.mk_bracket]
  have hxa : ⁅x, a⁆ = 0 := mem_rightCenter_iff.mp ha x
  have hax_rc : ⁅a, x⁆ ∈ rightCenter L := (prop17_isIdeal_rightCenter hsym).lie_mem_right ha x
  have hax_anti : ⁅a, x⁆ ∈ anticenter L := by
    apply cor15_derivedIdeal_le_anticenter hsym
    rw [derivedIdeal_def]
    exact lie_mem_subgroupBracket trivial trivial
  have hax : ⁅a, x⁆ ∈ center L := by
    rw [mem_center_iff]
    intro y
    have hyb : ⁅y, ⁅a, x⁆⁆ = 0 := mem_rightCenter_iff.mp hax_rc y
    have hby : ⁅⁅a, x⁆, y⁆ = 0 := by
      have hcomm := mem_anticenter_iff.mp hax_anti y
      rw [hyb] at hcomm
      exact neg_eq_zero.mp hcomm.symm
    exact ⟨hby, hyb⟩
  constructor
  · rw [← IsIdeal.toLeibnizIdeal_toAddSubgroup (hH := prop16_isIdeal_center)] at hax
    exact (QuotientAddGroup.eq_zero_iff (N := Z.toAddSubgroup) ⁅a, x⁆).mpr hax
  · rw [hxa]; rfl

/-- **Proposition 17(iii)**: in a symmetric left Leibniz ring, `leftCenter L / center L` lies in
`center (L / center L)`. -/
theorem prop17_leftCenter_quotient_le_center (hsym : IsSymmetricLeibniz L) :
    AddSubgroup.map ((prop16_isIdeal_center (L := L)).toLeibnizIdeal.mkQ.toLinearMap.toAddMonoidHom)
        (leftCenter L) ≤
      center (L ⧸ (prop16_isIdeal_center (L := L)).toLeibnizIdeal) := by
  let Z := (prop16_isIdeal_center (L := L)).toLeibnizIdeal
  intro q hq
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.mp hq
  rw [mem_center_iff]
  intro yq
  induction yq using _root_.Quotient.inductionOn' with | _ x =>
  change ⁅(Z.mkQ a : L ⧸ Z), Quotient.mk x⁆ = 0 ∧
    ⁅Quotient.mk x, (Z.mkQ a : L ⧸ Z)⁆ = 0
  rw [LeibnizIdeal.mkQ_apply, ← Quotient.mk_bracket, ← Quotient.mk_bracket]
  have hax : ⁅a, x⁆ = 0 := mem_leftCenter_iff.mp ha x
  have hxa_lc : ⁅x, a⁆ ∈ leftCenter L := prop16_isIdeal_leftCenter.lie_mem_left x ha
  have hxa_anti : ⁅x, a⁆ ∈ anticenter L := by
    apply cor15_derivedIdeal_le_anticenter hsym
    rw [derivedIdeal_def]
    exact lie_mem_subgroupBracket trivial trivial
  have hxa : ⁅x, a⁆ ∈ center L := by
    rw [mem_center_iff]
    intro y
    have hby : ⁅⁅x, a⁆, y⁆ = 0 := mem_leftCenter_iff.mp hxa_lc y
    have hyb : ⁅y, ⁅x, a⁆⁆ = 0 := by
      rw [mem_anticenter_iff.mp hxa_anti y, hby, neg_zero]
    exact ⟨hby, hyb⟩
  constructor
  · rw [hax]; rfl
  · rw [← IsIdeal.toLeibnizIdeal_toAddSubgroup (hH := prop16_isIdeal_center)] at hxa
    exact (QuotientAddGroup.eq_zero_iff (N := Z.toAddSubgroup) ⁅x, a⁆).mpr hxa

end AnticenterAndCenters

/-! ### Counterexample to the unconditional Lie clause of Corollary 15 -/

section Counterexample

/-- A 16-element symmetric left Leibniz ring over `ℤ / 2ℤ` with `derivedIdeal = ⊤` that is not
a Lie ring (`⁅⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⁆ = ⟨0, 0, 0, 1⟩ ≠ 0`). -/
@[ext]
structure CounterexampleC15 where
  /-- First coordinate along basis vector `e₁`. -/
  c₁ : ZMod 2
  /-- Second coordinate along basis vector `e₂`. -/
  c₂ : ZMod 2
  /-- Third coordinate along basis vector `e₃`. -/
  c₃ : ZMod 2
  /-- Fourth (central) coordinate along basis vector `e₄`. -/
  c₄ : ZMod 2
  deriving DecidableEq

namespace CounterexampleC15

/-- Zero element of `CounterexampleC15`. -/
instance instZero : Zero CounterexampleC15 := ⟨⟨0, 0, 0, 0⟩⟩
/-- Addition on `CounterexampleC15`. -/
instance instAdd : Add CounterexampleC15 :=
  ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃, x.c₄ + y.c₄⟩⟩
/-- Negation on `CounterexampleC15`. -/
instance instNeg : Neg CounterexampleC15 := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃, -x.c₄⟩⟩
/-- Subtraction on `CounterexampleC15`. -/
instance instSub : Sub CounterexampleC15 :=
  ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃, x.c₄ - y.c₄⟩⟩

@[simp] theorem zero_c₁ : (0 : CounterexampleC15).c₁ = 0 := rfl
@[simp] theorem zero_c₂ : (0 : CounterexampleC15).c₂ = 0 := rfl
@[simp] theorem zero_c₃ : (0 : CounterexampleC15).c₃ = 0 := rfl
@[simp] theorem zero_c₄ : (0 : CounterexampleC15).c₄ = 0 := rfl
@[simp] theorem add_c₁ (x y : CounterexampleC15) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : CounterexampleC15) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem add_c₃ (x y : CounterexampleC15) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp] theorem add_c₄ (x y : CounterexampleC15) : (x + y).c₄ = x.c₄ + y.c₄ := rfl
@[simp] theorem neg_c₁ (x : CounterexampleC15) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ (x : CounterexampleC15) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem neg_c₃ (x : CounterexampleC15) : (-x).c₃ = -x.c₃ := rfl
@[simp] theorem neg_c₄ (x : CounterexampleC15) : (-x).c₄ = -x.c₄ := rfl
@[simp] theorem sub_c₁ (x y : CounterexampleC15) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem sub_c₂ (x y : CounterexampleC15) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] theorem sub_c₃ (x y : CounterexampleC15) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp] theorem sub_c₄ (x y : CounterexampleC15) : (x - y).c₄ = x.c₄ - y.c₄ := rfl

/-- Additive commutative group structure on `CounterexampleC15`. -/
instance instAddCommGroup : AddCommGroup CounterexampleC15 where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Bracket operation on `CounterexampleC15` given by cross-product in the first three coordinates
plus the symmetric bilinear cocycle `x₁ y₁ + x₂ y₂` into the central fourth coordinate. -/
instance instBracket : Bracket CounterexampleC15 CounterexampleC15 :=
  ⟨fun x y ↦
    ⟨x.c₂ * y.c₃ + x.c₃ * y.c₂,
     x.c₃ * y.c₁ + x.c₁ * y.c₃,
     x.c₁ * y.c₂ + x.c₂ * y.c₁,
     x.c₁ * y.c₁ + x.c₂ * y.c₂⟩⟩

@[simp] theorem bracket_c₁ (x y : CounterexampleC15) :
    ⁅x, y⁆.c₁ = x.c₂ * y.c₃ + x.c₃ * y.c₂ := rfl
@[simp] theorem bracket_c₂ (x y : CounterexampleC15) :
    ⁅x, y⁆.c₂ = x.c₃ * y.c₁ + x.c₁ * y.c₃ := rfl
@[simp] theorem bracket_c₃ (x y : CounterexampleC15) :
    ⁅x, y⁆.c₃ = x.c₁ * y.c₂ + x.c₂ * y.c₁ := rfl
@[simp] theorem bracket_c₄ (x y : CounterexampleC15) :
    ⁅x, y⁆.c₄ = x.c₁ * y.c₁ + x.c₂ * y.c₂ := rfl

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

/-- Left Leibniz ring instance on `CounterexampleC15`. -/
instance instLeftLeibnizRing : LeftLeibnizRing CounterexampleC15 where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  leibniz_lie x y z := by
    ext
    · simp only [bracket_c₁, bracket_c₂, bracket_c₃, add_c₁]
      ring_nf
      simp [zmod2_two_eq_zero]
    · simp only [bracket_c₁, bracket_c₂, bracket_c₃, add_c₂]
      ring_nf
      simp [zmod2_two_eq_zero]
    · simp only [bracket_c₁, bracket_c₂, bracket_c₃, add_c₃]
      ring_nf
      simp [zmod2_two_eq_zero]
    · simp only [bracket_c₁, bracket_c₂, bracket_c₄, add_c₄]
      ring_nf
      simp [zmod2_two_eq_zero]

end CounterexampleC15

/-- `CounterexampleC15` is a symmetric left Leibniz ring. -/
theorem counterexampleC15_isSymmetricLeibniz : IsSymmetricLeibniz CounterexampleC15 := by
  rw [prop1_isSymmetricLeibniz_iff]
  intro a b c
  have hsym : ∀ u v : CounterexampleC15, ⁅u, v⁆ = ⁅v, u⁆ := fun u v ↦ by
    ext <;> simp only [CounterexampleC15.bracket_c₁, CounterexampleC15.bracket_c₂,
      CounterexampleC15.bracket_c₃, CounterexampleC15.bracket_c₄] <;> ring
  have hneg : ∀ u : CounterexampleC15, -u = u := fun u ↦ by
    ext <;> simp [ZMod.neg_eq_self_mod_two]
  rw [hneg, hsym]

/-- The derived ideal `[L, L]` of `CounterexampleC15` equals all of `CounterexampleC15`. -/
theorem counterexampleC15_derivedIdeal_eq_top :
    derivedIdeal CounterexampleC15 = ⊤ := by
  rw [eq_top_iff, derivedIdeal_def]
  intro x _
  let e₁ : CounterexampleC15 := ⟨1, 0, 0, 0⟩
  let e₂ : CounterexampleC15 := ⟨0, 1, 0, 0⟩
  let e₃ : CounterexampleC15 := ⟨0, 0, 1, 0⟩
  let e₄ : CounterexampleC15 := ⟨0, 0, 0, 1⟩
  have he₁ : e₁ ∈ subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    have h : ⁅e₂, e₃⁆ = e₁ := by ext <;> decide
    rw [← h]; exact lie_mem_subgroupBracket trivial trivial
  have he₂ : e₂ ∈ subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    have h : ⁅e₃, e₁⁆ = e₂ := by ext <;> decide
    rw [← h]; exact lie_mem_subgroupBracket trivial trivial
  have he₃ : e₃ ∈ subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    have h : ⁅e₁, e₂⁆ = e₃ := by ext <;> decide
    rw [← h]; exact lie_mem_subgroupBracket trivial trivial
  have he₄ : e₄ ∈ subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    have h : ⁅e₁, e₁⁆ = e₄ := by ext <;> decide
    rw [← h]; exact lie_mem_subgroupBracket trivial trivial
  have hz : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  have h1 : (⟨x.c₁, 0, 0, 0⟩ : CounterexampleC15) ∈
      subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    rcases hz x.c₁ with hr | hr
    · rw [hr]; exact AddSubgroup.zero_mem _
    · rw [hr]; exact he₁
  have h2 : (⟨0, x.c₂, 0, 0⟩ : CounterexampleC15) ∈
      subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    rcases hz x.c₂ with hr | hr
    · rw [hr]; exact AddSubgroup.zero_mem _
    · rw [hr]; exact he₂
  have h3 : (⟨0, 0, x.c₃, 0⟩ : CounterexampleC15) ∈
      subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    rcases hz x.c₃ with hr | hr
    · rw [hr]; exact AddSubgroup.zero_mem _
    · rw [hr]; exact he₃
  have h4 : (⟨0, 0, 0, x.c₄⟩ : CounterexampleC15) ∈
      subgroupBracket (⊤ : AddSubgroup CounterexampleC15) ⊤ := by
    rcases hz x.c₄ with hr | hr
    · rw [hr]; exact AddSubgroup.zero_mem _
    · rw [hr]; exact he₄
  have hx : x = (⟨x.c₁, 0, 0, 0⟩ : CounterexampleC15) + ⟨0, x.c₂, 0, 0⟩ +
      ⟨0, 0, x.c₃, 0⟩ + ⟨0, 0, 0, x.c₄⟩ := by ext <;> simp
  rw [hx]
  exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ h1 h2) h3) h4

/-- `CounterexampleC15` is not a Lie ring: `⁅⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⁆ ≠ 0`. -/
theorem counterexampleC15_exists_lie_self_ne_zero :
    ∃ a : CounterexampleC15, ⁅a, a⁆ ≠ 0 :=
  ⟨⟨1, 0, 0, 0⟩, fun h ↦ by
    have h4 := congrArg CounterexampleC15.c₄ h
    revert h4; decide⟩

/-- Consequently, `CounterexampleC15` admits no compatible `LieRing` structure. -/
theorem counterexampleC15_not_lieRing :
    ¬ ∃ inst : LieRing CounterexampleC15,
      inst.toAddCommGroup = CounterexampleC15.instLeftLeibnizRing.toAddCommGroup ∧
        inst.toBracket = CounterexampleC15.instLeftLeibnizRing.toBracket := by
  rw [← prop3_lieRing_iff]
  push Not
  exact counterexampleC15_exists_lie_self_ne_zero

end Counterexample

end Papers.arxiv_2508_17319
