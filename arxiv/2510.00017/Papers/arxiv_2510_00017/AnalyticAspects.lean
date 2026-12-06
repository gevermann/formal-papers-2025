module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Exponential
   Congruence Symbol", arXiv:2510.00017 (v1), https://arxiv.org/abs/2510.00017. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZMod
public import Papers.arxiv_2510_00017.GroupAndGalois

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Analytic Aspects: Generalized Characters, Exponential Sums, and Dirichlet Series

This module formalizes Section 6 of Es-said En-naoui, *The Exponential Congruence Symbol*
(`arXiv:2510.00017v1`).

## Main declarations

- `Papers.«arxiv-2510.00017».chiK` and `chiKC`: the residue-class functions `ZMod n → ℤ` and
  `ZMod n → ℂ` induced by `(a / n)_k`.
- `Papers.«arxiv-2510.00017».chiK_mul_of_mem_kSignSubgroup`,
  `chiK_mul_of_mem_kSignSubgroup_left`, and `chiK_mul_of_mem_kSignSubgroup_right`: restricted
  multiplicativity of `chiK` on `kSignSubgroup n k`.
- `Papers.«arxiv-2510.00017».dirichletCharOfKSign` and `dirichletCharOfKSign_apply`: when
  `kSignSubgroup n k = ⊤` (`[NeZero n]`, `1 ≤ k`), `chiKC n k` defines a `DirichletCharacter ℂ n`.
- `Papers.«arxiv-2510.00017».legendreDirichletChar` and `legendreDirichletChar_apply`: for an odd
  prime `p`, the Dirichlet character `DirichletCharacter ℂ p` coinciding with
  `chiKC p ((p - 1) / 2)`.
- `Papers.«arxiv-2510.00017».sum_expCongSym_eq_zero`, `sum_expCongSym_eq_zero_of_nonempty`, and
  `sum_chiKC_eq_zero`: orthogonality relations `∑ a : ZMod n, expCongSym (a.val : ℤ) n k = 0` and
  `∑ a : ZMod n, chiKC n k a = 0` when `[NeZero n]`, `1 ≤ k`, and `R_{-1}` is nonempty.
- `Papers.«arxiv-2510.00017».weightedExpSum`, `weightedExpSum_eq_sub`, and
  `norm_weightedExpSum_le`: decomposition and upper bound `‖S(m)‖ ≤ |R_1| + |R_{-1}| ≤ φ(n)`.
- `Papers.«arxiv-2510.00017».chiKLSeries`, `LSeriesSummable_chiKC`,
  `chiKLSeries_legendre_eq_LFunction`, `chiKLSeries_legendre_eulerProduct`,
  `chiKLSeries_eq_LFunction_of_kSign_top`, and `chiKLSeries_eulerProduct_of_kSign_top`: convergence
  for `1 < s.re`, coincidence with `DirichletCharacter.LFunction`, and Euler products in the
  Legendre and `kSignSubgroup n k = ⊤` cases.
- `Papers.«arxiv-2510.00017».ZMod_LFunction_chiKC_eq`, `differentiable_ZMod_LFunction_chiKC`, and
  `ZMod_completedLFunction_chiKC_one_sub`: analytic continuation and even-`k` functional equation
  for `ZMod.LFunction (chiKC n k)` and `ZMod.completedLFunction (chiKC n k)`.
- `Papers.«arxiv-2510.00017».completedChiKLSeries`, `ZetaTypeFunctionalEquation`, and
  `zetaTypeFunctionalEquation_one_one`: statement of Conjecture 6.6 (`Zeta-Type Relation`)
  requiring a globally meromorphic continuation `Meromorphic Λ` of `completedChiKLSeries n k`
  satisfying `Λ s = W * Λ (1 - s)`, together with non-vacuity at `(n, k) = (1, 1)`.

## Source correspondence

- Theorem 6.1 (`Symbol as a Generalized Character`, `New_symbol.tex`, lines 609–626) and
  Corollary 6.1 (lines 628–631)
- Theorem 6.2 (`Orthogonality Relation`, lines 633–645)
- Theorem 6.3 (`Weighted Exponential Sum`, lines 650–662)
- Theorem 6.4 (`Bound on Symbolic Exponential Sum`, lines 664–676)
- Theorem 6.5 (`Dirichlet Series Representation`, lines 681–695)
- Conjecture 6.6 (`Zeta-Type Relation`, lines 697–707)
-/

public section

namespace Papers.arxiv_2510_00017

open Complex Finset
open scoped LSeries.notation ZMod

/-! ### Generalized Characters -/

/-- The integer-valued residue function `χ_k : ZMod n → ℤ` induced by `expCongSym`. -/
@[expose]
def chiK (n k : ℕ) (x : ZMod n) : ℤ :=
  expCongSym (x.val : ℤ) n k

/-- Unfolding equation for `chiK`. -/
theorem chiK_def (n k : ℕ) (x : ZMod n) :
    chiK n k x = expCongSym (x.val : ℤ) n k := rfl

/-- The complex-valued residue function `χ_k : ZMod n → ℂ` induced by `expCongSym`. -/
@[expose]
def chiKC (n k : ℕ) (x : ZMod n) : ℂ :=
  (chiK n k x : ℂ)

/-- Unfolding equation for `chiKC`. -/
theorem chiKC_def (n k : ℕ) (x : ZMod n) :
    chiKC n k x = (chiK n k x : ℂ) := rfl

/-- On any integer `a : ℤ` (`[NeZero n]`), `chiK n k (a : ZMod n)` equals `expCongSym a n k`. -/
@[simp]
theorem chiK_intCast (n k : ℕ) [NeZero n] (a : ℤ) :
    chiK n k (a : ZMod n) = expCongSym a n k := by
  rw [chiK_def, expCongSym_def, expCongSym_def, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- On any natural number `m : ℕ` (`[NeZero n]`), `chiK n k (m : ZMod n)` equals
`expCongSym m n k`. -/
@[simp]
theorem chiK_natCast (n k m : ℕ) [NeZero n] :
    chiK n k (m : ZMod n) = expCongSym m n k := by
  have hm : ((m : ℤ) : ZMod n) = (m : ZMod n) := Int.cast_natCast m
  rw [← hm, chiK_intCast]

/-- On a unit `u : (ZMod n)ˣ` (`[NeZero n]`), `chiK n k u` agrees with `unitExpCongSym u k`. -/
@[simp]
theorem chiK_units (n k : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    chiK n k (u : ZMod n) = unitExpCongSym u k := by
  rw [chiK_def]
  exact expCongSym_eq_unitExpCongSym (u.val.val : ℤ) u
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) k

/-- `chiK n k` evaluates to `1` at `1`. -/
@[simp]
theorem chiK_one (n k : ℕ) : chiK n k 1 = 1 := by
  rw [chiK_def]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [expCongSym_def]
    simp
  · have : NeZero n := ⟨hn⟩
    rw [← chiK_def, ← Int.cast_one, chiK_intCast, expCongSym_one_left]

/-- For `[NeZero n]` and `1 ≤ k`, `chiK n k x = 0` whenever `¬ IsUnit x`. -/
theorem chiK_eq_zero_of_not_isUnit {n k : ℕ} [NeZero n] (hk : 1 ≤ k) {x : ZMod n}
    (hx : ¬ IsUnit x) : chiK n k x = 0 := by
  by_contra hne
  rw [chiK_def] at hne
  have hu : IsUnit (((x.val : ℤ)) : ZMod n) := isUnit_of_expCongSym_ne_zero hk hne
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hu
  exact hx hu

/-- Restricted multiplicativity of `chiK`: for `[NeZero n]` and units `u, v ∈ kSignSubgroup n k`,
`chiK n k (u * v) = chiK n k u * chiK n k v`. -/
theorem chiK_mul_of_mem_kSignSubgroup {n : ℕ} [NeZero n] (k : ℕ)
    {u v : (ZMod n)ˣ} (hu : u ∈ kSignSubgroup n k) (hv : v ∈ kSignSubgroup n k) :
    chiK n k ((u : ZMod n) * (v : ZMod n)) = chiK n k u * chiK n k v := by
  rw [← Units.val_mul, chiK_units, chiK_units, chiK_units]
  exact unitExpCongSym_mul_of_mem_kSignSubgroup k hu hv

/-- Restricted left-factor multiplicativity of `chiK`: for `[NeZero n]` and `u ∈ kSignSubgroup n k`,
`chiK n k (u * v) = chiK n k u * chiK n k v` for every unit `v : (ZMod n)ˣ`. -/
theorem chiK_mul_of_mem_kSignSubgroup_left {n : ℕ} [NeZero n] (k : ℕ)
    {u v : (ZMod n)ˣ} (hu : u ∈ kSignSubgroup n k) :
    chiK n k ((u : ZMod n) * (v : ZMod n)) = chiK n k u * chiK n k v := by
  have hu' : (((u : ZMod n).val : ℤ) : ZMod n) ^ k = 1 ∨
      (((u : ZMod n).val : ℤ) : ZMod n) ^ k = -1 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rcases mem_kSignSubgroup_iff.mp hu with h1 | hneg
    · exact Or.inl (by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])
    · exact Or.inr (by rw [← Units.val_pow_eq_pow_val, hneg, Units.val_neg, Units.val_one])
  have hmul :
      ((u : ZMod n) * (v : ZMod n)) =
        ((((u : ZMod n).val : ℤ) * ((v : ZMod n).val : ℤ) : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hmul, chiK_intCast, expCongSym_mul_of_kSign_left k hu', chiK_def, chiK_def]

/-- Restricted right-factor multiplicativity of `chiK`: for `[NeZero n]` and
`v ∈ kSignSubgroup n k`, `chiK n k (u * v) = chiK n k u * chiK n k v` for every unit
`u : (ZMod n)ˣ`. -/
theorem chiK_mul_of_mem_kSignSubgroup_right {n : ℕ} [NeZero n] (k : ℕ)
    {u v : (ZMod n)ˣ} (hv : v ∈ kSignSubgroup n k) :
    chiK n k ((u : ZMod n) * (v : ZMod n)) = chiK n k u * chiK n k v := by
  rw [mul_comm (u : ZMod n) (v : ZMod n), mul_comm (chiK n k u) (chiK n k v)]
  exact chiK_mul_of_mem_kSignSubgroup_left k hv

/-- When `[NeZero n]`, `1 ≤ k`, and every unit lies in `kSignSubgroup n k`
(`kSignSubgroup n k = ⊤`), `chiKC n k` defines a Dirichlet character `DirichletCharacter ℂ n`. -/
def dirichletCharOfKSign {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hall : kSignSubgroup n k = ⊤) : DirichletCharacter ℂ n where
  toFun := chiKC n k
  map_one' := by simp [chiKC_def]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        have hu : u ∈ kSignSubgroup n k := hall ▸ Subgroup.mem_top u
        simp only [chiKC_def, ← Int.cast_mul]
        exact congrArg Int.cast (chiK_mul_of_mem_kSignSubgroup_left k hu)
      · have hab : ¬ IsUnit (a * b) := fun h ↦ hb (isUnit_of_mul_isUnit_right h)
        simp [chiKC_def, chiK_eq_zero_of_not_isUnit hk hb, chiK_eq_zero_of_not_isUnit hk hab]
    · have hab : ¬ IsUnit (a * b) := fun h ↦ ha (isUnit_of_mul_isUnit_left h)
      simp [chiKC_def, chiK_eq_zero_of_not_isUnit hk ha, chiK_eq_zero_of_not_isUnit hk hab]
  map_nonunit' a ha := by
    simp [chiKC_def, chiK_eq_zero_of_not_isUnit hk ha]

/-- Evaluation of `dirichletCharOfKSign` on `a : ZMod n`. -/
@[simp]
theorem dirichletCharOfKSign_apply {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hall : kSignSubgroup n k = ⊤) (a : ZMod n) :
    dirichletCharOfKSign hk hall a = chiKC n k a := by rfl

/-- For an odd prime `p`, the map `x ↦ chiKC p ((p - 1) / 2) x` defines a Dirichlet character
`DirichletCharacter ℂ p`. -/
def legendreDirichletChar (p : ℕ) [Fact p.Prime] (hp : Odd p) : DirichletCharacter ℂ p where
  toFun := chiKC p ((p - 1) / 2)
  map_one' := by simp [chiKC_def]
  map_mul' a b := by
    simp only [chiKC_def, ← Int.cast_mul]
    congr 1
    have hmod : (((a * b).val : ℤ)) ≡ (a.val : ℤ) * (b.val : ℤ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [chiK_def, chiK_def, chiK_def, expCongSym_congr hmod ((p - 1) / 2),
      expCongSym_eq_legendreSym p hp, expCongSym_eq_legendreSym p hp,
      expCongSym_eq_legendreSym p hp, legendreSym.mul]
  map_nonunit' a ha := by
    have hk : 1 ≤ (p - 1) / 2 := by
      have hp2 : 2 ≤ p := (@Fact.out (Nat.Prime p) _).two_le
      obtain ⟨m, rfl⟩ := hp
      omega
    simp [chiKC_def, chiK_eq_zero_of_not_isUnit hk ha]

@[simp]
theorem legendreDirichletChar_apply (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ZMod p) :
    legendreDirichletChar p hp a = chiKC p ((p - 1) / 2) a := by rfl

/-! ### Orthogonality Relation and Symbolic Exponential Sums -/

private lemma sum_zmod_eq_sum_units {n : ℕ} [NeZero n] {k : ℕ} (hk : 1 ≤ k) (f : ZMod n → ℂ) :
    ∑ a : ZMod n, (chiKC n k a) * f a =
      ∑ u : (ZMod n)ˣ, (unitExpCongSym u k : ℂ) * f (u : ZMod n) := by
  classical
  have hsplit :
      ∑ a : ZMod n, (chiKC n k a) * f a =
        ∑ a ∈ Finset.univ.filter (fun x : ZMod n ↦ IsUnit x), (chiKC n k a) * f a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_not
    simp [chiKC_def, chiK_eq_zero_of_not_isUnit hk ha_not]
  rw [hsplit]
  refine Finset.sum_bij (fun a ha ↦ (Finset.mem_filter.mp ha).2.unit) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := congr_arg Units.val h
    simpa [IsUnit.unit_spec] using h1
  · intro u _
    refine ⟨(u : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, ?_⟩
    exact Units.ext (IsUnit.unit_spec u.isUnit)
  · intro a ha
    let u := (Finset.mem_filter.mp ha).2.unit
    have hspec : (u : ZMod n) = a := IsUnit.unit_spec (Finset.mem_filter.mp ha).2
    rw [chiKC_def]
    conv_lhs => arg 1; arg 1; rw [← hspec]
    rw [chiK_units]
    change (unitExpCongSym u k : ℂ) * f a = (unitExpCongSym u k : ℂ) * f (u : ZMod n)
    rw [hspec]

private lemma three_le_of_resNeg_nonempty {n k : ℕ} [NeZero n]
    (hne : (resNeg n k).Nonempty) : 3 ≤ n := by
  obtain ⟨g, hg⟩ := hne
  rw [mem_resNeg_iff, unitExpCongSym_def] at hg
  by_cases h1 : g ^ k = 1
  · simp [h1] at hg
  · by_cases hneg : g ^ k = -1
    · have hne1 : (1 : ZMod n) ≠ -1 := fun h ↦ h1 (hneg.trans (Units.ext h).symm)
      have hn0 : n ≠ 0 := NeZero.ne n
      have hn1 : n ≠ 1 := by
        rintro rfl
        exact hne1 (Subsingleton.elim _ _)
      have hn2 : n ≠ 2 := by
        rintro rfl
        exact hne1 (by decide)
      omega
    · simp [h1, hneg] at hg

/-- Theorem 6.2 (`Orthogonality Relation`, two-sided nonemptiness form): for `[NeZero n]` and
`1 ≤ k`, if both `R_1` (`resPos n k`) and `R_{-1}` (`resNeg n k`) are nonempty, then
`∑ a : ZMod n, expCongSym (a.val : ℤ) n k = 0`. -/
theorem sum_expCongSym_eq_zero_of_nonempty {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hpos : (resPos n k).Nonempty) (hne : (resNeg n k).Nonempty) :
    ∑ a : ZMod n, expCongSym (a.val : ℤ) n k = 0 := by
  have hn : 3 ≤ n := three_le_of_resNeg_nonempty hne
  have hC : (∑ a : ZMod n, (expCongSym (a.val : ℤ) n k : ℂ)) = 0 := by
    have h1 : (∑ a : ZMod n, (expCongSym (a.val : ℤ) n k : ℂ)) =
        ∑ a : ZMod n, chiKC n k a * 1 := by
      simp [chiKC_def, chiK_def]
    rw [h1, sum_zmod_eq_sum_units hk (fun _ ↦ (1 : ℂ))]
    simp only [mul_one]
    have hpart :
        ∑ u : (ZMod n)ˣ, (unitExpCongSym u k : ℂ) =
          (∑ u ∈ resPos n k, (unitExpCongSym u k : ℂ)) +
            (∑ u ∈ resNeg n k, (unitExpCongSym u k : ℂ)) +
            (∑ u ∈ resZero n k, (unitExpCongSym u k : ℂ)) := by
      obtain ⟨hd12, hd10, hd20⟩ := resPart_pairwiseDisjoint n k
      have hd12_0 : Disjoint (resPos n k ∪ resNeg n k) (resZero n k) :=
        Finset.disjoint_union_left.mpr ⟨hd10, hd20⟩
      rw [← resPart_union n k, Finset.sum_union hd12_0, Finset.sum_union hd12]
    rw [hpart]
    have hpos_sum : ∑ u ∈ resPos n k, (unitExpCongSym u k : ℂ) = ((resPos n k).card : ℂ) := by
      have hcongr : ∑ u ∈ resPos n k, (unitExpCongSym u k : ℂ) = ∑ _u ∈ resPos n k, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [mem_resPos_iff.mp hu]
        norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg_sum : ∑ u ∈ resNeg n k, (unitExpCongSym u k : ℂ) = -((resNeg n k).card : ℂ) := by
      have hcongr :
          ∑ u ∈ resNeg n k, (unitExpCongSym u k : ℂ) = ∑ _u ∈ resNeg n k, (-1 : ℂ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [mem_resNeg_iff.mp hu]
        norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hzero_sum : ∑ u ∈ resZero n k, (unitExpCongSym u k : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [mem_resZero_iff.mp hu]
      norm_num
    obtain ⟨u₀, hu₀⟩ := hpos
    obtain ⟨g, hg⟩ := hne
    rw [mem_resPos_iff, unitExpCongSym_eq_one_iff] at hu₀
    rw [mem_resNeg_iff, unitExpCongSym_eq_neg_one_iff hn] at hg
    have hcard_eq : (resNeg n k).card = (resPos n k).card := by
      refine Finset.card_bij (fun u _ ↦ u₀ * g⁻¹ * u) ?_ ?_ ?_
      · intro u hu
        rw [mem_resNeg_iff, unitExpCongSym_eq_neg_one_iff hn] at hu
        rw [mem_resPos_iff, unitExpCongSym_eq_one_iff, mul_pow, mul_pow, inv_pow, hu₀, hg, hu,
          inv_neg, inv_one, one_mul, neg_mul_neg, one_mul]
      · intro u₁ _ u₂ _ h
        exact mul_left_cancel h
      · intro v hv
        rw [mem_resPos_iff, unitExpCongSym_eq_one_iff] at hv
        refine ⟨g * u₀⁻¹ * v, ?_, by group⟩
        rw [mem_resNeg_iff, unitExpCongSym_eq_neg_one_iff hn, mul_pow, mul_pow, inv_pow, hg, hu₀,
          hv, inv_one, mul_one, mul_one]
    rw [hpos_sum, hneg_sum, hzero_sum, hcard_eq]
    ring
  exact_mod_cast hC

/-- Orthogonality relation: for `[NeZero n]` and `1 ≤ k`, if `R_{-1}` is nonempty (there exists
`g : (ZMod n)ˣ` with `g ^ k = -1`), then the sum of `(a / n)_k` over all `a : ZMod n` vanishes. -/
theorem sum_expCongSym_eq_zero {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hne : (resNeg n k).Nonempty) :
    ∑ a : ZMod n, expCongSym (a.val : ℤ) n k = 0 :=
  sum_expCongSym_eq_zero_of_nonempty hk ⟨1, mem_resPos_iff.mpr (by simp)⟩ hne

/-- Complex orthogonality relation: for `[NeZero n]`, `1 ≤ k`, and `(resNeg n k).Nonempty`,
`∑ a : ZMod n, chiKC n k a = 0`. -/
theorem sum_chiKC_eq_zero {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hne : (resNeg n k).Nonempty) :
    ∑ a : ZMod n, chiKC n k a = 0 := by
  simp only [chiKC_def, chiK_def, ← Int.cast_sum, sum_expCongSym_eq_zero hk hne, Int.cast_zero]

/-- The weighted exponential sum `S(m) = ∑_{a mod n} (a / n)_k e^{2π i a m / n}`. -/
noncomputable def weightedExpSum (n k : ℕ) [NeZero n] (m : ℤ) : ℂ :=
  ∑ a : ZMod n, (expCongSym (a.val : ℤ) n k : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (m : ℂ) / (n : ℂ))

/-- Unfolding equation for `weightedExpSum`. -/
theorem weightedExpSum_def (n k : ℕ) [NeZero n] (m : ℤ) :
    weightedExpSum n k m =
      ∑ a : ZMod n, (expCongSym (a.val : ℤ) n k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (m : ℂ) / (n : ℂ)) := by rfl

/-- Decomposition of the weighted exponential sum `S(m)` as the difference of sums over `R_1`
and `R_{-1}`. -/
theorem weightedExpSum_eq_sub {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (m : ℤ) :
    weightedExpSum n k m =
      (∑ u ∈ resPos n k,
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) -
      (∑ u ∈ resNeg n k,
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) := by
  rw [weightedExpSum_def]
  have h1 :
      (∑ a : ZMod n, (expCongSym (a.val : ℤ) n k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (m : ℂ) / (n : ℂ))) =
      ∑ a : ZMod n, chiKC n k a *
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (m : ℂ) / (n : ℂ)) := rfl
  rw [h1, sum_zmod_eq_sum_units hk]
  obtain ⟨hd12, hd10, hd20⟩ := resPart_pairwiseDisjoint n k
  have hd12_0 : Disjoint (resPos n k ∪ resNeg n k) (resZero n k) :=
    Finset.disjoint_union_left.mpr ⟨hd10, hd20⟩
  rw [← resPart_union n k, Finset.sum_union hd12_0, Finset.sum_union hd12]
  have hpos :
      (∑ u ∈ resPos n k, (unitExpCongSym u k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) =
      ∑ u ∈ resPos n k,
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mem_resPos_iff.mp hu]
    norm_num
  have hneg :
      (∑ u ∈ resNeg n k, (unitExpCongSym u k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) =
      -(∑ u ∈ resNeg n k,
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mem_resNeg_iff.mp hu]
    norm_num
  have hzero :
      (∑ u ∈ resZero n k, (unitExpCongSym u k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [mem_resZero_iff.mp hu]
    norm_num
  rw [hpos, hneg, hzero, add_zero, sub_eq_add_neg]

/-- Upper bound on the symbolic exponential sum: `‖S(m)‖ ≤ |R_1| + |R_{-1}| ≤ φ(n)` for every
`m : ℤ`. -/
theorem norm_weightedExpSum_le {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (m : ℤ) :
    ‖weightedExpSum n k m‖ ≤ ((resPos n k).card + (resNeg n k).card : ℝ) ∧
      ((resPos n k).card + (resNeg n k).card : ℝ) ≤ (Nat.totient n : ℝ) := by
  have hunit_norm : ∀ u : (ZMod n)ˣ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))‖ = 1 := by
    intro u
    have harg :
        2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ) =
          (((2 * Real.pi * (u.val.val : ℝ) * (m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_⟩
  · rw [weightedExpSum_eq_sub hk m]
    calc
      ‖(∑ u ∈ resPos n k,
            Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))) -
          (∑ u ∈ resNeg n k,
            Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ)))‖
        ≤ ‖∑ u ∈ resPos n k,
              Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))‖ +
            ‖∑ u ∈ resNeg n k,
              Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ (∑ u ∈ resPos n k,
              ‖Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))‖) +
            (∑ u ∈ resNeg n k,
              ‖Complex.exp (2 * Real.pi * Complex.I * (u.val.val : ℂ) * (m : ℂ) / (n : ℂ))‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ = ((resPos n k).card + (resNeg n k).card : ℝ) := by
          rw [Finset.sum_congr rfl (fun u _ ↦ hunit_norm u),
            Finset.sum_congr rfl (fun u _ ↦ hunit_norm u)]
          simp
  · exact_mod_cast by
      obtain ⟨hd12, _, _⟩ := resPart_pairwiseDisjoint n k
      calc
        (resPos n k).card + (resNeg n k).card = (resPos n k ∪ resNeg n k).card :=
          (Finset.card_union_of_disjoint hd12).symm
        _ ≤ Fintype.card (ZMod n)ˣ := Finset.card_le_univ _
        _ = Nat.totient n := ZMod.card_units_eq_totient n

/-! ### Dirichlet Series Representation and Zeta-Type Conjecture -/

/-- The Dirichlet series `L(s, χ_k) = ∑_{m=1}^∞ χ_k(m) / m^s`. -/
noncomputable def chiKLSeries (n k : ℕ) (s : ℂ) : ℂ :=
  LSeries (fun m : ℕ ↦ chiKC n k (m : ZMod n)) s

/-- Unfolding equation for `chiKLSeries`. -/
theorem chiKLSeries_def (n k : ℕ) (s : ℂ) :
    chiKLSeries n k s = LSeries (fun m : ℕ ↦ chiKC n k (m : ZMod n)) s := by rfl

/-- Absolute convergence of `L(s, χ_k)` for every `n, k : ℕ` and `s : ℂ` with `1 < s.re`. -/
theorem LSeriesSummable_chiKC (n k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ chiKC n k (m : ZMod n)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun m _ ↦ ?_) hs
  have htri := expCongSym_mem_trichotomy ((m : ZMod n).val : ℤ) n k
  have hnorm : ‖chiKC n k (m : ZMod n)‖ ≤ 1 := by
    rw [chiKC_def, chiK_def]
    rcases htri with h | h | h <;> rw [h] <;> norm_num
  simpa using hnorm

/-- In the Legendre specialization (`p` odd prime, `k = (p - 1) / 2`, `1 < s.re`), `L(s, χ_k)`
coincides with `DirichletCharacter.LFunction` of `legendreDirichletChar p hp`. -/
theorem chiKLSeries_legendre_eq_LFunction (p : ℕ) [Fact p.Prime] (hp : Odd p) {s : ℂ}
    (hs : 1 < s.re) :
    chiKLSeries p ((p - 1) / 2) s =
      DirichletCharacter.LFunction (legendreDirichletChar p hp) s := by
  rw [chiKLSeries_def, DirichletCharacter.LFunction_eq_LSeries _ hs]
  rfl

/-- Euler product representation in the Legendre specialization: for an odd prime `p`,
`k = (p - 1) / 2`, and `1 < s.re`, `L(s, χ_k)` equals the Euler product over primes. -/
theorem chiKLSeries_legendre_eulerProduct (p : ℕ) [Fact p.Prime] (hp : Odd p) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun q : Nat.Primes ↦
      (1 - chiKC p ((p - 1) / 2) (q : ZMod p) * (q : ℂ) ^ (-s))⁻¹)
      (chiKLSeries p ((p - 1) / 2) s) := by
  rw [chiKLSeries_def]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd (legendreDirichletChar p hp) hs

/-- When `[NeZero n]`, `1 ≤ k`, and `kSignSubgroup n k = ⊤`, `L(s, χ_k)` coincides with
`DirichletCharacter.LFunction` of `dirichletCharOfKSign hk hall` for `1 < s.re`. -/
theorem chiKLSeries_eq_LFunction_of_kSign_top {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hall : kSignSubgroup n k = ⊤) {s : ℂ} (hs : 1 < s.re) :
    chiKLSeries n k s = DirichletCharacter.LFunction (dirichletCharOfKSign hk hall) s := by
  rw [chiKLSeries_def, DirichletCharacter.LFunction_eq_LSeries _ hs]
  rfl

/-- Euler product representation when `kSignSubgroup n k = ⊤`: for `[NeZero n]`, `1 ≤ k`,
`kSignSubgroup n k = ⊤`, and `1 < s.re`, `L(s, χ_k)` equals the Euler product over primes. -/
theorem chiKLSeries_eulerProduct_of_kSign_top {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hall : kSignSubgroup n k = ⊤) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun q : Nat.Primes ↦
      (1 - chiKC n k (q : ZMod n) * (q : ℂ) ^ (-s))⁻¹)
      (chiKLSeries n k s) := by
  rw [chiKLSeries_def]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd (dirichletCharOfKSign hk hall) hs

/-- For `[NeZero n]` and `1 < s.re`, `ZMod.LFunction (chiKC n k) s` coincides with
`chiKLSeries n k s`. -/
theorem ZMod_LFunction_chiKC_eq (n k : ℕ) [NeZero n] {s : ℂ} (hs : 1 < s.re) :
    ZMod.LFunction (chiKC n k) s = chiKLSeries n k s := by
  rw [ZMod.LFunction_eq_LSeries (chiKC n k) hs, chiKLSeries_def]

/-- Analytic continuation of `ZMod.LFunction (chiKC n k)`: for `[NeZero n]`, `1 ≤ k`, and
`(resNeg n k).Nonempty`, `ZMod.LFunction (chiKC n k)` is everywhere differentiable on `ℂ`. -/
theorem differentiable_ZMod_LFunction_chiKC {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hne : (resNeg n k).Nonempty) :
    Differentiable ℂ (ZMod.LFunction (chiKC n k)) :=
  ZMod.differentiable_LFunction_of_sum_zero (sum_chiKC_eq_zero hk hne)

/-- Functional equation for `ZMod.completedLFunction (chiKC n k)` when `k` is even: for
`[NeZero n]`, `1 ≤ k`, `Even k`, `(resNeg n k).Nonempty`, and all `s : ℂ`,
`ZMod.completedLFunction (chiKC n k) (1 - s)` equals
`(n : ℂ) ^ (s - 1) * ZMod.completedLFunction (𝓕 (chiKC n k)) s`. -/
theorem ZMod_completedLFunction_chiKC_one_sub {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (hk_even : Even k) (hne : (resNeg n k).Nonempty) (s : ℂ) :
    ZMod.completedLFunction (chiKC n k) (1 - s) =
      (n : ℂ) ^ (s - 1) * ZMod.completedLFunction (𝓕 (chiKC n k)) s := by
  have hn : 3 ≤ n := three_le_of_resNeg_nonempty hne
  have heven : Function.Even (chiKC n k) := by
    intro x
    have hx_neg : (-x : ZMod n) = (((-(x.val : ℤ)) : ℤ) : ZMod n) := by
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hneg := expCongSym_neg hn (x.val : ℤ) k
    simp only [hk_even, ↓reduceIte] at hneg
    rw [chiKC_def, chiKC_def, hx_neg, chiK_intCast, hneg, chiK_def]
  have hzero : chiKC n k 0 = 0 := by
    have h0 : (0 : ZMod n) = ((0 : ℤ) : ZMod n) := by simp
    rw [chiKC_def, h0, chiK_intCast, expCongSym_zero_left (by omega) hk, Int.cast_zero]
  exact ZMod.completedLFunction_one_sub_even heven s
    (Or.inr (sum_chiKC_eq_zero hk hne)) (Or.inr hzero)

/-- Completed function `Λ(s, χ_k) = π^{-s/2} Γ(s/2) L(s, χ_k)` associated with `L(s, χ_k)`. -/
noncomputable def completedChiKLSeries (n k : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * chiKLSeries n k s

/-- Unfolding equation for `completedChiKLSeries`. -/
theorem completedChiKLSeries_def (n k : ℕ) (s : ℂ) :
    completedChiKLSeries n k s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * chiKLSeries n k s := by rfl

/-- Zeta-type functional equation predicate asserting existence of a meromorphic continuation
`Λ` of `completedChiKLSeries n k` and a constant `W : ℂ` satisfying `Λ s = W * Λ (1 - s)`. -/
def ZetaTypeFunctionalEquation (n k : ℕ) : Prop :=
  ∃ (Λ : ℂ → ℂ) (W : ℂ),
    Meromorphic Λ ∧
    (∀ s : ℂ, 1 < s.re → Λ s = completedChiKLSeries n k s) ∧
    ∀ s : ℂ, Λ s = W * Λ (1 - s)

/-- Unfolding equivalence for `ZetaTypeFunctionalEquation`. -/
theorem ZetaTypeFunctionalEquation_iff (n k : ℕ) :
    ZetaTypeFunctionalEquation n k ↔
      ∃ (Λ : ℂ → ℂ) (W : ℂ),
        Meromorphic Λ ∧
        (∀ s : ℂ, 1 < s.re → Λ s = completedChiKLSeries n k s) ∧
        ∀ s : ℂ, Λ s = W * Λ (1 - s) := by exact Iff.rfl

/-- Non-vacuity of `ZetaTypeFunctionalEquation`: for `n = 1` and `k = 1`, `completedRiemannZeta`
is meromorphic on `ℂ`, agrees with `completedChiKLSeries 1 1 s` for `1 < s.re`, and satisfies
`Λ s = 1 * Λ (1 - s)`. -/
theorem zetaTypeFunctionalEquation_one_one : ZetaTypeFunctionalEquation 1 1 := by
  refine ⟨completedRiemannZeta, 1, ?_, ?_, ?_⟩
  · have h0 : Meromorphic completedRiemannZeta₀ := fun z ↦
      (differentiable_completedZeta₀.analyticAt z).meromorphicAt
    have hcrz : completedRiemannZeta = fun s ↦
        completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
      funext completedRiemannZeta_eq
    rw [hcrz]
    exact (h0.sub ((Meromorphic.const 1).div Meromorphic.id)).sub
      ((Meromorphic.const 1).div ((Meromorphic.const 1).sub Meromorphic.id))
  · intro s hs
    rw [completedZeta_eq_tsum_of_one_lt_re hs, completedChiKLSeries, chiKLSeries_def]
    congr 1
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs
      linarith
    have hterm : (fun m : ℕ ↦ 1 / (m : ℂ) ^ s) =
        LSeries.term (fun m : ℕ ↦ chiKC 1 1 (m : ZMod 1)) s := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Complex.zero_cpow hs0]
      · have hm1 : (m : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [LSeries.term_of_ne_zero hm, hm1, chiKC_def, chiK_one, Int.cast_one]
    rw [hterm, LSeries]
  · intro s
    rw [one_mul, completedRiemannZeta_one_sub]

end Papers.arxiv_2510_00017
