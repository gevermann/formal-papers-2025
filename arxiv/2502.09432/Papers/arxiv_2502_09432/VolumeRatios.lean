module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2502_09432.Geometry

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Volume Ratios of Non-Rectangular and Rectangular $L_2$ Uncertainty Sets

This module formalizes the Volume Ratio Proposition from Section 3 (`main.tex:344–350`) and
Appendix C (`main.tex:934–942`) of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`).

## Main definitions

- `zeroSumSubspace`, `kernelPertSubspace`: the simplex-preserving Euclidean perturbation subspaces
  of zero-sum vectors in $\mathbb{R}^S$ and zero-row-sum kernel perturbations in
  $\mathbb{R}^{(S \times A) \times S}$.
- `nonRectPertSet`, `saRectPertSet`, `sRectPertSet`: the centered non-rectangular,
  `sa`-rectangular, and `s`-rectangular $L_2$ uncertainty sets in `kernelPertSubspace S A`.

## Main results

- `finrank_zeroSumSubspace`, `finrank_kernelPertSubspace`: exact dimensions $|S|-1$ and
  $|S|\,|A|\,(|S|-1)$.
- `nonRectSet_two_subset_saRectSet_iff`, `nonRectSet_two_subset_sRectSet_iff`: minimality of the
  smallest `sa`-rectangular and `s`-rectangular $L_2$ sets enclosing $\mathcal{U}_2$.
- `volume_nonRectPertSet`, `volume_saRectPertSet`, `volume_sRectPertSet`: exact Lebesgue volumes.
- `volume_ratio_nonRect_saRect`, `volume_ratio_nonRect_sRect`, `volume_ratio_nonRect_saRect_le`,
  `volume_ratio_nonRect_sRect_le`: exact volume ratios and exponential decay bounds
  $O((6/5)^{-SA})$ and $O((6/5)^{-S})$.
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory

namespace Papers.arxiv_2502_09432

section VolumeRatios

variable {S A : Type*}

/-- The Euclidean subspace of zero-sum vectors `{v : EuclideanSpace ℝ S | ∑ s, v s = 0}` tangent
to the probability simplex `Δ_S`. -/
def zeroSumSubspace (S : Type*) [Fintype S] : Submodule ℝ (EuclideanSpace ℝ S) where
  carrier := {v | ∑ s, v s = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ s, (u s + v s) = 0
    rw [Finset.sum_add_distrib]
    exact add_eq_zero_iff_of_nonneg (by rw [hu]) (by rw [hv]) |>.mpr ⟨hu, hv⟩
  smul_mem' c {v} hv := by
    change ∑ s, c * v s = 0
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Membership characterization for `zeroSumSubspace`. -/
theorem mem_zeroSumSubspace [Fintype S] {v : EuclideanSpace ℝ S} :
    v ∈ zeroSumSubspace S ↔ ∑ s, v s = 0 :=
  Iff.rfl

/-- The dimension of `zeroSumSubspace S` is `|S| - 1` whenever `S` is nonempty. -/
theorem finrank_zeroSumSubspace (S : Type*) [Fintype S] [Nonempty S] :
    Module.finrank ℝ (zeroSumSubspace S) = Fintype.card S - 1 := by
  classical
  let sumLin : EuclideanSpace ℝ S →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ s, v s
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [← Finset.mul_sum] }
  have hker : LinearMap.ker sumLin = zeroSumSubspace S := by
    ext v; rfl
  have hsurj : Function.Surjective sumLin := by
    intro r
    obtain ⟨s₀⟩ := ‹Nonempty S›
    refine ⟨WithLp.toLp 2 (fun s ↦ if s = s₀ then r else 0), ?_⟩
    simp [sumLin]
  have hrk := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker,
    finrank_euclideanSpace] at hrk
  omega

/-- The Euclidean subspace of simplex-preserving kernel perturbations
`{Δ : EuclideanSpace ℝ ((S × A) × S) | ∀ s a, ∑ s', Δ ((s, a), s') = 0}`. -/
def kernelPertSubspace (S A : Type*) [Fintype S] :
    Submodule ℝ (EuclideanSpace ℝ ((S × A) × S)) where
  carrier := {Δ | ∀ s a, ∑ s', Δ ((s, a), s') = 0}
  zero_mem' := by intro s a; simp
  add_mem' {u v} hu hv := by
    intro s a
    change ∑ s', (u ((s, a), s') + v ((s, a), s')) = 0
    rw [Finset.sum_add_distrib, hu s a, hv s a, add_zero]
  smul_mem' c {v} hv := by
    intro s a
    change ∑ s', c * v ((s, a), s') = 0
    rw [← Finset.mul_sum, hv s a, mul_zero]

/-- Membership characterization for `kernelPertSubspace`. -/
theorem mem_kernelPertSubspace [Fintype S]
    {Δ : EuclideanSpace ℝ ((S × A) × S)} :
    Δ ∈ kernelPertSubspace S A ↔ ∀ s a, ∑ s', Δ ((s, a), s') = 0 :=
  Iff.rfl

/-- Centered non-rectangular `L_2` perturbation set `{Δ ∈ kernelPertSubspace S A | ‖Δ‖ ≤ β}`. -/
noncomputable def nonRectPertSet (S A : Type*) [Fintype S] [Fintype A] (β : ℝ) :
    Set (kernelPertSubspace S A) :=
  Metric.closedBall 0 β

/-- Centered `sa`-rectangular `L_2` perturbation set in `kernelPertSubspace S A`. -/
def saRectPertSet (S A : Type*) [Fintype S] (β : S → A → ℝ) :
    Set (kernelPertSubspace S A) :=
  {Δ | ∀ s a, lpNorm 2 (fun s' ↦ Δ.1 ((s, a), s')) ≤ β s a}

/-- Centered `s`-rectangular `L_2` perturbation set in `kernelPertSubspace S A`. -/
def sRectPertSet (S A : Type*) [Fintype S] [Fintype A] (β : S → ℝ) :
    Set (kernelPertSubspace S A) :=
  {Δ | ∀ s, lpNorm 2 (fun as' : A × S ↦ Δ.1 ((s, as'.1), as'.2)) ≤ β s}

/-- Helper: `lpNorm 2` of the coordinates of a `EuclideanSpace` vector equals its norm. -/
private theorem lpNorm_two_eq_euclidean_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    lpNorm 2 (fun i ↦ x i) = ‖x‖ := by
  have hsq : lpNorm 2 (fun i ↦ x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [lpNorm_two_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  nlinarith [lpNorm_nonneg 2 (fun i ↦ x i), norm_nonneg x]

/-- `nonRectPertSet S A β` corresponds 1:1 with `nonRectSet Phat 2 β` via `Δ ↦ Phat + Δ`. -/
theorem mem_nonRectSet_two_iff_mem_nonRectPertSet [Fintype S] [Fintype A]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (β : ℝ)
    (Δ : kernelPertSubspace S A) :
    (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) ∈ nonRectSet Phat 2 β ↔
      Δ ∈ nonRectPertSet S A β := by
  rw [mem_nonRectSet, nonRectPertSet, Metric.mem_closedBall, dist_zero_right]
  have hunit : HasUnitRowSums (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) := by
    rw [hasUnitRowSums_iff]
    intro s a
    rw [Finset.sum_add_distrib, hasUnitRowSums_iff.mp hPhat s a, Δ.2 s a, add_zero]
  simp only [hunit, true_and, add_sub_cancel_left]
  rw [lpNorm_two_eq_euclidean_norm Δ.1]
  rfl

/-- `saRectPertSet S A β` corresponds 1:1 with `saRectSet Phat 2 β` via `Δ ↦ Phat + Δ`. -/
theorem mem_saRectSet_two_iff_mem_saRectPertSet [Fintype S]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (β : S → A → ℝ)
    (Δ : kernelPertSubspace S A) :
    (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) ∈ saRectSet Phat 2 β ↔
      Δ ∈ saRectPertSet S A β := by
  rw [mem_saRectSet, saRectPertSet]
  have hunit : HasUnitRowSums (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) := by
    rw [hasUnitRowSums_iff]
    intro s a
    rw [Finset.sum_add_distrib, hasUnitRowSums_iff.mp hPhat s a, Δ.2 s a, add_zero]
  simp [hunit]

/-- `sRectPertSet S A β` corresponds 1:1 with `sRectSet Phat 2 β` via `Δ ↦ Phat + Δ`. -/
theorem mem_sRectSet_two_iff_mem_sRectPertSet [Fintype S] [Fintype A]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (β : S → ℝ)
    (Δ : kernelPertSubspace S A) :
    (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) ∈ sRectSet Phat 2 β ↔
      Δ ∈ sRectPertSet S A β := by
  rw [mem_sRectSet, sRectPertSet]
  have hunit : HasUnitRowSums (fun s a s' ↦ Phat s a s' + Δ.1 ((s, a), s')) := by
    rw [hasUnitRowSums_iff]
    intro s a
    rw [Finset.sum_add_distrib, hasUnitRowSums_iff.mp hPhat s a, Δ.2 s a, add_zero]
  simp [hunit]

/-- Existence of a unit `L_2` zero-sum vector on any state space with `2 ≤ |S|`. -/
theorem exists_unit_zeroSum [Fintype S] (hS : 2 ≤ Fintype.card S) :
    ∃ u : S → ℝ, ∑ s, u s = 0 ∧ lpNorm 2 u = 1 := by
  classical
  have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  let u : S → ℝ := fun s ↦ if s = s₁ then 1 / √2 else if s = s₂ then -(1 / √2) else 0
  refine ⟨u, ?_, ?_⟩
  · have hsum : ∑ s, u s = 1 / √2 + -(1 / √2) := by
      have : ∀ s : S, u s = (if s = s₁ then (1 / √2 : ℝ) else 0) +
          (if s = s₂ then -(1 / √2 : ℝ) else 0) := by
        intro s
        by_cases h1 : s = s₁
        · subst h1; simp [u, hne]
        · by_cases h2 : s = s₂
          · subst h2; simp [u, h1]
          · simp [u, h1, h2]
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  · have hsq : lpNorm 2 u ^ 2 = 1 := by
      rw [lpNorm_two_sq]
      have : ∀ s : S, u s ^ 2 = (if s = s₁ then (1 / 2 : ℝ) else 0) +
          (if s = s₂ then (1 / 2 : ℝ) else 0) := by
        intro s
        by_cases h1 : s = s₁
        · subst h1; simp [u, hne]
        · by_cases h2 : s = s₂
          · subst h2; simp [u, h1]
          · simp [u, h1, h2]
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    nlinarith [lpNorm_nonneg 2 u]

/-- Helper: concentrated single-`(s₀, a₀)` perturbation belongs to `nonRectSet Phat 2 β`. -/
private theorem single_pert_mem_nonRectSet [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) {β : ℝ} (hβ : 0 ≤ β)
    {u : S → ℝ} (husum : ∑ s, u s = 0) (hunorm : lpNorm 2 u = 1) (s₀ : S) (a₀ : A) :
    (fun s a s' ↦ Phat s a s' + if s = s₀ ∧ a = a₀ then β * u s' else 0) ∈
      nonRectSet Phat 2 β := by
  rw [mem_nonRectSet]
  refine ⟨?_, ?_⟩
  · rw [hasUnitRowSums_iff]
    intro s a
    rw [Finset.sum_add_distrib, hasUnitRowSums_iff.mp hPhat s a]
    by_cases h : s = s₀ ∧ a = a₀
    · simp [h, ← Finset.mul_sum, husum]
    · simp [h]
  · have hsq : lpNorm 2 (fun sas' : (S × A) × S ↦
        (Phat sas'.1.1 sas'.1.2 sas'.2 +
          if sas'.1.1 = s₀ ∧ sas'.1.2 = a₀ then β * u sas'.2 else 0) -
        Phat sas'.1.1 sas'.1.2 sas'.2) ^ 2 = β ^ 2 := by
      rw [lpNorm_two_sq]
      simp only [add_sub_cancel_left]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hrow : ∀ s : S, ∑ a : A, ∑ s' : S,
          (if s = s₀ ∧ a = a₀ then β * u s' else 0) ^ 2 =
          if s = s₀ then β ^ 2 * ∑ s' : S, u s' ^ 2 else 0 := by
        intro s
        by_cases hs : s = s₀
        · subst hs
          simp only [true_and, ite_true]
          have hinner : ∀ a : A, ∑ s' : S, (if a = a₀ then β * u s' else 0) ^ 2 =
              if a = a₀ then β ^ 2 * ∑ s' : S, u s' ^ 2 else 0 := by
            intro a
            by_cases ha : a = a₀
            · subst ha
              simp only [ite_true, mul_pow]
              rw [← Finset.mul_sum]
            · simp [ha]
          simp_rw [hinner]
          simp
        · simp [hs]
      simp_rw [hrow]
      simp [← lpNorm_two_sq, hunorm]
    nlinarith [lpNorm_nonneg 2 (fun sas' : (S × A) × S ↦
      (Phat sas'.1.1 sas'.1.2 sas'.2 +
        if sas'.1.1 = s₀ ∧ sas'.1.2 = a₀ then β * u sas'.2 else 0) -
      Phat sas'.1.1 sas'.1.2 sas'.2)]

/-- Minimality of the enclosing `sa`-rectangular `L_2` uncertainty set: when `2 ≤ |S|` and
`0 ≤ β`, `nonRectSet Phat 2 β ⊆ saRectSet Phat 2 r` if and only if `β ≤ r s a` for all `(s, a)`. -/
theorem nonRectSet_two_subset_saRectSet_iff [Fintype S] [Fintype A]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (hS : 2 ≤ Fintype.card S)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) :
    nonRectSet Phat 2 β ⊆ saRectSet Phat 2 r ↔ ∀ s a, β ≤ r s a := by
  classical
  constructor
  · intro hsub s₀ a₀
    obtain ⟨u, husum, hunorm⟩ := exists_unit_zeroSum (S := S) hS
    let P : S → A → S → ℝ := fun s a s' ↦
      Phat s a s' + if s = s₀ ∧ a = a₀ then β * u s' else 0
    have hP_nr : P ∈ nonRectSet Phat 2 β :=
      single_pert_mem_nonRectSet hPhat hβ husum hunorm s₀ a₀
    have hP_sa := (mem_saRectSet.mp (hsub hP_nr)).2 s₀ a₀
    have hslice : lpNorm 2 (fun s' ↦ P s₀ a₀ s' - Phat s₀ a₀ s') = β := by
      have : (fun s' ↦ P s₀ a₀ s' - Phat s₀ a₀ s') = β • u := by
        ext s'; simp [P]
      rw [this, lpNorm_smul, abs_of_nonneg hβ, hunorm, mul_one]
    linarith
  · intro hr P hP
    rw [mem_nonRectSet] at hP
    rw [mem_saRectSet]
    refine ⟨hP.1, fun s a ↦ ?_⟩
    have hle : lpNorm 2 (fun s' ↦ P s a s' - Phat s a s') ≤
        lpNorm 2 (fun sas' : (S × A) × S ↦
          P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) := by
      rw [lpNorm_prod_eq_lpNorm_slices (p := 2)]
      have habs := abs_le_lpNorm (p := 2)
        (fun sa : S × A ↦ lpNorm 2 (fun s' ↦ P sa.1 sa.2 s' - Phat sa.1 sa.2 s')) (s, a)
      rwa [abs_of_nonneg (lpNorm_nonneg 2 _)] at habs
    exact hle.trans (hP.2.trans (hr s a))

/-- Minimality of the enclosing `s`-rectangular `L_2` uncertainty set: when `2 ≤ |S|`, `Nonempty A`,
and `0 ≤ β`, `nonRectSet Phat 2 β ⊆ sRectSet Phat 2 r` if and only if `β ≤ r s` for all `s`. -/
theorem nonRectSet_two_subset_sRectSet_iff [Fintype S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (hS : 2 ≤ Fintype.card S)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → ℝ) :
    nonRectSet Phat 2 β ⊆ sRectSet Phat 2 r ↔ ∀ s, β ≤ r s := by
  classical
  constructor
  · intro hsub s₀
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨u, husum, hunorm⟩ := exists_unit_zeroSum (S := S) hS
    let P : S → A → S → ℝ := fun s a s' ↦
      Phat s a s' + if s = s₀ ∧ a = a₀ then β * u s' else 0
    have hP_nr : P ∈ nonRectSet Phat 2 β :=
      single_pert_mem_nonRectSet hPhat hβ husum hunorm s₀ a₀
    have hP_sr := (mem_sRectSet.mp (hsub hP_nr)).2 s₀
    have hslice : lpNorm 2 (fun as' : A × S ↦ P s₀ as'.1 as'.2 - Phat s₀ as'.1 as'.2) = β := by
      have hsq : lpNorm 2 (fun as' : A × S ↦ P s₀ as'.1 as'.2 - Phat s₀ as'.1 as'.2) ^ 2 =
          β ^ 2 := by
        rw [lpNorm_two_sq, Fintype.sum_prod_type]
        have hinner : ∀ a : A, ∑ s' : S,
            (P s₀ a s' - Phat s₀ a s') ^ 2 =
            if a = a₀ then β ^ 2 * ∑ s' : S, u s' ^ 2 else 0 := by
          intro a
          by_cases ha : a = a₀
          · subst ha
            simp only [P, true_and, ite_true, add_sub_cancel_left, mul_pow]
            rw [← Finset.mul_sum]
          · simp [P, ha]
        simp_rw [hinner]
        simp [← lpNorm_two_sq, hunorm]
      nlinarith [lpNorm_nonneg 2 (fun as' : A × S ↦ P s₀ as'.1 as'.2 - Phat s₀ as'.1 as'.2)]
    linarith
  · intro hr P hP
    rw [mem_nonRectSet] at hP
    rw [mem_sRectSet]
    refine ⟨hP.1, fun s ↦ ?_⟩
    have hle : lpNorm 2 (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) ≤
        lpNorm 2 (fun sas' : (S × A) × S ↦
          P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) := by
      have hsq : lpNorm 2 (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) ^ 2 ≤
          lpNorm 2 (fun sas' : (S × A) × S ↦
            P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2) ^ 2 := by
        rw [lpNorm_two_sq, lpNorm_two_sq, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (f := fun s₁ ↦ ∑ a : A, ∑ s' : S, (P s₁ a s' - Phat s₁ a s') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ s)
      nlinarith [lpNorm_nonneg 2 (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2),
        lpNorm_nonneg 2 (fun sas' : (S × A) × S ↦
          P sas'.1.1 sas'.1.2 sas'.2 - Phat sas'.1.1 sas'.1.2 sas'.2)]
    exact hle.trans (hP.2.trans (hr s))

/-- Linear slice projection from `kernelPertSubspace S A` to `zeroSumSubspace S`. -/
private def kernelPertSlice [Fintype S] (sa : S × A) :
    kernelPertSubspace S A →ₗ[ℝ] zeroSumSubspace S where
  toFun Δ := ⟨WithLp.toLp 2 (fun s' ↦ Δ.1 (sa, s')), Δ.2 sa.1 sa.2⟩
  map_add' _ _ := by ext s'; rfl
  map_smul' _ _ := by ext s'; rfl

/-- Linear isometry equivalence between `kernelPertSubspace S A` and
`EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S)))`, obtained by expressing
each `(s, a)` slice in the standard orthonormal basis of `zeroSumSubspace S`. -/
private noncomputable def kernelPertEquiv (S A : Type*) [Fintype S] [Fintype A] :
    kernelPertSubspace S A ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))) := by
  let b := stdOrthonormalBasis ℝ (zeroSumSubspace S)
  let toFun : kernelPertSubspace S A →ₗ[ℝ]
      EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))) :=
    { toFun := fun Δ ↦ WithLp.toLp 2 fun p ↦ b.repr (kernelPertSlice p.1 Δ) p.2
      map_add' := fun Δ₁ Δ₂ ↦ by
        ext ⟨sa, i⟩
        change b.repr (kernelPertSlice sa (Δ₁ + Δ₂)) i =
          b.repr (kernelPertSlice sa Δ₁) i + b.repr (kernelPertSlice sa Δ₂) i
        rw [map_add, map_add]; rfl
      map_smul' := fun c Δ ↦ by
        ext ⟨sa, i⟩
        change b.repr (kernelPertSlice sa (c • Δ)) i = c * b.repr (kernelPertSlice sa Δ) i
        rw [map_smul, map_smul]; rfl }
  let invSlice (x : EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))))
      (sa : S × A) : zeroSumSubspace S :=
    b.repr.symm (WithLp.toLp 2 fun i ↦ x (sa, i))
  let invFun : EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))) →ₗ[ℝ]
      kernelPertSubspace S A :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 fun sas' ↦ (invSlice x sas'.1).1 sas'.2,
        fun s a ↦ (invSlice x (s, a)).2⟩
      map_add' := fun x y ↦ by
        ext ⟨sa, s'⟩
        have h : invSlice (x + y) sa = invSlice x sa + invSlice y sa := by
          dsimp only [invSlice]
          rw [← map_add]
          congr 1
        exact congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) s'
      map_smul' := fun c x ↦ by
        ext ⟨sa, s'⟩
        have h : invSlice (c • x) sa = c • invSlice x sa := by
          dsimp only [invSlice]
          rw [← map_smul]
          congr 1
        exact congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) s' }
  have hleft : invFun.comp toFun = LinearMap.id := by
    ext Δ ⟨sa, s'⟩
    change (invSlice (toFun Δ) sa).1 s' = Δ.1 (sa, s')
    have hη : invSlice (toFun Δ) sa = kernelPertSlice sa Δ := by
      dsimp only [invSlice]
      have harg : (WithLp.toLp 2 fun i ↦ toFun Δ (sa, i)) = b.repr (kernelPertSlice sa Δ) := by
        ext i; rfl
      rw [harg, LinearIsometryEquiv.symm_apply_apply]
    rw [hη]; rfl
  have hright : toFun.comp invFun = LinearMap.id := by
    ext x ⟨sa, i⟩
    change b.repr (kernelPertSlice sa (invFun x)) i = x (sa, i)
    have hη : kernelPertSlice sa (invFun x) = invSlice x sa := by
      ext s'; rfl
    rw [hη]
    dsimp only [invSlice]
    rw [LinearIsometryEquiv.apply_symm_apply]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun hright hleft
      norm_map' := fun Δ ↦ by
        change ‖toFun Δ‖ = ‖Δ‖
        have hsq : ‖toFun Δ‖ ^ 2 = ‖Δ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          have hslice : ∀ sa : S × A,
              ∑ i : Fin (Module.finrank ℝ (zeroSumSubspace S)), ‖toFun Δ (sa, i)‖ ^ 2 =
              ∑ s' : S, ‖Δ.1 (sa, s')‖ ^ 2 := by
            intro sa
            have h1 : ∑ i : Fin (Module.finrank ℝ (zeroSumSubspace S)), ‖toFun Δ (sa, i)‖ ^ 2 =
                ‖b.repr (kernelPertSlice sa Δ)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; rfl
            rw [h1, b.repr.norm_map]
            change ‖((kernelPertSlice sa Δ).1 : EuclideanSpace ℝ S)‖ ^ 2 = _
            rw [EuclideanSpace.norm_sq_eq]
            rfl
          simp_rw [hslice]
          change ∑ sa : S × A, ∑ s' : S, ‖Δ.1 (sa, s')‖ ^ 2 =
            ‖(Δ.1 : EuclideanSpace ℝ ((S × A) × S))‖ ^ 2
          rw [EuclideanSpace.norm_sq_eq]
          exact (Fintype.sum_prod_type (fun sas' : (S × A) × S ↦ ‖Δ.1 sas'‖ ^ 2)).symm
        nlinarith [norm_nonneg (toFun Δ), norm_nonneg Δ] }

/-- Coordinate evaluation of `kernelPertEquiv`. -/
private theorem kernelPertEquiv_apply [Fintype S] [Fintype A] (Δ : kernelPertSubspace S A)
    (sa : S × A) (i : Fin (Module.finrank ℝ (zeroSumSubspace S))) :
    kernelPertEquiv S A Δ (sa, i) =
      (stdOrthonormalBasis ℝ (zeroSumSubspace S)).repr (kernelPertSlice sa Δ) i :=
  rfl

/-- Coordinate reindexing isometry
`EuclideanSpace ℝ ((α × β) × γ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (α × (β × γ))`. -/
private noncomputable def euclideanProdAssocEquiv (α β γ : Type*)
    [Fintype α] [Fintype β] [Fintype γ] :
    EuclideanSpace ℝ ((α × β) × γ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (α × (β × γ)) where
  toFun x := WithLp.toLp 2 fun p ↦ x ((p.1, p.2.1), p.2.2)
  invFun y := WithLp.toLp 2 fun q ↦ y (q.1.1, (q.1.2, q.2))
  map_add' _ _ := by ext ⟨_, _, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _, _⟩; rfl
  left_inv _ := by ext ⟨⟨_, _⟩, _⟩; rfl
  right_inv _ := by ext ⟨_, _, _⟩; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun p : α × (β × γ) ↦ x ((p.1, p.2.1), p.2.2))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun p : α × (β × γ) ↦ x ((p.1, p.2.1), p.2.2))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : α × (β × γ) ↦ x ((p.1, p.2.1), p.2.2))),
      norm_nonneg x]

/-- The dimension of `kernelPertSubspace S A` is `|S| * |A| * (|S| - 1)` when `Nonempty S`. -/
theorem finrank_kernelPertSubspace (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] :
    Module.finrank ℝ (kernelPertSubspace S A) =
      Fintype.card S * Fintype.card A * (Fintype.card S - 1) := by
  rw [(kernelPertEquiv S A).toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, finrank_zeroSumSubspace]

/-- Helper: volume of a product of Euclidean closed balls indexed by `ι` on
`EuclideanSpace ℝ (ι × κ)`. -/
private theorem volume_euclideanSpace_blockBall {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (β : ℝ) :
    volume {x : EuclideanSpace ℝ (ι × κ) | ∀ i, lpNorm 2 (fun k ↦ x (i, k)) ≤ β} =
      (ENNReal.ofReal β ^ Fintype.card κ *
        ENNReal.ofReal (√Real.pi ^ Fintype.card κ /
          Real.Gamma ((Fintype.card κ : ℝ) / 2 + 1))) ^ Fintype.card ι := by
  let e1 : EuclideanSpace ℝ (ι × κ) → (ι × κ → ℝ) := WithLp.ofLp
  let e2 : (ι × κ → ℝ) → ((i : ι) × κ → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.sigmaEquivProd ι κ).symm
  let e3 : ((i : ι) × κ → ℝ) → (ι → κ → ℝ) :=
    MeasurableEquiv.piCurry (fun (_ : ι) (_ : κ) ↦ ℝ)
  let e4 : (ι → κ → ℝ) → (ι → EuclideanSpace ℝ κ) :=
    fun f i ↦ WithLp.toLp 2 (f i)
  have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_ofLp (ι × κ)
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (Equiv.sigmaEquivProd ι κ).symm
  have hmp3 : MeasurePreserving e3 volume volume :=
    TauCeti.measurePreserving_piCurry (fun (_ : ι) (_ : κ) ↦ (volume : Measure ℝ))
  have hmp4 : MeasurePreserving e4 volume volume :=
    MeasureTheory.measurePreserving_pi (fun _ : ι ↦ (volume : Measure (κ → ℝ)))
      (fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ κ)))
      (fun _ ↦ PiLp.volume_preserving_toLp κ)
  have hmp : MeasurePreserving (e4 ∘ e3 ∘ e2 ∘ e1) volume volume :=
    hmp4.comp (hmp3.comp (hmp2.comp hmp1))
  let T : Set (ι → EuclideanSpace ℝ κ) :=
    Set.pi Set.univ (fun _ : ι ↦ Metric.closedBall (0 : EuclideanSpace ℝ κ) β)
  have hTmeas : MeasurableSet T :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_closedBall)
  have hpre : (e4 ∘ e3 ∘ e2 ∘ e1) ⁻¹' T =
      {x : EuclideanSpace ℝ (ι × κ) | ∀ i, lpNorm 2 (fun k ↦ x (i, k)) ≤ β} := by
    ext x
    simp only [Set.mem_preimage, T, Set.mem_pi, Set.mem_univ, forall_true_left,
      Metric.mem_closedBall, dist_zero_right, Function.comp_apply, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hpt : e4 (e3 (e2 (e1 x))) i = WithLp.toLp 2 (fun k ↦ x (i, k)) := by
      ext k; rfl
    rw [hpt, ← lpNorm_two_eq_euclidean_norm]
  rw [← hpre, hmp.measure_preimage hTmeas.nullMeasurableSet, MeasureTheory.volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [EuclideanSpace.volume_closedBall]

/-- Exact Lebesgue volume of the centered non-rectangular `L_2` ball `nonRectPertSet S A β` in
`kernelPertSubspace S A` when `2 ≤ |S|` and `Nonempty A`. -/
theorem volume_nonRectPertSet [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) (β : ℝ) :
    volume (nonRectPertSet S A β) =
      ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) *
      ENNReal.ofReal (√Real.pi ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) /
        Real.Gamma
          (((Fintype.card S * Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1)) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < Module.finrank ℝ (kernelPertSubspace S A) := by
    rw [finrank_kernelPertSubspace]
    have hA : 0 < Fintype.card A := Fintype.card_pos
    have hS1 : 0 < Fintype.card S - 1 := by omega
    positivity
  have : Nontrivial (kernelPertSubspace S A) := Module.nontrivial_of_finrank_pos hpos
  rw [nonRectPertSet, InnerProductSpace.volume_closedBall, finrank_kernelPertSubspace]

/-- Exact Lebesgue volume of the centered `sa`-rectangular `L_2` set
`saRectPertSet S A (fun _ _ ↦ β)` in `kernelPertSubspace S A` when `2 ≤ |S|`. -/
theorem volume_saRectPertSet [Fintype S] [Fintype A] (hS : 2 ≤ Fintype.card S) (β : ℝ) :
    volume (saRectPertSet S A (fun _ _ ↦ β)) =
      ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) *
      ENNReal.ofReal (√Real.pi ^ (Fintype.card S - 1) /
        Real.Gamma (((Fintype.card S - 1 : ℕ) : ℝ) / 2 + 1)) ^
          (Fintype.card S * Fintype.card A) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hfin_pos : 0 < Module.finrank ℝ (zeroSumSubspace S) := by
    rw [finrank_zeroSumSubspace]; omega
  have : Nonempty (Fin (Module.finrank ℝ (zeroSumSubspace S))) := Fin.pos_iff_nonempty.mp hfin_pos
  let e := kernelPertEquiv S A
  let T := {x : EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))) |
    ∀ sa, lpNorm 2 (fun i ↦ x (sa, i)) ≤ β}
  have hTmeas : MeasurableSet T := by
    have : T = ⋂ sa : S × A,
        {x : EuclideanSpace ℝ ((S × A) × Fin (Module.finrank ℝ (zeroSumSubspace S))) |
          lpNorm 2 (fun i ↦ x (sa, i)) ≤ β} := by
      ext x; simp [T]
    rw [this]
    refine MeasurableSet.iInter fun sa ↦ ?_
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre : e ⁻¹' T = saRectPertSet S A (fun _ _ ↦ β) := by
    ext Δ
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, saRectPertSet, Prod.forall]
    refine forall_congr' fun s ↦ forall_congr' fun a ↦ ?_
    have hnorm : lpNorm 2 (fun i ↦ e Δ ((s, a), i)) = lpNorm 2 (fun s' ↦ Δ.1 ((s, a), s')) := by
      let b := stdOrthonormalBasis ℝ (zeroSumSubspace S)
      let v : zeroSumSubspace S := kernelPertSlice (s, a) Δ
      have h1 : lpNorm 2 (fun i ↦ e Δ ((s, a), i)) = ‖b.repr v‖ := by
        rw [← lpNorm_two_eq_euclidean_norm (b.repr v)]
        congr 1
      have h2 : lpNorm 2 (fun s' ↦ Δ.1 ((s, a), s')) = ‖v.1‖ := by
        rw [← lpNorm_two_eq_euclidean_norm v.1]
        rfl
      rw [h1, b.repr.norm_map, h2]
      rfl
    rw [hnorm]
  rw [← hpre, e.measurePreserving.measure_preimage hTmeas.nullMeasurableSet,
    volume_euclideanSpace_blockBall]
  rw [Fintype.card_fin, Fintype.card_prod, finrank_zeroSumSubspace, mul_pow, ← pow_mul]
  congr 2
  ring

/-- Exact Lebesgue volume of the centered `s`-rectangular `L_2` set `sRectPertSet S A (fun _ ↦ β)`
in `kernelPertSubspace S A` when `2 ≤ |S|` and `Nonempty A`. -/
theorem volume_sRectPertSet [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) (β : ℝ) :
    volume (sRectPertSet S A (fun _ ↦ β)) =
      ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) *
      ENNReal.ofReal (√Real.pi ^ (Fintype.card A * (Fintype.card S - 1)) /
        Real.Gamma (((Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1)) ^
        Fintype.card S := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hfin_pos : 0 < Module.finrank ℝ (zeroSumSubspace S) := by
    rw [finrank_zeroSumSubspace]; omega
  have : Nonempty (Fin (Module.finrank ℝ (zeroSumSubspace S))) := Fin.pos_iff_nonempty.mp hfin_pos
  let e := (kernelPertEquiv S A).trans
    (euclideanProdAssocEquiv S A (Fin (Module.finrank ℝ (zeroSumSubspace S))))
  let T := {x : EuclideanSpace ℝ (S × (A × Fin (Module.finrank ℝ (zeroSumSubspace S)))) |
    ∀ s, lpNorm 2 (fun ai : A × Fin (Module.finrank ℝ (zeroSumSubspace S)) ↦ x (s, ai)) ≤ β}
  have hTmeas : MeasurableSet T := by
    have : T = ⋂ s : S,
        {x : EuclideanSpace ℝ (S × (A × Fin (Module.finrank ℝ (zeroSumSubspace S)))) |
          lpNorm 2 (fun ai : A × Fin (Module.finrank ℝ (zeroSumSubspace S)) ↦ x (s, ai)) ≤ β} := by
      ext x; simp [T]
    rw [this]
    refine MeasurableSet.iInter fun s ↦ ?_
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre : e ⁻¹' T = sRectPertSet S A (fun _ ↦ β) := by
    ext Δ
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, sRectPertSet]
    refine forall_congr' fun s ↦ ?_
    have hnorm : lpNorm 2 (fun ai : A × Fin (Module.finrank ℝ (zeroSumSubspace S)) ↦ e Δ (s, ai)) =
        lpNorm 2 (fun as' : A × S ↦ Δ.1 ((s, as'.1), as'.2)) := by
      have hsq : lpNorm 2 (fun ai : A × Fin (Module.finrank ℝ (zeroSumSubspace S)) ↦
            e Δ (s, ai)) ^ 2 =
          lpNorm 2 (fun as' : A × S ↦ Δ.1 ((s, as'.1), as'.2)) ^ 2 := by
        rw [lpNorm_two_sq, lpNorm_two_sq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        let b := stdOrthonormalBasis ℝ (zeroSumSubspace S)
        let v : zeroSumSubspace S := kernelPertSlice (s, a) Δ
        have h1 : ∑ i : Fin (Module.finrank ℝ (zeroSumSubspace S)), e Δ (s, (a, i)) ^ 2 =
            ‖b.repr v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hent : e Δ (s, (a, i)) = b.repr v i := kernelPertEquiv_apply Δ (s, a) i
          rw [hent]
        rw [h1, b.repr.norm_map]
        change ‖(v.1 : EuclideanSpace ℝ S)‖ ^ 2 = _
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; rfl
      nlinarith [lpNorm_nonneg 2 (fun ai : A × Fin (Module.finrank ℝ (zeroSumSubspace S)) ↦
          e Δ (s, ai)),
        lpNorm_nonneg 2 (fun as' : A × S ↦ Δ.1 ((s, as'.1), as'.2))]
    rw [hnorm]
  rw [← hpre, e.measurePreserving.measure_preimage hTmeas.nullMeasurableSet,
    volume_euclideanSpace_blockBall]
  rw [Fintype.card_prod, Fintype.card_fin, finrank_zeroSumSubspace, mul_pow, ← pow_mul]
  congr 2
  ring

/-- Helper: rising factorial product identity for `Real.Gamma (x + k)`. -/
private theorem gamma_add_nat_eq_prod {x : ℝ} (hx : 0 < x) :
    ∀ k : ℕ, Real.Gamma (x + k) = (∏ j ∈ Finset.range k, (x + j)) * Real.Gamma x
  | 0 => by simp
  | k + 1 => by
      have hpos : x + k ≠ 0 := ne_of_gt (by positivity)
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos,
        gamma_add_nat_eq_prod hx k, Finset.prod_range_succ]
      ring

/-- Helper: `Real.Gamma (k / 2 + 1) ^ 2 / Real.Gamma (k + 1) ≤ 1` for every `k ≥ 1`. -/
private theorem gamma_half_sq_div_gamma_le_one :
    ∀ k : ℕ, 1 ≤ k → Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 / Real.Gamma ((k : ℝ) + 1) ≤ 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have h1 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have h2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [Nat.cast_one, h1, h2, div_one, mul_pow, Real.sq_sqrt Real.pi_nonneg]
      linarith [Real.pi_lt_four]
    | 2 =>
      have h1 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        have : (2 : ℝ) / 2 + 1 = 1 + 1 := by norm_num
        rw [this, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      have h2 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
        rw [Real.Gamma_add_one (by norm_num)]
        have h2eq : (2 : ℝ) = 1 + 1 := by norm_num
        rw [h2eq, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
        norm_num
      rw [Nat.cast_ofNat, h1, h2]
      norm_num
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hprev := ih (m + 1) (by omega) hm1
      have hnum : Real.Gamma (((m + 3 : ℕ) : ℝ) / 2 + 1) =
          (((m + 1 : ℕ) : ℝ) / 2 + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) := by
        have heq : ((m + 3 : ℕ) : ℝ) / 2 + 1 = (((m + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by
          push_cast; ring
        rw [heq, Real.Gamma_add_one (by positivity)]
      have hden : Real.Gamma (((m + 3 : ℕ) : ℝ) + 1) =
          (((m + 2 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) := by
        have heq1 : ((m + 3 : ℕ) : ℝ) + 1 = (((m + 2 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
        have heq2 : ((m + 2 : ℕ) : ℝ) + 1 = (((m + 1 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
        rw [heq1, Real.Gamma_add_one (by positivity), heq2, Real.Gamma_add_one (by positivity)]
        ring
      have hGpos : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      rw [hnum, hden, mul_pow]
      have hrat : ((((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2) /
          ((((m + 2 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        push_cast
        nlinarith
      have hsplit : ((((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2 *
            Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2) /
          ((((m + 2 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) + 1)) =
          (((((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2) /
            ((((m + 2 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1))) *
          (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2 /
            Real.Gamma (((m + 1 : ℕ) : ℝ) + 1)) := by
        field_simp
      rw [hsplit]
      have hnonneg : 0 ≤ Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2 /
          Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) := by positivity
      nlinarith

/-- Elementary exponential decay of the ball-volume Gamma ratio: for all integers `k ≥ 1` and
`m : ℕ`, `Γ(k/2 + 1)^m / Γ(mk/2 + 1) ≤ 2 * ((6 / 5)⁻¹)^m`. -/
theorem gamma_pow_div_gamma_mul_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ,
      Real.Gamma ((k : ℝ) / 2 + 1) ^ m / Real.Gamma (((m * k : ℕ) : ℝ) / 2 + 1) ≤
        2 * ((6 / 5 : ℝ)⁻¹) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [Real.Gamma_one]
    | 1 =>
      have hGpos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      simp only [pow_one, one_mul]
      rw [div_self (ne_of_gt hGpos)]
      norm_num
    | 2 =>
      have h2 : ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by push_cast; ring
      rw [h2]
      calc Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 / Real.Gamma ((k : ℝ) + 1)
          ≤ 1 := gamma_half_sq_div_gamma_le_one k hk
        _ ≤ 2 * ((6 / 5 : ℝ)⁻¹) ^ 2 := by norm_num
    | r + 3 =>
      have hprev := ih (r + 1) (by omega)
      have hxpos : 0 < (((r + 1) * k : ℕ) : ℝ) / 2 + 1 := by positivity
      have hshift : (((r + 3) * k : ℕ) : ℝ) / 2 + 1 =
          ((((r + 1) * k : ℕ) : ℝ) / 2 + 1) + (k : ℝ) := by
        push_cast; ring
      rw [hshift, gamma_add_nat_eq_prod hxpos k]
      have hprod_lb : ((((r + 1) * k : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((k : ℝ) + 1) ≤
          ∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ)) := by
        have hGk : Real.Gamma ((k : ℝ) + 1) = ∏ j ∈ Finset.range k, ((1 : ℝ) + (j : ℝ)) := by
          have := gamma_add_nat_eq_prod (x := (1 : ℝ)) zero_lt_one k
          rw [Real.Gamma_one, mul_one, add_comm] at this
          exact this
        rw [hGk]
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Finset.prod_range_succ', Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_one]
        rw [mul_comm ((((r + 1) * (k' + 1) : ℕ) : ℝ) / 2 + 1)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        have hnn : (0 : ℝ) ≤ (((r + 1) * (k' + 1) : ℕ) : ℝ) / 2 := by positivity
        linarith
      have hG1pos : 0 < Real.Gamma ((((r + 1) * k : ℕ) : ℝ) / 2 + 1) :=
        Real.Gamma_pos_of_pos hxpos
      have hGkpos : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hprod_pos : 0 < ∏ j ∈ Finset.range k,
          ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ)) :=
        Finset.prod_pos fun j _ ↦ by positivity
      have h32 : (3 / 2 : ℝ) ≤ (((r + 1) * k : ℕ) : ℝ) / 2 + 1 := by
        have h1 : (1 : ℝ) ≤ ((r + 1) * k : ℕ) := by
          have : 1 ≤ (r + 1) * k := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        linarith
      have hstep : Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
          (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ))) ≤
          ((6 / 5 : ℝ)⁻¹) ^ 2 := by
        have h1 : Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
            (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ))) ≤
            Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
              (((((r + 1) * k : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((k : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod_lb
        have h2 : Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
            (((((r + 1) * k : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((k : ℝ) + 1)) =
            (1 / ((((r + 1) * k : ℕ) : ℝ) / 2 + 1)) *
            (Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 / Real.Gamma ((k : ℝ) + 1)) := by
          field_simp
        have h3 : 1 / ((((r + 1) * k : ℕ) : ℝ) / 2 + 1) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
          linarith
        have h4 := gamma_half_sq_div_gamma_le_one k hk
        have h5 : (2 / 3 : ℝ) ≤ ((6 / 5 : ℝ)⁻¹) ^ 2 := by norm_num
        have hnn : 0 ≤ Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 / Real.Gamma ((k : ℝ) + 1) := by positivity
        calc Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
              (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ)))
            ≤ (1 / ((((r + 1) * k : ℕ) : ℝ) / 2 + 1)) *
              (Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 / Real.Gamma ((k : ℝ) + 1)) := by
                rw [← h2]; exact h1
          _ ≤ (2 / 3) * 1 := mul_le_mul h3 h4 hnn (by norm_num)
          _ ≤ ((6 / 5 : ℝ)⁻¹) ^ 2 := by linarith
      have hfactor : Real.Gamma ((k : ℝ) / 2 + 1) ^ (r + 3) /
          ((∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ))) *
            Real.Gamma ((((r + 1) * k : ℕ) : ℝ) / 2 + 1)) =
          (Real.Gamma ((k : ℝ) / 2 + 1) ^ (r + 1) /
            Real.Gamma ((((r + 1) * k : ℕ) : ℝ) / 2 + 1)) *
          (Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
            (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ)))) := by
        have hpow : Real.Gamma ((k : ℝ) / 2 + 1) ^ (r + 3) =
            Real.Gamma ((k : ℝ) / 2 + 1) ^ (r + 1) * Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 := by
          rw [← pow_add]
        rw [hpow]
        field_simp
      rw [hfactor]
      have hnn2 : 0 ≤ Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
          (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ))) := by positivity
      calc (Real.Gamma ((k : ℝ) / 2 + 1) ^ (r + 1) /
              Real.Gamma ((((r + 1) * k : ℕ) : ℝ) / 2 + 1)) *
            (Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
              (∏ j ∈ Finset.range k, ((((r + 1) * k : ℕ) : ℝ) / 2 + 1 + (j : ℝ))))
          ≤ (2 * ((6 / 5 : ℝ)⁻¹) ^ (r + 1)) * ((6 / 5 : ℝ)⁻¹) ^ 2 :=
            mul_le_mul hprev hstep hnn2 (by positivity)
        _ = 2 * ((6 / 5 : ℝ)⁻¹) ^ (r + 3) := by rw [pow_add]; ring

/-- Exact Lebesgue volume ratio of the non-rectangular `L_2` ball to its smallest enclosing
`sa`-rectangular `L_2` set (`main.tex:344–350, 934–942`). -/
theorem volume_ratio_nonRect_saRect [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) {β : ℝ} (hβ : 0 < β) :
    volume (nonRectPertSet S A β) / volume (saRectPertSet S A (fun _ _ ↦ β)) =
      ENNReal.ofReal
        (Real.Gamma (((Fintype.card S - 1 : ℕ) : ℝ) / 2 + 1) ^ (Fintype.card S * Fintype.card A) /
          Real.Gamma
            (((Fintype.card S * Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1)) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  rw [volume_nonRectPertSet hS β, volume_saRectPertSet hS β]
  have hβ_ne0 : ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hβ).ne'
  have hβ_top : ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hβ_ne0 hβ_top]
  rw [← ENNReal.ofReal_pow (by positivity)]
  have hG1 : 0 < Real.Gamma (((Fintype.card S - 1 : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma
      (((Fintype.card S * Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden_pos : 0 < (√Real.pi ^ (Fintype.card S - 1) /
      Real.Gamma (((Fintype.card S - 1 : ℕ) : ℝ) / 2 + 1)) ^ (Fintype.card S * Fintype.card A) := by
    positivity
  rw [← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1
  rw [div_pow, ← pow_mul, mul_comm (Fintype.card S - 1)]
  field_simp

/-- Exact Lebesgue volume ratio of the non-rectangular `L_2` ball to its smallest enclosing
`s`-rectangular `L_2` set (`main.tex:344–350, 934–942`). -/
theorem volume_ratio_nonRect_sRect [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) {β : ℝ} (hβ : 0 < β) :
    volume (nonRectPertSet S A β) / volume (sRectPertSet S A (fun _ ↦ β)) =
      ENNReal.ofReal
        (Real.Gamma (((Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1) ^ Fintype.card S /
          Real.Gamma
            (((Fintype.card S * Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1)) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  rw [volume_nonRectPertSet hS β, volume_sRectPertSet hS β]
  have hβ_ne0 : ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hβ).ne'
  have hβ_top : ENNReal.ofReal β ^ (Fintype.card S * Fintype.card A * (Fintype.card S - 1)) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.mul_div_mul_left _ _ hβ_ne0 hβ_top]
  rw [← ENNReal.ofReal_pow (by positivity)]
  have hG1 : 0 < Real.Gamma (((Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma
      (((Fintype.card S * Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden_pos : 0 < (√Real.pi ^ (Fintype.card A * (Fintype.card S - 1)) /
      Real.Gamma (((Fintype.card A * (Fintype.card S - 1) : ℕ) : ℝ) / 2 + 1)) ^
      Fintype.card S := by
    positivity
  rw [← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1
  rw [div_pow, ← pow_mul]
  have hexp : Fintype.card A * (Fintype.card S - 1) * Fintype.card S =
      Fintype.card S * Fintype.card A * (Fintype.card S - 1) := by ring
  rw [hexp]
  field_simp

/-- Volume Ratio Proposition (`main.tex:344–350, 934–942`, `sa`-rectangular bound):
`vol(U_2) / vol(U^{sa}_2) ≤ 2 * (6/5)^{-SA}` with `c_{sa} = 6/5 > 1`. -/
theorem volume_ratio_nonRect_saRect_le [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) {β : ℝ} (hβ : 0 < β) :
    volume (nonRectPertSet S A β) / volume (saRectPertSet S A (fun _ _ ↦ β)) ≤
      ENNReal.ofReal (2 * ((6 / 5 : ℝ)⁻¹) ^ (Fintype.card S * Fintype.card A)) := by
  rw [volume_ratio_nonRect_saRect hS hβ]
  exact ENNReal.ofReal_le_ofReal (gamma_pow_div_gamma_mul_le (by omega) _)

/-- Volume Ratio Proposition (`main.tex:344–350, 934–942`, `s`-rectangular bound):
`vol(U_2) / vol(U^{s}_2) ≤ 2 * (6/5)^{-S}` with `c_s = 6/5 > 1`. -/
theorem volume_ratio_nonRect_sRect_le [Fintype S] [Fintype A] [Nonempty A]
    (hS : 2 ≤ Fintype.card S) {β : ℝ} (hβ : 0 < β) :
    volume (nonRectPertSet S A β) / volume (sRectPertSet S A (fun _ ↦ β)) ≤
      ENNReal.ofReal (2 * ((6 / 5 : ℝ)⁻¹) ^ Fintype.card S) := by
  rw [volume_ratio_nonRect_sRect hS hβ]
  have hk : 1 ≤ Fintype.card A * (Fintype.card S - 1) :=
    Nat.mul_pos Fintype.card_pos (by omega)
  have hle := gamma_pow_div_gamma_mul_le hk (Fintype.card S)
  have hmk : Fintype.card S * (Fintype.card A * (Fintype.card S - 1)) =
      Fintype.card S * Fintype.card A * (Fintype.card S - 1) := by ring
  rw [hmk] at hle
  exact ENNReal.ofReal_le_ofReal hle

end VolumeRatios

end Papers.arxiv_2502_09432
