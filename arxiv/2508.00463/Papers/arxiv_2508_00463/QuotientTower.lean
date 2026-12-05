module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00463.AsymptoticInvariance
public import PaperLib.Algebra.MonoidAlgebra.FinitelyGeneratedAbelian

import Papers.arxiv_2508_00463.QuotientKernel

/-!
# Quotient Rokhlin Towers Without Essential Freeness (`arXiv:2508.00463`)

This module defines arbitrary-set cubic boundaries and extends the Rokhlin cube tower and
set-integral approximation theorem of `Papers.«arxiv-2508.00463».AsymptoticInvariance` by dropping
the essential freeness hypothesis `hfree`.

## Main declarations

- `Papers.«arxiv-2508.00463».outerSetBoundary`,
  `Papers.«arxiv-2508.00463».innerSetBoundary`,
  `Papers.«arxiv-2508.00463».setBoundary`: outer, inner, and total boundaries of an arbitrary set
  `U : Set X` at cubic scale `N`.
- `Papers.«arxiv-2508.00463».cubicErgodicAverage_indicator_compl_eq_of_not_mem_set`,
  `Papers.«arxiv-2508.00463».cubicErgodicAverage_indicator_compl_eq_zero_of_mem_set_sdiff`:
  invariance and vanishing of cubic averages of `f * 1_{X \ U}` off `setBoundary n U N`.
- `Papers.«arxiv-2508.00463».exists_almostInvariant_set_and_setIntegral_close`: existence of a
  measurable set `U` of exact measure `ENNReal.ofReal a` approximating `(1 - a) * ∫ f dμ` with
  arbitrarily small outer and inner boundaries, with no `hfree` assumption.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2508_00463

public section

/-! ### 1. Arbitrary-Set Boundaries and Ergodic Average Behavior -/

/-- The outer boundary `{x ∉ U | ∃ z ∈ cubicSet n N, z +ᵥ x ∈ U}` of a set `U : Set X` at cubic
scale `N`. -/
@[expose] def outerSetBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    Set X :=
  {x : X | x ∉ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∈ U}

/-- Definitional characterization of `outerSetBoundary`. -/
theorem outerSetBoundary_def (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    outerSetBoundary n U N = {x : X | x ∉ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∈ U} := rfl

/-- Membership characterization for `outerSetBoundary`. -/
@[simp]
theorem mem_outerSetBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} {x : X} :
    x ∈ outerSetBoundary n U N ↔ x ∉ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∈ U := Iff.rfl

/-- The inner boundary `{x ∈ U | ∃ z ∈ cubicSet n N, z +ᵥ x ∉ U}` of a set `U : Set X` at cubic
scale `N`. -/
@[expose] def innerSetBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    Set X :=
  {x : X | x ∈ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∉ U}

/-- Definitional characterization of `innerSetBoundary`. -/
theorem innerSetBoundary_def (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    innerSetBoundary n U N = {x : X | x ∈ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∉ U} := rfl

/-- Membership characterization for `innerSetBoundary`. -/
@[simp]
theorem mem_innerSetBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} {x : X} :
    x ∈ innerSetBoundary n U N ↔ x ∈ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∉ U := Iff.rfl

/-- The total boundary `outerSetBoundary n U N ∪ innerSetBoundary n U N` of a set `U : Set X` at
cubic scale `N`. -/
@[expose] def setBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    Set X :=
  outerSetBoundary n U N ∪ innerSetBoundary n U N

/-- Definitional characterization of `setBoundary`. -/
theorem setBoundary_def (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) :
    setBoundary n U N = outerSetBoundary n U N ∪ innerSetBoundary n U N := rfl

/-- Membership characterization for `setBoundary`. -/
@[simp]
theorem mem_setBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} {x : X} :
    x ∈ setBoundary n U N ↔ x ∈ outerSetBoundary n U N ∨ x ∈ innerSetBoundary n U N := Iff.rfl

/-- Measurability of `outerSetBoundary` when `U` is measurable. -/
theorem measurableSet_outerSetBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [VAdd (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} (hUm : MeasurableSet U) :
    MeasurableSet (outerSetBoundary n U N) := by
  have heq : outerSetBoundary n U N =
      Uᶜ ∩ ⋃ z ∈ cubicSet n N, (fun x : X ↦ z +ᵥ x) ⁻¹' U := by
    ext x; simp [outerSetBoundary_def]
  rw [heq]
  exact hUm.compl.inter (MeasurableSet.biUnion (cubicSet n N).countable_toSet fun z _ ↦
    (measurable_const_vadd z) hUm)

/-- Measurability of `innerSetBoundary` when `U` is measurable. -/
theorem measurableSet_innerSetBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [VAdd (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} (hUm : MeasurableSet U) :
    MeasurableSet (innerSetBoundary n U N) := by
  have heq : innerSetBoundary n U N =
      U ∩ ⋃ z ∈ cubicSet n N, (fun x : X ↦ z +ᵥ x) ⁻¹' Uᶜ := by
    ext x; simp [innerSetBoundary_def]
  rw [heq]
  exact hUm.inter (MeasurableSet.biUnion (cubicSet n N).countable_toSet fun z _ ↦
    (measurable_const_vadd z) hUm.compl)

/-- Measurability of `setBoundary` when `U` is measurable. -/
theorem measurableSet_setBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [VAdd (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {U : Set X} {N : ℕ} (hUm : MeasurableSet U) :
    MeasurableSet (setBoundary n U N) :=
  (measurableSet_outerSetBoundary hUm).union (measurableSet_innerSetBoundary hUm)

/-- Monotonicity of `outerSetBoundary` in the averaging scale `N`. -/
theorem outerSetBoundary_mono {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {N M : ℕ} (hNM : N ≤ M) (U : Set X) :
    outerSetBoundary n U N ⊆ outerSetBoundary n U M :=
  fun _ ⟨hxU, z, hz, hzx⟩ ↦ ⟨hxU, z, MeasureTheory.cubeBox_mono n hNM hz, hzx⟩

/-- Monotonicity of `setBoundary` in the averaging scale `N`. -/
theorem setBoundary_mono {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {N M : ℕ} (hNM : N ≤ M) (U : Set X) :
    setBoundary n U N ⊆ setBoundary n U M :=
  Set.union_subset_union (outerSetBoundary_mono hNM U)
    fun _ ⟨hxU, z, hz, hzx⟩ ↦ ⟨hxU, z, MeasureTheory.cubeBox_mono n hNM hz, hzx⟩

/-- Exact invariance of cubic averages off `U ∪ setBoundary n U N`: if `x ∉ U` and
`x ∉ setBoundary n U N`, then `z +ᵥ x ∉ U` for every `z ∈ cubicSet n N`, so
`A(x, N, f · 1_{X \ U}) = A(x, N, f)`. -/
theorem cubicErgodicAverage_indicator_compl_eq_of_not_mem_set {n : ℕ} {X : Type*}
    [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) [DecidablePred (· ∈ U)] (f : X → ℝ) {x : X}
    (hxU : x ∉ U) (hxB : x ∉ setBoundary n U N) :
    cubicErgodicAverage n N (fun y ↦ if y ∈ U then 0 else f y) x =
      cubicErgodicAverage n N f x := by
  classical
  simp only [cubicErgodicAverage_apply]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzU : z +ᵥ x ∉ U := fun hzx ↦ hxB (Or.inl ⟨hxU, z, hz, hzx⟩)
  simp only [hzU, ↓reduceIte]

/-- Exact vanishing of cubic averages on `U \ setBoundary n U N`: if `x ∈ U` and
`x ∉ setBoundary n U N`, then `z +ᵥ x ∈ U` for every `z ∈ cubicSet n N`, so
`A(x, N, f · 1_{X \ U}) = 0`. -/
theorem cubicErgodicAverage_indicator_compl_eq_zero_of_mem_set_sdiff {n : ℕ} {X : Type*}
    [VAdd (Fin n → ℤ) X] (U : Set X) (N : ℕ) [DecidablePred (· ∈ U)] (f : X → ℝ) {x : X}
    (hxU : x ∈ U) (hxB : x ∉ setBoundary n U N) :
    cubicErgodicAverage n N (fun y ↦ if y ∈ U then 0 else f y) x = 0 := by
  classical
  simp only [cubicErgodicAverage_apply]
  have hsum0 : ∑ z ∈ cubicSet n N, (if z +ᵥ x ∈ U then 0 else f (z +ᵥ x)) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzU : z +ᵥ x ∈ U := by
      by_contra hzx
      exact hxB (Or.inr ⟨hxU, z, hz, hzx⟩)
    simp only [hzU, ↓reduceIte]
  rw [hsum0, mul_zero]

/-! ### 2. Quotient Rokhlin Towers and Main Theorem Without Freeness -/

/-- **Quotient Rokhlin tower approximation without freeness (`arXiv:2508.00463`)**: for `n ≥ 1`,
any ergodic measure-preserving `Fin n → ℤ`-action on a countably separated atomless probability
space `(X, μ)` (without assuming essential freeness), any `f ∈ L^1(X, μ)`, `a ∈ (0, 1)`, `η > 0`,
`N_scale ≥ 1`, and `δ_bdry > 0`, there exists a measurable set `U` of exact measure
`ENNReal.ofReal a` such that `|∫_{X \ U} f dμ - (1 - a) ∫_X f dμ| < η` and both
`outerSetBoundary n U N_scale` and `innerSetBoundary n U N_scale` have measure
`< ENNReal.ofReal δ_bdry`. -/
theorem exists_almostInvariant_set_and_setIntegral_close {n : ℕ} (_hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {η : ℝ} (hη : 0 < η) (N_scale : ℕ) (_hN : 1 ≤ N_scale) {δ_bdry : ℝ} (hδ_bdry : 0 < δ_bdry) :
    ∃ U : Set X, MeasurableSet U ∧ μ U = ENNReal.ofReal a ∧
      |∫ x in Set.univ \ U, f x ∂μ - (1 - a) * ∫ x, f x ∂μ| < η ∧
      μ (outerSetBoundary n U N_scale) < ENNReal.ofReal δ_bdry ∧
      μ (innerSetBoundary n U N_scale) < ENNReal.ofReal δ_bdry := by
  classical
  obtain ⟨X₀, hX₀m, hX₀c, hX₀_inv, r, hr, T', _, _, K, eG, act, hact_meas, hact_inv,
    hact_compat, S, hSm, hS_T, hS_disj, hS_meas⟩ :=
    exists_quotient_saturated_rokhlin_tower (n := n) (μ := μ) ha0 ha1
  let Y := {x : X // x ∈ X₀}
  let hemb := MeasurableEmbedding.subtype_coe hX₀m
  let μY : Measure Y := μ.comap Subtype.val
  have hμY_apply : ∀ {s : Set Y}, MeasurableSet s → μY s = μ (Subtype.val '' s) := fun hs ↦
    Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hemb.measurableSet_image.mpr h) μ hs
  have hμY_prob : IsProbabilityMeasure μY := ⟨by
    rw [hμY_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hX₀m).mp hX₀c⟩
  let coordProj : (Fin n → ℤ) → (Fin r → ℤ) := fun z ↦ (eG (QuotientAddGroup.mk z)).1
  let torsProj : (Fin n → ℤ) → T' := fun z ↦ (eG (QuotientAddGroup.mk z)).2
  have hact_split : ∀ (z : Fin n → ℤ) (y : Y),
      (⟨z +ᵥ y.1, hX₀_inv z y.2⟩ : Y) =
        @VAdd.vadd _ _ act.toVAdd (coordProj z, torsProj z) y := fun z y ↦
    (hact_compat z y).symm
  let U_Y : ℕ → Set Y := fun k ↦ ⋃ w ∈ cubeBox r (k + 1),
    @VAdd.vadd _ _ act.toVAdd (w, (0 : T')) '' S k
  let U_X : ℕ → Set X := fun k ↦ Subtype.val '' U_Y k
  have hUY_m : ∀ k, MeasurableSet (U_Y k) := fun k ↦
    let _ : AddAction ((Fin r → ℤ) × T') Y := act
    MeasurableSet.biUnion (cubeBox r (k + 1)).countable_toSet fun w _ ↦
      (measurableEmbedding_const_vadd (w, (0 : T'))).measurableSet_image.mpr (hSm k)
  have hUX_m : ∀ k, MeasurableSet (U_X k) := fun k ↦ hemb.measurableSet_image.mpr (hUY_m k)
  have hUX_meas : ∀ k, μ (U_X k) = ENNReal.ofReal a := fun k ↦ by
    rw [← hμY_apply (hUY_m k)]; exact hS_meas k
  have hUY_T_inv : ∀ (k : ℕ) (t : T'),
      @VAdd.vadd _ _ act.toVAdd ((0 : Fin r → ℤ), t) '' U_Y k = U_Y k := by
    let _ : AddAction ((Fin r → ℤ) × T') Y := act
    intro k t; ext y; simp only [U_Y, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨w, hw, s, hs, rfl⟩, rfl⟩
      refine ⟨w, hw, ((0 : Fin r → ℤ), t) +ᵥ s, ?_, ?_⟩
      · rw [← hS_T k t]; exact mem_image_of_mem _ hs
      · change (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), t) +ᵥ s) =
          ((0 : Fin r → ℤ), t) +ᵥ ((w, (0 : T')) +ᵥ s)
        rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [add_comm]
    · rintro ⟨w, hw, s, hs, rfl⟩
      have hs' : ((0 : Fin r → ℤ), -t) +ᵥ s ∈ S k := by
        rw [← hS_T k (-t)]; exact mem_image_of_mem _ hs
      refine ⟨(w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), -t) +ᵥ s), ⟨w, hw, _, hs', rfl⟩, ?_⟩
      change ((0 : Fin r → ℤ), t) +ᵥ ((w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), -t) +ᵥ s)) =
        (w, (0 : T')) +ᵥ s
      rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp
  have hvadd_UX : ∀ (k : ℕ) (z : Fin n → ℤ),
      z +ᵥ U_X k = Subtype.val '' (@VAdd.vadd _ _ act.toVAdd (coordProj z, (0 : T')) '' U_Y k) := by
    let _ : AddAction ((Fin r → ℤ) × T') Y := act
    intro k z; ext x; simp only [U_X, mem_vadd_set_iff_neg_vadd_mem, mem_image]
    constructor
    · rintro ⟨y, hy, hzx⟩
      have hzx' : z +ᵥ y.1 = x := by rw [hzx, vadd_neg_vadd]
      have hx0 : x ∈ X₀ := hzx' ▸ hX₀_inv z y.2
      have h1 : (⟨x, hx0⟩ : Y) = (coordProj z, torsProj z) +ᵥ y :=
        (Subtype.ext hzx'.symm).trans (hact_split z y)
      have h2 : (coordProj z, (0 : T')) +ᵥ (((0 : Fin r → ℤ), torsProj z) +ᵥ y) = ⟨x, hx0⟩ := by
        rw [← add_vadd, h1]; congr 1; ext <;> simp
      refine ⟨⟨x, hx0⟩, ⟨((0 : Fin r → ℤ), torsProj z) +ᵥ y, ?_, h2⟩, rfl⟩
      rw [← hUY_T_inv k (torsProj z)]; exact mem_image_of_mem _ hy
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : ((0 : Fin r → ℤ), -torsProj z) +ᵥ y ∈ U_Y k := by
        rw [← hUY_T_inv k (-torsProj z)]; exact mem_image_of_mem _ hy
      refine ⟨_, hy', ?_⟩
      have h3 := congrArg Subtype.val (hact_split z (((0 : Fin r → ℤ), -torsProj z) +ᵥ y))
      dsimp only at h3
      calc (((0 : Fin r → ℤ), -torsProj z) +ᵥ y).1
          = (-z) +ᵥ (z +ᵥ (((0 : Fin r → ℤ), -torsProj z) +ᵥ y).1) := (neg_vadd_vadd z _).symm
        _ = (-z) +ᵥ (@VAdd.vadd _ _ act.toVAdd (coordProj z, (0 : T')) y).1 := by
          rw [h3]
          change -z +ᵥ (((coordProj z, torsProj z) +ᵥ
            ((0 : Fin r → ℤ), -torsProj z) +ᵥ y) : Y).1 =
            -z +ᵥ (((coordProj z, (0 : T')) +ᵥ y) : Y).1
          rw [← add_vadd, show (coordProj z, torsProj z) + ((0 : Fin r → ℤ), -torsProj z) =
            (coordProj z, (0 : T')) from by ext <;> simp]
  let actR : AddAction (Fin r → ℤ) Y :=
    { vadd := fun w y ↦ @VAdd.vadd _ _ act.toVAdd (w, (0 : T')) y
      zero_vadd := fun y ↦ act.zero_vadd y
      add_vadd := fun w₁ w₂ y ↦ by
        let _ : AddAction ((Fin r → ℤ) × T') Y := act
        change (w₁ + w₂, (0 : T')) +ᵥ y = (w₁, (0 : T')) +ᵥ ((w₂, (0 : T')) +ᵥ y)
        rw [← add_vadd]; congr 1; ext <;> simp }
  have hactR_meas : @MeasurableConstVAdd (Fin r → ℤ) Y actR.toVAdd _ :=
    { measurable_const_vadd := fun w ↦ hact_meas.measurable_const_vadd (w, 0) }
  have hactR_inv : @VAddInvariantMeasure (Fin r → ℤ) Y actR.toVAdd _ μY :=
    { measure_preimage_vadd := fun w _ hs ↦ hact_inv.measure_preimage_vadd (w, 0) hs }
  let C_X : ℕ → Set X := fun k ↦ Set.univ \ U_X k
  have hCm : ∀ k, MeasurableSet (C_X k) := fun k ↦ MeasurableSet.univ.diff (hUX_m k)
  have hCmeas : ∀ k, μ (C_X k) = ENNReal.ofReal (1 - a) := fun k ↦ by
    have hsum : μ (C_X k) + μ (U_X k) = 1 := by
      have h1 := measure_sdiff_add_inter (μ := μ) Set.univ (hUX_m k)
      rwa [Set.univ_inter, measure_univ] at h1
    rw [ENNReal.ofReal_sub 1 ha0.le, ENNReal.ofReal_one]
    calc μ (C_X k) = (μ (C_X k) + μ (U_X k)) - μ (U_X k) :=
          (ENNReal.add_sub_cancel_right (hUX_meas k ▸ ENNReal.ofReal_ne_top)).symm
      _ = 1 - ENNReal.ofReal a := by rw [hsum, hUX_meas k]
  have hinv : ∀ z : Fin n → ℤ,
      Tendsto (fun k : ℕ ↦ μ (symmDiff (z +ᵥ C_X k) (C_X k))) atTop (𝓝 0) := by
    intro z
    have hsymm_eq : ∀ k, symmDiff (z +ᵥ C_X k) (C_X k) =
        Subtype.val '' symmDiff (@VAdd.vadd _ _ actR.toVAdd (coordProj z) '' U_Y k) (U_Y k) := by
      intro k
      have h1 : symmDiff (z +ᵥ C_X k) (C_X k) = symmDiff (z +ᵥ U_X k) (U_X k) := by
        have hcomp : z +ᵥ C_X k = Set.univ \ (z +ᵥ U_X k) := by
          ext x; simp [C_X, mem_vadd_set_iff_neg_vadd_mem]
        rw [hcomp]; ext x; simp only [C_X, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_univ, true_and]
        tauto
      rw [h1, hvadd_UX k z]
      exact (Set.image_symmDiff Subtype.val_injective _ _).symm
    let Kz : ℕ := Finset.univ.sup fun i : Fin r ↦ (coordProj z i).natAbs
    have hbound : ∀ k, μ (symmDiff (z +ᵥ C_X k) (C_X k)) ≤
        2 * ENNReal.ofReal ((1 + 2 * (Kz : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ r - 1) := fun k ↦ by
      let _ : AddAction (Fin r → ℤ) Y := actR
      rw [hsymm_eq k]
      change μ (Subtype.val '' symmDiff ((fun y ↦ coordProj z +ᵥ y) '' U_Y k) (U_Y k)) ≤ _
      rw [← hμY_apply (MeasurableSet.symmDiff
        ((measurableEmbedding_const_vadd (coordProj z)).measurableSet_image.mpr (hUY_m k))
        (hUY_m k))]
      exact @measure_vadd_tower_symmDiff_le r Y _ actR hactR_meas μY hμY_prob hactR_inv
        (k + 1) (Nat.succ_pos k) (S k) (hSm k) (hS_disj k) (coordProj z)
    have hcast : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim : Tendsto (fun k : ℕ ↦
        2 * ENNReal.ofReal ((1 + 2 * (Kz : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ r - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * (Kz : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcast
      have h2 : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal ((1 + 2 * (Kz : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ r - 1)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        simpa using ((hc1.add h1).pow r).sub hc1
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofNat_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hbound
  have hlim_int := tendsto_setIntegral_of_tendsto_measure_vadd_symmDiff hCm
    (sub_nonneg.mpr ha1.le) (tendsto_const_nhds.congr fun k ↦ (hCmeas k).symm) hinv hf
  obtain ⟨K_int, hK_int⟩ := Metric.tendsto_atTop.mp hlim_int η hη
  let M : ℕ := (cubicSet n N_scale).sup fun z ↦
    Finset.univ.sup fun i : Fin r ↦ (coordProj z i).natAbs
  have hM_bound : ∀ z ∈ cubicSet n N_scale, ∀ i : Fin r, (coordProj z i).natAbs ≤ M :=
    fun z hz i ↦ (Finset.le_sup (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun w ↦ Finset.univ.sup fun j : Fin r ↦ (coordProj w j).natAbs) hz)
  have hcast_M : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_add] using tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim_M : Tendsto (fun k : ℕ ↦ (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast_M
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim_out : Tendsto (fun k : ℕ ↦
      (1 + (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r - 1) atTop (𝓝 0) := by
    simpa using ((hc1.add hlim_M).pow r).sub hc1
  have hlim_in : Tendsto (fun k : ℕ ↦
      1 - (1 - (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r) atTop (𝓝 0) := by
    simpa using hc1.sub ((hc1.sub hlim_M).pow r)
  obtain ⟨K_out, hK_out⟩ := Filter.eventually_atTop.mp
    (hlim_out.eventually (gt_mem_nhds hδ_bdry))
  obtain ⟨K_in, hK_in⟩ := Filter.eventually_atTop.mp
    (hlim_in.eventually (gt_mem_nhds hδ_bdry))
  let k := max K_int (max K_out (max K_in (2 * M)))
  have hk_int : K_int ≤ k := le_max_left _ _
  have hk_out : K_out ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_in : K_in ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hk_M : 2 * M ≤ k + 1 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (Nat.le_succ _)
  have hU_tower : μY (U_Y k) = (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) * μY (S k) := by
    let _ : AddAction (Fin r → ℤ) Y := actR
    calc μY (U_Y k) = ∑ w ∈ cubeBox r (k + 1), μY (w +ᵥ S k) :=
          measure_biUnion_finset
            (fun w₁ hw₁ w₂ hw₂ hne ↦ hS_disj k (show (⟨w₁, hw₁⟩ : cubeBox r (k + 1)) ≠
              ⟨w₂, hw₂⟩ from fun heq ↦ hne (congrArg Subtype.val heq)))
            (fun w _ ↦ (measurableEmbedding_const_vadd w).measurableSet_image.mpr (hSm k))
      _ = ∑ _ ∈ cubeBox r (k + 1), μY (S k) := Finset.sum_congr rfl fun w _ ↦ by
          have := hactR_inv.measure_preimage_vadd (-w) (hSm k)
          simp
      _ = (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) * μY (S k) := by
          rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
  have hS_bound : (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) * μY (S k) ≤ 1 := by
    rw [← hU_tower, hμY_apply (hUY_m k), hUX_meas k, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ha1.le
  have hS_le_inv : μY (S k) ≤ (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
    have hne0 : (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnet : (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc μY (S k)
      _ = (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ * ((((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞) * μY (S k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnet, one_mul]
      _ ≤ (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hS_bound zero_le
      _ = (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ := mul_one _
  have hout_lt : μ (outerSetBoundary n (U_X k) N_scale) < ENNReal.ofReal δ_bdry := by
    let extBox : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦
      Finset.Icc (1 - (M : ℤ)) (((k + 1 : ℕ) : ℤ) + (M : ℤ))
    let diffBox : Finset (Fin r → ℤ) := extBox \ cubeBox r (k + 1)
    have hsub_ext : cubeBox r (k + 1) ⊆ extBox := fun w hw ↦
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by
        have hwi := (mem_cubeBox_iff r (k + 1) w).mp hw i; omega)
    have hout_sub : outerSetBoundary n (U_X k) N_scale ⊆
        X₀ᶜ ∪ Subtype.val '' ⋃ d ∈ diffBox, @VAdd.vadd _ _ actR.toVAdd d '' S k := by
      let _ : AddAction ((Fin r → ℤ) × T') Y := act
      rintro x ⟨hxU, z, hz, hzx⟩
      by_cases hx0 : x ∈ X₀
      · right
        let y : Y := ⟨x, hx0⟩
        have hyU : y ∉ U_Y k := fun hy ↦ hxU ⟨y, hy, rfl⟩
        rcases hzx with ⟨y', hy', hy'_eq⟩
        have hy'_eq' : y' = ⟨z +ᵥ x, hX₀_inv z hx0⟩ := Subtype.ext hy'_eq
        rw [hy'_eq', hact_split z y] at hy'
        have hy_rot : @VAdd.vadd _ _ actR.toVAdd (coordProj z) y ∈ U_Y k := by
          have h1 : ((0 : Fin r → ℤ), -torsProj z) +ᵥ
              ((coordProj z, torsProj z) +ᵥ y) ∈ U_Y k := by
            rw [← hUY_T_inv k (-torsProj z)]; exact mem_image_of_mem _ hy'
          rwa [← add_vadd, show ((0, -torsProj z) + (coordProj z, torsProj z)) =
            (coordProj z, (0 : T')) from by ext <;> simp] at h1
        rcases mem_iUnion₂.mp hy_rot with ⟨w, hw, s, hs, hws⟩
        have hys : y = @VAdd.vadd _ _ actR.toVAdd (w - coordProj z) s := by
          let _ : AddAction (Fin r → ℤ) Y := actR
          change w +ᵥ s = coordProj z +ᵥ y at hws
          have h1 := congrArg ((-coordProj z) +ᵥ ·) hws.symm
          rw [← add_vadd, ← add_vadd, neg_add_cancel, zero_vadd, add_comm,
            ← sub_eq_add_neg] at h1
          exact h1
        have hwz_ext : w - coordProj z ∈ extBox := Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_Icc.mpr (by
            have hwi := (mem_cubeBox_iff r (k + 1) w).mp hw i
            have hzi := abs_le.mp (Int.natCast_natAbs (coordProj z i) ▸
              Int.ofNat_le.mpr (hM_bound z hz i))
            dsimp only [Pi.sub_apply]; omega)
        have hwz_not : w - coordProj z ∉ cubeBox r (k + 1) := fun hwzc ↦
          hyU (mem_iUnion₂.mpr ⟨w - coordProj z, hwzc, s, hs, hys.symm⟩)
        exact ⟨y, mem_iUnion₂.mpr ⟨w - coordProj z, Finset.mem_sdiff.mpr ⟨hwz_ext, hwz_not⟩,
          s, hs, hys.symm⟩, rfl⟩
      · exact Or.inl hx0
    have hdiff_card : diffBox.card = (k + 1 + 2 * M) ^ r - (k + 1) ^ r := by
      rw [Finset.card_sdiff_of_subset hsub_ext, card_cubeBox, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 - (M : ℤ)) (((k + 1 : ℕ) : ℤ) + (M : ℤ))).card =
          k + 1 + 2 * M := by rw [Int.card_Icc]; omega
      rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv_eq : ((diffBox.card : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((1 + (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r - 1) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsub_real : (((k + 1 + 2 * M : ℕ) : ℝ) ^ r - ((k + 1 : ℕ) : ℝ) ^ r) =
          (((k + 1 : ℕ) ^ r : ℕ) : ℝ) * ((1 + (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r - 1) := by
        rw [Nat.cast_pow, mul_sub, mul_one, ← mul_pow]; congr 2; push_cast; field_simp
      rw [← ENNReal.ofReal_natCast, hdiff_card,
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) r), Nat.cast_pow, Nat.cast_pow, hsub_real,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_right_comm,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
    have hle_diff : μ (outerSetBoundary n (U_X k) N_scale) ≤
        ((diffBox.card : ℕ) : ℝ≥0∞) * μY (S k) := by
      let _ : AddAction (Fin r → ℤ) Y := actR
      have hms_diff : MeasurableSet (⋃ d ∈ diffBox, d +ᵥ S k) :=
        Finset.measurableSet_biUnion diffBox fun d _ ↦
          (measurableEmbedding_const_vadd d).measurableSet_image.mpr (hSm k)
      calc μ (outerSetBoundary n (U_X k) N_scale)
        _ ≤ μ X₀ᶜ + μ (Subtype.val '' ⋃ d ∈ diffBox, d +ᵥ S k) :=
            (measure_mono hout_sub).trans (measure_union_le _ _)
        _ = μY (⋃ d ∈ diffBox, d +ᵥ S k) := by
            rw [hX₀c, zero_add]; exact (hμY_apply hms_diff).symm
        _ ≤ ∑ d ∈ diffBox, μY (d +ᵥ S k) := measure_biUnion_finset_le _ _
        _ = ∑ _ ∈ diffBox, μY (S k) := Finset.sum_congr rfl fun d _ ↦ by
            have := hactR_inv.measure_preimage_vadd (-d) (hSm k)
            simp
        _ = ((diffBox.card : ℕ) : ℝ≥0∞) * μY (S k) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc μ (outerSetBoundary n (U_X k) N_scale)
      _ ≤ ((diffBox.card : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ :=
          hle_diff.trans (mul_le_mul_of_nonneg_left hS_le_inv zero_le)
      _ = ENNReal.ofReal ((1 + (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r - 1) := hdiv_eq
      _ < ENNReal.ofReal δ_bdry := (ENNReal.ofReal_lt_ofReal_iff hδ_bdry).mpr (hK_out k hk_out)
  have hin_lt : μ (innerSetBoundary n (U_X k) N_scale) < ENNReal.ofReal δ_bdry := by
    let coreBox : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦
      Finset.Icc (1 + (M : ℤ)) (((k + 1 : ℕ) : ℤ) - (M : ℤ))
    let shellBox : Finset (Fin r → ℤ) := cubeBox r (k + 1) \ coreBox
    have hcore_sub : coreBox ⊆ cubeBox r (k + 1) := fun w hw ↦
      (mem_cubeBox_iff r (k + 1) w).mpr fun i ↦ by
        have hwi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i); omega
    have hin_sub : innerSetBoundary n (U_X k) N_scale ⊆
        Subtype.val '' ⋃ d ∈ shellBox, @VAdd.vadd _ _ actR.toVAdd d '' S k := by
      let _ : AddAction ((Fin r → ℤ) × T') Y := act
      rintro x ⟨hxU, z, hz, hzx⟩
      rcases hxU with ⟨y, hyU, rfl⟩
      rcases mem_iUnion₂.mp hyU with ⟨w, hw, s, hs, hws⟩
      have hw_not_core : w ∉ coreBox := by
        intro hwcore; apply hzx
        have hmem_Y : @VAdd.vadd _ _ actR.toVAdd (w + coordProj z) s ∈ U_Y k :=
          mem_iUnion₂.mpr ⟨w + coordProj z, (mem_cubeBox_iff r (k + 1) _).mpr fun i ↦ by
            have hwi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hwcore i)
            have hzi := abs_le.mp (Int.natCast_natAbs (coordProj z i) ▸
              Int.ofNat_le.mpr (hM_bound z hz i))
            dsimp only [Pi.add_apply]; omega, s, hs, rfl⟩
        have hmem_T : (coordProj z, torsProj z) +ᵥ y ∈ U_Y k := by
          have h1 : ((0 : Fin r → ℤ), torsProj z) +ᵥ
              (@VAdd.vadd _ _ actR.toVAdd (w + coordProj z) s) ∈ U_Y k := by
            rw [← hUY_T_inv k (torsProj z)]; exact mem_image_of_mem _ hmem_Y
          have h2 : ((0 : Fin r → ℤ), torsProj z) +ᵥ
              (@VAdd.vadd _ _ actR.toVAdd (w + coordProj z) s) =
              (coordProj z, torsProj z) +ᵥ y := by
            rw [← hws]; change ((0 : Fin r → ℤ), torsProj z) +ᵥ ((w + coordProj z, (0 : T')) +ᵥ s) =
              (coordProj z, torsProj z) +ᵥ ((w, (0 : T')) +ᵥ s)
            rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [add_comm]
          rwa [← h2]
        have hmem_T' : (⟨z +ᵥ y.1, hX₀_inv z y.2⟩ : Y) ∈ U_Y k := by
          rw [hact_split z y]; exact hmem_T
        exact ⟨⟨z +ᵥ y.1, hX₀_inv z y.2⟩, hmem_T', rfl⟩
      exact ⟨y, mem_iUnion₂.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hw_not_core⟩, s, hs, hws⟩, rfl⟩
    have hshell_card : shellBox.card = (k + 1) ^ r - (k + 1 - 2 * M) ^ r := by
      rw [Finset.card_sdiff_of_subset hcore_sub, card_cubeBox, Fintype.card_piFinset]
      have hc : (Finset.Icc (1 + (M : ℤ)) (((k + 1 : ℕ) : ℤ) - (M : ℤ))).card =
          k + 1 - 2 * M := by rw [Int.card_Icc]; omega
      rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv_eq : ((shellBox.card : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (1 - (1 - (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsub_real : (((k + 1 : ℕ) : ℝ) ^ r - ((k + 1 - 2 * M : ℕ) : ℝ) ^ r) =
          (((k + 1 : ℕ) ^ r : ℕ) : ℝ) * (1 - (1 - (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r) := by
        rw [Nat.cast_pow, mul_sub, mul_one, ← mul_pow, Nat.cast_sub hk_M]
        congr 2; push_cast; field_simp
      rw [← ENNReal.ofReal_natCast, hshell_card,
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) r), Nat.cast_pow, Nat.cast_pow, hsub_real,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_right_comm,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
    have hle_shell : μ (innerSetBoundary n (U_X k) N_scale) ≤
        ((shellBox.card : ℕ) : ℝ≥0∞) * μY (S k) := by
      let _ : AddAction (Fin r → ℤ) Y := actR
      have hms_shell : MeasurableSet (⋃ d ∈ shellBox, d +ᵥ S k) :=
        Finset.measurableSet_biUnion shellBox fun d _ ↦
          (measurableEmbedding_const_vadd d).measurableSet_image.mpr (hSm k)
      calc μ (innerSetBoundary n (U_X k) N_scale)
        _ ≤ μ (Subtype.val '' ⋃ d ∈ shellBox, d +ᵥ S k) := measure_mono hin_sub
        _ = μY (⋃ d ∈ shellBox, d +ᵥ S k) := (hμY_apply hms_shell).symm
        _ ≤ ∑ d ∈ shellBox, μY (d +ᵥ S k) := measure_biUnion_finset_le _ _
        _ = ∑ _ ∈ shellBox, μY (S k) := Finset.sum_congr rfl fun d _ ↦ by
            have := hactR_inv.measure_preimage_vadd (-d) (hSm k)
            simp
        _ = ((shellBox.card : ℕ) : ℝ≥0∞) * μY (S k) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc μ (innerSetBoundary n (U_X k) N_scale)
      _ ≤ ((shellBox.card : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) ^ r : ℕ) : ℝ≥0∞)⁻¹ :=
          hle_shell.trans (mul_le_mul_of_nonneg_left hS_le_inv zero_le)
      _ = ENNReal.ofReal (1 - (1 - (2 * (M : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ r) := hdiv_eq
      _ < ENNReal.ofReal δ_bdry := (ENNReal.ofReal_lt_ofReal_iff hδ_bdry).mpr (hK_in k hk_in)
  exact ⟨U_X k, hUX_m k, hUX_meas k, by simpa [C_X, Real.dist_eq] using hK_int k hk_int,
    hout_lt, hin_lt⟩

end

end Papers.arxiv_2508_00463
