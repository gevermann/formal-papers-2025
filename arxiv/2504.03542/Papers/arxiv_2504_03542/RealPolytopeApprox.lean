module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.StrongUniqueness
public import Papers.arxiv_2504_03542.RealFormPolytope
public import Papers.arxiv_2504_03542.RealSubspaces

import PaperLib.Analysis.PolyhedralBanach.UnitBall
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2504_03542.GeneralRealApprox
import Papers.arxiv_2504_03542.PolytopeBestApprox

/-!
# Theorems `twrpolytope` and `twrl12`: Best Approximation in Real Subspaces

Formalization of Theorems `twrpolytope` and `twrl12` from Section 4b
(`2StrongUniquenessJATSource.tex`, lines 603–690) of Kobos and Lewicki:
- Theorem `twrpolytope`: uniqueness of a best approximation to a real vector in a real subspace
  forces the best approximation to be real and `2`-strongly unique both for complex polytope norms
  with real vertices (`twrpolytope_of_isVertexSystem`) and for adjoint complex polytope norms with
  real facets (`twrpolytope_of_isFacetSystem`), where in the adjoint case every `α < 2` fails
  whenever `Y ≠ ⊥`;
- Theorem `twrl12`: strengthening to `1`-strong uniqueness for real vectors and real subspaces in
  complex `ℓ₁^n` (`twrl12`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset
open scoped ComplexOrder

public section

/-! ### Private algebraic, projection, and coordinate-part helpers -/

private lemma finiteDimensional_real_of_basis {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) : FiniteDimensional ℝ X := by
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  exact Module.Finite.trans ℂ X

private lemma realPartOf_sum_smul {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ}
    (a : Fin N → ℂ) {u : Fin N → X} (hu : ∀ j : Fin N, u j ∈ realSpan b) :
    realPartOf b (∑ j : Fin N, a j • u j) = ∑ j : Fin N, (a j).re • u j := by
  change realPartOfLinearMap b (∑ j : Fin N, a j • u j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ realPartOf_smul_of_mem_realSpan b (a j) (hu j)

private lemma imagPartOf_sum_smul {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ}
    (a : Fin N → ℂ) {u : Fin N → X} (hu : ∀ j : Fin N, u j ∈ realSpan b) :
    imagPartOf b (∑ j : Fin N, a j • u j) = ∑ j : Fin N, (a j).im • u j := by
  rw [imagPartOf_eq_realPartOf_neg_I_smul, Finset.smul_sum]
  change realPartOfLinearMap b (∑ j : Fin N, (-Complex.I) • (a j • u j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realPartOfLinearMap_apply, ← imagPartOf_eq_realPartOf_neg_I_smul,
    imagPartOf_smul_of_mem_realSpan b (a j) (hu j)]

private lemma sub_eq_sub_realPartOf_add_I_smul_neg_imagPartOf {ι X : Type*} [Fintype ι]
    [AddCommGroup X] [Module ℂ X] (b : Module.Basis ι ℂ X) (x y : X) :
    x - y = (x - realPartOf b y) + Complex.I • (-imagPartOf b y) := by
  have hy := realPartOf_add_I_smul_imagPartOf b y
  calc x - y = x - (realPartOf b y + Complex.I • imagPartOf b y) := by rw [hy]
    _ = (x - realPartOf b y) + Complex.I • (-imagPartOf b y) := by rw [smul_neg]; abel

private lemma metricProjSet_sub_eq_singleton_zero {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (Y : Submodule 𝕜 E) {x y₀ : E}
    (huniq : NormedSpace.metricProjSet (Y : Set E) x = {y₀}) :
    y₀ ∈ Y ∧ NormedSpace.metricProjSet (Y : Set E) (x - y₀) = {0} := by
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x := huniq ▸ Set.mem_singleton y₀
  have hy₀ : y₀ ∈ Y := NormedSpace.metricProjSet_subset (Y : Set E) x hy₀_proj
  refine ⟨hy₀, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_singleton_iff, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
  refine ⟨fun ⟨hzY, hz_min⟩ ↦ ?_, ?_⟩
  · have hmem : z + y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
        ⟨Y.add_mem hzY hy₀, fun w hw ↦ by
          rw [show x - (z + y₀) = (x - y₀) - z by abel,
            show x - w = (x - y₀) - (w - y₀) by abel]
          exact hz_min (w - y₀) (Y.sub_mem hw hy₀)⟩
    rw [huniq, Set.mem_singleton_iff] at hmem; simpa using congrArg (· - y₀) hmem
  · rintro rfl
    have hy₀_min :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp hy₀_proj
    refine ⟨Y.zero_mem, fun w hw ↦ ?_⟩
    rw [sub_zero, show (x - y₀) - w = x - (w + y₀) by abel]
    exact hy₀_min.2 (w + y₀) (Y.add_mem hw hy₀)

private lemma realPartOf_mem_of_unique_metricProjSet {ι X : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (b : Module.Basis ι ℂ X)
    (hdom : ∀ u v : X, u ∈ realSpan b → v ∈ realSpan b → ‖u‖ ≤ ‖u + Complex.I • v‖)
    {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y) {x y₀ : X} (hx_real : x ∈ realSpan b)
    (huniq : NormedSpace.metricProjSet (Y : Set X) x = {y₀}) : y₀ ∈ realSpan b := by
  have : Fintype ι := Fintype.ofFinite ι
  let y₀_re := realPartOf b y₀
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (Y : Set X) x := huniq ▸ Set.mem_singleton y₀
  have hy₀_mem : y₀ ∈ Y := NormedSpace.metricProjSet_subset (Y : Set X) x hy₀_proj
  have hy₀_re_mem : y₀_re ∈ Y := hY.realPartOf_mem hy₀_mem
  have hle : ‖x - y₀_re‖ ≤ ‖x - y₀‖ := by
    rw [sub_eq_sub_realPartOf_add_I_smul_neg_imagPartOf b x y₀]
    exact hdom _ _ ((realSpan b).sub_mem hx_real (realPartOf_mem_realSpan b y₀))
      ((realSpan b).neg_mem (imagPartOf_mem_realSpan b y₀))
  have hmin := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp hy₀_proj
  have hy₀_re_proj : y₀_re ∈ NormedSpace.metricProjSet (Y : Set X) x :=
    (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
      ⟨hy₀_re_mem, fun y hy ↦ hle.trans (hmin.2 y hy)⟩
  have heq : y₀_re = y₀ := by rwa [huniq, Set.mem_singleton_iff] at hy₀_re_proj
  exact heq ▸ realPartOf_mem_realSpan b y₀

private lemma sqrt_sq_add_sq_ge_abs_add_sq_div_eight {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |a| + b ^ 2 / 8 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hb2 : b ^ 2 ≤ 4 := by nlinarith [sq_abs b, abs_nonneg b]
  have hb4 : b ^ 4 ≤ 4 * b ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hb2 (sq_nonneg b)
    linarith [show b ^ 4 = b ^ 2 * b ^ 2 by ring]
  have h1 : |a| * b ^ 2 ≤ 2 * b ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg b)
  have hexp : (|a| + b ^ 2 / 8) ^ 2 = a ^ 2 + |a| * b ^ 2 / 4 + b ^ 4 / 64 := by
    rw [add_sq, sq_abs]; ring
  linarith [sq_nonneg b]

/-! ### Theorem `twrpolytope`: $2$-strong uniqueness and sharpness in real subspaces -/

/-- **Theorem `twrpolytope`** (vertex case): if `u : Fin N → X` is a vertex system in `realSpan b`,
`Y` is a real subspace, `x ∈ realSpan b \ Y`, and `y₀` is the unique best approximation to `x` in
`Y`, then `y₀ ∈ realSpan b` and `y₀` is a `2`-strongly unique best approximation for `x` in `Y`. -/
theorem twrpolytope_of_isVertexSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u)
    (hu_real : ∀ j : Fin N, u j ∈ realSpan b) (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y)
    {x y₀ : X} (hx_real : x ∈ realSpan b) (hxY : x ∉ Y)
    (huniq : NormedSpace.metricProjSet (Y : Set X) x = {y₀}) :
    y₀ ∈ realSpan b ∧ NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x y₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hy₀_mem : y₀ ∈ Y :=
    NormedSpace.metricProjSet_subset (Y : Set X) x (huniq ▸ Set.mem_singleton y₀)
  have hy₀_real : y₀ ∈ realSpan b := realPartOf_mem_of_unique_metricProjSet b
    (fun _ _ h1 h2 ↦ lemreal_of_isVertexSystem b hu hu_real h1 h2) hY hx_real huniq
  refine ⟨hy₀_real, ?_⟩
  obtain ⟨-, huniq0⟩ := metricProjSet_sub_eq_singleton_zero Y huniq
  rw [← Y.isStronglyUniqueBestApprox_sub_iff 2 x hy₀_mem]
  let x' : X := x - y₀
  have hx'_real : x' ∈ realSpan b := (realSpan b).sub_mem hx_real hy₀_real
  have hx'Y : x' ∉ Y := fun h ↦ hxY (by simpa [x'] using Y.add_mem h hy₀_mem)
  have hx'_ne : x' ≠ 0 := fun h ↦ hx'Y (h ▸ Y.zero_mem)
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'_ne
  let x₀ : X := (‖x'‖⁻¹ : ℂ) • x'
  have hx₀_real : x₀ ∈ realSpan b := by
    change (‖x'‖⁻¹ : ℂ) • x' ∈ realSpan b
    rw [← Complex.ofReal_inv, ← Complex.coe_algebraMap, algebraMap_smul]
    exact (realSpan b).smul_mem _ hx'_real
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, norm_smul, inv_mul_cancel₀ hx'_pos.ne']
  have hnorm_cx : ‖(‖x'‖ : ℂ)‖ = ‖x'‖ := by simp
  have hnorm_inv : ‖(‖x'‖⁻¹ : ℂ)‖ = ‖x'‖⁻¹ := by simp
  have huniq_x₀ : NormedSpace.metricProjSet (Y : Set X) x₀ = {0} := by
    have hx'eq : x' = (‖x'‖ : ℂ) • x₀ := by
      simp [x₀, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne')]
    ext y; simp only [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩,
      SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hmin⟩
      have hmin' : ∀ w ∈ Y, ‖x' - (‖x'‖ : ℂ) • y‖ ≤ ‖x' - w‖ := fun w hw ↦ by
        let w' : X := (‖x'‖⁻¹ : ℂ) • w
        have hstep := hmin w' (Y.smul_mem _ hw)
        have hm : ‖(‖x'‖ : ℂ)‖ * ‖x₀ - y‖ ≤ ‖(‖x'‖ : ℂ)‖ * ‖x₀ - w'‖ := by
          rw [hnorm_cx]; exact mul_le_mul_of_nonneg_left hstep hx'_pos.le
        have h1 : ‖(‖x'‖ : ℂ)‖ * ‖x₀ - y‖ = ‖x' - (‖x'‖ : ℂ) • y‖ := by
          rw [← norm_smul, smul_sub, ← hx'eq]
        have h2 : ‖(‖x'‖ : ℂ)‖ * ‖x₀ - w'‖ = ‖x' - w‖ := by
          rw [← norm_smul, smul_sub, ← hx'eq]
          congr 2; simp [w', smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne')]
        rwa [h1, h2] at hm
      have hmem : (‖x'‖ : ℂ) • y ∈ NormedSpace.metricProjSet (Y : Set X) x' :=
        (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
          ⟨Y.smul_mem _ hy, hmin'⟩
      rw [huniq0, Set.mem_singleton_iff] at hmem
      exact (smul_eq_zero.mp hmem).resolve_left (Complex.ofReal_ne_zero.mpr hx'_pos.ne')
    · rintro rfl
      refine ⟨Y.zero_mem, fun w hw ↦ ?_⟩
      have h0 : ‖x' - 0‖ ≤ ‖x' - (‖x'‖ : ℂ) • w‖ :=
        ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp
          (huniq0 ▸ Set.mem_singleton (0 : X))).2 ((‖x'‖ : ℂ) • w) (Y.smul_mem _ hw)
      have hm := mul_le_mul_of_nonneg_left h0 (norm_nonneg (‖x'‖⁻¹ : ℂ))
      rw [← norm_smul, ← norm_smul] at hm
      have h_lhs : (‖x'‖⁻¹ : ℂ) • (x' - 0) = x₀ - 0 := by rw [sub_zero, sub_zero]
      have h_rhs : (‖x'‖⁻¹ : ℂ) • (x' - (‖x'‖ : ℂ) • w) = x₀ - w := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne'),
          one_smul]
      rwa [h_lhs, h_rhs] at hm
  have : FiniteDimensional ℝ (realSpan b) :=
    let _ := finiteDimensional_real_of_basis b; inferInstance
  have hpoly : NormedSpace.IsPolyhedral (realSpan b) :=
    isPolyhedral_realSpan_of_isVertexSystem b hu hu_real
  let YR : Submodule ℝ (realSpan b) :=
    { carrier := {y : realSpan b | y.1 ∈ Y}
      zero_mem' := Y.zero_mem
      add_mem' := fun ha hc ↦ Y.add_mem ha hc
      smul_mem' := fun r a ha ↦ by
        change ((r • a : realSpan b) : X) ∈ Y
        rw [show ((r • a : realSpan b) : X) = (r : ℂ) • a.1 from (algebraMap_smul ℂ r a.1).symm]
        exact Y.smul_mem _ ha }
  let x₀R : realSpan b := ⟨x₀, hx₀_real⟩
  have huniq_YR : NormedSpace.metricProjSet (YR : Set (realSpan b)) x₀R = {0} := by
    ext w
    simp only [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, YR.zero_mem⟩,
      SetLike.mem_coe, Set.mem_singleton_iff]
    have h0 := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp
      (huniq_x₀ ▸ Set.mem_singleton (0 : X))
    constructor
    · rintro ⟨hw_mem, hw_min⟩
      have hw_proj : w.1 ∈ NormedSpace.metricProjSet (Y : Set X) x₀ := by
        rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
        refine ⟨hw_mem, fun y hy ↦ ?_⟩
        let y_re : realSpan b := ⟨realPartOf b y, realPartOf_mem_realSpan b y⟩
        have hy_re : y_re ∈ YR := hY.realPartOf_mem hy
        calc ‖x₀ - w.1‖ = ‖x₀R - w‖ := rfl
          _ ≤ ‖x₀R - y_re‖ := hw_min y_re hy_re
          _ = ‖x₀ - realPartOf b y‖ := rfl
          _ ≤ ‖x₀ - y‖ := by
              rw [sub_eq_sub_realPartOf_add_I_smul_neg_imagPartOf b x₀ y]
              exact lemreal_of_isVertexSystem b hu hu_real
                ((realSpan b).sub_mem hx₀_real (realPartOf_mem_realSpan b y))
                ((realSpan b).neg_mem (imagPartOf_mem_realSpan b y))
      rw [huniq_x₀, Set.mem_singleton_iff] at hw_proj
      exact Subtype.ext hw_proj
    · rintro rfl; exact ⟨YR.zero_mem, fun w hw ↦ h0.2 w.1 hw⟩
  have h1strong := Submodule.isStronglyUniqueBestApprox_one_of_isPolyhedral hpoly YR huniq_YR
  rw [NormedSpace.isStronglyUniqueBestApprox_one_iff] at h1strong
  rcases h1strong with ⟨-, r₁, hr₁_pos, hr₁⟩
  let C : ℝ := 1 / (16 * (N : ℝ) + 2)
  have hC_pos : 0 < C := by positivity
  have hC_lt_one : C < 1 := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hu.pos
    dsimp [C]; rw [div_lt_one (by linarith)]; linarith
  have hC_gap : 0 < (1 - C) ^ 2 / (8 * (N : ℝ)) - C := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hu.pos
    have hnum : 0 < (16 * (N : ℝ) + 1) ^ 2 - 8 * (N : ℝ) * (16 * (N : ℝ) + 2) := by nlinarith
    have hdiff : (1 - C) ^ 2 / (8 * (N : ℝ)) - C =
        ((16 * (N : ℝ) + 1) ^ 2 - 8 * (N : ℝ) * (16 * (N : ℝ) + 2)) /
          (8 * (N : ℝ) * (16 * (N : ℝ) + 2) ^ 2) := by
      dsimp [C]; field_simp [hN_pos.ne']; ring
    rw [hdiff]; exact div_pos hnum (by positivity)
  let c_loc : ℝ := min (C * r₁) ((1 - C) ^ 2 / (8 * (N : ℝ)) - C)
  have hc_loc_pos : 0 < c_loc := lt_min (mul_pos hC_pos hr₁_pos) hC_gap
  have h2strong_x₀ : NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x₀ 0 := by
    have : FiniteDimensional ℂ Y :=
      let _ : FiniteDimensional ℂ X := Module.Finite.of_basis b; inferInstance
    refine Y.isStronglyUniqueBestApprox_two_of_local_norm_sq huniq_x₀ one_pos hc_loc_pos
      fun y hy hy1 ↦ ?_
    have hy_re_ge : 1 + r₁ * ‖realPartOf b y‖ ≤ ‖x₀ - y‖ := by
      let y_re : realSpan b := ⟨realPartOf b y, realPartOf_mem_realSpan b y⟩
      have h1 := hr₁ y_re (hY.realPartOf_mem hy)
      have h2 : ‖x₀ - realPartOf b y‖ ≤ ‖x₀ - y‖ := by
        rw [sub_eq_sub_realPartOf_add_I_smul_neg_imagPartOf b x₀ y]
        exact lemreal_of_isVertexSystem b hu hu_real
          ((realSpan b).sub_mem hx₀_real (realPartOf_mem_realSpan b y))
          ((realSpan b).neg_mem (imagPartOf_mem_realSpan b y))
      change ‖x₀R - 0‖ + r₁ * ‖y_re - 0‖ ≤ ‖x₀R - y_re‖ at h1
      rw [sub_zero, sub_zero, show ‖x₀R‖ = 1 from hx₀_norm,
        show ‖y_re‖ = ‖realPartOf b y‖ from rfl,
        show ‖x₀R - y_re‖ = ‖x₀ - realPartOf b y‖ from rfl] at h1
      exact h1.trans h2
    by_cases hcase : C * ‖y‖ ^ 2 ≤ ‖realPartOf b y‖
    · have hmin_le : c_loc ≤ C * r₁ := min_le_left _ _
      rw [hx₀_norm]
      calc 1 + c_loc * ‖y‖ ^ 2 ≤ 1 + (C * r₁) * ‖y‖ ^ 2 := by gcongr
        _ = 1 + r₁ * (C * ‖y‖ ^ 2) := by ring
        _ ≤ 1 + r₁ * ‖realPartOf b y‖ := by gcongr
        _ ≤ ‖x₀ - y‖ := hy_re_ge
    · push Not at hcase
      have him_ge : (1 - C) * ‖y‖ ≤ ‖imagPartOf b y‖ := by
        have hsq : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
        have hre_le : ‖realPartOf b y‖ ≤ C * ‖y‖ :=
          hcase.le.trans (mul_le_mul_of_nonneg_left hsq hC_pos.le)
        have htri : ‖y‖ ≤ ‖realPartOf b y‖ + ‖imagPartOf b y‖ := by
          conv_lhs => rw [← realPartOf_add_I_smul_imagPartOf b y]
          calc ‖realPartOf b y + Complex.I • imagPartOf b y‖
              ≤ ‖realPartOf b y‖ + ‖Complex.I • imagPartOf b y‖ := norm_add_le _ _
            _ = ‖realPartOf b y‖ + ‖imagPartOf b y‖ := by simp [norm_smul]
        linarith
      let z : X := x₀ - Complex.I • imagPartOf b y
      have hz_norm_le : ‖z‖ ≤ 2 := calc
        ‖z‖ ≤ ‖x₀‖ + ‖Complex.I • imagPartOf b y‖ := norm_sub_le _ _
        _ = 1 + ‖imagPartOf b y‖ := by simp [hx₀_norm, norm_smul]
        _ ≤ 1 + ‖y‖ := add_le_add_right (norm_imagPartOf_le_of_isVertexSystem b hu hu_real y) 1
        _ ≤ 2 := by linarith
      obtain ⟨lam, hlam_eq, hlam_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu z
      let a : Fin N → ℝ := fun j ↦ (lam j).re
      let c : Fin N → ℝ := fun j ↦ -(lam j).im
      have hlam_sum_le : ∀ j : Fin N, ‖lam j‖ ≤ 2 := fun j ↦
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (lam i)) (Finset.mem_univ j)).trans
          (hlam_norm.symm.trans_le hz_norm_le)
      have ha_bd : ∀ j : Fin N, |a j| ≤ 2 := fun j ↦
        (Complex.abs_re_le_norm (lam j)).trans (hlam_sum_le j)
      have hc_bd : ∀ j : Fin N, |c j| ≤ 2 := fun j ↦ by
        simpa [c] using (Complex.abs_im_le_norm (lam j)).trans (hlam_sum_le j)
      have hz_re_sum : x₀ = ∑ j : Fin N, (a j : ℂ) • u j := by
        have h1 : realPartOf b z = x₀ := by
          dsimp [z]; rw [realPartOf_sub, (realPartOf_eq_self_iff b).mpr hx₀_real,
            realPartOf_I_smul_of_mem_realSpan b (imagPartOf_mem_realSpan b y), sub_zero]
        rw [← h1, hlam_eq, realPartOf_sum_smul b lam hu_real]
        exact Finset.sum_congr rfl fun j _ ↦ (algebraMap_smul ℂ (a j) (u j)).symm
      have hz_im_sum : imagPartOf b y = ∑ j : Fin N, (c j : ℂ) • u j := by
        have h1 : imagPartOf b z = -imagPartOf b y := by
          rw [imagPartOf_eq_realPartOf_neg_I_smul]
          have hz_neg : (-Complex.I) • z =
              Complex.I • (-x₀) - imagPartOf b y := by
            calc (-Complex.I) • (x₀ - Complex.I • imagPartOf b y)
                = (-Complex.I) • x₀ - ((-Complex.I) * Complex.I) • imagPartOf b y := by
                    rw [smul_sub, smul_smul (-Complex.I) Complex.I]
              _ = Complex.I • (-x₀) - imagPartOf b y := by
                    rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg]
          rw [hz_neg, realPartOf_sub,
            realPartOf_I_smul_of_mem_realSpan b ((realSpan b).neg_mem hx₀_real),
            (realPartOf_eq_self_iff b).mpr (imagPartOf_mem_realSpan b y), zero_sub]
        have him_eq : -imagPartOf b y = ∑ j : Fin N, ((lam j).im : ℂ) • u j := by
          rw [← h1, hlam_eq, imagPartOf_sum_smul b lam hu_real]
          exact Finset.sum_congr rfl fun j _ ↦ (algebraMap_smul ℂ (lam j).im (u j)).symm
        rw [show imagPartOf b y = -(-imagPartOf b y) by abel, him_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [c]
      have hsum_a : 1 ≤ ∑ j : Fin N, |a j| := calc
        (1 : ℝ) = ‖x₀‖ := hx₀_norm.symm
        _ ≤ ∑ j : Fin N, ‖(a j : ℂ)‖ :=
            hz_re_sum ▸ norm_le_sum_of_isVertexSystem hu (fun j ↦ (a j : ℂ))
        _ = ∑ j : Fin N, |a j| := by simp [Complex.norm_real, Real.norm_eq_abs]
      have hsum_c : ‖imagPartOf b y‖ ≤ ∑ j : Fin N, |c j| := calc
        ‖imagPartOf b y‖ ≤ ∑ j : Fin N, ‖(c j : ℂ)‖ :=
            hz_im_sum ▸ norm_le_sum_of_isVertexSystem hu (fun j ↦ (c j : ℂ))
        _ = ∑ j : Fin N, |c j| := by simp [Complex.norm_real, Real.norm_eq_abs]
      have hcs : (∑ j : Fin N, |c j|) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, c j ^ 2 := by
        simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ |c j|)
      have hz_ge : 1 + ((1 - C) ^ 2 / (8 * (N : ℝ))) * ‖y‖ ^ 2 ≤ ‖z‖ := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hu.pos
        have hsq_im : ((1 - C) * ‖y‖) ^ 2 ≤ (∑ j : Fin N, |c j|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg y)) (him_ge.trans hsum_c) 2
        have hsum_lam : ∑ j : Fin N, (|a j| + c j ^ 2 / 8) ≤ ‖z‖ := by
          rw [hlam_norm]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnorm_j : ‖lam j‖ = Real.sqrt (a j ^ 2 + c j ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp [a, c, sq]
          rw [hnorm_j]
          exact sqrt_sq_add_sq_ge_abs_add_sq_div_eight (ha_bd j) (hc_bd j)
        rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum_lam
        have h2 : (1 - C) ^ 2 * ‖y‖ ^ 2 / (8 * (N : ℝ)) ≤ (∑ j : Fin N, c j ^ 2) / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc 1 + ((1 - C) ^ 2 / (8 * (N : ℝ))) * ‖y‖ ^ 2
            = 1 + (1 - C) ^ 2 * ‖y‖ ^ 2 / (8 * (N : ℝ)) := by ring
          _ ≤ ∑ j : Fin N, |a j| + (∑ j : Fin N, c j ^ 2) / 8 := add_le_add hsum_a h2
          _ ≤ ‖z‖ := hsum_lam
      have hxy_z : ‖z‖ - C * ‖y‖ ^ 2 ≤ ‖x₀ - y‖ := by
        have hdec : x₀ - y = z - realPartOf b y := by
          calc x₀ - y = x₀ - (realPartOf b y + Complex.I • imagPartOf b y) := by
                rw [realPartOf_add_I_smul_imagPartOf b y]
            _ = z - realPartOf b y := by dsimp [z]; abel
        have h1 : ‖z‖ ≤ ‖z - realPartOf b y‖ + ‖realPartOf b y‖ := by
          simpa using norm_add_le (z - realPartOf b y) (realPartOf b y)
        linarith [hcase, hdec ▸ h1]
      have hmin_le : c_loc ≤ (1 - C) ^ 2 / (8 * (N : ℝ)) - C := min_le_right _ _
      rw [hx₀_norm]
      calc 1 + c_loc * ‖y‖ ^ 2 ≤ 1 + ((1 - C) ^ 2 / (8 * (N : ℝ)) - C) * ‖y‖ ^ 2 := by gcongr
        _ = 1 + ((1 - C) ^ 2 / (8 * (N : ℝ))) * ‖y‖ ^ 2 - C * ‖y‖ ^ 2 := by ring
        _ ≤ ‖z‖ - C * ‖y‖ ^ 2 := by linarith
        _ ≤ ‖x₀ - y‖ := hxy_z
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff] at h2strong_x₀ ⊢
  rcases h2strong_x₀ with ⟨_, r₂, hr₂_pos, hr₂⟩
  refine ⟨Y.zero_mem, r₂, hr₂_pos, fun y hy ↦ ?_⟩
  let y_sc : X := (‖x'‖⁻¹ : ℂ) • y
  have hineq := hr₂ y_sc (Y.smul_mem _ hy)
  have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg ‖x'‖)
  have hlhs : ‖x'‖ ^ 2 * (‖x₀ - 0‖ ^ 2 + r₂ * ‖y_sc - 0‖ ^ 2) =
      ‖x' - 0‖ ^ 2 + r₂ * ‖y - 0‖ ^ 2 := by
    simp only [sub_zero, hx₀_norm, one_pow, y_sc, norm_smul, hnorm_inv]
    rw [mul_add, mul_one, mul_pow, inv_pow]
    have hinv : ‖x'‖ ^ 2 * (r₂ * ((‖x'‖ ^ 2)⁻¹ * ‖y‖ ^ 2)) = r₂ * ‖y‖ ^ 2 := by
      field_simp [hx'_pos.ne']
    rw [hinv]
  have hrhs : ‖x'‖ ^ 2 * ‖x₀ - y_sc‖ ^ 2 = ‖x' - y‖ ^ 2 := by
    rw [← mul_pow, ← hnorm_cx, ← norm_smul, smul_sub]
    congr 2; simp [x₀, y_sc, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne')]
  linarith

/-- **Theorem `twrpolytope`** (adjoint / facet case): if `f : Fin M → StrongDual ℂ X` is a facet
system of real functionals relative to `b`, `Y` is a real subspace, `x ∈ realSpan b \ Y`, and `y₀`
is the unique best approximation to `x` in `Y`, then `y₀ ∈ realSpan b`, `y₀` is a `2`-strongly
unique best approximation for `x` in `Y`, and whenever `Y ≠ ⊥`, `y₀` fails `α`-strong
uniqueness for every `α < 2`. -/
theorem twrpolytope_of_isFacetSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y) {x y₀ : X} (hx_real : x ∈ realSpan b)
    (hxY : x ∉ Y) (huniq : NormedSpace.metricProjSet (Y : Set X) x = {y₀}) :
    y₀ ∈ realSpan b ∧
      NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x y₀ ∧
      (Y ≠ ⊥ → ∀ α : ℝ, α < 2 → ¬ NormedSpace.IsStronglyUniqueBestApprox α (Y : Set X) x y₀) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hy₀_mem : y₀ ∈ Y :=
    NormedSpace.metricProjSet_subset (Y : Set X) x (huniq ▸ Set.mem_singleton y₀)
  have hy₀_real : y₀ ∈ realSpan b := realPartOf_mem_of_unique_metricProjSet b
    (fun _ _ h1 h2 ↦ lemreal_of_isFacetSystem b hf hf_real h1 h2) hY hx_real huniq
  obtain ⟨-, huniq0⟩ := metricProjSet_sub_eq_singleton_zero Y huniq
  let x' : X := x - y₀
  have hx'_real : x' ∈ realSpan b := (realSpan b).sub_mem hx_real hy₀_real
  have hx'Y : x' ∉ Y := fun h ↦ hxY (by simpa [x'] using Y.add_mem h hy₀_mem)
  have hx'_ne : x' ≠ 0 := fun h ↦ hx'Y (h ▸ Y.zero_mem)
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'_ne
  have h2strong : NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x y₀ := by
    classical
    rw [← Y.isStronglyUniqueBestApprox_sub_iff 2 x hy₀_mem]
    have : FiniteDimensional ℂ X := Module.Finite.of_basis b
    have : FiniteDimensional ℂ Y := inferInstance
    let f_signed : Fin M → StrongDual ℂ X := fun k ↦
      if 0 ≤ (f k x').re then f k else -f k
    have hf_signed_real : ∀ k : Fin M, IsRealFunctionalOf b (f_signed k).toLinearMap :=
      fun k z hz ↦ by
        dsimp [f_signed]; split_ifs with h
        · exact hf_real k z hz
        · change (-f k z).im = 0; rw [Complex.neg_im, show (f k z).im = 0 from hf_real k z hz,
            neg_zero]
    have hf_signed_val : ∀ k : Fin M, f_signed k x' = (‖f k x'‖ : ℂ) := fun k ↦ by
      have him : (f k x').im = 0 := hf_real k x' hx'_real
      have hnorm : ‖f k x'‖ = |(f k x').re| := by
        have heq : f k x' = ((f k x').re : ℂ) := Complex.ext rfl (by simp [him])
        conv_lhs => rw [heq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp [f_signed]; split_ifs with h
      · rw [hnorm, abs_of_nonneg h]; exact Complex.ext rfl (by simp [him])
      · push Not at h
        change -f k x' = (‖f k x'‖ : ℂ)
        rw [hnorm, abs_of_neg h]
        exact Complex.ext (by simp) (by simp [him])
    have hv_dual : IsVertexSystem f := (isVertexSystem_dual_iff_isFacetSystem f).mpr hf
    have hex_ball : ∀ g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ,
        ∃ (ζ : ℂ) (k : Fin M), ‖ζ‖ = 1 ∧ g = ζ • f k := fun g hg_ext ↦ by
      have hg_ext_orig := hg_ext
      rw [isVertexSystem_iff.mp hv_dual, absConvexHull_eq_convexHull_balancedHull_real] at hg_ext
      have hg_bal := extremePoints_convexHull_subset hg_ext
      obtain ⟨ζ, hζ_le, _, ⟨k, rfl⟩, hζ_eq⟩ := mem_balancedHull_iff.mp hg_bal
      have hnt : Nontrivial (StrongDual ℂ X) := by
        obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℂ x' hx'_pos.ne'
        exact ⟨⟨φ, 0, fun h0 ↦
          hx'_pos.ne' (Complex.ofReal_eq_zero.mp (by simpa [h0] using hφ.symm))⟩⟩
      have hg_norm : ‖g‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hg_ext_orig)
      have hfk_le : ‖f k‖ ≤ 1 := hf.norm_le_one k
      have hζ_ge : 1 ≤ ‖ζ‖ := by
        have h1 : 1 = ‖ζ‖ * ‖f k‖ := by
          rw [← norm_smul, show ζ • f k = g from hζ_eq, hg_norm]
        nlinarith [norm_nonneg ζ]
      exact ⟨ζ, k, le_antisymm hζ_le hζ_ge, hζ_eq.symm⟩
    let Sact : Finset (Fin M) := Finset.univ.filter fun k ↦ ‖f k x'‖ = ‖x'‖
    have hSact_ne : Sact.Nonempty := by
      obtain ⟨k, hk⟩ := hf.exists_norm_eq x'
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let Efin : Finset (StrongDual ℂ X) := Sact.image f_signed
    let F_sub : Set (StrongDual ℂ X) := dualExtremeNormingSet x'
    have hF_sub : F_sub ⊆ (Efin : Set (StrongDual ℂ X)) := by
      rintro g ⟨hg_ext, hgx⟩
      obtain ⟨ζ, k, hζ, rfl⟩ := hex_ball g hg_ext
      have hnorm_eq : ‖f k x'‖ = ‖x'‖ := by
        have h1 := congrArg norm hgx
        simpa [norm_smul, hζ, Complex.norm_real, norm_norm] using h1
      have hkS : k ∈ Sact := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnorm_eq⟩
      have hζf : ζ • f k = f_signed k := by
        have hmul : ζ * f k x' = (‖x'‖ : ℂ) := by simpa using hgx
        have hfx_im : (f k x').im = 0 := hf_real k x' hx'_real
        have hfx_re : |(f k x').re| = ‖x'‖ := by
          have heq : f k x' = ((f k x').re : ℂ) := Complex.ext rfl (by simp [hfx_im])
          rw [← hnorm_eq]; conv_rhs => rw [heq]; rw [Complex.norm_real, Real.norm_eq_abs]
        have hζ_eq : ζ = if 0 ≤ (f k x').re then (1 : ℂ) else -1 := by
          split_ifs with h
          · have hfx_val : f k x' = (‖x'‖ : ℂ) :=
              Complex.ext (by simp [← hfx_re, abs_of_nonneg h]) (by simp [hfx_im])
            rw [hfx_val] at hmul
            exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne') (by simpa using hmul)
          · push Not at h
            have hfx_val : f k x' = -(‖x'‖ : ℂ) :=
              Complex.ext (by simp [← hfx_re, abs_of_neg h]) (by simp [hfx_im])
            rw [hfx_val] at hmul
            have hneg : (-ζ) * (‖x'‖ : ℂ) = 1 * (‖x'‖ : ℂ) := by linear_combination hmul
            exact neg_eq_iff_eq_neg.mp
              (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx'_pos.ne') hneg)
        dsimp [f_signed]; rw [hζ_eq]; split_ifs <;> simp
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hkS, hζf.symm⟩)
    have hE_fin : F_sub.Finite := Efin.finite_toSet.subset hF_sub
    let Ffin : Finset (StrongDual ℂ X) := hE_fin.toFinset
    let eF := Ffin.equivFin
    let gList : Fin Ffin.card → StrongDual ℂ X := fun j ↦ (eF.symm j).1
    have hgList_range : Set.range gList = dualExtremeNormingSet x' := by
      ext g; simp only [Set.mem_range, gList]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hE_fin.mem_toFinset.mp (eF.symm j).2,
        fun hg ↦ ⟨eF ⟨g, hE_fin.mem_toFinset.mpr hg⟩, by simp⟩⟩
    have hgList_real : ∀ j : Fin Ffin.card, IsRealFunctionalOf b (gList j).toLinearMap := by
      intro j
      have hj_mem : gList j ∈ F_sub := hE_fin.mem_toFinset.mp (eF.symm j).2
      obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hF_sub hj_mem))
      exact hk_eq ▸ hf_signed_real k
    have hZ_real : IsRealSubspace ((Y ⊔ Submodule.span ℂ {x'}).map (evalTuple gList)) := by
      rcases hY with ⟨d, v, hv_real, _, hv_span⟩
      let Sgen : Set X := Set.range v ∪ {x'}
      have hSgen_real : ∀ w ∈ Sgen, w ∈ realSpan b := by
        rintro w (⟨k, rfl⟩ | rfl)
        · exact hv_real k
        · exact hx'_real
      have hsup_eq : Y ⊔ Submodule.span ℂ {x'} = Submodule.span ℂ Sgen := by
        rw [Submodule.span_union, hv_span]
      rw [hsup_eq, Submodule.map_span]
      refine isRealSubspace_span_of_forall_isRealVec ?_
      rintro _ ⟨w, hw, rfl⟩ j
      exact hgList_real j w (hSgen_real w hw)
    have hM_lt : dualExtremeSubmaxSup x' < ‖x'‖ := by
      let Sinact : Finset (Fin M) := Finset.univ.filter fun k ↦ ‖f k x'‖ < ‖x'‖
      let M_inact : ℝ :=
        if hS : Sinact.Nonempty then Sinact.sup' hS (fun k ↦ ‖f k x'‖) else 0
      have hM_inact_lt : M_inact < ‖x'‖ := by
        dsimp [M_inact]; split_ifs with hS
        · obtain ⟨k, hkS, hk_max⟩ := Sinact.exists_mem_eq_sup' hS (fun k ↦ ‖f k x'‖)
          exact hk_max ▸ (Finset.mem_filter.mp hkS).2
        · exact hx'_pos
      have hM_inact_nn : 0 ≤ M_inact := by
        dsimp [M_inact]; split_ifs with hS
        · exact (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖f k x'‖) hS.choose_spec)
        · exact le_rfl
      have hsSup_le : dualExtremeSubmaxSup x' ≤ M_inact := by
        rw [dualExtremeSubmaxSup_def]
        refine Real.sSup_le ?_ hM_inact_nn
        rintro _ ⟨g, ⟨hg_ext, hg_not⟩, rfl⟩
        obtain ⟨ζ, k, hζ, rfl⟩ := hex_ball g hg_ext
        have hlt_k : ‖f k x'‖ < ‖x'‖ := by
          refine lt_of_le_of_ne (hf.1 k x') fun heq ↦ hg_not ⟨hg_ext, ?_⟩
          simpa [smul_apply, smul_eq_mul, norm_mul, hζ] using heq
        have hkS : k ∈ Sinact := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt_k⟩
        calc ‖(ζ • f k) x'‖ = ‖f k x'‖ := by simp [hζ]
          _ ≤ M_inact := by
              simp only [M_inact, show Sinact.Nonempty from ⟨k, hkS⟩, ↓reduceDIte]
              exact Finset.le_sup' (fun i ↦ ‖f i x'‖) hkS
      exact hsSup_le.trans_lt hM_inact_lt
    exact twr2strgeneral Y hx'Y huniq0 gList hgList_range hZ_real hM_lt
  refine ⟨hy₀_real, h2strong, fun hY_ne α hα hstrong ↦ ?_⟩
  have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY_ne
  by_cases hα1 : α < 1
  · linarith [hstrong.one_le]
  · push Not at hα1
    have hstrong0 : NormedSpace.IsStronglyUniqueBestApprox α (Y : Set X) x' 0 :=
      (Y.isStronglyUniqueBestApprox_sub_iff α x hy₀_mem).mpr hstrong
    rw [NormedSpace.isStronglyUniqueBestApprox_iff] at hstrong0
    rcases hstrong0 with ⟨_, -, r, hr_pos, hbound⟩
    obtain ⟨y_raw, hy_raw⟩ := exists_ne (0 : Y)
    obtain ⟨y, hy_mem, hy_real, hy_ne⟩ : ∃ y ∈ Y, y ∈ realSpan b ∧ y ≠ 0 := by
      by_cases hre0 : realPartOf b y_raw.1 = 0
      · refine ⟨imagPartOf b y_raw.1, hY.imagPartOf_mem y_raw.2,
          imagPartOf_mem_realSpan b _, fun him0 ↦ hy_raw (Subtype.ext ?_)⟩
        change imagPartOf b y_raw.1 = 0 at him0
        change y_raw.1 = (0 : X)
        rw [← realPartOf_add_I_smul_imagPartOf b y_raw.1, hre0, him0, smul_zero, add_zero]
      · exact ⟨realPartOf b y_raw.1, hY.realPartOf_mem y_raw.2,
          realPartOf_mem_realSpan b _, hre0⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let Sinact : Finset (Fin M) := Finset.univ.filter fun k ↦ ‖f k x'‖ < ‖x'‖
    let M₀ : ℝ := if hS : Sinact.Nonempty then Sinact.sup' hS (fun k ↦ ‖f k x'‖) else 0
    have hM₀_lt : M₀ < ‖x'‖ := by
      dsimp [M₀]; split_ifs with hS
      · obtain ⟨k, hkS, hk_max⟩ := Sinact.exists_mem_eq_sup' hS (fun k ↦ ‖f k x'‖)
        exact hk_max ▸ (Finset.mem_filter.mp hkS).2
      · exact hx'_pos
    let C₁ : ℝ := (‖y‖ / ‖x'‖) ^ 2 / 2
    have hC₁_pos : 0 < C₁ := by positivity
    let δ₁ : ℝ := (‖x'‖ - M₀) / (2 * ‖y‖)
    have hδ₁_pos : 0 < δ₁ := div_pos (sub_pos.mpr hM₀_lt) (mul_pos two_pos hy_pos)
    let K_den : ℝ := 3 * ‖x'‖ ^ α * C₁ + 1
    have hK_den_pos : 0 < K_den := by positivity
    let δ₂ : ℝ := ‖x'‖ / ‖y‖
    have hδ₂_pos : 0 < δ₂ := div_pos hx'_pos hy_pos
    let δ₃ : ℝ := (r * ‖y‖ ^ α / (2 * K_den)) ^ (1 / (2 - α))
    have h2α_pos : 0 < 2 - α := sub_pos.mpr hα
    have hδ₃_pos : 0 < δ₃ :=
      Real.rpow_pos_of_pos (div_pos (mul_pos hr_pos (Real.rpow_pos_of_pos hy_pos α))
        (by positivity)) _
    let t : ℝ := min (min δ₁ δ₂) δ₃
    have ht_pos : 0 < t := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hC₁_t_pos : 0 < C₁ * t ^ 2 := mul_pos hC₁_pos (pow_pos ht_pos 2)
    have hnorm_upper : ‖x' - ((t : ℂ) * Complex.I) • y‖ ≤ ‖x'‖ * (1 + C₁ * t ^ 2) := by
      obtain ⟨k, hk_att⟩ := hf.2 (x' - ((t : ℂ) * Complex.I) • y)
      refine hk_att.trans ?_
      rcases lt_or_eq_of_le (hf.1 k x') with hk_lt | hk_eq
      · have hkS : k ∈ Sinact := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_lt⟩
        have hk_le_M₀ : ‖f k x'‖ ≤ M₀ := by
          simp only [M₀, show Sinact.Nonempty from ⟨k, hkS⟩, ↓reduceDIte]
          exact Finset.le_sup' (fun i ↦ ‖f i x'‖) hkS
        have hty_le : t * ‖y‖ ≤ (‖x'‖ - M₀) / 2 := by
          have ht_le : t ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
          have hmul := mul_le_mul_of_nonneg_right ht_le hy_pos.le
          have heq : δ₁ * ‖y‖ = (‖x'‖ - M₀) / 2 := by dsimp [δ₁]; field_simp [hy_pos.ne']
          linarith
        have hk_le_x' : ‖f k (x' - ((t : ℂ) * Complex.I) • y)‖ ≤ ‖x'‖ := calc
          ‖f k (x' - ((t : ℂ) * Complex.I) • y)‖
              ≤ ‖f k x'‖ + ‖f k (((t : ℂ) * Complex.I) • y)‖ := by
                rw [map_sub]; exact norm_sub_le _ _
          _ ≤ M₀ + t * ‖y‖ := by
              have h2 : ‖f k (((t : ℂ) * Complex.I) • y)‖ ≤ t * ‖y‖ := by
                calc ‖f k (((t : ℂ) * Complex.I) • y)‖ ≤ ‖((t : ℂ) * Complex.I) • y‖ := hf.1 k _
                  _ = t * ‖y‖ := by
                      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
                        Complex.norm_I, mul_one]
              exact add_le_add hk_le_M₀ h2
          _ ≤ ‖x'‖ := by linarith [sub_pos.mpr hM₀_lt]
        exact hk_le_x'.trans (le_mul_of_one_le_right hx'_pos.le (by linarith))
      · have him_x' : (f k x').im = 0 := hf_real k x' hx'_real
        have him_y : (f k y).im = 0 := hf_real k y hy_real
        have hfx_sq : (f k x').re ^ 2 = ‖x'‖ ^ 2 := by
          rw [← hk_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him_x']; ring
        have hfy_sq : (f k y).re ^ 2 ≤ ‖y‖ ^ 2 := by
          have h1 : (f k y).re ^ 2 = ‖f k y‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him_y]; ring
          rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (hf.1 k y) 2
        have hsq : ‖f k (x' - ((t : ℂ) * Complex.I) • y)‖ ^ 2 =
            (f k x').re ^ 2 + t ^ 2 * (f k y).re ^ 2 := by
          rw [map_sub, map_smul, smul_eq_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [him_x', him_y]; ring
        have hsq_le : ‖f k (x' - ((t : ℂ) * Complex.I) • y)‖ ^ 2 ≤
            (‖x'‖ * (1 + C₁ * t ^ 2)) ^ 2 := by
          rw [hsq, hfx_sq]
          have h1 : t ^ 2 * (f k y).re ^ 2 ≤ 2 * ‖x'‖ ^ 2 * C₁ * t ^ 2 := by
            have heq : 2 * ‖x'‖ ^ 2 * C₁ = ‖y‖ ^ 2 := by
              dsimp [C₁]; field_simp [hx'_pos.ne']
            rw [heq, mul_comm (‖y‖ ^ 2)]; exact mul_le_mul_of_nonneg_left hfy_sq (sq_nonneg t)
          nlinarith [sq_nonneg (‖x'‖ * C₁ * t ^ 2)]
        exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) hsq_le
    have hC₁_t_le : C₁ * t ^ 2 ≤ 1 := by
      have ht_le : t ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
      have h1 : t ^ 2 ≤ δ₂ ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
      have h2 : C₁ * δ₂ ^ 2 = 1 / 2 := by
        dsimp [C₁, δ₂]; field_simp [hx'_pos.ne', hy_pos.ne']
      nlinarith [hC₁_pos]
    have hpow_upper : ‖x' - ((t : ℂ) * Complex.I) • y‖ ^ α ≤
        ‖x'‖ ^ α * (1 + 3 * C₁ * t ^ 2) := by
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
      calc ‖x' - ((t : ℂ) * Complex.I) • y‖ ^ α
          ≤ (‖x'‖ * (1 + C₁ * t ^ 2)) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_upper hα_pos.le
        _ = ‖x'‖ ^ α * (1 + C₁ * t ^ 2) ^ α := Real.mul_rpow hx'_pos.le (by positivity)
        _ ≤ ‖x'‖ ^ α * (1 + C₁ * t ^ 2) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le) (by positivity)
        _ = ‖x'‖ ^ α * (1 + 2 * C₁ * t ^ 2 + (C₁ * t ^ 2) ^ 2) := by
            rw [Real.rpow_two]; ring
        _ ≤ ‖x'‖ ^ α * (1 + 3 * C₁ * t ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hlow := hbound (((t : ℂ) * Complex.I) • y) (Y.smul_mem _ hy_mem)
    rw [sub_zero, sub_zero, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le, Complex.norm_I, mul_one,
      Real.mul_rpow ht_pos.le (norm_nonneg y)] at hlow
    have hcomb : r * ‖y‖ ^ α * t ^ α ≤ K_den * t ^ 2 := by
      have h1 : r * ‖y‖ ^ α * t ^ α ≤ 3 * ‖x'‖ ^ α * C₁ * t ^ 2 := by linarith
      nlinarith [sq_nonneg t]
    have ht_eq2 : t ^ 2 = t ^ (2 - α) * t ^ α := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_two]
    have hrt : r * ‖y‖ ^ α ≤ K_den * t ^ (2 - α) := by
      rw [ht_eq2, ← mul_assoc] at hcomb
      exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos ht_pos α)
    have ht_pow_le : t ^ (2 - α) ≤ r * ‖y‖ ^ α / (2 * K_den) := calc
      t ^ (2 - α) ≤ δ₃ ^ (2 - α) := Real.rpow_le_rpow ht_pos.le (min_le_right _ _) h2α_pos.le
      _ = r * ‖y‖ ^ α / (2 * K_den) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α_pos.ne', Real.rpow_one]
    have hhalf : r * ‖y‖ ^ α ≤ (r * ‖y‖ ^ α) / 2 := calc
      r * ‖y‖ ^ α ≤ K_den * t ^ (2 - α) := hrt
      _ ≤ K_den * (r * ‖y‖ ^ α / (2 * K_den)) := mul_le_mul_of_nonneg_left ht_pow_le hK_den_pos.le
      _ = (r * ‖y‖ ^ α) / 2 := by field_simp [hK_den_pos.ne']
    have hpos_lhs : 0 < r * ‖y‖ ^ α := mul_pos hr_pos (Real.rpow_pos_of_pos hy_pos α)
    linarith

/-! ### Theorem `twrl12`: $1$-strong uniqueness in real subspaces of complex $\ell_1^n$ -/

/-- **Theorem `twrl12`**: if `Y ⊆ ℓ₁^n` is a real subspace (`IsRealSubspaceOf (PiLp.basisFun 1 ℂ
(Fin n)) Y`), `x ∈ ℓ₁^n \ Y` is a real vector, and `y₀ ∈ Y` is the unique best approximation to
`x` in `Y`, then `y₀` is a real vector and is a `1`-strongly unique best approximation for `x` in
`Y`. -/
theorem twrl12 {n : ℕ} (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)))
    (hY : IsRealSubspaceOf (PiLp.basisFun 1 ℂ (Fin n)) Y)
    {x y₀ : PiLp 1 (fun _ : Fin n ↦ ℂ)}
    (hx_real : x ∈ realSpan (PiLp.basisFun 1 ℂ (Fin n))) (hxY : x ∉ Y)
    (huniq : NormedSpace.metricProjSet (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x = {y₀}) :
    y₀ ∈ realSpan (PiLp.basisFun 1 ℂ (Fin n)) ∧
      NormedSpace.IsStronglyUniqueBestApprox 1
        (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x y₀ := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hn0)
    subst hn
    exact hxY (by rw [Subsingleton.elim x 0]; exact Y.zero_mem)
  let b := PiLp.basisFun 1 ℂ (Fin n)
  have hu : IsVertexSystem (b : Fin n → PiLp 1 (fun _ : Fin n ↦ ℂ)) :=
    (isEssentialVertexSystem_piLp_one hn_pos).isVertexSystem
  have hu_real : ∀ j : Fin n, b j ∈ realSpan b := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hy₀_real := (twrpolytope_of_isVertexSystem b hu hu_real Y hY hx_real hxY huniq).1
  refine ⟨hy₀_real, ?_⟩
  obtain ⟨hy₀_mem, huniq0⟩ := metricProjSet_sub_eq_singleton_zero Y huniq
  rw [← Y.isStronglyUniqueBestApprox_sub_iff 1 x hy₀_mem]
  let x' : PiLp 1 (fun _ : Fin n ↦ ℂ) := x - y₀
  have hx'_real : x' ∈ realSpan b := (realSpan b).sub_mem hx_real hy₀_real
  have hx'_im : ∀ j : Fin n, (x' j).im = 0 := fun j ↦ by
    simpa [b, PiLp.basisFun_repr] using (mem_realSpan_iff b).mp hx'_real j
  have h0 : (0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈ NormedSpace.metricProjSet (Y : Set _) x' :=
    huniq0 ▸ Set.mem_singleton 0
  rw [twrl1_one_iff_criticalSphere_empty h0]
  by_contra hne
  obtain ⟨y, hy_crit⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hy_norm, hy_eq⟩ := mem_l1CriticalSphere_iff.mp hy_crit
  let S_val : ℂ := ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * y.1 j
  obtain ⟨ζ, hζ_norm, hζ_mul⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * S_val = (‖S_val‖ : ℂ) := by
    by_cases hS0 : S_val = 0
    · exact ⟨1, norm_one, by simp [hS0]⟩
    · refine ⟨star S_val / (‖S_val‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hS0)]
      · have hns : (‖S_val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS0)
        rw [div_mul_eq_mul_div, mul_comm (star S_val) S_val, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; field_simp [hns]
  let w : PiLp 1 (fun _ : Fin n ↦ ℂ) := ζ • y.1
  have hw_mem : w ∈ Y := Y.smul_mem ζ y.2
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hζ_norm, hy_norm]
  have hw_zero_sum : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ = ‖S_val‖ := by
    rw [hy_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖ζ * y.1 j‖ = ‖y.1 j‖; rw [norm_mul, hζ_norm, one_mul]
  have hw_ne_sum : ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w j =
      ∑ j ∈ {j : Fin n | x' j = 0}, (‖w j‖ : ℂ) := by
    have hmul : ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w j = ζ * S_val := by
      change ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * (ζ * y.1 j) =
        ζ * ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * y.1 j
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hζ_mul, ← hw_zero_sum]; push_cast; rfl
  have huniq_char := ((lemchar_piLp_one_uniqueBestApprox Y x').mp huniq0).2
  have hbest_char := (lemchar_piLp_one_bestApprox Y x').mp h0
  have hcoeff_im : ∀ j : Fin n, (star (x' j) / (‖x' j‖ : ℂ)).im = 0 := fun j ↦ by
    rw [Complex.div_ofReal_im, Complex.star_def, Complex.conj_im, hx'_im j, neg_zero, zero_div]
  have hcoeff_real : ∀ j : Fin n,
      star (x' j) / (‖x' j‖ : ℂ) = (((star (x' j) / (‖x' j‖ : ℂ)).re : ℝ) : ℂ) := fun j ↦
    Complex.ext rfl (by rw [Complex.ofReal_im, hcoeff_im j])
  let w_re : PiLp 1 (fun _ : Fin n ↦ ℂ) := realPartOf b w
  have hw_re_mem : w_re ∈ Y := hY.realPartOf_mem hw_mem
  have hw_re_coord : ∀ j : Fin n, w_re j = ((w j).re : ℂ) := fun j ↦ by
    have h := repr_realPartOf b w j
    simpa [b, PiLp.basisFun_repr] using h
  by_cases hw_re0 : w_re = 0
  · let w_im : PiLp 1 (fun _ : Fin n ↦ ℂ) := imagPartOf b w
    have hw_im_mem : w_im ∈ Y := hY.imagPartOf_mem hw_mem
    have hw_im_ne : w_im ≠ 0 := fun h ↦ by
      have hw0 : w = 0 := by
        rw [← realPartOf_add_I_smul_imagPartOf b w]; change w_re + Complex.I • w_im = 0
        rw [hw_re0, h, smul_zero, add_zero]
      rw [hw0, norm_zero] at hw_norm; norm_num at hw_norm
    have hw_re_zero : ∀ j : Fin n, (w j).re = 0 := fun j ↦ by
      have hj := congrArg (fun z : PiLp 1 (fun _ : Fin n ↦ ℂ) ↦ (z j).re) hw_re0
      simpa [hw_re_coord j] using hj
    have hS_re0 : (∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w j).re = 0 := by
      rw [Complex.re_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Complex.mul_re, hw_re_zero j, hcoeff_im j, mul_zero, zero_mul, sub_zero]
    have hzero_sum0 : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ = 0 := by
      have hre := congrArg Complex.re hw_ne_sum
      rw [hS_re0] at hre
      simpa [Complex.re_sum] using hre.symm
    have hw_zero_on : ∀ j : Fin n, x' j = 0 → w j = 0 := fun j hj ↦ norm_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hzero_sum0 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hw_im_coord : ∀ j : Fin n, w_im j = ((w j).im : ℂ) := fun j ↦ by
      have h := repr_imagPartOf b w j
      simpa [b, PiLp.basisFun_repr] using h
    have hw_im_zero_sum : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w_im j‖ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hw_im_coord j, hw_zero_on j (Finset.mem_filter.mp hj).2]; simp
    have hw_im_ne_sum :
        ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w_im j =
          ∑ j ∈ {j : Fin n | x' j = 0}, (‖w_im j‖ : ℂ) := by
      rw [show (∑ j ∈ {j : Fin n | x' j = 0}, (‖w_im j‖ : ℂ)) = 0 from by
        rw [← Complex.ofReal_sum, hw_im_zero_sum, Complex.ofReal_zero]]
      have him_sum :
          (∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w j).im = 0 := by
        rw [hw_ne_sum, Complex.im_sum]; exact Finset.sum_eq_zero fun _ _ ↦ Complex.ofReal_im _
      apply Complex.ext
      · rw [Complex.re_sum]; simp only [Complex.zero_re]
        rw [Complex.im_sum] at him_sum
        rw [← him_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hw_im_coord j, hcoeff_real j]
        simp [Complex.mul_re, Complex.mul_im]
      · rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hw_im_coord j, Complex.mul_im, hcoeff_im j, Complex.ofReal_im, mul_zero, zero_mul,
          add_zero]
    obtain ⟨j, hjx, hjim⟩ := huniq_char w_im hw_im_mem hw_im_ne hw_im_ne_sum
    have hcontra : (star (x' j) * w_im j).im = 0 := by
      rw [hw_im_coord j, Complex.mul_im, Complex.star_def, Complex.conj_im, hx'_im j,
        Complex.ofReal_im, mul_zero, neg_zero, zero_mul, add_zero]
    exact hjim hcontra
  · have hsum_re :
        ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w_re j =
          ((∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.re_sum, Complex.ofReal_re]
        have hre := congrArg Complex.re hw_ne_sum
        simp only [Complex.re_sum, Complex.ofReal_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hw_re_coord j, hcoeff_real j]
        simp [Complex.mul_re]
      · rw [Complex.im_sum, Complex.ofReal_im]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hw_re_coord j, Complex.mul_im, hcoeff_im j, Complex.ofReal_im, mul_zero, zero_mul,
            add_zero]
    have hle1 : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ ≤ ∑ j ∈ {j : Fin n | x' j = 0}, ‖w_re j‖ := by
      have hbest := hbest_char w_re hw_re_mem
      rw [hsum_re, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hbest
      exact hbest
    have hle2 : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w_re j‖ ≤ ∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [hw_re_coord j, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (w j)
    have heq_sum : ∑ j ∈ {j : Fin n | x' j = 0}, ‖w_re j‖ = ∑ j ∈ {j : Fin n | x' j = 0}, ‖w j‖ :=
      le_antisymm hle2 hle1
    have hw_re_ne_sum :
        ∑ j ∈ {j : Fin n | x' j ≠ 0}, (star (x' j) / (‖x' j‖ : ℂ)) * w_re j =
          ∑ j ∈ {j : Fin n | x' j = 0}, (‖w_re j‖ : ℂ) := by
      rw [hsum_re, ← heq_sum]; push_cast; rfl
    obtain ⟨j, hjx, hjim⟩ := huniq_char w_re hw_re_mem hw_re0 hw_re_ne_sum
    have hcontra : (star (x' j) * w_re j).im = 0 := by
      rw [hw_re_coord j, Complex.mul_im, Complex.star_def, Complex.conj_im, hx'_im j,
        Complex.ofReal_im, mul_zero, neg_zero, zero_mul, add_zero]
    exact hjim hcontra

end

end Papers.arxiv_2504_03542
