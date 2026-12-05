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
public import Papers.arxiv_2504_03542.PolytopeNorms

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Best Approximation in Adjoint Complex Polytope Norms

Formalization of Theorem `twrsudolskiwojcik` from Section 1 and the first part of Section 3
("Properties of a best approximation in the complex polytope norms and their adjoints") of Kobos
and Lewicki:
* `twrsudolskiwojcik`: `1`-strong uniqueness of unique best approximations in finite-dimensional
  real polyhedral normed spaces (Sudolski--Wójcik).
* `lemfunkcjonal`: Singer's norm-one annihilating functional characterization of `0` as a best
  approximation for `x ∉ Y`.
* `charadjoint_bestApprox` and `charadjoint_uniqueBestApprox` (`charadjoint`): facet-system
  characterizations of best and unique best approximations in adjoint complex polytope norms.
* `obs1dim`: automatic `2`-strong uniqueness of unique best approximations in `1`-dimensional
  subspaces of adjoint complex polytope spaces.
* `counterexampleU`, `counterexampleV`, `counterexampleX`, `counterexampleSubspace`,
  `finrank_counterexampleSubspace`, `counterexampleX_notMem`, `counterexample_uniqueBestApprox`,
  `counterexample_not_two_stronglyUnique`, `counterexample_not_lt_four_stronglyUnique`, and
  `counterexample_fin_ge_four` (`counterexample`): explicit `2`-dimensional subspace of `ℓ_∞^4`
  (and `ℓ_∞^n` for `n ≥ 4`) where `0` is the unique best approximation to `(1, 1, 1, 1)` yet fails
  `α`-strong uniqueness for every `α < 4`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset
open scoped ComplexOrder

public section

/-! ### Private algebraic and metric-projection helpers -/

private lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star z * w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma mul_eq_norm_forall_of_sum_mul_eq_one_aux {N : ℕ} {a z : Fin N → ℂ}
    (ha : ∑ i, ‖a i‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hsum : ∑ i, a i * z i = 1) :
    (∑ i, ‖a i‖ = 1) ∧ ∀ i : Fin N, a i * z i = (‖a i‖ : ℂ) := by
  have ha_eq : ∑ i, ‖a i‖ = 1 := le_antisymm ha <| calc
    (1 : ℝ) = ‖∑ i, a i * z i‖ := by simp [hsum]
    _ ≤ ∑ i, ‖a i‖ * ‖z i‖ := (norm_sum_le _ _).trans (by simp)
    _ ≤ ∑ i, ‖a i‖ := Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hz i)
  have hre_eq : ∑ i, (‖a i‖ - (a i * z i).re) = 0 := by
    have hre_sum : ∑ i, (a i * z i).re = 1 := by
      simpa [Complex.re_sum] using congrArg Complex.re hsum
    rw [Finset.sum_sub_distrib, ha_eq, hre_sum, sub_self]
  have hterm_nn (i : Fin N) : 0 ≤ ‖a i‖ - (a i * z i).re := by
    have h1 := (Complex.re_le_norm (a i * z i)).trans (by rw [norm_mul])
    have h2 := mul_le_of_le_one_right (norm_nonneg (a i)) (hz i)
    linarith
  refine ⟨ha_eq, fun i ↦ ?_⟩
  have hre_i : (a i * z i).re = ‖a i‖ := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hre_eq i
      (Finset.mem_univ i)
    linarith
  have hnorm_i : ‖a i * z i‖ = ‖a i‖ := le_antisymm
    ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (hz i)))
    (hre_i ▸ Complex.re_le_norm _)
  have him0 : (a i * z i).im = 0 := by
    have hsq := Complex.normSq_eq_norm_sq (a i * z i)
    rw [Complex.normSq_apply, ← sq, ← sq, hre_i, hnorm_i] at hsq
    nlinarith [sq_nonneg (a i * z i).im]
  exact Complex.ext hre_i him0

private lemma metricProjSet_eq_singleton_zero_iff {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] (Y : Submodule 𝕜 E) (x : E) :
    NormedSpace.metricProjSet (Y : Set E) x = {0} ↔ ∀ y ∈ Y, y ≠ 0 → ‖x‖ < ‖x - y‖ := by
  constructor
  · intro huniq y hy hy0
    have h0_mem : (0 : E) ∈ NormedSpace.metricProjSet (Y : Set E) x :=
      huniq ▸ Set.mem_singleton (0 : E)
    have hmin :=
      ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp h0_mem).2
    have hle : ‖x‖ ≤ ‖x - y‖ := by simpa only [sub_zero] using hmin y hy
    refine lt_of_le_of_ne hle fun heq ↦ hy0 ?_
    have hy_mem : y ∈ NormedSpace.metricProjSet (Y : Set E) x :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
        ⟨hy, fun z hz ↦ heq ▸ by simpa only [sub_zero] using hmin z hz⟩
    rwa [huniq, Set.mem_singleton_iff] at hy_mem
  · intro hstrict
    ext y
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hle⟩
      by_contra hy0
      exact (hstrict y hy hy0).not_ge (by simpa only [sub_zero] using hle 0 Y.zero_mem)
    · rintro rfl
      refine ⟨Y.zero_mem, fun z hz ↦ ?_⟩
      rw [sub_zero]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · exact (hstrict z hz hz0).le

private lemma metricProjSet_sub_eq_singleton_zero {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] (Y : Submodule 𝕜 E) {x y₀ : E} (hy₀ : y₀ ∈ Y)
    (huniq : NormedSpace.metricProjSet (Y : Set E) x = {y₀}) :
    NormedSpace.metricProjSet (Y : Set E) (x - y₀) = {0} := by
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x :=
    huniq ▸ Set.mem_singleton y₀
  have hmin :=
    ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp hy₀_proj).2
  rw [metricProjSet_eq_singleton_zero_iff]
  intro z hz hz0
  have hle : ‖x - y₀‖ ≤ ‖(x - y₀) - z‖ := by
    simpa [show x - (z + y₀) = (x - y₀) - z by abel] using hmin (z + y₀) (Y.add_mem hz hy₀)
  refine lt_of_le_of_ne hle fun heq ↦ hz0 ?_
  have hmem : z + y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x := by
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
    refine ⟨Y.add_mem hz hy₀, fun w hw ↦ ?_⟩
    simpa [show x - (z + y₀) = (x - y₀) - z by abel, ← heq] using hmin w hw
  rw [huniq, Set.mem_singleton_iff] at hmem
  exact add_eq_right.mp hmem

/-! ### Sudolski--Wójcik theorem and Singer functional characterization -/

/-- **Sudolski--Wójcik theorem**: in a finite-dimensional real polyhedral normed space `X`, if
`y₀ ∈ Y` is the unique best approximation in a subspace `Y` to `x : X`, then `y₀` is a
`1`-strongly unique best approximation for `x` in `Y`. -/
theorem twrsudolskiwojcik {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : NormedSpace.IsPolyhedral X) (Y : Submodule ℝ X)
    {x y₀ : X} (huniq : NormedSpace.metricProjSet (Y : Set X) x = {y₀}) :
    NormedSpace.IsStronglyUniqueBestApprox 1 (Y : Set X) x y₀ :=
  Y.isStronglyUniqueBestApprox_one_of_isPolyhedral_of_metricProjSet_eq_singleton hX huniq

/-- Dual functional characterization of best approximation: in a normed space `X` over `𝕜` (`ℝ` or
`ℂ`), for a subspace `Y` and `x ∉ Y`, `0` is a best approximation to `x` in `Y` if and only if
there exists a norm-one continuous linear functional `f` with `f x = ‖x‖` vanishing identically on
`Y`. -/
theorem lemfunkcjonal {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) {x : X} (hx : x ∉ Y) :
    (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ↔
      ∃ f : StrongDual 𝕜 X, ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜) ∧ ∀ y ∈ Y, f y = 0 := by
  rw [Y.mem_metricProjSet_iff_exists_norm_le_one x Y.zero_mem, sub_zero]
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ Y.zero_mem)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  constructor
  · rintro ⟨f, hfn, hfY, hfx⟩
    refine ⟨f, le_antisymm hfn ?_, hfx, hfY⟩
    have hbound : ‖x‖ ≤ ‖f‖ * ‖x‖ := by
      calc
        ‖x‖ = ‖(‖x‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hx_pos]
        _ = ‖f x‖ := by rw [hfx]
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    exact (le_mul_iff_one_le_left hx_pos).mp hbound
  · rintro ⟨f, hfn, hfx, hfY⟩
    exact ⟨f, hfn.le, hfY, hfx⟩

/-! ### Facet characterization of best and unique best approximations -/

/-- Facet characterization of best approximation in an adjoint complex polytope norm: if
`f : Fin N → StrongDual ℂ X` is a facet system, `Y` is a subspace, and `x ∉ Y`, then `0` is a
best approximation to `x` in `Y` if and only if for every `y ∈ Y` there is an active facet `f j`
(`‖f j x‖ = ‖x‖`) with `Re (conj (f j x) * f j y) ≤ 0`. -/
theorem charadjoint_bestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f)
    (Y : Submodule ℂ X) {x : X} (hx : x ∉ Y) :
    (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ↔
      ∀ y ∈ Y, ∃ j : Fin N, ‖f j x‖ = ‖x‖ ∧ (star (f j x) * f j y).re ≤ 0 := by
  constructor
  · intro h0 y hy
    obtain ⟨g, hg_norm, hgx, hgY⟩ := (lemfunkcjonal Y hx).mp h0
    change g x = Complex.ofReal ‖x‖ at hgx
    have hvert : IsVertexSystem f := (isVertexSystem_dual_iff_isFacetSystem f).mpr hf
    have hg_mem : g ∈ absConvexHull ℂ (Set.range f) := by
      rw [← isVertexSystem_iff.mp hvert]
      simp [Metric.mem_closedBall, dist_zero_right, hg_norm]
    obtain ⟨a, ha_sum, hg_eq⟩ := (mem_absConvexHull_range_iff hf.pos f g).mp hg_mem
    have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Y.zero_mem)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hz_le (j : Fin N) : ‖f j x / (‖x‖ : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact (div_le_one hx_pos).mpr (hf.1 j x)
    have hgx_sum : ∑ j : Fin N, a j * f j x = (‖x‖ : ℂ) := by
      simpa [hg_eq, sum_apply] using hgx
    have hsum1 : ∑ j : Fin N, a j * (f j x / (‖x‖ : ℂ)) = 1 := by
      calc
        ∑ j : Fin N, a j * (f j x / (‖x‖ : ℂ)) = (∑ j : Fin N, a j * f j x) / (‖x‖ : ℂ) := by
          simp_rw [← mul_div_assoc, ← Finset.sum_div]
        _ = 1 := by rw [hgx_sum, div_self hx_c]
    obtain ⟨ha_eq, hall⟩ := mul_eq_norm_forall_of_sum_mul_eq_one_aux ha_sum hz_le hsum1
    have hmul_j (j : Fin N) : a j * f j x = (‖a j‖ : ℂ) * (‖x‖ : ℂ) := by
      have hj := hall j
      rw [← mul_div_assoc, div_eq_iff hx_c] at hj
      exact hj
    have hnorm_j (j : Fin N) (haj : a j ≠ 0) : ‖f j x‖ = ‖x‖ := by
      have hn := congrArg norm (hmul_j j)
      simp only [norm_mul, Complex.norm_real, norm_norm] at hn
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr haj) hn
    have hconj_j (j : Fin N) : a j * (‖x‖ : ℂ) = (‖a j‖ : ℂ) * star (f j x) := by
      by_cases haj : a j = 0
      · simp [haj]
      · have hfx_norm : ‖f j x‖ = ‖x‖ := hnorm_j j haj
        have hprod : f j x * star (f j x) = (‖x‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hfx_norm]
          push_cast; ring
        apply mul_right_cancel₀ hx_c
        calc
          a j * (‖x‖ : ℂ) * (‖x‖ : ℂ) = a j * (f j x * star (f j x)) := by
            rw [hprod]; ring
          _ = (a j * f j x) * star (f j x) := by ring
          _ = (‖a j‖ : ℂ) * star (f j x) * (‖x‖ : ℂ) := by rw [hmul_j j]; ring
    have hsum_re : ∑ j : Fin N, ‖a j‖ * (star (f j x) * f j y).re = 0 := by
      have hgy0 : ∑ j : Fin N, a j * f j y = 0 := by
        simpa [hg_eq, sum_apply] using hgY y hy
      have hscaled : ∑ j : Fin N, (‖a j‖ : ℂ) * (star (f j x) * f j y) = 0 := by
        calc
          ∑ j : Fin N, (‖a j‖ : ℂ) * (star (f j x) * f j y) =
              ∑ j : Fin N, (a j * (‖x‖ : ℂ)) * f j y :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← mul_assoc, ← hconj_j j]
          _ = (‖x‖ : ℂ) * ∑ j : Fin N, a j * f j y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hgy0, mul_zero]
      have hre := congrArg Complex.re hscaled
      simpa [Complex.re_sum, Complex.re_ofReal_mul] using hre
    by_contra! hpos
    obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin N)), a j₀ ≠ 0 := by
      by_contra! hall0
      have : ∑ j : Fin N, ‖a j‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [hall0 j hj]
      linarith
    have hj₀_pos : 0 < ‖a j₀‖ * (star (f j₀ x) * f j₀ y).re :=
      mul_pos (norm_pos_iff.mpr hj₀) (hpos j₀ (hnorm_j j₀ hj₀))
    have hterm_nn (j : Fin N) : 0 ≤ ‖a j‖ * (star (f j x) * f j y).re := by
      by_cases haj : a j = 0
      · simp [haj]
      · exact mul_nonneg (norm_nonneg _) (hpos j (hnorm_j j haj)).le
    have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j₀)
    linarith
  · intro hcond
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
    refine ⟨Y.zero_mem, fun y hy ↦ ?_⟩
    rw [sub_zero]
    obtain ⟨j, hjx, hjre⟩ := hcond y hy
    have hle : ‖f j (x - y)‖ ≤ ‖x - y‖ := hf.1 j (x - y)
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      calc
        ‖x‖ ^ 2 = ‖f j x‖ ^ 2 := by rw [hjx]
        _ ≤ ‖f j x‖ ^ 2 - 2 * (star (f j x) * f j y).re + ‖f j y‖ ^ 2 := by
          nlinarith [sq_nonneg ‖f j y‖]
        _ = ‖f j (x - y)‖ ^ 2 := by rw [map_sub, complex_norm_sub_sq]
        _ ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-- Facet characterization of unique best approximation in an adjoint complex polytope norm: if
`f : Fin N → StrongDual ℂ X` is a facet system, `Y` is a subspace, and `x ∉ Y`, then `0` is the
unique best approximation to `x` in `Y` if and only if for every nonzero `y ∈ Y` there is an
active facet `f j` (`‖f j x‖ = ‖x‖`) with `Re (conj (f j x) * f j y) ≤ 0` and `f j y ≠ 0`. -/
theorem charadjoint_uniqueBestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {f : Fin N → StrongDual ℂ X} (hf : IsFacetSystem f)
    (Y : Submodule ℂ X) {x : X} (hx : x ∉ Y) :
    NormedSpace.metricProjSet (Y : Set X) x = {0} ↔
      ∀ y ∈ Y, y ≠ 0 →
        ∃ j : Fin N, ‖f j x‖ = ‖x‖ ∧ (star (f j x) * f j y).re ≤ 0 ∧ f j y ≠ 0 := by
  rw [metricProjSet_eq_singleton_zero_iff]
  constructor
  · intro hstrict y hy hy0
    by_contra! hbad
    have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ Y.zero_mem)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let Slt : Finset (Fin N) := Finset.univ.filter fun j ↦ ‖f j x‖ < ‖x‖
    let M : ℝ := if hS : Slt.Nonempty then Slt.sup' hS (fun j ↦ ‖f j x‖) else 0
    have hM_lt : M < ‖x‖ := by
      dsimp [M]; split_ifs with hS
      · obtain ⟨j, hj, hjmax⟩ := Slt.exists_mem_eq_sup' hS (fun j ↦ ‖f j x‖)
        exact hjmax ▸ (Finset.mem_filter.mp hj).2
      · exact hx_pos
    let t₁ : ℝ := (‖x‖ - M) / ‖y‖
    have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hM_lt) hy_pos
    let Spos : Finset (Fin N) :=
      Finset.univ.filter fun j ↦ ‖f j x‖ = ‖x‖ ∧ 0 < (star (f j x) * f j y).re
    let t₂ : ℝ := if hP : Spos.Nonempty then
      Spos.inf' hP (fun j ↦ 2 * (star (f j x) * f j y).re / ‖f j y‖ ^ 2) else 1
    have ht₂_pos : 0 < t₂ := by
      dsimp [t₂]; split_ifs with hP
      · refine (Finset.lt_inf'_iff hP).mpr fun j hj ↦ ?_
        have hre_pos : 0 < (star (f j x) * f j y).re := (Finset.mem_filter.mp hj).2.2
        have hjy_ne : f j y ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
        exact div_pos (mul_pos zero_lt_two hre_pos)
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hjy_ne))
      · exact zero_lt_one
    let t : ℝ := min t₁ t₂
    have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
    have hfj_bound (j : Fin N) : ‖f j (x - (t : ℂ) • y)‖ ≤ ‖x‖ := by
      rcases lt_or_eq_of_le (hf.1 j x) with hjlt | hjeq
      · have hjS : j ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩
        have hle_M : ‖f j x‖ ≤ M := by
          simp only [M, show Slt.Nonempty from ⟨j, hjS⟩, ↓reduceDIte]
          exact Finset.le_sup' (fun i ↦ ‖f i x‖) hjS
        have ht_le : t ≤ t₁ := min_le_left _ _
        have hsmul_le : ‖f j ((t : ℂ) • y)‖ ≤ ‖x‖ - M := by
          rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          calc
            t * ‖f j y‖ ≤ t * ‖y‖ := mul_le_mul_of_nonneg_left (hf.1 j y) ht_pos.le
            _ ≤ t₁ * ‖y‖ := mul_le_mul_of_nonneg_right ht_le hy_pos.le
            _ = ‖x‖ - M := div_mul_cancel₀ _ hy_pos.ne'
        calc
          ‖f j (x - (t : ℂ) • y)‖ ≤ ‖f j x‖ + ‖f j ((t : ℂ) • y)‖ := by
            rw [map_sub]; exact norm_sub_le _ _
          _ ≤ M + (‖x‖ - M) := add_le_add hle_M hsmul_le
          _ = ‖x‖ := add_sub_cancel _ _
      · rcases le_or_gt (star (f j x) * f j y).re 0 with hjre | hjre
        · have hjy0 : f j y = 0 := hbad j hjeq hjre
          simp [map_sub, hjy0, hjeq]
        · have hjP : j ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq, hjre⟩
          have hjy_ne : f j y ≠ 0 := fun h0 ↦ by simp [h0] at hjre
          have hjy_sq : 0 < ‖f j y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hjy_ne)
          have ht_le : t ≤ 2 * (star (f j x) * f j y).re / ‖f j y‖ ^ 2 := by
            refine (min_le_right t₁ t₂).trans ?_
            simp only [t₂, show Spos.Nonempty from ⟨j, hjP⟩, ↓reduceDIte]
            exact Finset.inf'_le _ hjP
          have hmul_le : t * ‖f j y‖ ^ 2 ≤ 2 * (star (f j x) * f j y).re :=
            (le_div_iff₀ hjy_sq).mp ht_le
          have hsq : ‖f j (x - (t : ℂ) • y)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [map_sub, map_smul, smul_eq_mul, complex_norm_sub_sq, hjeq]
            have hre_t : (star (f j x) * ((t : ℂ) * f j y)).re =
                t * (star (f j x) * f j y).re := by
              have hcomm : star (f j x) * ((t : ℂ) * f j y) =
                  (t : ℂ) * (star (f j x) * f j y) := by ring
              rw [hcomm, Complex.re_ofReal_mul]
            have hnorm_t : ‖(t : ℂ) * f j y‖ ^ 2 = t ^ 2 * ‖f j y‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow]
            rw [hre_t, hnorm_t]
            nlinarith
          nlinarith [norm_nonneg (f j (x - (t : ℂ) • y)), hx_pos]
    obtain ⟨j₀, hj₀⟩ := hf.2 (x - (t : ℂ) • y)
    have hnorm_le : ‖x - (t : ℂ) • y‖ ≤ ‖x‖ := hj₀.trans (hfj_bound j₀)
    have hty_ne : (t : ℂ) • y ≠ 0 :=
      smul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hy0
    exact (hstrict ((t : ℂ) • y) (Y.smul_mem (t : ℂ) hy) hty_ne).not_ge hnorm_le
  · intro hcond y hy hy0
    obtain ⟨j, hjx, hjre, hjy⟩ := hcond y hy hy0
    have hle : ‖f j (x - y)‖ ≤ ‖x - y‖ := hf.1 j (x - y)
    have hjy_sq : 0 < ‖f j y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hjy)
    have hsq : ‖x‖ ^ 2 < ‖x - y‖ ^ 2 := by
      calc
        ‖x‖ ^ 2 = ‖f j x‖ ^ 2 := by rw [hjx]
        _ < ‖f j x‖ ^ 2 - 2 * (star (f j x) * f j y).re + ‖f j y‖ ^ 2 := by linarith
        _ = ‖f j (x - y)‖ ^ 2 := by rw [map_sub, complex_norm_sub_sq]
        _ ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-! ### `2`-strong uniqueness for `1`-dimensional subspaces -/

/-- In an adjoint complex polytope space `X`, if `Y` is a `1`-dimensional complex subspace and
`y₀ ∈ Y` is the unique best approximation to `x ∉ Y` in `Y`, then `y₀` is a `2`-strongly unique
best approximation for `x` in `Y`. -/
theorem obs1dim {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (hX : IsAdjointComplexPolytope X) (Y : Submodule ℂ X) (hY : Module.finrank ℂ Y = 1)
    {x y₀ : X} (hx : x ∉ Y) (huniq : NormedSpace.metricProjSet (Y : Set X) x = {y₀}) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x y₀ := by
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (Y : Set X) x :=
    huniq ▸ Set.mem_singleton y₀
  have hy₀ : y₀ ∈ Y := NormedSpace.metricProjSet_subset (Y : Set X) x hy₀_proj
  let x' : X := x - y₀
  have hx' : x' ∉ Y := fun hmem ↦ hx (by simpa [x'] using Y.add_mem hmem hy₀)
  have huniq' : NormedSpace.metricProjSet (Y : Set X) x' = {0} :=
    metricProjSet_sub_eq_singleton_zero Y hy₀ huniq
  refine (Y.isStronglyUniqueBestApprox_sub_iff 2 x hy₀).mp ?_
  obtain ⟨N, f, hf_ess⟩ := hX
  have hf : IsFacetSystem f := hf_ess.isFacetSystem
  have : Nontrivial Y := Module.finrank_pos_iff.mp (hY ▸ zero_lt_one)
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : Y)
  have hv₀_span : ∀ w : Y, ∃ c : ℂ, c • v₀ = w :=
    (finrank_eq_one_iff_of_ne_zero' v₀ hv₀_ne).mp hY
  have hv₀_val_ne : (v₀ : X) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
  have hv₀_pos : 0 < ‖(v₀ : X)‖ := norm_pos_iff.mpr hv₀_val_ne
  let y₁ : X := ((‖(v₀ : X)‖⁻¹ : ℝ) : ℂ) • (v₀ : X)
  have hy₁_mem : y₁ ∈ Y := Y.smul_mem _ v₀.2
  have hy₁_norm : ‖y₁‖ = 1 := by
    simp [y₁, norm_smul, inv_mul_cancel₀ hv₀_pos.ne']
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by simp [h0] at hy₁_norm
  have hchar := (charadjoint_uniqueBestApprox hf Y hx').mp huniq'
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ ‖f j x'‖ = ‖x'‖ ∧ f j y₁ ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hjx, -, hjy⟩ := hchar y₁ hy₁_mem hy₁_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx, hjy⟩⟩
  let r : ℝ := S.inf' hS (fun j ↦ ‖f j y₁‖ ^ 2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hS).mpr fun j hj ↦
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hj).2.2)
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
  refine ⟨Y.zero_mem, r, hr_pos, fun z hz ↦ ?_⟩
  rw [sub_zero, sub_zero]
  rcases eq_or_ne z 0 with rfl | hz_ne
  · simp
  · obtain ⟨c₀, hc₀⟩ := hv₀_span ⟨z, hz⟩
    let c : ℂ := c₀ * (‖(v₀ : X)‖ : ℂ)
    have hz_eq : z = c • y₁ := by
      have hval : c₀ • (v₀ : X) = z := congrArg Subtype.val hc₀
      simp only [c, y₁, smul_smul]
      rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv₀_pos.ne', Complex.ofReal_one,
        mul_one, hval]
    have hnorm_z : ‖z‖ = ‖c‖ := by rw [hz_eq, norm_smul, hy₁_norm, mul_one]
    obtain ⟨j, hjx, hjre, hjz⟩ := hchar z hz hz_ne
    have hjy₁ : f j y₁ ≠ 0 := fun h0 ↦ hjz (by simp [hz_eq, map_smul, h0])
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx, hjy₁⟩
    have hr_le : r ≤ ‖f j y₁‖ ^ 2 := Finset.inf'_le _ hjS
    have hrz_le : r * ‖z‖ ^ 2 ≤ ‖f j z‖ ^ 2 := by
      rw [hnorm_z]
      exact (mul_le_mul_of_nonneg_right hr_le (sq_nonneg ‖c‖)).trans_eq
        (by rw [mul_comm, ← mul_pow, ← norm_mul, ← smul_eq_mul, ← map_smul, ← hz_eq])
    have hfj_le : ‖f j (x' - z)‖ ^ 2 ≤ ‖x' - z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hf.1 j (x' - z)) 2
    have hfj_eq : ‖f j (x' - z)‖ ^ 2 =
        ‖x'‖ ^ 2 - 2 * (star (f j x') * f j z).re + ‖f j z‖ ^ 2 := by
      rw [map_sub, complex_norm_sub_sq, hjx]
    linarith

/-! ### `2`-dimensional counterexample in `ℓ_∞^4` and extension to `ℓ_∞^n` (`n ≥ 4`) -/

/-- First generator `(0, 0, -i, i)` of the `2`-dimensional counterexample subspace in `ℓ_∞^4`. -/
def counterexampleU : Fin 4 → ℂ := ![0, 0, -Complex.I, Complex.I]

theorem counterexampleU_def : counterexampleU = ![0, 0, -Complex.I, Complex.I] := by rfl

@[simp] theorem counterexampleU_zero : counterexampleU 0 = 0 := by rfl
@[simp] theorem counterexampleU_one : counterexampleU 1 = 0 := by rfl
@[simp] theorem counterexampleU_two : counterexampleU 2 = -Complex.I := by rfl
@[simp] theorem counterexampleU_three : counterexampleU 3 = Complex.I := by rfl

/-- Second generator `(i, -i, 1 - i, 1 + i)` of the `2`-dimensional counterexample subspace in
`ℓ_∞^4`. -/
def counterexampleV : Fin 4 → ℂ := ![Complex.I, -Complex.I, 1 - Complex.I, 1 + Complex.I]

theorem counterexampleV_def :
    counterexampleV = ![Complex.I, -Complex.I, 1 - Complex.I, 1 + Complex.I] := by rfl

@[simp] theorem counterexampleV_zero : counterexampleV 0 = Complex.I := by rfl
@[simp] theorem counterexampleV_one : counterexampleV 1 = -Complex.I := by rfl
@[simp] theorem counterexampleV_two : counterexampleV 2 = 1 - Complex.I := by rfl
@[simp] theorem counterexampleV_three : counterexampleV 3 = 1 + Complex.I := by rfl

/-- Target unit vector `(1, 1, 1, 1)` in `ℓ_∞^4` for the `2`-dimensional counterexample. -/
def counterexampleX : Fin 4 → ℂ := ![1, 1, 1, 1]

theorem counterexampleX_def : counterexampleX = ![1, 1, 1, 1] := by rfl

@[simp] theorem counterexampleX_apply (i : Fin 4) : counterexampleX i = 1 := by
  fin_cases i <;> rfl

/-- The `2`-dimensional subspace `span_ℂ {u, v}` of `ℓ_∞^4` (`Fin 4 → ℂ`). -/
def counterexampleSubspace : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ {counterexampleU, counterexampleV}

theorem counterexampleSubspace_def :
    counterexampleSubspace = Submodule.span ℂ {counterexampleU, counterexampleV} := by rfl

@[simp] theorem mem_counterexampleSubspace_iff {y : Fin 4 → ℂ} :
    y ∈ counterexampleSubspace ↔
      ∃ a b : ℂ, a • counterexampleU + b • counterexampleV = y := by
  exact Submodule.mem_span_pair

private lemma linearIndependent_counterexampleUV :
    LinearIndependent ℂ ![counterexampleU, counterexampleV] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have h0 := congrFun ha 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, counterexampleU_zero,
    counterexampleV_zero, mul_zero, zero_add, mul_eq_zero, Complex.I_ne_zero, or_false] at h0
  have h2 := congrFun ha 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, counterexampleU_two, h0,
    zero_mul, add_zero, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, or_false] at h2
  intro i
  fin_cases i <;> assumption

/-- `counterexampleSubspace` has complex dimension `2`. -/
theorem finrank_counterexampleSubspace : Module.finrank ℂ counterexampleSubspace = 2 := by
  have hrange : Set.range ![counterexampleU, counterexampleV] =
      {counterexampleU, counterexampleV} := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [counterexampleSubspace_def, ← hrange,
    finrank_span_eq_card linearIndependent_counterexampleUV, Fintype.card_fin]

/-- The vector `(1, 1, 1, 1)` does not belong to `counterexampleSubspace`. -/
theorem counterexampleX_notMem : counterexampleX ∉ counterexampleSubspace := by
  rw [mem_counterexampleSubspace_iff]
  rintro ⟨a, b, hab⟩
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, counterexampleU_zero, counterexampleV_zero,
    counterexampleU_one, counterexampleV_one, counterexampleX_apply, mul_zero, zero_add] at h0 h1
  have hsum : (0 : ℂ) = 2 := by linear_combination h0 + h1
  norm_num at hsum

private lemma norm_counterexampleX : ‖counterexampleX‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) ?_
  simpa using norm_le_pi_norm counterexampleX (0 : Fin 4)

private lemma one_lt_norm_sub_or_add_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    1 < ‖(1 : ℂ) - w‖ ∨ 1 < ‖(1 : ℂ) + w‖ := by
  by_contra! h
  have h1 : ‖(1 : ℂ) - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) - w), h.1]
  have h2 : ‖(1 : ℂ) + w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) + w), h.2]
  have hpar : ‖(1 : ℂ) - w‖ ^ 2 + ‖(1 : ℂ) + w‖ ^ 2 = 2 + 2 * ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  linarith

/-- `0` is the unique best approximation to `counterexampleX` in `counterexampleSubspace`. -/
theorem counterexample_uniqueBestApprox :
    NormedSpace.metricProjSet (counterexampleSubspace : Set (Fin 4 → ℂ))
      counterexampleX = {0} := by
  rw [metricProjSet_eq_singleton_zero_iff, norm_counterexampleX]
  intro y hy hy0
  obtain ⟨a, b, rfl⟩ := mem_counterexampleSubspace_iff.mp hy
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha0 ↦ hy0 (by simp [ha0, hb])
    have hw : a * Complex.I ≠ 0 := mul_ne_zero ha Complex.I_ne_zero
    rcases one_lt_norm_sub_or_add_of_ne_zero hw with hlt | hlt
    · refine hlt.trans_le ?_
      have h3 : (counterexampleX - (a • counterexampleU + b • counterexampleV)) 3 =
          1 - a * Complex.I := by simp [hb]
      exact h3 ▸ norm_le_pi_norm (counterexampleX - (a • counterexampleU + b • counterexampleV)) 3
    · refine hlt.trans_le ?_
      have h2 : (counterexampleX - (a • counterexampleU + b • counterexampleV)) 2 =
          1 + a * Complex.I := by simp [hb]
      exact h2 ▸ norm_le_pi_norm (counterexampleX - (a • counterexampleU + b • counterexampleV)) 2
  · have hw : b * Complex.I ≠ 0 := mul_ne_zero hb Complex.I_ne_zero
    rcases one_lt_norm_sub_or_add_of_ne_zero hw with hlt | hlt
    · refine hlt.trans_le ?_
      have h0 : (counterexampleX - (a • counterexampleU + b • counterexampleV)) 0 =
          1 - b * Complex.I := by simp
      exact h0 ▸ norm_le_pi_norm (counterexampleX - (a • counterexampleU + b • counterexampleV)) 0
    · refine hlt.trans_le ?_
      have h1 : (counterexampleX - (a • counterexampleU + b • counterexampleV)) 1 =
          1 + b * Complex.I := by simp
      exact h1 ▸ norm_le_pi_norm (counterexampleX - (a • counterexampleU + b • counterexampleV)) 1

private def counterexampleCurve (t : ℝ) : Fin 4 → ℂ :=
  ((t - t ^ 2 : ℝ) : ℂ) • counterexampleU + ((t ^ 2 : ℝ) : ℂ) • counterexampleV

private lemma counterexampleCurve_mem (t : ℝ) :
    counterexampleCurve t ∈ counterexampleSubspace :=
  mem_counterexampleSubspace_iff.mpr ⟨_, _, rfl⟩

private lemma norm_ofReal_add_ofReal_mul_I_sq (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private lemma le_norm_counterexampleCurve (t : ℝ) :
    t ≤ ‖counterexampleCurve t‖ := by
  have h2 : counterexampleCurve t 2 = ((t ^ 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    simp [counterexampleCurve]
    ring
  have hsq : t ^ 2 ≤ ‖counterexampleCurve t 2‖ ^ 2 := by
    rw [h2, norm_ofReal_add_ofReal_mul_I_sq]
    nlinarith [sq_nonneg (t ^ 2)]
  have ht_le : t ≤ ‖counterexampleCurve t 2‖ := by
    nlinarith [norm_nonneg (counterexampleCurve t 2), sq_nonneg (t - ‖counterexampleCurve t 2‖)]
  exact ht_le.trans (norm_le_pi_norm (counterexampleCurve t) 2)

private lemma norm_sub_counterexampleCurve_sq (t : ℝ) :
    ‖counterexampleX - counterexampleCurve t‖ ^ 2 = 1 + t ^ 4 := by
  have hc0 : (counterexampleX - counterexampleCurve t) 0 =
      ((1 : ℝ) : ℂ) + ((-t ^ 2 : ℝ) : ℂ) * Complex.I := by
    simp [counterexampleCurve]
    ring
  have hc1 : (counterexampleX - counterexampleCurve t) 1 =
      ((1 : ℝ) : ℂ) + ((t ^ 2 : ℝ) : ℂ) * Complex.I := by
    simp [counterexampleCurve]
  have hc2 : (counterexampleX - counterexampleCurve t) 2 =
      ((1 - t ^ 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    simp [counterexampleCurve]
    ring
  have hc3 : (counterexampleX - counterexampleCurve t) 3 =
      ((1 - t ^ 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    simp [counterexampleCurve]
    ring
  have hn0 : ‖(counterexampleX - counterexampleCurve t) 0‖ ^ 2 = 1 + t ^ 4 := by
    rw [hc0, norm_ofReal_add_ofReal_mul_I_sq]; ring
  have hn1 : ‖(counterexampleX - counterexampleCurve t) 1‖ ^ 2 = 1 + t ^ 4 := by
    rw [hc1, norm_ofReal_add_ofReal_mul_I_sq]; ring
  have hn2 : ‖(counterexampleX - counterexampleCurve t) 2‖ ^ 2 = 1 - t ^ 2 + t ^ 4 := by
    rw [hc2, norm_ofReal_add_ofReal_mul_I_sq]; ring
  have hn3 : ‖(counterexampleX - counterexampleCurve t) 3‖ ^ 2 = 1 - t ^ 2 + t ^ 4 := by
    rw [hc3, norm_ofReal_add_ofReal_mul_I_sq]; ring
  have hge : 1 + t ^ 4 ≤ ‖counterexampleX - counterexampleCurve t‖ ^ 2 := by
    rw [← hn0]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm (counterexampleX - counterexampleCurve t) 0) 2
  have hle_coord (i : Fin 4) :
      ‖(counterexampleX - counterexampleCurve t) i‖ ≤ Real.sqrt (1 + t ^ 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    fin_cases i
    · exact hn0.le
    · exact hn1.le
    · exact hn2.trans_le (by nlinarith [sq_nonneg t])
    · exact hn3.trans_le (by nlinarith [sq_nonneg t])
  have hle : ‖counterexampleX - counterexampleCurve t‖ ≤ Real.sqrt (1 + t ^ 4) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hle_coord
  have hsq_le : ‖counterexampleX - counterexampleCurve t‖ ^ 2 ≤ 1 + t ^ 4 := by
    calc
      ‖counterexampleX - counterexampleCurve t‖ ^ 2 ≤ (Real.sqrt (1 + t ^ 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = 1 + t ^ 4 := Real.sq_sqrt (by positivity)
  exact le_antisymm hsq_le hge

/-- For every `α < 4`, `0` fails to be an `α`-strongly unique best approximation to
`counterexampleX` in `counterexampleSubspace`. -/
theorem counterexample_not_lt_four_stronglyUnique {α : ℝ} (hα : α < 4) :
    ¬ NormedSpace.IsStronglyUniqueBestApprox α
      (counterexampleSubspace : Set (Fin 4 → ℂ)) counterexampleX 0 := by
  rw [NormedSpace.isStronglyUniqueBestApprox_iff]
  rintro ⟨hα1, -, r, hr_pos, hbound⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  let δ : ℝ := 4 - α
  have hδ_pos : 0 < δ := sub_pos.mpr hα
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((3 / r) ^ (1 / δ)))
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm_gt1
  let t : ℝ := 1 / (m : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr hm_pos
  have ht_le1 : t ≤ 1 := (div_le_one hm_pos).mpr hm_gt1.le
  have hyn := hbound (counterexampleCurve t) (counterexampleCurve_mem t)
  rw [sub_zero, sub_zero, norm_counterexampleX, Real.one_rpow] at hyn
  have hlow : 1 + r * t ^ α ≤ 1 + r * ‖counterexampleCurve t‖ ^ α := by
    have ht_pow : t ^ α ≤ ‖counterexampleCurve t‖ ^ α :=
      Real.rpow_le_rpow ht_pos.le (le_norm_counterexampleCurve t) hα_pos.le
    nlinarith
  have hup : ‖counterexampleX - counterexampleCurve t‖ ^ α ≤ 1 + 3 * t ^ 4 := by
    have hrewrite : ‖counterexampleX - counterexampleCurve t‖ ^ α =
        (‖counterexampleX - counterexampleCurve t‖ ^ 2) ^ (α / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hrewrite, norm_sub_counterexampleCurve_sq t]
    calc
      (1 + t ^ 4) ^ (α / 2) ≤ (1 + t ^ 4) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)
      _ = (1 + t ^ 4) ^ 2 := Real.rpow_two _
      _ = 1 + 2 * t ^ 4 + t ^ 8 := by ring
      _ ≤ 1 + 3 * t ^ 4 := by
        have ht8 : t ^ 8 ≤ t ^ 4 := by
          calc
            t ^ 8 = t ^ 4 * t ^ 4 := by ring
            _ ≤ t ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht_le1) (by positivity)
            _ = t ^ 4 := mul_one _
        linarith
  have hr_le : r ≤ 3 * t ^ δ := by
    have hmul : r * t ^ α ≤ 3 * (t ^ α * t ^ δ) := by
      have ht4 : t ^ 4 = t ^ α * t ^ δ := by
        rw [← Real.rpow_add ht_pos, show α + δ = (4 : ℕ) by dsimp [δ]; norm_num,
          Real.rpow_natCast]
      linarith
    have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
    nlinarith
  have hm_gt_r : (3 / r) ^ (1 / δ) < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have h3r_lt : 3 / r < (m : ℝ) ^ δ := by
    calc
      3 / r = ((3 / r) ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ < (m : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) hm_gt_r hδ_pos
  have hmδ_pos : 0 < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hm_pos δ
  have hr_gt : 3 * t ^ δ < r := by
    have htδ : t ^ δ = 1 / (m : ℝ) ^ δ := by
      dsimp [t]
      rw [Real.div_rpow zero_le_one hm_pos.le δ, Real.one_rpow]
    rw [htδ, show 3 * (1 / (m : ℝ) ^ δ) = 3 / (m : ℝ) ^ δ by ring]
    exact (div_lt_iff₀ hmδ_pos).mpr (by simpa [mul_comm] using (div_lt_iff₀ hr_pos).mp h3r_lt)
  linarith

/-- `0` is not a `2`-strongly unique best approximation to `counterexampleX` in
`counterexampleSubspace`, even though it is the unique best approximation. -/
theorem counterexample_not_two_stronglyUnique :
    ¬ NormedSpace.IsStronglyUniqueBestApprox 2
      (counterexampleSubspace : Set (Fin 4 → ℂ)) counterexampleX 0 :=
  counterexample_not_lt_four_stronglyUnique (by norm_num)

private def zeroPadFour {n : ℕ} (hn : 4 ≤ n) : (Fin 4 → ℂ) →ₗᵢ[ℂ] (Fin n → ℂ) where
  toFun w i := if h : i.1 < 4 then w ⟨i.1, h⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp
  norm_map' w := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i ↦ ?_
      dsimp; split_ifs with h
      · exact norm_le_pi_norm w ⟨i.1, h⟩
      · simp
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
      let i : Fin n := ⟨j.1, j.2.trans_le hn⟩
      have hi : (if h : i.1 < 4 then w ⟨i.1, h⟩ else 0) = w j := by simp [i, j.2]
      exact hi ▸ norm_le_pi_norm (fun k : Fin n ↦ if h : k.1 < 4 then w ⟨k.1, h⟩ else 0) i

/-- Zero-padded extension of the `ℓ_∞^4` counterexample to `ℓ_∞^n` (`Fin n → ℂ`) for every
`4 ≤ n`: there exist a `2`-dimensional subspace `Y` and `x ∉ Y` such that `0` is the unique best
approximation to `x` in `Y`, yet `0` fails `α`-strong uniqueness for every `α < 4` (and in
particular fails `2`-strong uniqueness). -/
theorem counterexample_fin_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ (Y : Submodule ℂ (Fin n → ℂ)) (x : Fin n → ℂ),
      Module.finrank ℂ Y = 2 ∧
      x ∉ Y ∧
      NormedSpace.metricProjSet (Y : Set (Fin n → ℂ)) x = {0} ∧
      ¬ NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set (Fin n → ℂ)) x 0 ∧
      ∀ α : ℝ, α < 4 → ¬ NormedSpace.IsStronglyUniqueBestApprox α (Y : Set (Fin n → ℂ)) x 0 := by
  let e := zeroPadFour hn
  let Y : Submodule ℂ (Fin n → ℂ) := counterexampleSubspace.map e.toLinearMap
  let x : Fin n → ℂ := e counterexampleX
  have hfinrank : Module.finrank ℂ Y = 2 := by
    rw [← (counterexampleSubspace.equivMapOfInjective e.toLinearMap e.injective).finrank_eq,
      finrank_counterexampleSubspace]
  have hx_notMem : x ∉ Y := by
    rintro ⟨y, hy, hyx⟩
    exact counterexampleX_notMem (e.injective hyx ▸ hy)
  have huniq : NormedSpace.metricProjSet (Y : Set (Fin n → ℂ)) x = {0} := by
    rw [metricProjSet_eq_singleton_zero_iff]
    rintro _ ⟨y, hy, rfl⟩ hy0
    have hy0' : y ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    have hstrict :=
      (metricProjSet_eq_singleton_zero_iff counterexampleSubspace counterexampleX).mp
        counterexample_uniqueBestApprox y hy hy0'
    simpa only [x, LinearIsometry.coe_toLinearMap, ← e.map_sub, e.norm_map] using hstrict
  have hnot_lt_four (α : ℝ) (hα : α < 4) :
      ¬ NormedSpace.IsStronglyUniqueBestApprox α (Y : Set (Fin n → ℂ)) x 0 := by
    intro hstrong
    apply counterexample_not_lt_four_stronglyUnique hα
    rw [NormedSpace.isStronglyUniqueBestApprox_iff] at hstrong ⊢
    obtain ⟨hα1, -, r, hr, hbound⟩ := hstrong
    refine ⟨hα1, counterexampleSubspace.zero_mem, r, hr, fun y hy ↦ ?_⟩
    have hyY : e y ∈ (Y : Set (Fin n → ℂ)) := ⟨y, hy, rfl⟩
    simpa only [x, sub_zero, ← e.map_sub, e.norm_map] using hbound (e y) hyY
  exact ⟨Y, x, hfinrank, hx_notMem, huniq, hnot_lt_four 2 (by norm_num), hnot_lt_four⟩

end

end Papers.arxiv_2504_03542
