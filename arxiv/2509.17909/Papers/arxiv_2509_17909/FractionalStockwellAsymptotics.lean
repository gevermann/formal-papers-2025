module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwellEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Abelian Asymptotics for the Distributional Fractional Stockwell Transform

This module formalizes the Banach–Steinhaus prerequisites and Abelian asymptotics in Section 3.2
of Snježana Maksimović, *Asymptotic results for the distributional fractional Stockwell and
fractional wavelet transforms* (`arXiv:2509.17909v1`) under standard Lean axioms (Theorem 3.2
`\label{te1}` and the `+∞` Remark at lines 326–328 live in
`Papers.arxiv_2509_17909.FractionalStockwellTauberian`):

1. **Lizorkin and chirp-Lizorkin Fréchet Banach–Steinhaus**: closedness and Fréchet structure of
   `SchwartzMap.lizorkinSubmodule ℝ` and `chirpLizorkinSubmodule α` (`isClosed_lizorkinSubmodule`,
   `isClosed_chirpLizorkinSubmodule`, `isFrechetSpace_lizorkinSubmodule`,
   `isFrechetSpace_chirpLizorkinSubmodule`), yielding Banach–Steinhaus limit functionals
   (`lizorkinDistributionOfTendsto`, `chirpLizorkinDistributionOfTendsto`) and uniform local
   seminorm bounds (`exists_pos_finset_seminorm_bound_of_lizorkin_tendsto_zero`).
2. **Exact algebraic intertwining**: `frstDist_dilate_eq_stockwellDist`,
   `frstDist_dilate_div_csc_eq_stockwellDist`, `frstDist_dilateSq_eq_stockwellDist`, and
   `frstDist_dilateSq_eq_stockwellDist_of_sin_ne_zero` (for `sin α ≠ 0`) with exact
   `(1 - i c₁)^{1/2} = frftConst α * √(2π)` branch/sign handling.
3. **`𝓢(𝕐)` dominated convergence and `HasYKernelConvergence`**:
   `abelian_stockwell_kernel_family`, `schwartzY_poly_weight_integrable`, and
   `tendsto_schwartzY_integral_of_abelian` yield the joint four-part `HasYKernelConvergence`
   criterion `abelian_stockwell_kernel_convergence` (pointwise, compact-uniform, polynomial
   `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s` bound, and weak `𝓢'(𝕐)` convergence).
4. **Repaired `\eqref{rez1}` and Theorem 3.1**: four-part
   `HasYKernelConvergence` Abelian asymptotics on `𝓢'(ℝ, ℂ)` with the missing modulation
   (`frstDist_hasQuasiasymptoticAtZero_limit`, `frstDist_hasQuasiasymptoticAtZero_limit_unit`,
   `frstDist_hasQuasiasymptoticAtZero_limit_of_sin_ne_zero`,
   `frstDist_hasQuasiasymptoticAtZero_limit_pi_div_two`, `frst_dilateSq_abelian_atZero`,
   `frst_dilateSq_abelian_atZero_of_sin_ne_zero`, `frst_dilateSq_abelian_atZero_pi_div_two`),
   since `erratum_lizorkin_frst_diverges` refutes well-definedness on `𝓢₀'(ℝ)`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 3.2 (`\eqref{rez1}` and Theorem 3.1 `\label{teab1}`, lines 231–272).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Closed Fréchet Banach–Steinhaus on `lizorkinSubmodule` and `chirpLizorkinSubmodule` -/

/-- `SchwartzMap.lizorkinSubmodule ℝ` is closed in `𝓢(ℝ, ℂ)`. -/
theorem isClosed_lizorkinSubmodule :
    IsClosed (SchwartzMap.lizorkinSubmodule ℝ : Set 𝓢(ℝ, ℂ)) :=
  SchwartzMap.isClosed_lizorkinSubmodule

/-- For every `α : ℝ`, `chirpLizorkinSubmodule α` is closed in `𝓢(ℝ, ℂ)`. -/
theorem isClosed_chirpLizorkinSubmodule (α : ℝ) :
    IsClosed (chirpLizorkinSubmodule α : Set 𝓢(ℝ, ℂ)) := by
  have hpre : (chirpLizorkinSubmodule α : Set 𝓢(ℝ, ℂ)) =
      (chirpCLM (frftCot α)) ⁻¹' (SchwartzMap.lizorkinSubmodule ℝ : Set 𝓢(ℝ, ℂ)) := by
    ext φ
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_chirpLizorkinSubmodule_iff]
  rw [hpre]
  exact isClosed_lizorkinSubmodule.preimage (chirpCLM (frftCot α)).continuous

/-- `SchwartzMap.lizorkinSubmodule ℝ` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_lizorkinSubmodule :
    IsFrechetSpace ℂ (SchwartzMap.lizorkinSubmodule ℝ) :=
  SchwartzMap.isFrechetSpace.submodule_of_isClosed isClosed_lizorkinSubmodule

/-- For every `α : ℝ`, `chirpLizorkinSubmodule α` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_chirpLizorkinSubmodule (α : ℝ) :
    IsFrechetSpace ℂ (chirpLizorkinSubmodule α) :=
  SchwartzMap.isFrechetSpace.submodule_of_isClosed (isClosed_chirpLizorkinSubmodule α)

private lemma withSeminorms_submodule (S : Submodule ℂ 𝓢(ℝ, ℂ)) :
    WithSeminorms
      (fun m : ℕ × ℕ ↦ (schwartzSeminormFamily ℂ ℝ ℂ m).comp S.subtype) :=
  Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ ℝ ℂ)
    (f := S.subtype) .subtypeVal

private theorem continuousLinearMapOfTendsto_of_isClosed {S : Submodule ℂ 𝓢(ℝ, ℂ)}
    (hS : IsClosed (S : Set 𝓢(ℝ, ℂ))) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] (T : ι → S →L[ℂ] ℂ) {u : S → ℂ}
    (htend : ∀ φ : S, Tendsto (fun i ↦ T i φ) l (𝓝 (u φ))) :
    ∃ U : S →L[ℂ] ℂ, ∀ φ : S, U φ = u φ := by
  have _ : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  have hF : IsFrechetSpace ℂ S := SchwartzMap.isFrechetSpace.submodule_of_isClosed hS
  have _ : BarrelledSpace ℂ S := hF.barrelledSpace
  refine ⟨continuousLinearMapOfTendsto T (tendsto_pi_nhds.mpr htend), fun _ ↦ rfl⟩

private theorem exists_finset_seminorm_bound_of_submodule_pointwise_bounded
    {S : Submodule ℂ 𝓢(ℝ, ℂ)} (hS : IsClosed (S : Set 𝓢(ℝ, ℂ))) {ι : Type*}
    {A : Set ι} {T : ι → S →L[ℂ] ℂ}
    (hbdd : ∀ φ : S, ∃ M : ℝ, ∀ i ∈ A, ‖T i φ‖ ≤ M) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ i ∈ A, ∀ φ : S,
      ‖T i φ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ)) := by
  have _ : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  have hF : IsFrechetSpace ℂ S := SchwartzMap.isFrechetSpace.submodule_of_isClosed hS
  have _ : BarrelledSpace ℂ S := hF.barrelledSpace
  let F : A → S →L[ℂ] ℂ := fun j ↦ T j.1
  have hpoint : ∀ (_ : Unit) (φ : S),
      BddAbove (range fun j : A ↦ normSeminorm ℂ ℂ (F j φ)) := by
    intro _ φ
    obtain ⟨M, hM⟩ := hbdd φ
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j.1 j.2⟩
  have hequi : UniformEquicontinuous ((↑) ∘ F) :=
    (norm_withSeminorms ℂ ℂ).banach_steinhaus hpoint
  have hequi_lin : UniformEquicontinuous ((↑) ∘ (ContinuousLinearMap.toLinearMap ∘ F)) := hequi
  rw [(norm_withSeminorms ℂ ℂ).uniformEquicontinuous_iff_exists_continuous_seminorm
    (ContinuousLinearMap.toLinearMap ∘ F)] at hequi_lin
  obtain ⟨p, hp_cont, hp_le⟩ := hequi_lin ()
  obtain ⟨I, C, _, hIC⟩ := Seminorm.bound_of_continuous (withSeminorms_submodule S) p hp_cont
  refine ⟨I, C, fun i hi φ ↦ (hp_le ⟨i, hi⟩ φ).trans ((hIC φ).trans_eq ?_)⟩
  change (C : ℝ) * (I.sup fun m ↦ (schwartzSeminormFamily ℂ ℝ ℂ m).comp S.subtype) φ = _
  congr 1
  simp only [Seminorm.finset_sup_apply, Seminorm.comp_apply, Submodule.coe_subtype]

private theorem exists_pos_finset_seminorm_bound_of_submodule_tendsto_zero
    {S : Submodule ℂ 𝓢(ℝ, ℂ)} (hS : IsClosed (S : Set 𝓢(ℝ, ℂ))) {T : ℝ → S →L[ℂ] ℂ}
    (htend : ∀ φ : S, ∃ z : ℂ, Tendsto (fun ε ↦ T ε φ) (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ φ : S,
        ‖T ε φ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ)) := by
  have hF : IsFrechetSpace ℂ S := SchwartzMap.isFrechetSpace.submodule_of_isClosed hS
  have _ : BaireSpace S := hF.baireSpace
  let A : ℕ × ℕ → Set S := fun nm ↦
    {φ : S | ∀ ε ∈ Ioo (0 : ℝ) (1 / ((nm.1 : ℝ) + 2)), ‖T ε φ‖ ≤ nm.2 + 1}
  have hclosed : ∀ nm : ℕ × ℕ, IsClosed (A nm) := fun nm ↦ by
    have heq : A nm = ⋂ ε : Ioo (0 : ℝ) (1 / ((nm.1 : ℝ) + 2)),
        {φ : S | ‖T ε.1 φ‖ ≤ (nm.2 : ℝ) + 1} := by
      ext φ; simp [A]
    rw [heq]
    exact isClosed_iInter fun ε ↦
      isClosed_le (continuous_norm.comp (T ε.1).continuous) continuous_const
  have hcover : (⋃ nm : ℕ × ℕ, A nm) = univ := by
    refine eq_univ_of_forall fun φ ↦ ?_
    obtain ⟨z, hz⟩ := htend φ
    have hball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (T ε φ) z < 1 :=
      Metric.tendsto_nhds.mp hz 1 one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ_pos, hδ⟩ := hball
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨M, hM⟩ := exists_nat_ge (‖z‖ + 1)
    refine mem_iUnion.mpr ⟨(N, M), fun ε hε ↦ ?_⟩
    have hε_lt_δ : ε < δ := by
      have hN2 : 1 / δ < (N : ℝ) + 2 := by linarith
      have h1 : 1 / ((N : ℝ) + 2) < δ := (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hδ_pos).mp hN2 |>.trans_eq (mul_comm _ _))
      exact hε.2.trans h1
    have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos hε.1] using hε_lt_δ
    have hlt1 : ‖T ε φ - z‖ < 1 := by simpa [dist_eq_norm] using hδ hdist hε.1
    calc ‖T ε φ‖ = ‖(T ε φ - z) + z‖ := by abel_nf
      _ ≤ ‖T ε φ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ := by linarith
      _ ≤ (M : ℝ) + 1 := by linarith
  obtain ⟨⟨N, M⟩, φ₀, hφ₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let ε₀ : ℝ := 1 / ((N : ℝ) + 2)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt : ε₀ < 1 := by
    dsimp [ε₀]; rw [div_lt_one (by positivity)]; linarith
  have hnhds : A (N, M) ∈ 𝓝 φ₀ := mem_interior_iff_mem_nhds.mp hφ₀
  have hφ₀_mem : φ₀ ∈ A (N, M) := interior_subset hφ₀
  rw [← map_add_left_nhds_zero] at hnhds
  have hpre : (fun y : S ↦ φ₀ + y) ⁻¹' A (N, M) ∈ 𝓝 (0 : S) := Filter.mem_map.mp hnhds
  let pS : SeminormFamily ℂ S (ℕ × ℕ) :=
    fun m ↦ (schwartzSeminormFamily ℂ ℝ ℂ m).comp S.subtype
  have hbasis := (withSeminorms_submodule S).mem_nhds_iff 0
    ((fun y : S ↦ φ₀ + y) ⁻¹' A (N, M))
  obtain ⟨I, r, hr_pos, hr_sub⟩ := hbasis.mp hpre
  have hpoint_bdd : ∀ φ : S, ∃ B : ℝ, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖T ε φ‖ ≤ B := by
    intro φ
    let s := (I.sup pS) φ
    let R : ℝ := s + 1
    have hR_pos : 0 < R := by linarith [apply_nonneg (I.sup pS) φ]
    let c : ℝ := r / (2 * R)
    have hc_pos : 0 < c := by positivity
    have hc_mem : (c : ℂ) • φ ∈ (I.sup pS).ball 0 r := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      dsimp [c, R]
      have hs_nonneg : 0 ≤ s := apply_nonneg _ _
      calc r / (2 * (s + 1)) * s ≤ r / (2 * (s + 1)) * (s + 1) := by gcongr; linarith
        _ = r / 2 := by field_simp
        _ < r := by linarith
    have hshift_mem : φ₀ + (c : ℂ) • φ ∈ A (N, M) := hr_sub hc_mem
    refine ⟨(2 * ((M : ℝ) + 1)) / c, fun ε hε ↦ ?_⟩
    have h1 : ‖T ε (φ₀ + (c : ℂ) • φ)‖ ≤ (M : ℝ) + 1 := hshift_mem ε hε
    have h2 : ‖T ε φ₀‖ ≤ (M : ℝ) + 1 := hφ₀_mem ε hε
    have h3 : c * ‖T ε φ‖ ≤ 2 * ((M : ℝ) + 1) := by
      calc c * ‖T ε φ‖ = ‖(c : ℂ) * T ε φ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        _ = ‖T ε (φ₀ + (c : ℂ) • φ) - T ε φ₀‖ := by
            rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left]
        _ ≤ ‖T ε (φ₀ + (c : ℂ) • φ)‖ + ‖T ε φ₀‖ := norm_sub_le _ _
        _ ≤ 2 * ((M : ℝ) + 1) := by linarith
    exact (le_div_iff₀' hc_pos).mpr h3
  obtain ⟨J, C, hJC⟩ := exists_finset_seminorm_bound_of_submodule_pointwise_bounded hS hpoint_bdd
  exact ⟨ε₀, hε₀_pos, hε₀_lt, J, C, hJC⟩

/-- **Banach–Steinhaus limit theorem on `𝓢₀'(ℝ)`**: any pointwise convergent family in
`TemperedDistribution.LizorkinDistribution ℝ ℂ` along a countably generated nontrivial filter
defines a continuous linear functional in `TemperedDistribution.LizorkinDistribution ℝ ℂ`. -/
theorem lizorkinDistributionOfTendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot]
    (T : ι → TemperedDistribution.LizorkinDistribution ℝ ℂ)
    {u : SchwartzMap.lizorkinSubmodule ℝ → ℂ}
    (htend : ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, Tendsto (fun i ↦ T i φ) l (𝓝 (u φ))) :
    ∃ U : TemperedDistribution.LizorkinDistribution ℝ ℂ,
      ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, U φ = u φ :=
  continuousLinearMapOfTendsto_of_isClosed isClosed_lizorkinSubmodule T htend

/-- **Banach–Steinhaus limit theorem on `𝓢'_{0,α}(ℝ)`**: any pointwise convergent family in
`ChirpLizorkinDual α` along a countably generated nontrivial filter defines a continuous linear
functional in `ChirpLizorkinDual α`. -/
theorem chirpLizorkinDistributionOfTendsto (α : ℝ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] (T : ι → ChirpLizorkinDual α)
    {u : chirpLizorkinSubmodule α → ℂ}
    (htend : ∀ φ : chirpLizorkinSubmodule α, Tendsto (fun i ↦ T i φ) l (𝓝 (u φ))) :
    ∃ U : ChirpLizorkinDual α, ∀ φ : chirpLizorkinSubmodule α, U φ = u φ :=
  continuousLinearMapOfTendsto_of_isClosed (isClosed_chirpLizorkinSubmodule α) T htend

/-- **Baire–Banach–Steinhaus local equicontinuity near `0⁺` on `𝓢₀(ℝ)`**: if `T ε φ` converges as
`ε → 0⁺` for every `φ ∈ SchwartzMap.lizorkinSubmodule ℝ`, then there exist `ε₀ ∈ (0, 1)` and a
finite supremum of Schwartz seminorms uniformly bounding `T ε` for all `ε ∈ (0, ε₀)`. -/
theorem exists_pos_finset_seminorm_bound_of_lizorkin_tendsto_zero
    {T : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (htend : ∀ φ : SchwartzMap.lizorkinSubmodule ℝ,
      ∃ z : ℂ, Tendsto (fun ε ↦ T ε φ) (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ φ : SchwartzMap.lizorkinSubmodule ℝ,
        ‖T ε φ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ)) :=
  exists_pos_finset_seminorm_bound_of_submodule_tendsto_zero isClosed_lizorkinSubmodule htend

/-- **Baire–Banach–Steinhaus local equicontinuity near `0⁺` on `𝓢_{0,α}(ℝ)`**. -/
theorem exists_pos_finset_seminorm_bound_of_chirpLizorkin_tendsto_zero (α : ℝ)
    {T : ℝ → ChirpLizorkinDual α}
    (htend : ∀ φ : chirpLizorkinSubmodule α,
      ∃ z : ℂ, Tendsto (fun ε ↦ T ε φ) (𝓝[>] (0 : ℝ)) (𝓝 z)) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ φ : chirpLizorkinSubmodule α,
        ‖T ε φ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ)) :=
  exists_pos_finset_seminorm_bound_of_submodule_tendsto_zero
    (isClosed_chirpLizorkinSubmodule α) htend

/-! ### 2. Exact algebraic intertwining for FRST scaling -/

private lemma frstDist_dilate_stockwell_core {α : ℝ} (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x ξ c₂ s r a : ℝ) (hs : 0 < s) (hr : r ≠ 0) (hc₂ : c₂ ≠ 0)
    (ha : a = ξ / c₂ - frftCsc α * ((ξ / c₂) / (s * r)) * r) :
    let ξ₁ : ℝ := (ξ / c₂) / (s * r)
    Complex.exp (-Complex.I * ((frftCot α * ξ₁ ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM s hs.ne' g) f (r * c₂ * x) ξ₁ =
      ((s⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g
          (distModulate a
            (distDilate r hr (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
          (x * c₂) (ξ / c₂) := by
  intro ξ₁
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  rw [← frftConst_mul_sqrt_two_pi α, frstDist_def, stockwellDist_def, distModulate_apply,
    distDilate_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    ← smul_eq_mul (Complex.exp _), ← map_smul,
    ← smul_eq_mul (((|r| : ℝ)⁻¹ : ℝ) : ℂ), ← map_smul,
    ← smul_eq_mul (((s⁻¹ : ℝ) : ℂ) * _), ← map_smul, smul_smul]
  congr 1; ext t
  simp only [smul_apply, smul_eq_mul, frstTestSchwartz_apply, frstKernel_def, frftKernel_def,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpFun (frftCot α)),
    dilateCLM_apply, dilateFun_apply, modulateCLM_apply, modulateFun_apply,
    stockwellTestSchwartz_apply, chirpFun_apply]
  have harg : (ξ / c₂) * (r⁻¹ * t - x * c₂) = s * (ξ₁ * (t - r * c₂ * x)) := by
    dsimp [ξ₁]; field_simp [hs.ne', hr, hc₂]
  have habs : |ξ₁| = s⁻¹ * (|r|⁻¹ * |ξ / c₂|) := by
    dsimp [ξ₁]; rw [abs_div, abs_mul, abs_of_pos hs]; ring
  have hexp1 : Complex.exp (-Complex.I * ((frftCot α * ξ₁ ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        (((t ^ 2 + ξ₁ ^ 2 : ℝ) / 2 * frftCot α - t * ξ₁ * frftCsc α : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
        (Complex.exp (Complex.I * (a : ℂ) * ((r⁻¹ * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ξ / c₂ : ℝ) : ℂ) * ((r⁻¹ * t : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [ha]; dsimp [ξ₁]; push_cast; field_simp [hs.ne', hr, hc₂]; ring
  rw [harg, habs, Complex.ofReal_mul, Complex.ofReal_mul]
  calc Complex.exp (-Complex.I * ((frftCot α * ξ₁ ^ 2 / 2 : ℝ) : ℂ)) *
        (((s⁻¹ : ℝ) : ℂ) * (((|r|⁻¹ : ℝ) : ℂ) * ((|ξ / c₂| : ℝ) : ℂ)) *
          star (g (s * (ξ₁ * (t - r * c₂ * x)))) *
          (frftConst α * Complex.exp (Complex.I *
            (((t ^ 2 + ξ₁ ^ 2 : ℝ) / 2 * frftCot α - t * ξ₁ * frftCsc α : ℝ) : ℂ))))
      = ((s⁻¹ : ℝ) : ℂ) * (frftConst α * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)) * (((|r|⁻¹ : ℝ) : ℂ) *
          (((|ξ / c₂| : ℝ) : ℂ) * star (g (s * (ξ₁ * (t - r * c₂ * x)))) *
          (Complex.exp (-Complex.I * ((frftCot α * ξ₁ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((t ^ 2 + ξ₁ ^ 2 : ℝ) / 2 * frftCot α -
              t * ξ₁ * frftCsc α : ℝ) : ℂ))))) := by
        rw [mul_inv_cancel₀ hs_ne, mul_one]; ring
    _ = _ := by rw [hexp1]; ring

/-- Exact algebraic identity linking `frstDist α g f (ε * x) (ξ / ε)` (`sin α ≠ 0`, `ξ ≠ 0`,
`ε > 0`) to `stockwellDist g` applied to `distModulate (ξ * (1 - frftCsc α))` of the
chirp-modulated dilation `distDilate ε _ (smulLeftCLM ℂ (chirpFun (frftCot α)) f)` at `(x, ξ)`. -/
theorem frstDist_dilate_eq_stockwellDist {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε * x) (ξ / ε) =
      (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g
          (distModulate (ξ * (1 - frftCsc α))
            (distDilate ε hε.ne'
              (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
          x ξ := by
  have h := frstDist_dilate_stockwell_core hsin g f x ξ 1 1 ε (ξ * (1 - frftCsc α))
    one_pos hε.ne' one_ne_zero (by rw [div_one, one_mul, mul_assoc, div_mul_cancel₀ _ hε.ne']; ring)
  have hdil : dilateCLM (1 : ℝ) one_ne_zero g = g := by ext t; simp
  have harg1 : (ξ / 1) / (1 * ε) = ξ / ε := by ring
  dsimp only at h
  rw [harg1] at h
  simpa [hdil] using h

/-- Exact algebraic identity linking `frstDist α g f (ε * x) (ξ / ε)` (`sin α ≠ 0`, `ξ ≠ 0`,
`ε > 0`) to `distDilate (ε / frftCsc α)` and `distModulate (ξ * ((frftCsc α)⁻¹ - 1))` at
`(x * frftCsc α, ξ / frftCsc α)`. Note `frftConst α * √(2π) = (1 - i cot α)^{1/2}` holds for all
`sin α ≠ 0`, while the sign of `frftCsc α` governs the orientation of `distDilate (ε / c₂)`. -/
theorem frstDist_dilate_div_csc_eq_stockwellDist {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε * x) (ξ / ε) =
      (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g
          (distModulate (ξ * ((frftCsc α)⁻¹ - 1))
            (distDilate (ε / frftCsc α) (div_ne_zero hε.ne' (frftCsc_ne_zero hsin))
              (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
          (x * frftCsc α) (ξ / frftCsc α) := by
  have hc₂ : frftCsc α ≠ 0 := frftCsc_ne_zero hsin
  have hr : ε / frftCsc α ≠ 0 := div_ne_zero hε.ne' hc₂
  have h := frstDist_dilate_stockwell_core hsin g f x ξ (frftCsc α) 1 (ε / frftCsc α)
    (ξ * ((frftCsc α)⁻¹ - 1)) one_pos hr hc₂ (by field_simp [hc₂, hε.ne'])
  have hdil : dilateCLM (1 : ℝ) one_ne_zero g = g := by ext t; simp
  have harg1 : (ξ / frftCsc α) / (1 * (ε / frftCsc α)) = ξ / ε := by field_simp [hc₂, hε.ne']
  have harg2 : (ε / frftCsc α) * frftCsc α * x = ε * x := by field_simp [hc₂]
  dsimp only at h
  rw [harg1, harg2] at h
  simpa [hdil] using h

/-- Exact identity for Theorem 3.1: expresses `frstDist` with dilated window
`g_{1/ε²}` at `(ε * x, ε * ξ)` in terms of `distDilate (ε / frftCsc α)` and `stockwellDist`. -/
theorem frstDist_dilateSq_eq_stockwellDist {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f
          (ε * x) (ε * ξ) =
      ((ε ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g
          (distModulate (ξ * ((frftCsc α)⁻¹ - ε ^ 2))
            (distDilate (ε / frftCsc α) (div_ne_zero hε.ne' (frftCsc_ne_zero hsin))
              (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
          (x * frftCsc α) (ξ / frftCsc α) := by
  have hc₂ : frftCsc α ≠ 0 := frftCsc_ne_zero hsin
  have hs : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (pow_pos hε 2)
  have hr : ε / frftCsc α ≠ 0 := div_ne_zero hε.ne' hc₂
  have h := frstDist_dilate_stockwell_core hsin g f x ξ (frftCsc α) (ε ^ 2)⁻¹ (ε / frftCsc α)
    (ξ * ((frftCsc α)⁻¹ - ε ^ 2)) hs hr hc₂ (by field_simp [hc₂, hε.ne'])
  have harg1 : (ξ / frftCsc α) / ((ε ^ 2)⁻¹ * (ε / frftCsc α)) = ε * ξ := by
    field_simp [hc₂, hε.ne']
  have harg2 : (ε / frftCsc α) * frftCsc α * x = ε * x := by field_simp [hc₂]
  dsimp only at h
  rw [harg1, harg2] at h
  simpa [inv_inv] using h

/-- Full-range (`sin α ≠ 0`) exact identity for
`frstDist α (dilateCLM (ε^2)⁻¹ _ g) f (ε * x) (ε * ξ)` in terms of `distDilate ε` and
`stockwellDist g` at `(x, ξ)`. -/
theorem frstDist_dilateSq_eq_stockwellDist_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f
          (ε * x) (ε * ξ) =
      ((ε ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
        stockwellDist g
          (distModulate (ξ * (1 - frftCsc α * ε ^ 2))
            (distDilate ε hε.ne'
              (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)))
          x ξ := by
  have hs : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (pow_pos hε 2)
  have h := frstDist_dilate_stockwell_core hsin g f x ξ 1 (ε ^ 2)⁻¹ ε
    (ξ * (1 - frftCsc α * ε ^ 2)) hs hε.ne' one_ne_zero (by field_simp [hε.ne'])
  have harg1 : (ξ / 1) / ((ε ^ 2)⁻¹ * ε) = ε * ξ := by field_simp [hε.ne']
  dsimp only at h
  rw [harg1] at h
  simpa [inv_inv] using h

/-! ### 3. Equicontinuous kernel convergence on `ySpace` -/

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one θ
  rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs] at h
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
      = 2 * |Real.sin (θ / 2)| := h
    _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |θ| := by rw [abs_div, Nat.abs_ofNat]; ring

private theorem seminorm_modulateCLM_sub_le (k n : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1)
    (ψ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k n (modulateCLM δ ψ - ψ) ≤
      (2 ^ (k + 1 + n) : ℝ) * |δ| *
        ((Finset.Iic (k + 1, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) := by
  refine SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity) fun t ↦ ?_
  have hfun : (⇑(modulateCLM δ ψ - ψ) : ℝ → ℂ) =
      (fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) - 1) * (ψ : ℝ → ℂ) := by
    ext s; simp [modulateCLM_apply, modulateFun_apply]; ring
  have hw_smooth : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) - 1) :=
    (hasTemperateGrowth_modulate δ).1.sub contDiff_const
  rw [hfun, iteratedDeriv_mul (hw_smooth.contDiffAt.of_le (by simp)) ((ψ.smooth n).contDiffAt)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hj_bd : ∀ j : ℕ, ∀ s : ℝ,
      ‖iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) - 1) s‖ ≤
        |δ| * (1 + |s|) := by
    intro j s
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      have hexp : Complex.I * (δ : ℂ) * (s : ℂ) = Complex.I * ((δ * s : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]
      refine (norm_cexp_I_mul_sub_one_le _).trans ?_
      rw [abs_mul]; gcongr; linarith [abs_nonneg s]
    | succ m =>
      have hderiv : ∀ r : ℕ, ∀ u : ℝ,
          iteratedDeriv r (fun v : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (v : ℂ))) u =
            (Complex.I * (δ : ℂ)) ^ r * Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) := by
        intro r; induction r with
        | zero => intro u; simp
        | succ r ihr =>
          intro u; rw [iteratedDeriv_succ, funext ihr]
          have hr1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := by
            simpa using (hasDerivAt_id (u : ℂ)).comp_ofReal
          have hd := ((hr1.const_mul (Complex.I * (δ : ℂ))).cexp).const_mul
            ((Complex.I * (δ : ℂ)) ^ r)
          rw [hd.deriv, pow_succ]; ring
      have hsub : iteratedDeriv (m + 1)
          (fun v : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (v : ℂ)) - 1) s =
          iteratedDeriv (m + 1)
            (fun v : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (v : ℂ))) s := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1; ext u; exact deriv_sub_const (1 : ℂ)
      rw [hsub, hderiv (m + 1) s, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (δ : ℂ) * (s : ℂ) = Complex.I * ((δ * s : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one, pow_succ']
      calc |δ| * |δ| ^ m ≤ |δ| * 1 ^ m := by gcongr
        _ = |δ| * 1 := by simp
        _ ≤ |δ| * (1 + |s|) := by gcongr; linarith [abs_nonneg s]
  let Sψ : ℝ := (Finset.Iic (k + 1, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
  have hSψ : 0 ≤ Sψ := apply_nonneg _ _
  have hterm : ∀ j ∈ Finset.range (n + 1),
      |t| ^ k * ‖((n.choose j : ℕ) : ℂ) *
        iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) - 1) t *
        iteratedDeriv (n - j) ψ t‖ ≤
        (n.choose j : ℝ) * (2 ^ (k + 1) : ℝ) * |δ| * Sψ := by
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hψ_bd : (1 + |t|) ^ (k + 1) * ‖iteratedDeriv (n - j) ψ t‖ ≤
        (2 ^ (k + 1) : ℝ) * Sψ := by
      have h0 := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + 1, n))
        (k := k + 1) (n := n - j) le_rfl (Nat.sub_le n j) t
      have hsup_eq : ((Finset.Iic (k + 1, n)).sup fun m ↦
          SchwartzMap.seminorm ℂ m.1 m.2) ψ = Sψ :=
        congrArg (fun S : Seminorm ℂ 𝓢(ℝ, ℂ) ↦ S ψ) (Finset.sup_congr rfl fun m _ ↦
          (SchwartzMap.schwartzSeminormFamily_apply ℂ ℝ ℂ m.1 m.2).symm)
      rw [hsup_eq] at h0
      simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h0
    have htk : |t| ^ k ≤ (1 + |t|) ^ k := pow_le_pow_left₀ (abs_nonneg t) (by linarith) k
    have h1 := hj_bd j t
    calc |t| ^ k * ((n.choose j : ℝ) *
          ‖iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) - 1) t‖ *
          ‖iteratedDeriv (n - j) ψ t‖)
        ≤ (1 + |t|) ^ k * ((n.choose j : ℝ) * (|δ| * (1 + |t|)) *
            ‖iteratedDeriv (n - j) ψ t‖) := by gcongr
      _ = (n.choose j : ℝ) * |δ| *
            ((1 + |t|) ^ (k + 1) * ‖iteratedDeriv (n - j) ψ t‖) := by rw [pow_succ]; ring
      _ ≤ (n.choose j : ℝ) * |δ| * ((2 ^ (k + 1) : ℝ) * Sψ) := by gcongr
      _ = (n.choose j : ℝ) * (2 ^ (k + 1) : ℝ) * |δ| * Sψ := by ring
  calc ∑ j ∈ Finset.range (n + 1), |t| ^ k * ‖((n.choose j : ℕ) : ℂ) *
          iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ)) - 1) t *
          iteratedDeriv (n - j) ψ t‖
      ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (2 ^ (k + 1) : ℝ) * |δ| * Sψ :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * (2 ^ (k + 1) : ℝ) * |δ| * Sψ := by
        simp_rw [← Finset.sum_mul]
    _ = (2 ^ (k + 1 + n) : ℝ) * |δ| * Sψ := by
        have hsum : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = (2 ^ n : ℝ) := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum, pow_add]; ring

/-- Shared equicontinuous convergence, compact-uniform convergence, and uniform polynomial `(x, ξ)`
growth bound for `T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)))`
whenever `T t → u₀` pointwise on `𝓢(ℝ, ℂ)` along a filter `l` and `a t → a₀`. -/
theorem abelian_stockwell_kernel_family
    {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (g : 𝓢(ℝ, ℂ)) {T : ℝ → 𝓢'(ℝ, ℂ)} {u₀ : 𝓢'(ℝ, ℂ)}
    {l : Filter ℝ}
    (hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun t ↦ T t ψ) l (𝓝 (u₀ ψ)))
    (hT_equi : ∃ S ∈ l, ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ t ∈ S, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T t ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ)
    {a : ℝ → ℝ} {a₀ : ℝ} (ha_lim : Tendsto a l (𝓝 a₀)) :
    (∀ x ξ : ℝ, ξ ≠ 0 →
      Tendsto
        (fun t ↦ T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂))))
        l
        (𝓝 (u₀ (modulateCLM (ξ * a₀) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)))))) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace →
      TendstoUniformlyOn
        (fun t (p : ℝ × ℝ) ↦
          T t (modulateCLM (p.2 * a t) (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂))))
        (fun p : ℝ × ℝ ↦
          u₀ (modulateCLM (p.2 * a₀) (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂))))
        l K) ∧
    (∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 →
        ‖T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)))‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) := by
  obtain ⟨S₀, hS₀_mem, I, C₀, hIC₀⟩ := hT_equi
  let pI : Seminorm ℂ 𝓢(ℝ, ℂ) := I.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  obtain ⟨Iu, Cu, hICu⟩ := exists_finset_seminorm_bound u₀
  let J : Finset (ℕ × ℕ) := I ∪ Iu
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := J.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  have hq_cont : Continuous ⇑q :=
    (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm J
  let B : ℝ := (C₀ : ℝ) + (Cu : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hT_q : ∀ t ∈ S₀, ∀ ψ : 𝓢(ℝ, ℂ), ‖T t ψ‖ ≤ B * q ψ := fun t ht ψ ↦ by
    have hIq : pI ψ ≤ q ψ := Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) ψ
    have h1 := hIC₀ t ht ψ
    calc ‖T t ψ‖ ≤ (C₀ : ℝ) * pI ψ := h1
      _ ≤ (C₀ : ℝ) * q ψ := mul_le_mul_of_nonneg_left hIq C₀.coe_nonneg
      _ ≤ B * q ψ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [Cu.coe_nonneg]) (apply_nonneg _ _)
  have hu_q : ∀ ψ : 𝓢(ℝ, ℂ), ‖u₀ ψ‖ ≤ B * q ψ := fun ψ ↦ by
    have hIq : (Iu.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ ≤ q ψ :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) ψ
    calc ‖u₀ ψ‖ ≤ (Cu : ℝ) * (Iu.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := hICu ψ
      _ ≤ (Cu : ℝ) * q ψ := mul_le_mul_of_nonneg_left hIq Cu.coe_nonneg
      _ ≤ B * q ψ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [C₀.coe_nonneg]) (apply_nonneg _ _)
  have hstock_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂)) ySpace := by
    have hc_mul : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 * c₂, p.2 / c₂)) ySpace :=
      ((continuous_fst.mul continuous_const).prodMk (continuous_snd.div_const c₂)).continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 * c₂, p.2 / c₂)) ySpace ySpace := fun p hp ↦ by
      rw [mem_ySpace_iff] at hp ⊢; exact div_ne_zero hp hc₂
    exact (continuousOn_stockwellTestSchwartz g).comp hc_mul hmaps
  let ψMap : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    modulateCLM (p.2 * a₀) (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂))
  have hψMap_cont : ContinuousOn ψMap ySpace :=
    continuous_modulateCLM_prod.comp_continuousOn
      ((continuous_snd.mul continuous_const).continuousOn.prodMk hstock_cont)
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {q : ℝ × ℝ | q.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  let kJ : ℕ := J.sup Prod.fst
  let nJ : ℕ := J.sup Prod.snd
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Pointwise convergence
    intro x ξ _hξ
    have hφ_lim : Tendsto
        (fun t ↦ modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂))) l
        (𝓝 (ψMap (x, ξ))) := by
      have hc1 : Tendsto (fun t ↦ (ξ * a t, stockwellTestSchwartz g (x * c₂) (ξ / c₂))) l
          (𝓝 (ξ * a₀, stockwellTestSchwartz g (x * c₂) (ξ / c₂))) :=
        (tendsto_const_nhds.mul ha_lim).prodMk_nhds tendsto_const_nhds
      exact continuous_modulateCLM_prod.continuousAt.tendsto.comp hc1
    rw [Metric.tendsto_nhds]
    intro r hr_pos
    have h1 : ∀ᶠ t in l, dist (T t (ψMap (x, ξ))) (u₀ (ψMap (x, ξ))) < r / 2 :=
      Metric.tendsto_nhds.mp (hT_lim (ψMap (x, ξ))) (r / 2) (half_pos hr_pos)
    have h2_lim : Tendsto (fun t ↦ q
        (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) - ψMap (x, ξ)))
        l (𝓝 0) := by
      have hsub := hφ_lim.sub_const (ψMap (x, ξ))
      rw [sub_self] at hsub
      have hc : Tendsto ⇑q (𝓝 0) (𝓝 0) := by simpa using hq_cont.tendsto 0
      exact hc.comp hsub
    have h2 : ∀ᶠ t in l, q
        (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) - ψMap (x, ξ)) <
        r / (2 * B) :=
      (tendsto_order.mp h2_lim).2 _ (div_pos hr_pos (by positivity))
    filter_upwards [h1, h2, hS₀_mem] with t ht1 ht2 htS
    rw [dist_eq_norm] at ht1 ⊢
    have hdiff : T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂))) -
          u₀ (ψMap (x, ξ)) =
        T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) - ψMap (x, ξ)) +
          (T t (ψMap (x, ξ)) - u₀ (ψMap (x, ξ))) := by
      rw [map_sub]; abel
    rw [hdiff]
    refine (norm_add_le _ _).trans_lt ?_
    have hbd1 : ‖T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) -
        ψMap (x, ξ))‖ < r / 2 :=
      (hT_q t htS _).trans_lt (by
        calc B * q _ < B * (r / (2 * B)) := mul_lt_mul_of_pos_left ht2 hB_pos
          _ = r / 2 := by field_simp [hB_pos.ne'])
    linarith
  · -- 2. Uniform convergence on compact `K ⊆ ySpace`
    intro K hK_cpt hK_sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    let δ : ℝ := r / (4 * B)
    have hδ_pos : 0 < δ := by positivity
    have hcov_ex : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∀ y ∈ U,
        q (ψMap y - ψMap p) < δ := fun p hp ↦ by
      have hcont_at : ContinuousAt ψMap p :=
        (hψMap_cont p (hK_sub hp)).continuousAt (hy_open.mem_nhds (hK_sub hp))
      have hlim_sub : Tendsto (fun y ↦ q (ψMap y - ψMap p)) (𝓝 p) (𝓝 0) := by
        have hsub : Tendsto (fun y ↦ ψMap y - ψMap p) (𝓝 p) (𝓝 0) := by
          simpa using hcont_at.tendsto.sub_const (ψMap p)
        have hc : Tendsto ⇑q (𝓝 0) (𝓝 0) := by simpa using hq_cont.tendsto 0
        exact hc.comp hsub
      exact ⟨_, (tendsto_order.mp hlim_sub).2 δ hδ_pos, fun y hy ↦ hy⟩
    choose U hU_nhds hU_bd using fun p : K ↦ hcov_ex p.1 p.2
    have hU_open : K ⊆ ⋃ p : K, interior (U p) := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU_nhds ⟨x, hx⟩)⟩
    obtain ⟨t_fin, ht_fin⟩ := hK_cpt.elim_finite_subcover
      (fun p : K ↦ interior (U p)) (fun _ ↦ isOpen_interior) hU_open
    have hcenters : ∀ᶠ t in l, ∀ p ∈ t_fin, ‖T t (ψMap p.1) - u₀ (ψMap p.1)‖ < r / 4 := by
      have hfin_ev : ∀ p : K, ∀ᶠ t in l, ‖T t (ψMap p.1) - u₀ (ψMap p.1)‖ < r / 4 := fun p ↦ by
        simpa [dist_eq_norm] using
          Metric.tendsto_nhds.mp (hT_lim (ψMap p.1)) (r / 4) (by positivity)
      exact t_fin.eventually_all.mpr fun p _ ↦ hfin_ev p
    obtain ⟨M_ub, hM_ub⟩ := (hK_cpt.image continuous_snd).bddAbove
    obtain ⟨M_lb, hM_lb⟩ := (hK_cpt.image continuous_snd).bddBelow
    let R_ξ : ℝ := max |M_ub| |M_lb| + 1
    have hR_ξ_pos : 0 < R_ξ := by positivity
    have hR_ξ_bd : ∀ p ∈ K, |p.2| ≤ R_ξ := fun p hp ↦ by
      have h1 := hM_ub (mem_image_of_mem _ hp)
      have h2 := hM_lb (mem_image_of_mem _ hp)
      have habs : |p.2| ≤ max |M_ub| |M_lb| := abs_le.mpr
        ⟨by linarith [neg_abs_le M_lb, le_max_right |M_ub| |M_lb|],
         by linarith [le_abs_self M_ub, le_max_left |M_ub| |M_lb|]⟩
      linarith
    let Q_K : Seminorm ℂ 𝓢(ℝ, ℂ) :=
      (Finset.Iic (kJ + 1, nJ)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
    have hQ_K_cont : Continuous ⇑Q_K :=
      (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm _
    have hf_K_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Q_K (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂))) K :=
      (hQ_K_cont.comp_continuousOn hstock_cont).mono hK_sub
    obtain ⟨M_s, hM_s⟩ := (hK_cpt.image_of_continuousOn hf_K_cont).bddAbove
    let M_s' : ℝ := max M_s 1
    have hM_s'_pos : 0 < M_s' := by positivity
    have hM_s'_bd : ∀ p ∈ K,
        Q_K (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂)) ≤ M_s' := fun p hp ↦
      (hM_s (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    let C_unif : ℝ :=
      (2 ^ nJ : ℝ) * (1 + R_ξ * |a₀|) ^ nJ * (2 ^ (kJ + 1 + nJ) : ℝ) * R_ξ * M_s' + 1
    have hC_unif_pos : 0 < C_unif := by positivity
    have ha_ev1 : ∀ᶠ t in l, |a t - a₀| < R_ξ⁻¹ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp ha_lim R_ξ⁻¹ (inv_pos.mpr hR_ξ_pos)
    have ha_ev2 : ∀ᶠ t in l, |a t - a₀| < r / (4 * B * C_unif) := by
      simpa [Real.dist_eq] using
        Metric.tendsto_nhds.mp ha_lim (r / (4 * B * C_unif)) (by positivity)
    filter_upwards [hS₀_mem, hcenters, ha_ev1, ha_ev2] with t htS hct ha1 ha2 y hy
    have hsplit_mod : modulateCLM (y.2 * a t) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) -
          ψMap y =
        modulateCLM (y.2 * a₀)
          (modulateCLM (y.2 * (a t - a₀)) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) -
            stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) := by
      ext s
      simp only [ψMap, sub_apply, modulateCLM_apply, modulateFun_apply]
      have hexp : Complex.exp (Complex.I * ((y.2 * a t : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (Complex.I * ((y.2 * a₀ : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (Complex.I * ((y.2 * (a t - a₀) : ℝ) : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hδ_le1 : |y.2 * (a t - a₀)| ≤ 1 := by
      rw [abs_mul]
      calc |y.2| * |a t - a₀| ≤ R_ξ * R_ξ⁻¹ := mul_le_mul (hR_ξ_bd y hy) ha1.le (abs_nonneg _)
            hR_ξ_pos.le
        _ = 1 := mul_inv_cancel₀ hR_ξ_pos.ne'
    have hq_mod : q (modulateCLM (y.2 * a t) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) -
        ψMap y) < r / (4 * B) := by
      rw [hsplit_mod]
      refine (Seminorm.finset_sup_apply_le (a := C_unif * |a t - a₀|) (by positivity)
        fun m hm ↦ ?_).trans_lt ?_
      · rcases m with ⟨k, n⟩
        have hk : k ≤ kJ := Finset.le_sup (f := Prod.fst) hm
        have hn : n ≤ nJ := Finset.le_sup (f := Prod.snd) hm
        rw [SchwartzMap.schwartzSeminormFamily_apply]
        have h1 := seminorm_modulateCLM_le k n (y.2 * a₀)
          (modulateCLM (y.2 * (a t - a₀)) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) -
            stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂))
        have hsup_sub : (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
            (modulateCLM (y.2 * (a t - a₀)) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) -
              stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) ≤
            (2 ^ (kJ + 1 + nJ) : ℝ) * (R_ξ * |a t - a₀|) * M_s' := by
          refine Seminorm.finset_sup_apply_le (by positivity) fun m' hm' ↦ ?_
          rw [Finset.mem_Iic, Prod.mk_le_mk] at hm'
          rw [SchwartzMap.schwartzSeminormFamily_apply]
          have h2 := seminorm_modulateCLM_sub_le m'.1 m'.2 hδ_le1
            (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂))
          have hsub_pow : (2 ^ (m'.1 + 1 + m'.2) : ℝ) ≤ (2 ^ (kJ + 1 + nJ) : ℝ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hIic_sub : Finset.Iic (m'.1 + 1, m'.2) ⊆ Finset.Iic (kJ + 1, nJ) := by
            intro q' hq'
            rw [Finset.mem_Iic, Prod.mk_le_mk] at hq' ⊢
            exact ⟨by omega, by omega⟩
          have hQK_le : (Finset.Iic (m'.1 + 1, m'.2)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
                (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂)) ≤ M_s' :=
            (Seminorm.le_def.mp (Finset.sup_mono hIic_sub) _).trans (hM_s'_bd y hy)
          have hδ_bd : |y.2 * (a t - a₀)| ≤ R_ξ * |a t - a₀| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hR_ξ_bd y hy) (abs_nonneg _)
          exact h2.trans (by gcongr)
        have h2n : (2 ^ n : ℝ) ≤ 2 ^ nJ := pow_le_pow_right₀ (by norm_num) hn
        have ha₀_bd : (1 + |y.2 * a₀|) ^ n ≤ (1 + R_ξ * |a₀|) ^ nJ := by
          have hbase : 1 + |y.2 * a₀| ≤ 1 + R_ξ * |a₀| := by
            rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right (hR_ξ_bd y hy) (abs_nonneg a₀)]
          exact (pow_le_pow_left₀ (by positivity) hbase n).trans
            (pow_le_pow_right₀ (by linarith [mul_nonneg hR_ξ_pos.le (abs_nonneg a₀)]) hn)
        calc SchwartzMap.seminorm ℂ k n _
            ≤ (2 ^ n : ℝ) * (1 + |y.2 * a₀|) ^ n * _ := h1
          _ ≤ (2 ^ nJ : ℝ) * (1 + R_ξ * |a₀|) ^ nJ *
                ((2 ^ (kJ + 1 + nJ) : ℝ) * (R_ξ * |a t - a₀|) * M_s') := by gcongr
          _ ≤ C_unif * |a t - a₀| := by dsimp [C_unif]; nlinarith [abs_nonneg (a t - a₀)]
      · calc C_unif * |a t - a₀| < C_unif * (r / (4 * B * C_unif)) :=
              mul_lt_mul_of_pos_left ha2 hC_unif_pos
          _ = r / (4 * B) := by field_simp [hB_pos.ne', hC_unif_pos.ne']
    have hcov_y := ht_fin hy
    simp only [mem_iUnion, exists_prop] at hcov_y
    obtain ⟨p, hp_fin, hp_int⟩ := hcov_y
    have hq_cov : q (ψMap y - ψMap p.1) < r / (4 * B) := hU_bd p y (interior_subset hp_int)
    let ψ_t := modulateCLM (y.2 * a t) (stockwellTestSchwartz g (y.1 * c₂) (y.2 / c₂))
    have hB_eq : B * (r / (4 * B)) = r / 4 := by field_simp [hB_pos.ne']
    have hdiff : u₀ (ψMap y) - T t ψ_t =
        (u₀ (ψMap y - ψMap p.1) + (u₀ (ψMap p.1) - T t (ψMap p.1))) +
          (T t (ψMap p.1 - ψMap y) + T t (ψMap y - ψ_t)) := by
      rw [map_sub, map_sub, map_sub]; abel
    rw [dist_eq_norm]
    change ‖u₀ (ψMap y) - T t ψ_t‖ < r
    rw [hdiff]
    have h1 : ‖u₀ (ψMap y - ψMap p.1)‖ < r / 4 :=
      (hu_q _).trans_lt ((mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq)
    have h2 : ‖u₀ (ψMap p.1) - T t (ψMap p.1)‖ < r / 4 := by
      rw [norm_sub_rev]; exact hct p hp_fin
    have h3 : ‖T t (ψMap p.1 - ψMap y)‖ < r / 4 := (hT_q t htS _).trans_lt <| by
      rw [← neg_sub (ψMap y) (ψMap p.1), map_neg_eq_map]
      exact (mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq
    have h4 : ‖T t (ψMap y - ψ_t)‖ < r / 4 := (hT_q t htS _).trans_lt <| by
      rw [← neg_sub ψ_t (ψMap y), map_neg_eq_map]
      exact (mul_lt_mul_of_pos_left hq_mod hB_pos).trans_eq hB_eq
    refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_lt
      (by linarith))
  · -- 3. Uniform polynomial `(x, ξ)` bound
    have hS₁ : {t : ℝ | |a t| ≤ |a₀| + 1} ∈ l := by
      have h1 : ∀ᶠ t in l, |a t - a₀| < 1 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp ha_lim 1 one_pos
      filter_upwards [h1] with t ht
      linarith [abs_sub_abs_le_abs_sub (a t) a₀]
    let IJ : Finset (ℕ × ℕ) := Finset.Iic (kJ, nJ)
    choose a_m b_m d_m C_m hC_m0 hC_m using fun m : ℕ × ℕ ↦
      stockwellTestSchwartz_seminorm_bound g m.1 m.2
    let r : ℕ := IJ.sup a_m
    let s_b : ℕ := IJ.sup b_m
    let s_d : ℕ := IJ.sup d_m
    let C_g : ℝ := ∑ m ∈ IJ, C_m m
    have hC_g0 : 0 ≤ C_g := Finset.sum_nonneg fun m _ ↦ hC_m0 m
    let C_tot : ℝ := B * (2 ^ nJ : ℝ) * (2 * (2 + |a₀|)) ^ nJ * C_g *
      (1 + |c₂|) ^ r * ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d
    refine ⟨S₀ ∩ {t : ℝ | |a t| ≤ |a₀| + 1}, Filter.inter_mem hS₀_mem hS₁, r, nJ + s_b + s_d,
      C_tot, by positivity, fun t ⟨htS₀, htS₁⟩ x ξ hξ ↦ ?_⟩
    have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
    have hsum_ge2 : (2 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by
      have hsq : 0 ≤ (|ξ| - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * |ξ| ≤ |ξ| ^ 2 + 1 := by linarith
      rw [← le_div_iff₀ hξ_pos] at hmul
      calc (2 : ℝ) ≤ (|ξ| ^ 2 + 1) / |ξ| := hmul
        _ = |ξ| + |ξ|⁻¹ := by field_simp [hξ_pos.ne']
    have hsum_ge1 : (1 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by linarith
    have hxi1 : 1 + |ξ| ≤ 2 * (|ξ| + |ξ|⁻¹) := by linarith [abs_nonneg ξ, inv_nonneg.mpr hξ_pos.le]
    have hxi2 : 1 + |ξ|⁻¹ ≤ 2 * (|ξ| + |ξ|⁻¹) := by
      linarith [abs_nonneg ξ, inv_nonneg.mpr hξ_pos.le]
    have hq_bd : q (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂))) ≤
        (2 ^ nJ : ℝ) * (2 * (2 + |a₀|)) ^ nJ * C_g * (1 + |c₂|) ^ r *
          ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d *
          (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (nJ + s_b + s_d) := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
      rcases m with ⟨k, n⟩
      have hk : k ≤ kJ := Finset.le_sup (f := Prod.fst) hm
      have hn : n ≤ nJ := Finset.le_sup (f := Prod.snd) hm
      rw [SchwartzMap.schwartzSeminormFamily_apply]
      have hmod := seminorm_modulateCLM_le k n (ξ * a t)
        (stockwellTestSchwartz g (x * c₂) (ξ / c₂))
      have ha_pow : (1 + |ξ * a t|) ^ n ≤
          (2 * (2 + |a₀|)) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ := by
        have h1 : 1 + |ξ * a t| ≤ 2 * (2 + |a₀|) * (|ξ| + |ξ|⁻¹) := by
          rw [abs_mul]
          have h2 : |ξ| * |a t| ≤ |ξ| * (|a₀| + 1) :=
            mul_le_mul_of_nonneg_left htS₁ hξ_pos.le
          have h3 : 1 + |ξ| * (|a₀| + 1) ≤ (2 + |a₀|) * (1 + |ξ|) := by
            nlinarith [abs_nonneg a₀, hξ_pos]
          calc 1 + |ξ| * |a t| ≤ (2 + |a₀|) * (1 + |ξ|) := by linarith
            _ ≤ (2 + |a₀|) * (2 * (|ξ| + |ξ|⁻¹)) := by gcongr
            _ = 2 * (2 + |a₀|) * (|ξ| + |ξ|⁻¹) := by ring
        have hbase : 1 ≤ 2 * (2 + |a₀|) * (|ξ| + |ξ|⁻¹) := by nlinarith [abs_nonneg a₀]
        calc (1 + |ξ * a t|) ^ n
            ≤ (2 * (2 + |a₀|) * (|ξ| + |ξ|⁻¹)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
          _ ≤ (2 * (2 + |a₀|) * (|ξ| + |ξ|⁻¹)) ^ nJ := pow_le_pow_right₀ hbase hn
          _ = (2 * (2 + |a₀|)) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ := mul_pow _ _ _
      have hsup_st : (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
            (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) ≤
          C_g * (1 + |c₂|) ^ r * ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d *
            (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun m' hm' ↦ ?_
        rw [Finset.mem_Iic, Prod.mk_le_mk] at hm'
        have hm'_IJ : m' ∈ IJ := Finset.mem_Iic.mpr ⟨hm'.1.trans hk, hm'.2.trans hn⟩
        rw [SchwartzMap.schwartzSeminormFamily_apply]
        have hst : SchwartzMap.seminorm ℂ m'.1 m'.2
              (stockwellTestSchwartz g (x * c₂) (ξ / c₂)) ≤
            C_m m' * (1 + |x * c₂|) ^ a_m m' * (1 + |ξ / c₂|) ^ b_m m' *
              (1 + |(ξ / c₂)⁻¹|) ^ d_m m' := by
          simpa only [abs_inv] using hC_m m' (x * c₂) (ξ / c₂) (div_ne_zero hξ hc₂)
        have hCm_le : C_m m' ≤ C_g := Finset.single_le_sum (fun m _ ↦ hC_m0 m) hm'_IJ
        have ham_le : a_m m' ≤ r := Finset.le_sup (f := a_m) hm'_IJ
        have hbm_le : b_m m' ≤ s_b := Finset.le_sup (f := b_m) hm'_IJ
        have hdm_le : d_m m' ≤ s_d := Finset.le_sup (f := d_m) hm'_IJ
        have hx_le : (1 + |x * c₂|) ^ a_m m' ≤ (1 + |c₂|) ^ r * (1 + |x|) ^ r := by
          have h1 : 1 + |x * c₂| ≤ (1 + |c₂|) * (1 + |x|) := by
            rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg c₂]
          have hbase : 1 ≤ (1 + |c₂|) * (1 + |x|) := by nlinarith [abs_nonneg x, abs_nonneg c₂]
          calc (1 + |x * c₂|) ^ a_m m'
              ≤ ((1 + |c₂|) * (1 + |x|)) ^ a_m m' := pow_le_pow_left₀ (by positivity) h1 _
            _ ≤ ((1 + |c₂|) * (1 + |x|)) ^ r := pow_le_pow_right₀ hbase ham_le
            _ = (1 + |c₂|) ^ r * (1 + |x|) ^ r := mul_pow _ _ _
        have hb_le : (1 + |ξ / c₂|) ^ b_m m' ≤
            ((1 + |c₂|⁻¹) * 2) ^ s_b * (|ξ| + |ξ|⁻¹) ^ s_b := by
          have h1 : 1 + |ξ / c₂| ≤ (1 + |c₂|⁻¹) * 2 * (|ξ| + |ξ|⁻¹) := by
            rw [abs_div, div_eq_mul_inv]
            have h2 : 1 + |ξ| * |c₂|⁻¹ ≤ (1 + |c₂|⁻¹) * (1 + |ξ|) := by
              nlinarith [hξ_pos, inv_nonneg.mpr (abs_nonneg c₂)]
            calc 1 + |ξ| * |c₂|⁻¹ ≤ (1 + |c₂|⁻¹) * (1 + |ξ|) := h2
              _ ≤ (1 + |c₂|⁻¹) * (2 * (|ξ| + |ξ|⁻¹)) := by gcongr
              _ = (1 + |c₂|⁻¹) * 2 * (|ξ| + |ξ|⁻¹) := by ring
          have hbase : 1 ≤ (1 + |c₂|⁻¹) * 2 * (|ξ| + |ξ|⁻¹) := by
            nlinarith [inv_nonneg.mpr (abs_nonneg c₂)]
          calc (1 + |ξ / c₂|) ^ b_m m'
              ≤ ((1 + |c₂|⁻¹) * 2 * (|ξ| + |ξ|⁻¹)) ^ b_m m' :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ ≤ ((1 + |c₂|⁻¹) * 2 * (|ξ| + |ξ|⁻¹)) ^ s_b := pow_le_pow_right₀ hbase hbm_le
            _ = ((1 + |c₂|⁻¹) * 2) ^ s_b * (|ξ| + |ξ|⁻¹) ^ s_b := mul_pow _ _ _
        have hd_le : (1 + |(ξ / c₂)⁻¹|) ^ d_m m' ≤
            ((1 + |c₂|) * 2) ^ s_d * (|ξ| + |ξ|⁻¹) ^ s_d := by
          have h1 : 1 + |(ξ / c₂)⁻¹| ≤ (1 + |c₂|) * 2 * (|ξ| + |ξ|⁻¹) := by
            rw [inv_div, abs_div, div_eq_mul_inv]
            have h2 : 1 + |c₂| * |ξ|⁻¹ ≤ (1 + |c₂|) * (1 + |ξ|⁻¹) := by
              nlinarith [abs_nonneg c₂, inv_nonneg.mpr hξ_pos.le]
            calc 1 + |c₂| * |ξ|⁻¹ ≤ (1 + |c₂|) * (1 + |ξ|⁻¹) := h2
              _ ≤ (1 + |c₂|) * (2 * (|ξ| + |ξ|⁻¹)) := by gcongr
              _ = (1 + |c₂|) * 2 * (|ξ| + |ξ|⁻¹) := by ring
          have hbase : 1 ≤ (1 + |c₂|) * 2 * (|ξ| + |ξ|⁻¹) := by nlinarith [abs_nonneg c₂]
          calc (1 + |(ξ / c₂)⁻¹|) ^ d_m m'
              ≤ ((1 + |c₂|) * 2 * (|ξ| + |ξ|⁻¹)) ^ d_m m' :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ ≤ ((1 + |c₂|) * 2 * (|ξ| + |ξ|⁻¹)) ^ s_d := pow_le_pow_right₀ hbase hdm_le
            _ = ((1 + |c₂|) * 2) ^ s_d * (|ξ| + |ξ|⁻¹) ^ s_d := mul_pow _ _ _
        calc SchwartzMap.seminorm ℂ m'.1 m'.2 (stockwellTestSchwartz g (x * c₂) (ξ / c₂))
            ≤ C_m m' * (1 + |x * c₂|) ^ a_m m' * (1 + |ξ / c₂|) ^ b_m m' *
                (1 + |(ξ / c₂)⁻¹|) ^ d_m m' := hst
          _ ≤ C_g * ((1 + |c₂|) ^ r * (1 + |x|) ^ r) *
                (((1 + |c₂|⁻¹) * 2) ^ s_b * (|ξ| + |ξ|⁻¹) ^ s_b) *
                (((1 + |c₂|) * 2) ^ s_d * (|ξ| + |ξ|⁻¹) ^ s_d) := by gcongr
          _ = C_g * (1 + |c₂|) ^ r * ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d *
                (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d) := by rw [pow_add]; ring
      have h2n : (2 ^ n : ℝ) ≤ 2 ^ nJ := pow_le_pow_right₀ (by norm_num) hn
      calc SchwartzMap.seminorm ℂ k n _
          ≤ (2 ^ n : ℝ) * (1 + |ξ * a t|) ^ n * _ := hmod
        _ ≤ (2 ^ nJ : ℝ) * ((2 * (2 + |a₀|)) ^ nJ * (|ξ| + |ξ|⁻¹) ^ nJ) *
              (C_g * (1 + |c₂|) ^ r * ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d *
                (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (s_b + s_d)) := by gcongr
        _ = (2 ^ nJ : ℝ) * (2 * (2 + |a₀|)) ^ nJ * C_g * (1 + |c₂|) ^ r *
              ((1 + |c₂|⁻¹) * 2) ^ s_b * ((1 + |c₂|) * 2) ^ s_d *
              (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (nJ + s_b + s_d) := by
            rw [show nJ + s_b + s_d = nJ + (s_b + s_d) by omega, pow_add]; ring
    exact (hT_q t htS₀ _).trans ((mul_le_mul_of_nonneg_left hq_bd hB_pos.le).trans_eq (by
      dsimp [C_tot]; ring))

/-! ### 4. Polynomial weight integrability and `𝓢(𝕐)` dominated convergence -/

private lemma one_add_pow_le_two_pow_mul {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    (1 + u) ^ N ≤ (2 ^ N : ℝ) * (1 + u ^ N) := by
  rcases le_total u 1 with h | h
  · calc (1 + u) ^ N ≤ (1 + 1) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * 1 := by norm_num
      _ ≤ 2 ^ N * (1 + u ^ N) := by gcongr; linarith [pow_nonneg hu N]
  · calc (1 + u) ^ N ≤ (u + u) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * u ^ N := by rw [← two_mul, mul_pow]
      _ ≤ 2 ^ N * (1 + u ^ N) := by gcongr; linarith

/-- Every test function `Φ ∈ schwartzYSubmodule` absorbs any polynomial `(1 + |x|)^r (|ξ|+|ξ|⁻¹)^s`
weight into the integrable majorant `(1 + x^2)⁻¹ * (1 + ξ^2)⁻¹` on `ySpace`. -/
theorem schwartzY_poly_weight_integrable (Φ : schwartzYSubmodule) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : ℝ, ξ ≠ 0 →
      ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s ≤
        C * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) := by
  let S_small : ℝ :=
    (2 ^ (r + 2) : ℝ) * (2 ^ (s + 1) : ℝ) *
      (SchwartzMap.seminorm ℂ 0 (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ)) +
        SchwartzMap.seminorm ℂ (r + 2) (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ)))
  let M : ℕ := r + s + 4
  let S_large : ℝ :=
    (2 ^ s : ℝ) * (2 ^ M : ℝ) *
      ((Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)))
  let C : ℝ := max S_small S_large
  have hS_small : 0 ≤ S_small := by positivity
  have hS_large : 0 ≤ S_large := by positivity
  refine ⟨C, le_trans hS_small (le_max_left _ _), fun x ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hden_pos : 0 < (1 + x ^ 2) * (1 + ξ ^ 2) := by positivity
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
  by_cases hξ1 : |ξ| ≤ 1
  · refine le_trans ?_ (le_max_left S_small S_large)
    have hinv_ge : |ξ| ≤ |ξ|⁻¹ := hξ1.trans ((one_le_inv₀ hξ_pos).mpr hξ1)
    have hs_pow : (|ξ| + |ξ|⁻¹) ^ s ≤ 2 ^ s * |ξ|⁻¹ ^ s := by
      calc (|ξ| + |ξ|⁻¹) ^ s ≤ (2 * |ξ|⁻¹) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) s
        _ = 2 ^ s * |ξ|⁻¹ ^ s := mul_pow _ _ _
    have hxi2 : 1 + ξ ^ 2 ≤ 2 := by rw [← sq_abs ξ]; nlinarith
    have hx2 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hx_pow : (1 + |x|) ^ r * (1 + x ^ 2) ≤ (2 ^ (r + 2) : ℝ) * (1 + |x| ^ (r + 2)) := by
      calc (1 + |x|) ^ r * (1 + x ^ 2) ≤ (1 + |x|) ^ r * (1 + |x|) ^ 2 := by gcongr
        _ = (1 + |x|) ^ (r + 2) := (pow_add _ _ _).symm
        _ ≤ (2 ^ (r + 2) : ℝ) * (1 + |x| ^ (r + 2)) :=
            one_add_pow_le_two_pow_mul (abs_nonneg x) (r + 2)
    have hv0 := vertical_mvt_bound Φ.2 0 0 (s + 2) x ξ
    have hvr := vertical_mvt_bound Φ.2 (r + 2) 0 (s + 2) x ξ
    simp only [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_zero] at hv0 hvr
    have hv_sum : (1 + |x| ^ (r + 2)) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ ≤
        (SchwartzMap.seminorm ℂ 0 (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ)) +
          SchwartzMap.seminorm ℂ (r + 2) (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ))) * |ξ| ^ (s + 2) := by
      rw [add_mul, one_mul]; linarith
    have hxi_cancel : |ξ| ^ (s + 2) * |ξ|⁻¹ ^ s ≤ 1 := by
      rw [pow_add, show |ξ| ^ s * |ξ| ^ 2 * |ξ|⁻¹ ^ s = (|ξ| * |ξ|⁻¹) ^ s * |ξ| ^ 2 by
        rw [mul_pow]; ring, mul_inv_cancel₀ hξ_pos.ne', one_pow, one_mul]
      exact pow_le_one₀ (abs_nonneg ξ) hξ1
    calc ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s *
          ((1 + x ^ 2) * (1 + ξ ^ 2))
        = ((1 + |x|) ^ r * (1 + x ^ 2)) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
            (|ξ| + |ξ|⁻¹) ^ s * (1 + ξ ^ 2) := by ring
      _ ≤ ((2 ^ (r + 2) : ℝ) * (1 + |x| ^ (r + 2))) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
            (2 ^ s * |ξ|⁻¹ ^ s) * 2 := by gcongr
      _ = (2 ^ (r + 2) : ℝ) * (2 ^ (s + 1) : ℝ) *
            ((1 + |x| ^ (r + 2)) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖) * |ξ|⁻¹ ^ s := by
          rw [pow_succ]; ring
      _ ≤ (2 ^ (r + 2) : ℝ) * (2 ^ (s + 1) : ℝ) *
            ((SchwartzMap.seminorm ℂ 0 (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ)) +
              SchwartzMap.seminorm ℂ (r + 2) (s + 2) (Φ : 𝓢(ℝ × ℝ, ℂ))) * |ξ| ^ (s + 2)) *
            |ξ|⁻¹ ^ s := by gcongr
      _ = S_small * (|ξ| ^ (s + 2) * |ξ|⁻¹ ^ s) := by dsimp [S_small]; ring
      _ ≤ S_small * 1 := by gcongr
      _ = S_small := mul_one _
  · refine le_trans ?_ (le_max_right S_small S_large)
    have hgt : 1 < |ξ| := lt_of_not_ge hξ1
    have hinv_le : |ξ|⁻¹ ≤ |ξ| := (inv_le_one_of_one_le₀ hgt.le).trans hgt.le
    have hx_n : |x| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hxi_n : |ξ| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hsum_le : |ξ| + |ξ|⁻¹ ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖) := by linarith
    have hs_pow : (|ξ| + |ξ|⁻¹) ^ s ≤ 2 ^ s * (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ s := by
      calc (|ξ| + |ξ|⁻¹) ^ s ≤ (2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖)) ^ s :=
            pow_le_pow_left₀ (by positivity) hsum_le s
        _ = 2 ^ s * (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ s := mul_pow _ _ _
    have hr_pow : (1 + |x|) ^ r ≤ (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ r :=
      pow_le_pow_left₀ (by positivity) (by linarith) r
    have hx2 : 1 + x ^ 2 ≤ (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ 2 := by
      rw [← sq_abs x]; nlinarith [abs_nonneg x, norm_nonneg ((x, ξ) : ℝ × ℝ)]
    have hxi2 : 1 + ξ ^ 2 ≤ (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ 2 := by
      rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ, norm_nonneg ((x, ξ) : ℝ × ℝ)]
    have hsup := (Φ : 𝓢(ℝ × ℝ, ℂ)).one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0))
      (k := M) (n := 0) le_rfl le_rfl (x, ξ)
    have hsup_eq : ((Finset.Iic (M, 0)).sup fun m ↦
        SchwartzMap.seminorm ℂ m.1 m.2) (Φ : 𝓢(ℝ × ℝ, ℂ)) =
        (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)) :=
      congrArg (fun S : Seminorm ℂ 𝓢(ℝ × ℝ, ℂ) ↦ S (Φ : 𝓢(ℝ × ℝ, ℂ)))
        (Finset.sup_congr rfl fun m _ ↦
          (SchwartzMap.schwartzSeminormFamily_apply ℂ (ℝ × ℝ) ℂ m.1 m.2).symm)
    rw [hsup_eq, norm_iteratedFDeriv_zero] at hsup
    calc ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s *
          ((1 + x ^ 2) * (1 + ξ ^ 2))
        ≤ ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ r *
            (2 ^ s * (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ s) *
            ((1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ 2) := by gcongr
      _ = 2 ^ s * ((1 + ‖((x, ξ) : ℝ × ℝ)‖) ^ M * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖) := by
          dsimp [M]; simp only [pow_add]; ring
      _ ≤ 2 ^ s * (2 ^ M *
            (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
              (Φ : 𝓢(ℝ × ℝ, ℂ))) := by gcongr
      _ = S_large := by dsimp [S_large]; ring

/-- On `ℝ × ℝ`, `ySpace` has full Lebesgue measure (`∀ᵐ p ∂volume, p.2 ≠ 0`). -/
theorem ae_mem_ySpace : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
  have hc : ({p : ℝ × ℝ | p.2 ≠ 0}ᶜ : Set (ℝ × ℝ)) = Set.univ ×ˢ ({0} : Set ℝ) := by
    ext ⟨x, ξ⟩; simp
  have hmeas0 : volume ({p : ℝ × ℝ | p.2 ≠ 0}ᶜ : Set (ℝ × ℝ)) = 0 := by
    rw [hc, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact mem_ae_iff.mpr hmeas0

/-- Any function `F : ℝ × ℝ → ℂ` that is `ContinuousOn` `ySpace` is `AEStronglyMeasurable` with
respect to Lebesgue measure on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_of_continuousOn_ySpace {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F ySpace) : AEStronglyMeasurable F volume := by
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {q : ℝ × ℝ | q.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hind : AEStronglyMeasurable (ySpace.indicator F) volume := by
    rw [aestronglyMeasurable_indicator_iff hy_open.measurableSet]
    exact hF.aestronglyMeasurable hy_open.measurableSet
  refine hind.congr ?_
  filter_upwards [ae_mem_ySpace] with p hp
  exact Set.indicator_of_mem ((mem_ySpace_iff p).mpr hp) F

/-- Any `AEStronglyMeasurable` function on `ℝ × ℝ` satisfying a polynomial
`C * (1 + |x|)^r * (|ξ| + |ξ|⁻¹)^s` bound on `ySpace` is integrable against every
`Φ ∈ schwartzYSubmodule`. -/
theorem integrable_schwartzY_mul_of_poly_bound {F : ℝ × ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable F volume) {r s : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hF_bd : ∀ x ξ : ℝ, ξ ≠ 0 → ‖F (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s)
    (Φ : schwartzYSubmodule) :
    Integrable (fun p : ℝ × ℝ ↦ (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F p) volume := by
  obtain ⟨C_Φ, hC_Φ0, hΦ_bd⟩ := schwartzY_poly_weight_integrable Φ r s
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (C * C_Φ) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹))
      volume := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    exact (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  refine hdom.mono' ((Φ : 𝓢(ℝ × ℝ, ℂ)).continuous.aestronglyMeasurable.mul hF_meas) ?_
  filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
  rw [norm_mul]
  calc ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ‖F (x, ξ)‖
      ≤ ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) :=
        mul_le_mul_of_nonneg_left (hF_bd x ξ hξ) (norm_nonneg _)
    _ = C * (‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) := by ring
    _ ≤ C * (C_Φ * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hΦ_bd x ξ hξ) hC
    _ = (C * C_Φ) * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) := by ring

/-- **Dominated convergence on `𝓢(𝕐)`**: any family `F : ℝ → ℝ × ℝ → ℂ` that is eventually
measurable along a countably generated filter `l`, converges pointwise on `ySpace` to
`F_lim`, and satisfies an eventual uniform polynomial bound `C * (1 + |x|)^r * (|ξ| + |ξ|⁻¹)^s` on
`ySpace` converges weakly in `𝓢'(𝕐)` (`schwartzYSubmodule`). -/
theorem tendsto_schwartzY_integral_of_abelian
    {l : Filter ℝ} [l.IsCountablyGenerated]
    {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (hF_meas : ∀ᶠ t in l, AEStronglyMeasurable (F t) volume)
    (hF_lim : ∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ))))
    (hF_bd : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 →
      ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s)
    (Φ : schwartzYSubmodule) :
    Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
      (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p)) := by
  obtain ⟨S, hS, r, s, C, hC, hbd⟩ := hF_bd
  obtain ⟨C_Φ, hC_Φ0, hΦ_bd⟩ := schwartzY_poly_weight_integrable Φ r s
  let bound : ℝ × ℝ → ℝ := fun p ↦ (C * C_Φ) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
  have hbound_int : Integrable bound volume := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    exact (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [hF_meas] with t ht
    exact (Φ : 𝓢(ℝ × ℝ, ℂ)).continuous.aestronglyMeasurable.mul ht
  · filter_upwards [hS] with t ht
    filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
    rw [norm_mul]
    calc ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ‖F t (x, ξ)‖
        ≤ ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) :=
          mul_le_mul_of_nonneg_left (hbd t ht x ξ hξ) (norm_nonneg _)
      _ = C * (‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) := by ring
      _ ≤ C * (C_Φ * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hΦ_bd x ξ hξ) hC
      _ = bound (x, ξ) := by dsimp [bound]; ring
  · filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
    exact tendsto_const_nhds.mul (hF_lim x ξ hξ)

/-! ### 4b. `HasYKernelConvergence` and general abelian kernel convergence -/

/-- Joint four-part Abelian/Tauberian convergence in `𝓢'(𝕐)` along a filter `l : Filter ℝ`:
1. pointwise convergence on `ySpace`,
2. uniform convergence on compact subsets of `ySpace`,
3. eventual uniform polynomial `(1 + |x|)^r * (|ξ| + |ξ|⁻¹)^s` growth bound on `ySpace`, and
4. weak convergence against every `Φ ∈ schwartzYSubmodule`. -/
def HasYKernelConvergence (F : ℝ → ℝ × ℝ → ℂ) (F_lim : ℝ × ℝ → ℂ) (l : Filter ℝ) : Prop :=
  (∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ)))) ∧
  (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace → TendstoUniformlyOn F F_lim l K) ∧
  (∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 → ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) ∧
  (∀ Φ : schwartzYSubmodule,
    Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
      (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p)))

@[simp]
theorem hasYKernelConvergence_iff (F : ℝ → ℝ × ℝ → ℂ) (F_lim : ℝ × ℝ → ℂ) (l : Filter ℝ) :
    HasYKernelConvergence F F_lim l ↔
      (∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ)))) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace → TendstoUniformlyOn F F_lim l K) ∧
      (∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 → ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) ∧
      (∀ Φ : schwartzYSubmodule,
        Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
          (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p))) := by
  rfl

/-- Extract the explicit `(0, ε₀)` uniform polynomial `(x, ξ)` bound from `HasYKernelConvergence`
at `𝓝[>] (0 : ℝ)`. -/
theorem HasYKernelConvergence.exists_Ioo_bound {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (h : HasYKernelConvergence F F_lim (𝓝[>] (0 : ℝ))) :
    ∃ ε₀ > 0, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x ξ : ℝ, ξ ≠ 0 →
        ‖F ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
  obtain ⟨S, hS, r, s, C, hC, hbd⟩ := h.2.2.1
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hS
  obtain ⟨ε₀, hε₀, hsub⟩ := hS
  exact ⟨ε₀, hε₀, r, s, C, hC, fun ε hε x ξ hξ ↦ hbd ε (hsub hε) x ξ hξ⟩

/-- `AEStronglyMeasurable` on `ℝ × ℝ` for scaled, chirp-demodulated fractional Stockwell
distributions `p ↦ c * exp(-i c₁ (r * p.2)² / 2) * frstDist α g f (s * p.1) (r * p.2)` whenever
`sin α ≠ 0` and `r ≠ 0`. -/
theorem aestronglyMeasurable_frstDist_scaled {α : ℝ} (_hsin : Real.sin α ≠ 0) (c : ℂ)
    (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      c * Complex.exp (-Complex.I * ((frftCot α * (r * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (s * p.1) (r * p.2)) volume := by
  refine aestronglyMeasurable_of_continuousOn_ySpace ?_
  have hcont_exp : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((frftCot α * (r * p.2) ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
  have hc_mul : ContinuousOn (fun p : ℝ × ℝ ↦ (s * p.1, r * p.2)) ySpace :=
    ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)).continuousOn
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (s * p.1, r * p.2)) ySpace ySpace := fun p hp ↦ by
    rw [mem_ySpace_iff] at hp ⊢; exact mul_ne_zero hr hp
  have hcont_frst : ContinuousOn (fun p : ℝ × ℝ ↦ frstDist α g f (s * p.1) (r * p.2)) ySpace :=
    (f.continuous.comp_continuousOn
      ((continuousOn_frstTestSchwartz α g).comp hc_mul hmaps)).congr fun p _ ↦
      frstDist_def α g f (s * p.1) (r * p.2)
  exact ((continuous_const.mul hcont_exp).continuousOn).mul hcont_frst

/-- General filter-polymorphic 4-part `HasYKernelConvergence` theorem combining
`abelian_stockwell_kernel_family` and `tendsto_schwartzY_integral_of_abelian`. -/
theorem abelian_stockwell_kernel_convergence
    {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (g : 𝓢(ℝ, ℂ))
    {l : Filter ℝ} [l.IsCountablyGenerated]
    {T : ℝ → 𝓢'(ℝ, ℂ)} {u₀ : 𝓢'(ℝ, ℂ)}
    (hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun t ↦ T t ψ) l (𝓝 (u₀ ψ)))
    (hT_equi : ∃ S ∈ l, ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ t ∈ S, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T t ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ)
    {a : ℝ → ℝ} {a₀ : ℝ} (ha_lim : Tendsto a l (𝓝 a₀))
    (c₀ : ℂ) {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (hF_meas : ∀ᶠ t in l, AEStronglyMeasurable (F t) volume)
    (hF_eq : ∀ᶠ t in l, ∀ x ξ : ℝ, ξ ≠ 0 →
      F t (x, ξ) = c₀ * T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂))))
    (hFlim_eq : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      F_lim p = c₀ * u₀ (modulateCLM (p.2 * a₀) (stockwellTestSchwartz g (p.1 * c₂) (p.2 / c₂)))) :
    HasYKernelConvergence F F_lim l := by
  obtain ⟨h_pt, h_unif, h_bd⟩ := abelian_stockwell_kernel_family hc₂ g hT_lim hT_equi ha_lim
  have h1 : ∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ))) := by
    intro x ξ hξ; rw [hFlim_eq (x, ξ) hξ]
    exact (tendsto_const_nhds.mul (h_pt x ξ hξ)).congr' (by
      filter_upwards [hF_eq] with t ht; exact (ht x ξ hξ).symm)
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace →
      TendstoUniformlyOn F F_lim l K := by
    intro K hK_cpt hK_sub; rw [Metric.tendstoUniformlyOn_iff]; intro r hr_pos
    have hr_div : 0 < r / (‖c₀‖ + 1) := div_pos hr_pos (by positivity)
    have hunif := Metric.tendstoUniformlyOn_iff.mp (h_unif K hK_cpt hK_sub) _ hr_div
    filter_upwards [hunif, hF_eq] with t ht_unif ht_eq p hp
    have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp (hK_sub hp)
    rw [dist_eq_norm, norm_sub_rev, ht_eq p.1 p.2 hp0, hFlim_eq p hp0, ← mul_sub, norm_mul]
    have h1' := ht_unif p hp; rw [dist_eq_norm, norm_sub_rev] at h1'
    calc ‖c₀‖ * ‖T t (modulateCLM (p.2 * a t) _) - u₀ (modulateCLM (p.2 * a₀) _)‖
        ≤ (‖c₀‖ + 1) * ‖T t (modulateCLM (p.2 * a t) _) - u₀ (modulateCLM (p.2 * a₀) _)‖ := by
          gcongr; linarith
      _ < (‖c₀‖ + 1) * (r / (‖c₀‖ + 1)) := by gcongr
      _ = r := by field_simp [(by positivity : ‖c₀‖ + 1 ≠ 0)]
  have h3 : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 → ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
    obtain ⟨S, hS, r, s, C, hC, hS_bd⟩ := h_bd
    refine ⟨S ∩ {t | ∀ x ξ : ℝ, ξ ≠ 0 → F t (x, ξ) = c₀ *
        T t (modulateCLM (ξ * a t) (stockwellTestSchwartz g (x * c₂) (ξ / c₂)))},
      Filter.inter_mem hS hF_eq, r, s, ‖c₀‖ * C, by positivity, fun t ⟨htS, ht_eq⟩ x ξ hξ ↦ ?_⟩
    rw [ht_eq x ξ hξ, norm_mul]
    calc ‖c₀‖ * ‖T t _‖ ≤ ‖c₀‖ * (C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) :=
          mul_le_mul_of_nonneg_left (hS_bd t htS x ξ hξ) (norm_nonneg _)
      _ = (‖c₀‖ * C) * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by ring
  exact ⟨h1, h2, h3, fun Φ ↦ tendsto_schwartzY_integral_of_abelian hF_meas h1 h3 Φ⟩

/-! ### 5. Repaired `\eqref{rez1}` and Theorem 3.1 (`\label{teab1}`, lines 231–272) -/

private lemma exists_equi_nhdsGT {T : ℝ → 𝓢'(ℝ, ℂ)} {u₀ : 𝓢'(ℝ, ℂ)}
    (hT_lim : ∀ ψ : 𝓢(ℝ, ℂ), Tendsto (fun ε ↦ T ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u₀ ψ))) :
    ∃ S ∈ 𝓝[>] (0 : ℝ), ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ t ∈ S, ∀ ψ : 𝓢(ℝ, ℂ),
      ‖T t ψ‖ ≤ (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ := by
  obtain ⟨ε₀, hε₀_pos, _, I, C, hIC⟩ :=
    exists_pos_finset_seminorm_bound_of_tendsto_zero (fun ψ ↦ ⟨u₀ ψ, hT_lim ψ⟩)
  exact ⟨Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀_pos, I, C, hIC⟩

private def scaledChirpDivCsc {α : ℝ} (hsin : Real.sin α ≠ 0) (f : 𝓢'(ℝ, ℂ)) (m : ℝ)
    (L : ℝ → ℝ) (ε : ℝ) : 𝓢'(ℝ, ℂ) :=
  if hε : ε = 0 then 0
  else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) •
    distDilate (ε / frftCsc α) (div_ne_zero hε (frftCsc_ne_zero hsin))
      (TemperedDistribution.smulLeftCLM ℂ (chirpFun (frftCot α)) f)

private lemma tendsto_scaledChirpDivCsc {α : ℝ} (hsin : 0 < Real.sin α) {f u : 𝓢'(ℝ, ℂ)}
    {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε ↦ scaledChirpDivCsc hsin.ne' f m L ε ψ) (𝓝[>] (0 : ℝ))
      (𝓝 (((((frftCsc α ^ m)⁻¹ : ℝ) : ℂ) • u) ψ)) := by
  refine (hasQuasiasymptoticAtZero_div_const ((lemma_2_1_iff f u m L (frftCot α)).mp hf)
    (by rw [frftCsc_def]; exact inv_pos.mpr hsin) ψ).congr fun ε ↦ ?_
  by_cases hε : ε = 0 <;> simp [scaledChirpDivCsc, hε]

private lemma tendsto_scaledChirp_atZero {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε ↦
      scaledDistAtZero (TemperedDistribution.smulLeftCLM ℂ (chirpFun c) f) m L ε ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
  have h0 := hasQuasiasymptoticAtZero_div_const ((lemma_2_1_iff f u m L c).mp hf) one_pos ψ
  rw [Real.one_rpow, inv_one, Complex.ofReal_one, one_mul] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [hε.ne', ↓reduceDIte, scaledDistAtZero_apply_of_ne_zero _ _ _ hε.ne',
    distDilate_apply, div_one]

private lemma hF_meas_div_atZero {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if _hε : ε = 0 then (0 : ℂ)
      else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε * p.1) (p.2 / ε)) volume := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (aestronglyMeasurable_frstDist_scaled hsin (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) g f ε
    (inv_ne_zero hε.ne')).congr (.of_forall fun p ↦ ?_)
  simp [hε.ne', div_eq_mul_inv, mul_comm]

/-- **Repaired `\eqref{rez1}` (`0 < sin α`)**: for `f, u : 𝓢'(ℝ, ℂ)` with
`HasQuasiasymptoticAtZero f u 0 m L`, `0 < Real.sin α`, and `g : 𝓢(ℝ, ℂ)`,
`(ε^m L(ε))⁻¹ exp(-i c₁ (ξ/ε)² / 2) S_g^α f(ε x, ξ / ε)` converges as `ε → 0⁺` to
`(1 - i c₁)^{1/2} / c₂^m * S_g (M_{ξ (c₂⁻¹ - 1)} u) (x c₂, ξ / c₂)` in the four-part
`HasYKernelConvergence` sense (pointwise, compact-uniform, polynomial bound, and weakly in
`𝓢'(𝕐)`). -/
theorem frstDist_hasQuasiasymptoticAtZero_limit {α : ℝ} (hsin : 0 < Real.sin α)
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * p.1) (p.2 / ε))
      (fun p ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          stockwellDist g (distModulate (p.2 * ((frftCsc α)⁻¹ - 1)) u)
            (p.1 * frftCsc α) (p.2 / frftCsc α))
      (𝓝[>] (0 : ℝ)) := by
  have hT_lim := tendsto_scaledChirpDivCsc hsin hf
  refine abelian_stockwell_kernel_convergence (frftCsc_ne_zero hsin.ne') g hT_lim
    (exists_equi_nhdsGT hT_lim) (a := fun _ ↦ (frftCsc α)⁻¹ - 1) tendsto_const_nhds
    ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) (hF_meas_div_atZero hsin.ne' g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
    simp only [hε.ne', ↓reduceDIte, scaledChirpDivCsc, smul_apply, smul_eq_mul]
    rw [mul_assoc, frstDist_dilate_div_csc_eq_stockwellDist hsin.ne' g f x ξ hε,
      stockwellDist_def, distModulate_apply]
    ring
  · intro p _hp
    simp only [smul_apply, smul_eq_mul, stockwellDist_def, distModulate_apply,
      div_eq_mul_inv, Complex.ofReal_inv]
    ring

/-- Unit-frequency specialization (`ξ = 1`) of repaired `\eqref{rez1}` with
`distModulate ((frftCsc α)⁻¹ - 1) u`. -/
theorem frstDist_hasQuasiasymptoticAtZero_limit_unit {α : ℝ} (hsin : 0 < Real.sin α)
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) (x : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (1 / ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) /
            (((frftCsc α) ^ m : ℝ) : ℂ)) *
          stockwellDist g (distModulate ((frftCsc α)⁻¹ - 1) u)
            (x * frftCsc α) (1 / frftCsc α))) := by
  simpa only [one_mul] using ((hasYKernelConvergence_iff _ _ _).mp
    (frstDist_hasQuasiasymptoticAtZero_limit hsin g hf)).1 x 1 one_ne_zero

/-- Full-range (`sin α ≠ 0`, both `c₂ > 0` and `c₂ < 0`) repaired `\eqref{rez1}` in
`HasYKernelConvergence`: converges to `(1 - i c₁)^{1/2} * S_g(M_{ξ(1 - c₂)} u)(x, ξ)` as
`ε → 0⁺`. -/
theorem frstDist_hasQuasiasymptoticAtZero_limit_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (p.2 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * p.1) (p.2 / ε))
      (fun p ↦
        (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
          stockwellDist g (distModulate (p.2 * (1 - frftCsc α)) u) p.1 p.2)
      (𝓝[>] (0 : ℝ)) := by
  have hT_lim := tendsto_scaledChirp_atZero hf (frftCot α)
  refine abelian_stockwell_kernel_convergence (one_ne_zero : (1 : ℝ) ≠ 0) g hT_lim
    (exists_equi_nhdsGT hT_lim) (a := fun _ ↦ 1 - frftCsc α) tendsto_const_nhds
    ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)) (hF_meas_div_atZero hsin g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
    simp only [hε.ne', ↓reduceDIte, scaledDistAtZero_apply_of_ne_zero _ _ _ hε.ne',
      mul_one, div_one]
    rw [mul_assoc, frstDist_dilate_eq_stockwellDist hsin g f x ξ hε,
      stockwellDist_def, distModulate_apply]
    ring
  · intro p _hp; simp [stockwellDist_def, distModulate_apply]

/-- Classical Stockwell special case (`α = π / 2`, `c₁ = 0`, `c₂ = 1`) of `\eqref{rez1}`. -/
theorem frstDist_hasQuasiasymptoticAtZero_limit_pi_div_two
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if _hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * stockwellDist g f (ε * p.1) (p.2 / ε))
      (fun p ↦ stockwellDist g u p.1 p.2)
      (𝓝[>] (0 : ℝ)) := by
  have hsin : 0 < Real.sin (Real.pi / 2) := by rw [Real.sin_pi_div_two]; exact one_pos
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  simpa [hcot, hcsc, distModulate_def, TemperedDistribution.smulLeftCLM_const, frstDist_pi_div_two]
    using frstDist_hasQuasiasymptoticAtZero_limit hsin g hf

private lemma scaled_rpow_add_two_inv {m : ℝ} {L : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ) =
      (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1
  rw [Real.rpow_add hε m 2, Real.rpow_two]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  by_cases hL : L ε = 0 <;> [simp [hL]; field_simp [hε2, hL]]

private lemma frst_dilateSq_kernel_eq_of_pos {α : ℝ} (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) {m : ℝ} {L : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x ξ : ℝ) :
    (if h0 : ε = 0 then (0 : ℂ)
     else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
       Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
       frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 h0)) g) f (ε * x) (ε * ξ)) =
      (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f
          (ε * x) (ε * ξ) := by
  simp [hε.ne']

private lemma hF_meas_dilateSq_atZero {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if hε : ε = 0 then (0 : ℂ)
      else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) g) f
          (ε * p.1) (ε * p.2)) volume := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (aestronglyMeasurable_frstDist_scaled hsin (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ)
    (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f ε hε.ne').congr
    (.of_forall fun p ↦ (frst_dilateSq_kernel_eq_of_pos hsin g f hε p.1 p.2).symm)

/-- **Repaired Theorem 3.1 (`\label{teab1}`, `0 < sin α`)**: for `f, u : 𝓢'(ℝ, ℂ)` with
`HasQuasiasymptoticAtZero f u 0 m L`, `0 < Real.sin α`, and `g : 𝓢(ℝ, ℂ)`, the normalized
dilated-window FRST `(ε^(m+2) L(ε))⁻¹ exp(-i c₁ (ε ξ)² / 2) S_{g_{1/ε²}}^α f(ε x, ε ξ)`
converges to `(1 - i c₁)^{1/2} / c₂^m * S_g(M_{ξ/c₂} u)(x c₂, ξ / c₂)` as `ε → 0⁺` in the
four-part sense of `HasYKernelConvergence` (pointwise, compact-uniform, polynomial bound, and
weakly in `𝓢'(𝕐)`). -/
theorem frst_dilateSq_abelian_atZero {α : ℝ} (hsin : 0 < Real.sin α)
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) g) f
            (ε * p.1) (ε * p.2))
      (fun p ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          stockwellDist g (distModulate (p.2 / frftCsc α) u) (p.1 * frftCsc α) (p.2 / frftCsc α))
      (𝓝[>] (0 : ℝ)) := by
  have hT_lim := tendsto_scaledChirpDivCsc hsin hf
  have ha_lim : Tendsto (fun ε : ℝ ↦ (frftCsc α)⁻¹ - ε ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (frftCsc α)⁻¹) := by
    have hc : Continuous fun ε : ℝ ↦ (frftCsc α)⁻¹ - ε ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine abelian_stockwell_kernel_convergence (frftCsc_ne_zero hsin.ne') g hT_lim
    (exists_equi_nhdsGT hT_lim) ha_lim ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ))
    (hF_meas_dilateSq_atZero hsin.ne' g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
    simp only [hε.ne', ↓reduceDIte, scaledChirpDivCsc, smul_apply, smul_eq_mul]
    rw [mul_assoc, frstDist_dilateSq_eq_stockwellDist hsin.ne' g f x ξ hε,
      stockwellDist_def, distModulate_apply, ← scaled_rpow_add_two_inv (m := m) (L := L) hε]
    ring
  · intro p _hp
    simp only [smul_apply, smul_eq_mul, stockwellDist_def, distModulate_apply,
      div_eq_mul_inv, Complex.ofReal_inv]
    ring

/-- Full-range (`sin α ≠ 0`) form of Theorem 3.1, with limit
`(1 - i c₁)^{1/2} * S_g(M_ξ u)(x, ξ)`. -/
theorem frst_dilateSq_abelian_atZero_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) g) f
            (ε * p.1) (ε * p.2))
      (fun p ↦
        (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) *
          stockwellDist g (distModulate p.2 u) p.1 p.2)
      (𝓝[>] (0 : ℝ)) := by
  have hT_lim := tendsto_scaledChirp_atZero hf (frftCot α)
  have ha_lim : Tendsto (fun ε : ℝ ↦ 1 - frftCsc α * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous fun ε : ℝ ↦ 1 - frftCsc α * ε ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine abelian_stockwell_kernel_convergence (one_ne_zero : (1 : ℝ) ≠ 0) g hT_lim
    (exists_equi_nhdsGT hT_lim) ha_lim ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ))
    (hF_meas_dilateSq_atZero hsin g f m L) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
    simp only [hε.ne', ↓reduceDIte, scaledDistAtZero_apply_of_ne_zero _ _ _ hε.ne',
      mul_one, div_one]
    rw [mul_assoc, frstDist_dilateSq_eq_stockwellDist_of_sin_ne_zero hsin g f x ξ hε,
      stockwellDist_def, distModulate_apply, ← scaled_rpow_add_two_inv (m := m) (L := L) hε]
    ring
  · intro p _hp; simp [stockwellDist_def, distModulate_apply]

/-- Classical Stockwell special case (`α = π / 2`) of Theorem 3.1. -/
theorem frst_dilateSq_abelian_atZero_pi_div_two (g : 𝓢(ℝ, ℂ)) {f u : 𝓢'(ℝ, ℂ)}
    {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          stockwellDist (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) g) f
            (ε * p.1) (ε * p.2))
      (fun p ↦ stockwellDist g (distModulate p.2 u) p.1 p.2)
      (𝓝[>] (0 : ℝ)) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simpa [hcot, frstDist_pi_div_two] using
    frst_dilateSq_abelian_atZero_of_sin_ne_zero (by simp : Real.sin (Real.pi / 2) ≠ 0) g hf

end Papers.arxiv_2509_17909
