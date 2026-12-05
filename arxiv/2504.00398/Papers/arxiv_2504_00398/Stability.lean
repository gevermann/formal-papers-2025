/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398,
   https://arxiv.org/abs/2504.00398, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00398.KKT

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Perturbation Stability and Retrieval Error Bounds (Section 3)

Formalizes the main perturbation stability and retrieval error theorems of Section 3 in
Nie–Tang–Zhou, *Robust Completion for Rank-1 Tensors with Noises* (`arXiv:2504.00398`):
1. **Theorem 3.1 (`\label{th-appr-ab}`, `\eqref{bd:a*b*}`)**: local Lipschitz stability of
   unit-sphere biquadratic minimizers `(a*, b*)` up to sign `θ ∈ {-1, 1}` via the Implicit
   Function Theorem and compactness away from `FourSignOrbit aHat bHat`.
2. **Example 3.2 (`main.tex` lines 1146–1163)**: `3 × 3 × 3` partial tensor on `[2] × [2] × [3]`
   showing that a singular minimizer `a* = b* = (0, 0, 1)` leaves `‖𝒜̂ - a* ⊗ b* ⊗ c*‖ ≥ 4` even for
   perturbation `10⁻⁶`.
3. **Theorem 3.4 (`\label{th-appr-c}`, `\eqref{eq:c*-cleK}`)**: preservation of nonsingularity
   near `(aHat, bHat)` and local Lipschitz error bound `‖a* ⊗ b* ⊗ c* - 𝒜̂‖ ≤ C ‖δ𝒜‖_Ω`.

## Main declarations

- `exists_norm_kronOuterVec_sub_le` (Theorem 3.1).
- `ex32Omega`, `ex32HatVec`, `ex32Noise`, `ex32Tensor`, `ex32MinimizerVec`,
  `example_singular_minimizer_large_error` (Example 3.2).
- `exists_norm_rankOneTensor_sub_le` (Theorem 3.4).

## Source correspondence

Anchored to `main.tex` (`\label{sec:error}`, Example 3.2 at
lines 1146–1163).

## Formalization Notes

**Erratum (`\label{th-appr-ab}`, lines 920 and 1208)**: both theorems
require `(±aHat, ±bHat)` to be the unique common zeros of `\widehat{\Phi}` restricted to the unit
sphere product `unitSphereProd n₁ n₂` (`IsUniqueCommonZeroPhiOnSphere`), matching `main.tex`
line 1042.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_00398

/-! ### 1. Theorem 3.1: Biquadratic Minimizer Stability -/

section Theorem31
variable {n₁ n₂ n₃ : ℕ}

private theorem exists_local_kkt_branch
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃))
    (ha : ‖aHat‖ = 1) (hb : ‖bHat‖ = 1)
    (hrank : HasFullRankZ Ω aHat bHat cHat) :
    ∃ (φ : CubicTensor n₁ n₂ n₃ → KKTState n₁ n₂) (r_ift r_ball r_lip C₀ : ℝ),
      0 < r_ift ∧ 0 < r_ball ∧ 0 < r_lip ∧ 0 < C₀ ∧
      φ (rankOneTensor aHat bHat cHat) = (aHat, bHat, 0, 0) ∧
      (∀ ⦃𝒜' : CubicTensor n₁ n₂ n₃⦄ ⦃x : KKTState n₁ n₂⦄,
        𝒜' ∈ Metric.ball (rankOneTensor aHat bHat cHat) r_ift →
        x ∈ Metric.ball (aHat, bHat, 0, 0) r_ball →
        kktMap Ω 𝒜' x = 0 → x = φ 𝒜') ∧
      (∀ ⦃𝒜' : CubicTensor n₁ n₂ n₃⦄,
        𝒜' ∈ Metric.ball (rankOneTensor aHat bHat cHat) r_lip →
        ‖φ 𝒜' - φ (rankOneTensor aHat bHat cHat)‖ ≤
          C₀ * ‖𝒜' - rankOneTensor aHat bHat cHat‖) := by
  let 𝒜Hat := rankOneTensor aHat bHat cHat
  let xHat : KKTState n₁ n₂ := (aHat, bHat, 0, 0)
  obtain ⟨JEquiv, hJ_eq⟩ :
      ∃ e : KKTState n₁ n₂ ≃L[ℝ] KKTState n₁ n₂,
        e.toContinuousLinearMap = kktStateJacobian Ω aHat bHat cHat := by
    let hlinEquiv : KKTState n₁ n₂ ≃ₗ[ℝ] KKTState n₁ n₂ :=
      LinearEquiv.ofInjectiveEndo (kktStateJacobian Ω aHat bHat cHat).toLinearMap
        (kktStateJacobian_injective ha hb hrank)
    refine ⟨hlinEquiv.toContinuousLinearEquiv, ?_⟩
    refine ContinuousLinearMap.ext fun x ↦ rfl
  let f'u :=
    fderiv ℝ (fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦ kktMap Ω p.1 p.2) (𝒜Hat, xHat)
  have hstrict_all : HasStrictFDerivAt (fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦
      kktMap Ω p.1 p.2) f'u (𝒜Hat, xHat) :=
    (contDiff_kktMap Ω).hasStrictFDerivAt (by simp)
  have hcomp_deriv : HasFDerivAt (fun x ↦ kktMap Ω 𝒜Hat x)
      (f'u.comp ((0 : KKTState n₁ n₂ →L[ℝ] CubicTensor n₁ n₂ n₃).prod
        (ContinuousLinearMap.id ℝ (KKTState n₁ n₂)))) xHat :=
    (HasStrictFDerivAt.comp xHat hstrict_all
      ((hasStrictFDerivAt_const 𝒜Hat xHat).prodMk (hasStrictFDerivAt_id xHat))).hasFDerivAt
  have hinr_eq : f'u ∘SL ContinuousLinearMap.inr ℝ (CubicTensor n₁ n₂ n₃) (KKTState n₁ n₂) =
      JEquiv.toContinuousLinearMap := by
    rw [hJ_eq, ← hcomp_deriv.unique (hasFDerivAt_kktMap_state Ω aHat bHat cHat)]
    refine ContinuousLinearMap.ext fun dx ↦ rfl
  have hinv_inr :
      (f'u ∘SL ContinuousLinearMap.inr ℝ (CubicTensor n₁ n₂ n₃) (KKTState n₁ n₂)).IsInvertible :=
    ⟨JEquiv, hinr_eq.symm⟩
  generalize hφ_def : HasStrictFDerivAt.implicitFunctionOfProdDomain hstrict_all hinv_inr = φ
  have hφ_deriv := hφ_def ▸
    HasStrictFDerivAt.hasStrictFDerivAt_implicitFunctionOfProdDomain hstrict_all hinv_inr
  have hφ_eq := hφ_def ▸
    HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain hstrict_all hinv_inr
  rw [nhds_prod_eq,
    (Metric.nhds_basis_ball.prod Metric.nhds_basis_ball).eventually_iff] at hφ_eq
  obtain ⟨⟨r_ift, r_ball⟩, ⟨hr_ift_pos, hr_ball_pos⟩, hφ_ball⟩ := hφ_eq
  have hφ_center : φ 𝒜Hat = xHat :=
    (hφ_ball (x := (𝒜Hat, xHat))
      ⟨Metric.mem_ball_self hr_ift_pos, Metric.mem_ball_self hr_ball_pos⟩).mp rfl
  obtain ⟨C₀, hC₀_pos, hφ_lip⟩ := (hφ_deriv.isBigO_sub).exists_pos
  rw [Asymptotics.isBigOWith_iff, Metric.nhds_basis_ball.eventually_iff] at hφ_lip
  obtain ⟨r_lip, hr_lip_pos, hr_lip_spec⟩ := hφ_lip
  refine ⟨φ, r_ift, r_ball, r_lip, C₀, hr_ift_pos, hr_ball_pos, hr_lip_pos, hC₀_pos,
    hφ_center, ?_, ?_⟩
  · intro 𝒜' x h𝒜' hx hzero
    have hiff := hφ_ball (x := (𝒜', x)) ⟨h𝒜', hx⟩
    exact (hiff.mp (hzero.trans (kktMap_rankOneTensor_eq_zero cHat ha hb).symm)).symm
  · intro 𝒜' h𝒜'
    have hmem : (𝒜', 𝒜Hat) ∈ Metric.ball (𝒜Hat, 𝒜Hat) r_lip := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact h𝒜'
    exact hr_lip_spec (x := (𝒜', 𝒜Hat)) hmem

/-- **Theorem 3.1 (`\label{th-appr-ab}`, `main.tex` lines 917–1125)**: if `𝒜̂ = aHat ⊗ bHat ⊗ cHat`
with `‖aHat‖ = ‖bHat‖ = 1`, `HasFullRankZ Ω aHat bHat cHat`, and `(±aHat, ±bHat)` are the unique
common zeros of `\widehat{\Phi}` on `unitSphereProd n₁ n₂`, then there exist `η > 0` and `C₁ > 0`
such that whenever `tensorNormOn Ω (𝒜 - 𝒜̂) < η` and `(a*, b*)` minimizes `\eqref{pri-find-ab}`,
there exists `θ ∈ {-1, 1}` with `‖a* ⊗ b* - θ (aHat ⊗ bHat)‖ ≤ C₁ ‖𝒜 - 𝒜̂‖_Ω`. -/
theorem exists_norm_kronOuterVec_sub_le
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃))
    (ha : ‖aHat‖ = 1) (hb : ‖bHat‖ = 1)
    (hrank : HasFullRankZ Ω aHat bHat cHat)
    (huniq : IsUniqueCommonZeroPhiOnSphere Ω (rankOneTensor aHat bHat cHat) aHat bHat) :
    ∃ (η C₁ : ℝ), 0 < η ∧ 0 < C₁ ∧
      ∀ (𝒜 : CubicTensor n₁ n₂ n₃) (aStar : EuclideanSpace ℝ (Fin n₁))
        (bStar : EuclideanSpace ℝ (Fin n₂)),
        tensorNormOn Ω (𝒜 - rankOneTensor aHat bHat cHat) < η →
        IsBiquadMinimizer Ω 𝒜 aStar bStar →
        ∃ θ : ℝ, (θ = 1 ∨ θ = -1) ∧
          ‖Matrix.kronOuterVec aStar bStar - θ • Matrix.kronOuterVec aHat bHat‖ ≤
            C₁ * tensorNormOn Ω (𝒜 - rankOneTensor aHat bHat cHat) := by
  let 𝒜Hat := rankOneTensor aHat bHat cHat
  let xHat : KKTState n₁ n₂ := (aHat, bHat, 0, 0)
  obtain ⟨φ, r_ift, r_ball, r_lip, C₀, hr_ift_pos, hr_ball_pos, hr_lip_pos, hC₀_pos,
    hφ_center, hφ_unique, hφ_lip_at⟩ := exists_local_kkt_branch Ω aHat bHat cHat ha hb hrank
  have hmul_cont : Continuous fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
      EuclideanSpace ℝ (Fin n₂) ↦ kktMultipliers Ω p.1 p.2.1 p.2.2 :=
    (contDiff_kktMultipliers Ω).continuous
  have hmul_nhds : ∀ᶠ p in nhds (𝒜Hat, (aHat, bHat)),
      ‖kktMultipliers Ω p.1 p.2.1 p.2.2 - (0, 0)‖ < r_ball / 2 := by
    have h0 : kktMultipliers Ω 𝒜Hat aHat bHat = (0, 0) :=
      kktMultipliers_rankOneTensor_eq_zero Ω aHat bHat cHat
    simpa only [dist_eq_norm, h0] using (hmul_cont.tendsto (𝒜Hat, (aHat, bHat))).eventually
      (Metric.ball_mem_nhds (kktMultipliers Ω 𝒜Hat aHat bHat) (half_pos hr_ball_pos))
  rw [nhds_prod_eq, nhds_prod_eq,
    (Metric.nhds_basis_ball.prod
      (Metric.nhds_basis_ball.prod Metric.nhds_basis_ball)).eventually_iff] at hmul_nhds
  obtain ⟨⟨r_mul, δ₁, δ₂⟩, ⟨hr_mul_pos, hδ₁_pos, hδ₂_pos⟩, hmul_ball⟩ := hmul_nhds
  set δ : ℝ := min (min δ₁ δ₂) (r_ball / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (half_pos hr_ball_pos)
  let Nδ : Set (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    {x | ∃ (s₁ s₂ : ℝ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ‖x.1 - s₁ • aHat‖ < δ ∧ ‖x.2 - s₂ • bHat‖ < δ}
  have hNδ_open : IsOpen Nδ := by
    have : Nδ = ⋃ (s : ({1, -1} : Finset ℝ) × ({1, -1} : Finset ℝ)),
        (Metric.ball (s.1.1 • aHat) δ ×ˢ Metric.ball (s.2.1 • bHat) δ) := by
      ext ⟨a, b⟩
      simp only [Nδ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Metric.mem_ball,
        dist_eq_norm, Prod.exists, Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨s₁, s₂, hs₁, hs₂, ha', hb'⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, ha', hb'⟩,
        fun ⟨s₁, hs₁, s₂, hs₂, ha', hb'⟩ ↦ ⟨s₁, s₂, hs₁, hs₂, ha', hb'⟩⟩
    rw [this]
    exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
  let K : Set (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) := unitSphereProd n₁ n₂ \ Nδ
  have hK_comp : IsCompact K := (isCompact_unitSphereProd n₁ n₂).diff hNδ_open
  have hK_pos : ∀ x ∈ K, 0 < biquadObj Ω 𝒜Hat x.1 x.2 := by
    intro ⟨a, b⟩ ⟨hsph, hnot⟩
    rw [lt_iff_le_and_ne]
    refine ⟨biquadObj_nonneg Ω 𝒜Hat a b, fun h0 ↦ hnot ?_⟩
    have hzero : IsCommonZeroPhi Ω 𝒜Hat a b := isCommonZeroPhi_iff_biquadObj_eq_zero.mpr h0.symm
    rcases fourSignOrbit_iff.mp (isUniqueCommonZeroPhiOnSphere_iff.mp huniq a b hsph hzero) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [hδ_pos], by simp [hδ_pos]⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp [hδ_pos], by simp [hδ_pos]⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp [hδ_pos], by simp [hδ_pos]⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp [hδ_pos], by simp [hδ_pos]⟩
  obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε > 0, ∀ x ∈ K, ε ≤ biquadObj Ω 𝒜Hat x.1 x.2 := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀min⟩ :=
        hK_comp.exists_isMinOn hKne (continuous_biquadObj_pair Ω 𝒜Hat).continuousOn
      exact ⟨biquadObj Ω 𝒜Hat x₀.1 x₀.2, hK_pos x₀ hx₀K, fun x hx ↦ hx₀min hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
  have hF_unif : ∀ᶠ 𝒜' in nhds 𝒜Hat, ∀ x ∈ unitSphereProd n₁ n₂,
      |biquadObj Ω 𝒜' x.1 x.2 - biquadObj Ω 𝒜Hat x.1 x.2| < ε / 4 := by
    have hcont : Continuous fun p : CubicTensor n₁ n₂ n₃ ×
        (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ↦
        |biquadObj Ω p.1 p.2.1 p.2.2 - biquadObj Ω 𝒜Hat p.2.1 p.2.2| :=
      ((continuous_biquadObj Ω).sub
        ((continuous_biquadObj_pair Ω 𝒜Hat).comp continuous_snd)).abs
    have hopen : IsOpen {p : CubicTensor n₁ n₂ n₃ ×
        (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) |
        |biquadObj Ω p.1 p.2.1 p.2.2 - biquadObj Ω 𝒜Hat p.2.1 p.2.2| < ε / 4} :=
      isOpen_lt hcont continuous_const
    have hsub : ({𝒜Hat} : Set (CubicTensor n₁ n₂ n₃)) ×ˢ unitSphereProd n₁ n₂ ⊆
        {p | |biquadObj Ω p.1 p.2.1 p.2.2 - biquadObj Ω 𝒜Hat p.2.1 p.2.2| < ε / 4} := by
      rintro ⟨𝒜', x⟩ ⟨rfl, _⟩; simp only [Set.mem_ofPred_eq, sub_self, abs_zero]; linarith
    obtain ⟨U, V, hU, _, h𝒜HatU, hSphV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_unitSphereProd n₁ n₂) hopen hsub
    refine Filter.mem_of_superset (hU.mem_nhds (h𝒜HatU rfl)) fun 𝒜' h𝒜' x hx ↦ ?_
    exact hUV (Set.mk_mem_prod h𝒜' (hSphV hx))
  rw [Metric.nhds_basis_ball.eventually_iff] at hF_unif
  obtain ⟨r_obj, hr_obj_pos, hr_obj_spec⟩ := hF_unif
  set η : ℝ := min (min r_obj r_ift) (min r_lip r_mul)
  have hη_pos : 0 < η := lt_min (lt_min hr_obj_pos hr_ift_pos) (lt_min hr_lip_pos hr_mul_pos)
  set C₁ : ℝ := max (2 * C₀) 1
  refine ⟨η, C₁, hη_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro 𝒜 aStar bStar h𝒜_lt hmin
  let 𝒜' : CubicTensor n₁ n₂ n₃ := restrictTensor Ω 𝒜 + (𝒜Hat - restrictTensor Ω 𝒜Hat)
  have hdiff_eq : 𝒜' - 𝒜Hat = restrictTensor Ω (𝒜 - 𝒜Hat) := by
    simp only [𝒜', restrictTensor_sub]; abel
  have hnorm_diff : ‖𝒜' - 𝒜Hat‖ = tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    rw [hdiff_eq, tensorNormOn_eq_norm_restrictTensor]
  have hdist_𝒜' : dist 𝒜' 𝒜Hat < η := by rw [dist_eq_norm, hnorm_diff]; exact h𝒜_lt
  have hobj_eq (a b) : biquadObj Ω 𝒜' a b = biquadObj Ω 𝒜 a b := by
    rw [biquadObj_eq_restrictTensor Ω 𝒜', biquadObj_eq_restrictTensor Ω 𝒜]
    congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [𝒜', restrictTensor_apply, ht]
  have hmin' : IsBiquadMinimizer Ω 𝒜' aStar bStar := by
    rw [isBiquadMinimizer_iff] at hmin ⊢
    exact ⟨hmin.1, fun a b hab ↦ by rw [hobj_eq, hobj_eq]; exact hmin.2 a b hab⟩
  obtain ⟨hsph_star', hmin_le'⟩ := isBiquadMinimizer_iff.mp hmin'
  have hmem_Nδ : (aStar, bStar) ∈ Nδ := by
    by_contra hnot
    have hK : (aStar, bStar) ∈ K := ⟨hsph_star', hnot⟩
    have h1 := hr_obj_spec (lt_of_lt_of_le hdist_𝒜' (le_trans (min_le_left _ _) (min_le_left _ _)))
      (aStar, bStar) hsph_star'
    have h2 := hr_obj_spec (lt_of_lt_of_le hdist_𝒜' (le_trans (min_le_left _ _) (min_le_left _ _)))
      (aHat, bHat) (mem_unitSphereProd_iff.mpr ⟨ha, hb⟩)
    have h3 : biquadObj Ω 𝒜Hat aHat bHat = 0 := by simp [𝒜Hat]
    have h4 := hε_le (aStar, bStar) hK
    have h5 := hmin_le' aHat bHat (mem_unitSphereProd_iff.mpr ⟨ha, hb⟩)
    rw [abs_sub_lt_iff] at h1 h2
    linarith
  rcases hmem_Nδ with ⟨s₁, s₂, hs₁, hs₂, ha_near, hb_near⟩
  let aAligned : EuclideanSpace ℝ (Fin n₁) := s₁ • aStar
  let bAligned : EuclideanSpace ℝ (Fin n₂) := s₂ • bStar
  have ha_aligned_near : ‖aAligned - aHat‖ < δ := by
    rcases hs₁ with rfl | rfl
    · simpa [aAligned] using ha_near
    · have : (-1 : ℝ) • aStar - aHat = (-1 : ℝ) • (aStar - (-1 : ℝ) • aHat) := by module
      rw [show aAligned = (-1 : ℝ) • aStar from rfl, this, norm_smul, Real.norm_eq_abs]
      simpa using ha_near
  have hb_aligned_near : ‖bAligned - bHat‖ < δ := by
    rcases hs₂ with rfl | rfl
    · simpa [bAligned] using hb_near
    · have : (-1 : ℝ) • bStar - bHat = (-1 : ℝ) • (bStar - (-1 : ℝ) • bHat) := by module
      rw [show bAligned = (-1 : ℝ) • bStar from rfl, this, norm_smul, Real.norm_eq_abs]
      simpa using hb_near
  have hmin_aligned : IsBiquadMinimizer Ω 𝒜' aAligned bAligned := by
    have h1 : IsBiquadMinimizer Ω 𝒜' aAligned bStar := by
      rcases hs₁ with rfl | rfl
      · simpa [aAligned] using hmin'
      · simpa [aAligned] using isBiquadMinimizer_neg_left.mpr hmin'
    rcases hs₂ with rfl | rfl
    · simpa [bAligned] using h1
    · simpa [bAligned] using isBiquadMinimizer_neg_right.mpr h1
  let lam := kktMultipliers Ω 𝒜' aAligned bAligned
  let xAligned : KKTState n₁ n₂ := (aAligned, bAligned, lam.1, lam.2)
  have hlam_small : ‖lam - (0, 0)‖ < r_ball / 2 := by
    have hmem_prod : (𝒜', (aAligned, bAligned)) ∈
        Metric.ball 𝒜Hat r_mul ×ˢ (Metric.ball aHat δ₁ ×ˢ Metric.ball bHat δ₂) :=
      ⟨lt_of_lt_of_le hdist_𝒜' (le_trans (min_le_right _ _) (min_le_right _ _)),
       lt_of_lt_of_le ha_aligned_near (le_trans (min_le_left _ _) (min_le_left _ _)),
       lt_of_lt_of_le hb_aligned_near (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    exact hmul_ball hmem_prod
  have hx_ball : xAligned ∈ Metric.ball xHat r_ball := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have hmul_norm : dist (lam.1, lam.2) (0, 0) < r_ball / 2 := by
      simpa [dist_eq_norm] using hlam_small
    rw [Prod.dist_eq] at hmul_norm
    have ha_lt : ‖aAligned - aHat‖ < r_ball / 2 :=
      lt_of_lt_of_le ha_aligned_near (min_le_right _ _)
    have hb_lt : ‖bAligned - bHat‖ < r_ball / 2 :=
      lt_of_lt_of_le hb_aligned_near (min_le_right _ _)
    have hmax1 : max ‖aAligned - aHat‖
        (max ‖bAligned - bHat‖ (max (dist lam.1 0) (dist lam.2 0))) < r_ball / 2 :=
      max_lt ha_lt (max_lt hb_lt hmul_norm)
    linarith
  have h𝒜'_ball : 𝒜' ∈ Metric.ball 𝒜Hat r_ift :=
    lt_of_lt_of_le hdist_𝒜' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx_eq_φ : xAligned = φ 𝒜' :=
    hφ_unique h𝒜'_ball hx_ball (kktMap_eq_zero_of_isBiquadMinimizer hmin_aligned)
  have hlip : ‖xAligned - xHat‖ ≤ C₀ * ‖𝒜' - 𝒜Hat‖ := by
    have h := hφ_lip_at
      (lt_of_lt_of_le hdist_𝒜' (le_trans (min_le_right _ _) (min_le_left _ _)))
    rwa [hφ_center, ← hx_eq_φ] at h
  have ha_lip : ‖aAligned - aHat‖ ≤ C₀ * ‖𝒜' - 𝒜Hat‖ := by
    have h1 : ‖aAligned - aHat‖ ≤ ‖xAligned - xHat‖ := by
      simp [xAligned, xHat, Prod.norm_def]
    exact h1.trans hlip
  have hb_lip : ‖bAligned - bHat‖ ≤ C₀ * ‖𝒜' - 𝒜Hat‖ := by
    have h1 : ‖bAligned - bHat‖ ≤ ‖xAligned - xHat‖ := by
      have h2 : ‖bAligned - bHat‖ ≤ ‖(bAligned, lam.1, lam.2) - (bHat, (0 : ℝ), (0 : ℝ))‖ := by
        simp [Prod.norm_def]
      have h3 : ‖(bAligned, lam.1, lam.2) - (bHat, (0 : ℝ), (0 : ℝ))‖ ≤ ‖xAligned - xHat‖ := by
        simp [xAligned, xHat, Prod.norm_def]
      exact h2.trans h3
    exact h1.trans hlip
  have hb_aligned_norm : ‖bAligned‖ = 1 :=
    (mem_unitSphereProd_iff.mp (isBiquadMinimizer_iff.mp hmin_aligned).1).2
  have hkron_aligned : ‖Matrix.kronOuterVec aAligned bAligned - Matrix.kronOuterVec aHat bHat‖ ≤
      C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    calc ‖Matrix.kronOuterVec aAligned bAligned - Matrix.kronOuterVec aHat bHat‖
      _ ≤ ‖aAligned - aHat‖ * ‖bAligned‖ + ‖aHat‖ * ‖bAligned - bHat‖ :=
            kronOuterVec_sub_kronOuterVec_norm_le aAligned aHat bAligned bHat
      _ = ‖aAligned - aHat‖ + ‖bAligned - bHat‖ := by rw [hb_aligned_norm, ha, mul_one, one_mul]
      _ ≤ C₀ * ‖𝒜' - 𝒜Hat‖ + C₀ * ‖𝒜' - 𝒜Hat‖ := add_le_add ha_lip hb_lip
      _ = (2 * C₀) * tensorNormOn Ω (𝒜 - 𝒜Hat) := by rw [hnorm_diff]; ring
      _ ≤ C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (tensorNormOn_nonneg Ω _)
  let θ : ℝ := s₁ * s₂
  have hθ : θ = 1 ∨ θ = -1 := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num [θ]
  have hθ_sq : θ * θ = 1 := by rcases hθ with h | h <;> rw [h] <;> norm_num
  have hkron_rel : Matrix.kronOuterVec aAligned bAligned = θ • Matrix.kronOuterVec aStar bStar := by
    ext p; simp [aAligned, bAligned, θ]; ring
  have hkron_eq : Matrix.kronOuterVec aStar bStar - θ • Matrix.kronOuterVec aHat bHat =
      θ • (Matrix.kronOuterVec aAligned bAligned - Matrix.kronOuterVec aHat bHat) := by
    rw [hkron_rel, smul_sub, smul_smul, hθ_sq, one_smul]
  refine ⟨θ, hθ, ?_⟩
  rw [hkron_eq, norm_smul, Real.norm_eq_abs,
    show |θ| = 1 by rcases hθ with h | h <;> rw [h] <;> norm_num, one_mul]
  exact hkron_aligned

end Theorem31

/-! ### 2. Example 3.2 (`main.tex` lines 1146–1163): Singular Minimizer Counterexample -/

section Example32

/-- Observed index set `Ω = [2] × [2] × [3]` (0-indexed: `i < 2, j < 2`) in Example 3.2. -/
def ex32Omega : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun t ↦ t.1.1 < 2 ∧ t.2.1.1 < 2

theorem card_ex32Omega : ex32Omega.card = 12 := by decide

/-- Ground-truth factor vector `(1, 1, 1) ∈ ℝ³` in Example 3.2. -/
noncomputable def ex32HatVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, 1]

/-- Perturbation tensor `δ𝒜` with `δ𝒜_{ijk} = 10⁻⁶` on `ex32Omega` and `0` elsewhere. -/
noncomputable def ex32Noise : CubicTensor 3 3 3 :=
  mkCubicTensor fun i j k ↦ if (i, j, k) ∈ ex32Omega then (10 : ℝ) ^ (-6 : ℝ) else 0

/-- Observed noisy tensor `𝒜 = aHat ⊗ bHat ⊗ cHat + δ𝒜` in Example 3.2. -/
noncomputable def ex32Tensor : CubicTensor 3 3 3 :=
  rankOneTensor ex32HatVec ex32HatVec ex32HatVec + ex32Noise

/-- Singular minimizer vector `a* = b* = (0, 0, 1) ∈ ℝ³` in Example 3.2. -/
noncomputable def ex32MinimizerVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- **Example 3.2 (`main.tex` lines 1146–1163)**: for `𝒜 ∈ ℝ^{3×3×3}` observed on
`Ω = [2] × [2] × [3]` with `𝒜_{ijk} = 1 + 10⁻⁶` on `Ω`:
1. `(a*, b*) = (e₂, e₂)` is a global minimizer of `\eqref{pri-find-ab}` with objective `0`.
2. `(a*, b*)` is singular (`IsSingularPair ex32Omega ex32MinimizerVec ex32MinimizerVec`), and
   `lsObjective ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec c = 12 (1 + 10⁻⁶)²` for all
   `c ∈ ℝ³`.
3. For every `c* ∈ ℝ³`, `‖𝒜̂ - a* ⊗ b* ⊗ c*‖ ≥ 4`, even though `‖δ𝒜‖_Ω = √12 · 10⁻⁶ < 1`. -/
theorem example_singular_minimizer_large_error :
    IsBiquadMinimizer ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec ∧
      biquadObj ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec = 0 ∧
      biquadOptVal ex32Omega ex32Tensor = 0 ∧
      IsSingularPair ex32Omega ex32MinimizerVec ex32MinimizerVec ∧
      (∀ c : EuclideanSpace ℝ (Fin 3),
        lsObjective ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec c =
          12 * (1 + (10 : ℝ) ^ (-6 : ℝ)) ^ 2) ∧
      tensorNormOn ex32Omega ex32Noise < 1 ∧
      ∀ cStar : EuclideanSpace ℝ (Fin 3),
        4 ≤ ‖rankOneTensor ex32HatVec ex32HatVec ex32HatVec -
          rankOneTensor ex32MinimizerVec ex32MinimizerVec cStar‖ := by
  have hnorm_min : ‖ex32MinimizerVec‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ex32MinimizerVec, Fin.sum_univ_three]
  have hhat_coord (i : Fin 3) : ex32HatVec.ofLp i = 1 := by fin_cases i <;> rfl
  have hzero_on_omega {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ ex32Omega) :
      ex32MinimizerVec.ofLp t.1 = 0 ∨ ex32MinimizerVec.ofLp t.2.1 = 0 := by
    rcases t with ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [ex32Omega, ex32MinimizerVec]
  have hobj : biquadObj ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec = 0 := by
    rw [biquadObj_def]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hp := mem_slicePairs_iff.mp (mem_sliceOrderedPairs_iff.mp hpq).1
    have hq := mem_slicePairs_iff.mp (mem_sliceOrderedPairs_iff.mp hpq).2.1
    have hp0 : ex32MinimizerVec.ofLp pq.1.1 * ex32MinimizerVec.ofLp pq.1.2 = 0 := by
      rcases hzero_on_omega hp with h | h <;> simp [h]
    have hq0 : ex32MinimizerVec.ofLp pq.2.1 * ex32MinimizerVec.ofLp pq.2.2 = 0 := by
      rcases hzero_on_omega hq with h | h <;> simp [h]
    simp [phiVal_def, hp0, hq0]
  have hmin : IsBiquadMinimizer ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec := by
    rw [isBiquadMinimizer_iff]
    refine ⟨mem_unitSphereProd_iff.mpr ⟨hnorm_min, hnorm_min⟩, fun a b _ ↦ ?_⟩
    rw [hobj]
    exact biquadObj_nonneg ex32Omega ex32Tensor a b
  have hopt : biquadOptVal ex32Omega ex32Tensor = 0 :=
    (isBiquadMinimizer_iff_biquadOptVal_eq.mp hmin).2.symm.trans hobj
  have hsing : IsSingularPair ex32Omega ex32MinimizerVec ex32MinimizerVec := by
    refine ⟨fun h ↦ by simp [h] at hnorm_min, fun h ↦ by simp [h] at hnorm_min, 0, fun p hp ↦ ?_⟩
    rcases hzero_on_omega (mem_slicePairs_iff.mp hp) with h | h <;> simp [h]
  have hls (c : EuclideanSpace ℝ (Fin 3)) :
      lsObjective ex32Omega ex32Tensor ex32MinimizerVec ex32MinimizerVec c =
        12 * (1 + (10 : ℝ) ^ (-6 : ℝ)) ^ 2 := by
    rw [lsObjective_eq_tensorNormOn_sq, tensorNormOn_sq]
    have hterm : ∀ t ∈ ex32Omega,
        ((ex32Tensor - rankOneTensor ex32MinimizerVec ex32MinimizerVec c).ofLp t) ^ 2 =
          (1 + (10 : ℝ) ^ (-6 : ℝ)) ^ 2 := by
      rintro ⟨i, j, k⟩ ht
      have ht0 : ex32MinimizerVec.ofLp i * ex32MinimizerVec.ofLp j = 0 := by
        rcases hzero_on_omega ht with h | h <;> simp [h]
      simp [ex32Tensor, ex32Noise, mkCubicTensor_apply, hhat_coord, ht0, ht]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ex32Omega, nsmul_eq_mul]
    norm_num
  have hnoise_lt : tensorNormOn ex32Omega ex32Noise < 1 := by
    rw [← sq_lt_sq₀ (tensorNormOn_nonneg _ _) zero_le_one, one_pow, tensorNormOn_sq]
    have hterm : ∀ t ∈ ex32Omega, (ex32Noise.ofLp t) ^ 2 = ((10 : ℝ) ^ (-6 : ℝ)) ^ 2 := by
      rintro ⟨i, j, k⟩ ht; simp [ex32Noise, mkCubicTensor_apply, ht]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ex32Omega, nsmul_eq_mul]
    have h10 : (10 : ℝ) ^ (-6 : ℝ) ≤ 1 / 10 := by
      rw [show (1 / 10 : ℝ) = (10 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h10_nonneg : (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℝ) := by positivity
    have h10sq : ((10 : ℝ) ^ (-6 : ℝ)) ^ 2 ≤ 1 / 100 := by nlinarith
    norm_num
  refine ⟨hmin, hobj, hopt, hsing, hls, hnoise_lt, fun cStar ↦ ?_⟩
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  let S₀ : Finset (Fin 3 × Fin 3 × Fin 3) :=
    Finset.univ.filter fun t ↦ ¬ (t.1 = 2 ∧ t.2.1 = 2)
  have hcardS₀ : S₀.card = 24 := by decide
  have hge : ∑ t ∈ S₀, ((rankOneTensor ex32HatVec ex32HatVec ex32HatVec -
      rankOneTensor ex32MinimizerVec ex32MinimizerVec cStar).ofLp t) ^ 2 ≤
      ∑ t : Fin 3 × Fin 3 × Fin 3, ((rankOneTensor ex32HatVec ex32HatVec ex32HatVec -
        rankOneTensor ex32MinimizerVec ex32MinimizerVec cStar).ofLp t) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀) fun _ _ _ ↦ sq_nonneg _
  have hS₀_sum : ∑ t ∈ S₀, ((rankOneTensor ex32HatVec ex32HatVec ex32HatVec -
      rankOneTensor ex32MinimizerVec ex32MinimizerVec cStar).ofLp t) ^ 2 = 24 := by
    have hterm : ∀ t ∈ S₀, ((rankOneTensor ex32HatVec ex32HatVec ex32HatVec -
        rankOneTensor ex32MinimizerVec ex32MinimizerVec cStar).ofLp t) ^ 2 = 1 := by
      rintro ⟨i, j, k⟩ ht
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at ht
      have ht0 : ex32MinimizerVec.ofLp i * ex32MinimizerVec.ofLp j = 0 := by
        rcases ht with h1 | h2
        · have : ex32MinimizerVec.ofLp i = 0 := by fin_cases i <;> simp_all [ex32MinimizerVec]
          simp [this]
        · have : ex32MinimizerVec.ofLp j = 0 := by fin_cases j <;> simp_all [ex32MinimizerVec]
          simp [this]
      simp [PiLp.sub_apply, rankOneTensor_apply, hhat_coord, ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardS₀, nsmul_eq_mul]
    norm_num
  linarith [show (4 : ℝ) ^ 2 ≤ 24 by norm_num]

end Example32

/-! ### 3. Theorem 3.4: Rank-1 Tensor Retrieval Error Bound -/

section Theorem34
variable {n₁ n₂ n₃ : ℕ}

/-- **Theorem 3.4 (`\label{th-appr-c}`, `main.tex` lines 1205–1307)**: under the hypotheses of
Theorem 3.1 together with `IsNonsingularPair Ω aHat bHat` and `∀ k, cHat_k ≠ 0`, there exist
`η > 0` and `C > 0` such that whenever `tensorNormOn Ω (𝒜 - 𝒜̂) < η` and `(a*, b*)` minimizes
`\eqref{pri-find-ab}`, `(a*, b*)` is nonsingular (`IsNonsingularPair Ω a* b*`) and the retrieved
least-squares vector `c* = leastSquaresC Ω 𝒜 a* b*` satisfies
`‖a* ⊗ b* ⊗ c* - aHat ⊗ bHat ⊗ cHat‖ ≤ C ‖𝒜 - 𝒜̂‖_Ω`. -/
theorem exists_norm_rankOneTensor_sub_le
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃))
    (ha : ‖aHat‖ = 1) (hb : ‖bHat‖ = 1)
    (hrank : HasFullRankZ Ω aHat bHat cHat)
    (huniq : IsUniqueCommonZeroPhiOnSphere Ω (rankOneTensor aHat bHat cHat) aHat bHat)
    (hns : IsNonsingularPair Ω aHat bHat)
    (_hc : ∀ k : Fin n₃, cHat.ofLp k ≠ 0) :
    ∃ (η C : ℝ), 0 < η ∧ 0 < C ∧
      ∀ (𝒜 : CubicTensor n₁ n₂ n₃) (aStar : EuclideanSpace ℝ (Fin n₁))
        (bStar : EuclideanSpace ℝ (Fin n₂)),
        tensorNormOn Ω (𝒜 - rankOneTensor aHat bHat cHat) < η →
        IsBiquadMinimizer Ω 𝒜 aStar bStar →
        IsNonsingularPair Ω aStar bStar ∧
          ‖rankOneTensor aStar bStar (leastSquaresC Ω 𝒜 aStar bStar) -
            rankOneTensor aHat bHat cHat‖ ≤
            C * tensorNormOn Ω (𝒜 - rankOneTensor aHat bHat cHat) := by
  let 𝒜Hat := rankOneTensor aHat bHat cHat
  obtain ⟨η₁, C₁, hη₁_pos, hC₁_pos, hthm31⟩ :=
    exists_norm_kronOuterVec_sub_le Ω aHat bHat cHat ha hb hrank huniq
  have hsp_pos := (isNonsingularPair_iff_pos_sliceProdNormSq.mp hns).2.2
  let wNorm (k : Fin n₃) : ℝ := √(sliceProdNormSq Ω k aHat bHat)
  have hwNorm_pos (k : Fin n₃) : 0 < wNorm k := Real.sqrt_pos.mpr (hsp_pos k)
  let K_slice (k : Fin n₃) : ℝ := 2 * (1 + |cHat.ofLp k| * C₁) / wNorm k
  have hK_nonneg (k : Fin n₃) : 0 ≤ K_slice k := by
    have : 0 ≤ 1 + |cHat.ofLp k| * C₁ := by positivity
    exact div_nonneg (by positivity) (hwNorm_pos k).le
  let C₂ : ℝ := √(n₃ : ℝ) * ∑ k : Fin n₃, K_slice k
  let η₂ : ℝ := 1 / (1 + ∑ k : Fin n₃, (2 * C₁ / wNorm k))
  have hη₂_pos : 0 < η₂ := by
    have : 0 ≤ ∑ k : Fin n₃, (2 * C₁ / wNorm k) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (by positivity) (hwNorm_pos k).le
    positivity
  set η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
  set C : ℝ := max (C₁ * (‖cHat‖ + C₂ * η) + C₂) 1
  refine ⟨η, C, hη_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro 𝒜 aStar bStar h𝒜_lt hmin
  obtain ⟨hsph_star, _⟩ := isBiquadMinimizer_iff.mp hmin
  obtain ⟨ha_star_norm, hb_star_norm⟩ := mem_unitSphereProd_iff.mp hsph_star
  obtain ⟨θ, hθ, hkron_θ⟩ :=
    hthm31 𝒜 aStar bStar (lt_of_lt_of_le h𝒜_lt (min_le_left _ _)) hmin
  let aAligned : EuclideanSpace ℝ (Fin n₁) := θ • aStar
  have hkron_aligned : ‖Matrix.kronOuterVec aAligned bStar - Matrix.kronOuterVec aHat bHat‖ ≤
      C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    have heq : Matrix.kronOuterVec aAligned bStar - Matrix.kronOuterVec aHat bHat =
        θ • (Matrix.kronOuterVec aStar bStar - θ • Matrix.kronOuterVec aHat bHat) := by
      have hθ_sq : θ * θ = 1 := by rcases hθ with h | h <;> rw [h] <;> norm_num
      ext p; simp only [aAligned, PiLp.sub_apply, PiLp.smul_apply, Matrix.kronOuterVec_apply,
        smul_eq_mul]
      calc (θ * aStar.ofLp p.1) * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2
        _ = θ * (aStar.ofLp p.1 * bStar.ofLp p.2) - (θ * θ) * (aHat.ofLp p.1 * bHat.ofLp p.2) := by
              rw [hθ_sq]; ring
        _ = θ * (aStar.ofLp p.1 * bStar.ofLp p.2 - θ * (aHat.ofLp p.1 * bHat.ofLp p.2)) := by
              ring
    rw [heq, norm_smul, Real.norm_eq_abs,
      show |θ| = 1 by rcases hθ with h | h <;> rw [h] <;> norm_num, one_mul]
    exact hkron_θ
  have hdw_norm (k : Fin n₃) :
      √(∑ p ∈ slicePairs Ω k,
        (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2) ≤
        C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    have hle : ∑ p ∈ slicePairs Ω k,
        (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2 ≤
        ‖Matrix.kronOuterVec aAligned bStar - Matrix.kronOuterVec aHat bHat‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact (Real.sqrt_le_sqrt hle).trans
      ((Real.sqrt_sq (norm_nonneg _)).le.trans hkron_aligned)
  have hdv_norm (k : Fin n₃) :
      √(∑ p ∈ slicePairs Ω k, (𝒜.ofLp (p.1, p.2, k) - 𝒜Hat.ofLp (p.1, p.2, k)) ^ 2) ≤
        tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    simpa [sliceNormOn_def] using sliceNormOn_le_tensorNormOn Ω (𝒜 - 𝒜Hat) k
  have hsp_aligned (k : Fin n₃) :
      (1 / 2 : ℝ) * wNorm k ≤ √(sliceProdNormSq Ω k aAligned bStar) := by
    have htri : wNorm k ≤ √(sliceProdNormSq Ω k aAligned bStar) +
        √(∑ p ∈ slicePairs Ω k,
          (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2) := by
      let u1 : EuclideanSpace ℝ (slicePairs Ω k) :=
        WithLp.toLp 2 fun p ↦ aAligned.ofLp p.1.1 * bStar.ofLp p.1.2
      let u2 : EuclideanSpace ℝ (slicePairs Ω k) :=
        WithLp.toLp 2 fun p ↦ aHat.ofLp p.1.1 * bHat.ofLp p.1.2
      have hu2 : ‖u2‖ = wNorm k := by
        dsimp only [wNorm, u2]
        rw [sliceProdNormSq_def, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        congr 1; exact Finset.sum_coe_sort (slicePairs Ω k) fun p ↦
          (aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2
      have hu1 : ‖u1‖ = √(sliceProdNormSq Ω k aAligned bStar) := by
        dsimp only [u1]
        rw [sliceProdNormSq_def, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        congr 1; exact Finset.sum_coe_sort (slicePairs Ω k) fun p ↦
          (aAligned.ofLp p.1 * bStar.ofLp p.2) ^ 2
      have hdiff : ‖u2 - u1‖ = √(∑ p ∈ slicePairs Ω k,
          (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2) := by
        dsimp only [u1, u2]
        rw [EuclideanSpace.norm_eq]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        congr 1
        rw [Finset.sum_coe_sort (slicePairs Ω k) fun p ↦
          (aHat.ofLp p.1 * bHat.ofLp p.2 - aAligned.ofLp p.1 * bStar.ofLp p.2) ^ 2]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [← hu2, ← hu1, ← hdiff]
      linarith [norm_sub_norm_le u2 u1]
    have hsmall : √(∑ p ∈ slicePairs Ω k,
        (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2) ≤
        (1 / 2 : ℝ) * wNorm k := by
      have h1 : C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) ≤ C₁ * η₂ :=
        mul_le_mul_of_nonneg_left
          (le_of_lt (lt_of_lt_of_le h𝒜_lt (min_le_right _ _))) hC₁_pos.le
      have h2 : 2 * C₁ / wNorm k ≤ 1 + ∑ k' : Fin n₃, (2 * C₁ / wNorm k') :=
        le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun k' _ ↦ div_nonneg (by positivity) (hwNorm_pos k').le)
            (Finset.mem_univ k))
      have h3 : C₁ * η₂ ≤ (1 / 2 : ℝ) * wNorm k := by
        rw [div_le_iff₀ (hwNorm_pos k)] at h2
        have hpos_den : 0 < 1 + ∑ k' : Fin n₃, (2 * C₁ / wNorm k') := by
          have : 0 ≤ ∑ k' : Fin n₃, (2 * C₁ / wNorm k') :=
            Finset.sum_nonneg fun k' _ ↦ div_nonneg (by positivity) (hwNorm_pos k').le
          positivity
        simp only [η₂, mul_one_div, div_le_iff₀ hpos_den]
        linarith
      exact (hdw_norm k).trans (h1.trans h3)
    linarith
  have hns_aligned : IsNonsingularPair Ω aAligned bStar := by
    rw [isNonsingularPair_iff_pos_sliceProdNormSq]
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · intro h0
      have ha_norm : ‖aAligned‖ = 1 := by
        rcases hθ with rfl | rfl <;> simp [aAligned, ha_star_norm]
      simp [h0] at ha_norm
    · intro h0
      simp [h0] at hb_star_norm
    · have hpos_sqrt : 0 < √(sliceProdNormSq Ω k aAligned bStar) :=
        lt_of_lt_of_le (by linarith [hwNorm_pos k]) (hsp_aligned k)
      exact Real.sqrt_pos.mp hpos_sqrt
  have hns_star : IsNonsingularPair Ω aStar bStar := by
    rcases hθ with rfl | rfl
    · simpa [aAligned] using hns_aligned
    · rw [show aStar = -aAligned by simp [aAligned]]
      exact isNonsingularPair_neg_left.mpr hns_aligned
  let c' : EuclideanSpace ℝ (Fin n₃) := leastSquaresC Ω 𝒜 aAligned bStar
  have hc_slice (k : Fin n₃) :
      |c'.ofLp k - cHat.ofLp k| ≤ K_slice k * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    have hsp_pos_k : 0 < sliceProdNormSq Ω k aAligned bStar :=
      (isNonsingularPair_iff_pos_sliceProdNormSq.mp hns_aligned).2.2 k
    let wVec : EuclideanSpace ℝ (slicePairs Ω k) :=
      WithLp.toLp 2 fun p ↦ aAligned.ofLp p.1.1 * bStar.ofLp p.1.2
    let rVec : EuclideanSpace ℝ (slicePairs Ω k) :=
      WithLp.toLp 2 fun p ↦
        (𝒜.ofLp (p.1.1, p.1.2, k) - 𝒜Hat.ofLp (p.1.1, p.1.2, k)) -
          cHat.ofLp k * (aAligned.ofLp p.1.1 * bStar.ofLp p.1.2 - aHat.ofLp p.1.1 * bHat.ofLp p.1.2)
    have hwVec_norm : ‖wVec‖ = √(sliceProdNormSq Ω k aAligned bStar) := by
      dsimp only [wVec]
      rw [sliceProdNormSq_def, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1; exact Finset.sum_coe_sort (slicePairs Ω k) fun p ↦
        (aAligned.ofLp p.1 * bStar.ofLp p.2) ^ 2
    have hdiff_id : c'.ofLp k - cHat.ofLp k = ⟪wVec, rVec⟫_ℝ / ‖wVec‖ ^ 2 := by
      have hden_ne : ∑ x ∈ slicePairs Ω k, aAligned.ofLp x.1 ^ 2 * bStar.ofLp x.2 ^ 2 ≠ 0 := by
        simpa [sliceProdNormSq_def, mul_pow] using hsp_pos_k.ne'
      rw [hwVec_norm, Real.sq_sqrt hsp_pos_k.le]
      simp only [c', leastSquaresC_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        wVec, rVec, sliceProdNormSq_def, 𝒜Hat, rankOneTensor_apply]
      rw [Finset.sum_coe_sort (slicePairs Ω k) fun x ↦
        (𝒜.ofLp (x.1, x.2, k) - aHat.ofLp x.1 * bHat.ofLp x.2 * cHat.ofLp k -
          cHat.ofLp k * (aAligned.ofLp x.1 * bStar.ofLp x.2 - aHat.ofLp x.1 * bHat.ofLp x.2)) *
          (aAligned.ofLp x.1 * bStar.ofLp x.2)]
      field_simp [hden_ne]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    have hrVec_norm : ‖rVec‖ ≤ (1 + |cHat.ofLp k| * C₁) * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
      let r1 : EuclideanSpace ℝ (slicePairs Ω k) :=
        WithLp.toLp 2 fun p ↦ 𝒜.ofLp (p.1.1, p.1.2, k) - 𝒜Hat.ofLp (p.1.1, p.1.2, k)
      let r2 : EuclideanSpace ℝ (slicePairs Ω k) :=
        WithLp.toLp 2 fun p ↦
          aAligned.ofLp p.1.1 * bStar.ofLp p.1.2 - aHat.ofLp p.1.1 * bHat.ofLp p.1.2
      have hr_eq : rVec = r1 - cHat.ofLp k • r2 := by ext p; simp [rVec, r1, r2]
      have hr1 : ‖r1‖ ≤ tensorNormOn Ω (𝒜 - 𝒜Hat) := by
        have h : ‖r1‖ = √(∑ p ∈ slicePairs Ω k,
            (𝒜.ofLp (p.1, p.2, k) - 𝒜Hat.ofLp (p.1, p.2, k)) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1
          simpa [r1, Real.norm_eq_abs, sq_abs] using Finset.sum_coe_sort (slicePairs Ω k)
            fun p ↦ (𝒜.ofLp (p.1, p.2, k) - 𝒜Hat.ofLp (p.1, p.2, k)) ^ 2
        rw [h]; exact hdv_norm k
      have hr2 : ‖r2‖ ≤ C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
        have h : ‖r2‖ = √(∑ p ∈ slicePairs Ω k,
            (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2) := by
          rw [EuclideanSpace.norm_eq]; congr 1
          simpa [r2, Real.norm_eq_abs, sq_abs] using Finset.sum_coe_sort (slicePairs Ω k)
            fun p ↦ (aAligned.ofLp p.1 * bStar.ofLp p.2 - aHat.ofLp p.1 * bHat.ofLp p.2) ^ 2
        rw [h]; exact hdw_norm k
      calc ‖rVec‖
        _ = ‖r1 - cHat.ofLp k • r2‖ := by rw [hr_eq]
        _ ≤ ‖r1‖ + ‖cHat.ofLp k • r2‖ := norm_sub_le _ _
        _ = ‖r1‖ + |cHat.ofLp k| * ‖r2‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ tensorNormOn Ω (𝒜 - 𝒜Hat) + |cHat.ofLp k| * (C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat)) :=
              add_le_add hr1 (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
        _ = (1 + |cHat.ofLp k| * C₁) * tensorNormOn Ω (𝒜 - 𝒜Hat) := by ring
    have hw_pos : 0 < ‖wVec‖ := by rw [hwVec_norm]; exact Real.sqrt_pos.mpr hsp_pos_k
    have hnum_nonneg : 0 ≤ (1 + |cHat.ofLp k| * C₁) * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
      have h1 : 0 ≤ 1 + |cHat.ofLp k| * C₁ := by positivity
      exact mul_nonneg h1 (tensorNormOn_nonneg Ω _)
    have hden_pos : 0 < (1 / 2 : ℝ) * wNorm k := by linarith [hwNorm_pos k]
    rw [hdiff_id, abs_div, abs_of_pos (sq_pos_of_pos hw_pos)]
    calc |⟪wVec, rVec⟫_ℝ| / ‖wVec‖ ^ 2
      _ ≤ (‖wVec‖ * ‖rVec‖) / ‖wVec‖ ^ 2 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm wVec rVec) (sq_nonneg _)
      _ = ‖rVec‖ / ‖wVec‖ := by rw [sq, mul_div_mul_left _ _ hw_pos.ne']
      _ ≤ ((1 + |cHat.ofLp k| * C₁) * tensorNormOn Ω (𝒜 - 𝒜Hat)) / ((1 / 2 : ℝ) * wNorm k) :=
            div_le_div₀ hnum_nonneg hrVec_norm hden_pos (hwVec_norm ▸ hsp_aligned k)
      _ = K_slice k * tensorNormOn Ω (𝒜 - 𝒜Hat) := by simp only [K_slice]; ring
  have hc_norm : ‖c' - cHat‖ ≤ C₂ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by
    let S : ℝ := ∑ k : Fin n₃, K_slice k
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hK_nonneg k
    have hle_sum : ∑ k : Fin n₃, (c'.ofLp k - cHat.ofLp k) ^ 2 ≤
        (n₃ : ℝ) * (S * tensorNormOn Ω (𝒜 - 𝒜Hat)) ^ 2 := by
      have hterm (k : Fin n₃) :
          (c'.ofLp k - cHat.ofLp k) ^ 2 ≤ (S * tensorNormOn Ω (𝒜 - 𝒜Hat)) ^ 2 := by
        rw [← sq_abs]
        have h1 : |c'.ofLp k - cHat.ofLp k| ≤ S * tensorNormOn Ω (𝒜 - 𝒜Hat) :=
          (hc_slice k).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun k' _ ↦ hK_nonneg k') (Finset.mem_univ k))
            (tensorNormOn_nonneg Ω _))
        exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg hS (tensorNormOn_nonneg Ω _)) |>.mpr h1
      calc ∑ k : Fin n₃, (c'.ofLp k - cHat.ofLp k) ^ 2
        _ ≤ ∑ _k : Fin n₃, (S * tensorNormOn Ω (𝒜 - 𝒜Hat)) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (n₃ : ℝ) * (S * tensorNormOn Ω (𝒜 - 𝒜Hat)) ^ 2 := by simp
    rw [EuclideanSpace.norm_eq]
    have hsqrt := Real.sqrt_le_sqrt hle_sum
    rw [Real.sqrt_mul (Nat.cast_nonneg n₃),
      Real.sqrt_sq (mul_nonneg hS (tensorNormOn_nonneg Ω _))] at hsqrt
    simpa only [C₂, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_assoc] using hsqrt
  have hc'_norm : ‖c'‖ ≤ ‖cHat‖ + C₂ * η := by
    have hC₂ : 0 ≤ C₂ :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ ↦ hK_nonneg k)
    calc ‖c'‖
      _ ≤ ‖cHat‖ + ‖c' - cHat‖ := by simpa using norm_add_le cHat (c' - cHat)
      _ ≤ ‖cHat‖ + C₂ * tensorNormOn Ω (𝒜 - 𝒜Hat) := by gcongr
      _ ≤ ‖cHat‖ + C₂ * η := by gcongr
  have htensor_eq : rankOneTensor aStar bStar (leastSquaresC Ω 𝒜 aStar bStar) =
      rankOneTensor aAligned bStar c' := by
    rcases hθ with rfl | rfl <;> simp [aAligned, c']
  refine ⟨hns_star, ?_⟩
  rw [htensor_eq]
  calc ‖rankOneTensor aAligned bStar c' - 𝒜Hat‖
    _ ≤ ‖Matrix.kronOuterVec aAligned bStar - Matrix.kronOuterVec aHat bHat‖ * ‖c'‖ +
          ‖Matrix.kronOuterVec aHat bHat‖ * ‖c' - cHat‖ :=
          norm_rankOneTensor_sub_le aAligned aHat bStar bHat c' cHat
    _ ≤ (C₁ * tensorNormOn Ω (𝒜 - 𝒜Hat)) * (‖cHat‖ + C₂ * η) +
          1 * (C₂ * tensorNormOn Ω (𝒜 - 𝒜Hat)) := by
          rw [Matrix.norm_kronOuterVec, ha, hb, mul_one]
          exact add_le_add
            (mul_le_mul hkron_aligned hc'_norm (norm_nonneg _)
              (mul_nonneg hC₁_pos.le (tensorNormOn_nonneg Ω _)))
            (mul_le_mul_of_nonneg_left hc_norm zero_le_one)
    _ = (C₁ * (‖cHat‖ + C₂ * η) + C₂) * tensorNormOn Ω (𝒜 - 𝒜Hat) := by ring
    _ ≤ C * tensorNormOn Ω (𝒜 - 𝒜Hat) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (tensorNormOn_nonneg Ω _)

end Theorem34

end Papers.arxiv_2504_00398
