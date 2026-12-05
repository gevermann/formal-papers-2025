module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.DeSitterSphereClassification
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Sphere.Connected

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Erratum 2: `n = 1` Counterexamples for Section 6.2 Nullcones (`arXiv:2508.13852`, §6.2)

Formal witnesses and literal universal disproofs showing that the `2 ≤ n` hypothesis (needed for
`SimplyConnectedSpace 𝕊ⁿ`) is essential in:
- Proposition 6.6 (`prop:luisA6` (a), (b), (c)): the universal covering helix/line immersions
  `ℝ → Λ_α⁺ ⊂ 𝕊_1³` are complete, connected, spacelike isometric immersions (with bounded
  coordinate `u` in (c)) on noncompact `Σ = ℝ`.
- Theorem 6.11 (`thm:luisA7`, `α = 0`) and Theorem 6.12 (`0 < α < 1`): the 2-to-1 polynomial
  squaring cover on `𝕊¹` of radius `2 |R(u₀)|` gives a compact connected spacelike isometric
  immersion `Σ¹ → Λ_α⁺ ⊂ 𝕊_1³` (landing in `Λ_{α,-}⁺` or `Λ_{α,+}⁺` when `0 < α < 1`) that is
  neither a topological embedding nor globally factored as `ψ_{f,α} ∘ Ψ`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module RiemannianGeometry Set TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section Prop66Counterexamples

private def errataBasis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def errataBasis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private def circleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • errataBasis0 + Real.sin θ • errataBasis1

private lemma norm_circleVec (θ : ℝ) : ‖circleVec θ‖ = 1 := by
  have hsq : ‖circleVec θ‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [circleVec, errataBasis0, errataBasis1, Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Universal-cover constant-`u₀` circular immersion `ℝ → Λ_α⁺ ⊂ 𝕊_1³` (`n = 1`). -/
def circleNullconeImmersion (α u₀ r₀ t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  deSitterRulingMap 1 α (circleVec (t / r₀)) u₀

private lemma circleNullconeImmersion_mem_alpha {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (r₀ t : ℝ) :
    circleNullconeImmersion α u₀ r₀ t ∈ deSitterLightConeAlpha 1 α :=
  mem_deSitterLightConeAlpha_rulingMap hα (norm_circleVec (t / r₀)) hu₀

private lemma circleNullconeImmersion_contMDiff (α u₀ r₀ : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (circleNullconeImmersion α u₀ r₀) := by
  have hvec : ContDiff ℝ ∞ (fun t : ℝ ↦ circleVec (t / r₀)) :=
    ((Real.contDiff_cos.comp (contDiff_id.div_const r₀)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_id.div_const r₀)).smul contDiff_const)
  have hsm : ContDiff ℝ ∞ (fun t : ℝ ↦
      deSitterR α u₀ • circleVec (t / r₀)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ deSitterR α u₀)).smul hvec
  have hpair : ContDiff ℝ ∞ (fun t : ℝ ↦
      (deSitterR α u₀ • circleVec (t / r₀), α + Real.sqrt (1 - α ^ 2) * u₀)) :=
    hsm.prodMk contDiff_const
  have heq : circleNullconeImmersion α u₀ r₀ = fun t : ℝ ↦
      (u₀, snocCLE 2 (deSitterR α u₀ • circleVec (t / r₀),
        α + Real.sqrt (1 - α ^ 2) * u₀)) :=
    funext fun t ↦ deSitterRulingMap_def 1 α (circleVec (t / r₀)) u₀
  rw [heq]
  exact ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ u₀).prodMk
    ((snocCLE 2).toContinuousLinearMap.contDiff.comp hpair)).contMDiff

private lemma circleNullconeImmersion_isSpacelikeIsometricImmersion (α u₀ r₀ : ℝ)
    (hr₀ : r₀ ≠ 0) (hr_sq : r₀ ^ 2 = deSitterR α u₀ ^ 2) :
    IsSpacelikeIsometricImmersion 𝓘(ℝ) (minkowskiMetric (EuclideanSpace ℝ (Fin 3)))
      (circleNullconeImmersion α u₀ r₀) := by
  let ψ := circleNullconeImmersion α u₀ r₀
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
      ((snocCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ circleVec (t / r₀)
  let γ_vel : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (-Real.sin (t / r₀) * r₀⁻¹) • errataBasis0 + (Real.cos (t / r₀) * r₀⁻¹) • errataBasis1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ_vel t) t := fun t ↦ by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / r₀) r₀⁻¹ t := by
      simpa using (hasDerivAt_id t).div_const r₀
    exact (hdiv.cos.smul_const errataBasis0).add (hdiv.sin.smul_const errataBasis1)
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨circleNullconeImmersion_contMDiff α u₀ r₀, fun t v w ↦ ?_⟩
  have hψ_eq : ψ = fun x : ℝ ↦
      (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀)) +
        L (deSitterR α u₀ • γ x) := by
    funext x
    apply Prod.ext
    · simp [ψ, circleNullconeImmersion, L]
    · dsimp only [ψ, circleNullconeImmersion, L]
      rw [deSitterRulingMap_snd]
      change snocCLE 2 (deSitterR α u₀ • γ x, α + Real.sqrt (1 - α ^ 2) * u₀) =
        snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀) + snocCLE 2 (deSitterR α u₀ • γ x, 0)
      rw [← map_add]
      congr 1
      exact Prod.ext (zero_add _).symm (add_zero _).symm
  have hderiv_ψ : HasDerivAt ψ (L (deSitterR α u₀ • γ_vel t)) t := by
    let S_R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      deSitterR α u₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hsm : HasDerivAt (fun x : ℝ ↦ deSitterR α u₀ • γ x) (deSitterR α u₀ • γ_vel t) t :=
      S_R.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hL := (hasDerivAt_const t (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀))).add
      (L.hasFDerivAt.comp_hasDerivAt t hsm)
    rw [zero_add] at hL
    rw [hψ_eq]
    exact hL
  have hmf : ∀ ξ : TangentSpace 𝓘(ℝ) t,
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ψ t ξ =
        NormedSpace.fromTangentSpace t ξ • L (deSitterR α u₀ • γ_vel t) := fun ξ ↦ by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      hderiv_ψ.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply ℝ (L (deSitterR α u₀ • γ_vel t))
      (NormedSpace.fromTangentSpace t ξ)
  have hL_inner : ∀ a b : EuclideanSpace ℝ (Fin 2),
      minkowskiBilinCLM (EuclideanSpace ℝ (Fin 3)) (L a) (L b) = inner ℝ a b := fun a b ↦ by
    simp [L, minkowskiBilinCLM_apply, inner_snocCLE]
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin 3))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ψ t v)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ψ t w) = _
  rw [hmf v, hmf w]
  simp only [map_smul, smul_apply, smul_eq_mul, hL_inner]
  have hn2 : inner ℝ (γ_vel t) (γ_vel t) = r₀⁻¹ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [γ_vel, errataBasis0, errataBasis1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have hsc := Real.sin_sq_add_cos_sq (t / r₀)
    calc ((-Real.sin (t / r₀) * r₀⁻¹) * 1 + (Real.cos (t / r₀) * r₀⁻¹) * 0) *
            ((-Real.sin (t / r₀) * r₀⁻¹) * 1 + (Real.cos (t / r₀) * r₀⁻¹) * 0) +
          ((-Real.sin (t / r₀) * r₀⁻¹) * 0 + (Real.cos (t / r₀) * r₀⁻¹) * 1) *
            ((-Real.sin (t / r₀) * r₀⁻¹) * 0 + (Real.cos (t / r₀) * r₀⁻¹) * 1)
        = (Real.sin (t / r₀) ^ 2 + Real.cos (t / r₀) ^ 2) * r₀⁻¹ ^ 2 := by ring
      _ = r₀⁻¹ ^ 2 := by rw [hsc, one_mul]
  have hmul : deSitterR α u₀ * (deSitterR α u₀ * r₀⁻¹ ^ 2) = 1 := by
    calc deSitterR α u₀ * (deSitterR α u₀ * r₀⁻¹ ^ 2)
        = deSitterR α u₀ ^ 2 * (r₀ ^ 2)⁻¹ := by rw [inv_pow]; ring
      _ = 1 := by rw [← hr_sq, mul_inv_cancel₀ (pow_ne_zero 2 hr₀)]
  have hreal_vw : inner ℝ v w =
      NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w :=
    Real.inner_apply (NormedSpace.fromTangentSpace t v) (NormedSpace.fromTangentSpace t w)
  rw [hn2, hreal_vw]
  calc NormedSpace.fromTangentSpace t w *
          (deSitterR α u₀ * (NormedSpace.fromTangentSpace t v * (deSitterR α u₀ * r₀⁻¹ ^ 2)))
      = (deSitterR α u₀ * (deSitterR α u₀ * r₀⁻¹ ^ 2)) *
          (NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w) := by ring
    _ = NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w := by rw [hmul, one_mul]

/-- **Erratum 2 witness for `prop:luisA6(a)` (`n = 1`, `α = 0`)**: `ψ(t) = (1, -cos t, -sin t, 1)`
is a spacelike isometric immersion `ℝ → Λ₀⁺ ⊂ 𝕊_1³` from the complete connected noncompact
1-manifold `ℝ`. -/
theorem prop_6_6_a_counterexample_witness :
    ∃ ψ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3),
      Module.finrank ℝ ℝ = 1 ∧
      IsSpacelikeIsometricImmersion 𝓘(ℝ) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ t : ℝ, ψ t ∈ deSitterLightConeAlpha 1 0) ∧
      ¬ CompactSpace ℝ := by
  refine ⟨circleNullconeImmersion 0 1 1, Module.finrank_self ℝ, ?_, ?_, ?_⟩
  · exact circleNullconeImmersion_isSpacelikeIsometricImmersion 0 1 1 one_ne_zero (by simp)
  · exact circleNullconeImmersion_mem_alpha (Set.left_mem_Icc.mpr zero_le_one) one_pos 1
  · intro _; exact noncompact_univ ℝ isCompact_univ

/-- **Erratum 2 disproof of literal `prop:luisA6(a)`**: Omitting `2 ≤ n` renders Proposition
6.6(a) false at `n = 1`. -/
theorem prop_6_6_a_literal_false :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ →
        (∀ p : S, ψ p ∈ deSitterLightConeAlpha n 0) →
        CompactSpace S := by
  intro H
  obtain ⟨ψ, hdim, himm, hcone, hnc⟩ := prop_6_6_a_counterexample_witness
  exact hnc (H 1 le_rfl hdim himm hcone)

/-- **Erratum 2 witness for `prop:luisA6(b)` (`n = 1`, `α = 1 / 2`)**: the circular immersion into
`Λ_{1/2,-}⁺ ⊂ 𝕊_1³` on `ℝ` satisfies all hypotheses of Proposition 6.6(b) yet `ℝ` is noncompact. -/
theorem prop_6_6_b_counterexample_witness :
    let α : ℝ := 1 / 2
    ∃ ψ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      Module.finrank ℝ ℝ = 1 ∧
      IsSpacelikeIsometricImmersion 𝓘(ℝ) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ t : ℝ, ψ t ∈ deSitterLightConeAlphaNeg 1 α) ∧
      ¬ CompactSpace ℝ := by
  intro α
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  let u₀ : ℝ := Real.sqrt (1 - α ^ 2) / (2 * α)
  let r₀ : ℝ := -deSitterR α u₀
  have hsq_pos : 0 < 1 - α ^ 2 := by norm_num [α]
  have hrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hu₀_pos : 0 < u₀ := div_pos hrt_pos (by positivity)
  have hu₀_lt : u₀ < Real.sqrt (1 - α ^ 2) / α := by
    dsimp only [u₀]; rw [div_lt_div_iff_of_pos_left hrt_pos (by positivity) hα.1]; linarith [hα.1]
  have hR_neg : deSitterR α u₀ < 0 := by
    rw [deSitterR_def]; dsimp only [u₀]
    have ha : α ≠ 0 := hα.1.ne'
    calc α * (Real.sqrt (1 - α ^ 2) / (2 * α)) - Real.sqrt (1 - α ^ 2)
        = -(Real.sqrt (1 - α ^ 2) / 2) := by field_simp [ha]; ring
      _ < 0 := neg_lt_zero.mpr (half_pos hrt_pos)
  refine ⟨circleNullconeImmersion α u₀ r₀, hα, Module.finrank_self ℝ, ?_, ?_, ?_⟩
  · exact circleNullconeImmersion_isSpacelikeIsometricImmersion α u₀ r₀
      (neg_pos.mpr hR_neg).ne' (by simp [r₀])
  · intro t
    rw [mem_deSitterLightConeAlphaNeg]
    exact ⟨circleNullconeImmersion_mem_alpha (Set.Ioo_subset_Icc_self hα) hu₀_pos r₀ t,
      by simpa [circleNullconeImmersion] using hu₀_lt⟩
  · intro _; exact noncompact_univ ℝ isCompact_univ

/-- **Erratum 2 disproof of literal `prop:luisA6(b)`**: Omitting `2 ≤ n` renders Proposition
6.6(b) false at `n = 1`. -/
theorem prop_6_6_b_literal_false :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ →
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) →
        CompactSpace S := by
  intro H
  obtain ⟨ψ, hα, hdim, himm, hcone, hnc⟩ := prop_6_6_b_counterexample_witness
  exact hnc (H 1 le_rfl (1 / 2) hα hdim himm hcone)

/-- **Erratum 2 witness for `prop:luisA6(c)` (`n = 1`, `α = 1 / 2`)**: the circular immersion into
`Λ_{1/2,+}⁺ ⊂ 𝕊_1³` on `ℝ` has constant coordinate `u ≡ 2 √3` (hence `u ≤ 4 r log r` for
`r ≥ 2`), yet `ℝ` is noncompact. -/
theorem prop_6_6_c_counterexample_witness :
    let α : ℝ := 1 / 2
    ∃ ψ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      Module.finrank ℝ ℝ = 1 ∧
      IsSpacelikeIsometricImmersion 𝓘(ℝ) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ t : ℝ, ψ t ∈ deSitterLightConeAlphaPos 1 α) ∧
      (∀ t : ℝ, (2 : ℝ) ≤ dist (0 : ℝ) t →
        (ψ t).1 ≤ (4 : ℝ) * dist (0 : ℝ) t * Real.log (dist (0 : ℝ) t)) ∧
      ¬ CompactSpace ℝ := by
  intro α
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  let u₀ : ℝ := 2 * Real.sqrt (1 - α ^ 2) / α
  let r₀ : ℝ := deSitterR α u₀
  have hsq_pos : 0 < 1 - α ^ 2 := by norm_num [α]
  have hrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hu₀_pos : 0 < u₀ := div_pos (mul_pos two_pos hrt_pos) hα.1
  have hu₀_gt : Real.sqrt (1 - α ^ 2) / α < u₀ := by
    dsimp only [u₀]; rw [div_lt_div_iff_of_pos_right hα.1]; linarith [hrt_pos]
  have hR_pos : 0 < deSitterR α u₀ := by
    rw [deSitterR_def]; dsimp only [u₀]
    have ha : α ≠ 0 := hα.1.ne'
    calc α * (2 * Real.sqrt (1 - α ^ 2) / α) - Real.sqrt (1 - α ^ 2)
        = Real.sqrt (1 - α ^ 2) := by field_simp [ha]; ring
      _ > 0 := hrt_pos
  refine ⟨circleNullconeImmersion α u₀ r₀, hα, Module.finrank_self ℝ, ?_, ?_, ?_, ?_⟩
  · exact circleNullconeImmersion_isSpacelikeIsometricImmersion α u₀ r₀ hR_pos.ne' rfl
  · intro t
    rw [mem_deSitterLightConeAlphaPos]
    exact ⟨circleNullconeImmersion_mem_alpha (Set.Ioo_subset_Icc_self hα) hu₀_pos r₀ t,
      by simpa [circleNullconeImmersion] using hu₀_gt⟩
  · intro t ht
    have hu₀_le4 : u₀ ≤ 4 := by
      have hrt1 : Real.sqrt (1 - α ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; norm_num [α]
      have hα_half : α = 1 / 2 := rfl
      rw [show u₀ = 4 * Real.sqrt (1 - α ^ 2) by dsimp [u₀]; rw [hα_half]; ring]
      linarith
    have hexp_bd := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
    have hexp4 : Real.exp 1 < 4 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hexp_bd
      linarith [abs_le.mp hexp_bd]
    have hlog2 : 1 < 2 * Real.log 2 := by
      have h4 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        linarith
      rwa [Real.log_pow] at h4
    have hlog_pos : 0 < Real.log 2 := by linarith
    have hlog_le : Real.log 2 ≤ Real.log (dist (0 : ℝ) t) := Real.log_le_log (by norm_num) ht
    have hfst : (circleNullconeImmersion α u₀ r₀ t).1 = u₀ := by
      simp [circleNullconeImmersion]
    rw [hfst]
    nlinarith
  · intro _; exact noncompact_univ ℝ isCompact_univ

/-- **Erratum 2 disproof of literal `prop:luisA6(c)`**: Omitting `2 ≤ n` renders Proposition
6.6(c) false at `n = 1`. -/
theorem prop_6_6_c_literal_false :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ →
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α) →
        ∀ (o : S) {C R₀ : ℝ}, 0 < C → 1 < R₀ →
          (∀ p : S, R₀ ≤ dist o p → (ψ p).1 ≤ C * dist o p * Real.log (dist o p)) →
          CompactSpace S := by
  intro H
  obtain ⟨ψ, hα, hdim, himm, hcone, hbound, hnc⟩ := prop_6_6_c_counterexample_witness
  exact hnc (H 1 le_rfl (1 / 2) hα hdim himm hcone (0 : ℝ) (by norm_num) one_lt_two hbound)

end Prop66Counterexamples

section Theorems611And612Counterexamples

private def sqS1Raw (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 2 - x 1 ^ 2) • errataBasis0 + (2 * x 0 * x 1) • errataBasis1

private lemma sqS1Raw_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    sqS1Raw x 0 = x 0 ^ 2 - x 1 ^ 2 := by
  simp [sqS1Raw, errataBasis0, errataBasis1]

private lemma sqS1Raw_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    sqS1Raw x 1 = 2 * x 0 * x 1 := by
  simp [sqS1Raw, errataBasis0, errataBasis1]

private lemma sqS1Raw_mem_sphere {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sqS1Raw x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hx ⊢
  have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hx
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    simpa using h1
  have hsq : ‖sqS1Raw x‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sqS1Raw_apply_zero, sqS1Raw_apply_one]
    calc (x 0 ^ 2 - x 1 ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2
        = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hxsq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def sqS1
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨sqS1Raw (p : EuclideanSpace ℝ (Fin 2)), sqS1Raw_mem_sphere p.2⟩

private lemma sqS1_contMDiff :
    ContMDiff (𝓡 1) (𝓡 1) ∞ sqS1 := by
  let p0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0CLM.contDiff
  have hp1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := p1CLM.contDiff
  have hraw : ContDiff ℝ ∞ sqS1Raw :=
    (((hp0.pow 2).sub (hp1.pow 2)).smul contDiff_const).add
      (((contDiff_const.mul hp0).mul hp1).smul contDiff_const)
  exact (hraw.contMDiff.comp (contMDiff_coe_sphere (n := 1))).codRestrict_sphere
    fun p ↦ sqS1Raw_mem_sphere p.2

private def sqS1DerivCLM (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  ((2 * x 0) • e0 - (2 * x 1) • e1).smulRight errataBasis0 +
    ((2 * x 1) • e0 + (2 * x 0) • e1).smulRight errataBasis1

private lemma hasFDerivAt_sqS1Raw (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sqS1Raw (sqS1DerivCLM x) x := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he0_at : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) e0 x := e0.hasFDerivAt
  have he1_at : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) e1 x := e1.hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2)
      ((2 * x 0) • e0 - (2 * x 1) • e1) x := by
    have hsub : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) =
        (fun y ↦ y 0 * y 0) - fun y ↦ y 1 * y 1 := by
      ext y; simp [sq]
    rw [hsub]
    convert (he0_at.mul he0_at).sub (he1_at.mul he1_at) using 1
    ext v
    simp [e0, e1]
    ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 * y 1)
      ((2 * x 1) • e0 + (2 * x 0) • e1) x := by
    have ha := he0_at.const_mul (2 : ℝ)
    have hm := ha.mul he1_at
    convert hm using 1
    ext v
    simp [e0, e1]
    ring
  exact (h0.smul_const errataBasis0).add (h1.smul_const errataBasis1)

private lemma sqS1DerivCLM_apply_zero (x v : EuclideanSpace ℝ (Fin 2)) :
    sqS1DerivCLM x v 0 = 2 * x 0 * v 0 - 2 * x 1 * v 1 := by
  simp [sqS1DerivCLM, errataBasis0, errataBasis1]

private lemma sqS1DerivCLM_apply_one (x v : EuclideanSpace ℝ (Fin 2)) :
    sqS1DerivCLM x v 1 = 2 * x 1 * v 0 + 2 * x 0 * v 1 := by
  simp [sqS1DerivCLM, errataBasis0, errataBasis1]

private lemma inner_sqS1Deriv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (sqS1DerivCLM x v) (sqS1DerivCLM x w) = 4 * inner ℝ v w := by
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hx
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    simpa using h1
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    sqS1DerivCLM_apply_zero, sqS1DerivCLM_apply_one, sqS1DerivCLM_apply_zero,
    sqS1DerivCLM_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]
  calc (2 * x 0 * w 0 - 2 * x 1 * w 1) * (2 * x 0 * v 0 - 2 * x 1 * v 1) +
        (2 * x 1 * w 0 + 2 * x 0 * w 1) * (2 * x 1 * v 0 + 2 * x 0 * v 1)
      = 4 * (x 0 ^ 2 + x 1 ^ 2) * (w 0 * v 0 + w 1 * v 1) := by ring
    _ = 4 * (w 0 * v 0 + w 1 * v 1) := by rw [hxsq, mul_one]

/-- Double-covering compact immersion `(𝕊¹, r² g_{𝕊¹}) → Λ_α⁺ ⊂ 𝕊_1³` via `p ↦ p²` on `𝕊¹`. -/
def circleDoubleCoverImmersion (α u₀ r : ℝ) (hr : 0 < r)
    (p : WithMetric (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
      r hr)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  deSitterRulingMap 1 α (sqS1 p.ofWithMetric : EuclideanSpace ℝ (Fin 2)) u₀

private lemma circleDoubleCoverImmersion_isSpacelikeIsometricImmersion
    (α u₀ r : ℝ) (hr : 0 < r) (hr_eq : r = 2 * |deSitterR α u₀|) :
    IsSpacelikeIsometricImmersion (𝓡 1) (minkowskiMetric (EuclideanSpace ℝ (Fin 3)))
      (circleDoubleCoverImmersion α u₀ r hr) := by
  let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) r hr
  let ψ := circleDoubleCoverImmersion α u₀ r hr
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let L : E₂ →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (0 : E₂ →L[ℝ] ℝ).prod
      ((snocCLE 2).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E₂ ℝ))
  have hcomp_sm : ContMDiff (𝓡 1) 𝓘(ℝ, E₂) ∞ (fun q : Metric.sphere (0 : E₂) 1 ↦ (sqS1 q : E₂)) :=
    (contMDiff_coe_sphere (n := 1)).comp sqS1_contMDiff
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ ψ := by
    have hconst_c : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        (fun _ : Metric.sphere (0 : E₂) 1 ↦
          (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀))) := contMDiff_const
    have hconst_R : ContMDiff (𝓡 1) 𝓘(ℝ) ∞
        (fun _ : Metric.sphere (0 : E₂) 1 ↦ deSitterR α u₀) := contMDiff_const
    have hbase : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : Metric.sphere (0 : E₂) 1 ↦
          (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀)) +
            L (deSitterR α u₀ • (sqS1 q : E₂))) :=
      hconst_c.add (L.contDiff.contMDiff.comp (hconst_R.smul hcomp_sm))
    have heq : ψ = (fun q : Metric.sphere (0 : E₂) 1 ↦
          (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀)) +
            L (deSitterR α u₀ • (sqS1 q : E₂))) ∘ WithMetric.ofWithMetric := by
      funext p
      apply Prod.ext
      · simp [ψ, circleDoubleCoverImmersion, L]
      · dsimp only [Function.comp_apply, ψ, circleDoubleCoverImmersion, L]
        rw [deSitterRulingMap_snd]
        change snocCLE 2 (deSitterR α u₀ • (sqS1 p.ofWithMetric : E₂),
            α + Real.sqrt (1 - α ^ 2) * u₀) =
          snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀) +
            snocCLE 2 (deSitterR α u₀ • (sqS1 p.ofWithMetric : E₂), 0)
        rw [← map_add]
        congr 1
        exact Prod.ext (zero_add _).symm (add_zero _).symm
    rw [heq]
    exact hbase.comp WithMetric.contMDiff_ofWithMetric
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨hsm, fun p v w ↦ ?_⟩
  let F_outer : E₂ → ℝ × EuclideanSpace ℝ (Fin 3) := fun y ↦
    (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀)) + L (deSitterR α u₀ • sqS1Raw y)
  have hc_eq : ψ = F_outer ∘ (((↑) : Metric.sphere (0 : E₂) 1 → E₂) ∘ WithMetric.ofWithMetric) := by
    funext q
    apply Prod.ext
    · simp [ψ, circleDoubleCoverImmersion, F_outer, L]
    · dsimp only [Function.comp_apply, ψ, circleDoubleCoverImmersion, F_outer, L, sqS1]
      rw [deSitterRulingMap_snd]
      change snocCLE 2 (deSitterR α u₀ • sqS1Raw (q.ofWithMetric : E₂),
          α + Real.sqrt (1 - α ^ 2) * u₀) =
        snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀) +
          snocCLE 2 (deSitterR α u₀ • sqS1Raw (q.ofWithMetric : E₂), 0)
      rw [← map_add]
      congr 1
      exact Prod.ext (zero_add _).symm (add_zero _).symm
  let S_R : E₂ →L[ℝ] E₂ := deSitterR α u₀ • ContinuousLinearMap.id ℝ E₂
  have houter : ∀ x : E₂, HasFDerivAt F_outer ((L.comp S_R).comp (sqS1DerivCLM x)) x := fun x ↦ by
    have hL' := (hasFDerivAt_const (u₀, snocCLE 2 (0, α + Real.sqrt (1 - α ^ 2) * u₀)) x).add
      ((L.comp S_R).hasFDerivAt.comp x (hasFDerivAt_sqS1Raw x))
    rw [zero_add] at hL'
    exact hL'
  have hcoe_d : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E₂)
      ((↑) : Metric.sphere (0 : E₂) 1 → E₂) p.ofWithMetric :=
    (contMDiff_coe_sphere (n := 1) (m := 1) p.ofWithMetric).mdifferentiableAt one_ne_zero
  have h_mf : ∀ ξ : TangentSpace (𝓡 1) p,
      mvfderiv (𝓡 1) ψ p ξ =
        L (deSitterR α u₀ • sqS1DerivCLM p.ofWithMetric
          (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : E₂) 1 → E₂) p.ofWithMetric
            (mfderiv (𝓡 1) (𝓡 1) WithMetric.ofWithMetric p ξ))) := fun ξ ↦ by
    have h_inner_d : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E₂)
        (((↑) : Metric.sphere (0 : E₂) 1 → E₂) ∘ WithMetric.ofWithMetric) p :=
      hcoe_d.comp p (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
    have h1 : mvfderiv (𝓡 1) (((↑) : Metric.sphere (0 : E₂) 1 → E₂) ∘ WithMetric.ofWithMetric)
        p ξ = mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : E₂) 1 → E₂) p.ofWithMetric
          (mfderiv (𝓡 1) (𝓡 1) WithMetric.ofWithMetric p ξ) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact mfderiv_comp_apply p hcoe_d (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt ξ
    rw [hc_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := ((↑) : Metric.sphere (0 : E₂) 1 → E₂) ∘ WithMetric.ofWithMetric) (φ := F_outer)
      (houter (p.ofWithMetric : E₂)).differentiableAt h_inner_d ξ,
      Function.comp_apply, (houter (p.ofWithMetric : E₂)).fderiv, h1]
    simp only [S_R, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hL_inner : ∀ a b : E₂,
      minkowskiBilinCLM (EuclideanSpace ℝ (Fin 3)) (L a) (L b) = inner ℝ a b := fun a b ↦ by
    simp [L, minkowskiBilinCLM_apply, inner_snocCLE]
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM (EuclideanSpace ℝ (Fin 3))
      (mvfderiv (𝓡 1) ψ p v) (mvfderiv (𝓡 1) ψ p w) = _
  have hr_sq : r ^ 2 = 4 * deSitterR α u₀ ^ 2 := by
    rw [hr_eq, mul_pow, sq_abs]; ring
  rw [h_mf v, h_mf w, hL_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sqS1Deriv p.ofWithMetric.2, ← TauCeti.inner_tangentSpace_sphere, WithMetric.inner_def,
    TauCeti.sphereRoundMetricOfRadius_inner, hr_sq]
  ring

private lemma circleDoubleCoverImmersion_not_injective
    (α u₀ r : ℝ) (hr : 0 < r) :
    ¬ Function.Injective (circleDoubleCoverImmersion α u₀ r hr) := by
  let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) r hr
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let x₁ : E₂ := WithLp.toLp 2 ![1, 0]
  let x₂ : E₂ := WithLp.toLp 2 ![-1, 0]
  have hx₁ : x₁ ∈ Metric.sphere (0 : E₂) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖x₁‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hx₂ : x₂ ∈ Metric.sphere (0 : E₂) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖x₂‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₂]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let p₁ : WithMetric g := WithMetric.toWithMetric g ⟨x₁, hx₁⟩
  let p₂ : WithMetric g := WithMetric.toWithMetric g ⟨x₂, hx₂⟩
  intro hinj
  have heq_sq : (sqS1 p₁.ofWithMetric : E₂) = (sqS1 p₂.ofWithMetric : E₂) := by
    ext i
    fin_cases i <;> simp [sqS1, sqS1Raw, errataBasis0, errataBasis1, p₁, p₂, x₁, x₂]
  have hval : circleDoubleCoverImmersion α u₀ r hr p₁ =
      circleDoubleCoverImmersion α u₀ r hr p₂ := by
    simp [circleDoubleCoverImmersion, heq_sq]
  have hp12 := hinj hval
  have hx12 : (1 : ℝ) = -1 := by
    have h := congrArg (fun q : WithMetric g ↦ (q.ofWithMetric : E₂) 0) hp12
    simpa [p₁, p₂, x₁, x₂] using h
  norm_num at hx12

private lemma not_factor_sphereAlphaMap_of_not_injective
    {α : ℝ} {S : Type*} {ψ : S → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hnot : ¬ Function.Injective ψ)
    (Ψ : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hΨ_inj : Function.Injective Ψ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (hR_ne : ∀ q, deSitterR α (f q) ≠ 0) :
    ψ ≠ deSitterSphereAlphaMap 1 α f ∘ Ψ := by
  intro hfac
  apply hnot
  rw [hfac]
  have hinj_f : Function.Injective (deSitterSphereAlphaMap 1 α f) := fun q₁ q₂ hq ↦ by
    have hfq : f q₁ = f q₂ := by
      simpa only [deSitterSphereAlphaMap_fst] using congrArg Prod.fst hq
    have hsnd := congrArg (fun z ↦ ((snocCLE 2).symm z.2).1) hq
    simp only [deSitterSphereAlphaMap_snd, ContinuousLinearEquiv.symm_apply_apply] at hsnd
    rw [hfq] at hsnd
    exact Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (hR_ne q₂) hsnd)
  exact hinj_f.comp hΨ_inj

private lemma radiusCircle_connected (r : ℝ) (hr : 0 < r) :
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) r hr
    let _ : NeZero 1 := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.connectedSpace_sphere 1
    let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
    ConnectedSpace (WithMetric g) := by
  intro g _ _ _
  exact
    { isPreconnected_univ := (WithMetric.homeomorph g).symm.surjective.range_eq ▸
        isPreconnected_range (WithMetric.homeomorph g).symm.continuous
      toNonempty := ⟨WithMetric.toWithMetric g ⟨WithLp.toLp 2 ![1, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have h : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h⟩⟩ }

/-- **Erratum 2 witness for `thm:luisA7` (`n = 1`, `α = 0`)**: the double-covering immersion of the
round circle of radius `2` into `Λ₀⁺ ⊂ 𝕊_1³` is a compact connected spacelike isometric immersion
that is neither a topological embedding nor globally factored as `ψ_{f,0} ∘ Ψ`. -/
theorem thm_6_11_counterexample_witness :
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) 2
      (by norm_num)
    let _ : NeZero 1 := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.connectedSpace_sphere 1
    let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
    ∃ ψ : WithMetric g → ℝ × EuclideanSpace ℝ (Fin 3),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      IsSpacelikeIsometricImmersion (𝓡 1) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ p : WithMetric g, ψ p ∈ deSitterLightConeAlpha 1 0) ∧
      ¬ Topology.IsEmbedding ψ ∧
      ∀ (Ψ : WithMetric g ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
        (∀ q, 0 < f q) → ψ ≠ deSitterSphereAlphaMap 1 0 f ∘ Ψ := by
  intro g _ _ _
  refine ⟨circleDoubleCoverImmersion 0 1 2 (by norm_num), finrank_euclideanSpace_fin, ?_, ?_,
      ?_, ?_⟩
  · exact circleDoubleCoverImmersion_isSpacelikeIsometricImmersion 0 1 2 (by norm_num)
      (by simp [deSitterR_zero])
  · intro p
    have hnorm : ‖(sqS1 p.ofWithMetric : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← dist_zero_right, Metric.mem_sphere.mp (sqS1 p.ofWithMetric).2]
    exact mem_deSitterLightConeAlpha_rulingMap (Set.left_mem_Icc.mpr zero_le_one) hnorm one_pos
  · intro hemb
    exact circleDoubleCoverImmersion_not_injective 0 1 2 (by norm_num) hemb.injective
  · intro Ψ f _
    exact not_factor_sphereAlphaMap_of_not_injective
      (circleDoubleCoverImmersion_not_injective 0 1 2 (by norm_num))
      Ψ Ψ.injective f fun q ↦ by simp [deSitterR_zero]

/-- **Erratum 2 disproof of literal `thm:luisA7`**: Omitting `2 ≤ n` renders Theorem 6.11
false at `n = 1`. -/
theorem thm_6_11_literal_false :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ →
        (∀ p : S, ψ p ∈ deSitterLightConeAlpha n 0) →
        Topology.IsEmbedding ψ := by
  intro H
  let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) 2
    (by norm_num)
  let _ : NeZero 1 := ⟨by omega⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_sphere 1
  let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
  have _ : IsRiemannianManifold (𝓡 1) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have _ : ConnectedSpace (WithMetric g) := radiusCircle_connected 2 (by norm_num)
  obtain ⟨ψ, hdim, himm, hcone, hne_emb, _⟩ := thm_6_11_counterexample_witness
  exact hne_emb (H 1 le_rfl hdim himm hcone)

/-- Positivity of the double-covering radius `2 |R(uNeg)|` at `α = 1 / 2`. -/
lemma half_rNeg_pos :
    0 < 2 * |deSitterR (1 / 2 : ℝ) (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) / (2 * (1 / 2 : ℝ)))| := by
  set α : ℝ := 1 / 2
  set uNeg : ℝ := Real.sqrt (1 - α ^ 2) / (2 * α)
  have hne : deSitterR α uNeg ≠ 0 := by
    rw [deSitterR_def]; dsimp only [uNeg]
    have ha : (α : ℝ) ≠ 0 := by norm_num [α]
    calc α * (Real.sqrt (1 - α ^ 2) / (2 * α)) - Real.sqrt (1 - α ^ 2)
        = -(Real.sqrt (1 - α ^ 2) / 2) := by field_simp [ha]; ring
      _ ≠ 0 := neg_ne_zero.mpr (half_pos (Real.sqrt_pos.mpr (by norm_num [α]))).ne'
  exact mul_pos two_pos (abs_pos.mpr hne)

/-- **Erratum 2 witness for Theorem 6.12 (`n = 1`, `α = 1 / 2`, `Λ_{α,-}⁺` branch)**: the
double-covering immersion of the round circle of radius `2 |R(u₀)|` is a compact connected
spacelike isometric immersion into `Λ_{1/2,-}⁺ ⊂ 𝕊_1³` that is not a topological embedding and
cannot factor through `ψ_{f,1/2} ∘ Ψ`. -/
theorem thm_6_12_counterexample_witness :
    let α : ℝ := 1 / 2
    let uNeg : ℝ := Real.sqrt (1 - α ^ 2) / (2 * α)
    let rNeg : ℝ := 2 * |deSitterR α uNeg|
    let hrNeg : 0 < rNeg := half_rNeg_pos
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) rNeg hrNeg
    let _ : NeZero 1 := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.connectedSpace_sphere 1
    let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ ψ : WithMetric g → ℝ × EuclideanSpace ℝ (Fin 3),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      IsSpacelikeIsometricImmersion (𝓡 1) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ p : WithMetric g, ψ p ∈ deSitterLightConeAlphaNeg 1 α) ∧
      ¬ Topology.IsEmbedding ψ ∧
      ∀ (Ψ : WithMetric g ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
        (∀ q, f q ∈ Set.Ioo 0 (Real.sqrt (1 - α ^ 2) / α)) →
        ψ ≠ deSitterSphereAlphaMap 1 α f ∘ Ψ := by
  intro α uNeg rNeg hrNeg g _ _ _
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by norm_num [α])
  have hu_pos : 0 < uNeg := div_pos hrt_pos (by positivity)
  have hu_lt : uNeg < Real.sqrt (1 - α ^ 2) / α := by
    dsimp only [uNeg]; rw [div_lt_div_iff_of_pos_left hrt_pos (by positivity) hα.1]; linarith [hα.1]
  refine ⟨hα, circleDoubleCoverImmersion α uNeg rNeg hrNeg, finrank_euclideanSpace_fin, ?_, ?_,
      ?_, ?_⟩
  · exact circleDoubleCoverImmersion_isSpacelikeIsometricImmersion α uNeg rNeg hrNeg rfl
  · intro p
    have hnorm : ‖(sqS1 p.ofWithMetric : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← dist_zero_right, Metric.mem_sphere.mp (sqS1 p.ofWithMetric).2]
    rw [mem_deSitterLightConeAlphaNeg]
    exact ⟨mem_deSitterLightConeAlpha_rulingMap (Set.Ioo_subset_Icc_self hα) hnorm hu_pos,
      by simpa [circleDoubleCoverImmersion] using hu_lt⟩
  · intro hemb
    exact circleDoubleCoverImmersion_not_injective α uNeg rNeg hrNeg hemb.injective
  · intro Ψ f hf
    exact not_factor_sphereAlphaMap_of_not_injective
      (circleDoubleCoverImmersion_not_injective α uNeg rNeg hrNeg)
      Ψ Ψ.injective f fun q ↦ by
        rw [deSitterR_def]
        exact (sub_lt_zero.mpr ((lt_div_iff₀' hα.1).mp (hf q).2)).ne

/-- **Erratum 2 witness for Theorem 6.12 (`n = 1`, `α = 1 / 2`, `Λ_{α,+}⁺` branch)**: the
double-covering immersion of the round circle of radius `2 R(u₀)` is a compact connected spacelike
isometric immersion into `Λ_{1/2,+}⁺ ⊂ 𝕊_1³` that is not a topological embedding and cannot factor
through `ψ_{f,1/2} ∘ Ψ`. -/
theorem thm_6_12_counterexample_pos_witness :
    let α : ℝ := 1 / 2
    let uPos : ℝ := 2 * Real.sqrt (1 - α ^ 2) / α
    let rPos : ℝ := 2 * |deSitterR α uPos|
    have hrPos : 0 < rPos := by
      have hne : deSitterR α uPos ≠ 0 := by
        rw [deSitterR_def]; dsimp only [uPos]
        have ha : (α : ℝ) ≠ 0 := by norm_num [α]
        calc α * (2 * Real.sqrt (1 - α ^ 2) / α) - Real.sqrt (1 - α ^ 2)
            = Real.sqrt (1 - α ^ 2) := by field_simp [ha]; ring
          _ ≠ 0 := (Real.sqrt_pos.mpr (by norm_num [α])).ne'
      exact mul_pos two_pos (abs_pos.mpr hne)
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) rPos hrPos
    let _ : NeZero 1 := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.connectedSpace_sphere 1
    let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ ψ : WithMetric g → ℝ × EuclideanSpace ℝ (Fin 3),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      IsSpacelikeIsometricImmersion (𝓡 1) (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ p : WithMetric g, ψ p ∈ deSitterLightConeAlphaPos 1 α) ∧
      ¬ Topology.IsEmbedding ψ ∧
      ∀ (Ψ : WithMetric g ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
        (∀ q, Real.sqrt (1 - α ^ 2) / α < f q) →
        ψ ≠ deSitterSphereAlphaMap 1 α f ∘ Ψ := by
  intro α uPos rPos hrPos g _ _ _
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hrt_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by norm_num [α])
  have hu_pos : 0 < uPos := div_pos (mul_pos two_pos hrt_pos) hα.1
  have hu_gt : Real.sqrt (1 - α ^ 2) / α < uPos := by
    dsimp only [uPos]; rw [div_lt_div_iff_of_pos_right hα.1]; linarith [hrt_pos]
  refine ⟨hα, circleDoubleCoverImmersion α uPos rPos hrPos, finrank_euclideanSpace_fin, ?_, ?_,
      ?_, ?_⟩
  · exact circleDoubleCoverImmersion_isSpacelikeIsometricImmersion α uPos rPos hrPos rfl
  · intro p
    have hnorm : ‖(sqS1 p.ofWithMetric : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← dist_zero_right, Metric.mem_sphere.mp (sqS1 p.ofWithMetric).2]
    rw [mem_deSitterLightConeAlphaPos]
    exact ⟨mem_deSitterLightConeAlpha_rulingMap (Set.Ioo_subset_Icc_self hα) hnorm hu_pos,
      by simpa [circleDoubleCoverImmersion] using hu_gt⟩
  · intro hemb
    exact circleDoubleCoverImmersion_not_injective α uPos rPos hrPos hemb.injective
  · intro Ψ f hf
    exact not_factor_sphereAlphaMap_of_not_injective
      (circleDoubleCoverImmersion_not_injective α uPos rPos hrPos)
      Ψ Ψ.injective f fun q ↦ by
        rw [deSitterR_def]
        exact (sub_pos.mpr ((div_lt_iff₀' hα.1).mp (hf q))).ne'

/-- **Erratum 2 disproof of literal Theorem 6.12 (L1558)**: Omitting `2 ≤ n` renders Theorem 6.12
false at `n = 1`. -/
theorem thm_6_12_literal_false :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ →
        (∀ p : S, ψ p ∈ deSitterLightConeAlpha n α) →
        ((∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
          (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) →
        Topology.IsEmbedding ψ := by
  intro H
  let α : ℝ := 1 / 2
  let uNeg : ℝ := Real.sqrt (1 - α ^ 2) / (2 * α)
  let rNeg : ℝ := 2 * |deSitterR α uNeg|
  let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) rNeg
    half_rNeg_pos
  let _ : NeZero 1 := ⟨by omega⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_sphere 1
  let _ : MetricSpace (WithMetric g) := RiemannianGeometry.withMetricMetricSpace g
  have _ : IsRiemannianManifold (𝓡 1) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have _ : ConnectedSpace (WithMetric g) := radiusCircle_connected rNeg half_rNeg_pos
  obtain ⟨hα, ψ, hdim, himm, hneg, hne_emb, _⟩ := thm_6_12_counterexample_witness
  exact hne_emb (H 1 le_rfl (1 / 2) hα hdim himm
    (fun p ↦ (mem_deSitterLightConeAlphaNeg.mp (hneg p)).1) (Or.inl hneg))

end Theorems611And612Counterexamples

end Papers.arxiv_2508_13852

end
