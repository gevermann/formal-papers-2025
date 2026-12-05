module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20938.RescaledConicCurv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Convergence Order of `ConicCurv` on Smooth Planar Curves

Formalization of Section 4 (`sec:apporder`, Theorem 4.1) of R. Díaz Fuentes, J. Estrada
Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar
polygons* (`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Compact parabola locus & odd-perturbation derivative vanishing**:
  `fderiv_rescaledConicCurv_odd_eq_zero`, `rescaledConicCurv_frenetOsculatingCurve_eq`.
* **Third-order convergence (general quasi-uniform stencils)**:
  `planarSignedCurvature_sub_conicCurv_isBigO_pow_three`,
  `planarCurvature_sub_abs_conicCurv_isBigO_pow_three`.
* **Fourth-order convergence (asymptotically symmetric, uniform-step, and 7-point uniform
  arc-length stencils)**:
  `planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm`,
  `planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_symm`,
  `planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformStep`,
  `planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_uniformStep`,
  `planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformArcLength`, and
  `planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_uniformArcLength`.

## Source correspondence

* `main.tex`, Section 4 (`sec:apporder`, lines 553–655, Theorem 4.1):
  $O(h^3)$ convergence on general quasi-uniform 7-point stencils and $O(h^4)$ convergence under
  asymptotic 7-point symmetry, uniform parameter steps, and 7-point uniform arc-length sampling.

## Formalization Notes

* Section 4 (`sec:apporder`, lines 553–655): the source theorem states $C^3$ regularity and omits
  nonvanishing curvature and quasi-uniform step hypotheses. Here, the $O(h^3)$ bound is proved
  under `ContDiffAt ℝ 5 γ s₀`, `deriv γ s₀ ≠ 0`, `planarSignedCurvature γ s₀ ≠ 0`, and
  quasi-uniform separation, while the $O(h^4)$ bound holds under `ContDiffAt ℝ 6 γ s₀` and
  asymptotic 7-point symmetry (including 7-point uniform arc-length sampling).
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology Asymptotics
open scoped Matrix Real ContDiff InnerProductSpace EuclideanSpace

private abbrev E7 : Type := ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2))

private noncomputable def rescaledCurvMap (q : E7) : ℝ :=
  rescaledConicCurv q.1 q.2

private lemma norm_le_abs_add_abs (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ≤ |p 0| + |p 1| := by
  have hsq : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two]
    nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
  nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]

/-! ### Section 1: Compact Stencil Box and Uniform $C^2$ Regularity on Parabola Stencils -/

section UniformParabolaBounds

private def stencilBox (c₀ C₀ : ℝ) : Set (Fin 7 → ℝ) :=
  {τ | τ 3 = 0 ∧ (∀ k : Fin 7, |τ k| ≤ C₀) ∧ ∀ i j : Fin 7, i < j → c₀ ≤ τ j - τ i}

private lemma strictMono_of_mem_stencilBox {c₀ C₀ : ℝ} (hc : 0 < c₀) {τ : Fin 7 → ℝ}
    (hτ : τ ∈ stencilBox c₀ C₀) : StrictMono τ :=
  fun _ _ hij ↦ sub_pos.mp (lt_of_lt_of_le hc (hτ.2.2 _ _ hij))

private lemma isCompact_stencilBox (c₀ C₀ : ℝ) : IsCompact (stencilBox c₀ C₀) := by
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 7 ↦ Set.Icc (-C₀) C₀) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcl : IsClosed (stencilBox c₀ C₀) := by
    have h0 : stencilBox c₀ C₀ =
        {τ : Fin 7 → ℝ | τ 3 = 0} ∩
          (⋂ k : Fin 7, {τ : Fin 7 → ℝ | |τ k| ≤ C₀}) ∩
          ⋂ i : Fin 7, ⋂ j : Fin 7, ⋂ (_ : i < j), {τ : Fin 7 → ℝ | c₀ ≤ τ j - τ i} := by
      ext τ; simp [stencilBox, and_assoc]
    rw [h0]
    refine ((isClosed_eq (continuous_apply 3) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_le (continuous_abs.comp (continuous_apply k))
        continuous_const)).inter ?_
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))
  exact hpi.of_isClosed_subset hcl fun τ hτ k _ ↦ abs_le.mp (hτ.2.1 k)

private noncomputable def parabolaCompact (α c₀ C₀ : ℝ) : Set E7 :=
  (fun τ ↦ (0, parabolaSample α τ)) '' stencilBox c₀ C₀

private lemma continuous_parabolaSample (α : ℝ) :
    Continuous (fun τ : Fin 7 → ℝ ↦ (0, parabolaSample α τ) : (Fin 7 → ℝ) → E7) := by
  refine continuous_const.prodMk (continuous_pi fun k ↦ ?_)
  have hcoord : (fun τ : Fin 7 → ℝ ↦ parabolaSample α τ k) = fun τ ↦
      τ k • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ((α / 2) * τ k ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext τ i; fin_cases i <;> simp [parabolaSample_def, EuclideanSpace.basisFun_apply]
  rw [hcoord]
  exact ((continuous_apply k).smul continuous_const).add
    (((continuous_const.mul ((continuous_apply k).pow 2))).smul continuous_const)

private lemma isCompact_parabolaCompact (α c₀ C₀ : ℝ) :
    IsCompact (parabolaCompact α c₀ C₀) :=
  (isCompact_stencilBox c₀ C₀).image (continuous_parabolaSample α)

private def nondegDomain : Set E7 :=
  {q | let r₂ := abfhTangentLine (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4)
       let r₃ := abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)
       let r₄ := abfhTangentLine (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6)
       (r₂ ⨯₃ r₃) 2 ≠ 0 ∧ (r₃ ⨯₃ r₄) 2 ≠ 0 ∧ signedAreaCW (q.2 2) (q.2 3) (q.2 4) ≠ 0}

private lemma continuous_affineToProj_comp {P : E7 → EuclideanSpace ℝ (Fin 2)}
    (hP : Continuous P) (i : Fin 3) :
    Continuous (fun q : E7 ↦ EuclideanGeometry.affineToProj (P q) i) := by
  fin_cases i
  · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hP
    exact hc.congr fun q ↦ (congrFun (EuclideanGeometry.affineToProj_def (P q)) 0).symm
  · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hP
    exact hc.congr fun q ↦ (congrFun (EuclideanGeometry.affineToProj_def (P q)) 1).symm
  · exact (continuous_const (y := (1 : ℝ))).congr fun q ↦
      (congrFun (EuclideanGeometry.affineToProj_def (P q)) 2).symm

private lemma continuous_cross3 {u v : E7 → Fin 3 → ℝ}
    (hu : ∀ i, Continuous (fun q ↦ u q i)) (hv : ∀ i, Continuous (fun q ↦ v q i)) (i : Fin 3) :
    Continuous (fun q ↦ (u q ⨯₃ v q) i) := by
  fin_cases i <;> simp only [cross_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
  · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
  · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))

private lemma continuous_abfhTangentLine_coord
    {P₀ P₁ P₂ P₃ P₄ : E7 → EuclideanSpace ℝ (Fin 2)}
    (h0 : Continuous P₀) (h1 : Continuous P₁) (h2 : Continuous P₂)
    (h3 : Continuous P₃) (h4 : Continuous P₄) (i : Fin 3) :
    Continuous (fun q ↦ abfhTangentLine (P₀ q) (P₁ q) (P₂ q) (P₃ q) (P₄ q) i) := by
  have l01 := continuous_cross3 (continuous_affineToProj_comp h0) (continuous_affineToProj_comp h1)
  have l23 := continuous_cross3 (continuous_affineToProj_comp h2) (continuous_affineToProj_comp h3)
  have l12 := continuous_cross3 (continuous_affineToProj_comp h1) (continuous_affineToProj_comp h2)
  have l34 := continuous_cross3 (continuous_affineToProj_comp h3) (continuous_affineToProj_comp h4)
  have l04 := continuous_cross3 (continuous_affineToProj_comp h0) (continuous_affineToProj_comp h4)
  have qr := continuous_cross3
    (continuous_cross3 l04 (continuous_cross3 (continuous_cross3 l01 l23)
      (continuous_cross3 l12 l34)))
    (continuous_affineToProj_comp h2)
  simpa only [abfhTangentLine_eq_homog, abfhHomogTangentLine_def] using qr i

private lemma isOpen_nondegDomain : IsOpen nondegDomain := by
  have hZk : ∀ k : Fin 7, Continuous (fun q : E7 ↦ q.2 k) :=
    fun k ↦ (continuous_apply k).comp continuous_snd
  have hr2 := continuous_abfhTangentLine_coord (hZk 0) (hZk 1) (hZk 2) (hZk 3) (hZk 4)
  have hr3 := continuous_abfhTangentLine_coord (hZk 1) (hZk 2) (hZk 3) (hZk 4) (hZk 5)
  have hr4 := continuous_abfhTangentLine_coord (hZk 2) (hZk 3) (hZk 4) (hZk 5) (hZk 6)
  have hA : Continuous (fun q : E7 ↦ signedAreaCW (q.2 2) (q.2 3) (q.2 4)) := by
    have hp : ∀ k j, Continuous (fun q : E7 ↦ q.2 k j) :=
      fun k j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hZk k)
    simp only [signedAreaCW_def]
    exact ((((hp 2 1).sub (hp 3 1)).mul ((hp 2 0).sub (hp 4 0))).sub
      (((hp 2 0).sub (hp 3 0)).mul ((hp 2 1).sub (hp 4 1)))).div_const 2
  have hmem : nondegDomain =
      ((fun q : E7 ↦ (abfhTangentLine (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) ⨯₃
          abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)) 2) ⁻¹' {0}ᶜ) ∩
      (((fun q : E7 ↦ (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5) ⨯₃
          abfhTangentLine (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6)) 2) ⁻¹' {0}ᶜ) ∩
        ((fun q : E7 ↦ signedAreaCW (q.2 2) (q.2 3) (q.2 4)) ⁻¹' {0}ᶜ)) := by
    ext q; simp [nondegDomain]
  rw [hmem]
  exact (isOpen_compl_singleton.preimage (continuous_cross3 hr2 hr3 2)).inter
    ((isOpen_compl_singleton.preimage (continuous_cross3 hr3 hr4 2)).inter
      (isOpen_compl_singleton.preimage hA))

private lemma prod_ten_ne_zero {t : Fin 5 → ℝ} (ht : StrictMono t) :
    (t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) * (t 2 - t 1) *
      (t 3 - t 1) * (t 4 - t 1) * (t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3) ≠ 0 := by
  have hp : ∀ i j : Fin 5, i < j → t j - t i ≠ 0 := fun i j hij ↦ sub_ne_zero.mpr (ht hij).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hp 0 1 (by decide)) (hp 0 2 (by decide))) (hp 0 3 (by decide)))
    (hp 0 4 (by decide))) (hp 1 2 (by decide))) (hp 1 3 (by decide))) (hp 1 4 (by decide)))
    (hp 2 3 (by decide))) (hp 2 4 (by decide))) (hp 3 4 (by decide))

private lemma parabolaSample_mem_nondegDomain {α : ℝ} (hα : α ≠ 0) {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) : (0, parabolaSample α τ) ∈ nondegDomain := by
  let t : Fin 3 → Fin 5 → ℝ := fun m k ↦ τ ⟨m.1 + k.1, by omega⟩
  have ht : ∀ m, StrictMono (t m) := fun m i j hij ↦ hτ (by change m.1 + i.1 < m.1 + j.1; omega)
  have hr : ∀ m : Fin 3,
      abfhTangentLine (parabolaSample α τ ⟨m.1, by omega⟩)
        (parabolaSample α τ ⟨m.1 + 1, by omega⟩) (parabolaSample α τ ⟨m.1 + 2, by omega⟩)
        (parabolaSample α τ ⟨m.1 + 3, by omega⟩) (parabolaSample α τ ⟨m.1 + 4, by omega⟩) =
      ((α / 2) ^ 3 * ((t m 1 - t m 0) * (t m 2 - t m 0) * (t m 3 - t m 0) * (t m 4 - t m 0) *
        (t m 2 - t m 1) * (t m 3 - t m 1) * (t m 4 - t m 1) * (t m 3 - t m 2) *
        (t m 4 - t m 2) * (t m 4 - t m 3))) •
        (![2 * (α / 2) * t m 2, -1, -((α / 2) * t m 2 ^ 2)] : Fin 3 → ℝ) := fun m ↦ by
    rw [parabolaSample_def, parabolaSample_def, parabolaSample_def, parabolaSample_def,
      parabolaSample_def]
    exact abfhTangentLine_parabola (α / 2) (t m)
  have hτ2_ne : τ 2 ≠ 0 := (hτ3 ▸ hτ (by decide : (2 : Fin 7) < 3)).ne
  have hτ4_ne : τ 4 ≠ 0 := (hτ3 ▸ hτ (by decide : (3 : Fin 7) < 4)).ne'
  have hc : ∀ m : Fin 3, (α / 2) ^ 3 * ((t m 1 - t m 0) * (t m 2 - t m 0) * (t m 3 - t m 0) *
      (t m 4 - t m 0) * (t m 2 - t m 1) * (t m 3 - t m 1) * (t m 4 - t m 1) *
      (t m 3 - t m 2) * (t m 4 - t m 2) * (t m 4 - t m 3)) ≠ 0 := fun m ↦
    mul_ne_zero (pow_ne_zero 3 (div_ne_zero hα two_ne_zero)) (prod_ten_ne_zero (ht m))
  have hr2 := hr 0; have hr3 := hr 1; have hr4 := hr 2
  change abfhTangentLine (parabolaSample α τ 0) (parabolaSample α τ 1) (parabolaSample α τ 2)
      (parabolaSample α τ 3) (parabolaSample α τ 4) = _ at hr2
  change abfhTangentLine (parabolaSample α τ 1) (parabolaSample α τ 2) (parabolaSample α τ 3)
      (parabolaSample α τ 4) (parabolaSample α τ 5) = _ at hr3
  change abfhTangentLine (parabolaSample α τ 2) (parabolaSample α τ 3) (parabolaSample α τ 4)
      (parabolaSample α τ 5) (parabolaSample α τ 6) = _ at hr4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [hr2, hr3]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine mul_ne_zero (hc 1) (mul_ne_zero (hc 0) ?_)
    rw [show t 0 2 = τ 2 from rfl, show t 1 2 = 0 from hτ3,
      show 2 * (α / 2) * τ 2 * -1 - -1 * (2 * (α / 2) * 0) = -(α * τ 2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hα hτ2_ne)
  · dsimp only; rw [hr3, hr4]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine mul_ne_zero (hc 2) (mul_ne_zero (hc 1) ?_)
    rw [show t 1 2 = 0 from hτ3, show t 2 2 = τ 4 from rfl,
      show 2 * (α / 2) * 0 * -1 - -1 * (2 * (α / 2) * τ 4) = α * τ 4 by ring]
    exact mul_ne_zero hα hτ4_ne
  · simp only [parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show ((α / 2 * τ 2 ^ 2 - α / 2 * 0 ^ 2) * (τ 2 - τ 4) -
        (τ 2 - 0) * (α / 2 * τ 2 ^ 2 - α / 2 * τ 4 ^ 2)) / 2 =
        (α / 4) * τ 2 * τ 4 * (τ 4 - τ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hα (by norm_num))
      hτ2_ne) hτ4_ne) (sub_ne_zero.mpr (hτ (by decide : (2 : Fin 7) < 4)).ne')

private lemma parabolaCompact_subset_domain {α c₀ C₀ : ℝ} (hα : α ≠ 0) (hc : 0 < c₀) :
    parabolaCompact α c₀ C₀ ⊆ rescaledConicCurvDomain ∩ nondegDomain := by
  rintro _ ⟨τ, hτ, rfl⟩
  have hmono := strictMono_of_mem_stencilBox hc hτ
  exact ⟨(parabolaSample_mem_rescaledConicCurvDomain hα hmono hτ.1).2.2,
    parabolaSample_mem_nondegDomain hα hmono hτ.1⟩

private lemma exists_uniform_parabola_bounds {α c₀ C₀ : ℝ} (hα : α ≠ 0) (hc : 0 < c₀) :
    ∃ δ > 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∀ τ ∈ stencilBox c₀ C₀,
      let p₀ : E7 := (0, parabolaSample α τ)
      (∀ p ∈ Metric.closedBall p₀ (δ / 2), p ∈ rescaledConicCurvDomain ∩ nondegDomain) ∧
      ‖fderiv ℝ rescaledCurvMap p₀‖ ≤ M₁ ∧
      (∀ p ∈ Metric.closedBall p₀ (δ / 2), ∀ q ∈ Metric.closedBall p₀ (δ / 2),
        |rescaledCurvMap p - rescaledCurvMap q| ≤ M₁ * ‖p - q‖) ∧
      (∀ p ∈ Metric.closedBall p₀ (δ / 2), ∀ q ∈ Metric.closedBall p₀ (δ / 2),
        |rescaledCurvMap p - rescaledCurvMap q - fderiv ℝ rescaledCurvMap p₀ (p - q)| ≤
          M₂ * (‖p - p₀‖ + ‖q - p₀‖) * ‖p - q‖) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := (isCompact_parabolaCompact α c₀ C₀).exists_cthickening_subset_open
    (isOpen_rescaledConicCurvDomain.inter isOpen_nondegDomain)
    (parabolaCompact_subset_domain hα hc)
  let K : Set E7 := Metric.cthickening (r / 2) (parabolaCompact α c₀ C₀)
  have hK_cmp : IsCompact K := (isCompact_parabolaCompact α c₀ C₀).cthickening
  have hK_sub : K ⊆ rescaledConicCurvDomain ∩ nondegDomain :=
    (Metric.cthickening_mono (half_le_self hr_pos.le) _).trans hr_sub
  have hK_dom : K ⊆ rescaledConicCurvDomain := hK_sub.trans Set.inter_subset_left
  have hcd2 : ContDiffOn ℝ 2 rescaledCurvMap rescaledConicCurvDomain :=
    contDiffOn_rescaledConicCurv 2
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ rescaledCurvMap) rescaledConicCurvDomain :=
    hcd2.fderiv_of_isOpen isOpen_rescaledConicCurvDomain (by norm_num)
  have hfd_cont : ContinuousOn (fderiv ℝ rescaledCurvMap) K :=
    (hcd2.continuousOn_fderiv_of_isOpen isOpen_rescaledConicCurvDomain (by norm_num)).mono hK_dom
  obtain ⟨B₁, hB₁⟩ := hK_cmp.exists_bound_of_continuousOn hfd_cont
  have hD2_cont_dom : ContinuousOn (fun x : E7 ↦ fderiv ℝ (fderiv ℝ rescaledCurvMap) x)
      rescaledConicCurvDomain :=
    hfd_cd.continuousOn_fderiv_of_isOpen isOpen_rescaledConicCurvDomain (by norm_num)
  obtain ⟨B₂, hB₂⟩ := hK_cmp.exists_bound_of_continuousOn (hD2_cont_dom.mono hK_dom)
  let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0
  refine ⟨r, hr_pos, M₁, le_max_right _ _, M₂, le_max_right _ _, fun τ hτ ↦ ?_⟩
  intro p₀
  have hp₀_mem : p₀ ∈ parabolaCompact α c₀ C₀ := ⟨τ, hτ, rfl⟩
  have hball_sub : Metric.closedBall p₀ (r / 2) ⊆ K :=
    Metric.closedBall_subset_cthickening hp₀_mem (r / 2)
  have hmem_both : ∀ x ∈ Metric.closedBall p₀ (r / 2), x ∈ rescaledConicCurvDomain ∩ nondegDomain :=
    fun x hx ↦ hK_sub (hball_sub hx)
  have hmem_dom : ∀ x ∈ Metric.closedBall p₀ (r / 2), x ∈ rescaledConicCurvDomain :=
    fun x hx ↦ (hmem_both x hx).1
  have hdiff : ∀ x ∈ Metric.closedBall p₀ (r / 2), DifferentiableAt ℝ rescaledCurvMap x :=
    fun x hx ↦ (contDiffAt_rescaledConicCurv (n := 2) (hmem_dom x hx)).differentiableAt
      (by norm_num)
  have hfd_diff : ∀ x ∈ Metric.closedBall p₀ (r / 2),
      DifferentiableAt ℝ (fderiv ℝ rescaledCurvMap) x := fun x hx ↦
    ((hfd_cd.contDiffAt (isOpen_rescaledConicCurvDomain.mem_nhds
      (hmem_dom x hx)))).differentiableAt one_ne_zero
  have hp₀_ball : p₀ ∈ Metric.closedBall p₀ (r / 2) :=
    Metric.mem_closedBall_self (half_pos hr_pos).le
  refine ⟨hmem_both, (hB₁ p₀ (hball_sub hp₀_ball)).trans (le_max_left B₁ 0),
      fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hmv := (convex_closedBall p₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun x hx ↦ (hB₁ x (hball_sub hx)).trans (le_max_left B₁ 0)) hq hp
    simpa only [Real.norm_eq_abs] using hmv
  · set R : ℝ := max ‖p - p₀‖ ‖q - p₀‖
    have hpR : p ∈ Metric.closedBall p₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
    have hqR : q ∈ Metric.closedBall p₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _
    have hR_le : R ≤ r / 2 := max_le
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq)
    have hR_sub : Metric.closedBall p₀ R ⊆ Metric.closedBall p₀ (r / 2) :=
      Metric.closedBall_subset_closedBall hR_le
    have hbd_fd : ∀ x ∈ Metric.closedBall p₀ R,
        ‖fderiv ℝ rescaledCurvMap x - fderiv ℝ rescaledCurvMap p₀‖ ≤ M₂ * R := fun x hx ↦ by
      have hmv := (convex_closedBall p₀ R).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ hfd_diff y (hR_sub hy))
        (fun y hy ↦ (hB₂ y (hball_sub (hR_sub hy))).trans (le_max_left B₂ 0))
        (Metric.mem_closedBall_self (le_trans (norm_nonneg _) (le_max_left _ _))) hx
      have hxR : ‖x - p₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      exact hmv.trans (mul_le_mul_of_nonneg_left hxR (le_max_right B₂ 0))
    have hmv' := (convex_closedBall p₀ R).norm_image_sub_le_of_norm_fderiv_le'
      (fun x hx ↦ hdiff x (hR_sub hx)) hbd_fd hqR hpR
    have hR_sum : R ≤ ‖p - p₀‖ + ‖q - p₀‖ := max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    rw [Real.norm_eq_abs] at hmv'
    exact hmv'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR_sum (le_max_right B₂ 0)) (norm_nonneg _))

end UniformParabolaBounds

/-! ### Section 2: Odd-Perturbation Derivative Vanishing on Symmetric Parabola Stencils -/

section OddDerivativeVanishing

private lemma reflectX_add (p q : EuclideanSpace ℝ (Fin 2)) :
    reflectX (p + q) = reflectX p + reflectX q := by
  ext i; fin_cases i <;> simp [reflectX_apply_zero, reflectX_apply_one]; ring

private lemma reflectX_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX (c • p) = c • reflectX p := by
  ext i; fin_cases i <;> simp [reflectX_apply_zero, reflectX_apply_one]

/-- **Odd-perturbation vanishing of the Fréchet derivative of `rescaledConicCurv`**: for `α ≠ 0`,
a strictly monotone stencil `τ` with `τ 3 = 0` and reflection symmetry `τ (Fin.rev k) = -τ k`,
any antisymmetric perturbation `W` satisfying `reverseReflect W = -W` lies in the kernel of
`fderiv ℝ (fun q ↦ rescaledConicCurv q.1 q.2) (0, parabolaSample α τ)`. -/
theorem fderiv_rescaledConicCurv_odd_eq_zero {α : ℝ} (hα : α ≠ 0) {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) (hτ_sym : ∀ k : Fin 7, τ (Fin.rev k) = -τ k)
    {W : Fin 7 → EuclideanSpace ℝ (Fin 2)} (hW : reverseReflect W = -W) :
    fderiv ℝ (fun q : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) ↦ rescaledConicCurv q.1 q.2)
      (0, parabolaSample α τ) (0, W) = 0 := by
  let p₀ : E7 := (0, parabolaSample α τ)
  have hp₀ : p₀ ∈ rescaledConicCurvDomain :=
    (parabolaSample_mem_rescaledConicCurvDomain hα hτ hτ3).2.2
  have hF_diff : DifferentiableAt ℝ rescaledCurvMap p₀ :=
    (contDiffAt_rescaledConicCurv (n := 1) hp₀).differentiableAt one_ne_zero
  let c : ℝ → E7 := fun t ↦ p₀ + t • (0, W)
  have hc0 : c 0 = p₀ := by simp [c]
  have hc_at : HasDerivAt c (0, W) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const ((0, W) : E7)).const_add p₀ using 1
    simp
  have hFc : HasDerivAt (rescaledCurvMap ∘ c) (fderiv ℝ rescaledCurvMap p₀ (0, W)) 0 := by
    have hFd : HasFDerivAt rescaledCurvMap (fderiv ℝ rescaledCurvMap p₀) (c 0) := by
      rw [hc0]; exact hF_diff.hasFDerivAt
    exact hFd.comp_hasDerivAt 0 hc_at
  have heven : ∀ t : ℝ, (rescaledCurvMap ∘ c) (-t) = (rescaledCurvMap ∘ c) t := fun t ↦ by
    have hrr : reverseReflect (parabolaSample α τ + (-t) • W) = parabolaSample α τ + t • W := by
      ext k i
      rw [reverseReflect_def, Pi.add_apply, Pi.smul_apply, reflectX_add, reflectX_smul]
      have hpk : reflectX (parabolaSample α τ (Fin.rev k)) = parabolaSample α τ k := by
        have := congrFun (reverseReflect_parabolaSample α hτ_sym) k
        rwa [reverseReflect_def] at this
      have hwk : reflectX (W (Fin.rev k)) = -W k := by
        have := congrFun hW k
        rwa [reverseReflect_def] at this
      rw [hpk, hwk]; simp [PiLp.add_apply, PiLp.smul_apply]
    change rescaledConicCurv (0 + (-t) * 0) (parabolaSample α τ + (-t) • W) =
      rescaledConicCurv (0 + t * 0) (parabolaSample α τ + t • W)
    rw [mul_zero, add_zero, mul_zero, add_zero, ← hrr, rescaledConicCurv_reverseReflect]
  have hneg : HasDerivAt (fun t ↦ (rescaledCurvMap ∘ c) (-t))
      (-fderiv ℝ rescaledCurvMap p₀ (0, W)) 0 := by
    have h1 : HasDerivAt (rescaledCurvMap ∘ c) (fderiv ℝ rescaledCurvMap p₀ (0, W)) (-0) := by
      simpa only [neg_zero] using hFc
    simpa only [Function.comp_def, mul_neg_one, smul_eq_mul] using
      h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hneg' : HasDerivAt (fun t ↦ (rescaledCurvMap ∘ c) (-t))
      (fderiv ℝ rescaledCurvMap p₀ (0, W)) 0 := by
    simpa only [heven] using hFc
  change fderiv ℝ rescaledCurvMap p₀ (0, W) = 0
  linarith [hneg.unique hneg']

end OddDerivativeVanishing

/-! ### Section 3: Exact Osculating-Conic Reproduction via Parabolic Rescaling -/

section OsculatingReproduction

private lemma abfhTangentLine_parabolicScale_cross_ne_zero {h : ℝ} (hh : h ≠ 0)
    {Z₀ Z₁ Z₂ Z₃ Z₄ W₀ W₁ W₂ W₃ W₄ : EuclideanSpace ℝ (Fin 2)}
    (hne : (abfhTangentLine Z₀ Z₁ Z₂ Z₃ Z₄ ⨯₃ abfhTangentLine W₀ W₁ W₂ W₃ W₄) 2 ≠ 0) :
    (abfhTangentLine (parabolicScale h Z₀) (parabolicScale h Z₁)
        (parabolicScale h Z₂) (parabolicScale h Z₃) (parabolicScale h Z₄) ⨯₃
      abfhTangentLine (parabolicScale h W₀) (parabolicScale h W₁)
        (parabolicScale h W₂) (parabolicScale h W₃) (parabolicScale h W₄)) 2 ≠ 0 := by
  let r₁ := abfhTangentLine Z₀ Z₁ Z₂ Z₃ Z₄
  let r₂ := abfhTangentLine W₀ W₁ W₂ W₃ W₄
  rw [abfhTangentLine_parabolicScale, abfhTangentLine_parabolicScale]
  change ((h ^ 10 • ![h * r₁ 0, r₁ 1, h ^ 2 * r₁ 2]) ⨯₃
    (h ^ 10 • ![h * r₂ 0, r₂ 1, h ^ 2 * r₂ 2])) 2 ≠ 0
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [(projLineMeet_parabolicScale hh r₁ r₂).1]
  exact mul_ne_zero (pow_ne_zero 10 hh) (mul_ne_zero (pow_ne_zero 10 hh) (mul_ne_zero hh hne))

private lemma projLineMeet_abfhTangentLine_parabolicScale {h : ℝ} (hh : h ≠ 0)
    (Z₀ Z₁ Z₂ Z₃ Z₄ W₀ W₁ W₂ W₃ W₄ : EuclideanSpace ℝ (Fin 2)) :
    projLineMeet
        (abfhTangentLine (parabolicScale h Z₀) (parabolicScale h Z₁)
          (parabolicScale h Z₂) (parabolicScale h Z₃) (parabolicScale h Z₄))
        (abfhTangentLine (parabolicScale h W₀) (parabolicScale h W₁)
          (parabolicScale h W₂) (parabolicScale h W₃) (parabolicScale h W₄)) =
      parabolicScale h (projLineMeet
        (abfhTangentLine Z₀ Z₁ Z₂ Z₃ Z₄) (abfhTangentLine W₀ W₁ W₂ W₃ W₄)) := by
  rw [abfhTangentLine_parabolicScale, abfhTangentLine_parabolicScale,
    projLineMeet_smul_left (pow_ne_zero 10 hh), projLineMeet_smul_right (pow_ne_zero 10 hh),
    (projLineMeet_parabolicScale hh _ _).2]

private lemma curve_conicCurv_eq_rescaledConicCurv {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ h : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (hh : 0 < h) (s : Fin 7 → ℝ)
    (hdom : (h ^ 2, fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s k - s₀))) ∈
      nondegDomain) :
    conicCurv (γ (s 0)) (γ (s 1)) (γ (s 2)) (γ (s 3)) (γ (s 4)) (γ (s 5)) (γ (s 6)) =
      rescaledConicCurv (h ^ 2)
        (fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s k - s₀))) := by
  let Z : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s k - s₀))
  let θ := frenetFrameAngle γ s₀
  have hpt : ∀ k : Fin 7, γ (s k) =
      EuclideanGeometry.planarRot θ (parabolicScale h (Z k)) + γ s₀ := fun k ↦ by
    dsimp only [Z]
    rw [parabolicScale_inv_cancel hh.ne', ← curve_eq_planarRot_frenetLocalCurve hγ' (s k - s₀),
      add_sub_cancel]
  obtain ⟨hm23_Z, hm34_Z, _⟩ := hdom
  have hm23_P := abfhTangentLine_parabolicScale_cross_ne_zero hh.ne' hm23_Z
  have hm34_P := abfhTangentLine_parabolicScale_cross_ne_zero hh.ne' hm34_Z
  rw [hpt 0, hpt 1, hpt 2, hpt 3, hpt 4, hpt 5, hpt 6,
    conicCurv_planarRot θ (γ s₀) (parabolicScale h (Z 0)) (parabolicScale h (Z 1))
      (parabolicScale h (Z 2)) (parabolicScale h (Z 3)) (parabolicScale h (Z 4))
      (parabolicScale h (Z 5)) (parabolicScale h (Z 6)) hm23_P hm34_P,
    conicCurv_parabolicScale_eq_rescaledConicCurv hh Z]

private lemma isBigO_norm_rescaled_frenetLocalCurve_sub_parabola
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    ∃ C_par ≥ 0, ∀ᶠ σ in 𝓝 (0 : ℝ),
      |frenetLocalCurve γ s₀ σ 0 - ‖deriv γ s₀‖ * σ| ≤ C_par * |σ| ^ 2 ∧
      |frenetLocalCurve γ s₀ σ 1 -
        (EuclideanGeometry.planarSignedCurvature γ s₀ / 2) * (‖deriv γ s₀‖ * σ) ^ 2| ≤
        C_par * |σ| ^ 3 := by
  obtain ⟨Cx, hCx⟩ :=
    (frenetLocalCurve_coord0_sub_linear_isBigO_sq (hγ.of_le (by norm_num)) hγ').bound
  obtain ⟨Cy, hCy⟩ := (frenetLocalCurve_coord1_sub_quad_isBigO_cube hγ hγ').bound
  refine ⟨max |Cx| |Cy|, le_trans (abs_nonneg Cx) (le_max_left _ _), ?_⟩
  filter_upwards [hCx, hCy] with σ hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hx hy
  refine ⟨hx.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cx).trans (le_max_left _ _))
    (by positivity)),
    hy.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cy).trans (le_max_right _ _))
      (by positivity))⟩

private noncomputable def meetQ2Coord0 (q : E7) : ℝ :=
  projLineMeet (abfhTangentLine (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4))
    (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5)) 0

private noncomputable def meetQ3Coord0 (q : E7) : ℝ :=
  projLineMeet (abfhTangentLine (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5))
    (abfhTangentLine (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6)) 0

private lemma continuousOn_Q_coords {K : Set E7} (hK : K ⊆ nondegDomain) :
    ContinuousOn meetQ2Coord0 K ∧ ContinuousOn meetQ3Coord0 K := by
  have hZk : ∀ k : Fin 7, Continuous (fun q : E7 ↦ q.2 k) :=
    fun k ↦ (continuous_apply k).comp continuous_snd
  have hr2 := continuous_abfhTangentLine_coord (hZk 0) (hZk 1) (hZk 2) (hZk 3) (hZk 4)
  have hr3 := continuous_abfhTangentLine_coord (hZk 1) (hZk 2) (hZk 3) (hZk 4) (hZk 5)
  have hr4 := continuous_abfhTangentLine_coord (hZk 2) (hZk 3) (hZk 4) (hZk 5) (hZk 6)
  have hc23 := continuous_cross3 hr2 hr3
  have hc34 := continuous_cross3 hr3 hr4
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hca : ContinuousAt (fun p : E7 ↦ (abfhTangentLine (p.2 0) (p.2 1) (p.2 2) (p.2 3) (p.2 4)
        ⨯₃ abfhTangentLine (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5)) 0 /
        (abfhTangentLine (p.2 0) (p.2 1) (p.2 2) (p.2 3) (p.2 4) ⨯₃
        abfhTangentLine (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5)) 2) q :=
      (hc23 0).continuousAt.div (hc23 2).continuousAt (hK hq).1
    refine (hca.congr (Filter.Eventually.of_forall fun p ↦ ?_)).continuousWithinAt
    dsimp only [meetQ2Coord0]; rw [projLineMeet_def, dehomog_def]; rfl
  · have hca : ContinuousAt (fun p : E7 ↦ (abfhTangentLine (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5)
        ⨯₃ abfhTangentLine (p.2 2) (p.2 3) (p.2 4) (p.2 5) (p.2 6)) 0 /
        (abfhTangentLine (p.2 1) (p.2 2) (p.2 3) (p.2 4) (p.2 5) ⨯₃
        abfhTangentLine (p.2 2) (p.2 3) (p.2 4) (p.2 5) (p.2 6)) 2) q :=
      (hc34 0).continuousAt.div (hc34 2).continuousAt (hK hq).2.1
    refine (hca.congr (Filter.Eventually.of_forall fun p ↦ ?_)).continuousWithinAt
    dsimp only [meetQ3Coord0]; rw [projLineMeet_def, dehomog_def]; rfl

private lemma osculating_parabolic_close
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (_hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i) :
    ∃ K₀ ≥ 0, ∀ᶠ h in 𝓝[>] 0,
      let α := EuclideanGeometry.planarSignedCurvature γ s₀
      let τ : Fin 7 → ℝ := fun k ↦ ‖deriv γ s₀‖ * ((s h k - s₀) / h)
      let Z_loc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀))
      let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
        fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
      0 < h ∧
      τ ∈ stencilBox (‖deriv γ s₀‖ * c_min) (‖deriv γ s₀‖ * C_max) ∧
      ‖((h ^ 2, Z_loc) : E7) - (0, parabolaSample α τ)‖ ≤ K₀ * h ∧
      ‖((h ^ 2, Z_osc) : E7) - (0, parabolaSample α τ)‖ ≤ K₀ * h ∧
      ‖((h ^ 2, Z_loc) : E7) - (h ^ 2, Z_osc)‖ ≤ K₀ * h ^ 3 := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set x₁ := ‖deriv γ s₀‖
  have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  obtain ⟨C_par, _, hpar_ev⟩ := isBigO_norm_rescaled_frenetLocalCurve_sub_parabola
    (hγ.of_le (by norm_num)) hγ'
  obtain ⟨C₅, hC₅_ev⟩ :=
    (frenetLocalCurve_sub_frenetOsculatingCurve_isBigO_pow_five hγ hγ' hκ).bound
  have hcomb : ∀ᶠ σ in 𝓝 (0 : ℝ),
      |frenetLocalCurve γ s₀ σ 0 - x₁ * σ| ≤ C_par * |σ| ^ 2 ∧
      |frenetLocalCurve γ s₀ σ 1 - (α / 2) * (x₁ * σ) ^ 2| ≤ C_par * |σ| ^ 3 ∧
      ‖frenetLocalCurve γ s₀ σ - frenetOsculatingCurve γ s₀ σ‖ ≤ |C₅| * |σ| ^ 5 := by
    filter_upwards [hpar_ev, hC₅_ev] with σ ⟨h1, h2⟩ h3
    refine ⟨h1, h2, ?_⟩
    simpa [Real.norm_eq_abs, abs_pow] using h3.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₅) (by positivity))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb
  let K_loc : ℝ := C_par * C_max ^ 2 + C_par * C_max ^ 3
  let K_diff : ℝ := 2 * |C₅| * C_max ^ 5
  let K₀ : ℝ := max 1 (K_loc + K_diff)
  refine ⟨K₀, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ_pos hC)), hs]
    with h hpos hlt ⟨hs3, hmax, hsep⟩
  have hpos' : 0 < h := hpos
  have hh1 : h ≤ 1 := (lt_of_lt_of_le hlt.2 (min_le_left _ _)).le
  have hhδ : h < δ / C_max := lt_of_lt_of_le hlt.2 (min_le_right _ _)
  let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
  let Z_loc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀))
  let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
  have hτ_mem : τ ∈ stencilBox (x₁ * c_min) (x₁ * C_max) := by
    refine ⟨by simp [τ, hs3], fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [show τ k = x₁ * ((s h k - s₀) / h) from rfl, abs_mul, abs_of_pos hx1_pos, abs_div,
        abs_of_pos hpos', mul_div_assoc', div_le_iff₀ hpos']
      have h1 := mul_le_mul_of_nonneg_left (hmax k) hx1_pos.le
      linarith
    · rw [show τ j - τ i = x₁ * ((s h j - s h i) / h) by dsimp only [τ]; ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos').mpr (by linarith [hsep i j hij]))
        hx1_pos.le
  have hball : ∀ k : Fin 7, s h k - s₀ ∈ Metric.ball (0 : ℝ) δ := fun k ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hmax k).trans_lt ((mul_lt_mul_of_pos_left hhδ hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
  have hloc_dist : ∀ k : Fin 7, ‖Z_loc k - parabolaSample α τ k‖ ≤ K_loc * h := fun k ↦ by
    have hb := hδ_ball (s h k - s₀) (hball k)
    have hc0 : |(Z_loc k - parabolaSample α τ k) 0| ≤ C_par * C_max ^ 2 * h := by
      have heq : (Z_loc k - parabolaSample α τ k) 0 =
          (frenetLocalCurve γ s₀ (s h k - s₀) 0 - x₁ * (s h k - s₀)) / h := by
        dsimp only [Z_loc, τ]
        rw [PiLp.sub_apply, parabolicScale_apply_zero, parabolaSample_def]
        simp only [Matrix.cons_val_zero]; field_simp [hpos'.ne']
      rw [heq, abs_div, abs_of_pos hpos', div_le_iff₀ hpos']
      exact hb.1.trans ((by gcongr; exact hmax k :
        C_par * |s h k - s₀| ^ 2 ≤ C_par * (C_max * h) ^ 2).trans_eq (by ring))
    have hc1 : |(Z_loc k - parabolaSample α τ k) 1| ≤ C_par * C_max ^ 3 * h := by
      have heq : (Z_loc k - parabolaSample α τ k) 1 =
          (frenetLocalCurve γ s₀ (s h k - s₀) 1 - (α / 2) * (x₁ * (s h k - s₀)) ^ 2) / h ^ 2 := by
        dsimp only [Z_loc, τ]
        rw [PiLp.sub_apply, parabolicScale_apply_one, parabolaSample_def]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hpos'.ne']
      rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hpos'), div_le_iff₀ (sq_pos_of_pos hpos')]
      exact hb.2.1.trans ((by gcongr; exact hmax k :
        C_par * |s h k - s₀| ^ 3 ≤ C_par * (C_max * h) ^ 3).trans_eq (by ring))
    exact (norm_le_abs_add_abs _).trans (by dsimp only [K_loc]; linarith)
  have hdiff_dist : ∀ k : Fin 7, ‖Z_loc k - Z_osc k‖ ≤ K_diff * h ^ 3 := fun k ↦ by
    have hb := (hδ_ball (s h k - s₀) (hball k)).2.2.trans
      (by gcongr; exact hmax k : |C₅| * |s h k - s₀| ^ 5 ≤ |C₅| * (C_max * h) ^ 5)
    have hcoord : ∀ j : Fin 2, |frenetLocalCurve γ s₀ (s h k - s₀) j -
        frenetOsculatingCurve γ s₀ (s h k - s₀) j| ≤ |C₅| * (C_max * h) ^ 5 := fun j ↦ by
      have ha := PiLp.norm_apply_le
        (frenetLocalCurve γ s₀ (s h k - s₀) - frenetOsculatingCurve γ s₀ (s h k - s₀)) j
      rw [PiLp.sub_apply, Real.norm_eq_abs] at ha; exact ha.trans hb
    have hc0 : |(Z_loc k - Z_osc k) 0| ≤ |C₅| * C_max ^ 5 * h ^ 3 := by
      have heq : (Z_loc k - Z_osc k) 0 = (frenetLocalCurve γ s₀ (s h k - s₀) 0 -
          frenetOsculatingCurve γ s₀ (s h k - s₀) 0) / h := by
        dsimp only [Z_loc, Z_osc]
        rw [PiLp.sub_apply, parabolicScale_apply_zero, parabolicScale_apply_zero]
        field_simp [hpos'.ne']
      rw [heq, abs_div, abs_of_pos hpos', div_le_iff₀ hpos']
      have hh43 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hpos'.le 3]
      exact (hcoord 0).trans (by
        calc |C₅| * (C_max * h) ^ 5 = |C₅| * C_max ^ 5 * h ^ 4 * h := by ring
          _ ≤ |C₅| * C_max ^ 5 * h ^ 3 * h := by gcongr)
    have hc1 : |(Z_loc k - Z_osc k) 1| ≤ |C₅| * C_max ^ 5 * h ^ 3 := by
      have heq : (Z_loc k - Z_osc k) 1 = (frenetLocalCurve γ s₀ (s h k - s₀) 1 -
          frenetOsculatingCurve γ s₀ (s h k - s₀) 1) / h ^ 2 := by
        dsimp only [Z_loc, Z_osc]
        rw [PiLp.sub_apply, parabolicScale_apply_one, parabolicScale_apply_one]
        field_simp [hpos'.ne']
      rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hpos'), div_le_iff₀ (sq_pos_of_pos hpos')]
      exact (hcoord 1).trans_eq (by ring)
    exact (norm_le_abs_add_abs _).trans (by dsimp only [K_diff]; linarith)
  have hh21 : ‖(h ^ 2 : ℝ) - 0‖ ≤ K₀ * h := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    have h1 : h ^ 2 ≤ h := by nlinarith
    exact h1.trans (le_mul_of_one_le_left hpos'.le (le_max_left 1 _))
  have hK_le : K_loc ≤ K₀ := (le_add_of_nonneg_right (by positivity : 0 ≤ K_diff)).trans
    (le_max_right 1 _)
  have hKd_le : K_diff ≤ K₀ := (le_add_of_nonneg_left (by positivity : 0 ≤ K_loc)).trans
    (le_max_right 1 _)
  have hZ_loc_norm : ‖((h ^ 2, Z_loc) : E7) - (0, parabolaSample α τ)‖ ≤ K₀ * h := by
    rw [Prod.norm_def]
    refine max_le hh21 ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
      (hloc_dist k).trans (mul_le_mul_of_nonneg_right hK_le hpos'.le))
  have hZ_osc_norm : ‖((h ^ 2, Z_osc) : E7) - (0, parabolaSample α τ)‖ ≤ K₀ * h := by
    rw [Prod.norm_def]
    refine max_le hh21 ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_)
    have htri : ‖Z_osc k - parabolaSample α τ k‖ ≤
        ‖Z_loc k - parabolaSample α τ k‖ + ‖Z_loc k - Z_osc k‖ := by
      have hsub := norm_sub_le (Z_osc k - Z_loc k) (parabolaSample α τ k - Z_loc k)
      rw [norm_sub_rev (Z_osc k) (Z_loc k), norm_sub_rev (parabolaSample α τ k) (Z_loc k)] at hsub
      simpa [sub_sub_sub_cancel_right, add_comm] using hsub
    have h31 : h ^ 3 ≤ h := by nlinarith [pow_nonneg hpos'.le 2]
    have hkd : K_diff * h ^ 3 ≤ K_diff * h := mul_le_mul_of_nonneg_left h31 (by positivity)
    exact htri.trans (by
      have := hloc_dist k; have := hdiff_dist k; have := le_max_right (1 : ℝ) (K_loc + K_diff)
      change _ ≤ K₀ * h; nlinarith)
  have hZ_diff_norm : ‖((h ^ 2, Z_loc) : E7) - (h ^ 2, Z_osc)‖ ≤ K₀ * h ^ 3 := by
    rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero]
    refine max_le (by positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦
      (hdiff_dist k).trans (mul_le_mul_of_nonneg_right hKd_le (pow_nonneg hpos'.le 3)))
  exact ⟨hpos', hτ_mem, hZ_loc_norm, hZ_osc_norm, hZ_diff_norm⟩

private lemma osculating_stencil_conicCurv_eq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ h : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0)
    (hpos : 0 < h) (s : Fin 7 → ℝ) (hs3 : s 3 = s₀)
    (hs_inj : Function.Injective (fun k ↦ frenetOsculatingCurve γ s₀ (s k - s₀)))
    (hs_on : ∀ k : Fin 7, EuclideanGeometry.IsOnConic (frenetOsculatingMatrix γ s₀)
      (EuclideanGeometry.affineToProj (frenetOsculatingCurve γ s₀ (s k - s₀))))
    (hq_dom : (h ^ 2, fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s k - s₀))) ∈
      nondegDomain)
    (hQ₂_neg : meetQ2Coord0
      (h ^ 2, fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s k - s₀))) < 0)
    (hQ₃_pos : 0 < meetQ3Coord0
      (h ^ 2, fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s k - s₀)))) :
    rescaledConicCurv (h ^ 2)
        (fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s k - s₀))) =
      EuclideanGeometry.planarSignedCurvature γ s₀ := by
  let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s k - s₀))
  let P : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ frenetOsculatingCurve γ s₀ (s k - s₀)
  have hPk_par : ∀ k : Fin 7, P k = parabolicScale h (Z_osc k) := fun k ↦
    (parabolicScale_inv_cancel hpos.ne' (P k)).symm
  obtain ⟨hm23_Z, hm34_Z, hTri_Z⟩ := hq_dom
  have hm23_P : (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) ⨯₃
      abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) 2 ≠ 0 := by
    rw [hPk_par 0, hPk_par 1, hPk_par 2, hPk_par 3, hPk_par 4, hPk_par 5]
    exact abfhTangentLine_parabolicScale_cross_ne_zero hpos.ne' hm23_Z
  have hm34_P : (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5) ⨯₃
      abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) 2 ≠ 0 := by
    rw [hPk_par 1, hPk_par 2, hPk_par 3, hPk_par 4, hPk_par 5, hPk_par 6]
    exact abfhTangentLine_parabolicScale_cross_ne_zero hpos.ne' hm34_Z
  have hTri_P : signedAreaCW (P 2) (P 3) (P 4) ≠ 0 := by
    rw [hPk_par 2, hPk_par 3, hPk_par 4, signedAreaCW_parabolicScale]
    exact mul_ne_zero (pow_ne_zero 3 hpos.ne') hTri_Z
  have hQ₂_P : projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
      (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) = parabolicScale h
        (projLineMeet (abfhTangentLine (Z_osc 0) (Z_osc 1) (Z_osc 2) (Z_osc 3) (Z_osc 4))
          (abfhTangentLine (Z_osc 1) (Z_osc 2) (Z_osc 3) (Z_osc 4) (Z_osc 5))) := by
    rw [hPk_par 0, hPk_par 1, hPk_par 2, hPk_par 3, hPk_par 4, hPk_par 5]
    exact projLineMeet_abfhTangentLine_parabolicScale hpos.ne' _ _ _ _ _ _ _ _ _ _
  have hQ₃_P : projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) = parabolicScale h
        (projLineMeet (abfhTangentLine (Z_osc 1) (Z_osc 2) (Z_osc 3) (Z_osc 4) (Z_osc 5))
          (abfhTangentLine (Z_osc 2) (Z_osc 3) (Z_osc 4) (Z_osc 5) (Z_osc 6))) := by
    rw [hPk_par 1, hPk_par 2, hPk_par 3, hPk_par 4, hPk_par 5, hPk_par 6]
    exact projLineMeet_abfhTangentLine_parabolicScale hpos.ne' _ _ _ _ _ _ _ _ _ _
  have hP3 : frenetOsculatingCurve γ s₀ 0 = P 3 := by simp [P, hs3]
  have hx1_pos : 0 < ‖deriv γ s₀‖ := norm_pos_iff.mpr hγ'
  have hOrientL : ⟪deriv (frenetOsculatingCurve γ s₀) 0,
      projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
        (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) - P 3⟫_ℝ < 0 := by
    rw [hQ₂_P, ← hP3, frenetOsculatingCurve_zero, sub_zero, deriv_frenetOsculatingCurve_zero hγ',
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, parabolicScale_apply_zero, mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hQ₂_neg) hx1_pos
  have hOrientR : 0 < ⟪deriv (frenetOsculatingCurve γ s₀) 0,
      projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
        (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) - P 3⟫_ℝ := by
    rw [hQ₃_P, ← hP3, frenetOsculatingCurve_zero, sub_zero, deriv_frenetOsculatingCurve_zero hγ',
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, parabolicScale_apply_zero, mul_zero, add_zero]
    exact mul_pos (mul_pos hpos hQ₃_pos) hx1_pos
  have hconic := conicCurv_eq_planarSignedCurvature_of_isOnConic
    (frenetOsculatingMatrix_isSymm γ s₀) (frenetOsculatingMatrix_det_ne_zero hκ)
    hs_inj hs_on hTri_P hm23_P hm34_P (contDiffAt_frenetOsculatingCurve 2 γ s₀)
    hP3 (deriv_frenetOsculatingCurve_zero_ne_zero hγ')
    (eventually_isOnConic_frenetOsculatingCurve γ s₀) hOrientL hOrientR
  rw [planarSignedCurvature_frenetOsculatingCurve_zero hγ'] at hconic
  rw [← hconic, ← conicCurv_parabolicScale_eq_rescaledConicCurv hpos Z_osc,
    ← hPk_par 0, ← hPk_par 1, ← hPk_par 2, ← hPk_par 3, ← hPk_par 4, ← hPk_par 5, ← hPk_par 6]

private lemma exists_uniform_delta_on_compact {K : Set E7} (hK : IsCompact K)
    {f : E7 → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < η → |f x - f y| < ε := by
  obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)
    ε hε
  exact ⟨η, hη, fun x hx y hy hd ↦ by simpa [Real.dist_eq] using H x hx y hy hd⟩

private lemma Q_sign_uniform_of_compact {α c₀ : ℝ} (C₀ : ℝ) (hα : α ≠ 0) (hc : 0 < c₀) :
    ∃ η > 0, ∀ q ∈ Metric.cthickening η (parabolaCompact α c₀ C₀),
      q ∈ nondegDomain ∧
      ∀ τ ∈ stencilBox c₀ C₀, dist q (0, parabolaSample α τ) < η →
        meetQ2Coord0 q < 0 ∧ 0 < meetQ3Coord0 q := by
  obtain ⟨r, hr_pos, hr_sub⟩ := (isCompact_parabolaCompact α c₀ C₀).exists_cthickening_subset_open
    isOpen_nondegDomain (fun p hp ↦ (parabolaCompact_subset_domain hα hc hp).2)
  let K : Set E7 := Metric.cthickening (r / 2) (parabolaCompact α c₀ C₀)
  have hK_cmp : IsCompact K := (isCompact_parabolaCompact α c₀ C₀).cthickening
  have hK_sub : K ⊆ nondegDomain :=
    (Metric.cthickening_mono (half_le_self hr_pos.le) _).trans hr_sub
  obtain ⟨hQ₂_cont, hQ₃_cont⟩ := continuousOn_Q_coords hK_sub
  have hc4 : (0 : ℝ) < c₀ / 4 := div_pos hc (by norm_num)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := exists_uniform_delta_on_compact hK_cmp hQ₂_cont hc4
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := exists_uniform_delta_on_compact hK_cmp hQ₃_cont hc4
  let η : ℝ := min (r / 2) (min η₂ η₃)
  refine ⟨η, lt_min (half_pos hr_pos) (lt_min hη₂_pos hη₃_pos), fun q hq ↦ ?_⟩
  have hq_K : q ∈ K := Metric.cthickening_mono (min_le_left _ _) _ hq
  refine ⟨hK_sub hq_K, fun τ hτ hdist ↦ ?_⟩
  let p₀ : E7 := (0, parabolaSample α τ)
  have hp₀_cmp : p₀ ∈ parabolaCompact α c₀ C₀ := ⟨τ, hτ, rfl⟩
  have hp₀_K : p₀ ∈ K := Metric.self_subset_cthickening _ hp₀_cmp
  have hτ_mono : StrictMono τ := strictMono_of_mem_stencilBox hc hτ
  obtain ⟨hQ₂_p0, hQ₃_p0, _⟩ := parabolaSample_mem_rescaledConicCurvDomain hα hτ_mono hτ.1
  have h2_lt := hη₂ q hq_K p₀ hp₀_K (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3_lt := hη₃ q hq_K p₀ hp₀_K (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hτ2_le : τ 2 ≤ -c₀ := by
    have := hτ.2.2 2 3 (by decide); rw [hτ.1, zero_sub] at this; linarith
  have hτ4_ge : c₀ ≤ τ 4 := by
    have := hτ.2.2 3 4 (by decide); rw [hτ.1, sub_zero] at this; exact this
  have hp₀_2 : meetQ2Coord0 p₀ = τ 2 / 2 := by
    dsimp only [meetQ2Coord0, p₀]; rw [hQ₂_p0]; simp
  have hp₀_3 : meetQ3Coord0 p₀ = τ 4 / 2 := by
    dsimp only [meetQ3Coord0, p₀]; rw [hQ₃_p0]; simp
  rw [hp₀_2] at h2_lt; rw [hp₀_3] at h3_lt
  exact ⟨by linarith [(abs_lt.mp h2_lt).2], by linarith [(abs_lt.mp h3_lt).1]⟩

/-- **Exact reproduction of `planarSignedCurvature` on `frenetOsculatingCurve`**: for a regular
`C^5` curve with `planarSignedCurvature γ s₀ ≠ 0` and a quasi-uniform 7-point stencil `s h`
centered at `s h 3 = s₀`, the parabolically rescaled functional `rescaledConicCurv (h ^ 2)`
evaluated on the rescaled osculating conic points equals `planarSignedCurvature γ s₀` identically
for all sufficiently small `h > 0`. -/
theorem rescaledConicCurv_frenetOsculatingCurve_eq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i) :
    ∀ᶠ h in 𝓝[>] 0,
      rescaledConicCurv (h ^ 2)
          (fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))) =
        EuclideanGeometry.planarSignedCurvature γ s₀ := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set x₁ := ‖deriv γ s₀‖
  have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  let c₀ : ℝ := x₁ * c_min
  let C₀ : ℝ := x₁ * C_max
  have hc₀ : 0 < c₀ := mul_pos hx1_pos hc
  obtain ⟨η, hη_pos, hQ_sign⟩ := Q_sign_uniform_of_compact C₀ hκ hc₀
  obtain ⟨δ_osc, hδ_osc, _, hinj_osc, hOn_osc⟩ := exists_Ioo_injOn_frenetOsculatingCurve hγ'
  obtain ⟨K₀, hK₀, hclose⟩ := osculating_parabolic_close hγ hγ' hκ hc hC hs
  let h_max : ℝ := min (η / (K₀ + 1)) (δ_osc / C_max)
  have hh_max_pos : 0 < h_max := lt_min (div_pos hη_pos (by positivity)) (div_pos hδ_osc hC)
  filter_upwards [Ioo_mem_nhdsGT hh_max_pos, hclose, hs] with h hlt
    ⟨hpos, hτ_mem, _, hosc_dist, _⟩ ⟨hs3, hmax, _⟩
  have hhη : h < η / (K₀ + 1) := lt_of_lt_of_le hlt.2 (min_le_left _ _)
  have hhδ : h < δ_osc / C_max := lt_of_lt_of_le hlt.2 (min_le_right _ _)
  let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
  let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
  let p₀ : E7 := (0, parabolaSample α τ)
  let q : E7 := (h ^ 2, Z_osc)
  have hdist_lt : dist q p₀ < η := by
    rw [dist_eq_norm]
    exact hosc_dist.trans_lt (by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < K₀ + 1)).mp hhη
      nlinarith [hpos.le])
  have hp₀_cmp : p₀ ∈ parabolaCompact α c₀ C₀ := ⟨τ, hτ_mem, rfl⟩
  have hq_th : q ∈ Metric.cthickening η (parabolaCompact α c₀ C₀) :=
    Metric.closedBall_subset_cthickening hp₀_cmp η
      (by rw [Metric.mem_closedBall]; exact hdist_lt.le)
  have ⟨hq_dom, hQ_fn⟩ := hQ_sign q hq_th
  have ⟨hQ₂_neg, hQ₃_pos⟩ := hQ_fn τ hτ_mem hdist_lt
  have hτ_mono : StrictMono τ := strictMono_of_mem_stencilBox hc₀ hτ_mem
  have hs_ioo : ∀ k : Fin 7, s h k - s₀ ∈ Set.Ioo (-δ_osc) δ_osc := fun k ↦ by
    rw [Set.mem_Ioo, ← abs_lt]
    exact (hmax k).trans_lt ((mul_lt_mul_of_pos_left hhδ hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
  have hP_inj : Function.Injective (fun k ↦ frenetOsculatingCurve γ s₀ (s h k - s₀)) := by
    intro i j hij
    exact hτ_mono.injective (show τ i = τ j by
      dsimp only [τ]; rw [hinj_osc (hs_ioo i) (hs_ioo j) hij])
  exact osculating_stencil_conicCurv_eq hγ' hκ hpos (s h) hs3 hP_inj
    (fun k ↦ hOn_osc _ (hs_ioo k)) hq_dom hQ₂_neg hQ₃_pos

end OsculatingReproduction

/-! ### Section 4: Third-Order Convergence on General Quasi-Uniform 7-Point Stencils -/

section OrderThree

private lemma isBigO_abs_planarCurvature_of_signed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    {s : ℝ → Fin 7 → ℝ} {g : ℝ → ℝ}
    (hsig : (fun h ↦ EuclideanGeometry.planarSignedCurvature γ s₀ -
      conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))) =O[𝓝[>] 0] g) :
    (fun h ↦ EuclideanGeometry.planarCurvature γ s₀ -
      |conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))|) =O[𝓝[>] 0] g := by
  refine IsBigO.trans ?_ hsig
  refine IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, EuclideanGeometry.planarCurvature_def]
  exact abs_abs_sub_abs_le _ _

/-- **Theorem 4.1 (Part 1, signed curvature)**: for a regular `C⁵` planar curve `γ` at `s₀` with
nonzero curvature and any quasi-uniform 7-point stencil `s h` centered at `s h 3 = s₀`,
`conicCurv` approximates `EuclideanGeometry.planarSignedCurvature γ s₀` to order `O(h ^ 3)`. -/
theorem planarSignedCurvature_sub_conicCurv_isBigO_pow_three
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i) :
    (fun h ↦ EuclideanGeometry.planarSignedCurvature γ s₀ -
      conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))) =O[𝓝[>] 0] fun h ↦ h ^ 3 := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set x₁ := ‖deriv γ s₀‖
  have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  obtain ⟨δ, hδ_pos, M₁, hM₁, _, _, hbounds⟩ :=
    exists_uniform_parabola_bounds (α := α) (c₀ := x₁ * c_min) (C₀ := x₁ * C_max) hκ
      (mul_pos hx1_pos hc)
  obtain ⟨K₀, _, hclose⟩ := osculating_parabolic_close hγ hγ' hκ hc hC hs
  have hosc_eq := rescaledConicCurv_frenetOsculatingCurve_eq hγ hγ' hκ hc hC hs
  refine IsBigO.of_bound (M₁ * K₀) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos hδ_pos) (by positivity : 0 < K₀ + 1)),
    hclose, hosc_eq] with h hlt ⟨hpos, hτ_mem, hZ_loc_norm, hZ_osc_norm, hdiff_norm⟩ hosc
  have hK_le : K₀ * h ≤ δ / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < K₀ + 1)).mp hlt.2
    nlinarith [hpos.le]
  let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
  let Z_loc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀))
  let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
  let p₀ : E7 := (0, parabolaSample α τ)
  let p : E7 := (h ^ 2, Z_loc)
  let q : E7 := (h ^ 2, Z_osc)
  have hp_ball : p ∈ Metric.closedBall p₀ (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hZ_loc_norm.trans hK_le
  have hq_ball : q ∈ Metric.closedBall p₀ (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hZ_osc_norm.trans hK_le
  obtain ⟨hmem_both, _, hLip, _⟩ := hbounds τ hτ_mem
  have hcurv_eq := curve_conicCurv_eq_rescaledConicCurv hγ' hpos (s h) (hmem_both p hp_ball).2
  have hdiff_norm' : ‖q - p‖ ≤ K₀ * h ^ 3 := by
    rw [norm_sub_rev]; exact hdiff_norm
  have hdiff_res : |rescaledCurvMap q - rescaledCurvMap p| ≤ M₁ * (K₀ * h ^ 3) :=
    (hLip q hq_ball p hp_ball).trans (mul_le_mul_of_nonneg_left hdiff_norm' hM₁)
  have heq : α - conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
      (γ (s h 4)) (γ (s h 5)) (γ (s h 6)) = rescaledCurvMap q - rescaledCurvMap p := by
    dsimp only [rescaledCurvMap, q, p]; rw [hosc, hcurv_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hpos 3), heq]
  exact hdiff_res.trans_eq (by ring)

/-- **Theorem 4.1 (Part 1, unsigned curvature)**: for a regular `C⁵` planar curve `γ` at `s₀`
with nonzero curvature and any quasi-uniform 7-point stencil `s h` centered at `s h 3 = s₀`,
`|conicCurv ...|` approximates `EuclideanGeometry.planarCurvature γ s₀` to order `O(h ^ 3)`. -/
theorem planarCurvature_sub_abs_conicCurv_isBigO_pow_three
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i) :
    (fun h ↦ EuclideanGeometry.planarCurvature γ s₀ -
      |conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))|) =O[𝓝[>] 0] fun h ↦ h ^ 3 :=
  isBigO_abs_planarCurvature_of_signed
    (planarSignedCurvature_sub_conicCurv_isBigO_pow_three hγ hγ' hκ hc hC hs)

end OrderThree

/-! ### Section 5: Fourth-Order Convergence under Symmetry, Uniform Step, and Uniform Arc Length -/

section OrderFour

private lemma symm_stencil_bounds {s₀ x₁ c_min C_max : ℝ} (hx1 : 0 < x₁) (_hc : 0 < c_min)
    (_hC : 0 < C_max) {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i)
    (hsym : ∀ k : Fin 7, (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) =O[𝓝[>] 0]
      fun h ↦ h ^ 2) :
    ∃ K_sym ≥ 0, ∀ᶠ h in 𝓝[>] 0,
      let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
      let τ_sym : Fin 7 → ℝ := fun k ↦ x₁ * (((s h k - s₀) - (s h (Fin.rev k) - s₀)) / (2 * h))
      0 < h ∧ τ_sym ∈ stencilBox (x₁ * c_min) (x₁ * C_max) ∧ τ_sym 3 = 0 ∧
      (∀ k : Fin 7, τ_sym (Fin.rev k) = -τ_sym k) ∧ (∀ k : Fin 7, |τ k - τ_sym k| ≤ K_sym * h) := by
  have hall : ∃ B ≥ 0, ∀ᶠ h in 𝓝[>] 0, ∀ k : Fin 7,
      |(s h k - s₀) + (s h (Fin.rev k) - s₀)| ≤ B * h ^ 2 := by
    have hfin : ∀ k : Fin 7, ∃ Bk ≥ 0, ∀ᶠ h in 𝓝[>] 0,
        |(s h k - s₀) + (s h (Fin.rev k) - s₀)| ≤ Bk * h ^ 2 := fun k ↦ by
      obtain ⟨Bk, hBk⟩ := (hsym k).bound
      refine ⟨|Bk|, abs_nonneg _, hBk.mono fun h hh ↦ ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self Bk) (sq_nonneg h))
    choose B hB0 hBev using hfin
    refine ⟨∑ k : Fin 7, B k, Finset.sum_nonneg fun k _ ↦ hB0 k,
      (eventually_all.mpr hBev).mono fun h hk k ↦ (hk k).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hB0 j) (Finset.mem_univ k))
          (sq_nonneg h))⟩
  obtain ⟨B, hB0, hBev⟩ := hall
  refine ⟨x₁ * B / 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hs, hBev] with h hpos ⟨hs3, hmax, hsep⟩ hsym_b
  have hpos' : 0 < h := hpos
  let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
  let τ_sym : Fin 7 → ℝ := fun k ↦ x₁ * (((s h k - s₀) - (s h (Fin.rev k) - s₀)) / (2 * h))
  have h3 : τ_sym 3 = 0 := by simp [τ_sym, hs3]
  have hrev : ∀ k : Fin 7, τ_sym (Fin.rev k) = -τ_sym k := fun k ↦ by
    dsimp only [τ_sym]; rw [Fin.rev_rev]; ring
  have hbox : τ_sym ∈ stencilBox (x₁ * c_min) (x₁ * C_max) := by
    refine ⟨h3, fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · have h1 : |(s h k - s₀) - (s h (Fin.rev k) - s₀)| ≤ 2 * (C_max * h) := by
        have := abs_sub (s h k - s₀) (s h (Fin.rev k) - s₀); linarith [hmax k, hmax (Fin.rev k)]
      dsimp only [τ_sym]
      rw [abs_mul, abs_of_pos hx1, abs_div, abs_of_pos (mul_pos two_pos hpos'),
        mul_div_assoc', div_le_iff₀ (mul_pos two_pos hpos')]
      linarith [mul_le_mul_of_nonneg_left h1 hx1.le]
    · have h1 := hsep i j hij
      have h2 := hsep (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
      rw [show τ_sym j - τ_sym i =
          x₁ * (((s h j - s h i) + (s h (Fin.rev i) - s h (Fin.rev j))) / (2 * h)) by
        dsimp only [τ_sym]; ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (mul_pos two_pos hpos')).mpr (by linarith))
        hx1.le
  refine ⟨hpos', hbox, h3, hrev, fun k ↦ ?_⟩
  rw [show τ k - τ_sym k = x₁ * (((s h k - s₀) + (s h (Fin.rev k) - s₀)) / (2 * h)) by
      dsimp only [τ, τ_sym]; field_simp [hpos'.ne']; ring,
    abs_mul, abs_of_pos hx1, abs_div, abs_of_pos (mul_pos two_pos hpos'),
    mul_div_assoc', div_le_iff₀ (mul_pos two_pos hpos')]
  linarith [mul_le_mul_of_nonneg_left (hsym_b k) hx1.le]

private lemma parabolaSample_lip_sub {α C₀ : ℝ} (_hC0 : 0 ≤ C₀) {τ₁ τ₂ : Fin 7 → ℝ}
    (h1 : ∀ k, |τ₁ k| ≤ C₀) (h2 : ∀ k, |τ₂ k| ≤ C₀) (k : Fin 7) :
    ‖parabolaSample α τ₁ k - parabolaSample α τ₂ k‖ ≤ (1 + |α| * C₀) * |τ₁ k - τ₂ k| := by
  have hc0 : |(parabolaSample α τ₁ k - parabolaSample α τ₂ k) 0| = |τ₁ k - τ₂ k| := by
    simp [parabolaSample_def]
  have hc1 : |(parabolaSample α τ₁ k - parabolaSample α τ₂ k) 1| ≤ |α| * C₀ * |τ₁ k - τ₂ k| := by
    rw [PiLp.sub_apply, parabolaSample_def, parabolaSample_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show α / 2 * τ₁ k ^ 2 - α / 2 * τ₂ k ^ 2 = (α / 2) * (τ₁ k + τ₂ k) * (τ₁ k - τ₂ k)
      by ring, abs_mul, abs_mul, abs_div, abs_two]
    have hsum : |τ₁ k + τ₂ k| ≤ 2 * C₀ := (abs_add_le _ _).trans (by linarith [h1 k, h2 k])
    have hbd := mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg α) two_pos.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  exact (norm_le_abs_add_abs _).trans (by rw [hc0]; nlinarith [abs_nonneg (τ₁ k - τ₂ k)])

private lemma pow_five_sub_lip {C₀ : ℝ} {a b : ℝ} (ha : |a| ≤ C₀) (hb : |b| ≤ C₀) :
    |a ^ 5 - b ^ 5| ≤ 5 * C₀ ^ 4 * |a - b| := by
  have hC0 : 0 ≤ C₀ := le_trans (abs_nonneg a) ha
  rw [show a ^ 5 - b ^ 5 = (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) * (a - b)
    by ring, abs_mul]
  have hp : ∀ m n : ℕ, m + n = 4 → |a ^ m * b ^ n| ≤ C₀ ^ 4 := fun m n hmn ↦ by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha m)
      (pow_le_pow_left₀ (abs_nonneg _) hb n) (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add, hmn])
  have h1 : |a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4| ≤ 5 * C₀ ^ 4 := by
    have t1 : |a ^ 4| ≤ C₀ ^ 4 := by simpa using hp 4 0 rfl
    have t2 : |a ^ 3 * b| ≤ C₀ ^ 4 := by simpa using hp 3 1 rfl
    have t3 : |a ^ 2 * b ^ 2| ≤ C₀ ^ 4 := by simpa using hp 2 2 rfl
    have t4 : |a * b ^ 3| ≤ C₀ ^ 4 := by simpa using hp 1 3 rfl
    have t5 : |b ^ 4| ≤ C₀ ^ 4 := by simpa using hp 0 4 rfl
    have h12 : |a ^ 4 + a ^ 3 * b| ≤ 2 * C₀ ^ 4 := (abs_add_le _ _).trans (by linarith)
    have h123 : |a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2| ≤ 3 * C₀ ^ 4 :=
      (abs_add_le _ _).trans (by linarith)
    have h1234 : |a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3| ≤ 4 * C₀ ^ 4 :=
      (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- **Theorem 4.1 (Part 2a, signed curvature under asymptotic symmetry)**: for a regular `C⁶`
planar curve `γ` at `s₀` with nonzero curvature and any quasi-uniform 7-point stencil `s h`
centered at `s h 3 = s₀` satisfying asymptotic symmetry `(s h k - s₀) + (s h (Fin.rev k) - s₀)
= O(h ^ 2)`, `conicCurv` approximates `EuclideanGeometry.planarSignedCurvature γ s₀` to order
`O(h ^ 4)`. -/
theorem planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i)
    (hsym : ∀ k : Fin 7, (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) =O[𝓝[>] 0]
      fun h ↦ h ^ 2) :
    (fun h ↦ EuclideanGeometry.planarSignedCurvature γ s₀ -
      conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set x₁ := ‖deriv γ s₀‖
  have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  let c₀ : ℝ := x₁ * c_min; let C₀ : ℝ := x₁ * C_max
  obtain ⟨δ, hδ_pos, M₁, hM₁, M₂, hM₂, hbounds⟩ :=
    exists_uniform_parabola_bounds (α := α) (c₀ := c₀) (C₀ := C₀) hκ (mul_pos hx1_pos hc)
  obtain ⟨K₀, _, hclose⟩ := osculating_parabolic_close (hγ.of_le (by norm_num)) hγ' hκ hc hC hs
  obtain ⟨K_sym, _, hsym_b⟩ := symm_stencil_bounds hx1_pos hc hC hs hsym
  obtain ⟨μ₅, hx6, hy6⟩ :=
    frenetLocalCurve_sub_frenetOsculatingCurve_coords_isBigO_pow_six hγ hγ' hκ
  obtain ⟨C₆x, hC₆x⟩ := hx6.bound; obtain ⟨C₆y, hC₆y⟩ := hy6.bound
  have hcomb6 : ∀ᶠ σ in 𝓝 (0 : ℝ),
      |frenetLocalCurve γ s₀ σ 0 - frenetOsculatingCurve γ s₀ σ 0| ≤ |C₆x| * |σ| ^ 6 ∧
      |frenetLocalCurve γ s₀ σ 1 - frenetOsculatingCurve γ s₀ σ 1 - μ₅ * σ ^ 5| ≤
        |C₆y| * |σ| ^ 6 := by
    filter_upwards [hC₆x, hC₆y] with σ h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h1 h2
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₆x) (by positivity)),
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₆y) (by positivity))⟩
  obtain ⟨δ₆, hδ₆_pos, hδ₆_ball⟩ := Metric.eventually_nhds_iff_ball.mp hcomb6
  have hosc_eq :=
    rescaledConicCurv_frenetOsculatingCurve_eq (hγ.of_le (by norm_num)) hγ' hκ hc hC hs
  let K_sym_E : ℝ := K₀ + (1 + |α| * C₀) * K_sym
  let K_W : ℝ := |C₆x| * C_max ^ 6 + |C₆y| * C_max ^ 6 + |μ₅| / x₁ ^ 5 * (5 * C₀ ^ 4 * K_sym)
  let B_err : ℝ := M₁ * K_W + M₂ * (2 * K_sym_E) * K₀
  refine IsBigO.of_bound B_err ?_
  have hh_max_pos : 0 < min (min (δ / (2 * (K_sym_E + 1))) (δ₆ / C_max)) 1 :=
    lt_min (lt_min (div_pos hδ_pos (by positivity)) (div_pos hδ₆_pos hC)) zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT hh_max_pos, hclose, hsym_b, hosc_eq, hs]
    with h hlt ⟨hpos, hτ_mem, hZ_loc_norm, hZ_osc_norm, hdiff_norm⟩
    ⟨_, hτ_sym_mem, hτ_sym3, hτ_sym_rev, hτ_sym_diff⟩ hosc ⟨_, hmax, _⟩
  have hh1 : h ≤ 1 := (lt_of_lt_of_le hlt.2 (min_le_right _ _)).le
  have hhδ : h < δ / (2 * (K_sym_E + 1)) :=
    lt_of_lt_of_le hlt.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hhδ6 : h < δ₆ / C_max := lt_of_lt_of_le hlt.2 ((min_le_left _ _).trans (min_le_right _ _))
  let τ : Fin 7 → ℝ := fun k ↦ x₁ * ((s h k - s₀) / h)
  let τ_sym : Fin 7 → ℝ := fun k ↦ x₁ * (((s h k - s₀) - (s h (Fin.rev k) - s₀)) / (2 * h))
  let Z_loc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀))
  let Z_osc : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))
  let p₀ : E7 := (0, parabolaSample α τ_sym); let p_inst : E7 := (0, parabolaSample α τ)
  let p : E7 := (h ^ 2, Z_loc); let q : E7 := (h ^ 2, Z_osc)
  have hpar_diff : ‖p_inst - p₀‖ ≤ (1 + |α| * C₀) * K_sym * h := by
    rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero]
    refine max_le (by positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_)
    exact (parabolaSample_lip_sub (α := α) (mul_nonneg hx1_pos.le hC.le)
      hτ_mem.2.1 hτ_sym_mem.2.1 k).trans (by
      have := mul_le_mul_of_nonneg_left (hτ_sym_diff k) (by positivity : 0 ≤ 1 + |α| * C₀)
      linarith)
  have hp_sym_dist : ‖p - p₀‖ ≤ K_sym_E * h :=
    (norm_sub_le_norm_sub_add_norm_sub _ p_inst _).trans
      ((add_le_add hZ_loc_norm hpar_diff).trans_eq (by dsimp only [K_sym_E]; ring))
  have hq_sym_dist : ‖q - p₀‖ ≤ K_sym_E * h :=
    (norm_sub_le_norm_sub_add_norm_sub _ p_inst _).trans
      ((add_le_add hZ_osc_norm hpar_diff).trans_eq (by dsimp only [K_sym_E]; ring))
  have hK_le : K_sym_E * h ≤ δ / 2 := by
    have h1 : h * (2 * (K_sym_E + 1)) < δ := (lt_div_iff₀ (by positivity)).mp hhδ
    nlinarith [hpos.le]
  have hp_ball : p ∈ Metric.closedBall p₀ (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hp_sym_dist.trans hK_le
  have hq_ball : q ∈ Metric.closedBall p₀ (δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hq_sym_dist.trans hK_le
  let c₅ : ℝ := μ₅ / x₁ ^ 5
  let W_sym : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![0, c₅ * τ_sym k ^ 5]
  have hW_rev : reverseReflect W_sym = -W_sym := by
    have h0 : ∀ k : Fin 7, reverseReflect W_sym k 0 = (-W_sym k) 0 := fun k ↦ by
      rw [reverseReflect_def, reflectX_apply_zero, PiLp.neg_apply]
      change -(![0, c₅ * τ_sym k.rev ^ 5] 0) = -![0, c₅ * τ_sym k ^ 5] 0
      simp only [Matrix.cons_val_zero, neg_zero]
    have h1 : ∀ k : Fin 7, reverseReflect W_sym k 1 = (-W_sym k) 1 := fun k ↦ by
      rw [reverseReflect_def, reflectX_apply_one, PiLp.neg_apply]
      change ![0, c₅ * τ_sym k.rev ^ 5] 1 = -![0, c₅ * τ_sym k ^ 5] 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hk : τ_sym k.rev = -τ_sym k := hτ_sym_rev k
      rw [hk]; ring
    funext k; apply PiLp.ext; intro i; fin_cases i
    · exact h0 k
    · exact h1 k
  have hτ_sym_mono : StrictMono τ_sym :=
    strictMono_of_mem_stencilBox (mul_pos hx1_pos hc) hτ_sym_mem
  have hfd_zero : fderiv ℝ rescaledCurvMap p₀ (0, W_sym) = 0 :=
    fderiv_rescaledConicCurv_odd_eq_zero hκ hτ_sym_mono hτ_sym3 hτ_sym_rev hW_rev
  have hW_rem : ‖(p - q) - h ^ 3 • ((0, W_sym) : E7)‖ ≤ K_W * h ^ 4 := by
    rw [Prod.norm_def]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_)
    · change ‖(h ^ 2 - h ^ 2) - h ^ 3 * (0 : ℝ)‖ ≤ K_W * h ^ 4
      rw [sub_self, mul_zero, sub_zero, norm_zero]; positivity
    · have hball : s h k - s₀ ∈ Metric.ball (0 : ℝ) δ₆ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (hmax k).trans_lt
          ((mul_lt_mul_of_pos_left hhδ6 hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
      have hb := hδ₆_ball (s h k - s₀) hball
      have hc0 : |((p - q) - h ^ 3 • ((0, W_sym) : E7)).2 k 0| ≤ |C₆x| * C_max ^ 6 * h ^ 4 := by
        have hpq0 : (((p - q).2 k) 0) = (frenetLocalCurve γ s₀ (s h k - s₀) 0 -
            frenetOsculatingCurve γ s₀ (s h k - s₀) 0) / h := by
          change (parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀)) -
            parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))) 0 = _
          rw [PiLp.sub_apply, parabolicScale_apply_zero, parabolicScale_apply_zero]
          field_simp [hpos.ne']
        have hw0 : ((h ^ 3 • ((0, W_sym) : E7)).2 k) 0 = 0 := by
          change h ^ 3 * (0 : ℝ) = 0; ring
        have heq : ((p - q) - h ^ 3 • ((0, W_sym) : E7)).2 k 0 =
            (frenetLocalCurve γ s₀ (s h k - s₀) 0 -
              frenetOsculatingCurve γ s₀ (s h k - s₀) 0) / h := by
          change ((p - q).2 k) 0 - ((h ^ 3 • ((0, W_sym) : E7)).2 k) 0 = _
          rw [hpq0, hw0, sub_zero]
        rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        have h6_le : |s h k - s₀| ^ 6 ≤ (C_max * h) ^ 6 :=
          pow_le_pow_left₀ (abs_nonneg _) (hmax k) 6
        have h54 : h ^ 5 ≤ h ^ 4 := by nlinarith [pow_nonneg hpos.le 4]
        exact hb.1.trans ((mul_le_mul_of_nonneg_left h6_le (abs_nonneg _)).trans
          (by calc |C₆x| * (C_max * h) ^ 6 = |C₆x| * C_max ^ 6 * h ^ 5 * h := by ring
            _ ≤ |C₆x| * C_max ^ 6 * h ^ 4 * h := by gcongr))
      have hc1 : |((p - q) - h ^ 3 • ((0, W_sym) : E7)).2 k 1| ≤
          (|C₆y| * C_max ^ 6 + |μ₅| / x₁ ^ 5 * (5 * C₀ ^ 4 * K_sym)) * h ^ 4 := by
        have hsplit : ((p - q) - h ^ 3 • ((0, W_sym) : E7)).2 k 1 =
            (frenetLocalCurve γ s₀ (s h k - s₀) 1 -
              frenetOsculatingCurve γ s₀ (s h k - s₀) 1 - μ₅ * (s h k - s₀) ^ 5) / h ^ 2 +
            c₅ * (τ k ^ 5 - τ_sym k ^ 5) * h ^ 3 := by
          have hτ5 : μ₅ * (s h k - s₀) ^ 5 / h ^ 2 = c₅ * τ k ^ 5 * h ^ 3 := by
            dsimp only [c₅, τ]; field_simp [hpos.ne', hx1_pos.ne']
          have hw1 : ((h ^ 3 • ((0, W_sym) : E7)).2 k) 1 = h ^ 3 * (c₅ * τ_sym k ^ 5) := rfl
          have hpq1 : (((p - q).2 k) 1) = (frenetLocalCurve γ s₀ (s h k - s₀) 1 -
              frenetOsculatingCurve γ s₀ (s h k - s₀) 1) / h ^ 2 := by
            change (parabolicScale h⁻¹ (frenetLocalCurve γ s₀ (s h k - s₀)) -
              parabolicScale h⁻¹ (frenetOsculatingCurve γ s₀ (s h k - s₀))) 1 = _
            rw [PiLp.sub_apply, parabolicScale_apply_one, parabolicScale_apply_one]
            field_simp [hpos.ne']
          change ((p - q).2 k) 1 - ((h ^ 3 • ((0, W_sym) : E7)).2 k) 1 = _
          rw [hpq1, hw1, sub_div, sub_div, hτ5]; ring
        have hterm1 : |(frenetLocalCurve γ s₀ (s h k - s₀) 1 -
            frenetOsculatingCurve γ s₀ (s h k - s₀) 1 - μ₅ * (s h k - s₀) ^ 5) / h ^ 2| ≤
            |C₆y| * C_max ^ 6 * h ^ 4 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hpos), div_le_iff₀ (sq_pos_of_pos hpos)]
          have h6_le : |s h k - s₀| ^ 6 ≤ (C_max * h) ^ 6 :=
            pow_le_pow_left₀ (abs_nonneg _) (hmax k) 6
          exact hb.2.trans ((mul_le_mul_of_nonneg_left h6_le (abs_nonneg _)).trans_eq (by ring))
        have hterm2 : |c₅ * (τ k ^ 5 - τ_sym k ^ 5) * h ^ 3| ≤
            (|μ₅| / x₁ ^ 5 * (5 * C₀ ^ 4 * K_sym)) * h ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hpos 3), show |c₅| = |μ₅| / x₁ ^ 5 by
            dsimp only [c₅]; rw [abs_div, abs_pow, abs_of_pos hx1_pos]]
          have hpow5 := (pow_five_sub_lip (hτ_mem.2.1 k) (hτ_sym_mem.2.1 k)).trans
            (mul_le_mul_of_nonneg_left (hτ_sym_diff k) (by positivity))
          calc (|μ₅| / x₁ ^ 5) * |τ k ^ 5 - τ_sym k ^ 5| * h ^ 3
              ≤ (|μ₅| / x₁ ^ 5) * (5 * C₀ ^ 4 * (K_sym * h)) * h ^ 3 := by gcongr
            _ = (|μ₅| / x₁ ^ 5 * (5 * C₀ ^ 4 * K_sym)) * h ^ 4 := by ring
        rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
      exact (norm_le_abs_add_abs _).trans (by dsimp only [K_W]; linarith)
  obtain ⟨hmem_both, hfd_op, _, hTaylor⟩ := hbounds τ_sym hτ_sym_mem
  have hcurv_eq := curve_conicCurv_eq_rescaledConicCurv hγ' hpos (s h) (hmem_both p hp_ball).2
  have hlin_zero : fderiv ℝ rescaledCurvMap p₀ (p - q) =
      fderiv ℝ rescaledCurvMap p₀ ((p - q) - h ^ 3 • ((0, W_sym) : E7)) := by
    rw [map_sub (fderiv ℝ rescaledCurvMap p₀) (p - q) (h ^ 3 • ((0, W_sym) : E7)),
      map_smul, hfd_zero, smul_zero, sub_zero]
  have hfd_bd : |fderiv ℝ rescaledCurvMap p₀ (p - q)| ≤ M₁ * K_W * h ^ 4 := by
    rw [hlin_zero, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ rescaledCurvMap p₀ ((p - q) - h ^ 3 • ((0, W_sym) : E7))‖
        ≤ ‖fderiv ℝ rescaledCurvMap p₀‖ * ‖(p - q) - h ^ 3 • ((0, W_sym) : E7)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * (K_W * h ^ 4) := mul_le_mul hfd_op hW_rem (norm_nonneg _) hM₁
      _ = M₁ * K_W * h ^ 4 := by ring
  have hquad_bd : |rescaledCurvMap p - rescaledCurvMap q - fderiv ℝ rescaledCurvMap p₀ (p - q)| ≤
      M₂ * (2 * K_sym_E) * K₀ * h ^ 4 := by
    have htay := hTaylor p hp_ball q hq_ball
    have hsum_d : ‖p - p₀‖ + ‖q - p₀‖ ≤ 2 * K_sym_E * h := by linarith
    have hprod : M₂ * (‖p - p₀‖ + ‖q - p₀‖) * ‖p - q‖ ≤ M₂ * (2 * K_sym_E * h) * (K₀ * h ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum_d hM₂) hdiff_norm (norm_nonneg _)
        (mul_nonneg hM₂ (by positivity))
    exact htay.trans (hprod.trans_eq (by ring))
  have htotal : |rescaledCurvMap p - rescaledCurvMap q| ≤ B_err * h ^ 4 := by
    have heq : rescaledCurvMap p - rescaledCurvMap q =
        (rescaledCurvMap p - rescaledCurvMap q - fderiv ℝ rescaledCurvMap p₀ (p - q)) +
          fderiv ℝ rescaledCurvMap p₀ (p - q) := by ring
    rw [heq]; exact (abs_add_le _ _).trans (by dsimp only [B_err]; linarith)
  have heq : α - conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
      (γ (s h 4)) (γ (s h 5)) (γ (s h 6)) = -(rescaledCurvMap p - rescaledCurvMap q) := by
    dsimp only [rescaledCurvMap, p, q]; rw [hosc, hcurv_eq]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hpos 4), heq, abs_neg]
  exact htotal

/-- **Theorem 4.1 (Part 2a, unsigned curvature under asymptotic symmetry)**: for a regular `C⁶`
planar curve `γ` at `s₀` with nonzero curvature and any quasi-uniform asymptotically symmetric
7-point stencil `s h` centered at `s h 3 = s₀`, `|conicCurv ...|` approximates
`EuclideanGeometry.planarCurvature γ s₀` to order `O(h ^ 4)`. -/
theorem planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_symm
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ c_min C_max : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) (hc : 0 < c_min) (hC : 0 < C_max)
    {s : ℝ → Fin 7 → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ C_max * h) ∧
      ∀ i j : Fin 7, i < j → c_min * h ≤ s h j - s h i)
    (hsym : ∀ k : Fin 7, (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) =O[𝓝[>] 0]
      fun h ↦ h ^ 2) :
    (fun h ↦ EuclideanGeometry.planarCurvature γ s₀ -
      |conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))|) =O[𝓝[>] 0] fun h ↦ h ^ 4 :=
  isBigO_abs_planarCurvature_of_signed
    (planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm hγ hγ' hκ hc hC hs hsym)

/-- **Theorem 4.1 (Part 2b, signed curvature for uniform parameter steps)**: for a regular `C⁶`
planar curve `γ` at `s₀` with nonzero curvature, `conicCurv` evaluated at the uniform 7-point
parameter stencil `s₀ + (k - 3) * h` approximates `EuclideanGeometry.planarSignedCurvature γ s₀`
to order `O(h ^ 4)`. -/
theorem planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformStep
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    let s : ℝ → Fin 7 → ℝ := fun h k ↦ s₀ + ((k : ℝ) - 3) * h
    (fun h ↦ EuclideanGeometry.planarSignedCurvature γ s₀ -
      conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  intro s
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), s h 3 = s₀ ∧ (∀ k : Fin 7, |s h k - s₀| ≤ 3 * h) ∧
      ∀ i j : Fin 7, i < j → 1 * h ≤ s h j - s h i := by
    filter_upwards [self_mem_nhdsWithin] with h hpos
    have hpos' : 0 < h := hpos
    refine ⟨by simp [s], fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have habs : |(k : ℝ) - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show s h k - s₀ = ((k : ℝ) - 3) * h by dsimp only [s]; ring, abs_mul,
        abs_of_pos hpos']
      exact mul_le_mul_of_nonneg_right habs hpos'.le
    · have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      rw [show s h j - s h i = ((j : ℝ) - (i : ℝ)) * h by dsimp only [s]; ring]; nlinarith
  have hsym : ∀ k : Fin 7, (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) =O[𝓝[>] 0]
      fun h ↦ h ^ 2 := fun k ↦ by
    have heq : (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) = fun _ ↦ 0 := by
      ext h
      have hrevR : ((Fin.rev k : ℕ) : ℝ) + ((k : ℕ) : ℝ) = 6 := by
        exact_mod_cast (by simp [Fin.val_rev]; omega : (Fin.rev k : ℕ) + (k : ℕ) = 6)
      dsimp only [s]
      rw [show s₀ + ((k : ℝ) - 3) * h - s₀ + (s₀ + ((Fin.rev k : ℝ) - 3) * h - s₀) =
        (((k : ℝ) + (Fin.rev k : ℝ)) - 6) * h by ring, add_comm (k : ℝ) _, hrevR, sub_self,
        zero_mul]
    rw [heq]; exact isBigO_zero _ _
  exact planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm
    hγ hγ' hκ zero_lt_one (by norm_num) hs hsym

/-- **Theorem 4.1 (Part 2b, unsigned curvature for uniform parameter steps)**: for a regular `C⁶`
planar curve `γ` at `s₀` with nonzero curvature, `|conicCurv ...|` on the uniform 7-point
parameter stencil `s₀ + (k - 3) * h` approximates `EuclideanGeometry.planarCurvature γ s₀` to
order `O(h ^ 4)`. -/
theorem planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_uniformStep
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    let s : ℝ → Fin 7 → ℝ := fun h k ↦ s₀ + ((k : ℝ) - 3) * h
    (fun h ↦ EuclideanGeometry.planarCurvature γ s₀ -
      |conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))|) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  intro s
  exact isBigO_abs_planarCurvature_of_signed
    (planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformStep hγ hγ' hκ)

private lemma uniformArcLength_bounds
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0) {s : ℝ → Fin 7 → ℝ}
    (htend : ∀ k : Fin 7, Tendsto (fun h ↦ s h k) (𝓝[>] 0) (𝓝 s₀))
    (harc : ∀ᶠ h in 𝓝[>] 0, Monotone (s h) ∧ s h 3 = s₀ ∧
      ∀ i : Fin 6, ∫ u in s h i.castSucc..s h i.succ, ‖deriv γ u‖ = h) :
    (∀ᶠ h in 𝓝[>] 0, s h 3 = s₀ ∧
      (∀ k : Fin 7, |s h k - s₀| ≤ (6 / ‖deriv γ s₀‖) * h) ∧
      ∀ i j : Fin 7, i < j → (1 / (2 * ‖deriv γ s₀‖)) * h ≤ s h j - s h i) ∧
    (∀ k : Fin 7, (fun h ↦ (s h k - s₀) + (s h (Fin.rev k) - s₀)) =O[𝓝[>] 0]
      fun h ↦ h ^ 2) := by
  set x₁ := ‖deriv γ s₀‖
  have hx1_pos : 0 < x₁ := norm_pos_iff.mpr hγ'
  obtain ⟨u, hu_nhds, hu_cd⟩ := (hγ.of_le (by norm_num) : ContDiffAt ℝ 2 γ s₀).contDiffOn le_rfl
    (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hu_cd_ball : ContDiffOn ℝ 2 γ (Metric.ball s₀ r) := hu_cd.mono hr_sub
  have hderiv_cd : ContDiffOn ℝ 1 (deriv γ) (Metric.ball s₀ r) :=
    hu_cd_ball.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hderiv_cont : ContinuousOn (deriv γ) (Metric.ball s₀ r) :=
    hu_cd_ball.continuousOn_deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := Metric.continuousAt_iff.mp
    ((hderiv_cont.continuousAt (Metric.ball_mem_nhds s₀ hr_pos)).norm) (x₁ / 2) (half_pos hx1_pos)
  let ρ : ℝ := min (r / 2) (r₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (half_pos hr₁_pos)
  have hK_sub : Metric.closedBall s₀ ρ ⊆ Metric.ball s₀ r :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hK_sub1 : Metric.closedBall s₀ ρ ⊆ Metric.ball s₀ r₁ :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
  obtain ⟨L₁, hL₁⟩ := (isCompact_closedBall s₀ ρ).exists_bound_of_continuousOn
    ((hderiv_cd.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).mono hK_sub)
  have hdiff_d : ∀ t ∈ Metric.closedBall s₀ ρ, DifferentiableAt ℝ (deriv γ) t := fun t ht ↦
    (hderiv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub ht))).differentiableAt one_ne_zero
  have hspeed_lip : ∀ t ∈ Metric.closedBall s₀ ρ, |‖deriv γ t‖ - x₁| ≤ max L₁ 0 * |t - s₀| :=
    fun t ht ↦ by
      have hmv := (convex_closedBall s₀ ρ).norm_image_sub_le_of_norm_deriv_le hdiff_d
        (fun y hy ↦ (hL₁ y hy).trans (le_max_left L₁ 0))
        (Metric.mem_closedBall_self hρ_pos.le) ht
      rw [Real.norm_eq_abs] at hmv; exact (abs_norm_sub_norm_le _ _).trans hmv
  have hspeed_bd : ∀ t ∈ Metric.closedBall s₀ ρ, x₁ / 2 ≤ ‖deriv γ t‖ ∧ ‖deriv γ t‖ ≤ 2 * x₁ :=
    fun t ht ↦ by
      have ht1 := hr₁_bd (hK_sub1 ht); rw [Real.dist_eq] at ht1
      exact ⟨by linarith [(abs_lt.mp ht1).1], by linarith [(abs_lt.mp ht1).2]⟩
  have hcont_norm : ContinuousOn (fun t ↦ ‖deriv γ t‖) (Metric.closedBall s₀ ρ) :=
    (hderiv_cont.mono hK_sub).norm
  have hord : (Metric.closedBall s₀ ρ).OrdConnected := (convex_closedBall s₀ ρ).ordConnected
  have hmain : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ k : Fin 7, s h k ∈ Metric.closedBall s₀ ρ) ∧
      0 < h ∧ Monotone (s h) ∧ s h 3 = s₀ ∧
      (∀ k : Fin 7, ∫ u in s₀..s h k, ‖deriv γ u‖ = ((k : ℝ) - 3) * h) ∧
      (∀ i j : Fin 7, i < j → (1 / (2 * x₁)) * h ≤ s h j - s h i) ∧
      (∀ k : Fin 7, |s h k - s₀| ≤ (6 / x₁) * h) := by
    have htend_ball : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ k : Fin 7, s h k ∈ Metric.closedBall s₀ ρ :=
      eventually_all.mpr fun k ↦ (htend k) (Metric.closedBall_mem_nhds s₀ hρ_pos)
    filter_upwards [self_mem_nhdsWithin, htend_ball, harc] with h hpos hk_ball ⟨hmono, hs3, hint⟩
    have hpos' : 0 < h := hpos
    have hi_int : ∀ a b : ℝ, a ∈ Metric.closedBall s₀ ρ → b ∈ Metric.closedBall s₀ ρ →
        IntervalIntegrable (fun u ↦ ‖deriv γ u‖) MeasureTheory.volume a b := fun a b ha hb ↦
      (hcont_norm.mono (hord.uIcc_subset ha hb)).intervalIntegrable
    have hlow_int : ∀ {a b : ℝ}, a ∈ Metric.closedBall s₀ ρ → b ∈ Metric.closedBall s₀ ρ →
        a ≤ b → (x₁ / 2) * (b - a) ≤ ∫ u in a..b, ‖deriv γ u‖ := fun {a b} ha hb hab ↦ by
      have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi_int a b ha hb)
        fun u hu ↦ (hspeed_bd u (hord.out ha hb hu)).1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) _] at hm; exact hm
    have hstep : ∀ i : Fin 6, ∫ u in s h 0..s h i.succ, ‖deriv γ u‖ = (i.succ : ℝ) * h := fun i ↦ by
      induction i using Fin.induction with
      | zero => simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, hs3] using hint 0
      | succ j ih =>
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        have hsum := intervalIntegral.integral_add_adjacent_intervals
          (hi_int (s h 0) (s h j.succ.castSucc) (hk_ball 0) (hk_ball j.succ.castSucc))
          (hi_int (s h j.succ.castSucc) (s h j.succ.succ)
            (hk_ball j.succ.castSucc) (hk_ball j.succ.succ))
        have hval : (j.succ.succ : ℝ) = (j.castSucc.succ : ℝ) + 1 := by
          simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        calc ∫ u in s h 0..s h j.succ.succ, ‖deriv γ u‖
            = (∫ u in s h 0..s h j.castSucc.succ, ‖deriv γ u‖) +
                ∫ u in s h j.succ.castSucc..s h j.succ.succ, ‖deriv γ u‖ := by
              rw [← hsum, hcs]
          _ = (j.castSucc.succ : ℝ) * h + h := by rw [ih, hint j.succ]
          _ = (j.succ.succ : ℝ) * h := by rw [hval]; ring
    have hfrom0 : ∀ k : Fin 7, ∫ u in s h 0..s h k, ‖deriv γ u‖ = (k : ℝ) * h := fun k ↦ by
      cases k using Fin.cases with
      | zero => simp
      | succ i => exact hstep i
    have hfrom3 : ∀ k : Fin 7, ∫ u in s₀..s h k, ‖deriv γ u‖ = ((k : ℝ) - 3) * h := fun k ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi_int (s h 0) (s h 3) (hk_ball 0) (hk_ball 3))
        (hi_int (s h 3) (s h k) (hk_ball 3) (hk_ball k))
      rw [hfrom0 3, hfrom0 k, hs3] at hadj; norm_num at hadj; linarith
    have hsep : ∀ i j : Fin 7, i < j → (1 / (2 * x₁)) * h ≤ s h j - s h i := fun i j hij ↦ by
      have hint_ij : ∫ u in s h i..s h j, ‖deriv γ u‖ = ((j : ℝ) - (i : ℝ)) * h := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hi_int s₀ (s h i) (Metric.mem_closedBall_self hρ_pos.le) (hk_ball i))
          (hi_int (s h i) (s h j) (hk_ball i) (hk_ball j))
        rw [hfrom3 i, hfrom3 j] at hadj; linarith
      have hupp := intervalIntegral.integral_mono_on (hmono hij.le)
        (hi_int (s h i) (s h j) (hk_ball i) (hk_ball j)) intervalIntegrable_const
        fun u hu ↦ (hspeed_bd u (hord.out (hk_ball i) (hk_ball j) hu)).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s h j - s h i) _] at hupp
      have hij' : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
        have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
        linarith
      have h1 : h ≤ ((j : ℝ) - (i : ℝ)) * h := by nlinarith
      rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos two_pos hx1_pos)]; linarith
    have hmax : ∀ k : Fin 7, |s h k - s₀| ≤ (6 / x₁) * h := fun k ↦ by
      have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      rcases le_total s₀ (s h k) with hge | hle
      · have hlow := hlow_int (Metric.mem_closedBall_self hρ_pos.le) (hk_ball k) hge
        rw [hfrom3 k] at hlow
        have h3h := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) - 3 ≤ 3) hpos'.le
        rw [abs_of_nonneg (sub_nonneg.mpr hge), div_mul_eq_mul_div, le_div_iff₀ hx1_pos]; linarith
      · have hlow := hlow_int (hk_ball k) (Metric.mem_closedBall_self hρ_pos.le) hle
        rw [intervalIntegral.integral_symm s₀ (s h k), hfrom3 k] at hlow
        have h3h := mul_le_mul_of_nonneg_right (by linarith : 3 - (k : ℝ) ≤ 3) hpos'.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, div_mul_eq_mul_div, le_div_iff₀ hx1_pos]
        linarith
    exact ⟨hk_ball, hpos', hmono, hs3, hfrom3, hsep, hmax⟩
  refine ⟨hmain.mono fun h ⟨_, _, _, hs3, _, hsep, hmax⟩ ↦ ⟨hs3, hmax, hsep⟩, fun k ↦ ?_⟩
  let M_L : ℝ := max L₁ 0 * (6 / x₁) ^ 2
  refine IsBigO.of_bound ((2 * M_L) / x₁) ?_
  filter_upwards [hmain] with h ⟨hk_ball, hpos, _, _, hfrom3, _, hmax⟩
  have hrem : ∀ j : Fin 7, |x₁ * (s h j - s₀) - ((j : ℝ) - 3) * h| ≤ M_L * h ^ 2 := fun j ↦ by
    have hj_int : IntervalIntegrable (fun u ↦ ‖deriv γ u‖) MeasureTheory.volume s₀ (s h j) :=
      (hcont_norm.mono (hord.uIcc_subset
        (Metric.mem_closedBall_self hρ_pos.le) (hk_ball j))).intervalIntegrable
    have hlin : ∫ u in s₀..s h j, (‖deriv γ u‖ - x₁) = ((j : ℝ) - 3) * h - x₁ * (s h j - s₀) := by
      rw [intervalIntegral.integral_sub hj_int intervalIntegrable_const,
        hfrom3 j, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hbd_on : ∀ u ∈ Set.uIoc s₀ (s h j), ‖‖deriv γ u‖ - x₁‖ ≤
        max L₁ 0 * ((6 / x₁) * h) := fun u hu ↦ by
      have hu_cc := Set.uIoc_subset_uIcc hu
      have hu_ball := hord.uIcc_subset (Metric.mem_closedBall_self hρ_pos.le) (hk_ball j) hu_cc
      have hu_dist : |u - s₀| ≤ (6 / x₁) * h := by
        rcases le_total s₀ (s h j) with hle | hle
        · rw [Set.uIcc_of_le hle] at hu_cc
          rw [abs_of_nonneg (sub_nonneg.mpr hu_cc.1)]
          exact (sub_le_sub_right hu_cc.2 s₀).trans ((le_abs_self _).trans (hmax j))
        · rw [Set.uIcc_of_ge hle] at hu_cc
          have hj_abs := hmax j; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hj_abs
          rw [abs_of_nonpos (sub_nonpos.mpr hu_cc.2)]; linarith [hu_cc.1]
      rw [Real.norm_eq_abs]
      exact (hspeed_lip u hu_ball).trans (mul_le_mul_of_nonneg_left hu_dist (le_max_right L₁ 0))
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_on
    rw [Real.norm_eq_abs, hlin, abs_sub_comm] at hnorm_int
    exact hnorm_int.trans (by
      calc max L₁ 0 * (6 / x₁ * h) * |s h j - s₀|
          ≤ max L₁ 0 * (6 / x₁ * h) * ((6 / x₁) * h) := by gcongr; exact hmax j
        _ = M_L * h ^ 2 := by dsimp only [M_L]; ring)
  have hrev_idx : ((Fin.rev k : ℕ) : ℝ) - 3 = -((k : ℝ) - 3) := by
    have hrevR : ((Fin.rev k : ℕ) : ℝ) + ((k : ℕ) : ℝ) = 6 := by
      exact_mod_cast (by simp [Fin.val_rev]; omega : (Fin.rev k : ℕ) + (k : ℕ) = 6)
    linarith
  have hsum_bd : x₁ * |(s h k - s₀) + (s h (Fin.rev k) - s₀)| ≤ 2 * M_L * h ^ 2 := by
    have heq : x₁ * ((s h k - s₀) + (s h (Fin.rev k) - s₀)) =
        (x₁ * (s h k - s₀) - ((k : ℝ) - 3) * h) +
          (x₁ * (s h (Fin.rev k) - s₀) - ((Fin.rev k : ℝ) - 3) * h) := by rw [hrev_idx]; ring
    rw [← abs_of_pos hx1_pos, ← abs_mul, heq]
    exact (abs_add_le _ _).trans (by linarith [hrem k, hrem (Fin.rev k)])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, div_mul_eq_mul_div, le_div_iff₀ hx1_pos]
  linarith [mul_comm x₁ |(s h k - s₀) + (s h (Fin.rev k) - s₀)|]

/-- **Theorem 4.1 (Part 2c, signed curvature for 7-point uniform arc-length stencils)**: for a
regular `C⁶` planar curve `γ` at `s₀` with nonzero curvature and any monotone 7-point stencil
`s h` converging to `s₀` with `s h 3 = s₀` and equal consecutive arc-length increments
`∫ u in s h i.castSucc..s h i.succ, ‖deriv γ u‖ = h`, `conicCurv` approximates
`EuclideanGeometry.planarSignedCurvature γ s₀` to order `O(h ^ 4)`. -/
theorem planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformArcLength
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) {s : ℝ → Fin 7 → ℝ}
    (htend : ∀ k : Fin 7, Tendsto (fun h ↦ s h k) (𝓝[>] 0) (𝓝 s₀))
    (harc : ∀ᶠ h in 𝓝[>] 0, Monotone (s h) ∧ s h 3 = s₀ ∧
      ∀ i : Fin 6, ∫ u in s h i.castSucc..s h i.succ, ‖deriv γ u‖ = h) :
    (fun h ↦ EuclideanGeometry.planarSignedCurvature γ s₀ -
      conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  have hx1_pos : 0 < ‖deriv γ s₀‖ := norm_pos_iff.mpr hγ'
  obtain ⟨hs, hsym⟩ := uniformArcLength_bounds hγ hγ' htend harc
  exact planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm hγ hγ' hκ
    (div_pos one_pos (mul_pos two_pos hx1_pos)) (div_pos (by norm_num) hx1_pos) hs hsym

/-- **Theorem 4.1 (Part 2c, unsigned curvature for 7-point uniform arc-length stencils)**: for a
regular `C⁶` planar curve `γ` at `s₀` with nonzero curvature and any monotone 7-point uniform
arc-length stencil `s h` converging to `s₀` with `s h 3 = s₀`, `|conicCurv ...|` approximates
`EuclideanGeometry.planarCurvature γ s₀` to order `O(h ^ 4)`. -/
theorem planarCurvature_sub_abs_conicCurv_isBigO_pow_four_of_uniformArcLength
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) {s : ℝ → Fin 7 → ℝ}
    (htend : ∀ k : Fin 7, Tendsto (fun h ↦ s h k) (𝓝[>] 0) (𝓝 s₀))
    (harc : ∀ᶠ h in 𝓝[>] 0, Monotone (s h) ∧ s h 3 = s₀ ∧
      ∀ i : Fin 6, ∫ u in s h i.castSucc..s h i.succ, ‖deriv γ u‖ = h) :
    (fun h ↦ EuclideanGeometry.planarCurvature γ s₀ -
      |conicCurv (γ (s h 0)) (γ (s h 1)) (γ (s h 2)) (γ (s h 3))
        (γ (s h 4)) (γ (s h 5)) (γ (s h 6))|) =O[𝓝[>] 0] fun h ↦ h ^ 4 :=
  isBigO_abs_planarCurvature_of_signed
    (planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_uniformArcLength hγ hγ' hκ htend harc)

end OrderFour

end Papers.arxiv_2503_20938
