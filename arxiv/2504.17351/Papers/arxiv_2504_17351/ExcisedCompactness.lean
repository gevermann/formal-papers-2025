module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2504_17351.ExcisedOscillation

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of Excised Singular Integral Operators on `C_b(Γ \ Γ_δ⟨X⟩; ℝ)`

This module establishes the compactness theorem `isCompactOperator_of_excisedCauchy` via
Arzelà–Ascoli on `excisedContourCompact X (δ / 2)` followed by continuous restriction along
`excisedContourOpen X δ ⊆ excisedContourCompact X (δ / 2)`, supporting **Remark 2**
(`main.tex:1799`) of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise
continuous biharmonic problem in domains with corner points" (`arXiv:2504.17351v1`), under
standard Lean axioms.

## Main declarations

* `isCompactOperator_of_excisedCauchy`: constructs a compact continuous linear operator
  on `↥(excisedContourOpen X δ) →ᵇ ℝ` realizing
  `f ↦ (x ↦ proj (cauchyBoundaryPV (Ω (excisedZeroExt f)) x.1))`.

## Source correspondence

Supports Remark 2 (`main.tex:1799`) of `main.tex`
(`arXiv:2504.17351v1`), using Lemma 2 (`BoDiffBikhIntCorPs`) and `arzela_ascoli`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real BoundedContinuousFunction

/-! ### Section 1: Uniform Estimates and Compactness via Arzelà–Ascoli -/

section ExcisedCompactness

private lemma cauchyBoundaryPV_excised_uniform_estimates {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (Ω_unit : ℂ → ℂ → ℂ)
    (h_unit_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ T → ‖Ω_unit S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1)
    (h_unit_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω_unit S T - Ω_unit S Z₀‖ ≤
        (C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖)) :
    let ω_sum : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η + ω₁' η else 0
    ∃ M ≥ 0, ∃ C_osc ≥ 0,
      (∀ (Ω : ℂ → ℂ → ℂ) (K : ℝ), 0 ≤ K →
        (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume) →
        (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
          ‖Ω S T‖ ≤ K * ‖Ω_unit S T‖) →
        (∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
          ‖Ω S T - Ω S T₀‖ ≤ K * ‖Ω_unit S T - Ω_unit S T₀‖) →
        (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          CircleIntegrable (fun S ↦ Ω S T / (S - T)) 0 1) ∧
        ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X) ∧
        (∀ T ∈ excisedContourCompact X (δ / 2), ‖cauchyBoundaryPV Ω T‖ ≤ M * K) ∧
        (∀ T ∈ excisedContourCompact X (δ / 2), ∀ T₀ ∈ excisedContourCompact X (δ / 2),
          ‖T - T₀‖ ≤ min (δ / 2) (mathcalR0 X / 8) / 8 →
          ‖cauchyBoundaryPV Ω T - cauchyBoundaryPV Ω T₀‖ ≤
            K * C_osc * (‖T - T₀‖ +
              (∫ η in (0 : ℝ)..‖T - T₀‖, ω_sum η / η) +
              ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω_sum η / η ^ 2)))) := by
  obtain ⟨hM_n_nn, hnorm⟩ := cauchyBoundaryPV_excised_norm_bound hm hX hr₀_pos hδ_pos hδ_lt
    hβ₀_nn hβ₀_lt hC_nn hω₁_pos hω₁_mono hω₁_int hω₁'_pos hω₁'_mono hω₁'_int Ω_unit h_unit_pt
  obtain ⟨C_osc, hC_osc_nn, hosc⟩ := cauchyBoundaryPV_excised_osc_bound hm hX hX_inj hr₀_pos hδ_pos
    hβ₀_nn hβ₀_lt hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
    Ω_unit h_unit_pt h_unit_diff
  refine ⟨_, hM_n_nn, C_osc, hC_osc_nn, fun Ω K hK_nn hΩ_meas hΩ_pt hΩ_diff ↦ ?_⟩
  obtain ⟨h_ci, h_cont⟩ := cauchyBoundaryPV_excised_integrable_and_continuous hm hX hX_inj hr₀_pos
    hβ₀_nn hβ₀_lt hK_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
    Ω_unit Ω hΩ_meas hΩ_pt hΩ_diff h_unit_pt h_unit_diff
  exact ⟨h_ci, h_cont, hnorm Ω K hK_nn h_ci hΩ_pt, hosc Ω K hK_nn h_ci hΩ_pt hΩ_diff⟩

/-- Continuous linear compactness wrapper for the real and imaginary parts of `cauchyBoundaryPV`
on `(↥(excisedContourOpen X δ) →ᵇ ℝ)`. -/
theorem isCompactOperator_of_excisedCauchy {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (Ω_unit : ℂ → ℂ → ℂ)
    (Ω : (ℂ → ℝ) → ℂ → ℂ → ℂ)
    (h_add : ∀ f g : ↥(excisedContourOpen X δ) →ᵇ ℝ, ∀ S T : ℂ,
      Ω (excisedZeroExt (f + g)) S T =
        Ω (excisedZeroExt f) S T + Ω (excisedZeroExt g) S T)
    (h_smul : ∀ (c : ℝ) (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S T : ℂ),
      Ω (excisedZeroExt (c • f)) S T = (c : ℂ) * Ω (excisedZeroExt f) S T)
    (h_meas : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ), ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (excisedZeroExt f) (circleMap 0 1 θ) T) volume)
    (h_pt : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ), ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖Ω (excisedZeroExt f) S T‖ ≤ ‖f‖ * ‖Ω_unit S T‖)
    (h_diff : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ), ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
        ‖Ω (excisedZeroExt f) S T - Ω (excisedZeroExt f) S T₀‖ ≤
          ‖f‖ * ‖Ω_unit S T - Ω_unit S T₀‖)
    (h_unit_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ T → ‖Ω_unit S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1)
    (h_unit_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω_unit S T - Ω_unit S Z₀‖ ≤
        (C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖))
    (proj : ℂ → ℝ) (hproj_add : ∀ x y : ℂ, proj (x + y) = proj x + proj y)
    (hproj_smul : ∀ (c : ℝ) (x : ℂ), proj ((c : ℂ) * x) = c * proj x)
    (hproj_cont : Continuous proj) (hproj_norm : ∀ x : ℂ, |proj x| ≤ ‖x‖) :
    ∃ T_op : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ),
      (∀ f (x : ↥(excisedContourOpen X δ)),
        T_op f x = proj (cauchyBoundaryPV (Ω (excisedZeroExt f)) x.1)) ∧
      IsCompactOperator T_op := by
  obtain ⟨M, hM_nn, C_osc, hC_osc_nn, h_est⟩ := cauchyBoundaryPV_excised_uniform_estimates
    hm hX hX_inj hr₀_pos hδ_pos hδ_lt hβ₀_nn hβ₀_lt hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int
    hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int Ω_unit h_unit_pt h_unit_diff
  have h_ci : ∀ f : ↥(excisedContourOpen X δ) →ᵇ ℝ, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ Ω (excisedZeroExt f) S T / (S - T)) 0 1 := fun f ↦
    (h_est (Ω (excisedZeroExt f)) ‖f‖ (norm_nonneg f) (h_meas f) (h_pt f) (h_diff f)).1
  have h_cont : ∀ f : ↥(excisedContourOpen X δ) →ᵇ ℝ,
      ContinuousOn (cauchyBoundaryPV (Ω (excisedZeroExt f))) (sphere (0 : ℂ) 1 \ cornerSet X) :=
    fun f ↦ (h_est (Ω (excisedZeroExt f)) ‖f‖ (norm_nonneg f) (h_meas f) (h_pt f) (h_diff f)).2.1
  have h_norm : ∀ f : ↥(excisedContourOpen X δ) →ᵇ ℝ,
      ∀ T ∈ excisedContourCompact X (δ / 2),
        ‖cauchyBoundaryPV (Ω (excisedZeroExt f)) T‖ ≤ M * ‖f‖ := fun f ↦
    (h_est (Ω (excisedZeroExt f)) ‖f‖ (norm_nonneg f) (h_meas f) (h_pt f) (h_diff f)).2.2.1
  have h_osc : ∀ f : ↥(excisedContourOpen X δ) →ᵇ ℝ,
      ∀ T ∈ excisedContourCompact X (δ / 2), ∀ T₀ ∈ excisedContourCompact X (δ / 2),
        ‖T - T₀‖ ≤ min (δ / 2) (mathcalR0 X / 8) / 8 →
        ‖cauchyBoundaryPV (Ω (excisedZeroExt f)) T -
            cauchyBoundaryPV (Ω (excisedZeroExt f)) T₀‖ ≤
          ‖f‖ * C_osc * (‖T - T₀‖ +
            (∫ η in (0 : ℝ)..‖T - T₀‖, (if 0 < η then ω₁ η + ω₁' η else 0) / η) +
            ‖T - T₀‖ *
              (∫ η in ‖T - T₀‖..2, (if 0 < η then ω₁ η + ω₁' η else 0) / η ^ 2)) :=
    fun f ↦ (h_est (Ω (excisedZeroExt f)) ‖f‖ (norm_nonneg f) (h_meas f) (h_pt f)
      (h_diff f)).2.2.2
  have h_pv_add : ∀ f g : ↥(excisedContourOpen X δ) →ᵇ ℝ,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      cauchyBoundaryPV (Ω (excisedZeroExt (f + g))) T =
        cauchyBoundaryPV (Ω (excisedZeroExt f)) T +
          cauchyBoundaryPV (Ω (excisedZeroExt g)) T := by
    intro f g T hT
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci (f + g) T hT),
      cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci f T hT),
      cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci g T hT)]
    simp only [cauchyCircleIntegral_apply, ← smul_add]
    congr 1
    rw [← circleIntegral.integral_add (h_ci f T hT) (h_ci g T hT)]
    refine circleIntegral.integral_congr zero_le_one fun S _ ↦ ?_
    rw [h_add f g S T, add_div]
  have h_pv_smul : ∀ (c : ℝ) (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      cauchyBoundaryPV (Ω (excisedZeroExt (c • f))) T =
        (c : ℂ) * cauchyBoundaryPV (Ω (excisedZeroExt f)) T := by
    intro c f T hT
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci (c • f) T hT),
      cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (h_ci f T hT)]
    simp only [cauchyCircleIntegral_apply, smul_eq_mul]
    have hmul : (∮ S in C(0, 1), Ω (excisedZeroExt (c • f)) S T / (S - T)) =
        (c : ℂ) * ∮ S in C(0, 1), Ω (excisedZeroExt f) S T / (S - T) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun S _ ↦ ?_
      rw [h_smul c f S T, mul_div_assoc]
    rw [hmul]; ring
  let K : Set ℂ := excisedContourCompact X (δ / 2)
  have : CompactSpace ↥K := compactSpace_excisedContourCompact X (δ / 2)
  have hK_sdiff : K ⊆ sphere (0 : ℂ) 1 \ cornerSet X :=
    excisedContourCompact_subset_sdiff_cornerSet (half_pos hδ_pos)
  let toK : ↥(excisedContourOpen X δ) → ↥K :=
    fun x ↦ ⟨x.1, excisedContourOpen_subset_compact_half hδ_pos x.2⟩
  have htoK_cont : Continuous toK := continuous_subtype_val.subtype_mk _
  let inclK : C(↥(excisedContourOpen X δ), ↥K) := ⟨toK, htoK_cont⟩
  let T_K_fun : (↥(excisedContourOpen X δ) →ᵇ ℝ) → (↥K →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : ↥K ↦ proj (cauchyBoundaryPV (Ω (excisedZeroExt f)) y.1),
        hproj_cont.comp ((h_cont f).comp_continuous continuous_subtype_val fun y ↦ hK_sdiff y.2)⟩
  let T_K_lm : (↥(excisedContourOpen X δ) →ᵇ ℝ) →ₗ[ℝ] (↥K →ᵇ ℝ) :=
    { toFun := T_K_fun
      map_add' := fun f g ↦ by
        ext y
        simp only [T_K_fun, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          add_apply]
        rw [h_pv_add f g y.1 (hK_sdiff y.2), hproj_add]
      map_smul' := fun c f ↦ by
        ext y
        simp only [T_K_fun, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          RingHom.id_apply, smul_apply, smul_eq_mul]
        rw [h_pv_smul c f y.1 (hK_sdiff y.2), hproj_smul] }
  let T_K : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥K →ᵇ ℝ) :=
    T_K_lm.mkContinuous M fun f ↦ by
      refine (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ M * ‖f‖)).mpr fun y ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, T_K_lm, T_K_fun,
        BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact (hproj_norm _).trans (h_norm f y.1 y.2)
  have hT_K_compact : IsCompactOperator T_K := by
    change IsCompactOperator T_K.toLinearMap
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall T_K.toLinearMap zero_lt_one]
    let A : Set (↥K →ᵇ ℝ) := T_K '' Metric.closedBall 0 1
    let ω_sum : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η + ω₁' η else 0
    have hω_sum_pos : ∀ η > 0, 0 < ω_sum η := fun η hη ↦ by
      simp only [ω_sum, hη, ↓reduceIte]; exact add_pos (hω₁_pos η hη) (hω₁'_pos η hη)
    have hω_sum_mono : MonotoneOn ω_sum (Ioi 0) := fun x hx y hy hxy ↦ by
      simp only [ω_sum, hx.out, hy.out, ↓reduceIte]
      exact add_le_add (hω₁_mono hx hy hxy) (hω₁'_mono hx hy hxy)
    have hω_sum_bdd : BddAbove (ω_sum '' Ioi 0) := by
      obtain ⟨M₁, hM₁⟩ := hω₁_bdd; obtain ⟨M₂, hM₂⟩ := hω₁'_bdd
      exact ⟨M₁ + M₂, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by
        simp only [ω_sum, hη.out, ↓reduceIte]
        exact add_le_add (hM₁ ⟨η, hη, rfl⟩) (hM₂ ⟨η, hη, rfl⟩)⟩
    have hω_sum_int : IntervalIntegrable (fun η ↦ ω_sum η / η) volume 0 2 :=
      (hω₁_int.add hω₁'_int).congr fun η hη ↦ by
        rw [uIoc_of_le zero_le_two] at hη
        simp only [ω_sum, hη.1, ↓reduceIte]; ring
    have hω_sum_lim : Tendsto ω_sum (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_zero_of_intervalIntegrable_div hω_sum_pos hω_sum_mono hω_sum_int
    let r_cut : ℝ := min (δ / 2) (mathcalR0 X / 8) / 8
    have hr_cut_pos : 0 < r_cut := by
      have := mathcalR0_pos hX_inj; positivity
    let b : ℝ → ℝ := fun ε ↦
      if ε ≤ 0 then 0 else
        C_osc * (ε + (∫ η in (0 : ℝ)..ε, ω_sum η / η) +
          ε * (∫ η in ε..2, ω_sum η / η ^ 2))
    have hb_lim : Tendsto b (𝓝[>] 0) (𝓝 0) := by
      have ht1 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
      have ht2 : Tendsto (fun ε : ℝ ↦ ∫ η in (0 : ℝ)..ε, ω_sum η / η) (𝓝[>] 0) (𝓝 0) := by
        have hIcc : IntegrableOn (fun η ↦ ω_sum η / η) (Icc 0 2) volume :=
          (integrableOn_Icc_iff_integrableOn_Ioc (a := 0) (b := 2)).mpr
            (by simpa [uIoc_of_le] using hω_sum_int.1)
        have hcont_int : ContinuousOn (fun u : ℝ ↦ ∫ η in (0 : ℝ)..u, ω_sum η / η) (Icc 0 2) := by
          simpa [uIcc_of_le zero_le_two] using
            intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 2)
              (by simpa [uIcc_of_le] using hIcc)
        have h0 : ContinuousWithinAt (fun u : ℝ ↦ ∫ η in (0 : ℝ)..u, ω_sum η / η) (Icc 0 2) 0 :=
          hcont_int 0 ⟨le_rfl, zero_le_two⟩
        rw [ContinuousWithinAt, intervalIntegral.integral_same] at h0
        exact h0.comp (tendsto_nhdsWithin_iff.mpr ⟨ht1,
          Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_two) fun _ h ↦ Ioo_subset_Icc_self h⟩)
      have ht3 : Tendsto (fun ε : ℝ ↦ ε * ∫ η in ε..2, ω_sum η / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
        obtain ⟨M_s, hM_s⟩ := hω_sum_bdd
        have hbase := tendsto_mul_integral_div_sq (fun η hη ↦ (hω_sum_pos η hη.1).le)
          ⟨M_s, fun _ ⟨η, hη, hy⟩ ↦ hM_s ⟨η, hη.1, hy⟩⟩ hω_sum_lim
        have hcont : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_const_mul (1 / 2 : ℝ)).continuousAt.tendsto (x := (0 : ℝ))
        have hmap : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
            Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ mul_pos (by norm_num) hε⟩
        have hcomp := (hbase.comp hmap).const_mul 2
        rw [mul_zero] at hcomp
        refine hcomp.congr fun ε ↦ ?_
        dsimp only [Function.comp_def]
        rw [show 2 * ((1 / 2 : ℝ) * ε) = ε by ring]; ring
      have hsum : Tendsto (fun ε ↦ C_osc * (ε + (∫ η in (0 : ℝ)..ε, ω_sum η / η) +
            ε * (∫ η in ε..2, ω_sum η / η ^ 2))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((ht1.add ht2).add ht3).const_mul C_osc
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp only [b]
      rw [ite_eq_right (not_le.mpr hε)]
    have hUnifEqui : UniformEquicontinuous ((↑) : A → ↥K → ℝ) := by
      rw [Metric.uniformEquicontinuous_iff]
      intro τ hτ
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hb_lim) τ hτ
      refine ⟨min r_cut r₂, lt_min hr_cut_pos hr₂_pos, fun y y₀ hy ⟨_, g, hg, rfl⟩ ↦ ?_⟩
      change |T_K g y - T_K g y₀| < τ
      rw [show T_K g y = proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1) from rfl,
        show T_K g y₀ = proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1) from rfl]
      by_cases hyy₀ : y = y₀
      · subst hyy₀; simpa using hτ
      have hdist_pos : 0 < dist y y₀ := dist_pos.mpr hyy₀
      have hnorm_pos : 0 < ‖y.1 - y₀.1‖ := by simpa [Subtype.dist_eq, dist_eq_norm] using hdist_pos
      have hdist_lt : ‖y.1 - y₀.1‖ < min r_cut r₂ := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hy
      have hg_le1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
      have h1 : |proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1) -
            proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1)| ≤
          ‖cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1 -
            cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1‖ := by
        have hp_eq : proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1) -
              proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1) =
            proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1 -
              cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1) := by
          have := hproj_add (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1 -
            cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1)
            (cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1)
          rw [sub_add_cancel] at this; linarith
        rw [hp_eq]; exact hproj_norm _
      have h2 := h_osc g y.1 y.2 y₀.1 y₀.2 (hdist_lt.le.trans (min_le_left _ _))
      have hb_eval : b ‖y.1 - y₀.1‖ < τ := by
        have hr := hr₂ hnorm_pos (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hnorm_pos]
          exact hdist_lt.trans_le (min_le_right _ _))
        rw [Real.dist_eq, sub_zero] at hr
        exact lt_of_le_of_lt (le_abs_self _) hr
      have hb_eq : b ‖y.1 - y₀.1‖ = C_osc * (‖y.1 - y₀.1‖ +
          (∫ η in (0 : ℝ)..‖y.1 - y₀.1‖, ω_sum η / η) +
          ‖y.1 - y₀.1‖ * (∫ η in ‖y.1 - y₀.1‖..2, ω_sum η / η ^ 2)) := by
        simp [b, not_le.mpr hnorm_pos]
      have h_rhs_nn : 0 ≤ C_osc * (‖y.1 - y₀.1‖ +
          (∫ η in (0 : ℝ)..‖y.1 - y₀.1‖, ω_sum η / η) +
          ‖y.1 - y₀.1‖ * (∫ η in ‖y.1 - y₀.1‖..2, ω_sum η / η ^ 2)) := by
        rw [← hb_eq]
        have h_nn0 : 0 ≤ b ‖y.1 - y₀.1‖ := by
          rw [hb_eq]
          have h_i1 : 0 ≤ ∫ η in (0 : ℝ)..‖y.1 - y₀.1‖, ω_sum η / η :=
            intervalIntegral.integral_nonneg hnorm_pos.le fun η hη ↦ by
              by_cases h0 : η = 0
              · simp [h0]
              · exact div_nonneg (hω_sum_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
          have h3ε : ‖y.1 - y₀.1‖ ≤ 2 := by
            have := norm_sub_le y.1 y₀.1
            have := mem_sphere_zero_iff_norm.mp ((mem_excisedContourCompact_iff.mp y.2).1)
            have := mem_sphere_zero_iff_norm.mp ((mem_excisedContourCompact_iff.mp y₀.2).1)
            linarith
          have h_i2 : 0 ≤ ‖y.1 - y₀.1‖ * ∫ η in ‖y.1 - y₀.1‖..2, ω_sum η / η ^ 2 :=
            mul_nonneg hnorm_pos.le (intervalIntegral.integral_nonneg h3ε fun η hη ↦
              div_nonneg (hω_sum_pos η (hnorm_pos.trans_le hη.1)).le (sq_nonneg η))
          positivity
        exact h_nn0
      calc |proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1) -
            proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1)|
          ≤ ‖cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1 -
              cauchyBoundaryPV (Ω (excisedZeroExt g)) y₀.1‖ := h1
        _ ≤ ‖g‖ * C_osc * (‖y.1 - y₀.1‖ + (∫ η in (0 : ℝ)..‖y.1 - y₀.1‖, ω_sum η / η) +
              ‖y.1 - y₀.1‖ * (∫ η in ‖y.1 - y₀.1‖..2, ω_sum η / η ^ 2)) := h2
        _ ≤ 1 * (C_osc * (‖y.1 - y₀.1‖ + (∫ η in (0 : ℝ)..‖y.1 - y₀.1‖, ω_sum η / η) +
              ‖y.1 - y₀.1‖ * (∫ η in ‖y.1 - y₀.1‖..2, ω_sum η / η ^ 2))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hg_le1 h_rhs_nn
        _ = b ‖y.1 - y₀.1‖ := by rw [one_mul, hb_eq]
        _ < τ := hb_eval
    have hEqui : Equicontinuous ((↑) : A → ↥K → ℝ) := hUnifEqui.equicontinuous
    exact BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A (fun f y hf ↦ by
      obtain ⟨g, hg, rfl⟩ := hf
      have hg_le1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
      have h_abs : |T_K g y| ≤ M := by
        calc |T_K g y|
            = |proj (cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1)| := rfl
          _ ≤ ‖cauchyBoundaryPV (Ω (excisedZeroExt g)) y.1‖ := hproj_norm _
          _ ≤ M * ‖g‖ := h_norm g y.1 y.2
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left hg_le1 hM_nn
          _ = M := mul_one M
      exact abs_le.mp h_abs) hEqui
  let T_op : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ) :=
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ inclK).comp T_K
  refine ⟨T_op, fun f x ↦ rfl, ?_⟩
  exact hT_K_compact.clm_comp (BoundedContinuousFunction.compContinuousCLM ℝ ℝ inclK)

end ExcisedCompactness

end Papers.arxiv_2504_17351
