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

public import Papers.arxiv_2504_17351.KernelLemma10

/-!
# Singular-Integral Conclusions for `Ω₁` and `Ω₂` under Lemma 10

This module derives the three singular-integral conclusions (boundary limits along
`𝓝[ball 0 1] Z₀`, boundary continuity on `sphere 0 1 \ cornerSet X`, and corner growth bounds of
order `(mathcalR X Z) ^ (-γ j)` on `closedDiskAt (ball 0 1) (r₀ / 4) (X j)`) for the kernels
`kernelOmega1` and `kernelOmega2` of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for
solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351v1`), under standard Lean axioms.

## Main declarations

* `lemma10_singularIntegral_kernelOmega1`: interior and boundary circle integrability, boundary
  limit `cauchyCircleIntegral → cauchyBoundaryPV`, continuity on `sphere 0 1 \ cornerSet X`, and
  near-corner growth bound for `kernelOmega1 ψ σ σ'Γ`.
* `lemma10_singularIntegral_kernelOmega2`: corresponding circle integrability, boundary limit,
  boundary continuity, and near-corner growth bound for `kernelOmega2 ψ σ σ'Γ`, proved via
  `kernelOmega2_div_sub_eq_cauchyUnitCircleK_add_reg` (`Erratum 3`).

## Source correspondence

Formalizes the application of Lemmas 1–3 (`SingularIntegralPiecewise.lean`,
`SingularIntegralCorner.lean`) and the cancellation-kernel decomposition to the estimates of
Lemma 10 in `main.tex`
(`arXiv:2504.17351v1`), supporting Lemma 11 and Theorem 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 1: Diagonal-Zeroed Singular Integral Helpers -/

section Helpers

private lemma cornerModulus_eq_of_le {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ}
    {ω₁ ω₁' : ℝ → ℝ} (Z : ℂ) (hZ : mathcalR X Z ≤ r₀ / 2) :
    cornerModulus X r₀ ω₁ ω₁' Z = ω₁' :=
  funext (cornerModulus_of_le X r₀ ω₁ ω₁' hZ)

private lemma cornerModulus_eq_of_gt {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ}
    {ω₁ ω₁' : ℝ → ℝ} (Z : ℂ) (hZ : r₀ / 2 < mathcalR X Z) :
    cornerModulus X r₀ ω₁ ω₁' Z = fun η ↦ ω₁ η + ω₁' η :=
  funext (cornerModulus_of_gt X r₀ ω₁ ω₁' hZ)

private lemma cornerModulus_pos_trunc_eq {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ}
    {ω₁ ω₁' : ℝ → ℝ} {Z : ℂ} {η : ℝ} (hη : 0 < η) :
    cornerModulus X r₀ (fun t ↦ if 0 < t then ω₁ t else 0)
        (fun t ↦ if 0 < t then ω₁' t else 0) Z η =
      cornerModulus X r₀ ω₁ ω₁' Z η := by
  simp [cornerModulus_apply, hη]

private lemma zeroDiag_dom_of_glob {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {r₀ c β_top : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (h_glob : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ Z → ‖Ω S Z‖ ≤ (c / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1) :
    ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖zeroDiag Ω S Z‖ ≤ (c / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
            (fun η ↦ if 0 < η then ω₁' η else 0) Z ‖S - Z‖ /
          cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
            (fun η ↦ if 0 < η then ω₁' η else 0) Z (mathcalR X Z / 2)) 1 := by
  intro Z hZ S hS
  have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
    have h1 : ‖Z‖ = 1 := by rw [← hk]; exact mem_sphere_zero_iff_norm.mp (hX k)
    linarith [mem_ball_zero_iff.mp hZ]
  have hSZ : S ≠ Z :=
    ne_of_mem_of_not_mem hS.1 (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ)
  have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ)
  have hRZ2_pos : 0 < mathcalR X Z / 2 := half_pos ((mathcalR_pos_iff hm Z).mpr hZ_not)
  rw [zeroDiag_of_ne Ω hSZ, cornerModulus_pos_trunc_eq hSZ_pos,
    cornerModulus_pos_trunc_eq hRZ2_pos]
  exact h_glob Z ⟨ball_subset_closedBall hZ, hZ_not⟩ S hS hSZ

private lemma zeroDiag_bdry_of_bdry {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {r₀ c β_top : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ T → ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) :
    ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖zeroDiag Ω S T‖ ≤ (c / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
            (fun η ↦ if 0 < η then ω₁' η else 0) T ‖S - T‖ /
          cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
            (fun η ↦ if 0 < η then ω₁' η else 0) T (mathcalR X T / 2)) 1 := by
  intro S hS T hT
  by_cases hST : S = T
  · subst hST
    have hnum0 : cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
        (fun η ↦ if 0 < η then ω₁' η else 0) S ‖S - S‖ = 0 := by
      rw [sub_self, norm_zero, cornerModulus_apply]
      simp only [lt_irrefl, ↓reduceIte, add_zero, ite_self]
    rw [zeroDiag_self, norm_zero, hnum0, zero_div, min_eq_left zero_le_one, mul_zero]
  · have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hST)
    have hRT2_pos : 0 < mathcalR X T / 2 := half_pos ((mathcalR_pos_iff hm T).mpr hT.2)
    rw [zeroDiag_of_ne Ω hST, cornerModulus_pos_trunc_eq hST_pos,
      cornerModulus_pos_trunc_eq hRT2_pos]
    exact h_bdry S hS T hT hST

private lemma zeroDiag_diff_of_diff {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {r₀ c β_top β₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
        min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖zeroDiag Ω S Z - zeroDiag Ω S Z₀‖ ≤
        (c / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
              (fun η ↦ if 0 < η then ω₁' η else 0) Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
              (fun η ↦ if 0 < η then ω₁' η else 0) Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖Z - Z₀‖ / ‖S - Z₀‖) := by
  intro Z₀ hZ₀ Z hZ S hS h2
  by_cases hSZ₀ : S = Z₀
  · have hZZ₀ : Z = Z₀ := by
      rw [hSZ₀, sub_self, norm_zero] at h2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (Z - Z₀)]))
    subst hSZ₀; subst hZZ₀; simp
  · have hSZ : S ≠ Z := sub_ne_zero.mp (norm_pos_iff.mp (by
      have htri := norm_add_le (S - Z) (Z - Z₀)
      rw [show (S - Z) + (Z - Z₀) = S - Z₀ by ring] at htri
      have hpos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
      linarith))
    have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
    have hRZ₀2_pos : 0 < mathcalR X Z₀ / 2 := half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2)
    rw [zeroDiag_of_ne Ω hSZ, zeroDiag_of_ne Ω hSZ₀,
      cornerModulus_pos_trunc_eq hSZ₀_pos, cornerModulus_pos_trunc_eq hRZ₀2_pos]
    exact h_diff Z₀ hZ₀ Z ⟨hZ.1.1, hZ.2⟩ S hS h2 hSZ₀

private lemma zeroDiag_bdry_diff_of_diff {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {r₀ c β_top β₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω S T - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
        min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 * (‖T - Z₀‖ / ‖S - Z₀‖)) :
    ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖zeroDiag Ω S T - zeroDiag Ω S Z₀‖ ≤
        (c / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
              (fun η ↦ if 0 < η then ω₁' η else 0) Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ (fun η ↦ if 0 < η then ω₁ η else 0)
              (fun η ↦ if 0 < η then ω₁' η else 0) Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖) := by
  intro Z₀ hZ₀ T hT S hS h2
  by_cases hSZ₀ : S = Z₀
  · have hTZ₀ : T = Z₀ := by
      rw [hSZ₀, sub_self, norm_zero] at h2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (T - Z₀)]))
    subst hSZ₀; subst hTZ₀; simp
  · have hST : S ≠ T := sub_ne_zero.mp (norm_pos_iff.mp (by
      have htri := norm_add_le (S - T) (T - Z₀)
      rw [show (S - T) + (T - Z₀) = S - Z₀ by ring] at htri
      have hpos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
      linarith))
    have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀)
    have hRZ₀2_pos : 0 < mathcalR X Z₀ / 2 := half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2)
    rw [zeroDiag_of_ne Ω hST, zeroDiag_of_ne Ω hSZ₀,
      cornerModulus_pos_trunc_eq hSZ₀_pos, cornerModulus_pos_trunc_eq hRZ₀2_pos]
    exact h_diff Z₀ hZ₀ T ⟨hT.1.1, hT.2⟩ S hS h2 hSZ₀

private lemma tendsto_zeroDiag_pieces_to_omega {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c β_top β₀ : ℝ} (hr₀_pos : 0 < r₀) (hβ_top_nn : 0 ≤ β_top) (hβ_top_lt : β_top < 1)
    (hβ₀_nn : 0 ≤ β₀) {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (hc_nn : 0 ≤ c)
    (h_glob : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      S ≠ Z → ‖Ω S Z‖ ≤ (c / (mathcalR X S) ^ β_top) *
        min (cornerModulus X r₀ ω₁ ω₁' Z ‖S - Z‖ /
          cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2)) 1)
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β_top * (mathcalR X Z₀) ^ β₀)) *
        min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
          cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    (∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 ∧
        HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) ∧
        Tendsto (cauchyCircleIntegral Ω) (𝓝[ball (0 : ℂ) 1] Z₀)
          (𝓝 (cauchyBoundaryPV Ω Z₀))) ∧
      ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X) ∧
      (∃ C_osc ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ‖T - T₀‖ ≤ r / 8 →
        ‖cauchyBoundaryPV Ω T - cauchyBoundaryPV Ω T₀‖ ≤
          ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * max
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
              (1 / ω₁' (r / 2)) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
                (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
              (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2)))) := by
  let ω₁₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η else 0
  let ω₁'₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁' η else 0
  have hω₁₀_pos : ∀ η > 0, 0 < ω₁₀ η := fun η hη ↦ by simp [ω₁₀, hη, hω₁_pos η hη]
  have hω₁₀_mono : MonotoneOn ω₁₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁₀, hx.out, hy.out, hω₁_mono hx hy hxy]
  have hω₁₀_bdd : BddAbove (ω₁₀ '' Ioi 0) := by
    obtain ⟨M, hM⟩ := hω₁_bdd
    exact ⟨M, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁₀, hη.out, hM ⟨η, hη, rfl⟩]⟩
  have hω₁₀_int : IntervalIntegrable (fun η ↦ ω₁₀ η / η) volume 0 2 :=
    hω₁_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [ω₁₀, hη.1]
  have hω₁'₀_pos : ∀ η > 0, 0 < ω₁'₀ η := fun η hη ↦ by simp [ω₁'₀, hη, hω₁'_pos η hη]
  have hω₁'₀_mono : MonotoneOn ω₁'₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁'₀, hx.out, hy.out, hω₁'_mono hx hy hxy]
  have hω₁'₀_bdd : BddAbove (ω₁'₀ '' Ioi 0) := by
    obtain ⟨M, hM⟩ := hω₁'_bdd
    exact ⟨M, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁'₀, hη.out, hM ⟨η, hη, rfl⟩]⟩
  have hω₁'₀_int : IntervalIntegrable (fun η ↦ ω₁'₀ η / η) volume 0 2 :=
    hω₁'_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [ω₁'₀, hη.1]
  have hmeas_zd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ zeroDiag Ω (circleMap 0 1 θ) Z) volume := fun Z hZ ↦
    aestronglyMeasurable_zeroDiag_circleMap (hΩ_meas Z hZ)
  have hmeas_bd : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ zeroDiag Ω (circleMap 0 1 θ) T) volume := fun T hT ↦
    hmeas_zd T ⟨sphere_subset_closedBall hT.1, hT.2⟩
  have hdom := zeroDiag_dom_of_glob hm hX h_glob
  have hbdry := zeroDiag_bdry_of_bdry hm
    (fun S hS T hT hST ↦ h_glob T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS hST)
  have hdiff_zd := zeroDiag_diff_of_diff hm h_diff
  have hdiff_bd_zd := zeroDiag_bdry_diff_of_diff hm
    (fun Z₀ hZ₀ T hT S hS h2 hSZ₀ ↦ h_diff Z₀ hZ₀ T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS h2
      hSZ₀)
  have hlim : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 ∧
      HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) ∧
      Tendsto (cauchyCircleIntegral Ω) (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 (cauchyBoundaryPV Ω Z₀)) := by
    intro Z₀ hZ₀
    obtain ⟨hci, _, hten⟩ := tendsto_circleIntegral_boundary_limit_piecewise hm hX hmeas_zd
      hr₀_pos hβ_top_nn hβ_top_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd hω₁₀_int
      hω₁'₀_pos hω₁'₀_mono hω₁'₀_bdd hω₁'₀_int
      (cornerModulus_eq_of_le (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
      (cornerModulus_eq_of_gt (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
      hdom hbdry hdiff_zd hZ₀
    simp only [zeroDiag_div_sub] at hci hten
    have hpv' : HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) :=
      hasCauchyPV_of_circleIntegrable hci
    have hten' : Tendsto (fun Z ↦ (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S Z / (S - Z))
        (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 ((2 * Real.pi * Complex.I)⁻¹ • cauchyPV (fun S ↦ Ω S Z₀) Z₀)) := by
      rw [← cauchyPV_zeroDiag Ω Z₀]
      exact (tendsto_const_nhds.smul hten).congr (fun _ ↦ rfl)
    exact ⟨hci, hpv', by simpa only [cauchyCircleIntegral_def, cauchyBoundaryPV_def] using hten'⟩
  have hball_ci : ∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ Ω S Z / (S - Z)) 0 1 := by
    intro Z hZ
    have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
      have h1 : ‖Z‖ = 1 := by rw [← hk]; exact mem_sphere_zero_iff_norm.mp (hX k)
      linarith [mem_ball_zero_iff.mp hZ]
    have hzd_m : AEStronglyMeasurable
        (fun θ ↦ zeroDiag Ω (circleMap 0 1 θ) Z / (circleMap 0 1 θ - Z)) volume := by
      have hm1 := hmeas_zd Z ⟨ball_subset_closedBall hZ, hZ_not⟩
      have hm2 : AEStronglyMeasurable (fun θ ↦ circleMap 0 1 θ - Z) volume :=
        ((continuous_circleMap 0 1).sub continuous_const).aestronglyMeasurable
      exact (hm1.aemeasurable.div hm2.aemeasurable).aestronglyMeasurable
    have hd_pos : 0 < 1 - ‖Z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hZ)
    have hsum_ci := circleIntegrable_sum_rpow_neg hX hβ_top_nn hβ_top_lt
    have hmaj : CircleIntegrable (fun S ↦ (c / (1 - ‖Z‖)) * ∑ j : Fin m, ‖S - X j‖ ^ (-β_top))
        0 1 := hsum_ci.1.const_mul (c / (1 - ‖Z‖))
    have hae : ∀ᵐ θ ∂volume, ‖zeroDiag Ω (circleMap 0 1 θ) Z / (circleMap 0 1 θ - Z)‖ ≤
        (c / (1 - ‖Z‖)) * ∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-β_top) := by
      filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
      set S := circleMap 0 1 θ
      have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hSZ : S ≠ Z :=
        ne_of_mem_of_not_mem hS_sph (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ)
      have hSZ_lb : 1 - ‖Z‖ ≤ ‖S - Z‖ := by
        simpa [mem_sphere_zero_iff_norm.mp hS_sph] using norm_sub_norm_le S Z
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hθ
      have hbd1 : ‖zeroDiag Ω S Z‖ ≤ c / (mathcalR X S) ^ β_top := by
        refine (hdom Z hZ S ⟨hS_sph, hθ⟩).trans ?_
        exact mul_le_of_le_one_right (div_nonneg hc_nn (Real.rpow_nonneg hRS_pos.le _))
          (min_le_right _ _)
      have hbd2 : ‖zeroDiag Ω S Z‖ ≤ c * ∑ j : Fin m, ‖S - X j‖ ^ (-β_top) := by
        calc ‖zeroDiag Ω S Z‖ ≤ c / (mathcalR X S) ^ β_top := hbd1
          _ = c * (mathcalR X S) ^ (-β_top) := by rw [Real.rpow_neg hRS_pos.le, div_eq_mul_inv]
          _ ≤ c * ∑ j : Fin m, ‖S - X j‖ ^ (-β_top) :=
              mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm S) hc_nn
      rw [norm_div]
      calc ‖zeroDiag Ω S Z‖ / ‖S - Z‖
          ≤ (c * ∑ j : Fin m, ‖S - X j‖ ^ (-β_top)) / (1 - ‖Z‖) :=
            div_le_div₀ (by positivity) hbd2 hd_pos hSZ_lb
        _ = (c / (1 - ‖Z‖)) * ∑ j : Fin m, ‖S - X j‖ ^ (-β_top) := by ring
    have hci_zd : CircleIntegrable (fun S ↦ zeroDiag Ω S Z / (S - Z)) 0 1 :=
      circleIntegrable_of_norm_bound hzd_m hmaj hae
    simpa only [zeroDiag_div_sub] using hci_zd
  have hcont_raw := continuousOn_circleIntegral_sdiff_cornerSet_piecewise hm hX hX_inj hmeas_bd
    hr₀_pos hβ_top_nn hβ_top_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd hω₁₀_int
    hω₁'₀_pos hω₁'₀_mono hω₁'₀_bdd hω₁'₀_int
    (cornerModulus_eq_of_le (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
    (cornerModulus_eq_of_gt (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀)) hbdry hdiff_bd_zd
  simp only [zeroDiag_div_sub] at hcont_raw
  have hcont : ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X) := by
    have hsm : ContinuousOn (fun T ↦ (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), Ω S T / (S - T))
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      (continuousOn_const (c := (2 * Real.pi * Complex.I)⁻¹)).smul hcont_raw
    refine hsm.congr fun T hT ↦ ?_
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hlim T hT).1,
      cauchyCircleIntegral_apply]
  obtain ⟨C_osc, hC_osc_nn, hC_osc⟩ :=
    exists_bound_diff_circleIntegral_sdiff_cornerNbhd_piecewise hm hX hX_inj hmeas_bd
      hr₀_pos hβ_top_nn hβ_top_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd hω₁₀_int
      hω₁'₀_pos hω₁'₀_mono hω₁'₀_bdd hω₁'₀_int
      (cornerModulus_eq_of_le (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
      (cornerModulus_eq_of_gt (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀)) hbdry hdiff_bd_zd
  simp only [zeroDiag_div_sub] at hC_osc
  refine ⟨hball_ci, hlim, hcont, C_osc, hC_osc_nn, fun r hr_pos hr_lt T hT T₀ hT₀ hε ↦ ?_⟩
  have hT_sdiff : T ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    ⟨hT.1, (mathcalR_pos_iff hm T).mp (lt_of_lt_of_le hr_pos (lt_mathcalR_of_mem_sdiff_cornerNbhd
      hm hT).le)⟩
  have hT₀_sdiff : T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
    ⟨hT₀.1, (mathcalR_pos_iff hm T₀).mp (lt_of_lt_of_le hr_pos (lt_mathcalR_of_mem_sdiff_cornerNbhd
      hm hT₀).le)⟩
  rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hlim T hT_sdiff).1,
    cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hlim T₀ hT₀_sdiff).1,
    cauchyCircleIntegral_apply, cauchyCircleIntegral_apply, ← smul_sub, norm_smul, norm_inv,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hosc := hC_osc r hr_pos hr_lt T hT T₀ hT₀ hε
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hω'eq : ω₁'₀ (r / 2) = ω₁' (r / 2) := ite_eq_left hr2_pos
  have hωeq : ω₁₀ (r / 2) = ω₁ (r / 2) := ite_eq_left hr2_pos
  have heps_nn : 0 ≤ ‖T - T₀‖ := norm_nonneg _
  have heps_le2 : ‖T - T₀‖ ≤ 2 := by
    linarith [norm_sub_le T T₀, mem_sphere_zero_iff_norm.mp hT.1, mem_sphere_zero_iff_norm.mp hT₀.1]
  have hi_sum1 : ∫ η in (0 : ℝ)..‖T - T₀‖, ω₁'₀ η / η = ∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
      rw [uIoc_of_le heps_nn] at hη; simp [ω₁'₀, hη.1])
  have hi_sum2 : ∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁₀ η + ω₁'₀ η) / η =
      ∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
      rw [uIoc_of_le heps_nn] at hη; simp [ω₁₀, ω₁'₀, hη.1])
  have hi_sq1 : ∫ η in ‖T - T₀‖..2, ω₁'₀ η / η ^ 2 = ∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2 := by
    rcases eq_or_lt_of_le heps_nn with h0 | hpos
    · rw [← h0]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le zero_le_two] at hη; simp [ω₁'₀, hη.1])
    · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le heps_le2] at hη; simp [ω₁'₀, hpos.trans hη.1])
  have hi_sq2 : ∫ η in ‖T - T₀‖..2, (ω₁₀ η + ω₁'₀ η) / η ^ 2 =
      ∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2 := by
    rcases eq_or_lt_of_le heps_nn with h0 | hpos
    · rw [← h0]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le zero_le_two] at hη; simp [ω₁₀, ω₁'₀, hη.1])
    · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le heps_le2] at hη; simp [ω₁₀, ω₁'₀, hpos.trans hη.1])
  rw [hω'eq, hωeq, hi_sum1, hi_sum2, hi_sq1, hi_sq2] at hosc
  calc (2 * Real.pi)⁻¹ *
        ‖(∮ S in C(0, 1), Ω S T / (S - T)) - ∮ S in C(0, 1), Ω S T₀ / (S - T₀)‖
      ≤ (2 * Real.pi)⁻¹ * ((C_osc / r ^ β_top) * _) :=
        mul_le_mul_of_nonneg_left hosc (by positivity)
    _ = ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * _ := by ring

end Helpers

/-! ### Section 2: Singular-Integral Consequences for `Ω₁` and `Ω₂` -/

section SingularIntegralConclusions

/-- **Lemma 10 singular-integral consequences for `kernelOmega1`**: interior and boundary circle
integrability, boundary limit along `𝓝[ball 0 1] Z₀`, continuity on `sphere 0 1 \ cornerSet X`,
quantitative excised oscillation bound on `sphere 0 1 \ cornerNbhd`, and near-corner growth
`(mathcalR X Z) ^ (-γ j)` on `closedDiskAt (ball 0 1) (r₀ / 4) (X j)`. -/
theorem lemma10_singularIntegral_kernelOmega1 {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₁ c₂ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_sub : IsSubadditiveOnPos ω₁') (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (hω₁'_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁' η / η ≤ C_d * ω₁' ε)
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    {φ : ℂ → ℝ} (hφ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ) :
    let γ := lemma10Gamma β α
    let β_top := lemma10BetaTop hm β α
    let β₀ := lemma10BetaZero hm β
    let ψ := pullbackDensity φ σ
    IsInClassK X γ ψ ∧
      (∀ Z ∈ ball (0 : ℂ) 1,
        CircleIntegrable (fun S ↦ kernelOmega1 ψ σ σ'Γ S Z / (S - Z)) 0 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        CircleIntegrable (fun S ↦ kernelOmega1 ψ σ σ'Γ S Z₀ / (S - Z₀)) 0 1 ∧
        HasCauchyPV (fun S ↦ kernelOmega1 ψ σ σ'Γ S Z₀) Z₀
          (∮ S in C(0, 1), kernelOmega1 ψ σ σ'Γ S Z₀ / (S - Z₀)) ∧
        Tendsto (cauchyCircleIntegral (kernelOmega1 ψ σ σ'Γ)) (𝓝[ball (0 : ℂ) 1] Z₀)
          (𝓝 (cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ) Z₀))) ∧
      ContinuousOn (cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ)) (sphere (0 : ℂ) 1 \ cornerSet X) ∧
      (∃ C_osc ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ‖T - T₀‖ ≤ r / 8 →
        ‖cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ) T -
            cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ) T₀‖ ≤
          ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * max
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
              (1 / ω₁' (r / 2)) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
                (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
              (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2)))) ∧
      (∃ C_corner ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j),
        ‖cauchyCircleIntegral (kernelOmega1 ψ σ σ'Γ) Z‖ ≤ C_corner / (mathcalR X Z) ^ (γ j)) := by
  intro γ β_top β₀ ψ
  obtain ⟨hγ_pos, hγ'_nn, _, hγγ'_lt, _, hβ_top_pos, hβ_top_lt, hβ₀_nn, _, _, _⟩ :=
    lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨hψ_K, ⟨C_glob, hC_glob_nn, h_glob_pt, h_glob_diff⟩,
      ⟨C_loc, _, h_loc_pt, h_loc_diff⟩⟩ :=
    lemma10_kernelOmega1_bounds hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁'_pos
      hω₁'_mono hω₁'_sub h_mod_near h_mod_far hα_pos hα_lt hφ
  obtain ⟨_, hψ_cont, _⟩ := (isInClassK_iff X γ ψ).mp hψ_K
  have hmeas : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ kernelOmega1 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := fun Z _ ↦
    aestronglyMeasurable_kernelOmega1 hψ_cont hσ_cont hσ'Γ_cont Z
  obtain ⟨hball_ci, hlim, hcont, hosc⟩ := tendsto_zeroDiag_pieces_to_omega hm hX hX_inj hmeas
    hr₀_pos hβ_top_pos.le hβ_top_lt hβ₀_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono
    hω₁'_bdd hω₁'_int hC_glob_nn h_glob_pt h_glob_diff
  have hmeas_ball : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ kernelOmega1 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := fun Z _ ↦
    aestronglyMeasurable_kernelOmega1 hψ_cont hσ_cont hσ'Γ_cont Z
  have h_loc_diff' : ∀ j : Fin m, ∀ Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) r₀ (X j) \ {X j},
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X Z₀ / 2) Z₀,
      2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
        ‖kernelOmega1 ψ σ σ'Γ S Z - kernelOmega1 ψ σ σ'Γ S Z₀‖ ≤
          C_loc * (1 / (mathcalR X Z₀) ^ (γ j)) * (‖Z - Z₀‖ / ‖S - Z₀‖) := h_loc_diff
  obtain ⟨C_corner, hCc_nn, hCc⟩ := near_corner_bound_of_local_and_global hm hX hX_inj hmeas_ball
    hr₀_pos hr₀_lt hβ_top_pos.le hβ_top_lt hγ_pos hγ'_nn hγγ'_lt hω₁_pos hω₁'_pos hω₁'_mono
    hω₁'_int hω₁'_dini h_glob_pt h_loc_pt h_loc_diff'
  refine ⟨hψ_K, hball_ci, hlim, hcont, hosc, C_corner, hCc_nn, fun j Z hZ ↦ (hCc j Z hZ).2⟩

/-- **Lemma 10 singular-integral consequences for `kernelOmega2`**: interior and boundary circle
integrability, boundary limit along `𝓝[ball 0 1] Z₀`, continuity on `sphere 0 1 \ cornerSet X`,
quantitative excised oscillation bound on `sphere 0 1 \ cornerNbhd`, and near-corner growth
`(mathcalR X Z) ^ (-γ j)` on `closedDiskAt (ball 0 1) (r₀ / 4) (X j)`, derived from the
cancellation-kernel decomposition into `cauchyUnitCircleK` and `kernelOmega2Reg`. -/
theorem lemma10_singularIntegral_kernelOmega2 {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₁ c₂ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_sub : IsSubadditiveOnPos ω₁') (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (hω₁'_dini : ∃ C_d > 0, ∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, ω₁' η / η ≤ C_d * ω₁' ε)
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    {φ : ℂ → ℝ} (hφ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ) :
    let γ := lemma10Gamma β α
    let β_top := lemma10BetaTop hm β α
    let β₀ := lemma10BetaZero hm β
    let ψ := pullbackDensity φ σ
    (∀ Z ∈ ball (0 : ℂ) 1,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z / (S - Z)) 0 1) ∧
      (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) 0 1 ∧
        HasCauchyPV (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z₀) Z₀
          (∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) ∧
        Tendsto (cauchyCircleIntegral (kernelOmega2 ψ σ σ'Γ)) (𝓝[ball (0 : ℂ) 1] Z₀)
          (𝓝 (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀))) ∧
      ContinuousOn (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ)) (sphere (0 : ℂ) 1 \ cornerSet X) ∧
      (∃ C_osc ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
        ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
        ‖T - T₀‖ ≤ r / 8 →
        ‖cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) T -
            cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) T₀‖ ≤
          ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * max
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
              (1 / ω₁' (r / 2)) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
            (‖T - T₀‖ / r ^ (1 + β₀) +
              (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
                (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
              (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
                ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                  ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2)))) ∧
      (∃ C_corner ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j),
        ‖cauchyCircleIntegral (kernelOmega2 ψ σ σ'Γ) Z‖ ≤ C_corner / (mathcalR X Z) ^ (γ j)) := by
  intro γ β_top β₀ ψ
  have hψ_K := (lemma10_kernelOmega1_bounds hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv
    hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub
    hω₁'_pos hω₁'_mono hω₁'_sub h_mod_near h_mod_far hα_pos hα_lt hφ).1
  obtain ⟨hγ_pos, hγ'_nn, _, hγγ'_lt, hγ_lt, hβ_top_pos, hβ_top_lt, hβ₀_nn, _, _, _⟩ :=
    lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨_, hψ_cont, c_ψ, hc_ψ_nn, hψ_bd⟩ := (isInClassK_iff X γ ψ).mp hψ_K
  obtain ⟨⟨C_bdry, hC_bdry_nn, h_bdry_pt, h_bdry_diff⟩,
      ⟨C_reg_glob, hC_rg_nn, h_reg_glob_pt, h_reg_glob_diff⟩,
      ⟨C_reg_loc, _, h_reg_loc_pt, h_reg_loc_diff⟩⟩ :=
    lemma10_kernelOmega2_and_reg_bounds hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁'_pos
      hω₁'_mono hω₁'_sub h_mod_near h_mod_far hα_pos hα_lt hφ
  have hmeas_bd : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ kernelOmega2 ψ σ σ'Γ (circleMap 0 1 θ) Z) volume := fun Z _ ↦
    aestronglyMeasurable_kernelOmega2 hψ_cont hσ_cont hσ'Γ_cont Z
  have hmeas_reg : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z) volume :=
    fun Z _ ↦ aestronglyMeasurable_kernelOmega2Reg hψ_cont hσ_cont hσ'Γ_cont Z
  have hmeas_reg_ball : ∀ Z ∈ ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ ↦ kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z) volume :=
    fun Z _ ↦ aestronglyMeasurable_kernelOmega2Reg hψ_cont hσ_cont hσ'Γ_cont Z
  obtain ⟨hreg_ball_ci, hreg_lim, _, _⟩ := tendsto_zeroDiag_pieces_to_omega hm hX hX_inj hmeas_reg
    hr₀_pos hβ_top_pos.le hβ_top_lt hβ₀_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono
    hω₁'_bdd hω₁'_int hC_rg_nn h_reg_glob_pt h_reg_glob_diff
  obtain ⟨C_reg_corner, hCr_nn, hCr⟩ := near_corner_bound_of_local_and_global hm hX hX_inj
    hmeas_reg_ball hr₀_pos hr₀_lt hβ_top_pos.le hβ_top_lt hγ_pos hγ'_nn hγγ'_lt hω₁_pos hω₁'_pos
    hω₁'_mono hω₁'_int hω₁'_dini h_reg_glob_pt h_reg_loc_pt h_reg_loc_diff
  -- Cancellation factor `ψ_cancel`
  let ψ_c : ℂ → ℂ := fun S ↦ ((ψ S : ℂ) / (4 * Complex.I)) * (starRingEnd ℂ (σ'Γ S) / σ'Γ S)
  have hψc_cont : ContinuousOn ψ_c (sphere (0 : ℂ) 1 \ cornerSet X) := by
    have h1 : ContinuousOn (fun S : ℂ ↦ (ψ S : ℂ) / (4 * Complex.I))
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      (Complex.continuous_ofReal.comp_continuousOn hψ_cont).div_const _
    have h2 : ContinuousOn (fun S : ℂ ↦ starRingEnd ℂ (σ'Γ S) / σ'Γ S)
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      (Complex.continuous_conj.comp_continuousOn hσ'Γ_cont).div hσ'Γ_cont hσ'Γ_ne
    exact h1.mul h2
  have hψc_meas : AEStronglyMeasurable (fun θ ↦ ψ_c (circleMap 0 1 θ)) volume := by
    let U : Set ℝ := circleMap 0 1 ⁻¹' (cornerSet X)ᶜ
    have hU_open : IsOpen U :=
      ((Set.finite_range X).isClosed.isOpen_compl).preimage (continuous_circleMap 0 1)
    have hU_ae : ∀ᵐ θ ∂volume, θ ∈ U :=
      ((Set.finite_range X).countable.preimage_circleMap 0 one_ne_zero).ae_notMem volume
    have hfU : ContinuousOn (fun θ ↦ ψ_c (circleMap 0 1 θ)) U :=
      hψc_cont.comp (continuous_circleMap 0 1).continuousOn
        fun θ hθ ↦ ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    have hvol : (volume : Measure ℝ).restrict U = volume :=
      (Measure.restrict_congr_set (ae_eq_univ.mpr hU_ae)).trans Measure.restrict_univ
    exact hvol ▸ hfU.aestronglyMeasurable hU_open.measurableSet
  have hψc_norm_le : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ‖ψ_c S‖ ≤ |ψ S| / 4 := fun S hS ↦ by
    have hne : σ'Γ S ≠ 0 := hσ'Γ_ne S hS
    dsimp only [ψ_c]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne),
      mul_one]
  have hψc_corner_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖ψ_c S‖ ≤ (c_ψ / 4) * ∏ k, ‖S - X k‖ ^ (-(γ k)) := fun S hS ↦
    (hψc_norm_le S hS).trans
      ((div_le_div_of_nonneg_right (hψ_bd S hS) (by norm_num)).trans_eq (by ring))
  have hK_corner := exists_bound_circleIntegral_mul_cauchyUnitCircleK_near_corner hm hX hr₀_pos
    hr₀_lt hγ_pos hγ_lt hψc_meas hψc_corner_bd
  have hmeas_bd_sphere : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ zeroDiag (kernelOmega2 ψ σ σ'Γ) (circleMap 0 1 θ) T) volume :=
    fun T hT ↦ aestronglyMeasurable_zeroDiag_circleMap
      (hmeas_bd T ⟨sphere_subset_closedBall hT.1, hT.2⟩)
  -- `K`-part decomposition on `ball 0 1` and on `sphere 0 1 \ cornerSet X`
  have hball_eq_ae : ∀ Z ∈ ball (0 : ℂ) 1, ∀ᵐ θ ∂volume,
      kernelOmega2 ψ σ σ'Γ (circleMap 0 1 θ) Z / (circleMap 0 1 θ - Z) =
        ψ_c (circleMap 0 1 θ) * cauchyUnitCircleK (circleMap 0 1 θ) Z +
        kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z / (circleMap 0 1 θ - Z) := by
    intro Z hZ
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hSZ : S ≠ Z :=
      ne_of_mem_of_not_mem hS_sph (Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ)
    have hhd : conformalQuot σ S Z ≠ 0 := by
      rw [conformalQuot_apply]
      exact div_ne_zero (sub_ne_zero.mpr (hσ_inj.ne (sphere_subset_closedBall hS_sph)
        (ball_subset_closedBall hZ) hSZ)) (sub_ne_zero.mpr hSZ)
    exact kernelOmega2_div_sub_eq_cauchyUnitCircleK_add_reg ψ hS_sph hSZ
      (hσ'Γ_ne S ⟨hS_sph, hθ⟩) hhd
  have hZ₀_eq_ae : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ᵐ θ ∂volume,
      kernelOmega2 ψ σ σ'Γ (circleMap 0 1 θ) Z₀ / (circleMap 0 1 θ - Z₀) =
        ψ_c (circleMap 0 1 θ) * cauchyUnitCircleK (circleMap 0 1 θ) Z₀ +
        kernelOmega2Reg ψ σ σ'Γ (circleMap 0 1 θ) Z₀ / (circleMap 0 1 θ - Z₀) := by
    intro Z₀ hZ₀
    filter_upwards [ae_circleMap_notMem_cornerSet X,
      ae_circleMap_notMem_finite (Set.finite_singleton Z₀)] with θ hθ hne
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hSZ₀ : S ≠ Z₀ := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
    have hhd : conformalQuot σ S Z₀ ≠ 0 := by
      rw [conformalQuot_apply]
      exact div_ne_zero (sub_ne_zero.mpr (hσ_inj.ne (sphere_subset_closedBall hS_sph)
        (sphere_subset_closedBall hZ₀.1) hSZ₀)) (sub_ne_zero.mpr hSZ₀)
    exact kernelOmega2_div_sub_eq_cauchyUnitCircleK_add_reg ψ hS_sph hSZ₀
      (hσ'Γ_ne S ⟨hS_sph, hθ⟩) hhd
  -- Prove `ψ_c` satisfies `‖ψ_c S‖ ≤ c / (mathcalR X S) ^ β_top` for the `K` limit lemma
  let k₀ : Fin m := ⟨0, hm⟩
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
  have hR₀_pos : 0 < mathcalR0 X := mathcalR0_pos hX_inj
  have hM_sep_pos : 0 < M_sep := Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (le_max_right _ _)
  let C_top_ψ : ℝ := (c_ψ / 4) * 2 ^ β_top * M_sep
  have hψc_top_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖ψ_c S‖ ≤ C_top_ψ / (mathcalR X S) ^ β_top := by
    intro S hS
    have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).mpr hS.2
    have hRS_le2 : mathcalR X S ≤ 2 := by
      linarith [mathcalR_le_norm_sub X S k₀, mem_sphere_zero_iff_norm.mp hS.1,
        mem_sphere_zero_iff_norm.mp (hX k₀), norm_sub_le S (X k₀)]
    obtain ⟨j, hj⟩ : ∃ j : Fin m, mathcalR X S = ‖S - X j‖ := by
      by_contra hnot; push Not at hnot
      exact lt_irrefl _ (lt_mathcalR_of_mem_sdiff_cornerNbhd hm ⟨Set.mem_singleton S, fun hmem ↦ by
        obtain ⟨k, hk⟩ := mem_cornerNbhd_iff.mp hmem
        exact hnot k (le_antisymm (mathcalR_le_norm_sub X S k) (mem_closedDiskAt_iff.mp hk).2)⟩)
    have hγ_le_top : ∀ k, γ k ≤ β_top := fun k ↦ by
      dsimp only [β_top]
      calc γ k ≤ γ k + lemma10GammaPrime β k := le_add_of_nonneg_right (hγ'_nn k)
        _ ≤ lemma10BetaTop hm β α := by
            rw [lemma10BetaTop_def]
            exact Finset.le_sup' (fun l ↦ lemma10Gamma β α l + lemma10GammaPrime β l)
              (Finset.mem_univ k)
    have hother : ∏ l ∈ Finset.univ.erase j, ‖S - X l‖ ^ (-(γ l)) ≤ M_sep := by
      refine (prod_le_prod_nn' (Finset.univ.erase j)
          (fun l _ ↦ Real.rpow_nonneg (norm_nonneg (S - X l)) (-(γ l)))
          (g := fun l ↦ max ((mathcalR0 X / 2) ^ (-(γ l))) 1) fun l hl ↦ ?_).trans ?_
      · have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hdist := mathcalR0_le_dist X hlj.symm
        have htri : ‖X j - X l‖ ≤ ‖S - X j‖ + ‖S - X l‖ := by
          rw [show X j - X l = (S - X l) - (S - X j) by ring, add_comm]; exact norm_sub_le _ _
        have hle : mathcalR X S ≤ ‖S - X l‖ := mathcalR_le_norm_sub X S l
        exact (Real.rpow_le_rpow_of_nonpos (half_pos hR₀_pos) (by linarith)
          (neg_nonpos.mpr (hγ_pos l).le)).trans (le_max_left _ _)
      · dsimp only [M_sep]
        rw [← Finset.prod_erase_mul Finset.univ
          (fun l ↦ max ((mathcalR0 X / 2) ^ (-(γ l))) 1) (Finset.mem_univ j)]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
    have hj_pow : ‖S - X j‖ ^ (-(γ j)) ≤ 2 ^ β_top / (mathcalR X S) ^ β_top := by
      have hRS_ge : 0 < ‖S - X j‖ := hj ▸ hRS_pos
      have hpow_le : (mathcalR X S) ^ β_top ≤ 2 ^ β_top * ‖S - X j‖ ^ (γ j) := by
        rw [hj]
        calc ‖S - X j‖ ^ β_top
            = 2 ^ β_top * (‖S - X j‖ / 2) ^ β_top := by
              rw [Real.div_rpow hRS_ge.le zero_le_two]
              field_simp [(Real.rpow_pos_of_pos two_pos β_top).ne']
          _ ≤ 2 ^ β_top * (‖S - X j‖ / 2) ^ (γ j) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge (div_pos hRS_ge two_pos)
                  (by rw [← hj]; linarith) (hγ_le_top j)) (Real.rpow_nonneg zero_le_two _)
          _ ≤ 2 ^ β_top * ‖S - X j‖ ^ (γ j) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
              exact Real.rpow_le_rpow (by positivity) (by linarith [hRS_ge]) (hγ_pos j).le
      rw [Real.rpow_neg hRS_ge.le, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hRS_ge _) (Real.rpow_pos_of_pos hRS_pos _), one_mul]
      linarith
    have hprod_le : ∏ l : Fin m, ‖S - X l‖ ^ (-(γ l)) ≤
        (2 ^ β_top * M_sep) / (mathcalR X S) ^ β_top := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ‖S - X l‖ ^ (-(γ l))) (Finset.mem_univ j)]
      calc ‖S - X j‖ ^ (-(γ j)) * ∏ l ∈ Finset.univ.erase j, ‖S - X l‖ ^ (-(γ l))
          ≤ (2 ^ β_top / (mathcalR X S) ^ β_top) * M_sep :=
            mul_le_mul hj_pow hother
              (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (2 ^ β_top * M_sep) / (mathcalR X S) ^ β_top := by ring
    exact (hψc_corner_bd S hS).trans ((mul_le_mul_of_nonneg_left hprod_le
      (div_nonneg hc_ψ_nn (by norm_num))).trans_eq (by dsimp only [C_top_ψ]; ring))
  have hψc_cont_within : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ContinuousWithinAt ψ_c (sphere (0 : ℂ) 1 \ cornerSet X) Z₀ := fun Z₀ hZ₀ ↦
    hψc_cont Z₀ hZ₀
  have hK_lim : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      (∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ ψ_c S * cauchyUnitCircleK S Z) 0 1) ∧
      CircleIntegrable (fun S ↦ ψ_c S * cauchyUnitCircleK S Z₀) 0 1 ∧
      Tendsto (fun Z ↦ ∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z)
        (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z₀)) := by
    intro Z₀ hZ₀
    obtain ⟨h1, h2, _, h4⟩ := tendsto_circleIntegral_mul_cauchyUnitCircleK hm hX hψc_meas
      hβ_top_pos.le hβ_top_lt hψc_top_bd hZ₀ (hψc_cont_within Z₀ hZ₀)
    exact ⟨h1, h2, h4⟩
  have hball_ci : ∀ Z ∈ ball (0 : ℂ) 1,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z / (S - Z)) 0 1 := by
    intro Z hZ
    obtain ⟨Z₀, hZ₀⟩ := sphere_sdiff_cornerSet_nonempty X
    have hK_ci := (hK_lim Z₀ hZ₀).1 Z hZ
    have hreg_ci := hreg_ball_ci Z hZ
    exact (hK_ci.fun_add hreg_ci).congr_ae (ae_restrict_of_ae
      ((hball_eq_ae Z hZ).mono fun _ h ↦ h.symm))
  have hZ₀_ci : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) 0 1 := by
    intro Z₀ hZ₀
    have hK_ci := (hK_lim Z₀ hZ₀).2.1
    have hreg_ci := (hreg_lim Z₀ hZ₀).1
    exact (hK_ci.fun_add hreg_ci).congr_ae (ae_restrict_of_ae
      ((hZ₀_eq_ae Z₀ hZ₀).mono fun _ h ↦ h.symm))
  have hlim : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      CircleIntegrable (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) 0 1 ∧
      HasCauchyPV (fun S ↦ kernelOmega2 ψ σ σ'Γ S Z₀) Z₀
        (∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) ∧
      Tendsto (cauchyCircleIntegral (kernelOmega2 ψ σ σ'Γ)) (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀)) := by
    intro Z₀ hZ₀
    have hci := hZ₀_ci Z₀ hZ₀
    have hpv := hasCauchyPV_of_circleIntegrable hci
    have hK_ci_ball : ∀ Z ∈ ball (0 : ℂ) 1,
        CircleIntegrable (fun S ↦ ψ_c S * cauchyUnitCircleK S Z) 0 1 := (hK_lim Z₀ hZ₀).1
    have hK_ci_Z₀ : CircleIntegrable (fun S ↦ ψ_c S * cauchyUnitCircleK S Z₀) 0 1 :=
      (hK_lim Z₀ hZ₀).2.1
    have hten_K := (hK_lim Z₀ hZ₀).2.2
    have hreg_ci_Z₀ : CircleIntegrable (fun S ↦ kernelOmega2Reg ψ σ σ'Γ S Z₀ / (S - Z₀)) 0 1 :=
      (hreg_lim Z₀ hZ₀).1
    have hten_reg := (hreg_lim Z₀ hZ₀).2.2
    have h_ball_eq : ∀ Z ∈ ball (0 : ℂ) 1,
        cauchyCircleIntegral (kernelOmega2 ψ σ σ'Γ) Z =
          (2 * Real.pi * Complex.I)⁻¹ •
            (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z) +
          cauchyCircleIntegral (kernelOmega2Reg ψ σ σ'Γ) Z := by
      intro Z hZ
      have hcongr : (∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S Z / (S - Z)) =
          (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z) +
          (∮ S in C(0, 1), kernelOmega2Reg ψ σ σ'Γ S Z / (S - Z)) := by
        rw [← circleIntegral.integral_add (hK_ci_ball Z hZ) (hreg_ball_ci Z hZ)]
        exact intervalIntegral.integral_congr_ae
          ((hball_eq_ae Z hZ).mono fun θ hθ _ ↦ by
            simpa only [deriv_circleMap, smul_eq_mul] using congrArg
              ((circleMap 0 1 θ * Complex.I) * ·) hθ)
      rw [cauchyCircleIntegral_apply, hcongr, smul_add, ← cauchyCircleIntegral_apply]
    have h_Z₀_eq : cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀ =
        (2 * Real.pi * Complex.I)⁻¹ •
          (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z₀) +
        cauchyBoundaryPV (kernelOmega2Reg ψ σ σ'Γ) Z₀ := by
      rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable hci,
        cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable hreg_ci_Z₀]
      have hcongr : (∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S Z₀ / (S - Z₀)) =
          (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z₀) +
          (∮ S in C(0, 1), kernelOmega2Reg ψ σ σ'Γ S Z₀ / (S - Z₀)) := by
        rw [← circleIntegral.integral_add hK_ci_Z₀ hreg_ci_Z₀]
        exact intervalIntegral.integral_congr_ae
          ((hZ₀_eq_ae Z₀ hZ₀).mono fun θ hθ _ ↦ by
            simpa only [deriv_circleMap, smul_eq_mul] using congrArg
              ((circleMap 0 1 θ * Complex.I) * ·) hθ)
      rw [cauchyCircleIntegral_apply, hcongr, smul_add, ← cauchyCircleIntegral_apply]
    have hten_tot : Tendsto (cauchyCircleIntegral (kernelOmega2 ψ σ σ'Γ))
        (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀)) := by
      rw [h_Z₀_eq]
      refine ((tendsto_const_nhds.smul hten_K).add hten_reg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Z hZ
      exact (h_ball_eq Z hZ).symm
    exact ⟨hci, hpv, hten_tot⟩
  -- Boundary continuity and oscillation from boundary `Ω₂` bounds + Lemma 2
  let ω₁₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁ η else 0
  let ω₁'₀ : ℝ → ℝ := fun η ↦ if 0 < η then ω₁' η else 0
  have hω₁₀_pos : ∀ η > 0, 0 < ω₁₀ η := fun η hη ↦ by simp [ω₁₀, hη, hω₁_pos η hη]
  have hω₁₀_mono : MonotoneOn ω₁₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁₀, hx.out, hy.out, hω₁_mono hx hy hxy]
  have hω₁₀_bdd : BddAbove (ω₁₀ '' Ioi 0) := by
    obtain ⟨M, hM⟩ := hω₁_bdd
    exact ⟨M, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁₀, hη.out, hM ⟨η, hη, rfl⟩]⟩
  have hω₁₀_int : IntervalIntegrable (fun η ↦ ω₁₀ η / η) volume 0 2 :=
    hω₁_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [ω₁₀, hη.1]
  have hω₁'₀_pos : ∀ η > 0, 0 < ω₁'₀ η := fun η hη ↦ by simp [ω₁'₀, hη, hω₁'_pos η hη]
  have hω₁'₀_mono : MonotoneOn ω₁'₀ (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [ω₁'₀, hx.out, hy.out, hω₁'_mono hx hy hxy]
  have hω₁'₀_bdd : BddAbove (ω₁'₀ '' Ioi 0) := by
    obtain ⟨M, hM⟩ := hω₁'_bdd
    exact ⟨M, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [ω₁'₀, hη.out, hM ⟨η, hη, rfl⟩]⟩
  have hω₁'₀_int : IntervalIntegrable (fun η ↦ ω₁'₀ η / η) volume 0 2 :=
    hω₁'_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [ω₁'₀, hη.1]
  have hbdry_zd := zeroDiag_bdry_of_bdry hm h_bdry_pt
  have hdiff_bdry_zd := zeroDiag_bdry_diff_of_diff hm h_bdry_diff
  have hcont_raw := continuousOn_circleIntegral_sdiff_cornerSet_piecewise hm hX hX_inj
    hmeas_bd_sphere hr₀_pos hβ_top_pos.le hβ_top_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd
    hω₁₀_int hω₁'₀_pos hω₁'₀_mono hω₁'₀_bdd hω₁'₀_int
    (cornerModulus_eq_of_le (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
    (cornerModulus_eq_of_gt (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀)) hbdry_zd hdiff_bdry_zd
  simp only [zeroDiag_div_sub] at hcont_raw
  have hcont : ContinuousOn (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ))
      (sphere (0 : ℂ) 1 \ cornerSet X) := by
    have hsm : ContinuousOn
        (fun T ↦ (2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S T / (S - T))
        (sphere (0 : ℂ) 1 \ cornerSet X) :=
      (continuousOn_const (c := (2 * Real.pi * Complex.I)⁻¹)).smul hcont_raw
    refine hsm.congr fun T hT ↦ ?_
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hZ₀_ci T hT),
      cauchyCircleIntegral_apply]
  obtain ⟨C_osc, hC_osc_nn, hC_osc⟩ :=
    exists_bound_diff_circleIntegral_sdiff_cornerNbhd_piecewise hm hX hX_inj hmeas_bd_sphere
      hr₀_pos hβ_top_pos.le hβ_top_lt hβ₀_nn hω₁₀_pos hω₁₀_mono hω₁₀_bdd hω₁₀_int
      hω₁'₀_pos hω₁'₀_mono hω₁'₀_bdd hω₁'₀_int
      (cornerModulus_eq_of_le (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
      (cornerModulus_eq_of_gt (X := X) (r₀ := r₀) (ω₁ := ω₁₀) (ω₁' := ω₁'₀))
      hbdry_zd hdiff_bdry_zd
  simp only [zeroDiag_div_sub] at hC_osc
  have hosc : ∃ C_osc ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ‖T - T₀‖ ≤ r / 8 →
      ‖cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) T -
          cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) T₀‖ ≤
        ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * max
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
            (1 / ω₁' (r / 2)) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
              (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
            (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2))) := by
    refine ⟨C_osc, hC_osc_nn, fun r hr_pos hr_lt T hT T₀ hT₀ hε ↦ ?_⟩
    have hT_sdiff : T ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨hT.1, (mathcalR_pos_iff hm T).mp (lt_of_lt_of_le hr_pos (lt_mathcalR_of_mem_sdiff_cornerNbhd
        hm hT).le)⟩
    have hT₀_sdiff : T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨hT₀.1, (mathcalR_pos_iff hm T₀).mp (lt_of_lt_of_le hr_pos
        (lt_mathcalR_of_mem_sdiff_cornerNbhd hm hT₀).le)⟩
    rw [cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hZ₀_ci T hT_sdiff),
      cauchyBoundaryPV_eq_cauchyCircleIntegral_of_circleIntegrable (hZ₀_ci T₀ hT₀_sdiff),
      cauchyCircleIntegral_apply, cauchyCircleIntegral_apply, ← smul_sub, norm_smul, norm_inv,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hC := hC_osc r hr_pos hr_lt T hT T₀ hT₀ hε
    have hr2_pos : 0 < r / 2 := half_pos hr_pos
    have hω'eq : ω₁'₀ (r / 2) = ω₁' (r / 2) := ite_eq_left hr2_pos
    have hωeq : ω₁₀ (r / 2) = ω₁ (r / 2) := ite_eq_left hr2_pos
    have heps_nn : 0 ≤ ‖T - T₀‖ := norm_nonneg _
    have heps_le2 : ‖T - T₀‖ ≤ 2 := by
      linarith [norm_sub_le T T₀, mem_sphere_zero_iff_norm.mp hT.1,
        mem_sphere_zero_iff_norm.mp hT₀.1]
    have hi_sum1 : ∫ η in (0 : ℝ)..‖T - T₀‖, ω₁'₀ η / η = ∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le heps_nn] at hη; simp [ω₁'₀, hη.1])
    have hi_sum2 : ∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁₀ η + ω₁'₀ η) / η =
        ∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le heps_nn] at hη; simp [ω₁₀, ω₁'₀, hη.1])
    have hi_sq1 : ∫ η in ‖T - T₀‖..2, ω₁'₀ η / η ^ 2 = ∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2 := by
      rcases eq_or_lt_of_le heps_nn with h0 | hpos
      · rw [← h0]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
          rw [uIoc_of_le zero_le_two] at hη; simp [ω₁'₀, hη.1])
      · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
          rw [uIoc_of_le heps_le2] at hη; simp [ω₁'₀, hpos.trans hη.1])
    have hi_sq2 : ∫ η in ‖T - T₀‖..2, (ω₁₀ η + ω₁'₀ η) / η ^ 2 =
        ∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2 := by
      rcases eq_or_lt_of_le heps_nn with h0 | hpos
      · rw [← h0]; exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
          rw [uIoc_of_le zero_le_two] at hη; simp [ω₁₀, ω₁'₀, hη.1])
      · exact intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
          rw [uIoc_of_le heps_le2] at hη; simp [ω₁₀, ω₁'₀, hpos.trans hη.1])
    rw [hω'eq, hωeq, hi_sum1, hi_sum2, hi_sq1, hi_sq2] at hC
    calc (2 * Real.pi)⁻¹ *
          ‖(∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S T / (S - T)) -
              ∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S T₀ / (S - T₀)‖
        ≤ (2 * Real.pi)⁻¹ * ((C_osc / r ^ β_top) * _) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = ((2 * Real.pi)⁻¹ * C_osc / r ^ β_top) * _ := by ring
  -- Near-corner bound for `Ω₂` from `K` + `Ω₂,reg`
  obtain ⟨_, C_K, hCK_nn, hCK⟩ := hK_corner
  let C_tot : ℝ := (2 * Real.pi)⁻¹ * C_K + C_reg_corner
  refine ⟨hball_ci, hlim, hcont, hosc, C_tot, by positivity, fun j Z hZ ↦ ?_⟩
  have hZ_r2 : Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j) :=
    ⟨hZ.1, hZ.2.trans (by linarith)⟩
  obtain ⟨Z₀, hZ₀⟩ := sphere_sdiff_cornerSet_nonempty X
  have hK_ci : CircleIntegrable (fun S ↦ ψ_c S * cauchyUnitCircleK S Z) 0 1 :=
    (hK_lim Z₀ hZ₀).1 Z hZ.1
  have hreg_ci : CircleIntegrable (fun S ↦ kernelOmega2Reg ψ σ σ'Γ S Z / (S - Z)) 0 1 :=
    hreg_ball_ci Z hZ.1
  have hsplit_int : (∮ S in C(0, 1), kernelOmega2 ψ σ σ'Γ S Z / (S - Z)) =
      (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z) +
      (∮ S in C(0, 1), kernelOmega2Reg ψ σ σ'Γ S Z / (S - Z)) := by
    rw [← circleIntegral.integral_add hK_ci hreg_ci]
    exact intervalIntegral.integral_congr_ae ((hball_eq_ae Z hZ.1).mono fun θ hθ _ ↦ by
      simpa only [deriv_circleMap, smul_eq_mul] using congrArg
        ((circleMap 0 1 θ * Complex.I) * ·) hθ)
  have hK_bd := hCK j Z hZ_r2
  have hreg_bd := (hCr j Z hZ).2
  have hK_smul : ‖(2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z‖ ≤
      ((2 * Real.pi)⁻¹ * C_K) / (mathcalR X Z) ^ (γ j) := by
    rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left hK_bd (by positivity)).trans_eq (by ring)
  rw [cauchyCircleIntegral_apply, hsplit_int, smul_add, ← cauchyCircleIntegral_apply]
  calc ‖(2 * Real.pi * Complex.I)⁻¹ • (∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z) +
          cauchyCircleIntegral (kernelOmega2Reg ψ σ σ'Γ) Z‖
      ≤ ‖(2 * Real.pi * Complex.I)⁻¹ • ∮ S in C(0, 1), ψ_c S * cauchyUnitCircleK S Z‖ +
          ‖cauchyCircleIntegral (kernelOmega2Reg ψ σ σ'Γ) Z‖ := norm_add_le _ _
    _ ≤ ((2 * Real.pi)⁻¹ * C_K) / (mathcalR X Z) ^ (γ j) +
          C_reg_corner / (mathcalR X Z) ^ (γ j) := add_le_add hK_smul hreg_bd
    _ = C_tot / (mathcalR X Z) ^ (γ j) := by dsimp [C_tot]; ring

end SingularIntegralConclusions

end Papers.arxiv_2504_17351

