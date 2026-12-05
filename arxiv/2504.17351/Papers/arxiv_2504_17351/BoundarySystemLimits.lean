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

public import Papers.arxiv_2504_17351.KernelSingularIntegrals

/-!
# Boundary Limit Equations and Class `K{γ_j}` Operator Invariance

This module proves Lemma 11 and establishes invariance of the
corner-weighted class `IsInClassK X γ` under the boundary singular integral operators `Ω₁` and `Ω₂`
from S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous
biharmonic problem in domains with corner points" (`arXiv:2504.17351v1`), under standard Lean
axioms.

## Main declarations

* `biharmonicCauchyIntegral_isMonogenicOn_of_lemma10`: interior monogenicity of
  `biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ` under Lemma 10 conditions (a)–(c).
* `cauchyBoundaryPV_re_im_isInClassK`: reusable invariance transfer showing that any kernel
  satisfying the singular-integral boundary limit, continuity, and near-corner interior bound maps
  into `IsInClassK X γ` for both real and imaginary parts of `cauchyBoundaryPV Ω`.
* `cauchyBoundaryPV_kernelOmega1_isInClassK`, `cauchyBoundaryPV_kernelOmega2_isInClassK`: class
  `IsInClassK X (lemma10Gamma β α)` invariance for the singular integral operators `Ω₁` and `Ω₂`.
* `lemma11_boundary_limits_comp1_comp3`: Lemma 11 (`\label{FormsU13BikhIntKolCp}`,
  `\eqref{LimComp13BikhonGamCornP}`), establishing interior-to-boundary limits for `comp1` and
  `comp3` of `biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)` along `𝓝[ball 0 1] Z₀`.

## Source correspondence

Formalizes Lemma 11 (`\label{FormsU13BikhIntKolCp}`, `\eqref{LimComp13BikhonGamCornP}`–
`\eqref{Comp13BikhonGamCornP}`) and the class `\mathcal{K}\{\gamma_j\}` operator invariance
(`\eqref{ozin-kl-K}`, `main.tex:1788`) of `main.tex`
(`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Monogenicity Under Lemma 10 and Class `K{γ_j}` Operator Invariance -/

section ClassKInvariance

/-- Under the geometric and boundary-regularity hypotheses of Lemma 10,
`biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ` is monogenic on `ofPlane '' (σ '' ball 0 1)`. -/
theorem biharmonicCauchyIntegral_isMonogenicOn_of_lemma10 {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β α : Fin m → ℝ} {r₀ c₁ c₂ : ℝ}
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
    (hα_pos : ∀ j, 0 < α j) (hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1))
    {φ₁ φ₃ : ℂ → ℝ}
    (hφ₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₁)
    (hφ₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₃) :
    IsMonogenicOn (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ)
      (ofPlane '' (σ '' ball (0 : ℂ) 1)) := by
  have h1 := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ₁).2.2.2
  have h3 := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ₃).2.2.2
  have hγβ_lt : ∀ j, lemma10Gamma β α j - β j < 1 := by
    have hdiff := (lemma10_exponent_props hm hβ hα_pos hα_lt).2.2.2.2.2.2.2.2.2.2
    exact fun j ↦ by linarith [hdiff j]
  rw [← lemma10Gamma_def β α] at h1 h3
  exact biharmonicCauchyIntegral_isMonogenicOn hσ_cont hσ_diff hσ_inj
    (intervalIntegrable_biharmonicBoundaryDensity_of_isInClassK hm hX hX_inj hσ'Γ_cont
      h_deriv_bound hγβ_lt h1 h3)

private lemma nhdsWithin_ball_neBot_of_mem_sphere {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1) :
    (𝓝[ball (0 : ℂ) 1] Z₀).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
  exact sphere_subset_closedBall hZ₀

private lemma norm_cauchyBoundaryPV_le_near_corner {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ} {γ : Fin m → ℝ} {r₀ C_corner : ℝ}
    (hr₀_pos : 0 < r₀) (hlim : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      Tendsto (cauchyCircleIntegral Ω) (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (cauchyBoundaryPV Ω Z₀)))
    (hcorner : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j),
      ‖cauchyCircleIntegral Ω Z‖ ≤ C_corner / (mathcalR X Z) ^ (γ j))
    {j : Fin m} {Z₀ : ℂ} (hZ₀ : Z₀ ∈ closedDiskAt (sphere (0 : ℂ) 1) (r₀ / 8) (X j) \ cornerSet X) :
    ‖cauchyBoundaryPV Ω Z₀‖ ≤ C_corner / (mathcalR X Z₀) ^ (γ j) := by
  have : (𝓝[ball (0 : ℂ) 1] Z₀).NeBot := nhdsWithin_ball_neBot_of_mem_sphere hZ₀.1.1
  have hRZ₀_pos : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).mpr hZ₀.2
  have hlhs : Tendsto (fun Z ↦ ‖cauchyCircleIntegral Ω Z‖) (𝓝[ball (0 : ℂ) 1] Z₀)
      (𝓝 ‖cauchyBoundaryPV Ω Z₀‖) := (hlim Z₀ ⟨hZ₀.1.1, hZ₀.2⟩).norm
  have hcont_R : Continuous (mathcalR X) := Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε, hε, fun w hw ↦ by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (norm_sub_le_mathcalR X w z) (by simpa [dist_eq_norm] using hw)⟩
  have hrhs_cont : ContinuousAt (fun Z : ℂ ↦ C_corner / (mathcalR X Z) ^ (γ j)) Z₀ :=
    continuousAt_const.div
      (hcont_R.continuousAt.rpow continuousAt_const (Or.inl hRZ₀_pos.ne'))
      (Real.rpow_pos_of_pos hRZ₀_pos (γ j)).ne'
  have hrhs : Tendsto (fun Z ↦ C_corner / (mathcalR X Z) ^ (γ j)) (𝓝[ball (0 : ℂ) 1] Z₀)
      (𝓝 (C_corner / (mathcalR X Z₀) ^ (γ j))) :=
    hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ Z in 𝓝[ball (0 : ℂ) 1] Z₀,
      ‖cauchyCircleIntegral Ω Z‖ ≤ C_corner / (mathcalR X Z) ^ (γ j) := by
    have hball_mem : ball Z₀ (r₀ / 8) ∈ 𝓝 Z₀ := Metric.ball_mem_nhds Z₀ (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball_mem] with Z hZ_ball hZ_near
    have hZ_dist : ‖Z - X j‖ ≤ r₀ / 4 := by
      have htri := norm_add_le (Z - Z₀) (Z₀ - X j)
      rw [show (Z - Z₀) + (Z₀ - X j) = Z - X j by ring] at htri
      linarith [mem_ball_iff_norm.mp hZ_near, hZ₀.1.2]
    exact hcorner j Z ⟨hZ_ball, hZ_dist⟩
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- Any kernel `Ω` satisfying the boundary limit, boundary continuity on `sphere 0 1 \ cornerSet X`,
and near-corner bound `(mathcalR X Z) ^ (-γ j)` on `closedDiskAt (ball 0 1) (r₀ / 4) (X j)` maps
both `(cauchyBoundaryPV Ω ·).re` and `(cauchyBoundaryPV Ω ·).im` into `IsInClassK X γ`. -/
theorem cauchyBoundaryPV_re_im_isInClassK {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (_hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ} {γ : Fin m → ℝ} {r₀ C_corner : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    (hγ_pos : ∀ j, 0 < γ j) (hγ_lt : ∀ j, γ j < 1) (hCc_nn : 0 ≤ C_corner)
    (hlim : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      Tendsto (cauchyCircleIntegral Ω) (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (cauchyBoundaryPV Ω Z₀)))
    (hcont : ContinuousOn (cauchyBoundaryPV Ω) (sphere (0 : ℂ) 1 \ cornerSet X))
    (hcorner : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j),
      ‖cauchyCircleIntegral Ω Z‖ ≤ C_corner / (mathcalR X Z) ^ (γ j)) :
    IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV Ω Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV Ω Z₀).im) := by
  have hre_cont : ContinuousOn (fun Z₀ ↦ (cauchyBoundaryPV Ω Z₀).re)
      (sphere (0 : ℂ) 1 \ cornerSet X) := Complex.continuous_re.comp_continuousOn hcont
  have him_cont : ContinuousOn (fun Z₀ ↦ (cauchyBoundaryPV Ω Z₀).im)
      (sphere (0 : ℂ) 1 \ cornerSet X) := Complex.continuous_im.comp_continuousOn hcont
  let K_far : Set ℂ := sphere (0 : ℂ) 1 \ ⋃ j : Fin m, ball (X j) (r₀ / 8)
  have hK_sub : K_far ⊆ sphere (0 : ℂ) 1 \ cornerSet X := by
    intro Z hZ
    refine ⟨hZ.1, fun ⟨j, hj⟩ ↦ hZ.2 ?_⟩
    rw [mem_iUnion]; refine ⟨j, mem_ball_iff_norm.mpr ?_⟩
    rw [hj, sub_self, norm_zero]; positivity
  have hK_closed : IsClosed K_far :=
    isClosed_sphere.sdiff (isOpen_iUnion fun _ ↦ isOpen_ball)
  have hK_compact : IsCompact K_far :=
    isCompact_sphere (0 : ℂ) 1 |>.of_isClosed_subset hK_closed (fun _ h ↦ h.1)
  obtain ⟨M_far, hM_far⟩ := hK_compact.exists_bound_of_continuousOn (hcont.mono hK_sub)
  let C_base : ℝ := max (max M_far 0) C_corner
  have hC_base_nn : 0 ≤ C_base := le_max_of_le_right hCc_nn
  let C_tot : ℝ := C_base * ∏ k : Fin m, (2 : ℝ) ^ (γ k)
  have hC_tot_nn : 0 ≤ C_tot :=
    mul_nonneg hC_base_nn (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _)
  have hnorm_bd : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖cauchyBoundaryPV Ω Z₀‖ ≤ C_tot * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k)) := by
    intro Z₀ hZ₀
    have hk_one_le : ∀ k : Fin m, 1 ≤ (2 : ℝ) ^ (γ k) * ‖Z₀ - X k‖ ^ (-(γ k)) := fun k ↦ by
      have hk_pos : 0 < ‖Z₀ - X k‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ₀.2 ⟨k, h.symm⟩)
      have hk_le2 : ‖Z₀ - X k‖ ≤ 2 := by
        linarith [norm_sub_le Z₀ (X k), mem_sphere_zero_iff_norm.mp hZ₀.1,
          mem_sphere_zero_iff_norm.mp (hX k)]
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hk_pos _)]
      exact Real.rpow_le_rpow hk_pos.le hk_le2 (hγ_pos k).le
    by_cases hnear : ∃ j : Fin m, ‖Z₀ - X j‖ < r₀ / 8
    · obtain ⟨j, hj⟩ := hnear
      have hRZ₀_eq := mathcalR_eq_norm_sub_of_lt (show ‖Z₀ - X j‖ < mathcalR0 X / 2 by
        linarith [hr₀_lt])
      have hnorm_le := norm_cauchyBoundaryPV_le_near_corner hm hr₀_pos hlim hcorner
        ⟨⟨hZ₀.1, hj.le⟩, hZ₀.2⟩
      rw [hRZ₀_eq.1, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)] at hnorm_le
      have hprod_le : ‖Z₀ - X j‖ ^ (-(γ j)) ≤
          (∏ k : Fin m, (2 : ℝ) ^ (γ k)) * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k)) := by
        rw [← Finset.prod_mul_distrib]
        calc ‖Z₀ - X j‖ ^ (-(γ j))
            = ∏ k : Fin m, (if k = j then ‖Z₀ - X j‖ ^ (-(γ j)) else 1) := by
              rw [Finset.prod_ite_eq']; simp
          _ ≤ ∏ k : Fin m, (2 : ℝ) ^ (γ k) * ‖Z₀ - X k‖ ^ (-(γ k)) :=
              prod_le_prod_nn' _ (fun k _ ↦ by split_ifs <;> positivity) fun k _ ↦ by
                split_ifs with hkj
                · subst hkj
                  exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.one_le_rpow one_le_two (hγ_pos k).le)
                · exact hk_one_le k
      calc ‖cauchyBoundaryPV Ω Z₀‖ ≤ C_corner * ‖Z₀ - X j‖ ^ (-(γ j)) := hnorm_le
        _ ≤ C_base * ((∏ k : Fin m, (2 : ℝ) ^ (γ k)) * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k))) :=
            mul_le_mul (le_max_right _ _) hprod_le (Real.rpow_nonneg (norm_nonneg _) _) hC_base_nn
        _ = C_tot * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k)) := by dsimp [C_tot]; ring
    · have hfar : Z₀ ∈ K_far := by
        refine ⟨hZ₀.1, fun hmem ↦ hnear ?_⟩
        rw [mem_iUnion] at hmem
        obtain ⟨j, hj⟩ := hmem
        exact ⟨j, mem_ball_iff_norm.mp hj⟩
      have hfar_bd : ‖cauchyBoundaryPV Ω Z₀‖ ≤ max M_far 0 :=
        (hM_far Z₀ hfar).trans (le_max_left _ _)
      have hprod_ge : 1 ≤ (∏ k : Fin m, (2 : ℝ) ^ (γ k)) * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k)) := by
        rw [← Finset.prod_mul_distrib]
        exact (Finset.prod_eq_one (fun _ _ ↦ rfl)).symm.le.trans
          (prod_le_prod_nn' _ (fun _ _ ↦ zero_le_one) fun k _ ↦ hk_one_le k)
      calc ‖cauchyBoundaryPV Ω Z₀‖ ≤ max M_far 0 := hfar_bd
        _ ≤ C_base * ((∏ k : Fin m, (2 : ℝ) ^ (γ k)) * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k))) := by
            calc max M_far 0 ≤ C_base := le_max_left _ _
              _ ≤ C_base * ((∏ k : Fin m, (2 : ℝ) ^ (γ k)) *
                    ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k))) :=
                  le_mul_of_one_le_right hC_base_nn hprod_ge
        _ = C_tot * ∏ k : Fin m, ‖Z₀ - X k‖ ^ (-(γ k)) := by dsimp [C_tot]; ring
  refine ⟨(isInClassK_iff _ _ _).mpr ⟨hγ_lt, hre_cont, C_tot, hC_tot_nn, fun Z₀ hZ₀ ↦ ?_⟩,
    (isInClassK_iff _ _ _).mpr ⟨hγ_lt, him_cont, C_tot, hC_tot_nn, fun Z₀ hZ₀ ↦ ?_⟩⟩
  · exact (Complex.abs_re_le_norm _).trans (hnorm_bd Z₀ hZ₀)
  · exact (Complex.abs_im_le_norm _).trans (hnorm_bd Z₀ hZ₀)

/-- Class `IsInClassK X (lemma10Gamma β α)` invariance under the boundary singular integral
operator associated with `kernelOmega1`: both real and imaginary parts of
`cauchyBoundaryPV (kernelOmega1 (pullbackDensity φ σ) σ σ'Γ)` belong to `IsInClassK X γ`. -/
theorem cauchyBoundaryPV_kernelOmega1_isInClassK {m : ℕ} (hm : 0 < m)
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
    let ψ := pullbackDensity φ σ
    IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega1 ψ σ σ'Γ) Z₀).im) := by
  intro γ ψ
  obtain ⟨hγ_pos, _, _, _, hγ_lt, _, _, _, _, _, _⟩ := lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨_, _, hlim, hcont, _, C_corner, hCc_nn, hcorner⟩ :=
    lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ
  exact cauchyBoundaryPV_re_im_isInClassK hm hX hX_inj hr₀_pos hr₀_lt hγ_pos hγ_lt hCc_nn
    (fun Z₀ hZ₀ ↦ (hlim Z₀ hZ₀).2.2) hcont hcorner

/-- Class `IsInClassK X (lemma10Gamma β α)` invariance under the boundary singular integral
operator associated with `kernelOmega2`: both real and imaginary parts of
`cauchyBoundaryPV (kernelOmega2 (pullbackDensity φ σ) σ σ'Γ)` belong to `IsInClassK X γ`. -/
theorem cauchyBoundaryPV_kernelOmega2_isInClassK {m : ℕ} (hm : 0 < m)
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
    let ψ := pullbackDensity φ σ
    IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ σ σ'Γ) Z₀).im) := by
  intro γ ψ
  obtain ⟨hγ_pos, _, _, _, hγ_lt, _, _, _, _, _, _⟩ := lemma10_exponent_props hm hβ hα_pos hα_lt
  obtain ⟨_, hlim, hcont, _, C_corner, hCc_nn, hcorner⟩ :=
    lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ
  exact cauchyBoundaryPV_re_im_isInClassK hm hX hX_inj hr₀_pos hr₀_lt hγ_pos hγ_lt hCc_nn
    (fun Z₀ hZ₀ ↦ (hlim Z₀ hZ₀).2.2) hcont hcorner

end ClassKInvariance

/-! ### Section 2: Lemma 11 — Interior-to-Boundary Limits for `comp1` and `comp3` -/

section Lemma11

/-- **Lemma 11 (`\label{FormsU13BikhIntKolCp}`, `\eqref{LimComp13BikhonGamCornP}`)**: under
Lemma 10 conditions (a)–(c) for `φ₁, φ₃`, at every non-corner boundary point
`Z₀ ∈ sphere 0 1 \ cornerSet X`, `comp1` and `comp3` of
`biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)` converge along `𝓝[ball 0 1] Z₀` to
`(1/2) * ψ_l Z₀ + (cauchyBoundaryPV Ω_* / Ω_{**} Z₀).re + (schwarzConst ψ_l).re`. -/
theorem lemma11_boundary_limits_comp1_comp3 {m : ℕ} (hm : 0 < m)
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
    {φ₁ φ₃ : ℂ → ℝ}
    (hφ₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₁)
    (hφ₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₃) :
    let ψ₁ := pullbackDensity φ₁ σ
    let ψ₃ := pullbackDensity φ₃ σ
    ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      Tendsto (fun Z ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
        (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 ((1 / 2 : ℝ) * ψ₁ Z₀ +
          (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₁).re)) ∧
      Tendsto (fun Z ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
        (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 ((1 / 2 : ℝ) * ψ₃ Z₀ +
          (cauchyBoundaryPV (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₃).re)) := by
  intro ψ₁ ψ₃ Z₀ hZ₀
  have hγ_props := lemma10_exponent_props hm hβ hα_pos hα_lt
  have hγ_pos := hγ_props.1
  have hγβ_lt : ∀ j, lemma10Gamma β α j - β j < 1 := fun j ↦ by
    linarith [hγ_props.2.2.2.2.2.2.2.2.2.2 j]
  obtain ⟨hψ₁_K, h1₁_ball, h1₁_lim, _⟩ :=
    lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₁
  obtain ⟨hψ₃_K, h1₃_ball, h1₃_lim, _⟩ :=
    lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₃
  obtain ⟨h2₁_ball, h2₁_lim, _⟩ :=
    lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₁
  obtain ⟨h2₃_ball, h2₃_lim, _⟩ :=
    lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₃
  have hψ₁_ci : CircleIntegrable ψ₁ 0 1 := (circleIntegrable_of_isInClassK hm hX hX_inj hψ₁_K).2
  have hψ₃_ci : CircleIntegrable ψ₃ 0 1 := (circleIntegrable_of_isInClassK hm hX hX_inj hψ₃_K).2
  have hψ₁_σ' : CircleIntegrable (fun S ↦ (ψ₁ S : ℂ) * σ'Γ S) 0 1 :=
    (circleIntegrable_pullbackDensity_mul_deriv hm hX hX_inj hσ'Γ_cont h_deriv_bound hγβ_lt
      hψ₁_K).2
  have hψ₃_σ' : CircleIntegrable (fun S ↦ (ψ₃ S : ℂ) * σ'Γ S) 0 1 :=
    (circleIntegrable_pullbackDensity_mul_deriv hm hX hX_inj hσ'Γ_cont h_deriv_bound hγβ_lt
      hψ₃_K).2
  obtain ⟨_, hψ₁_cont, _⟩ := (isInClassK_iff _ _ _).mp hψ₁_K
  obtain ⟨_, hψ₃_cont, _⟩ := (isInClassK_iff _ _ _).mp hψ₃_K
  have hS₁_lim : Tendsto (fun Z ↦ ((1 / 2 : ℂ) * schwarzIntegral ψ₁ Z).re)
      (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 ((1 / 2 : ℝ) * ψ₁ Z₀)) := by
    have hre_eq : ∀ Z, ((1 / 2 : ℂ) * schwarzIntegral ψ₁ Z).re =
        (1 / 2 : ℝ) * (schwarzIntegral ψ₁ Z).re := fun Z ↦ by
      simp [Complex.mul_re]
    simp_rw [hre_eq]
    exact tendsto_const_nhds.mul
      (tendsto_re_schwarzIntegral_of_continuousOn_sdiff hψ₁_ci (Set.finite_range X) hψ₁_cont hZ₀)
  have hS₃_lim : Tendsto (fun Z ↦ ((1 / 2 : ℂ) * schwarzIntegral ψ₃ Z).re)
      (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 ((1 / 2 : ℝ) * ψ₃ Z₀)) := by
    have hre_eq : ∀ Z, ((1 / 2 : ℂ) * schwarzIntegral ψ₃ Z).re =
        (1 / 2 : ℝ) * (schwarzIntegral ψ₃ Z).re := fun Z ↦ by
      simp [Complex.mul_re]
    simp_rw [hre_eq]
    exact tendsto_const_nhds.mul
      (tendsto_re_schwarzIntegral_of_continuousOn_sdiff hψ₃_ci (Set.finite_range X) hψ₃_cont hZ₀)
  have h_star1_ball : ∀ Z ∈ ball (0 : ℂ) 1,
      (cauchyCircleIntegral (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z).re =
        (cauchyCircleIntegral (kernelOmega1 ψ₁ σ σ'Γ) Z).re -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).re := by
    intro Z hZ
    have h21 := (h2₁_ball Z hZ).const_fun_smul (a := 2 * Complex.I)
    have h23 := (h2₃_ball Z hZ).const_fun_smul (a := (2 : ℂ))
    have hlin : (∮ S in C(0, 1), kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        (∮ S in C(0, 1), kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z)) +
          (2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) -
          2 * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) := by
      have hadd := circleIntegral.integral_add (h1₁_ball Z hZ) h21
      have hsub := circleIntegral.integral_sub ((h1₁_ball Z hZ).fun_add h21) h23
      have hfun : (fun S ↦ kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) = fun S ↦
          kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z) +
            ((2 * Complex.I) • (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z))) -
            ((2 : ℂ) • (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z))) := by
        ext S; rw [kernelOmegaStar1_apply]; simp only [smul_eq_mul]; ring
      rw [hfun, hsub, hadd]
      simp only [smul_eq_mul, circleIntegral.integral_const_mul]; rfl
    simp only [cauchyCircleIntegral_apply, hlin, smul_eq_mul, mul_sub, mul_add, Complex.add_re,
      Complex.sub_re]
    simp [Complex.mul_re]; ring
  have h_star2_ball : ∀ Z ∈ ball (0 : ℂ) 1,
      (cauchyCircleIntegral (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z).re =
        (cauchyCircleIntegral (kernelOmega1 ψ₃ σ σ'Γ) Z).re +
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).re := by
    intro Z hZ
    have h23 := (h2₃_ball Z hZ).const_fun_smul (a := -2 * Complex.I)
    have h21 := (h2₁_ball Z hZ).const_fun_smul (a := (2 : ℂ))
    have hlin : (∮ S in C(0, 1), kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        (∮ S in C(0, 1), kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z)) +
          (-2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) -
          2 * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) := by
      have hadd := circleIntegral.integral_add (h1₃_ball Z hZ) h23
      have hsub := circleIntegral.integral_sub ((h1₃_ball Z hZ).fun_add h23) h21
      have hfun : (fun S ↦ kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) = fun S ↦
          kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z) +
            ((-2 * Complex.I) • (kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z))) -
            ((2 : ℂ) • (kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z))) := by
        ext S; rw [kernelOmegaStar2_apply]; simp only [smul_eq_mul]; ring
      rw [hfun, hsub, hadd]
      simp only [smul_eq_mul, circleIntegral.integral_const_mul]; rfl
    simp only [cauchyCircleIntegral_apply, hlin, smul_eq_mul, mul_sub, mul_add, Complex.add_re,
      Complex.sub_re]
    simp [Complex.mul_re]; ring
  have hstar1_ten : Tendsto (fun Z ↦ (cauchyCircleIntegral (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z).re)
      (𝓝[ball (0 : ℂ) 1] Z₀)
      (𝓝 (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re) := by
    rw [re_cauchyBoundaryPV_kernelOmegaStar1_eq (h1₁_lim Z₀ hZ₀).1 (h2₁_lim Z₀ hZ₀).1
      (h2₃_lim Z₀ hZ₀).1]
    have hten := ((Complex.continuous_re.continuousAt.tendsto.comp
      (h1₁_lim Z₀ hZ₀).2.2).sub (tendsto_const_nhds (x := (2 : ℝ)).mul
        (Complex.continuous_im.continuousAt.tendsto.comp (h2₁_lim Z₀ hZ₀).2.2))).sub
      (tendsto_const_nhds (x := (2 : ℝ)).mul (Complex.continuous_re.continuousAt.tendsto.comp
        (h2₃_lim Z₀ hZ₀).2.2))
    refine hten.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    exact (h_star1_ball Z hZ).symm
  have hstar2_ten : Tendsto (fun Z ↦ (cauchyCircleIntegral (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z).re)
      (𝓝[ball (0 : ℂ) 1] Z₀)
      (𝓝 (cauchyBoundaryPV (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z₀).re) := by
    rw [re_cauchyBoundaryPV_kernelOmegaStar2_eq (h1₃_lim Z₀ hZ₀).1 (h2₃_lim Z₀ hZ₀).1
      (h2₁_lim Z₀ hZ₀).1]
    have hten := ((Complex.continuous_re.continuousAt.tendsto.comp
      (h1₃_lim Z₀ hZ₀).2.2).add (tendsto_const_nhds (x := (2 : ℝ)).mul
        (Complex.continuous_im.continuousAt.tendsto.comp (h2₃_lim Z₀ hZ₀).2.2))).sub
      (tendsto_const_nhds (x := (2 : ℝ)).mul (Complex.continuous_re.continuousAt.tendsto.comp
        (h2₁_lim Z₀ hZ₀).2.2))
    refine hten.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    exact (h_star2_ball Z hZ).symm
  refine ⟨?_, ?_⟩
  · have hten := (hS₁_lim.add hstar1_ten).add (tendsto_const_nhds (x := (schwarzConst ψ₁).re))
    rw [show (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
        (schwarzConst ψ₁).re = (1 / 2 : ℝ) * ψ₁ Z₀ +
        ((cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₁).re) from by ring]
    rw [show (1 / 2 : ℝ) * ψ₁ Z₀ + ((cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
        (schwarzConst ψ₁).re) = (1 / 2 : ℝ) * ψ₁ Z₀ +
        (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re + (schwarzConst ψ₁).re from
        by ring]
    refine hten.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    rw [comp1_biharmonicCauchyIntegral_eq hσ_cont hσ_inj hψ₁_ci hψ₃_ci hψ₁_σ' hψ₃_σ' hZ,
      Complex.add_re]; ring
  · have hten := (hS₃_lim.add hstar2_ten).add (tendsto_const_nhds (x := (schwarzConst ψ₃).re))
    refine hten.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    rw [comp3_biharmonicCauchyIntegral_eq hσ_cont hσ_inj hψ₁_ci hψ₃_ci hψ₁_σ' hψ₃_σ' hZ,
      Complex.add_re]; ring

end Lemma11

end Papers.arxiv_2504_17351
