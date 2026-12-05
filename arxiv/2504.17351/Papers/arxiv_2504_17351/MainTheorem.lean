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

public import Papers.arxiv_2504_17351.BoundarySystemLimits

/-!
# Theorem 1: Reduction of the Biharmonic `(1-3)`-Problem and BVP to Singular Integral Equations

This module formalizes Theorem 1 (`\label{Th-main}`, `\eqref{BVC13-circCorPo}`) of S. V. Gryshchuk
and S. A. Plaksa, "A hypercomplex method for solving piecewise continuous biharmonic problem in
domains with corner points" (`arXiv:2504.17351v1`), together with its Section 2 BVP corollary and
joint instantiation on the non-smooth re-entrant corner domain `sectorPowerMap '' ball 0 1`, all
proved under standard Lean axioms.

## Main declarations

* `theorem1_biharmonicIntegral_reduction`: **Theorem 1 (`\label{Th-main}`,
  `\eqref{BVC13-circCorPo}`)**: under Lemma 10 geometric/regularity conditions on `σ` and corner
  growth `SatisfiesCornerProductBound (σ '' ball 0 1) (fun j ↦ σ (X j)) α u₁, u₃`, a density
  pair `(φ₁, φ₃)` satisfying `SatisfiesCornerProductBound` yields a biharmonic Cauchy-type
  integral `biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ` solving `IsOneThreeProblem` if and only if
  the pullbacks `ψ₁ = pullbackDensity φ₁ σ`, `ψ₃ = pullbackDensity φ₃ σ` lie in
  `IsInClassK X (lemma10Gamma β α)` and solve `SolvesBiharmonicIntegralSystem`
  (`\eqref{BVC13-circCorPo}`).
* `theorem1_biharmonicBVP_reduction`: BVP reduction corollary showing that any solution `(φ₁, φ₃)`
  of `SolvesBiharmonicIntegralSystem` induces a solution `u : ℂ → ℝ` of `IsBiharmonicBVP` on
  `σ '' ball 0 1`, while any solution of `IsOneThreeProblem` coming from a solution of
  `IsBiharmonicBVP` admits the integral-equation characterization.
* `sectorPower_satisfies_theorem1`: joint verification of every hypothesis and both directions of
  Theorem 1 on `sectorPowerMap '' ball 0 1` (`β 0 = 1 / 2`, `α 0 = 1 / 3`).

## Source correspondence

Formalizes Theorem 1 (`\label{Th-main}`, `\eqref{BVC13-circCorPo}`) and its proof via Lemma 11
and class `\mathcal{K}\{\gamma_j\}` operator invariance
(`main.tex:1762-1792`) of `main.tex` (`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Compact Preimage and Boundary Limit Pullback Helpers -/

section PullbackHelpers

private lemma exists_preimage_ball_of_continuousOn_injOn {σ : ℂ → ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ closedBall (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z ∈ closedBall (0 : ℂ) 1, ‖σ Z - σ Z₀‖ < δ → ‖Z - Z₀‖ < ε := by
  let K : Set ℂ := closedBall (0 : ℂ) 1 \ ball Z₀ ε
  have hK_closed : IsClosed K := isClosed_closedBall.sdiff isOpen_ball
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hK_closed (fun _ h ↦ h.1)
  have hσK_compact : IsCompact (σ '' K) :=
    hK_compact.image_of_continuousOn (hσ_cont.mono sdiff_subset)
  have hnot : σ Z₀ ∉ σ '' K := by
    rintro ⟨Z, ⟨hZ_cb, hZ_not⟩, hZ_eq⟩
    have heq := hσ_inj hZ_cb hZ₀ hZ_eq
    rw [heq] at hZ_not
    exact hZ_not (mem_ball_self hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hσK_compact.isClosed.isOpen_compl (σ Z₀) hnot
  refine ⟨δ, hδ_pos, fun Z hZ_cb hlt ↦ ?_⟩
  by_contra hnot_ball
  exact hδ (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    ⟨Z, ⟨hZ_cb, by simpa [Metric.mem_ball, dist_eq_norm] using hnot_ball⟩, rfl⟩

private lemma tendsto_image_ball_iff_ball {σ : ℂ → ℂ} {g : ℂ → ℝ} {l : Filter ℝ} {Z₀ : ℂ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1) :
    Tendsto g (𝓝[σ '' ball (0 : ℂ) 1] (σ Z₀)) l ↔
      Tendsto (fun Z ↦ g (σ Z)) (𝓝[ball (0 : ℂ) 1] Z₀) l := by
  have hmap : Filter.map σ (𝓝[ball (0 : ℂ) 1] Z₀) = 𝓝[σ '' ball (0 : ℂ) 1] (σ Z₀) := by
    refine le_antisymm ?_ ?_
    · exact (hσ_cont.continuousWithinAt (sphere_subset_closedBall hZ₀)).mono
        ball_subset_closedBall |>.tendsto_nhdsWithin_image
    · intro U hU
      rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨δ, hδ, hδ_pre⟩ := exists_preimage_ball_of_continuousOn_injOn hσ_cont hσ_inj
        (sphere_subset_closedBall hZ₀) hε
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨ball (σ Z₀) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
      rintro _ ⟨hw_ball, Z, hZ_ball, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      have hZ_near : ‖Z - Z₀‖ < ε := hδ_pre Z (ball_subset_closedBall hZ_ball) hw_ball
      exact hVU ⟨hε_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hZ_near), hZ_ball⟩
  change Tendsto g (𝓝[σ '' ball (0 : ℂ) 1] (σ Z₀)) l ↔ Tendsto (g ∘ σ) (𝓝[ball (0 : ℂ) 1] Z₀) l
  rw [← hmap, Filter.tendsto_map'_iff]

private lemma tendsto_ofPlane_conformalLift_iff {σ : ℂ → ℂ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {c : ℂ → ℝ} {Z₀ : ℂ} {f : BiharmonicAlgebra → ℝ} {l : Filter ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1) (hc : ∀ Z, c Z = f (Φ (ofPlane (σ Z)))) :
    Tendsto (fun z ↦ f (Φ (ofPlane z))) (𝓝[σ '' ball (0 : ℂ) 1] (σ Z₀)) l ↔
      Tendsto c (𝓝[ball (0 : ℂ) 1] Z₀) l := by
  have hfun : (fun Z ↦ f (Φ (ofPlane (σ Z)))) = c := funext fun Z ↦ (hc Z).symm
  rw [tendsto_image_ball_iff_ball hσ_cont hσ_inj hZ₀, hfun]

private lemma corner_bound_biharmonicCauchyIntegral_comp {m : ℕ} (hm : 0 < m)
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
    ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0,
      ∀ z ∈ (σ '' ball (0 : ℂ) 1) \ Set.range (fun k ↦ σ (X k)),
        ‖z - σ (X j)‖ < δ →
          |comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane z))| ≤
            C * ‖z - σ (X j)‖ ^ (-(α j)) ∧
          |comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane z))| ≤
            C * ‖z - σ (X j)‖ ^ (-(α j)) := by
  let ψ₁ := pullbackDensity φ₁ σ
  let ψ₃ := pullbackDensity φ₃ σ
  let γ := lemma10Gamma β α
  have hγ_props := lemma10_exponent_props hm hβ hα_pos hα_lt
  have hγ_pos := hγ_props.1
  have hγ_lt := hγ_props.2.2.2.2.1
  have hγβ_lt : ∀ k, γ k - β k < 1 := fun k ↦ by
    linarith [hγ_props.2.2.2.2.2.2.2.2.2.2 k]
  obtain ⟨hψ₁_K, _, _, _, _, C_om11, hC_om11_nn, hC_om11⟩ :=
    lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₁
  obtain ⟨hψ₃_K, _, _, _, _, C_om13, hC_om13_nn, hC_om13⟩ :=
    lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₃
  obtain ⟨_, _, _, _, C_om21, hC_om21_nn, hC_om21⟩ :=
    lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
      hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
      hα_pos hα_lt hφ₁
  obtain ⟨_, _, _, _, C_om23, hC_om23_nn, hC_om23⟩ :=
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
  obtain ⟨_, _, c_ψ₁, _, hψ₁_bd⟩ := (isInClassK_iff X γ ψ₁).mp hψ₁_K
  obtain ⟨_, _, c_ψ₃, _, hψ₃_bd⟩ := (isInClassK_iff X γ ψ₃).mp hψ₃_K
  have hψ₁_meas : AEStronglyMeasurable (fun θ ↦ ψ₁ (circleMap 0 1 θ)) volume :=
    (circleIntegrable_of_isInClassK hm hX hX_inj hψ₁_K).1
  have hψ₃_meas : AEStronglyMeasurable (fun θ ↦ ψ₃ (circleMap 0 1 θ)) volume :=
    (circleIntegrable_of_isInClassK hm hX hX_inj hψ₃_K).1
  obtain ⟨_, C_S1, hCS1_nn, hS1_corner⟩ := exists_bound_re_schwarzIntegral_near_corner hm hX
    hr₀_pos hr₀_lt hγ_pos hγ_lt hψ₁_meas hψ₁_bd
  obtain ⟨_, C_S3, hCS3_nn, hS3_corner⟩ := exists_bound_re_schwarzIntegral_near_corner hm hX
    hr₀_pos hr₀_lt hγ_pos hγ_lt hψ₃_meas hψ₃_bd
  obtain ⟨C_up, hC_up_pos, hC_up⟩ := exists_upper_bound_sub_corner hX hX_inj hσ_cont hσ_diff
    hσ'Γ_deriv hσ'Γ_cont hβ h_deriv_bound
  intro j
  obtain ⟨δ, hδ_pos, hδ_pre⟩ := exists_preimage_ball_of_continuousOn_injOn hσ_cont hσ_inj
    (sphere_subset_closedBall (hX j)) (by positivity : 0 < r₀ / 4)
  have hdiam_le : ∀ Z ∈ ball (0 : ℂ) 1, ‖Z - X j‖ ≤ 2 := fun Z hZ ↦ by
    linarith [norm_sub_le Z (X j), mem_ball_zero_iff.mp hZ, mem_sphere_zero_iff_norm.mp (hX j)]
  let C_sum : ℝ :=
    (C_om11 + 2 * C_om21 + 2 * C_om23 + (1 / 2) * C_S1) +
      (C_om13 + 2 * C_om23 + 2 * C_om21 + (1 / 2) * C_S3) +
      (|(schwarzConst ψ₁).re| + |(schwarzConst ψ₃).re|) * 2 ^ (γ j)
  have hC_sum_nn : 0 ≤ C_sum := by
    dsimp only [C_sum]
    positivity
  refine ⟨C_sum * C_up ^ (α j), by positivity, δ, hδ_pos, fun z hz hlt ↦ ?_⟩
  obtain ⟨Z, hZ_ball, rfl⟩ := hz.1
  have hZ_near_lt : ‖Z - X j‖ < r₀ / 4 := hδ_pre Z (ball_subset_closedBall hZ_ball) hlt
  have hZ_r4 : Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 4) (X j) := ⟨hZ_ball, hZ_near_lt.le⟩
  have hZ_r2 : Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j) :=
    ⟨hZ_ball, hZ_near_lt.le.trans (by linarith)⟩
  have hZ_not : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
    have h1 : ‖Z‖ = 1 := by rw [← hk]; exact mem_sphere_zero_iff_norm.mp (hX k)
    linarith [mem_ball_zero_iff.mp hZ_ball]
  have hZ_cb : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨ball_subset_closedBall hZ_ball, hZ_not⟩
  have hRZ_eq : mathcalR X Z = ‖Z - X j‖ :=
    (mathcalR_eq_norm_sub_of_lt (by linarith [hr₀_lt] : ‖Z - X j‖ < mathcalR0 X / 2)).1
  have hRZ_pos : 0 < mathcalR X Z := (mathcalR_pos_iff hm Z).mpr hZ_not
  have hRZ_le2 : mathcalR X Z ≤ 2 := hRZ_eq ▸ hdiam_le Z hZ_ball
  have h1_le_R : 1 ≤ 2 ^ (γ j) / (mathcalR X Z) ^ (γ j) :=
    (one_le_div (Real.rpow_pos_of_pos hRZ_pos _)).mpr
      (Real.rpow_le_rpow hRZ_pos.le hRZ_le2 (hγ_pos j).le)
  have hR_to_σ : (mathcalR X Z) ^ (-(γ j)) ≤ C_up ^ (α j) * ‖σ Z - σ (X j)‖ ^ (-(α j)) := by
    have hZx_pos : 0 < ‖Z - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hZ_not ⟨j, h.symm⟩)
    have hσ_pos : 0 < ‖σ Z - σ (X j)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      hZ_not ⟨j, (hσ_inj hZ_cb.1 (sphere_subset_closedBall (hX j)) h).symm⟩)
    have hup := hC_up j Z hZ_cb.1
    have hrp := Real.rpow_le_rpow_of_nonpos hσ_pos hup (neg_nonpos.mpr (hα_pos j).le)
    rw [hRZ_eq]
    calc ‖Z - X j‖ ^ (-(γ j))
        = C_up ^ (α j) * (C_up * ‖Z - X j‖ ^ (β j + 1)) ^ (-(α j)) := by
          rw [Real.mul_rpow hC_up_pos.le (Real.rpow_nonneg hZx_pos.le _),
            ← Real.rpow_mul hZx_pos.le]
          have hexp : (β j + 1) * -(α j) = -(γ j) := by
            rw [show γ j = (β j + 1) * α j from lemma10Gamma_apply β α j]; ring
          rw [hexp, ← mul_assoc, ← Real.rpow_add hC_up_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ C_up ^ (α j) * ‖σ Z - σ (X j)‖ ^ (-(α j)) :=
          mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hC_up_pos.le _)
  have h_inv_R : (mathcalR X Z) ^ (-(γ j)) = ((mathcalR X Z) ^ (γ j))⁻¹ :=
    Real.rpow_neg hRZ_pos.le (γ j)
  have hcomp1_eq := comp1_biharmonicCauchyIntegral_eq hσ_cont hσ_inj hψ₁_ci hψ₃_ci hψ₁_σ' hψ₃_σ'
    hZ_ball
  have hcomp3_eq := comp3_biharmonicCauchyIntegral_eq hσ_cont hσ_inj hψ₁_ci hψ₃_ci hψ₁_σ' hψ₃_σ'
    hZ_ball
  have hstar1_ball : (cauchyCircleIntegral (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z).re =
      (cauchyCircleIntegral (kernelOmega1 ψ₁ σ σ'Γ) Z).re -
        2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).im -
        2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).re := by
    have h11 := (lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₁).2.1 Z hZ_ball
    have h21 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₁).1 Z hZ_ball
    have h23 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₃).1 Z hZ_ball
    have hlin : (∮ S in C(0, 1), kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        (∮ S in C(0, 1), kernelOmega1 ψ₁ σ σ'Γ S Z / (S - Z)) +
          (2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) -
          2 * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) := by
      have hadd := circleIntegral.integral_add h11 (h21.const_fun_smul (a := 2 * Complex.I))
      have hsub := circleIntegral.integral_sub
        (h11.fun_add (h21.const_fun_smul (a := 2 * Complex.I)))
        (h23.const_fun_smul (a := (2 : ℂ)))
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
  have hstar2_ball : (cauchyCircleIntegral (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z).re =
      (cauchyCircleIntegral (kernelOmega1 ψ₃ σ σ'Γ) Z).re +
        2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).im -
        2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).re := by
    have h13 := (lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₃).2.1 Z hZ_ball
    have h21 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₁).1 Z hZ_ball
    have h23 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
      hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
      hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
      h_mod_far hα_pos hα_lt hφ₃).1 Z hZ_ball
    have hlin : (∮ S in C(0, 1), kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ S Z / (S - Z)) =
        (∮ S in C(0, 1), kernelOmega1 ψ₃ σ σ'Γ S Z / (S - Z)) +
          (-2 * Complex.I) * (∮ S in C(0, 1), kernelOmega2 ψ₃ σ σ'Γ S Z / (S - Z)) -
          2 * (∮ S in C(0, 1), kernelOmega2 ψ₁ σ σ'Γ S Z / (S - Z)) := by
      have hadd := circleIntegral.integral_add h13 (h23.const_fun_smul (a := -2 * Complex.I))
      have hsub := circleIntegral.integral_sub
        (h13.fun_add (h23.const_fun_smul (a := -2 * Complex.I)))
        (h21.const_fun_smul (a := (2 : ℂ)))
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
  have hbd_11 : |(cauchyCircleIntegral (kernelOmega1 ψ₁ σ σ'Γ) Z).re| ≤
      C_om11 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_re_le_norm _).trans (hC_om11 j Z hZ_r4)
  have hbd_13 : |(cauchyCircleIntegral (kernelOmega1 ψ₃ σ σ'Γ) Z).re| ≤
      C_om13 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_re_le_norm _).trans (hC_om13 j Z hZ_r4)
  have hbd_21_re : |(cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).re| ≤
      C_om21 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_re_le_norm _).trans (hC_om21 j Z hZ_r4)
  have hbd_21_im : |(cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).im| ≤
      C_om21 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_im_le_norm _).trans (hC_om21 j Z hZ_r4)
  have hbd_23_re : |(cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).re| ≤
      C_om23 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_re_le_norm _).trans (hC_om23 j Z hZ_r4)
  have hbd_23_im : |(cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).im| ≤
      C_om23 / (mathcalR X Z) ^ (γ j) :=
    (Complex.abs_im_le_norm _).trans (hC_om23 j Z hZ_r4)
  have hbd_S1 := hS1_corner j Z hZ_r2
  have hbd_S3 := hS3_corner j Z hZ_r2
  have hhalf_re : ∀ w : ℂ, ((1 / 2 : ℂ) * w).re = (1 / 2 : ℝ) * w.re := fun w ↦ by
    simp [Complex.mul_re]
  have h_comp1_R : |comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane (σ Z)))| ≤
      C_sum * (mathcalR X Z) ^ (-(γ j)) := by
    rw [← conformalLift_apply σ Z, hcomp1_eq, Complex.add_re, hhalf_re, hstar1_ball]
    have htri : |((cauchyCircleIntegral (kernelOmega1 ψ₁ σ σ'Γ) Z).re -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).re +
          1 / 2 * (schwarzIntegral ψ₁ Z).re) + (schwarzConst ψ₁).re| ≤
        (C_om11 / (mathcalR X Z) ^ (γ j) + 2 * (C_om21 / (mathcalR X Z) ^ (γ j)) +
          2 * (C_om23 / (mathcalR X Z) ^ (γ j)) + (1 / 2) * (C_S1 / (mathcalR X Z) ^ (γ j))) +
          |(schwarzConst ψ₁).re| * (2 ^ (γ j) / (mathcalR X Z) ^ (γ j)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) h1_le_R))
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sub _ _).trans (add_le_add hbd_11 ?_)
          rw [abs_mul, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left hbd_21_im two_pos.le
        · rw [abs_mul, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left hbd_23_re two_pos.le
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left hbd_S1 (by norm_num)
    refine htri.trans ?_
    rw [h_inv_R, ← div_eq_mul_inv]
    have hrew : (C_om11 / (mathcalR X Z) ^ (γ j) + 2 * (C_om21 / (mathcalR X Z) ^ (γ j)) +
          2 * (C_om23 / (mathcalR X Z) ^ (γ j)) + (1 / 2) * (C_S1 / (mathcalR X Z) ^ (γ j))) +
          |(schwarzConst ψ₁).re| * (2 ^ (γ j) / (mathcalR X Z) ^ (γ j)) =
        (C_om11 + 2 * C_om21 + 2 * C_om23 + (1 / 2) * C_S1 +
          |(schwarzConst ψ₁).re| * 2 ^ (γ j)) / (mathcalR X Z) ^ (γ j) := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hRZ_pos.le _)
    dsimp only [C_sum]
    have h1 : 0 ≤ C_om13 + 2 * C_om23 + 2 * C_om21 + 1 / 2 * C_S3 := by positivity
    have h2 : 0 ≤ |(schwarzConst ψ₃).re| * 2 ^ (γ j) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)
    linarith
  have h_comp3_R : |comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane (σ Z)))| ≤
      C_sum * (mathcalR X Z) ^ (-(γ j)) := by
    rw [← conformalLift_apply σ Z, hcomp3_eq, Complex.add_re, hhalf_re, hstar2_ball]
    have htri : |((cauchyCircleIntegral (kernelOmega1 ψ₃ σ σ'Γ) Z).re +
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₃ σ σ'Γ) Z).im -
          2 * (cauchyCircleIntegral (kernelOmega2 ψ₁ σ σ'Γ) Z).re +
          1 / 2 * (schwarzIntegral ψ₃ Z).re) + (schwarzConst ψ₃).re| ≤
        (C_om13 / (mathcalR X Z) ^ (γ j) + 2 * (C_om23 / (mathcalR X Z) ^ (γ j)) +
          2 * (C_om21 / (mathcalR X Z) ^ (γ j)) + (1 / 2) * (C_S3 / (mathcalR X Z) ^ (γ j))) +
          |(schwarzConst ψ₃).re| * (2 ^ (γ j) / (mathcalR X Z) ^ (γ j)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) h1_le_R))
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans (add_le_add hbd_13 ?_)
          rw [abs_mul, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left hbd_23_im two_pos.le
        · rw [abs_mul, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left hbd_21_re two_pos.le
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left hbd_S3 (by norm_num)
    refine htri.trans ?_
    rw [h_inv_R, ← div_eq_mul_inv]
    have hrew : (C_om13 / (mathcalR X Z) ^ (γ j) + 2 * (C_om23 / (mathcalR X Z) ^ (γ j)) +
          2 * (C_om21 / (mathcalR X Z) ^ (γ j)) + (1 / 2) * (C_S3 / (mathcalR X Z) ^ (γ j))) +
          |(schwarzConst ψ₃).re| * (2 ^ (γ j) / (mathcalR X Z) ^ (γ j)) =
        (C_om13 + 2 * C_om23 + 2 * C_om21 + (1 / 2) * C_S3 +
          |(schwarzConst ψ₃).re| * 2 ^ (γ j)) / (mathcalR X Z) ^ (γ j) := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hRZ_pos.le _)
    dsimp only [C_sum]
    have h1 : 0 ≤ C_om11 + 2 * C_om21 + 2 * C_om23 + 1 / 2 * C_S1 := by positivity
    have h2 : 0 ≤ |(schwarzConst ψ₁).re| * 2 ^ (γ j) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)
    linarith
  exact ⟨h_comp1_R.trans ((mul_le_mul_of_nonneg_left hR_to_σ hC_sum_nn).trans_eq (by ring)),
    h_comp3_R.trans ((mul_le_mul_of_nonneg_left hR_to_σ hC_sum_nn).trans_eq (by ring))⟩

end PullbackHelpers

/-! ### Section 2: Theorem 1 and BVP Reduction -/

section Theorem1

/-- **Theorem 1 (`\label{Th-main}`, `\eqref{BVC13-circCorPo}`)**: under Conditions (a)–(c) of
Lemma 10 on the conformal map `σ : ball 0 1 → D`, its contour derivative `σ'Γ`, and boundary
data `u₁, u₃ ∈ SatisfiesCornerProductBound (σ '' ball 0 1) (fun j ↦ σ (X j)) α`, for any
pair of boundary densities `φ₁, φ₃` satisfying `SatisfiesCornerProductBound`:
1. Both `pullbackDensity φ₁ σ`, `pullbackDensity φ₃ σ` and `pullbackDensity u₁ σ`,
   `pullbackDensity u₃ σ` belong to `IsInClassK X (lemma10Gamma β α)`, and the singular integral
   operators in `\eqref{BVC13-circCorPo}` preserve `IsInClassK X (lemma10Gamma β α)`.
2. `biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ` solves `IsOneThreeProblem (σ '' ball 0 1)
   (fun j ↦ σ (X j)) u₁ u₃ α` if and only if `(pullbackDensity φ₁ σ, pullbackDensity φ₃ σ)`
   solves the coupled singular integral system `SolvesBiharmonicIntegralSystem`
   (`\eqref{BVC13-circCorPo}`) on `sphere 0 1 \ cornerSet X`. -/
theorem theorem1_biharmonicIntegral_reduction {m : ℕ} (hm : 0 < m)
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
    {u₁ u₃ : ℂ → ℝ}
    (hu₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α u₁)
    (hu₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α u₃)
    {φ₁ φ₃ : ℂ → ℝ}
    (hφ₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₁)
    (hφ₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₃) :
    let γ := lemma10Gamma β α
    let ψ₁ := pullbackDensity φ₁ σ
    let ψ₃ := pullbackDensity φ₃ σ
    let uTil₁ := pullbackDensity u₁ σ
    let uTil₃ := pullbackDensity u₃ σ
    IsInClassK X γ ψ₁ ∧ IsInClassK X γ ψ₃ ∧ IsInClassK X γ uTil₁ ∧ IsInClassK X γ uTil₃ ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega1 ψ₁ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega1 ψ₃ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ₁ σ σ'Γ) Z₀).im) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).re) ∧
      IsInClassK X γ (fun Z₀ ↦ (cauchyBoundaryPV (kernelOmega2 ψ₃ σ σ'Γ) Z₀).im) ∧
      (IsOneThreeProblem (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) u₁ u₃ α
          (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ) ↔
        SolvesBiharmonicIntegralSystem X σ σ'Γ uTil₁ uTil₃ ψ₁ ψ₃) := by
  intro γ ψ₁ ψ₃ uTil₁ uTil₃
  have hψ₁_K := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ₁).2.2.2
  have hψ₃_K := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hφ₃).2.2.2
  have hu₁_K := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hu₁).2.2.2
  have hu₃_K := (pullbackDensity_isInClassK_of_satisfiesCornerProductBound hX hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hc₂ h_loc_low hβ hα_pos hα_lt hu₃).2.2.2
  rw [← lemma10Gamma_def β α] at hψ₁_K hψ₃_K hu₁_K hu₃_K
  obtain ⟨hK_11, _⟩ := cauchyBoundaryPV_kernelOmega1_isInClassK hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₁
  obtain ⟨hK_13, _⟩ := cauchyBoundaryPV_kernelOmega1_isInClassK hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₃
  obtain ⟨hK_21_re, hK_21_im⟩ := cauchyBoundaryPV_kernelOmega2_isInClassK hm hX hX_inj hσ_cont
    hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low
    hω₁_pos hω₁_mono hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int
    hω₁'_dini h_mod_near h_mod_far hα_pos hα_lt hφ₁
  obtain ⟨hK_23_re, hK_23_im⟩ := cauchyBoundaryPV_kernelOmega2_isInClassK hm hX hX_inj hσ_cont
    hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low
    hω₁_pos hω₁_mono hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int
    hω₁'_dini h_mod_near h_mod_far hα_pos hα_lt hφ₃
  refine ⟨hψ₁_K, hψ₃_K, hu₁_K, hu₃_K, hK_11, hK_13, hK_21_re, hK_21_im, hK_23_re, hK_23_im, ?_⟩
  have hmono := biharmonicCauchyIntegral_isMonogenicOn_of_lemma10 hm hX hX_inj hσ_cont hσ_diff
    hσ_inj hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hα_pos hα_lt
    hφ₁ hφ₃
  have hcorner := corner_bound_biharmonicCauchyIntegral_comp hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₁ hφ₃
  have hlim11 := lemma11_boundary_limits_comp1_comp3 hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv
    hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub
    hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near h_mod_far
    hα_pos hα_lt hφ₁ hφ₃
  have h1_1 := (lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₁).2.2.1
  have h1_3 := (lemma10_singularIntegral_kernelOmega1 hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₃).2.2.1
  have h2_1 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₁).2.1
  have h2_3 := (lemma10_singularIntegral_kernelOmega2 hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hφ₃).2.1
  have hstar_sys := solvesBiharmonicIntegralSystem_iff_kernelOmegaStar (uTil₁ := uTil₁)
    (uTil₃ := uTil₃) (ψ₁ := ψ₁) (ψ₃ := ψ₃) (fun Z₀ hZ₀ ↦ (h1_1 Z₀ hZ₀).1)
    (fun Z₀ hZ₀ ↦ (h1_3 Z₀ hZ₀).1) (fun Z₀ hZ₀ ↦ (h2_1 Z₀ hZ₀).1)
    (fun Z₀ hZ₀ ↦ (h2_3 Z₀ hZ₀).1)
  have hfront_iff := mem_frontier_sdiff_range_iff_mem_sphere hX hσ_cont hσ_diff hσ_inj
  have h_bdry_iff :
      (∀ z₀ ∈ frontier (σ '' ball (0 : ℂ) 1) \ Set.range (fun j ↦ σ (X j)),
        Tendsto (fun z ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane z)))
          (𝓝[σ '' ball (0 : ℂ) 1] z₀) (𝓝 (u₁ z₀)) ∧
        Tendsto (fun z ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (ofPlane z)))
          (𝓝[σ '' ball (0 : ℂ) 1] z₀) (𝓝 (u₃ z₀))) ↔
      ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (1 / 2 : ℝ) * ψ₁ Z₀ + (cauchyBoundaryPV (kernelOmegaStar1 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₁).re = uTil₁ Z₀ ∧
        (1 / 2 : ℝ) * ψ₃ Z₀ + (cauchyBoundaryPV (kernelOmegaStar2 ψ₁ ψ₃ σ σ'Γ) Z₀).re +
          (schwarzConst ψ₃).re = uTil₃ Z₀ := by
    constructor
    · intro h z₀ hz₀
      have hσ_mem : σ z₀ ∈ frontier (σ '' ball (0 : ℂ) 1) \ Set.range (fun j ↦ σ (X j)) :=
        (hfront_iff.1 z₀ hz₀.1).mpr hz₀
      have hlim_z := h (σ z₀) hσ_mem
      have hl1 : Tendsto (fun Z ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
          (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 (uTil₁ z₀)) := by
        rw [show uTil₁ z₀ = u₁ (σ z₀) from pullbackDensity_apply u₁ σ z₀]
        exact (tendsto_ofPlane_conformalLift_iff hσ_cont hσ_inj hz₀.1
          fun Z ↦ congrArg (fun ζ ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ))
            (conformalLift_apply σ Z)).mp hlim_z.1
      have hl3 : Tendsto (fun Z ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
          (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 (uTil₃ z₀)) := by
        rw [show uTil₃ z₀ = u₃ (σ z₀) from pullbackDensity_apply u₃ σ z₀]
        exact (tendsto_ofPlane_conformalLift_iff hσ_cont hσ_inj hz₀.1
          fun Z ↦ congrArg (fun ζ ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ))
            (conformalLift_apply σ Z)).mp hlim_z.2
      have hlim_11 := hlim11 z₀ hz₀
      have hnb : (𝓝[ball (0 : ℂ) 1] z₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
        exact sphere_subset_closedBall hz₀.1
      exact ⟨tendsto_nhds_unique hlim_11.1 hl1, tendsto_nhds_unique hlim_11.2 hl3⟩
    · intro h z hz
      obtain ⟨Z₀, hZ₀, rfl⟩ := (hfront_iff.2 z hz).exists
      have hlim_11 := hlim11 Z₀ hZ₀
      obtain ⟨heq1, heq3⟩ := h Z₀ hZ₀
      have hlim_11_eq :
          Tendsto (fun Z ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
            (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (u₁ (σ Z₀))) ∧
          Tendsto (fun Z ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ (conformalLift σ Z)))
            (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (u₃ (σ Z₀))) := by
        refine ⟨?_, ?_⟩
        · have h1 := hlim_11.1
          rwa [heq1, show uTil₁ Z₀ = u₁ (σ Z₀) from pullbackDensity_apply u₁ σ Z₀] at h1
        · have h3 := hlim_11.2
          rwa [heq3, show uTil₃ Z₀ = u₃ (σ Z₀) from pullbackDensity_apply u₃ σ Z₀] at h3
      exact ⟨(tendsto_ofPlane_conformalLift_iff hσ_cont hσ_inj hZ₀.1
          fun Z ↦ congrArg (fun ζ ↦ comp1 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ))
            (conformalLift_apply σ Z)).mpr hlim_11_eq.1,
        (tendsto_ofPlane_conformalLift_iff hσ_cont hσ_inj hZ₀.1
          fun Z ↦ congrArg (fun ζ ↦ comp3 (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ))
            (conformalLift_apply σ Z)).mpr hlim_11_eq.2⟩
  rw [isOneThreeProblem_iff, hstar_sys, ← h_bdry_iff]
  exact ⟨fun ⟨_, hb, _⟩ ↦ hb, fun hb ↦ ⟨hmono, hb, hcorner⟩⟩

/-- **BVP corollary to Theorem 1**: under the hypotheses of Theorem 1, every solution `(φ₁, φ₃)`
of `SolvesBiharmonicIntegralSystem` induces a solution `u : ℂ → ℝ` of `IsBiharmonicBVP` on
`σ '' ball 0 1`, while if `u` solves `IsBiharmonicBVP` and its Section 2 monogenic derivative
`biharmonicDeriv Φ₁` coincides with `biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ`, then
`(pullbackDensity φ₁ σ, pullbackDensity φ₃ σ)` solves `SolvesBiharmonicIntegralSystem`. -/
theorem theorem1_biharmonicBVP_reduction {m : ℕ} (hm : 0 < m)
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
    {u₁ u₃ : ℂ → ℝ}
    (hu₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α u₁)
    (hu₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α u₃)
    {φ₁ φ₃ : ℂ → ℝ}
    (hφ₁ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₁)
    (hφ₃ : SatisfiesCornerProductBound (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) α φ₃) :
    (SolvesBiharmonicIntegralSystem X σ σ'Γ (pullbackDensity u₁ σ) (pullbackDensity u₃ σ)
        (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ) →
      ∃ u : ℂ → ℝ, IsBiharmonicBVP (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) u₁ u₃ α u) ∧
    (∀ (u : ℂ → ℝ) (Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra),
      IsBiharmonicBVP (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) u₁ u₃ α u →
      IsMonogenicOn Φ₁ (ofPlane '' (σ '' ball (0 : ℂ) 1)) →
      (∀ z ∈ σ '' ball (0 : ℂ) 1, comp1 (Φ₁ (ofPlane z)) = u z) →
      (∀ ζ ∈ ofPlane '' (σ '' ball (0 : ℂ) 1),
        biharmonicDeriv Φ₁ ζ = biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ) →
      SolvesBiharmonicIntegralSystem X σ σ'Γ (pullbackDensity u₁ σ) (pullbackDensity u₃ σ)
        (pullbackDensity φ₁ σ) (pullbackDensity φ₃ σ)) := by
  have hthm := (theorem1_biharmonicIntegral_reduction hm hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono
    hω₁_sub hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_sub hω₁'_bdd hω₁'_int hω₁'_dini h_mod_near
    h_mod_far hα_pos hα_lt hu₁ hu₃ hφ₁ hφ₃).2.2.2.2.2.2.2.2.2.2
  have hmono := biharmonicCauchyIntegral_isMonogenicOn_of_lemma10 hm hX hX_inj hσ_cont hσ_diff
    hσ_inj hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hα_pos hα_lt
    hφ₁ hφ₃
  have hD_open : IsOpen (σ '' ball (0 : ℂ) 1) :=
    (frontier_image_ball_eq_image_sphere hσ_cont hσ_diff hσ_inj).1
  refine ⟨fun hsys ↦ ?_, fun u Φ₁ hu hΦ₁ hcomp1 hderiv ↦ ?_⟩
  · exact exists_isBiharmonicBVP_of_isOneThreeProblem hσ_diff (hσ_inj.mono ball_subset_closedBall)
      (hthm.mpr hsys)
  · have h13_deriv : IsOneThreeProblem (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) u₁ u₃ α
        (biharmonicDeriv Φ₁) :=
      isOneThreeProblem_biharmonicDeriv_of_isBiharmonicBVP hD_open hu hΦ₁ hcomp1
    have h13_cauchy : IsOneThreeProblem (σ '' ball (0 : ℂ) 1) (fun j ↦ σ (X j)) u₁ u₃ α
        (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ) := by
      rw [isOneThreeProblem_iff] at h13_deriv ⊢
      refine ⟨hmono, fun z₀ hz₀ ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨hl1, hl3⟩ := h13_deriv.2.1 z₀ hz₀
        refine ⟨hl1.congr' ?_, hl3.congr' ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact congrArg comp1 (hderiv (ofPlane z) (mem_image_of_mem ofPlane hz))
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact congrArg comp3 (hderiv (ofPlane z) (mem_image_of_mem ofPlane hz))
      · obtain ⟨C, hC, δ, hδ, hbd⟩ := h13_deriv.2.2 j
        refine ⟨C, hC, δ, hδ, fun z hz hlt ↦ ?_⟩
        have heq := hderiv (ofPlane z) (mem_image_of_mem ofPlane hz.1)
        simpa only [heq] using hbd z hz hlt
    exact hthm.mp h13_cauchy

end Theorem1

/-! ### Section 3: Re-Entrant Corner Domain Witness (`sectorPowerMap`) -/

section SectorPowerTheorem1

/-- Joint instantiation of **Theorem 1** on the non-smooth re-entrant corner
domain `sectorPowerMap '' ball 0 1` (`β 0 = 1 / 2`, `α 0 = 1 / 3`, corner `0 = sectorPowerMap (-1)`,
modulus `sqrtCapModulus`, and boundary data `u₁ z = 2 * z.re`, `u₃ z = 2 * z.im`). -/
theorem sectorPower_satisfies_theorem1 :
    let X : Fin 1 → ℂ := fun _ ↦ -1
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 3
    let u₁ : ℂ → ℝ := fun z ↦ 2 * z.re
    let u₃ : ℂ → ℝ := fun z ↦ 2 * z.im
    ∀ {φ₁ φ₃ : ℂ → ℝ},
      SatisfiesCornerProductBound (sectorPowerMap '' ball (0 : ℂ) 1)
        (fun j ↦ sectorPowerMap (X j)) α φ₁ →
      SatisfiesCornerProductBound (sectorPowerMap '' ball (0 : ℂ) 1)
        (fun j ↦ sectorPowerMap (X j)) α φ₃ →
      (IsOneThreeProblem (sectorPowerMap '' ball (0 : ℂ) 1) (fun j ↦ sectorPowerMap (X j))
          u₁ u₃ α (biharmonicCauchyIntegral φ₁ φ₃ sectorPowerMap sectorPowerDeriv) ↔
        SolvesBiharmonicIntegralSystem X sectorPowerMap sectorPowerDeriv
          (pullbackDensity u₁ sectorPowerMap) (pullbackDensity u₃ sectorPowerMap)
          (pullbackDensity φ₁ sectorPowerMap) (pullbackDensity φ₃ sectorPowerMap)) := by
  intro X α u₁ u₃ φ₁ φ₃ hφ₁ hφ₃
  let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hsat := sectorPower_satisfies_hypotheses
  rcases hsat with ⟨hX, hX_inj, hzC_eq, _, _, hr₀_pos, hr₀_lt, hβ, _, hα, _, hσ_cont, hσ_diff,
    hσ_inj, hσ'Γ_deriv, hσ'Γ_cont, hσ'Γ_ne, _, h_deriv_bound, hω_pos, hω_mono, hω_sub, hω_bdd, _,
    hω_int, hω_dini, h_near, h_far, h_loc_low, hu₁_cont, hu₃_cont, hu_bd, _, _⟩
  have hα_pos : ∀ j, 0 < α j := fun j ↦ (hα j).1
  have hα_lt : ∀ j, α j < if β j < 0 then 1 else 1 / (β j + 1) := fun j ↦ by
    have hb : β j = 1 / 2 := rfl
    have ha : α j = 1 / 3 := rfl
    have hnot : ¬ (β j < 0) := by rw [hb]; norm_num
    rw [ite_eq_right hnot, hb, ha]; norm_num
  have h_deriv_3 : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z‖ ≤
        (3 : ℝ) * ∏ j, ‖Z - X j‖ ^ (β j) := fun Z hZ ↦
    (h_deriv_bound Z hZ).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨C_u, hCu_pos, hCu⟩ := hu_bd
  have hzC_zero : (fun j : Fin 1 ↦ sectorPowerMap (X j)) = fun _ ↦ (0 : ℂ) :=
    funext fun j ↦ (hzC_eq j).symm
  have hu₁ : SatisfiesCornerProductBound (sectorPowerMap '' ball (0 : ℂ) 1)
      (fun j ↦ sectorPowerMap (X j)) α u₁ := by
    rw [hzC_zero]
    exact (satisfiesCornerProductBound_iff _ _ _ _).mpr
      ⟨hu₁_cont, C_u, hCu_pos.le, fun z hz ↦ (hCu z hz).1⟩
  have hu₃ : SatisfiesCornerProductBound (sectorPowerMap '' ball (0 : ℂ) 1)
      (fun j ↦ sectorPowerMap (X j)) α u₃ := by
    rw [hzC_zero]
    exact (satisfiesCornerProductBound_iff _ _ _ _).mpr
      ⟨hu₃_cont, C_u, hCu_pos.le, fun z hz ↦ (hCu z hz).2⟩
  exact (theorem1_biharmonicIntegral_reduction Nat.one_pos hX hX_inj hσ_cont hσ_diff hσ_inj
    hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_3 (by norm_num) h_loc_low
    hω_pos hω_mono hω_sub hω_bdd hω_int hω_pos hω_mono hω_sub hω_bdd hω_int
    ⟨3, by norm_num, fun ε hε ↦ (hω_dini ε hε).le⟩ h_near h_far hα_pos hα_lt hu₁ hu₃ hφ₁ hφ₃
    ).2.2.2.2.2.2.2.2.2.2

end SectorPowerTheorem1

end Papers.arxiv_2504_17351
