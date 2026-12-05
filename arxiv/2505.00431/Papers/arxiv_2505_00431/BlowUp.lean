module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.PhasePlane
public import Papers.arxiv_2505_00431.Solutions

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2505_00431.PhasePlaneShootingSymm

/-!
# Pointwise Interior and Uniform Blow-Up of Positive Moore–Nehari Solutions as `h → 1⁻`

Formalizes the blow-up of positive solutions to `-u'' = λ u + a_h(x) u^p` on `(0, 1)` with
`u(0) = u(1) = 0` as `h → 1⁻` for any `λ < π²`:
1. **Sup-norm blow-up (`(3.1)`)**: normalizing via `w_n = u_n / ‖u_n‖` and applying `𝒞¹`
   compactness of `dirichletGreen01` plus spectral nonexistence for `λ < π²` yields `‖u_h‖ → +∞`.
2. **Concavity (`λ ≥ 0`) and hyperbolic/phase-plane barriers (`λ < 0`, `(c.6)`–`(c.18)`)**:
   concavity gives `min x (1 - x) * u(x_m) ≤ u(x)` for `λ ≥ 0`; for `λ < 0`, the positive
   hyperbolic Dirichlet representation on `[(1 - h) / 2, (1 + h) / 2]`, the fourth-quadrant ray
   barrier `v > -linearNegAxisLineSlope λ h * u` on `[0, (1 - h) / 2]`, and nonlinear energy
   conservation bound peak energy by `max (u ((1 - h) / 2)) (u ((1 + h) / 2))`.
3. **Pointwise interior blow-up (`(3.2)`, `(1.7)`, Finding `(F4)`)**: `u_h(x) → +∞` as `h → 1⁻`
   at every `x ∈ (0, 1)`, uniformly over all positive solutions.
4. **Errata & non-vacuity**: refutes the missing `1 / 2` factor in `\mathscr{E}_{\mathscr{L}}`
   around `(c.7)` and exhibits active symmetric positive solution families blowing up for `λ < π²`.

## Main declarations

* **Sup-norm blow-up**: `eventually_norm_ge_of_isPosMooreNehariSolC0`,
  `eventually_exists_ge_of_isPosMooreNehariSol`,
  `tendsto_norm_atTop_of_isPosMooreNehariSolC0`,
  `tendsto_norm_atTop_of_forall_Ico_isPosMooreNehariSolC0`.
* **Concavity & hyperbolic/phase-plane barriers**:
  `concaveOn_of_isPosMooreNehariSol_of_nonneg`,
  `min_mul_le_of_isPosMooreNehariSol_of_nonneg`,
  `eq_sinh_dirichlet_on_mid_of_isPosMooreNehariSol`,
  `derivWithin_left_mid_eq_of_isPosMooreNehariSol`,
  `neg_linearNegAxisLineSlope_mul_lt_derivWithin`,
  `energy_peak_le_mid_endpoint_of_isPosMooreNehariSol`.
* **Pointwise interior blow-up**: `eventually_eval_ge_of_isPosMooreNehariSol`,
  `eventually_eval_ge_of_isPosMooreNehariSolC0`,
  `tendsto_eval_atTop_of_isPosMooreNehariSol`,
  `tendsto_eval_atTop_of_forall_Ioo_isPosMooreNehariSol`,
  `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSol`,
  `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSolC0`.
* **Erratum counterexamples & non-vacuity**: `linearEnergy_ne_sq_of_axis_level`,
  `linearEnergy_orbit_to_axis_ne_sq`,
  `exists_symmPosSol_family_blowUp`.

## Source correspondence

Source: `LGMHZ_25.tex`:
- Finding `(F4)` & `\label{1.7}`:
  `tendsto_eval_atTop_of_forall_Ioo_isPosMooreNehariSol`,
  `eventually_eval_ge_of_isPosMooreNehariSol`.
- Theorem `\ref{th3.1}`, `\label{3.4}`–`\label{3.5}`:
  `eventually_norm_ge_of_isPosMooreNehariSolC0`,
  `tendsto_norm_atTop_of_forall_Ico_isPosMooreNehariSolC0`.
- Theorem `\ref{th3.1}`, `\label{3.2}` Case 1 (`λ ≥ 0`):
  `concaveOn_of_isPosMooreNehariSol_of_nonneg`,
  `min_mul_le_of_isPosMooreNehariSol_of_nonneg`.
- Theorem `\ref{th3.1}`, `\label{3.2}` Case 2 (`λ < 0`, `\label{c.6}`–`\label{c.18}`):
  `eq_sinh_dirichlet_on_mid_of_isPosMooreNehariSol`,
  `derivWithin_left_mid_eq_of_isPosMooreNehariSol`,
  `neg_linearNegAxisLineSlope_mul_lt_derivWithin`,
  `energy_peak_le_mid_endpoint_of_isPosMooreNehariSol`,
  `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSol`,
  `tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSolC0`.

## Formalization Notes

- In `LGMHZ_25.tex` lines 992–994 and 1013 (around `\label{c.7}`), the prose writes the linear
  energy level through `(0, v_-)` as `\mathscr{E}_{\mathscr{L}}(u, v) = v_-^2`, omitting `1 / 2`
  from `v^2 / 2 + λ u^2 / 2 = v_-^2 / 2`. Refuted in
  `linearEnergy_ne_sq_of_axis_level` and
  `linearEnergy_orbit_to_axis_ne_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Congruence Bridges and Uniform Sup-Norm Blow-Up `(3.1)` -/

private lemma isPosMooreNehariSol_congr {p lam h : ℝ} (hp : 1 ≤ p) {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Set.Icc 0 1)) (hu₁ : IsPosMooreNehariSol p lam h u₁) :
    IsPosMooreNehariSol p lam h u₂ := by
  rw [isPosMooreNehariSol_def] at hu₁ ⊢
  rcases hu₁ with ⟨hsol₁, hnn₁, x₀, hx₀, hpos₁⟩
  rw [isMooreNehariSol_iff_dirichletGreen01 hp] at hsol₁ ⊢
  refine ⟨⟨hsol₁.1.congr heq.symm, fun x hx ↦ ?_⟩,
    fun x hx ↦ heq hx ▸ hnn₁ x hx, x₀, hx₀, heq hx₀ ▸ hpos₁⟩
  rw [← heq hx, hsol₁.2 x hx, dirichletGreen01_def, dirichletGreen01_def]
  have hfg : EqOn (fun y ↦ lam * u₁ y + mooreNehariWeight h y * superlinearPow p (u₁ y))
      (fun y ↦ lam * u₂ y + mooreNehariWeight h y * superlinearPow p (u₂ y)) (Set.Icc 0 1) :=
    fun y hy ↦ by dsimp only; rw [heq hy]
  congr 1
  · exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx.1] at hy; exact congrArg ((y - x) * ·) (hfg ⟨hy.1, hy.2.trans hx.2⟩)
  · congr 1; exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy; exact congrArg ((y - 1) * ·) (hfg hy)

private lemma toC0_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) :
    ∃ uC0 : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h uC0 ∧ ∀ x : Set.Icc (0 : ℝ) 1, uC0 x = u x.1 := by
  let uC0 : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ u x.1, hu.isSol.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ x.2⟩
  refine ⟨uC0, ?_, fun _ ↦ rfl⟩
  rw [isPosMooreNehariSolC0_def]
  exact isPosMooreNehariSol_congr hp
    (fun x hx ↦ by simp [uC0, Set.projIcc_of_mem zero_le_one hx]) hu

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [one_div, sub_zero] using tendsto_const_nhds.sub h1

/-- Uniform sup-norm blow-up over all positive continuous-bundle solutions: for `1 < p`,
`lam < π²`, and any threshold `M : ℝ`, eventually as `h → 1⁻` every positive solution `u` of the
Moore–Nehari problem satisfies `M ≤ ‖u‖`. -/
theorem eventually_norm_ge_of_isPosMooreNehariSolC0 {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (M : ℝ) :
    ∀ᶠ h in 𝓝[<] (1 : ℝ), ∀ u : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h u → M ≤ ‖u‖ := by
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ h ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) 1,
      ∃ u : C(Set.Icc (0 : ℝ) 1, ℝ), IsPosMooreNehariSolC0 p lam h u ∧ ‖u‖ < M := by
    intro n; by_contra hn; push Not at hn
    exact hnot (Filter.eventually_of_mem (inter_mem
      (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self 1 (by positivity)))) self_mem_nhdsWithin)
      fun h hh u hu ↦ hn h hh u hu)
  choose h hh_mem u hu_sol hu_lt using hex
  have hh_Icc : ∀ n, h n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith [(hh_mem n).1, hinv_le], (hh_mem n).2.le⟩
  have hh_tend : Tendsto h atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_inv_add_two tendsto_const_nhds
      (fun n ↦ (hh_mem n).1.le) (fun n ↦ (hh_mem n).2.le)
  let uext : ℕ → ℝ → ℝ := fun n x ↦ u n (Set.projIcc 0 1 zero_le_one x)
  have hu_pos : ∀ n, IsPosMooreNehariSol p lam (h n) (uext n) := fun n ↦ by
    simpa [uext, isPosMooreNehariSolC0_def] using hu_sol n
  let α : ℕ → ℝ := fun n ↦ ‖u n‖
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by
    obtain ⟨x₀, hx₀, hpos⟩ := (hu_pos n).exists_pos
    have heval : uext n x₀ = u n ⟨x₀, hx₀⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx₀]
    exact hpos.trans_le ((le_abs_self _).trans
      (heval ▸ ContinuousMap.norm_coe_le_norm (u n) ⟨x₀, hx₀⟩))
  have hM_pos : 0 < M := (hα_pos 0).trans (hu_lt 0)
  let w : ℕ → ℝ → ℝ := fun n x ↦ (α n)⁻¹ * uext n x
  let g : ℕ → ℝ → ℝ := fun n x ↦ (α n)⁻¹ * superlinearPow p (uext n x)
  have hw_c1 : ∀ n, ContDiffOn ℝ 1 (w n) (Set.Icc 0 1) := fun n ↦
    contDiffOn_const.mul (hu_pos n).isSol.contDiffOn
  have hw_nn : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w n x := fun n x hx ↦
    mul_nonneg (inv_nonneg.mpr (hα_pos n).le) ((hu_pos n).nonneg hx)
  have hw_le_one : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |w n x| ≤ 1 := fun n x hx ↦ by
    rw [abs_of_nonneg (hw_nn n x hx)]
    have heval : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    have hle : uext n x ≤ α n :=
      heval ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩)
    exact (inv_mul_le_iff₀ (hα_pos n)).mpr (by linarith)
  have hg_int : ∀ n, IntervalIntegrable (g n) volume 0 1 := fun n ↦
    (continuous_const.mul ((continuous_superlinearPow hp.le).comp
      ((u n).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
        (h := zero_le_one))))).intervalIntegrable 0 1
  have hg_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x| ≤ M ^ (p - 1) := fun n x hx ↦ by
    have heval : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    have hu_le_α : |uext n x| ≤ α n := by
      rw [heval, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩
    calc |g n x| = |uext n x| ^ (p - 1) * ((α n)⁻¹ * |uext n x|) := by
          dsimp only [g]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hα_pos n)), abs_superlinearPow]; ring
      _ ≤ M ^ (p - 1) * 1 := mul_le_mul
          (Real.rpow_le_rpow (abs_nonneg _) (hu_le_α.trans (hu_lt n).le) (by linarith))
          ((inv_mul_le_iff₀ (hα_pos n)).mpr (by linarith)) (by positivity)
          (Real.rpow_nonneg hM_pos.le _)
      _ = M ^ (p - 1) := mul_one _
  let rhs : ℕ → ℝ → ℝ := fun n y ↦ lam * w n y + mooreNehariWeight (h n) y * g n y
  have hrhs_int : ∀ n, IntervalIntegrable (rhs n) volume 0 1 := fun n ↦
    (((continuous_const.mul ((u n).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
      (h := zero_le_one)))).const_mul lam).intervalIntegrable 0 1).add
      (intervalIntegrable_mooreNehariWeight_mul (hg_int n))
  have hrhs_le : ∀ n, ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs n y| ≤ |lam| + M ^ (p - 1) := fun n y hy ↦ by
    have h1 : |lam * w n y| ≤ |lam| * 1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_le_one n y hy) (abs_nonneg _)
    have h2 : |mooreNehariWeight (h n) y * g n y| ≤ 1 * M ^ (p - 1) := by
      rw [abs_mul]; exact mul_le_mul (abs_mooreNehariWeight_le_one (h n) y) (hg_le n y hy)
        (abs_nonneg _) zero_le_one
    linarith [abs_add_le (lam * w n y) (mooreNehariWeight (h n) y * g n y)]
  have hw_green : ∀ n, EqOn (w n) (dirichletGreen01 (rhs n)) (Set.Icc 0 1) := fun n x hx ↦ by
    have hsol := ((isMooreNehariSol_iff_dirichletGreen01 hp.le).mp (hu_pos n).isSol).2 x hx
    dsimp only [w]; rw [hsol, ← dirichletGreen01_smul]; congr 1; ext y; dsimp only [rhs, w, g]; ring
  have hw_deriv_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (w n) (Set.Icc 0 1) x| ≤ 2 * (|lam| + M ^ (p - 1)) := fun n x hx ↦ by
    rw [derivWithin_congr (hw_green n) (hw_green n hx)]
    exact abs_derivWithin_dirichletGreen01_le (hrhs_int n) (hrhs_le n) hx
  obtain ⟨σ, hσ, ψ, hunif, hgreen_tend⟩ :=
    exists_subseq_tendsto_toC1UnitInterval_dirichletGreen01 hw_c1 hw_le_one hw_deriv_le hg_int
      hg_le (tendsto_const_nhds (x := lam)) hh_Icc hh_tend
  let ψext : ℝ → ℝ := fun y ↦ ψ (Set.projIcc 0 1 zero_le_one y)
  have hψext_cont : Continuous ψext :=
    ψ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hhu : ∀ n, ContDiffOn ℝ 1 (dirichletGreen01 (rhs n)) (Set.Icc 0 1) := fun n ↦
    contDiffOn_one_dirichletGreen01 (hrhs_int n)
  have hhψ : ContDiffOn ℝ 1 (dirichletGreen01 (fun y ↦ lam * ψext y)) (Set.Icc 0 1) :=
    contDiffOn_one_dirichletGreen01 ((continuous_const.mul hψext_cont).intervalIntegrable 0 1)
  have h_unif_green := ((tendsto_toC1UnitInterval_iff (fun k ↦ hhu (σ k)) hhψ).mp
    (hgreen_tend hhu hhψ)).1
  have hψ_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψext x := fun x hx ↦ by
    have hev : ψext x = ψ ⟨x, hx⟩ := by simp [ψext, Set.projIcc_of_mem zero_le_one hx]
    exact hev ▸ ge_of_tendsto' (hunif.tendsto_at ⟨x, hx⟩) fun k ↦ hw_nn (σ k) x hx
  have hψ_pos : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < ψext x := by
    let W : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦ (α (σ k))⁻¹ • u (σ k)
    have hW_eq : (fun k (x : Set.Icc (0 : ℝ) 1) ↦ W k x) =
        fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1 := by
      ext k x; simp [W, w, uext, Set.projIcc_of_mem zero_le_one x.2]
    have hW_tend : Tendsto W atTop (𝓝 ψ) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, hW_eq]; exact hunif
    have hW_norm : ∀ k, ‖W k‖ = 1 := fun k ↦ by
      dsimp only [W]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα_pos (σ k))),
        inv_mul_cancel₀ (hα_pos (σ k)).ne']
    have hψ_norm : ‖ψ‖ = 1 :=
      tendsto_nhds_unique hW_tend.norm (by simpa only [hW_norm] using tendsto_const_nhds)
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hψ_norm
    obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : Set.Icc (0 : ℝ) 1, ψ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ_ne (ContinuousMap.ext hall)
    have hev : ψext x₀.1 = ψ x₀ := by simp [ψext, Set.projIcc_of_mem zero_le_one x₀.2]
    exact ⟨x₀.1, x₀.2, lt_of_le_of_ne (hψ_nn x₀.1 x₀.2) (hev ▸ hx₀_ne.symm)⟩
  have hψ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ψext x = dirichletGreen01 (fun y ↦ lam * ψext y) x := fun x hx ↦ by
    have hev : ψext x = ψ ⟨x, hx⟩ := by simp [ψext, Set.projIcc_of_mem zero_le_one hx]
    exact tendsto_nhds_unique (hev ▸ hunif.tendsto_at ⟨x, hx⟩)
      ((h_unif_green.tendsto_at hx).congr fun k ↦ (hw_green (σ k) hx).symm)
  exact not_forall_lt_of_linear_dirichletGreen01 hlam hψext_cont.continuousOn hψ_nn hψ_pos hψ_eq

/-- Uniform peak blow-up over all positive function-level solutions: for `1 < p`, `lam < π²`, and
any threshold `M : ℝ`, eventually as `h → 1⁻` every positive solution `u` attains a value `≥ M`
somewhere on `[0, 1]`. -/
theorem eventually_exists_ge_of_isPosMooreNehariSol {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (M : ℝ) :
    ∀ᶠ h in 𝓝[<] (1 : ℝ), ∀ u : ℝ → ℝ,
      IsPosMooreNehariSol p lam h u → ∃ x ∈ Set.Icc (0 : ℝ) 1, M ≤ u x := by
  filter_upwards [eventually_norm_ge_of_isPosMooreNehariSolC0 hp hlam M] with h hh u hu
  obtain ⟨uC0, huC0, heval⟩ := toC0_of_isPosMooreNehariSol hp.le hu
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem_Icc01⟩
    hu.isSol.contDiffOn.continuousOn
  have hnorm_le : ‖uC0‖ ≤ u x₀ := (ContinuousMap.norm_le _ (hu.nonneg hx₀_mem)).mpr fun y ↦ by
    rw [heval y, Real.norm_eq_abs, abs_of_nonneg (hu.nonneg y.2)]; exact hx₀_max y.2
  exact ⟨x₀, hx₀_mem, (hh uC0 huC0).trans hnorm_le⟩

/-- Direct left-limit sup-norm blow-up `‖u h‖ → +∞` as `h → 1⁻` for any family eventually
satisfying `IsPosMooreNehariSolC0 p lam h (u h)` with `1 < p` and `lam < π²`. -/
theorem tendsto_norm_atTop_of_isPosMooreNehariSolC0 {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) {u : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : ∀ᶠ h in 𝓝[<] (1 : ℝ), IsPosMooreNehariSolC0 p lam h (u h)) :
    Tendsto (fun h ↦ ‖u h‖) (𝓝[<] (1 : ℝ)) atTop :=
  Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [hu, eventually_norm_ge_of_isPosMooreNehariSolC0 hp hlam M] with h huh hM
    exact hM (u h) huh

/-- Left-limit sup-norm blow-up `‖u h‖ → +∞` as `h → 1⁻` for a family of positive solutions
defined across all `h ∈ [0, 1)` when `1 < p` and `lam < π²`. -/
theorem tendsto_norm_atTop_of_forall_Ico_isPosMooreNehariSolC0 {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) {u : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : ∀ h ∈ Set.Ico (0 : ℝ) 1, IsPosMooreNehariSolC0 p lam h (u h)) :
    Tendsto (fun h ↦ ‖u h‖) (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_norm_atTop_of_isPosMooreNehariSolC0 hp hlam (Filter.eventually_of_mem
    (inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin) hu)

/-! ### 2. Concavity Barrier for Nonnegative Spectral Parameters (`λ ≥ 0`) -/

/-- When `1 < p` and `0 ≤ lam`, every positive solution `u` of the Moore–Nehari problem has
nonnegative right-hand side `lam * u + a_h * u^p ≥ 0` on `[0, 1]` and is therefore concave on
`[0, 1]`. -/
theorem concaveOn_of_isPosMooreNehariSol_of_nonneg {p lam h : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u) :
    ConcaveOn ℝ (Set.Icc 0 1) u := by
  let f : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp.le hu.isSol.contDiffOn.continuousOn
  have hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]; rw [superlinearPow_of_nonneg hp (hu.nonneg ht)]
    exact add_nonneg (mul_nonneg hlam (hu.nonneg ht))
      (mul_nonneg (mooreNehariWeight_nonneg h t) (Real.rpow_nonneg (hu.nonneg ht) _))
  have hanti : AntitoneOn (deriv u) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]; intro a ha b hb hab
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
    have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ha.1 ha.2),
      ← derivWithin_of_mem_nhds (Icc_mem_nhds hb.1 hb.2)]
    have h0a : IntervalIntegrable f volume 0 a :=
      hf_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using ha01))
    have hab_int : IntervalIntegrable f volume a b :=
      hf_int.mono_set (uIcc_subset_Icc (by simpa using ha01) (by simpa using hb01))
    linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab_int,
      hu.isSol.derivWithin_sub ha01, hu.isSol.derivWithin_sub hb01,
      intervalIntegral.integral_nonneg (μ := volume) hab fun t ht ↦
        hf_nn t ⟨ha01.1.trans ht.1, ht.2.trans hb01.2⟩]
  exact hanti.concaveOn_of_deriv (convex_Icc 0 1) hu.isSol.contDiffOn.continuousOn
    ((hu.isSol.contDiffOn.differentiableOn one_ne_zero).mono interior_subset)

/-- Tent lower bound from concavity when `1 < p` and `0 ≤ lam`: for any `xm, x ∈ [0, 1]`, a
positive Moore–Nehari solution satisfies `min x (1 - x) * u xm ≤ u x`. -/
theorem min_mul_le_of_isPosMooreNehariSol_of_nonneg {p lam h : ℝ} (hp : 1 < p) (hlam : 0 ≤ lam)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u) {xm x : ℝ}
    (hxm : xm ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    min x (1 - x) * u xm ≤ u x := by
  rcases hxm.1.eq_or_lt with rfl | hxm_pos
  · simp [hu.isSol.eq_zero_left, hu.nonneg hx]
  rcases hxm.2.eq_or_lt with rfl | hxm_lt
  · simp [hu.isSol.eq_zero_right, hu.nonneg hx]
  have hconc := concaveOn_of_isPosMooreNehariSol_of_nonneg hp hlam hu
  rcases le_or_gt x xm with hle | hgt
  · have hcomb : (1 - x / xm) • (0 : ℝ) + (x / xm) • xm = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ x hxm_pos.ne'
    have hge := hconc.2 zero_mem_Icc01 hxm
      (sub_nonneg.mpr ((div_le_one hxm_pos).mpr hle)) (div_nonneg hx.1 hxm_pos.le) (by ring)
    rw [hcomb, hu.isSol.eq_zero_left, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hu.nonneg hxm)).trans
      ((mul_le_mul_of_nonneg_right (le_div_self hx.1 hxm_pos hxm.2) (hu.nonneg hxm)).trans hge)
  · have h1xm_pos : 0 < 1 - xm := sub_pos.mpr hxm_lt
    have hcomb : (1 - (1 - x) / (1 - xm)) • (1 : ℝ) + ((1 - x) / (1 - xm)) • xm = x := by
      simp only [smul_eq_mul, mul_one]; linarith [div_mul_cancel₀ (1 - x) h1xm_pos.ne']
    have hge := hconc.2 ⟨zero_le_one, le_rfl⟩ hxm
      (sub_nonneg.mpr ((div_le_one h1xm_pos).mpr (by linarith)))
      (div_nonneg (sub_nonneg.mpr hx.2) h1xm_pos.le) (sub_add_cancel _ _)
    rw [hcomb, hu.isSol.eq_zero_right, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hu.nonneg hxm)).trans
      ((mul_le_mul_of_nonneg_right (le_div_self (sub_nonneg.mpr hx.2) h1xm_pos (by linarith))
        (hu.nonneg hxm)).trans hge)

/-! ### 3. Hyperbolic Dirichlet Formula and Phase-Plane Barrier (`λ < 0`, `(c.6)`–`(c.14)`) -/

private lemma deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ L : ℝ} (hmax : IsLocalMax f x₀)
    (hd1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x) (hd2 : HasDerivAt (deriv f) L x₀) :
    L ≤ 0 := by
  have hdz : deriv f x₀ = 0 := hmax.hasDerivAt_eq_zero hd1.self_of_nhds.hasDerivAt
  by_contra hpos; push Not at hpos
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
    (nhdsWithin_mono x₀ fun y (hy : y ∈ Set.Ioi x₀) ↦ hy.ne')
  have hev_pos : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv f y := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with y hy hy_gt
    rw [slope_def_field, hdz, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy_gt)).mp hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hmax.and (hd1.and (eventually_nhdsWithin_iff.mp hev_pos)))
  let y₁ : ℝ := x₀ + δ / 2
  have hy₁_gt : x₀ < y₁ := by dsimp [y₁]; linarith
  have hsub_ball : ∀ z ∈ Set.Icc x₀ y₁, dist z x₀ < δ := fun z hz ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]; dsimp [y₁] at hz; linarith [hz.2]
  have hf_diff : DifferentiableOn ℝ f (Set.Icc x₀ y₁) := fun z hz ↦
    (hball (hsub_ball z hz)).2.1.differentiableWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hy₁_gt hf_diff.continuousOn
    (hf_diff.mono Ioo_subset_Icc_self)
  have hslope_np : (f y₁ - f x₀) / (y₁ - x₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hball (hsub_ball y₁ ⟨hy₁_gt.le, le_rfl⟩)).1) (sub_pos.mpr hy₁_gt).le
  linarith [hξ_eq, hslope_np, (hball (hsub_ball ξ (Ioo_subset_Icc_self hξ))).2.2 hξ.1]

private lemma left_ode_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u) :
    (∀ t ∈ Set.Ioo 0 ((1 - h) / 2),
      HasDerivAt u (derivWithin u (Set.Icc 0 1) t) t ∧
        HasDerivAt (derivWithin u (Set.Icc 0 1)) (-lam * u t - u t ^ p) t) ∧
    ContinuousOn u (Set.Icc 0 ((1 - h) / 2)) ∧
    ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 ((1 - h) / 2)) := by
  have ha_lt_1 : (1 - h) / 2 < 1 := by linarith [hh.1]
  rcases (isMooreNehariSol_iff_piecewiseC2 hp hh fun x hx ↦ hu.nonneg hx).mp hu.isSol with
    ⟨hc1, -, -, hc2L, -, -, hodeL, -, -⟩
  refine ⟨fun t ht ↦ ?_, hc1.continuousOn.mono (Icc_subset_Icc_right ha_lt_1.le),
    (ContDiffOn.continuousOn_derivWithin hc1 (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
      (Icc_subset_Icc_right ha_lt_1.le)⟩
  have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ha_lt_1⟩
  have hd2 : DifferentiableAt ℝ (deriv u) t :=
    ((hc2L.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
  exact ⟨((hc1.differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht01)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht01.1 ht01.2),
    (hd2.hasDerivAt.congr_deriv (by linarith [hodeL t ht])).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds ht01) fun z hz ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2))⟩

private lemma hasDerivAt_sinh_dirichlet (om a b uA uB z : ℝ) :
    HasDerivAt (fun t ↦ uA * (Real.sinh (om * (b - t)) / Real.sinh (om * (b - a))) +
        uB * (Real.sinh (om * (t - a)) / Real.sinh (om * (b - a))))
      (-uA * om * Real.cosh (om * (b - z)) / Real.sinh (om * (b - a)) +
        uB * om * Real.cosh (om * (z - a)) / Real.sinh (om * (b - a))) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ om * (b - t)) (-om) z := by
    simpa using ((hasDerivAt_const z b).sub (hasDerivAt_id z)).const_mul om
  have h2 : HasDerivAt (fun t : ℝ ↦ om * (t - a)) om z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_mul om
  exact (((((Real.hasDerivAt_sinh _).comp z h1).div_const (Real.sinh (om * (b - a)))).const_mul
    uA).add ((((Real.hasDerivAt_sinh _).comp z h2).div_const
      (Real.sinh (om * (b - a)))).const_mul uB)).congr_deriv (by ring)

private lemma hasDerivAt_second_sinh_dirichlet (om a b uA uB z : ℝ) :
    HasDerivAt (deriv (fun t ↦ uA * (Real.sinh (om * (b - t)) / Real.sinh (om * (b - a))) +
        uB * (Real.sinh (om * (t - a)) / Real.sinh (om * (b - a)))))
      (om ^ 2 * (uA * (Real.sinh (om * (b - z)) / Real.sinh (om * (b - a))) +
        uB * (Real.sinh (om * (z - a)) / Real.sinh (om * (b - a))))) z := by
  rw [show deriv _ = fun t ↦ -uA * om * Real.cosh (om * (b - t)) / Real.sinh (om * (b - a)) +
      uB * om * Real.cosh (om * (t - a)) / Real.sinh (om * (b - a)) from
    funext fun t ↦ (hasDerivAt_sinh_dirichlet om a b uA uB t).deriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ om * (b - t)) (-om) z := by
    simpa using ((hasDerivAt_const z b).sub (hasDerivAt_id z)).const_mul om
  have h2 : HasDerivAt (fun t : ℝ ↦ om * (t - a)) om z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_mul om
  exact (((((Real.hasDerivAt_cosh _).comp z h1).const_mul (-uA * om)).div_const
    (Real.sinh (om * (b - a)))).add ((((Real.hasDerivAt_cosh _).comp z h2).const_mul
      (uB * om)).div_const (Real.sinh (om * (b - a))))).congr_deriv (by ring)

/-- Exact hyperbolic Dirichlet boundary representation on the linear middle zone
`[(1 - h) / 2, (1 + h) / 2]` when `1 < p`, `lam < 0`, and `h ∈ (0, 1)`. -/
theorem eq_sinh_dirichlet_on_mid_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) {z : ℝ}
    (hz : z ∈ Set.Icc ((1 - h) / 2) ((1 + h) / 2)) :
    let om := Real.sqrt (-lam)
    let a := (1 - h) / 2
    let b := (1 + h) / 2
    u z = u a * (Real.sinh (om * (b - z)) / Real.sinh (om * h)) +
      u b * (Real.sinh (om * (z - a)) / Real.sinh (om * h)) := by
  dsimp only
  let om := Real.sqrt (-lam)
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  have hab : a < b := by dsimp [a, b]; linarith [hh.1]
  have hba : b - a = h := by dsimp [a, b]; ring
  have hom_pos : 0 < om := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hsh_pos : 0 < Real.sinh (om * h) := Real.sinh_pos_iff.mpr (mul_pos hom_pos hh.1)
  have hpw := (isMooreNehariSol_iff_piecewiseC2 hp hh fun x hx ↦ hu.nonneg hx).mp hu.isSol
  rcases hpw with ⟨hc1, -, -, -, hc2M, -, -, hodeM, -⟩
  let φ : ℝ → ℝ := fun t ↦ u a * (Real.sinh (om * (b - t)) / Real.sinh (om * (b - a))) +
    u b * (Real.sinh (om * (t - a)) / Real.sinh (om * (b - a)))
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    hc1.continuousOn.mono (Icc_subset_Icc (by dsimp [a]; linarith [hh.2])
      (by dsimp [b]; linarith [hh.2]))
  have hle_zero : ∀ s ∈ Set.Icc a b, ∀ c : ℝ, c * (u s - φ s) ≤ 0 := by
    intro s hs c
    let d : ℝ → ℝ := fun t ↦ c * (u t - φ t)
    have hd_cont : ContinuousOn d (Set.Icc a b) :=
      continuousOn_const.mul (hu_cont.sub hφ_cont.continuousOn)
    have hda : d a = 0 := by
      dsimp only [d, φ]; rw [hba, sub_self, mul_zero, Real.sinh_zero, zero_div, mul_zero,
        add_zero, div_self hsh_pos.ne', mul_one, sub_self, mul_zero]
    have hdb : d b = 0 := by
      dsimp only [d, φ]; rw [hba, sub_self, mul_zero, Real.sinh_zero, zero_div, mul_zero,
        zero_add, div_self hsh_pos.ne', mul_one, sub_self, mul_zero]
    obtain ⟨z₀, hz₀, hz₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hd_cont
    suffices hz₀_np : d z₀ ≤ 0 from (hz₀_max hs).trans hz₀_np
    rcases hz₀.1.eq_or_lt with rfl | hgt_a
    · exact hda.le
    rcases hz₀.2.eq_or_lt with rfl | hlt_b
    · exact hdb.le
    by_contra hpos; push Not at hpos
    have hz₀_ioo : z₀ ∈ Set.Ioo a b := ⟨hgt_a, hlt_b⟩
    have hloc : IsLocalMax d z₀ := hz₀_max.isLocalMax (Icc_mem_nhds hgt_a hlt_b)
    have hd_diff_ev : ∀ᶠ t in 𝓝 z₀, DifferentiableAt ℝ d t := by
      filter_upwards [isOpen_Ioo.mem_nhds hz₀_ioo] with t ht
      exact (((hc2M.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)).sub
        (hasDerivAt_sinh_dirichlet om a b (u a) (u b) t).differentiableAt).const_mul c
    have hderiv_d_eq : deriv d =ᶠ[𝓝 z₀] fun t ↦ c * (deriv u t - deriv φ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz₀_ioo] with t ht
      have hdu := (hc2M.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hdφ := hasDerivAt_sinh_dirichlet om a b (u a) (u b) t
      exact ((hdu.hasDerivAt.sub hdφ).const_mul c).deriv.trans (by rw [hdφ.deriv])
    have hd2u : HasDerivAt (deriv u) (-lam * u z₀) z₀ :=
      (((hc2M.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hz₀_ioo)).hasDerivAt.congr_deriv
        (by linarith [hodeM z₀ hz₀_ioo])
    have hd2φ : HasDerivAt (deriv φ) (-lam * φ z₀) z₀ :=
      (hasDerivAt_second_sinh_dirichlet om a b (u a) (u b) z₀).congr_deriv
        (by dsimp only [φ]; rw [Real.sq_sqrt (neg_pos.mpr hlam).le])
    have hd2d : HasDerivAt (deriv d) ((-lam) * d z₀) z₀ :=
      (((hd2u.sub hd2φ).const_mul c).congr_of_eventuallyEq hderiv_d_eq).congr_deriv
        (by dsimp only [d]; ring)
    linarith [deriv2_nonpos_of_isLocalMax hloc hd_diff_ev hd2d, mul_pos (neg_pos.mpr hlam) hpos]
  simpa only [φ, hba] using (by linarith [hle_zero z hz 1, hle_zero z hz (-1)] : u z = φ z)

/-- Exact derivative formula at the left linear-zone interface `a_h = (1 - h) / 2` when `1 < p`,
`lam < 0`, and `h ∈ (0, 1)`. -/
theorem derivWithin_left_mid_eq_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) :
    derivWithin u (Set.Icc 0 1) ((1 - h) / 2) =
      -linearNegAxisLineSlope lam h * u ((1 - h) / 2) +
        u ((1 + h) / 2) * (Real.sqrt (-lam) / Real.sinh (Real.sqrt (-lam) * h)) := by
  let om := Real.sqrt (-lam)
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  have hab : a < b := by dsimp [a, b]; linarith [hh.1]
  have hba : b - a = h := by dsimp [a, b]; ring
  have ha_ioo : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [a]; linarith [hh.2], by dsimp [a]; linarith [hh.1]⟩
  have hdu_01 : HasDerivWithinAt u (derivWithin u (Set.Icc 0 1) a) (Set.Icc a b) a :=
    ((hu.isSol.contDiffOn.differentiableOn one_ne_zero a
      (Ioo_subset_Icc_self ha_ioo)).hasDerivWithinAt).mono
      (Icc_subset_Icc ha_ioo.1.le (by dsimp [b]; linarith [hh.2]))
  let φ : ℝ → ℝ := fun t ↦ u a * (Real.sinh (om * (b - t)) / Real.sinh (om * (b - a))) +
    u b * (Real.sinh (om * (t - a)) / Real.sinh (om * (b - a)))
  have heq : EqOn u φ (Set.Icc a b) := fun z hz ↦ by
    simpa only [φ, om, a, b, hba] using
      eq_sinh_dirichlet_on_mid_of_isPosMooreNehariSol hp hlam hh hu hz
  have hdφ := ((hasDerivAt_sinh_dirichlet om a b (u a) (u b) a).hasDerivWithinAt).congr heq
    (heq (left_mem_Icc.mpr hab.le))
  have huniq := uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le)
  rw [(hdu_01.derivWithin huniq).symm.trans (hdφ.derivWithin huniq), hba, sub_self, mul_zero,
    Real.cosh_zero, mul_one, linearNegAxisLineSlope_eq_sqrt_neg_div_tanh hlam hh.1,
    Real.tanh_eq_sinh_div_cosh]
  have hsh_ne : Real.sinh (om * h) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlam)) hh.1)).ne'
  have hch_ne : Real.cosh (om * h) ≠ 0 := (Real.cosh_pos _).ne'
  change _ = -(om / (Real.sinh (om * h) / Real.cosh (om * h))) * u a +
    u b * (om / Real.sinh (om * h))
  field_simp [hsh_ne, hch_ne]

private lemma exists_Ico_eq_and_gt_on_Ioo {g : ℝ → ℝ} {t₀ a c : ℝ} (hlt : t₀ < a)
    (hg : ∀ s ∈ Set.Icc t₀ a, ContinuousAt g s) (ht₀ : g t₀ ≤ c) (ha : c < g a) :
    ∃ t₁ ∈ Set.Ico t₀ a, g t₁ = c ∧ ∀ s ∈ Set.Ioo t₁ a, c < g s := by
  let S : Set ℝ := {s ∈ Set.Icc t₀ a | g s ≤ c}
  have ht₀S : t₀ ∈ S := ⟨⟨le_rfl, hlt.le⟩, ht₀⟩
  have hSbdd : BddAbove S := ⟨a, fun s hs ↦ hs.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₀_le : t₀ ≤ t₁ := le_csSup hSbdd ht₀S
  have ht₁_le : t₁ ≤ a := csSup_le ⟨t₀, ht₀S⟩ fun s hs ↦ hs.1.2
  have hle : g t₁ ≤ c := by
    rcases ht₀_le.eq_or_lt with heq | hgt
    · rw [← heq]; exact ht₀
    by_contra hgt_c; push Not at hgt_c
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hg t₁ ⟨ht₀_le, ht₁_le⟩).eventually (Ioi_mem_nhds hgt_c))
    refine (max_lt hgt (by linarith : t₁ - δ / 2 < t₁)).not_ge (csSup_le ⟨t₀, ht₀S⟩ fun s hs ↦ ?_)
    by_contra hgt_b; push Not at hgt_b
    have hdist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_csSup hSbdd hs))]
      linarith [(le_max_right t₀ (t₁ - δ / 2)).trans_lt hgt_b]
    linarith [hs.2, hball hdist]
  have ht₁_lt : t₁ < a := lt_of_le_of_ne ht₁_le fun heq ↦ by rw [heq] at hle; linarith
  have hgt_on : ∀ s ∈ Set.Ioo t₁ a, c < g s := fun s hs ↦ by
    by_contra hle_s; push Not at hle_s
    exact hs.1.not_ge (le_csSup hSbdd ⟨⟨ht₀_le.trans hs.1.le, hs.2.le⟩, hle_s⟩)
  have hne : (𝓝[Set.Ioo t₁ a] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo ht₁_lt.ne]; exact left_mem_Icc.mpr ht₁_lt.le)
  exact ⟨t₁, ⟨ht₀_le, ht₁_lt⟩, le_antisymm hle (ge_of_tendsto
    ((hg t₁ ⟨ht₀_le, ht₁_le⟩).tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hgt_on s hs).le)), hgt_on⟩

private lemma deriv_nonneg_of_gt_on_Ioo {g : ℝ → ℝ} {t₁ a L : ℝ} (ht₁ : t₁ < a)
    (hd : HasDerivAt g L t₁) (hgt : ∀ s ∈ Set.Ioo t₁ a, g t₁ < g s) : 0 ≤ L := by
  have hne : (𝓝[Set.Ioo t₁ a] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo ht₁.ne]; exact left_mem_Icc.mpr ht₁.le)
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono t₁ fun s (hs : s ∈ Set.Ioo t₁ a) ↦ hs.1.ne')) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hgt s hs).le) (sub_pos.mpr hs.1).le

/-- Phase-plane avoidance barrier on `[0, (1 - h) / 2]` when `1 < p`, `lam < 0`, and `h ∈ (0, 1)`:
for every positive Moore–Nehari solution `u`, `(u(t), u'(t))` stays strictly above the
fourth-quadrant linear blow-up ray `v = -linearNegAxisLineSlope lam h * u` across all
`t ∈ [0, (1 - h) / 2]`. -/
theorem neg_linearNegAxisLineSlope_mul_lt_derivWithin {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) {t : ℝ} (ht : t ∈ Set.Icc 0 ((1 - h) / 2)) :
    -linearNegAxisLineSlope lam h * u t < derivWithin u (Set.Icc 0 1) t := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hu.isSol.eq_zero_left, mul_zero]; exact hstr.2.2.1
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  let m := linearNegAxisLineSlope lam h
  have ha_lt_1 : a < 1 := by dsimp [a]; linarith [hh.1]
  have hom_pos : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hsh_pos : 0 < Real.sinh (Real.sqrt (-lam) * h) :=
    Real.sinh_pos_iff.mpr (mul_pos hom_pos hh.1)
  have h_at_a : -m * u a < derivWithin u (Set.Icc 0 1) a := by
    rw [derivWithin_left_mid_eq_of_isPosMooreNehariSol hp hlam hh hu]
    have hpos_term : 0 < u b * (Real.sqrt (-lam) / Real.sinh (Real.sqrt (-lam) * h)) :=
      mul_pos (hstr.2.1 b ⟨by dsimp [b]; linarith [hh.1], by dsimp [b]; linarith [hh.2]⟩)
        (div_pos hom_pos hsh_pos)
    dsimp only [m, a, b] at hpos_term ⊢; linarith
  by_contra hle; push Not at hle
  have ht_lt_a : t < a := lt_of_le_of_ne ht.2 fun heq ↦ by
    rw [show t = a from heq] at hle; linarith
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  let q : ℝ → ℝ := fun s ↦ v s / u s
  obtain ⟨huv_ode, -, -⟩ := left_ode_of_isPosMooreNehariSol hp hh hu
  have hv_cont :=
    ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hq_cont : ∀ s ∈ Set.Icc t a, ContinuousAt q s := fun s hs ↦ by
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos.trans_le hs.1, hs.2.trans_lt ha_lt_1⟩
    exact (hv_cont.continuousAt (Icc_mem_nhds hs01.1 hs01.2)).div
      (hu.isSol.contDiffOn.continuousOn.continuousAt (Icc_mem_nhds hs01.1 hs01.2))
      (hstr.2.1 s hs01).ne'
  obtain ⟨t₁, ht₁_mem, hqt₁, hgt_on⟩ := exists_Ico_eq_and_gt_on_Ioo (c := -m) ht_lt_a hq_cont
    ((div_le_iff₀ (hstr.2.1 t ⟨ht_pos, ht_lt_a.trans ha_lt_1⟩)).mpr (by dsimp only [v]; linarith))
    ((lt_div_iff₀ (hstr.2.1 a ⟨ht_pos.trans ht_lt_a, ha_lt_1⟩)).mpr (by dsimp only [v]; linarith))
  have ht₁_ioo_a : t₁ ∈ Set.Ioo 0 a := ⟨ht_pos.trans_le ht₁_mem.1, ht₁_mem.2⟩
  have hut₁_pos : 0 < u t₁ := hstr.2.1 t₁ ⟨ht₁_ioo_a.1, ht₁_mem.2.trans ha_lt_1⟩
  obtain ⟨hdu_t₁, hdv_t₁⟩ := huv_ode t₁ ht₁_ioo_a
  have hdq_t₁ : HasDerivAt q (-lam - u t₁ ^ (p - 1) - q t₁ ^ 2) t₁ := by
    refine (hdv_t₁.div hdu_t₁ hut₁_pos.ne').congr_deriv ?_
    have hrpow : u t₁ ^ p * u t₁ = u t₁ ^ (p - 1) * u t₁ ^ 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hut₁_pos, Real.rpow_one]
      ring
    dsimp only [q, v]; field_simp [hut₁_pos.ne']; linarith [hrpow]
  have hslope_nn := deriv_nonneg_of_gt_on_Ioo ht₁_mem.2 hdq_t₁ fun s hs ↦ hqt₁ ▸ hgt_on s hs
  have hm_sq : -lam < m ^ 2 := by
    dsimp only [m]
    rw [linearNegAxisLineSlope_def, Real.sq_sqrt (mul_nonneg (neg_pos.mpr hlam).le (by positivity))]
    linarith [mul_pos (neg_pos.mpr hlam) (sq_pos_of_pos (inv_pos.mpr hsh_pos)),
      show -lam * ((Real.sinh (Real.sqrt (-lam) * h))⁻¹ ^ 2 + 1) =
        -lam + (-lam) * (Real.sinh (Real.sqrt (-lam) * h))⁻¹ ^ 2 by ring]
  linarith [show q t₁ ^ 2 = m ^ 2 by rw [hqt₁, neg_sq], Real.rpow_pos_of_pos hut₁_pos (p - 1)]

private lemma derivWithin_left_mid_nonpos_of_max_left {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    {xm : ℝ} (hxm : xm ∈ Set.Ioc 0 ((1 - h) / 2)) (hmax : IsMaxOn u (Set.Icc 0 1) xm) :
    derivWithin u (Set.Icc 0 1) ((1 - h) / 2) ≤ 0 := by
  let a := (1 - h) / 2
  have ha_ioo : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [a]; linarith [hh.2], by dsimp [a]; linarith [hh.1]⟩
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  rcases hxm.2.eq_or_lt with heq | hxm_lt
  · have hm' : IsMaxOn u (Set.Icc 0 1) a := by simpa only [a, ← heq] using hmax
    exact ((hm'.isLocalMax (Icc_mem_nhds ha_ioo.1 ha_ioo.2)).hasDerivAt_eq_zero
      (((hu.isSol.contDiffOn.differentiableOn one_ne_zero a
        (Ioo_subset_Icc_self ha_ioo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ha_ioo.1 ha_ioo.2))).le
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  obtain ⟨huv_ode, hu_cont, hv_cont⟩ := left_ode_of_isPosMooreNehariSol hp hh hu
  have hv_cont01 : ContinuousOn v (Set.Icc 0 1) :=
    ContDiffOn.continuousOn_derivWithin hu.isSol.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hv_xm : v xm = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hxm.1 (hxm_lt.trans ha_ioo.2))).hasDerivAt_eq_zero
      (huv_ode xm ⟨hxm.1, hxm_lt⟩).1
  by_contra hva_pos; push Not at hva_pos
  obtain ⟨ξ, hξ_mem, hvξ, hgt_on⟩ := exists_Ico_eq_and_gt_on_Ioo hxm_lt
    (fun s hs ↦ hv_cont01.continuousAt
      (Icc_mem_nhds (hxm.1.trans_le hs.1) (hs.2.trans_lt ha_ioo.2))) hv_xm.le hva_pos
  have hξ_ioo : ξ ∈ Set.Ioo 0 a := ⟨hxm.1.trans_le hξ_mem.1, hξ_mem.2⟩
  have hslope_nn := deriv_nonneg_of_gt_on_Ioo hξ_mem.2 (huv_ode ξ hξ_ioo).2
    fun s hs ↦ by dsimp only [v] at hvξ hgt_on; linarith [hgt_on s hs]
  have hE0 := nonlinearEnergy_eq_const_of_ode hp huv_ode hu_cont hv_cont
    ξ (Ioo_subset_Icc_self hξ_ioo) 0 ⟨le_rfl, ha_ioo.1.le⟩
  rw [nonlinearEnergy_apply, nonlinearEnergy_apply,
    show derivWithin u (Set.Icc 0 1) ξ = 0 from hvξ, hu.isSol.eq_zero_left,
    Real.zero_rpow (by linarith : p + 1 ≠ 0), zero_div] at hE0
  have hv0_pos : 0 < derivWithin u (Set.Icc 0 1) 0 ^ 2 / 2 :=
    div_pos (sq_pos_of_pos hstr.2.2.1) (by norm_num)
  have huξ_pos : 0 < u ξ := hstr.2.1 ξ ⟨hξ_ioo.1, hξ_ioo.2.trans ha_ioo.2⟩
  have hrpow : u ξ ^ (p + 1) = u ξ * u ξ ^ p := by
    rw [show p + 1 = 1 + p by ring, Real.rpow_add huξ_pos, Real.rpow_one]
  have hlt_pow : u ξ ^ (p + 1) / (p + 1) < u ξ ^ (p + 1) / 2 :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos huξ_pos _) (by norm_num) (by linarith)
  have hsum : 0 < lam * u ξ ^ 2 / 2 + u ξ ^ (p + 1) / 2 := by linarith
  rw [hrpow, show lam * u ξ ^ 2 / 2 + u ξ * u ξ ^ p / 2 = u ξ * (lam * u ξ + u ξ ^ p) / 2 by
    ring] at hsum
  have hprod_pos : 0 < u ξ * (lam * u ξ + u ξ ^ p) := by linarith
  linarith [(mul_pos_iff_of_pos_left huξ_pos).mp hprod_pos]

private lemma energy_peak_le_left_mid_of_max_left {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Set.Ioo (1 / 2 : ℝ) 1) {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    {xm : ℝ} (hxm : xm ∈ Set.Ioc 0 ((1 - h) / 2)) (hmax : IsMaxOn u (Set.Icc 0 1) xm) :
    lam * u xm ^ 2 / 2 + u xm ^ (p + 1) / (p + 1) ≤
      linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * u ((1 - h) / 2) ^ 2 +
        u ((1 - h) / 2) ^ (p + 1) / (p + 1) := by
  have hh01 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], hh.2⟩
  let a := (1 - h) / 2
  have ha_ioo : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [a]; linarith [hh.2], by dsimp [a]; linarith [hh.1]⟩
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have hva_np : v a ≤ 0 := derivWithin_left_mid_nonpos_of_max_left hp hh01 hu hxm hmax
  have hva_gt : -linearNegAxisLineSlope lam h * u a < v a :=
    neg_linearNegAxisLineSlope_mul_lt_derivWithin hp hlam hh01 hu ⟨ha_ioo.1.le, le_rfl⟩
  have hua_pos : 0 < u a := ((isPosMooreNehariSol_iff_strong hp).mp hu).2.1 a ha_ioo
  have hm_lt : linearNegAxisLineSlope lam h < linearNegAxisLineSlope lam (1 / 2) :=
    linearNegAxisLineSlope_strictAnti hlam (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
      (Set.mem_Ioi.mpr (by linarith [hh.1])) hh.1
  have hv_sq_le : v a ^ 2 ≤ linearNegAxisLineSlope lam (1 / 2) ^ 2 * u a ^ 2 := by
    have hmul_lt := mul_lt_mul_of_pos_right hm_lt hua_pos
    have h2 : -v a ≤ linearNegAxisLineSlope lam (1 / 2) * u a := by linarith
    calc v a ^ 2 = (-v a) ^ 2 := (neg_sq _).symm
      _ ≤ (linearNegAxisLineSlope lam (1 / 2) * u a) ^ 2 :=
          pow_le_pow_left₀ (neg_nonneg.mpr hva_np) h2 2
      _ = linearNegAxisLineSlope lam (1 / 2) ^ 2 * u a ^ 2 := mul_pow _ _ 2
  have hxm_ioo01 : xm ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxm.1, hxm.2.trans_lt ha_ioo.2⟩
  have hv_xm : v xm = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hxm_ioo01.1 hxm_ioo01.2)).hasDerivAt_eq_zero
      (((hu.isSol.contDiffOn.differentiableOn one_ne_zero xm
        (Ioo_subset_Icc_self hxm_ioo01)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hxm_ioo01.1 hxm_ioo01.2))
  obtain ⟨huv_ode, hu_cont, hv_cont⟩ := left_ode_of_isPosMooreNehariSol hp hh01 hu
  have hE := nonlinearEnergy_eq_const_of_ode hp huv_ode hu_cont hv_cont
    xm ⟨hxm.1.le, hxm.2⟩ a ⟨ha_ioo.1.le, le_rfl⟩
  rw [nonlinearEnergy_apply, nonlinearEnergy_apply,
    show derivWithin u (Set.Icc 0 1) xm = 0 from hv_xm] at hE
  have hlam_ua_np : lam * u a ^ 2 / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg _))
      (by norm_num)
  dsimp only [v, a] at hE hv_sq_le hlam_ua_np; linarith

/-- Peak-to-interface energy inequality when `1 < p`, `lam < 0`, and `h ∈ (1 / 2, 1)`: at any
global maximizer `xm ∈ [0, 1]` of a positive Moore–Nehari solution `u`, the peak nonlinear energy
`lam * u(xm)^2 / 2 + u(xm)^(p + 1) / (p + 1)` is bounded above by the interface value
`U = max (u ((1 - h) / 2)) (u ((1 + h) / 2))`. -/
theorem energy_peak_le_mid_endpoint_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Set.Ioo (1 / 2 : ℝ) 1) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) {xm : ℝ} (hxm : xm ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn u (Set.Icc 0 1) xm) :
    let U := max (u ((1 - h) / 2)) (u ((1 + h) / 2))
    lam * u xm ^ 2 / 2 + u xm ^ (p + 1) / (p + 1) ≤
      linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * U ^ 2 + U ^ (p + 1) / (p + 1) := by
  dsimp only
  have hh01 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], hh.2⟩
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  let U := max (u a) (u b)
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := hu.exists_pos
  have huxm_pos : 0 < u xm := hx₀_pos.trans_le (hmax hx₀)
  have hxm_ne_0 : xm ≠ 0 := fun heq ↦ by rw [heq, hu.isSol.eq_zero_left] at huxm_pos; linarith
  have hxm_ne_1 : xm ≠ 1 := fun heq ↦ by rw [heq, hu.isSol.eq_zero_right] at huxm_pos; linarith
  have hxm_ioo : xm ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxm.1 hxm_ne_0.symm, lt_of_le_of_ne hxm.2 hxm_ne_1⟩
  have hxm_not_mid : xm ∉ Set.Ioo a b := fun hmid ↦ by
    rcases (isMooreNehariSol_iff_piecewiseC2 hp hh01 fun x hx ↦ hu.nonneg hx).mp hu.isSol with
      ⟨-, -, -, -, hc2M, -, -, hodeM, -⟩
    have hdiff_ev : ∀ᶠ t in 𝓝 xm, DifferentiableAt ℝ u t := by
      filter_upwards [isOpen_Ioo.mem_nhds hmid] with t ht
      exact (hc2M.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hd2 : HasDerivAt (deriv u) ((-lam) * u xm) xm :=
      (((hc2M.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hmid)).hasDerivAt.congr_deriv
        (by linarith [hodeM xm hmid])
    linarith [deriv2_nonpos_of_isLocalMax (hmax.isLocalMax (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2))
      hdiff_ev hd2, mul_pos (neg_pos.mpr hlam) huxm_pos]
  have hmono : ∀ {w : ℝ}, 0 ≤ w → w ≤ U →
      linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * w ^ 2 + w ^ (p + 1) / (p + 1) ≤
        linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * U ^ 2 + U ^ (p + 1) / (p + 1) :=
    fun hw hwU ↦ add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hwU 2) (by positivity))
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hw hwU (by linarith)) (by linarith))
  rcases le_or_gt xm a with hle_a | hgt_a
  · exact (energy_peak_le_left_mid_of_max_left hp hlam hh hu ⟨hxm_ioo.1, hle_a⟩ hmax).trans
      (hmono (hu.nonneg ⟨by linarith [hh.2], by linarith [hh.1]⟩) (le_max_left _ _))
  · have hge_b : b ≤ xm := by
      by_contra hlt_b; push Not at hlt_b; exact hxm_not_mid ⟨hgt_a, hlt_b⟩
    let uR : ℝ → ℝ := fun z ↦ u (1 - z)
    have huR_pos : IsPosMooreNehariSol p lam h uR :=
      ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu.isSol,
        fun z hz ↦ hu.nonneg ⟨by linarith [hz.2], by linarith [hz.1]⟩,
        1 - xm, ⟨by linarith [hxm.2], by linarith [hxm.1]⟩,
        by dsimp only [uR]; rw [sub_sub_cancel]; exact huxm_pos⟩
    have h1 := energy_peak_le_left_mid_of_max_left hp hlam hh huR_pos
      ⟨sub_pos.mpr hxm_ioo.2, by dsimp [b] at hge_b; linarith⟩ fun z hz ↦ by
        dsimp only [uR]; rw [sub_sub_cancel]; exact hmax ⟨by linarith [hz.2], by linarith [hz.1]⟩
    rw [show uR (1 - xm) = u xm by dsimp [uR]; ring_nf,
      show uR ((1 - h) / 2) = u b by dsimp [uR, b]; ring_nf] at h1
    exact h1.trans (hmono (hu.nonneg ⟨show 0 ≤ b by dsimp [b]; linarith [hh.1],
      show b ≤ 1 by dsimp [b]; linarith [hh.2]⟩) (le_max_right _ _))

/-! ### 4. Pointwise Interior Blow-Up on `(0, 1)` as `h → 1⁻` (`(3.2)`, `(1.7)`, `(F4)`) -/

private lemma eventually_eval_ge_of_neg_lam {p lam x : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∀ᶠ h in 𝓝[<] (1 : ℝ), ∀ u : ℝ → ℝ, IsPosMooreNehariSol p lam h u → M ≤ u x := by
  let om := Real.sqrt (-lam)
  have hom_pos : 0 < om := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  let δ := min ((1 - x) / 2) (x / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hx.2]) (by linarith [hx.1])
  let c := Real.sinh (om * δ) / Real.sinh om
  have hsh_om_pos : 0 < Real.sinh om := Real.sinh_pos_iff.mpr hom_pos
  have hc_pos : 0 < c := div_pos (Real.sinh_pos_iff.mpr (mul_pos hom_pos hδ_pos)) hsh_om_pos
  let K' := max (M / c) 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B := linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * K' ^ 2 + K' ^ (p + 1) / (p + 1)
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos (by positivity)
    (div_pos (Real.rpow_pos_of_pos hK'_pos _) (by linarith))
  let base := (B + 1 - lam / 2) * (p + 1)
  have hbase_pos : 0 < base := mul_pos (by linarith) (by linarith)
  let R₀ := max 1 (base ^ (1 / (p - 1)))
  have hh₀_lt_1 : max (1 / 2) (max (1 - x) x) < 1 :=
    max_lt (by norm_num) (max_lt (by linarith [hx.1]) hx.2)
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hh₀_lt_1)) self_mem_nhdsWithin,
    eventually_exists_ge_of_isPosMooreNehariSol hp (hlam.trans (sq_pos_of_pos Real.pi_pos)) R₀] with
    h hh hex u hu
  have hh_lt_1 : h < 1 := hh.2
  have hh_gt_half : 1 / 2 < h := (le_max_left _ _).trans_lt hh.1
  have hh_gt_1x : 1 - x < h := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh.1
  have hh_gt_x : x < h := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh.1
  obtain ⟨y₀, hy₀, hy₀_ge⟩ := hex u hu
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem_Icc01⟩
    hu.isSol.contDiffOn.continuousOn
  have hR_ge : R₀ ≤ u xm := hy₀_ge.trans (hmax hy₀)
  have hR_ge_1 : 1 ≤ u xm := (le_max_left _ _).trans hR_ge
  have hR_pow_ge : base ≤ u xm ^ (p - 1) := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _)
      ((le_max_right _ _).trans hR_ge) (by linarith : 0 ≤ p - 1)
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one] at h2
  have hE_peak_gt : B < lam * u xm ^ 2 / 2 + u xm ^ (p + 1) / (p + 1) := by
    have hrpow_split : u xm ^ (p + 1) = u xm ^ 2 * u xm ^ (p - 1) := by
      rw [show p + 1 = (2 : ℝ) + (p - 1) by ring, Real.rpow_add (zero_lt_one.trans_le hR_ge_1),
        Real.rpow_two]
    have hcoef_ge : B + 1 ≤ u xm ^ (p - 1) / (p + 1) + lam / 2 := by
      linarith [(le_div_iff₀ (by linarith : 0 < p + 1)).mpr hR_pow_ge]
    calc B < 1 * (B + 1) := by linarith
      _ ≤ u xm ^ 2 * (u xm ^ (p - 1) / (p + 1) + lam / 2) :=
          mul_le_mul (one_le_pow₀ hR_ge_1) hcoef_ge (by linarith) (sq_nonneg _)
      _ = lam * u xm ^ 2 / 2 + u xm ^ (p + 1) / (p + 1) := by rw [hrpow_split]; ring
  let a := (1 - h) / 2
  let b := (1 + h) / 2
  let U := max (u a) (u b)
  have hE_le := energy_peak_le_mid_endpoint_of_isPosMooreNehariSol hp hlam ⟨hh_gt_half, hh_lt_1⟩
    hu hxm hmax
  change lam * u xm ^ 2 / 2 + u xm ^ (p + 1) / (p + 1) ≤
    linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * U ^ 2 + U ^ (p + 1) / (p + 1) at hE_le
  have hua_nn : 0 ≤ u a :=
    hu.nonneg ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hub_nn : 0 ≤ u b :=
    hu.nonneg ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hU_nn : 0 ≤ U := hua_nn.trans (le_max_left _ _)
  have hK'_le_U : K' ≤ U := by
    by_contra hlt; push Not at hlt
    have hlt_B : linearNegAxisLineSlope lam (1 / 2) ^ 2 / 2 * U ^ 2 + U ^ (p + 1) / (p + 1) ≤ B :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU_nn hlt.le 2) (by positivity))
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hU_nn hlt.le (by linarith)) (by linarith))
    linarith
  have hbx_ge : δ ≤ b - x := (min_le_left _ _).trans (by dsimp [b]; linarith)
  have hxa_ge : δ ≤ x - a := (min_le_right _ _).trans (by dsimp [a]; linarith)
  have hrep := eq_sinh_dirichlet_on_mid_of_isPosMooreNehariSol hp hlam
    ⟨by linarith [hh_gt_half], hh.2⟩ hu (show x ∈ Set.Icc a b from ⟨by linarith, by linarith⟩)
  change u x = u a * (Real.sinh (om * (b - x)) / Real.sinh (om * h)) +
    u b * (Real.sinh (om * (x - a)) / Real.sinh (om * h)) at hrep
  have hsh_h_pos : 0 < Real.sinh (om * h) :=
    Real.sinh_pos_iff.mpr (mul_pos hom_pos (by linarith [hh_gt_half]))
  have hsh_h_le : Real.sinh (om * h) ≤ Real.sinh om :=
    Real.sinh_strictMono.monotone (mul_le_of_le_one_right hom_pos.le hh.2.le)
  have hc1_ge : c ≤ Real.sinh (om * (b - x)) / Real.sinh (om * h) :=
    (div_le_div_iff₀ hsh_om_pos hsh_h_pos).mpr
      (mul_le_mul (Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hbx_ge hom_pos.le))
        hsh_h_le hsh_h_pos.le (Real.sinh_pos_iff.mpr (mul_pos hom_pos (by linarith))).le)
  have hc2_ge : c ≤ Real.sinh (om * (x - a)) / Real.sinh (om * h) :=
    (div_le_div_iff₀ hsh_om_pos hsh_h_pos).mpr
      (mul_le_mul (Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hxa_ge hom_pos.le))
        hsh_h_le hsh_h_pos.le (Real.sinh_pos_iff.mpr (mul_pos hom_pos (by linarith))).le)
  calc M = c * (M / c) := (mul_div_cancel₀ M hc_pos.ne').symm
    _ ≤ c * K' := mul_le_mul_of_nonneg_left (le_max_left _ _) hc_pos.le
    _ ≤ c * U := mul_le_mul_of_nonneg_left hK'_le_U hc_pos.le
    _ ≤ c * (u a + u b) := mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hc_pos.le
    _ = u a * c + u b * c := by ring
    _ ≤ u a * (Real.sinh (om * (b - x)) / Real.sinh (om * h)) +
          u b * (Real.sinh (om * (x - a)) / Real.sinh (om * h)) :=
        add_le_add (mul_le_mul_of_nonneg_left hc1_ge hua_nn)
          (mul_le_mul_of_nonneg_left hc2_ge hub_nn)
    _ = u x := hrep.symm

/-- Uniform pointwise interior blow-up over all positive solutions: for `1 < p`, `lam < π²`, any
interior point `x ∈ (0, 1)`, and any threshold `M : ℝ`, eventually as `h → 1⁻` every positive
solution `u` of the Moore–Nehari problem satisfies `M ≤ u x`. -/
theorem eventually_eval_ge_of_isPosMooreNehariSol {p lam x : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∀ᶠ h in 𝓝[<] (1 : ℝ), ∀ u : ℝ → ℝ,
      IsPosMooreNehariSol p lam h u → M ≤ u x := by
  rcases lt_or_ge lam 0 with hneg | hnn
  · exact eventually_eval_ge_of_neg_lam hp hneg hx M
  · let c := min x (1 - x)
    have hc_pos : 0 < c := lt_min hx.1 (sub_pos.mpr hx.2)
    filter_upwards [eventually_exists_ge_of_isPosMooreNehariSol hp hlam (M / c)] with h hh u hu
    obtain ⟨xm, hxm, hge⟩ := hh u hu
    calc M = c * (M / c) := (mul_div_cancel₀ M hc_pos.ne').symm
      _ ≤ c * u xm := mul_le_mul_of_nonneg_left hge hc_pos.le
      _ ≤ u x := min_mul_le_of_isPosMooreNehariSol_of_nonneg hp hnn hu hxm (Ioo_subset_Icc_self hx)

/-- Bundle-level uniform pointwise interior blow-up on `C([0, 1], ℝ)`: for `1 < p`, `lam < π²`, any
`x : [0, 1]` with `x.1 ∈ (0, 1)`, and any `M : ℝ`, eventually as `h → 1⁻` every positive solution
`u` satisfies `M ≤ u x`. -/
theorem eventually_eval_ge_of_isPosMooreNehariSolC0 {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (x : Set.Icc (0 : ℝ) 1) (hx : x.1 ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∀ᶠ h in 𝓝[<] (1 : ℝ), ∀ u : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h u → M ≤ u x := by
  filter_upwards [eventually_eval_ge_of_isPosMooreNehariSol hp hlam hx M] with h hh u hu
  rw [isPosMooreNehariSolC0_def] at hu
  simpa [Set.projIcc_of_mem zero_le_one x.2] using
    hh (fun y ↦ u (Set.projIcc 0 1 zero_le_one y)) hu

/-- Pointwise interior blow-up `u h x → +∞` as `h → 1⁻` at any `x ∈ (0, 1)` for any family
eventually satisfying `IsPosMooreNehariSol p lam h (u h)` with `1 < p` and `lam < π²`. -/
theorem tendsto_eval_atTop_of_isPosMooreNehariSol {p lam x : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ h in 𝓝[<] (1 : ℝ), IsPosMooreNehariSol p lam h (u h)) :
    Tendsto (fun h ↦ u h x) (𝓝[<] (1 : ℝ)) atTop :=
  Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [hu, eventually_eval_ge_of_isPosMooreNehariSol hp hlam hx M] with h huh hM
    exact hM (u h) huh

/-- Pointwise interior blow-up `u h x → +∞` as `h → 1⁻` at any `x ∈ (0, 1)` for a family of
positive solutions on `(0, 1)` when `1 < p` and `lam < π²`. -/
theorem tendsto_eval_atTop_of_forall_Ioo_isPosMooreNehariSol {p lam x : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ → ℝ}
    (hu : ∀ h ∈ Set.Ioo (0 : ℝ) 1, IsPosMooreNehariSol p lam h (u h)) :
    Tendsto (fun h ↦ u h x) (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_eval_atTop_of_isPosMooreNehariSol hp hlam hx (Filter.eventually_of_mem
    (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin) hu)

/-- Pointwise interior blow-up `u h x → +∞` as `h → 1⁻` at any `x ∈ (0, 1)` for a family of
positive solutions on `[0, 1)` when `1 < p` and `lam < π²`. -/
theorem tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSol {p lam x : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ → ℝ}
    (hu : ∀ h ∈ Set.Ico (0 : ℝ) 1, IsPosMooreNehariSol p lam h (u h)) :
    Tendsto (fun h ↦ u h x) (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_eval_atTop_of_forall_Ioo_isPosMooreNehariSol hp hlam hx
    fun h hh ↦ hu h (Ioo_subset_Ico_self hh)

/-- Bundle-level pointwise interior blow-up `u h x → +∞` as `h → 1⁻` at any `x : [0, 1]` with
`x.1 ∈ (0, 1)` for a family of positive `C([0, 1], ℝ)` solutions on `[0, 1)` when `1 < p` and
`lam < π²`. -/
theorem tendsto_eval_atTop_of_forall_Ico_isPosMooreNehariSolC0 {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < Real.pi ^ 2) (x : Set.Icc (0 : ℝ) 1) (hx : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : ∀ h ∈ Set.Ico (0 : ℝ) 1, IsPosMooreNehariSolC0 p lam h (u h)) :
    Tendsto (fun h ↦ u h x) (𝓝[<] (1 : ℝ)) atTop :=
  Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [Filter.eventually_of_mem
        (inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin) hu,
      eventually_eval_ge_of_isPosMooreNehariSolC0 hp hlam x hx M] with h huh hM using hM (u h) huh

/-! ### 5. Erratum Counterexamples for `(c.7)` and Active Non-Vacuity Witnesses -/

/-- At `(0, vMinus)` with `vMinus < 0`, the autonomous linear energy `linearEnergy lam 0 vMinus`
equals `vMinus ^ 2 / 2` and is strictly distinct from `vMinus ^ 2`. -/
theorem linearEnergy_ne_sq_of_axis_level {lam vMinus : ℝ} (hvMinus : vMinus < 0) :
    linearEnergy lam 0 vMinus = vMinus ^ 2 / 2 ∧ linearEnergy lam 0 vMinus ≠ vMinus ^ 2 := by
  have hval : linearEnergy lam 0 vMinus = vMinus ^ 2 / 2 := by simp
  exact ⟨hval, by rw [hval]; linarith [sq_pos_of_neg hvMinus]⟩

/-- Every fourth-quadrant state `(uR, -√(vMinus^2 - lam * uR^2))` with `lam < 0`, `vMinus < 0`, and
`0 < uR` reaches `(0, vMinus)` in positive linear time `linearNegAxisTime lam vMinus uR > 0` along
the energy level `linearEnergy lam uR vR = vMinus ^ 2 / 2 ≠ vMinus ^ 2`. -/
theorem linearEnergy_orbit_to_axis_ne_sq {lam vMinus uR : ℝ} (hlam : lam < 0)
    (hvMinus : vMinus < 0) (huR : 0 < uR) :
    let vR := -Real.sqrt (vMinus ^ 2 - lam * uR ^ 2)
    0 < linearNegAxisTime lam vMinus uR ∧
      linearEnergy lam uR vR = vMinus ^ 2 / 2 ∧ linearEnergy lam uR vR ≠ vMinus ^ 2 := by
  dsimp only
  have hom_pos : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hrad_nn : 0 ≤ vMinus ^ 2 - lam * uR ^ 2 :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg _)).trans (sq_nonneg _))
  have ht_pos : 0 < linearNegAxisTime lam vMinus uR := by
    rw [linearNegAxisTime_eq_arsinh hlam hvMinus]
    exact div_pos
      (Real.arsinh_pos_iff.mpr (div_pos (mul_pos hom_pos huR) (neg_pos.mpr hvMinus))) hom_pos
  have hE : linearEnergy lam uR (-Real.sqrt (vMinus ^ 2 - lam * uR ^ 2)) = vMinus ^ 2 / 2 := by
    rw [linearEnergy_apply, neg_sq, Real.sq_sqrt hrad_nn]; ring
  exact ⟨ht_pos, hE, by rw [hE]; linarith [sq_pos_of_neg hvMinus]⟩

/-- Unconditional active non-vacuity witness: for every `1 < p` and `lam < π²`, there exists a
family `u : ℝ → C([0, 1], ℝ)` of symmetric positive solutions across all `h ∈ (0, 1)` realizing
both `‖u h‖ → +∞` and interior pointwise blow-up `u h x → +∞` as `h → 1⁻`. -/
theorem exists_symmPosSol_family_blowUp {p lam : ℝ} (hp : 1 < p) (hlam : lam < Real.pi ^ 2) :
    ∃ u : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ h ∈ Set.Ioo (0 : ℝ) 1, IsSymmPosMooreNehariSolC0 p lam h (u h)) ∧
      Tendsto (fun h ↦ ‖u h‖) (𝓝[<] (1 : ℝ)) atTop ∧
      ∀ x : Set.Icc (0 : ℝ) 1, x.1 ∈ Set.Ioo (0 : ℝ) 1 →
        Tendsto (fun h ↦ u h x) (𝓝[<] (1 : ℝ)) atTop := by
  have hex : ∀ h : ℝ, ∃ u : C(Set.Icc (0 : ℝ) 1, ℝ),
      h ∈ Set.Ioo (0 : ℝ) 1 → IsSymmPosMooreNehariSolC0 p lam h u := fun h ↦ by
    by_cases hh : h ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h v := by
        rcases lt_trichotomy lam 0 with hneg | rfl | hpos
        · exact exists_isSymmPosMooreNehariSol_of_neg_lam hp hneg hh
        · exact exists_isSymmPosMooreNehariSol_of_zero_lam hp (Ioo_subset_Ico_self hh)
        · exact exists_isSymmPosMooreNehariSol_of_pos_lam hp hpos hh hlam
      rw [isSymmPosMooreNehariSol_iff] at hv
      obtain ⟨uC0, huC0, heval⟩ := toC0_of_isPosMooreNehariSol hp.le hv.1
      refine ⟨uC0, fun _ ↦ (isSymmPosMooreNehariSolC0_def ..).mpr
        ((isSymmPosMooreNehariSol_iff).mpr
          ⟨by simpa [isPosMooreNehariSolC0_def] using huC0, fun x hx ↦ ?_⟩)⟩
      have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp only; rw [Set.projIcc_of_mem zero_le_one h1x, Set.projIcc_of_mem zero_le_one hx,
        heval ⟨1 - x, h1x⟩, heval ⟨x, hx⟩, isSymmetricIcc01_iff.mp hv.2 x hx]
    · exact ⟨0, fun hh' ↦ False.elim (hh hh')⟩
  choose u hu using hex
  have hev_pos : ∀ᶠ h in 𝓝[<] (1 : ℝ), IsPosMooreNehariSolC0 p lam h (u h) := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with h hh
    simpa [isPosMooreNehariSolC0_def] using
      ((isSymmPosMooreNehariSol_iff).mp ((isSymmPosMooreNehariSolC0_def ..).mp (hu h hh))).1
  refine ⟨u, hu, tendsto_norm_atTop_of_isPosMooreNehariSolC0 hp hlam hev_pos, fun x hx ↦
    Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  filter_upwards [hev_pos, eventually_eval_ge_of_isPosMooreNehariSolC0 hp hlam x hx M] with
    h huh hM using hM (u h) huh

end Papers.arxiv_2505_00431
