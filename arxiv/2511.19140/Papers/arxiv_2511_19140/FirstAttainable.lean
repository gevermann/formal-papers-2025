module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Papers.arxiv_2511_19140.FirstBoundaryPMP
public import Papers.arxiv_2511_19140.FirstExpDiffeo

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Attainable Sets of the First Lorentzian Family (Theorems 2–4)

Formalization of Section 2.6 ("Attainable sets") of Yu. Sachkov,
*Families of Lorentzian problems on the Heisenberg group* (`arXiv:2511.19140`):

- **Boundary attainability (`firstBoundarySurface_subset_firstAttainableSet`)**: abnormal
  lightlike admissible trajectories from `q₀ = (0, 0, 0)` fill `firstBoundarySurface ε`
  (`∂D ⊆ 𝒜`).
- **Interior decomposition**: `firstPositiveDomain ε ⊆ firstAttainableSet ε` via global
  bijectivity of `firstExpTau` (`firstExpTau_bijective_posTarget`),
  `firstNegativeDomain ε ⊆ firstAttainableSet ε` via `(y, z) ↦ (-y, -z)` symmetry, and
  `{q | |q.2.1| < q.1 ∧ q.2.2 = 0} ⊆ firstAttainableSet ε` via flat extremals (`h₃ = 0`).
- **Theorem 2 (`th:attain`)**: `firstAttainableSet_eq_domain` (`𝒜 = D`) and
  `firstAttainableSetAt_eq_domain` (`𝒜(t₁) = D` for all `0 < t₁`).
- **Theorem 3 (`th:attain-`)**: `firstPastAttainableSet_eq` characterizing the causal past
  attainable set `𝒜⁻` via group inversion `q ↦ heisInv q`.
- **Theorem 4 (`th:Aq1`)**: `firstAttainableSetFrom_eq` (`𝒜_{q₁} = q₁ · 𝒜`) and
  `firstPastAttainableSetFrom_eq` (`𝒜_{q₁}⁻ = q₁ · 𝒜⁻`) via left-invariance.

## Main declarations

- `Papers.arxiv_2511_19140.firstBoundarySurface_subset_firstAttainableSet`: `∂D ⊆ 𝒜`.
- `Papers.arxiv_2511_19140.firstPositiveDomain_subset_firstAttainableSet`,
  `Papers.arxiv_2511_19140.firstNegativeDomain_subset_firstAttainableSet`,
  `Papers.arxiv_2511_19140.firstZeroSlice_subset_firstAttainableSet`,
  `Papers.arxiv_2511_19140.firstInvariantDomain_subset_firstAttainableSet`: interior and full
  domain attainability `D ⊆ 𝒜`.
- `Papers.arxiv_2511_19140.firstAttainableSet_eq_domain`,
  `Papers.arxiv_2511_19140.firstAttainableSetAt_eq_domain`: Theorem 2 (`th:attain`).
- `Papers.arxiv_2511_19140.firstPastAttainableSet_eq`: Theorem 3 (`th:attain-`).
- `Papers.arxiv_2511_19140.firstAttainableSetFrom_eq`,
  `Papers.arxiv_2511_19140.firstPastAttainableSetFrom_eq`: Theorem 4 (`th:Aq1`).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.6, Theorems 2–4:
  `\label{th:attain}`).

## Formalization Notes

- In `lor_heis2.tex` (Section 2.6, line 484), Theorem 3 prints `x ≤ y`
  instead of `x ≤ -|y|` (equivalently `|y| ≤ -x`), which is a typographical slip since
  `𝒜⁻ = (𝒜)⁻¹ = -𝒜`.
- In `lor_heis2.tex` (Section 2.6, line 470), the proof of Theorem 2 invokes `z ↦ -z` alone,
  which does not preserve `ż = -(y/2) u₁ + (x/2) u₂ + ε u₃`; the genuine control-system
  symmetry reflects `(y, z) ↦ (-y, -z)` and `(u₂, u₃) ↦ (-u₂, -u₃)` simultaneously
  (`IsAdmissibleTrajectory.reflect_yz`).
-/

public section

open Filter MeasureTheory Set

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Abnormal Lightlike Boundary Trajectories (`∂D ⊆ 𝒜`) -/

private lemma isAdmissibleTrajectory_lightlikeRay {ε σ T : ℝ} (hσ : σ ^ 2 = 1) (hT : 0 ≤ T) :
    IsAdmissibleTrajectory ε firstControlSet T
      (fun t ↦ firstFlatExtremal (-1) σ t) (fun _ ↦ (1, σ, 0)) := by
  have hu_mem : ∀ _ : ℝ, ((1, σ, 0) : HeisVec) ∈ firstControlSet := fun _ ↦ by
    rw [mem_firstControlSet_iff]
    have hsq : σ ^ 2 + 0 ^ 2 = 1 := by linarith
    rw [hsq, Real.sqrt_one]
  have hz_zero : (fun r ↦ -((firstFlatExtremal (-1) σ r).2.1 / 2) * 1 +
      ((firstFlatExtremal (-1) σ r).1 / 2) * σ + ε * 0) = fun _ ↦ (0 : ℝ) := by
    funext r
    simp only [firstFlatExtremal_fst, firstFlatExtremal_snd_fst]
    ring
  exact
    { nonneg_time := hT
      continuousOn_q := by
        have hcont : Continuous (fun t ↦ firstFlatExtremal (-1) σ t) := by
          simp only [firstFlatExtremal_def]
          fun_prop
        exact hcont.continuousOn
      bounded_u := ⟨‖((1, σ, 0) : HeisVec)‖, fun _ _ ↦ le_rfl⟩
      integrable_u1 := intervalIntegrable_const
      integrable_u2 := intervalIntegrable_const
      integrable_u3 := intervalIntegrable_const
      integrable_z_vel := by rw [hz_zero]; exact intervalIntegrable_const
      integral_x := fun t _ ↦ by
        simp only [firstFlatExtremal_fst, firstFlatExtremal_zero, heisOne_fst,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      integral_y := fun t _ ↦ by
        simp only [firstFlatExtremal_snd_fst, firstFlatExtremal_zero, heisOne_snd_fst,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      integral_z := fun t _ ↦ by
        rw [hz_zero]
        simp only [firstFlatExtremal_snd_snd, intervalIntegral.integral_zero, add_zero]
      ae_mem_U := Eventually.of_forall hu_mem }

private lemma upperBoundarySurface_subset_firstAttainableSet {ε x₁ y₁ : ℝ}
    (hε : 0 < ε) (hxy : |y₁| < x₁) :
    (x₁, y₁, firstBoundaryProfile ε x₁ y₁) ∈ firstAttainableSet ε := by
  have hx_pos : 0 < x₁ := (abs_nonneg y₁).trans_lt hxy
  have hadd_pos : 0 < x₁ + y₁ := by linarith [(abs_lt.mp hxy).1]
  have hsub_pos : 0 < x₁ - y₁ := by linarith [(abs_lt.mp hxy).2]
  have hdiff_pos : 0 < x₁ ^ 2 - y₁ ^ 2 := by nlinarith
  set w := (x₁ ^ 2 - y₁ ^ 2) / (2 * ε ^ 2)
  have hw_pos : 0 < w := div_pos hdiff_pos (by positivity)
  set τ := Real.arcosh (w + 1)
  have hτ_pos : 0 < τ := Real.arcosh_pos (by linarith)
  have hcosh_τ : Real.cosh τ = w + 1 := Real.cosh_arcosh (by linarith)
  have hexp_τ_sub_pos : 0 < Real.exp τ - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ_pos)
  set ψ := Real.log ((x₁ + y₁) / (ε * (Real.exp τ - 1)))
  have hexp_ψ : Real.exp ψ = (x₁ + y₁) / (ε * (Real.exp τ - 1)) :=
    Real.exp_log (div_pos hadd_pos (mul_pos hε hexp_τ_sub_pos))
  let q : ℝ → HeisVec := fun s ↦
    (ε * (Real.cosh ψ * Real.sinh s + Real.sinh ψ * (Real.cosh s - 1)),
     ε * (Real.sinh ψ * Real.sinh s + Real.cosh ψ * (Real.cosh s - 1)),
     (ε ^ 2 / 2) * (Real.sinh s + s))
  let u : ℝ → HeisVec := fun s ↦
    (ε * Real.cosh (ψ + s), ε * Real.sinh (ψ + s), ε)
  have hu_mem : ∀ s : ℝ, u s ∈ firstControlSet := by
    intro s
    rw [mem_firstControlSet_iff]
    have hcs := Real.cosh_sq_sub_sinh_sq (ψ + s)
    have hsq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 = (u s).1 ^ 2 := by
      dsimp only [u]
      linear_combination -ε ^ 2 * hcs
    have hu1_pos : 0 < (u s).1 := mul_pos hε (Real.cosh_pos _)
    rw [hsq, Real.sqrt_sq hu1_pos.le]
  have hderiv_x : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).1) ((u s).1) s := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ (q r).1)
        (ε * (Real.cosh ψ * Real.cosh s + Real.sinh ψ * Real.sinh s)) s :=
      (((Real.hasDerivAt_sinh s).const_mul (Real.cosh ψ)).add
        (((Real.hasDerivAt_cosh s).sub_const 1).const_mul (Real.sinh ψ))).const_mul ε
    refine hd.congr_deriv ?_
    dsimp only [u]
    rw [Real.cosh_add]
  have hderiv_y : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.1) ((u s).2.1) s := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ (q r).2.1)
        (ε * (Real.sinh ψ * Real.cosh s + Real.cosh ψ * Real.sinh s)) s :=
      (((Real.hasDerivAt_sinh s).const_mul (Real.sinh ψ)).add
        (((Real.hasDerivAt_cosh s).sub_const 1).const_mul (Real.cosh ψ))).const_mul ε
    refine hd.congr_deriv ?_
    dsimp only [u]
    rw [Real.sinh_add]
  have hz_vel_eq : ∀ s : ℝ,
      -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2 =
        (ε ^ 2 / 2) * (Real.cosh s + 1) := by
    intro s
    have hcs_ψ := Real.cosh_sq_sub_sinh_sq ψ
    have hcs_s := Real.cosh_sq_sub_sinh_sq s
    dsimp only [q, u]
    rw [Real.cosh_add, Real.sinh_add]
    linear_combination (ε ^ 2 / 2) * (Real.cosh s - 1) * hcs_ψ -
      (ε ^ 2 / 2) * (Real.cosh ψ ^ 2 - Real.sinh ψ ^ 2) * hcs_s
  have hderiv_z : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.2)
      (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) s := fun s ↦ by
    rw [hz_vel_eq s]
    exact (((Real.hasDerivAt_sinh s).add (hasDerivAt_id s)).const_mul (ε ^ 2 / 2)).congr_deriv
      (by ring)
  have hcont_u : Continuous u := by dsimp only [u]; fun_prop
  have hcont_zvel : Continuous (fun s ↦
      -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) := by
    simp_rw [hz_vel_eq]; fun_prop
  have hq0 : q 0 = heisOne := by ext <;> simp [q, heisOne_def]
  have hsum_τ : (q τ).1 + (q τ).2.1 = x₁ + y₁ := by
    have hψ_add : Real.cosh ψ + Real.sinh ψ = Real.exp ψ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hτ_add : Real.sinh τ + Real.cosh τ - 1 = Real.exp τ - 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    have hfac : (q τ).1 + (q τ).2.1 =
        ε * (Real.cosh ψ + Real.sinh ψ) * (Real.sinh τ + Real.cosh τ - 1) := by
      dsimp only [q]; ring
    rw [hfac, hψ_add, hτ_add, hexp_ψ]
    field_simp [hε.ne', hexp_τ_sub_pos.ne']
  have hprod_τ : ((q τ).1 + (q τ).2.1) * ((q τ).1 - (q τ).2.1) = (x₁ + y₁) * (x₁ - y₁) := by
    have hcs_ψ := Real.cosh_sq_sub_sinh_sq ψ
    have hcs_τ := Real.cosh_sq_sub_sinh_sq τ
    have hfac : ((q τ).1 + (q τ).2.1) * ((q τ).1 - (q τ).2.1) =
        ε ^ 2 * (Real.cosh ψ ^ 2 - Real.sinh ψ ^ 2) *
          (Real.sinh τ ^ 2 - (Real.cosh τ - 1) ^ 2) := by
      dsimp only [q]; ring
    have hτ_id : Real.sinh τ ^ 2 - (Real.cosh τ - 1) ^ 2 = 2 * w := by
      linear_combination -hcs_τ + 2 * hcosh_τ
    rw [hfac, hcs_ψ, mul_one, hτ_id]
    dsimp only [w]
    field_simp [hε.ne']
    ring
  have hsub_τ : (q τ).1 - (q τ).2.1 = x₁ - y₁ := by
    rw [hsum_τ] at hprod_τ
    exact mul_left_cancel₀ hadd_pos.ne' hprod_τ
  have hqτ : q τ = (x₁, y₁, firstBoundaryProfile ε x₁ y₁) := by
    ext
    · linarith
    · linarith
    · rw [firstBoundaryProfile_def]
  refine ⟨τ, q, u, ?_, hq0, hqτ⟩
  exact
    { nonneg_time := hτ_pos.le
      continuousOn_q := (by dsimp only [q]; fun_prop : Continuous q).continuousOn
      bounded_u := isCompact_Icc.exists_bound_of_continuousOn hcont_u.continuousOn
      integrable_u1 := (continuous_fst.comp hcont_u).intervalIntegrable 0 τ
      integrable_u2 := (continuous_fst.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 τ
      integrable_u3 := (continuous_snd.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 τ
      integrable_z_vel := hcont_zvel.intervalIntegrable 0 τ
      integral_x := fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_x s)
          ((continuous_fst.comp hcont_u).intervalIntegrable 0 t)]
        simp [q]
      integral_y := fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_y s)
          ((continuous_fst.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 t)]
        simp [q]
      integral_z := fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_z s)
          (hcont_zvel.intervalIntegrable 0 t)]
        simp [q]
      ae_mem_U := Eventually.of_forall hu_mem }

/-- For `0 < ε`, the boundary surface `firstBoundarySurface ε` is filled by abnormal
(lightlike) admissible trajectories from `q₀ = (0, 0, 0)`, so
`firstBoundarySurface ε ⊆ firstAttainableSet ε`. -/
theorem firstBoundarySurface_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    firstBoundarySurface ε ⊆ firstAttainableSet ε := by
  rintro ⟨x₁, y₁, z₁⟩ hq
  rw [mem_firstBoundarySurface_iff] at hq
  obtain ⟨hxy, hz_abs⟩ := hq
  dsimp only at hxy hz_abs
  have hx_nonneg : 0 ≤ x₁ := (abs_nonneg y₁).trans hxy
  rcases hxy.eq_or_lt with hedge | hstrict
  · have hprof0 : firstBoundaryProfile ε x₁ y₁ = 0 :=
      (firstBoundaryProfile_eq_zero_iff hε hxy).mpr hedge.symm
    have hz0 : z₁ = 0 := abs_eq_zero.mp (hz_abs.trans hprof0)
    rcases (abs_eq hx_nonneg).mp hedge with hy_pos | hy_neg
    · refine ⟨x₁, fun t ↦ firstFlatExtremal (-1) 1 t, fun _ ↦ (1, 1, 0),
        isAdmissibleTrajectory_lightlikeRay (by norm_num) hx_nonneg,
        firstFlatExtremal_zero _ _, ?_⟩
      ext <;> simp [hy_pos, hz0]
    · refine ⟨x₁, fun t ↦ firstFlatExtremal (-1) (-1) t, fun _ ↦ (1, -1, 0),
        isAdmissibleTrajectory_lightlikeRay (by norm_num) hx_nonneg,
        firstFlatExtremal_zero _ _, ?_⟩
      ext <;> simp [hy_neg, hz0]
  · rcases abs_eq (firstBoundaryProfile_nonneg ε hxy) |>.mp hz_abs with hz_pos | hz_neg
    · simpa [hz_pos] using upperBoundarySurface_subset_firstAttainableSet hε hstrict
    · have hstrict_neg : |-y₁| < x₁ := by simpa [abs_neg] using hstrict
      obtain ⟨T, q, u, hadm, hq0, hqT⟩ :=
        upperBoundarySurface_subset_firstAttainableSet hε hstrict_neg
      rw [firstBoundaryProfile_neg_right] at hqT
      refine ⟨T, fun t ↦ ((q t).1, -(q t).2.1, -(q t).2.2),
        fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2), hadm.reflect_yz, ?_, ?_⟩
      · ext <;> simp [hq0]
      · ext <;> simp [hqT, hz_neg]

/-! ### 2. Interior Decomposition and Theorem 2 (`th:attain`) -/

/-- For `0 < ε`, the open upper domain `D_+` is contained in `firstAttainableSet ε`, realized
by normal extremal trajectories via global bijectivity of `firstExpTau` (Proposition 4). -/
theorem firstPositiveDomain_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    firstPositiveDomain ε ⊆ firstAttainableSet ε := by
  intro q hq
  rw [mem_firstPositiveDomain_iff] at hq
  have hq_tgt : q ∈ firstExpPosTarget ε := by
    rw [mem_firstExpPosTarget_iff, ← firstBoundaryProfile_def]
    exact hq
  obtain ⟨ν, hν_dom, hν_eq⟩ := (firstExpTau_bijective_posTarget hε).surjOn hq_tgt
  rw [mem_firstExpDomain_iff] at hν_dom
  set T := ε * ν.2.2 / (Real.sinh ν.1 * Real.sin ν.2.1)
  have hsin_pos : 0 < Real.sin ν.2.1 :=
    Real.sin_pos_of_pos_of_lt_pi hν_dom.2.1.1 hν_dom.2.1.2
  have hT_pos : 0 < T :=
    div_pos (mul_pos hε hν_dom.2.2) (mul_pos (Real.sinh_pos_iff.mpr hν_dom.1) hsin_pos)
  obtain ⟨u, hadm, hq0, _⟩ := exists_admissible_firstExp hε ν.1 ν.2.1 hT_pos.le
  refine ⟨T, fun t ↦ firstExp ε ν.1 ν.2.1 t, u, hadm, hq0, ?_⟩
  change firstExp ε ν.1 ν.2.1 (ε * ν.2.2 / (Real.sinh ν.1 * Real.sin ν.2.1)) = q
  rw [← firstExpTau_def]
  exact hν_eq

/-- For `0 < ε`, the open lower domain `D_-` is contained in `firstAttainableSet ε` by the
reflection symmetry `(y, z) ↦ (-y, -z)` with `(u₂, u₃) ↦ (-u₂, -u₃)`. -/
theorem firstNegativeDomain_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    firstNegativeDomain ε ⊆ firstAttainableSet ε := by
  rintro ⟨x₁, y₁, z₁⟩ hq
  rw [mem_firstNegativeDomain_iff] at hq
  dsimp only at hq
  obtain ⟨T, q, u, hadm, hq0, hqT⟩ := firstPositiveDomain_subset_firstAttainableSet hε
    ((mem_firstPositiveDomain_iff (q := (x₁, -y₁, -z₁))).mpr
      ⟨by simpa [abs_neg] using hq.1, neg_pos.mpr hq.2.2, by
        dsimp only; rw [firstBoundaryProfile_neg_right]; linarith [hq.2.1]⟩)
  refine ⟨T, fun t ↦ ((q t).1, -(q t).2.1, -(q t).2.2),
    fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2), hadm.reflect_yz, ?_, ?_⟩
  · ext <;> simp [hq0]
  · ext <;> simp [hqT]

/-- For `0 < ε`, the horizontal causal slice `{q = (x, y, z) | |y| < x ∧ z = 0}` is contained
in `firstAttainableSet ε`, realized by flat normal extremals (`h₃ = 0`). -/
theorem firstZeroSlice_subset_firstAttainableSet {ε : ℝ} (_hε : 0 < ε) :
    {q : HeisVec | |q.2.1| < q.1 ∧ q.2.2 = 0} ⊆ firstAttainableSet ε := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨hxy, hz0⟩
  dsimp only at hxy hz0
  have hx_pos : 0 < x₁ := (abs_nonneg y₁).trans_lt hxy
  have hdiff_pos : 0 < x₁ ^ 2 - y₁ ^ 2 := by
    rw [← sq_abs y₁]
    nlinarith [abs_nonneg y₁]
  set T := √(x₁ ^ 2 - y₁ ^ 2)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr hdiff_pos
  have hT_sq : T ^ 2 = x₁ ^ 2 - y₁ ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hT_le_x : T ≤ x₁ := by
    have : T ^ 2 ≤ x₁ ^ 2 := by linarith [sq_nonneg y₁]
    nlinarith
  have hratio_ge_one : 1 ≤ x₁ / T := (one_le_div hT_pos).mpr hT_le_x
  set θ := Real.arcosh (x₁ / T)
  have hθ_nonneg : 0 ≤ θ := Real.arcosh_nonneg hratio_ge_one
  have hcosh_θ : Real.cosh θ = x₁ / T := Real.cosh_arcosh hratio_ge_one
  have hsinh_θ : Real.sinh θ = |y₁| / T := by
    have hcs := Real.cosh_sq_sub_sinh_sq θ
    have hsh_nonneg : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.mpr hθ_nonneg
    have hsh_sq : Real.sinh θ ^ 2 = (|y₁| / T) ^ 2 := by
      rw [hcosh_θ] at hcs
      rw [div_pow, sq_abs]
      field_simp [hT_pos.ne'] at hcs ⊢
      linarith
    have habs_nonneg : 0 ≤ |y₁| / T := div_nonneg (abs_nonneg y₁) hT_pos.le
    nlinarith
  rcases le_total 0 y₁ with hy_nonneg | hy_neg
  · obtain ⟨hadm, hq0, _⟩ := isAdmissibleTrajectory_firstFlatExtremal_pos ε θ T hT_pos.le
    refine ⟨T, fun t ↦ firstFlatExtremal (-Real.cosh θ) (Real.sinh θ) t,
      fun _ ↦ (Real.cosh θ, Real.sinh θ, 0), hadm, hq0, ?_⟩
    ext
    · simp only [firstFlatExtremal_fst, neg_neg, hcosh_θ]
      exact div_mul_cancel₀ x₁ hT_pos.ne'
    · simp only [firstFlatExtremal_snd_fst, hsinh_θ, abs_of_nonneg hy_nonneg]
      exact div_mul_cancel₀ y₁ hT_pos.ne'
    · simp [hz0]
  · obtain ⟨hadm, hq0, _⟩ := isAdmissibleTrajectory_firstFlatExtremal_neg ε θ T hT_pos.le
    refine ⟨T, fun t ↦ firstFlatExtremal (-Real.cosh θ) (-Real.sinh θ) t,
      fun _ ↦ (Real.cosh θ, -Real.sinh θ, 0), hadm, hq0, ?_⟩
    ext
    · simp only [firstFlatExtremal_fst, neg_neg, hcosh_θ]
      exact div_mul_cancel₀ x₁ hT_pos.ne'
    · simp only [firstFlatExtremal_snd_fst, hsinh_θ, abs_of_nonpos hy_neg]
      field_simp [hT_pos.ne']
    · simp [hz0]

/-- For `0 < ε`, the entire invariant domain `D` is contained in `firstAttainableSet ε`. -/
theorem firstInvariantDomain_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    firstInvariantDomain ε ⊆ firstAttainableSet ε := by
  intro q hq
  rw [mem_firstInvariantDomain_iff] at hq
  rcases hq.2.eq_or_lt with hz_eq | hz_lt
  · exact firstBoundarySurface_subset_firstAttainableSet hε
      ((mem_firstBoundarySurface_iff).mpr ⟨hq.1, hz_eq⟩)
  · have hprof_pos : 0 < firstBoundaryProfile ε q.1 q.2.1 :=
      (abs_nonneg q.2.2).trans_lt hz_lt
    have hstrict : |q.2.1| < q.1 :=
      (firstBoundaryProfile_pos_iff hε hq.1).mp hprof_pos
    rcases lt_trichotomy q.2.2 0 with hz_neg | hz_zero | hz_pos
    · exact firstNegativeDomain_subset_firstAttainableSet hε
        ((mem_firstNegativeDomain_iff).mpr
          ⟨hstrict, by linarith [(abs_lt.mp hz_lt).1], hz_neg⟩)
    · exact firstZeroSlice_subset_firstAttainableSet hε ⟨hstrict, hz_zero⟩
    · exact firstPositiveDomain_subset_firstAttainableSet hε
        ((mem_firstPositiveDomain_iff).mpr
          ⟨hstrict, hz_pos, by rwa [abs_of_pos hz_pos] at hz_lt⟩)

/-- **Theorem 2 (`th:attain`)**: For `0 < ε`, the attainable set `𝒜` of the first Lorentzian
family from `q₀ = (0, 0, 0)` equals the invariant domain `D`. -/
theorem firstAttainableSet_eq_domain {ε : ℝ} (hε : 0 < ε) :
    firstAttainableSet ε = firstInvariantDomain ε :=
  Subset.antisymm (firstAttainableSet_subset_domain hε)
    (firstInvariantDomain_subset_firstAttainableSet hε)

/-- **Theorem 2 (`th:attain`, fixed-time version)**: For `0 < ε` and `0 < t₁`, the attainable
set `𝒜(t₁)` in exact time `t₁` equals `D`. -/
theorem firstAttainableSetAt_eq_domain {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁) :
    firstAttainableSetAt ε t₁ = firstInvariantDomain ε := by
  rw [firstAttainableSetAt_eq_firstAttainableSet ht₁]
  exact firstAttainableSet_eq_domain hε

/-! ### 3. Causal Past Attainable Set and Theorem 3 (`th:attain-`) -/

/-- Time-reversal / group-inverse symmetry between `firstPastAttainableSet ε` and
`firstAttainableSet ε`: `q ∈ 𝒜⁻` if and only if `q⁻¹ ∈ 𝒜`. -/
theorem mem_firstPastAttainableSet_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstPastAttainableSet ε ↔ heisInv q ∈ firstAttainableSet ε := by
  constructor
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul (heisInv q) (q_cur t), u,
      hadm.mul_left (heisInv q), ?_, ?_⟩
    · simp [h0]
    · simp [ht₁]
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul q (q_cur t), u,
      hadm.mul_left q, ?_, ?_⟩
    · simp [h0]
    · simp [ht₁]

/-- **Theorem 3 (`th:attain-`)**: For `0 < ε`, the causal past attainable set `𝒜⁻` from
`q₀ = (0, 0, 0)` is
`𝒜⁻ = {(x, y, z) ∈ M | |y| ≤ -x ∧ |z| ≤ φ_ε(-x, -y)}`.

Note: `lor_heis2.tex` (Section 2.6, line 484) prints `x ≤ y` instead of `x ≤ -|y|`
(equivalently `|y| ≤ -x`), which is a typographical slip since `𝒜⁻ = (𝒜)⁻¹ = -𝒜`. -/
theorem firstPastAttainableSet_eq {ε : ℝ} (hε : 0 < ε) :
    firstPastAttainableSet ε =
      {q : HeisVec | |q.2.1| ≤ -q.1 ∧
        |q.2.2| ≤ firstBoundaryProfile ε (-q.1) (-q.2.1)} := by
  ext q
  rw [mem_firstPastAttainableSet_iff, firstAttainableSet_eq_domain hε,
    mem_firstInvariantDomain_iff]
  simp

/-- Equivalent form of Theorem 3 (`th:attain-`) using `φ_ε(x, y) = φ_ε(-x, -y)`. -/
theorem firstPastAttainableSet_eq' {ε : ℝ} (hε : 0 < ε) :
    firstPastAttainableSet ε =
      {q : HeisVec | |q.2.1| ≤ -q.1 ∧
        |q.2.2| ≤ firstBoundaryProfile ε q.1 q.2.1} := by
  rw [firstPastAttainableSet_eq hε]
  ext q
  simp

/-! ### 4. Attainable Sets from an Arbitrary Point `q₁` and Theorem 4 (`th:Aq1`) -/

/-- Left-translation characterization of `firstAttainableSetFrom ε q₁`:
`q ∈ 𝒜_{q₁}` if and only if `q₁⁻¹ · q ∈ 𝒜`. -/
theorem mem_firstAttainableSetFrom_iff {ε : ℝ} {q₁ q : HeisVec} :
    q ∈ firstAttainableSetFrom ε q₁ ↔ heisMul (heisInv q₁) q ∈ firstAttainableSet ε := by
  constructor
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul (heisInv q₁) (q_cur t), u,
      hadm.mul_left (heisInv q₁), ?_, ?_⟩
    · simp [h0]
    · simp [ht₁]
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul q₁ (q_cur t), u,
      hadm.mul_left q₁, ?_, ?_⟩
    · simp [h0]
    · simp [ht₁, ← heisMul_assoc]

/-- Set-image form `𝒜_{q₁} = q₁ · 𝒜` of left-invariance for forward attainable sets. -/
theorem firstAttainableSetFrom_eq_image_heisMul (ε : ℝ) (q₁ : HeisVec) :
    firstAttainableSetFrom ε q₁ = (fun p ↦ heisMul q₁ p) '' firstAttainableSet ε := by
  ext q
  simp only [mem_firstAttainableSetFrom_iff, mem_image]
  constructor
  · intro hmem
    exact ⟨heisMul (heisInv q₁) q, hmem, by simp [← heisMul_assoc]⟩
  · rintro ⟨p, hp, rfl⟩
    simpa [← heisMul_assoc] using hp

/-- Left-translation characterization of `firstPastAttainableSetFrom ε q₁`:
`q ∈ 𝒜_{q₁}⁻` if and only if `q₁⁻¹ · q ∈ 𝒜⁻`. -/
theorem mem_firstPastAttainableSetFrom_iff {ε : ℝ} {q₁ q : HeisVec} :
    q ∈ firstPastAttainableSetFrom ε q₁ ↔
      heisMul (heisInv q₁) q ∈ firstPastAttainableSet ε := by
  constructor
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul (heisInv q₁) (q_cur t), u,
      hadm.mul_left (heisInv q₁), ?_, ?_⟩
    · simp [h0]
    · simp [ht₁]
  · rintro ⟨t₁, q_cur, u, hadm, h0, ht₁⟩
    refine ⟨t₁, fun t ↦ heisMul q₁ (q_cur t), u,
      hadm.mul_left q₁, ?_, ?_⟩
    · simp [h0, ← heisMul_assoc]
    · simp [ht₁]

/-- Set-image form `𝒜_{q₁}⁻ = q₁ · 𝒜⁻` of left-invariance for backward attainable sets. -/
theorem firstPastAttainableSetFrom_eq_image_heisMul (ε : ℝ) (q₁ : HeisVec) :
    firstPastAttainableSetFrom ε q₁ = (fun p ↦ heisMul q₁ p) '' firstPastAttainableSet ε := by
  ext q
  simp only [mem_firstPastAttainableSetFrom_iff, mem_image]
  constructor
  · intro hmem
    exact ⟨heisMul (heisInv q₁) q, hmem, by simp [← heisMul_assoc]⟩
  · rintro ⟨p, hp, rfl⟩
    simpa [← heisMul_assoc] using hp

/-- **Theorem 4 (`th:Aq1`, forward attainable set)**: For `0 < ε` and `q₁ = (x₁, y₁, z₁) ∈ M`,
`𝒜_{q₁} = q₁ · 𝒜 = {(x, y, z) ∈ M | |y - y₁| ≤ x - x₁ ∧
  |z - z₁ - (x₁ y - x y₁)/2| ≤ φ_ε(x - x₁, y - y₁)}`. -/
theorem firstAttainableSetFrom_eq {ε : ℝ} (hε : 0 < ε) (q₁ : HeisVec) :
    firstAttainableSetFrom ε q₁ =
      {q : HeisVec | |q.2.1 - q₁.2.1| ≤ q.1 - q₁.1 ∧
        |q.2.2 - q₁.2.2 - (q₁.1 * q.2.1 - q.1 * q₁.2.1) / 2| ≤
          firstBoundaryProfile ε (q.1 - q₁.1) (q.2.1 - q₁.2.1)} := by
  ext q
  rw [mem_firstAttainableSetFrom_iff, firstAttainableSet_eq_domain hε,
    mem_firstInvariantDomain_iff]
  have h1 : (heisMul (heisInv q₁) q).1 = q.1 - q₁.1 := by simp; ring
  have h2 : (heisMul (heisInv q₁) q).2.1 = q.2.1 - q₁.2.1 := by simp; ring
  have h3 : (heisMul (heisInv q₁) q).2.2 =
      q.2.2 - q₁.2.2 - (q₁.1 * q.2.1 - q.1 * q₁.2.1) / 2 := by
    simp; ring
  rw [h1, h2, h3]
  rfl

/-- **Theorem 4 (`th:Aq1`, causal past attainable set)**: For `0 < ε` and
`q₁ = (x₁, y₁, z₁) ∈ M`,
`𝒜_{q₁}⁻ = q₁ · 𝒜⁻ = {(x, y, z) ∈ M | |y - y₁| ≤ -(x - x₁) ∧
  |z - z₁ - (x₁ y - x y₁)/2| ≤ φ_ε(x - x₁, y - y₁)}`. -/
theorem firstPastAttainableSetFrom_eq {ε : ℝ} (hε : 0 < ε) (q₁ : HeisVec) :
    firstPastAttainableSetFrom ε q₁ =
      {q : HeisVec | |q.2.1 - q₁.2.1| ≤ -(q.1 - q₁.1) ∧
        |q.2.2 - q₁.2.2 - (q₁.1 * q.2.1 - q.1 * q₁.2.1) / 2| ≤
          firstBoundaryProfile ε (q.1 - q₁.1) (q.2.1 - q₁.2.1)} := by
  ext q
  rw [mem_firstPastAttainableSetFrom_iff, firstPastAttainableSet_eq' hε]
  have h1 : (heisMul (heisInv q₁) q).1 = q.1 - q₁.1 := by simp; ring
  have h2 : (heisMul (heisInv q₁) q).2.1 = q.2.1 - q₁.2.1 := by simp; ring
  have h3 : (heisMul (heisInv q₁) q).2.2 =
      q.2.2 - q₁.2.2 - (q₁.1 * q.2.1 - q.1 * q₁.2.1) / 2 := by
    simp; ring
  dsimp only [mem_ofPred_eq]
  rw [h1, h2, h3]

end Papers.arxiv_2511_19140
