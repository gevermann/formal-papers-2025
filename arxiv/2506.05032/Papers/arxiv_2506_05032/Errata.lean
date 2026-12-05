module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05032.AccuracyAndSmoothing

/-!
# Counterexamples for Compiled-Source Discrepancies

This module formalizes compiling counterexamples on the actual synthetic-model distributions and
objectives for the three compiled-source discrepancies documented in
`README.md#formalization-notes` for Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and
Understanding Cross-Class Features in Adversarial Training"* (`arXiv:2506.05032v1`):

1. **Missing upper bound condition in `\label{th:kd}` (`4_Theoretical.tex:83–87`,
   `proof.tex:261–283`)**:
   - `Papers.arxiv_2506_05032.erratum1_lsThreshold_counterexample`: refutes the unguarded claim
     $\epsilon_1 \in (0, \mu / 2)$ and collapse $w_2^{\mathrm{LS}}(\epsilon) = 0$ on
     $(\epsilon_1, \mu / 2)$ at $(\mu, \sigma, \lambda, \beta) = (4, \sqrt{\pi}, 1, 1/4)$.
2. **Coordinate-difference variance under $\hat{\mathcal{D}}_y$ (`proof.tex:240–241`)**:
   - `Papers.arxiv_2506_05032.erratum2_advDist_diff_variance_ne_two_sigma_sq`: proves that
     coordinate differences under $\hat{\mathcal{D}}_y$ have law
     $\mathcal{N}(\mu - 2\epsilon, \sigma^2)$ and never $\mathcal{N}(\mu - 2\epsilon, 2\sigma^2)$
     for $\sigma > 0$.
3. **Outer perturbation-max nesting and $w_1$ sign misprint in label-smoothed risk
   (`4_Theoretical.tex:71,76`, `proof.tex:257,270`)**:
   - `Papers.arxiv_2506_05032.erratum3_ls_nested_max_strict_lt` and
     `Papers.arxiv_2506_05032.erratum3_ls_w1_coeff_sign_counterexample`: witness the outer-max
     nesting discrepancy and the missing minus sign on $(1 - \beta)\mu$ in the expanded $w_1$
     coefficient.

## Main declarations

- `Papers.arxiv_2506_05032.erratum1_lsThreshold_counterexample`,
  `Papers.arxiv_2506_05032.erratum2_advDist_diff_variance_ne_two_sigma_sq`,
  `Papers.arxiv_2506_05032.erratum3_ls_nested_max_strict_lt`,
  `Papers.arxiv_2506_05032.erratum3_ls_w1_coeff_sign_counterexample`.

## Source correspondence

- Section 4.2 & Appendix E.3–E.4 (`proof.tex`):
  `erratum1_lsThreshold_counterexample`, `erratum2_advDist_diff_variance_ne_two_sigma_sq`,
  `erratum3_ls_nested_max_strict_lt`, `erratum3_ls_w1_coeff_sign_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2506_05032

/-! ### Counterexamples for compiled-source discrepancies -/

section CompiledSourceErrata

/-- At `μ = 4, σ = √π, lam = 1, β = 1 / 4`, all standing hypotheses (`0 < μ`, `0 < σ < √π * μ`,
`0 < lam`, `0 < β < 1 / 3`) hold, yet `lsThreshold μ σ β = 13 / 6 > μ / 2`, every
`ε ∈ (0, μ / 2)` yields `0 < lsOptW2 μ σ β lam ε`, and no threshold `ε₁ ∈ (0, μ / 2)` can make
the constrained minimizer satisfy `w₂ = 0` on `(ε₁, μ / 2)`. -/
theorem erratum1_lsThreshold_counterexample :
    let μ : ℝ := 4
    let σ : ℝ := √π
    let lam : ℝ := 1
    let β : ℝ := 1 / 4
    (0 < μ ∧ 0 < σ ∧ σ < √π * μ ∧ 0 < lam ∧ 0 < β ∧ β < 1 / 3) ∧
    lsThreshold μ σ β = 13 / 6 ∧
    μ / 2 < lsThreshold μ σ β ∧
    (∀ ε ∈ Set.Ioo 0 (μ / 2), 0 < lsOptW2 μ σ β lam ε) ∧
    ¬ ∃ ε₁ ∈ Set.Ioo (0 : ℝ) (μ / 2),
      ∀ ε ∈ Set.Ioo ε₁ (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → w₂ = 0 := by
  intro μ σ lam β
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hdiv : σ / √π = 1 := div_self hpi.ne'
  have hσ_lt : σ < √π * μ := by
    change √π < √π * 4
    linarith
  have hth : lsThreshold μ σ β = 13 / 6 := by
    rw [lsThreshold_def, hdiv]
    norm_num [μ, β]
  have hgt : μ / 2 < lsThreshold μ σ β := by
    rw [hth]
    norm_num [μ]
  have hpos : ∀ ε ∈ Set.Ioo 0 (μ / 2), 0 < lsOptW2 μ σ β lam ε := by
    intro ε hε
    exact (lsOptW2_pos_iff (by norm_num [β]) one_pos).mpr (hε.2.trans hgt)
  refine ⟨⟨by norm_num [μ], hpi, hσ_lt, one_pos, by norm_num [β], by norm_num [β]⟩,
    hth, hgt, hpos, ?_⟩
  rintro ⟨ε₁, hε₁, hw_zero⟩
  have hε_in1 : (ε₁ + μ / 2) / 2 ∈ Set.Ioo ε₁ (μ / 2) :=
    ⟨by linarith [hε₁.2], by linarith [hε₁.2]⟩
  have hε_in0 : (ε₁ + μ / 2) / 2 ∈ Set.Ioo 0 (μ / 2) :=
    ⟨by linarith [hε₁.1, hε₁.2], by linarith [hε₁.2]⟩
  have hmin : IsMinOn
      (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ((ε₁ + μ / 2) / 2) p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (lsOptW1 μ β lam ((ε₁ + μ / 2) / 2), lsOptW2 μ σ β lam ((ε₁ + μ / 2) / 2)) :=
    (isMinOn_lsRisk_iff μ hpi.le one_pos hε_in0.1.le
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  have hz := hw_zero ((ε₁ + μ / 2) / 2) hε_in1 _ _ (le_max_right _ 0) (le_max_right _ 0) hmin
  exact (hpos ((ε₁ + μ / 2) / 2) hε_in0).ne' hz

/-- Under the adversarial distribution `advDist μ ⟨σ ^ 2, _⟩ ε y` with `0 < σ` and `y' ≠ y`, both
differences `x (Sum.inl y) - x (Sum.inl y')` and `x (Sum.inr y') - x (Sum.inr y)` follow
`gaussianReal (μ - 2 * ε) ⟨σ ^ 2, _⟩` and not `gaussianReal (μ - 2 * ε) ⟨2 * σ ^ 2, _⟩`. -/
theorem erratum2_advDist_diff_variance_ne_two_sigma_sq (μ ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {y y' : Fin 3} (hy : y' ≠ y) :
    let v₁ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let v₂ : ℝ≥0 := ⟨2 * σ ^ 2, by positivity⟩
    HasLaw (fun x : Sample ↦ x (Sum.inl y) - x (Sum.inl y'))
        (gaussianReal (μ - 2 * ε) v₁) (advDist μ v₁ ε y) ∧
    ¬ HasLaw (fun x : Sample ↦ x (Sum.inl y) - x (Sum.inl y'))
        (gaussianReal (μ - 2 * ε) v₂) (advDist μ v₁ ε y) ∧
    HasLaw (fun x : Sample ↦ x (Sum.inr y') - x (Sum.inr y))
        (gaussianReal (μ - 2 * ε) v₁) (advDist μ v₁ ε y) ∧
    ¬ HasLaw (fun x : Sample ↦ x (Sum.inr y') - x (Sum.inr y))
        (gaussianReal (μ - 2 * ε) v₂) (advDist μ v₁ ε y) := by
  intro v₁ v₂
  have hv_ne : v₁ ≠ v₂ := by
    intro h
    have hval : (v₁ : ℝ) = (v₂ : ℝ) := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    change σ ^ 2 = 2 * σ ^ 2 at hval
    have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  have hE : HasLaw (fun x : Sample ↦ x (Sum.inl y) - x (Sum.inl y'))
      (gaussianReal (μ - 2 * ε) v₁) (advDist μ v₁ ε y) := by
    have hne : Sum.inl y ≠ (Sum.inl y' : FeatureIdx) := fun h ↦ hy (Sum.inl.inj h).symm
    have hind := (iIndepFun_eval_advDist μ v₁ ε y).indepFun hne
    have h1 : HasLaw (fun x : Sample ↦ x (Sum.inl y)) (gaussianReal (μ - ε) v₁)
        (advDist μ v₁ ε y) := by
      simpa [advCoordLaw_def] using hasLaw_eval_advDist μ v₁ ε y (Sum.inl y)
    have h2 : HasLaw (fun x : Sample ↦ x (Sum.inl y')) (gaussianReal ε 0)
        (advDist μ v₁ ε y) := by
      simpa [advCoordLaw_def, hy] using hasLaw_eval_advDist μ v₁ ε y (Sum.inl y')
    have hsub := hind.hasLaw_sub_gaussianReal h1 h2
    rwa [show (μ - ε) - ε = μ - 2 * ε by ring, add_zero] at hsub
  have hC : HasLaw (fun x : Sample ↦ x (Sum.inr y') - x (Sum.inr y))
      (gaussianReal (μ - 2 * ε) v₁) (advDist μ v₁ ε y) := by
    have hne : Sum.inr y' ≠ (Sum.inr y : FeatureIdx) := fun h ↦ hy (Sum.inr.inj h)
    have hind := (iIndepFun_eval_advDist μ v₁ ε y).indepFun hne
    have h1 : HasLaw (fun x : Sample ↦ x (Sum.inr y')) (gaussianReal (μ - ε) v₁)
        (advDist μ v₁ ε y) := by
      simpa [advCoordLaw_def, hy] using hasLaw_eval_advDist μ v₁ ε y (Sum.inr y')
    have h2 : HasLaw (fun x : Sample ↦ x (Sum.inr y)) (gaussianReal ε 0)
        (advDist μ v₁ ε y) := by
      simpa [advCoordLaw_def] using hasLaw_eval_advDist μ v₁ ε y (Sum.inr y)
    have hsub := hind.hasLaw_sub_gaussianReal h1 h2
    rwa [show (μ - ε) - ε = μ - 2 * ε by ring, add_zero] at hsub
  refine ⟨hE, fun hE2 ↦ ?_, hC, fun hC2 ↦ ?_⟩
  · exact hv_ne (gaussianReal_ext_iff.mp (hE.map_eq.symm.trans hE2.map_eq)).2
  · exact hv_ne (gaussianReal_ext_iff.mp (hC.map_eq.symm.trans hC2.map_eq)).2

private lemma sup'_otherClasses_zero (f : Fin 3 → ℝ) :
    (otherClasses 0).sup' (otherClasses_nonempty 0) f = max (f 1) (f 2) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (otherClasses_nonempty 0) f fun j hj ↦ ?_
    have hj_pair : j = 1 ∨ j = 2 := by simpa [otherClasses_eq_pair 0] using hj
    rcases hj_pair with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' f (by simp))
      (Finset.le_sup' f (by simp))

/-- At `β = 1 / 6, w₁ = 1, w₂ = 0, ε = 1 / 2, i = 0, x = 0`, `lsSampleLoss` equals `3 / 4`,
strictly below both the coupled outer-perturbed objective at `δCoupled ∈ closedBall 0 (1 / 2)`
(`5 / 6`) and the independent nested-perturbed objective at `δIndep ∈ closedBall 0 (1 / 2)`
(`11 / 12`). -/
theorem erratum3_ls_nested_max_strict_lt :
    let δCoupled : Sample
      | Sum.inl 0 => -(1 / 2 : ℝ)
      | Sum.inl 1 => 1 / 2
      | Sum.inl 2 => -(1 / 2 : ℝ)
      | Sum.inr _ => 0
    let δIndep : Sample
      | Sum.inl _ => -(1 / 2 : ℝ)
      | Sum.inr _ => 0
    δCoupled ∈ Metric.closedBall (0 : Sample) (1 / 2) ∧
    δIndep ∈ Metric.closedBall (0 : Sample) (1 / 2) ∧
    lsSampleLoss (1 / 6) 1 0 (1 / 2) 0 0 = 3 / 4 ∧
    (1 - (1 / 6 : ℝ)) * marginMax 1 0 0 (0 + δCoupled) -
      ((1 / 6 : ℝ) / 2) * ∑ j ∈ otherClasses 0, logit 1 0 (0 + δCoupled) j = 5 / 6 ∧
    (1 - (1 / 6 : ℝ)) * advMarginMax 1 0 (1 / 2) 0 0 -
      ((1 / 6 : ℝ) / 2) * ∑ j ∈ otherClasses 0, logit 1 0 (0 + δIndep) j = 11 / 12 := by
  intro δCoupled δIndep
  have hC_mem : δCoupled ∈ Metric.closedBall (0 : Sample) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro k
    rcases k with j | j
    · fin_cases j <;> simp [δCoupled]
    · simp [δCoupled]
  have hI_mem : δIndep ∈ Metric.closedBall (0 : Sample) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
    intro k
    rcases k with j | j <;> simp [δIndep]
  have hadv : advMarginMax 1 0 (1 / 2) 0 0 = 1 := by
    rw [advMarginMax_eq zero_le_one le_rfl (by norm_num), marginMax_def, sup'_otherClasses_zero]
    simp only [zero_add]
    rw [logit_sub_eq 1 0 (worstCasePerturb (1 / 2) 0) (by decide : (1 : Fin 3) ≠ 0),
      logit_sub_eq 1 0 (worstCasePerturb (1 / 2) 0) (by decide : (2 : Fin 3) ≠ 0)]
    simp [worstCasePerturb_inl]
    norm_num
  have hsum_pair : ∀ s : Sample,
      ∑ j ∈ otherClasses 0, logit 1 0 s j = logit 1 0 s 1 + logit 1 0 s 2 := by
    intro s
    rw [otherClasses_eq_pair 0]
    simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hls : lsSampleLoss (1 / 6) 1 0 (1 / 2) 0 0 = 3 / 4 := by
    rw [lsSampleLoss_def, hadv, hsum_pair, zero_add, logit_def, logit_def]
    simp [worstCasePerturb_inl]
    norm_num
  have hcou : (1 - (1 / 6 : ℝ)) * marginMax 1 0 0 (0 + δCoupled) -
      ((1 / 6 : ℝ) / 2) * ∑ j ∈ otherClasses 0, logit 1 0 (0 + δCoupled) j = 5 / 6 := by
    rw [marginMax_def, sup'_otherClasses_zero, hsum_pair, zero_add]
    rw [logit_sub_eq 1 0 δCoupled (by decide : (1 : Fin 3) ≠ 0),
      logit_sub_eq 1 0 δCoupled (by decide : (2 : Fin 3) ≠ 0), logit_def, logit_def]
    simp [δCoupled]
    norm_num
  have hind : (1 - (1 / 6 : ℝ)) * advMarginMax 1 0 (1 / 2) 0 0 -
      ((1 / 6 : ℝ) / 2) * ∑ j ∈ otherClasses 0, logit 1 0 (0 + δIndep) j = 11 / 12 := by
    rw [hadv, hsum_pair, zero_add, logit_def, logit_def]
    simp [δIndep]
    norm_num
  exact ⟨hC_mem, hI_mem, hls, hcou, hind⟩

/-- At `μ = 2, σ = √π, lam = 1, β = 1 / 6, ε = 1 / 4`, the true linear coefficient
`-(1 - β) * μ + (2 - 3 * β) * ε = -31 / 24` disagrees with the printed positive-sign formula
`(1 - β) * μ + (2 - 3 * β) * ε = 49 / 24`, so the printed objective's nonnegative minimizer gives
`w₁ = 0` whereas `lsOptW1 μ β lam ε = 31 / 24 > 0`. -/
theorem erratum3_ls_w1_coeff_sign_counterexample :
    let μ : ℝ := 2
    let σ : ℝ := √π
    let lam : ℝ := 1
    let β : ℝ := 1 / 6
    let ε : ℝ := 1 / 4
    let printedRisk (w₁ w₂ : ℝ) : ℝ :=
      ((1 - β) * μ + (2 - 3 * β) * ε) * w₁ +
        ((1 - β) * (2 * ε + σ / √π) - μ) * w₂ + (lam / 2) * (w₁ ^ 2 + w₂ ^ 2)
    lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε 1 0 = -(19 / 24) ∧
    printedRisk 1 0 = 61 / 24 ∧
    lsOptW1 μ β lam ε = 31 / 24 ∧
    IsMinOn (fun p : ℝ × ℝ ↦ printedRisk p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (0, 3 / 4) ∧
    IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (31 / 24, 3 / 4) := by
  intro μ σ lam β ε printedRisk
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hdiv : σ / √π = 1 := div_self hpi.ne'
  have hls10 : lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε 1 0 = -(19 / 24) := by
    rw [lsRisk_eq_std μ hpi.le lam β zero_le_one le_rfl (by norm_num [ε]), hdiv]
    norm_num [μ, lam, β, ε]
  have hpr10 : printedRisk 1 0 = 61 / 24 := by
    dsimp only [printedRisk]
    rw [hdiv]
    norm_num [μ, lam, β, ε]
  have hw1 : lsOptW1 μ β lam ε = 31 / 24 := by
    rw [lsOptW1_def]
    norm_num [μ, lam, β, ε]
  have hw2 : lsOptW2 μ σ β lam ε = 3 / 4 := by
    rw [lsOptW2_def, hdiv]
    norm_num [μ, lam, β, ε]
  have hmin_pr : IsMinOn (fun p : ℝ × ℝ ↦ printedRisk p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (0, 3 / 4) := by
    refine isMinOn_iff.mpr fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.mp hp
    rw [Set.mem_Ici] at hp1 hp2
    have hcoeff1 : (1 - β) * μ + (2 - 3 * β) * ε = 49 / 24 := by norm_num [μ, β, ε]
    have hcoeff2 : (1 - β) * (2 * ε + σ / √π) - μ = -(3 / 4) := by
      rw [hdiv]; norm_num [β, ε, μ]
    dsimp only [printedRisk]
    rw [hcoeff1, hcoeff2]
    have hident :
        ((49 / 24) * p.1 + (-(3 / 4)) * p.2 + (lam / 2) * (p.1 ^ 2 + p.2 ^ 2)) -
          ((49 / 24) * 0 + (-(3 / 4)) * (3 / 4) + (lam / 2) * (0 ^ 2 + (3 / 4) ^ 2)) =
        (49 / 24) * p.1 + (1 / 2) * p.1 ^ 2 + (1 / 2) * (p.2 - 3 / 4) ^ 2 := by
      norm_num [lam]
      ring
    have hdiff_nonneg :
        0 ≤ ((49 / 24) * p.1 + (-(3 / 4)) * p.2 + (lam / 2) * (p.1 ^ 2 + p.2 ^ 2)) -
          ((49 / 24) * 0 + (-(3 / 4)) * (3 / 4) + (lam / 2) * (0 ^ 2 + (3 / 4) ^ 2)) := by
      rw [hident]
      positivity
    linarith
  have hmin_ls : IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (31 / 24, 3 / 4) := by
    rw [← hw1, ← hw2]
    exact (isMinOn_lsRisk_iff μ hpi.le one_pos (by norm_num [ε])
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  exact ⟨hls10, hpr10, hw1, hmin_pr, hmin_ls⟩

end CompiledSourceErrata

end Papers.arxiv_2506_05032
