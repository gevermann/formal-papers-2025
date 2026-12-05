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

public import Papers.arxiv_2506_05032.RobustThreshold

/-!
# Robust Classification Accuracy Monotonicity and Label-Smoothing Preservation

This module formalizes pairwise adversarial classification accuracy monotonicity and the
preservation of cross-class weights under label smoothing from Section 4.2 and Appendices E.3–E.4
of Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in
Adversarial Training"* (`arXiv:2506.05032v1`):

1. **Positivity tail monotonicity and pairwise robust accuracy**:
   - `Papers.arxiv_2506_05032.gaussian_add_smul_pos_strictMonoOn`: for independent
     $X, Y \sim \mathcal{N}(1, \sigma_1^2)$ with $\sigma_1 > 0$,
     $t \mapsto \Pr(X + t Y > 0)$ is strictly increasing on $[0, 1]$.
   - `Papers.arxiv_2506_05032.robustCorrect_event_eq`,
     `Papers.arxiv_2506_05032.robust_acc_strictMonoOn_of_var_pos`, and
     `Papers.arxiv_2506_05032.robust_acc_strictMonoOn`: exact reduction of pairwise adversarial
     correctness over `Metric.closedBall 0 ε` to `advDist` and strict monotonicity of pairwise
     robust classification accuracy in $w_2 \in [0, w_1]$ when $w_1 > 0$ and
     $\epsilon \in [0, \mu / 2)$.
2. **Label-smoothing threshold elevation and cross-class weight preservation**:
   - `Papers.arxiv_2506_05032.lsThreshold`, `Papers.arxiv_2506_05032.lsOptW1`,
     `Papers.arxiv_2506_05032.lsOptW2`, and `Papers.arxiv_2506_05032.isMinOn_lsRisk_iff`:
     unique constrained minimizer of `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0` and unconditional
     threshold classification (`lsOptW2_pos_iff`, `lsOptW2_eq_zero_iff`).
   - `Papers.arxiv_2506_05032.ls_threshold_theorem`: repaired form under the sharp condition
     $\beta \mu / (1 - \beta) < \sigma / \sqrt{\pi}$ ensuring $\epsilon_1 < \mu / 2$.
   - `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight`,
     `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight_of_lt`, and
     `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight_isMinOn`: strict inequality
     $w_2^*(\epsilon) < w_2^{\mathrm{LS}}(\epsilon)$ across $(0, \min(\epsilon_1, \mu / 2))$.

## Main declarations

- `Papers.arxiv_2506_05032.gaussian_add_smul_pos_strictMonoOn`,
  `Papers.arxiv_2506_05032.robustCorrect_event_eq`,
  `Papers.arxiv_2506_05032.robust_acc_strictMonoOn_of_var_pos`,
  `Papers.arxiv_2506_05032.robust_acc_strictMonoOn`.
- `Papers.arxiv_2506_05032.lsThreshold`, `Papers.arxiv_2506_05032.lsOptW1`,
  `Papers.arxiv_2506_05032.lsOptW2`,
  `Papers.arxiv_2506_05032.robustThreshold_lt_lsThreshold`,
  `Papers.arxiv_2506_05032.lsThreshold_lt_half_iff`,
  `Papers.arxiv_2506_05032.isMinOn_lsRisk_iff`,
  `Papers.arxiv_2506_05032.existsUnique_isMinOn_lsRisk`,
  `Papers.arxiv_2506_05032.lsOptW1_pos_of_lt`,
  `Papers.arxiv_2506_05032.lsOptW2_eq_of_lt`,
  `Papers.arxiv_2506_05032.lsOptW2_pos_iff`,
  `Papers.arxiv_2506_05032.lsOptW2_eq_zero_iff`,
  `Papers.arxiv_2506_05032.ls_threshold_theorem`,
  `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight`,
  `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight_of_lt`,
  `Papers.arxiv_2506_05032.ls_preserves_cross_class_weight_isMinOn`.

## Source correspondence

- Appendix E.3: `gaussian_add_smul_pos_strictMonoOn`.
- Section 4.2 & Appendix E.3: `robustCorrect_event_eq`,
  `robust_acc_strictMonoOn_of_var_pos`, `robust_acc_strictMonoOn`.
- Section 4.2 & Appendix E.4 (`\label{th:kd}`, Eq. (39)–(40)): `lsThreshold`, `lsOptW1`,
  `lsOptW2`, `lsThreshold_lt_half_iff`, `isMinOn_lsRisk_iff`, `lsOptW2_pos_iff`,
  `lsOptW2_eq_zero_iff`, `ls_threshold_theorem`.
- Section 4.2 & Appendix E.4 (`\label{th:kdc}`, Eq. (41)–(43)):
  `ls_preserves_cross_class_weight`, `ls_preserves_cross_class_weight_of_lt`,
  `ls_preserves_cross_class_weight_isMinOn`.

## Formalization Notes

- In Section 4.2 (`4_Theoretical.tex`, lines 83–87) and Appendix E.4
  (`proof.tex`, lines 261–283), `\label{th:kd}` asserts
  $\epsilon_1 \in (0, \mu / 2)$ and $w_2^{\mathrm{LS}}(\epsilon) = 0$ on $(\epsilon_1, \mu / 2)$
  without assuming $\beta \mu / (1 - \beta) < \sigma / \sqrt{\pi}$. We formalize both the
  unconditional threshold classification (`lsOptW2_pos_iff`, `lsOptW2_eq_zero_iff`) and the
  repaired statement under that sharp condition (`ls_threshold_theorem`).
- In Appendix E.3 (`proof.tex`, lines 240–241), the two coordinate
  differences under $\hat{\mathcal{D}}_1$ are written with variance $2\sigma^2$; their actual
  variance is $\sigma^2$, which `robust_acc_strictMonoOn` uses directly. (See
  `README.md#formalization-notes`.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Papers.arxiv_2506_05032

/-! ### Robust classification accuracy monotonicity -/

section AccuracyMonotonicity

/-- For independent `X, Y ~ gaussianReal 1 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩` with `0 < σ₁`, the probability
`t ↦ P.real {ω | 0 < X ω + t * Y ω}` is strictly increasing on `Set.Icc 0 1`. -/
theorem gaussian_add_smul_pos_strictMonoOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σ₁ : ℝ} (hσ : 0 < σ₁) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 1 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hY : HasLaw Y (gaussianReal 1 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    StrictMonoOn (fun t : ℝ ↦ P.real {ω | 0 < X ω + t * Y ω}) (Set.Icc 0 1) := by
  let v : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  exact hXY.strictMonoOn_measureReal_pos_add_smul_gaussianReal one_pos hv hX hY

/-- Exact pointwise equivalence between uniform adversarial logit dominance over
`Metric.closedBall 0 ε` and logit dominance at `worstCasePerturb ε y`, whenever `w₁, w₂, ε ≥ 0`
and `y' ≠ y`. -/
theorem robustCorrect_event_eq {w₁ w₂ ε : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hε : 0 ≤ ε)
    {y y' : Fin 3} (hy : y' ≠ y) :
    {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) ε,
        logit w₁ w₂ (x + δ) y' < logit w₁ w₂ (x + δ) y} =
      {x : Sample | logit w₁ w₂ (x + worstCasePerturb ε y) y' <
        logit w₁ w₂ (x + worstCasePerturb ε y) y} := by
  ext x
  constructor
  · intro h
    exact h (worstCasePerturb ε y) (worstCasePerturb_mem_closedBall hε y)
  · intro h δ hδ
    rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hδ
    have hk_le : ∀ k : FeatureIdx, |δ k| ≤ ε := fun k ↦ by
      simpa [Real.dist_eq] using hδ k
    have hE : (x (Sum.inl y) + worstCasePerturb ε y (Sum.inl y)) -
          (x (Sum.inl y') + worstCasePerturb ε y (Sum.inl y')) ≤
        (x (Sum.inl y) + δ (Sum.inl y)) - (x (Sum.inl y') + δ (Sum.inl y')) := by
      have h1 := (abs_le.mp (hk_le (Sum.inl y))).1
      have h2 := (abs_le.mp (hk_le (Sum.inl y'))).2
      simp only [worstCasePerturb_inl, ↓reduceIte, hy]
      linarith
    have hC : (x (Sum.inr y') + worstCasePerturb ε y (Sum.inr y')) -
          (x (Sum.inr y) + worstCasePerturb ε y (Sum.inr y)) ≤
        (x (Sum.inr y') + δ (Sum.inr y')) - (x (Sum.inr y) + δ (Sum.inr y)) := by
      have h1 := (abs_le.mp (hk_le (Sum.inr y'))).1
      have h2 := (abs_le.mp (hk_le (Sum.inr y))).2
      simp only [worstCasePerturb_inr, ↓reduceIte, hy]
      linarith
    have hdiff_le :
        logit w₁ w₂ (x + worstCasePerturb ε y) y - logit w₁ w₂ (x + worstCasePerturb ε y) y' ≤
          logit w₁ w₂ (x + δ) y - logit w₁ w₂ (x + δ) y' := by
      rw [logit_sub_eq w₁ w₂ (x + worstCasePerturb ε y) hy.symm,
        logit_sub_eq w₁ w₂ (x + δ) hy.symm]
      exact add_le_add (mul_le_mul_of_nonneg_left hE hw₁) (mul_le_mul_of_nonneg_left hC hw₂)
    exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr h) hdiff_le)

private lemma advDist_diff_indepFun (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (y y' : Fin 3) :
    IndepFun (fun x : Sample ↦ x (Sum.inl y) - x (Sum.inl y'))
      (fun x : Sample ↦ x (Sum.inr y') - x (Sum.inr y)) (advDist μ v ε y) := by
  let S : Finset FeatureIdx := {Sum.inl y, Sum.inl y'}
  let T : Finset FeatureIdx := {Sum.inr y', Sum.inr y}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hkS
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hkT
    rcases hkS with rfl | rfl <;> rcases hkT with h | h <;> cases h
  have hind := (iIndepFun_eval_advDist μ v ε y).indepFun_finset S T hdisj
    fun k ↦ measurable_pi_apply k
  let φ : (S → ℝ) → ℝ := fun f ↦ f ⟨Sum.inl y, by simp [S]⟩ - f ⟨Sum.inl y', by simp [S]⟩
  let ψ : (T → ℝ) → ℝ := fun f ↦ f ⟨Sum.inr y', by simp [T]⟩ - f ⟨Sum.inr y, by simp [T]⟩
  have hφ : Measurable φ := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hψ : Measurable ψ := (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact hind.comp hφ hψ

private lemma advDist_exclusive_diff_hasLaw (μ : ℝ) (v : ℝ≥0) (ε : ℝ) {y y' : Fin 3}
    (hy : y' ≠ y) :
    HasLaw (fun x : Sample ↦ x (Sum.inl y) - x (Sum.inl y'))
      (gaussianReal (μ - 2 * ε) v) (advDist μ v ε y) := by
  have hyy' : Sum.inl y ≠ (Sum.inl y' : FeatureIdx) := by
    intro h
    exact hy (Sum.inl.inj h).symm
  have hind : IndepFun (fun x : Sample ↦ x (Sum.inl y)) (fun x : Sample ↦ x (Sum.inl y'))
      (advDist μ v ε y) :=
    (iIndepFun_eval_advDist μ v ε y).indepFun hyy'
  have h1 : HasLaw (fun x : Sample ↦ x (Sum.inl y)) (gaussianReal (μ - ε) v)
      (advDist μ v ε y) := by
    simpa [advCoordLaw_def] using hasLaw_eval_advDist μ v ε y (Sum.inl y)
  have h2 : HasLaw (fun x : Sample ↦ x (Sum.inl y')) (gaussianReal ε 0) (advDist μ v ε y) := by
    simpa [advCoordLaw_def, hy] using hasLaw_eval_advDist μ v ε y (Sum.inl y')
  have hsub := hind.hasLaw_sub_gaussianReal h1 h2
  have hmean : (μ - ε) - ε = μ - 2 * ε := by ring
  have hvar : v + 0 = v := add_zero v
  rwa [hmean, hvar] at hsub

private lemma advDist_crossClass_diff_hasLaw (μ : ℝ) (v : ℝ≥0) (ε : ℝ) {y y' : Fin 3}
    (hy : y' ≠ y) :
    HasLaw (fun x : Sample ↦ x (Sum.inr y') - x (Sum.inr y))
      (gaussianReal (μ - 2 * ε) v) (advDist μ v ε y) := by
  have hy'y : Sum.inr y' ≠ (Sum.inr y : FeatureIdx) := by
    intro h
    exact hy (Sum.inr.inj h)
  have hind : IndepFun (fun x : Sample ↦ x (Sum.inr y')) (fun x : Sample ↦ x (Sum.inr y))
      (advDist μ v ε y) :=
    (iIndepFun_eval_advDist μ v ε y).indepFun hy'y
  have h1 : HasLaw (fun x : Sample ↦ x (Sum.inr y')) (gaussianReal (μ - ε) v)
      (advDist μ v ε y) := by
    simpa [advCoordLaw_def, hy] using hasLaw_eval_advDist μ v ε y (Sum.inr y')
  have h2 : HasLaw (fun x : Sample ↦ x (Sum.inr y)) (gaussianReal ε 0) (advDist μ v ε y) := by
    simpa [advCoordLaw_def] using hasLaw_eval_advDist μ v ε y (Sum.inr y)
  have hsub := hind.hasLaw_sub_gaussianReal h1 h2
  have hmean : (μ - ε) - ε = μ - 2 * ε := by ring
  have hvar : v + 0 = v := add_zero v
  rwa [hmean, hvar] at hsub

/-- General-variance pairwise adversarial accuracy monotonicity: for any positive variance `0 < v`,
`w₁ > 0`, and `0 ≤ ε < μ / 2`, the pairwise adversarial accuracy against `y' ≠ y` is strictly
increasing in `w₂ ∈ Set.Icc 0 w₁`. -/
theorem robust_acc_strictMonoOn_of_var_pos {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) {w₁ ε : ℝ}
    (hw₁ : 0 < w₁) (hε₀ : 0 ≤ ε) (hε_lt : ε < μ / 2) {y y' : Fin 3} (hy : y' ≠ y) :
    StrictMonoOn
      (fun w₂ : ℝ ↦ (classDist μ v y).real
        {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) ε,
          logit w₁ w₂ (x + δ) y' < logit w₁ w₂ (x + δ) y})
      (Set.Icc 0 w₁) := by
  let X : Sample → ℝ := fun x ↦ x (Sum.inl y) - x (Sum.inl y')
  let Y : Sample → ℝ := fun x ↦ x (Sum.inr y') - x (Sum.inr y)
  have hind : IndepFun X Y (advDist μ v ε y) := advDist_diff_indepFun μ v ε y y'
  have hX : HasLaw X (gaussianReal (μ - 2 * ε) v) (advDist μ v ε y) :=
    advDist_exclusive_diff_hasLaw μ v ε hy
  have hY : HasLaw Y (gaussianReal (μ - 2 * ε) v) (advDist μ v ε y) :=
    advDist_crossClass_diff_hasLaw μ v ε hy
  have hm : 0 < μ - 2 * ε := by linarith
  have hmono := hind.strictMonoOn_measureReal_pos_add_smul_gaussianReal hm hv hX hY
  have hrewrite : ∀ w₂ ∈ Set.Icc 0 w₁,
      (classDist μ v y).real
          {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) ε,
            logit w₁ w₂ (x + δ) y' < logit w₁ w₂ (x + δ) y} =
        (advDist μ v ε y).real {x' : Sample | 0 < X x' + (w₂ / w₁) * Y x'} := by
    intro w₂ hw₂
    rw [robustCorrect_event_eq hw₁.le hw₂.1 hε₀ hy]
    let S : Set Sample := {x' : Sample | 0 < X x' + (w₂ / w₁) * Y x'}
    have hXmeas : Measurable X := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hYmeas : Measurable Y := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hSmeas : MeasurableSet S :=
      measurableSet_lt measurable_const (hXmeas.add (hYmeas.const_mul (w₂ / w₁)))
    have hpre :
        {x : Sample | logit w₁ w₂ (x + worstCasePerturb ε y) y' <
            logit w₁ w₂ (x + worstCasePerturb ε y) y} =
          (fun x : Sample ↦ x + worstCasePerturb ε y) ⁻¹' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, X, Y]
      rw [← sub_pos, logit_sub_eq w₁ w₂ (x + worstCasePerturb ε y) hy.symm]
      have hfactor :
          w₁ * ((x + worstCasePerturb ε y) (Sum.inl y) -
              (x + worstCasePerturb ε y) (Sum.inl y')) +
            w₂ * ((x + worstCasePerturb ε y) (Sum.inr y') -
              (x + worstCasePerturb ε y) (Sum.inr y)) =
            w₁ * (((x + worstCasePerturb ε y) (Sum.inl y) -
                (x + worstCasePerturb ε y) (Sum.inl y')) +
              (w₂ / w₁) * ((x + worstCasePerturb ε y) (Sum.inr y') -
                (x + worstCasePerturb ε y) (Sum.inr y))) := by
        field_simp [hw₁.ne']
      rw [hfactor]
      exact mul_pos_iff_of_pos_left hw₁
    have hshift : Measurable (fun x : Sample ↦ x + worstCasePerturb ε y) :=
      measurable_id.add_const (worstCasePerturb ε y)
    rw [hpre, ← map_measureReal_apply hshift hSmeas,
      advDist_eq_map_add_worstCasePerturb μ v ε y]
  intro w₂ hw₂ w₂' hw₂' hlt
  dsimp only
  rw [hrewrite w₂ hw₂, hrewrite w₂' hw₂']
  have ht1 : w₂ / w₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw₂.1 hw₁.le, (div_le_one hw₁).mpr hw₂.2⟩
  have ht2 : w₂' / w₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw₂'.1 hw₁.le, (div_le_one hw₁).mpr hw₂'.2⟩
  exact hmono ht1 ht2 (div_lt_div_of_pos_right hlt hw₁)

/-- For any class `y : Fin 3`, distinct class `y' ≠ y`, `0 < σ`, `0 < w₁`, and `0 ≤ ε < μ / 2`, the
pairwise adversarial accuracy
`w₂ ↦ (classDist μ ⟨σ ^ 2, sq_nonneg σ⟩ y).real {x | ∀ δ ∈ closedBall 0 ε, ...}`
is strictly monotonically increasing on `Set.Icc 0 w₁`. -/
theorem robust_acc_strictMonoOn {μ σ w₁ ε : ℝ} (hσ : 0 < σ) (hw₁ : 0 < w₁) (hε₀ : 0 ≤ ε)
    (hε_lt : ε < μ / 2) {y y' : Fin 3} (hy : y' ≠ y) :
    StrictMonoOn
      (fun w₂ : ℝ ↦ (classDist μ ⟨σ ^ 2, sq_nonneg σ⟩ y).real
        {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) ε,
          logit w₁ w₂ (x + δ) y' < logit w₁ w₂ (x + δ) y})
      (Set.Icc 0 w₁) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  exact robust_acc_strictMonoOn_of_var_pos hv hw₁ hε₀ hε_lt hy

end AccuracyMonotonicity

/-! ### Label smoothing preserves cross-class features -/

section LabelSmoothing

/-- Critical threshold
$\epsilon_1 = \frac{1}{2}(\frac{\mu}{1 - \beta} - \frac{\sigma}{\sqrt{\pi}})$
governing vanishing vs positivity of the optimal label-smoothed cross-class weight
$w_2^{\mathrm{LS}}(\epsilon)$. -/
noncomputable def lsThreshold (μ σ β : ℝ) : ℝ :=
  (μ / (1 - β) - σ / √π) / 2

/-- Definitional expansion of `lsThreshold`. -/
lemma lsThreshold_def (μ σ β : ℝ) :
    lsThreshold μ σ β = (μ / (1 - β) - σ / √π) / 2 :=
  rfl

/-- Unique optimal class-specific weight `w₁^{LS}` minimizing `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`
for `lam > 0` and `ε ≥ 0`. -/
noncomputable def lsOptW1 (μ β lam ε : ℝ) : ℝ :=
  max (((1 - β) * μ - (2 - 3 * β) * ε) / lam) 0

/-- Definitional expansion of `lsOptW1`. -/
lemma lsOptW1_def (μ β lam ε : ℝ) :
    lsOptW1 μ β lam ε = max (((1 - β) * μ - (2 - 3 * β) * ε) / lam) 0 :=
  rfl

/-- Unique optimal cross-class weight `w₂^{LS}` minimizing `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`
for `lam > 0`, `σ ≥ 0`, and `ε ≥ 0`. -/
noncomputable def lsOptW2 (μ σ β lam ε : ℝ) : ℝ :=
  max ((μ - (1 - β) * (2 * ε + σ / √π)) / lam) 0

/-- Definitional expansion of `lsOptW2`. -/
lemma lsOptW2_def (μ σ β lam ε : ℝ) :
    lsOptW2 μ σ β lam ε = max ((μ - (1 - β) * (2 * ε + σ / √π)) / lam) 0 :=
  rfl

/-- For `0 < μ` and `0 < β < 1`, the label-smoothed threshold strictly exceeds `robustThreshold`.
-/
theorem robustThreshold_lt_lsThreshold {μ : ℝ} (σ : ℝ) {β : ℝ} (hμ : 0 < μ)
    (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    robustThreshold μ σ < lsThreshold μ σ β := by
  rw [robustThreshold_def, lsThreshold_def]
  have h1 : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hmul : μ < μ / (1 - β) := (lt_div_iff₀ h1).mpr (by nlinarith)
  linarith

/-- For `β < 1`, the threshold `lsThreshold μ σ β` is strictly below `μ / 2` if and only if
`β * μ / (1 - β) < σ / √π`. -/
theorem lsThreshold_lt_half_iff {μ σ β : ℝ} (hβ : β < 1) :
    lsThreshold μ σ β < μ / 2 ↔ β * μ / (1 - β) < σ / √π := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  have hid : μ / (1 - β) - μ = β * μ / (1 - β) := by
    field_simp [h1.ne']
    ring
  rw [lsThreshold_def, ← hid]
  constructor <;> intro h <;> linarith

/-- Exact characterization of global minimizers of `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`. -/
theorem isMinOn_lsRisk_iff (μ : ℝ) {σ lam β ε : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam) (hε : 0 ≤ ε)
    {w : ℝ × ℝ} (hw : w ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔
      w = (lsOptW1 μ β lam ε, lsOptW2 μ σ β lam ε) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2
  let a : ℝ := -(1 - β) * μ + (2 - 3 * β) * ε
  let b : ℝ := (1 - β) * (2 * ε + σ / √π) - μ
  let q : ℝ × ℝ → ℝ := fun p ↦ (a * p.1 + (lam / 2) * p.1 ^ 2) + (b * p.2 + (lam / 2) * p.2 ^ 2)
  have heqOn : Set.EqOn f q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Set.mem_prod.mp hp
    rw [Set.mem_Ici] at hp₁ hp₂
    dsimp only [f, q, a, b]
    rw [lsRisk_eq_std μ hσ lam β hp₁ hp₂ hε]
    ring
  have hmin_iff : IsMinOn f (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔
      IsMinOn q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w :=
    ⟨fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).symm.trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp)),
     fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp).symm)⟩
  rw [hmin_iff]
  change IsMinOn q (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w ↔ _
  rw [isMinOn_quad2d_iff a b hlam hw, lsOptW1_def, lsOptW2_def]
  have ha_neg : -a / lam = ((1 - β) * μ - (2 - 3 * β) * ε) / lam := by dsimp [a]; ring
  have hb_neg : -b / lam = (μ - (1 - β) * (2 * ε + σ / √π)) / lam := by dsimp [b]; ring
  rw [ha_neg, hb_neg]

/-- Existence and uniqueness of the constrained minimizer of `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0`.
-/
theorem existsUnique_isMinOn_lsRisk (μ : ℝ) {σ lam β ε : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam)
    (hε : 0 ≤ ε) :
    ∃! w : ℝ × ℝ, w ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∧
      IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) w := by
  refine ⟨(lsOptW1 μ β lam ε, lsOptW2 μ σ β lam ε), ⟨?_, ?_⟩, ?_⟩
  · exact Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
      (Set.mem_Ici.mpr (le_max_right _ 0))
  · exact (isMinOn_lsRisk_iff μ hσ hlam hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  · rintro w ⟨hw, hmin⟩
    exact (isMinOn_lsRisk_iff μ hσ hlam hε hw).mp hmin

/-- Strict positivity of `lsOptW1` throughout `ε < μ / 2` when `0 ≤ β < 1 / 3`, `0 ≤ ε`, and
`0 < lam`. -/
theorem lsOptW1_pos_of_lt {μ β lam ε : ℝ} (hβ₀ : 0 ≤ β) (hβ_lt : β < 1 / 3) (hlam : 0 < lam)
    (hε₀ : 0 ≤ ε) (hε_lt : ε < μ / 2) :
    0 < lsOptW1 μ β lam ε := by
  rw [lsOptW1_def]
  have h23 : 0 < 2 - 3 * β := by linarith
  have hnum : 0 < (1 - β) * μ - (2 - 3 * β) * ε := by
    have hmul : (2 - 3 * β) * ε < (2 - 3 * β) * (μ / 2) := mul_lt_mul_of_pos_left hε_lt h23
    have hμ : 0 < μ := by linarith
    have hle : (2 - 3 * β) * (μ / 2) ≤ (1 - β) * μ := by nlinarith
    linarith
  exact lt_max_of_lt_left (div_pos hnum hlam)

/-- Closed-form positive formula for `lsOptW2` whenever `ε < lsThreshold μ σ β`, `β < 1`, and
`0 < lam`. -/
theorem lsOptW2_eq_of_lt {μ σ β lam ε : ℝ} (hβ : β < 1) (hlam : 0 < lam)
    (hε : ε < lsThreshold μ σ β) :
    lsOptW2 μ σ β lam ε = (μ - (1 - β) * (2 * ε + σ / √π)) / lam := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  rw [lsThreshold_def] at hε
  have hnum : 0 ≤ μ - (1 - β) * (2 * ε + σ / √π) := by
    have hlt : 2 * ε + σ / √π < μ / (1 - β) := by linarith
    have hmul := (lt_div_iff₀ h1).mp hlt
    linarith
  rw [lsOptW2_def]
  exact max_eq_left (div_nonneg hnum hlam.le)

/-- Strict positivity of `lsOptW2` holds if and only if `ε < lsThreshold μ σ β` (when `β < 1`
and `0 < lam`). -/
theorem lsOptW2_pos_iff {μ σ β lam ε : ℝ} (hβ : β < 1) (hlam : 0 < lam) :
    0 < lsOptW2 μ σ β lam ε ↔ ε < lsThreshold μ σ β := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  rw [lsOptW2_def, lsThreshold_def, lt_max_iff]
  constructor
  · rintro (hpos | hneg)
    · have hnum : 0 < μ - (1 - β) * (2 * ε + σ / √π) := (div_pos_iff_of_pos_right hlam).mp hpos
      have hdiv : 2 * ε + σ / √π < μ / (1 - β) := (lt_div_iff₀ h1).mpr (by linarith)
      linarith
    · linarith
  · intro hε
    left
    have hlt : 2 * ε + σ / √π < μ / (1 - β) := by linarith
    have hmul := (lt_div_iff₀ h1).mp hlt
    exact div_pos (by linarith) hlam

/-- Vanishing of `lsOptW2` holds if and only if `lsThreshold μ σ β ≤ ε` (when `β < 1` and
`0 < lam`). -/
theorem lsOptW2_eq_zero_iff {μ σ β lam ε : ℝ} (hβ : β < 1) (hlam : 0 < lam) :
    lsOptW2 μ σ β lam ε = 0 ↔ lsThreshold μ σ β ≤ ε := by
  have h1 : 0 < 1 - β := sub_pos.mpr hβ
  rw [lsOptW2_def, lsThreshold_def]
  constructor
  · intro hzero
    have hnonpos : (μ - (1 - β) * (2 * ε + σ / √π)) / lam ≤ 0 := max_eq_right_iff.mp hzero
    have hnum : μ - (1 - β) * (2 * ε + σ / √π) ≤ 0 := by
      by_contra hlt
      have hpos : 0 < μ - (1 - β) * (2 * ε + σ / √π) := lt_of_not_ge hlt
      exact (div_pos hpos hlam).not_ge hnonpos
    have hdiv : μ / (1 - β) ≤ 2 * ε + σ / √π := (div_le_iff₀ h1).mpr (by linarith)
    linarith
  · intro hε
    have hge : μ / (1 - β) ≤ 2 * ε + σ / √π := by linarith
    have hmul : μ ≤ (2 * ε + σ / √π) * (1 - β) := (div_le_iff₀ h1).mp hge
    exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le)

/-- **Threshold elevation under label smoothing**: Under `0 < μ`, `0 < σ < √π * μ`, `0 < lam`,
`0 < β < 1 / 3`, and the sharp condition `β * μ / (1 - β) < σ / √π` (necessary and sufficient for
`lsThreshold μ σ β < μ / 2`), there exists `ε₁ ∈ (robustThreshold μ σ, μ / 2)` such that the
minimizer of `lsRisk` on `Set.Ici 0 ×ˢ Set.Ici 0` has `w₂ > 0` on `(0, ε₁)` and `w₂ = 0` on
`(ε₁, μ / 2)`. -/
theorem ls_threshold_theorem {μ σ lam β : ℝ} (hμ : 0 < μ) (hσ_pos : 0 < σ)
    (hσ_lt : σ < √π * μ) (hlam : 0 < lam) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 3)
    (hsharp : β * μ / (1 - β) < σ / √π) :
    ∃ ε₁ ∈ Set.Ioo (robustThreshold μ σ) (μ / 2),
      (∀ ε ∈ Set.Ioo 0 ε₁, ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → 0 < w₂) ∧
      (∀ ε ∈ Set.Ioo ε₁ (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
        IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → w₂ = 0) := by
  have hβ1 : β < 1 := by linarith
  have hgt : robustThreshold μ σ < lsThreshold μ σ β :=
    robustThreshold_lt_lsThreshold σ hμ hβ_pos hβ1
  have hlt : lsThreshold μ σ β < μ / 2 := (lsThreshold_lt_half_iff hβ1).mpr hsharp
  refine ⟨lsThreshold μ σ β, ⟨hgt, hlt⟩, ?_, ?_⟩
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin
    have hw := (isMinOn_lsRisk_iff μ hσ_pos.le hlam hε.1.le
      (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) (Set.mem_Ici.mpr hw₂))).mp hmin
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw
    exact (lsOptW2_pos_iff hβ1 hlam).mpr hε.2
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin
    have hε0 : 0 ≤ ε :=
      (robustThreshold_mem_Ioo hσ_pos hσ_lt).1.le.trans (hgt.trans hε.1).le
    have hw := (isMinOn_lsRisk_iff μ hσ_pos.le hlam hε0
      (Set.mk_mem_prod (Set.mem_Ici.mpr hw₁) (Set.mem_Ici.mpr hw₂))).mp hmin
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw
    exact (lsOptW2_eq_zero_iff hβ1 hlam).mpr hε.1.le

/-- **Cross-class weight preservation under label smoothing** (unconditional regime
`(0, min ε₁ (μ / 2))`): Whenever `0 < σ`, `0 < lam`, `0 < β < 1 / 3`, and
`0 < ε < min (lsThreshold μ σ β) (μ / 2)`, the optimal cross-class weight `w₂^{LS}` under
`lsRisk` strictly exceeds `w₂^*` under `robustRisk`. -/
theorem ls_preserves_cross_class_weight {μ σ lam β ε : ℝ} (hσ_pos : 0 < σ) (hlam : 0 < lam)
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 3) (hε₀ : 0 < ε)
    (hε_lt : ε < min (lsThreshold μ σ β) (μ / 2)) :
    robustOptW2 μ σ lam ε < lsOptW2 μ σ β lam ε := by
  have hβ1 : β < 1 := by linarith
  have hε_ls : ε < lsThreshold μ σ β := lt_of_lt_of_le hε_lt (min_le_left _ _)
  by_cases hε_rob : ε < robustThreshold μ σ
  · rw [robustOptW2_eq_of_lt hlam hε_rob, lsOptW2_eq_of_lt hβ1 hlam hε_ls]
    have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
    have hnum_pos : 0 < β * (2 * ε + σ / √π) :=
      mul_pos hβ_pos (add_pos (mul_pos two_pos hε₀) (div_pos hσ_pos hpi))
    have hdiff : (μ - (1 - β) * (2 * ε + σ / √π)) / lam - (μ - 2 * ε - σ / √π) / lam =
        β * (2 * ε + σ / √π) / lam := by
      field_simp [hlam.ne']
      ring
    linarith [div_pos hnum_pos hlam]
  · have hle : robustThreshold μ σ ≤ ε := le_of_not_gt hε_rob
    rw [robustOptW2_eq_zero_of_le hlam hle]
    exact (lsOptW2_pos_iff hβ1 hlam).mpr hε_ls

/-- Specialization of cross-class weight preservation to `ε ∈ Set.Ioo 0 (lsThreshold μ σ β)`
when the sharp condition `β * μ / (1 - β) < σ / √π` holds (guaranteeing
`lsThreshold μ σ β < μ / 2`). -/
theorem ls_preserves_cross_class_weight_of_lt {μ σ lam β ε : ℝ} (hσ_pos : 0 < σ) (hlam : 0 < lam)
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 3) (hsharp : β * μ / (1 - β) < σ / √π) (hε₀ : 0 < ε)
    (hε_lt : ε < lsThreshold μ σ β) :
    robustOptW2 μ σ lam ε < lsOptW2 μ σ β lam ε := by
  have hβ1 : β < 1 := by linarith
  have hlt_half : lsThreshold μ σ β < μ / 2 := (lsThreshold_lt_half_iff hβ1).mpr hsharp
  exact ls_preserves_cross_class_weight hσ_pos hlam hβ_pos hβ_lt hε₀
    (lt_min hε_lt (hε_lt.trans hlt_half))

/-- Minimizer-predicate formulation of cross-class weight preservation under label smoothing: any
constrained minimizer `(w₁_rob, w₂_rob)` of `robustRisk` and `(w₁_ls, w₂_ls)` of `lsRisk`
satisfy `w₂_rob < w₂_ls` for all `ε ∈ (0, min (lsThreshold μ σ β) (μ / 2))`. -/
theorem ls_preserves_cross_class_weight_isMinOn {μ σ lam β ε : ℝ} (hσ_pos : 0 < σ)
    (hlam : 0 < lam) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 3) (hε₀ : 0 < ε)
    (hε_lt : ε < min (lsThreshold μ σ β) (μ / 2))
    {w₁_rob w₂_rob w₁_ls w₂_ls : ℝ}
    (hrob₁ : 0 ≤ w₁_rob) (hrob₂ : 0 ≤ w₂_rob) (hls₁ : 0 ≤ w₁_ls) (hls₂ : 0 ≤ w₂_ls)
    (hmin_rob : IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁_rob, w₂_rob))
    (hmin_ls : IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁_ls, w₂_ls)) :
    w₂_rob < w₂_ls := by
  have hw_rob := (isMinOn_robustRisk_iff μ hσ_pos.le hlam hε₀.le
    (Set.mk_mem_prod (Set.mem_Ici.mpr hrob₁) (Set.mem_Ici.mpr hrob₂))).mp hmin_rob
  have hw_ls := (isMinOn_lsRisk_iff μ hσ_pos.le hlam hε₀.le
    (Set.mk_mem_prod (Set.mem_Ici.mpr hls₁) (Set.mem_Ici.mpr hls₂))).mp hmin_ls
  obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw_rob
  obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hw_ls
  exact ls_preserves_cross_class_weight hσ_pos hlam hβ_pos hβ_lt hε₀ hε_lt

end LabelSmoothing

end Papers.arxiv_2506_05032
