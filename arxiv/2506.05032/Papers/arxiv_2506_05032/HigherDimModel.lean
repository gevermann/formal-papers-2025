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

public import Papers.arxiv_2506_05032.SyntheticRisks

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Higher-Dimensional `6K` Ternary Cross-Class Model and Closed-Form Robust Risk

This module formalizes the `6K`-dimensional ternary synthetic data model (`K ≥ 1` blocks of
exclusive and cross-class coordinates) and its exact closed-form Euclidean-norm robust risk from
Appendix E.1 of Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and
Understanding Cross-Class Features in Adversarial Training"* (`arXiv:2506.05032v1`):

1. **Sample space, linear logits, and class/adversarial distributions**:
   - `Papers.arxiv_2506_05032.HDFeatureIdx K` (`Fin K × FeatureIdx`, cardinality `6 * K`) and
     `Papers.arxiv_2506_05032.HDSample K` (`HDFeatureIdx K → ℝ` with Mathlib's `ℓ_∞` sup norm).
   - `Papers.arxiv_2506_05032.hdLogit`, `Papers.arxiv_2506_05032.hdClassCoordLaw`,
     `Papers.arxiv_2506_05032.hdClassDist`, `Papers.arxiv_2506_05032.hdWorstCasePerturb`, and
     `Papers.arxiv_2506_05032.hdAdvDist`.
2. **Worst-case adversary and closed-form `6K`-dimensional robust risk**:
   - `Papers.arxiv_2506_05032.isGreatest_hdMarginMax_image` and
     `Papers.arxiv_2506_05032.hdAdvMarginMax_eq`: blockwise worst-case optimality of
     `hdWorstCasePerturb K ε i` over `Metric.closedBall 0 ε` for all `w₁, w₂ ≥ 0` and `ε ≥ 0`.
   - `Papers.arxiv_2506_05032.integral_hdAdvMarginMax_hdClassDist`,
     `Papers.arxiv_2506_05032.hdRobustRisk`, `Papers.arxiv_2506_05032.hdRobustRisk_eq`, and
     `Papers.arxiv_2506_05032.hdRobustRisk_eq_std`: exact expectation via independent Gaussian
     linear combinations, yielding $(\sigma / \sqrt{\pi})\sqrt{\sum_{k=1}^K (w_2^k)^2}$.

## Main declarations

- `Papers.arxiv_2506_05032.HDFeatureIdx`, `Papers.arxiv_2506_05032.HDSample`,
  `Papers.arxiv_2506_05032.hdLogit`, `Papers.arxiv_2506_05032.hdLogit_sub_eq`,
  `Papers.arxiv_2506_05032.hdClassCoordLaw`, `Papers.arxiv_2506_05032.hdClassDist`,
  `Papers.arxiv_2506_05032.iIndepFun_eval_hdClassDist`,
  `Papers.arxiv_2506_05032.hasLaw_eval_hdClassDist`,
  `Papers.arxiv_2506_05032.ae_hd_exclusive_inactive_eq_zero`,
  `Papers.arxiv_2506_05032.ae_hd_crossClass_own_eq_zero`,
  `Papers.arxiv_2506_05032.hdWorstCasePerturb`,
  `Papers.arxiv_2506_05032.hdWorstCasePerturb_mem_closedBall`,
  `Papers.arxiv_2506_05032.hdAdvCoordLaw`, `Papers.arxiv_2506_05032.hdAdvDist`,
  `Papers.arxiv_2506_05032.hasLaw_eval_hdAdvDist`,
  `Papers.arxiv_2506_05032.iIndepFun_eval_hdAdvDist`,
  `Papers.arxiv_2506_05032.hdAdvDist_eq_map_add_worstCasePerturb`.
- `Papers.arxiv_2506_05032.hdMarginMax`, `Papers.arxiv_2506_05032.hdAdvMarginMax`,
  `Papers.arxiv_2506_05032.hdAdvMarginMax_eq_worstCaseSampleLoss`,
  `Papers.arxiv_2506_05032.isGreatest_hdMarginMax_image`,
  `Papers.arxiv_2506_05032.hdAdvMarginMax_eq`,
  `Papers.arxiv_2506_05032.integral_hdAdvMarginMax_hdClassDist`,
  `Papers.arxiv_2506_05032.hdRobustRisk`, `Papers.arxiv_2506_05032.hdRobustRisk_eq`,
  `Papers.arxiv_2506_05032.hdRobustRisk_eq_std`.

## Source correspondence

- Appendix E.1: `6K`-dimensional ternary sample space, logits, class and
  adversarial distributions, worst-case perturbation optimality, and closed-form robust risk.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2506_05032

/-! ### `6K` sample space, logits, and distributions -/

section HighDimSetup

/-- Feature index for the `6K`-dimensional synthetic model (`K` independent blocks of
`FeatureIdx`). -/
abbrev HDFeatureIdx (K : ℕ) : Type :=
  Fin K × FeatureIdx

/-- Sample space $\mathbb{R}^{6K}$ equipped with Mathlib's `ℓ_∞` sup norm. -/
abbrev HDSample (K : ℕ) : Type :=
  HDFeatureIdx K → ℝ

/-- Linear logit
$f_{w_1, w_2}(x)_i = \sum_{k=0}^{K-1} (w_1^k x_{E,i}^k + w_2^k \sum_{j \ne i} x_{C,j}^k)$
on `HDSample K`. -/
def hdLogit {K : ℕ} (w₁ w₂ : Fin K → ℝ) (x : HDSample K) (i : Fin 3) : ℝ :=
  ∑ k : Fin K, logit (w₁ k) (w₂ k) (fun s ↦ x (k, s)) i

/-- Definitional expansion of `hdLogit`. -/
lemma hdLogit_def {K : ℕ} (w₁ w₂ : Fin K → ℝ) (x : HDSample K) (i : Fin 3) :
    hdLogit w₁ w₂ x i = ∑ k : Fin K, logit (w₁ k) (w₂ k) (fun s ↦ x (k, s)) i :=
  rfl

/-- Pairwise logit difference between distinct classes `j ≠ i` on `HDSample K`: the third
cross-class coordinate in every block cancels identically. -/
theorem hdLogit_sub_eq {K : ℕ} (w₁ w₂ : Fin K → ℝ) (x : HDSample K) {i j : Fin 3}
    (hij : j ≠ i) :
    hdLogit w₁ w₂ x j - hdLogit w₁ w₂ x i =
      ∑ k : Fin K,
        (w₁ k * (x (k, Sum.inl j) - x (k, Sum.inl i)) +
          w₂ k * (x (k, Sum.inr i) - x (k, Sum.inr j))) := by
  rw [hdLogit_def, hdLogit_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact logit_sub_eq (w₁ k) (w₂ k) (fun s ↦ x (k, s)) hij

/-- Coordinatewise marginal law for class `i` in `HDSample K`. -/
noncomputable def hdClassCoordLaw (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3)
    (p : HDFeatureIdx K) : Measure ℝ :=
  classCoordLaw μ v i p.2

/-- Definitional expansion of `hdClassCoordLaw`. -/
lemma hdClassCoordLaw_def (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (p : HDFeatureIdx K) :
    hdClassCoordLaw K μ v i p = classCoordLaw μ v i p.2 :=
  rfl

/-- Each coordinate marginal `hdClassCoordLaw K μ v i p` is a probability measure. -/
instance instIsProbabilityMeasureHdClassCoordLaw (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3)
    (p : HDFeatureIdx K) : IsProbabilityMeasure (hdClassCoordLaw K μ v i p) := by
  rw [hdClassCoordLaw_def]
  infer_instance

/-- Product Gaussian class-`i` distribution on `HDSample K`. -/
noncomputable def hdClassDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) : Measure (HDSample K) :=
  Measure.pi (hdClassCoordLaw K μ v i)

/-- Definitional expansion of `hdClassDist`. -/
lemma hdClassDist_def (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    hdClassDist K μ v i = Measure.pi (hdClassCoordLaw K μ v i) :=
  rfl

/-- `hdClassDist K μ v i` is a probability measure on `HDSample K`. -/
instance instIsProbabilityMeasureHdClassDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    IsProbabilityMeasure (hdClassDist K μ v i) := by
  rw [hdClassDist_def]
  infer_instance

/-- Coordinate evaluations are mutually independent under `hdClassDist K μ v i`. -/
theorem iIndepFun_eval_hdClassDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    iIndepFun (fun p (x : HDSample K) ↦ x p) (hdClassDist K μ v i) := by
  rw [hdClassDist_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Coordinate `p` has marginal law `hdClassCoordLaw K μ v i p` under `hdClassDist K μ v i`. -/
theorem hasLaw_eval_hdClassDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (p : HDFeatureIdx K) :
    HasLaw (fun x : HDSample K ↦ x p) (hdClassCoordLaw K μ v i p) (hdClassDist K μ v i) := by
  rw [hdClassDist_def]
  exact (measurePreserving_eval (hdClassCoordLaw K μ v i) p).hasLaw

private lemma ae_hd_eval_eq_const_of_hasLaw_zero_var {K : ℕ} {μ : Measure (HDSample K)}
    {p : HDFeatureIdx K} {c : ℝ}
    (hp : HasLaw (fun x : HDSample K ↦ x p) (gaussianReal c 0) μ) :
    ∀ᵐ x ∂μ, x p = c := by
  have hmap : μ.map (fun x : HDSample K ↦ x p) = Measure.dirac c := by
    rw [hp.map_eq, gaussianReal_zero_var]
  have hdirac : ∀ᵐ y ∂(μ.map fun x : HDSample K ↦ x p), y = c := by
    rw [hmap, ae_dirac_iff (MeasurableSet.singleton c)]
  exact ae_of_ae_map (measurable_pi_apply p).aemeasurable hdirac

/-- Under `hdClassDist K μ v i`, inactive exclusive coordinates `x (k, Sum.inl j)` (`j ≠ i`)
equal `0` almost surely. -/
theorem ae_hd_exclusive_inactive_eq_zero {K : ℕ} (μ : ℝ) (v : ℝ≥0) {i j : Fin 3} (hij : j ≠ i)
    (k : Fin K) :
    ∀ᵐ x ∂(hdClassDist K μ v i), x (k, Sum.inl j) = 0 := by
  have hp : HasLaw (fun x : HDSample K ↦ x (k, Sum.inl j)) (gaussianReal 0 0)
      (hdClassDist K μ v i) := by
    simpa [hdClassCoordLaw_def, classCoordLaw_def, hij] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inl j)
  exact ae_hd_eval_eq_const_of_hasLaw_zero_var hp

/-- Under `hdClassDist K μ v i`, own-class cross-class coordinates `x (k, Sum.inr i)` equal `0`
almost surely. -/
theorem ae_hd_crossClass_own_eq_zero {K : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (k : Fin K) :
    ∀ᵐ x ∂(hdClassDist K μ v i), x (k, Sum.inr i) = 0 := by
  have hp : HasLaw (fun x : HDSample K ↦ x (k, Sum.inr i)) (gaussianReal 0 0)
      (hdClassDist K μ v i) := by
    simpa [hdClassCoordLaw_def, classCoordLaw_def] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inr i)
  exact ae_hd_eval_eq_const_of_hasLaw_zero_var hp

/-- Worst-case `ℓ_∞` adversarial perturbation on `HDSample K` for class `i`. -/
def hdWorstCasePerturb (K : ℕ) (ε : ℝ) (i : Fin 3) : HDSample K :=
  fun p ↦ worstCasePerturb ε i p.2

/-- Definitional expansion of `hdWorstCasePerturb`. -/
lemma hdWorstCasePerturb_def (K : ℕ) (ε : ℝ) (i : Fin 3) (p : HDFeatureIdx K) :
    hdWorstCasePerturb K ε i p = worstCasePerturb ε i p.2 :=
  rfl

/-- Evaluation of `hdWorstCasePerturb`. -/
@[simp, grind =]
lemma hdWorstCasePerturb_apply (K : ℕ) (ε : ℝ) (i : Fin 3) (k : Fin K) (s : FeatureIdx) :
    hdWorstCasePerturb K ε i (k, s) = worstCasePerturb ε i s :=
  rfl

/-- When `0 ≤ ε`, `hdWorstCasePerturb K ε i` belongs to `Metric.closedBall 0 ε` in `HDSample K`.
-/
theorem hdWorstCasePerturb_mem_closedBall (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (i : Fin 3) :
    hdWorstCasePerturb K ε i ∈ Metric.closedBall (0 : HDSample K) ε := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hε]
  intro p
  have hmem := worstCasePerturb_mem_closedBall hε i
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hmem
  simpa [hdWorstCasePerturb_def] using hmem p.2

/-- Coordinatewise marginal law of the adversarial distribution on `HDSample K`. -/
noncomputable def hdAdvCoordLaw (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3)
    (p : HDFeatureIdx K) : Measure ℝ :=
  advCoordLaw μ v ε i p.2

/-- Definitional expansion of `hdAdvCoordLaw`. -/
lemma hdAdvCoordLaw_def (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) (p : HDFeatureIdx K) :
    hdAdvCoordLaw K μ v ε i p = advCoordLaw μ v ε i p.2 :=
  rfl

/-- Each coordinate marginal `hdAdvCoordLaw K μ v ε i p` is a probability measure. -/
instance instIsProbabilityMeasureHdAdvCoordLaw (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3)
    (p : HDFeatureIdx K) : IsProbabilityMeasure (hdAdvCoordLaw K μ v ε i p) := by
  rw [hdAdvCoordLaw_def]
  infer_instance

/-- Adversarial class-`i` sample distribution $\hat{\mathcal{D}}_i^{(K)}$ on `HDSample K`. -/
noncomputable def hdAdvDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    Measure (HDSample K) :=
  Measure.pi (hdAdvCoordLaw K μ v ε i)

/-- Definitional expansion of `hdAdvDist`. -/
lemma hdAdvDist_def (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    hdAdvDist K μ v ε i = Measure.pi (hdAdvCoordLaw K μ v ε i) :=
  rfl

/-- `hdAdvDist K μ v ε i` is a probability measure on `HDSample K`. -/
instance instIsProbabilityMeasureHdAdvDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    IsProbabilityMeasure (hdAdvDist K μ v ε i) := by
  rw [hdAdvDist_def]
  infer_instance

/-- Coordinate `p` has marginal law `hdAdvCoordLaw K μ v ε i p` under `hdAdvDist K μ v ε i`. -/
theorem hasLaw_eval_hdAdvDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3)
    (p : HDFeatureIdx K) :
    HasLaw (fun x : HDSample K ↦ x p) (hdAdvCoordLaw K μ v ε i p) (hdAdvDist K μ v ε i) := by
  rw [hdAdvDist_def]
  exact (measurePreserving_eval (hdAdvCoordLaw K μ v ε i) p).hasLaw

/-- Coordinate evaluations are mutually independent under `hdAdvDist K μ v ε i`. -/
theorem iIndepFun_eval_hdAdvDist (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    iIndepFun (fun p (x : HDSample K) ↦ x p) (hdAdvDist K μ v ε i) := by
  rw [hdAdvDist_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Pushing `hdClassDist K μ v i` forward along `x ↦ x + hdWorstCasePerturb K ε i` yields
`hdAdvDist K μ v ε i`. -/
theorem hdAdvDist_eq_map_add_worstCasePerturb (K : ℕ) (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    (hdClassDist K μ v i).map (fun x : HDSample K ↦ x + hdWorstCasePerturb K ε i) =
      hdAdvDist K μ v ε i := by
  rw [hdClassDist_def, hdAdvDist_def]
  let shift : HDFeatureIdx K → ℝ → ℝ := fun p t ↦ t + hdWorstCasePerturb K ε i p
  have hadd : (fun x : HDSample K ↦ x + hdWorstCasePerturb K ε i) =
      fun x p ↦ shift p (x p) :=
    rfl
  have hmap : (Measure.pi (hdClassCoordLaw K μ v i)).map (fun x p ↦ shift p (x p)) =
      Measure.pi (fun p ↦ (hdClassCoordLaw K μ v i p).map (shift p)) :=
    Measure.pi_map_pi fun p ↦ (measurable_id.add_const _).aemeasurable
  have heq : (fun p ↦ (hdClassCoordLaw K μ v i p).map (shift p)) = hdAdvCoordLaw K μ v ε i := by
    funext ⟨k, s⟩
    rcases s with j | j <;> by_cases hj : j = i
    · simp [shift, hdClassCoordLaw_def, hdAdvCoordLaw_def, classCoordLaw_def, advCoordLaw_def,
        hj, gaussianReal_map_add_const, sub_eq_add_neg]
    · simp [shift, hdClassCoordLaw_def, hdAdvCoordLaw_def, classCoordLaw_def, advCoordLaw_def,
        hj]
    · simp [shift, hdClassCoordLaw_def, hdAdvCoordLaw_def, classCoordLaw_def, advCoordLaw_def,
        hj]
    · simp [shift, hdClassCoordLaw_def, hdAdvCoordLaw_def, classCoordLaw_def, advCoordLaw_def,
        hj, gaussianReal_map_add_const, sub_eq_add_neg]
  rw [hadd, hmap, heq]

end HighDimSetup

/-! ### Higher-dimensional worst-case perturbation and closed-form robust risk -/

section HighDimRisk

/-- Maximum non-true-class logit gap `max_{j ≠ i} (f_w(x)_j - f_w(x)_i)` on `HDSample K`. -/
def hdMarginMax {K : ℕ} (w₁ w₂ : Fin K → ℝ) (i : Fin 3) (x : HDSample K) : ℝ :=
  (otherClasses i).sup' (otherClasses_nonempty i) fun j ↦ hdLogit w₁ w₂ x j - hdLogit w₁ w₂ x i

/-- Definitional expansion of `hdMarginMax`. -/
lemma hdMarginMax_def {K : ℕ} (w₁ w₂ : Fin K → ℝ) (i : Fin 3) (x : HDSample K) :
    hdMarginMax w₁ w₂ i x =
      (otherClasses i).sup' (otherClasses_nonempty i) fun j ↦
        hdLogit w₁ w₂ x j - hdLogit w₁ w₂ x i :=
  rfl

/-- Worst-case adversarial margin loss on `HDSample K`. -/
noncomputable def hdAdvMarginMax {K : ℕ} (w₁ w₂ : Fin K → ℝ) (ε : ℝ) (i : Fin 3)
    (x : HDSample K) : ℝ :=
  sSup ((fun δ : HDSample K ↦ hdMarginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε)

/-- Definitional expansion of `hdAdvMarginMax`. -/
lemma hdAdvMarginMax_def {K : ℕ} (w₁ w₂ : Fin K → ℝ) (ε : ℝ) (i : Fin 3) (x : HDSample K) :
    hdAdvMarginMax w₁ w₂ ε i x =
      sSup ((fun δ : HDSample K ↦ hdMarginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε) :=
  rfl

/-- `hdAdvMarginMax` coincides with `worstCaseSampleLoss` applied to `hdLogit w₁ w₂`. -/
theorem hdAdvMarginMax_eq_worstCaseSampleLoss {K : ℕ} (w₁ w₂ : Fin K → ℝ) (ε : ℝ) (i : Fin 3)
    (x : HDSample K) :
    hdAdvMarginMax w₁ w₂ ε i x =
      worstCaseSampleLoss (hdLogit w₁ w₂)
        (fun z j ↦ (otherClasses j).sup' (otherClasses_nonempty j) fun l ↦ z l - z j)
        ε x i := by
  rw [hdAdvMarginMax_def, worstCaseSampleLoss_def]
  simp only [hdMarginMax_def]

/-- For `w₁, w₂ ≥ 0` coordinatewise and `ε ≥ 0`, `hdWorstCasePerturb K ε i` attains the global
maximum of `δ ↦ hdMarginMax w₁ w₂ i (x + δ)` over `Metric.closedBall 0 ε`. -/
theorem isGreatest_hdMarginMax_image {K : ℕ} {w₁ w₂ : Fin K → ℝ} {ε : ℝ}
    (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) (i : Fin 3) (x : HDSample K) :
    IsGreatest ((fun δ : HDSample K ↦ hdMarginMax w₁ w₂ i (x + δ)) '' Metric.closedBall 0 ε)
      (hdMarginMax w₁ w₂ i (x + hdWorstCasePerturb K ε i)) := by
  refine ⟨⟨hdWorstCasePerturb K ε i, hdWorstCasePerturb_mem_closedBall K hε i, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hδ
  dsimp only
  rw [hdMarginMax_def, hdMarginMax_def]
  refine Finset.sup'_le (otherClasses_nonempty i) _ fun j hj ↦ ?_
  have hji : j ≠ i := mem_otherClasses_iff.mp hj
  refine le_trans ?_ (Finset.le_sup' (fun l ↦ hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) l -
    hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i) hj)
  rw [hdLogit_sub_eq w₁ w₂ (x + δ) hji,
    hdLogit_sub_eq w₁ w₂ (x + hdWorstCasePerturb K ε i) hji]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : ∀ s : FeatureIdx, |δ (k, s)| ≤ ε := fun s ↦ by
    simpa [Real.dist_eq] using hδ (k, s)
  have hE : (x (k, Sum.inl j) + δ (k, Sum.inl j)) -
        (x (k, Sum.inl i) + δ (k, Sum.inl i)) ≤
      (x (k, Sum.inl j) + hdWorstCasePerturb K ε i (k, Sum.inl j)) -
        (x (k, Sum.inl i) + hdWorstCasePerturb K ε i (k, Sum.inl i)) := by
    have h1 := (abs_le.mp (hk_le (Sum.inl j))).2
    have h2 := (abs_le.mp (hk_le (Sum.inl i))).1
    simp only [hdWorstCasePerturb_apply, worstCasePerturb_inl, hji, ↓reduceIte]
    linarith
  have hC : (x (k, Sum.inr i) + δ (k, Sum.inr i)) -
        (x (k, Sum.inr j) + δ (k, Sum.inr j)) ≤
      (x (k, Sum.inr i) + hdWorstCasePerturb K ε i (k, Sum.inr i)) -
        (x (k, Sum.inr j) + hdWorstCasePerturb K ε i (k, Sum.inr j)) := by
    have h1 := (abs_le.mp (hk_le (Sum.inr i))).2
    have h2 := (abs_le.mp (hk_le (Sum.inr j))).1
    simp only [hdWorstCasePerturb_apply, worstCasePerturb_inr, hji, ↓reduceIte]
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hE (hw₁ k))
    (mul_le_mul_of_nonneg_left hC (hw₂ k))

/-- Exact evaluation of `hdAdvMarginMax` at `hdWorstCasePerturb K ε i`. -/
theorem hdAdvMarginMax_eq {K : ℕ} {w₁ w₂ : Fin K → ℝ} {ε : ℝ}
    (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) (i : Fin 3) (x : HDSample K) :
    hdAdvMarginMax w₁ w₂ ε i x = hdMarginMax w₁ w₂ i (x + hdWorstCasePerturb K ε i) :=
  (isGreatest_hdMarginMax_image hw₁ hw₂ hε i x).csSup_eq

private lemma max_neg_eq_max_sub_add_hd (a b : ℝ) : max (-a) (-b) = max a b - (a + b) := by
  rcases le_total a b with h | h
  · rw [max_eq_left (neg_le_neg h), max_eq_right h]; ring
  · rw [max_eq_right (neg_le_neg h), max_eq_left h]; ring

private lemma add_one_ne_self_fin3 (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma add_two_ne_self_fin3 (i : Fin 3) : i + 2 ≠ i := by
  fin_cases i <;> decide

private lemma add_one_ne_add_two_fin3 (i : Fin 3) : i + 1 ≠ i + 2 := by
  fin_cases i <;> decide

private lemma hdMarginMax_worstCasePerturb_eq_of_inactive_zero {K : ℕ} (w₁ w₂ : Fin K → ℝ)
    (ε : ℝ) (i : Fin 3) {x : HDSample K}
    (hxE1 : ∀ k : Fin K, x (k, Sum.inl (i + 1)) = 0)
    (hxE2 : ∀ k : Fin K, x (k, Sum.inl (i + 2)) = 0)
    (hxCi : ∀ k : Fin K, x (k, Sum.inr i) = 0) :
    hdMarginMax w₁ w₂ i (x + hdWorstCasePerturb K ε i) =
      ∑ k : Fin K, (w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε)) +
        max (∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 1)))
          (∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 2))) -
        ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 1)) -
        ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 2)) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  have hpair : hdMarginMax w₁ w₂ i (x + hdWorstCasePerturb K ε i) =
      max (hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) (i + 1) -
          hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i)
        (hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) (i + 2) -
          hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i) := by
    rw [hdMarginMax_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (otherClasses_nonempty i) _ fun j hj ↦ ?_
      have hj_pair : j = i + 1 ∨ j = i + 2 := by
        simpa [otherClasses_eq_pair i] using hj
      rcases hj_pair with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (Finset.le_sup' (fun l ↦ hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) l -
          hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i) (mem_otherClasses_iff.mpr h1))
        (Finset.le_sup' (fun l ↦ hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) l -
          hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i) (mem_otherClasses_iff.mpr h2))
  let A : ℝ := ∑ k : Fin K, (w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε))
  let S₁ : ℝ := ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 1))
  let S₂ : ℝ := ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 2))
  have hd1 : hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) (i + 1) -
      hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i = A + (-S₁) := by
    rw [hdLogit_sub_eq w₁ w₂ _ h1]
    have hsum :
        ∑ k : Fin K,
            (w₁ k * ((x + hdWorstCasePerturb K ε i) (k, Sum.inl (i + 1)) -
                (x + hdWorstCasePerturb K ε i) (k, Sum.inl i)) +
              w₂ k * ((x + hdWorstCasePerturb K ε i) (k, Sum.inr i) -
                (x + hdWorstCasePerturb K ε i) (k, Sum.inr (i + 1)))) =
          ∑ k : Fin K,
            ((w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε)) -
              w₂ k * x (k, Sum.inr (i + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.add_apply, hdWorstCasePerturb_apply, worstCasePerturb_inl,
        worstCasePerturb_inr, h1, ↓reduceIte, hxE1 k, hxCi k, zero_add]
      ring
    rw [hsum, Finset.sum_sub_distrib]
    dsimp only [A, S₁]
    ring
  have hd2 : hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) (i + 2) -
      hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε i) i = A + (-S₂) := by
    rw [hdLogit_sub_eq w₁ w₂ _ h2]
    have hsum :
        ∑ k : Fin K,
            (w₁ k * ((x + hdWorstCasePerturb K ε i) (k, Sum.inl (i + 2)) -
                (x + hdWorstCasePerturb K ε i) (k, Sum.inl i)) +
              w₂ k * ((x + hdWorstCasePerturb K ε i) (k, Sum.inr i) -
                (x + hdWorstCasePerturb K ε i) (k, Sum.inr (i + 2)))) =
          ∑ k : Fin K,
            ((w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε)) -
              w₂ k * x (k, Sum.inr (i + 2))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.add_apply, hdWorstCasePerturb_apply, worstCasePerturb_inl,
        worstCasePerturb_inr, h2, ↓reduceIte, hxE2 k, hxCi k, zero_add]
      ring
    rw [hsum, Finset.sum_sub_distrib]
    dsimp only [A, S₂]
    ring
  rw [hpair, hd1, hd2, max_add_add_left, max_neg_eq_max_sub_add_hd]
  dsimp only [A, S₁, S₂]
  ring

private lemma hdClassDist_active_laws {K : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (k : Fin K) :
    HasLaw (fun x : HDSample K ↦ x (k, Sum.inl i)) (gaussianReal μ v) (hdClassDist K μ v i) ∧
    HasLaw (fun x : HDSample K ↦ x (k, Sum.inr (i + 1))) (gaussianReal μ v)
      (hdClassDist K μ v i) ∧
    HasLaw (fun x : HDSample K ↦ x (k, Sum.inr (i + 2))) (gaussianReal μ v)
      (hdClassDist K μ v i) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  refine ⟨?_, ?_, ?_⟩
  · simpa [hdClassCoordLaw_def, classCoordLaw_def] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inl i)
  · simpa [hdClassCoordLaw_def, classCoordLaw_def, h1] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inr (i + 1))
  · simpa [hdClassCoordLaw_def, classCoordLaw_def, h2] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inr (i + 2))

private def nnSq (x : ℝ) : ℝ≥0 :=
  ⟨x ^ 2, sq_nonneg x⟩

private lemma hdClassDist_weighted_sum_hasLaw {K : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin 3)
    (w : Fin K → ℝ) {j : Fin 3} (hji : j ≠ i) :
    HasLaw (fun x : HDSample K ↦ ∑ k : Fin K, w k * x (k, Sum.inr j))
      (gaussianReal ((∑ k : Fin K, w k) * μ) ((∑ k : Fin K, nnSq (w k)) * v))
      (hdClassDist K μ v i) := by
  have hinj : Function.Injective (fun k : Fin K ↦ ((k, Sum.inr j) : HDFeatureIdx K)) := by
    intro a b hab
    exact (Prod.ext_iff.mp hab).1
  have hind : iIndepFun (fun k (x : HDSample K) ↦ x (k, Sum.inr j)) (hdClassDist K μ v i) :=
    (iIndepFun_eval_hdClassDist K μ v i).precomp hinj
  have hlaw : ∀ k : Fin K,
      HasLaw (fun x : HDSample K ↦ x (k, Sum.inr j)) (gaussianReal μ v)
        (hdClassDist K μ v i) := by
    intro k
    simpa [hdClassCoordLaw_def, classCoordLaw_def, hji] using
      hasLaw_eval_hdClassDist K μ v i (k, Sum.inr j)
  have hsum :
      HasLaw (fun x : HDSample K ↦ ∑ k : Fin K, w k * x (k, Sum.inr j))
        (gaussianReal (∑ k : Fin K, w k * μ) (∑ k : Fin K, nnSq (w k) * v))
        (hdClassDist K μ v i) :=
    hind.hasLaw_sum_mul_gaussianReal w hlaw
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum
  exact hsum

private lemma hdClassDist_sum_indepFun {K : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (w : Fin K → ℝ) :
    IndepFun (fun x : HDSample K ↦ ∑ k : Fin K, w k * x (k, Sum.inr (i + 1)))
      (fun x : HDSample K ↦ ∑ k : Fin K, w k * x (k, Sum.inr (i + 2)))
      (hdClassDist K μ v i) := by
  have h12 : i + 1 ≠ i + 2 := add_one_ne_add_two_fin3 i
  let S : Finset (HDFeatureIdx K) := Finset.univ.image fun k : Fin K ↦ (k, Sum.inr (i + 1))
  let T : Finset (HDFeatureIdx K) := Finset.univ.image fun k : Fin K ↦ (k, Sum.inr (i + 2))
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hpS
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hpT
    rcases hpS with ⟨k₁, rfl⟩
    rcases hpT with ⟨k₂, hk₂⟩
    have hs : Sum.inr (i + 2) = (Sum.inr (i + 1) : FeatureIdx) := (Prod.ext_iff.mp hk₂).2
    exact h12 (Sum.inr.inj hs).symm
  have hind := (iIndepFun_eval_hdClassDist K μ v i).indepFun_finset S T hdisj
    fun p ↦ measurable_pi_apply p
  let φ : (S → ℝ) → ℝ := fun f ↦ ∑ k : Fin K, w k * f ⟨(k, Sum.inr (i + 1)), by
    simp [S]⟩
  let ψ : (T → ℝ) → ℝ := fun f ↦ ∑ k : Fin K, w k * f ⟨(k, Sum.inr (i + 2)), by
    simp [T]⟩
  have hφ : Measurable φ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const (a := w k)).mul
        (measurable_pi_apply (⟨(k, Sum.inr (i + 1)), by simp [S]⟩ : S))
  have hψ : Measurable ψ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const (a := w k)).mul
        (measurable_pi_apply (⟨(k, Sum.inr (i + 2)), by simp [T]⟩ : T))
  exact hind.comp hφ hψ

/-- Closed-form expectation of `hdAdvMarginMax` under `hdClassDist K μ v i`. -/
theorem integral_hdAdvMarginMax_hdClassDist {K : ℕ} (μ : ℝ) (v : ℝ≥0) {w₁ w₂ : Fin K → ℝ}
    {ε : ℝ} (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) (i : Fin 3) :
    ∫ x : HDSample K, hdAdvMarginMax w₁ w₂ ε i x ∂(hdClassDist K μ v i) =
      (-μ + 2 * ε) * (∑ k : Fin K, w₁ k) + (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) +
        √((∑ k : Fin K, w₂ k ^ 2) * (v : ℝ) / π) := by
  have h1 : i + 1 ≠ i := add_one_ne_self_fin3 i
  have h2 : i + 2 ≠ i := add_two_ne_self_fin3 i
  have haeE1 : ∀ᵐ x ∂(hdClassDist K μ v i), ∀ k : Fin K, x (k, Sum.inl (i + 1)) = 0 :=
    ae_all_iff.mpr fun k ↦ ae_hd_exclusive_inactive_eq_zero μ v h1 k
  have haeE2 : ∀ᵐ x ∂(hdClassDist K μ v i), ∀ k : Fin K, x (k, Sum.inl (i + 2)) = 0 :=
    ae_all_iff.mpr fun k ↦ ae_hd_exclusive_inactive_eq_zero μ v h2 k
  have haeCi : ∀ᵐ x ∂(hdClassDist K μ v i), ∀ k : Fin K, x (k, Sum.inr i) = 0 :=
    ae_all_iff.mpr fun k ↦ ae_hd_crossClass_own_eq_zero μ v i k
  let S₁ : HDSample K → ℝ := fun x ↦ ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 1))
  let S₂ : HDSample K → ℝ := fun x ↦ ∑ k : Fin K, w₂ k * x (k, Sum.inr (i + 2))
  let A : HDSample K → ℝ := fun x ↦
    ∑ k : Fin K, (w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε))
  have hae : (fun x : HDSample K ↦ hdAdvMarginMax w₁ w₂ ε i x) =ᵐ[hdClassDist K μ v i]
      fun x : HDSample K ↦ A x + max (S₁ x) (S₂ x) - S₁ x - S₂ x := by
    filter_upwards [haeE1, haeE2, haeCi] with x hxE1 hxE2 hxCi
    rw [hdAdvMarginMax_eq hw₁ hw₂ hε,
      hdMarginMax_worstCasePerturb_eq_of_inactive_zero w₁ w₂ ε i hxE1 hxE2 hxCi]
  rw [integral_congr_ae hae]
  have hS₁law := hdClassDist_weighted_sum_hasLaw μ v i w₂ h1
  have hS₂law := hdClassDist_weighted_sum_hasLaw μ v i w₂ h2
  have hind := hdClassDist_sum_indepFun μ v i w₂
  have hS₁int : Integrable S₁ (hdClassDist K μ v i) :=
    hS₁law.integrable ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have hS₂int : Integrable S₂ (hdClassDist K μ v i) :=
    hS₂law.integrable ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have hmax_int : Integrable (fun x : HDSample K ↦ max (S₁ x) (S₂ x)) (hdClassDist K μ v i) :=
    hS₁law.integrable_max_gaussianReal hS₂law
  have hXint : ∀ k : Fin K,
      Integrable (fun x : HDSample K ↦ x (k, Sum.inl i)) (hdClassDist K μ v i) := by
    intro k
    exact (hdClassDist_active_laws μ v i k).1.integrable
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have hterm_int : ∀ k : Fin K,
      Integrable (fun x : HDSample K ↦ w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε))
        (hdClassDist K μ v i) := fun k ↦
    (((integrable_const (2 * ε)).sub (hXint k)).const_mul (w₁ k)).add
      (integrable_const (w₂ k * (2 * ε)))
  have hAint : Integrable A (hdClassDist K μ v i) :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k
  have hAexp : ∫ x : HDSample K, A x ∂(hdClassDist K μ v i) =
      ∑ k : Fin K, (w₁ k * (2 * ε - μ) + w₂ k * (2 * ε)) := by
    change ∫ x : HDSample K,
        ∑ k : Fin K, (w₁ k * (2 * ε - x (k, Sum.inl i)) + w₂ k * (2 * ε))
          ∂(hdClassDist K μ v i) =
      _
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hXk : HasLaw (fun x : HDSample K ↦ x (k, Sum.inl i)) (gaussianReal μ v)
        (hdClassDist K μ v i) :=
      (hdClassDist_active_laws μ v i k).1
    rw [integral_add
        (f := fun x : HDSample K ↦ w₁ k * (2 * ε - x (k, Sum.inl i)))
        (g := fun _ : HDSample K ↦ w₂ k * (2 * ε))
        (((integrable_const (2 * ε)).sub (hXint k)).const_mul (w₁ k)) (integrable_const _),
      integral_const_mul,
      integral_sub (f := fun _ : HDSample K ↦ 2 * ε)
        (g := fun x : HDSample K ↦ x (k, Sum.inl i))
        (integrable_const (2 * ε)) (hXint k),
      integral_const, probReal_univ, one_smul, hXk.integral_eq, integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul]
  have hAmax_int :
      Integrable (fun x : HDSample K ↦ A x + max (S₁ x) (S₂ x)) (hdClassDist K μ v i) :=
    hAint.add hmax_int
  have hsub1_int :
      Integrable (fun x : HDSample K ↦ A x + max (S₁ x) (S₂ x) - S₁ x) (hdClassDist K μ v i) :=
    hAmax_int.sub hS₁int
  rw [integral_sub hsub1_int hS₂int, integral_sub hAmax_int hS₁int,
    integral_add hAint hmax_int, hAexp, hind.integral_max_gaussianReal_same hS₁law hS₂law,
    hS₁law.integral_eq, hS₂law.integral_eq, integral_id_gaussianReal]
  have hvar : (((∑ k : Fin K, nnSq (w₂ k)) * v : ℝ≥0) : ℝ) =
      (∑ k : Fin K, w₂ k ^ 2) * (v : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_sum]
    rfl
  rw [hvar]
  have hsumA : ∑ k : Fin K, (w₁ k * (2 * ε - μ) + w₂ k * (2 * ε)) =
      (-μ + 2 * ε) * (∑ k : Fin K, w₁ k) + 2 * ε * (∑ k : Fin K, w₂ k) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hsumA]
  ring

/-- Higher-dimensional robust adversarial training risk on `HDSample K`. -/
noncomputable def hdRobustRisk {K : ℕ} (μ : ℝ) (v : ℝ≥0) (lam ε : ℝ)
    (w₁ w₂ : Fin K → ℝ) : ℝ :=
  (1 / 3 : ℝ) *
      ∑ i : Fin 3, ∫ x : HDSample K, hdAdvMarginMax w₁ w₂ ε i x ∂(hdClassDist K μ v i) +
    (lam / 2) * (∑ k : Fin K, w₁ k ^ 2 + ∑ k : Fin K, w₂ k ^ 2)

/-- Definitional expansion of `hdRobustRisk`. -/
lemma hdRobustRisk_def {K : ℕ} (μ : ℝ) (v : ℝ≥0) (lam ε : ℝ) (w₁ w₂ : Fin K → ℝ) :
    hdRobustRisk μ v lam ε w₁ w₂ =
      (1 / 3 : ℝ) *
          ∑ i : Fin 3, ∫ x : HDSample K, hdAdvMarginMax w₁ w₂ ε i x ∂(hdClassDist K μ v i) +
        (lam / 2) * (∑ k : Fin K, w₁ k ^ 2 + ∑ k : Fin K, w₂ k ^ 2) :=
  rfl

/-- Closed-form quadratic/Euclidean-norm simplification of `hdRobustRisk`. -/
theorem hdRobustRisk_eq {K : ℕ} (μ : ℝ) (v : ℝ≥0) (lam : ℝ) {ε : ℝ} {w₁ w₂ : Fin K → ℝ}
    (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) :
    hdRobustRisk μ v lam ε w₁ w₂ =
      (-μ + 2 * ε) * (∑ k : Fin K, w₁ k) + (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) +
        √((∑ k : Fin K, w₂ k ^ 2) * (v : ℝ) / π) +
        (lam / 2) * (∑ k : Fin K, w₁ k ^ 2 + ∑ k : Fin K, w₂ k ^ 2) := by
  rw [hdRobustRisk_def]
  have hsum :
      (∑ i : Fin 3, ∫ x : HDSample K, hdAdvMarginMax w₁ w₂ ε i x ∂(hdClassDist K μ v i)) =
        3 * ((-μ + 2 * ε) * (∑ k : Fin K, w₁ k) + (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) +
          √((∑ k : Fin K, w₂ k ^ 2) * (v : ℝ) / π)) := by
    simp only [integral_hdAdvMarginMax_hdClassDist μ v hw₁ hw₂ hε, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum]
  ring

/-- Standard-deviation form of `hdRobustRisk_eq` for `v = ⟨σ ^ 2, sq_nonneg σ⟩` and `0 ≤ σ`. -/
theorem hdRobustRisk_eq_std {K : ℕ} (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (lam : ℝ) {ε : ℝ}
    {w₁ w₂ : Fin K → ℝ} (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) :
    hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε w₁ w₂ =
      (-μ + 2 * ε) * (∑ k : Fin K, w₁ k) + (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) +
        (σ / √π) * √(∑ k : Fin K, w₂ k ^ 2) +
        (lam / 2) * (∑ k : Fin K, w₁ k ^ 2 + ∑ k : Fin K, w₂ k ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [hdRobustRisk_eq μ v lam hw₁ hw₂ hε, hv]
  rw [show (∑ k : Fin K, w₂ k ^ 2) * σ ^ 2 / π = (σ ^ 2 / π) * (∑ k : Fin K, w₂ k ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]

end HighDimRisk

end Papers.arxiv_2506_05032
