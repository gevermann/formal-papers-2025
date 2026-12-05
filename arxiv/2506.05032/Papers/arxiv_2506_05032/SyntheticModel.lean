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

public import PaperLib.Probability.Distributions.GaussianMax
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2506_05032.FeatureAttribution

/-!
# Synthetic Ternary Cross-Class Data Model and Adversarial Pushforward Distributions

This module formalizes the $6$-dimensional ternary Gaussian data model, symmetric linear
hypothesis space, binary shared-feature cancellation remark, worst-case $\ell_\infty$ perturbation,
and adversarial class distributions from Section 4.1 and Appendices E.1–E.2 of Zeming Wei,
Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial
Training"* (`arXiv:2506.05032v1`):

1. **Sample space, linear logits, and binary cancellation (`Section 4.1`, `Appendix E.1`)**:
   - `Papers.arxiv_2506_05032.FeatureIdx` (`Fin 3 ⊕ Fin 3`) and
     `Papers.arxiv_2506_05032.Sample` (`FeatureIdx → ℝ`, equipped with Mathlib's `ℓ_∞` norm).
   - `Papers.arxiv_2506_05032.logit` and `Papers.arxiv_2506_05032.symmetricWeights`: symmetric
     three-class linear classifier $f_w(x)_i = w_1 x_{E,i} + w_2 \sum_{j \ne i} x_{C,j}$,
     identified with `linearClassifier (symmetricWeights w₁ w₂)` via `finSumFinEquiv`, plus
     `Papers.arxiv_2506_05032.logit_sub_eq` and
     `Papers.arxiv_2506_05032.binarySharedLogit_sub_eq`.
2. **Class and adversarial pushforward distributions (`Section 4.1`, `Appendix E.2`)**:
   - `Papers.arxiv_2506_05032.classCoordLaw` and `Papers.arxiv_2506_05032.classDist`: product
     Gaussian distribution $\mathcal{D}_i$ with $x_{E,i} \sim \mathcal{N}(\mu, \sigma^2)$,
     $x_{C,j} \sim \mathcal{N}(\mu, \sigma^2)$ ($j \ne i$), and Dirac-$0$ inactive coordinates.
   - `Papers.arxiv_2506_05032.worstCasePerturb`, `Papers.arxiv_2506_05032.advCoordLaw`, and
     `Papers.arxiv_2506_05032.advDist`: coordinatewise perturbation $\delta^*(i)$ and pushforward
     adversarial distribution $\hat{\mathcal{D}}_i = (x \mapsto x + \delta^*(i))_{\#}\mathcal{D}_i$.

## Main declarations

- `Papers.arxiv_2506_05032.FeatureIdx`, `Papers.arxiv_2506_05032.Sample`,
  `Papers.arxiv_2506_05032.otherClasses`, `Papers.arxiv_2506_05032.otherClasses_nonempty`,
  `Papers.arxiv_2506_05032.otherClasses_eq_pair`.
- `Papers.arxiv_2506_05032.logit`, `Papers.arxiv_2506_05032.featureEquiv`,
  `Papers.arxiv_2506_05032.symmetricWeights`,
  `Papers.arxiv_2506_05032.linearClassifier_symmetricWeights`,
  `Papers.arxiv_2506_05032.logit_sub_eq`,
  `Papers.arxiv_2506_05032.binarySharedLogit`,
  `Papers.arxiv_2506_05032.binarySharedLogit_sub_eq`.
- `Papers.arxiv_2506_05032.classCoordLaw`, `Papers.arxiv_2506_05032.classDist`,
  `Papers.arxiv_2506_05032.iIndepFun_eval_classDist`,
  `Papers.arxiv_2506_05032.hasLaw_eval_classDist`,
  `Papers.arxiv_2506_05032.ae_exclusive_inactive_eq_zero`,
  `Papers.arxiv_2506_05032.ae_crossClass_own_eq_zero`.
- `Papers.arxiv_2506_05032.worstCasePerturb`,
  `Papers.arxiv_2506_05032.worstCasePerturb_mem_closedBall`,
  `Papers.arxiv_2506_05032.advCoordLaw`, `Papers.arxiv_2506_05032.advDist`,
  `Papers.arxiv_2506_05032.hasLaw_eval_advDist`,
  `Papers.arxiv_2506_05032.iIndepFun_eval_advDist`,
  `Papers.arxiv_2506_05032.advDist_eq_map_add_worstCasePerturb`.

## Source correspondence

- Section 4.1 & Appendix E.1 (Data distribution & hypothesis space): `FeatureIdx`, `Sample`,
  `logit`, `symmetricWeights`, `linearClassifier_symmetricWeights`, `logit_sub_eq`,
  `classCoordLaw`, `classDist`.
- Appendix E.2: `worstCasePerturb`, `advCoordLaw`,
  `advDist`, `advDist_eq_map_add_worstCasePerturb`.
- Appendix E.1 (`\label{sec:high-dim}`, binary remark): `binarySharedLogit`,
  `binarySharedLogit_sub_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2506_05032

/-! ### Sample space, linear logits, and binary cancellation -/

section SampleAndLogits

/-- Feature coordinate index for the $6$-dimensional synthetic model: `Sum.inl j` indexes the
class-specific feature $x_{E,j}$ and `Sum.inr j` indexes the cross-class feature $x_{C,j}$. -/
abbrev FeatureIdx : Type := Fin 3 ⊕ Fin 3

/-- Sample space $\mathbb{R}^6$ for the synthetic model, equipped with Mathlib's `ℓ_∞` sup norm.
-/
abbrev Sample : Type := FeatureIdx → ℝ

/-- The two classes distinct from `i : Fin 3`. -/
def otherClasses (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.erase i

/-- Definitional expansion of `otherClasses`. -/
lemma otherClasses_def (i : Fin 3) : otherClasses i = Finset.univ.erase i :=
  rfl

/-- Membership characterization for `otherClasses`. -/
@[simp, grind =]
lemma mem_otherClasses_iff {i j : Fin 3} : j ∈ otherClasses i ↔ j ≠ i := by
  simp [otherClasses_def]

/-- `otherClasses i` is nonempty for every `i : Fin 3`. -/
lemma otherClasses_nonempty (i : Fin 3) : (otherClasses i).Nonempty := by
  refine ⟨i + 1, mem_otherClasses_iff.mpr ?_⟩
  fin_cases i <;> decide

/-- `otherClasses i` equals `{i + 1, i + 2}` in `Fin 3`. -/
lemma otherClasses_eq_pair (i : Fin 3) : otherClasses i = {i + 1, i + 2} := by
  ext j
  fin_cases i <;> fin_cases j <;> decide

/-- Linear classifier logit $f_w(x)_i = w_1 x_{E,i} + w_2 \sum_{j \ne i} x_{C,j}$ on `Sample`. -/
def logit (w₁ w₂ : ℝ) (x : Sample) (i : Fin 3) : ℝ :=
  w₁ * x (Sum.inl i) + w₂ * ∑ j ∈ otherClasses i, x (Sum.inr j)

/-- Definitional expansion of `logit`. -/
lemma logit_def (w₁ w₂ : ℝ) (x : Sample) (i : Fin 3) :
    logit w₁ w₂ x i = w₁ * x (Sum.inl i) + w₂ * ∑ j ∈ otherClasses i, x (Sum.inr j) :=
  rfl

/-- Canonical coordinate equivalence `FeatureIdx ≃ Fin 6` (`Fin 3 ⊕ Fin 3 ≃ Fin 6`). -/
abbrev featureEquiv : FeatureIdx ≃ Fin 6 :=
  finSumFinEquiv

/-- Symmetric linear weight matrix `W : Matrix (Fin 3) (Fin 6) ℝ` realizing `logit w₁ w₂` as
`linearClassifier (symmetricWeights w₁ w₂) (fun x k ↦ x (featureEquiv.symm k))`. -/
def symmetricWeights (w₁ w₂ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i k ↦
    match featureEquiv.symm k with
    | Sum.inl j => if j = i then w₁ else 0
    | Sum.inr j => if j ≠ i then w₂ else 0

/-- Definitional expansion of `symmetricWeights`. -/
lemma symmetricWeights_def (w₁ w₂ : ℝ) :
    symmetricWeights w₁ w₂ = Matrix.of fun i k ↦
      match featureEquiv.symm k with
      | Sum.inl j => if j = i then w₁ else 0
      | Sum.inr j => if j ≠ i then w₂ else 0 :=
  rfl

/-- Entrywise evaluation of `symmetricWeights` on exclusive coordinates. -/
@[simp, grind =]
lemma symmetricWeights_inl (w₁ w₂ : ℝ) (i j : Fin 3) :
    symmetricWeights w₁ w₂ i (featureEquiv (Sum.inl j)) = if j = i then w₁ else 0 := by
  simp [symmetricWeights_def]

/-- Entrywise evaluation of `symmetricWeights` on cross-class coordinates. -/
@[simp, grind =]
lemma symmetricWeights_inr (w₁ w₂ : ℝ) (i j : Fin 3) :
    symmetricWeights w₁ w₂ i (featureEquiv (Sum.inr j)) = if j ≠ i then w₂ else 0 := by
  simp [symmetricWeights_def]

/-- The general `linearClassifier` applied to `symmetricWeights w₁ w₂` and coordinate features
recovers `logit w₁ w₂`. -/
theorem linearClassifier_symmetricWeights (w₁ w₂ : ℝ) (x : Sample) (i : Fin 3) :
    linearClassifier (symmetricWeights w₁ w₂) (fun s k ↦ s (featureEquiv.symm k)) x i =
      logit w₁ w₂ x i := by
  rw [linearClassifier_apply, logit_def,
    ← featureEquiv.sum_comp (fun k : Fin 6 ↦
      symmetricWeights w₁ w₂ i k * x (featureEquiv.symm k)),
    Fintype.sum_sum_type]
  simp only [symmetricWeights_inl, Equiv.symm_apply_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, symmetricWeights_inr, ne_eq, ite_not,
    Finset.sum_ite, Finset.filter_ne', Finset.sum_const, nsmul_zero, zero_add, otherClasses_def,
    Finset.sum_erase_eq_sub, mul_sub, Finset.mul_sum]

/-- Pairwise logit difference between distinct classes `j ≠ i`: the shared third cross-class
coordinate cancels identically, yielding `w₁ * (x_{E,j} - x_{E,i}) + w₂ * (x_{C,i} - x_{C,j})`.
-/
theorem logit_sub_eq (w₁ w₂ : ℝ) (x : Sample) {i j : Fin 3} (hij : j ≠ i) :
    logit w₁ w₂ x j - logit w₁ w₂ x i =
      w₁ * (x (Sum.inl j) - x (Sum.inl i)) + w₂ * (x (Sum.inr i) - x (Sum.inr j)) := by
  rw [logit_def, logit_def, otherClasses_eq_pair i, otherClasses_eq_pair j]
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

/-- Two-class linear logits sharing a common cross-class feature `xC` with weight `w₂`. -/
def binarySharedLogit (w₁ w₂ xE₀ xE₁ xC : ℝ) : Fin 2 → ℝ
  | 0 => w₁ * xE₀ + w₂ * xC
  | 1 => w₁ * xE₁ + w₂ * xC

/-- Definitional expansion of `binarySharedLogit`. -/
lemma binarySharedLogit_def (w₁ w₂ xE₀ xE₁ xC : ℝ) (i : Fin 2) :
    binarySharedLogit w₁ w₂ xE₀ xE₁ xC i =
      match i with
      | 0 => w₁ * xE₀ + w₂ * xC
      | 1 => w₁ * xE₁ + w₂ * xC :=
  rfl

/-- In binary classification, any feature shared identically across both classes cancels from the
classification logit margin `f(x)_0 - f(x)_1`. -/
theorem binarySharedLogit_sub_eq (w₁ w₂ xE₀ xE₁ xC : ℝ) :
    binarySharedLogit w₁ w₂ xE₀ xE₁ xC 0 - binarySharedLogit w₁ w₂ xE₀ xE₁ xC 1 =
      w₁ * (xE₀ - xE₁) := by
  simp only [binarySharedLogit_def]
  ring

end SampleAndLogits

/-! ### Class distributions and adversarial pushforward distributions -/

section Distributions

/-- Coordinatewise marginal law for class `i : Fin 3` in the synthetic data model $\mathcal{D}_i$:
$\mathcal{N}(\mu, v)$ on active coordinates $x_{E,i}$ and $x_{C,j}$ ($j \ne i$), and Dirac-$0$ on
inactive coordinates. -/
noncomputable def classCoordLaw (μ : ℝ) (v : ℝ≥0) (i : Fin 3) : FeatureIdx → Measure ℝ
  | Sum.inl j => if j = i then gaussianReal μ v else gaussianReal 0 0
  | Sum.inr j => if j ≠ i then gaussianReal μ v else gaussianReal 0 0

/-- Definitional expansion of `classCoordLaw`. -/
lemma classCoordLaw_def (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (k : FeatureIdx) :
    classCoordLaw μ v i k =
      match k with
      | Sum.inl j => if j = i then gaussianReal μ v else gaussianReal 0 0
      | Sum.inr j => if j ≠ i then gaussianReal μ v else gaussianReal 0 0 :=
  rfl

/-- Each coordinate marginal `classCoordLaw μ v i k` is a probability measure. -/
instance instIsProbabilityMeasureClassCoordLaw (μ : ℝ) (v : ℝ≥0) (i : Fin 3)
    (k : FeatureIdx) : IsProbabilityMeasure (classCoordLaw μ v i k) := by
  cases k <;> dsimp [classCoordLaw] <;> split_ifs <;> infer_instance

/-- Class-$i$ sample distribution
$\mathcal{D}_i = \bigotimes_k \mathrm{classCoordLaw}(\mu, v, i, k)$ on `Sample`. -/
noncomputable def classDist (μ : ℝ) (v : ℝ≥0) (i : Fin 3) : Measure Sample :=
  Measure.pi (classCoordLaw μ v i)

/-- Definitional expansion of `classDist`. -/
lemma classDist_def (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    classDist μ v i = Measure.pi (classCoordLaw μ v i) :=
  rfl

/-- `classDist μ v i` is a probability measure on `Sample`. -/
instance instIsProbabilityMeasureClassDist (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    IsProbabilityMeasure (classDist μ v i) := by
  rw [classDist_def]
  infer_instance

/-- Coordinate evaluations are mutually independent under `classDist μ v i`. -/
theorem iIndepFun_eval_classDist (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    iIndepFun (fun k (x : Sample) ↦ x k) (classDist μ v i) := by
  rw [classDist_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Coordinate `k` has marginal law `classCoordLaw μ v i k` under `classDist μ v i`. -/
theorem hasLaw_eval_classDist (μ : ℝ) (v : ℝ≥0) (i : Fin 3) (k : FeatureIdx) :
    HasLaw (fun x : Sample ↦ x k) (classCoordLaw μ v i k) (classDist μ v i) := by
  rw [classDist_def]
  exact (measurePreserving_eval (classCoordLaw μ v i) k).hasLaw

private lemma ae_eval_eq_const_of_hasLaw_zero_var {μ : Measure Sample} {k : FeatureIdx} {c : ℝ}
    (hk : HasLaw (fun x : Sample ↦ x k) (gaussianReal c 0) μ) :
    ∀ᵐ x ∂μ, x k = c := by
  have hmap : μ.map (fun x : Sample ↦ x k) = Measure.dirac c := by
    rw [hk.map_eq, gaussianReal_zero_var]
  have hdirac : ∀ᵐ y ∂(μ.map fun x : Sample ↦ x k), y = c := by
    rw [hmap, ae_dirac_iff (MeasurableSet.singleton c)]
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hdirac

/-- Under `classDist μ v i`, inactive exclusive coordinates `x_{E,j}` (`j ≠ i`) equal `0` almost
surely. -/
theorem ae_exclusive_inactive_eq_zero (μ : ℝ) (v : ℝ≥0) {i j : Fin 3} (hij : j ≠ i) :
    ∀ᵐ x ∂(classDist μ v i), x (Sum.inl j) = 0 := by
  have hk : HasLaw (fun x : Sample ↦ x (Sum.inl j)) (gaussianReal 0 0) (classDist μ v i) := by
    simpa [classCoordLaw_def, hij] using hasLaw_eval_classDist μ v i (Sum.inl j)
  exact ae_eval_eq_const_of_hasLaw_zero_var hk

/-- Under `classDist μ v i`, the own-class cross-class coordinate `x_{C,i}` equals `0` almost
surely. -/
theorem ae_crossClass_own_eq_zero (μ : ℝ) (v : ℝ≥0) (i : Fin 3) :
    ∀ᵐ x ∂(classDist μ v i), x (Sum.inr i) = 0 := by
  have hk : HasLaw (fun x : Sample ↦ x (Sum.inr i)) (gaussianReal 0 0) (classDist μ v i) := by
    simpa [classCoordLaw_def] using hasLaw_eval_classDist μ v i (Sum.inr i)
  exact ae_eval_eq_const_of_hasLaw_zero_var hk

/-- Worst-case `ℓ_∞` adversarial perturbation $\delta^*(i)$ for class `i`: shifts $x_{E,i}$ and
$x_{C,j}$ ($j \ne i$) by $-\varepsilon$ and shifts $x_{E,j}$ ($j \ne i$) and $x_{C,i}$ by
$+\varepsilon$. -/
def worstCasePerturb (ε : ℝ) (i : Fin 3) : Sample
  | Sum.inl j => if j = i then -ε else ε
  | Sum.inr j => if j = i then ε else -ε

/-- Definitional expansion of `worstCasePerturb`. -/
lemma worstCasePerturb_def (ε : ℝ) (i : Fin 3) (k : FeatureIdx) :
    worstCasePerturb ε i k =
      match k with
      | Sum.inl j => if j = i then -ε else ε
      | Sum.inr j => if j = i then ε else -ε :=
  rfl

/-- Evaluation of `worstCasePerturb` on exclusive coordinates. -/
@[simp, grind =]
lemma worstCasePerturb_inl (ε : ℝ) (i j : Fin 3) :
    worstCasePerturb ε i (Sum.inl j) = if j = i then -ε else ε :=
  rfl

/-- Evaluation of `worstCasePerturb` on cross-class coordinates. -/
@[simp, grind =]
lemma worstCasePerturb_inr (ε : ℝ) (i j : Fin 3) :
    worstCasePerturb ε i (Sum.inr j) = if j = i then ε else -ε :=
  rfl

/-- When `0 ≤ ε`, `worstCasePerturb ε i` belongs to `Metric.closedBall 0 ε`. -/
theorem worstCasePerturb_mem_closedBall {ε : ℝ} (hε : 0 ≤ ε) (i : Fin 3) :
    worstCasePerturb ε i ∈ Metric.closedBall (0 : Sample) ε := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hε]
  intro k
  rcases k with j | j <;> by_cases hj : j = i <;>
    simp [hj, abs_of_nonneg hε]

/-- Coordinatewise marginal law of the adversarial data distribution $\hat{\mathcal{D}}_i$:
$\mathcal{N}(\mu - \varepsilon, v)$ on active coordinates and Dirac-$\varepsilon$ on inactive
coordinates. -/
noncomputable def advCoordLaw (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) : FeatureIdx → Measure ℝ
  | Sum.inl j => if j = i then gaussianReal (μ - ε) v else gaussianReal ε 0
  | Sum.inr j => if j ≠ i then gaussianReal (μ - ε) v else gaussianReal ε 0

/-- Definitional expansion of `advCoordLaw`. -/
lemma advCoordLaw_def (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) (k : FeatureIdx) :
    advCoordLaw μ v ε i k =
      match k with
      | Sum.inl j => if j = i then gaussianReal (μ - ε) v else gaussianReal ε 0
      | Sum.inr j => if j ≠ i then gaussianReal (μ - ε) v else gaussianReal ε 0 :=
  rfl

/-- Each coordinate marginal `advCoordLaw μ v ε i k` is a probability measure. -/
instance instIsProbabilityMeasureAdvCoordLaw (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3)
    (k : FeatureIdx) : IsProbabilityMeasure (advCoordLaw μ v ε i k) := by
  cases k <;> dsimp [advCoordLaw] <;> split_ifs <;> infer_instance

/-- Adversarial class-$i$ sample distribution $\hat{\mathcal{D}}_i$. -/
noncomputable def advDist (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) : Measure Sample :=
  Measure.pi (advCoordLaw μ v ε i)

/-- Definitional expansion of `advDist`. -/
lemma advDist_def (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    advDist μ v ε i = Measure.pi (advCoordLaw μ v ε i) :=
  rfl

/-- `advDist μ v ε i` is a probability measure on `Sample`. -/
instance instIsProbabilityMeasureAdvDist (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    IsProbabilityMeasure (advDist μ v ε i) := by
  rw [advDist_def]
  infer_instance

/-- Coordinate `k` has marginal law `advCoordLaw μ v ε i k` under `advDist μ v ε i`. -/
theorem hasLaw_eval_advDist (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) (k : FeatureIdx) :
    HasLaw (fun x : Sample ↦ x k) (advCoordLaw μ v ε i k) (advDist μ v ε i) := by
  rw [advDist_def]
  exact (measurePreserving_eval (advCoordLaw μ v ε i) k).hasLaw

/-- Coordinate evaluations are mutually independent under `advDist μ v ε i`. -/
theorem iIndepFun_eval_advDist (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    iIndepFun (fun k (x : Sample) ↦ x k) (advDist μ v ε i) := by
  rw [advDist_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Pushing `classDist μ v i` forward along `x ↦ x + worstCasePerturb ε i` produces
`advDist μ v ε i`. -/
theorem advDist_eq_map_add_worstCasePerturb (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (i : Fin 3) :
    (classDist μ v i).map (fun x ↦ x + worstCasePerturb ε i) = advDist μ v ε i := by
  rw [classDist_def, advDist_def]
  let shift : FeatureIdx → ℝ → ℝ := fun k t ↦ t + worstCasePerturb ε i k
  have hadd : (fun x : Sample ↦ x + worstCasePerturb ε i) = fun x k ↦ shift k (x k) := rfl
  have hmap : (Measure.pi (classCoordLaw μ v i)).map (fun x k ↦ shift k (x k)) =
      Measure.pi (fun k ↦ (classCoordLaw μ v i k).map (shift k)) :=
    Measure.pi_map_pi fun k ↦ (measurable_id.add_const _).aemeasurable
  have heq : (fun k ↦ (classCoordLaw μ v i k).map (shift k)) = advCoordLaw μ v ε i := by
    funext k
    rcases k with j | j <;> by_cases hj : j = i
    · simp [shift, classCoordLaw_def, advCoordLaw_def, hj, gaussianReal_map_add_const,
        sub_eq_add_neg]
    · simp [shift, classCoordLaw_def, advCoordLaw_def, hj]
    · simp [shift, classCoordLaw_def, advCoordLaw_def, hj]
    · simp [shift, classCoordLaw_def, advCoordLaw_def, hj, gaussianReal_map_add_const,
        sub_eq_add_neg]
  rw [hadd, hmap, heq]

end Distributions

end Papers.arxiv_2506_05032
