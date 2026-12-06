module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzhao Liang, Sizhe Xu, Chenggang Xie,
   Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe, "Abstain Mask Retain Core: Time Series
   Prediction by Adaptive Masking Loss with Representation Consistency", arXiv:2510.19980 (v1),
   https://arxiv.org/abs/2510.19980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_19980.AdaptiveMaskingLoss
public import Papers.arxiv_2510_19980.EmbeddingSimilarity
public import Papers.arxiv_2510_19980.InformationBottleneck

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Overall AMRC Training Objective and Ablation Configurations (`arXiv:2510.19980v1`)

Formalization of the joint Adaptive Masking Loss with Representation Consistency (AMRC) training
objective $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{\mathrm{pred}} +
\lambda_{\mathrm{AML}}\,\mathcal{L}_{\mathrm{AML}} +
\lambda_{\mathrm{ESP}}\,\mathcal{L}_{\mathrm{ESP}}$ from Section 4.3 (Equation (14), lines
455–477), default benchmark hyperparameters from Section 5.1 (line 497), ablation configurations
from Section 5.3 (lines 642–695), Appendix A Limitation 1 deactivation in the joint objective
(lines 750–752), global optimality characterization, and an end-to-end intended-domain synthesis
witness of Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren, Shu Yang, and
Takahiro Yabe, *"Abstain Mask Retain Core: Time Series Prediction by Adaptive Masking Loss with
Representation Consistency"* (`arXiv:2510.19980v1`,
`neurips_2025.tex`).

## Main declarations

* `Optimization.defaultLambdaAML`, `Optimization.defaultLambdaESP`: default benchmark objective
  weights $\lambda_{\mathrm{AML}} = 1$ and $\lambda_{\mathrm{ESP}} = 1$.
* `Optimization.amrcTotalLoss`, `Optimization.amrcTotalLoss_def`,
  `Optimization.amrcTotalLoss_zero_weights`, `Optimization.amrcTotalLoss_nonneg`,
  `Optimization.predLoss_le_amrcTotalLoss`, `Optimization.amrcTotalLoss_eq_zero_iff`: scalar AMRC
  joint training objective $\mathcal{L}_{\mathrm{total}}$, non-negativity, prediction-loss lower
  bound, and vanishing equivalence under strictly positive weights.
* `Optimization.batchPredMSE`, `Optimization.batchPredMSE_def`, `Optimization.batchPredMSE_nonneg`,
  `Optimization.batchPredMSE_eq_zero_iff`, `Optimization.optimalSampledMaskLen`,
  `Optimization.optimalSampledMaskLen_mem`, `Optimization.optimalSampledMaskLen_spec`,
  `Optimization.batchThreeStageAmlLoss`, `Optimization.batchThreeStageAmlLoss_def`,
  `Optimization.batchThreeStageAmlLoss_nonneg`, `Optimization.batchThreeStageAmrcTotalLoss`,
  `Optimization.batchThreeStageAmrcTotalLoss_def`,
  `Optimization.batchThreeStageAmrcTotalLoss_nonneg`: mini-batch prediction MSE, canonical
  per-sample optimal mask length selection $k_{s^*}$, mini-batch three-stage Adaptive Masking
  Loss, and the full mini-batch AMRC objective.
* `Optimization.amrcTotalLoss_default_weights`, `Optimization.amrcTotalLoss_baseline`,
  `Optimization.amrcTotalLoss_amlOnly`, `Optimization.amrcTotalLoss_espOnly`,
  `Optimization.amrcTotalLoss_synergy_decomp`,
  `Optimization.batchThreeStageAmrcTotalLoss_deactivated_aml`: ablation study configurations
  (baseline, AML-only, ESP-only, joint AMRC synergy decomposition) and Appendix A Limitation 1
  deactivation in the joint mini-batch objective.
* `Optimization.batchThreeStageAmrcTotalLoss_eq_zero_iff`,
  `Optimization.batchThreeStageAmrcTotalLoss_sampled_eq_zero_iff`,
  `Optimization.exists_endToEnd_amrc_witness`: global zero-loss optimality characterization across
  forecast accuracy, three-stage mask invariance, and pairwise embedding-target geometry, together
  with an end-to-end witness contrasting an unaligned collapsed forecaster against an AMRC-aligned
  core forecaster and strict prefix-masking mutual-information compression.

## Source correspondence

`neurips_2025.tex` (`arXiv:2510.19980v1`):

* Section 4.3 (Equation (14), lines 455–477) & Section 5.1 (line 497):
  `Optimization.defaultLambdaAML`, `Optimization.defaultLambdaESP`, `Optimization.amrcTotalLoss`,
  `Optimization.amrcTotalLoss_nonneg`, `Optimization.predLoss_le_amrcTotalLoss`,
  `Optimization.amrcTotalLoss_eq_zero_iff`, `Optimization.batchPredMSE`,
  `Optimization.optimalSampledMaskLen`, `Optimization.batchThreeStageAmlLoss`,
  `Optimization.batchThreeStageAmrcTotalLoss`,
  `Optimization.batchThreeStageAmrcTotalLoss_eq_zero_iff`,
  `Optimization.batchThreeStageAmrcTotalLoss_sampled_eq_zero_iff`,
  `Optimization.exists_endToEnd_amrc_witness`.
* Section 5.3 (lines 642–695):
  `Optimization.amrcTotalLoss_default_weights`, `Optimization.amrcTotalLoss_baseline`,
  `Optimization.amrcTotalLoss_amlOnly`, `Optimization.amrcTotalLoss_espOnly`,
  `Optimization.amrcTotalLoss_synergy_decomp`.
* Appendix A, Limitation 1 (lines 750–752):
  `Optimization.batchThreeStageAmrcTotalLoss_deactivated_aml`.
-/

public section

namespace Papers.arxiv_2510_19980.Optimization

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Default Hyperparameters and Scalar AMRC Total Objective -/

/-- Default Adaptive Masking Loss weight `lambdaAML = 1` used in benchmark training. -/
def defaultLambdaAML : ℝ := 1

theorem defaultLambdaAML_def : defaultLambdaAML = 1 := by
  unfold defaultLambdaAML
  rfl

/-- Default Embedding-Similarity Penalty weight `lambdaESP = 1` used in benchmark training. -/
def defaultLambdaESP : ℝ := 1

theorem defaultLambdaESP_def : defaultLambdaESP = 1 := by
  unfold defaultLambdaESP
  rfl

/-- Overall AMRC training objective `predLoss + lambdaAML * aml + lambdaESP * esp` combining
forecasting prediction loss with Adaptive Masking Loss and Embedding-Similarity Penalty. -/
def amrcTotalLoss (predLoss aml esp lambdaAML lambdaESP : ℝ) : ℝ :=
  predLoss + lambdaAML * aml + lambdaESP * esp

theorem amrcTotalLoss_def (predLoss aml esp lambdaAML lambdaESP : ℝ) :
    amrcTotalLoss predLoss aml esp lambdaAML lambdaESP =
      predLoss + lambdaAML * aml + lambdaESP * esp := by
  unfold amrcTotalLoss
  rfl

@[simp, grind =]
theorem amrcTotalLoss_zero_weights (predLoss aml esp : ℝ) :
    amrcTotalLoss predLoss aml esp 0 0 = predLoss := by
  simp [amrcTotalLoss_def]

/-- When all loss components and regularization weights are non-negative, `amrcTotalLoss` is
non-negative. -/
theorem amrcTotalLoss_nonneg {predLoss aml esp lambdaAML lambdaESP : ℝ}
    (hpred : 0 ≤ predLoss) (haml : 0 ≤ aml) (hesp : 0 ≤ esp)
    (hAML : 0 ≤ lambdaAML) (hESP : 0 ≤ lambdaESP) :
    0 ≤ amrcTotalLoss predLoss aml esp lambdaAML lambdaESP := by
  rw [amrcTotalLoss_def]
  positivity

/-- For non-negative auxiliary losses `aml`, `esp` and non-negative weights `lambdaAML`,
`lambdaESP`, the prediction loss is bounded above by the total AMRC objective. -/
theorem predLoss_le_amrcTotalLoss {predLoss aml esp lambdaAML lambdaESP : ℝ}
    (haml : 0 ≤ aml) (hesp : 0 ≤ esp) (hAML : 0 ≤ lambdaAML) (hESP : 0 ≤ lambdaESP) :
    predLoss ≤ amrcTotalLoss predLoss aml esp lambdaAML lambdaESP := by
  rw [amrcTotalLoss_def]
  linarith [mul_nonneg hAML haml, mul_nonneg hESP hesp]

/-- For non-negative loss components and strictly positive weights `0 < lambdaAML` and
`0 < lambdaESP`, `amrcTotalLoss` vanishes if and only if all three loss components vanish. -/
theorem amrcTotalLoss_eq_zero_iff {predLoss aml esp lambdaAML lambdaESP : ℝ}
    (hpred : 0 ≤ predLoss) (haml : 0 ≤ aml) (hesp : 0 ≤ esp)
    (hAML : 0 < lambdaAML) (hESP : 0 < lambdaESP) :
    amrcTotalLoss predLoss aml esp lambdaAML lambdaESP = 0 ↔
      predLoss = 0 ∧ aml = 0 ∧ esp = 0 := by
  rw [amrcTotalLoss_def]
  have h1 : 0 ≤ lambdaAML * aml := mul_nonneg hAML.le haml
  have h2 : 0 ≤ lambdaESP * esp := mul_nonneg hESP.le hesp
  constructor
  · intro hsum
    have hp : predLoss = 0 := by linarith
    have ha : lambdaAML * aml = 0 := by linarith
    have he : lambdaESP * esp = 0 := by linarith
    exact ⟨hp, (mul_eq_zero.mp ha).resolve_left hAML.ne',
      (mul_eq_zero.mp he).resolve_left hESP.ne'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-! ### Mini-Batch Prediction MSE, Mini-Batch AML, and Full Mini-Batch AMRC Objective -/

/-- Mini-batch Mean Squared Error `(1 / n) * ∑ i, sampleMSE (f (X i)) (Y i)` of a forecaster `f`
over `n` input-target pairs `(X i, Y i)`. -/
noncomputable def batchPredMSE {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, sampleMSE (f (X i)) (Y i)

theorem batchPredMSE_def {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    batchPredMSE f X Y = (1 / (n : ℝ)) * ∑ i : Fin n, sampleMSE (f (X i)) (Y i) := by
  unfold batchPredMSE
  rfl

/-- Mini-batch prediction MSE `batchPredMSE f X Y` is non-negative. -/
theorem batchPredMSE_nonneg {n L H D : ℕ}
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    0 ≤ batchPredMSE f X Y := by
  rw [batchPredMSE_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sampleMSE_nonneg _ _)

/-- For a non-empty mini-batch (`0 < n`) and positive target dimensions (`0 < H`, `0 < D`),
`batchPredMSE f X Y = 0` if and only if `f (X i) = Y i` for every sample `i : Fin n`. -/
theorem batchPredMSE_eq_zero_iff {n L H D : ℕ} (hn : 0 < n) (hH : 0 < H) (hD : 0 < D)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    batchPredMSE f X Y = 0 ↔ ∀ i : Fin n, f (X i) = Y i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn_pos.ne'
  rw [batchPredMSE_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sampleMSE_nonneg _ _]
  simp_rw [Finset.mem_univ, forall_true_left, sampleMSE_eq_zero_iff hH hD]

/-- Canonical optimal prefix mask length `k i (s* i)` selected from the sampled candidates `k i`
via `optimalMaskVariant` for sample `i` in a mini-batch. -/
noncomputable def optimalSampledMaskLen {n m L H D : ℕ} (hm : 0 < m)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin n → Fin m → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (i : Fin n) : ℕ :=
  k i (optimalMaskVariant hm (unmaskedVariantLoss sampleMSE f (X i) (Y i))
    (maskedVariantLoss sampleMSE f (k i) (X i) (Y i)))

theorem optimalSampledMaskLen_def {n m L H D : ℕ} (hm : 0 < m)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin n → Fin m → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (i : Fin n) :
    optimalSampledMaskLen hm f k X Y i =
      k i (optimalMaskVariant hm (unmaskedVariantLoss sampleMSE f (X i) (Y i))
        (maskedVariantLoss sampleMSE f (k i) (X i) (Y i))) := by
  unfold optimalSampledMaskLen
  rfl

/-- When all sampled mask candidates lie in `{1, ..., L}`, `optimalSampledMaskLen` also lies in
`{1, ..., L}` (and in particular is strictly positive). -/
theorem optimalSampledMaskLen_mem {n m L H D : ℕ} (hm : 0 < m)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin n → Fin m → ℕ)
    (hk : ∀ i : Fin n, ∀ s : Fin m, k i s ∈ Finset.Icc 1 L)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (i : Fin n) :
    optimalSampledMaskLen hm f k X Y i ∈ Finset.Icc 1 L :=
  hk i _

/-- `optimalSampledMaskLen` attains the sampled mask length at a maximizer `sStar : Fin m` of the
loss reduction `ℓ - ℓ_s`. -/
theorem optimalSampledMaskLen_spec {n m L H D : ℕ} (hm : 0 < m)
    (f : Matrix (Fin L) (Fin D) ℝ → Matrix (Fin H) (Fin D) ℝ)
    (k : Fin n → Fin m → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) (i : Fin n) :
    ∃ sStar : Fin m,
      optimalSampledMaskLen hm f k X Y i = k i sStar ∧
      IsMaxOn (fun s ↦ unmaskedVariantLoss sampleMSE f (X i) (Y i) -
        maskedVariantLoss sampleMSE f (k i) (X i) (Y i) s)
        (Finset.univ : Finset (Fin m)) sStar :=
  ⟨_, by unfold optimalSampledMaskLen; rfl, optimalMaskVariant_spec hm _ _⟩

/-- Mini-batch three-stage Adaptive Masking Loss averaging `threeStageAmlLoss` over `n` samples
with per-sample mask candidate tuples `k i : Fin m → ℕ` and optimal mask lengths `kStar i : ℕ`. -/
noncomputable def batchThreeStageAmlLoss {n m L D LE DE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    threeStageAmlLoss F (sampleMSE (F.forward (X i)) (Y i))
      (minSampledLoss hm (maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i)))
      (kStar i) (X i)

theorem batchThreeStageAmlLoss_def {n m L D LE DE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    batchThreeStageAmlLoss hm F k kStar X Y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        threeStageAmlLoss F (sampleMSE (F.forward (X i)) (Y i))
          (minSampledLoss hm (maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i)))
          (kStar i) (X i) := by
  unfold batchThreeStageAmlLoss
  exact (rfl : (1 / (n : ℝ)) * ∑ i : Fin n,
    threeStageAmlLoss F (sampleMSE (F.forward (X i)) (Y i)) _ _ _ = _)

/-- Mini-batch three-stage Adaptive Masking Loss is non-negative. -/
theorem batchThreeStageAmlLoss_nonneg {n m L D LE DE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ) :
    0 ≤ batchThreeStageAmlLoss hm F k kStar X Y := by
  rw [batchThreeStageAmlLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ threeStageAmlLoss_nonneg F _ _ _ _)

/-- Full mini-batch AMRC training objective combining mini-batch prediction MSE, mini-batch
three-stage AML loss, and mini-batch Embedding-Similarity Penalty `espLoss` on encoder embeddings
`i ↦ F.embed (X i)`. -/
noncomputable def batchThreeStageAmrcTotalLoss {n m L D LE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    (lambdaAML lambdaESP : ℝ) : ℝ :=
  amrcTotalLoss (batchPredMSE F.forward X Y)
    (batchThreeStageAmlLoss hm F k kStar X Y)
    (espLoss (fun i ↦ F.embed (X i)) Y) lambdaAML lambdaESP

theorem batchThreeStageAmrcTotalLoss_def {n m L D LE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    (lambdaAML lambdaESP : ℝ) :
    batchThreeStageAmrcTotalLoss hm F k kStar X Y lambdaAML lambdaESP =
      amrcTotalLoss (batchPredMSE F.forward X Y)
        (batchThreeStageAmlLoss hm F k kStar X Y)
        (espLoss (fun i ↦ F.embed (X i)) Y) lambdaAML lambdaESP := by
  unfold batchThreeStageAmrcTotalLoss
  exact (rfl : amrcTotalLoss (batchPredMSE F.forward X Y)
    (batchThreeStageAmlLoss hm F k kStar X Y)
    (espLoss (fun i ↦ F.embed (X i)) Y) lambdaAML lambdaESP = _)

/-- For non-negative regularization weights `0 ≤ lambdaAML` and `0 ≤ lambdaESP`, the full mini-batch
AMRC objective `batchThreeStageAmrcTotalLoss` is non-negative. -/
theorem batchThreeStageAmrcTotalLoss_nonneg {n m L D LE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    {lambdaAML lambdaESP : ℝ} (hAML : 0 ≤ lambdaAML) (hESP : 0 ≤ lambdaESP) :
    0 ≤ batchThreeStageAmrcTotalLoss hm F k kStar X Y lambdaAML lambdaESP := by
  rw [batchThreeStageAmrcTotalLoss_def]
  exact amrcTotalLoss_nonneg (batchPredMSE_nonneg F.forward X Y)
    (batchThreeStageAmlLoss_nonneg hm F _ _ _ _)
    (espLoss_nonneg (fun i ↦ F.embed (X i)) Y) hAML hESP

/-! ### Ablation Study Configurations and Limitation 1 Deactivation -/

@[simp, grind =]
theorem amrcTotalLoss_default_weights (pred aml esp : ℝ) :
    amrcTotalLoss pred aml esp defaultLambdaAML defaultLambdaESP = pred + aml + esp := by
  rw [amrcTotalLoss_def, defaultLambdaAML_def, defaultLambdaESP_def]
  ring

/-- Baseline ablation configuration (`lambdaAML = 0, lambdaESP = 0`): reduces `amrcTotalLoss` to
the unregularized prediction loss `pred`. -/
theorem amrcTotalLoss_baseline (pred aml esp : ℝ) :
    amrcTotalLoss pred aml esp 0 0 = pred :=
  amrcTotalLoss_zero_weights pred aml esp

@[simp, grind =]
theorem amrcTotalLoss_amlOnly (pred aml esp : ℝ) :
    amrcTotalLoss pred aml esp 1 0 = pred + aml := by
  rw [amrcTotalLoss_def]
  ring

@[simp, grind =]
theorem amrcTotalLoss_espOnly (pred aml esp : ℝ) :
    amrcTotalLoss pred aml esp 0 1 = pred + esp := by
  rw [amrcTotalLoss_def]
  ring

/-- Synergy decomposition of the joint AMRC configuration (`lambdaAML = 1, lambdaESP = 1`) as the
AML-only configuration (`lambdaAML = 1, lambdaESP = 0`) plus the ESP regularization term. -/
theorem amrcTotalLoss_synergy_decomp (pred aml esp : ℝ) :
    amrcTotalLoss pred aml esp 1 1 = amrcTotalLoss pred aml esp 1 0 + esp := by
  rw [amrcTotalLoss_def, amrcTotalLoss_def]
  ring

/-- Appendix A Limitation 1 deactivation in the joint mini-batch objective: when no sampled prefix
mask improves upon the unmasked prediction MSE for any sample in the mini-batch,
`batchThreeStageAmlLoss` vanishes and `batchThreeStageAmrcTotalLoss` reduces to
`batchPredMSE F.forward X Y + lambdaESP * espLoss (fun i ↦ F.embed (X i)) Y`. -/
theorem batchThreeStageAmrcTotalLoss_deactivated_aml {n m L D LE LB DB H : ℕ} (hm : 0 < m)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    (hge : ∀ (i : Fin n) (s : Fin m),
      sampleMSE (F.forward (X i)) (Y i) ≤
        maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i) s)
    (lambdaAML lambdaESP : ℝ) :
    batchThreeStageAmrcTotalLoss hm F k kStar X Y lambdaAML lambdaESP =
      batchPredMSE F.forward X Y + lambdaESP * espLoss (fun i ↦ F.embed (X i)) Y := by
  have haml : batchThreeStageAmlLoss hm F k kStar X Y = 0 := by
    rw [batchThreeStageAmlLoss_def]
    have hsum : (∑ i : Fin n,
        threeStageAmlLoss F (sampleMSE (F.forward (X i)) (Y i))
          (minSampledLoss hm (maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i)))
          (kStar i) (X i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        threeStageAmlLoss_minSampledLoss_eq_zero_of_forall_le hm F (sampleMSE_nonneg _ _)
          (hge i) (kStar i) (X i)
    rw [hsum, mul_zero]
  rw [batchThreeStageAmrcTotalLoss_def, haml, amrcTotalLoss_def, mul_zero, add_zero]

/-! ### Global Optimality Characterization and End-to-End Intended-Domain Witness -/

private lemma threeStageAmlLoss_eq_zero_iff_stages {L D LE DE LB DB H : ℕ}
    (F : ThreeStageForecaster L D LE DE LB DB H)
    (ℓ ℓStar : ℝ) (hℓ : 0 ≤ ℓ) (hLE : 0 < LE) (hDE : 0 < DE)
    (hLB : 0 < LB) (hDB : 0 < DB) (hH : 0 < H) (hD : 0 < D)
    (kStar : ℕ) (X : Matrix (Fin L) (Fin D) ℝ) :
    threeStageAmlLoss F ℓ ℓStar kStar X = 0 ↔
      ℓ = 0 ∨ ℓ ≤ ℓStar ∨
        (F.embed X = F.embed (prefixMask kStar X) ∧
         F.backbone (F.embed X) = F.backbone (F.embed (prefixMask kStar X)) ∧
         F.forward X = F.forward (prefixMask kStar X)) := by
  rw [threeStageAmlLoss_def, ThreeStageForecaster.forward_def,
    ThreeStageForecaster.forward_def, mul_eq_zero, amlWeight_eq_zero_iff hℓ, or_assoc]
  refine or_congr_right (or_congr_right ?_)
  have h1 : 0 ≤ sampleMSE (F.embed X) (F.embed (prefixMask kStar X)) := sampleMSE_nonneg _ _
  have h2 : 0 ≤ sampleMSE (F.backbone (F.embed X))
      (F.backbone (F.embed (prefixMask kStar X))) := sampleMSE_nonneg _ _
  have h3 : 0 ≤ sampleMSE (F.predictor (F.backbone (F.embed X)))
      (F.predictor (F.backbone (F.embed (prefixMask kStar X)))) := sampleMSE_nonneg _ _
  rw [← sampleMSE_eq_zero_iff hLE hDE, ← sampleMSE_eq_zero_iff hLB hDB,
    ← sampleMSE_eq_zero_iff hH hD]
  constructor
  · intro hsum
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    linarith

/-- Global optimality characterization of the full mini-batch AMRC objective: for a non-empty
mini-batch (`0 < n`), positive mask sample count (`0 < m`), positive layer dimensions
(`0 < LE`, `0 < LB`, `0 < DB`, `0 < H`, `0 < D`), and strictly positive weights (`0 < lambdaAML`,
`0 < lambdaESP`), `batchThreeStageAmrcTotalLoss` vanishes if and only if (i) every sample forecast
matches its ground truth, (ii) every sample either attains zero unmasked MSE, experiences no
strict loss improvement under sampled prefix masks, or achieves full three-stage representation
invariance at `kStar i`, and (iii) all pairwise normalized squared Frobenius distances in embedding
space match those in target space. -/
theorem batchThreeStageAmrcTotalLoss_eq_zero_iff {n m L D LE LB DB H : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hLE : 0 < LE)
    (hLB : 0 < LB) (hDB : 0 < DB) (hH : 0 < H) (hD : 0 < D)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ) (kStar : Fin n → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    {lambdaAML lambdaESP : ℝ} (hAML : 0 < lambdaAML) (hESP : 0 < lambdaESP) :
    batchThreeStageAmrcTotalLoss hm F k kStar X Y lambdaAML lambdaESP = 0 ↔
      (∀ i : Fin n, F.forward (X i) = Y i) ∧
      (∀ i : Fin n,
        sampleMSE (F.forward (X i)) (Y i) = 0 ∨
        sampleMSE (F.forward (X i)) (Y i) ≤
          minSampledLoss hm (maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i)) ∨
        (F.embed (X i) = F.embed (prefixMask (kStar i) (X i)) ∧
         F.backbone (F.embed (X i)) = F.backbone (F.embed (prefixMask (kStar i) (X i))) ∧
         F.forward (X i) = F.forward (prefixMask (kStar i) (X i)))) ∧
      (∀ i j : Fin n,
        normSqFrobPairDist (fun r ↦ F.embed (X r)) i j = normSqFrobPairDist Y i j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn_pos.ne'
  rw [batchThreeStageAmrcTotalLoss_def,
    amrcTotalLoss_eq_zero_iff (batchPredMSE_nonneg _ _ _)
      (batchThreeStageAmlLoss_nonneg hm _ _ _ _ _) (espLoss_nonneg _ _) hAML hESP,
    batchPredMSE_eq_zero_iff hn hH hD, espLoss_eq_zero_iff hn,
    batchThreeStageAmlLoss_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ threeStageAmlLoss_nonneg _ _ _ _ _]
  simp_rw [Finset.mem_univ, forall_true_left,
    threeStageAmlLoss_eq_zero_iff_stages F _ _ (sampleMSE_nonneg _ _) hLE hD hLB hDB hH hD]

/-- Global optimality characterization of the full mini-batch AMRC objective when `kStar` is
selected canonically from the sampled mask tuples `k` via `optimalSampledMaskLen`. -/
theorem batchThreeStageAmrcTotalLoss_sampled_eq_zero_iff {n m L D LE LB DB H : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hLE : 0 < LE)
    (hLB : 0 < LB) (hDB : 0 < DB) (hH : 0 < H) (hD : 0 < D)
    (F : ThreeStageForecaster L D LE D LB DB H)
    (k : Fin n → Fin m → ℕ)
    (X : Fin n → Matrix (Fin L) (Fin D) ℝ)
    (Y : Fin n → Matrix (Fin H) (Fin D) ℝ)
    {lambdaAML lambdaESP : ℝ} (hAML : 0 < lambdaAML) (hESP : 0 < lambdaESP) :
    let kStar := optimalSampledMaskLen hm F.forward k X Y
    batchThreeStageAmrcTotalLoss hm F k kStar X Y lambdaAML lambdaESP = 0 ↔
      (∀ i : Fin n, F.forward (X i) = Y i) ∧
      (∀ i : Fin n,
        sampleMSE (F.forward (X i)) (Y i) = 0 ∨
        sampleMSE (F.forward (X i)) (Y i) ≤
          minSampledLoss hm (maskedVariantLoss sampleMSE F.forward (k i) (X i) (Y i)) ∨
        (F.embed (X i) = F.embed (prefixMask (kStar i) (X i)) ∧
         F.backbone (F.embed (X i)) = F.backbone (F.embed (prefixMask (kStar i) (X i))) ∧
         F.forward (X i) = F.forward (prefixMask (kStar i) (X i)))) ∧
      (∀ i j : Fin n,
        normSqFrobPairDist (fun r ↦ F.embed (X r)) i j = normSqFrobPairDist Y i j) :=
  batchThreeStageAmrcTotalLoss_eq_zero_iff hn hm hLE hLB hDB hH hD F k
    (optimalSampledMaskLen hm F.forward k X Y) X Y hAML hESP

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma sampleMSE_fin2_const_eq (a b : ℝ) :
    sampleMSE (Matrix.of fun (_ _ : Fin 2) ↦ a) (Matrix.of fun (_ _ : Fin 2) ↦ b) =
      (a - b) ^ 2 := by
  rw [sampleMSE_def, frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private def witnessBatchX (i : Fin 3) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (r : Fin 4) (_ : Fin 2) ↦
    if (r : ℕ) < 2 then (if i.1 = 1 ∧ r.1 = 0 then 2 else 1)
    else (if i.1 = 2 then 2 else 0)

private def witnessBatchY (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (_ _ : Fin 2) ↦ if i.1 = 2 then 2 else 0

private def witnessMaskK : Fin 3 → Fin 2 → ℕ := fun _ ↦ ![1, 2]

private def witnessMaskKStar : Fin 3 → ℕ := fun _ ↦ 2

private noncomputable def witnessRawForecaster : ThreeStageForecaster 4 2 4 2 4 2 2 where
  embed M := Matrix.of fun (r : Fin 4) (_ : Fin 2) ↦ if r.1 = 1 then M 1 0 - 1 else 0
  backbone M := M
  predictor M := Matrix.of fun (_ _ : Fin 2) ↦ 3 + (3 / 2 : ℝ) * M 1 0

private def witnessCoreForecaster : ThreeStageForecaster 4 2 4 2 4 2 2 where
  embed M := Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    prefixMask 2 M ⟨2 + i.1 % 2, by omega⟩ j
  backbone M := M
  predictor M := Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ M ⟨2 + i.1, by omega⟩ j

private lemma witnessRaw_embed_eq_zero (i : Fin 3) :
    witnessRawForecaster.embed (witnessBatchX i) = 0 := by
  ext r c; fin_cases i <;> fin_cases r <;> simp [witnessRawForecaster, witnessBatchX]

private lemma witnessRaw_forward_unmasked (i : Fin 3) :
    witnessRawForecaster.forward (witnessBatchX i) = Matrix.of fun (_ _ : Fin 2) ↦ 3 := by
  rw [ThreeStageForecaster.forward_def, witnessRaw_embed_eq_zero]
  ext r c; simp [witnessRawForecaster]

private lemma witnessRaw_forward_mask_one (i : Fin 3) :
    witnessRawForecaster.forward (prefixMask 1 (witnessBatchX i)) =
      Matrix.of fun (_ _ : Fin 2) ↦ 3 := by
  rw [ThreeStageForecaster.forward_def]
  have h10 : prefixMask 1 (witnessBatchX i) 1 0 = 1 := by
    fin_cases i <;> simp [prefixMask_apply, witnessBatchX]
  ext r c; simp only [witnessRawForecaster, Matrix.of_apply, h10]; norm_num

private lemma witnessRaw_forward_mask_two (i : Fin 3) :
    witnessRawForecaster.forward (prefixMask 2 (witnessBatchX i)) =
      Matrix.of fun (_ _ : Fin 2) ↦ 3 / 2 := by
  rw [ThreeStageForecaster.forward_def]
  have h10 : prefixMask 2 (witnessBatchX i) 1 0 = 0 := by simp [prefixMask_apply]
  ext r c; simp only [witnessRawForecaster, Matrix.of_apply, h10]; norm_num

private lemma witnessRaw_kStar_isMaxOn (i : Fin 3) :
    witnessMaskKStar i = witnessMaskK i 1 ∧
      IsMaxOn (fun s ↦
        unmaskedVariantLoss sampleMSE witnessRawForecaster.forward
          (witnessBatchX i) (witnessBatchY i) -
        maskedVariantLoss sampleMSE witnessRawForecaster.forward
          (witnessMaskK i) (witnessBatchX i) (witnessBatchY i) s)
        (Finset.univ : Finset (Fin 2)) 1 := by
  refine ⟨rfl, fun s _ ↦ ?_⟩
  change unmaskedVariantLoss sampleMSE witnessRawForecaster.forward
      (witnessBatchX i) (witnessBatchY i) -
    maskedVariantLoss sampleMSE witnessRawForecaster.forward
      (witnessMaskK i) (witnessBatchX i) (witnessBatchY i) s ≤
    unmaskedVariantLoss sampleMSE witnessRawForecaster.forward
      (witnessBatchX i) (witnessBatchY i) -
    maskedVariantLoss sampleMSE witnessRawForecaster.forward
      (witnessMaskK i) (witnessBatchX i) (witnessBatchY i) 1
  rw [unmaskedVariantLoss_def, maskedVariantLoss_def, maskedVariantLoss_def,
    maskedVariant_def, maskedVariant_def, witnessRaw_forward_unmasked]
  have hk0 : witnessMaskK i 0 = 1 := rfl
  have hk1 : witnessMaskK i 1 = 2 := rfl
  fin_cases s <;> dsimp
  · rw [hk0, hk1, witnessRaw_forward_mask_one, witnessRaw_forward_mask_two]
    fin_cases i <;> simp [witnessBatchY, sampleMSE_fin2_const_eq] <;> norm_num
  · rfl

private lemma witnessRaw_pred_pos :
    0 < batchPredMSE witnessRawForecaster.forward witnessBatchX witnessBatchY := by
  rw [batchPredMSE_def, Fin.sum_univ_three]
  have hs : ∀ i : Fin 3,
      sampleMSE (witnessRawForecaster.forward (witnessBatchX i)) (witnessBatchY i) =
        if i.1 = 2 then 1 else 9 := fun i ↦ by
    rw [witnessRaw_forward_unmasked]
    fin_cases i <;> simp [witnessBatchY, sampleMSE_fin2_const_eq] <;> norm_num
  simp_rw [hs]; norm_num

private lemma witnessRaw_aml_pos :
    0 < batchThreeStageAmlLoss (by decide : 0 < 2) witnessRawForecaster
      witnessMaskK witnessMaskKStar witnessBatchX witnessBatchY := by
  rw [batchThreeStageAmlLoss_def, Fin.sum_univ_three]
  set ℓs0 := maskedVariantLoss sampleMSE witnessRawForecaster.forward
    (witnessMaskK 0) (witnessBatchX 0) (witnessBatchY 0)
  have hℓ :
      sampleMSE (witnessRawForecaster.forward (witnessBatchX 0)) (witnessBatchY 0) = 9 := by
    rw [witnessRaw_forward_unmasked]; simp [witnessBatchY, sampleMSE_fin2_const_eq]; norm_num
  have hℓ1 : ℓs0 1 = 9 / 4 := by
    dsimp only [ℓs0]; rw [maskedVariantLoss_def, maskedVariant_def]
    have hk1 : witnessMaskK 0 1 = 2 := rfl
    rw [hk1, witnessRaw_forward_mask_two]; simp [witnessBatchY, sampleMSE_fin2_const_eq]; norm_num
  have h0_pos :
      0 < threeStageAmlLoss witnessRawForecaster
        (sampleMSE (witnessRawForecaster.forward (witnessBatchX 0)) (witnessBatchY 0))
        (minSampledLoss (by decide : 0 < 2) ℓs0)
        (witnessMaskKStar 0) (witnessBatchX 0) := by
    rw [threeStageAmlLoss_pos_iff witnessRawForecaster _ _ (sampleMSE_nonneg _ _)
      (by decide) (by decide)]
    have hpos :
        0 < sampleMSE (witnessRawForecaster.forward (witnessBatchX 0)) (witnessBatchY 0) := by
      rw [hℓ]; norm_num
    have hle : minSampledLoss (by decide : 0 < 2) ℓs0 ≤ 9 / 4 :=
      (minSampledLoss_le (by decide : 0 < 2) ℓs0 1).trans_eq hℓ1
    have hlt :
        minSampledLoss (by decide : 0 < 2) ℓs0 <
          sampleMSE (witnessRawForecaster.forward (witnessBatchX 0)) (witnessBatchY 0) := by
      rw [hℓ]; exact lt_of_le_of_lt hle (by norm_num)
    refine ⟨hpos, hlt, fun hEq ↦ ?_⟩
    have h10 := congr_fun (congr_fun hEq 1) 0
    rw [witnessRaw_embed_eq_zero] at h10
    simp only [Matrix.zero_apply, witnessRawForecaster, Matrix.of_apply, witnessMaskKStar,
      prefixMask_apply] at h10
    norm_num at h10
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg h0_pos (threeStageAmlLoss_nonneg _ _ _ _ _))
    (threeStageAmlLoss_nonneg _ _ _ _ _))

private lemma witnessRaw_esp_pos :
    0 < espLoss (fun i ↦ witnessRawForecaster.embed (witnessBatchX i)) witnessBatchY := by
  refine espLoss_pos_of_collapse _ witnessBatchY
    (fun i j ↦ by rw [witnessRaw_embed_eq_zero, witnessRaw_embed_eq_zero])
    (by decide) (by decide) ⟨0, 2, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0; simp [witnessBatchY] at h00

private lemma witnessRaw_total_gt :
    batchPredMSE witnessRawForecaster.forward witnessBatchX witnessBatchY <
      batchThreeStageAmrcTotalLoss (by decide : 0 < 2) witnessRawForecaster
        witnessMaskK witnessMaskKStar witnessBatchX witnessBatchY 1 1 := by
  rw [batchThreeStageAmrcTotalLoss_def, amrcTotalLoss_def, one_mul, one_mul, add_assoc]
  exact lt_add_of_pos_right _ (add_pos witnessRaw_aml_pos witnessRaw_esp_pos)

private lemma witnessCore_forward_eq (i : Fin 3) :
    witnessCoreForecaster.forward (witnessBatchX i) = witnessBatchY i := by
  rw [ThreeStageForecaster.forward_def]; ext r c
  fin_cases i <;> fin_cases r <;>
    simp [witnessCoreForecaster, witnessBatchX, witnessBatchY, prefixMask_apply]

private lemma witnessCore_pred_zero :
    batchPredMSE witnessCoreForecaster.forward witnessBatchX witnessBatchY = 0 :=
  (batchPredMSE_eq_zero_iff (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2)
    witnessCoreForecaster.forward witnessBatchX witnessBatchY).mpr witnessCore_forward_eq

private lemma witnessCore_embed_prefixMask (M : Matrix (Fin 4) (Fin 2) ℝ) :
    witnessCoreForecaster.embed (prefixMask 2 M) = witnessCoreForecaster.embed M := by
  ext i j; simp only [witnessCoreForecaster, Matrix.of_apply, prefixMask_apply]
  have hi : ¬ (2 + i.1 % 2 < 2) := by omega
  simp [hi]

private lemma witnessCore_aml_zero :
    batchThreeStageAmlLoss (by decide : 0 < 2) witnessCoreForecaster
      witnessMaskK witnessMaskKStar witnessBatchX witnessBatchY = 0 := by
  rw [batchThreeStageAmlLoss_def]
  have hsum : (∑ i : Fin 3,
      threeStageAmlLoss witnessCoreForecaster
        (sampleMSE (witnessCoreForecaster.forward (witnessBatchX i)) (witnessBatchY i))
        (minSampledLoss (by decide : 0 < 2)
          (maskedVariantLoss sampleMSE witnessCoreForecaster.forward
            (witnessMaskK i) (witnessBatchX i) (witnessBatchY i)))
        (witnessMaskKStar i) (witnessBatchX i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [threeStageAmlLoss_eq_zero_iff witnessCoreForecaster _ _ (sampleMSE_nonneg _ _)
      (by decide) (by decide)]
    exact Or.inr (Or.inr (witnessCore_embed_prefixMask (witnessBatchX i)).symm)
  rw [hsum, mul_zero]

private lemma witnessCore_esp_eq_zero :
    espLoss (fun i ↦ witnessCoreForecaster.embed (witnessBatchX i)) witnessBatchY = 0 := by
  rw [espLoss_eq_zero_iff (by decide : 0 < 3)]
  intro a b
  rw [normSqFrobPairDist_def, normSqFrobPairDist_def, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq]
  have hrow : ∀ r : Fin 4, ∀ c : Fin 2,
      (witnessCoreForecaster.embed (witnessBatchX a) -
        witnessCoreForecaster.embed (witnessBatchX b)) r c =
      (witnessBatchY a - witnessBatchY b) ⟨r.1 % 2, by omega⟩ c := by
    intro r c
    fin_cases a <;> fin_cases b <;> fin_cases r <;>
      simp [witnessCoreForecaster, witnessBatchX, witnessBatchY, prefixMask_apply]
  simp_rw [hrow]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Nat.zero_mod, Fin.val_one, show (1 : ℕ) % 2 = 1 by decide,
    Fin.val_two, Nat.mod_self, Fin.sum_univ_two]
  norm_num; ring

private lemma witnessCore_total_zero :
    batchThreeStageAmrcTotalLoss (by decide : 0 < 2) witnessCoreForecaster
      witnessMaskK witnessMaskKStar witnessBatchX witnessBatchY 1 1 = 0 := by
  rw [batchThreeStageAmrcTotalLoss_def, witnessCore_pred_zero, witnessCore_aml_zero,
    witnessCore_esp_eq_zero, amrcTotalLoss_def]
  ring

private lemma mutualInfoRV_comp_eq_of_leftInverse {Ω α β α' β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace α'] [MeasurableSpace β']
    {U : Ω → α} {V : Ω → β} {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : α → α'} (hf : Measurable f) {g : α' → α} (hg : Measurable g) (hgf : g ∘ f = id)
    {h : β → β'} (hh : Measurable h) {k : β' → β} (hk : Measurable k) (hkh : k ∘ h = id) :
    InformationTheory.mutualInfoRV (f ∘ U) (h ∘ V) P =
      InformationTheory.mutualInfoRV U V P := by
  refine le_antisymm (InformationTheory.mutualInfoRV_comp_le hU hV hf hh) ?_
  have hU' : g ∘ (f ∘ U) = U := funext fun ω ↦ congrFun hgf (U ω)
  have hV' : k ∘ (h ∘ V) = V := funext fun ω ↦ congrFun hkh (V ω)
  conv_lhs => rw [← hU', ← hV']
  exact InformationTheory.mutualInfoRV_comp_le
    (hf.comp_aemeasurable hU) (hh.comp_aemeasurable hV) hg hk

private lemma mutualInfoReal_id_comp_eq_sum {Ω γ : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (f : Ω → γ) (hf : Measurable f) :
    InformationTheory.mutualInfoReal id f P =
      ∑ y : γ, Real.negMulLog ((P.map f).real {y}) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [InformationTheory.mutualInfoReal_comm measurable_id.aemeasurable hf.aemeasurable,
    InformationTheory.mutualInfoReal_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      hf.aemeasurable measurable_id.aemeasurable,
    show InformationTheory.condEntropyRVReal f id P =
      InformationTheory.condEntropyRVReal (f ∘ id) id P from rfl,
    InformationTheory.condEntropyRVReal_comp_self hf measurable_id.aemeasurable, sub_zero,
    InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def]

private lemma uniformFin3_map_real_singleton {γ : Type*} [DecidableEq γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (f : Fin 3 → γ) (hf : Measurable f)
    (y : γ) :
    ((PMF.uniformFintype (Fin 3)).toMeasure.map f).real {y} =
      ∑ i : Fin 3, if f i = y then (1 / 3 : ℝ) else 0 := by
  let P : MeasureTheory.Measure (Fin 3) := (PMF.uniformFintype (Fin 3)).toMeasure
  have hP_sing : ∀ i : Fin 3, P.real {i} = 1 / 3 := fun i ↦ by
    rw [MeasureTheory.Measure.real,
      (PMF.uniformFintype (Fin 3)).toMeasure_apply_singleton i (measurableSet_singleton i),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
    norm_num
  have hpre : f ⁻¹' {y} =
      ((Finset.univ.filter (fun i : Fin 3 ↦ f i = y) : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i; simp
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.map_apply hf (measurableSet_singleton y),
    hpre, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top P _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact hP_sing i
  · rfl

private lemma witness_mutualInfoReal_bounds :
    let P : MeasureTheory.Measure (Fin 3) := (PMF.uniformFintype (Fin 3)).toMeasure
    0 < InformationTheory.mutualInfoReal witnessBatchX (prefixMask 2 ∘ witnessBatchX) P ∧
      InformationTheory.mutualInfoReal witnessBatchX (prefixMask 2 ∘ witnessBatchX) P <
        InformationTheory.mutualInfoReal witnessBatchX witnessBatchX P := by
  intro P
  let decX : Matrix (Fin 4) (Fin 2) ℝ → Fin 3 := fun M ↦
    if M 0 0 = 2 then ⟨1, by decide⟩ else if M 2 0 = 2 then ⟨2, by decide⟩ else ⟨0, by decide⟩
  have hdecX : Measurable decX := by
    have h00 : Measurable (fun M : Matrix (Fin 4) (Fin 2) ℝ ↦ M 0 0) :=
      (measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (0 : Fin 4))
    have h20 : Measurable (fun M : Matrix (Fin 4) (Fin 2) ℝ ↦ M 2 0) :=
      (measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (2 : Fin 4))
    exact Measurable.ite ((measurableSet_singleton (2 : ℝ)).preimage h00) measurable_const
      (Measurable.ite ((measurableSet_singleton (2 : ℝ)).preimage h20)
        measurable_const measurable_const)
  have hdecX_comp : decX ∘ witnessBatchX = id := by
    funext i; fin_cases i <;> simp [decX, witnessBatchX]
  let suffixCode : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
  let encSuffix : Bool → Matrix (Fin 4) (Fin 2) ℝ := fun b ↦
    Matrix.of fun (r : Fin 4) (_ : Fin 2) ↦ if (r : ℕ) < 2 then 0 else if b then 2 else 0
  let decSuffix : Matrix (Fin 4) (Fin 2) ℝ → Bool := fun M ↦ if M 2 0 = 2 then true else false
  have hdecSuffix : Measurable decSuffix :=
    Measurable.ite ((measurableSet_singleton (2 : ℝ)).preimage
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (2 : Fin 4))))
      measurable_const measurable_const
  have hdecSuffix_comp : decSuffix ∘ encSuffix = id := by
    funext b; cases b <;> simp [decSuffix, encSuffix]
  have hmask_comp : prefixMask 2 ∘ witnessBatchX = encSuffix ∘ suffixCode := by
    funext i; ext r c
    fin_cases i <;> fin_cases r <;> simp [witnessBatchX, prefixMask_apply, encSuffix, suffixCode]
  have hmask_rv :
      InformationTheory.mutualInfoRV witnessBatchX (prefixMask 2 ∘ witnessBatchX) P =
        InformationTheory.mutualInfoRV id suffixCode P := by
    rw [hmask_comp,
      show (witnessBatchX : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ) = witnessBatchX ∘ id from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete hdecX hdecX_comp
      Measurable.of_discrete hdecSuffix hdecSuffix_comp
  have hself_rv :
      InformationTheory.mutualInfoRV witnessBatchX witnessBatchX P =
        InformationTheory.mutualInfoRV id id P := by
    rw [show (witnessBatchX : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ) = witnessBatchX ∘ id from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable
      measurable_id.aemeasurable Measurable.of_discrete hdecX hdecX_comp
      Measurable.of_discrete hdecX hdecX_comp
  have hmask_real :
      InformationTheory.mutualInfoReal witnessBatchX (prefixMask 2 ∘ witnessBatchX) P =
        Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) := by
    rw [InformationTheory.mutualInfoReal_def, hmask_rv, ← InformationTheory.mutualInfoReal_def,
      mutualInfoReal_id_comp_eq_sum P suffixCode Measurable.of_discrete]
    dsimp only [P]
    simp_rw [uniformFin3_map_real_singleton suffixCode Measurable.of_discrete]
    simp only [Fintype.sum_bool, Fin.sum_univ_three, suffixCode]
    norm_num; ring
  have hself_real :
      InformationTheory.mutualInfoReal witnessBatchX witnessBatchX P = Real.log 3 := by
    rw [InformationTheory.mutualInfoReal_def, hself_rv, ← InformationTheory.mutualInfoReal_def,
      mutualInfoReal_id_comp_eq_sum P id measurable_id]
    dsimp only [P]
    simp_rw [uniformFin3_map_real_singleton id measurable_id]
    simp only [Fin.sum_univ_three, id_eq, Real.negMulLog]
    norm_num; rw [one_div, Real.log_inv]; ring
  rw [hmask_real, hself_real]
  have hlog23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23_neg : Real.log (2 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog13_neg : Real.log (1 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [Real.negMulLog, Real.negMulLog]
  refine ⟨by nlinarith, ?_⟩
  rw [hlog23, hlog13]; linarith

/-- End-to-end intended-domain synthesis witness on `ThreeStageForecaster 4 2 4 2 4 2 2` and a
3-sample mini-batch `X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ`, `Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ`
with `m = 2` sampled masks `k _ = ![1, 2]`, optimal sampled mask length
`kStar i = k i 1 = 2` attaining `argmax_s (ℓ - ℓ_s)`, and `lambdaAML = 1, lambdaESP = 1`:
1. For a raw unaligned forecaster `F_raw` that collapses all batch embeddings to `0` and injects
   noisy prefix bias into predictions, `batchPredMSE`, `batchThreeStageAmlLoss`, and `espLoss`
   are all strictly positive and `batchPredMSE < batchThreeStageAmrcTotalLoss`.
2. For the AMRC-aligned core forecaster `F_core` that extracts the suffix via `prefixMask 2` in
   `embed` and maps suffix rows isometrically to `Matrix (Fin 2) (Fin 2) ℝ`, `batchPredMSE`,
   `batchThreeStageAmlLoss`, `espLoss`, and `batchThreeStageAmrcTotalLoss` all vanish identically.
3. Under the uniform probability distribution `P` on `Fin 3`, prefix masking strictly compresses
   mutual information while preserving positive signal:
   `0 < mutualInfoReal X (prefixMask 2 ∘ X) P < mutualInfoReal X X P`. -/
theorem exists_endToEnd_amrc_witness :
    ∃ (F_raw F_core : ThreeStageForecaster 4 2 4 2 4 2 2)
      (X : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ)
      (Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (k : Fin 3 → Fin 2 → ℕ)
      (kStar : Fin 3 → ℕ)
      (P : MeasureTheory.Measure (Fin 3)),
      MeasureTheory.IsProbabilityMeasure P ∧
      (∀ i : Fin 3, k i = ![1, 2] ∧ kStar i = 2) ∧
      (∀ i : Fin 3,
        kStar i = k i 1 ∧
        IsMaxOn (fun s ↦ unmaskedVariantLoss sampleMSE F_raw.forward (X i) (Y i) -
          maskedVariantLoss sampleMSE F_raw.forward (k i) (X i) (Y i) s)
          (Finset.univ : Finset (Fin 2)) 1) ∧
      (∀ i : Fin 3, F_raw.embed (X i) = 0) ∧
      0 < batchPredMSE F_raw.forward X Y ∧
      0 < batchThreeStageAmlLoss (by decide : 0 < 2) F_raw k kStar X Y ∧
      0 < espLoss (fun i ↦ F_raw.embed (X i)) Y ∧
      batchPredMSE F_raw.forward X Y <
        batchThreeStageAmrcTotalLoss (by decide : 0 < 2) F_raw k kStar X Y 1 1 ∧
      batchPredMSE F_core.forward X Y = 0 ∧
      batchThreeStageAmlLoss (by decide : 0 < 2) F_core k kStar X Y = 0 ∧
      espLoss (fun i ↦ F_core.embed (X i)) Y = 0 ∧
      batchThreeStageAmrcTotalLoss (by decide : 0 < 2) F_core k kStar X Y 1 1 = 0 ∧
      0 < InformationTheory.mutualInfoReal X (prefixMask 2 ∘ X) P ∧
      InformationTheory.mutualInfoReal X (prefixMask 2 ∘ X) P <
        InformationTheory.mutualInfoReal X X P := by
  obtain ⟨hmi_pos, hmi_lt⟩ := witness_mutualInfoReal_bounds
  exact ⟨witnessRawForecaster, witnessCoreForecaster, witnessBatchX, witnessBatchY,
    witnessMaskK, witnessMaskKStar, (PMF.uniformFintype (Fin 3)).toMeasure,
    inferInstance, fun _ ↦ ⟨rfl, rfl⟩, witnessRaw_kStar_isMaxOn, witnessRaw_embed_eq_zero,
    witnessRaw_pred_pos, witnessRaw_aml_pos, witnessRaw_esp_pos, witnessRaw_total_gt,
    witnessCore_pred_zero, witnessCore_aml_zero, witnessCore_esp_eq_zero,
    witnessCore_total_zero, hmi_pos, hmi_lt⟩

end Papers.arxiv_2510_19980.Optimization

end
