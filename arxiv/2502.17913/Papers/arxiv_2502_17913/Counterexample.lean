module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Dannemann, Gero Junike, "Batch
   normalization does not improve initialization", arXiv:2502.17913 (v1),
   https://arxiv.org/abs/2502.17913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17913.NeuralNetBatchNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fin.VecNotation

/-!
# Counterexample: Batch Normalization Does Not Improve Initialization

Formalization of Section 3 ("Counterexample: BN does not improve initialization") of
Joris Dannemann and Gero Junike, *Batch normalization does not improve initialization*
(`arXiv:2502.17913v1`), disproving Lemma 4.5 of Santurkar et al. (2018) (also cited as
Lemma 7.2 in Zhang (2020)).

## Main declarations

- `matrixColInner`, `matrixColNormSq`: column-wise Euclidean inner product and squared norm on
  `Matrix (Fin n) (Fin k) ℝ`.
- `SanturkarInitBound`, `SanturkarLemma45Statement`: formal statement of the claimed
  initialization inequality of Santurkar et al. (2018, Lemma 4.5).
- `exampleSamples`, `w0`, `W0Mat`, `stdPred`, `bnPred`, `stdCost`, `bnCost`: the three-sample
  dataset and single-neuron linear and batch-normalized networks of Example 3.2.
- `isLocalMin_stdCost_w0`, `eq_w0_of_isLocalMin_stdCost`: `W^* = (1, 3)` is the unique global
  and local minimizer of the standard cost function (with minimum value `12`).
- `hasGradientAt_bnCost_w0`, `not_isLocalMin_bnCost_w0`: the gradient of the batch-normalized
  cost at `(1, 3)` is `(-108 / (37 * √74), 36 / (37 * √74)) ≠ (0, 0)`, so `(1, 3)` is not a
  local minimum of the batch-normalized cost.
- `isLocalMin_bnCost_of_ray`, `bnCost_has_local_min`: every `(w_1, w_2)` with `w_1 > 0` and
  `3 * w_1 = 5 * w_2` minimizes the batch-normalized cost on `ℝ^2 \ {0}` and is a local
  minimum, so the set of batch-normalized local minima is nonempty.
- `not_santurkarInitBound_at_example`, `not_santurkarLemma45`, `santurkar_proof_claim_false`:
  complete refutation of Santurkar et al. (2018, Lemma 4.5) and of the local-optimum
  preservation claim in its purported proof.

## Source correspondence

- `NN_BA_v6.tex:230-248` (`\label{eq:W0Wstar}`): `matrixColInner`, `matrixColNormSq`,
  `SanturkarInitBound`, and `SanturkarLemma45Statement`.
- `NN_BA_v6.tex:256-329` (`\label{exa:We-consider-a}`): counterexample construction, gradient
  evaluation, ray of local minima, and refutation of `\label{eq:W0Wstar}`.
- `NN_BA_v6.tex:331-340`: refutation of local-optimum preservation (`santurkar_proof_claim_false`).
-/

public section

namespace Papers.arxiv_2502_17913

/-! ### Column-wise matrix inner product and Santurkar et al. Lemma 4.5 -/

/-- Column-wise Euclidean inner product `⟨A, B⟩ = ∑_{c=1}^k ∑_{r=1}^n A_{rc} B_{rc}` on
`ℝ^{n × k}`. -/
def matrixColInner {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ c : Fin k, ∑ r : Fin n, A r c * B r c

/-- Column-wise Euclidean squared norm `‖A‖^2 = ⟨A, A⟩` on `ℝ^{n × k}`. -/
def matrixColNormSq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  matrixColInner A A

lemma matrixColInner_def {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    matrixColInner A B = ∑ c : Fin k, ∑ r : Fin n, A r c * B r c := by
  unfold matrixColInner
  rfl

lemma matrixColNormSq_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    matrixColNormSq A = matrixColInner A A := by
  unfold matrixColNormSq
  rfl

theorem matrixColNormSq_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    0 ≤ matrixColNormSq A := by
  rw [matrixColNormSq_def, matrixColInner_def]
  refine Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun r _ ↦ ?_
  simpa [sq] using sq_nonneg (A r c)

/-- Claimed initialization distance inequality from Santurkar et al. (2018, Lemma 4.5):
`‖W_0 - Ŵ^*‖^2 ≤ ‖W_0 - W^*‖^2 - (1 / ‖W^*‖^2) (‖W^*‖^2 - ⟨W^*, W_0⟩)^2`. -/
def SanturkarInitBound {n k : ℕ} (W0 Wstar WhatStar : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  matrixColNormSq (W0 - WhatStar) ≤
    matrixColNormSq (W0 - Wstar) -
      (1 / matrixColNormSq Wstar) * (matrixColNormSq Wstar - matrixColInner Wstar W0) ^ 2

/-- Formalization of Santurkar et al. (2018, Lemma 4.5): for any linear zero-bias layer with
initial weights `W_0`, local optimum `W^*` of the standard loss, and local optimum `Ŵ^*` of
the batch-normalized loss satisfying `⟨W_0, W^*⟩ > 0`, `SanturkarInitBound W0 Wstar WhatStar`
holds. -/
def SanturkarLemma45Statement : Prop :=
  ∀ {n k : ℕ} (stdLoss bnLoss : Matrix (Fin n) (Fin k) ℝ → ℝ)
    (W0 Wstar WhatStar : Matrix (Fin n) (Fin k) ℝ),
    IsLocalMin stdLoss Wstar →
    IsLocalMin bnLoss WhatStar →
    0 < matrixColInner W0 Wstar →
    SanturkarInitBound W0 Wstar WhatStar

/-! ### Example 3.2: Three-sample dataset and single-neuron networks -/

/-- Two-dimensional weight vector space `ℝ^2`. -/
abbrev Weight2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a vector in `ℝ^2` from two real coordinates. -/
noncomputable def vec2 (a b : ℝ) : Weight2 :=
  WithLp.toLp 2 ![a, b]

@[simp]
lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by
  unfold vec2
  rfl

@[simp]
lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  unfold vec2
  rfl

lemma vec2_eta (w : Weight2) : vec2 (w 0) (w 1) = w := by
  ext i
  fin_cases i <;> simp

/-- Embed a weight vector `w ∈ ℝ^2` as a `1 × 2` weight matrix. -/
def toWeightMatrix (w : Weight2) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ w j

@[simp]
lemma toWeightMatrix_apply (w : Weight2) (j : Fin 2) : toWeightMatrix w 0 j = w j := by
  unfold toWeightMatrix
  rfl

/-- The three-sample learning set `((1, 1), 2)`, `((1, 2), 5)`, `((2, 3), 13)`. -/
noncomputable def exampleSamples : Fin 3 → Weight2 × ℝ :=
  ![(vec2 1 1, 2), (vec2 1 2, 5), (vec2 2 3, 13)]

@[simp]
lemma exampleSamples_zero : exampleSamples 0 = (vec2 1 1, 2) := by
  unfold exampleSamples
  rfl

@[simp]
lemma exampleSamples_one : exampleSamples 1 = (vec2 1 2, 5) := by
  unfold exampleSamples
  rfl

@[simp]
lemma exampleSamples_two : exampleSamples 2 = (vec2 2 3, 13) := by
  unfold exampleSamples
  rfl

/-- Every sample `(x^{(i)}, y^{(i)})` satisfies `y^{(i)} = (x_1^{(i)})^2 + (x_2^{(i)})^2`. -/
theorem exampleSamples_quadratic_relation (i : Fin 3) :
    (exampleSamples i).2 = ((exampleSamples i).1 0) ^ 2 + ((exampleSamples i).1 1) ^ 2 := by
  fin_cases i <;> simp <;> norm_num

/-- Initial weight vector `W_0 = (1, 3) ∈ ℝ^2`. -/
noncomputable def w0 : Weight2 := vec2 1 3

@[simp]
lemma w0_zero : w0 0 = 1 := vec2_zero 1 3

@[simp]
lemma w0_one : w0 1 = 3 := vec2_one 1 3

/-- Initial weight matrix `W_0 = [[1, 3]] ∈ ℝ^{1 × 2}`. -/
noncomputable def W0Mat : Matrix (Fin 1) (Fin 2) ℝ := toWeightMatrix w0

/-- Single-neuron linear layer with weight `w ∈ ℝ^2`, identity activation, and zero bias. -/
def stdLayer (w : Weight2) : Layer 2 1 :=
  Layer.ofWeightMatrix (toWeightMatrix w)

/-- Scalar prediction `φ_w(x) = ⟨w, x⟩ = w_1 x_1 + w_2 x_2` of the standard single-neuron
network. -/
noncomputable def stdPred (w x : Weight2) : ℝ :=
  (Layer.eval (stdLayer w) x) 0

theorem stdPred_eq (w x : Weight2) : stdPred w x = w 0 * x 0 + w 1 * x 1 := by
  unfold stdPred stdLayer
  rw [Layer.eval_ofWeightMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp

/-- Batch output matrix `Z(w) = [w_1 + w_2, w_1 + 2 w_2, 2 w_1 + 3 w_2] ∈ ℝ^{1 × 3}`. -/
noncomputable def batchOutputZ (w : Weight2) : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ i ↦ stdPred w (exampleSamples i).1

lemma batchOutputZ_entries (w : Weight2) :
    batchOutputZ w 0 0 = w 0 + w 1 ∧
      batchOutputZ w 0 1 = w 0 + 2 * w 1 ∧
      batchOutputZ w 0 2 = 2 * w 0 + 3 * w 1 := by
  unfold batchOutputZ
  simp only [Matrix.of_apply, stdPred_eq, exampleSamples_zero, exampleSamples_one,
    exampleSamples_two, vec2_zero, vec2_one]
  refine ⟨by ring, by ring, by ring⟩

/-- Closed-form batch mean `μ(w) = (4 / 3) w_1 + 2 w_2`. -/
theorem example_batchRowMean (w : Weight2) :
    batchRowMean (batchOutputZ w) 0 = (4 / 3 : ℝ) * w 0 + 2 * w 1 := by
  rw [batchRowMean_def, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := batchOutputZ_entries w
  rw [h0, h1, h2]
  norm_num
  ring

/-- Quadratic form `D(w) = 2 w_1^2 + 6 w_1 w_2 + 6 w_2^2` appearing inside the batch standard
deviation. -/
def denomQuad (w : Weight2) : ℝ :=
  2 * (w 0) ^ 2 + 6 * w 0 * w 1 + 6 * (w 1) ^ 2

lemma denomQuad_def (w : Weight2) :
    denomQuad w = 2 * (w 0) ^ 2 + 6 * w 0 * w 1 + 6 * (w 1) ^ 2 := by
  unfold denomQuad
  rfl

theorem denomQuad_pos {w : Weight2} (hw : w ≠ 0) : 0 < denomQuad w := by
  rw [denomQuad_def]
  have hid :
      2 * (w 0) ^ 2 + 6 * w 0 * w 1 + 6 * (w 1) ^ 2 =
        2 * (w 0 + (3 / 2 : ℝ) * w 1) ^ 2 + (3 / 2 : ℝ) * (w 1) ^ 2 := by ring
  rw [hid]
  have h1 : 0 ≤ 2 * (w 0 + (3 / 2 : ℝ) * w 1) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 2 : ℝ) * (w 1) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : w 1 = 0 := by
    have : (3 / 2 : ℝ) * (w 1) ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg (w 1)]
  have hz0 : w 0 = 0 := by
    rw [hz1] at hle
    nlinarith [sq_nonneg (w 0)]
  apply hw
  ext i
  fin_cases i <;> simp [hz0, hz1]

/-- Closed-form batch standard deviation `σ(w) = (1 / 3) √(2 w_1^2 + 6 w_1 w_2 + 6 w_2^2)`. -/
theorem example_batchRowStd (w : Weight2) :
    batchRowStd (batchOutputZ w) 0 = (1 / 3 : ℝ) * Real.sqrt (denomQuad w) := by
  rw [batchRowStd_def, Fin.sum_univ_three, example_batchRowMean, denomQuad_def]
  obtain ⟨h0, h1, h2⟩ := batchOutputZ_entries w
  rw [h0, h1, h2]
  have hsum :
      (1 / (3 : ℕ)) *
          ((w 0 + w 1 - ((4 / 3 : ℝ) * w 0 + 2 * w 1)) ^ 2 +
            (w 0 + 2 * w 1 - ((4 / 3 : ℝ) * w 0 + 2 * w 1)) ^ 2 +
            (2 * w 0 + 3 * w 1 - ((4 / 3 : ℝ) * w 0 + 2 * w 1)) ^ 2) =
        (1 / 3 : ℝ) ^ 2 * (2 * (w 0) ^ 2 + 6 * w 0 * w 1 + 6 * (w 1) ^ 2) := by
    norm_num
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg (1 / 3 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- Batch-normalized prediction `φ̂_w(x) = (⟨w, x⟩ - μ(w)) / σ(w)` with `γ = 1` and `β = 0`. -/
noncomputable def bnPred (w x : Weight2) : ℝ :=
  (stdPred w x - batchRowMean (batchOutputZ w) 0) / batchRowStd (batchOutputZ w) 0

theorem bnPred_eq_batchNormTransform (w : Weight2) (i : Fin 3) :
    bnPred w (exampleSamples i).1 =
      batchNormTransform (batchOutputZ w) (fun _ ↦ 1) (fun _ ↦ 0) 0 i := by
  unfold bnPred batchOutputZ
  simp

theorem bnPred_on_samples {w : Weight2} (hw : w ≠ 0) :
    bnPred w (exampleSamples 0).1 = (-w 0 - 3 * w 1) / Real.sqrt (denomQuad w) ∧
      bnPred w (exampleSamples 1).1 = (-w 0) / Real.sqrt (denomQuad w) ∧
      bnPred w (exampleSamples 2).1 = (2 * w 0 + 3 * w 1) / Real.sqrt (denomQuad w) := by
  have hd : Real.sqrt (denomQuad w) ≠ 0 := (Real.sqrt_pos.mpr (denomQuad_pos hw)).ne'
  rw [bnPred_eq_batchNormTransform, bnPred_eq_batchNormTransform, bnPred_eq_batchNormTransform]
  simp only [batchNormTransform_apply, example_batchRowMean, example_batchRowStd, one_mul,
    add_zero]
  obtain ⟨h0, h1, h2⟩ := batchOutputZ_entries w
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    · field_simp [hd]
      ring

/-! ### Cost functions and optimality analysis -/

/-- Standard squared-error cost function `C(w) = ∑_{i=1}^3 (φ_w(x^{(i)}) - y^{(i)})^2`. -/
noncomputable def stdCost (w : Weight2) : ℝ :=
  ∑ i : Fin 3, (stdPred w (exampleSamples i).1 - (exampleSamples i).2) ^ 2

theorem stdCost_eq_three_empiricalMSE (w : Weight2) :
    stdCost w = 3 * empiricalMSELoss (stdPred w) exampleSamples := by
  unfold stdCost
  rw [empiricalMSELoss_def]
  ring

theorem stdCost_eq (w : Weight2) :
    stdCost w =
      (w 0 + w 1 - 2) ^ 2 + (w 0 + 2 * w 1 - 5) ^ 2 + (2 * w 0 + 3 * w 1 - 13) ^ 2 := by
  unfold stdCost
  rw [Fin.sum_univ_three]
  simp only [stdPred_eq, exampleSamples_zero, exampleSamples_one, exampleSamples_two,
    vec2_zero, vec2_one]
  ring

theorem stdCost_sos (w : Weight2) :
    stdCost w =
      12 + 6 * ((w 0 - 1) + (3 / 2 : ℝ) * (w 1 - 3)) ^ 2 + (1 / 2 : ℝ) * (w 1 - 3) ^ 2 := by
  rw [stdCost_eq]
  ring

theorem stdCost_ge_twelve (w : Weight2) : 12 ≤ stdCost w := by
  rw [stdCost_sos]
  have h1 : 0 ≤ 6 * ((w 0 - 1) + (3 / 2 : ℝ) * (w 1 - 3)) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * (w 1 - 3) ^ 2 := by positivity
  linarith

theorem stdCost_w0 : stdCost w0 = 12 := by
  rw [stdCost_sos]
  simp

theorem stdCost_eq_twelve_iff (w : Weight2) : stdCost w = 12 ↔ w = w0 := by
  constructor
  · intro h
    rw [stdCost_sos] at h
    have h1 : 0 ≤ 6 * ((w 0 - 1) + (3 / 2 : ℝ) * (w 1 - 3)) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (w 1 - 3) ^ 2 := by positivity
    have hw1 : w 1 = 3 := by
      have : (1 / 2 : ℝ) * (w 1 - 3) ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg (w 1 - 3)]
    have hw0 : w 0 = 1 := by
      rw [hw1] at h
      nlinarith [sq_nonneg (w 0 - 1)]
    ext i
    fin_cases i <;> simp [hw0, hw1]
  · rintro rfl
    exact stdCost_w0

theorem isLocalMin_stdCost_w0 : IsLocalMin stdCost w0 := by
  refine Filter.Eventually.of_forall fun w ↦ ?_
  rw [stdCost_w0]
  exact stdCost_ge_twelve w

theorem eq_w0_of_isLocalMin_stdCost {w : Weight2} (hmin : IsLocalMin stdCost w) : w = w0 := by
  by_contra hne
  have hgt : 12 < stdCost w :=
    lt_of_le_of_ne (stdCost_ge_twelve w) (fun h ↦ hne ((stdCost_eq_twelve_iff w).mp h.symm))
  have hnhds : ∀ᶠ y in nhds w, stdCost w ≤ stdCost y := hmin
  have hcont : ContinuousAt (fun t : ℝ ↦ w + t • (w0 - w)) 0 := by fun_prop
  have hzero : (fun t : ℝ ↦ w + t • (w0 - w)) 0 = w := by simp
  have hev : ∀ᶠ t : ℝ in nhds 0, stdCost w ≤ stdCost (w + t • (w0 - w)) :=
    hcont.eventually (by simpa [hzero] using hnhds)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := min (1 / 2) (δ / 2)
  have htpos : 0 < t := lt_min (by norm_num) (half_pos hδpos)
  have htdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδpos)
  have hle := hδ htdist
  have htle : t ≤ 1 / 2 := min_le_left _ _
  have hquad : stdCost (w + t • (w0 - w)) - 12 = (1 - t) ^ 2 * (stdCost w - 12) := by
    rw [stdCost_sos, stdCost_sos]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, w0_zero, w0_one]
    ring
  have hlt : stdCost (w + t • (w0 - w)) < stdCost w := by
    have hsq : (1 - t) ^ 2 < 1 := by nlinarith
    nlinarith
  linarith

/-- Batch-normalized squared-error cost `Ĉ(w) = ∑_{i=1}^3 (φ̂_w(x^{(i)}) - y^{(i)})^2`. -/
noncomputable def bnCost (w : Weight2) : ℝ :=
  ∑ i : Fin 3, (bnPred w (exampleSamples i).1 - (exampleSamples i).2) ^ 2

theorem bnCost_eq_three_empiricalMSE (w : Weight2) :
    bnCost w = 3 * empiricalMSELoss (bnPred w) exampleSamples := by
  unfold bnCost
  rw [empiricalMSELoss_def]
  ring

theorem bnCost_eq_of_ne_zero {w : Weight2} (hw : w ≠ 0) :
    bnCost w =
      ((-w 0 - 3 * w 1) / Real.sqrt (denomQuad w) - 2) ^ 2 +
        ((-w 0) / Real.sqrt (denomQuad w) - 5) ^ 2 +
        ((2 * w 0 + 3 * w 1) / Real.sqrt (denomQuad w) - 13) ^ 2 := by
  unfold bnCost
  rw [Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := bnPred_on_samples hw
  rw [h0, h1, h2]
  simp only [exampleSamples_zero, exampleSamples_one, exampleSamples_two]

/-! ### Non-vanishing gradient of `Ĉ` at `W^* = (1, 3)` -/

private noncomputable def coord0 : Weight2 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

private noncomputable def coord1 : Weight2 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma coord0_apply (w : Weight2) : coord0 w = w 0 := rfl

private lemma coord1_apply (w : Weight2) : coord1 w = w 1 := rfl

private lemma denomQuad_w0 : denomQuad w0 = 74 := by
  rw [denomQuad_def]
  simp
  norm_num

private lemma hasFDerivAt_denomQuad_w0 :
    HasFDerivAt denomQuad ((22 : ℝ) • coord0 + (42 : ℝ) • coord1) w0 := by
  have h0 : HasFDerivAt (fun w ↦ coord0 w) coord0 w0 := coord0.hasFDerivAt
  have h1 : HasFDerivAt (fun w ↦ coord1 w) coord1 w0 := coord1.hasFDerivAt
  have hsq0 := h0.pow 2
  have hmul01 := h0.mul h1
  have hsq1 := h1.pow 2
  have hcomb := ((hsq0.const_mul 2).add (hmul01.const_mul 6)).add (hsq1.const_mul 6)
  have hfn :
      (((fun y ↦ 2 * coord0 y ^ 2) + fun y ↦ 6 * ((fun w ↦ coord0 w) * fun w ↦ coord1 w) y) +
        fun y ↦ 6 * coord1 y ^ 2) = denomQuad := by
    ext w
    simp only [Pi.add_apply, Pi.mul_apply, denomQuad_def, coord0_apply, coord1_apply]
    ring
  rw [hfn] at hcomb
  refine hcomb.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, coord0_apply, coord1_apply,
    w0_zero, w0_one]
  ring

private lemma hasFDerivAt_sqrtDenom_w0 :
    HasFDerivAt (fun w ↦ Real.sqrt (denomQuad w))
      ((11 / Real.sqrt 74) • coord0 + (21 / Real.sqrt 74) • coord1) w0 := by
  have hne : denomQuad w0 ≠ 0 := by
    rw [denomQuad_w0]
    norm_num
  have hsqrt := HasFDerivAt.sqrt hasFDerivAt_denomQuad_w0 hne
  refine hsqrt.congr_fderiv ?_
  rw [denomQuad_w0]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private noncomputable def bnFormula (w : Weight2) : ℝ :=
  ((-coord0 w - 3 * coord1 w) * (Real.sqrt (denomQuad w))⁻¹ - 2) ^ 2 +
    ((-coord0 w) * (Real.sqrt (denomQuad w))⁻¹ - 5) ^ 2 +
    ((2 * coord0 w + 3 * coord1 w) * (Real.sqrt (denomQuad w))⁻¹ - 13) ^ 2

private lemma hasFDerivAt_bnFormula_w0 :
    HasFDerivAt bnFormula
      ((-108 / (37 * Real.sqrt 74)) • coord0 + (36 / (37 * Real.sqrt 74)) • coord1) w0 := by
  have h0 : HasFDerivAt (fun w ↦ coord0 w) coord0 w0 := coord0.hasFDerivAt
  have h1 : HasFDerivAt (fun w ↦ coord1 w) coord1 w0 := coord1.hasFDerivAt
  have hs := hasFDerivAt_sqrtDenom_w0
  have hs0 : Real.sqrt (denomQuad w0) ≠ 0 := by
    rw [denomQuad_w0]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv := (hasFDerivAt_inv hs0).comp w0 hs
  have hn1 : HasFDerivAt (fun w ↦ -coord0 w - 3 * coord1 w) (-coord0 - (3 : ℝ) • coord1) w0 :=
    h0.neg.sub (h1.const_mul 3)
  have hn2 : HasFDerivAt (fun w ↦ -coord0 w) (-coord0) w0 := h0.neg
  have hn3 : HasFDerivAt (fun w ↦ 2 * coord0 w + 3 * coord1 w)
      ((2 : ℝ) • coord0 + (3 : ℝ) • coord1) w0 :=
    (h0.const_mul 2).add (h1.const_mul 3)
  have hq1 := (hn1.mul hinv).sub_const 2
  have hq2 := (hn2.mul hinv).sub_const 5
  have hq3 := (hn3.mul hinv).sub_const 13
  have hp1 := hq1.pow 2
  have hp2 := hq2.pow 2
  have hp3 := hq3.pow 2
  have htot := (hp1.add hp2).add hp3
  refine htot.congr_fderiv ?_
  have hsq74 : Real.sqrt 74 ^ 2 = 74 := Real.sq_sqrt (by norm_num)
  have h74ne : Real.sqrt 74 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext v
  simp [denomQuad_w0, coord0_apply, coord1_apply]
  field_simp [h74ne]
  nlinarith [hsq74]

/-- Exact gradient of the batch-normalized cost function `Ĉ` at `W^* = (1, 3)`, equal to
`(-108 / (37 √74), 36 / (37 √74))` (numerically `≈ (-0.34, 0.11)`). -/
theorem hasGradientAt_bnCost_w0 :
    HasGradientAt bnCost
      (vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74))) w0 := by
  have hev : bnCost =ᶠ[nhds w0] bnFormula := by
    have hw0ne : w0 ≠ 0 := by
      intro h
      have : w0 0 = 0 := by simp [h]
      simp at this
    filter_upwards [isOpen_ne.mem_nhds hw0ne] with w hw
    rw [bnCost_eq_of_ne_zero hw, bnFormula, coord0_apply, coord1_apply,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hfderiv :
      HasFDerivAt bnCost
        ((-108 / (37 * Real.sqrt 74)) • coord0 + (36 / (37 * Real.sqrt 74)) • coord1) w0 :=
    hasFDerivAt_bnFormula_w0.congr_of_eventuallyEq hev
  change HasFDerivAt bnCost
    (InnerProductSpace.toDual ℝ Weight2
      (vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74)))) w0
  refine hfderiv.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, star_trivial, vec2_zero, vec2_one, add_apply, smul_apply,
    smul_eq_mul, coord0_apply, coord1_apply]
  ring

/-- The gradient of `Ĉ` at `W^* = (1, 3)` is nonzero, and its components satisfy
`-0.34 < g_1 < -0.339` and `0.113 < g_2 < 0.114`. -/
theorem bnCost_grad_w0_ne_zero_and_approx :
    vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74)) ≠ 0 ∧
      (-0.34 < -108 / (37 * Real.sqrt 74) ∧ -108 / (37 * Real.sqrt 74) < -0.339) ∧
      (0.113 < 36 / (37 * Real.sqrt 74) ∧ 36 / (37 * Real.sqrt 74) < 0.114) := by
  have hpos : 0 < Real.sqrt 74 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 37 * Real.sqrt 74 := by positivity
  have hsq : Real.sqrt 74 ^ 2 = 74 := Real.sq_sqrt (by norm_num)
  have hlo : (8.6 : ℝ) < Real.sqrt 74 := by nlinarith
  have hhi : Real.sqrt 74 < (8.61 : ℝ) := by nlinarith
  have hne : vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74)) ≠ 0 := by
    intro h
    have h0 : (vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74))) 0 = 0 := by
      simp [h]
    rw [vec2_zero, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden0
    · norm_num at hnum
    · linarith
  refine ⟨hne, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Consequently, `W^* = (1, 3)` is NOT a local minimum of the batch-normalized cost `Ĉ`. -/
theorem not_isLocalMin_bnCost_w0 : ¬ IsLocalMin bnCost w0 := by
  intro hmin
  have h0 : fderiv ℝ bnCost w0 = 0 := hmin.fderiv_eq_zero
  have hf : fderiv ℝ bnCost w0 =
      InnerProductSpace.toDual ℝ Weight2
        (vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74))) :=
    HasFDerivAt.fderiv hasGradientAt_bnCost_w0
  rw [hf] at h0
  have hgrad0 : vec2 (-108 / (37 * Real.sqrt 74)) (36 / (37 * Real.sqrt 74)) = 0 :=
    (InnerProductSpace.toDual ℝ Weight2).injective (by simpa using h0)
  exact bnCost_grad_w0_ne_zero_and_approx.1 hgrad0

/-! ### Ray of local/global minima of `Ĉ` and nonemptiness of `Ŵ^*` -/

/-- Positive scale invariance of the batch-normalized cost: `Ĉ(c w) = Ĉ(w)` for `c > 0`. -/
theorem bnCost_smul_of_pos {w : Weight2} {c : ℝ} (hc : 0 < c) :
    bnCost (c • w) = bnCost w := by
  have hz : batchOutputZ (c • w) = c • batchOutputZ w := by
    ext j i
    fin_cases j
    simp only [batchOutputZ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, stdPred_eq,
      PiLp.smul_apply]
    ring
  unfold bnCost
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bnPred_eq_batchNormTransform, bnPred_eq_batchNormTransform, hz,
    batchNormTransform_smul_of_pos hc]

/-- Lower bound `Ĉ(w) ≥ 201 - 2 √194` for every nonzero weight vector `w ≠ 0`. -/
theorem bnCost_ge_minVal {w : Weight2} (hw : w ≠ 0) :
    201 - 2 * Real.sqrt 194 ≤ bnCost w := by
  rw [bnCost_eq_of_ne_zero hw]
  set r : ℝ := Real.sqrt (denomQuad w)
  have hr : r ^ 2 = denomQuad w := Real.sq_sqrt (denomQuad_pos hw).le
  set u1 : ℝ := (-w 0 - 3 * w 1) / r
  set u2 : ℝ := (-w 0) / r
  set u3 : ℝ := (2 * w 0 + 3 * w 1) / r
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (denomQuad_pos hw)).ne'
  have hsum : u1 + u2 + u3 = 0 := by
    simp only [u1, u2, u3]
    field_simp [hr0]
    ring
  have hnorm : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 3 := by
    simp only [u1, u2, u3]
    field_simp [hr0]
    rw [hr, denomQuad_def]
    ring
  have hcs : (2 * u1 + 5 * u2 + 13 * u3) ^ 2 ≤ 194 := by
    have hid : 2 * u1 + 5 * u2 + 13 * u3 =
        (-14 / 3 : ℝ) * u1 + (-5 / 3 : ℝ) * u2 + (19 / 3 : ℝ) * u3 := by linarith
    have hsq :
        ((-14 / 3 : ℝ) * u1 + (-5 / 3 : ℝ) * u2 + (19 / 3 : ℝ) * u3) ^ 2 +
          ((-14 / 3 : ℝ) * u2 - (-5 / 3 : ℝ) * u1) ^ 2 +
          ((-14 / 3 : ℝ) * u3 - (19 / 3 : ℝ) * u1) ^ 2 +
          ((-5 / 3 : ℝ) * u3 - (19 / 3 : ℝ) * u2) ^ 2 =
        (194 / 3 : ℝ) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by ring
    have hn1 : 0 ≤ ((-14 / 3 : ℝ) * u2 - (-5 / 3 : ℝ) * u1) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ ((-14 / 3 : ℝ) * u3 - (19 / 3 : ℝ) * u1) ^ 2 := sq_nonneg _
    have hn3 : 0 ≤ ((-5 / 3 : ℝ) * u3 - (19 / 3 : ℝ) * u2) ^ 2 := sq_nonneg _
    rw [hid]
    nlinarith
  have hlin : 2 * u1 + 5 * u2 + 13 * u3 ≤ Real.sqrt 194 := by
    have hle : |2 * u1 + 5 * u2 + 13 * u3| ≤ Real.sqrt 194 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    exact le_trans (le_abs_self _) hle
  have hexp :
      (u1 - 2) ^ 2 + (u2 - 5) ^ 2 + (u3 - 13) ^ 2 =
        (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) - 2 * (2 * u1 + 5 * u2 + 13 * u3) + 198 := by ring
  rw [hexp, hnorm]
  linarith

/-- On the ray `w_1 > 0` and `3 w_1 = 5 w_2`, `Ĉ(w)` attains the minimum value `201 - 2 √194`. -/
theorem bnCost_eq_minVal_of_ray {w : Weight2} (hw1 : 0 < w 0) (hray : 3 * w 0 = 5 * w 1) :
    bnCost w = 201 - 2 * Real.sqrt 194 := by
  let t : ℝ := w 1 / 3
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have hw_eq : w = t • vec2 5 3 := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, vec2_zero, smul_eq_mul, t]
      linarith
    · simp only [Fin.mk_one, PiLp.smul_apply, vec2_one, smul_eq_mul, t]
      ring
  rw [hw_eq, bnCost_smul_of_pos ht]
  have h53 : vec2 5 3 ≠ 0 := by
    intro h
    have : (vec2 5 3) 0 = 0 := by simp [h]
    simp at this
  rw [bnCost_eq_of_ne_zero h53]
  have hd : denomQuad (vec2 5 3) = 194 := by
    rw [denomQuad_def]
    simp
    norm_num
  rw [hd]
  simp only [vec2_zero, vec2_one]
  have hsq : Real.sqrt 194 ^ 2 = 194 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 194 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  nlinarith [hsq]

/-- Every `(w_1, w_2)` satisfying `w_1 > 0` and `3 w_1 = 5 w_2` is a local minimum of `Ĉ`. -/
theorem isLocalMin_bnCost_of_ray {w : Weight2} (hw1 : 0 < w 0) (hray : 3 * w 0 = 5 * w 1) :
    IsLocalMin bnCost w := by
  have hwne : w ≠ 0 := by
    intro h
    have : w 0 = 0 := by simp [h]
    linarith
  filter_upwards [isOpen_ne.mem_nhds hwne] with u hu
  rw [bnCost_eq_minVal_of_ray hw1 hray]
  exact bnCost_ge_minVal hu

/-- The set `Ŵ^*` of local optima of the batch-normalized cost `Ĉ` is nonempty (witnessed by
`Ŵ^* = (5, 3)`). -/
theorem bnCost_has_local_min : ∃ WhatStar : Weight2, IsLocalMin bnCost WhatStar :=
  ⟨vec2 5 3, isLocalMin_bnCost_of_ray (by simp) (by simp; norm_num)⟩

/-! ### Refutation of Santurkar et al. (2018) Lemma 4.5 -/

/-- At `W_0 = W^* = (1, 3)`, `⟨W_0, W^*⟩ = ‖W_0‖^2 = 10 > 0`. -/
theorem example_inner_pos : 0 < matrixColInner W0Mat W0Mat ∧ matrixColInner W0Mat W0Mat = 10 := by
  have hval : matrixColInner W0Mat W0Mat = 10 := by
    rw [matrixColInner_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [W0Mat, toWeightMatrix_apply, w0_zero, w0_one]
    norm_num
  exact ⟨by linarith, hval⟩

/-- For any local minimum `Ŵ^*` of `Ĉ`, the bound of Santurkar et al. (2018, Lemma 4.5) fails
at `W_0 = W^* = (1, 3)`. -/
theorem not_santurkarInitBound_at_example {WhatStar : Weight2} (hmin : IsLocalMin bnCost WhatStar) :
    ¬ SanturkarInitBound W0Mat W0Mat (toWeightMatrix WhatStar) := by
  intro hbound
  rw [SanturkarInitBound, sub_self] at hbound
  have hzero : matrixColNormSq (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by
    rw [matrixColNormSq_def, matrixColInner_def]
    simp
  have hself : matrixColNormSq W0Mat - matrixColInner W0Mat W0Mat = 0 := by
    rw [matrixColNormSq_def, sub_self]
  rw [hzero, hself] at hbound
  have hle0 : matrixColNormSq (W0Mat - toWeightMatrix WhatStar) ≤ 0 := by linarith
  have hge0 := matrixColNormSq_nonneg (W0Mat - toWeightMatrix WhatStar)
  have heq0 : matrixColNormSq (W0Mat - toWeightMatrix WhatStar) = 0 := le_antisymm hle0 hge0
  rw [matrixColNormSq_def, matrixColInner_def, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_one] at heq0
  simp only [Matrix.sub_apply, W0Mat, toWeightMatrix_apply, w0_zero, w0_one] at heq0
  have hw0 : WhatStar 0 = 1 := by
    nlinarith [sq_nonneg (1 - WhatStar 0), sq_nonneg (3 - WhatStar 1)]
  have hw1 : WhatStar 1 = 3 := by
    nlinarith [sq_nonneg (1 - WhatStar 0), sq_nonneg (3 - WhatStar 1)]
  have heq : WhatStar = w0 := by
    ext i
    fin_cases i <;> simp [hw0, hw1]
  rw [heq] at hmin
  exact not_isLocalMin_bnCost_w0 hmin

/-- Main theorem (Section 3): Santurkar et al. (2018, Lemma 4.5) is false. -/
theorem not_santurkarLemma45 : ¬ SanturkarLemma45Statement := by
  intro hlemma
  obtain ⟨WhatStar, hWhat⟩ := bnCost_has_local_min
  let projVec : Matrix (Fin 1) (Fin 2) ℝ → Weight2 := fun W ↦ vec2 (W 0 0) (W 0 1)
  have hcont : Continuous projVec := by
    unfold projVec vec2
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun W : Matrix (Fin 1) (Fin 2) ℝ ↦ W 0 0
      fun_prop
    · change Continuous fun W : Matrix (Fin 1) (Fin 2) ℝ ↦ W 0 1
      fun_prop
  have hstd_min : IsLocalMin (fun W : Matrix (Fin 1) (Fin 2) ℝ ↦ stdCost (projVec W)) W0Mat := by
    have hmap : projVec W0Mat = w0 := by
      unfold projVec W0Mat w0
      simp
    have hpre : ∀ᶠ y in nhds (projVec W0Mat), stdCost (projVec W0Mat) ≤ stdCost y := by
      rw [hmap]
      exact isLocalMin_stdCost_w0
    exact hcont.continuousAt.eventually hpre
  have hbn_min : IsLocalMin (fun W : Matrix (Fin 1) (Fin 2) ℝ ↦ bnCost (projVec W))
      (toWeightMatrix WhatStar) := by
    have hmap : projVec (toWeightMatrix WhatStar) = WhatStar := by
      simp [projVec, vec2_eta]
    have hpre : ∀ᶠ y in nhds (projVec (toWeightMatrix WhatStar)),
        bnCost (projVec (toWeightMatrix WhatStar)) ≤ bnCost y := by
      rw [hmap]
      exact hWhat
    exact hcont.continuousAt.eventually hpre
  have hbound := hlemma
    (fun W ↦ stdCost (projVec W)) (fun W ↦ bnCost (projVec W))
    W0Mat W0Mat (toWeightMatrix WhatStar) hstd_min hbn_min example_inner_pos.1
  exact not_santurkarInitBound_at_example hWhat hbound

/-- Refutation of the key claim in the purported proof of Santurkar et al. (Remark 3.3): a
local minimum of the standard loss need not be a local minimum of the batch-normalized loss. -/
theorem santurkar_proof_claim_false :
    ∃ w : Weight2, IsLocalMin stdCost w ∧ ¬ IsLocalMin bnCost w :=
  ⟨w0, isLocalMin_stdCost_w0, not_isLocalMin_bnCost_w0⟩

end Papers.arxiv_2502_17913
