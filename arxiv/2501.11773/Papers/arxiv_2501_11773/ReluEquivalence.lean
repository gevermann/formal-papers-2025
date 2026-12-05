module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.Defs
public import Mathlib.LinearAlgebra.Matrix.Orthogonal

/-!
# Feature-Gram Equivalence Classes, Orthogonal Invariance, and ReLU Realizability

This module formalizes the `[Θ]_ℒ` equivalence classes, orthogonal rotation invariance, predictive
non-identifiability, and ReLU realizability results of Section 4 (`\label{constructed}`,
Eq. (11)) and Appendix E (`\label{E}`, Eq. (22)) of Fisher and Marzouk (`arXiv:2501.11773v1`),
*Can Bayesian Neural Networks Make Confident Predictions?*:

* **Equivalence class `[Θ]_ℒ`, orthogonal rotations, and predictive non-identifiability
  (Section 4)**:
  `likelihoodEquiv` defines `[Θ]_ℒ` via equality of `X_L(Θ)ᵀ X_L(Θ)`,
  `marginalLikelihood_orthogonal_mul` proves invariance under left multiplication by `O(p)`, and
  `exists_likelihoodEquiv_ne_condPredMean` constructs two ReLU realizations in `[Θ]_ℒ` with
  distinct posterior predictive means.
* **ReLU nonnegativity, row-space projection, and two-layer realizability (Section 4 Eq. (11),
  Appendix E Eq. (22))**:
  `forwardFeatures_nonneg_of_relu`, `transpose_mul_self_forwardBatch_nonneg_of_relu`,
  `reluConjecturedGram`, `IsRowSpaceOrthogonalProj`, `reluProjectedGram`,
  `reluProjectedGram_eq_reluConjecturedGram_of_surjective`, `reluConjecturedGram_posSemidef`
  (rank-2 PSD decomposition), and `exists_twoLayer_relu_realizing_conjecturedGram` (explicit
  zero-bias realization whenever `p ≥ 2`, `Yᵀ Y ≥ γ²`, and `X₁ᵀ` is surjective).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_11773

/-! ### Feature-Gram Equivalence `[Θ]_ℒ`, Orthogonal Invariance, and Non-Identifiability -/

/-- Feature-Gram equivalence relation `[Θ]_ℒ`: two interior parameter realizations induce the same
feature Gram matrix `X_L(Θ)ᵀ X_L(Θ)` on training inputs `X₁`. -/
def likelihoodEquiv {L n : ℕ} (arch : BNNArchitecture L)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Θ₁ Θ₂ : InteriorParams arch) : Prop :=
  (forwardBatch arch Θ₁ X₁)ᵀ * (forwardBatch arch Θ₁ X₁) =
    (forwardBatch arch Θ₂ X₁)ᵀ * (forwardBatch arch Θ₂ X₁)

@[simp]
theorem likelihoodEquiv_iff {L n : ℕ} (arch : BNNArchitecture L)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Θ₁ Θ₂ : InteriorParams arch) :
    likelihoodEquiv arch X₁ Θ₁ Θ₂ ↔
      (forwardBatch arch Θ₁ X₁)ᵀ * (forwardBatch arch Θ₁ X₁) =
        (forwardBatch arch Θ₂ X₁)ᵀ * (forwardBatch arch Θ₂ X₁) := Iff.rfl

theorem likelihoodEquiv_equivalence {L n : ℕ} (arch : BNNArchitecture L)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) :
    Equivalence (likelihoodEquiv arch X₁) where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- Marginal likelihood depends on `X_L` solely through the feature Gram matrix `X_Lᵀ X_L`. -/
theorem marginalLikelihood_congr_gram {n : ℕ} (p : ℕ) (γ : ℝ)
    {X₁ X₂ : Matrix (Fin p) (Fin n) ℝ} (hgram : X₁ᵀ * X₁ = X₂ᵀ * X₂) (Y : Fin n → ℝ) :
    marginalLikelihood p γ X₁ Y = marginalLikelihood p γ X₂ Y := by
  have hK : gramKernelN p γ X₁ = gramKernelN p γ X₂ := by
    rw [gramKernelN_def, gramKernelN_def, hgram]
  rw [marginalLikelihood_def, marginalLikelihood_def, hK]

/-- Parameter realizations in the same equivalence class `[Θ]_ℒ` have identical marginal
likelihood on training data `(X₁, Y)`. -/
theorem likelihoodEquiv.marginalLikelihood_eq {L n : ℕ} {arch : BNNArchitecture L}
    {X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ} {Θ₁ Θ₂ : InteriorParams arch}
    (heq : likelihoodEquiv arch X₁ Θ₁ Θ₂) (γ : ℝ) (Y : Fin n → ℝ) :
    marginalLikelihood (arch.d (Fin.last L)) γ (forwardBatch arch Θ₁ X₁) Y =
      marginalLikelihood (arch.d (Fin.last L)) γ (forwardBatch arch Θ₂ X₁) Y :=
  marginalLikelihood_congr_gram _ γ heq Y

/-- Left multiplication of features `X_L` by an orthogonal matrix `U ∈ O(p)` leaves the feature
Gram matrix `X_Lᵀ X_L` invariant. -/
theorem orthogonal_mul_transpose_mul_self {n p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    ((U : Matrix (Fin p) (Fin p) ℝ) * X_L)ᵀ * ((U : Matrix (Fin p) (Fin p) ℝ) * X_L) =
      X_Lᵀ * X_L := by
  have hU : (U : Matrix (Fin p) (Fin p) ℝ)ᵀ * (U : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  calc
    ((U : Matrix (Fin p) (Fin p) ℝ) * X_L)ᵀ * ((U : Matrix (Fin p) (Fin p) ℝ) * X_L)
        = X_Lᵀ * ((U : Matrix (Fin p) (Fin p) ℝ)ᵀ * (U : Matrix (Fin p) (Fin p) ℝ)) * X_L := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = X_Lᵀ * X_L := by rw [hU, Matrix.mul_one]

/-- Marginal likelihood is invariant under orthogonal rotations `U * X_L` for `U ∈ O(p)`. -/
theorem marginalLikelihood_orthogonal_mul {n p : ℕ} (U : Matrix.orthogonalGroup (Fin p) ℝ)
    (γ : ℝ) (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    marginalLikelihood p γ ((U : Matrix (Fin p) (Fin p) ℝ) * X_L) Y =
      marginalLikelihood p γ X_L Y :=
  marginalLikelihood_congr_gram p γ (orthogonal_mul_transpose_mul_self U X_L) Y

/-- Predictive non-identifiability within `[Θ]_ℒ`: there exist a two-layer ReLU architecture,
training dataset `(X₁, Y)`, test point `x̃₀`, and two interior parameter realizations `Θ₁, Θ₂`
with `likelihoodEquiv arch X₁ Θ₁ Θ₂` (hence identical marginal likelihood) that produce strictly
different conditional posterior predictive means. -/
theorem exists_likelihoodEquiv_ne_condPredMean :
    ∃ (arch : BNNArchitecture 1) (X₁ : Matrix (Fin (arch.d 0)) (Fin 1) ℝ)
      (Y : Fin 1 → ℝ) (x_tilde₀ : Fin (arch.d 0) → ℝ)
      (Θ₁ Θ₂ : InteriorParams arch),
      arch.σ = NeuralNetwork.relu ∧
      likelihoodEquiv arch X₁ Θ₁ Θ₂ ∧
      marginalLikelihood (arch.d (Fin.last 1)) 1 (forwardBatch arch Θ₁ X₁) Y =
        marginalLikelihood (arch.d (Fin.last 1)) 1 (forwardBatch arch Θ₂ X₁) Y ∧
      condPredMean (arch.d (Fin.last 1)) 1 (forwardBatch arch Θ₁ X₁) Y
        (forwardFeatures arch Θ₁ x_tilde₀) ≠
      condPredMean (arch.d (Fin.last 1)) 1 (forwardBatch arch Θ₂ X₁) Y
        (forwardFeatures arch Θ₂ x_tilde₀) := by
  let arch : BNNArchitecture 1 := { d := fun _ => 2, σ := NeuralNetwork.relu }
  let X₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let Y : Fin 1 → ℝ := fun _ => 1
  let x_tilde₀ : Fin 2 → ℝ := ![0, 1]
  let Θ₁ : InteriorParams arch := { W := fun _ => !![1, 0; 0, 0], b := fun _ => 0 }
  let Θ₂ : InteriorParams arch := { W := fun _ => !![1, 0; 1, 0], b := fun _ => 0 }
  have hbatch1 : forwardBatch arch Θ₁ X₁ = !![1; 0] := by
    ext r i
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch Θ₁ (fun c => X₁ c i) (0 : Fin 1).succ r =
      (!![1; 0] : Matrix _ _ ℝ) r i
    rw [forwardLayer_succ, forwardStep_apply]
    have h0 : forwardLayer arch Θ₁ (fun c => X₁ c i) (0 : Fin 1).castSucc = fun c => X₁ c i :=
      forwardLayer_zero arch Θ₁ _
    rw [h0]
    fin_cases r <;> fin_cases i <;>
      simp [arch, Θ₁, X₁, NeuralNetwork.relu_def, Matrix.mulVec, dotProduct]
  have hbatch2 : forwardBatch arch Θ₂ X₁ = !![1; 0] := by
    ext r i
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch Θ₂ (fun c => X₁ c i) (0 : Fin 1).succ r =
      (!![1; 0] : Matrix _ _ ℝ) r i
    rw [forwardLayer_succ, forwardStep_apply]
    have h0 : forwardLayer arch Θ₂ (fun c => X₁ c i) (0 : Fin 1).castSucc = fun c => X₁ c i :=
      forwardLayer_zero arch Θ₂ _
    rw [h0]
    fin_cases r <;> fin_cases i <;>
      simp [arch, Θ₂, X₁, NeuralNetwork.relu_def, Matrix.mulVec, dotProduct]
  have hequiv : likelihoodEquiv arch X₁ Θ₁ Θ₂ := by
    rw [likelihoodEquiv_iff, hbatch1, hbatch2]
  have hfeat1 : forwardFeatures arch Θ₁ x_tilde₀ = ![0, 0] := by
    ext r
    rw [forwardFeatures_def]
    change forwardLayer arch Θ₁ x_tilde₀ (0 : Fin 1).succ r = (![0, 0] : Fin 2 → ℝ) r
    rw [forwardLayer_succ, forwardStep_apply]
    have h0 : forwardLayer arch Θ₁ x_tilde₀ (0 : Fin 1).castSucc = x_tilde₀ :=
      forwardLayer_zero arch Θ₁ _
    rw [h0]
    fin_cases r <;>
      simp [arch, Θ₁, x_tilde₀, NeuralNetwork.relu_def]
  have hfeat2 : forwardFeatures arch Θ₂ x_tilde₀ = ![1, 0] := by
    ext r
    rw [forwardFeatures_def]
    change forwardLayer arch Θ₂ x_tilde₀ (0 : Fin 1).succ r = (![1, 0] : Fin 2 → ℝ) r
    rw [forwardLayer_succ, forwardStep_apply]
    have h0 : forwardLayer arch Θ₂ x_tilde₀ (0 : Fin 1).castSucc = x_tilde₀ :=
      forwardLayer_zero arch Θ₂ _
    rw [h0]
    fin_cases r <;>
      simp [arch, Θ₂, x_tilde₀, NeuralNetwork.relu_def]
  refine ⟨arch, X₁, Y, x_tilde₀, Θ₁, Θ₂, rfl, hequiv, hequiv.marginalLikelihood_eq 1 Y, ?_⟩
  rw [hbatch1, hbatch2, hfeat1, hfeat2]
  have hmean1 : condPredMean 2 1 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) Y ![0, 0] = 0 := by
    simp [condPredMean_def]
  have hK : gramKernelN 2 1 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = !![(3 / 2 : ℝ)] := by
    ext i j
    fin_cases i; fin_cases j
    simp [gramKernelN_def, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hKinv : (gramKernelN 2 1 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ))⁻¹ = !![(2 / 3 : ℝ)] := by
    rw [hK]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hmean2 : condPredMean 2 1 (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) Y ![1, 0] = 1 / 3 := by
    rw [condPredMean_def, hKinv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Y]
    norm_num
  change condPredMean 2 1 !![1; 0] Y ![0, 0] ≠ condPredMean 2 1 !![1; 0] Y ![1, 0]
  rw [hmean1, hmean2]
  norm_num

/-! ### ReLU Nonnegativity, Orthogonal Row-Space Projection, and Two-Layer Realizability -/

/-- For a ReLU network of depth `L > 0`, every final hidden feature coordinate is nonnegative. -/
theorem forwardFeatures_nonneg_of_relu {L : ℕ} (hL : 0 < L) (arch : BNNArchitecture L)
    (hrelu : arch.σ = NeuralNetwork.relu) (params : InteriorParams arch)
    (x₀ : Fin (arch.d 0) → ℝ) (r : Fin (arch.d (Fin.last L))) :
    0 ≤ forwardFeatures arch params x₀ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [forwardFeatures_def]
  change 0 ≤ forwardLayer arch params x₀ (Fin.last m).succ r
  rw [forwardLayer_succ, forwardStep_apply, hrelu]
  exact NeuralNetwork.relu_nonneg _

/-- For a ReLU network of depth `L > 0`, every entry of the final feature matrix `X_L(Θ, X₁)` is
nonnegative. -/
theorem forwardBatch_nonneg_of_relu {L n : ℕ} (hL : 0 < L) (arch : BNNArchitecture L)
    (hrelu : arch.σ = NeuralNetwork.relu) (params : InteriorParams arch)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ)
    (r : Fin (arch.d (Fin.last L))) (i : Fin n) :
    0 ≤ forwardBatch arch params X₁ r i := by
  rw [forwardBatch_apply]
  exact forwardFeatures_nonneg_of_relu hL arch hrelu params _ r

/-- For a ReLU network of depth `L > 0`, every entry of the feature Gram matrix `X_L(Θ)ᵀ X_L(Θ)`
is nonnegative. -/
theorem transpose_mul_self_forwardBatch_nonneg_of_relu {L n : ℕ} (hL : 0 < L)
    (arch : BNNArchitecture L) (hrelu : arch.σ = NeuralNetwork.relu) (params : InteriorParams arch)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ ((forwardBatch arch params X₁)ᵀ * (forwardBatch arch params X₁)) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun r _ => mul_nonneg ?_ ?_
  · exact forwardBatch_nonneg_of_relu hL arch hrelu params X₁ r i
  · exact forwardBatch_nonneg_of_relu hL arch hrelu params X₁ r j

/-- Heuristic nonnegative ReLU feature Gram target `p (1 - γ² / (Yᵀ Y)) σ(Y Yᵀ)` with entrywise
ReLU activation `σ = NeuralNetwork.relu` (Section 4, Eq. (11)). -/
def reluConjecturedGram {n : ℕ} (p : ℕ) (γ : ℝ) (Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (p : ℝ) • (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.of fun i j => NeuralNetwork.relu (Y i * Y j)

theorem reluConjecturedGram_def {n : ℕ} (p : ℕ) (γ : ℝ) (Y : Fin n → ℝ) :
    reluConjecturedGram p γ Y =
      (p : ℝ) • (1 - γ ^ 2 / (Y ⬝ᵥ Y)) •
        Matrix.of fun i j => NeuralNetwork.relu (Y i * Y j) := (rfl)

/-- Predicate characterizing `P_X ∈ ℝ^{n × n}` as the orthogonal projection matrix onto the column
space `range(X₁ᵀ)` (equivalently the row space of `X₁ ∈ ℝ^{d × n}`). -/
def IsRowSpaceOrthogonalProj {d n : ℕ} (X₁ : Matrix (Fin d) (Fin n) ℝ)
    (P_X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P_X.IsSymm ∧ P_X * P_X = P_X ∧ Set.range P_X.mulVec = Set.range X₁ᵀ.mulVec

@[simp]
theorem isRowSpaceOrthogonalProj_iff {d n : ℕ} (X₁ : Matrix (Fin d) (Fin n) ℝ)
    (P_X : Matrix (Fin n) (Fin n) ℝ) :
    IsRowSpaceOrthogonalProj X₁ P_X ↔
      P_X.IsSymm ∧ P_X * P_X = P_X ∧ Set.range P_X.mulVec = Set.range X₁ᵀ.mulVec := Iff.rfl

/-- Every vector in `range(X₁ᵀ)` is fixed by any orthogonal projection `P_X` onto `range(X₁ᵀ)`. -/
theorem IsRowSpaceOrthogonalProj.mulVec_eq_self_of_mem_range {d n : ℕ}
    {X₁ : Matrix (Fin d) (Fin n) ℝ} {P_X : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowSpaceOrthogonalProj X₁ P_X) {v : Fin n → ℝ} (hv : v ∈ Set.range X₁ᵀ.mulVec) :
    P_X *ᵥ v = v := by
  have hv' : v ∈ Set.range P_X.mulVec := hP.2.2.symm ▸ hv
  obtain ⟨u, rfl⟩ := hv'
  rw [Matrix.mulVec_mulVec, hP.2.1]

/-- When `X₁ᵀ : ℝ^d → ℝ^n` is surjective (full column rank with `n ≤ d`), the orthogonal projection
`P_X` onto `range(X₁ᵀ)` equals the identity matrix `1`. -/
theorem IsRowSpaceOrthogonalProj.eq_one_of_surjective {d n : ℕ}
    {X₁ : Matrix (Fin d) (Fin n) ℝ} {P_X : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowSpaceOrthogonalProj X₁ P_X) (hsurj : Function.Surjective X₁ᵀ.mulVec) :
    P_X = 1 := by
  ext i j
  have hj := congr_fun (hP.mulVec_eq_self_of_mem_range (hsurj (Pi.single j 1))) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hj

/-- Projected ReLU feature Gram target `p (1 - γ² / (Yᵀ Y)) σ(P_X Y Yᵀ P_Xᵀ)` (Appendix E,
Eq. (22)). -/
def reluProjectedGram {n : ℕ} (p : ℕ) (γ : ℝ) (P_X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Py := P_X *ᵥ Y
  (p : ℝ) • (1 - γ ^ 2 / (Y ⬝ᵥ Y)) • Matrix.of fun i j => NeuralNetwork.relu (Py i * Py j)

theorem reluProjectedGram_def {n : ℕ} (p : ℕ) (γ : ℝ) (P_X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    reluProjectedGram p γ P_X Y =
      let Py := P_X *ᵥ Y
      (p : ℝ) • (1 - γ ^ 2 / (Y ⬝ᵥ Y)) •
        Matrix.of fun i j => NeuralNetwork.relu (Py i * Py j) := (rfl)

/-- When `P_X *ᵥ Y = Y`, the projected ReLU target reduces to `reluConjecturedGram`. -/
theorem reluProjectedGram_eq_reluConjecturedGram_of_mulVec_eq {n : ℕ} (p : ℕ) (γ : ℝ)
    (P_X : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) (hPY : P_X *ᵥ Y = Y) :
    reluProjectedGram p γ P_X Y = reluConjecturedGram p γ Y := by
  rw [reluProjectedGram_def, reluConjecturedGram_def, hPY]

/-- Appendix E reduction (`main.tex` line 414): when `P_X` is the orthogonal projection onto
`range(X₁ᵀ)` and `X₁ᵀ : ℝ^d → ℝ^n` is surjective (`n ≤ d` with full column rank), Eq. (22) reduces
identically to Eq. (11). -/
theorem reluProjectedGram_eq_reluConjecturedGram_of_surjective {d n : ℕ} (p : ℕ) (γ : ℝ)
    {X₁ : Matrix (Fin d) (Fin n) ℝ} {P_X : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowSpaceOrthogonalProj X₁ P_X) (hsurj : Function.Surjective X₁ᵀ.mulVec)
    (Y : Fin n → ℝ) :
    reluProjectedGram p γ P_X Y = reluConjecturedGram p γ Y := by
  rw [hP.eq_one_of_surjective hsurj]
  exact reluProjectedGram_eq_reluConjecturedGram_of_mulVec_eq p γ 1 Y (Matrix.one_mulVec Y)

/-- Exact rank-2 decomposition of entrywise ReLU products:
`relu (a * b) = relu a * relu b + relu (-a) * relu (-b)`. -/
theorem relu_mul_eq_relu_mul_relu_add (a b : ℝ) :
    NeuralNetwork.relu (a * b) =
      NeuralNetwork.relu a * NeuralNetwork.relu b +
        NeuralNetwork.relu (-a) * NeuralNetwork.relu (-b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hneg_a : -a ≤ 0 := neg_nonpos.mpr ha
    rw [NeuralNetwork.relu_eq_self_of_nonneg (mul_nonneg ha hb),
      NeuralNetwork.relu_eq_self_of_nonneg ha, NeuralNetwork.relu_eq_self_of_nonneg hb,
      NeuralNetwork.relu_eq_zero_of_nonpos hneg_a, zero_mul, add_zero]
  · push Not at hb
    have hneg_a : -a ≤ 0 := neg_nonpos.mpr ha
    rw [NeuralNetwork.relu_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb.le),
      NeuralNetwork.relu_eq_zero_of_nonpos hb.le, mul_zero, zero_add,
      NeuralNetwork.relu_eq_zero_of_nonpos hneg_a, zero_mul]
  · push Not at ha
    have hneg_b : -b ≤ 0 := neg_nonpos.mpr hb
    rw [NeuralNetwork.relu_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le hb),
      NeuralNetwork.relu_eq_zero_of_nonpos ha.le, zero_mul, zero_add,
      NeuralNetwork.relu_eq_zero_of_nonpos hneg_b, mul_zero]
  · push Not at ha hb
    have hneg_a : 0 ≤ -a := neg_nonneg.mpr ha.le
    have hneg_b : 0 ≤ -b := neg_nonneg.mpr hb.le
    rw [NeuralNetwork.relu_eq_self_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le),
      NeuralNetwork.relu_eq_zero_of_nonpos ha.le, zero_mul, zero_add,
      NeuralNetwork.relu_eq_self_of_nonneg hneg_a, NeuralNetwork.relu_eq_self_of_nonneg hneg_b,
      neg_mul_neg]

private lemma relu_mul_matrix_eq_rankTwo {n : ℕ} (Y : Fin n → ℝ) :
    (Matrix.of fun i j => NeuralNetwork.relu (Y i * Y j)) =
      Matrix.vecMulVec (fun i => NeuralNetwork.relu (Y i)) (fun i => NeuralNetwork.relu (Y i)) +
        Matrix.vecMulVec (fun i => NeuralNetwork.relu (-Y i))
          (fun i => NeuralNetwork.relu (-Y i)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  exact relu_mul_eq_relu_mul_relu_add (Y i) (Y j)

private lemma one_sub_sq_div_dotProduct_nonneg_aux {n : ℕ} (γ : ℝ) {Y : Fin n → ℝ}
    (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    0 ≤ 1 - γ ^ 2 / (Y ⬝ᵥ Y) := by
  rcases eq_or_lt_of_le (dotProduct_self_star_nonneg Y) with h0 | hpos
  · rw [star_trivial] at h0
    rw [← h0, div_zero, sub_zero]
    exact zero_le_one
  · rw [star_trivial] at hpos
    have hdiv : γ ^ 2 / (Y ⬝ᵥ Y) ≤ 1 := (div_le_one hpos).mpr hY
    linarith

/-- Whenever `Yᵀ Y ≥ γ²`, `reluConjecturedGram p γ Y` is positive semidefinite of rank at most
`2`. -/
theorem reluConjecturedGram_posSemidef {n : ℕ} (p : ℕ) (γ : ℝ) {Y : Fin n → ℝ}
    (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    (reluConjecturedGram p γ Y).PosSemidef := by
  have hcoef_nonneg : 0 ≤ 1 - γ ^ 2 / (Y ⬝ᵥ Y) := one_sub_sq_div_dotProduct_nonneg_aux γ hY
  rw [reluConjecturedGram_def, relu_mul_matrix_eq_rankTwo]
  refine ((Matrix.posSemidef_vecMulVec_self_star _).add
    (Matrix.posSemidef_vecMulVec_self_star _)).smul hcoef_nonneg |>.smul (Nat.cast_nonneg p)

/-- Explicit two-layer ReLU realizability: whenever `p ≥ 2`, `Yᵀ Y ≥ γ²`, and `X₁ᵀ : ℝ^d → ℝ^n`
is surjective (e.g. `n ≤ d` and `X₁` has full column rank), there exists a two-layer ReLU
parameter realization `Θ*` (with zero bias) whose feature Gram matrix equals
`reluConjecturedGram p γ Y`. -/
theorem exists_twoLayer_relu_realizing_conjecturedGram {n : ℕ} (arch : BNNArchitecture 1)
    (hrelu : arch.σ = NeuralNetwork.relu) (hp : 2 ≤ arch.d (Fin.last 1)) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (hsurj : Function.Surjective X₁ᵀ.mulVec)
    {Y : Fin n → ℝ} (hY : γ ^ 2 ≤ Y ⬝ᵥ Y) :
    ∃ params : InteriorParams arch,
      params.b 0 = 0 ∧
      (forwardBatch arch params X₁)ᵀ * (forwardBatch arch params X₁) =
        reluConjecturedGram (arch.d (Fin.last 1)) γ Y := by
  let p := arch.d (Fin.last 1)
  have hp_ge : 2 ≤ p := hp
  have hcoef_nonneg : 0 ≤ 1 - γ ^ 2 / (Y ⬝ᵥ Y) := one_sub_sq_div_dotProduct_nonneg_aux γ hY
  let c := Real.sqrt ((p : ℝ) * (1 - γ ^ 2 / (Y ⬝ᵥ Y)))
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨w₀, hw₀⟩ := hsurj (c • Y)
  obtain ⟨w₁, hw₁⟩ := hsurj ((-c) • Y)
  let r₀ : Fin (arch.d (Fin.last 1)) := ⟨0, by dsimp [p] at hp_ge; omega⟩
  let r₁ : Fin (arch.d (Fin.last 1)) := ⟨1, by dsimp [p] at hp_ge; omega⟩
  have hr_ne : r₀ ≠ r₁ := by simp [r₀, r₁]
  let W₀ : Matrix (Fin (arch.d (0 : Fin 1).castSucc)) (Fin (arch.d (0 : Fin 1).succ)) ℝ :=
    Matrix.of fun d_idx r =>
      if r = r₀ then w₀ d_idx else if r = r₁ then w₁ d_idx else 0
  let params : InteriorParams arch :=
    { W := fun ℓ => Subsingleton.elim ℓ (0 : Fin 1) ▸ W₀
      b := fun _ => 0 }
  refine ⟨params, rfl, ?_⟩
  have hW_zero : params.W 0 = W₀ := rfl
  have hlayer0 : ∀ i : Fin n,
      forwardLayer arch params (fun d_idx => X₁ d_idx i) (0 : Fin 1).castSucc =
        fun d_idx => X₁ d_idx i :=
    fun i => forwardLayer_zero arch params _
  have hcol0 : ∀ i : Fin n,
      forwardBatch arch params X₁ r₀ i = c * NeuralNetwork.relu (Y i) := by
    intro i
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch params (fun d_idx => X₁ d_idx i) (0 : Fin 1).succ r₀ = _
    rw [forwardLayer_succ, hlayer0, forwardStep_apply, hrelu, hW_zero]
    simp only [params, Pi.sub_apply, Pi.zero_apply, sub_zero]
    have hdot : (W₀ᵀ *ᵥ fun d_idx => X₁ d_idx i) r₀ = c * Y i := by
      have hi := congr_fun hw₀ i
      simp only [W₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi ⊢
      convert hi using 2 with d_idx
      ring
    exact (congrArg NeuralNetwork.relu hdot).trans (NeuralNetwork.relu_mul_of_nonneg hc_nonneg _)
  have hcol1 : ∀ i : Fin n,
      forwardBatch arch params X₁ r₁ i = c * NeuralNetwork.relu (-Y i) := by
    intro i
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch params (fun d_idx => X₁ d_idx i) (0 : Fin 1).succ r₁ = _
    rw [forwardLayer_succ, hlayer0, forwardStep_apply, hrelu, hW_zero]
    simp only [params, Pi.sub_apply, Pi.zero_apply, sub_zero]
    have hdot : (W₀ᵀ *ᵥ fun d_idx => X₁ d_idx i) r₁ = c * (-Y i) := by
      have hi := congr_fun hw₁ i
      simp only [W₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        hr_ne.symm, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc
        (∑ x : Fin (arch.d 0), w₁ x * X₁ x i)
            = ∑ x : Fin (arch.d 0), X₁ x i * w₁ x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = -c * Y i := hi
        _ = c * -Y i := by ring
    exact (congrArg NeuralNetwork.relu hdot).trans (NeuralNetwork.relu_mul_of_nonneg hc_nonneg _)
  have hcol_other : ∀ (r : Fin (arch.d (Fin.last 1))) (i : Fin n),
      r ≠ r₀ → r ≠ r₁ → forwardBatch arch params X₁ r i = 0 := by
    intro r i hr0 hr1
    rw [forwardBatch_apply, forwardFeatures_def]
    change forwardLayer arch params (fun d_idx => X₁ d_idx i) (0 : Fin 1).succ r = _
    rw [forwardLayer_succ, hlayer0, forwardStep_apply, hrelu, hW_zero]
    simp [params, W₀, hr0, hr1, Matrix.mulVec, dotProduct, NeuralNetwork.relu_def]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, reluConjecturedGram_def,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r₁⟩)]
  have herase :
      ∑ r ∈ (Finset.univ.erase r₀).erase r₁,
        forwardBatch arch params X₁ r i * forwardBatch arch params X₁ r j = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ≠ r₁ := (Finset.mem_erase.mp hr).1
    have hr0 : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [hcol_other r i hr0 hr1, zero_mul]
  rw [herase, add_zero, hcol0 i, hcol0 j, hcol1 i, hcol1 j, relu_mul_eq_relu_mul_relu_add]
  have hcsq : c ^ 2 = (p : ℝ) * (1 - γ ^ 2 / (Y ⬝ᵥ Y)) :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg p) hcoef_nonneg)
  calc
    (c * NeuralNetwork.relu (Y i)) * (c * NeuralNetwork.relu (Y j)) +
        (c * NeuralNetwork.relu (-Y i)) * (c * NeuralNetwork.relu (-Y j))
        = c ^ 2 *
            (NeuralNetwork.relu (Y i) * NeuralNetwork.relu (Y j) +
              NeuralNetwork.relu (-Y i) * NeuralNetwork.relu (-Y j)) := by ring
    _ = (p : ℝ) * ((1 - γ ^ 2 / (Y ⬝ᵥ Y)) *
          (NeuralNetwork.relu (Y i) * NeuralNetwork.relu (Y j) +
            NeuralNetwork.relu (-Y i) * NeuralNetwork.relu (-Y j))) := by
      rw [hcsq]; ring

end Papers.arxiv_2501_11773
