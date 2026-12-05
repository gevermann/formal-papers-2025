module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import Papers.arxiv_2501_06300.CoreEquations
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor-Train Gauge Freedom, Canonical Forms, Orthogonal Boundedness, and Differential Privacy

Formalization of unitary and orthogonal gauge transformations on discrete and functional tensor
trains (Private-TT obfuscation), periodic-boundary trace evaluation and its gauge invariance,
core Frobenius-norm preservation, left- and right-canonical form preservation and the exact
unitary gauge freedom theorem for left-isometric open-boundary tensor trains of exact TT rank,
orthogonal-core random tensor-train boundedness in `[-1, 1]` with the trigonometric unit
embedding, and measure-theoretic pure `ε`-differential privacy logarithmic-ratio equivalences and
Kullback–Leibler divergence bounds, proved under standard Lean axioms.

## Main declarations

* Unitary and orthogonal gauge transformations (`Papers.«arxiv-2501.06300».gaugeTransform`,
  `Papers.«arxiv-2501.06300».orthGaugeTransform`,
  `Papers.«arxiv-2501.06300».eval_gaugeTransform`,
  `Papers.«arxiv-2501.06300».fttEval_gaugeTransform`,
  `Papers.«arxiv-2501.06300».eval_orthGaugeTransform`,
  `Papers.«arxiv-2501.06300».fttEval_orthGaugeTransform`).
* Periodic boundary condition (PBC) trace evaluation (`Papers.«arxiv-2501.06300».traceEval`,
  `Papers.«arxiv-2501.06300».traceEval_gaugeTransform`,
  `Papers.«arxiv-2501.06300».uniformTraceEval_gaugeTransform`).
* Core Frobenius-norm preservation, canonical forms, and exact OBC unitary gauge freedom:
  `Papers.«arxiv-2501.06300».frobeniusNorm_slice_gaugeTransform`,
  `Papers.«arxiv-2501.06300».sum_frobeniusNorm_sq_slice_gaugeTransform`,
  `Papers.«arxiv-2501.06300».IsLeftCanonical`, `Papers.«arxiv-2501.06300».IsRightCanonical`,
  `Papers.«arxiv-2501.06300».IsLeftCanonical.gaugeTransform`,
  `Papers.«arxiv-2501.06300».IsRightCanonical.gaugeTransform`,
  `Papers.«arxiv-2501.06300».conjTranspose_prefixUnfoldingFactor_mul_self`,
  `Papers.«arxiv-2501.06300».exists_unitary_gauge_of_left_isometric_of_hasTTRank`,
  `Papers.«arxiv-2501.06300».exists_unitary_gauge_left_isometric_witness_fin_three`.
* Orthogonal-core random TT boundedness and unit embedding:
  `Papers.«arxiv-2501.06300».abs_eval_le_one_of_orthogonal_cores`,
  `Papers.«arxiv-2501.06300».eval_mem_Icc_neg_one_one_of_orthogonal_cores`,
  `Papers.«arxiv-2501.06300».unitEmbedding`,
  `Papers.«arxiv-2501.06300».sum_sq_unitEmbedding_eq_one`.
* Measure-theoretic differential privacy log-ratio characterizations and KL bound:
  `Papers.«arxiv-2501.06300».log_div_measureReal_le_of_isDifferentiallyPrivate`,
  `Papers.«arxiv-2501.06300».isDifferentiallyPrivate_zero_iff_log_div_measureReal_le`,
  `Papers.«arxiv-2501.06300».klDiv_le_of_isDifferentiallyPrivate_zero`,
  `Papers.«arxiv-2501.06300».exists_diffPrivate_measure_log_ratio_witness`, and
`Papers.«arxiv-2501.06300».isDifferentiallyPrivate_zero_iff_hammingDistOne_log_div_measureReal_le`.
* Private-TT and orthogonal-core witnesses
  (`Papers.«arxiv-2501.06300».exists_privateTT_obfuscation_witness`,
  `Papers.«arxiv-2501.06300».exists_orthogonal_cores_eval_one_and_neg_one`).

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)):
* Section 1.2.1 (eq. (1.1)):
  `log_div_measureReal_le_of_isDifferentiallyPrivate`,
  `isDifferentiallyPrivate_zero_iff_log_div_measureReal_le`,
  `isDifferentiallyPrivate_zero_iff_hammingDistOne_log_div_measureReal_le`,
  `klDiv_le_of_isDifferentiallyPrivate_zero`,
  `exists_diffPrivate_measure_log_ratio_witness`.
* Section 3.1.1:
  `abs_eval_le_one_of_orthogonal_cores`,
  `eval_mem_Icc_neg_one_one_of_orthogonal_cores`,
  `exists_orthogonal_cores_eval_one_and_neg_one`.
* Section 4.1 (eq. (4.2)):
  `gaugeTransform`, `eval_gaugeTransform`, `fttEval_gaugeTransform`, `orthGaugeTransform`,
  `eval_orthGaugeTransform`, `fttEval_orthGaugeTransform`, `frobeniusNorm_slice_gaugeTransform`,
  `sum_frobeniusNorm_sq_slice_gaugeTransform`, `exists_privateTT_obfuscation_witness`.
* Section 4.2.1–4.2.2 (eqs. (4.3), (4.11)–(4.12)): `traceEval`, `traceEval_gaugeTransform`,
  `uniformTraceEval_gaugeTransform`, `IsLeftCanonical.gaugeTransform`,
  `IsRightCanonical.gaugeTransform`, `conjTranspose_prefixUnfoldingFactor_mul_self`,
  `exists_unitary_gauge_of_left_isometric_of_hasTTRank`,
  `exists_unitary_gauge_left_isometric_witness_fin_three`.
* Section 5.1: `unitEmbedding`, `sum_sq_unitEmbedding_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open TensorTrain TensorTrain.TTDecomposition InformationTheory MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Unitary and orthogonal gauge transformations on tensor trains -/

section GaugeTransform

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Unitary gauge transformation of a tensor-train decomposition `T` by a family of unitary
bond matrices `W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜`, transforming each core
slice `G_p` to `W_pᴴ * G_p * W_{p + 1}`. -/
def gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) :
    TTDecomposition d n r 𝕜 where
  cores p α s β :=
    ((W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
        Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
          (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) 𝕜)ᴴ *
      T.slice p s *
      (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
        Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
          (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) 𝕜)) α β

/-- Definitional expansion of `gaugeTransform`. -/
theorem gaugeTransform_def (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) :
    gaugeTransform T W =
      ⟨fun p α s β ↦
        ((W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
            Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
              (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) 𝕜)ᴴ *
          T.slice p s *
          (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
            Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
              (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) 𝕜)) α β⟩ := rfl

/-- Entrywise evaluation of the cores of `gaugeTransform T W`. -/
@[simp, grind =] theorem cores_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (p : Fin d) (α : Fin (r p.castSucc)) (s : Fin (n p)) (β : Fin (r p.succ)) :
    (gaugeTransform T W).cores p α s β =
      ((W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
          Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
            (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) 𝕜)ᴴ *
        T.slice p s *
        (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
          Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
            (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) 𝕜)) α β := rfl

/-- Lateral slice transformation law under `gaugeTransform`:
`(gaugeTransform T W).slice p s = W_pᴴ * T.slice p s * W_{p + 1}`. -/
@[simp, grind =] theorem slice_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (p : Fin d) (s : Fin (n p)) :
    (gaugeTransform T W).slice p s =
      (W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
          Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
            (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) 𝕜)ᴴ *
        T.slice p s *
        (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
          Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
            (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) 𝕜) := by
  ext α β; rw [slice_apply, cores_gaugeTransform]

private lemma unitary_mul_conjTranspose {m : ℕ} (U : Matrix.unitaryGroup (Fin m) 𝕜) :
    (U : Matrix (Fin m) (Fin m) 𝕜) * (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)

private lemma conjTranspose_mul_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) 𝕜) :
    (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma mul_unitary_conj_cancel {m₁ m₂ m₃ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) 𝕜)
    (U : Matrix.unitaryGroup (Fin m₂) 𝕜) (B : Matrix (Fin m₂) (Fin m₃) 𝕜) :
    (A * (U : Matrix (Fin m₂) (Fin m₂) 𝕜)) * ((U : Matrix (Fin m₂) (Fin m₂) 𝕜)ᴴ * B) = A * B := by
  calc (A * (U : Matrix (Fin m₂) (Fin m₂) 𝕜)) * ((U : Matrix (Fin m₂) (Fin m₂) 𝕜)ᴴ * B)
      = A * ((U : Matrix (Fin m₂) (Fin m₂) 𝕜) * (U : Matrix (Fin m₂) (Fin m₂) 𝕜)ᴴ) * B := by
        simp only [Matrix.mul_assoc]
    _ = A * B := by rw [unitary_mul_conjTranspose, Matrix.mul_one]

private lemma gauge_chain_step {m₀ m₁ m₂ : ℕ} (U₀ : Matrix.unitaryGroup (Fin m₀) 𝕜)
    (U₁ : Matrix.unitaryGroup (Fin m₁) 𝕜) (U₂ : Matrix.unitaryGroup (Fin m₂) 𝕜)
    (P : Matrix (Fin m₀) (Fin m₁) 𝕜) (S : Matrix (Fin m₁) (Fin m₂) 𝕜) :
    ((U₀ : Matrix (Fin m₀) (Fin m₀) 𝕜)ᴴ * P * (U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)) *
      ((U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)ᴴ * S * (U₂ : Matrix (Fin m₂) (Fin m₂) 𝕜)) =
      (U₀ : Matrix (Fin m₀) (Fin m₀) 𝕜)ᴴ * (P * S) * (U₂ : Matrix (Fin m₂) (Fin m₂) 𝕜) := by
  calc ((U₀ : Matrix (Fin m₀) (Fin m₀) 𝕜)ᴴ * P * (U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)) *
        ((U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)ᴴ * S * (U₂ : Matrix (Fin m₂) (Fin m₂) 𝕜))
      = (((U₀ : Matrix (Fin m₀) (Fin m₀) 𝕜)ᴴ * P * (U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)) *
          ((U₁ : Matrix (Fin m₁) (Fin m₁) 𝕜)ᴴ * S)) * (U₂ : Matrix (Fin m₂) (Fin m₂) 𝕜) := by
            simp only [Matrix.mul_assoc]
    _ = (U₀ : Matrix (Fin m₀) (Fin m₀) 𝕜)ᴴ * (P * S) * (U₂ : Matrix (Fin m₂) (Fin m₂) 𝕜) := by
          rw [mul_unitary_conj_cancel]; simp only [Matrix.mul_assoc]

/-- Telescoping prefix matrix-chain law under a unitary gauge transformation: interior bond
unitaries cancel, leaving conjugation by `W 0` on the left and `W ⟨k, _⟩` on the right. -/
theorem prefixMat_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)) :
    (gaugeTransform T W).prefixMat k hk i =
      (W ⟨0, Nat.zero_lt_succ d⟩ :
          Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) 𝕜)ᴴ *
        T.prefixMat k hk i *
        (W ⟨k, Nat.lt_succ_of_le hk⟩ :
          Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) 𝕜) := by
  induction k with
  | zero =>
    rw [prefixMat_zero, prefixMat_zero, Matrix.mul_one]
    exact (conjTranspose_mul_unitary (W ⟨0, Nat.zero_lt_succ d⟩)).symm
  | succ k ih =>
    rw [prefixMat_succ, prefixMat_succ, ih (Nat.le_of_succ_le hk), slice_gaugeTransform]
    exact gauge_chain_step (W ⟨0, Nat.zero_lt_succ d⟩)
      (W ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) (W ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (T.prefixMat k (Nat.le_of_succ_le hk) i) (T.slice ⟨k, hk⟩ (i ⟨k, hk⟩))

/-- Telescoping suffix matrix-chain law under a unitary gauge transformation: interior bond
unitaries cancel, leaving conjugation by `W ⟨k, _⟩` on the left and `W (Fin.last d)` on the
right. -/
theorem suffixMat_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)) :
    (gaugeTransform T W).suffixMat k hk i =
      (W ⟨k, Nat.lt_succ_of_le hk⟩ :
        Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) 𝕜)ᴴ *
        T.suffixMat k hk i *
        (W ⟨d, Nat.lt_succ_self d⟩ :
          Matrix (Fin (r ⟨d, Nat.lt_succ_self d⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) 𝕜) := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    rw [suffixMat_last, suffixMat_last, Matrix.mul_one]
    exact (conjTranspose_mul_unitary (W ⟨k, Nat.lt_succ_self k⟩)).symm
  | succ m ih =>
    have hlt : k < d := by omega
    rw [suffixMat_eq_slice_mul _ k hlt, suffixMat_eq_slice_mul _ k hlt, slice_gaugeTransform,
      ih (k + 1) hlt (by omega)]
    exact gauge_chain_step (W ⟨k, Nat.lt_succ_of_le hlt.le⟩) (W ⟨k + 1, Nat.lt_succ_of_le hlt⟩)
      (W ⟨d, Nat.lt_succ_self d⟩) (T.slice ⟨k, hlt⟩ (i ⟨k, hlt⟩)) (T.suffixMat (k + 1) hlt i)

/-- **Exact black-box equivalence under open boundary conditions (OBC)**: a unitary gauge
transformation with trivial boundary gauges `W 0 = 1` and `W (Fin.last d) = 1` leaves the
evaluated tensor `T.eval` identically unchanged. -/
theorem eval_gaugeTransform [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r 𝕜) (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (h0 : W 0 = 1) (hd : W (Fin.last d) = 1) : (gaugeTransform T W).eval = T.eval := by
  ext i; rw [eval_def, eval_def, prefixMat_gaugeTransform]
  have h0' : (W ⟨0, Nat.zero_lt_succ d⟩).1 = 1 := congrArg Subtype.val h0
  have hd' : (W ⟨d, Nat.lt_succ_of_le le_rfl⟩).1 = 1 := congrArg Subtype.val hd
  rw [h0', hd', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Identity law for the unitary gauge action on tensor-train decompositions. -/
@[simp, grind =] theorem gaugeTransform_one (T : TTDecomposition d n r 𝕜) :
    gaugeTransform T (fun _ ↦ 1) = T := by ext p α s β; simp [cores_gaugeTransform]

/-- Group-action composition law for unitary gauge transformations: applying `W₁` followed by
`W₂` coincides with applying the pointwise product `fun k ↦ W₁ k * W₂ k`. -/
@[simp, grind =] theorem gaugeTransform_mul (T : TTDecomposition d n r 𝕜)
    (W₁ W₂ : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) :
    gaugeTransform (gaugeTransform T W₁) W₂ = gaugeTransform T (fun k ↦ W₁ k * W₂ k) := by
  ext p α s β
  simp only [cores_gaugeTransform, slice_gaugeTransform, Matrix.UnitaryGroup.mul_val,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Functional tensor-train core slice transformation under a unitary gauge transformation:
`fttCoreSlice Φ (gaugeTransform T W) p x_p = W_pᴴ * fttCoreSlice Φ T p x_p * W_{p + 1}`. -/
@[simp, grind =] theorem fttCoreSlice_gaugeTransform {X : Fin d → Type*}
    (Φ : (p : Fin d) → Fin (n p) → X p → 𝕜) (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (p : Fin d) (x_p : X p) :
    fttCoreSlice Φ (gaugeTransform T W) p x_p =
      (W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
          Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
            (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) 𝕜)ᴴ *
        fttCoreSlice Φ T p x_p *
        (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
          Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
            (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) 𝕜) := by
  rw [fttCoreSlice_def, fttCoreSlice_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [slice_gaugeTransform, Matrix.mul_smul, Matrix.smul_mul]

/-- Telescoping functional prefix matrix-chain law under a unitary gauge transformation. -/
theorem fttPrefixMat_gaugeTransform {X : Fin d → Type*}
    (Φ : (p : Fin d) → Fin (n p) → X p → 𝕜) (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (k : ℕ) (hk : k ≤ d) (x : (p : Fin d) → X p) :
    fttPrefixMat Φ (gaugeTransform T W) k hk x =
      (W ⟨0, Nat.zero_lt_succ d⟩ :
          Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) 𝕜)ᴴ *
        fttPrefixMat Φ T k hk x *
        (W ⟨k, Nat.lt_succ_of_le hk⟩ :
          Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) 𝕜) := by
  induction k with
  | zero =>
    rw [fttPrefixMat_zero, fttPrefixMat_zero, Matrix.mul_one]
    exact (conjTranspose_mul_unitary (W ⟨0, Nat.zero_lt_succ d⟩)).symm
  | succ k ih =>
    rw [fttPrefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk),
      fttCoreSlice_gaugeTransform]
    exact gauge_chain_step (W ⟨0, Nat.zero_lt_succ d⟩)
      (W ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
      (W ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (fttPrefixMat Φ T k (Nat.le_of_succ_le hk) x) (fttCoreSlice Φ T ⟨k, hk⟩ (x ⟨k, hk⟩))

/-- **Exact black-box equivalence for continuous functional tensor trains (OBC)**: a unitary
gauge transformation with trivial boundary gauges `W 0 = 1` and `W (Fin.last d) = 1` preserves
`fttEval Φ T` identically across all inputs `x`. -/
theorem fttEval_gaugeTransform {X : Fin d → Type*} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → 𝕜) (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (h0 : W 0 = 1) (hd : W (Fin.last d) = 1) :
    fttEval Φ (gaugeTransform T W) = fttEval Φ T := by
  ext x; rw [fttEval_def, fttEval_def, fttPrefixMat_gaugeTransform]
  have h0' : (W ⟨0, Nat.zero_lt_succ d⟩).1 = 1 := congrArg Subtype.val h0
  have hd' : (W ⟨d, Nat.lt_succ_of_le le_rfl⟩).1 = 1 := congrArg Subtype.val hd
  rw [h0', hd', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end GaugeTransform

/-! ### 2. Real orthogonal gauge specialization (Private-TT) -/

section RealOrthogonalGauge

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Real orthogonal gauge transformation (Private-TT obfuscation) of a real tensor-train
decomposition `T` by a family of orthogonal matrices `W_k ∈ O(r_k)`, transforming each core
slice `G_p` to `W_pᵀ * G_p * W_{p + 1}`. -/
def orthGaugeTransform (T : TTDecomposition d n r ℝ)
    (W : (k : Fin (d + 1)) → Matrix.orthogonalGroup (Fin (r k)) ℝ) :
    TTDecomposition d n r ℝ :=
  gaugeTransform T W

/-- Definitional expansion of `orthGaugeTransform`. -/
theorem orthGaugeTransform_def (T : TTDecomposition d n r ℝ)
    (W : (k : Fin (d + 1)) → Matrix.orthogonalGroup (Fin (r k)) ℝ) :
    orthGaugeTransform T W = gaugeTransform T W := rfl

/-- Lateral slice transformation under a real orthogonal gauge:
`(orthGaugeTransform T W).slice p s = W_pᵀ * T.slice p s * W_{p + 1}`. -/
@[simp, grind =] theorem slice_orthGaugeTransform (T : TTDecomposition d n r ℝ)
    (W : (k : Fin (d + 1)) → Matrix.orthogonalGroup (Fin (r k)) ℝ)
    (p : Fin d) (s : Fin (n p)) :
    (orthGaugeTransform T W).slice p s =
      (W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩ :
          Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
            (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) ℝ)ᵀ *
        T.slice p s *
        (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ :
          Matrix (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩))
            (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) ℝ) := by
  rw [orthGaugeTransform_def, slice_gaugeTransform]
  rfl

/-- **Private-TT exact discrete black-box equivalence**: obfuscating a real TT decomposition by
interior orthogonal matrices `W_k ∈ O(r_k)` (with `W 0 = 1`, `W (Fin.last d) = 1`) preserves
`T.eval` identically. -/
theorem eval_orthGaugeTransform [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ)
    (W : (k : Fin (d + 1)) → Matrix.orthogonalGroup (Fin (r k)) ℝ)
    (h0 : W 0 = 1) (hd : W (Fin.last d) = 1) :
    (orthGaugeTransform T W).eval = T.eval :=
  eval_gaugeTransform T W h0 hd

/-- **Private-TT exact continuous black-box equivalence**: obfuscating a real functional TT by
interior orthogonal matrices `W_k ∈ O(r_k)` (with `W 0 = 1`, `W (Fin.last d) = 1`) preserves
`fttEval Φ T` identically. -/
theorem fttEval_orthGaugeTransform {X : Fin d → Type*} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → ℝ) (T : TTDecomposition d n r ℝ)
    (W : (k : Fin (d + 1)) → Matrix.orthogonalGroup (Fin (r k)) ℝ)
    (h0 : W 0 = 1) (hd : W (Fin.last d) = 1) :
    fttEval Φ (orthGaugeTransform T W) = fttEval Φ T :=
  fttEval_gaugeTransform Φ T W h0 hd

end RealOrthogonalGauge

/-! ### 3. Periodic boundary condition (PBC) trace evaluation and gauge invariance -/

section TraceEval

/-- Periodic boundary condition (PBC) trace evaluation of a tensor-train decomposition `T` whose
boundary ranks agree (`hbd : r 0 = r (Fin.last d)`), computing
`Tr(G_0[:, i_0, :] * ⋯ * G_{d - 1}[:, i_{d - 1}, :])` after identifying the boundary indices via
`finCongr hbd`. -/
def traceEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (hbd : r 0 = r (Fin.last d))
    (i : (p : Fin d) → Fin (n p)) : R :=
  ((T.prefixMat d le_rfl i).submatrix id (finCongr hbd)).trace

/-- Definitional expansion of `traceEval`. -/
theorem traceEval_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (hbd : r 0 = r (Fin.last d))
    (i : (p : Fin d) → Fin (n p)) :
    traceEval T hbd i = ((T.prefixMat d le_rfl i).submatrix id (finCongr hbd)).trace := rfl

/-- Sum formula for `traceEval`. -/
@[simp, grind =] theorem traceEval_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TTDecomposition d n r R) (hbd : r 0 = r (Fin.last d))
    (i : (p : Fin d) → Fin (n p)) :
    traceEval T hbd i = ∑ α : Fin (r 0), T.prefixMat d le_rfl i α (finCongr hbd α) := rfl

private lemma trace_submatrix_conj_unitary {m₁ m₂ : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (hbd : m₁ = m₂) (A : Matrix (Fin m₁) (Fin m₂) 𝕜)
    (U : Matrix.unitaryGroup (Fin m₁) 𝕜) (V : Matrix.unitaryGroup (Fin m₂) 𝕜)
    (hUV : (V : Matrix (Fin m₂) (Fin m₂) 𝕜).submatrix (finCongr hbd) (finCongr hbd) =
      (U : Matrix (Fin m₁) (Fin m₁) 𝕜)) :
    (((U : Matrix (Fin m₁) (Fin m₁) 𝕜)ᴴ * A * (V : Matrix (Fin m₂) (Fin m₂) 𝕜)).submatrix
      id (finCongr hbd)).trace = (A.submatrix id (finCongr hbd)).trace := by
  let P : Matrix (Fin m₁) (Fin m₁) 𝕜 := A.submatrix id (finCongr hbd)
  let U0 : Matrix (Fin m₁) (Fin m₁) 𝕜 := U
  have hsub :
      ((U0ᴴ * A * (V : Matrix (Fin m₂) (Fin m₂) 𝕜)).submatrix id (finCongr hbd)) =
      U0ᴴ * P * U0 := by
    ext α β
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P, U0]
    rw [← (finCongr hbd).sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hV : (V : Matrix (Fin m₂) (Fin m₂) 𝕜) (finCongr hbd γ) (finCongr hbd β) =
        (U : Matrix (Fin m₁) (Fin m₁) 𝕜) γ β :=
      congr_fun (congr_fun hUV γ) β
    rw [hV]
  change ((U0ᴴ * A * (V : Matrix (Fin m₂) (Fin m₂) 𝕜)).submatrix id (finCongr hbd)).trace = P.trace
  rw [hsub, Matrix.trace_mul_cycle, unitary_mul_conjTranspose U, Matrix.one_mul]

/-- **PBC unitary gauge invariance**: if boundary ranks match (`hbd : r 0 = r (Fin.last d)`) and
the boundary gauge matrices agree under `finCongr hbd`, then `traceEval` is invariant under
`gaugeTransform T W`. -/
theorem traceEval_gaugeTransform {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (T : TTDecomposition d n r 𝕜) (hbd : r 0 = r (Fin.last d))
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (hW : (W (Fin.last d) : Matrix (Fin (r (Fin.last d))) (Fin (r (Fin.last d))) 𝕜).submatrix
      (finCongr hbd) (finCongr hbd) = (W 0 : Matrix (Fin (r 0)) (Fin (r 0)) 𝕜)) :
    traceEval (gaugeTransform T W) hbd = traceEval T hbd := by
  ext i
  rw [traceEval_def, traceEval_def, prefixMat_gaugeTransform]
  exact trace_submatrix_conj_unitary hbd (T.prefixMat d le_rfl i)
    (W ⟨0, Nat.zero_lt_succ d⟩) (W ⟨d, Nat.lt_succ_of_le le_rfl⟩) hW

/-- Periodic boundary condition trace evaluation for a uniform-bond-rank TT decomposition
(`r = fun _ ↦ χ`), computing `(T.prefixMat d le_rfl i).trace`. -/
def uniformTraceEval {d χ : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n (fun _ ↦ χ) R) (i : (p : Fin d) → Fin (n p)) : R :=
  (T.prefixMat d le_rfl i).trace

/-- Definitional expansion of `uniformTraceEval`. -/
theorem uniformTraceEval_def {d χ : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n (fun _ ↦ χ) R) (i : (p : Fin d) → Fin (n p)) :
    uniformTraceEval T i = (T.prefixMat d le_rfl i).trace := rfl

/-- `uniformTraceEval` coincides with `traceEval T rfl`. -/
@[simp, grind =] theorem uniformTraceEval_eq_traceEval {d χ : ℕ} {n : Fin d → ℕ} {R : Type*}
    [Semiring R] (T : TTDecomposition d n (fun _ ↦ χ) R) :
    uniformTraceEval T = traceEval T rfl := by
  ext i
  rfl

/-- **Uniform-rank PBC gauge invariance**: for uniform bond rank `χ`, any unitary gauge with
periodic boundary condition `W (Fin.last d) = W 0` preserves `uniformTraceEval` identically. -/
theorem uniformTraceEval_gaugeTransform {d χ : ℕ} {n : Fin d → ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (T : TTDecomposition d n (fun _ ↦ χ) 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin χ) 𝕜)
    (hW : W (Fin.last d) = W 0) :
    uniformTraceEval (gaugeTransform T W) = uniformTraceEval T := by
  rw [uniformTraceEval_eq_traceEval, uniformTraceEval_eq_traceEval]
  refine traceEval_gaugeTransform T rfl W ?_
  ext α β
  simp [hW]

end TraceEval

/-! ### 4. Core Frobenius-norm preservation and canonical forms -/

section FrobeniusAndCanonical

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma frobeniusNorm_sq_eq_trace {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) 𝕜) :
    ((‖A‖ ^ 2 : ℝ) : 𝕜) = (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **Core slice Frobenius-norm invariance (Private-TT stability)**: left and right multiplication
by unitary bond matrices preserves the Frobenius norm of every core slice over `ℝ` or `ℂ`. -/
theorem frobeniusNorm_slice_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜)
    (p : Fin d) (s : Fin (n p)) :
    ‖(gaugeTransform T W).slice p s‖ = ‖T.slice p s‖ := by
  have hsq : ‖(gaugeTransform T W).slice p s‖ ^ 2 = ‖T.slice p s‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace, slice_gaugeTransform]
    let pL : Fin (d + 1) := ⟨p.1, Nat.lt_succ_of_le p.2.le⟩
    let pR : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
    let U : Matrix (Fin (r pL)) (Fin (r pL)) 𝕜 := W pL
    let V : Matrix (Fin (r pR)) (Fin (r pR)) 𝕜 := W pR
    let A : Matrix (Fin (r pL)) (Fin (r pR)) 𝕜 := T.slice p s
    have hU : U * Uᴴ = 1 := unitary_mul_conjTranspose (W pL)
    have hV : V * Vᴴ = 1 := unitary_mul_conjTranspose (W pR)
    have hprod : (Uᴴ * A * V)ᴴ * (Uᴴ * A * V) = Vᴴ * (Aᴴ * A) * V := by
      calc
        (Uᴴ * A * V)ᴴ * (Uᴴ * A * V)
          = (Vᴴ * Aᴴ * U) * (Uᴴ * A * V) := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
        _ = Vᴴ * Aᴴ * (U * Uᴴ) * A * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (Aᴴ * A) * V := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    change ((Uᴴ * A * V)ᴴ * (Uᴴ * A * V)).trace = (Aᴴ * A).trace
    rw [hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  have h1 : 0 ≤ ‖(gaugeTransform T W).slice p s‖ := norm_nonneg _
  have h2 : 0 ≤ ‖T.slice p s‖ := norm_nonneg _
  nlinarith

/-- **Full core Frobenius-norm preservation**: the sum of squared slice Frobenius norms of each
core tensor `G_p` is invariant under any unitary gauge transformation. -/
theorem sum_frobeniusNorm_sq_slice_gaugeTransform (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) (p : Fin d) :
    ∑ s : Fin (n p), ‖(gaugeTransform T W).slice p s‖ ^ 2 =
      ∑ s : Fin (n p), ‖T.slice p s‖ ^ 2 :=
  Finset.sum_congr rfl fun s _ ↦ by rw [frobeniusNorm_slice_gaugeTransform]

end FrobeniusNorm

section CanonicalForms

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Left-canonical form condition for a tensor-train decomposition: every core `p` satisfies the
left-isometry relation `∑ s, (T.slice p s)ᴴ * T.slice p s = 1`. -/
def IsLeftCanonical (T : TTDecomposition d n r 𝕜) : Prop :=
  ∀ p : Fin d, ∑ s : Fin (n p), (T.slice p s)ᴴ * T.slice p s = 1

/-- Definitional expansion of `IsLeftCanonical`. -/
theorem isLeftCanonical_def (T : TTDecomposition d n r 𝕜) :
    IsLeftCanonical T ↔ ∀ p : Fin d, ∑ s : Fin (n p), (T.slice p s)ᴴ * T.slice p s = 1 :=
  Iff.rfl

/-- Characterization of `IsLeftCanonical`. -/
@[simp, grind =] theorem isLeftCanonical_iff (T : TTDecomposition d n r 𝕜) :
    IsLeftCanonical T ↔ ∀ p : Fin d, ∑ s : Fin (n p), (T.slice p s)ᴴ * T.slice p s = 1 :=
  Iff.rfl

/-- **Unitary gauge preservation of left-canonical form**: any unitary gauge transformation
`gaugeTransform T W` of a left-canonical tensor train remains left-canonical. -/
theorem IsLeftCanonical.gaugeTransform {T : TTDecomposition d n r 𝕜} (hT : IsLeftCanonical T)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) :
    IsLeftCanonical (Papers.arxiv_2501_06300.gaugeTransform T W) := by
  intro p
  let U := (W ⟨p.1, Nat.lt_succ_of_le p.2.le⟩).1
  let V := (W ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1
  have hterm (s : Fin (n p)) :
      ((Papers.arxiv_2501_06300.gaugeTransform T W).slice p s)ᴴ *
        (Papers.arxiv_2501_06300.gaugeTransform T W).slice p s =
        Vᴴ * ((T.slice p s)ᴴ * T.slice p s) * V := by
    rw [slice_gaugeTransform]; change (Uᴴ * T.slice p s * V)ᴴ * (Uᴴ * T.slice p s * V) = _
    calc (Uᴴ * T.slice p s * V)ᴴ * (Uᴴ * T.slice p s * V)
        = Vᴴ * (T.slice p s)ᴴ * (U * Uᴴ) * T.slice p s * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = Vᴴ * ((T.slice p s)ᴴ * T.slice p s) * V := by
            rw [unitary_mul_conjTranspose _, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Matrix.sum_mul, ← Matrix.mul_sum, hT p,
    Matrix.mul_one, conjTranspose_mul_unitary _]

/-- Right-canonical form condition for a tensor-train decomposition: every core `p` satisfies the
right-isometry relation `∑ s, T.slice p s * (T.slice p s)ᴴ = 1`. -/
def IsRightCanonical (T : TTDecomposition d n r 𝕜) : Prop :=
  ∀ p : Fin d, ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᴴ = 1

/-- Definitional expansion of `IsRightCanonical`. -/
theorem isRightCanonical_def (T : TTDecomposition d n r 𝕜) :
    IsRightCanonical T ↔ ∀ p : Fin d, ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᴴ = 1 :=
  Iff.rfl

/-- Characterization of `IsRightCanonical`. -/
@[simp, grind =] theorem isRightCanonical_iff (T : TTDecomposition d n r 𝕜) :
    IsRightCanonical T ↔ ∀ p : Fin d, ∑ s : Fin (n p), T.slice p s * (T.slice p s)ᴴ = 1 :=
  Iff.rfl

/-- **Unitary gauge preservation of right-canonical form**: any unitary gauge transformation
`gaugeTransform T W` of a right-canonical tensor train remains right-canonical. -/
theorem IsRightCanonical.gaugeTransform {T : TTDecomposition d n r 𝕜} (hT : IsRightCanonical T)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) :
    IsRightCanonical (Papers.arxiv_2501_06300.gaugeTransform T W) := by
  intro p
  let pL : Fin (d + 1) := ⟨p.1, Nat.lt_succ_of_le p.2.le⟩
  let pR : Fin (d + 1) := ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
  let U : Matrix (Fin (r pL)) (Fin (r pL)) 𝕜 := W pL
  let V : Matrix (Fin (r pR)) (Fin (r pR)) 𝕜 := W pR
  have hU : Uᴴ * U = 1 := conjTranspose_mul_unitary (W pL)
  have hV : V * Vᴴ = 1 := unitary_mul_conjTranspose (W pR)
  have hterm (s : Fin (n p)) :
      (Papers.arxiv_2501_06300.gaugeTransform T W).slice p s *
        ((Papers.arxiv_2501_06300.gaugeTransform T W).slice p s)ᴴ =
      Uᴴ * (T.slice p s * (T.slice p s)ᴴ) * U := by
    rw [slice_gaugeTransform]
    change (Uᴴ * T.slice p s * V) * (Uᴴ * T.slice p s * V)ᴴ = _
    calc (Uᴴ * T.slice p s * V) * (Uᴴ * T.slice p s * V)ᴴ
        = Uᴴ * T.slice p s * (V * Vᴴ) * (T.slice p s)ᴴ * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = Uᴴ * (T.slice p s * (T.slice p s)ᴴ) * U := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Matrix.sum_mul, ← Matrix.mul_sum, hT p,
    Matrix.mul_one, hU]

end CanonicalForms
end FrobeniusAndCanonical

/-! ### 5. Orthogonal-core random TT boundedness and trigonometric unit embedding -/

section OrthogonalBoundedness

private lemma row_norm_sq_mul_right_orth {m₁ m₂ : ℕ} (v : Fin m₁ → ℝ)
    (M : Matrix (Fin m₁) (Fin m₂) ℝ) (hM : M * Mᵀ = 1) :
    ∑ β : Fin m₂, (∑ α : Fin m₁, v α * M α β) ^ 2 = ∑ α : Fin m₁, (v α) ^ 2 := by
  have h1 : ∑ β : Fin m₂, (∑ α : Fin m₁, v α * M α β) ^ 2 =
      ∑ α₁ : Fin m₁, ∑ α₂ : Fin m₁, v α₁ * v α₂ * (M * Mᵀ) α₁ α₂ := by
    calc ∑ β : Fin m₂, (∑ α : Fin m₁, v α * M α β) ^ 2
        = ∑ β : Fin m₂, (∑ α₁ : Fin m₁, v α₁ * M α₁ β) * (∑ α₂ : Fin m₁, v α₂ * M α₂ β) :=
            Finset.sum_congr rfl fun _ _ ↦ sq _
      _ = ∑ β : Fin m₂, ∑ α₁ : Fin m₁, ∑ α₂ : Fin m₁, (v α₁ * M α₁ β) * (v α₂ * M α₂ β) :=
            Finset.sum_congr rfl fun β _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ α₁ : Fin m₁, ∑ α₂ : Fin m₁, ∑ β : Fin m₂, (v α₁ * M α₁ β) * (v α₂ * M α₂ β) :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      _ = ∑ α₁ : Fin m₁, ∑ α₂ : Fin m₁, v α₁ * v α₂ * (M * Mᵀ) α₁ α₂ :=
            Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ by
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by simp only [Matrix.transpose_apply]; ring
  rw [h1, hM]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sq]

private lemma abs_eval_le_one_of_orthogonal_cores_succ {m : ℕ} {n : Fin (m + 1) → ℕ}
    {r : Fin (m + 2) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last (m + 1)))]
    (T : TTDecomposition (m + 1) n r ℝ) (hm : 1 ≤ m)
    (hfirst : ∀ s : Fin (n 0), ∑ α : Fin (r ⟨1, by omega⟩),
      (T.cores 0 ⟨0, NeZero.pos (r 0)⟩ s α) ^ 2 = 1)
    (hint : ∀ (p : Fin (m + 1)), 0 < p.1 → p.1 + 1 < m + 1 → ∀ s : Fin (n p),
      T.slice p s * (T.slice p s)ᵀ = 1)
    (hlast : ∀ s : Fin (n (Fin.last m)), ∑ α : Fin (r ⟨m, by omega⟩),
      (T.cores (Fin.last m) α s ⟨0, NeZero.pos (r (Fin.last (m + 1)))⟩) ^ 2 = 1)
    (i : (p : Fin (m + 1)) → Fin (n p)) : |T.eval i| ≤ 1 := by
  have hpref_norm (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : ∑ β : Fin (r ⟨k, by omega⟩),
      (T.prefixMat k (by omega) i ⟨0, NeZero.pos (r 0)⟩ β) ^ 2 = 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hstep (β : Fin (r ⟨1, by omega⟩)) :
            T.prefixMat 1 (by omega) i ⟨0, NeZero.pos (r 0)⟩ β =
              T.cores 0 ⟨0, NeZero.pos (r 0)⟩ (i 0) β := by
          rw [prefixMat_succ, prefixMat_zero, Matrix.one_mul, slice_apply]; rfl
        simp_rw [hstep]; exact hfirst (i 0)
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkm' : k ≤ m := Nat.le_of_succ_le hkm
        have hstep (β : Fin (r ⟨k + 1, by omega⟩)) :
            T.prefixMat (k + 1) (by omega) i ⟨0, NeZero.pos (r 0)⟩ β =
              ∑ α : Fin (r ⟨k, by omega⟩), T.prefixMat k (by omega) i ⟨0, NeZero.pos (r 0)⟩ α *
                T.slice ⟨k, by omega⟩ (i ⟨k, by omega⟩) α β := by
          rw [prefixMat_succ, Matrix.mul_apply]
        simp_rw [hstep]
        have hklt : k < m := by omega
        rw [row_norm_sq_mul_right_orth _ _
          (hint ⟨k, by omega⟩ hk1' (Nat.succ_lt_succ hklt) (i ⟨k, by omega⟩))]
        exact ih hk1' hkm'
  have hleft := hpref_norm m hm le_rfl
  have hright := hlast (i (Fin.last m))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun α : Fin (r ⟨m, by omega⟩) ↦ T.prefixMat m (Nat.le_succ m) i ⟨0, NeZero.pos (r 0)⟩ α)
    (fun α : Fin (r ⟨m, by omega⟩) ↦
      T.cores (Fin.last m) α (i (Fin.last m)) ⟨0, NeZero.pos (r (Fin.last (m + 1)))⟩)
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  rw [T.eval_eq_last_core i]; nlinarith

/-- **Orthogonal-core random TT boundedness**: for a real TT decomposition of length `d ≥ 2`
with nonzero boundary ranks, if every first-core row has unit Euclidean norm, every interior slice
satisfies `G_p[:, s, :] * G_p[:, s, :]ᵀ = 1` (in particular, all orthogonal matrices), and every
last-core column has unit Euclidean norm, then every output satisfies `|T.eval i| ≤ 1`. -/
theorem abs_eval_le_one_of_orthogonal_cores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r ℝ)
    (hd : 2 ≤ d)
    (hfirst : ∀ s : Fin (n ⟨0, by omega⟩),
      ∑ α : Fin (r ⟨1, by omega⟩),
        (T.cores ⟨0, by omega⟩ ⟨0, NeZero.pos (r 0)⟩ s α) ^ 2 = 1)
    (hint : ∀ (p : Fin d), 0 < p.1 → p.1 + 1 < d → ∀ s : Fin (n p),
      T.slice p s * (T.slice p s)ᵀ = 1)
    (hlast : ∀ s : Fin (n ⟨d - 1, by omega⟩),
      ∑ α : Fin (r ⟨d - 1, by omega⟩),
        (T.cores ⟨d - 1, by omega⟩ α s
          ⟨0, by
            have hEq : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
            rw [hEq]
            exact NeZero.pos (r (Fin.last d))⟩) ^ 2 = 1)
    (i : (p : Fin d) → Fin (n p)) :
    |T.eval i| ≤ 1 := by
  cases d with
  | zero => omega
  | succ m =>
    exact abs_eval_le_one_of_orthogonal_cores_succ T (by omega) hfirst hint hlast i

/-- Interval formulation of `abs_eval_le_one_of_orthogonal_cores`: every output lies in
`Set.Icc (-1 : ℝ) 1`. -/
theorem eval_mem_Icc_neg_one_one_of_orthogonal_cores {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (hd : 2 ≤ d)
    (hfirst : ∀ s : Fin (n ⟨0, by omega⟩),
      ∑ α : Fin (r ⟨1, by omega⟩),
        (T.cores ⟨0, by omega⟩ ⟨0, NeZero.pos (r 0)⟩ s α) ^ 2 = 1)
    (hint : ∀ (p : Fin d), 0 < p.1 → p.1 + 1 < d → ∀ s : Fin (n p),
      T.slice p s * (T.slice p s)ᵀ = 1)
    (hlast : ∀ s : Fin (n ⟨d - 1, by omega⟩),
      ∑ α : Fin (r ⟨d - 1, by omega⟩),
        (T.cores ⟨d - 1, by omega⟩ α s
          ⟨0, by
            have hEq : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
            rw [hEq]
            exact NeZero.pos (r (Fin.last d))⟩) ^ 2 = 1)
    (i : (p : Fin d) → Fin (n p)) :
    T.eval i ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_eval_le_one_of_orthogonal_cores T hd hfirst hint hlast i)

/-- Trigonometric unit embedding `φ(x) = [cos(π x / 2), sin(π x / 2)]` mapping real scalars into
unit vectors of `ℝ²`. -/
noncomputable def unitEmbedding (i : Fin 2) (x : ℝ) : ℝ :=
  ![Real.cos (Real.pi / 2 * x), Real.sin (Real.pi / 2 * x)] i

/-- Definitional expansion of `unitEmbedding`. -/
theorem unitEmbedding_def (i : Fin 2) (x : ℝ) :
    unitEmbedding i x = ![Real.cos (Real.pi / 2 * x), Real.sin (Real.pi / 2 * x)] i := rfl

/-- First coordinate of `unitEmbedding`. -/
@[simp, grind =] theorem unitEmbedding_zero (x : ℝ) :
    unitEmbedding 0 x = Real.cos (Real.pi / 2 * x) := rfl

/-- Second coordinate of `unitEmbedding`. -/
@[simp, grind =] theorem unitEmbedding_one (x : ℝ) :
    unitEmbedding 1 x = Real.sin (Real.pi / 2 * x) := rfl

/-- The trigonometric unit embedding has unit Euclidean norm for every `x : ℝ`. -/
theorem sum_sq_unitEmbedding_eq_one (x : ℝ) :
    ∑ i : Fin 2, (unitEmbedding i x) ^ 2 = 1 := by
  rw [Fin.sum_univ_two, unitEmbedding_zero, unitEmbedding_one, Real.cos_sq_add_sin_sq]

end OrthogonalBoundedness

/-! ### 6. Exact unitary gauge freedom for left-canonical OBC tensor trains -/

section UnitaryGaugeFreedom

section OverRCLike

variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma prefixUnfoldingFactor_gaugeTransform [NeZero (r 0)] (T : TTDecomposition d n r 𝕜)
    (W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜) (h0 : W 0 = 1) (k : ℕ)
    (hk : k ≤ d) :
    prefixUnfoldingFactor (gaugeTransform T W) k hk = prefixUnfoldingFactor T k hk *
      (W ⟨k, Nat.lt_succ_of_le hk⟩ :
        Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) 𝕜) := by
  induction k with
  | zero =>
    have h0' : (W ⟨0, Nat.lt_succ_of_le hk⟩ :
        Matrix (Fin (r ⟨0, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨0, Nat.lt_succ_of_le hk⟩)) 𝕜) = 1 :=
      congrArg Subtype.val h0
    rw [h0', Matrix.mul_one]; ext u α; rw [prefixUnfoldingFactor_zero, prefixUnfoldingFactor_zero]
  | succ k ih =>
    have hkle : k ≤ d := Nat.le_of_succ_le hk
    ext u' α; obtain ⟨⟨u, s⟩, rfl⟩ := (prefixStepEquiv (n := n) k hk).symm.surjective u'
    have hstep (H : TTDecomposition d n r 𝕜) (β : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
        prefixUnfoldingFactor H (k + 1) hk ((prefixStepEquiv (n := n) k hk).symm (u, s)) β =
          (prefixUnfoldingFactor H k hkle * H.slice ⟨k, hk⟩ s) u β := by
      rw [prefixUnfoldingFactor_succ H, Matrix.mul_apply]; simp only [slice_apply]
    let Uk : Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hkle⟩))
        (Fin (r ⟨k, Nat.lt_succ_of_le hkle⟩)) 𝕜 := W ⟨k, Nat.lt_succ_of_le hkle⟩
    let Uk1 : Matrix (Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩))
        (Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) 𝕜 := W ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hmat : prefixUnfoldingFactor (gaugeTransform T W) k hkle *
        (gaugeTransform T W).slice ⟨k, hk⟩ s =
        (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s) * Uk1 := by
      rw [ih hkle, slice_gaugeTransform]
      change (prefixUnfoldingFactor T k hkle * Uk) * (Ukᴴ * T.slice ⟨k, hk⟩ s * Uk1) = _
      calc (prefixUnfoldingFactor T k hkle * Uk) * (Ukᴴ * T.slice ⟨k, hk⟩ s * Uk1)
          = prefixUnfoldingFactor T k hkle * (Uk * Ukᴴ) * T.slice ⟨k, hk⟩ s * Uk1 := by
            simp only [Matrix.mul_assoc]
        _ = (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s) * Uk1 := by
            rw [unitary_mul_conjTranspose (W ⟨k, Nat.lt_succ_of_le hkle⟩), Matrix.mul_one]
    rw [hstep (gaugeTransform T W) α, hmat, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [← hstep T β]

/-- **Isometric columns of prefix unfolding factors**: if `r 0 = 1` and every core `p` before cut
`k` (`p.1 < k`) satisfies `∑ s, (T.slice p s)ᴴ * T.slice p s = 1`, then
`(prefixUnfoldingFactor T k hk)ᴴ * prefixUnfoldingFactor T k hk = 1`. -/
theorem conjTranspose_prefixUnfoldingFactor_mul_self [NeZero (r 0)]
    (T : TTDecomposition d n r 𝕜) (hr0 : r 0 = 1) (k : ℕ) (hk : k ≤ d)
    (hcan : ∀ p : Fin d, p.1 < k → ∑ s : Fin (n p), (T.slice p s)ᴴ * T.slice p s = 1) :
    (prefixUnfoldingFactor T k hk)ᴴ * prefixUnfoldingFactor T k hk = 1 := by
  induction k with
  | zero =>
    have hr0' : r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := hr0
    ext α β
    obtain rfl : α = ⟨0, NeZero.pos (r 0)⟩ := Fin.ext (by have hlt := α.2; omega)
    obtain rfl : β = ⟨0, NeZero.pos (r 0)⟩ := Fin.ext (by have hlt := β.2; omega)
    let u₀ : PrefixIdx d n 0 := fun q ↦ absurd q.2 (Nat.not_lt_zero _)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single u₀
      (fun u _ hne ↦ absurd (funext fun q ↦ absurd q.2 (Nat.not_lt_zero _)) hne)
      (fun hnot ↦ absurd (Finset.mem_univ u₀) hnot)]
    simp only [Matrix.conjTranspose_apply, prefixUnfoldingFactor_zero, ↓reduceIte, star_one,
      mul_one]
  | succ k ih =>
    have hkle : k ≤ d := Nat.le_of_succ_le hk
    have hΦ : (prefixUnfoldingFactor T k hkle)ᴴ * prefixUnfoldingFactor T k hkle = 1 :=
      ih hkle fun p hp ↦ hcan p (Nat.lt_succ_of_lt hp)
    ext α β; rw [Matrix.mul_apply, ← (prefixStepEquiv (n := n) k hk).symm.sum_comp,
      Fintype.sum_prod_type_right]
    have hstep (u : PrefixIdx d n k) (s : Fin (n ⟨k, hk⟩))
        (γ : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
        prefixUnfoldingFactor T (k + 1) hk ((prefixStepEquiv (n := n) k hk).symm (u, s)) γ =
          (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s) u γ := by
      rw [prefixUnfoldingFactor_succ T, Matrix.mul_apply]; simp only [slice_apply]
    have hinner (s : Fin (n ⟨k, hk⟩)) :
        (∑ u : PrefixIdx d n k, (prefixUnfoldingFactor T (k + 1) hk)ᴴ α
            ((prefixStepEquiv (n := n) k hk).symm (u, s)) *
          prefixUnfoldingFactor T (k + 1) hk ((prefixStepEquiv (n := n) k hk).symm (u, s)) β) =
          ((T.slice ⟨k, hk⟩ s)ᴴ * T.slice ⟨k, hk⟩ s) α β := by
      have hprod : (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s)ᴴ *
          (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s) =
          (T.slice ⟨k, hk⟩ s)ᴴ * T.slice ⟨k, hk⟩ s := by
        calc (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s)ᴴ *
              (prefixUnfoldingFactor T k hkle * T.slice ⟨k, hk⟩ s)
            = (T.slice ⟨k, hk⟩ s)ᴴ * ((prefixUnfoldingFactor T k hkle)ᴴ *
                prefixUnfoldingFactor T k hkle) * T.slice ⟨k, hk⟩ s := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (T.slice ⟨k, hk⟩ s)ᴴ * T.slice ⟨k, hk⟩ s := by rw [hΦ, Matrix.mul_one]
      rw [← hprod, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by simp only [Matrix.conjTranspose_apply, hstep]
    simp_rw [hinner]; rw [← Matrix.sum_apply, hcan ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma mul_conjTranspose_mul_of_range_le {ι : Type*} [Fintype ι] {m : ℕ}
    {A B : Matrix ι (Fin m) 𝕜} (hA : Aᴴ * A = 1)
    (hle : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) : A * (Aᴴ * B) = B := by
  ext u j; obtain ⟨c, hc⟩ : B.mulVec (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
    hle ⟨Pi.single j 1, rfl⟩
  rw [Matrix.mulVecLin_apply] at hc
  have hcol : (A * (Aᴴ * B)).mulVec (Pi.single j 1) = B.mulVec (Pi.single j 1) := by
    calc (A * (Aᴴ * B)).mulVec (Pi.single j 1)
        = A.mulVec (Aᴴ.mulVec (B.mulVec (Pi.single j 1))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = A.mulVec ((Aᴴ * A).mulVec c) := by rw [← hc, ← Matrix.mulVec_mulVec]
      _ = B.mulVec (Pi.single j 1) := by rw [hA, Matrix.one_mulVec, hc]
  have heval (M : Matrix ι (Fin m) 𝕜) : M.mulVec (Pi.single j 1) u = M u j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa only [heval] using congr_fun hcol u

private lemma range_prefixUnfoldingFactor_eq_of_hasTTRank [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T : TTDecomposition d n r 𝕜} (hTT : HasTTRank r T.eval) (k : ℕ) (hkd : k < d) :
    LinearMap.range (prefixUnfoldingFactor T k hkd.le).mulVecLin =
      LinearMap.range (prefixUnfolding T.eval k).mulVecLin := by
  obtain ⟨_, _, hrank⟩ := (hasTTRank_def r T.eval).mp hTT
  have hle : LinearMap.range (prefixUnfolding T.eval k).mulVecLin ≤
      LinearMap.range (prefixUnfoldingFactor T k hkd.le).mulVecLin := by
    rw [prefixUnfolding_eval_eq_mul T k hkd.le, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h1 : Module.finrank 𝕜 (LinearMap.range (prefixUnfolding T.eval k).mulVecLin) =
      r ⟨k, Nat.lt_succ_of_le hkd.le⟩ := hrank ⟨k, Nat.lt_succ_of_le hkd.le⟩
  have h2 : Module.finrank 𝕜 (LinearMap.range (prefixUnfoldingFactor T k hkd.le).mulVecLin) ≤
      r ⟨k, Nat.lt_succ_of_le hkd.le⟩ := by
    simpa [Matrix.rank] using (prefixUnfoldingFactor T k hkd.le).rank_le_card_width
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (h2.trans_eq h1.symm))).symm

private lemma satisfiesCDE_of_prefixUnfoldingFactor_eq [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hd : 2 ≤ d) {f : ((q : Fin d) → Fin (n q)) → 𝕜} (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) 𝕜}
    {H : TTDecomposition d n r 𝕜} (hHeval : H.eval = f)
    (hHfac : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      prefixUnfoldingFactor H k hkd.le = Φ k hk0 hkd) : SatisfiesCDE hd f r hr0 hrd Φ H := by
  rw [satisfiesCDE_iff]
  refine ⟨fun x α ↦ ?_, fun k hk0 hk1 x α ↦ funext fun u ↦ ?_, fun x ↦ funext fun u ↦ ?_⟩
  · rw [← hHfac 1 Nat.zero_lt_one (by omega), prefixUnfoldingFactor_one H (by omega) x α]
  · rw [← hHfac k hk0 (by omega), ← hHfac (k + 1) (Nat.succ_pos k) hk1,
      prefixUnfoldingFactor_succ H k (by omega) u x α]
    simp [Matrix.mulVec, dotProduct]
  · rw [← hHeval, ← hHfac (d - 1) (by omega) (by omega),
      prefixUnfolding_eval_last H (by omega) u x]
    simp [Matrix.mulVec, dotProduct]

/-- **Exact unitary gauge freedom for left-isometric OBC tensor trains**: if `T` and `T'` evaluate
to the same tensor of exact TT rank `r` (`2 ≤ d`) and both satisfy
`∑ s, (slice p s)ᴴ * slice p s = 1` on every core `p` with `p.1 + 1 < d`, then there exists a
unitary gauge `W` with `W 0 = 1` and `W (Fin.last d) = 1` such that `T' = gaugeTransform T W`. -/
theorem exists_unitary_gauge_of_left_isometric_of_hasTTRank
    (hd : 2 ≤ d) [NeZero (r 0)] [NeZero (r (Fin.last d))] {T T' : TTDecomposition d n r 𝕜}
    (hTT : HasTTRank r T.eval) (heval : T'.eval = T.eval)
    (hcan : ∀ p : Fin d, p.1 + 1 < d → ∑ s : Fin (n p), (T.slice p s)ᴴ * T.slice p s = 1)
    (hcan' : ∀ p : Fin d, p.1 + 1 < d → ∑ s : Fin (n p), (T'.slice p s)ᴴ * T'.slice p s = 1) :
    ∃ W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜,
      W 0 = 1 ∧ W (Fin.last d) = 1 ∧ T' = gaugeTransform T W := by
  obtain ⟨hr0, hrd, _⟩ := (hasTTRank_def r T.eval).mp hTT
  have horth (k : ℕ) (hkd : k < d) :=
    conjTranspose_prefixUnfoldingFactor_mul_self T hr0 k hkd.le fun p hp ↦ hcan p (by omega)
  have horth' (k : ℕ) (hkd : k < d) :=
    conjTranspose_prefixUnfoldingFactor_mul_self T' hr0 k hkd.le fun p hp ↦ hcan' p (by omega)
  have hrange (k : ℕ) (hkd : k < d) := range_prefixUnfoldingFactor_eq_of_hasTTRank hTT k hkd
  have hrange' (k : ℕ) (hkd : k < d) :
      LinearMap.range (prefixUnfoldingFactor T' k hkd.le).mulVecLin =
        LinearMap.range (prefixUnfolding T.eval k).mulVecLin := by
    rw [← heval]; exact range_prefixUnfoldingFactor_eq_of_hasTTRank (heval.symm ▸ hTT) k hkd
  let W : (k : Fin (d + 1)) → Matrix.unitaryGroup (Fin (r k)) 𝕜 := fun k ↦
    if hk0 : k.1 = 0 then 1
    else if hkd : k.1 < d then
      ⟨(prefixUnfoldingFactor T k.1 hkd.le)ᴴ * prefixUnfoldingFactor T' k.1 hkd.le, by
        have hBA := mul_conjTranspose_mul_of_range_le (horth' k.1 hkd)
          ((hrange k.1 hkd).trans (hrange' k.1 hkd).symm).le
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        calc ((prefixUnfoldingFactor T k.1 hkd.le)ᴴ * prefixUnfoldingFactor T' k.1 hkd.le) *
              ((prefixUnfoldingFactor T' k.1 hkd.le)ᴴ * prefixUnfoldingFactor T k.1 hkd.le)
            = (prefixUnfoldingFactor T k.1 hkd.le)ᴴ * (prefixUnfoldingFactor T' k.1 hkd.le *
                ((prefixUnfoldingFactor T' k.1 hkd.le)ᴴ *
                  prefixUnfoldingFactor T k.1 hkd.le)) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hBA, horth k.1 hkd]⟩
    else 1
  have hW0 : W 0 = 1 := by simp only [W, Fin.val_zero, ↓reduceDIte]
  have hWd : W (Fin.last d) = 1 := by
    have hd0 : d ≠ 0 := by omega
    simp only [W, Fin.val_last, hd0, lt_irrefl, ↓reduceDIte]
  refine ⟨W, hW0, hWd, ?_⟩
  let Φ' (k : ℕ) (_ : 0 < k) (hkd : k < d) := prefixUnfoldingFactor T' k hkd.le
  have hGeval : (gaugeTransform T W).eval = T.eval := eval_gaugeTransform T W hW0 hWd
  have hGfac (k : ℕ) (hk0 : 0 < k) (hkd : k < d) :
      prefixUnfoldingFactor (gaugeTransform T W) k hkd.le = Φ' k hk0 hkd := by
    have hWk : (W ⟨k, Nat.lt_succ_of_le hkd.le⟩ : Matrix _ _ 𝕜) =
        (prefixUnfoldingFactor T k hkd.le)ᴴ * prefixUnfoldingFactor T' k hkd.le := by
      simp only [W, Nat.ne_of_gt hk0, hkd, ↓reduceDIte]
    rw [prefixUnfoldingFactor_gaugeTransform T W hW0 k hkd.le, hWk]
    exact mul_conjTranspose_mul_of_range_le (horth k hkd)
      ((hrange' k hkd).trans (hrange k hkd).symm).le
  obtain ⟨G₀, -, huniq⟩ :=
    existsUnique_satisfiesCDE_of_hasTTRank (hd := hd) hTT Φ' fun k _ hkd ↦ hrange' k hkd
  exact (huniq T' ⟨satisfiesCDE_of_prefixUnfoldingFactor_eq hd hr0 hrd heval fun _ _ _ ↦ rfl,
      heval⟩).trans (huniq (gaugeTransform T W)
      ⟨satisfiesCDE_of_prefixUnfoldingFactor_eq hd hr0 hrd hGeval hGfac, hGeval⟩).symm

end OverRCLike

private def witnessComplexSwapMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma witnessComplexSwapMat_mem_unitary :
    witnessComplexSwapMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessComplexSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

private def witnessComplexGauge :
    (k : Fin 4) → Matrix.unitaryGroup (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) k)) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ⟨witnessComplexSwapMat, witnessComplexSwapMat_mem_unitary⟩
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

private def witnessLeftIsoGHZ : TTDecomposition 3 ![2, 2, 2] ![1, 2, 2, 1] ℂ where
  cores
    | ⟨0, _⟩, _, s, α => if s.1 = α.1 then 1 else 0
    | ⟨1, _⟩, γ, s, α => if γ.1 = s.1 ∧ s.1 = α.1 then 1 else 0
    | ⟨2, _⟩, γ, s, _ => if γ.1 = s.1 then 1 else 0

private lemma witnessLeftIsoGHZ_left_iso (p : Fin 3) (hp : p.1 + 1 < 3) :
    ∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p),
      (witnessLeftIsoGHZ.slice p s)ᴴ * witnessLeftIsoGHZ.slice p s = 1 := by
  rcases (show p = 0 ∨ p = 1 from by
    rcases p with ⟨pv, hpv⟩; dsimp only at hp
    rcases (by omega : pv = 0 ∨ pv = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    with rfl | rfl
  · have hi2 (i j : Fin 2) :
        (∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
          (witnessLeftIsoGHZ.slice 0 s)ᴴ * witnessLeftIsoGHZ.slice 0 s)
          (Fin.cast rfl i) (Fin.cast rfl j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      rw [Matrix.sum_apply]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice_apply]
      change ∑ s : Fin 2, (∑ k : Fin 1, star (witnessLeftIsoGHZ.cores 0 k s i) *
        witnessLeftIsoGHZ.cores 0 k s j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, witnessLeftIsoGHZ]
    ext i j; exact hi2 i j
  · have hi2 (i j : Fin 2) :
        (∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) 1),
          (witnessLeftIsoGHZ.slice 1 s)ᴴ * witnessLeftIsoGHZ.slice 1 s)
          (Fin.cast rfl i) (Fin.cast rfl j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      rw [Matrix.sum_apply]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice_apply]
      change ∑ s : Fin 2, (∑ k : Fin 2, star (witnessLeftIsoGHZ.cores 1 k s i) *
        witnessLeftIsoGHZ.cores 1 k s j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, witnessLeftIsoGHZ]
    ext i j; exact hi2 i j

/-- **Non-degenerate witness for exact OBC unitary gauge freedom** (`d = 3`, `n = ![2, 2, 2]`,
`r = ![1, 2, 2, 1]` over `ℂ`): two distinct left-isometric TT decompositions `T, T'` (`T'.cores ≠
T.cores`) have exact TT rank `![1, 2, 2, 1]` and identical evaluations, related by a nontrivial
interior unitary gauge `W` with `W 0 = 1` and `W (Fin.last 3) = 1`. -/
theorem exists_unitary_gauge_left_isometric_witness_fin_three :
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
    have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
    ∃ T T' : TTDecomposition 3 ![2, 2, 2] ![1, 2, 2, 1] ℂ,
      T'.cores ≠ T.cores ∧ HasTTRank ![1, 2, 2, 1] T.eval ∧ T'.eval = T.eval ∧
      (∀ p : Fin 3, p.1 + 1 < 3 →
        ∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p), (T.slice p s)ᴴ * T.slice p s = 1) ∧
      (∀ p : Fin 3, p.1 + 1 < 3 →
        ∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p), (T'.slice p s)ᴴ * T'.slice p s = 1) ∧
      ∃ W : (k : Fin 4) → Matrix.unitaryGroup (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) k)) ℂ,
        W 0 = 1 ∧ W (Fin.last 3) = 1 ∧ T' = gaugeTransform T W := by
  intro _ _
  let T' := gaugeTransform witnessLeftIsoGHZ witnessComplexGauge
  have hne_cores : T'.cores ≠ witnessLeftIsoGHZ.cores := fun hEq ↦ by
    have h00 := congr_fun (congr_fun (congr_fun (congr_fun hEq 0)
      ⟨0, by decide⟩) ⟨0, by decide⟩) ⟨0, by decide⟩
    have hlhs : T'.cores 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
      rw [cores_gaugeTransform]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice_apply]
      change ∑ x : Fin 2, (∑ y : Fin 1,
        star ((witnessComplexGauge 0).1 y ⟨0, by decide⟩) *
          witnessLeftIsoGHZ.cores 0 y ⟨0, by decide⟩ x) *
        (witnessComplexGauge 1).1 x ⟨0, by decide⟩ = 0
      simp [Fin.sum_univ_two, witnessLeftIsoGHZ, witnessComplexGauge, witnessComplexSwapMat]
    rw [hlhs, show witnessLeftIsoGHZ.cores 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1
      by rfl] at h00
    norm_num at h00
  have hTne : witnessLeftIsoGHZ.eval ≠ 0 := fun h0 ↦ by
    have hval := congr_fun h0 (fun q ↦ ⟨0, by fin_cases q <;> decide⟩)
    rw [eval_def, prefixMat_succ, prefixMat_succ, prefixMat_succ, prefixMat_zero,
      Matrix.one_mul] at hval
    simp only [Matrix.mul_apply, slice_apply, Pi.zero_apply] at hval
    change ∑ x : Fin 2, (∑ y : Fin 2,
      witnessLeftIsoGHZ.cores 0 ⟨0, by decide⟩ ⟨0, by decide⟩ y *
        witnessLeftIsoGHZ.cores 1 y ⟨0, by decide⟩ x) *
      witnessLeftIsoGHZ.cores 2 x ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 at hval
    simp [Fin.sum_univ_two, witnessLeftIsoGHZ] at hval
  have hTT : HasTTRank ![1, 2, 2, 1] witnessLeftIsoGHZ.eval := by
    refine hasTTRank_eval_of_isUnit_contractions witnessLeftIsoGHZ rfl rfl hTne fun k hk0 hkd ↦ ?_
    rcases (show k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ from by
      rcases k with ⟨kv, hkv⟩; dsimp only at hk0 hkd
      rcases (by omega : kv = 1 ∨ kv = 2) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      with rfl | rfl
    · let I : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩) →
          (q : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) q) :=
        fun α q ↦ ⟨α.1, by have := α.2; fin_cases q <;> exact this⟩
      refine ⟨I, I, ?_, ?_⟩
      · have hmat : (Matrix.of fun α γ : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩) ↦
            witnessLeftIsoGHZ.prefixMat 1 (by decide) (I α) ⟨0, by decide⟩ γ) = 1 := by
          ext α γ; rw [Matrix.of_apply, prefixMat_succ, prefixMat_zero, Matrix.one_mul,
            slice_apply, Matrix.one_apply]
          rcases α with ⟨_ | _ | _, hα⟩ <;> rcases γ with ⟨_ | _ | _, hγ⟩ <;>
            try (exfalso; dsimp at hα hγ; omega)
          all_goals simp [witnessLeftIsoGHZ, I]
        rw [hmat, Matrix.det_one]; exact isUnit_one
      · have hmat : (Matrix.of fun γ β : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩) ↦
            witnessLeftIsoGHZ.suffixMat 1 (by decide) (I β) γ ⟨0, by decide⟩) = 1 := by
          ext γ β
          rw [Matrix.of_apply, witnessLeftIsoGHZ.suffixMat_eq_slice_mul 1 (by decide),
            witnessLeftIsoGHZ.suffixMat_eq_slice_mul 2 (by decide),
            witnessLeftIsoGHZ.suffixMat_last, Matrix.mul_one, Matrix.mul_apply, Matrix.one_apply]
          simp only [slice_apply]
          change ∑ x : Fin 2, witnessLeftIsoGHZ.cores 1 γ (I β 1) x *
            witnessLeftIsoGHZ.cores 2 x (I β 2) ⟨0, by decide⟩ = if γ = β then 1 else 0
          rcases γ with ⟨_ | _ | _, hγ⟩ <;> rcases β with ⟨_ | _ | _, hβ⟩ <;>
            try (exfalso; dsimp at hγ hβ; omega)
          · simp [witnessLeftIsoGHZ, I]
          · simp [witnessLeftIsoGHZ, I]
          · simp [witnessLeftIsoGHZ, I]
          · simp [Fin.sum_univ_two, witnessLeftIsoGHZ, I]
        rw [hmat, Matrix.det_one]; exact isUnit_one
    · let I : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨2, by decide⟩) →
          (q : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) q) :=
        fun α q ↦ ⟨α.1, by have := α.2; fin_cases q <;> exact this⟩
      refine ⟨I, I, ?_, ?_⟩
      · have hmat : (Matrix.of fun α γ : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨2, by decide⟩) ↦
            witnessLeftIsoGHZ.prefixMat 2 (by decide) (I α) ⟨0, by decide⟩ γ) = 1 := by
          ext α γ; rw [Matrix.of_apply, prefixMat_succ, prefixMat_succ, prefixMat_zero,
            Matrix.one_mul, Matrix.mul_apply, Matrix.one_apply]; simp only [slice_apply]
          change ∑ x : Fin 2, witnessLeftIsoGHZ.cores 0 ⟨0, by decide⟩ (I α 0) x *
            witnessLeftIsoGHZ.cores 1 x (I α 1) γ = if α = γ then 1 else 0
          rcases α with ⟨_ | _ | _, hα⟩ <;> rcases γ with ⟨_ | _ | _, hγ⟩ <;>
            try (exfalso; dsimp at hα hγ; omega)
          · simp [witnessLeftIsoGHZ, I]
          · simp [witnessLeftIsoGHZ, I]
          · simp [witnessLeftIsoGHZ, I]
          · simp [Fin.sum_univ_two, witnessLeftIsoGHZ, I]
        rw [hmat, Matrix.det_one]; exact isUnit_one
      · have hmat : (Matrix.of fun γ β : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨2, by decide⟩) ↦
            witnessLeftIsoGHZ.suffixMat 2 (by decide) (I β) γ ⟨0, by decide⟩) = 1 := by
          ext γ β; rw [Matrix.of_apply, witnessLeftIsoGHZ.suffixMat_eq_slice_mul 2 (by decide),
            witnessLeftIsoGHZ.suffixMat_last, Matrix.mul_one, slice_apply, Matrix.one_apply]
          rcases γ with ⟨_ | _ | _, hγ⟩ <;> rcases β with ⟨_ | _ | _, hβ⟩ <;>
            try (exfalso; dsimp at hγ hβ; omega)
          all_goals simp [witnessLeftIsoGHZ, I]
        rw [hmat, Matrix.det_one]; exact isUnit_one
  have heval : T'.eval = witnessLeftIsoGHZ.eval :=
    eval_gaugeTransform witnessLeftIsoGHZ witnessComplexGauge rfl rfl
  have hcan' (p : Fin 3) (hp : p.1 + 1 < 3) :
      ∑ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p), (T'.slice p s)ᴴ * T'.slice p s = 1 := by
    let U := (witnessComplexGauge ⟨p.1, Nat.lt_succ_of_le p.2.le⟩).1
    let V := (witnessComplexGauge ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩).1
    have hterm (s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p)) : (T'.slice p s)ᴴ * T'.slice p s =
        Vᴴ * ((witnessLeftIsoGHZ.slice p s)ᴴ * witnessLeftIsoGHZ.slice p s) * V := by
      dsimp only [T']; rw [slice_gaugeTransform]
      change (Uᴴ * witnessLeftIsoGHZ.slice p s * V)ᴴ * (Uᴴ * witnessLeftIsoGHZ.slice p s * V) = _
      calc (Uᴴ * witnessLeftIsoGHZ.slice p s * V)ᴴ * (Uᴴ * witnessLeftIsoGHZ.slice p s * V)
          = Vᴴ * (witnessLeftIsoGHZ.slice p s)ᴴ * (U * Uᴴ) * witnessLeftIsoGHZ.slice p s * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Vᴴ * ((witnessLeftIsoGHZ.slice p s)ᴴ * witnessLeftIsoGHZ.slice p s) * V := by
            rw [unitary_mul_conjTranspose _, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Matrix.sum_mul, ← Matrix.mul_sum,
      witnessLeftIsoGHZ_left_iso p hp, Matrix.mul_one, conjTranspose_mul_unitary _]
  exact ⟨witnessLeftIsoGHZ, T', hne_cores, hTT, heval, witnessLeftIsoGHZ_left_iso, hcan',
    exists_unitary_gauge_of_left_isometric_of_hasTTRank (by decide : 2 ≤ 3) hTT heval
      witnessLeftIsoGHZ_left_iso hcan'⟩

end UnitaryGaugeFreedom

/-! ### 7. Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private def witnessSwapMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma witnessSwapMat_mem_orth : witnessSwapMat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

private def witnessGauge :
    (k : Fin 4) → Matrix.orthogonalGroup (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) k)) ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ⟨witnessSwapMat, witnessSwapMat_mem_orth⟩
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

private def witnessPrivateTT : TTDecomposition 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ where
  cores
    | ⟨0, _⟩, _, s, β => if s.1 = β.1 then 1 else 0
    | ⟨1, _⟩, α, s, β =>
        if s.1 = 0 then (if α.1 = β.1 then 1 else 0) else (if α.1 = β.1 then 0 else 1)
    | ⟨2, _⟩, α, s, _ =>
        if s.1 = 0 then (if α.1 = 0 then 1 else 0) else (if α.1 = 0 then -1 else 0)

/-- **Non-vacuity and separation witness for Private-TT obfuscation**: there exist a nontrivial
rank-2 real TT decomposition `T` on 3 binary modes (`n = ![2, 2, 2]`, `r = ![1, 2, 2, 1]`) and
an orthogonal gauge `W` with `W 0 = 1`, `W (Fin.last 3) = 1` such that
`(orthGaugeTransform T W).cores ≠ T.cores`, `(orthGaugeTransform T W).eval = T.eval`, and every
slice Frobenius norm is preserved. -/
theorem exists_privateTT_obfuscation_witness :
    ∃ (T : TTDecomposition 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ)
      (W : (k : Fin 4) → Matrix.orthogonalGroup (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) k)) ℝ),
      W 0 = 1 ∧ W (Fin.last 3) = 1 ∧ (orthGaugeTransform T W).cores ≠ T.cores ∧
      (@TTDecomposition.eval 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ _ ⟨by decide⟩ ⟨by decide⟩
        (orthGaugeTransform T W)) =
        @TTDecomposition.eval 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ _ ⟨by decide⟩ ⟨by decide⟩ T ∧
      ∀ (p : Fin 3) (s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p)),
        ‖(orthGaugeTransform T W).slice p s‖ = ‖T.slice p s‖ := by
  have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
  have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
  refine ⟨witnessPrivateTT, witnessGauge, rfl, rfl, fun hEq ↦ ?_,
    @eval_orthGaugeTransform 3 ![2, 2, 2] ![1, 2, 2, 1]
      ⟨by decide⟩ ⟨by decide⟩ witnessPrivateTT witnessGauge rfl rfl,
    fun p s ↦ frobeniusNorm_slice_gaugeTransform witnessPrivateTT witnessGauge p s⟩
  let z1 : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) (0 : Fin 3).castSucc) := ⟨0, by decide⟩
  let z2 : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0) := ⟨0, by decide⟩
  let z3 : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) (0 : Fin 3).succ) := ⟨0, by decide⟩
  have h00 := congr_fun (congr_fun (congr_fun (congr_fun hEq 0) z1) z2) z3
  have hlhs : (orthGaugeTransform witnessPrivateTT witnessGauge).cores 0 z1 z2 z3 = 0 := by
    rw [orthGaugeTransform_def, cores_gaugeTransform]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice_apply]
    change ∑ x : Fin 2, (∑ y : Fin 1,
      star ((witnessGauge 0).1 y z1) * witnessPrivateTT.cores 0 y z2 x) *
      (witnessGauge 1).1 x z3 = 0
    simp [Fin.sum_univ_two, witnessPrivateTT, witnessGauge, witnessSwapMat, z1, z2, z3]
  rw [hlhs, show witnessPrivateTT.cores 0 z1 z2 z3 = 1 by simp [witnessPrivateTT, z1, z2, z3]]
    at h00
  norm_num at h00

/-- **Sharpness witness for orthogonal-core TT boundedness**: there exists a rank-2 real TT
decomposition on 3 binary modes satisfying all hypotheses of
`abs_eval_le_one_of_orthogonal_cores` that attains both endpoints `+1` and `-1`. -/
theorem exists_orthogonal_cores_eval_one_and_neg_one :
    ∃ (T : TTDecomposition 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ),
      (∀ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) ⟨0, by omega⟩),
        ∑ α : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by omega⟩),
          (T.cores ⟨0, by omega⟩ ⟨0, by decide⟩ s α) ^ 2 = 1) ∧
      (∀ (p : Fin 3), 0 < p.1 → p.1 + 1 < 3 → ∀ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) p),
        T.slice p s * (T.slice p s)ᵀ = 1) ∧
      (∀ s : Fin ((![2, 2, 2] : Fin 3 → ℕ) ⟨2, by omega⟩),
        ∑ α : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨2, by omega⟩),
          (T.cores ⟨2, by omega⟩ α s ⟨0, by decide⟩) ^ 2 = 1) ∧
      (∃ i, @TTDecomposition.eval 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ _ ⟨by decide⟩ ⟨by decide⟩ T i =
        1) ∧
      (∃ j, @TTDecomposition.eval 3 ![2, 2, 2] ![1, 2, 2, 1] ℝ _ ⟨by decide⟩ ⟨by decide⟩ T j =
        -1) := by
  have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
  have : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
  refine ⟨witnessPrivateTT, fun s ↦ ?_, fun p hp0 hp1 s ↦ ?_, fun s ↦ ?_, ?_, ?_⟩
  · change ∑ α : Fin 2, (witnessPrivateTT.cores 0 ⟨0, by decide⟩ s α) ^ 2 = 1
    rw [Fin.sum_univ_two]; fin_cases s <;> simp [witnessPrivateTT]
  · obtain rfl : p = 1 := Fin.ext (by omega)
    have hi2 (i j : Fin 2) : (witnessPrivateTT.slice 1 s * (witnessPrivateTT.slice 1 s)ᵀ)
        (Fin.cast rfl i) (Fin.cast rfl j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, slice_apply]
      change ∑ k : Fin 2, witnessPrivateTT.cores 1 i s k * witnessPrivateTT.cores 1 j s k =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      rw [Fin.sum_univ_two]; fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [witnessPrivateTT]
    ext i j; exact hi2 i j
  · change ∑ α : Fin 2, (witnessPrivateTT.cores 2 α s ⟨0, by decide⟩) ^ 2 = 1
    rw [Fin.sum_univ_two]; fin_cases s <;> simp [witnessPrivateTT]
  · let i0 : (p : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) p) :=
      fun p ↦ ⟨0, by fin_cases p <;> decide⟩
    refine ⟨i0, ?_⟩
    rw [eval_def, prefixMat_succ, prefixMat_succ, prefixMat_succ, prefixMat_zero, Matrix.one_mul]
    simp only [Matrix.mul_apply, slice_apply]
    change ∑ x : Fin 2, (∑ y : Fin 2, witnessPrivateTT.cores 0 ⟨0, by decide⟩ (i0 0) y *
      witnessPrivateTT.cores 1 y (i0 1) x) * witnessPrivateTT.cores 2 x (i0 2) ⟨0, by decide⟩ = 1
    simp [Fin.sum_univ_two, witnessPrivateTT, i0]
  · let j0 : (p : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) p) := fun p ↦
      if p.1 = 2 then ⟨1, by fin_cases p <;> decide⟩ else ⟨0, by fin_cases p <;> decide⟩
    refine ⟨j0, ?_⟩
    rw [eval_def, prefixMat_succ, prefixMat_succ, prefixMat_succ, prefixMat_zero, Matrix.one_mul]
    simp only [Matrix.mul_apply, slice_apply]
    change ∑ x : Fin 2, (∑ y : Fin 2, witnessPrivateTT.cores 0 ⟨0, by decide⟩ (j0 0) y *
      witnessPrivateTT.cores 1 y (j0 1) x) * witnessPrivateTT.cores 2 x (j0 2) ⟨0, by decide⟩ = -1
    simp [Fin.sum_univ_two, witnessPrivateTT, j0]

end Witnesses

/-! ### 8. Measure-theoretic differential privacy logarithmic-ratio and KL properties -/

section DifferentialPrivacy

section MeasureLogRatio

variable {Z Y : Type*} [MeasurableSpace Y] {m : ℕ} {A : (Fin m → Z) → Measure Y} {ε : ℝ}

/-- **Pointwise logarithmic probability-ratio bound for pure `ε`-differential privacy**: if `A` is
`(ε, 0)`-differentially private, `D, D'` are adjacent datasets, and `S` is a measurable outcome set
with `(A D).real S > 0` and `(A D').real S > 0`, then
`Real.log ((A D).real S / (A D').real S) ≤ ε`. -/
theorem log_div_measureReal_le_of_isDifferentiallyPrivate
    (h : IsDifferentiallyPrivate A ε 0) {D D' : Fin m → Z} (hAdj : AdjacentDatasets D D')
    {S : Set Y} (hS : MeasurableSet S) (hpos : 0 < (A D).real S) (hpos' : 0 < (A D').real S) :
    Real.log ((A D).real S / (A D').real S) ≤ ε := by
  have hle : (A D).real S ≤ Real.exp ε * (A D').real S := by
    simpa using (((isDifferentiallyPrivate_iff A ε 0).mp h D D' hAdj).approxIndistinguishableReal
      hS).le_exp_mul_add_left
  exact (Real.log_le_iff_le_exp (div_pos hpos hpos')).mpr ((div_le_iff₀ hpos').mpr hle)

private lemma approxIndistinguishableReal_zero_of_log_div_le
    (hpos : ∀ D (S : Set Y), MeasurableSet S → S.Nonempty → 0 < (A D).real S) {D D' : Fin m → Z}
    (hDD' : ∀ S : Set Y, MeasurableSet S → S.Nonempty → Real.log ((A D).real S / (A D').real S) ≤ ε)
    (hD'D : ∀ S : Set Y, MeasurableSet S → S.Nonempty → Real.log ((A D').real S / (A D).real S) ≤ ε)
    {S : Set Y} (hS : MeasurableSet S) :
    ApproxIndistinguishableReal ε 0 ((A D).real S) ((A D').real S) := by
  rw [approxIndistinguishableReal_iff]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h1 := hpos D S hS hne; have h2 := hpos D' S hS hne
    have hle1 := (div_le_iff₀ h2).mp ((Real.log_le_iff_le_exp (div_pos h1 h2)).mp (hDD' S hS hne))
    have hle2 := (div_le_iff₀ h1).mp ((Real.log_le_iff_le_exp (div_pos h2 h1)).mp (hD'D S hS hne))
    exact ⟨by simpa using hle1, by simpa using hle2⟩

/-- **Logarithmic-ratio equivalence for pure `ε`-differential privacy**: for a finite-measure
mechanism `A` positive on every nonempty measurable set, `IsDifferentiallyPrivate A ε 0` holds iff
`Real.log ((A D).real S / (A D').real S) ≤ ε` for all adjacent datasets `D, D'` and nonempty
measurable sets `S`. -/
theorem isDifferentiallyPrivate_zero_iff_log_div_measureReal_le
    (hfin : ∀ D, IsFiniteMeasure (A D))
    (hpos : ∀ D (S : Set Y), MeasurableSet S → S.Nonempty → 0 < (A D).real S) :
    IsDifferentiallyPrivate A ε 0 ↔
      ∀ D D', AdjacentDatasets D D' → ∀ S : Set Y, MeasurableSet S → S.Nonempty →
        Real.log ((A D).real S / (A D').real S) ≤ ε := by
  refine ⟨fun h D D' hAdj S hS hne ↦ log_div_measureReal_le_of_isDifferentiallyPrivate h hAdj hS
    (hpos D S hS hne) (hpos D' S hS hne), fun hlog ↦ ?_⟩
  rw [isDifferentiallyPrivate_iff]; intro D D' hAdj
  have : IsFiniteMeasure (A D) := hfin D; have : IsFiniteMeasure (A D') := hfin D'
  rw [isApproxIndistinguishable_iff_forall]; intro S hS
  exact approxIndistinguishableReal_zero_of_log_div_le hpos
    (hlog D D' hAdj) (hlog D' D hAdj.symm) hS

/-- **Single-element Hamming-distance equivalence for pure `ε`-differential privacy**: for `0 ≤ ε`
and a finite-measure mechanism `A` positive on every nonempty measurable set,
`IsDifferentiallyPrivate A ε 0` holds iff `Real.log ((A D).real S / (A D').real S) ≤ ε` whenever
`HammingDistOne D D'` and `S.Nonempty`. -/
theorem isDifferentiallyPrivate_zero_iff_hammingDistOne_log_div_measureReal_le
    (hfin : ∀ D, IsFiniteMeasure (A D))
    (hpos : ∀ D (S : Set Y), MeasurableSet S → S.Nonempty → 0 < (A D).real S) (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate A ε 0 ↔
      ∀ D D', HammingDistOne D D' → ∀ S : Set Y, MeasurableSet S → S.Nonempty →
        Real.log ((A D).real S / (A D').real S) ≤ ε := by
  refine ⟨fun h D D' hHam S hS hne ↦ log_div_measureReal_le_of_isDifferentiallyPrivate h
    hHam.adjacentDatasets hS (hpos D S hS hne) (hpos D' S hS hne), fun hlog ↦ ?_⟩
  rw [isDifferentiallyPrivate_iff]; intro D D' hAdj
  rcases hAdj.eq_or_hammingDistOne with rfl | hHam
  · have : IsFiniteMeasure (A D) := hfin D; exact isApproxIndistinguishable_refl (A D) hε le_rfl
  · have : IsFiniteMeasure (A D) := hfin D; have : IsFiniteMeasure (A D') := hfin D'
    rw [isApproxIndistinguishable_iff_forall]; intro S hS
    exact approxIndistinguishableReal_zero_of_log_div_le hpos
      (hlog D D' hHam) (hlog D' D hHam.symm) hS

/-- **Kullback–Leibler divergence bound from pure `ε`-differential privacy**: if `A` is
`(ε, 0)`-differentially private and outputs probability measures on adjacent datasets `D, D'`, then
`klDiv (A D) (A D') ≤ ENNReal.ofReal ε`. -/
theorem klDiv_le_of_isDifferentiallyPrivate_zero (h : IsDifferentiallyPrivate A ε 0)
    {D D' : Fin m → Z} (hAdj : AdjacentDatasets D D')
    [IsProbabilityMeasure (A D)] [IsProbabilityMeasure (A D')] :
    klDiv (A D) (A D') ≤ ENNReal.ofReal ε :=
  ((isDifferentiallyPrivate_iff A ε 0).mp h D D' hAdj).klDiv_le

end MeasureLogRatio

private noncomputable def witnessRandomizedResponse (D : Fin 2 → Bool) : Measure Bool :=
  ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (D 0) +
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (Bool.not (D 0))

private lemma measureReal_witnessRandomizedResponse (D : Fin 2 → Bool) {S : Set Bool}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (witnessRandomizedResponse D).real S =
      (if D 0 ∈ S then (3 / 4 : ℝ) else 0) +
        (if Bool.not (D 0) ∈ S then (1 / 4 : ℝ) else 0) := by
  rw [witnessRandomizedResponse, measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' (D 0) hS, Measure.dirac_apply' (Bool.not (D 0)) hS, smul_eq_mul,
    smul_eq_mul]
  by_cases h0 : D 0 ∈ S <;> by_cases h1 : Bool.not (D 0) ∈ S <;>
    simp [h0, h1, ENNReal.toReal_add] <;> norm_num

/-- **Intended-domain non-vacuity witness for measure-theoretic `ε`-differential privacy**: a
randomized-response mechanism `A : (Fin 2 → Bool) → Measure Bool` whose outputs are probability
measures positive on every nonempty measurable set, satisfying `(Real.log 3, 0)`-differential
privacy while failing `(0, 0)`-differential privacy. -/
theorem exists_diffPrivate_measure_log_ratio_witness :
    ∃ A : (Fin 2 → Bool) → Measure Bool,
      (∀ D, IsProbabilityMeasure (A D)) ∧
      (∀ D (S : Set Bool), MeasurableSet S → S.Nonempty → 0 < (A D).real S) ∧
      IsDifferentiallyPrivate A (Real.log 3) 0 ∧ ¬ IsDifferentiallyPrivate A 0 0 := by
  classical
  have hprob (D : Fin 2 → Bool) : IsProbabilityMeasure (witnessRandomizedResponse D) := by
    refine ⟨?_⟩
    simp only [witnessRandomizedResponse, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hpos (D : Fin 2 → Bool) (S : Set Bool) (hS : MeasurableSet S) (hne : S.Nonempty) :
      0 < (witnessRandomizedResponse D).real S := by
    obtain ⟨y, hy⟩ := hne
    rw [measureReal_witnessRandomizedResponse D hS]
    have hcases : D 0 = y ∨ Bool.not (D 0) = y := by cases y <;> cases D 0 <;> decide
    rcases hcases with h0 | h1
    · rw [h0]; by_cases h1' : Bool.not y ∈ S <;> simp only [hy, h1', ↓reduceIte] <;> norm_num
    · rw [h1]; by_cases h0' : D 0 ∈ S <;> simp only [h0', hy, ↓reduceIte] <;> norm_num
  have hDP : IsDifferentiallyPrivate witnessRandomizedResponse (Real.log 3) 0 := by
    rw [isDifferentiallyPrivate_iff]; intro D D' _
    have : IsProbabilityMeasure (witnessRandomizedResponse D) := hprob D
    have : IsProbabilityMeasure (witnessRandomizedResponse D') := hprob D'
    rw [isApproxIndistinguishable_iff_forall]; intro S hS
    rw [approxIndistinguishableReal_iff, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      measureReal_witnessRandomizedResponse D hS, measureReal_witnessRandomizedResponse D' hS]
    cases D 0 <;> cases D' 0 <;> by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;>
      simp only [Bool.not_false, Bool.not_true, ht, hf, ↓reduceIte] <;> norm_num
  have hnot0 : ¬ IsDifferentiallyPrivate witnessRandomizedResponse 0 0 := by
    intro h0
    let D : Fin 2 → Bool := fun _ ↦ true
    let D' : Fin 2 → Bool := Function.update D 0 false
    have hInd := ((isDifferentiallyPrivate_iff _ 0 0).mp h0 D D'
      (adjacentDatasets_update D 0 false)).approxIndistinguishableReal
      (MeasurableSet.singleton true)
    rw [approxIndistinguishableReal_zero_zero_iff,
      measureReal_witnessRandomizedResponse D (MeasurableSet.singleton true),
      measureReal_witnessRandomizedResponse D' (MeasurableSet.singleton true)] at hInd
    have hD0 : D 0 = true := rfl; have hD'0 : D' 0 = false := by simp [D']
    simp only [hD0, hD'0, Bool.not_true, Bool.not_false, Set.mem_singleton_iff,
      Bool.false_eq_true, ↓reduceIte] at hInd
    norm_num at hInd
  exact ⟨witnessRandomizedResponse, hprob, hpos, hDP, hnot0⟩

end DifferentialPrivacy

end Papers.arxiv_2501_06300
