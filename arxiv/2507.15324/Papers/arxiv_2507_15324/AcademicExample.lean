module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_15324.Reading
public import Papers.arxiv_2507_15324.Writing
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section VII-A: Academic Memristive Neural Network Example

This module formalizes Section VII-A (`Application1.tex`) of Heidema, van Waarde, and Besselink
(`arXiv:2507.15324v1`), instantiating the inference, non-invasive reading, and iterative writing
results on the concrete `(2, 3, 2)` hyperbolic-tangent memristive neural network with arctangent
memductance `W(φ) = 2 + arctan(φ)`.

## Main declarations

- `Papers.arxiv_2507_15324.academicWidths`,
  `Papers.arxiv_2507_15324.isActivationFunction_tanh`,
  `Papers.arxiv_2507_15324.academicCharge`,
  `Papers.arxiv_2507_15324.academicMemductance`,
  `Papers.arxiv_2507_15324.isFluxControlledMemristor_academicCharge`,
  `Papers.arxiv_2507_15324.isBoundedMonotoneMemductance_academicMemductance`: academic network
  architecture, `tanh` activation hypothesis, and arctangent memristor constitutive laws.
- `Papers.arxiv_2507_15324.academicWeightMatrix`,
  `Papers.arxiv_2507_15324.academicWeightMatrix_mem_realizable`,
  `Papers.arxiv_2507_15324.academic_initial_memductance_eq`,
  `Papers.arxiv_2507_15324.inv_step_bound_le_of_fin`,
  `Papers.arxiv_2507_15324.inf_inv_step_bound_eq`,
  `Papers.arxiv_2507_15324.academicAlpha`,
  `Papers.arxiv_2507_15324.academic_step_bound`: desired weight matrices, realizability in
  `(2 - π / 2, 2 + π / 2)`, initial zero-flux memductance matrices, and uniform writing step-size
  bounds.
- `Papers.arxiv_2507_15324.academicPathLayer2`,
  `Papers.arxiv_2507_15324.academicPathLayer1`,
  `Papers.arxiv_2507_15324.academic_single_paths_writing`,
  `Papers.arxiv_2507_15324.academic_reading_readout_witness`,
  `Papers.arxiv_2507_15324.academic_postWriting_inference`,
  `Papers.arxiv_2507_15324.academic_annEval_negOne_one`,
  `Papers.arxiv_2507_15324.academic_postWriting_inference_negOne_one`,
  `Papers.arxiv_2507_15324.academic_network_end_to_end`: single-path writing convergence,
  first-layer and hidden-layer midpoint reading readout witnesses, post-writing non-invasive
  inference at `τ = 5` and `u_hat = ![-1, 1]`, and end-to-end instantiation of inference,
  reading, and writing.

## Source correspondence

- `Applications/Application1.tex` (`\label{sec:application 1}`, lines 1--173): Section
  VII-A academic `(2, 3, 2)` example.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix NNReal

/-! ### Section VII-A: Academic Example Architecture, Activation, and Memristor Model -/

section AcademicExample

/-- Layer widths `(n_0, n_1, n_2) = (2, 3, 2)` of the `L = 2` academic example ANN. -/
@[expose]
def academicWidths : Fin 3 → ℕ := ![2, 3, 2]

theorem academicWidths_def : academicWidths = ![2, 3, 2] := by rfl

@[simp] theorem academicWidths_zero : academicWidths 0 = 2 := by rfl
@[simp] theorem academicWidths_one : academicWidths 1 = 3 := by rfl
@[simp] theorem academicWidths_two : academicWidths 2 = 2 := by rfl

/-- Every layer width of `academicWidths` is strictly positive. -/
theorem academicWidths_pos : ∀ κ : Fin 3, 0 < academicWidths κ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => Nat.zero_lt_succ _
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The `(2, 3, 2)` academic network has `2 * 3 + 3 * 2 = 12` total memristors. -/
theorem totalMemristorCount_academicWidths : totalMemristorCount academicWidths = 12 := by
  rw [totalMemristorCount_def, Fin.sum_univ_two]
  rfl

/-- Hyperbolic tangent `Real.tanh` satisfies `IsActivationFunction Real.tanh 1` (`C¹`, odd,
strictly increasing, and `1`-Lipschitz continuous since `0 < 1 / cosh(x)^2 ≤ 1`). -/
theorem isActivationFunction_tanh : IsActivationFunction Real.tanh 1 := by
  have hdiff : Differentiable ℝ Real.tanh := Real.contDiff_tanh.differentiable one_ne_zero
  have hlip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, Real.deriv_tanh]
    have hcosh : 1 ≤ Real.cosh x ^ 2 := by
      nlinarith [Real.one_le_cosh x]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hcosh (by positivity)
  refine isActivationFunction_iff.mpr ⟨Real.contDiff_tanh, fun x ↦ Real.tanh_neg x,
    Real.tanh_strictMono, zero_lt_one, fun x y ↦ ?_⟩
  have hd := hlip.dist_le_mul x y
  simpa [Real.dist_eq] using hd

/-- Flux-charge constitutive curve `g(φ) = 2φ - (1/2) log(φ^2 + 1) + φ arctan(φ)` of the academic
example memristors (`Application1.tex`, line 88). -/
noncomputable def academicCharge (φ : ℝ) : ℝ :=
  2 * φ - (1 / 2 : ℝ) * Real.log (φ ^ 2 + 1) + φ * Real.arctan φ

theorem academicCharge_def (φ : ℝ) :
    academicCharge φ = 2 * φ - (1 / 2 : ℝ) * Real.log (φ ^ 2 + 1) + φ * Real.arctan φ := by rfl

/-- Memductance curve `W(φ) = 2 + arctan(φ)` (`\eqref{eqn: application - W funct}`). -/
noncomputable def academicMemductance (φ : ℝ) : ℝ :=
  2 + Real.arctan φ

theorem academicMemductance_def (φ : ℝ) :
    academicMemductance φ = 2 + Real.arctan φ := by rfl

@[simp]
theorem academicMemductance_zero : academicMemductance 0 = 2 := by
  simp [academicMemductance]

/-- Lower memductance bound `W_min = 2 - π / 2` of `academicMemductance`. -/
noncomputable def academicWMin : ℝ :=
  2 - Real.pi / 2

theorem academicWMin_def : academicWMin = 2 - Real.pi / 2 := by rfl

/-- Upper memductance bound `W_max = 2 + π / 2` of `academicMemductance`. -/
noncomputable def academicWMax : ℝ :=
  2 + Real.pi / 2

theorem academicWMax_def : academicWMax = 2 + Real.pi / 2 := by rfl

/-- Strict positivity `0 < 2 - π / 2` of `academicWMin`. -/
theorem academicWMin_pos : 0 < academicWMin := by
  rw [academicWMin_def]
  linarith [Real.pi_lt_four]

/-- Strict ordering `academicWMin < academicWMax`. -/
theorem academicWMin_lt_academicWMax : academicWMin < academicWMax := by
  rw [academicWMin_def, academicWMax_def]
  linarith [Real.pi_pos]

/-- Exact derivative `dg(φ)/dφ = 2 + arctan(φ)` (`\eqref{eqn: application - W funct}`). -/
theorem hasDerivAt_academicCharge (φ : ℝ) :
    HasDerivAt academicCharge (academicMemductance φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) φ := (hasDerivAt_id φ).const_mul 2
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * φ ^ (2 - 1) * 1 + 0) φ :=
    ((hasDerivAt_id φ).pow 2).add (hasDerivAt_const φ 1)
  have hpos : φ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (x ^ 2 + 1))
      ((1 / 2 : ℝ) * ((2 * φ ^ (2 - 1) * 1 + 0) / (φ ^ 2 + 1))) φ :=
    (hsq.log hpos).const_mul (1 / 2 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ x * Real.arctan x)
      (1 * Real.arctan φ + φ * (1 / (1 + φ ^ 2))) φ :=
    (hasDerivAt_id φ).mul (Real.hasDerivAt_arctan φ)
  have htot := (h1.sub h2).add h3
  refine htot.congr_deriv ?_
  rw [academicMemductance_def]
  have hpos' : 1 + φ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Pointwise identity `memductance academicCharge = academicMemductance`. -/
theorem memductance_academicCharge : memductance academicCharge = academicMemductance := by
  funext φ
  rw [memductance_eq_deriv, (hasDerivAt_academicCharge φ).deriv]

/-- `academicCharge` defines a valid `C¹` flux-controlled memristor with strictly positive
memductance everywhere. -/
theorem isFluxControlledMemristor_academicCharge : IsFluxControlledMemristor academicCharge := by
  refine isFluxControlledMemristor_iff.mpr ⟨?_, fun φ ↦ ?_⟩
  · have hcont_sq : ContDiff ℝ 1 (fun φ : ℝ ↦ φ ^ 2 + 1) :=
      (contDiff_id.pow 2).add contDiff_const
    have hlog : ContDiff ℝ 1 (fun φ : ℝ ↦ Real.log (φ ^ 2 + 1)) :=
      hcont_sq.log fun φ ↦ by positivity
    exact ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul hlog)).add
      (contDiff_id.mul Real.contDiff_arctan)
  · rw [(hasDerivAt_academicCharge φ).deriv, academicMemductance_def]
    linarith [Real.neg_pi_div_two_lt_arctan φ, Real.pi_lt_four]

/-- Every value `academicMemductance φ` lies strictly inside `(academicWMin, academicWMax)`. -/
theorem academicMemductance_mem_Ioo (φ : ℝ) :
    academicMemductance φ ∈ Ioo academicWMin academicWMax := by
  rw [mem_Ioo, academicMemductance_def, academicWMin_def, academicWMax_def]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan φ],
    by linarith [Real.arctan_lt_pi_div_two φ]⟩

/-- Inverse flux formula (`Application2.tex`, line 21): for any `w ∈ (W_min, W_max)`,
`academicMemductance (tan(w - 2)) = w`. -/
theorem academicMemductance_tan_sub_two {w : ℝ} (hw : w ∈ Ioo academicWMin academicWMax) :
    academicMemductance (Real.tan (w - 2)) = w := by
  rw [mem_Ioo, academicWMin_def, academicWMax_def] at hw
  rw [academicMemductance_def, Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- The exact image of `academicMemductance` is the open interval `(2 - π / 2, 2 + π / 2)`. -/
theorem range_academicMemductance :
    range academicMemductance = Ioo academicWMin academicWMax := by
  ext w
  exact ⟨by rintro ⟨φ, rfl⟩; exact academicMemductance_mem_Ioo φ,
    fun hw ↦ ⟨Real.tan (w - 2), academicMemductance_tan_sub_two hw⟩⟩

/-- `academicMemductance` satisfies `IsBoundedMonotoneMemductance` with Lipschitz constant `β = 1`
and bounds `academicWMin = 2 - π / 2`, `academicWMax = 2 + π / 2`. -/
theorem isBoundedMonotoneMemductance_academicMemductance :
    IsBoundedMonotoneMemductance academicMemductance 1 academicWMin academicWMax := by
  have hlip : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, Real.deriv_arctan]
    dsimp only
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  refine isBoundedMonotoneMemductance_iff.mpr
    ⟨fun x y hxy ↦ by
        rw [academicMemductance_def, academicMemductance_def]
        linarith [Real.arctan_strictMono hxy],
      zero_lt_one, fun x y ↦ ?_,
      academicWMin_pos, academicWMin_lt_academicWMax.le, fun x ↦ ?_⟩
  · have hd := hlip.dist_le_mul x y
    rw [academicMemductance_def, academicMemductance_def,
      show (2 + Real.arctan x) - (2 + Real.arctan y) = Real.arctan x - Real.arctan y by ring]
    simpa [Real.dist_eq] using hd
  · have hmem := academicMemductance_mem_Ioo x
    exact ⟨hmem.1.le, hmem.2.le⟩

/-! ### Desired Weight Matrices, Initial Memductances, Step-Size Bound, and End-to-End Proofs -/

/-- Layer-indexed desired weight matrices `M_hat^1, M_hat^2` (`\eqref{eqn: application - Mhat}`) of
the `(2, 3, 2)` academic example ANN. -/
noncomputable def academicWeightMatrix :
    ∀ ℓ : Fin 2, Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ
  | ⟨0, _⟩ =>
    (1 / 2 : ℝ) • Matrix.of fun (k : Fin 3) (j : Fin 2) ↦
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 7
      | ⟨1, _⟩, ⟨0, _⟩ => 5 | ⟨1, _⟩, ⟨1, _⟩ => 5
      | ⟨2, _⟩, ⟨0, _⟩ => 7 | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩ =>
    (1 / 2 : ℝ) • Matrix.of fun (k : Fin 2) (j : Fin 3) ↦
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 3 | ⟨0, _⟩, ⟨2, _⟩ => 7
      | ⟨1, _⟩, ⟨0, _⟩ => 7 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 1

theorem academicWeightMatrix_zero_def :
    academicWeightMatrix 0 =
      (1 / 2 : ℝ) • (Matrix.of fun (k : Fin 3) (j : Fin 2) ↦
        (match k, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 7
        | ⟨1, _⟩, ⟨0, _⟩ => 5 | ⟨1, _⟩, ⟨1, _⟩ => 5
        | ⟨2, _⟩, ⟨0, _⟩ => 7 | ⟨2, _⟩, ⟨1, _⟩ => 1 : ℝ)) := by rfl

theorem academicWeightMatrix_one_def :
    academicWeightMatrix 1 =
      (1 / 2 : ℝ) • (Matrix.of fun (k : Fin 2) (j : Fin 3) ↦
        (match k, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 3 | ⟨0, _⟩, ⟨2, _⟩ => 7
        | ⟨1, _⟩, ⟨0, _⟩ => 7 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 1 : ℝ)) := by rfl

@[simp]
theorem academicWeightMatrix_zero_apply (k : Fin 3) (j : Fin 2) :
    academicWeightMatrix 0 k j =
      (2 : ℝ)⁻¹ *
        (match k, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 7
        | ⟨1, _⟩, ⟨0, _⟩ => 5 | ⟨1, _⟩, ⟨1, _⟩ => 5
        | ⟨2, _⟩, ⟨0, _⟩ => 7 | ⟨2, _⟩, ⟨1, _⟩ => 1 : ℝ) := by
  simp [academicWeightMatrix_zero_def]

@[simp]
theorem academicWeightMatrix_one_apply (k : Fin 2) (j : Fin 3) :
    academicWeightMatrix 1 k j =
      (2 : ℝ)⁻¹ *
        (match k, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 3 | ⟨0, _⟩, ⟨2, _⟩ => 7
        | ⟨1, _⟩, ⟨0, _⟩ => 7 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 1 : ℝ) := by
  simp [academicWeightMatrix_one_def]

private lemma academicWeightMatrix_bounds :
    ∀ (ℓ : Fin 2) (k : Fin (academicWidths ℓ.succ)) (j : Fin (academicWidths ℓ.castSucc)),
      (1 / 2 : ℝ) ≤ academicWeightMatrix ℓ k j ∧ academicWeightMatrix ℓ k j ≤ 7 / 2
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => by
    dsimp [academicWeightMatrix, academicWidths]; norm_num
  | ⟨0, _⟩, ⟨_ + 3, hk⟩, _ => absurd (show _ < 3 from hk) (by omega)
  | ⟨0, _⟩, _, ⟨_ + 2, hj⟩ => absurd (show _ < 2 from hj) (by omega)
  | ⟨1, _⟩, ⟨_ + 2, hk⟩, _ => absurd (show _ < 2 from hk) (by omega)
  | ⟨1, _⟩, _, ⟨_ + 3, hj⟩ => absurd (show _ < 3 from hj) (by omega)
  | ⟨_ + 2, hℓ⟩, _, _ => absurd hℓ (by omega)

/-- Every entry of `academicWeightMatrix` lies strictly in `(academicWMin, academicWMax)`. -/
theorem academicWeightMatrix_entry_mem_Ioo (ℓ : Fin 2)
    (k : Fin (academicWidths ℓ.succ)) (j : Fin (academicWidths ℓ.castSucc)) :
    academicWeightMatrix ℓ k j ∈ Ioo academicWMin academicWMax := by
  obtain ⟨hlo, hhi⟩ := academicWeightMatrix_bounds ℓ k j
  rw [mem_Ioo, academicWMin_def, academicWMax_def]
  exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- Both academic weight matrices belong to `realizableMemductanceSet academicMemductance`
(`Application1.tex`, line 95). -/
theorem academicWeightMatrix_mem_realizable (ℓ : Fin 2) :
    academicWeightMatrix ℓ ∈
      realizableMemductanceSet academicMemductance
        (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) := by
  refine mem_realizableMemductanceSet_iff.mpr ⟨fun k j ↦ ?_,
    ⟨Matrix.of fun k j ↦ Real.tan (academicWeightMatrix ℓ k j - 2), ?_⟩⟩
  · exact lt_trans academicWMin_pos (academicWeightMatrix_entry_mem_Ioo ℓ k j).1
  · ext k j
    simp [academicMemductance_tan_sub_two (academicWeightMatrix_entry_mem_Ioo ℓ k j)]

/-- At zero initial flux `φ^1(0) = 0`, `φ^2(0) = 0`, the initial memductance matrices satisfy
`W(φ^1(0)) = W(φ^2(0))ᵀ = [[2, 2], [2, 2], [2, 2]]` (`\eqref{eqn: application - W0}`). -/
theorem academic_initial_memductance_eq :
    memductanceMatrix academicMemductance (0 : Matrix (Fin 3) (Fin 2) ℝ) =
      Matrix.of (fun _ _ ↦ 2) ∧
    (memductanceMatrix academicMemductance (0 : Matrix (Fin 2) (Fin 3) ℝ))ᵀ =
      Matrix.of (fun _ _ ↦ 2) := by
  refine ⟨?_, ?_⟩ <;> { ext i j; simp }

/-- Uniform layer-independent writing step-size bound (`Application1.tex`, lines 108--110):
for `0 < T`, `0 < β`, `0 < η`, `0 < W_max`, and any layer `ℓ : Fin L`,
`1 / (T * β * max 1 ((η * W_max) ^ (L - 1))) ≤ 1 / (T * β * (η * W_max) ^ ℓ.val)`. -/
theorem inv_step_bound_le_of_fin {L : ℕ} {T β η W_max : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hη : 0 < η) (hW : 0 < W_max) (ℓ : Fin L) :
    1 / (T * β * max 1 ((η * W_max) ^ (L - 1))) ≤ 1 / (T * β * (η * W_max) ^ ℓ.val) := by
  have hr : 0 < η * W_max := mul_pos hη hW
  have hpow_le : (η * W_max) ^ ℓ.val ≤ max 1 ((η * W_max) ^ (L - 1)) := by
    rcases le_total (η * W_max) 1 with hle | hge
    · exact le_trans (pow_le_one₀ hr.le hle) (le_max_left _ _)
    · exact le_trans (pow_le_pow_right₀ hge (by omega)) (le_max_right _ _)
  have hden_pos : 0 < T * β * (η * W_max) ^ ℓ.val :=
    mul_pos (mul_pos hT hβ) (pow_pos hr ℓ.val)
  exact one_div_le_one_div_of_le hden_pos
    (mul_le_mul_of_nonneg_left hpow_le (mul_pos hT hβ).le)

/-- Exact minimum identity `\min_{ℓ ∈ [L]} 1 / (T β (η W_max)^{ℓ-1}) =
1 / (T β max(1, (η W_max)^{L-1}))` (`Application1.tex`, lines 108--110). -/
theorem inf_inv_step_bound_eq {L : ℕ} (hL : 0 < L) {T β η W_max : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hη : 0 < η) (hW : 0 < W_max) :
    let hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    Finset.univ.inf' hne (fun ℓ : Fin L ↦ 1 / (T * β * (η * W_max) ^ ℓ.val)) =
      1 / (T * β * max 1 ((η * W_max) ^ (L - 1))) := by
  intro hne
  refine le_antisymm ?_
    ((Finset.le_inf'_iff _ _).mpr fun ℓ _ ↦ inv_step_bound_le_of_fin hT hβ hη hW ℓ)
  rcases le_total (η * W_max) 1 with hle | hge
  · have hmax : max 1 ((η * W_max) ^ (L - 1)) = 1 :=
      max_eq_left (pow_le_one₀ (mul_pos hη hW).le hle)
    have h0 := Finset.inf'_le (f := fun ℓ : Fin L ↦ 1 / (T * β * (η * W_max) ^ ℓ.val))
      (Finset.mem_univ (⟨0, hL⟩ : Fin L))
    exact le_trans h0 (by rw [hmax]; simp)
  · have hmax : max 1 ((η * W_max) ^ (L - 1)) = (η * W_max) ^ (L - 1) :=
      max_eq_right (one_le_pow₀ hge)
    have hlast := Finset.inf'_le (f := fun ℓ : Fin L ↦ 1 / (T * β * (η * W_max) ^ ℓ.val))
      (Finset.mem_univ (⟨L - 1, by omega⟩ : Fin L))
    exact le_trans hlast (by rw [hmax])

/-- Academic writing gain `α = 2 / (4 + π)` (`Application1.tex`, line 112). -/
noncomputable def academicAlpha : ℝ :=
  2 / (4 + Real.pi)

theorem academicAlpha_def : academicAlpha = 2 / (4 + Real.pi) := by rfl

/-- Algebraic identity `2 / (4 + π) = 1 / max 1 (2 + π / 2)` (`Application1.tex`, line 112). -/
theorem academicAlpha_eq_inv_max : academicAlpha = 1 / max 1 academicWMax := by
  have hge : 1 ≤ academicWMax := by
    rw [academicWMax_def]
    linarith [Real.pi_pos]
  rw [academicAlpha_def, max_eq_right hge, academicWMax_def]
  have hne : 4 + Real.pi ≠ 0 := by linarith [Real.pi_pos]
  field_simp
  ring

/-- Strict positivity `0 < academicAlpha`. -/
theorem academicAlpha_pos : 0 < academicAlpha := by
  rw [academicAlpha_def]
  have hden : 0 < 4 + Real.pi := by linarith [Real.pi_pos]
  positivity

/-- For `T = 1` and `α = 2 / (4 + π)`, the writing step-size condition
`1 * α ≤ 1 / (1 * (1 * academicWMax) ^ ℓ.val)` holds for every layer `ℓ : Fin 2`
(`Application1.tex`, lines 112--113). -/
theorem academic_step_bound (ℓ : Fin 2) :
    1 * academicAlpha ≤ 1 / (1 * (1 * academicWMax) ^ ℓ.val) := by
  have hWpos : 0 < academicWMax := lt_trans academicWMin_pos academicWMin_lt_academicWMax
  have hle := inv_step_bound_le_of_fin (L := 2) zero_lt_one zero_lt_one zero_lt_one hWpos ℓ
  rw [one_mul, academicAlpha_eq_inv_max]
  simpa using hle

/-- Path `γ = (0, 2, 1)` (`[1, 3, 2]` in 1-based indexing, `Application1.tex`, lines 118--120)
steering the `(2, 3)`-th memristor (`k = 1, j = 2`) in the second crossbar array (`ℓ = 1`). -/
def academicPathLayer2 :
    MemristorPath academicWidths 1 ⟨1, by decide⟩ ⟨2, by decide⟩ where
  vertex
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨1, _⟩ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
    | ⟨2, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    | ⟨_ + 3, h⟩ => False.elim (by omega)
  penultimate_eq := by rfl
  last_eq := by rfl

/-- Path `γ_hat = (0, 2)` (`[1, 3]` in 1-based indexing, `Application1.tex`, lines 135--137)
steering the `(3, 1)`-th memristor (`k = 2, j = 0`) in the first crossbar array (`ℓ = 0`). -/
def academicPathLayer1 :
    MemristorPath academicWidths 0 ⟨2, by decide⟩ ⟨0, by decide⟩ where
  vertex
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨1, _⟩ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
    | ⟨_ + 2, h⟩ => False.elim (by omega)
  penultimate_eq := by rfl
  last_eq := by rfl

/-- Single-memristor writing convergence (`theorem_writing_algorithm`) along the explicit paths
`academicPathLayer2` (`γ = [1, 3, 2]`) and `academicPathLayer1` (`γ_hat = [1, 3]`) of
`Application1.tex` (lines 117--141) with `ε = 1 / 20`, `T = 1`, and `α = 2 / (4 + π)`. -/
theorem academic_single_paths_writing
    (φ₀ : ∀ κ : Fin 2, Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    let k₂ : Fin (academicWidths (1 : Fin 2).succ) := ⟨1, by decide⟩
    let j₂ : Fin (academicWidths (1 : Fin 2).castSucc) := ⟨2, by decide⟩
    let k₁ : Fin (academicWidths (0 : Fin 2).succ) := ⟨2, by decide⟩
    let j₁ : Fin (academicWidths (0 : Fin 2).castSucc) := ⟨0, by decide⟩
    (∃ m : ℕ, 1 ≤ m ∧
      |academicWeightMatrix 1 k₂ j₂ -
        academicMemductance (hardwareFlux Real.tanh academicMemductance φ₀
          (pathSwitchSchedule academicPathLayer2)
          (writingSingleInput Real.tanh academicMemductance φ₀ academicPathLayer2
            academicAlpha 1 (academicWeightMatrix 1 k₂ j₂) x₀ m) 1 ((m : ℝ) * 1) k₂ j₂)| ≤
        1 / 20) ∧
    (∃ m : ℕ, 1 ≤ m ∧
      |academicWeightMatrix 0 k₁ j₁ -
        academicMemductance (hardwareFlux Real.tanh academicMemductance φ₀
          (pathSwitchSchedule academicPathLayer1)
          (writingSingleInput Real.tanh academicMemductance φ₀ academicPathLayer1
            academicAlpha 1 (academicWeightMatrix 0 k₁ j₁) x₀ m) 0 ((m : ℝ) * 1) k₁ j₁)| ≤
        1 / 20) := by
  intro k₂ j₂ k₁ j₁
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hε : (0 : ℝ) < 1 / 20 := by norm_num
  obtain ⟨m₂, hm₂, _, herr₂, _, _, _⟩ := theorem_writing_algorithm hσ hW hε 1 k₂ j₂
    (academicWeightMatrix_mem_realizable 1) academicAlpha_pos zero_lt_one
    (academic_step_bound 1) academicPathLayer2 hx₀ φ₀
  obtain ⟨m₁, hm₁, _, herr₁, _, _, _⟩ := theorem_writing_algorithm hσ hW hε 0 k₁ j₁
    (academicWeightMatrix_mem_realizable 0) academicAlpha_pos zero_lt_one
    (academic_step_bound 0) academicPathLayer1 hx₀ φ₀
  exact ⟨⟨m₂, hm₂, herr₂⟩, ⟨m₁, hm₁, herr₁⟩⟩

/-- Concrete instantiation of both `reading_memductance_firstLayer` (along `academicPathLayer1`,
`ℓ = 0`) and `reading_memductance_hiddenLayer` (along `academicPathLayer2`, `ℓ = 1`) on
`σ = Real.tanh`, `W = academicMemductance`, and `τ = 5`. -/
theorem academic_reading_readout_witness
    (φ₀ : ∀ κ : Fin 2, Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ) :
    let k₁ : Fin (academicWidths (0 : Fin 2).succ) := ⟨2, by decide⟩
    let j₁ : Fin (academicWidths (0 : Fin 2).castSucc) := ⟨0, by decide⟩
    let k₂ : Fin (academicWidths (1 : Fin 2).succ) := ⟨1, by decide⟩
    let j₂ : Fin (academicWidths (1 : Fin 2).castSucc) := ⟨2, by decide⟩
    let j₂_prev : Fin (academicWidths (0 : Fin 2).succ) := ⟨2, by decide⟩
    let u₁ := readingSingleInput 5 academicPathLayer1
    let u₂ := readingSingleInput 5 academicPathLayer2
    let S₁ := pathSwitchSchedule academicPathLayer1
    let S₂ := pathSwitchSchedule academicPathLayer2
    academicMemductance (φ₀ 0 k₁ j₁) =
      hardwareCurrent Real.tanh academicMemductance φ₀ S₁ u₁ 0 10 k₁ ∧
    0 < Real.tanh (hardwareCurrent Real.tanh academicMemductance φ₀ S₂ u₂ 0 10 j₂_prev) ∧
    academicMemductance (φ₀ 1 k₂ j₂) =
      hardwareCurrent Real.tanh academicMemductance φ₀ S₂ u₂ 1 10 k₂ /
        Real.tanh (hardwareCurrent Real.tanh academicMemductance φ₀ S₂ u₂ 0 10 j₂_prev) := by
  intro k₁ j₁ k₂ j₂ j₂_prev u₁ u₂ S₁ S₂
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hτ : (0 : ℝ) < 5 := by norm_num
  have hfirst := reading_memductance_firstLayer (ℓ := (0 : Fin 2)) rfl hσ hW.continuous hW.pos
    hτ academicPathLayer1 (isPathSwitchSchedule_pathSwitchSchedule academicPathLayer1) φ₀
  have hhidden := reading_memductance_hiddenLayer (ℓ := (1 : Fin 2)) (by decide) hσ
    hW.continuous hW.pos hτ academicPathLayer2
    (isPathSwitchSchedule_pathSwitchSchedule academicPathLayer2) φ₀
  rw [show (2 : ℝ) * 5 = 10 by norm_num] at hfirst hhidden
  exact ⟨hfirst, hhidden⟩

/-- Post-writing non-invasive inference at `τ = 5` (`Application1.tex`, lines 142--172): for any
written flux configuration `φ_w` and input `u_hat` (such as `![-1, 1]`), the hardware output at
midpoint `t = 10` equals `annEval Real.tanh (fun ℓ ↦ memductanceMatrix academicMemductance (φ_w ℓ))
u_hat`, and every memristor's flux (hence memductance) at both `t = 10` and `t = 20` equals its
initial post-writing value `φ_w`. -/
theorem academic_postWriting_inference
    (φ_w : ∀ ℓ : Fin 2, Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ)
    (u_hat : Fin (academicWidths 0) → ℝ) :
    let u := inferenceEncode 5 u_hat
    let S := allClosedSwitches (n := academicWidths)
    hardwareOutput Real.tanh academicMemductance φ_w S u 10 =
      annEval Real.tanh (fun ℓ ↦ memductanceMatrix academicMemductance (φ_w ℓ)) u_hat ∧
    (∀ ℓ : Fin 2,
      hardwareFlux Real.tanh academicMemductance φ_w S u ℓ 10 = φ_w ℓ ∧
      hardwareFlux Real.tanh academicMemductance φ_w S u ℓ 20 = φ_w ℓ) := by
  intro u S
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hτ : (0 : ℝ) < 5 := by norm_num
  have hinf_prob := theorem_inference hσ hW.continuous
    (fun ℓ ↦ memductanceMatrix academicMemductance (φ_w ℓ)) hτ
  rw [solvesInferenceProblem_def] at hinf_prob
  have hinf := hinf_prob.2.2 u_hat φ_w (fun _ ↦ rfl)
  have hout : hardwareOutput Real.tanh academicMemductance φ_w S u 10 =
      annEval Real.tanh (fun ℓ ↦ memductanceMatrix academicMemductance (φ_w ℓ)) u_hat := by
    have h1 := hinf.2.2.1
    rw [inferenceDecode_def, show (4 * (5 : ℝ)) / 2 = 10 by norm_num] at h1
    exact h1
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW.continuous φ_w
    (S := S) (fun ℓ a b ↦ by
      simp only [S, allClosedSwitches_apply]
      exact isLocallyBoundedMeasurable_const 1)
    (isLocallyBoundedMeasurable_inferenceEncode 5 u_hat)
  have h20 : (0 : ℝ) < 20 := by norm_num
  have hhalf : (20 : ℝ) / 2 = 10 := by norm_num
  have hOdd0_1 : IsOddOnInterval (hardwareVoltage Real.tanh academicMemductance φ_w S u 0)
      0 (20 / 2) := by
    rw [hardwareVoltage_zero, hhalf, show (10 : ℝ) = 2 * 5 by norm_num]
    exact isOddOnInterval_inferenceEncode_left hτ u_hat
  have hOdd0_2 : IsOddOnInterval (hardwareVoltage Real.tanh academicMemductance φ_w S u 0)
      (20 / 2) 20 := by
    rw [hardwareVoltage_zero, hhalf, show (10 : ℝ) = 2 * 5 by norm_num,
      show (20 : ℝ) = 4 * 5 by norm_num]
    exact isOddOnInterval_inferenceEncode_right hτ u_hat
  have hL0 := lemma_odd_voltage_openMidpoint hσ.odd φ_w (0 : Fin 2)
    (S_const := S 0 0) h20 (fun t _ ↦ by ext a b; simp [S])
    (hV_meas 0) hOdd0_1 hOdd0_2
  have hL1 := lemma_odd_voltage_openMidpoint hσ.odd φ_w (1 : Fin 2)
    (S_const := S 1 0) h20 (fun t _ ↦ by ext a b; simp [S])
    (hV_meas 1) hL0.2.2.1 hL0.2.2.2
  refine ⟨hout, fun ℓ ↦ ?_⟩
  rcases ℓ with ⟨_ | _ | _, hℓ⟩
  · exact ⟨by simpa [hhalf] using hL0.2.1.1, hL0.2.1.2⟩
  · exact ⟨by simpa [hhalf] using hL1.2.1.1, hL1.2.1.2⟩
  · omega

/-- Joint end-to-end instantiation of `theorem_inference` (`SolvesInferenceProblem`),
`corollary_reading_full` (`SolvesReadingProblem`), and `corollary_writing_full`
(`SolvesWritingProblem`) on the concrete `(2, 3, 2)` academic memristive neural network with
`σ = Real.tanh`, `W = academicMemductance`, desired weights `academicWeightMatrix`, initial zero
fluxes `φ₀ = 0`, writing tolerance `ε = 1 / 20` (`0.05`), sampling period `T = 1`, gain
`α = 2 / (4 + π)`, and block-signal parameter `τ = 5` (`T_infer = 20`, `T_read = 240`). -/
theorem academic_network_end_to_end :
    SolvesInferenceProblem (n := academicWidths) Real.tanh academicMemductance
      academicWeightMatrix 20 (inferenceEncode 5) (inferenceDecode 20) ∧
    SolvesReadingProblem (n := academicWidths) Real.tanh academicMemductance
      240 (readingFullInput academicWidths_pos 5) (readingFullSwitches academicWidths_pos 5) ∧
    ∃ (T_hat : ∀ ℓ : Fin 2,
        Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ)
      (P₀ : ℝ → Fin (academicWidths 0) → ℝ)
      (S : ∀ ℓ : Fin 2, ℝ → Matrix (Fin (academicWidths ℓ.succ))
        (Fin (academicWidths ℓ.castSucc)) ℝ),
      (∀ (ℓ : Fin 2) (k : Fin (academicWidths ℓ.succ)) (j : Fin (academicWidths ℓ.castSucc)),
        0 ≤ T_hat ℓ k j) ∧
      SolvesWritingProblem Real.tanh academicMemductance (1 / 20) academicWeightMatrix
        (fun _ ↦ 0) (∑ ℓ : Fin 2, ∑ k, ∑ j, T_hat ℓ k j) P₀ S := by
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hτ : (0 : ℝ) < 5 := by norm_num
  have hinf := theorem_inference hσ hW.continuous academicWeightMatrix hτ
  rw [show (4 : ℝ) * 5 = 20 by norm_num] at hinf
  have hread := corollary_reading_full hσ hW.continuous hW.pos academicWidths_pos hτ
  rw [totalMemristorCount_academicWidths, show (4 : ℝ) * 5 * (12 : ℕ) = 240 by norm_num] at hread
  have hwrite := corollary_writing_full hσ hW academicWidths_pos
    (by norm_num : (0 : ℝ) < 1 / 20) academicWeightMatrix_mem_realizable
    (α := fun _ ↦ academicAlpha) (T := fun _ ↦ 1)
    (fun ℓ ↦ ⟨academicAlpha_pos, zero_lt_one, academic_step_bound ℓ⟩) (fun _ ↦ 0)
  exact ⟨hinf, hread, hwrite⟩

/-- Exact closed-form ANN evaluation `h(![-1, 1]) = ![tanh(-3 * tanh 3), tanh(3 * tanh 3)]` for the
`(2, 3, 2)` academic example (`Application1.tex`, lines 143--170). -/
theorem academic_annEval_negOne_one :
    annEval Real.tanh academicWeightMatrix (![-1, 1] : Fin (academicWidths 0) → ℝ) =
      ![Real.tanh (-3 * Real.tanh 3), Real.tanh (3 * Real.tanh 3)] := by
  let u0 : Fin (academicWidths 0) → ℝ := ![-1, 1]
  change annEval Real.tanh academicWeightMatrix u0 =
    ![Real.tanh (-3 * Real.tanh 3), Real.tanh (3 * Real.tanh 3)]
  have hact1 : annActivity Real.tanh academicWeightMatrix u0 1 =
      ![Real.tanh 3, 0, -Real.tanh 3] := by
    have h1 : annActivity Real.tanh academicWeightMatrix u0 (0 : Fin 2).succ =
        ![Real.tanh 3, 0, -Real.tanh 3] := by
      rw [annActivity_succ]
      change applyActivation Real.tanh
        (academicWeightMatrix 0 *ᵥ annActivity Real.tanh academicWeightMatrix u0 0) =
        ![Real.tanh 3, 0, -Real.tanh 3]
      rw [annActivity_zero]
      ext k
      rcases k with ⟨_ | _ | _ | _, hk⟩
      · simp only [applyActivation_apply, Matrix.mulVec, dotProduct]
        change Real.tanh
          (∑ x : Fin 2, academicWeightMatrix 0 (0 : Fin 3) x * (![-1, 1] : Fin 2 → ℝ) x) =
          Real.tanh 3
        rw [Fin.sum_univ_two]
        norm_num
      · simp only [applyActivation_apply, Matrix.mulVec, dotProduct]
        change Real.tanh
          (∑ x : Fin 2, academicWeightMatrix 0 (1 : Fin 3) x * (![-1, 1] : Fin 2 → ℝ) x) = 0
        rw [Fin.sum_univ_two]
        norm_num
      · simp only [applyActivation_apply, Matrix.mulVec, dotProduct]
        change Real.tanh
          (∑ x : Fin 2, academicWeightMatrix 0 (2 : Fin 3) x * (![-1, 1] : Fin 2 → ℝ) x) =
          -Real.tanh 3
        rw [Fin.sum_univ_two]
        simp only [academicWeightMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (2 : ℝ)⁻¹ * 7 * (-1) + (2 : ℝ)⁻¹ * 1 * 1 = -3 by norm_num, Real.tanh_neg]
      · exact absurd (show _ < 3 from hk) (by omega)
    exact h1
  rw [annEval_def]
  have h2 : annActivity Real.tanh academicWeightMatrix u0 (1 : Fin 2).succ =
      ![Real.tanh (-3 * Real.tanh 3), Real.tanh (3 * Real.tanh 3)] := by
    rw [annActivity_succ]
    change applyActivation Real.tanh
      (academicWeightMatrix 1 *ᵥ annActivity Real.tanh academicWeightMatrix u0 1) =
      ![Real.tanh (-3 * Real.tanh 3), Real.tanh (3 * Real.tanh 3)]
    rw [hact1]
    ext k
    rcases k with ⟨_ | _ | _, hk⟩
    · simp only [applyActivation_apply, Matrix.mulVec, dotProduct]
      change Real.tanh (∑ x : Fin 3,
        academicWeightMatrix 1 (0 : Fin 2) x * (![Real.tanh 3, 0, -Real.tanh 3] : Fin 3 → ℝ) x) =
        Real.tanh (-3 * Real.tanh 3)
      rw [Fin.sum_univ_three]
      simp only [academicWeightMatrix_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one]
      congr 1
      ring
    · simp only [applyActivation_apply, Matrix.mulVec, dotProduct]
      change Real.tanh (∑ x : Fin 3,
        academicWeightMatrix 1 (1 : Fin 2) x * (![Real.tanh 3, 0, -Real.tanh 3] : Fin 3 → ℝ) x) =
        Real.tanh (3 * Real.tanh 3)
      rw [Fin.sum_univ_three]
      simp only [academicWeightMatrix_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one]
      congr 1
      ring
    · exact absurd (show _ < 2 from hk) (by omega)
  exact h2

/-- Concrete Section VII-A post-writing inference instantiation at `u_hat = ![-1, 1]` and
`τ = 5` (`Application1.tex`, lines 142--172). -/
theorem academic_postWriting_inference_negOne_one
    (φ_w : ∀ ℓ : Fin 2, Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ)
    (hφ_w : ∀ ℓ : Fin 2, memductanceMatrix academicMemductance (φ_w ℓ) = academicWeightMatrix ℓ) :
    let u := inferenceEncode 5 (![-1, 1] : Fin (academicWidths 0) → ℝ)
    let S := allClosedSwitches (n := academicWidths)
    hardwareOutput Real.tanh academicMemductance φ_w S u 10 =
      ![Real.tanh (-3 * Real.tanh 3), Real.tanh (3 * Real.tanh 3)] ∧
    (∀ ℓ : Fin 2,
      hardwareFlux Real.tanh academicMemductance φ_w S u ℓ 10 = φ_w ℓ ∧
      hardwareFlux Real.tanh academicMemductance φ_w S u ℓ 20 = φ_w ℓ) := by
  have hpost := academic_postWriting_inference φ_w (![-1, 1] : Fin (academicWidths 0) → ℝ)
  have hfun : (fun ℓ : Fin 2 ↦ memductanceMatrix academicMemductance (φ_w ℓ)) =
      academicWeightMatrix := funext hφ_w
  rw [hfun, academic_annEval_negOne_one] at hpost
  exact hpost

end AcademicExample

end Papers.arxiv_2507_15324
