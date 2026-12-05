module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2506_12157.OEDGreedy

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# End-to-End Witnesses for Greedy OED and Nonlinear QoI Pullback DCI

Provides two concrete non-vacuity witnesses for Sections 6–7 of `arXiv:2506.12157v1`:

1. **Coordinate sensor greedy OED on `[0, 1]³`** (`coordGreedy_verifies`):
   `greedyOED` with candidate set `Fin 3`, tolerance `1 / 2`, and `m = 3` selects `3` pairwise
   distinct orthogonal coordinate projections achieving `ESE = 1` and `ESK = 1`.
2. **Nonlinear non-constant-Jacobian QoI and DCI pullback on `[0, 1]²`**
   (`nlQ_verifies_oed_and_dci`): on `Q(x₀, x₁) = (x₀ + x₀² / 2, x₁)` over `[0, 1]²`,
   verifies `qoiJacobian`, `qoiLocalScaling`, `qoiLocalSkewness`,
   `qoiLocalSkewness_eq_scaling_update`, `expectedScalingEffect = ENNReal.ofReal (2 / 3)`,
   `expectedSkewness = 1`, and the full `DCI.IsConsistent` pullback theorem with non-constant
   observed density `(4 / 3) y₁` on `[0, 3 / 2] × [0, 1]`.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace ENNReal ComplexOrder

/-! ### 1. Coordinate Sensor Greedy OED Witness on `[0, 1]³` -/

section CoordinateSensorWitness

private def coordMatrix {d n : ℕ} (f : Fin d → Fin n) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if f i = j then 1 else 0

private lemma liftQoI_coord {d n : ℕ} (f : Fin d → Fin n) :
    liftQoI (fun i (x : Fin n → ℝ) ↦ x i) f = fun x ↦ coordMatrix f *ᵥ x := by
  ext x i
  simp [liftQoI_apply, coordMatrix, Matrix.mulVec, dotProduct]

private lemma coordMatrix_mul_transpose {d n : ℕ} {f : Fin d → Fin n}
    (hf : Function.Injective f) : coordMatrix f * (coordMatrix f)ᵀ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordMatrix, Matrix.of_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f a) (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_univ (f a)) h)]
  simp [hf.eq_iff, eq_comm]

private lemma coordMatrix_rank {d n : ℕ} {f : Fin d → Fin n} (hf : Function.Injective f) :
    (coordMatrix f).rank = d := by
  have hunit : IsUnit (coordMatrix f * (coordMatrix f)ᴴ) := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, coordMatrix_mul_transpose hf]
  simpa using (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card (coordMatrix f)).mp hunit

private lemma coordMatrix_orth {d n : ℕ} {f : Fin d → Fin n} (hf : Function.Injective f)
    {a b : Fin d} (hab : a ≠ b) :
    ⟪rowVec (coordMatrix f) a, rowVec (coordMatrix f) b⟫ = 0 := by
  have h := congrFun (congrFun (coordMatrix_mul_transpose hf) a) b
  rw [Matrix.mul_apply, Matrix.one_apply_ne hab] at h
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.transpose_apply, mul_comm] using h

private lemma coordMatrix_se_sk {d n : ℕ} (hd : 1 ≤ d) {f : Fin d → Fin n}
    (hf : Function.Injective f) :
    localScalingEffect (coordMatrix f) = 1 ∧ localSkewness (coordMatrix f) = 1 := by
  have hrank := coordMatrix_rank hf
  have hSE : localScalingEffect (coordMatrix f) = 1 := by
    rw [localScalingEffect_eq_inv_sqrt_det hrank, coordMatrix_mul_transpose hf, Matrix.det_one,
      Real.sqrt_one, ENNReal.ofReal_one, inv_one]
  exact ⟨hSE, (localSkewness_eq_one_iff hd hrank).mpr fun _ _ hab ↦ coordMatrix_orth hf hab⟩

private lemma unitBox_meas {n : ℕ} :
    (volume : Measure (Fin n → ℝ)) (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]

private lemma coord_ese_esk {d n : ℕ} (hd : 1 ≤ d) {f : Fin d → Fin n}
    (hf : Function.Injective f) :
    let Λ : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    expectedScalingEffect volume Λ (liftQoI (fun i x ↦ x i) f) = 1 ∧
    expectedSkewness volume Λ (liftQoI (fun i x ↦ x i) f) = 1 := by
  intro Λ
  have h0 : 0 < volume Λ := by rw [unitBox_meas]; exact zero_lt_one
  have htop : volume Λ < ⊤ := by rw [unitBox_meas]; exact ENNReal.one_lt_top
  obtain ⟨hSE, hSK⟩ := coordMatrix_se_sk hd hf
  rw [liftQoI_coord]
  have h1 := expectedScalingEffect_affine volume h0 htop (coordMatrix f) 0
  have h2 := expectedSkewness_affine volume h0 htop (coordMatrix f) 0
  simp only [add_zero] at h1 h2
  exact ⟨h1.trans hSE, h2.trans hSK⟩

private lemma exists_fresh_fin3 {d : ℕ} (hd : d < 3) (g : Fin d → Fin 3) :
    ∃ q : Fin 3, ∀ i : Fin d, g i ≠ q := by
  by_contra! h
  have hcard := Fintype.card_le_of_surjective g h
  simp only [Fintype.card_fin] at hcard; omega

private lemma injective_snoc {α : Type*} {d : ℕ} {g : Fin d → α} (hg : Function.Injective g)
    {q : α} (hq : ∀ i : Fin d, g i ≠ q) : Function.Injective (Fin.snoc (α := fun _ ↦ α) g q) := by
  intro a b hab
  refine Fin.lastCases (fun hab ↦ ?_) (fun i hab ↦ ?_) a hab
  · refine Fin.lastCases (fun _ ↦ rfl) (fun j hab ↦ ?_) b hab
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hq j)
  · refine Fin.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_) b hab
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (hq i)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hg hab)

/-- End-to-end 3D coordinate sensor greedy OED witness on `[0, 1]³`:
with candidate set `Fin 3`, tolerance `1 / 2`, and `m = 3`, `greedyOED` reaches dimension `3`
selecting pairwise distinct orthogonal coordinate projections with `ESE = 1` and `ESK = 1`. -/
theorem coordGreedy_verifies :
    let Λ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let eval : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦ x i
    let res := greedyOED 3 (by norm_num) (1 / 2) volume Λ Finset.univ Finset.univ_nonempty eval
    res.dim = 3 ∧
    res.stoppedByTol = false ∧
    Function.Injective res.selection ∧
    expectedScalingEffect volume Λ (liftQoI eval res.selection) = 1 ∧
    expectedSkewness volume Λ (liftQoI eval res.selection) = 1 ∧
    ∀ x : Fin 3 → ℝ,
      (qoiJacobian (liftQoI eval res.selection) x).rank = 3 ∧
      ∀ i j : Fin res.dim, i ≠ j →
        ⟪rowVec (qoiJacobian (liftQoI eval res.selection) x) i,
          rowVec (qoiJacobian (liftQoI eval res.selection) x) j⟫ = 0 := by
  intro Λ eval res
  have hnotlt : ¬ res.dim < 3 := by
    intro hlt
    rcases greedyOED_stop_spec 3 (by norm_num) (1 / 2) volume Λ Finset.univ
        Finset.univ_nonempty eval hlt with ⟨h2, hfor, -, -⟩
    have hlt' : res.dim < 3 := hlt
    let init := res.selection ∘ Fin.castLE (Nat.sub_le res.dim 1)
    have hinit_inj : Function.Injective init := fun a b _ ↦ Fin.ext (by omega)
    obtain ⟨q', hq'⟩ := exists_fresh_fin3 (by omega) init
    have hsnoc_inj := injective_snoc hinit_inj hq'
    have hsk1 : skewnessUtility volume Λ (liftQoI eval (Fin.snoc init q')) = 1 := by
      rw [skewnessUtility_eq_inv, (coord_ese_esk (by omega) hsnoc_inj).2, inv_one]
    have hlt_half := hfor q' (Finset.mem_univ q')
    rw [hsk1] at hlt_half
    have hhalf : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    exact (lt_asymm hlt_half hhalf).elim
  have hdim : res.dim = 3 :=
    le_antisymm (greedyOED_dim_le 3 (by norm_num) (1 / 2) volume Λ Finset.univ
      Finset.univ_nonempty eval) (not_lt.mp hnotlt)
  have hstop : res.stoppedByTol = false := by
    rw [Bool.eq_false_iff, ne_eq,
      greedyOED_stoppedByTol_iff 3 (by norm_num) (1 / 2) volume Λ Finset.univ
        Finset.univ_nonempty eval, hdim]
    exact lt_irrefl 3
  have hd1 : 1 < res.dim := by rw [hdim]; decide
  have hd2 : 2 < res.dim := by rw [hdim]; decide
  have hpos_half : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero (by norm_num)
  have hstep1 := (greedyOED_step_isOED 3 (by norm_num) (1 / 2) volume Λ Finset.univ
    Finset.univ_nonempty eval 1 le_rfl hd1).2 hd2
  have hpref_inj : Function.Injective (res.selection ∘ Fin.castLE hd1) :=
    (greedyOED_injective_of_pos volume Λ eval _ (lt_of_lt_of_le hpos_half hstep1)).2
  have hpref_eq : res.selection ∘ Fin.castLE hd1 = res.selection ∘ Fin.castLE hd2.le := rfl
  obtain ⟨q₂, hq₂⟩ := exists_fresh_fin3 (by norm_num) (res.selection ∘ Fin.castLE hd2.le)
  have hsnoc2_inj := injective_snoc (hpref_eq ▸ hpref_inj) hq₂
  have hsk_snoc2 : skewnessUtility volume Λ
      (liftQoI eval (Fin.snoc (res.selection ∘ Fin.castLE hd2.le) q₂)) = 1 := by
    rw [skewnessUtility_eq_inv, (coord_ese_esk (by omega) hsnoc2_inj).2, inv_one]
  have hoed2 := (greedyOED_step_isOED 3 (by norm_num) (1 / 2) volume Λ Finset.univ
    Finset.univ_nonempty eval 2 (by omega) hd2).1
  have hmem_snoc2 : liftQoI eval (Fin.snoc (res.selection ∘ Fin.castLE hd2.le) q₂) ∈
      greedyQoISpace eval ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
        (res.selection ∘ Fin.castLE hd2.le) :=
    (mem_greedyQoISpace_iff _ _ _ _).mpr ⟨q₂, Finset.mem_coe.mpr (Finset.mem_univ q₂), rfl⟩
  have hle1 : 1 ≤ skewnessUtility volume Λ (liftQoI eval (res.selection ∘ Fin.castLE hd2)) := by
    simpa only [hsk_snoc2] using hoed2.le hmem_snoc2
  have hsel3_inj : Function.Injective (res.selection ∘ Fin.castLE hd2) :=
    (greedyOED_injective_of_pos volume Λ eval _ (lt_of_lt_of_le zero_lt_one hle1)).2
  have hinj : Function.Injective res.selection := fun a b hab ↦ by
    have h' : (res.selection ∘ Fin.castLE hd2) ⟨a.1, by omega⟩ =
        (res.selection ∘ Fin.castLE hd2) ⟨b.1, by omega⟩ := hab
    exact Fin.ext (Fin.mk.inj (hsel3_inj h'))
  obtain ⟨hESE, hESK⟩ := coord_ese_esk (by omega) hinj
  refine ⟨hdim, hstop, hinj, hESE, hESK, fun x ↦ ?_⟩
  rw [liftQoI_coord, qoiJacobian_linear]
  exact ⟨(coordMatrix_rank hinj).trans hdim, fun i j hij ↦ coordMatrix_orth hinj hij⟩

end CoordinateSensorWitness

/-! ### 2. Nonlinear Non-Constant-Jacobian QoI and DCI Witness on `[0, 1]²` -/

section NonlinearQoIDCIWitness

/-- Unit square `[0, 1]²` in `Fin 2 → ℝ`. -/
def nlSquare : Set (Fin 2 → ℝ) := {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}

/-- Definitional expansion of `nlSquare`. -/
theorem nlSquare_def : nlSquare = {x : Fin 2 → ℝ | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} := by rfl

/-- Nonlinear QoI map `Q(x₀, x₁) = (x₀ + x₀² / 2, x₁)` with non-constant Jacobian. -/
noncomputable def nlQ (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 + x 0 ^ 2 / 2, x 1]

/-- Definitional expansion of `nlQ`. -/
theorem nlQ_def : nlQ = fun x : Fin 2 → ℝ ↦ ![x 0 + x 0 ^ 2 / 2, x 1] := by rfl

/-- Evaluation of `nlQ` at coordinates `0` and `1`. -/
theorem nlQ_apply (x : Fin 2 → ℝ) : nlQ x = ![x 0 + x 0 ^ 2 / 2, x 1] := by rfl

/-- Exact image `[0, 3 / 2] × [0, 1]` of `nlSquare` under `nlQ`. -/
def nlImage : Set (Fin 2 → ℝ) := {y | y 0 ∈ Icc 0 (3 / 2) ∧ y 1 ∈ Icc 0 1}

/-- Definitional expansion of `nlImage`. -/
theorem nlImage_def : nlImage = {y : Fin 2 → ℝ | y 0 ∈ Icc 0 (3 / 2) ∧ y 1 ∈ Icc 0 1} := by rfl

/-- Uniform initial probability density on `nlSquare`. -/
noncomputable def nlInitDens : (Fin 2 → ℝ) → ℝ≥0∞ := nlSquare.indicator 1

/-- Definitional expansion of `nlInitDens`. -/
theorem nlInitDens_def : nlInitDens = nlSquare.indicator 1 := by rfl

/-- Exact pushforward predicted density `(1 + 2 y₀)^(-1/2)` on `nlImage`. -/
noncomputable def nlPredDens : (Fin 2 → ℝ) → ℝ≥0∞ :=
  nlImage.indicator fun y ↦ (ENNReal.ofReal √(1 + 2 * y 0))⁻¹

/-- Definitional expansion of `nlPredDens`. -/
theorem nlPredDens_def :
    nlPredDens = nlImage.indicator fun y : Fin 2 → ℝ ↦ (ENNReal.ofReal √(1 + 2 * y 0))⁻¹ := by rfl

/-- Non-constant normalized observed density `(4 / 3) y₁` on `nlImage`. -/
noncomputable def nlObsDens : (Fin 2 → ℝ) → ℝ≥0∞ :=
  nlImage.indicator fun y ↦ ENNReal.ofReal (4 / 3 * y 1)

/-- Definitional expansion of `nlObsDens`. -/
theorem nlObsDens_def :
    nlObsDens = nlImage.indicator fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (4 / 3 * y 1) := by rfl

/-- Fréchet differentiability of `nlQ` with Jacobian matrix `diag(1 + x₀, 1)`. -/
theorem hasFDerivAt_nlQ (x : Fin 2 → ℝ) :
    HasFDerivAt nlQ (Matrix.mulVecLin (Matrix.diagonal ![1 + x 0, 1])).toContinuousLinearMap x := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 / 2) ((x 0) • p0) x := by
    have hm : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0))
        ((1 / 2 : ℝ) • ((x 0) • p0 + (x 0) • p0)) x :=
      (hp0.mul hp0).const_mul (1 / 2 : ℝ)
    refine (hm.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    · ext v
      simp only [p0, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · ring
  have hc0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 0 ^ 2 / 2) ((1 + x 0) • p0) x := by
    refine (hp0.add hsq).congr_fderiv ?_
    ext v
    simp only [p0, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hpi : HasFDerivAt (fun y i ↦ nlQ y i)
      (ContinuousLinearMap.pi ![((1 + x 0) • p0), p1]) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> simpa [nlQ_apply] using ‹_›
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [p0, p1, Matrix.mulVec_diagonal, smul_eq_mul]

/-- Exact non-constant Jacobian matrix `diag(1 + x₀, 1)` of `nlQ` at `x`. -/
theorem qoiJacobian_nlQ (x : Fin 2 → ℝ) : qoiJacobian nlQ x = Matrix.diagonal ![1 + x 0, 1] := by
  have hf := (hasFDerivAt_nlQ x).fderiv
  ext i j
  rw [qoiJacobian_apply, hf]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec_diagonal]

private lemma qoiJacobian_nlQ_det (x : Fin 2 → ℝ) : (qoiJacobian nlQ x).det = 1 + x 0 := by
  rw [qoiJacobian_nlQ, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

/-- Exact local scaling effect `(1 + x₀)⁻¹` of `nlQ` whenever `-1 < x₀`. -/
theorem qoiLocalScaling_nlQ {x : Fin 2 → ℝ} (hx : -1 < x 0) :
    qoiLocalScaling nlQ x = (ENNReal.ofReal (1 + x 0))⁻¹ := by
  have hpos : 0 < 1 + x 0 := by linarith
  have hdet := qoiJacobian_nlQ_det x
  have hrank : (qoiJacobian nlQ x).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp (hdet ▸ isUnit_iff_ne_zero.mpr hpos.ne')
  have hgram : (qoiJacobian nlQ x * (qoiJacobian nlQ x)ᵀ).det = (1 + x 0) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet, sq]
  rw [qoiLocalScaling_def, localScalingEffect_eq_inv_sqrt_det hrank, hgram,
    Real.sqrt_sq hpos.le]

/-- Exact local skewness `1` of `nlQ` whenever `-1 < x₀`. -/
theorem qoiLocalSkewness_nlQ {x : Fin 2 → ℝ} (hx : -1 < x 0) :
    qoiLocalSkewness nlQ x = 1 := by
  have hpos : 0 < 1 + x 0 := by linarith
  have hrank : (qoiJacobian nlQ x).rank = 2 :=
    (isUnit_det_iff_rank_eq _).mp ((qoiJacobian_nlQ_det x) ▸ isUnit_iff_ne_zero.mpr hpos.ne')
  rw [qoiLocalSkewness_def]
  refine (localSkewness_eq_one_iff (by norm_num) hrank).mpr fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp [qoiJacobian_nlQ, PiLp.inner_apply, Fin.sum_univ_two]

private noncomputable def nlToProd : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.piFinTwo fun _ ↦ ℝ

private lemma measurePreserving_nlToProd :
    MeasurePreserving nlToProd (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
  volume_preserving_piFinTwo fun _ ↦ ℝ

private lemma nlSquare_eq_preimage :
    nlSquare = nlToProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  ext x; rfl

private lemma nlImage_eq_preimage :
    nlImage = nlToProd ⁻¹' (Icc (0 : ℝ) (3 / 2) ×ˢ Icc (0 : ℝ) 1) := by
  ext x; rfl

private lemma measurableSet_nlSquare : MeasurableSet nlSquare := by
  rw [nlSquare_eq_preimage]; exact nlToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

private lemma measurableSet_nlImage : MeasurableSet nlImage := by
  rw [nlImage_eq_preimage]; exact nlToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

private lemma volume_nlSquare : (volume : Measure (Fin 2 → ℝ)) nlSquare = 1 := by
  rw [nlSquare_eq_preimage, measurePreserving_nlToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]

private lemma measurable_nlQ : Measurable nlQ := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · change Measurable fun x : Fin 2 → ℝ ↦ x 0 + x 0 ^ 2 / 2
    exact (measurable_pi_apply 0).add (((measurable_pi_apply 0).pow_const 2).div_const 2)
  · exact measurable_pi_apply 1

private lemma measurable_nlPredDens : Measurable nlPredDens :=
  (((measurable_const.add (measurable_const.mul (measurable_pi_apply 0))).sqrt).ennreal_ofReal
    ).inv.indicator measurableSet_nlImage

private lemma measurable_nlObsDens : Measurable nlObsDens :=
  (measurable_const.mul (measurable_pi_apply 1)).ennreal_ofReal.indicator measurableSet_nlImage

private lemma nlQ_injOn : Set.InjOn nlQ nlSquare := by
  intro x hx y hy hxy
  have h0 : x 0 + x 0 ^ 2 / 2 = y 0 + y 0 ^ 2 / 2 := congrFun hxy 0
  have h1 : x 1 = y 1 := congrFun hxy 1
  have hfac : (x 0 - y 0) * (1 + (x 0 + y 0) / 2) = 0 := by linarith
  have hpos : 0 < 1 + (x 0 + y 0) / 2 := by linarith [hx.1.1, hy.1.1]
  have hx0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  ext i; fin_cases i <;> assumption

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma nlQ_image_eq : nlQ '' nlSquare = nlImage := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [nlImage, mem_ofPred_eq, nlQ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Icc]
    exact ⟨⟨by nlinarith [hx.1.1], by nlinarith [hx.1.1, hx.1.2]⟩, hx.2⟩
  · intro hy
    let u := √(1 + 2 * y 0)
    have h14 : 1 ≤ 1 + 2 * y 0 ∧ 1 + 2 * y 0 ≤ 4 :=
      ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have hu_sq : u ^ 2 = 1 + 2 * y 0 := Real.sq_sqrt (by linarith [h14.1])
    have hu1 : 1 ≤ u := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h14.1
    have hu2 : u ≤ 2 := by
      simpa only [sqrt_four] using Real.sqrt_le_sqrt h14.2
    refine ⟨![u - 1, y 1], ⟨⟨by simp; linarith, by simp; linarith⟩, hy.2⟩, ?_⟩
    ext i; fin_cases i
    · change (u - 1) + (u - 1) ^ 2 / 2 = y 0; linarith
    · rfl

private lemma predMeas_nlQ_eq :
    predMeas volume nlInitDens nlQ = volume.withDensity nlPredDens := by
  ext A hA
  let f' (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.mulVecLin (Matrix.diagonal ![1 + x 0, 1])).toContinuousLinearMap
  have h_im : nlQ '' (nlSquare ∩ nlQ ⁻¹' A) = nlImage ∩ A := by
    rw [Set.image_inter_preimage, nlQ_image_eq]
  have h_ind : A.indicator nlPredDens = (nlImage ∩ A).indicator nlPredDens := by
    ext y
    by_cases hy : y ∈ nlImage <;> by_cases hyA : y ∈ A <;> simp [nlPredDens, hy, hyA]
  have h_dens : ∀ x ∈ nlSquare ∩ nlQ ⁻¹' A,
      ENNReal.ofReal |(f' x).det| * nlPredDens (nlQ x) = 1 := fun x hx ↦ by
    have hx0 : 0 ≤ x 0 := hx.1.1.1
    have hdet : (f' x).det = 1 + x 0 := by
      have hfd : fderiv ℝ nlQ x = f' x := (hasFDerivAt_nlQ x).fderiv
      change LinearMap.det (f' x).toLinearMap = 1 + x 0
      rw [← hfd, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) (fderiv ℝ nlQ x).toLinearMap]
      have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (fderiv ℝ nlQ x).toLinearMap = qoiJacobian nlQ x := by
        ext i j
        simp [qoiJacobian_apply]
      rw [hmat]
      exact qoiJacobian_nlQ_det x
    have hmem : nlQ x ∈ nlImage := nlQ_image_eq ▸ ⟨x, hx.1, rfl⟩
    have hsqrt : √(1 + 2 * (nlQ x 0)) = 1 + x 0 := by
      have hsq : 1 + 2 * (nlQ x 0) = (1 + x 0) ^ 2 := by
        change 1 + 2 * (x 0 + x 0 ^ 2 / 2) = (1 + x 0) ^ 2; ring
      rw [hsq, Real.sqrt_sq (by linarith)]
    rw [hdet, abs_of_nonneg (by linarith), nlPredDens, indicator_of_mem hmem, hsqrt]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  rw [predMeas_apply _ _ measurable_nlQ hA, nlInitDens,
    setLIntegral_indicator measurableSet_nlSquare]
  simp only [Pi.one_apply]
  rw [withDensity_apply nlPredDens hA, ← lintegral_indicator hA, h_ind,
    lintegral_indicator (measurableSet_nlImage.inter hA), ← h_im,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_nlSquare.inter (measurable_nlQ hA))
      (fun x _ ↦ (hasFDerivAt_nlQ x).hasFDerivWithinAt)
      (nlQ_injOn.mono inter_subset_left) nlPredDens]
  exact (setLIntegral_congr_fun (measurableSet_nlSquare.inter (measurable_nlQ hA)) h_dens).symm

/-- Comprehensive nonlinear QoI and DCI pullback witness on `[0, 1]²`:
verifies non-constant `qoiJacobian`, exact `qoiLocalScaling`, `qoiLocalSkewness`, the sharp
repaired `Cor:Skewness_as_scaling_update` (`qoiLocalSkewness_eq_scaling_update`), exact
`expectedScalingEffect = ENNReal.ofReal (2 / 3)` and `expectedSkewness = 1`, normalized
initial/observed densities, `PredictabilityAssumption` (`C = 3`), `DCI.IsConsistent`,
`lintegral_updateRatio_eq_one`, `isProbabilityMeasure_updatedMeas`, and
`ae_updateRatio_le_of_bound`. -/
theorem nlQ_verifies_oed_and_dci :
    qoiJacobian nlQ 0 ≠ qoiJacobian nlQ 1 ∧
    (∀ x ∈ nlSquare,
      qoiJacobian nlQ x = Matrix.diagonal ![1 + x 0, 1] ∧
      qoiLocalScaling nlQ x = (ENNReal.ofReal (1 + x 0))⁻¹ ∧
      qoiLocalSkewness nlQ x = 1 ∧
      qoiLocalSkewness nlQ x = qoiLocalScaling nlQ x /
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦
          ENNReal.ofReal ‖rowVec (qoiJacobian nlQ x) k‖⁻¹ *
            qoiLocalScaling (fun y i ↦ nlQ y (k.succAbove i)) x)) ∧
    expectedScalingEffect volume nlSquare nlQ = ENNReal.ofReal (2 / 3) ∧
    expectedSkewness volume nlSquare nlQ = 1 ∧
    IsProbabilityMeasure (initMeas volume nlInitDens) ∧
    IsProbabilityMeasure (predMeas volume nlInitDens nlQ) ∧
    predMeas volume nlInitDens nlQ = volume.withDensity nlPredDens ∧
    predDens volume volume nlInitDens nlQ =ᵐ[volume] nlPredDens ∧
    PredictabilityAssumption volume nlObsDens (predDens volume volume nlInitDens nlQ) ∧
    IsConsistent nlQ
      (updatedMeas volume nlInitDens nlObsDens (predDens volume volume nlInitDens nlQ) nlQ)
      (volume.withDensity nlObsDens) ∧
    ∫⁻ x, updateRatio nlObsDens (predDens volume volume nlInitDens nlQ) nlQ x
        ∂(initMeas volume nlInitDens) = 1 ∧
    IsProbabilityMeasure (updatedMeas volume nlInitDens nlObsDens
      (predDens volume volume nlInitDens nlQ) nlQ) ∧
    ∀ᵐ x ∂(initMeas volume nlInitDens),
      updateRatio nlObsDens (predDens volume volume nlInitDens nlQ) nlQ x ≤ ENNReal.ofReal 3 := by
  have hne_jac : qoiJacobian nlQ 0 ≠ qoiJacobian nlQ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [qoiJacobian_nlQ, Matrix.diagonal_apply_eq, Pi.zero_apply, Pi.one_apply,
      Matrix.cons_val_zero] at h00
    linarith
  have hpt : ∀ x ∈ nlSquare,
      qoiJacobian nlQ x = Matrix.diagonal ![1 + x 0, 1] ∧
      qoiLocalScaling nlQ x = (ENNReal.ofReal (1 + x 0))⁻¹ ∧
      qoiLocalSkewness nlQ x = 1 ∧
      qoiLocalSkewness nlQ x = qoiLocalScaling nlQ x /
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦
          ENNReal.ofReal ‖rowVec (qoiJacobian nlQ x) k‖⁻¹ *
            qoiLocalScaling (fun y i ↦ nlQ y (k.succAbove i)) x) := fun x hx ↦ by
    have hxneg : -1 < x 0 := by linarith [hx.1.1]
    have hpos : 0 < 1 + x 0 := by linarith
    have hrank : (qoiJacobian nlQ x).rank = 2 :=
      (isUnit_det_iff_rank_eq _).mp ((qoiJacobian_nlQ_det x) ▸ isUnit_iff_ne_zero.mpr hpos.ne')
    exact ⟨qoiJacobian_nlQ x, qoiLocalScaling_nlQ hxneg, qoiLocalSkewness_nlQ hxneg,
      qoiLocalSkewness_eq_scaling_update (hasFDerivAt_nlQ x).differentiableAt hrank⟩
  have hpow : ∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal a ∂volume = ENNReal.ofReal (1 / 2) := by
    have h := TauCeti.lintegral_ofReal_pow_Ioo 1 (zero_le_one : (0 : ℝ) ≤ 1)
    simpa [show (1 + 1 : ℝ) = 2 by norm_num, ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_ofNat] using h
  have hese : expectedScalingEffect volume nlSquare nlQ = ENNReal.ofReal (2 / 3) := by
    have hinv_congr : ∫⁻ x in nlSquare, (qoiLocalScaling nlQ x)⁻¹ ∂volume =
        ∫⁻ x in nlSquare, ENNReal.ofReal (1 + x 0) ∂volume :=
      setLIntegral_congr_fun measurableSet_nlSquare fun x hx ↦ by
        rw [qoiLocalScaling_nlQ (by linarith [hx.1.1]), inv_inv]
    have h2d : ∫⁻ x in nlSquare, ENNReal.ofReal (1 + x 0) ∂volume =
        ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (1 + z.1) ∂volume := by
      rw [nlSquare_eq_preimage]
      exact measurePreserving_nlToProd.setLIntegral_comp_preimage_emb
        nlToProd.measurableEmbedding (fun z ↦ ENNReal.ofReal (1 + z.1)) _
    have hprod : ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (1 + z.1) ∂volume =
        ∫⁻ a in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + a) ∂volume := by
      rw [Measure.volume_eq_prod,
        setLIntegral_prod (fun z : ℝ × ℝ ↦ ENNReal.ofReal (1 + z.1))
          (ENNReal.measurable_ofReal.comp (measurable_const.add measurable_fst)).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun a _ ↦ ?_
      dsimp only
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have h1d : ∫⁻ a in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + a) ∂volume = ENNReal.ofReal (3 / 2) := by
      rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
        setLIntegral_congr_fun measurableSet_Ioo fun a ha ↦ by
          rw [ENNReal.ofReal_add zero_le_one ha.1.le, ENNReal.ofReal_one],
        lintegral_add_left measurable_const, setLIntegral_one, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, hpow, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by norm_num)]
      norm_num
    rw [expectedScalingEffect_def, harmonicMean_def, volume_nlSquare, inv_one, one_mul, hinv_congr,
      h2d, hprod, h1d, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hesk : expectedSkewness volume nlSquare nlQ = 1 := by
    have hcongr : ∫⁻ x in nlSquare, (qoiLocalSkewness nlQ x)⁻¹ ∂volume =
        ∫⁻ _ in nlSquare, (1 : ℝ≥0∞) ∂volume :=
      setLIntegral_congr_fun measurableSet_nlSquare fun x hx ↦ by
        rw [qoiLocalSkewness_nlQ (by linarith [hx.1.1]), inv_one]
    rw [expectedSkewness_def, harmonicMean_def, volume_nlSquare, inv_one, one_mul, hcongr,
      setLIntegral_one, volume_nlSquare, inv_one]
  have hinit_one : ∫⁻ x, nlInitDens x ∂volume = 1 := by
    rw [nlInitDens, lintegral_indicator_one measurableSet_nlSquare, volume_nlSquare]
  have hobs_one : ∫⁻ y, nlObsDens y ∂volume = 1 := by
    have h2d : ∫⁻ y in nlImage, ENNReal.ofReal (4 / 3 * y 1) ∂volume =
        ∫⁻ z in Icc (0 : ℝ) (3 / 2) ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (4 / 3 * z.2) ∂volume := by
      rw [nlImage_eq_preimage]
      exact measurePreserving_nlToProd.setLIntegral_comp_preimage_emb
        nlToProd.measurableEmbedding (fun z ↦ ENNReal.ofReal (4 / 3 * z.2)) _
    have hinner : ∫⁻ b in Icc (0 : ℝ) 1, ENNReal.ofReal (4 / 3 * b) ∂volume =
        ENNReal.ofReal (2 / 3) := by
      rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
        setLIntegral_congr_fun measurableSet_Ioo fun b _ ↦ by
          rw [ENNReal.ofReal_mul (by norm_num)],
        lintegral_const_mul _ ENNReal.measurable_ofReal, hpow,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [nlObsDens, lintegral_indicator measurableSet_nlImage, h2d, Measure.volume_eq_prod,
      setLIntegral_prod (fun z : ℝ × ℝ ↦ ENNReal.ofReal (4 / 3 * z.2))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).aemeasurable,
      setLIntegral_congr_fun measurableSet_Icc (fun _ _ ↦ hinner), setLIntegral_const,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hprob_init : IsProbabilityMeasure (initMeas volume nlInitDens) :=
    isProbabilityMeasure_initMeas volume nlInitDens hinit_one
  have hprob_pred : IsProbabilityMeasure (predMeas volume nlInitDens nlQ) :=
    isProbabilityMeasure_predMeas volume nlInitDens nlQ hinit_one
  have hpred_eq := predMeas_nlQ_eq
  have h_ac : predMeas volume nlInitDens nlQ ≪ volume := by
    rw [hpred_eq]; exact withDensity_absolutelyContinuous volume nlPredDens
  have h_ae_pred : predDens volume volume nlInitDens nlQ =ᵐ[volume] nlPredDens := by
    rw [predDens_eq_rnDeriv, hpred_eq]
    exact Measure.rnDeriv_withDensity volume measurable_nlPredDens
  have h_bound_pred : ∀ y : Fin 2 → ℝ, nlObsDens y ≤ ENNReal.ofReal 3 * nlPredDens y := fun y ↦ by
    by_cases hy : y ∈ nlImage
    · have h14 : 1 + 2 * y 0 ≤ 4 := by linarith [hy.1.2]
      have hsqrt_le : √(1 + 2 * y 0) ≤ 2 := by
        simpa only [sqrt_four] using Real.sqrt_le_sqrt h14
      have hsqrt_pos : 0 < √(1 + 2 * y 0) :=
        Real.sqrt_pos.mpr (by linarith [hy.1.1])
      rw [nlObsDens, nlPredDens, indicator_of_mem hy, indicator_of_mem hy,
        ← ENNReal.ofReal_inv_of_pos hsqrt_pos, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by
        have hy1 : y 1 ≤ 1 := hy.2.2
        have hinv : (2 : ℝ)⁻¹ ≤ (√(1 + 2 * y 0))⁻¹ :=
          (inv_le_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_le
        nlinarith)
    · simp [nlObsDens, nlPredDens, hy]
  have hdom_pred : PredictabilityAssumption volume nlObsDens nlPredDens :=
    (predictabilityAssumption_iff _ _ _).mpr ⟨3, by norm_num, ae_of_all _ h_bound_pred⟩
  have hdom : PredictabilityAssumption volume nlObsDens
      (predDens volume volume nlInitDens nlQ) :=
    hdom_pred.congr_ae Filter.EventuallyEq.rfl h_ae_pred.symm
  have hC_ae : ∀ᵐ y ∂(volume : Measure (Fin 2 → ℝ)),
      nlObsDens y ≤ ENNReal.ofReal 3 * predDens volume volume nlInitDens nlQ y := by
    filter_upwards [h_ae_pred] with y hy
    rw [hy]; exact h_bound_pred y
  have hcons := updatedMeas_isConsistent volume volume nlInitDens nlObsDens nlQ measurable_nlQ
    (measurable_one.indicator measurableSet_nlSquare).aemeasurable measurable_nlObsDens h_ac hdom
  have hratio := lintegral_updateRatio_eq_one volume volume nlInitDens nlObsDens nlQ measurable_nlQ
    measurable_nlObsDens h_ac hdom hobs_one
  have hprob_upd := isProbabilityMeasure_updatedMeas volume volume nlInitDens nlObsDens nlQ
    measurable_nlQ (measurable_one.indicator measurableSet_nlSquare).aemeasurable
    measurable_nlObsDens h_ac hdom hobs_one
  have hle3 := ae_updateRatio_le_of_bound volume volume nlInitDens nlObsDens
    (predDens volume volume nlInitDens nlQ) nlQ 3 measurable_nlQ measurable_nlObsDens
    (measurable_predDens _ _ _ _) h_ac hC_ae
  exact ⟨hne_jac, hpt, hese, hesk, hprob_init, hprob_pred, hpred_eq, h_ae_pred, hdom,
    hcons, hratio, hprob_upd, hle3⟩

end NonlinearQoIDCIWitness

end Papers.arxiv_2506_12157
