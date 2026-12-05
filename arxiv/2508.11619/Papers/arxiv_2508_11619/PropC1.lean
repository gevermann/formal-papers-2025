module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.VineInvariance
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Papers.arxiv_2508_11619.NonVacuityProcess
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Scaling, Permutation, Sign-Flip Invariance and Spherical Parametrization (`arxiv-2508.11619`)

This module formalizes Appendix C (`eq. (C.1)`, `eq. (C.2)`, and `Proposition C.1` /
`\label{prop0}`) of Jialing Han and Yu-Ning Li, *Approximate Factor Model with S-vine Copula
Structure* (`arXiv:2508.11619v1`):

1. **Quasi-log-likelihood scaling invariance (`eq. (C.1)`)**: `quasiLogLik_scaling_invariant` for
   positive column scalings `c j > 0` with bandwidths `b* j = |c j| * b j`, together with
   `pseudoObs_neg_scaling_ne` and `exists_neg_scaling_quasiLogLik_ne` showing negative column
   scalings reverse inequalities in `pseudoObs` and break likelihood invariance.
2. **Spherical rotation parametrization (`eq. (C.2)`)**: `sphericalUnitVec_vecNorm`,
   `sphericalRotMatrix_col_vecNorm`, `sphericalRotMatrix_firstRow_nonneg`, and
   `sphericalRotMatrix_fin2_eye`.
3. **`Proposition C.1(i)` (`propC1_part_i`)**: positive diagonal scaling preserves any
   `IsMarkovianSVineModel`.
4. **`Proposition C.1(ii)` (`propC1_part_ii`)**: coordinate permutations map any
   `IsMarkovianSVineModel` onto the permuted S-vine (`permSVine`) and permuted copula family
   (`permVineCopulaFamily`).
5. **`Proposition C.1(iii)`**: standard-Lean-axioms disproof (`propC1_part_iii_refuted`) with
   explicit non-vacuity (`propC1_part_iii_nonvacuous`) showing higher-tree conditional copulas do
   change under single-coordinate sign flips, plus the sharp all-tree repair
   (`propC1_part_iii_repair`, `signFlipCopulaFamily`).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Quasi-Log-Likelihood Scaling Invariance (`eq. (C.1)`) -/

/-- Columnwise scaled rotation matrix `H^◇ = (c_0 H_0, ..., c_{K-1} H_{K-1})` (`eq. (C.1)`). -/
def scaledRotMatrix {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.of fun r j ↦ c j * H r j

/-- Definitional unfolding of `scaledRotMatrix`. -/
theorem scaledRotMatrix_def {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) :
    scaledRotMatrix H c = Matrix.of fun r j ↦ c j * H r j := (rfl)

/-- Entrywise evaluation of `scaledRotMatrix`. -/
@[simp]
lemma scaledRotMatrix_apply {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ)
    (r j : Fin K) : scaledRotMatrix H c r j = c j * H r j := (rfl)

/-- Matrix-multiplication characterization `scaledRotMatrix H c = H * Matrix.diagonal c`. -/
theorem scaledRotMatrix_eq_mul_diagonal {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) :
    scaledRotMatrix H c = H * Matrix.diagonal c := by
  ext r j; simp [Matrix.mul_diagonal, mul_comm]

private lemma hatDensityLOO_scaled {T K : ℕ} (W : ℝ → ℝ) (hW_even : ∀ x, W (-x) = W x)
    (b : Fin K → ℝ) (H : Matrix (Fin K) (Fin K) ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ)
    (c : Fin K → ℝ) (hc : ∀ j, c j ≠ 0) (t : Fin T) (j : Fin K) :
    hatDensityLOO W (|c j| * b j) (fun r ↦ scaledRotMatrix H c r j) Fhat t
        (∑ k : Fin K, scaledRotMatrix H c k j * Fhat t k) =
      |c j|⁻¹ * hatDensityLOO W (b j) (fun r ↦ H r j) Fhat t (∑ k : Fin K, H k j * Fhat t k) := by
  simp only [hatDensityLOO_def, scaledRotMatrix_apply]
  have hsum (s : Fin T) : (∑ k, c j * H k j * Fhat s k) = c j * ∑ k, H k j * Fhat s k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hW_eq (s : Fin T) :
      W (((∑ k, c j * H k j * Fhat s k) - ∑ k, c j * H k j * Fhat t k) / (|c j| * b j)) =
        W (((∑ k, H k j * Fhat s k) - ∑ k, H k j * Fhat t k) / b j) := by
    rw [hsum s, hsum t, ← mul_sub]
    rcases lt_or_gt_of_ne (hc j) with hneg | hpos
    · rw [abs_of_neg hneg, show c j * _ / (-c j * b j) = -(_ / b j) by
        rw [neg_mul, div_neg, mul_div_mul_left _ _ (hc j)], hW_even]
    · rw [abs_of_pos hpos, mul_div_mul_left _ _ (hc j)]
  rw [Finset.sum_congr rfl fun s _ ↦ hW_eq s,
    show (((T - 1 : ℕ) : ℝ) * (|c j| * b j))⁻¹ = |c j|⁻¹ * (((T - 1 : ℕ) : ℝ) * b j)⁻¹ by
      rw [← mul_inv]; congr 1; ring]
  ring

private lemma pseudoObs_scaled_of_pos {T K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (c : Fin K → ℝ) (hc : ∀ j, 0 < c j) (t : Fin T)
    (j : Fin K) : pseudoObs (scaledRotMatrix H c) Fhat t j = pseudoObs H Fhat t j := by
  have hsum (u : Fin T) : (∑ r, c j * H r j * Fhat u r) = c j * ∑ r, H r j * Fhat u r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp only [pseudoObs_apply, hatGPlusOne_def, scaledRotMatrix_apply, hsum,
    mul_le_mul_iff_right₀ (hc j)]

/-- **Quasi-log-likelihood scaling invariance (`eq. (C.1)`)**: scaling column `j` of `H` by
`c j > 0` while rescaling bandwidths to `|c j| * b j` leaves `quasiLogLik` unchanged for even
kernels `W`, invertible `H`, `2 ≤ T`, and nonzero leave-one-out kernel density values. -/
theorem quasiLogLik_scaling_invariant {T K : ℕ} {ΘC : Type*} (hT : 2 ≤ T)
    (W : ℝ → ℝ) (hW_even : ∀ x, W (-x) = W x) (b : Fin K → ℝ)
    (H : Matrix (Fin K) (Fin K) ℝ) (hH_det : H.det ≠ 0)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (c : Fin K → ℝ) (hc_pos : ∀ j, 0 < c j)
    (hL_ne : ∀ (t : Fin T) (j : Fin K),
      hatDensityLOO W (b j) (fun r ↦ H r j) Fhat t (∑ k : Fin K, H k j * Fhat t k) ≠ 0)
    (LC : (Fin T → Fin K → ℝ) → ΘC → ℝ) (θC : ΘC) :
    quasiLogLik W (fun j ↦ |c j| * b j) (scaledRotMatrix H c) Fhat LC θC =
      quasiLogLik W b H Fhat LC θC := by
  have hc_ne : ∀ j, c j ≠ 0 := fun j ↦ (hc_pos j).ne'
  have hdet :
      Real.log |(scaledRotMatrix H c).det| = Real.log |H.det| + ∑ j : Fin K, Real.log |c j| := by
    rw [scaledRotMatrix_eq_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
      Finset.abs_prod, Real.log_mul (abs_ne_zero.mpr hH_det)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mpr (hc_ne j)),
      Real.log_prod (fun j _ ↦ abs_ne_zero.mpr (hc_ne j))]
  have hent (j : Fin K) : hatEntropy W (|c j| * b j) (fun r ↦ scaledRotMatrix H c r j) Fhat =
      -Real.log |c j| + hatEntropy W (b j) (fun r ↦ H r j) Fhat := by
    simp only [hatEntropy_def]
    have hterm (t : Fin T) :
        Real.log (hatDensityLOO W (|c j| * b j) (fun r ↦ scaledRotMatrix H c r j) Fhat t
            (∑ k, scaledRotMatrix H c k j * Fhat t k)) =
          -Real.log |c j| + Real.log (hatDensityLOO W (b j) (fun r ↦ H r j) Fhat t
            (∑ k, H k j * Fhat t k)) := by
      rw [hatDensityLOO_scaled W hW_even b H Fhat c hc_ne t j,
        Real.log_mul (inv_ne_zero (abs_ne_zero.mpr (hc_ne j))) (hL_ne t j), Real.log_inv]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hp : pseudoObs (scaledRotMatrix H c) Fhat = pseudoObs H Fhat :=
    funext fun t ↦ funext fun j ↦ pseudoObs_scaled_of_pos H Fhat c hc_pos t j
  rw [quasiLogLik_def, quasiLogLik_def, hdet, Finset.sum_congr rfl fun j _ ↦ hent j,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, hp]; ring

/-- Negative column scaling reverses empirical CDF inequalities in `pseudoObs` (counterexample to
unqualified `c_j ≠ 0` invariance in `eq. (C.1)`). -/
theorem pseudoObs_neg_scaling_ne :
    let Fhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := fun _ ↦ -1
    pseudoObs (scaledRotMatrix H c) Fhat 0 0 ≠ pseudoObs H Fhat 0 0 := by
  intro Fhat H c
  have h1 : pseudoObs (scaledRotMatrix H c) Fhat 0 0 = (2 / 3 : ℝ) := by
    rw [pseudoObs_apply, hatGPlusOne_def, Fin.sum_univ_two]
    simp [scaledRotMatrix_apply, Fhat, H, c]; norm_num
  have h2 : pseudoObs H Fhat 0 0 = (1 / 3 : ℝ) := by
    rw [pseudoObs_apply, hatGPlusOne_def, Fin.sum_univ_two]; simp [Fhat, H]; norm_num
  rw [h1, h2]; norm_num

/-- Non-symmetric copula quasi-log-likelihood fails invariance under negative column scaling. -/
theorem exists_neg_scaling_quasiLogLik_ne :
    ∃ (W : ℝ → ℝ) (b : Fin 1 → ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ)
      (Fhat : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 1 → ℝ)
      (LC : (Fin 2 → Fin 1 → ℝ) → Unit → ℝ),
      (∀ x, W (-x) = W x) ∧ H.det ≠ 0 ∧ (∀ j, c j ≠ 0) ∧
      (∀ t j, hatDensityLOO W (b j) (fun r ↦ H r j) Fhat t (∑ k, H k j * Fhat t k) ≠ 0) ∧
      quasiLogLik W (fun j ↦ |c j| * b j) (scaledRotMatrix H c) Fhat LC () ≠
        quasiLogLik W b H Fhat LC () := by
  let W : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹; let b : Fin 1 → ℝ := fun _ ↦ 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Fhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let c : Fin 1 → ℝ := fun _ ↦ -1; let LC : (Fin 2 → Fin 1 → ℝ) → Unit → ℝ := fun U _ ↦ U 0 0
  have hW : ∀ x, W (-x) = W x := fun x ↦ by simp [W]
  have hc : ∀ j : Fin 1, c j ≠ 0 := fun _ ↦ by norm_num
  have hL_ne : ∀ (t : Fin 2) (j : Fin 1),
      hatDensityLOO W (b j) (fun r ↦ H r j) Fhat t (∑ k, H k j * Fhat t k) ≠ 0 := fun t j ↦ by
    fin_cases t <;> fin_cases j <;> simp [hatDensityLOO_def, W, b, H, Fhat]
  refine ⟨W, b, H, Fhat, c, LC, hW, by simp [H], hc, hL_ne, fun heq ↦ ?_⟩
  have hdet : |(scaledRotMatrix H c).det| = |H.det| := by
    rw [scaledRotMatrix_eq_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal]; simp [c]
  have hent : (∑ j : Fin 1, hatEntropy W (|c j| * b j) (fun r ↦ scaledRotMatrix H c r j) Fhat) =
      ∑ j : Fin 1, hatEntropy W (b j) (fun r ↦ H r j) Fhat := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [hatEntropy_def]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hatDensityLOO_scaled W hW b H Fhat c hc t j]; simp [c]
  rw [quasiLogLik_def, quasiLogLik_def, hdet, hent] at heq
  exact pseudoObs_neg_scaling_ne
    (mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℝ)⁻¹ ≠ 0) (by linarith))

/-! ### 2. Spherical Rotation Matrix Parametrization (`eq. (C.2)`) -/

private lemma sum_sq_spherical_aux : ∀ (n : ℕ) (α : Fin n → ℝ),
    ∑ r : Fin (n + 1),
      (if hr : r.1 < n then
        (∏ s : Fin r.1, Real.cos (α ⟨s.1, lt_trans s.2 hr⟩)) * Real.sin (α ⟨r.1, hr⟩)
      else ∏ s : Fin n, Real.cos (α s)) ^ 2 = 1
  | 0, _ => by simp
  | n + 1, α => by
      rw [Fin.sum_univ_succ]
      have h0 :
          (if hr : (0 : Fin (n + 2)).1 < n + 1 then
            (∏ s : Fin (0 : Fin (n + 2)).1, Real.cos (α ⟨s.1, lt_trans s.2 hr⟩)) *
              Real.sin (α ⟨(0 : Fin (n + 2)).1, hr⟩)
          else ∏ s : Fin (n + 1), Real.cos (α s)) ^ 2 = (Real.sin (α 0)) ^ 2 := by
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        rw [Finset.prod_eq_one fun s _ ↦ absurd s.2 (by simp), one_mul]; congr 2
      let α' : Fin n → ℝ := fun s ↦ α s.succ
      have htail (k : Fin (n + 1)) :
          (if hr : k.succ.1 < n + 1 then
            (∏ s : Fin k.succ.1, Real.cos (α ⟨s.1, lt_trans s.2 hr⟩)) * Real.sin (α ⟨k.succ.1, hr⟩)
          else ∏ s : Fin (n + 1), Real.cos (α s)) ^ 2 = (Real.cos (α 0)) ^ 2 *
            (if hr : k.1 < n then
              (∏ s : Fin k.1, Real.cos (α' ⟨s.1, lt_trans s.2 hr⟩)) * Real.sin (α' ⟨k.1, hr⟩)
            else ∏ s : Fin n, Real.cos (α' s)) ^ 2 := by
        by_cases hk : k.1 < n <;>
          simp only [Fin.val_succ, Nat.succ_lt_succ_iff, hk, ↓reduceDIte, Fin.prod_univ_succ]
        · change (Real.cos (α 0) * (∏ x : Fin k.1, Real.cos (α' ⟨x.1, lt_trans x.2 hk⟩)) *
            Real.sin (α' ⟨k.1, hk⟩)) ^ 2 = _; ring
        · change (Real.cos (α 0) * ∏ x : Fin n, Real.cos (α' x)) ^ 2 = _; ring
      rw [h0, Finset.sum_congr rfl fun k _ ↦ htail k, ← Finset.mul_sum,
        sum_sq_spherical_aux n α', mul_one, Real.sin_sq_add_cos_sq]

/-- Every spherical coordinate vector `sphericalUnitVec K θ` has Euclidean unit norm (`0 < K`). -/
theorem sphericalUnitVec_vecNorm {K : ℕ} (hK : 0 < K) (θ : Fin (K - 1) → ℝ) :
    vecNorm (sphericalUnitVec K θ) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [vecNorm_apply, vecSqNorm_apply]
  have hsq : ∑ r : Fin (n + 1), (sphericalUnitVec (n + 1) θ r) ^ 2 = 1 := by
    convert sum_sq_spherical_aux n θ using 2 with r; rw [sphericalUnitVec_def]; simp
  rw [hsq, Real.sqrt_one]

/-- Every column of `sphericalRotMatrix K θ` has Euclidean unit norm (`0 < K`, `eq. (C.2)`). -/
theorem sphericalRotMatrix_col_vecNorm {K : ℕ} (hK : 0 < K) (θ : Fin K → Fin (K - 1) → ℝ)
    (i : Fin K) : vecNorm (fun r ↦ sphericalRotMatrix K θ r i) = 1 := by
  simp_rw [sphericalRotMatrix_apply]; exact sphericalUnitVec_vecNorm hK (θ i)

/-- Under the angle constraint `θ i 0 ∈ [0, π]` (`K ≥ 2`), the first entry of every column of
`sphericalRotMatrix K θ` is nonnegative (`MainScript-July.tex` L1852, L1856). -/
theorem sphericalRotMatrix_firstRow_nonneg {K : ℕ} (hK : 2 ≤ K)
    (θ : Fin K → Fin (K - 1) → ℝ) (hθ : ∀ i : Fin K, θ i ⟨0, by omega⟩ ∈ Set.Icc 0 Real.pi)
    (i : Fin K) : 0 ≤ sphericalRotMatrix K θ ⟨0, by omega⟩ i := by
  have h0 : (⟨0, by omega⟩ : Fin K).1 < K - 1 := by dsimp; omega
  rw [sphericalRotMatrix_apply, sphericalUnitVec_def, dite_eq_left h0,
    Finset.prod_eq_one fun s _ ↦ Fin.elim0 s, one_mul]
  exact Real.sin_nonneg_of_mem_Icc (hθ i)

/-- At `K = 2`, `sphericalRotMatrix 2 ![![Real.pi / 2], ![0]] = 1`. -/
theorem sphericalRotMatrix_fin2_eye : sphericalRotMatrix 2 ![![Real.pi / 2], ![0]] = 1 := by
  ext r i; fin_cases r <;> fin_cases i <;> simp [sphericalRotMatrix_apply, sphericalUnitVec_def]

/-! ### 3. General Equivariance Helpers for `condDistrib` and `IsMarkovianSVineModel` -/

private lemma nullSingletonClass_map_inj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} [NullSingletonClass μ] {f : α → β}
    (hf : Measurable f) (hinj : Function.Injective f) : NullSingletonClass (μ.map f) := by
  refine ⟨fun y ↦ ?_⟩; rw [Measure.map_apply hf (measurableSet_singleton y)]
  rcases Set.eq_empty_or_nonempty (f ⁻¹' {y}) with hempty | ⟨x, hx⟩
  · simp [hempty]
  · exact measure_mono_null (fun z hz ↦ hinj (hz.trans hx.symm)) (measure_singleton x)

private def piCoordEquiv {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (e : ∀ i, α i ≃ᵐ α i) : (∀ i, α i) ≃ᵐ (∀ i, α i) where
  toFun x i := e i (x i); invFun x i := (e i).symm (x i)
  left_inv x := funext fun i ↦ (e i).left_inv (x i)
  right_inv x := funext fun i ↦ (e i).right_inv (x i)
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ (e i).measurable.comp (measurable_pi_apply i)
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦ (e i).symm.measurable.comp (measurable_pi_apply i)

private lemma qmp_symm_comp {Ω β β' : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace β'] {μ : Measure Ω} {X : Ω → β} (hX : Measurable X) (eX : β ≃ᵐ β') :
    QuasiMeasurePreserving eX.symm (μ.map (eX ∘ X)) (μ.map X) :=
  ⟨eX.symm.measurable.aemeasurable, by
    rw [← Measure.map_map eX.measurable hX, Measure.map_map eX.symm.measurable eX.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]⟩

private lemma condDistrib_map_comap_equiv {Ω α α' β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α'] [MeasurableSpace β]
    [MeasurableSpace β'] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → α} {X : Ω → β}
    (hY : Measurable Y) (hX : Measurable X) {f : α → α'} (hf : Measurable f) (eX : β ≃ᵐ β') :
    condDistrib (f ∘ Y) (eX ∘ X) μ =ᵐ[μ.map (eX ∘ X)]
      ((condDistrib Y X μ).map f).comap eX.symm eX.symm.measurable := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (eX.measurable.comp hX) (hf.comp hY) ?_
  let η : Kernel β α' := (condDistrib Y X μ).map f
  have hη_markov : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hf
  have hcomp_prod :
      μ.map (fun ω ↦ ((eX ∘ X) ω, (f ∘ Y) ω)) = ((μ.map X) ⊗ₘ η).map (Prod.map eX id) := by
    rw [show (fun ω ↦ ((eX ∘ X) ω, (f ∘ Y) ω)) =
        Prod.map eX id ∘ (Prod.map id f ∘ fun ω ↦ (X ω, Y ω)) from rfl,
      ← Measure.map_map (eX.measurable.prodMap measurable_id)
        ((measurable_id.prodMap hf).comp (hX.prodMk hY)),
      ← Measure.map_map (measurable_id.prodMap hf) (hX.prodMk hY),
      ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable, Measure.compProd_map hf]
  rw [hcomp_prod, (Measure.map_map eX.measurable hX).symm]
  ext s hs
  rw [Measure.map_apply (eX.measurable.prodMap measurable_id) hs,
    Measure.compProd_apply (hs.preimage (eX.measurable.prodMap measurable_id)),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) eX.measurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only; rw [Kernel.comap_apply, eX.symm_apply_apply]; rfl

private lemma markov_order_of_equiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K p : ℕ} (F : ℤ → Ω → Fin K → ℝ)
    (hF_meas : ∀ t j, Measurable (fun ω ↦ F t ω j))
    (hmarkov : ∀ t : ℤ,
      let past : Ω → ({s : ℤ // s < t} → Fin K → ℝ) := fun ω s ↦ F s.1 ω
      let recent : Ω → (Fin p → Fin K → ℝ) := fun ω j ↦ F (t - ((j.1 : ℤ) + 1)) ω
      ∀ᵐ x ∂(μ.map past), condDistrib (fun ω ↦ F t ω) past μ x =
        condDistrib (fun ω ↦ F t ω) recent μ (fun j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩))
    (eK : (Fin K → ℝ) ≃ᵐ (Fin K → ℝ)) (t : ℤ) :
    let F' : ℤ → Ω → Fin K → ℝ := fun s ω ↦ eK (F s ω)
    let past' : Ω → ({s : ℤ // s < t} → Fin K → ℝ) := fun ω s ↦ F' s.1 ω
    let recent' : Ω → (Fin p → Fin K → ℝ) := fun ω j ↦ F' (t - ((j.1 : ℤ) + 1)) ω
    ∀ᵐ x ∂(μ.map past'), condDistrib (fun ω ↦ F' t ω) past' μ x =
      condDistrib (fun ω ↦ F' t ω) recent' μ (fun j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩) := by
  intro F' past' recent'
  let past : Ω → ({s : ℤ // s < t} → Fin K → ℝ) := fun ω s ↦ F s.1 ω
  let recent : Ω → (Fin p → Fin K → ℝ) := fun ω j ↦ F (t - ((j.1 : ℤ) + 1)) ω
  let e_past := piCoordEquiv (fun _ : {s : ℤ // s < t} ↦ eK)
  let e_recent := piCoordEquiv (fun _ : Fin p ↦ eK)
  let π : ({s : ℤ // s < t} → Fin K → ℝ) → (Fin p → Fin K → ℝ) :=
    fun x j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩
  have hFt : Measurable (fun ω ↦ F t ω) := measurable_pi_iff.mpr fun j ↦ hF_meas t j
  have hpast : Measurable past :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ hF_meas s.1 j
  have hrec : Measurable recent :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ hF_meas _ k
  have hπ_m : Measurable π := by fun_prop
  have hqmp_π : QuasiMeasurePreserving π (μ.map past') (μ.map recent') :=
    ⟨hπ_m.aemeasurable, by
      rw [show past' = e_past ∘ past from rfl,
        Measure.map_map hπ_m (e_past.measurable.comp hpast)]
      exact Measure.AbsolutelyContinuous.rfl⟩
  filter_upwards [condDistrib_map_comap_equiv (μ := μ) hFt hpast eK.measurable e_past,
    hqmp_π.ae (condDistrib_map_comap_equiv (μ := μ) hFt hrec eK.measurable e_recent),
    (qmp_symm_comp hpast e_past).ae (hmarkov t)] with x hxp hxr hm
  change (condDistrib (eK ∘ fun ω ↦ F t ω) (e_past ∘ past) μ) x =
    (condDistrib (eK ∘ fun ω ↦ F t ω) (e_recent ∘ recent) μ) (π x)
  rw [hxp, hxr, Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ eK.measurable,
    Kernel.map_apply _ eK.measurable]; exact hm ▸ rfl

private lemma isMarkovianSVineModel_coordEquiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K p : ℕ} (F : ℤ → Ω → Fin K → ℝ) (S : SVine K p)
    (C : VineCopulaFamily (ℤ × Fin K) S.vine) (hModel : IsMarkovianSVineModel μ K p F S C)
    (e : Fin K → (ℝ ≃ᵐ ℝ)) (C' : VineCopulaFamily (ℤ × Fin K) S.vine)
    (hC'_ti : C'.IsTranslationInvariant)
    (hC'_cop : ∀ (k : Fin ((p + 1) * K - 1)) (u v : ℤ × Fin K) (π : Measure (ℝ × ℝ))
      [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd],
      (∀ x y : ℝ, jointCdf π x y = C.copula k u v (cdfUnit π.fst x) (cdfUnit π.snd y)) →
      ∀ x y : ℝ, let π' := π.map (Prod.map (e u.2) (e v.2))
        jointCdf π' x y = C'.copula k u v (cdfUnit π'.fst x) (cdfUnit π'.snd y)) :
    IsMarkovianSVineModel μ K p (fun t ω j ↦ e j (F t ω j)) S C' := by
  have hF_meas : ∀ t j, Measurable (fun ω ↦ F t ω j) := fun t j ↦ by
    have hmem : ((0 : ℤ), j) ∈ S.vine.verts0 := by
      rw [S.verts0_eq, windowVerts_def, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Int.natCast_nonneg p⟩, Finset.mem_univ j⟩
    simpa using (hModel.realization t).measurable_coord (0, j) hmem
  refine ⟨hC'_ti, fun t₀ ↦ ?_,
    markov_order_of_equiv μ F hF_meas hModel.markov_order (piCoordEquiv e)⟩
  have hreal := hModel.realization t₀
  let X : Ω → (ℤ × Fin K) → ℝ := fun ω v ↦ F (t₀ + v.1) ω v.2
  let X' : Ω → (ℤ × Fin K) → ℝ := fun ω v ↦ e v.2 (X ω v)
  refine ⟨fun v hv ↦ (e v.2).measurable.comp (hreal.measurable_coord v hv), fun v hv ↦ ?_,
    fun h0 edge hedge u v hu hv hcond huv x y ↦ ?_, fun k hk edge hedge u v hcond huv ↦ ?_⟩
  · rw [show (fun ω ↦ e v.2 (F (t₀ + v.1) ω v.2)) = (e v.2) ∘ _ from rfl,
      ← Measure.map_map (e v.2).measurable (hreal.measurable_coord v hv)]
    have := hreal.atomless_marginal v hv
    exact nullSingletonClass_map_inj (e v.2).measurable (e v.2).injective
  · have hu_m := hreal.measurable_coord u hu; have hv_m := hreal.measurable_coord v hv
    let π := μ.map (fun ω ↦ (X ω u, X ω v))
    have hfst : π.fst = μ.map (fun ω ↦ X ω u) := by
      rw [Measure.fst, Measure.map_map measurable_fst (hu_m.prodMk hv_m)]; rfl
    have hsnd : π.snd = μ.map (fun ω ↦ X ω v) := by
      rw [Measure.snd, Measure.map_map measurable_snd (hu_m.prodMk hv_m)]; rfl
    have hnf : NullSingletonClass π.fst := hfst ▸ hreal.atomless_marginal u hu
    have hns : NullSingletonClass π.snd := hsnd ▸ hreal.atomless_marginal v hv
    let π' := π.map (Prod.map (e u.2) (e v.2))
    have hmap : μ.map (fun ω ↦ (X' ω u, X' ω v)) = π' := by
      dsimp only [π', π]
      rw [Measure.map_map ((e u.2).measurable.prodMap (e v.2).measurable) (hu_m.prodMk hv_m)]; rfl
    have hX'_m : Measurable (fun ω ↦ (X' ω u, X' ω v)) :=
      ((e u.2).measurable.comp hu_m).prodMk ((e v.2).measurable.comp hv_m)
    rw [hmap, show μ.map (fun ω ↦ X' ω u) = π'.fst from by
        rw [← hmap, Measure.fst, Measure.map_map measurable_fst hX'_m]; rfl,
      show μ.map (fun ω ↦ X' ω v) = π'.snd from by
        rw [← hmap, Measure.snd, Measure.map_map measurable_snd hX'_m]; rfl]
    exact hC'_cop ⟨0, h0⟩ u v π
      (by rw [hfst, hsnd]; exact hreal.tree0_copula h0 edge hedge u v hu hv hcond huv) x y
  · dsimp only
    let D := conditioningSet k.1 edge; let ZD : Ω → (↥D → ℝ) := fun ω d ↦ X ω d.1
    let ZD' : Ω → (↥D → ℝ) := fun ω d ↦ X' ω d.1; let eD := piCoordEquiv (fun d : ↥D ↦ e d.1.2)
    have hZD_m : Measurable ZD := measurable_pi_iff.mpr fun d ↦ hF_meas _ d.1.2
    let fuv : ℝ × ℝ → ℝ × ℝ := Prod.map (e u.2) (e v.2)
    have hfuv_m : Measurable fuv := (e u.2).measurable.prodMap (e v.2).measurable
    filter_upwards [condDistrib_map_comap_equiv (μ := μ)
        ((hF_meas (t₀ + u.1) u.2).prodMk (hF_meas (t₀ + v.1) v.2)) hZD_m hfuv_m eD,
      (qmp_symm_comp hZD_m eD).ae (hreal.tree_cond_copula k hk edge hedge u v hcond huv)] with
      xD hxD ⟨hns1, hns2, hjcdf⟩
    have hxD' : condDistrib (fun ω ↦ (X' ω u, X' ω v)) ZD' μ xD =
        (condDistrib (fun ω ↦ (X ω u, X ω v)) ZD μ (eD.symm xD)).map fuv := by
      change (condDistrib (fuv ∘ fun ω ↦ (X ω u, X ω v)) (⇑eD ∘ ZD) μ) xD = _ at hxD
      exact hxD.trans (by rw [Kernel.comap_apply, Kernel.map_apply _ hfuv_m])
    rw [hxD']
    exact ⟨nullSingletonClass_fst_map_prodMap _ (e u.2).measurable (e u.2).injective
        (e v.2).measurable,
      nullSingletonClass_snd_map_prodMap _ (e u.2).measurable (e v.2).measurable
        (e v.2).injective, fun x y ↦ hC'_cop k u v _ hjcdf x y⟩

/-! ### 4. `Proposition C.1(i)` (Positive Diagonal Scaling) and `(ii)` (Permutations) -/

/-- **`Proposition C.1(i)` (`\label{prop0}`, L1833)**: positive diagonal scaling `D F_t`
(`D = Matrix.diagonal d`, `∀ j, 0 < d j`) preserves `IsMarkovianSVineModel` with the exact same
S-vine `S` and pair-copula family `C`. -/
theorem propC1_part_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K p : ℕ} (F : ℤ → Ω → Fin K → ℝ) (S : SVine K p)
    (C : VineCopulaFamily (ℤ × Fin K) S.vine) (hModel : IsMarkovianSVineModel μ K p F S C)
    (d : Fin K → ℝ) (hd : ∀ j : Fin K, 0 < d j) :
    IsMarkovianSVineModel μ K p (fun t ω ↦ Matrix.diagonal d *ᵥ F t ω) S C := by
  let e : Fin K → (ℝ ≃ᵐ ℝ) := fun j ↦
    { toFun := fun x ↦ d j * x, invFun := fun x ↦ (d j)⁻¹ * x
      left_inv := fun x ↦ by simp [(hd j).ne'], right_inv := fun x ↦ by simp [(hd j).ne']
      measurable_toFun := measurable_const_mul (d j), measurable_invFun := measurable_const_mul _ }
  rw [show (fun t ω ↦ Matrix.diagonal d *ᵥ F t ω) = (fun t ω j ↦ e j (F t ω j)) from
    funext fun t ↦ funext fun ω ↦ funext fun j ↦ by simp [e, Matrix.mulVec_diagonal]]
  refine isMarkovianSVineModel_coordEquiv μ F S C hModel e C hModel.transInv_copula ?_
  intro k u v π _ _ _ hjcdf x y
  have hmu := strictMono_mul_left_of_pos (hd u.2); have hmv := strictMono_mul_left_of_pos (hd v.2)
  let π' := π.map (Prod.map (e u.2) (e v.2))
  have := nullSingletonClass_fst_map_prodMap π hmu.monotone.measurable hmu.injective
    hmv.monotone.measurable
  have := nullSingletonClass_snd_map_prodMap π hmu.monotone.measurable hmv.monotone.measurable
    hmv.injective
  dsimp only; rw [jointCdf_eq_sklarCopula π' x y, eq_sklarCopula_of_jointCdf_eq π hjcdf]
  congr 1; exact sklarCopula_map_prodMap π hmu hmv

/-- Spatial coordinate permutation `(t, j) ↦ (t, σ j)` on `ℤ × Fin K`. -/
def permVertex {K : ℕ} (σ : Equiv.Perm (Fin K)) (v : ℤ × Fin K) : ℤ × Fin K := (v.1, σ v.2)

/-- Definitional unfolding of `permVertex`. -/
theorem permVertex_def {K : ℕ} (σ : Equiv.Perm (Fin K)) (v : ℤ × Fin K) :
    permVertex σ v = (v.1, σ v.2) := (rfl)

/-- Componentwise evaluation of `permVertex`. -/
@[simp] lemma permVertex_apply {K : ℕ} (σ : Equiv.Perm (Fin K)) (t : ℤ) (j : Fin K) :
    permVertex σ (t, j) = (t, σ j) := (rfl)

private lemma permVertex_symm_apply {K : ℕ} (σ : Equiv.Perm (Fin K)) (v : ℤ × Fin K) :
    permVertex σ.symm (permVertex σ v) = v := by ext <;> simp [permVertex_def]

private lemma permVertex_inj {K : ℕ} (σ : Equiv.Perm (Fin K)) : Function.Injective (permVertex σ) :=
  fun _ _ h ↦ by simpa [permVertex_symm_apply] using congrArg (permVertex σ.symm) h

/-- Lift a coordinate permutation `σ` to level-`k` hierarchical vine nodes. -/
def permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    {k : ℕ} → VNode (ℤ × Fin K) k → VNode (ℤ × Fin K) k
  | 0, v => permVertex σ v
  | _ + 1, e => Sym2.map (permNode σ) e

/-- Level-`0` evaluation of `permNode`. -/
@[simp] lemma permNode_zero {K : ℕ} (σ : Equiv.Perm (Fin K)) (v : ℤ × Fin K) :
    permNode σ (k := 0) v = permVertex σ v := (rfl)

/-- Level-`(k + 1)` evaluation of `permNode`. -/
@[simp] lemma permNode_succ {K : ℕ} (σ : Equiv.Perm (Fin K)) {k : ℕ} (a b : VNode (ℤ × Fin K) k) :
    permNode σ (k := k + 1) s(a, b) = s(permNode σ a, permNode σ b) := (rfl)

private lemma permNode_symm_apply {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    ∀ {k : ℕ} (e : VNode (ℤ × Fin K) k), permNode σ.symm (permNode σ e) = e
  | 0, v => permVertex_symm_apply σ v
  | _ + 1, e => e.ind fun a b ↦ by simp [permNode_succ, permNode_symm_apply σ a,
      permNode_symm_apply σ b]

private lemma permNode_inj {K : ℕ} (σ : Equiv.Perm (Fin K)) {k : ℕ} :
    Function.Injective (permNode σ (k := k)) :=
  fun _ _ h ↦ by simpa [permNode_symm_apply] using congrArg (permNode σ.symm) h

private lemma mem_permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) {k : ℕ}
    (w : VNode (ℤ × Fin K) k) (a : VNode (ℤ × Fin K) (k + 1)) :
    w ∈ a → permNode σ w ∈ permNode σ a := by
  induction a using Sym2.ind with
  | _ x y => simp only [permNode_succ, Sym2.mem_iff]; rintro (rfl | rfl) <;> simp

private lemma completeUnion_permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    ∀ {k : ℕ} (e : VNode (ℤ × Fin K) k),
      completeUnion k (permNode σ e) = (completeUnion k e).image (permVertex σ)
  | 0, _ => by simp [permNode_zero]
  | _ + 1, e => e.ind fun a b ↦ by simp [permNode_succ, completeUnion_succ, Finset.image_union,
      completeUnion_permNode σ a, completeUnion_permNode σ b]

private lemma conditioningSet_permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) {k : ℕ}
    (e : VNode (ℤ × Fin K) (k + 1)) :
    conditioningSet k (permNode σ e) = (conditioningSet k e).image (permVertex σ) := by
  induction e using Sym2.ind with
  | _ a b => rw [permNode_succ, conditioningSet_mk, conditioningSet_mk, completeUnion_permNode,
      completeUnion_permNode, Finset.image_inter _ _ (permVertex_inj σ)]

private lemma conditionedVerts_permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) {k : ℕ}
    (e : VNode (ℤ × Fin K) (k + 1)) :
    conditionedVerts k (permNode σ e) = (conditionedVerts k e).image (permVertex σ) := by
  rw [conditionedVerts_def, conditionedVerts_def, completeUnion_permNode,
    conditioningSet_permNode, Finset.image_sdiff _ _ (permVertex_inj σ)]

private lemma timeShiftNode_permNode {K : ℕ} (σ : Equiv.Perm (Fin K)) (τ : ℤ) :
    ∀ {k : ℕ} (e : VNode (ℤ × Fin K) k),
      timeShiftNode τ (permNode σ e) = permNode σ (timeShiftNode τ e)
  | 0, ⟨_, _⟩ => by simp [permNode_zero, timeShiftNode_zero]
  | _ + 1, e => e.ind fun a b ↦ by simp [permNode_succ, timeShiftNode_succ,
      timeShiftNode_permNode σ τ a, timeShiftNode_permNode σ τ b]

/-- Permuted `PreVine` obtained by pushing vertices and all hierarchical edges forward along `σ`. -/
def permPreVine {K m : ℕ} (σ : Equiv.Perm (Fin K)) (P : PreVine (ℤ × Fin K) m) :
    PreVine (ℤ × Fin K) m where
  verts0 := P.verts0.image (permVertex σ); edges k := (P.edges k).image (permNode σ)

/-- Definitional unfolding of `permPreVine`. -/
theorem permPreVine_def {K m : ℕ} (σ : Equiv.Perm (Fin K)) (P : PreVine (ℤ × Fin K) m) :
    permPreVine σ P = ⟨P.verts0.image (permVertex σ), fun k ↦ (P.edges k).image (permNode σ)⟩ :=
  (rfl)

/-- Base vertices of `permPreVine σ P`. -/
@[simp] lemma permPreVine_verts0 {K m : ℕ} (σ : Equiv.Perm (Fin K)) (P : PreVine (ℤ × Fin K) m) :
    (permPreVine σ P).verts0 = P.verts0.image (permVertex σ) := (rfl)

/-- Level-`k` edges of `permPreVine σ P`. -/
@[simp] lemma permPreVine_edges {K m : ℕ} (σ : Equiv.Perm (Fin K)) (P : PreVine (ℤ × Fin K) m)
    (k : Fin m) : (permPreVine σ P).edges k = (P.edges k).image (permNode σ) := (rfl)

private lemma permPreVine_verts {K m : ℕ} (σ : Equiv.Perm (Fin K)) (P : PreVine (ℤ × Fin K) m) :
    ∀ {k : ℕ}, k ≤ m → (permPreVine σ P).verts k = (P.verts k).image (permNode σ)
  | 0, _ => by rw [PreVine.verts_zero, PreVine.verts_zero, permPreVine_verts0]; rfl
  | k + 1, hk => by
      rw [PreVine.verts_succ_of_lt _ hk, PreVine.verts_succ_of_lt _ hk, permPreVine_edges]; rfl

private lemma mem_windowVerts_permVertex {K p : ℕ} (σ : Equiv.Perm (Fin K)) (v : ℤ × Fin K) :
    permVertex σ v ∈ windowVerts K p ↔ v ∈ windowVerts K p := by
  simp [windowVerts_def, permVertex_def]

/-- Permuted stationary S-vine `S^{PF}` obtained by relabeling base coordinates via `σ`. -/
def permSVine {K p : ℕ} (σ : Equiv.Perm (Fin K)) (S : SVine K p) : SVine K p where
  vine := permPreVine σ S.vine
  verts0_eq := by
    rw [permPreVine_verts0, S.verts0_eq]; ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ by rw [← hwe, mem_windowVerts_permVertex]; exact hw,
      fun hv ↦ ⟨permVertex σ.symm v, (mem_windowVerts_permVertex σ.symm v).mpr hv,
        permVertex_symm_apply σ.symm v⟩⟩
  isRVine := by
    have hP := S.isRVine; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [permPreVine_verts0, Finset.card_image_of_injective _ (permVertex_inj σ), hP.verts0_card]
    · intro k e he; rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a b =>
        rw [permNode_succ, Sym2.mk_isDiag_iff]
        exact fun h ↦ hP.edge_nondiag k s(a, b) he₀ (Sym2.mk_isDiag_iff.mpr (permNode_inj σ h))
    · intro k e he u hu; rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a b =>
        rw [permNode_succ, Sym2.mem_iff] at hu; rw [permPreVine_verts σ S.vine k.2.le]
        rcases hu with rfl | rfl <;>
          exact Finset.mem_image_of_mem _ (hP.edge_verts k s(a, b) he₀ _ (by simp))
    · intro k
      have hV (u : ↥(S.vine.verts k.1)) : permNode σ u.1 ∈ (permPreVine σ S.vine).verts k.1 := by
        rw [permPreVine_verts σ S.vine k.2.le]; exact Finset.mem_image_of_mem _ u.2
      have hVi (u' : ↥((permPreVine σ S.vine).verts k.1)) :
          permNode σ.symm u'.1 ∈ S.vine.verts k.1 := by
        rcases Finset.mem_image.mp ((Finset.ext_iff.mp
          (permPreVine_verts σ S.vine k.2.le) u'.1).mp u'.2) with ⟨u, hu, heq⟩
        rwa [← heq, permNode_symm_apply]
      let eG : S.vine.levelGraph k ≃g (permPreVine σ S.vine).levelGraph k :=
        { toFun := fun u ↦ ⟨permNode σ u.1, hV u⟩
          invFun := fun u' ↦ ⟨permNode σ.symm u'.1, hVi u'⟩
          left_inv := fun u ↦ Subtype.ext (permNode_symm_apply σ u.1)
          right_inv := fun u' ↦ Subtype.ext (permNode_symm_apply σ.symm u'.1)
          map_rel_iff' := fun {a b} ↦ by
            simp only [PreVine.levelGraph_adj, permPreVine_edges]
            refine ⟨fun ⟨hne, he⟩ ↦ ⟨fun h ↦ hne (congrArg (permNode σ) h), ?_⟩,
              fun ⟨hne, he⟩ ↦ ⟨fun h ↦ hne (permNode_inj σ h),
                Finset.mem_image.mpr ⟨s(a.1, b.1), he, (permNode_succ σ a.1 b.1).symm⟩⟩⟩
            rcases Finset.mem_image.mp he with ⟨e₀, he₀, hed⟩
            have he₀' : e₀ = s(a.1, b.1) := by
              simpa [permNode_succ, permNode_symm_apply] using congrArg (permNode σ.symm) hed
            exact he₀' ▸ he₀ }
      exact eG.isTree_iff.mp (hP.isTree k)
    · rintro ⟨_ | j, hk⟩ hle e he
      · change 1 ≤ 0 at hle; omega
      · intro _ hj a b hab; rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        have hab' : permNode σ e₀ = s(a, b) := by simpa [eqRec_eq_cast] using hab
        have heq_e₀ : e₀ = s(permNode σ.symm a, permNode σ.symm b) := by
          have h1 := (congrArg (permNode σ.symm) hab').trans (permNode_succ σ.symm a b)
          rwa [permNode_symm_apply] at h1
        obtain ⟨w, hwa, hwb⟩ := hP.proximity ⟨j + 1, hk⟩ hle e₀ he₀
          (permNode σ.symm a) (permNode σ.symm b) heq_e₀
        exact ⟨permNode σ w, (permNode_symm_apply σ.symm a) ▸ mem_permNode σ w _ hwa,
          (permNode_symm_apply σ.symm b) ▸ mem_permNode σ w _ hwb⟩
  transInv := by
    rw [isWindowTranslationInvariant_def]; intro k e he τ hτ
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [timeShiftNode_permNode, permPreVine_edges]
    refine Finset.mem_image_of_mem _
      ((isWindowTranslationInvariant_def S.vine).mp S.transInv k e₀ he₀ τ fun v hv ↦ ?_)
    have hv' := hτ (permVertex σ v)
      (by rw [timeShiftNode_permNode, completeUnion_permNode]; exact Finset.mem_image_of_mem _ hv)
    rw [permPreVine_verts0] at hv'
    rcases Finset.mem_image.mp hv' with ⟨w, hw, hwv⟩; exact permVertex_inj σ hwv ▸ hw

/-- Underlying `PreVine` of `permSVine σ S` equals `permPreVine σ S.vine`. -/
theorem permSVine_vine {K p : ℕ} (σ : Equiv.Perm (Fin K)) (S : SVine K p) :
    (permSVine σ S).vine = permPreVine σ S.vine := (rfl)

/-- Permuted pair-copula family on `(permSVine σ S).vine` induced by relabeling coordinates via
`σ`. -/
def permVineCopulaFamily {K p : ℕ} (σ : Equiv.Perm (Fin K)) {S : SVine K p}
    (C : VineCopulaFamily (ℤ × Fin K) S.vine) :
    VineCopulaFamily (ℤ × Fin K) (permSVine σ S).vine where
  copula k u v := C.copula k (permVertex σ.symm u) (permVertex σ.symm v)
  symm k _ _ := C.symm k _ _

/-- Pointwise evaluation of `permVineCopulaFamily`. -/
@[simp] lemma permVineCopulaFamily_copula {K p : ℕ} (σ : Equiv.Perm (Fin K)) {S : SVine K p}
    (C : VineCopulaFamily (ℤ × Fin K) S.vine) (k : Fin ((p + 1) * K - 1)) (u v : ℤ × Fin K) :
    (permVineCopulaFamily σ C).copula k u v =
      C.copula k (permVertex σ.symm u) (permVertex σ.symm v) := (rfl)

/-- **`Proposition C.1(ii)` (`\label{prop0}`, L1834–1835)**: permuting factor coordinates by a
permutation matrix `σ.permMatrix ℝ` sends `IsMarkovianSVineModel μ K p F S C` to
`IsMarkovianSVineModel` on the permuted S-vine `permSVine σ.symm S` and permuted copula family
`permVineCopulaFamily σ.symm C`. -/
theorem propC1_part_ii {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K p : ℕ} (F : ℤ → Ω → Fin K → ℝ) (S : SVine K p)
    (C : VineCopulaFamily (ℤ × Fin K) S.vine) (hModel : IsMarkovianSVineModel μ K p F S C)
    (σ : Equiv.Perm (Fin K)) :
    IsMarkovianSVineModel μ K p (fun t ω ↦ σ.permMatrix ℝ *ᵥ F t ω)
      (permSVine σ.symm S) (permVineCopulaFamily σ.symm C) := by
  have hF_meas : ∀ t j, Measurable (fun ω ↦ F t ω j) := fun t j ↦ by
    have hmem : ((0 : ℤ), j) ∈ S.vine.verts0 := by
      rw [S.verts0_eq, windowVerts_def, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Int.natCast_nonneg p⟩, Finset.mem_univ j⟩
    simpa using (hModel.realization t).measurable_coord (0, j) hmem
  have hF_eq : (fun t ω ↦ σ.permMatrix ℝ *ᵥ F t ω) = fun t ω j ↦ F t ω (σ j) := by
    ext t ω j; simp [Matrix.permMatrix_mulVec]
  rw [hF_eq]; refine ⟨?_, fun t₀ ↦ ?_, ?_⟩
  · rw [vineCopulaFamily_isTranslationInvariant_def]
    intro k e he e' he' u v τ hcond huv hcond' hD'
    simp only [permSVine_vine, permPreVine_edges, Finset.mem_image] at he he'
    rcases he with ⟨e₀, he₀, rfl⟩; rcases he' with ⟨e₀', he₀', rfl⟩
    have hpv (w : ℤ × Fin K) : permVertex σ (permVertex σ.symm w) = w :=
      permVertex_symm_apply σ.symm w
    have hsh (w : ℤ × Fin K) :
        permVertex σ (shiftVertex τ w) = shiftVertex τ (permVertex σ w) := by
      rw [permVertex_def, shiftVertex_apply, shiftVertex_apply, permVertex_def]
    have hcond₀ : conditionedVerts k.1 e₀ = {permVertex σ u, permVertex σ v} := by
      have himg := congrArg (Finset.image (permVertex σ)) hcond
      simp only [conditionedVerts_permNode, Finset.image_image, Function.comp_def, hpv,
        Finset.image_id', Finset.image_insert, Finset.image_singleton] at himg
      exact himg
    have hcond₀' : conditionedVerts k.1 e₀' =
        {shiftVertex τ (permVertex σ u), shiftVertex τ (permVertex σ v)} := by
      have himg := congrArg (Finset.image (permVertex σ)) hcond'
      simp only [conditionedVerts_permNode, Finset.image_image, Function.comp_def, hpv,
        Finset.image_id', Finset.image_insert, Finset.image_singleton, hsh] at himg
      exact himg
    have hD₀' : conditioningSet k.1 e₀' = (conditioningSet k.1 e₀).image (shiftVertex τ) := by
      have himg := congrArg (Finset.image (permVertex σ)) hD'
      simp only [conditioningSet_permNode, Finset.image_image, Function.comp_def, hpv,
        Finset.image_id', hsh] at himg
      exact himg
    rw [permVineCopulaFamily_copula, permVineCopulaFamily_copula, Equiv.symm_symm, hsh, hsh]
    exact (vineCopulaFamily_isTranslationInvariant_def C).mp hModel.transInv_copula
      k e₀ he₀ e₀' he₀' (permVertex σ u) (permVertex σ v) τ hcond₀
      (fun h ↦ huv (permVertex_inj σ h)) hcond₀' hD₀'
  · have hreal := hModel.realization t₀
    let X : Ω → (ℤ × Fin K) → ℝ := fun ω v ↦ F (t₀ + v.1) ω v.2
    let X' : Ω → (ℤ × Fin K) → ℝ := fun ω v ↦ X ω (permVertex σ v)
    change IsVineCopulaRealization μ X' (permSVine σ.symm S).vine (permVineCopulaFamily σ.symm C)
    have hpv (v : ℤ × Fin K) : permVertex σ (permVertex σ.symm v) = v :=
      permVertex_symm_apply σ.symm v
    have hmem_back {v : ℤ × Fin K} (hv : v ∈ (permSVine σ.symm S).vine.verts0) :
        permVertex σ v ∈ S.vine.verts0 := by
      simp only [permSVine_vine, permPreVine_verts0, Finset.mem_image] at hv
      rcases hv with ⟨w, hw, rfl⟩; simpa [hpv] using hw
    have hcond_back {k : ℕ} {e₀ : VNode (ℤ × Fin K) (k + 1)} {u' v' : ℤ × Fin K}
        (hc : conditionedVerts k (permNode σ.symm e₀) = {u', v'}) :
        conditionedVerts k e₀ = {permVertex σ u', permVertex σ v'} := by
      have himg := congrArg (Finset.image (permVertex σ)) hc
      rw [conditionedVerts_permNode, Finset.image_image] at himg
      simpa [Function.comp_def, hpv] using himg
    refine ⟨fun v hv ↦ by simpa [X'] using hreal.measurable_coord _ (hmem_back hv),
      fun v hv ↦ by simpa [X'] using hreal.atomless_marginal _ (hmem_back hv),
      fun h0 edge hedge u' v' hu' hv' hcond' hu'v' x y ↦ ?_,
      fun k hk edge hedge u' v' hcond' hu'v' ↦ ?_⟩
    · simp only [permSVine_vine, permPreVine_edges, Finset.mem_image] at hedge
      rcases hedge with ⟨e₀, he₀, rfl⟩
      simpa [X', permVineCopulaFamily_copula] using hreal.tree0_copula h0 e₀ he₀
        (permVertex σ u') (permVertex σ v') (hmem_back hu') (hmem_back hv') (hcond_back hcond')
        (fun h ↦ hu'v' (permVertex_inj σ h)) x y
    · dsimp only; simp only [permSVine_vine, permPreVine_edges, Finset.mem_image] at hedge
      rcases hedge with ⟨e₀, he₀, rfl⟩
      let D := conditioningSet k.1 e₀; let D' := conditioningSet k.1 (permNode σ.symm e₀)
      let ZD : Ω → (↥D → ℝ) := fun ω d ↦ X ω d.1; let ZD' : Ω → (↥D' → ℝ) := fun ω d ↦ X' ω d.1
      let eD : (↥D → ℝ) ≃ᵐ (↥D' → ℝ) :=
        { toFun := fun z d' ↦ z ⟨permVertex σ d'.1, by
            have hd' := (Finset.ext_iff.mp (conditioningSet_permNode σ.symm e₀) d'.1).mp d'.2
            rcases Finset.mem_image.mp hd' with ⟨d, hd, hdeq⟩; rwa [← hdeq, hpv]⟩
          invFun := fun z' d ↦ z' ⟨permVertex σ.symm d.1, by
            rw [show D' = D.image (permVertex σ.symm) from conditioningSet_permNode σ.symm e₀]
            exact Finset.mem_image_of_mem _ d.2⟩
          left_inv := fun z ↦ funext fun d ↦ congrArg z (Subtype.ext (hpv d.1))
          right_inv := fun z' ↦ funext fun d' ↦
            congrArg z' (Subtype.ext (permVertex_symm_apply σ d'.1))
          measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
          measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
      have hZD_m : Measurable ZD := measurable_pi_iff.mpr fun d ↦ hF_meas _ d.1.2
      have huv_m : Measurable (fun ω ↦ (X ω (permVertex σ u'), X ω (permVertex σ v'))) :=
        (hF_meas _ (permVertex σ u').2).prodMk (hF_meas _ (permVertex σ v').2)
      filter_upwards [condDistrib_map_comap_equiv (μ := μ) huv_m hZD_m measurable_id eD,
        (qmp_symm_comp hZD_m eD).ae (hreal.tree_cond_copula k hk e₀ he₀ (permVertex σ u')
          (permVertex σ v') (hcond_back hcond') (fun h ↦ hu'v' (permVertex_inj σ h)))] with
        xD hxD hprop
      have hcd_eq : condDistrib (fun ω ↦ (X' ω u', X' ω v')) ZD' μ xD =
          condDistrib (fun ω ↦ (X ω (permVertex σ u'), X ω (permVertex σ v')))
            ZD μ (eD.symm xD) := by
        change (condDistrib (id ∘ fun ω ↦ (X ω (permVertex σ u'), X ω (permVertex σ v')))
          (⇑eD ∘ ZD) μ) xD = _ at hxD
        exact hxD.trans (by rw [Kernel.comap_apply, Kernel.map_id])
      rw [hcd_eq, permVineCopulaFamily_copula, Equiv.symm_symm]; exact hprop
  · let eK : (Fin K → ℝ) ≃ᵐ (Fin K → ℝ) :=
      { toFun := fun v j ↦ v (σ j), invFun := fun v j ↦ v (σ.symm j)
        left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp
        measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
        measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ.symm j) }
    exact markov_order_of_equiv μ F hF_meas hModel.markov_order eK

/-! ### 5. `Proposition C.1(iii)`: Disproof of Tree-`≥ 2` Invariance and Sharp All-Tree Repair -/

/-- Bivariate copula reflection rule for flipping sign of coordinate `i` (`MainScript-July.tex`
`eq. (C.1)(iii)` repaired across all tree levels):
applies `survival` if `u.2 = i ∧ v.2 = i`, `flipLeft` if `u.2 = i ∧ v.2 ≠ i`, `flipRight` if
`u.2 ≠ i ∧ v.2 = i`, and leaves `c` unchanged otherwise. -/
def signFlipCopula {K : ℕ} (i : Fin K) (u v : ℤ × Fin K) (c : Copula) : Copula :=
  if u.2 = i then (if v.2 = i then c.survival else c.flipLeft)
  else (if v.2 = i then c.flipRight else c)

/-- Definitional unfolding of `signFlipCopula`. -/
theorem signFlipCopula_def {K : ℕ} (i : Fin K) (u v : ℤ × Fin K) (c : Copula) :
    signFlipCopula i u v c =
      if u.2 = i then (if v.2 = i then c.survival else c.flipLeft)
      else (if v.2 = i then c.flipRight else c) := (rfl)

/-- When neither conditioned coordinate equals `i`, `signFlipCopula` leaves `c` unchanged. -/
@[simp] lemma signFlipCopula_eq_self {K : ℕ} (i : Fin K) {u v : ℤ × Fin K}
    (hu : u.2 ≠ i) (hv : v.2 ≠ i) (c : Copula) : signFlipCopula i u v c = c := by
  simp [signFlipCopula, hu, hv]
/-- When `u.2 = i` and `v.2 ≠ i`, `signFlipCopula` equals `c.flipLeft`. -/
@[simp] lemma signFlipCopula_eq_flipLeft {K : ℕ} (i : Fin K) {u v : ℤ × Fin K}
    (hu : u.2 = i) (hv : v.2 ≠ i) (c : Copula) : signFlipCopula i u v c = c.flipLeft := by
  simp [signFlipCopula, hu, hv]
/-- When `u.2 ≠ i` and `v.2 = i`, `signFlipCopula` equals `c.flipRight`. -/
@[simp] lemma signFlipCopula_eq_flipRight {K : ℕ} (i : Fin K) {u v : ℤ × Fin K}
    (hu : u.2 ≠ i) (hv : v.2 = i) (c : Copula) : signFlipCopula i u v c = c.flipRight := by
  simp [signFlipCopula, hu, hv]
/-- When both conditioned coordinates equal `i`, `signFlipCopula` equals `c.survival`. -/
@[simp] lemma signFlipCopula_eq_survival {K : ℕ} (i : Fin K) {u v : ℤ × Fin K}
    (hu : u.2 = i) (hv : v.2 = i) (c : Copula) : signFlipCopula i u v c = c.survival := by
  simp [signFlipCopula, hu, hv]

/-- Pair-copula family transformed across **all** trees `k : Fin m` under sign-flipping factor
coordinate `i`. -/
def signFlipCopulaFamily {K m : ℕ} {P : PreVine (ℤ × Fin K) m}
    (C : VineCopulaFamily (ℤ × Fin K) P) (i : Fin K) : VineCopulaFamily (ℤ × Fin K) P where
  copula k u v := signFlipCopula i u v (C.copula k u v)
  symm k u v := by
    rw [C.symm k u v]; by_cases hu : u.2 = i <;> by_cases hv : v.2 = i <;>
      simp [hu, hv, Copula.swap_survival, Copula.swap_flipLeft, Copula.swap_flipRight]

/-- Pointwise evaluation of `signFlipCopulaFamily`. -/
@[simp] lemma signFlipCopulaFamily_copula {K m : ℕ} {P : PreVine (ℤ × Fin K) m}
    (C : VineCopulaFamily (ℤ × Fin K) P) (i : Fin K) (k : Fin m) (u v : ℤ × Fin K) :
    (signFlipCopulaFamily C i).copula k u v = signFlipCopula i u v (C.copula k u v) := (rfl)

/-- **Sharp all-tree repair of `Proposition C.1(iii)`**: negating factor coordinate `i` via `S_i`
preserves the S-vine structure `S` and sends `C` to `signFlipCopulaFamily C i`, reflecting the pair
copula on **every** tree `k : Fin ((p + 1) * K - 1)` whenever `u.2 = i` or `v.2 = i`. -/
theorem propC1_part_iii_repair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K p : ℕ} (F : ℤ → Ω → Fin K → ℝ) (S : SVine K p)
    (C : VineCopulaFamily (ℤ × Fin K) S.vine)
    (hModel : IsMarkovianSVineModel μ K p F S C) (i : Fin K) :
    let SMat : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.diagonal (Function.update (fun _ ↦ (1 : ℝ)) i (-1))
    IsMarkovianSVineModel μ K p (fun t ω ↦ SMat *ᵥ F t ω) S (signFlipCopulaFamily C i) := by
  intro SMat
  let e : Fin K → (ℝ ≃ᵐ ℝ) := fun j ↦
    { toFun := fun x ↦ if j = i then -x else x, invFun := fun x ↦ if j = i then -x else x
      left_inv := fun x ↦ by split_ifs <;> simp, right_inv := fun x ↦ by split_ifs <;> simp
      measurable_toFun := Measurable.ite (by by_cases h : j = i <;> simp [h])
        measurable_neg measurable_id
      measurable_invFun := Measurable.ite (by by_cases h : j = i <;> simp [h])
        measurable_neg measurable_id }
  have hF_eq : (fun t ω ↦ SMat *ᵥ F t ω) = fun t ω j ↦ e j (F t ω j) := by
    ext t ω j; simp only [SMat, Matrix.mulVec_diagonal, e]; by_cases hj : j = i <;> simp [hj]
  rw [hF_eq]
  have hti : (signFlipCopulaFamily C i).IsTranslationInvariant := by
    rw [vineCopulaFamily_isTranslationInvariant_def]
    rintro k e he e' he' ⟨tu, ju⟩ ⟨tv, jv⟩ τ hcond huv hcond' hD'
    have hC := (vineCopulaFamily_isTranslationInvariant_def C).mp hModel.transInv_copula
      k e he e' he' (tu, ju) (tv, jv) τ hcond huv hcond' hD'
    simp only [signFlipCopulaFamily_copula, signFlipCopula_def]; rw [hC, shiftVertex_apply]
    simp [shiftVertex_apply]
  refine isMarkovianSVineModel_coordEquiv μ F S C hModel e (signFlipCopulaFamily C i) hti ?_
  intro k u v π _ _ _ hjcdf x y
  have hcop : C.copula k u v = sklarCopula π := eq_sklarCopula_of_jointCdf_eq π hjcdf
  let π' := π.map (Prod.map (e u.2) (e v.2))
  have : NullSingletonClass π'.fst :=
    nullSingletonClass_fst_map_prodMap π (e u.2).measurable (e u.2).injective (e v.2).measurable
  have : NullSingletonClass π'.snd :=
    nullSingletonClass_snd_map_prodMap π (e u.2).measurable (e v.2).measurable (e v.2).injective
  dsimp only; rw [jointCdf_eq_sklarCopula π' x y]; congr 1
  simp only [signFlipCopulaFamily_copula]
  have hanti : StrictAnti (fun x : ℝ ↦ -x) := fun _ _ h ↦ neg_lt_neg h
  have hmono : StrictMono (fun x : ℝ ↦ x) := fun _ _ h ↦ h
  by_cases hu : u.2 = i <;> by_cases hv : v.2 = i
  · rw [signFlipCopula_eq_survival i hu hv, hcop, ← survivalCopula_def]
    exact sklarCopula_map_prodMap_of_strictAnti π
      (by simpa [e, hu] using hanti) (by simpa [e, hv] using hanti)
  · rw [signFlipCopula_eq_flipLeft i hu hv, hcop]
    exact sklarCopula_map_prodMap_of_strictAnti_fst π
      (by simpa [e, hu] using hanti) (by simpa [e, hv] using hmono)
  · rw [signFlipCopula_eq_flipRight i hu hv, hcop]
    exact sklarCopula_map_prodMap_of_strictMono_fst_strictAnti_snd π
      (by simpa [e, hu] using hmono) (by simpa [e, hv] using hanti)
  · rw [signFlipCopula_eq_self i hu hv, hcop]
    exact sklarCopula_map_prodMap π (by simpa [e, hu] using hmono) (by simpa [e, hv] using hmono)

/-! #### Explicit `K = 2, p = 1` Counterexample & Non-Vacuity for `propC1_part_iii_refuted` -/

private def nuU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private lemma isProbabilityMeasure_nuU : IsProbabilityMeasure nuU :=
  ⟨by rw [nuU, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
private lemma nullSingletonClass_nuU : NullSingletonClass nuU := ⟨fun x ↦ by
  rw [nuU, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
private lemma nuU_Iic (x : ℝ) :
    nuU (Set.Iic x) = if x ≤ 0 then 0 else if x ≤ 1 then ENNReal.ofReal x else 1 := by
  rw [nuU, Measure.restrict_apply measurableSet_Iic]
  split_ifs with hx0 hx1
  · exact measure_mono_null (fun t ⟨htx, ht0, _⟩ ↦ le_antisymm (htx.trans hx0) ht0)
      (measure_singleton 0)
  · rw [show Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x from Set.ext fun t ↦
      ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx1⟩⟩,
      Real.volume_Icc, sub_zero]
  · rw [Set.inter_eq_right.mpr (fun t ht ↦ (Set.mem_Icc.mp ht).2.trans (not_le.mp hx1).le),
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
private lemma cdf_nuU_half : cdf nuU (1 / 2) = 1 / 2 := by
  have := isProbabilityMeasure_nuU; rw [cdf_eq_real, measureReal_def, nuU_Iic]; norm_num
private def phiCheck (u v : ℝ) : ℝ :=
  if u ≤ 1 / 2 then if v ≤ 3 / 4 then (2 / 3) * v else 1 / 2 + 2 * (v - 3 / 4)
  else if v ≤ 1 / 4 then 2 * v else 1 / 2 + (2 / 3) * (v - 1 / 4)
private lemma measurable_phiCheck : Measurable (Function.uncurry phiCheck) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) (by fun_prop))
    (Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) (by fun_prop))
private lemma strictMono_phiCheck (u : ℝ) : StrictMono (phiCheck u) := by
  intro v₁ v₂ hlt; dsimp only [phiCheck]
  by_cases hu : u ≤ 1 / 2 <;> simp only [hu, ↓reduceIte]
  · by_cases h1 : v₁ ≤ 3 / 4 <;> by_cases h2 : v₂ ≤ 3 / 4 <;>
      simp only [h1, h2, ↓reduceIte] <;> linarith
  · by_cases h1 : v₁ ≤ 1 / 4 <;> by_cases h2 : v₂ ≤ 1 / 4 <;>
      simp only [h1, h2, ↓reduceIte] <;> linarith

private lemma nuU_phiPiece_Iic {a b c y : ℝ} (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c)
    (hba : b * a = 1 / 2) (hca : c * (1 - a) = 1 / 2) :
    nuU {v | (if v ≤ a then b * v else 1 / 2 + c * (v - a)) ≤ y} =
      if y ≤ 0 then 0 else if y ≤ 1 / 2 then ENNReal.ofReal (y / b)
      else if y ≤ 1 then ENNReal.ofReal (a + (y - 1 / 2) / c) else 1 := by
  have hm : Measurable (fun v : ℝ ↦ if v ≤ a then b * v else 1 / 2 + c * (v - a)) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have ha0 : 0 < a := by nlinarith
  rw [nuU, Measure.restrict_apply (measurableSet_le hm measurable_const)]
  split_ifs with hy0 hyhalf hy1
  · refine measure_mono_null (fun v ⟨hv, hv0, _⟩ ↦ ?_) (measure_singleton 0)
    dsimp only [Set.mem_ofPred_eq] at hv
    by_cases hva : v ≤ a <;> simp only [hva, ↓reduceIte] at hv
    · exact le_antisymm (nonpos_of_mul_nonpos_right (hv.trans hy0) hb) hv0
    · exfalso; have := mul_pos hc (by linarith : 0 < v - a); linarith
  · have hyb : y / b ≤ a := (div_le_iff₀ hb).mpr (by linarith)
    rw [show {v | (if v ≤ a then b * v else 1 / 2 + c * (v - a)) ≤ y} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc 0 (y / b) from Set.ext fun v ↦ ?_, Real.volume_Icc, sub_zero]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hv, hv0, _⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, hvy⟩ ↦ ⟨?_, hv0, by linarith⟩⟩
    · by_cases hva : v ≤ a <;> simp only [hva, ↓reduceIte] at hv
      · exact (le_div_iff₀ hb).mpr (by linarith)
      · exfalso; have := mul_pos hc (by linarith : 0 < v - a); linarith
    · have hva : v ≤ a := hvy.trans hyb
      simp only [hva, ↓reduceIte]; have := (le_div_iff₀ hb).mp hvy; linarith
  · have hyc : (y - 1 / 2) / c ≤ 1 - a := (div_le_iff₀ hc).mpr (by linarith)
    rw [show {v | (if v ≤ a then b * v else 1 / 2 + c * (v - a)) ≤ y} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc 0 (a + (y - 1 / 2) / c) from Set.ext fun v ↦ ?_, Real.volume_Icc, sub_zero]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hv, hv0, _⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, hvy⟩ ↦ ⟨?_, hv0, by linarith⟩⟩
    · by_cases hva : v ≤ a
      · have := div_pos (by linarith : 0 < y - 1 / 2) hc; linarith
      · simp only [hva, ↓reduceIte] at hv
        have := (le_div_iff₀ hc).mpr (by linarith : (v - a) * c ≤ y - 1 / 2); linarith
    · by_cases hva : v ≤ a <;> simp only [hva, ↓reduceIte]
      · nlinarith
      · have := (le_div_iff₀ hc).mp (by linarith : v - a ≤ (y - 1 / 2) / c); linarith
  · rw [Set.inter_eq_right.mpr (fun v hv ↦ by
      rcases Set.mem_Icc.mp hv with ⟨_, hv1⟩; dsimp only [Set.mem_ofPred_eq]
      by_cases hva : v ≤ a <;> simp only [hva, ↓reduceIte] <;> nlinarith [not_le.mp hy1]),
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma nuU_phiCheck_Iic (u y : ℝ) :
    nuU {v | phiCheck u v ≤ y} =
      if u ≤ 1 / 2 then
        if y ≤ 0 then 0 else if y ≤ 1 / 2 then ENNReal.ofReal (3 / 2 * y)
        else if y ≤ 1 then ENNReal.ofReal (1 / 2 + y / 2) else 1
      else
        if y ≤ 0 then 0 else if y ≤ 1 / 2 then ENNReal.ofReal (1 / 2 * y)
        else if y ≤ 1 then ENNReal.ofReal (3 / 2 * y - 1 / 2) else 1 := by
  by_cases hu : u ≤ 1 / 2 <;> simp only [hu, ↓reduceIte]
  · rw [show {v | phiCheck u v ≤ y} =
        {v | (if v ≤ 3 / 4 then 2 / 3 * v else 1 / 2 + 2 * (v - 3 / 4)) ≤ y} from
        Set.ext fun v ↦ by simp only [Set.mem_ofPred_eq, phiCheck, hu, ↓reduceIte],
      nuU_phiPiece_Iic (a := 3 / 4) (b := 2 / 3) (c := 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    split_ifs <;> first | rfl | (congr 1; ring)
  · rw [show {v | phiCheck u v ≤ y} =
        {v | (if v ≤ 1 / 4 then 2 * v else 1 / 2 + 2 / 3 * (v - 1 / 4)) ≤ y} from
        Set.ext fun v ↦ by simp only [Set.mem_ofPred_eq, phiCheck, hu, ↓reduceIte],
      nuU_phiPiece_Iic (a := 1 / 4) (b := 2) (c := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    split_ifs <;> first | rfl | (congr 1; ring)

private lemma nuU_lintegral_split_half (f : ℝ → ℝ≥0∞) (cL cR : ℝ≥0∞)
    (hfL : ∀ u ≤ (1 / 2 : ℝ), f u = cL) (hfR : ∀ u, ¬ u ≤ (1 / 2 : ℝ) → f u = cR) :
    ∫⁻ u, f u ∂nuU = ENNReal.ofReal (1 / 2) * cL + ENNReal.ofReal (1 / 2) * cR := by
  have := isProbabilityMeasure_nuU
  have hhalf : nuU (Set.Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by rw [nuU_Iic]; norm_num
  have hcomp : nuU (Set.Iic (1 / 2 : ℝ))ᶜ = ENNReal.ofReal (1 / 2) := by
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hhalf,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [← lintegral_add_compl f measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic hfL,
    setLIntegral_congr_fun measurableSet_Iic.compl hfR, setLIntegral_const, setLIntegral_const,
    hhalf, hcomp, mul_comm cL, mul_comm cR]

private lemma map_phiCheck_nuU : (nuU.prod nuU).map (Function.uncurry phiCheck) = nuU := by
  have := isProbabilityMeasure_nuU; apply Measure.eq_of_cdf; ext y
  suffices h : ((nuU.prod nuU).map (Function.uncurry phiCheck)) (Set.Iic y) = nuU (Set.Iic y) by
    rw [← ENNReal.toReal_ofReal (cdf_nonneg _ y), ofReal_cdf, h, ← ofReal_cdf nuU y,
      ENNReal.toReal_ofReal (cdf_nonneg _ y)]
  rw [Measure.map_apply measurable_phiCheck measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage measurable_phiCheck)]
  have h0h : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1h : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  rw [nuU_lintegral_split_half _ (nuU {v | phiCheck 0 v ≤ y}) (nuU {v | phiCheck 1 v ≤ y})
      (fun u hu ↦ by simp only [Set.preimage, Set.mem_Iic]; change nuU {v | phiCheck u v ≤ y} = _
                     rw [nuU_phiCheck_Iic, nuU_phiCheck_Iic]; simp only [hu, h0h, ↓reduceIte])
      (fun u hu ↦ by simp only [Set.preimage, Set.mem_Iic]; change nuU {v | phiCheck u v ≤ y} = _
                     rw [nuU_phiCheck_Iic, nuU_phiCheck_Iic]; simp only [hu, h1h, ↓reduceIte]),
    nuU_phiCheck_Iic, nuU_phiCheck_Iic, nuU_Iic]
  simp only [h0h, h1h, ↓reduceIte]
  by_cases hy0 : y ≤ 0
  · simp [hy0]
  · by_cases hyhalf : y ≤ 1 / 2
    · simp only [hy0, ↓reduceIte, hyhalf, show y ≤ 1 by linarith]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]; congr 1; ring
    · by_cases hy1 : y ≤ 1
      · simp only [hy0, ↓reduceIte, hyhalf, hy1]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      · simp only [hy0, ↓reduceIte, hyhalf, hy1, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private def piChecker : Measure (ℝ × ℝ) :=
  (nuU.prod nuU).map (fun p : ℝ × ℝ ↦ (phiCheck p.1 p.2, p.1))
private lemma measurable_checkerPair : Measurable (fun p : ℝ × ℝ ↦ (phiCheck p.1 p.2, p.1)) :=
  measurable_phiCheck.prodMk measurable_fst
private lemma piChecker_isProbabilityMeasure : IsProbabilityMeasure piChecker := by
  have := isProbabilityMeasure_nuU; dsimp [piChecker]; infer_instance
private lemma piChecker_fst : piChecker.fst = nuU := by
  have := isProbabilityMeasure_nuU
  rw [piChecker, Measure.fst, Measure.map_map measurable_fst measurable_checkerPair]
  exact map_phiCheck_nuU
private lemma piChecker_snd : piChecker.snd = nuU := by
  have := isProbabilityMeasure_nuU
  rw [piChecker, Measure.snd, Measure.map_map measurable_snd measurable_checkerPair]
  change (nuU.prod nuU).map Prod.fst = nuU; simp
private lemma piChecker_null_fst : NullSingletonClass piChecker.fst :=
  piChecker_fst ▸ nullSingletonClass_nuU
private lemma piChecker_null_snd : NullSingletonClass piChecker.snd :=
  piChecker_snd ▸ nullSingletonClass_nuU
private def cChecker : Copula :=
  @sklarCopula piChecker piChecker_isProbabilityMeasure piChecker_null_fst piChecker_null_snd

private lemma cChecker_half_half : cChecker ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ = 3 / 8 := by
  have := piChecker_isProbabilityMeasure; have := piChecker_null_fst
  have := piChecker_null_snd; have := isProbabilityMeasure_nuU
  have hrep := @jointCdf_eq_sklarCopula piChecker piChecker_isProbabilityMeasure
    piChecker_null_fst piChecker_null_snd (1 / 2) (1 / 2)
  rw [show cdfUnit piChecker.fst (1 / 2) = ⟨1 / 2, by norm_num⟩ from
      Subtype.ext (by rw [coe_cdfUnit, piChecker_fst, cdf_nuU_half]),
    show cdfUnit piChecker.snd (1 / 2) = ⟨1 / 2, by norm_num⟩ from
      Subtype.ext (by rw [coe_cdfUnit, piChecker_snd, cdf_nuU_half])] at hrep
  rw [show cChecker ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ =
      jointCdf piChecker (1 / 2) (1 / 2) from hrep.symm, jointCdf_def, measureReal_def, piChecker,
    Measure.map_apply measurable_checkerPair (measurableSet_Iic.prod measurableSet_Iic),
    Measure.prod_apply ((measurableSet_Iic.prod measurableSet_Iic).preimage measurable_checkerPair),
    nuU_lintegral_split_half _ (ENNReal.ofReal (3 / 4)) 0
      (fun u hu ↦ by
        rw [show Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ (phiCheck p.1 p.2, p.1)) ⁻¹'
            (Set.Iic (1 / 2) ×ˢ Set.Iic (1 / 2))) = {v | phiCheck u v ≤ 1 / 2} from Set.ext fun v ↦
            by simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq,
              and_iff_left hu], nuU_phiCheck_Iic]; simp only [hu, ↓reduceIte]; norm_num)
      (fun u hu ↦ by
        rw [show Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ (phiCheck p.1 p.2, p.1)) ⁻¹'
            (Set.Iic (1 / 2) ×ˢ Set.Iic (1 / 2))) = ∅ from Set.ext fun v ↦ by
            simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_empty_iff_false,
              iff_false, not_and]; exact fun _ ↦ hu, measure_empty]),
    mul_zero, add_zero, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private abbrev OmegaC : Type := ℤ × Bool → ℝ
private def muC : Measure OmegaC := Measure.infinitePi (fun _ : ℤ × Bool ↦ nuU)
private lemma isProbabilityMeasure_muC : IsProbabilityMeasure muC := by
  have := isProbabilityMeasure_nuU; dsimp [muC]; infer_instance
private lemma iIndepFun_muC : iIndepFun (fun (tb : ℤ × Bool) (ω : OmegaC) ↦ ω tb) muC :=
  let _ := isProbabilityMeasure_nuU
  iIndepFun_infinitePi (P := fun _ : ℤ × Bool ↦ nuU) (fun _ ↦ measurable_id)
private lemma map_eval_muC (tb : ℤ × Bool) : muC.map (fun ω : OmegaC ↦ ω tb) = nuU :=
  let _ := isProbabilityMeasure_nuU; Measure.infinitePi_map_eval _ tb

private lemma condDistrib_of_indepFun_comp {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [StandardBorelSpace δ] [Nonempty δ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → β} {W : Ω → α} (hZ : Measurable Z) (hW : Measurable W) (hZW : IndepFun Z W μ)
    {h : β → γ} (hh : Measurable h) {φ : γ → α → δ} (hφ : Measurable (Function.uncurry φ)) :
    ∀ᵐ z ∂(μ.map Z), condDistrib (fun ω ↦ φ (h (Z ω)) (W ω)) Z μ z = (μ.map W).map (φ (h z)) := by
  let κ := (Kernel.deterministic h hh ×ₖ Kernel.const β (μ.map W)).map (Function.uncurry φ)
  have hκ (b : β) : κ b = (μ.map W).map (φ (h b)) := by
    have hφb : Measurable (φ (h b)) := hφ.comp (measurable_const.prodMk measurable_id)
    ext s hs
    rw [Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.map_apply hφ hs, Measure.prod_apply (hs.preimage hφ),
      lintegral_dirac' _ (measurable_measure_prodMk_left (hs.preimage hφ)),
      Measure.map_apply hφb hs]; rfl
  have hcd : condDistrib (fun ω ↦ φ (h (Z ω)) (W ω)) Z μ =ᵐ[μ.map Z] κ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ
      (hφ.comp ((hh.comp hZ).prodMk hW)) ?_
    ext s hs; rw [Measure.compProd_apply hs]
    have hm_pair : Measurable (fun p : β × α ↦ (p.1, φ (h p.1) p.2)) :=
      measurable_fst.prodMk (hφ.comp ((hh.comp measurable_fst).prodMk measurable_snd))
    have hmap_pair : μ.map (fun ω ↦ (Z ω, φ (h (Z ω)) (W ω))) =
        ((μ.map Z).prod (μ.map W)).map (fun p : β × α ↦ (p.1, φ (h p.1) p.2)) := by
      rw [show (fun ω ↦ (Z ω, φ (h (Z ω)) (W ω))) =
          (fun p : β × α ↦ (p.1, φ (h p.1) p.2)) ∘ (fun ω ↦ (Z ω, W ω)) from rfl,
        ← Measure.map_map hm_pair (hZ.prodMk hW),
        hZW.map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable]
    change (μ.map (fun ω ↦ (Z ω, φ (h (Z ω)) (W ω)))) s = _
    rw [hmap_pair, Measure.map_apply hm_pair hs, Measure.prod_apply (hs.preimage hm_pair)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change (μ.map W) (Prod.mk z ⁻¹' ((fun p : β × α ↦ (p.1, φ (h p.1) p.2)) ⁻¹' s)) =
      κ z (Prod.mk z ⁻¹' s)
    have hφz : Measurable (φ (h z)) := hφ.comp (measurable_const.prodMk measurable_id)
    rw [hκ z, Measure.map_apply hφz (measurable_prodMk_left hs)]; rfl
  filter_upwards [hcd] with z hz; rw [hz, hκ z]

private def F_check (t : ℤ) (ω : OmegaC) : Fin 2 → ℝ :=
  ![ω (t, false), phiCheck (ω (t - 1, false)) (ω (t, true))]

private lemma measurable_F_check (t : ℤ) (j : Fin 2) : Measurable (fun ω ↦ F_check t ω j) := by
  fin_cases j
  · exact measurable_pi_apply (t, false)
  · change Measurable
      (Function.uncurry phiCheck ∘ fun ω : OmegaC ↦ (ω (t - 1, false), ω (t, true)))
    exact measurable_phiCheck.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private lemma map_F_check (t : ℤ) (j : Fin 2) : muC.map (fun ω ↦ F_check t ω j) = nuU := by
  have := isProbabilityMeasure_nuU; have := isProbabilityMeasure_muC
  fin_cases j
  · exact map_eval_muC (t, false)
  · have hind : IndepFun (fun ω : OmegaC ↦ ω (t - 1, false))
        (fun ω : OmegaC ↦ ω (t, true)) muC := iIndepFun_muC.indepFun (by simp)
    have hpair : muC.map (fun ω : OmegaC ↦ (ω (t - 1, false), ω (t, true))) = nuU.prod nuU := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        (measurable_pi_apply _).aemeasurable, map_eval_muC, map_eval_muC]
    change muC.map (Function.uncurry phiCheck ∘ fun ω ↦ (ω (t - 1, false), ω (t, true))) = nuU
    rw [← Measure.map_map measurable_phiCheck
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)), hpair, map_phiCheck_nuU]

private def vSupp (t₀ : ℤ) (v : ℤ × Fin 2) : Finset (ℤ × Bool) :=
  if v.2 = 0 then {(t₀ + v.1, false)} else {(t₀ + v.1 - 1, false), (t₀ + v.1, true)}

private def vEval (t₀ : ℤ) (v : ℤ × Fin 2) (z : ↥(vSupp t₀ v) → ℝ) : ℝ :=
  if hv : v.2 = 0 then z ⟨(t₀ + v.1, false), by simp [vSupp, hv]⟩
  else phiCheck (z ⟨(t₀ + v.1 - 1, false), by simp [vSupp, hv]⟩)
    (z ⟨(t₀ + v.1, true), by simp [vSupp, hv]⟩)

private lemma measurable_vEval (t₀ : ℤ) (v : ℤ × Fin 2) : Measurable (vEval t₀ v) := by
  have hπv (tb : ↥(vSupp t₀ v)) : Measurable (fun z : ↥(vSupp t₀ v) → ℝ ↦ z tb) :=
    measurable_pi_apply tb
  by_cases hv : v.2 = 0
  · rw [show vEval t₀ v = fun z ↦ z ⟨(t₀ + v.1, false), by simp [vSupp, hv]⟩ from
      funext fun z ↦ by simp [vEval, hv]]; exact hπv _
  · rw [show vEval t₀ v = fun z ↦ phiCheck (z ⟨(t₀ + v.1 - 1, false), by simp [vSupp, hv]⟩)
        (z ⟨(t₀ + v.1, true), by simp [vSupp, hv]⟩) from funext fun z ↦ by simp [vEval, hv]]
    exact measurable_phiCheck.comp ((hπv _).prodMk (hπv _))

private lemma vEval_apply (t₀ : ℤ) (v : ℤ × Fin 2) (ω : OmegaC) :
    vEval t₀ v (fun tb ↦ ω tb.1) = F_check (t₀ + v.1) ω v.2 := by
  rcases v with ⟨tv, jv⟩; fin_cases jv <;> simp [vEval, F_check]

private lemma indepFun_F_check_of_disjoint (t₀ : ℤ) {u v : ℤ × Fin 2}
    (hdisj : Disjoint (vSupp t₀ u) (vSupp t₀ v)) :
    IndepFun (fun ω ↦ F_check (t₀ + u.1) ω u.2) (fun ω ↦ F_check (t₀ + v.1) ω v.2) muC := by
  have := isProbabilityMeasure_muC
  simpa only [Function.comp_def, vEval_apply] using (iIndepFun_muC.indepFun_finset (vSupp t₀ u)
    (vSupp t₀ v) hdisj measurable_pi_apply).comp (measurable_vEval t₀ u) (measurable_vEval t₀ v)

private lemma indepFun_ZD_finset_of_disjoint {α : Type*} [MeasurableSpace α] (t₀ : ℤ)
    (D : Finset (ℤ × Fin 2)) (S : Finset (ℤ × Bool))
    (hdisj : Disjoint (D.biUnion (vSupp t₀)) S) {f : (↥S → ℝ) → α} (hf : Measurable f) :
    IndepFun (fun ω (d : ↥D) ↦ F_check (t₀ + d.1.1) ω d.1.2)
      (fun ω ↦ f fun s ↦ ω s.1) muC := by
  have := isProbabilityMeasure_muC
  let fD : (↥(D.biUnion (vSupp t₀)) → ℝ) → (↥D → ℝ) := fun z d ↦
    vEval t₀ d.1 (fun tb ↦ z ⟨tb.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, tb.2⟩⟩)
  have hfD : Measurable fD := measurable_pi_iff.mpr fun _ ↦
    (measurable_vEval t₀ _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  simpa only [Function.comp_def, fD, vEval_apply] using
    (iIndepFun_muC.indepFun_finset _ _ hdisj measurable_pi_apply).comp hfD hf

private lemma indepFun_pair_ZD_of_disjoint (t₀ : ℤ) (u v : ℤ × Fin 2) (D : Finset (ℤ × Fin 2))
    (hdisj : Disjoint (vSupp t₀ u ∪ vSupp t₀ v) (D.biUnion (vSupp t₀))) :
    IndepFun (fun ω ↦ (F_check (t₀ + u.1) ω u.2, F_check (t₀ + v.1) ω v.2))
      (fun ω (d : ↥D) ↦ F_check (t₀ + d.1.1) ω d.1.2) muC := by
  let fL : (↥(vSupp t₀ u ∪ vSupp t₀ v) → ℝ) → ℝ × ℝ := fun z ↦
    (vEval t₀ u (fun tb ↦ z ⟨tb.1, Finset.mem_union_left _ tb.2⟩),
     vEval t₀ v (fun tb ↦ z ⟨tb.1, Finset.mem_union_right _ tb.2⟩))
  have hfL : Measurable fL :=
    ((measurable_vEval t₀ u).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).prodMk
      ((measurable_vEval t₀ v).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  simpa only [fL, vEval_apply] using (indepFun_ZD_finset_of_disjoint t₀ D _ hdisj.symm hfL).symm

private abbrev PairCondOK (π : Measure (ℝ × ℝ)) (c : Copula) : Prop :=
  NullSingletonClass π.fst ∧ NullSingletonClass π.snd ∧
    ∀ x y : ℝ, jointCdf π x y = c (cdfUnit π.fst x) (cdfUnit π.snd y)
private lemma jointCdf_prod_indep (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (x y : ℝ) :
    jointCdf (μ₁.prod μ₂) x y = Copula.indep (cdfUnit μ₁ x) (cdfUnit μ₂ y) := by
  rw [jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit]
private lemma jointCdf_map_swap_sklar (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointCdf (π.map Prod.swap) x y = (sklarCopula π).swap
      (cdfUnit (π.map Prod.swap).fst x) (cdfUnit (π.map Prod.swap).snd y) := by
  have hfst : (π.map Prod.swap).fst = π.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]; rfl
  have hsnd : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_swap]; rfl
  have hswap : jointCdf (π.map Prod.swap) x y = jointCdf π y x := by
    rw [jointCdf_def, jointCdf_def, measureReal_def, measureReal_def,
      Measure.map_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic),
      show Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x from
        Set.ext fun ⟨a, b⟩ ↦ by simp [and_comm]]
  rw [hswap, hfst, hsnd, Copula.swap_apply, jointCdf_eq_sklarCopula]
private lemma tree_cond_copula_swap {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y₁ Y₂ : Ω → ℝ} {Z : Ω → β}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) (hZ : Measurable Z) {c : Copula}
    (h : ∀ᵐ z ∂(μ.map Z), PairCondOK (condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z μ z) c) :
    ∀ᵐ z ∂(μ.map Z), PairCondOK (condDistrib (fun ω ↦ (Y₂ ω, Y₁ ω)) Z μ z) c.swap := by
  filter_upwards [h, condDistrib_map_comap_equiv (μ := μ) (hY₁.prodMk hY₂) hZ measurable_swap
    (MeasurableEquiv.refl β)] with z ⟨hns1, hns2, hj⟩ hz
  have hz' : condDistrib (fun ω ↦ (Y₂ ω, Y₁ ω)) Z μ z =
      (condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z μ z).map Prod.swap :=
    hz.trans (by rw [Kernel.comap_apply, Kernel.map_apply _ measurable_swap]; rfl)
  have hfst : (condDistrib (fun ω ↦ (Y₂ ω, Y₁ ω)) Z μ z).fst =
      (condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z μ z).snd := by
    rw [hz', Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hsnd : (condDistrib (fun ω ↦ (Y₂ ω, Y₁ ω)) Z μ z).snd =
      (condDistrib (fun ω ↦ (Y₁ ω, Y₂ ω)) Z μ z).fst := by
    rw [hz', Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
  refine ⟨hfst ▸ hns2, hsnd ▸ hns1, fun x y ↦ ?_⟩
  have := hns1; have := hns2
  rw [hz', jointCdf_map_swap_sklar, ← eq_sklarCopula_of_jointCdf_eq _ hj, ← hz']
private lemma conditionedVerts_zero_mk {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    conditionedVerts 0 (s(a, b) : VNode α 1) = {a, b} := by
  rw [conditionedVerts_def, conditioningSet_mk, completeUnion_succ, completeUnion_zero,
    completeUnion_zero]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
    Finset.mem_insert]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb, hab, hab.symm]
private lemma eq_or_eq_of_pair_eq {α : Type*} [DecidableEq α] {u v a b : α}
    (h : ({u, v} : Finset α) = {a, b}) (huv : u ≠ v) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hu : u ∈ ({a, b} : Finset α) := h ▸ Finset.mem_insert_self u {v}
  have hv : v ∈ ({a, b} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
private lemma map_F_check_pair_11_00 (t₀ : ℤ) :
    muC.map (fun ω ↦ (F_check (t₀ + 1) ω 1, F_check (t₀ + 0) ω 0)) = piChecker := by
  have := isProbabilityMeasure_nuU; have := isProbabilityMeasure_muC
  have hind : IndepFun (fun ω : OmegaC ↦ ω (t₀, false))
      (fun ω : OmegaC ↦ ω (t₀ + 1, true)) muC := iIndepFun_muC.indepFun (by simp)
  have hp : muC.map (fun ω : OmegaC ↦ (ω (t₀, false), ω (t₀ + 1, true))) = nuU.prod nuU := by
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (measurable_pi_apply _).aemeasurable, map_eval_muC, map_eval_muC]
  rw [show (fun ω ↦ (F_check (t₀ + 1) ω 1, F_check (t₀ + 0) ω 0)) =
      (fun p : ℝ × ℝ ↦ (phiCheck p.1 p.2, p.1)) ∘
        fun ω : OmegaC ↦ (ω (t₀, false), ω (t₀ + 1, true)) from by
        funext ω; ext <;> simp [F_check, add_sub_cancel_right],
    ← Measure.map_map measurable_checkerPair
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)), hp]; rfl
private def checkerCopulaFamily : VineCopulaFamily (ℤ × Fin 2) svineTable1.vine where
  copula k u v :=
    if k.1 = 1 ∧ u.2 = 1 ∧ v.2 = 0 ∧ u.1 = v.1 + 1 then cChecker
    else if k.1 = 1 ∧ u.2 = 0 ∧ v.2 = 1 ∧ v.1 = u.1 + 1 then cChecker.swap
    else Copula.indep
  symm k u v := by
    by_cases hk : k.1 = 1
    · rcases u with ⟨tu, ju⟩; rcases v with ⟨tv, jv⟩
      fin_cases ju <;> fin_cases jv <;> simp only [hk, true_and, Fin.isValue] <;>
        split_ifs <;> simp [Copula.swap_indep, Copula.swap_swap] at * <;> omega
    · simp [hk, Copula.swap_indep]

private lemma checkerModel_isMarkovianSVineModel :
    @IsMarkovianSVineModel OmegaC _ muC isProbabilityMeasure_muC
      2 1 F_check svineTable1 checkerCopulaFamily := by
  have := isProbabilityMeasure_nuU; have := isProbabilityMeasure_muC; have := nullSingletonClass_nuU
  have := piChecker_isProbabilityMeasure; have := piChecker_null_fst; have := piChecker_null_snd
  refine ⟨?_, fun t₀ ↦ ?_, fun t ↦ ?_⟩
  · rw [vineCopulaFamily_isTranslationInvariant_def]; rintro k _ _ _ _ ⟨tu, ju⟩ ⟨tv, jv⟩ τ _ _ _ _
    simp only [checkerCopulaFamily, shiftVertex_apply]
    have h1 : tu + τ = tv + τ + 1 ↔ tu = tv + 1 := by omega
    have h2 : tv + τ = tu + τ + 1 ↔ tv = tu + 1 := by omega
    by_cases hk : k.1 = 1 <;> fin_cases ju <;> fin_cases jv <;> simp [hk, h1, h2]
  · let X : OmegaC → (ℤ × Fin 2) → ℝ := fun ω v ↦ F_check (t₀ + v.1) ω v.2
    have hX_pair_disj {u v : ℤ × Fin 2} (hdisj : Disjoint (vSupp t₀ u) (vSupp t₀ v)) :
        muC.map (fun ω ↦ (X ω u, X ω v)) = nuU.prod nuU := by
      rw [(indepFun_F_check_of_disjoint t₀ hdisj).map_prod_eq_prod_map_map
        (measurable_F_check _ _).aemeasurable (measurable_F_check _ _).aemeasurable,
        map_F_check, map_F_check]
    refine ⟨fun v _ ↦ measurable_F_check _ _,
      fun v _ ↦ by rw [map_F_check]; exact nullSingletonClass_nuU,
      fun h0 edge hedge u v _ _ hcond huv x y ↦ ?_, fun k hk edge hedge u v hcond huv ↦ ?_⟩
    · have hdisj : Disjoint (vSupp t₀ u) (vSupp t₀ v) := by
        rw [svineTable1_edges0] at hedge; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hedge
        rcases hedge with rfl | rfl | rfl
        · rw [conditionedVerts_zero_mk (by decide)] at hcond
          rcases eq_or_eq_of_pair_eq hcond.symm huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vSupp]
        · rw [conditionedVerts_zero_mk (by decide)] at hcond
          rcases eq_or_eq_of_pair_eq hcond.symm huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vSupp]
        · rw [conditionedVerts_zero_mk (by decide)] at hcond
          rcases eq_or_eq_of_pair_eq hcond.symm huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            { simp [vSupp]; omega }
      rw [hX_pair_disj hdisj, map_F_check, map_F_check,
        show checkerCopulaFamily.copula ⟨0, h0⟩ u v = Copula.indep by simp [checkerCopulaFamily]]
      exact jointCdf_prod_indep nuU nuU x y
    · dsimp only
      let D := conditioningSet k.1 edge; let ZD : OmegaC → (↥D → ℝ) := fun ω d ↦ X ω d.1
      have hZD_m : Measurable ZD := measurable_pi_iff.mpr fun d ↦ measurable_F_check _ _
      have huv_m (a b : ℤ × Fin 2) : Measurable (fun ω ↦ (X ω a, X ω b)) :=
        (measurable_F_check _ _).prodMk (measurable_F_check _ _)
      fin_cases k
      · simp at hk
      · rw [svineTable1_edges1] at hedge; simp only [Finset.mem_insert,
        Finset.mem_singleton] at hedge
        rcases hedge with rfl | rfl
        · have hcv := hcond.symm.trans svineTable1_cond.1
          have hD_eq : D = {((1 : ℤ), (0 : Fin 2))} := svineTable1_cond.2.1
          have hdisj : Disjoint (vSupp t₀ (1, 1) ∪ vSupp t₀ (0, 0)) (D.biUnion (vSupp t₀)) := by
            rw [hD_eq, Finset.singleton_biUnion]; simp [vSupp, Finset.disjoint_singleton_right]
          have h_11_00 : ∀ᵐ xD ∂(muC.map ZD), PairCondOK
              (condDistrib (fun ω ↦ (X ω (1, 1), X ω (0, 0))) ZD muC xD) cChecker := by
            filter_upwards [condDistrib_ae_eq_const_of_indepFun (huv_m (1, 1) (0, 0)) hZD_m
              (indepFun_pair_ZD_of_disjoint t₀ (1, 1) (0, 0) D hdisj)] with xD hxD
            rw [hxD, map_F_check_pair_11_00 t₀]
            exact ⟨piChecker_null_fst, piChecker_null_snd, fun x y ↦
              @jointCdf_eq_sklarCopula piChecker piChecker_isProbabilityMeasure
                piChecker_null_fst piChecker_null_snd x y⟩
          rcases eq_or_eq_of_pair_eq hcv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [show checkerCopulaFamily.copula ⟨1, by omega⟩ (1, 1) (0, 0) = cChecker by
              simp [checkerCopulaFamily]]; exact h_11_00
          · rw [show checkerCopulaFamily.copula ⟨1, by omega⟩ (0, 0) (1, 1) = cChecker.swap by
              simp [checkerCopulaFamily]]
            exact tree_cond_copula_swap (measurable_F_check _ _) (measurable_F_check _ _)
              hZD_m h_11_00
        · have hcv := hcond.symm.trans svineTable1_cond.2.2.1
          have hD_eq : D = {((0 : ℤ), (0 : Fin 2))} := svineTable1_cond.2.2.2.1
          have hcop : checkerCopulaFamily.copula ⟨1, by omega⟩ u v = Copula.indep := by
            rcases eq_or_eq_of_pair_eq hcv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [checkerCopulaFamily]
          have hdisj_ZD : Disjoint (vSupp t₀ u ∪ vSupp t₀ v) (D.biUnion (vSupp t₀)) := by
            rw [hD_eq, Finset.singleton_biUnion]
            rcases eq_or_eq_of_pair_eq hcv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp [vSupp, Finset.disjoint_singleton_right]; omega)
          have hdisj_uv : Disjoint (vSupp t₀ u) (vSupp t₀ v) := by
            rcases eq_or_eq_of_pair_eq hcv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp [vSupp]; omega)
          filter_upwards [condDistrib_ae_eq_const_of_indepFun (huv_m u v) hZD_m
            (indepFun_pair_ZD_of_disjoint t₀ u v D hdisj_ZD)] with xD hxD
          rw [hxD, hX_pair_disj hdisj_uv, hcop]
          exact ⟨by rw [Measure.fst_prod]; exact nullSingletonClass_nuU,
            by rw [Measure.snd_prod]; exact nullSingletonClass_nuU,
            fun x y ↦ by rw [Measure.fst_prod, Measure.snd_prod]; exact jointCdf_prod_indep _ _ x y⟩
      · rw [svineTable1_edges2, Finset.mem_singleton] at hedge; subst hedge
        have hcv := hcond.symm.trans svineTable1_cond.2.2.2.2.1
        have hD_eq : D = {((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))} :=
          svineTable1_cond.2.2.2.2.2
        have hmem00 : ((0 : ℤ), (0 : Fin 2)) ∈ D := by rw [hD_eq]; simp
        let W : OmegaC → ℝ × (ℝ × ℝ) :=
          fun ω ↦ (ω (t₀ + 1, true), (ω (t₀ - 1, false), ω (t₀, true)))
        have hW_m : Measurable W :=
          (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
        have hW12 : IndepFun (fun ω : OmegaC ↦ ω (t₀ + 1, true))
            (fun ω : OmegaC ↦ (ω (t₀ - 1, false), ω (t₀, true))) muC := by
          let S₁ : Finset (ℤ × Bool) := {(t₀ + 1, true)}
          let S₂ : Finset (ℤ × Bool) := {(t₀ - 1, false), (t₀, true)}
          exact (iIndepFun_muC.indepFun_finset S₁ S₂ (by simp [S₁, S₂]) measurable_pi_apply).comp
            (measurable_pi_apply (⟨(t₀ + 1, true), by simp [S₁]⟩ : ↥S₁))
            ((measurable_pi_apply (⟨(t₀ - 1, false), by simp [S₂]⟩ : ↥S₂)).prodMk
              (measurable_pi_apply (⟨(t₀, true), by simp [S₂]⟩ : ↥S₂)))
        have hmapW : muC.map W = nuU.prod (nuU.prod nuU) := by
          have hW2 : IndepFun (fun ω : OmegaC ↦ ω (t₀ - 1, false))
              (fun ω : OmegaC ↦ ω (t₀, true)) muC := iIndepFun_muC.indepFun (by simp)
          change muC.map (fun ω ↦ (ω (t₀ + 1, true), (ω (t₀ - 1, false), ω (t₀, true)))) = _
          rw [hW12.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
              ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable, map_eval_muC,
            hW2.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
              (measurable_pi_apply _).aemeasurable, map_eval_muC, map_eval_muC]
        have hZW : IndepFun ZD W muC := by
          let S_W : Finset (ℤ × Bool) := {(t₀ + 1, true), (t₀ - 1, false), (t₀, true)}
          let fW : (↥S_W → ℝ) → ℝ × (ℝ × ℝ) := fun z ↦
            (z ⟨(t₀ + 1, true), by simp [S_W]⟩,
             (z ⟨(t₀ - 1, false), by simp [S_W]⟩, z ⟨(t₀, true), by simp [S_W]⟩))
          exact indepFun_ZD_finset_of_disjoint t₀ D S_W
            (by rw [hD_eq]; simp [vSupp, S_W]; omega) (f := fW)
            ((measurable_pi_apply _).prodMk
              ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
        let hproj : (↥D → ℝ) → ℝ := fun z ↦ z ⟨(0, 0), hmem00⟩
        let φ : ℝ → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun c p ↦ (phiCheck c p.1, phiCheck p.2.1 p.2.2)
        have hφ_m : Measurable (Function.uncurry φ) :=
          (measurable_phiCheck.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
            |>.prodMk (measurable_phiCheck.comp (measurable_snd.comp measurable_snd))
        have hfun : (fun ω ↦ (X ω (1, 1), X ω (0, 1))) = fun ω ↦ φ (hproj (ZD ω)) (W ω) := by
          funext ω; ext <;> simp [φ, hproj, ZD, X, F_check, W, add_sub_cancel_right]
        have h_11_01 : ∀ᵐ xD ∂(muC.map ZD), PairCondOK
            (condDistrib (fun ω ↦ (X ω (1, 1), X ω (0, 1))) ZD muC xD) Copula.indep := by
          filter_upwards [hfun ▸ condDistrib_of_indepFun_comp hZD_m hW_m hZW
            (measurable_pi_apply _) hφ_m] with xD hxD
          have hm1 : Measurable (phiCheck (hproj xD)) :=
            measurable_phiCheck.comp (measurable_const.prodMk measurable_id)
          have : IsProbabilityMeasure (nuU.map (phiCheck (hproj xD))) :=
            ⟨by rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
          have hmap_xD : (muC.map W).map (φ (hproj xD)) =
              (nuU.map (phiCheck (hproj xD))).prod nuU := by
            rw [hmapW, show φ (hproj xD) =
                Prod.map (phiCheck (hproj xD)) (Function.uncurry phiCheck) from rfl,
              ← Measure.map_prod_map _ _ hm1 measurable_phiCheck, map_phiCheck_nuU]
          have hns1 : NullSingletonClass (nuU.map (phiCheck (hproj xD))) :=
            nullSingletonClass_map_inj
              (strictMono_phiCheck _).monotone.measurable (strictMono_phiCheck _).injective
          rw [hxD, hmap_xD]
          exact ⟨by rw [Measure.fst_prod]; exact hns1,
            by rw [Measure.snd_prod]; exact nullSingletonClass_nuU,
            fun x y ↦ by rw [Measure.fst_prod, Measure.snd_prod]; exact jointCdf_prod_indep _ _ x y⟩
        rcases eq_or_eq_of_pair_eq hcv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show checkerCopulaFamily.copula ⟨2, by omega⟩ (1, 1) (0, 1) = Copula.indep by
            simp [checkerCopulaFamily]]; exact h_11_01
        · rw [show checkerCopulaFamily.copula ⟨2, by omega⟩ (0, 1) (1, 1) = Copula.indep.swap by
            simp [checkerCopulaFamily, Copula.swap_indep]]
          exact tree_cond_copula_swap (measurable_F_check _ _) (measurable_F_check _ _)
            hZD_m h_11_01
  · dsimp only
    let past : OmegaC → ({s : ℤ // s < t} → Fin 2 → ℝ) := fun ω s ↦ F_check s.1 ω
    let recent : OmegaC → (Fin 1 → Fin 2 → ℝ) := fun ω j ↦ F_check (t - ((j.1 : ℤ) + 1)) ω
    let W : OmegaC → ℝ × ℝ := fun ω ↦ (ω (t, false), ω (t, true))
    let π : ({s : ℤ // s < t} → Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) :=
      fun x j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩
    let φ : ℝ → ℝ × ℝ → Fin 2 → ℝ := fun u p ↦ ![p.1, phiCheck u p.2]
    have hpast_m : Measurable past :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ measurable_F_check s.1 j
    have hrec_m : Measurable recent :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ measurable_F_check _ k
    have hW_m : Measurable W := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hφ_m : Measurable (Function.uncurry φ) := measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · exact measurable_fst.comp measurable_snd
      · exact measurable_phiCheck.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h_past_W : IndepFun past W muC := by
      let S_past : Set (ℤ × Bool) := {s : ℤ | s < t} ×ˢ Set.univ
      let S_W : Set (ℤ × Bool) := {t} ×ˢ Set.univ
      have hdisj : Disjoint S_past S_W := by
        rw [Set.disjoint_left]; rintro ⟨s, _⟩ ⟨hs, _⟩ ⟨ht, _⟩
        change s < t at hs; simp only [Set.mem_singleton_iff] at ht; omega
      let gPast : (↥S_past → ℝ) → ({s : ℤ // s < t} → Fin 2 → ℝ) := fun z s j ↦
        if j = 0 then z ⟨(s.1, false), ⟨s.2, trivial⟩⟩
        else phiCheck (z ⟨(s.1 - 1, false), ⟨by change s.1 - 1 < t; have := s.2; omega, trivial⟩⟩)
          (z ⟨(s.1, true), ⟨s.2, trivial⟩⟩)
      let gW : (↥S_W → ℝ) → ℝ × ℝ := fun z ↦
        (z ⟨(t, false), ⟨Set.mem_singleton _, trivial⟩⟩,
         z ⟨(t, true), ⟨Set.mem_singleton _, trivial⟩⟩)
      have hπP (idx : ↥S_past) : Measurable (fun z : ↥S_past → ℝ ↦ z idx) := measurable_pi_apply idx
      have hgPast : Measurable gPast := measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun j ↦ by
          by_cases hj : j = 0 <;> simp only [gPast, hj, ↓reduceIte]
          · exact hπP _
          · exact measurable_phiCheck.comp ((hπP _).prodMk (hπP _))
      convert (iIndepFun_muC.indepFun_set _ _ hdisj measurable_pi_apply).comp hgPast
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _) : Measurable gW) using 1
      · funext ω s j; fin_cases j <;> rfl
      · funext ω; rfl
    have hπ_m : Measurable π := by fun_prop
    have hFt_past : (fun ω ↦ F_check t ω) =
        fun ω ↦ φ ((past ω) ⟨t - (((0 : Fin 1).1 : ℤ) + 1), by omega⟩ 0) (W ω) := by
      funext ω j; fin_cases j <;> simp [F_check, φ, past, W]
    have hFt_rec : (fun ω ↦ F_check t ω) = fun ω ↦ φ ((recent ω) 0 0) (W ω) := by
      funext ω j; fin_cases j <;> simp [F_check, φ, recent, W]
    have hcd_past := hFt_past.symm ▸ condDistrib_of_indepFun_comp hpast_m hW_m h_past_W
      ((measurable_pi_apply (0 : Fin 2)).comp
        (measurable_pi_apply (⟨t - (((0 : Fin 1).1 : ℤ) + 1), by omega⟩ : {s : ℤ // s < t}))) hφ_m
    have hcd_rec := hFt_rec.symm ▸ condDistrib_of_indepFun_comp hrec_m hW_m
      (h_past_W.comp hπ_m measurable_id)
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (0 : Fin 1))) hφ_m
    have hqmp : QuasiMeasurePreserving π (muC.map past) (muC.map recent) :=
      ⟨hπ_m.aemeasurable, (by rw [Measure.map_map hπ_m hpast_m]; rfl :
        (muC.map past).map π = muC.map recent).le.absolutelyContinuous⟩
    filter_upwards [hcd_past, hqmp.ae hcd_rec] with x hxp hxr
    rw [hxp, hxr]; dsimp only [Function.comp_def, π]

/-- Explicit nontrivial stationary Markov-order-1 `K = 2, p = 1` S-vine witness on `svineTable1`.
-/
theorem propC1_part_iii_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : ℤ → Ω → Fin 2 → ℝ) (S : SVine 2 1) (C : VineCopulaFamily (ℤ × Fin 2) S.vine),
      Nontrivial Ω ∧ IsMarkovianSVineModel μ 2 1 F S C :=
  ⟨OmegaC, inferInstance, muC, isProbabilityMeasure_muC, F_check, svineTable1,
    checkerCopulaFamily, ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by
      have h0 := congrArg (fun f ↦ f (0, false)) h; norm_num at h0⟩⟩,
    checkerModel_isMarkovianSVineModel⟩

/-- **Standard-Lean-axioms disproof of `Proposition C.1(iii)` (`MainScript-July.tex`
`\label{prop0}`, L1837–1839)**: negating coordinate `1` via `S_1` can change conditional pair
copulas in trees `k ≥ 1` (`E_2` onward), even with all `(p + 1) * K - 1 = 3` trees present.
Specifically, on the nontrivial Markov-order-1 `K = 2, p = 1` S-vine model over `svineTable1`
built from `phiCheck`, tree `k = 1` edge `((1, 1), (0, 0) | (1, 0))` has copula `cChecker` with
`cChecker (1/2, 1/2) = 3/8`, whereas after applying `S_1` its conditional copula becomes
`cChecker.flipLeft` with `cChecker.flipLeft (1/2, 1/2) = 1/8 ≠ 3/8`; hence no copula family
`Cstar` keeping tree-`≥ 1` edge copulas equal to `C` can realize `S_1 F`. -/
theorem propC1_part_iii_refuted :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : ℤ → Ω → Fin 2 → ℝ) (S : SVine 2 1) (C : VineCopulaFamily (ℤ × Fin 2) S.vine),
      Nontrivial Ω ∧ IsMarkovianSVineModel μ 2 1 F S C ∧
      let SMat : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.diagonal (Function.update (fun _ ↦ (1 : ℝ)) (1 : Fin 2) (-1))
      ∀ Cstar : VineCopulaFamily (ℤ × Fin 2) S.vine,
        (∀ (k : Fin ((1 + 1) * 2 - 1)), 1 ≤ k.1 →
          ∀ e ∈ S.vine.edges k, ∀ u v : ℤ × Fin 2,
            conditionedVerts k.1 e = {u, v} → u ≠ v → Cstar.copula k u v = C.copula k u v) →
        ¬ IsMarkovianSVineModel μ 2 1 (fun t ω ↦ SMat *ᵥ F t ω) S Cstar := by
  refine ⟨OmegaC, inferInstance, muC, isProbabilityMeasure_muC, F_check, svineTable1,
    checkerCopulaFamily, ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by
      have h0 := congrArg (fun f ↦ f (0, false)) h; norm_num at h0⟩⟩,
    checkerModel_isMarkovianSVineModel, ?_⟩
  intro SMat Cstar hKeep hCstar; have := isProbabilityMeasure_muC
  have hRep := @propC1_part_iii_repair OmegaC _ muC isProbabilityMeasure_muC 2 1
    F_check svineTable1 checkerCopulaFamily checkerModel_isMarkovianSVineModel (1 : Fin 2)
  let e₁ : VNode (ℤ × Fin 2) 2 := s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
    s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))
  have he₁ : e₁ ∈ svineTable1.vine.edges ⟨1, by decide⟩ := by rw [svineTable1_edges1]; simp [e₁]
  have hcv : conditionedVerts 1 e₁ = {((1 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))} :=
    svineTable1_cond.1
  have hne : ((1 : ℤ), (1 : Fin 2)) ≠ ((0 : ℤ), (0 : Fin 2)) := by decide
  have hZD'_m : Measurable (fun ω (d : ↥(conditioningSet 1 e₁)) ↦
      (SMat *ᵥ F_check (0 + d.1.1) ω) d.1.2) := measurable_pi_iff.mpr fun d ↦ by
    simp only [SMat, Matrix.mulVec_diagonal]; exact measurable_const.mul (measurable_F_check _ _)
  have : IsProbabilityMeasure (muC.map (fun ω (d : ↥(conditioningSet 1 e₁)) ↦
      (SMat *ᵥ F_check (0 + d.1.1) ω) d.1.2)) :=
    ⟨by rw [Measure.map_apply hZD'_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 := (hCstar.realization 0).tree_cond_copula ⟨1, by decide⟩ le_rfl e₁ he₁
    ((1 : ℤ), (1 : Fin 2)) ((0 : ℤ), (0 : Fin 2)) hcv hne
  have h2 := (hRep.realization 0).tree_cond_copula ⟨1, by decide⟩ le_rfl e₁ he₁
    ((1 : ℤ), (1 : Fin 2)) ((0 : ℤ), (0 : Fin 2)) hcv hne
  obtain ⟨xD, ⟨hns1, hns2, hj1⟩, ⟨_, _, hj2⟩⟩ := (h1.and h2).exists
  have hEq1 : Cstar.copula ⟨1, by decide⟩ (1, 1) (0, 0) = @sklarCopula _ inferInstance hns1 hns2 :=
    @eq_sklarCopula_of_jointCdf_eq _ inferInstance hns1 hns2 _ hj1
  have hEq2 : (signFlipCopulaFamily checkerCopulaFamily 1).copula ⟨1, by decide⟩ (1, 1) (0, 0) =
      @sklarCopula _ inferInstance hns1 hns2 :=
    @eq_sklarCopula_of_jointCdf_eq _ inferInstance hns1 hns2 _ hj2
  have hCopEq : cChecker = cChecker.flipLeft :=
    (show cChecker = checkerCopulaFamily.copula ⟨1, by decide⟩ (1, 1) (0, 0) by
        simp [checkerCopulaFamily]).trans
      ((hKeep ⟨1, by decide⟩ le_rfl e₁ he₁ (1, 1) (0, 0) hcv hne).symm.trans
        (hEq1.trans (hEq2.symm.trans (show (signFlipCopulaFamily checkerCopulaFamily 1).copula
          ⟨1, by decide⟩ (1, 1) (0, 0) = cChecker.flipLeft by
            simp [signFlipCopulaFamily, signFlipCopula, checkerCopulaFamily]))))
  have hhalf := congrArg (fun C : Copula ↦ C ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩) hCopEq
  have hsymm : unitInterval.symm ⟨1 / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
    ext; simp [unitInterval.coe_symm_eq]; norm_num
  rw [Copula.flipLeft_apply, hsymm, cChecker_half_half] at hhalf; norm_num at hhalf
end Papers.arxiv_2508_11619
