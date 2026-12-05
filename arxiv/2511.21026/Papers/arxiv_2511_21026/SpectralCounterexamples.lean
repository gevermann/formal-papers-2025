module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2511_21026.Preliminaries
public import Papers.arxiv_2511_21026.SpectralDecomposition
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness Counterexamples for Theorem 4.2 (`arXiv:2511.21026`)

This module formalizes the three sharpness counterexamples to Theorem 4.2
(`\label{thm:AP-spectral-decomposition}`, `main.tex`, ll. 618–654):

1. **Off-imaginary Fourier--Bohr mean divergence (`main.tex:627-631`)**:
   On `A = ℂ` with `α = id` and `X = 0` (`T(t) = id`), all hypotheses of Theorem 4.2 hold, yet the
   two-sided Fourier--Bohr average at `λ = 1 ∈ ℂ \ iℝ` diverges to `∞` in norm as `R → ∞`
   (`tendsto_norm_offImaginary_bohrMean_atTop`,
   `tendsto_norm_offImaginary_innerTwistedGroup_atTop`).
2. **Failure of absolute norm convergence without further regularity (`main.tex:624`)**:
   On the separable unital complex Banach algebra `ScalPlusC0Nat` of sequences in
   `ℓ∞(ℕ, M₂(ℂ))` converging to a scalar multiple `c • 1`, with `α = id` and diagonal generator
   `scalPlusC0NatGen n = diag(i / (n + 1), 0)`, every orbit under `T(t) = exp(t ad_α(X))` is
   relatively compact (`isCompact_orbit_scalPlusC0Nat`), yet the element
   `scalPlusC0NatHarmonic n = (n + 1)⁻¹ • E_{01}` has Fourier--Bohr coefficients of norm
   `(n + 1)⁻¹` at frequencies `(n + 1)⁻¹`, so `∑' ω, ‖P_ω a‖` diverges
   (`not_summable_norm_bohrCoeff_scalPlusC0Nat`).
3. **Uncountable global Bohr spectrum without separability (`main.tex:626, 204`)**:
   On the non-separable unital complex Banach algebra `DiagPlusC0Unit` of bounded functions
   `[0, 1] → M₂(ℂ)` whose off-diagonal entries vanish along `Filter.cofinite`, with `α = id` and
   generator `diagPlusC0UnitGen s = diag(i s, 0)`, every orbit under `T(t)` is relatively compact
   (`isCompact_orbit_diagPlusC0Unit`), yet the Bohr spectrum contains `i • [0, 1]`
   (`Icc_image_subset_bohrSpectrum_diagPlusC0Unit`) and is therefore uncountable
   (`not_countable_bohrSpectrum_diagPlusC0Unit`).
-/

public section

namespace Papers.arxiv_2511_21026

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator NNReal

/-! ### 1. Off-Imaginary Fourier--Bohr Mean Divergence (`main.tex:627-631`) -/

section OffImaginaryBohrMean

/-- On `A = ℂ` with `α = id` and `X = 0` (`T(t) = id`), the two-sided Fourier--Bohr average at
`λ = 1 ∈ ℂ \ iℝ` diverges to `∞` in norm as `R → ∞` (rather than converging to `0`). -/
theorem tendsto_norm_offImaginary_bohrMean_atTop :
    Tendsto
      (fun R : ℝ ↦ ‖((2 * R : ℝ) : ℂ)⁻¹ •
        ∫ t in (-R)..R, Complex.exp (-(1 : ℂ) * t) • (1 : ℂ)‖)
      atTop atTop := by
  have hnorm_formula : ∀ R : ℝ, 0 < R →
      (Real.exp R - Real.exp (-R)) / (2 * R) ≤
        ‖((2 * R : ℝ) : ℂ)⁻¹ • ∫ t in (-R)..R, Complex.exp (-(1 : ℂ) * t) • (1 : ℂ)‖ := by
    intro R hR
    have hfun : (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * t) • (1 : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-(t : ℂ)) := by
      ext t; simp
    have hint : ∫ t in (-R)..R, Complex.exp (-(1 : ℂ) * t) • (1 : ℂ) =
        Complex.exp (R : ℂ) - Complex.exp (-(R : ℂ)) := by
      rw [hfun]
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Complex.exp (-(s : ℂ)))
          (Complex.exp (-(t : ℂ))) t := fun t ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ)) (-1) t := by
          convert ((hasDerivAt_id t).ofReal_comp).neg using 1
          ext s; simp
        convert hlin.cexp.neg using 1
        simp
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((Complex.continuous_ofReal.neg.cexp).intervalIntegrable (-R) R)).trans ?_
      simp [sub_eq_add_neg, add_comm]
    rw [hint, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Complex.ofReal_neg R, ← Complex.ofReal_exp (-R),
      ← Complex.ofReal_exp R, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    field_simp [hR.ne']
    exact le_rfl
  have hdiv : Tendsto (fun R : ℝ ↦ (Real.exp R - Real.exp (-R)) / (2 * R)) atTop atTop := by
    have h1 := Tendsto.atTop_mul_const (inv_pos.mpr (by positivity : (0 : ℝ) < 2))
      (by simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1)
    have h2 : Tendsto (fun R : ℝ ↦ -(Real.exp (-R) / (2 * R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2))).neg
    refine (h1.atTop_add h2).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    rw [← sub_eq_add_neg]; field_simp [hR.ne']
  exact tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ hnorm_formula R (by linarith)) hdiv

private lemma innerTwistedGroup_id_zero_complex (t : ℝ) (a : ℂ) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) t a = a := by
  have had : adTwisted (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) = 0 := by ext; simp
  rw [innerTwistedGroup_apply, had, smul_zero, NormedSpace.exp_zero, one_apply_eq_self]

/-- On `A = ℂ` with `α = id` and `X = 0`, every orbit is a singleton and has compact closure. -/
theorem isCompact_orbit_id_zero_complex (a : ℂ) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) t a)) := by
  have hrange : (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) t a) = {a} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, innerTwistedGroup_id_zero_complex]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [hrange, closure_singleton]
  exact isCompact_singleton

/-- Companion form of `tendsto_norm_offImaginary_bohrMean_atTop` written explicitly in terms of
`innerTwistedGroup (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) t (1 : ℂ)`. -/
theorem tendsto_norm_offImaginary_innerTwistedGroup_atTop :
    Tendsto
      (fun R : ℝ ↦ ‖((2 * R : ℝ) : ℂ)⁻¹ •
        ∫ t in (-R)..R, Complex.exp (-(1 : ℂ) * t) •
          innerTwistedGroup (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ) t (1 : ℂ)‖)
      atTop atTop := by
  simpa only [innerTwistedGroup_id_zero_complex] using tendsto_norm_offImaginary_bohrMean_atTop

end OffImaginaryBohrMean

/-! ### 2. Shared Matrix, Exponential, and `ℓ∞(ι, M₂(ℂ))` Helpers -/

section SharedHelpers

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private lemma matrix_eq_sum_single (M : Mat2) :
    M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • (Matrix.single i j 1 : Mat2) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

private lemma norm_matrix_single_le (i j : Fin 2) :
    ‖(Matrix.single i j 1 : Mat2)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hentry : ∀ k : Fin 2,
      ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single i j (1 : ℂ)) x) k‖ ^ 2 =
        if k = i then ‖x j‖ ^ 2 else 0 := by
    intro k
    have hk : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.single i j (1 : ℂ)) x) k = if k = i then x j else 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hk]
    split_ifs <;> simp
  simp_rw [hentry]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

private lemma norm_matrix_le_sum_entries (M : Mat2) :
    ‖M‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_matrix_single_le i j)

private lemma norm_matrix_entry_le (M : Mat2) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hmul : ((EuclideanSpace.equiv (Fin 2) ℂ).symm (M.mulVec e)) i = M i j := by simp [e]
  calc ‖M i j‖ = ‖((EuclideanSpace.equiv (Fin 2) ℂ).symm (M.mulVec e)) i‖ := by rw [hmul]
    _ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (M.mulVec e)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖M‖ * ‖e‖ := M.l2_opNorm_mulVec e
    _ = ‖M‖ := by rw [he, mul_one]

private def twistMat (u : ℂ) (M : Mat2) : Mat2 :=
  !![M 0 0, u * M 0 1; u⁻¹ * M 1 0, M 1 1]

private lemma twistMat_sub_smul_one (u c : ℂ) (M : Mat2) :
    twistMat u M - c • (1 : Mat2) = twistMat u (M - c • 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistMat]

private lemma norm_twistMat_le {u : ℂ} (hu : ‖u‖ = 1) (M : Mat2) :
    ‖twistMat u M‖ ≤ 4 * ‖M‖ := by
  have h1 : ‖twistMat u M‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖twistMat u M i j‖ :=
    norm_matrix_le_sum_entries _
  have h2 : (∑ i : Fin 2, ∑ j : Fin 2, ‖twistMat u M i j‖) =
      ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖ := by
    simp only [Fin.sum_univ_two, twistMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, norm_mul, norm_inv, hu, inv_one, one_mul]
    ring
  linarith [norm_matrix_entry_le M 0 0, norm_matrix_entry_le M 0 1,
    norm_matrix_entry_le M 1 0, norm_matrix_entry_le M 1 1]

private lemma norm_twistMat_sub_diag_le {u : ℂ} (hu : ‖u‖ = 1) (M : Mat2) :
    ‖twistMat u M - Matrix.diagonal ![M 0 0, M 1 1]‖ ≤ ‖M 0 1‖ + ‖M 1 0‖ := by
  have h1 := norm_matrix_le_sum_entries (twistMat u M - Matrix.diagonal ![M 0 0, M 1 1])
  have h2 : (∑ i : Fin 2, ∑ j : Fin 2,
      ‖(twistMat u M - Matrix.diagonal ![M 0 0, M 1 1]) i j‖) = ‖M 0 1‖ + ‖M 1 0‖ := by
    simp [Fin.sum_univ_two, twistMat, hu]
  exact h1.trans_eq h2

private lemma exp_matrix_diagonal (v : Fin 2 → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Complex.exp (v i)) := by
  let diagCLM : (Fin 2 → ℂ) →L[ℂ] Mat2 :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.diagonal
        map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
        map_smul' := fun c x ↦ by simp [Matrix.diagonal_smul] }
  have hpow : ∀ n : ℕ, (Matrix.diagonal v) ^ n = Matrix.diagonal (v ^ n) := fun n ↦ by
    induction n with
    | zero => simp [← Matrix.diagonal_one]
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.diagonal_mul_diagonal]; rfl
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • v ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) v
  have hterm : (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (diagCLM v) ^ n) =
      fun n : ℕ ↦ diagCLM ((n.factorial : ℂ)⁻¹ • v ^ n) := funext fun n ↦ by
    change (n.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ n =
      Matrix.diagonal ((n.factorial : ℂ)⁻¹ • v ^ n)
    rw [hpow n, Matrix.diagonal_smul]
  change NormedSpace.exp (diagCLM v) = _
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [hterm, ← diagCLM.map_tsum hsum]
  change Matrix.diagonal (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • v ^ n) = _
  congr 1
  ext i
  let pr : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i
  change pr (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • v ^ n) = Complex.exp (v i)
  rw [pr.map_tsum hsum, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun n ↦ ?_
  simp [pr]

private lemma clm_exp_apply_of_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T : A →L[ℂ] A) (f : A →L[ℂ] A) (X a : A)
    (hpow : ∀ n : ℕ, (T ^ n) a = f (X ^ n)) :
    NormedSpace.exp T a = f (NormedSpace.exp X) := by
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  let ev : (A →L[ℂ] A) →L[ℂ] A := ContinuousLinearMap.apply ℂ A a
  have hsumT : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • T ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) T
  have hsumX : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) X
  change ev (NormedSpace.exp T) = f (NormedSpace.exp X)
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [ev.map_tsum hsumT, f.map_tsum hsumX]
  refine tsum_congr fun n ↦ ?_
  simp only [ev, ContinuousLinearMap.apply_apply, map_smul, hpow n]

private lemma innerTwistedGroup_id_eq_conj_exp
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (X a : A) (t : ℝ) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a =
      NormedSpace.exp ((t : ℂ) • X) * a * NormedSpace.exp (-(t : ℂ) • X) := by
  let L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A X
  let R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip X
  have had : (t : ℂ) • adTwisted (ContinuousLinearMap.id ℂ A) X =
      ((t : ℂ) • L) + (-(t : ℂ) • R) := by
    ext y
    simp only [add_apply, smul_apply, adTwisted_apply, ContinuousLinearMap.coe_id', id_eq,
      L, R, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  have hcomm : Commute ((t : ℂ) • L) (-(t : ℂ) • R) := by
    ext y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, L, R,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [smul_comm]
  let _ : NormedAlgebra ℚ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℚ ℂ (A →L[ℂ] A)
  rw [innerTwistedGroup_apply, had, NormedSpace.exp_add_of_commute hcomm,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hR : NormedSpace.exp (-(t : ℂ) • R) a = a * NormedSpace.exp (-(t : ℂ) • X) := by
    refine clm_exp_apply_of_pow (-(t : ℂ) • R) (ContinuousLinearMap.mul ℂ A a) (-(t : ℂ) • X) a
      fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      simp only [smul_apply, R, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
        mul_smul_comm, mul_assoc]
  have hL : ∀ y : A, NormedSpace.exp ((t : ℂ) • L) y = NormedSpace.exp ((t : ℂ) • X) * y := by
    intro y
    refine clm_exp_apply_of_pow ((t : ℂ) • L) ((ContinuousLinearMap.mul ℂ A).flip y)
      ((t : ℂ) • X) y fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      simp only [smul_apply, L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
        smul_mul_assoc, mul_assoc]
  rw [hR, hL, mul_assoc]

private lemma exp_apply_of_clm_algHom {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (ev : A →L[ℂ] Mat2) (hev1 : ev 1 = 1)
    (hevmul : ∀ x y : A, ev (x * y) = ev x * ev y) (Y : A) :
    ev (NormedSpace.exp Y) = NormedSpace.exp (ev Y) := by
  have hpow : ∀ n : ℕ, ev (Y ^ n) = (ev Y) ^ n := fun n ↦ by
    induction n with
    | zero => simpa using hev1
    | succ n ih => rw [pow_succ, pow_succ, hevmul, ih]
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • Y ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) Y
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [ev.map_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [ev.map_smul, hpow n]

private lemma diagGen_flow_apply {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (ev : ι → A →L[ℂ] Mat2) (hev1 : ∀ s : ι, ev s 1 = 1)
    (hevmul : ∀ (s : ι) (x y : A), ev s (x * y) = ev s x * ev s y)
    (d : ι → ℝ) (X : A) (hX : ∀ s : ι, ev s X = Matrix.diagonal ![Complex.I * (d s : ℂ), 0])
    (a : A) (t : ℝ) (s : ι) :
    ev s (innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a) =
      twistMat (Complex.exp ((d s : ℂ) * Complex.I * t)) (ev s a) := by
  rw [innerTwistedGroup_id_eq_conj_exp, hevmul, hevmul,
    exp_apply_of_clm_algHom (ev s) (hev1 s) (hevmul s),
    exp_apply_of_clm_algHom (ev s) (hev1 s) (hevmul s)]
  have hpos : ev s ((t : ℂ) • X) = Matrix.diagonal ![(d s : ℂ) * Complex.I * t, 0] := by
    rw [(ev s).map_smul, hX s, ← Matrix.diagonal_smul]
    congr 1; ext i; fin_cases i <;> simp; ring
  have hneg : ev s (-(t : ℂ) • X) = Matrix.diagonal ![-((d s : ℂ) * Complex.I * t), 0] := by
    rw [(ev s).map_smul, hX s, ← Matrix.diagonal_smul]
    congr 1; ext i; fin_cases i <;> simp; ring
  rw [hpos, hneg, exp_matrix_diagonal, exp_matrix_diagonal]
  have hdiag1 : (fun i : Fin 2 ↦ Complex.exp (![(d s : ℂ) * Complex.I * t, 0] i)) =
      ![Complex.exp ((d s : ℂ) * Complex.I * t), 1] := by
    ext i; fin_cases i <;> simp
  have hdiag2 : (fun i : Fin 2 ↦ Complex.exp (![-((d s : ℂ) * Complex.I * t), 0] i)) =
      ![Complex.exp (-((d s : ℂ) * Complex.I * t)), 1] := by
    ext i; fin_cases i <;> simp
  rw [hdiag1, hdiag2]
  have hexp_inv : (Complex.exp ((d s : ℂ) * Complex.I * t))⁻¹ =
      Complex.exp (-((d s : ℂ) * Complex.I * t)) :=
    (Complex.exp_neg ((d s : ℂ) * Complex.I * t)).symm
  have hinv : Complex.exp ((d s : ℂ) * Complex.I * t) *
      Complex.exp (-((d s : ℂ) * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, Fin.zero_eta,
      twistMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add, one_mul, mul_one, hexp_inv]
  · linear_combination ev s a 0 0 * hinv
  · ring
  · ring
  · ring

private lemma diagGen_single01_eig {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (ev : ι → A →L[ℂ] Mat2) (hev1 : ∀ s : ι, ev s 1 = 1)
    (hevmul : ∀ (s : ι) (x y : A), ev s (x * y) = ev s x * ev s y)
    (hext : ∀ x y : A, (∀ s : ι, ev s x = ev s y) → x = y)
    (d : ι → ℝ) (X : A) (hX : ∀ s : ι, ev s X = Matrix.diagonal ![Complex.I * (d s : ℂ), 0])
    (v : A) (s₀ : ι) (z : ℂ)
    (hv0 : ev s₀ v = Matrix.single 0 1 z) (hv_ne : ∀ s ≠ s₀, ev s v = 0) (t : ℝ) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t v =
      Complex.exp ((d s₀ : ℂ) * Complex.I * t) • v := by
  refine hext _ _ fun s ↦ ?_
  rw [(ev s).map_smul, diagGen_flow_apply ev hev1 hevmul d X hX v t s]
  rcases eq_or_ne s s₀ with rfl | hne
  · rw [hv0]; ext i j; fin_cases i <;> fin_cases j <;> simp [twistMat]
  · rw [hv_ne s hne]; ext i j; fin_cases i <;> fin_cases j <;> simp [twistMat]

private lemma isCompact_orbit_of_cofinite_bound {ι A : Type*} [DecidableEq ι]
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (ev : ι → A →L[ℂ] Mat2)
    (hnorm_le : ∀ (a : A) (C : ℝ), 0 ≤ C → (∀ s : ι, ‖ev s a‖ ≤ C) → ‖a‖ ≤ C)
    (X a b : A) (f : ι → ℝ)
    (hf_lim : Tendsto f cofinite (𝓝 0))
    (hunif : ∀ (s : ι) (t : ℝ),
      ‖ev s (innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a) - ev s b‖ ≤ f s)
    (hnorm_ub : ∀ (s : ι) (t : ℝ),
      ‖ev s (innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a)‖ ≤ 4 * ‖a‖)
    (hpatch : ∀ (F : Finset ι) (w : F → Mat2),
      ∃ y : A, ∀ s : ι, ev s y = if h : s ∈ F then w ⟨s, h⟩ else ev s b) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a)) := by
  classical
  let T : ℝ → A := fun t ↦ innerTwistedGroup (ContinuousLinearMap.id ℂ A) X t a
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_)
  have hfin : {s : ι | ¬ (dist (f s) 0 < ε / 2)}.Finite := by
    simpa [Filter.eventually_cofinite] using Metric.tendsto_nhds.mp hf_lim (ε / 2) (by positivity)
  let F : Finset ι := hfin.toFinset
  obtain ⟨G, hG_fin, hG_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : F → Mat2) (4 * ‖a‖)).totallyBounded (ε / 2) (by positivity)
  let patch : (F → Mat2) → A := fun w ↦ (hpatch F w).choose
  refine ⟨patch '' G, hG_fin.image patch, ?_⟩
  rintro _ ⟨t, rfl⟩
  let restr : F → Mat2 := fun s ↦ ev s.1 (T t)
  have hrestr_mem : restr ∈ Metric.closedBall (0 : F → Mat2) (4 * ‖a‖) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun s ↦ hnorm_ub s.1 t
  obtain ⟨w, hwG, hw_ball⟩ := Set.mem_iUnion₂.mp (hG_cov hrestr_mem)
  refine Set.mem_iUnion₂.mpr ⟨patch w, ⟨w, hwG, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖T t - patch w‖ ≤ ε / 2 := by
    refine hnorm_le (T t - patch w) (ε / 2) (by positivity) fun s ↦ ?_
    rw [map_sub, (hpatch F w).choose_spec s]
    split_ifs with hs
    · exact (norm_le_pi_norm (restr - w) ⟨s, hs⟩).trans
        (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm, restr] using hw_ball))
    · have hnot : s ∉ hfin.toFinset := hs
      rw [Set.Finite.mem_toFinset] at hnot
      have hdist : dist (f s) 0 < ε / 2 := not_not.mp hnot
      rw [Real.dist_eq, sub_zero] at hdist
      exact (hunif s t).trans ((le_abs_self (f s)).trans (le_of_lt hdist))
  linarith

private lemma tendsto_zero_mul_of_bounded {ι : Type*}
    {f g : ι → ℂ} {C : ℝ} (hf : ∀ s : ι, ‖f s‖ ≤ C) (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun s : ι ↦ f s * g s) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_)
    (by simpa using hg.const_mul C)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf s) (norm_nonneg _)

end SharedHelpers

/-! ### 3. Failure of Absolute Norm Convergence on a Separable `C*`-Algebra (`main.tex:624`) -/

section NonSummableBohrSeries

/-- The unital complex Banach algebra (in fact `C*`-algebra) `ScalPlusC0Nat` of bounded sequences
`a : ℕ → M₂(ℂ)` converging as `n → ∞` to a scalar multiple `c • 1`. -/
@[expose]
def ScalPlusC0Nat : Subalgebra ℂ (lp (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤) where
  carrier := {a : lp (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤ | ∃ c : ℂ,
    Tendsto (fun n : ℕ ↦ a n) atTop (𝓝 (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)))}
  mul_mem' := by
    rintro a b ⟨c₁, ha⟩ ⟨c₂, hb⟩
    refine ⟨c₁ * c₂, ?_⟩
    have hmul : (c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (c₂ • 1) = (c₁ * c₂) • 1 := by
      rw [smul_mul_smul_comm, mul_one]
    rw [← hmul]
    exact ha.mul hb
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨c₁, ha⟩ ⟨c₂, hb⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [add_smul]
    exact ha.add hb
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' c := ⟨c, by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact tendsto_const_nhds⟩

instance : NormedRing ScalPlusC0Nat :=
  Subalgebra.normedRing ScalPlusC0Nat

instance : SeminormedRing ScalPlusC0Nat :=
  Subalgebra.seminormedRing ScalPlusC0Nat

instance : NonUnitalNormedRing ScalPlusC0Nat :=
  NormedRing.toNonUnitalNormedRing

instance : NonUnitalSeminormedRing ScalPlusC0Nat :=
  SeminormedRing.toNonUnitalSeminormedRing

instance : NormedAddCommGroup ScalPlusC0Nat :=
  NonUnitalNormedRing.toNormedAddCommGroup

instance : SeminormedAddCommGroup ScalPlusC0Nat :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance : NormedAlgebra ℂ ScalPlusC0Nat :=
  Subalgebra.toNormedAlgebra ScalPlusC0Nat

instance : NormedSpace ℂ ScalPlusC0Nat :=
  NormedAlgebra.toNormedSpace (𝕜' := ScalPlusC0Nat)

@[simp, grind =]
theorem mem_scalPlusC0Nat_iff (a : lp (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤) :
    a ∈ ScalPlusC0Nat ↔
      ∃ c : ℂ, Tendsto (fun n : ℕ ↦ a n) atTop (𝓝 (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
  Iff.rfl

private lemma scalPlusC0Nat_ext {x y : ScalPlusC0Nat}
    (h : ∀ (n : ℕ) (i j : Fin 2), x.1 n i j = y.1 n i j) : x = y :=
  Subtype.ext (lp.ext (funext fun n ↦ Matrix.ext (h n)))

/-- `ScalPlusC0Nat` is norm-closed in `ℓ∞(ℕ, M₂(ℂ))`. -/
theorem isClosed_scalPlusC0Nat :
    IsClosed (ScalPlusC0Nat : Set (lp (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤)) := by
  refine isSeqClosed_iff_isClosed.mp fun u a hu hlim ↦ ?_
  choose c hc using hu
  have hc_cauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hdiff : ∀ n : ℕ, ‖(u k n) 0 0 - (u m n) 0 0‖ ≤ dist (u k) (u m) := fun n ↦ by
      rw [dist_eq_norm]
      exact (norm_matrix_entry_le (u k n - u m n) 0 0).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (u k - u m) n)
    have htend : Tendsto (fun n : ℕ ↦ ‖(u k n) 0 0 - (u m n) 0 0‖) atTop (𝓝 ‖c k - c m‖) := by
      have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) :=
        (continuous_apply 0).comp (continuous_apply 0)
      have hk0 : Tendsto (fun n : ℕ ↦ (u k n) 0 0) atTop (𝓝 (c k)) := by
        simpa [Function.comp_def] using (hcont.tendsto (c k • (1 : Mat2))).comp (hc k)
      have hm0 : Tendsto (fun n : ℕ ↦ (u m n) 0 0) atTop (𝓝 (c m)) := by
        simpa [Function.comp_def] using (hcont.tendsto (c m • (1 : Mat2))).comp (hc m)
      exact (hk0.sub hm0).norm
    rw [Complex.dist_eq]
    exact (le_of_tendsto htend (Eventually.of_forall hdiff)).trans_lt (hN k hk m hm)
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  refine ⟨c₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc₀ (ε / 3) (by positivity))
  let K := max K₁ K₂
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hc K) (ε / 3) (by positivity))
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : dist (a n) (u K n) < ε / 3 := by
    rw [dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (a - u K) n).trans_lt
      (by simpa [dist_comm, dist_eq_norm] using hK₁ K (le_max_left _ _))
  have h3 : dist (c K • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (c₀ • 1) < ε / 3 := by
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by simp
    exact (mul_le_of_le_one_right (norm_nonneg _) hone).trans_lt
      (by simpa [Complex.dist_eq] using hK₂ K (le_max_right _ _))
  exact (dist_triangle4 (a n) (u K n) (c K • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (c₀ • 1)).trans_lt
    (by linarith [hN n hn])

instance : CompleteSpace ScalPlusC0Nat :=
  @IsClosed.completeSpace_coe _ _ _ _ isClosed_scalPlusC0Nat

private def scalPlusC0NatEval (n : ℕ) : ScalPlusC0Nat →L[ℂ] Mat2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a.1 n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c a ↦ by simp }
    1
    fun a ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 n

@[simp]
private lemma scalPlusC0NatEval_apply (n : ℕ) (a : ScalPlusC0Nat) :
    scalPlusC0NatEval n a = a.1 n := rfl

private lemma exists_ratComplex_dist_lt (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, ‖(⟨q.1, q.2⟩ : ℂ) - z‖ < δ := by
  obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.re (δ / 2) (by positivity)
  obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.im (δ / 2) (by positivity)
  refine ⟨(q₁, q₂), ?_⟩
  have hdecomp : (⟨q₁, q₂⟩ : ℂ) - z =
      ((q₁ - z.re : ℝ) : ℂ) + ((q₂ - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdecomp]
  have h1 : ‖((q₁ - z.re : ℝ) : ℂ)‖ < δ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact hq₁
  have h2 : ‖((q₂ - z.im : ℝ) : ℂ) * Complex.I‖ < δ / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, ← Real.dist_eq]
    exact hq₂
  exact (norm_add_le _ _).trans_lt (by linarith)

private def ratComplex (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

private def scalPlusC0NatApprox
    (p : Σ N : ℕ, (ℚ × ℚ) × (Fin N → Fin 2 → Fin 2 → ℚ × ℚ)) : ScalPlusC0Nat :=
  let N := p.1
  let c₀ := p.2.1
  let q := p.2.2
  let M : ℝ := ‖ratComplex c₀‖ +
    ((Finset.univ : Finset (Fin N)).sup fun m : Fin N ↦
      ∑ i : Fin 2, ∑ j : Fin 2, ‖ratComplex (q m i j)‖₊ : ℝ≥0)
  ⟨⟨fun m : ℕ ↦ if h : m < N then
      ratComplex c₀ • (1 : Mat2) + ∑ i : Fin 2, ∑ j : Fin 2,
        ratComplex (q ⟨m, h⟩ i j) • (Matrix.single i j 1 : Mat2)
    else ratComplex c₀ • (1 : Mat2),
    memℓp_infty ⟨M, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      have hsc : ‖ratComplex c₀ • (1 : Mat2)‖ ≤ ‖ratComplex c₀‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simp)
      split_ifs with hm
      · have hsum_le : ‖∑ i : Fin 2, ∑ j : Fin 2,
            ratComplex (q ⟨m, hm⟩ i j) • (Matrix.single i j 1 : Mat2)‖ ≤
            ∑ i : Fin 2, ∑ j : Fin 2, ‖ratComplex (q ⟨m, hm⟩ i j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_matrix_single_le i j)
        have hsup_le : ∑ i : Fin 2, ∑ j : Fin 2, ‖ratComplex (q ⟨m, hm⟩ i j)‖ ≤
            ((Finset.univ : Finset (Fin N)).sup fun k : Fin N ↦
              ∑ i : Fin 2, ∑ j : Fin 2, ‖ratComplex (q k i j)‖₊ : ℝ≥0) := by
          exact_mod_cast (Finset.le_sup (f := fun k : Fin N ↦
            ∑ i : Fin 2, ∑ j : Fin 2, ‖ratComplex (q k i j)‖₊) (Finset.mem_univ ⟨m, hm⟩))
        exact (norm_add_le _ _).trans (by linarith)
      · exact hsc.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))⟩⟩,
    ⟨ratComplex c₀, tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ by
      have hnot : ¬ m < N := by omega
      simp [hnot]⟩⟩

/-- `ScalPlusC0Nat` is a separable Banach space. -/
theorem separableSpace_scalPlusC0Nat : TopologicalSpace.SeparableSpace ScalPlusC0Nat := by
  let Idx := Σ N : ℕ, (ℚ × ℚ) × (Fin N → Fin 2 → Fin 2 → ℚ × ℚ)
  have hdense : DenseRange scalPlusC0NatApprox := Metric.denseRange_iff.mpr fun a ε hε ↦ by
    obtain ⟨c, hc⟩ := (mem_scalPlusC0Nat_iff a.1).mp a.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc (ε / 3) (by positivity))
    obtain ⟨c₀, hc₀⟩ := exists_ratComplex_dist_lt c (δ := ε / 3) (by positivity)
    have hq : ∀ (m : Fin N) (i j : Fin 2),
        ∃ q : ℚ × ℚ, ‖ratComplex q - (a.1 m.1 - c • (1 : Mat2)) i j‖ < ε / 12 :=
      fun m i j ↦ exists_ratComplex_dist_lt _ (by positivity)
    choose q hq_spec using hq
    refine ⟨⟨N, c₀, q⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : ‖scalPlusC0NatApprox ⟨N, c₀, q⟩ - a‖ ≤ 2 * ε / 3 := by
      refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
      have hsc : ‖(ratComplex c₀ - c) • (1 : Mat2)‖ ≤ ε / 3 := by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (by simp)).trans (le_of_lt hc₀)
      change ‖(scalPlusC0NatApprox ⟨N, c₀, q⟩).1 m - a.1 m‖ ≤ 2 * ε / 3
      by_cases hm : m < N
      · have hdiff : (scalPlusC0NatApprox ⟨N, c₀, q⟩).1 m - a.1 m =
            (ratComplex c₀ - c) • (1 : Mat2) + ∑ i : Fin 2, ∑ j : Fin 2,
              (ratComplex (q ⟨m, hm⟩ i j) - (a.1 m - c • (1 : Mat2)) i j) •
                (Matrix.single i j 1 : Mat2) := by
          have hval : (scalPlusC0NatApprox ⟨N, c₀, q⟩).1 m =
              ratComplex c₀ • (1 : Mat2) + ∑ i : Fin 2, ∑ j : Fin 2,
                ratComplex (q ⟨m, hm⟩ i j) • (Matrix.single i j 1 : Mat2) := by
            change (if h : m < N then _ else _) = _
            simp only [hm, ↓reduceDIte]
          rw [hval]
          have hdecomp : a.1 m - c • (1 : Mat2) = ∑ i : Fin 2, ∑ j : Fin 2,
              (a.1 m - c • (1 : Mat2)) i j • (Matrix.single i j 1 : Mat2) :=
            matrix_eq_sum_single _
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          rw [← hdecomp]
          abel
        have hentry : ∀ i j : Fin 2,
            ‖(ratComplex (q ⟨m, hm⟩ i j) - (a.1 m - c • (1 : Mat2)) i j) •
              (Matrix.single i j 1 : Mat2)‖ ≤ ε / 12 := fun i j ↦ by
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_matrix_single_le i j)).trans
            (le_of_lt (hq_spec ⟨m, hm⟩ i j))
        have hsum_le : ‖∑ i : Fin 2, ∑ j : Fin 2,
            (ratComplex (q ⟨m, hm⟩ i j) - (a.1 m - c • (1 : Mat2)) i j) •
              (Matrix.single i j 1 : Mat2)‖ ≤ ε / 3 := by
          refine (norm_sum_le _ _).trans ?_
          have hrow : ∀ i : Fin 2, ‖∑ j : Fin 2,
              (ratComplex (q ⟨m, hm⟩ i j) - (a.1 m - c • (1 : Mat2)) i j) •
                (Matrix.single i j 1 : Mat2)‖ ≤ ε / 6 := fun i ↦ by
            refine (norm_sum_le _ _).trans ?_
            rw [Fin.sum_univ_two]
            linarith [hentry i 0, hentry i 1]
          rw [Fin.sum_univ_two]
          linarith [hrow 0, hrow 1]
        rw [hdiff]
        exact (norm_add_le _ _).trans (by linarith)
      · have hdiff : (scalPlusC0NatApprox ⟨N, c₀, q⟩).1 m - a.1 m =
            (ratComplex c₀ - c) • (1 : Mat2) - (a.1 m - c • (1 : Mat2)) := by
          change (if h : m < N then _ else ratComplex c₀ • (1 : Mat2)) - a.1 m = _
          simp only [hm, ↓reduceDIte, sub_smul]
          abel
        have htail : ‖a.1 m - c • (1 : Mat2)‖ ≤ ε / 3 := by
          simpa [dist_eq_norm] using le_of_lt (hN m (by omega))
        rw [hdiff]
        exact (norm_sub_le _ _).trans (by linarith)
    exact hle.trans_lt (by linarith)
  let _ : TopologicalSpace Idx := ⊥
  have _ : DiscreteTopology Idx := ⟨rfl⟩
  have _ : Countable Idx := by dsimp only [Idx]; infer_instance
  have _ : TopologicalSpace.SeparableSpace Idx :=
    TopologicalSpace.separableSpace_iff_countable.mpr inferInstance
  exact DenseRange.separableSpace (α := Idx) hdense continuous_of_discreteTopology

instance : TopologicalSpace.SeparableSpace ScalPlusC0Nat :=
  separableSpace_scalPlusC0Nat

/-- The diagonal generator `X n = diag(i / (n + 1), 0)` in `ScalPlusC0Nat`. -/
@[expose]
def scalPlusC0NatGen : ScalPlusC0Nat :=
  ⟨⟨fun n : ℕ ↦ Matrix.diagonal ![Complex.I / ((n : ℂ) + 1), 0],
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hval : (Matrix.diagonal ![Complex.I / ((n : ℂ) + 1), 0] : Mat2) =
          Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then Complex.I / ((n : ℂ) + 1) else 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hval, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · change ‖Complex.I / ((n : ℂ) + 1)‖ ≤ 1
        rw [norm_div, Complex.norm_I, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      · simp⟩⟩,
    ⟨0, by
      rw [zero_smul]
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h0 ε hε)
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      change dist (Matrix.diagonal ![Complex.I / ((n : ℂ) + 1), 0] : Mat2) 0 < ε
      have hval : (Matrix.diagonal ![Complex.I / ((n : ℂ) + 1), 0] : Mat2) =
          Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then Complex.I / ((n : ℂ) + 1) else 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [dist_zero_right, hval, Matrix.l2_opNorm_diagonal]
      have h1 : ‖Complex.I / ((n : ℂ) + 1)‖ < ε := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [norm_div, Complex.norm_I, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
        have hN' := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)] at hN'
        exact hN'
      have hpi : ‖fun i : Fin 2 ↦ if i = 0 then Complex.I / ((n : ℂ) + 1) else 0‖ ≤
          ‖Complex.I / ((n : ℂ) + 1)‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        fin_cases i <;> simp
      exact hpi.trans_lt h1⟩⟩

@[simp, grind =]
theorem scalPlusC0NatGen_apply (n : ℕ) :
    scalPlusC0NatGen.1 n = Matrix.diagonal ![Complex.I / ((n : ℂ) + 1), 0] := rfl

private lemma scalPlusC0NatGen_eq_mul_I (n : ℕ) :
    scalPlusC0NatEval n scalPlusC0NatGen =
      Matrix.diagonal ![Complex.I * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)), 0] := by
  rw [scalPlusC0NatEval_apply, scalPlusC0NatGen_apply]
  congr 1
  ext i
  fin_cases i <;> simp [div_eq_mul_inv]

private lemma scalPlusC0Nat_flow_apply (a : ScalPlusC0Nat) (t : ℝ) (n : ℕ) :
    scalPlusC0NatEval n
        (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a) =
      twistMat (Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I * t)) (a.1 n) :=
  diagGen_flow_apply scalPlusC0NatEval (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) scalPlusC0NatGen scalPlusC0NatGen_eq_mul_I a t n

private lemma scalPlusC0Nat_patch (b : ScalPlusC0Nat) (c : ℂ)
    (hb : Tendsto (fun n : ℕ ↦ b.1 n) atTop (𝓝 (c • (1 : Mat2))))
    (F : Finset ℕ) (w : F → Mat2) :
    ∃ y : ScalPlusC0Nat, ∀ n : ℕ,
      scalPlusC0NatEval n y = if h : n ∈ F then w ⟨n, h⟩ else scalPlusC0NatEval n b := by
  let C : ℝ := max ‖b‖ ((F.attach.sup fun s : F ↦ ‖w s‖₊ : ℝ≥0) : ℝ)
  refine ⟨⟨⟨fun n : ℕ ↦ if h : n ∈ F then w ⟨n, h⟩ else b.1 n,
    memℓp_infty ⟨C, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs with hn
      · exact le_trans (by
          exact_mod_cast (Finset.le_sup (f := fun s : F ↦ ‖w s‖₊) (Finset.mem_attach F ⟨n, hn⟩)))
          (le_max_right _ _)
      · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero b.1 n).trans (le_max_left _ _)⟩⟩,
    ⟨c, by
      have hev : ∀ᶠ n : ℕ in atTop,
          (if h : n ∈ F then w ⟨n, h⟩ else b.1 n) = b.1 n := by
        obtain ⟨N, hN⟩ := F.bddAbove
        refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
        have hnot : n ∉ F := fun hmem ↦ by have := hN hmem; omega
        simp [hnot]
      exact hb.congr' (hev.mono fun _ h ↦ h.symm)⟩⟩, fun n ↦ by
    rw [scalPlusC0NatEval_apply, scalPlusC0NatEval_apply]⟩

/-- Every orbit `t ↦ innerTwistedGroup id scalPlusC0NatGen t a` in `ScalPlusC0Nat` has compact
closure. -/
theorem isCompact_orbit_scalPlusC0Nat (a : ScalPlusC0Nat) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a)) := by
  obtain ⟨c, hc⟩ := (mem_scalPlusC0Nat_iff a.1).mp a.2
  let b : ScalPlusC0Nat := c • 1
  have hb_lim : Tendsto (fun n : ℕ ↦ b.1 n) atTop (𝓝 (c • (1 : Mat2))) := by
    have hb_eq : (fun n : ℕ ↦ b.1 n) = fun _ : ℕ ↦ c • (1 : Mat2) := funext fun n ↦ by
      simp [b]
    rw [hb_eq]
    exact tendsto_const_nhds
  have hunif : ∀ (n : ℕ) (t : ℝ),
      ‖scalPlusC0NatEval n
          (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a) -
        scalPlusC0NatEval n b‖ ≤ 4 * ‖a.1 n - c • (1 : Mat2)‖ := fun n t ↦ by
    rw [scalPlusC0Nat_flow_apply, scalPlusC0NatEval_apply]
    have hb_eval : b.1 n = c • (1 : Mat2) := by simp [b]
    rw [hb_eval, twistMat_sub_smul_one]
    exact norm_twistMat_le
      (u := Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I * t))
      (by rw [Complex.norm_exp]; simp) _
  have hnorm_ub : ∀ (n : ℕ) (t : ℝ),
      ‖scalPlusC0NatEval n
          (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a)‖ ≤
        4 * ‖a‖ := fun n t ↦ by
    rw [scalPlusC0Nat_flow_apply]
    exact (norm_twistMat_le
      (u := Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I * t))
      (by rw [Complex.norm_exp]; simp) (a.1 n)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 n) (by norm_num))
  have hf_lim : Tendsto (fun n : ℕ ↦ 4 * ‖a.1 n - c • (1 : Mat2)‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa using (hc.sub (tendsto_const_nhds (x := c • (1 : Mat2)))).norm.const_mul 4
  exact isCompact_orbit_of_cofinite_bound scalPlusC0NatEval
    (fun x C hC hn ↦ lp.norm_le_of_forall_le hC hn) scalPlusC0NatGen a b
    (fun n ↦ 4 * ‖a.1 n - c • (1 : Mat2)‖) hf_lim hunif hnorm_ub
    (scalPlusC0Nat_patch b c hb_lim)

/-- Single-site `(0, 1)` matrix-unit sequence at index `n : ℕ` with scalar `z : ℂ` in
`ScalPlusC0Nat`. -/
@[expose]
def scalPlusC0NatSingle01 (n : ℕ) (z : ℂ) : ScalPlusC0Nat :=
  ⟨⟨fun m : ℕ ↦ if m = n then z • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) else 0,
    memℓp_infty ⟨‖z‖, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      split_ifs
      · rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg z) (norm_matrix_single_le 0 1)
      · simp [norm_nonneg]⟩⟩,
    ⟨0, tendsto_atTop_of_eventually_const (i₀ := n + 1) fun m hm ↦ by
      have hne : m ≠ n := by omega
      simp [hne]⟩⟩

@[simp, grind =]
theorem scalPlusC0NatSingle01_apply (n : ℕ) (z : ℂ) (m : ℕ) :
    (scalPlusC0NatSingle01 n z).1 m =
      if m = n then z • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := rfl

/-- The harmonic sequence `a n = (n + 1)⁻¹ • E_{01}` in `ScalPlusC0Nat`. -/
@[expose]
def scalPlusC0NatHarmonic : ScalPlusC0Nat :=
  ⟨⟨fun n : ℕ ↦ (((n : ℂ) + 1)⁻¹) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ),
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [norm_smul]
      have hinv : ‖((n : ℂ) + 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by exact_mod_cast Complex.norm_of_nonneg hpos.le]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_matrix_single_le 0 1)).trans hinv⟩⟩,
    ⟨0, by
      rw [zero_smul]
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h0 ε hε)
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right, norm_smul]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_lt : ‖((n : ℂ) + 1)⁻¹‖ < ε := by
        rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
        have hN' := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)] at hN'
        exact hN'
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_matrix_single_le 0 1)).trans_lt hn_lt⟩⟩

@[simp, grind =]
theorem scalPlusC0NatHarmonic_apply (n : ℕ) :
    scalPlusC0NatHarmonic.1 n =
      (((n : ℂ) + 1)⁻¹) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private def scalPlusC0NatSiteProjLM (k : ℕ) : ScalPlusC0Nat →ₗ[ℂ] ScalPlusC0Nat where
  toFun a :=
    ⟨⟨fun m : ℕ ↦ if m = k then a.1 k else 0,
      memℓp_infty ⟨‖a‖, by
        rintro _ ⟨m, rfl⟩
        dsimp only
        split_ifs
        · exact lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 k
        · simp [norm_nonneg]⟩⟩,
      ⟨0, tendsto_atTop_of_eventually_const (i₀ := k + 1) fun m hm ↦ by
        have hne : m ≠ k := by omega
        simp [hne]⟩⟩
  map_add' x y := by
    refine scalPlusC0Nat_ext fun m i j ↦ ?_
    change (if m = k then (x + y).1 k else 0) i j =
      ((if m = k then x.1 k else 0) + (if m = k then y.1 k else 0)) i j
    split_ifs <;> simp
  map_smul' c x := by
    refine scalPlusC0Nat_ext fun m i j ↦ ?_
    change (if m = k then (c • x).1 k else 0) i j =
      ((c • (⟨⟨fun m : ℕ ↦ if m = k then x.1 k else 0, _⟩, _⟩ : ScalPlusC0Nat)).1 m) i j
    simp only [Subalgebra.coe_smul, lp.coeFn_smul, Pi.smul_apply]
    split_ifs <;> simp

private def scalPlusC0NatSiteProj (k : ℕ) : ScalPlusC0Nat →L[ℂ] ScalPlusC0Nat :=
  (scalPlusC0NatSiteProjLM k).mkContinuous 1 fun a ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg a) fun m ↦ ?_
    change ‖if m = k then a.1 k else 0‖ ≤ ‖a‖
    split_ifs
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 k
    · simp [norm_nonneg]

@[simp]
private lemma scalPlusC0NatSiteProj_apply (k : ℕ) (a : ScalPlusC0Nat) (m : ℕ) :
    (scalPlusC0NatSiteProj k a).1 m = if m = k then a.1 k else 0 := rfl

private lemma scalPlusC0NatSiteProj_comm (k : ℕ) (t : ℝ) (a : ScalPlusC0Nat) :
    scalPlusC0NatSiteProj k
        (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a) =
      innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t
        (scalPlusC0NatSiteProj k a) := by
  refine scalPlusC0Nat_ext fun m i j ↦ ?_
  change ((if m = k then
      scalPlusC0NatEval k
        (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t a)
    else 0) i j) =
    (scalPlusC0NatEval m
      (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t
        (scalPlusC0NatSiteProj k a)) i j)
  rw [scalPlusC0Nat_flow_apply a t k, scalPlusC0Nat_flow_apply (scalPlusC0NatSiteProj k a) t m]
  rcases eq_or_ne m k with rfl | hne
  · simp
  · simp only [hne, ↓reduceIte, twistMat, scalPlusC0NatSiteProj_apply, Matrix.zero_apply,
      mul_zero]
    fin_cases i <;> fin_cases j <;> rfl

private lemma scalPlusC0NatSingle01_eig (k : ℕ) (z : ℂ) (t : ℝ) :
    innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen t
      (scalPlusC0NatSingle01 k z) =
      Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I * t) •
        scalPlusC0NatSingle01 k z :=
  diagGen_single01_eig scalPlusC0NatEval (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun x y hxy ↦ scalPlusC0Nat_ext fun n i j ↦ congrArg (fun M : Mat2 ↦ M i j) (hxy n))
    (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) scalPlusC0NatGen scalPlusC0NatGen_eq_mul_I
    (scalPlusC0NatSingle01 k z) k z
    (by
      rw [scalPlusC0NatEval_apply, scalPlusC0NatSingle01_apply]
      simp [Matrix.smul_single])
    (fun m hm ↦ by
      rw [scalPlusC0NatEval_apply, scalPlusC0NatSingle01_apply]
      simp [hm])
    t

/-- At frequency `ω = 1 / (n + 1)`, the Fourier--Bohr coefficient of `scalPlusC0NatHarmonic` is
the single-site matrix-unit sequence `scalPlusC0NatSingle01 n ((n + 1)⁻¹)`. -/
theorem bohrCoeff_scalPlusC0NatHarmonic_inv_succ (n : ℕ) :
    bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
      isCompact_orbit_scalPlusC0Nat (1 / ((n : ℝ) + 1)) scalPlusC0NatHarmonic =
      scalPlusC0NatSingle01 n (((n : ℂ) + 1)⁻¹) := by
  refine scalPlusC0Nat_ext fun k i j ↦ ?_
  have hcomm :=
    (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat)
      scalPlusC0NatGen).bohrProj_comm_of_comm
      (isComplexLinear_innerTwistedGroup _ _) isCompact_orbit_scalPlusC0Nat
      (1 / ((n : ℝ) + 1)) (scalPlusC0NatSiteProj k) (scalPlusC0NatSiteProj_comm k)
  have hproj_apply := (congrArg (fun T : ScalPlusC0Nat →L[ℂ] ScalPlusC0Nat ↦
    (T scalPlusC0NatHarmonic).1 k i j) hcomm).symm
  simp only [ContinuousLinearMap.comp_apply, ← bohrCoeff_def] at hproj_apply
  rw [scalPlusC0NatSiteProj_apply] at hproj_apply
  simp only [↓reduceIte] at hproj_apply
  have hsite : scalPlusC0NatSiteProj k scalPlusC0NatHarmonic =
      scalPlusC0NatSingle01 k (((k : ℂ) + 1)⁻¹) := by
    refine scalPlusC0Nat_ext fun m a b ↦ ?_
    rw [scalPlusC0NatSiteProj_apply, scalPlusC0NatSingle01_apply]
    split_ifs <;> simp
  rw [hsite] at hproj_apply
  have hself : bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
      isCompact_orbit_scalPlusC0Nat (1 / ((k : ℝ) + 1))
      (scalPlusC0NatSingle01 k (((k : ℂ) + 1)⁻¹)) =
      scalPlusC0NatSingle01 k (((k : ℂ) + 1)⁻¹) := by
    rw [bohrCoeff_def]
    exact ((innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat)
      scalPlusC0NatGen).bohrProj_apply_eq_self_iff
      (isComplexLinear_innerTwistedGroup _ _) isCompact_orbit_scalPlusC0Nat
      (1 / ((k : ℝ) + 1)) _).mpr (scalPlusC0NatSingle01_eig k (((k : ℂ) + 1)⁻¹))
  rcases eq_or_ne k n with rfl | hne
  · rw [hproj_apply, hself]
  · have hω_ne : (1 / ((n : ℝ) + 1)) ≠ (1 / ((k : ℝ) + 1)) := by
      intro heq
      have h1 : ((n : ℝ) + 1)⁻¹ = ((k : ℝ) + 1)⁻¹ := by simpa only [one_div] using heq
      have h2 : (n : ℝ) + 1 = (k : ℝ) + 1 := inv_injective h1
      have h3 : (n : ℝ) = k := add_right_cancel h2
      exact hne (Nat.cast_injective h3.symm)
    have horth :=
      (innerTwistedGroup (ContinuousLinearMap.id ℂ ScalPlusC0Nat)
        scalPlusC0NatGen).bohrProj_bohrProj_eq_zero
        (isComplexLinear_innerTwistedGroup _ _) isCompact_orbit_scalPlusC0Nat hω_ne
        (scalPlusC0NatSingle01 k (((k : ℂ) + 1)⁻¹))
    change bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
        isCompact_orbit_scalPlusC0Nat (1 / ((n : ℝ) + 1))
        (bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
          isCompact_orbit_scalPlusC0Nat (1 / ((k : ℝ) + 1))
          (scalPlusC0NatSingle01 k (((k : ℂ) + 1)⁻¹))) = 0 at horth
    rw [hself] at horth
    rw [hproj_apply, horth]
    simp [hne]

/-- Norm of the Fourier--Bohr coefficient of `scalPlusC0NatHarmonic` at frequency `1 / (n + 1)`. -/
theorem norm_bohrCoeff_scalPlusC0NatHarmonic_inv_succ (n : ℕ) :
    ‖bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
      isCompact_orbit_scalPlusC0Nat (1 / ((n : ℝ) + 1)) scalPlusC0NatHarmonic‖ =
      ((n : ℝ) + 1)⁻¹ := by
  rw [bohrCoeff_scalPlusC0NatHarmonic_inv_succ n]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnormC : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by exact_mod_cast Complex.norm_of_nonneg hpos.le]
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
    change ‖(scalPlusC0NatSingle01 n (((n : ℂ) + 1)⁻¹)).1 m‖ ≤ _
    rw [scalPlusC0NatSingle01_apply]
    split_ifs
    · rw [norm_smul, hnormC]
      exact mul_le_of_le_one_right (by positivity) (norm_matrix_single_le 0 1)
    · simp only [norm_zero]
      positivity
  · have h1 : ((n : ℝ) + 1)⁻¹ ≤
        ‖(scalPlusC0NatSingle01 n (((n : ℂ) + 1)⁻¹)).1 n‖ := by
      have h01 := norm_matrix_entry_le ((scalPlusC0NatSingle01 n (((n : ℂ) + 1)⁻¹)).1 n) 0 1
      simpa [hnormC] using h01
    exact h1.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n)

/-- **Disproof 4.2(b) (`main.tex:624`)**: on the separable unital complex Banach algebra
`ScalPlusC0Nat`, `scalPlusC0NatGen` satisfies all hypotheses of Theorem 4.2, yet the Fourier--Bohr
series of `scalPlusC0NatHarmonic` fails to converge absolutely in norm. -/
theorem not_summable_norm_bohrCoeff_scalPlusC0Nat :
    ¬ Summable (fun ω : ℝ ↦
      ‖bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
        isCompact_orbit_scalPlusC0Nat ω scalPlusC0NatHarmonic‖) := by
  intro hsum
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have h1 : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by simpa only [f, one_div] using hmn
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h1
    exact Nat.cast_injective (add_right_cancel h2)
  have hsum_nat : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
    have hcomp : Summable (fun n : ℕ ↦
        ‖bohrCoeff (ContinuousLinearMap.id ℂ ScalPlusC0Nat) scalPlusC0NatGen
          isCompact_orbit_scalPlusC0Nat (1 / ((n : ℝ) + 1)) scalPlusC0NatHarmonic‖) :=
      hsum.comp_injective hf_inj
    exact hcomp.congr fun n ↦ norm_bohrCoeff_scalPlusC0NatHarmonic_inv_succ n
  have hsum_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / n) := by
    rw [← summable_nat_add_iff 1]
    simpa [one_div] using hsum_nat
  exact Real.not_summable_one_div_natCast hsum_shift

end NonSummableBohrSeries

/-! ### 4. Uncountable Bohr Spectrum without Separability (`main.tex:626, 204`) -/

section UncountableBohrSpectrum

/-- The closed unit interval `[0, 1]` as a subtype of `ℝ`. -/
abbrev I01 := Set.Icc (0 : ℝ) 1

/-- The non-separable unital complex Banach algebra `DiagPlusC0Unit` of bounded matrix-valued
functions `[0, 1] → M₂(ℂ)` whose off-diagonal entries tend to `0` along `Filter.cofinite`. -/
@[expose]
def DiagPlusC0Unit : Subalgebra ℂ (lp (fun _ : I01 ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤) where
  carrier := {a : lp (fun _ : I01 ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤ |
    Tendsto (fun s : I01 ↦ a s 0 1) cofinite (𝓝 0) ∧
    Tendsto (fun s : I01 ↦ a s 1 0) cofinite (𝓝 0)}
  mul_mem' := by
    rintro a b ⟨ha01, ha10⟩ ⟨hb01, hb10⟩
    have ha_bd : ∀ i j : Fin 2, ∀ s : I01, ‖a s i j‖ ≤ ‖a‖ := fun i j s ↦
      (norm_matrix_entry_le (a s) i j).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a s)
    have hb_bd : ∀ i j : Fin 2, ∀ s : I01, ‖b s i j‖ ≤ ‖b‖ := fun i j s ↦
      (norm_matrix_entry_le (b s) i j).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero b s)
    refine ⟨?_, ?_⟩
    · have h01 : (fun s : I01 ↦ (a * b) s 0 1) =
          fun s : I01 ↦ a s 0 0 * b s 0 1 + b s 1 1 * a s 0 1 := by
        ext s; change (a s * b s) 0 1 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [h01]
      simpa using (tendsto_zero_mul_of_bounded (ha_bd 0 0) hb01).add
        (tendsto_zero_mul_of_bounded (hb_bd 1 1) ha01)
    · have h10 : (fun s : I01 ↦ (a * b) s 1 0) =
          fun s : I01 ↦ b s 0 0 * a s 1 0 + a s 1 1 * b s 1 0 := by
        ext s; change (a s * b s) 1 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [h10]
      simpa using (tendsto_zero_mul_of_bounded (hb_bd 0 0) ha10).add
        (tendsto_zero_mul_of_bounded (ha_bd 1 1) hb10)
  one_mem' := ⟨by
    simp only [Fin.isValue, lp.infty_coeFn_one, Pi.one_apply, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne]
    exact tendsto_const_nhds, by
    simp only [Fin.isValue, lp.infty_coeFn_one, Pi.one_apply, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne]
    exact tendsto_const_nhds⟩
  add_mem' := by
    rintro a b ⟨ha01, ha10⟩ ⟨hb01, hb10⟩
    exact ⟨by simpa using ha01.add hb01, by simpa using ha10.add hb10⟩
  zero_mem' := ⟨by
    simp only [Fin.isValue, ZeroMemClass.coe_zero, PreLp.zero_apply, Matrix.zero_apply]
    exact tendsto_const_nhds, by
    simp only [Fin.isValue, ZeroMemClass.coe_zero, PreLp.zero_apply, Matrix.zero_apply]
    exact tendsto_const_nhds⟩
  algebraMap_mem' c := ⟨by
    simp only [Algebra.algebraMap_eq_smul_one]
    change Tendsto (fun _ : I01 ↦ (c • (1 : Mat2)) 0 1) cofinite (𝓝 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero]
    exact tendsto_const_nhds, by
    simp only [Algebra.algebraMap_eq_smul_one]
    change Tendsto (fun _ : I01 ↦ (c • (1 : Mat2)) 1 0) cofinite (𝓝 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero]
    exact tendsto_const_nhds⟩

instance : NormedRing DiagPlusC0Unit :=
  Subalgebra.normedRing DiagPlusC0Unit

instance : SeminormedRing DiagPlusC0Unit :=
  Subalgebra.seminormedRing DiagPlusC0Unit

instance : NonUnitalNormedRing DiagPlusC0Unit :=
  NormedRing.toNonUnitalNormedRing

instance : NonUnitalSeminormedRing DiagPlusC0Unit :=
  SeminormedRing.toNonUnitalSeminormedRing

instance : NormedAddCommGroup DiagPlusC0Unit :=
  NonUnitalNormedRing.toNormedAddCommGroup

instance : SeminormedAddCommGroup DiagPlusC0Unit :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance : NormedAlgebra ℂ DiagPlusC0Unit :=
  Subalgebra.toNormedAlgebra DiagPlusC0Unit

instance : NormedSpace ℂ DiagPlusC0Unit :=
  NormedAlgebra.toNormedSpace (𝕜' := DiagPlusC0Unit)

@[simp, grind =]
theorem mem_diagPlusC0Unit_iff (a : lp (fun _ : I01 ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤) :
    a ∈ DiagPlusC0Unit ↔
      Tendsto (fun s : I01 ↦ a s 0 1) cofinite (𝓝 0) ∧
      Tendsto (fun s : I01 ↦ a s 1 0) cofinite (𝓝 0) :=
  Iff.rfl

private lemma diagPlusC0Unit_ext {x y : DiagPlusC0Unit}
    (h : ∀ (s : I01) (i j : Fin 2), x.1 s i j = y.1 s i j) : x = y :=
  Subtype.ext (lp.ext (funext fun s ↦ Matrix.ext (h s)))

/-- `DiagPlusC0Unit` is norm-closed in `ℓ∞([0, 1], M₂(ℂ))`. -/
theorem isClosed_diagPlusC0Unit :
    IsClosed (DiagPlusC0Unit : Set (lp (fun _ : I01 ↦ Matrix (Fin 2) (Fin 2) ℂ) ⊤)) := by
  refine isSeqClosed_iff_isClosed.mp fun u a hu hlim ↦ ?_
  have hcomp : ∀ i j : Fin 2,
      (∀ k : ℕ, Tendsto (fun s : I01 ↦ u k s i j) cofinite (𝓝 0)) →
      Tendsto (fun s : I01 ↦ a s i j) cofinite (𝓝 0) := by
    intro i j hk_lim
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity))
    have hKu : dist (u K) a < ε / 2 := hK K le_rfl
    have hev := Metric.tendsto_nhds.mp (hk_lim K) (ε / 2) (by positivity)
    refine hev.mono fun s hs ↦ ?_
    have h1 : dist (a s i j) (u K s i j) < ε / 2 := by
      rw [Complex.dist_eq]
      exact (norm_matrix_entry_le (a s - u K s) i j).trans_lt
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero (a - u K) s).trans_lt
          (by simpa [dist_comm, dist_eq_norm] using hKu))
    exact (dist_triangle (a s i j) (u K s i j) 0).trans_lt (by linarith)
  exact ⟨hcomp 0 1 fun k ↦ (hu k).1, hcomp 1 0 fun k ↦ (hu k).2⟩

instance : CompleteSpace DiagPlusC0Unit :=
  @IsClosed.completeSpace_coe _ _ _ _ isClosed_diagPlusC0Unit

private def diagPlusC0UnitEval (s : I01) : DiagPlusC0Unit →L[ℂ] Mat2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a.1 s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c a ↦ by simp }
    1
    fun a ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 s

@[simp]
private lemma diagPlusC0UnitEval_apply (s : I01) (a : DiagPlusC0Unit) :
    diagPlusC0UnitEval s a = a.1 s := rfl

/-- The diagonal generator `X s = diag(i s, 0)` in `DiagPlusC0Unit`. -/
@[expose]
def diagPlusC0UnitGen : DiagPlusC0Unit :=
  ⟨⟨fun s : I01 ↦ Matrix.diagonal ![Complex.I * (s.1 : ℂ), 0],
    memℓp_infty ⟨1, by
      rintro _ ⟨s, rfl⟩
      dsimp only
      have hval : (Matrix.diagonal ![Complex.I * (s.1 : ℂ), 0] : Mat2) =
          Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then Complex.I * (s.1 : ℂ) else 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hval, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · simp [abs_of_nonneg s.2.1, s.2.2]
      · simp⟩⟩,
    ⟨by
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne]
      exact tendsto_const_nhds, by
      simp only [Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_ne]
      exact tendsto_const_nhds⟩⟩

@[simp, grind =]
theorem diagPlusC0UnitGen_apply (s : I01) :
    diagPlusC0UnitGen.1 s = Matrix.diagonal ![Complex.I * (s.1 : ℂ), 0] := rfl

private lemma diagPlusC0UnitGen_eq_mul_I (s : I01) :
    diagPlusC0UnitEval s diagPlusC0UnitGen =
      Matrix.diagonal ![Complex.I * (s.1 : ℂ), 0] := by
  rw [diagPlusC0UnitEval_apply, diagPlusC0UnitGen_apply]

private def diagPlusC0UnitDiagPart (a : DiagPlusC0Unit) : DiagPlusC0Unit :=
  ⟨⟨fun s : I01 ↦ Matrix.diagonal ![a.1 s 0 0, a.1 s 1 1],
    memℓp_infty ⟨‖a‖, by
      rintro _ ⟨s, rfl⟩
      dsimp only
      have hval : (Matrix.diagonal ![a.1 s 0 0, a.1 s 1 1] : Mat2) =
          Matrix.diagonal (fun i : Fin 2 ↦ a.1 s i i) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hval, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i ↦ ?_
      exact (norm_matrix_entry_le (a.1 s) i i).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 s)⟩⟩,
    ⟨by
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne]
      exact tendsto_const_nhds, by
      simp only [Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_ne]
      exact tendsto_const_nhds⟩⟩

private lemma diagPlusC0Unit_flow_apply (a : DiagPlusC0Unit) (t : ℝ) (s : I01) :
    diagPlusC0UnitEval s
        (innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen t a) =
      twistMat (Complex.exp ((s.1 : ℂ) * Complex.I * t)) (a.1 s) :=
  diagGen_flow_apply diagPlusC0UnitEval (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun r : I01 ↦ r.1) diagPlusC0UnitGen diagPlusC0UnitGen_eq_mul_I a t s

private lemma diagPlusC0Unit_patch (b : DiagPlusC0Unit)
    (F : Finset I01) (w : F → Mat2) :
    ∃ y : DiagPlusC0Unit, ∀ s : I01,
      diagPlusC0UnitEval s y = if h : s ∈ F then w ⟨s, h⟩ else diagPlusC0UnitEval s b := by
  let C : ℝ := max ‖b‖ ((F.attach.sup fun s : F ↦ ‖w s‖₊ : ℝ≥0) : ℝ)
  have hfin_ev : ∀ i j : Fin 2,
      Tendsto (fun s : I01 ↦ b.1 s i j) cofinite (𝓝 0) →
      Tendsto (fun s : I01 ↦ (if h : s ∈ F then w ⟨s, h⟩ else b.1 s) i j) cofinite (𝓝 0) := by
    intro i j hbij
    have hev : ∀ᶠ s : I01 in cofinite,
        b.1 s i j = (if h : s ∈ F then w ⟨s, h⟩ else b.1 s) i j := by
      rw [Filter.eventually_cofinite]
      refine (F.finite_toSet).subset fun s hs ↦ ?_
      by_contra hnot
      have hnot' : ¬ (s ∈ F) := hnot
      apply hs
      simp [hnot']
    exact hbij.congr' hev
  refine ⟨⟨⟨fun s : I01 ↦ if h : s ∈ F then w ⟨s, h⟩ else b.1 s,
    memℓp_infty ⟨C, by
      rintro _ ⟨s, rfl⟩
      dsimp only
      split_ifs with hs
      · exact le_trans (by
          exact_mod_cast (Finset.le_sup (f := fun s : F ↦ ‖w s‖₊) (Finset.mem_attach F ⟨s, hs⟩)))
          (le_max_right _ _)
      · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero b.1 s).trans (le_max_left _ _)⟩⟩,
    ⟨hfin_ev 0 1 b.2.1, hfin_ev 1 0 b.2.2⟩⟩, fun s ↦ by
    rw [diagPlusC0UnitEval_apply, diagPlusC0UnitEval_apply]⟩

/-- Every orbit `t ↦ innerTwistedGroup id diagPlusC0UnitGen t a` in `DiagPlusC0Unit` has compact
closure. -/
theorem isCompact_orbit_diagPlusC0Unit (a : DiagPlusC0Unit) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen t a)) := by
  let b : DiagPlusC0Unit := diagPlusC0UnitDiagPart a
  have hunif : ∀ (s : I01) (t : ℝ),
      ‖diagPlusC0UnitEval s
          (innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen t a) -
        diagPlusC0UnitEval s b‖ ≤ ‖a.1 s 0 1‖ + ‖a.1 s 1 0‖ := fun s t ↦ by
    rw [diagPlusC0Unit_flow_apply, diagPlusC0UnitEval_apply]
    exact norm_twistMat_sub_diag_le
      (u := Complex.exp ((s.1 : ℂ) * Complex.I * t))
      (by rw [Complex.norm_exp]; simp) (a.1 s)
  have hnorm_ub : ∀ (s : I01) (t : ℝ),
      ‖diagPlusC0UnitEval s
          (innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen t a)‖ ≤
        4 * ‖a‖ := fun s t ↦ by
    rw [diagPlusC0Unit_flow_apply]
    exact (norm_twistMat_le
      (u := Complex.exp ((s.1 : ℂ) * Complex.I * t))
      (by rw [Complex.norm_exp]; simp) (a.1 s)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 s) (by norm_num))
  have hf_lim : Tendsto (fun s : I01 ↦ ‖a.1 s 0 1‖ + ‖a.1 s 1 0‖) cofinite (𝓝 0) := by
    rcases (mem_diagPlusC0Unit_iff a.1).mp a.2 with ⟨h01, h10⟩
    simpa using h01.norm.add h10.norm
  exact isCompact_orbit_of_cofinite_bound diagPlusC0UnitEval
    (fun x C hC hs ↦ lp.norm_le_of_forall_le hC hs) diagPlusC0UnitGen a b
    (fun s ↦ ‖a.1 s 0 1‖ + ‖a.1 s 1 0‖) hf_lim hunif hnorm_ub
    (diagPlusC0Unit_patch b)

private def diagPlusC0UnitSingle01 (s₀ : I01) : DiagPlusC0Unit :=
  ⟨⟨fun s : I01 ↦ if s = s₀ then (Matrix.single 0 1 1 : Mat2) else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨s, rfl⟩
      dsimp only
      split_ifs
      · exact norm_matrix_single_le 0 1
      · simp⟩⟩,
    ⟨by
      refine tendsto_nhds_of_eventually_eq ?_
      rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton s₀).subset fun s hs ↦ ?_
      by_contra hne
      have hne' : s ≠ s₀ := hne
      apply hs
      simp [hne'],
    by
      refine tendsto_nhds_of_eventually_eq ?_
      rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton s₀).subset fun s hs ↦ ?_
      by_contra hne
      have hne' : s ≠ s₀ := hne
      apply hs
      simp [hne']⟩⟩

@[simp]
private lemma diagPlusC0UnitSingle01_apply (s₀ s : I01) :
    (diagPlusC0UnitSingle01 s₀).1 s =
      if s = s₀ then (Matrix.single 0 1 1 : Mat2) else 0 := rfl

/-- **Disproof 4.2(c), part 1 (`main.tex:626, 204`)**: every `i s` with `s ∈ [0, 1]` belongs to the
Bohr spectrum of `diagPlusC0UnitGen` on `DiagPlusC0Unit`. -/
theorem Icc_image_subset_bohrSpectrum_diagPlusC0Unit :
    (fun s : ℝ ↦ (s : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1 ⊆
      bohrSpectrum (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen
        isCompact_orbit_diagPlusC0Unit := by
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_bohrSpectrum_iff]
  refine ⟨s, rfl, ?_⟩
  intro hzero
  let s₀ : I01 := ⟨s, hs⟩
  have heig : ∀ t : ℝ,
      innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen t
        (diagPlusC0UnitSingle01 s₀) =
        Complex.exp ((s : ℂ) * Complex.I * t) • diagPlusC0UnitSingle01 s₀ :=
    diagGen_single01_eig diagPlusC0UnitEval (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun x y hxy ↦ diagPlusC0Unit_ext fun r i j ↦ congrArg (fun M : Mat2 ↦ M i j) (hxy r))
      (fun r : I01 ↦ r.1) diagPlusC0UnitGen diagPlusC0UnitGen_eq_mul_I
      (diagPlusC0UnitSingle01 s₀) s₀ 1
      (by
        rw [diagPlusC0UnitEval_apply, diagPlusC0UnitSingle01_apply]
        simp)
      (fun r hr ↦ by
        rw [diagPlusC0UnitEval_apply, diagPlusC0UnitSingle01_apply]
        simp [hr])
  have hself : bohrCoeff (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen
      isCompact_orbit_diagPlusC0Unit s (diagPlusC0UnitSingle01 s₀) =
      diagPlusC0UnitSingle01 s₀ := by
    rw [bohrCoeff_def]
    exact ((innerTwistedGroup (ContinuousLinearMap.id ℂ DiagPlusC0Unit)
      diagPlusC0UnitGen).bohrProj_apply_eq_self_iff
      (isComplexLinear_innerTwistedGroup _ _) isCompact_orbit_diagPlusC0Unit s _).mpr heig
  rw [hzero, zero_apply] at hself
  have h01 := congrArg (fun a : DiagPlusC0Unit ↦ a.1 s₀ 0 1) hself
  simp at h01

/-- **Disproof 4.2(c), part 2 (`main.tex:626, 204`)**: on the non-separable Banach algebra
`DiagPlusC0Unit`,
  the global Bohr spectrum `bohrSpectrum id diagPlusC0UnitGen ...` is uncountable. -/
theorem not_countable_bohrSpectrum_diagPlusC0Unit :
    ¬ (bohrSpectrum (ContinuousLinearMap.id ℂ DiagPlusC0Unit) diagPlusC0UnitGen
      isCompact_orbit_diagPlusC0Unit).Countable := by
  intro hcnt
  let f : ℝ → ℂ := fun s ↦ (s : ℂ) * Complex.I
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hmul : (x : ℂ) = (y : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hxy
    exact Complex.ofReal_injective hmul
  have hIcc_cnt : (Set.Icc (0 : ℝ) 1).Countable :=
    (hcnt.preimage hf_inj).mono (Set.image_subset_iff.mp
      Icc_image_subset_bohrSpectrum_diagPlusC0Unit)
  rw [Cardinal.Real.Icc_countable_iff] at hIcc_cnt
  linarith

end UncountableBohrSpectrum

end

end Papers.arxiv_2511_21026
