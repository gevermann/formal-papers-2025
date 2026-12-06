module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.GroupOperators

import Mathlib.Analysis.PSeries

/-!
# Discrete Multidimensional `GL_d(ℝ)` Hausdorff Operators (Remark 1)

Formalization of Remark 1 (`Bdd_Lq_Lp_arXiv.tex:314-324`) from A. R. Mirotin, *Boundedness of
Hausdorff-type operators with two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`),
together with exact operator-norm equality and harmonic-series sharpness witnesses.

## Main declarations

* `Papers.arxiv_2506_14333.discreteMatrixHausdorffOp`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOp_def`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOp_apply`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOp_eq_hausdorffOneVarOp`.
* `Papers.arxiv_2506_14333.agreesWeaklyWith_glMulVec`,
  `Papers.arxiv_2506_14333.hausdorffOneVarNorm_count_glMulVec_eq`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_discreteMatrixHausdorffOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_discreteMatrixHausdorffOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_discreteMatrixHausdorffOpCLM_le`.
* `Papers.arxiv_2506_14333.norm_discreteMatrixHausdorffOpCLM_one_eq`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOpCLM_twoPow_norm_eq`,
  `Papers.arxiv_2506_14333.discreteMatrixHausdorffOp_harmonic_sharpness`.

## Source correspondence

* Section 2, Remark 1 (`Bdd_Lq_Lp_arXiv.tex:314-324`): `discreteMatrixHausdorffOp`,
  `agreesWeaklyWith_glMulVec`, `hausdorffOneVarNorm_count_glMulVec_eq`,
  `discreteMatrixHausdorffOpCLM`, `norm_discreteMatrixHausdorffOpCLM_one_eq`,
  `discreteMatrixHausdorffOpCLM_twoPow_norm_eq`, and `discreteMatrixHausdorffOp_harmonic_sharpness`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped Braconnier ENNReal NNReal

section DiscreteMatrixOperators

/-- Discrete Hausdorff-type operator associated with a sequence `φ : ℤ → ℂ` and invertible
matrices `A : ℤ → GL_d(ℝ)` acting on `f : (Fin d → ℝ) → ℂ` by
`x ↦ ∑' k : ℤ, φ k * f ((A k).val.mulVec x)`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteMatrixHausdorffOp {d : ℕ} (φ : ℤ → ℂ)
    (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑' k : ℤ, φ k * f ((A k).val.mulVec x)

/-- Function-level defining equation for `discreteMatrixHausdorffOp`. -/
theorem discreteMatrixHausdorffOp_def {d : ℕ} (φ : ℤ → ℂ)
    (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ) :
    discreteMatrixHausdorffOp φ A f = fun x ↦ ∑' k : ℤ, φ k * f ((A k).val.mulVec x) := by
  rfl

/-- Pointwise evaluation of `discreteMatrixHausdorffOp`. -/
@[simp, grind =]
theorem discreteMatrixHausdorffOp_apply {d : ℕ} (φ : ℤ → ℂ)
    (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    discreteMatrixHausdorffOp φ A f x = ∑' k : ℤ, φ k * f ((A k).val.mulVec x) := by
  rfl

/-- Identification of `discreteMatrixHausdorffOp` with `hausdorffOneVarOp` over
`(ℤ, Measure.count)` for summable slices. -/
theorem discreteMatrixHausdorffOp_eq_hausdorffOneVarOp {d : ℕ} (φ : ℤ → ℂ)
    (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ)
    (hs : Summable (fun k : ℤ ↦ φ k * f ((A k).val.mulVec x))) :
    discreteMatrixHausdorffOp φ A f x =
      hausdorffOneVarOp φ (fun k x ↦ (A k).val.mulVec x) Measure.count f x := by
  simp only [discreteMatrixHausdorffOp_apply, hausdorffOneVarOp_apply, smul_eq_mul]
  rw [integral_countable (integrable_count_iff.mpr hs.norm)]
  exact tsum_congr fun k ↦ by simp [measureReal_def]

/-- A sequence of invertible matrices `A : ℤ → GL_d(ℝ)` agrees weakly with `volume` on
`Fin d → ℝ` via the determinant modulus `k ↦ |Matrix.det (A k).val|`. -/
theorem agreesWeaklyWith_glMulVec {d : ℕ} (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) :
    AgreesWeaklyWith (fun k x ↦ (A k).val.mulVec x) Measure.count
      (volume : Measure (Fin d → ℝ)) volume (fun k ↦ |Matrix.det (A k).val|) := by
  have h := agreesWeaklyWith_addEquivAddHaarChar (μ := Measure.count)
    (ν := (volume : Measure (Fin d → ℝ)))
    (A := fun k : ℤ ↦ glMulVecContinuousAddEquiv (A k)) Measurable.of_discrete
  have hmod : (fun k : ℤ ↦ (addEquivAddHaarChar (glMulVecContinuousAddEquiv (A k)) : ℝ)) =
      fun k ↦ |Matrix.det (A k).val| := by
    ext k
    rw [addEquivAddHaarChar_glMulVec_real, coe_nnNorm, Real.norm_eq_abs]
  rwa [hmod] at h

/-- Explicit series formula for `hausdorffOneVarNorm` over `(ℤ, Measure.count)` with determinant
weights `k ↦ |Matrix.det (A k).val|`. -/
theorem hausdorffOneVarNorm_count_glMulVec_eq {d : ℕ} (φ : ℤ → ℂ)
    (A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ) (p : ℝ≥0∞) :
    hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p =
      if p = ∞ then ∑' k : ℤ, ‖φ k‖ₑ
      else ∑' k : ℤ, ‖φ k‖ₑ * ENNReal.ofReal (|Matrix.det (A k).val| ^ (-(1 / p.toReal))) := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp [hausdorffOneVarNorm_top, lintegral_count]
  · simp [hausdorffOneVarNorm_of_ne_top _ _ _ hptop, hptop, lintegral_count]

/-- Bundled bounded `ℂ`-linear discrete matrix Hausdorff operator on
`Lp ℂ p (volume : Measure (Fin d → ℝ))` for `1 ≤ p ≤ ∞` whenever the weighted `ℓ¹` norm over `ℤ`
is finite. -/
@[nolint defsWithUnderscore]
noncomputable def discreteMatrixHausdorffOpCLM {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℤ → ℂ} {A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hφ_fin : hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤) :
    Lp ℂ p (volume : Measure (Fin d → ℝ)) →L[ℂ] Lp ℂ p (volume : Measure (Fin d → ℝ)) :=
  hausdorffOneVarOpCLM (Measurable.of_discrete : Measurable φ)
    (measurable_uncurry_add_eval_of_measurable
      (A := fun k : ℤ ↦ glMulVecContinuousAddEquiv (A k)) Measurable.of_discrete)
    (agreesWeaklyWith_glMulVec A) hφ_fin

/-- Almost-everywhere representative of `discreteMatrixHausdorffOpCLM`. -/
theorem coeFn_discreteMatrixHausdorffOpCLM {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℤ → ℂ} {A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hφ_fin : hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤)
    (f : Lp ℂ p (volume : Measure (Fin d → ℝ))) :
    discreteMatrixHausdorffOpCLM hφ_fin f =ᵐ[volume] discreteMatrixHausdorffOp φ A f := by
  have hA_meas : Measurable (Function.uncurry fun k (x : Fin d → ℝ) ↦ (A k).val.mulVec x) :=
    measurable_uncurry_add_eval_of_measurable
      (A := fun k : ℤ ↦ glMulVecContinuousAddEquiv (A k)) Measurable.of_discrete
  have hcoe := coeFn_hausdorffOneVarOpCLM (Measurable.of_discrete : Measurable φ) hA_meas
    (agreesWeaklyWith_glMulVec A) hφ_fin f
  have hint := ae_integrable_hausdorffOneVarOp (Fact.out : 1 ≤ p)
    (Measurable.of_discrete : Measurable φ) hA_meas (agreesWeaklyWith_glMulVec A) hφ_fin
    (Lp.memLp f)
  filter_upwards [hcoe, hint] with x hx_eq hx_int
  exact hx_eq.trans (discreteMatrixHausdorffOp_eq_hausdorffOneVarOp φ A f x
    (Summable.of_norm (integrable_count_iff.mp hx_int))).symm

/-- Almost-everywhere representative of `discreteMatrixHausdorffOpCLM` evaluated against any
`volume`-a.e. equal function `g : (Fin d → ℝ) → ℂ`. -/
theorem coeFn_discreteMatrixHausdorffOpCLM_of_ae_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℤ → ℂ} {A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hφ_fin : hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤)
    {f : Lp ℂ p (volume : Measure (Fin d → ℝ))} {g : (Fin d → ℝ) → ℂ}
    (hfg : (f : (Fin d → ℝ) → ℂ) =ᵐ[volume] g) :
    discreteMatrixHausdorffOpCLM hφ_fin f =ᵐ[volume] discreteMatrixHausdorffOp φ A g := by
  have hA_meas : Measurable (Function.uncurry fun k (x : Fin d → ℝ) ↦ (A k).val.mulVec x) :=
    measurable_uncurry_add_eval_of_measurable
      (A := fun k : ℤ ↦ glMulVecContinuousAddEquiv (A k)) Measurable.of_discrete
  have hcoe := coeFn_hausdorffOneVarOpCLM_of_ae_eq (Measurable.of_discrete : Measurable φ)
    hA_meas (agreesWeaklyWith_glMulVec A) hφ_fin hfg
  have hint := ae_integrable_hausdorffOneVarOp (Fact.out : 1 ≤ p)
    (Measurable.of_discrete : Measurable φ) hA_meas (agreesWeaklyWith_glMulVec A) hφ_fin
    ((Lp.memLp f).ae_eq hfg)
  filter_upwards [hcoe, hint] with x hx_eq hx_int
  exact hx_eq.trans (discreteMatrixHausdorffOp_eq_hausdorffOneVarOp φ A g x
    (Summable.of_norm (integrable_count_iff.mp hx_int))).symm

/-- Operator norm bound for `discreteMatrixHausdorffOpCLM`. -/
theorem norm_discreteMatrixHausdorffOpCLM_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℤ → ℂ} {A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hφ_fin : hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤) :
    ‖discreteMatrixHausdorffOpCLM hφ_fin‖ ≤
      (hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p).toReal :=
  norm_hausdorffOneVarOpCLM_le (Measurable.of_discrete : Measurable φ)
    (measurable_uncurry_add_eval_of_measurable
      (A := fun k : ℤ ↦ glMulVecContinuousAddEquiv (A k)) Measurable.of_discrete)
    (agreesWeaklyWith_glMulVec A) hφ_fin

private lemma enorm_complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hr,
    ENNReal.ofReal_eq_coe_nnreal hr]

private lemma measurableSet_unitCube (d : ℕ) :
    MeasurableSet (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_unitCube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [volume_pi_pi]
  simp

private lemma hausdorffOneVarNorm_count_one_eq_tsum {d : ℕ} (p : ℝ≥0∞) {φ : ℤ → ℝ}
    (hφ_nn : ∀ k, 0 ≤ φ k) :
    let A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ := fun _ ↦ 1
    let φc : ℤ → ℂ := fun k ↦ (φ k : ℂ)
    hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p =
      ∑' k : ℤ, ENNReal.ofReal (φ k) := by
  intro A φc
  rw [hausdorffOneVarNorm_count_glMulVec_eq]
  have hterm0 : ∀ k : ℤ, ‖φc k‖ₑ = ENNReal.ofReal (φ k) := fun k ↦
    enorm_complex_ofReal_nonneg (hφ_nn k)
  have hterm : ∀ k : ℤ, ‖φc k‖ₑ *
      ENNReal.ofReal (|Matrix.det (A k).val| ^ (-(1 / p.toReal))) = ENNReal.ofReal (φ k) :=
    fun k ↦ by simp [A, hterm0 k]
  split_ifs
  · simp_rw [hterm0]
  · simp_rw [hterm]

/-- Equality witness for `discreteMatrixHausdorffOpCLM`: for any `d : ℕ`, `1 ≤ p ≤ ∞`, and any
nonnegative summable sequence `φ : ℤ → ℝ` paired with the identity matrix family `A k = 1`, the
weighted `ℓ¹` norm is finite and the operator norm of `discreteMatrixHausdorffOpCLM` equals both
`∑' k : ℤ, ‖(φ k : ℂ)‖ * |Matrix.det (A k).val| ^ (-(1 / p.toReal))` and the `toReal` value of
`hausdorffOneVarNorm`. -/
theorem norm_discreteMatrixHausdorffOpCLM_one_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ : ℤ → ℝ} (hφ_nn : ∀ k, 0 ≤ φ k) (hφ_sum : Summable φ) :
    let A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ := fun _ ↦ 1
    let φc : ℤ → ℂ := fun k ↦ (φ k : ℂ)
    hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤ ∧
      ∀ hφ_fin : hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤,
        ‖discreteMatrixHausdorffOpCLM hφ_fin‖ =
            ∑' k : ℤ, ‖φc k‖ * |Matrix.det (A k).val| ^ (-(1 / p.toReal)) ∧
          ‖discreteMatrixHausdorffOpCLM hφ_fin‖ =
            (hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p).toReal := by
  intro A φc
  let c : ℝ := ∑' k : ℤ, φ k
  have hc_nn : 0 ≤ c := tsum_nonneg hφ_nn
  have hnorm_eq :
      hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p =
        ENNReal.ofReal c := by
    rw [hausdorffOneVarNorm_count_one_eq_tsum p hφ_nn]
    exact (ENNReal.ofReal_tsum_of_nonneg hφ_nn hφ_sum).symm
  refine ⟨hnorm_eq ▸ ENNReal.ofReal_lt_top, fun hφ_fin ↦ ?_⟩
  have hseries_eq : ∑' k : ℤ, ‖φc k‖ * |Matrix.det (A k).val| ^ (-(1 / p.toReal)) = c :=
    tsum_congr fun k ↦ by simp [A, φc, Real.norm_of_nonneg (hφ_nn k)]
  have hle : ‖discreteMatrixHausdorffOpCLM hφ_fin‖ ≤ c :=
    (norm_discreteMatrixHausdorffOpCLM_le hφ_fin).trans_eq
      (by rw [hnorm_eq, ENNReal.toReal_ofReal hc_nn])
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let f₀ : Lp ℂ p (volume : Measure (Fin d → ℝ)) :=
    indicatorConstLp p (measurableSet_unitCube d)
      (by rw [volume_unitCube d]; exact ENNReal.one_ne_top) (1 : ℂ)
  have hf₀_norm : ‖f₀‖ = 1 := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hne0 : (volume : Measure (Fin d → ℝ)) Q ≠ 0 := (volume_unitCube d).symm ▸ one_ne_zero
    rw [norm_indicatorConstLp' hp0 hne0, norm_one, one_mul, measureReal_def, volume_unitCube d,
      ENNReal.toReal_one, Real.one_rpow]
  have hTf₀_eq : discreteMatrixHausdorffOpCLM hφ_fin f₀ = (c : ℂ) • f₀ := by
    refine Lp.ext ?_
    have hsmul_ae : (fun x ↦ (c : ℂ) * f₀ x) =ᵐ[volume] ⇑((c : ℂ) • f₀) :=
      (Lp.coeFn_smul (c : ℂ) f₀).symm
    have hpt : ∀ x : Fin d → ℝ, discreteMatrixHausdorffOp φc A f₀ x = (c : ℂ) * f₀ x := fun x ↦ by
      rw [discreteMatrixHausdorffOp_apply]
      simp only [A, Units.val_one, Matrix.one_mulVec, tsum_mul_right]
      have hsum_c : ∑' k : ℤ, (φ k : ℂ) = (c : ℂ) :=
        (Complex.ofRealCLM.hasSum hφ_sum.hasSum).tsum_eq
      change (∑' k : ℤ, (φ k : ℂ)) * (f₀ x : ℂ) = (c : ℂ) * f₀ x
      rw [hsum_c]
    exact (coeFn_discreteMatrixHausdorffOpCLM hφ_fin f₀).trans
      (Filter.EventuallyEq.trans (ae_of_all volume hpt) hsmul_ae)
  have hge : c ≤ ‖discreteMatrixHausdorffOpCLM hφ_fin‖ := by
    calc
      c = ‖(c : ℂ)‖ * ‖f₀‖ := by
          rw [hf₀_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_nn]
      _ = ‖(c : ℂ) • f₀‖ := (norm_smul (c : ℂ) f₀).symm
      _ = ‖discreteMatrixHausdorffOpCLM hφ_fin f₀‖ := by rw [hTf₀_eq]
      _ ≤ ‖discreteMatrixHausdorffOpCLM hφ_fin‖ * ‖f₀‖ :=
          (discreteMatrixHausdorffOpCLM hφ_fin).le_opNorm f₀
      _ = ‖discreteMatrixHausdorffOpCLM hφ_fin‖ := by rw [hf₀_norm, mul_one]
  have heq_c : ‖discreteMatrixHausdorffOpCLM hφ_fin‖ = c := le_antisymm hle hge
  exact ⟨heq_c.trans hseries_eq.symm, by rw [heq_c, hnorm_eq, ENNReal.toReal_ofReal hc_nn]⟩

/-- Concrete norm-equality witness for `discreteMatrixHausdorffOpCLM`: for every dimension `d : ℕ`
and every `1 ≤ p ≤ ∞`, taking `A k = 1` and `φ k = (2⁻¹)^|k|` gives a bounded operator on
`L^p(ℝ^d)` whose exact operator norm equals `3 = ∑' k : ℤ, ‖φ k‖ * |det (A k)| ^ (-1/p)`. -/
theorem discreteMatrixHausdorffOpCLM_twoPow_norm_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ := fun _ ↦ 1
    let φr : ℤ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k.natAbs
    let φc : ℤ → ℂ := fun k ↦ (φr k : ℂ)
    hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤ ∧
      ∀ hφ_fin : hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p < ⊤,
        ‖discreteMatrixHausdorffOpCLM hφ_fin‖ =
            ∑' k : ℤ, ‖φc k‖ * |Matrix.det (A k).val| ^ (-(1 / p.toReal)) ∧
          ‖discreteMatrixHausdorffOpCLM hφ_fin‖ =
            (hausdorffOneVarNorm φc Measure.count (fun k ↦ |Matrix.det (A k).val|) p).toReal ∧
          ‖discreteMatrixHausdorffOpCLM hφ_fin‖ = 3 := by
  intro A φr φc
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hnat : Summable (fun n : ℕ ↦ φr n) := by
    simpa only [φr, Int.natAbs_natCast] using hgeom
  have hneg : Summable (fun n : ℕ ↦ φr (-(n + 1))) := by
    have heq : (fun n : ℕ ↦ φr (-(n + 1))) = fun n : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
      ext n
      dsimp [φr]
      rw [← Nat.cast_add_one, Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [heq]
    exact hgeom.mul_left (2 : ℝ)⁻¹
  have hsum : Summable φr := Summable.of_nat_of_neg_add_one hnat hneg
  have htsum : ∑' k : ℤ, φr k = 3 := by
    rw [tsum_of_nat_of_neg_add_one hnat hneg]
    have h1 : ∑' n : ℕ, φr n = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := tsum_congr fun n ↦ by simp [φr]
    have h2 : ∑' n : ℕ, φr (-(n + 1)) = (2 : ℝ)⁻¹ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        dsimp [φr]; rw [← Nat.cast_add_one, Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [h1, h2, tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
    norm_num
  obtain ⟨hfin, hrest⟩ := norm_discreteMatrixHausdorffOpCLM_one_eq (d := d) (p := p)
    (fun k ↦ by positivity) hsum
  refine ⟨hfin, fun hφ_fin ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hrest hφ_fin
  refine ⟨h1, h2, h1.trans ((tsum_congr fun k ↦ ?_).trans htsum)⟩
  dsimp only [A, φc, φr]
  simp

/-- Sharpness and necessity witness for `discreteMatrixHausdorffOp`: for every dimension `d : ℕ`
and every exponent `p : ℝ≥0∞`, with `A k = 1` and `φ k = ((|k| + 1 : ℝ)⁻¹ : ℂ)`, the weighted
norm `hausdorffOneVarNorm` diverges to `⊤`, while the indicator `f` of the unit cube `[0, 1]^d`
lies in `L^p(ℝ^d)` (with `volume [0, 1]^d = 1`) yet the defining series
`∑' k : ℤ, φ k * f ((A k).val.mulVec x)` fails to converge at every point `x ∈ [0, 1]^d`. -/
theorem discreteMatrixHausdorffOp_harmonic_sharpness {d : ℕ} (p : ℝ≥0∞) :
    let A : ℤ → Matrix.GeneralLinearGroup (Fin d) ℝ := fun _ ↦ 1
    let φ : ℤ → ℂ := fun k ↦ ((((k.natAbs : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    let Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let f : (Fin d → ℝ) → ℂ := Set.indicator Q (fun _ ↦ (1 : ℂ))
    hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p = ⊤ ∧
      MemLp f p (volume : Measure (Fin d → ℝ)) ∧
      (volume : Measure (Fin d → ℝ)) Q = 1 ∧
      ∀ x ∈ Q, ¬ Summable (fun k : ℤ ↦ φ k * f ((A k).val.mulVec x)) := by
  intro A φ Q f
  have hnot_sum_nat : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := fun hsum ↦
    Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
      (by simpa only [one_div, Nat.cast_add_one] using hsum))
  have hnorm_top : hausdorffOneVarNorm φ Measure.count (fun k ↦ |Matrix.det (A k).val|) p = ⊤ := by
    rw [hausdorffOneVarNorm_count_one_eq_tsum p (fun k ↦ by positivity)]
    have hnat_top : ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) = ⊤ := by
      by_contra hne
      let g : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
      have hcoe_eq : (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) = fun n ↦ (g n : ℝ≥0∞) :=
        funext fun n ↦ ENNReal.ofReal_eq_coe_nnreal (by positivity)
      exact hnot_sum_nat (NNReal.summable_coe.mpr
        (ENNReal.tsum_coe_ne_top_iff_summable.mp (hcoe_eq ▸ hne)))
    have hge : ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤
        ∑' k : ℤ, ENNReal.ofReal (((k.natAbs : ℝ) + 1)⁻¹) := by
      simpa using tsum_comp_le_tsum_of_injective
        (g := fun k : ℤ ↦ ENNReal.ofReal (((k.natAbs : ℝ) + 1)⁻¹)) Int.ofNat_injective
    exact top_le_iff.mp (hnat_top ▸ hge)
  have hf_mem : MemLp f p (volume : Measure (Fin d → ℝ)) :=
    memLp_indicator_const p (measurableSet_unitCube d).nullMeasurableSet (1 : ℂ)
      (Or.inr (by rw [volume_unitCube d]; exact ENNReal.one_ne_top))
  refine ⟨hnorm_top, hf_mem, volume_unitCube d, fun x hx hsum ↦ ?_⟩
  have hmul : (fun k : ℤ ↦ φ k * f ((A k).val.mulVec x)) = φ :=
    funext fun k ↦ by simp [A, f, Set.indicator_of_mem hx]
  rw [hmul] at hsum
  have hre_sum : Summable (fun n : ℕ ↦ Complex.reCLM (φ (Int.ofNat n))) :=
    Complex.reCLM.summable (hsum.comp_injective Int.ofNat_injective)
  have hre_val : (fun n : ℕ ↦ Complex.reCLM (φ (Int.ofNat n))) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := funext fun n ↦ by
    dsimp only [φ]
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, Complex.reCLM_apply, Complex.ofReal_re]
  exact hnot_sum_nat (hre_val ▸ hre_sum)

end DiscreteMatrixOperators

end Papers.arxiv_2506_14333
