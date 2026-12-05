module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.PartialDataRecovery
public import Papers.arxiv_2502_05128.VLineToRay

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Partial-Data Non-Vacuity Witness and Errata Counterexamples

This module provides:

1. **Non-vacuity witness for full-disk partial-data uniqueness
   (`exists_partial_data_recovery_witness`)**:
   explicitly constructs a non-zero smooth symmetric $2$-tensor field
   $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ ($R = 2$, $\theta = \pi / 6$)
   supported strictly outside the inner disk $\mathbb{D}_{R\sin\theta}$ with strictly positive
   longitudinal V-line transform at $(\phi, d) = (0, R)$ that is uniquely recovered by
   `partial_data_recovery_unique`.
2. **Counterexamples to un-repaired Mellin coefficient formulas
   (`exists_errata_mellin_theorem_counterexample`,
   `exists_errata_mellin_theorem_bc_counterexample`)**:
   refute the un-repaired formulas of `main.tex:592-615` and Eqs. `(44)-(46)` for
   $\mathcal{P}a_0(2)$, $\mathcal{P}b_0(2)$, and $\mathcal{P}c_0(2)$ (which include a spurious
   $e^{i\theta}$ factor in the denominator, omit $G_{n-2}$ in $a_n$, and introduce a $2G_n$ term
   in $b_n$) on a smooth radial symmetric $2$-tensor field in $\mathbb{D}_R$.
3. **Counterexample to `(0, R]` Mellin truncation on $\mathbb{D}_R$
   (`exists_partial_data_annulus_truncation_counterexample`)**:
   exhibits a smooth radial symmetric $2$-tensor field supported in the outer annulus
   $\mathbb{D}_R \setminus \mathbb{D}_{R\sin\theta}$ ($R = 5$, $\theta = \pi / 6$) with
   $F_0(t) \neq 0$ at $t = 6 \in (R, R / \sin\theta)$ ($d = R - t = -1 \notin [0, R]$), showing
   that evaluating Mellin transforms over $(0, \infty)$ for general
   $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ requires data beyond $d \in [0, R]$.
4. **Counterexamples to un-repaired Section 3 transverse and mixed ray-recovery formulas
   (`exists_errata_transverse_scatter_counterexample`,
   `exists_errata_mixed_scatter_counterexample`)**:
   refute `main.tex:349` (Eq. `(21)`, even rank $m = 2$), `main.tex:353` (Eq. `(22)`, even rank
   $m = 2$, $k = 1$), `main.tex:360` (Eq. `(23)` line 2, odd rank $m = 1$), and `main.tex:361`
   (Eq. `(23)` line 3, odd rank $m = 3$, $k = 1$) on smooth compactly supported tensor fields in
   $\mathbb{D}_{R\sin\theta}$.
5. **Counterexample to un-repaired Proposition 4.2(b) (`exists_errata_prop_4_1_b_counterexample`)**:
   refutes `main.tex:482-484` (Eq. `(33)`) on a smooth radial off-diagonal symmetric $2$-tensor
   field in $\mathbb{D}_R$.

## Source correspondence

From `main.tex`:
- Section 2 (`th:partial data recovery`): `exists_partial_data_recovery_witness`,
  `exists_partial_data_annulus_truncation_counterexample`.
- Section 3 (`Eqs. (21)-(23)`): `exists_errata_transverse_scatter_counterexample`,
  `exists_errata_mixed_scatter_counterexample`.
- Section 4 (`Eq. (33)`): `exists_errata_prop_4_1_b_counterexample`.
- Section 4 (`th: Melin transforms for Fourier coefficients` and `Eqs. (44)-(46)`):
  `exists_errata_mellin_theorem_counterexample`, `exists_errata_mellin_theorem_bc_counterexample`.

## Formalization notes

See `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`) for full documentation of these
discrepancies.
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section WitnessesAndErrata

private lemma inner_single_one_left (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma inner_single_single (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  rw [inner_single_one_left]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

private noncomputable def traceTensor2 : SymmetricTensor 2 :=
  SymmetricTensor.symPow (EuclideanSpace.single 0 (1 : ℝ)) 2 +
    SymmetricTensor.symPow (EuclideanSpace.single 1 (1 : ℝ)) 2

private lemma traceTensor2_comp_00 : traceTensor2.comp ![0, 0] = 1 := by
  simp [traceTensor2, SymmetricTensor.comp_apply, Fin.prod_univ_two, inner_single_one_left]

private lemma traceTensor2_comp_01 : traceTensor2.comp ![0, 1] = 0 := by
  simp [traceTensor2, SymmetricTensor.comp_apply, Fin.prod_univ_two, inner_single_one_left]

private lemma traceTensor2_comp_11 : traceTensor2.comp ![1, 1] = 1 := by
  simp [traceTensor2, SymmetricTensor.comp_apply, Fin.prod_univ_two, inner_single_one_left]

private lemma traceTensor2_eval_unit (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ^ 2 = 1) :
    traceTensor2 (fun _ ↦ v) = 1 := by
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv
    simpa [sq] using hv
  simp only [traceTensor2, SymmetricTensor.add_apply, SymmetricTensor.symPow_apply,
    Fin.prod_univ_two, inner_single_one_left]
  linarith

private lemma integral_exp_I_int_two_pi {k : ℤ} (hk : k ≠ 0) :
    (∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * k * β)) = 0 := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hcongr : ∀ β : ℝ, Complex.exp (Complex.I * k * β) = Complex.exp (c * β) := fun _ ↦ rfl
  simp_rw [hcongr]
  have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  push_cast at h2pi
  rw [integral_exp_mul_complex]
  · simp [h2pi]
  · exact hc

private noncomputable def radialBumpScalar (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (a * (b - ‖x‖))

private lemma radialBumpScalar_isSmoothCompactInDisk {a b R : ℝ}
    (ha : 0 < a) (hab : 1 < a * b) (hbR : b < R) :
    IsSmoothCompactInDisk R (radialBumpScalar a b) := by
  have hφ_cd : ContDiff ℝ ∞ (radialBumpScalar a b) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hcont : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (b - ‖y‖)) 0 := by fun_prop
      have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 1 ≤ a * (b - ‖y‖) :=
        hcont.eventually (le_mem_nhds (by simpa using hab))
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (hev.mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy)
    · have hnorm_sq_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have hpos : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
        intro h0
        have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        apply hx
        ext i; fin_cases i
        · exact hx0
        · exact hx1
      have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
        ext y
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [sq]
      have hnorm_cd : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x := by
        rw [hnorm_eq]
        exact hnorm_sq_cd.contDiffAt.sqrt hpos
      exact Real.smoothTransition.contDiffAt.comp x
        (contDiffAt_const.mul (contDiffAt_const.sub hnorm_cd))
  have hφ_zero : ∀ x : EuclideanSpace ℝ (Fin 2), b ≤ ‖x‖ → radialBumpScalar a b x = 0 :=
    fun x hx ↦ Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hx))
  have hsupp : tsupport (radialBumpScalar a b) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) b :=
    closure_minimal (fun x hx ↦ by
      by_contra hmem
      rw [mem_closedBall_zero_iff, not_le] at hmem
      exact hx (hφ_zero x hmem.le)) Metric.isClosed_closedBall
  exact ⟨hφ_cd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b)
    (subset_closure.trans hsupp), hsupp.trans (Metric.closedBall_subset_ball hbR)⟩

private noncomputable def radialTraceBump (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SymmetricTensor 2 :=
  radialBumpScalar a b x • traceTensor2

private lemma radialTraceBump_isSmoothCompactInDisk {a b R : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hab : 1 < a * b) (hbR : b < R) :
    IsSmoothCompactInDisk R (radialTraceBump a b) :=
  isSmoothCompactInDisk_smul_const (radialBumpScalar_isSmoothCompactInDisk ha hab hbR) traceTensor2

private lemma radialTraceBump_tensorFourierA (a b : ℝ) (m : ℤ) (r : ℝ) :
    tensorFourierA (radialTraceBump a b) m r =
      if m = 0 then (Real.smoothTransition (a * (b - |r|)) : ℂ) else 0 := by
  rw [tensorFourierA_apply]
  have hrad : ∀ β : ℝ,
      ‖!₂[r * Real.cos β, r * Real.sin β]‖ = |r| := fun β ↦ by
    rw [show !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β from rfl, norm_circlePoint]
  have hcongr : ∀ β : ℝ,
      (polarComp11 (radialTraceBump a b) β r : ℂ) * Complex.exp (-Complex.I * m * β) =
        (Real.smoothTransition (a * (b - |r|)) : ℂ) * Complex.exp (-Complex.I * m * β) := fun β ↦ by
    simp [polarComp11_apply, radialTraceBump, radialBumpScalar, SymmetricTensor.comp_smul,
      traceTensor2_comp_00, hrad]
  rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_const_mul]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero]
  · have hint0 : (∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * m * β)) = 0 := by
      have h1 : ∀ β : ℝ, Complex.exp (-Complex.I * m * β) =
          Complex.exp (Complex.I * (-m : ℤ) * β) := fun β ↦ by
        congr 1; push_cast; ring
      simp_rw [h1]
      exact integral_exp_I_int_two_pi (neg_ne_zero.mpr hm)
    rw [hint0, mul_zero, smul_zero]

private lemma radialTraceBump_tensorFourierB (a b : ℝ) (m : ℤ) (r : ℝ) :
    tensorFourierB (radialTraceBump a b) m r = 0 := by
  rw [tensorFourierB_apply]
  have hcongr : ∀ β : ℝ,
      (polarComp12 (radialTraceBump a b) β r : ℂ) * Complex.exp (-Complex.I * m * β) = 0 :=
    fun β ↦ by
      simp [polarComp12_apply, radialTraceBump, SymmetricTensor.comp_smul, traceTensor2_comp_01]
  rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_zero,
    smul_zero]

private lemma radialTraceBump_tensorFourierC (a b : ℝ) (m : ℤ) (r : ℝ) :
    tensorFourierC (radialTraceBump a b) m r =
      if m = 0 then (Real.smoothTransition (a * (b - |r|)) : ℂ) else 0 := by
  rw [← radialTraceBump_tensorFourierA, tensorFourierC_apply, tensorFourierA_apply]
  congr 1
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  simp [polarComp11_apply, polarComp22_apply, radialTraceBump, SymmetricTensor.comp_smul,
    traceTensor2_comp_00, traceTensor2_comp_11]

private lemma integral_smoothTransition_4_half_pos (b : ℝ) (hb : 2 ≤ b) :
    (1 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..b, Real.smoothTransition (4 * (1 / 2 - |2 - s|)) := by
  have hint_R : IntervalIntegrable
      (fun s : ℝ ↦ Real.smoothTransition (4 * (1 / 2 - |2 - s|))) volume 0 b :=
    (Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_const.sub (continuous_const.sub continuous_id).abs)))
      |>.intervalIntegrable (0 : ℝ) b
  have hmono : (∫ s in (7 / 4 : ℝ)..2, Real.smoothTransition (4 * (1 / 2 - |2 - s|))) ≤
      ∫ s in (0 : ℝ)..b, Real.smoothTransition (4 * (1 / 2 - |2 - s|)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_mono_set hint_R.1
      (Filter.Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) hb))
  have hsub_val :
      (∫ s in (7 / 4 : ℝ)..2, Real.smoothTransition (4 * (1 / 2 - |2 - s|))) = 1 / 4 := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ Real.smoothTransition (4 * (1 / 2 - |2 - s|)))
        (fun _ : ℝ ↦ (1 : ℝ)) (Set.uIcc (7 / 4 : ℝ) 2) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hs
      dsimp only
      rw [abs_of_nonneg (by linarith [hs.2])]
      exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

private lemma diameter_pt_norm (R s : ℝ) :
    ‖circlePoint R 0 + s • inwardRadial 0‖ = |R - s| := by
  have hsq : ‖circlePoint R 0 + s • inwardRadial 0‖ ^ 2 = |R - s| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
      inwardRadial_zero, inwardRadial_one, Real.cos_zero, Real.sin_zero]
    rw [sq_abs]
    ring
  nlinarith [norm_nonneg (circlePoint R 0 + s • inwardRadial 0), abs_nonneg (R - s)]

/-- **Non-vacuity witness for `partial_data_recovery_unique`**:
for $R = 2$ and $\theta = \pi / 6$, there exists a non-zero smooth symmetric $2$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ with non-vanishing support outside
the inner disk $\mathbb{D}_{R\sin\theta}$ and strictly positive longitudinal V-line transform at
$(\phi, d) = (0, R)$ that is uniquely determined on the full disk $\mathbb{D}_R$ by its
partial-data V-line transforms on $\phi \in [0, 2\pi)$ and $d \in [0, R]$. -/
theorem exists_partial_data_recovery_witness :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk R f ∧
      f ≠ 0 ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), R * Real.sin θ < ‖x‖ ∧ f x ≠ 0) ∧
      0 < longitudinalVLineTransform R θ f 0 R ∧
      ∀ g : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2,
        IsSmoothCompactInDisk R g →
        (∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
          longitudinalVLineTransform R θ g φ d = longitudinalVLineTransform R θ f φ d) →
        (∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
          transverseVLineTransform R θ g φ d = transverseVLineTransform R θ f φ d) →
        (∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
          mixedVLineTransform R θ 1 g φ d = mixedVLineTransform R θ 1 f φ d) →
        g = f := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  let f := radialTraceBump 4 (3 / 2)
  have hRsin : R * Real.sin θ = 1 := by
    dsimp only [R, θ]; rw [Real.sin_pi_div_six]; norm_num
  have hf_disk : IsSmoothCompactInDisk R f :=
    radialTraceBump_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (3 / 2 : ℝ) < R)
  have hf_out : ∃ x : EuclideanSpace ℝ (Fin 2), R * Real.sin θ < ‖x‖ ∧ f x ≠ 0 := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := circlePoint (5 / 4) 0
    have hx₀_norm : ‖x₀‖ = 5 / 4 := by
      dsimp only [x₀]; rw [norm_circlePoint]; norm_num
    refine ⟨x₀, by rw [hRsin, hx₀_norm]; norm_num, fun h0 ↦ ?_⟩
    have hval := congrArg (fun T : SymmetricTensor 2 ↦ T.comp ![0, 0]) h0
    simp only [f, radialTraceBump, radialBumpScalar, hx₀_norm, SymmetricTensor.comp_zero,
      SymmetricTensor.comp_smul, traceTensor2_comp_00, mul_one] at hval
    have hone : Real.smoothTransition (4 * (3 / 2 - 5 / 4 : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    linarith
  have hf_ne : f ≠ 0 := by
    rcases hf_out with ⟨x, _, hfx⟩
    exact fun h0 ↦ hfx (by rw [h0, Pi.zero_apply])
  have hL_pos : 0 < longitudinalVLineTransform R θ f 0 R := by
    have hL_eq := longitudinalVLineTransform_apply R θ f 0 R
    simp_rw [mixedVLineTransform_apply, SymmetricTensor.frobInner_mixedSymProd,
      mixedDirVec_zero] at hL_eq
    have hleg1 : (∫ s in (0 : ℝ)..R,
        f (circlePoint R 0 + s • inwardRadial 0) (fun _ ↦ inwardRadial 0)) =
        ∫ s in (0 : ℝ)..R, Real.smoothTransition (4 * (3 / 2 - |2 - s|)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hT : traceTensor2 (fun _ ↦ inwardRadial 0) = 1 :=
        traceTensor2_eval_unit _ (norm_sq_inwardRadial 0)
      simp only [f, radialTraceBump, radialBumpScalar, SymmetricTensor.smul_apply, hT, mul_one,
        diameter_pt_norm, R]
    have hleg1_mono : (∫ s in (0 : ℝ)..R, Real.smoothTransition (4 * (1 / 2 - |2 - s|))) ≤
        ∫ s in (0 : ℝ)..R, Real.smoothTransition (4 * (3 / 2 - |2 - s|)) :=
      intervalIntegral.integral_mono_on (by norm_num [R])
        ((Real.smoothTransition.continuous.comp
          (continuous_const.mul (continuous_const.sub (continuous_const.sub continuous_id).abs)))
          |>.intervalIntegrable (0 : ℝ) R)
        ((Real.smoothTransition.continuous.comp
          (continuous_const.mul (continuous_const.sub (continuous_const.sub continuous_id).abs)))
          |>.intervalIntegrable (0 : ℝ) R)
        fun s _ ↦ Real.smoothTransition.monotone (by linarith)
    have hleg1_pos : 0 < ∫ s in (0 : ℝ)..R, Real.smoothTransition (4 * (3 / 2 - |2 - s|)) :=
      lt_of_lt_of_le (by norm_num)
        ((integral_smoothTransition_4_half_pos R (by norm_num [R])).trans hleg1_mono)
    have hleg2_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R 0 + R • inwardRadial 0 + s • scatteredDir θ 0)
          (fun _ ↦ scatteredDir θ 0) := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun s _ ↦ ?_
      have hT : traceTensor2 (fun _ ↦ scatteredDir θ 0) = 1 :=
        traceTensor2_eval_unit _ (by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [scatteredDir_zero, scatteredDir_one]
          linear_combination Real.cos_sq_add_sin_sq (0 + θ))
      simp only [f, radialTraceBump, radialBumpScalar, SymmetricTensor.smul_apply, hT, mul_one]
      exact Real.smoothTransition.nonneg _
    linarith
  exact ⟨R, θ, f, by norm_num [R], by positivity, by dsimp only [θ]; linarith [Real.pi_pos],
    hf_disk, hf_ne, hf_out, hL_pos, fun g hg hL hT hM ↦
      partial_data_recovery_unique (by norm_num [R]) (by positivity)
        (by dsimp only [θ]; linarith [Real.pi_pos]) hg hf_disk hL hT hM⟩

private lemma channelIntegral_zero (R θ : ℝ) (n : ℤ) (α : ℂ) (t : ℝ) :
    channelIntegral R θ n α 0 t = 0 := by
  simp [channelIntegral_apply, brokenRayAngularIntegral_apply]

private lemma radialTraceBump_uPlus_zero_mode (a b : ℝ) :
    uPlus (radialTraceBump a b) 0 = (2 : ℂ) • tensorFourierA (radialTraceBump a b) 0 := by
  ext r
  rw [Pi.smul_apply, smul_eq_mul, uPlus_apply, radialTraceBump_tensorFourierA,
    radialTraceBump_tensorFourierC]
  simp only [ite_true]
  ring

private lemma radialTraceBump_uPlus_eq_zero (a b : ℝ) {m : ℤ} (hm : m ≠ 0) :
    uPlus (radialTraceBump a b) m = 0 := by
  ext r
  rw [Pi.zero_apply, uPlus_apply, radialTraceBump_tensorFourierA, radialTraceBump_tensorFourierC]
  simp [hm]

private lemma radialTraceBump_uMinusPlus_zero (a b : ℝ) (m : ℤ) :
    uMinusPlus (radialTraceBump a b) m = 0 := by
  ext r
  rw [Pi.zero_apply, uMinusPlus_apply, radialTraceBump_tensorFourierA,
    radialTraceBump_tensorFourierB, radialTraceBump_tensorFourierC]
  simp

private lemma radialTraceBump_uMinusMinus_zero (a b : ℝ) (m : ℤ) :
    uMinusMinus (radialTraceBump a b) m = 0 := by
  ext r
  rw [Pi.zero_apply, uMinusMinus_apply, radialTraceBump_tensorFourierA,
    radialTraceBump_tensorFourierB, radialTraceBump_tensorFourierC]
  simp

private lemma radialTraceBump_dataFourierF_eq_zero {a b R θ : ℝ}
    (hf : IsSmoothCompactInDisk R (radialTraceBump a b)) {m : ℤ} (hm : m ≠ 0) (t : ℝ) :
    dataFourierF R θ (radialTraceBump a b) m t = 0 := by
  have hF := four_mul_dataFourierF_eq (θ := θ) hf m t
  rw [radialTraceBump_uPlus_eq_zero a b hm, radialTraceBump_uMinusPlus_zero,
    radialTraceBump_uMinusMinus_zero, channelIntegral_zero, channelIntegral_zero,
    channelIntegral_zero] at hF
  simp only [mul_zero, add_zero] at hF
  exact (mul_eq_zero.mp hF).resolve_left (by norm_num)

private lemma radialTraceBump_dataFourierG_eq_zero {a b R θ : ℝ}
    (hf : IsSmoothCompactInDisk R (radialTraceBump a b)) {m : ℤ} (hm : m ≠ 0) (t : ℝ) :
    dataFourierG R θ (radialTraceBump a b) m t = 0 := by
  have hG := four_mul_dataFourierG_eq (θ := θ) hf m t
  rw [radialTraceBump_uPlus_eq_zero a b hm, radialTraceBump_uMinusPlus_zero,
    radialTraceBump_uMinusMinus_zero, channelIntegral_zero, channelIntegral_zero,
    channelIntegral_zero] at hG
  simp only [mul_zero, sub_zero] at hG
  exact (mul_eq_zero.mp hG).resolve_left (by norm_num)

private lemma radialTraceBump_dataFourierH_eq_zero {a b R θ : ℝ}
    (hf : IsSmoothCompactInDisk R (radialTraceBump a b)) (m : ℤ) (t : ℝ) :
    dataFourierH R θ (radialTraceBump a b) m t = 0 := by
  have hH := four_mul_dataFourierH_eq (θ := θ) hf m t
  rw [radialTraceBump_uMinusPlus_zero, radialTraceBump_uMinusMinus_zero,
    channelIntegral_zero, channelIntegral_zero] at hH
  simp only [mul_zero, add_zero] at hH
  exact (mul_eq_zero.mp hH).resolve_left (by norm_num)

private lemma radialTraceBump_two_mul_dataFourierG_zero {a b R θ : ℝ}
    (hf : IsSmoothCompactInDisk R (radialTraceBump a b)) (t : ℝ) :
    2 * dataFourierG R θ (radialTraceBump a b) 0 t =
      decoupledData1 R θ (radialTraceBump a b) 0 t := by
  have hG := four_mul_dataFourierG_eq (θ := θ) hf 0 t
  rw [radialTraceBump_uMinusPlus_zero, radialTraceBump_uMinusMinus_zero,
    channelIntegral_zero, channelIntegral_zero] at hG
  rw [decoupledData1_eq_channelIntegral hf 0 t]
  linear_combination (1 / 2 : ℂ) * hG

private lemma mellin_radialTraceBump_2_1_A_ne :
    mellin (tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ) ≠ 0 := by
  let f := radialTraceBump 2 1
  let g : ℝ → ℝ := fun r ↦ r * Real.smoothTransition (2 * (1 - r))
  have hg_cont : Continuous g :=
    continuous_id.mul (Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hIoc : IntegrableOn g (Set.Ioc 0 1) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hIoc).congr
        (Filter.Eventually.of_forall fun r ↦ ?_))
    by_cases hr_pos : 0 < r
    · by_cases hr1 : r ≤ 1
      · simp [g, hr_pos, hr1]
      · push Not at hr1
        simp [g, hr_pos, hr1.not_ge,
          Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (1 - r) ≤ 0)]
    · simp [g, hr_pos]
  have hm_val : mellin (tensorFourierA f 0) (2 : ℂ) =
      ((∫ r in Set.Ioi (0 : ℝ), g r : ℝ) : ℂ) := by
    rw [mellin]
    have hcongr : Set.EqOn (fun r : ℝ ↦ (r : ℂ) ^ ((2 : ℂ) - 1) • tensorFourierA f 0 r)
        (fun r : ℝ ↦ ((g r : ℝ) : ℂ)) (Set.Ioi 0) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have hA_eq : tensorFourierA f 0 r = (Real.smoothTransition (2 * (1 - |r|)) : ℂ) := by
        dsimp only [f]; rw [radialTraceBump_tensorFourierA]; simp
      dsimp only
      rw [hA_eq]
      simp only [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one, smul_eq_mul,
        abs_of_pos hr_pos, Complex.ofReal_mul, g]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg_int
  rw [hm_val]
  intro h0
  have hr0 : (∫ r in Set.Ioi (0 : ℝ), g r) = 0 := Complex.ofReal_eq_zero.mp h0
  have hIoc_sub : Set.Ioc (1 / 4 : ℝ) (1 / 2) ⊆ Set.Ioi 0 :=
    fun _ hr ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hr.1
  have hmono : (∫ r in Set.Ioc (1 / 4 : ℝ) (1 / 2), g r) ≤ ∫ r in Set.Ioi (0 : ℝ), g r := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_mono
      ((hg_int.mono_set hIoc_sub).integrable_indicator measurableSet_Ioc)
      (hg_int.integrable_indicator measurableSet_Ioi) fun r ↦ ?_
    by_cases hr : r ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hIoc_sub hr)]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hr0' : r ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr0']
        exact mul_nonneg (le_of_lt hr0') (Real.smoothTransition.nonneg _)
      · simp [hr0']
  have hlow : (1 / 16 : ℝ) ≤ ∫ r in Set.Ioc (1 / 4 : ℝ) (1 / 2), g r := by
    have hcongr : ∀ r ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2), (1 / 4 : ℝ) ≤ g r := fun r hr ↦ by
      have hone : Real.smoothTransition (2 * (1 - r)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [hr.2])
      change (1 / 4 : ℝ) ≤ r * Real.smoothTransition (2 * (1 - r))
      rw [hone, mul_one]
      exact hr.1.le
    calc (1 / 16 : ℝ) = ∫ _ in Set.Ioc (1 / 4 : ℝ) (1 / 2), (1 / 4 : ℝ) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
          norm_num
      _ ≤ ∫ r in Set.Ioc (1 / 4 : ℝ) (1 / 2), g r :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (by norm_num))
            (hg_int.mono_set hIoc_sub) measurableSet_Ioc hcongr
  linarith

private lemma mellin_vLineKernel_pi_div_six_one :
    (1 : ℝ) ≤ (mellin (vLineKernel (Real.pi / 6) 0) ((2 : ℂ) - 1)).re ∧
      (mellin (vLineKernel (Real.pi / 6) 0) ((2 : ℂ) - 1)).im = 0 := by
  let θ : ℝ := Real.pi / 6
  have hθ₀ : (0 : ℝ) < θ := by positivity
  have hθ₁ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hconvK := mellinConvergent_vLineKernel hθ₀ hθ₁ 0 (s := (2 : ℂ)) (by simp)
  have hconv_re : IntegrableOn (fun u : ℝ ↦ (vLineKernel θ 0 u).re) (Set.Ioi 0) := by
    have h1 : IntegrableOn (vLineKernel θ 0) (Set.Ioi 0) :=
      hconvK.congr_fun (fun u _ ↦ by simp [show ((2 : ℂ) - 1) - 1 = 0 by ring]) measurableSet_Ioi
    exact Complex.reCLM.integrable_comp h1
  constructor
  · have hre_eq : (mellin (vLineKernel θ 0) ((2 : ℂ) - 1)).re =
        ∫ u in Set.Ioi (0 : ℝ), (vLineKernel θ 0 u).re := by
      rw [mellin]
      have hcomm := Complex.reCLM.integral_comp_comm hconvK
      change (∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) ^ ((2 : ℂ) - 1 - 1) • vLineKernel θ 0 u).re) =
        (∫ u in Set.Ioi (0 : ℝ),
          (u : ℂ) ^ ((2 : ℂ) - 1 - 1) • vLineKernel θ 0 u).re at hcomm
      rw [← hcomm]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp [show ((2 : ℂ) - 1) - 1 = 0 by ring]
    rw [hre_eq]
    have hnonneg : ∀ u : ℝ, 0 ≤ (vLineKernel θ 0 u).re := fun u ↦ by
      rw [vLineKernel_apply]
      split_ifs with h1 h2
      · simp only [Int.cast_zero, zpow_zero, mul_zero, zero_mul, Complex.exp_zero,
          one_mul, Complex.div_ofReal_re, Complex.one_re]
        exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
      · have hnum : (-1 : ℂ) ^ (0 : ℤ) * Complex.exp (Complex.I * (0 : ℤ) * scatterPsi θ u) +
            Complex.exp (Complex.I * (0 : ℤ) * branch1Angle θ u) = (2 : ℂ) := by simp; norm_num
        rw [hnum, Complex.div_ofReal_re, Complex.re_ofNat]
        exact div_nonneg zero_le_two (Real.sqrt_nonneg _)
      · simp
    have hmono : (∫ u in Set.Ioc (0 : ℝ) 1, (vLineKernel θ 0 u).re) ≤
        ∫ u in Set.Ioi (0 : ℝ), (vLineKernel θ 0 u).re :=
      MeasureTheory.setIntegral_mono_set hconv_re (Filter.Eventually.of_forall hnonneg)
        (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hlow : (1 : ℝ) ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (vLineKernel θ 0 u).re := by
      have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) 1, (1 : ℝ) ≤ (vLineKernel θ 0 u).re := fun u hu ↦ by
        simp only [vLineKernel_apply, hu.1, hu.2, and_self, ↓reduceIte, Int.cast_zero, zpow_zero,
          mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.div_ofReal_re, Complex.one_re]
        have hsin_eq : Real.sin θ = 1 / 2 := Real.sin_pi_div_six
        have hq_pos : 0 < Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) :=
          Real.sqrt_pos.mpr (by rw [hsin_eq]; nlinarith [hu.1, hu.2])
        have hq_le : Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
          calc Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt 1 :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u * Real.sin θ)])
            _ = 1 := Real.sqrt_one
        exact (one_le_div hq_pos).mpr hq_le
      calc (1 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
              Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one]
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (vLineKernel θ 0 u).re :=
            MeasureTheory.setIntegral_mono_on (integrableOn_const (by norm_num))
              (hconv_re.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hcongr
    linarith
  · rw [mellin]
    have hcomm := Complex.imCLM.integral_comp_comm hconvK
    change (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) ^ ((2 : ℂ) - 1 - 1) • vLineKernel θ 0 u).im) =
      (∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ ((2 : ℂ) - 1 - 1) • vLineKernel θ 0 u).im at hcomm
    rw [← hcomm]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
    simp only [show ((2 : ℂ) - 1) - 1 = 0 by ring, Complex.cpow_zero, one_smul, vLineKernel_apply]
    split_ifs
    · simp
    · have hnum : (-1 : ℂ) ^ (0 : ℤ) * Complex.exp (Complex.I * (0 : ℤ) * scatterPsi θ u) +
          Complex.exp (Complex.I * (0 : ℤ) * branch1Angle θ u) = (2 : ℂ) := by simp; norm_num
      rw [hnum, Complex.div_ofReal_im, Complex.im_ofNat, zero_div]
    · simp

private lemma radialTraceBump_2_1_disk : IsSmoothCompactInDisk 2 (radialTraceBump 2 1) :=
  radialTraceBump_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mellin_decoupledData1_radialTraceBump_2_1 :
    mellin (decoupledData1 2 (Real.pi / 6) (radialTraceBump 2 1) 0) ((2 : ℂ) - 1) =
      2 * (mellinSymbol (Real.pi / 6) 0 1 (2 : ℂ) *
        mellin (tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ)) := by
  have hf_disk := radialTraceBump_2_1_disk
  have hm1 := (repaired_mellin_decoupledData1 (by norm_num : (0 : ℝ) < 2) (by positivity)
    (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 2) hf_disk 0 (s := (2 : ℂ)) (by simp)).2
  have hconvA : MellinConvergent (tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ) := by
    have hcontA := continuous_tensorFourierA hf_disk.1.continuous 0
    refine mellinConvergent_of_isBigO_rpow (hcontA.locallyIntegrable.locallyIntegrableOn _)
      (a := 3) (b := 1) ?_ (by norm_num) ?_ (by norm_num) (s := (2 : ℂ))
    · refine (Asymptotics.isBigO_zero _ _).congr'
        ((Filter.eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦
          (tensorFourierA_eq_zero_of_le hf_disk 0 hr).symm)
        Filter.EventuallyEq.rfl
    · set M : ℝ := ‖tensorFourierA (radialTraceBump 2 1) 0 0‖ + 1
      have hM_pos : 0 < M := by positivity
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ‖tensorFourierA (radialTraceBump 2 1) 0 r‖ < M :=
        hcontA.continuousAt.norm.eventually_lt continuousAt_const (by simp [M])
      refine Asymptotics.IsBigO.of_bound M ?_
      refine eventually_nhdsWithin_iff.mpr
        ((hev.and (Iio_mem_nhds zero_lt_one)).mono fun r hr hr0 ↦ ?_)
      have h1 : ‖tensorFourierA (radialTraceBump 2 1) 0 r‖ ≤ M := hr.1.le
      have h2 : (1 : ℝ) ≤ r ^ (-1 : ℝ) := by
        have := Real.rpow_le_rpow_of_nonpos hr0 hr.2.le (by norm_num : (-1 : ℝ) ≤ 0)
        simpa using this
      calc ‖tensorFourierA (radialTraceBump 2 1) 0 r‖ ≤ M * 1 := by linarith
        _ ≤ M * r ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h2 hM_pos.le
        _ = M * ‖r ^ (-1 : ℝ)‖ := by rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  have hsmulA : mellin ((2 : ℂ) • tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ) =
      (2 : ℂ) * mellin (tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ) :=
    ((hasMellin_const_smul hconvA (2 : ℂ)).2).trans (smul_eq_mul _ _)
  rw [hm1, radialTraceBump_uPlus_zero_mode, hsmulA]
  ring

private lemma mellin_two_smul_decoupledData1_radialTraceBump_2_1 :
    mellin ((2 : ℂ) • decoupledData1 2 (Real.pi / 6) (radialTraceBump 2 1) 0) ((2 : ℂ) - 1) =
      (2 : ℂ) * mellin (decoupledData1 2 (Real.pi / 6) (radialTraceBump 2 1) 0) ((2 : ℂ) - 1) := by
  have hconv1 := (repaired_mellin_decoupledData1 (by norm_num : (0 : ℝ) < 2) (by positivity)
    (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 2) radialTraceBump_2_1_disk 0
    (s := (2 : ℂ)) (by simp)).1
  exact ((hasMellin_const_smul hconv1 (2 : ℂ)).2).trans (smul_eq_mul _ _)

private lemma mellin_unrepaired_den_pi_div_six_ne :
    4 * (((2 : ℂ) - 1)⁻¹ +
      Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) *
        mellin (vLineKernel (Real.pi / 6) 0) ((2 : ℂ) - 1)) ≠ 0 := by
  obtain ⟨hre, him⟩ := mellin_vLineKernel_pi_div_six_one
  intro h0
  have hpi6 : Complex.I * ((Real.pi / 6 : ℝ) : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by ring
  have h0im := congrArg Complex.im h0
  have h21 : (2 : ℂ) - 1 = 1 := by ring
  rw [h21] at hre him h0im
  rw [hpi6, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h0im
  simp only [inv_one, Complex.mul_im, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_im, him, mul_zero, add_zero, zero_mul, zero_add, mul_one,
    Real.sin_pi_div_six] at h0im
  linarith

private lemma mellin_radialTraceBump_2_1_unrepaired_ratio_ne :
    mellin (tensorFourierA (radialTraceBump 2 1) 0) (2 : ℂ) ≠
      (2 * mellin (decoupledData1 2 (Real.pi / 6) (radialTraceBump 2 1) 0) ((2 : ℂ) - 1)) /
        (4 * (((2 : ℂ) - 1)⁻¹ +
          Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) *
            mellin (vLineKernel (Real.pi / 6) 0) ((2 : ℂ) - 1))) := by
  let θ : ℝ := Real.pi / 6
  let f := radialTraceBump 2 1
  intro heq
  have hden := mellin_unrepaired_den_pi_div_six_ne
  have hmA_ne := mellin_radialTraceBump_2_1_A_ne
  obtain ⟨hKre, _⟩ := mellin_vLineKernel_pi_div_six_one
  have hmK_ne : mellin (vLineKernel θ 0) ((2 : ℂ) - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hKre; linarith
  rw [mellin_decoupledData1_radialTraceBump_2_1] at heq
  have hcross := (eq_div_iff hden).mp heq
  have hdiff : mellin (tensorFourierA f 0) (2 : ℂ) *
      (4 * (Complex.exp (Complex.I * θ) - 1) * mellin (vLineKernel θ 0) ((2 : ℂ) - 1)) = 0 := by
    have hsub := sub_eq_zero.mpr hcross
    rw [mellinSymbol_apply, one_mul] at hsub
    linear_combination hsub
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hmA_ne h1
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · have hexp1 : Complex.exp (Complex.I * θ) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
      have hpi6 : Complex.I * (θ : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [hpi6] at hexp1
      have him := congrArg Complex.im hexp1
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
      simp [Real.sin_pi_div_six] at him
    · exact hmK_ne h2b

/-- **Counterexample to the un-repaired Mellin coefficient formula**:
for $R = 2$, $\theta = \pi / 6$, $n = 0$, and $s = 2$, there exists a smooth radial symmetric
$2$-tensor field $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ for which the
un-repaired formula (with the spurious $e^{i\theta}$ factor in the denominator
$4[(s-1)^{-1} + e^{i\theta}\mathcal{P}(K_n)(s-1)]$ and omitted $G_{n-2}$ term) disagrees with the
true Mellin transform $\mathcal{P}a_0(2)$. -/
theorem exists_errata_mellin_theorem_counterexample :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk R f ∧
      mellin (tensorFourierA f 0) (2 : ℂ) ≠
        (mellin (fun t : ℝ ↦
          2 * dataFourierF R θ f 0 t + dataFourierF R θ f 2 t +
            dataFourierF R θ f (-2) t + 2 * dataFourierG R θ f 0 t -
            dataFourierG R θ f 2 t) ((2 : ℂ) - 1) +
          2 * Complex.I * mellin (fun t : ℝ ↦
            2 * dataFourierH R θ f (-2) t - dataFourierH R θ f 2 t) ((2 : ℂ) - 1)) /
          (4 * (((2 : ℂ) - 1)⁻¹ +
            Complex.exp (Complex.I * θ) * mellin (vLineKernel θ 0) ((2 : ℂ) - 1))) := by
  have hf_disk := radialTraceBump_2_1_disk
  have hf1 : (fun t : ℝ ↦
      2 * dataFourierF 2 (Real.pi / 6) (radialTraceBump 2 1) 0 t +
        dataFourierF 2 (Real.pi / 6) (radialTraceBump 2 1) 2 t +
        dataFourierF 2 (Real.pi / 6) (radialTraceBump 2 1) (-2) t +
        2 * dataFourierG 2 (Real.pi / 6) (radialTraceBump 2 1) 0 t -
        dataFourierG 2 (Real.pi / 6) (radialTraceBump 2 1) 2 t) =
      (2 : ℂ) • decoupledData1 2 (Real.pi / 6) (radialTraceBump 2 1) 0 := by
    ext t
    rw [Pi.smul_apply, smul_eq_mul,
      radialTraceBump_dataFourierF_eq_zero hf_disk (by decide : (2 : ℤ) ≠ 0) t,
      radialTraceBump_dataFourierF_eq_zero hf_disk (by decide : (-2 : ℤ) ≠ 0) t,
      radialTraceBump_dataFourierG_eq_zero hf_disk (m := 2) (by decide) t,
      decoupledData1_apply]
    ring
  have hf2 : (fun t : ℝ ↦
      2 * dataFourierH 2 (Real.pi / 6) (radialTraceBump 2 1) (-2) t -
        dataFourierH 2 (Real.pi / 6) (radialTraceBump 2 1) 2 t) = (0 : ℝ → ℂ) := by
    ext t
    rw [Pi.zero_apply, radialTraceBump_dataFourierH_eq_zero hf_disk (-2) t,
      radialTraceBump_dataFourierH_eq_zero hf_disk 2 t]
    ring
  have hm0 : mellin (0 : ℝ → ℂ) ((2 : ℂ) - 1) = 0 := by simp [mellin]
  refine ⟨2, Real.pi / 6, radialTraceBump 2 1, by norm_num, by positivity,
    by linarith [Real.pi_pos], hf_disk, ?_⟩
  rw [hf1, hf2, mellin_two_smul_decoupledData1_radialTraceBump_2_1, hm0, mul_zero, add_zero]
  exact mellin_radialTraceBump_2_1_unrepaired_ratio_ne

/-- **Counterexample to the un-repaired Mellin coefficient formulas for $b_n$ and $c_n$**:
for $R = 2$, $\theta = \pi / 6$, $n = 0$, and $s = 2$, there exists a smooth radial symmetric
$2$-tensor field $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ for which both the
un-repaired $b_0(2)$ formula (under either parenthesization of the $2G_n - G_{n+2}$ term in the
numerator) and the un-repaired $c_0(2)$ formula (with the spurious $e^{i\theta}$ factor in the
denominator $4[(s-1)^{-1} + e^{i\theta}\mathcal{P}(K_n)(s-1)]$) disagree with the true Mellin
transforms $\mathcal{P}b_0(2)$ and $\mathcal{P}c_0(2)$. -/
theorem exists_errata_mellin_theorem_bc_counterexample :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk R f ∧
      mellin (tensorFourierB f 0) (2 : ℂ) ≠
        (2 * mellin (fun t : ℝ ↦ dataFourierH R θ f (-2) t + dataFourierH R θ f 2 t)
            ((2 : ℂ) - 1) -
          Complex.I * mellin (fun t : ℝ ↦
            dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t +
              (2 * dataFourierG R θ f 0 t - dataFourierG R θ f 2 t)) ((2 : ℂ) - 1)) /
          (4 * (((2 : ℂ) - 1)⁻¹ +
            Complex.exp (Complex.I * θ) * mellin (vLineKernel θ 0) ((2 : ℂ) - 1))) ∧
      mellin (tensorFourierB f 0) (2 : ℂ) ≠
        (2 * mellin (fun t : ℝ ↦ dataFourierH R θ f (-2) t + dataFourierH R θ f 2 t)
            ((2 : ℂ) - 1) -
          Complex.I * mellin (fun t : ℝ ↦
            dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t) ((2 : ℂ) - 1) +
          mellin (fun t : ℝ ↦
            2 * dataFourierG R θ f 0 t - dataFourierG R θ f 2 t) ((2 : ℂ) - 1)) /
          (4 * (((2 : ℂ) - 1)⁻¹ +
            Complex.exp (Complex.I * θ) * mellin (vLineKernel θ 0) ((2 : ℂ) - 1))) ∧
      mellin (tensorFourierC f 0) (2 : ℂ) ≠
        (mellin (fun t : ℝ ↦
          2 * dataFourierF R θ f 0 t - dataFourierF R θ f (-2) t -
            dataFourierF R θ f 2 t + 2 * dataFourierG R θ f 0 t +
            dataFourierG R θ f (-2) t + dataFourierG R θ f 2 t) ((2 : ℂ) - 1) +
          2 * Complex.I * mellin (fun t : ℝ ↦
            dataFourierH R θ f 2 t - dataFourierH R θ f (-2) t) ((2 : ℂ) - 1)) /
          (4 * (((2 : ℂ) - 1)⁻¹ +
            Complex.exp (Complex.I * θ) * mellin (vLineKernel θ 0) ((2 : ℂ) - 1))) := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  let f := radialTraceBump 2 1
  have hf_disk : IsSmoothCompactInDisk R f := radialTraceBump_2_1_disk
  have hm0 : mellin (0 : ℝ → ℂ) ((2 : ℂ) - 1) = 0 := by simp [mellin]
  have hB0 : mellin (tensorFourierB f 0) (2 : ℂ) = 0 := by
    have hfun : tensorFourierB f 0 = 0 := funext fun r ↦ radialTraceBump_tensorFourierB 2 1 0 r
    rw [hfun]; simp [mellin]
  have hCA : tensorFourierC f 0 = tensorFourierA f 0 := funext fun r ↦ by
    dsimp only [f]; rw [radialTraceBump_tensorFourierC, radialTraceBump_tensorFourierA]
  have hdec1_ne : mellin (decoupledData1 R θ f 0) ((2 : ℂ) - 1) ≠ 0 := by
    rw [mellin_decoupledData1_radialTraceBump_2_1]
    have hsym_ne : mellinSymbol θ 0 1 (2 : ℂ) ≠ 0 := by
      obtain ⟨hKre, _⟩ := mellin_vLineKernel_pi_div_six_one
      intro h0
      have hre := congrArg Complex.re h0
      rw [mellinSymbol_apply, one_mul] at hre
      simp only [show (2 : ℂ) - 1 = 1 by ring, inv_one, Complex.add_re, Complex.one_re,
        Complex.zero_re] at hre
      linarith
    exact mul_ne_zero (by norm_num) (mul_ne_zero hsym_ne mellin_radialTraceBump_2_1_A_ne)
  have hHsum : (fun t : ℝ ↦ dataFourierH R θ f (-2) t + dataFourierH R θ f 2 t) = 0 := by
    ext t
    rw [Pi.zero_apply, radialTraceBump_dataFourierH_eq_zero hf_disk (-2) t,
      radialTraceBump_dataFourierH_eq_zero hf_disk 2 t, add_zero]
  have hFdiff : (fun t : ℝ ↦ dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t) = 0 := by
    ext t
    rw [Pi.zero_apply, radialTraceBump_dataFourierF_eq_zero hf_disk (by decide) t,
      radialTraceBump_dataFourierF_eq_zero hf_disk (by decide) t, sub_self]
  have hGterm : (fun t : ℝ ↦ 2 * dataFourierG R θ f 0 t - dataFourierG R θ f 2 t) =
      decoupledData1 R θ f 0 := by
    ext t
    rw [radialTraceBump_dataFourierG_eq_zero hf_disk (m := 2) (by decide) t, sub_zero,
      radialTraceBump_two_mul_dataFourierG_zero hf_disk t]
  have hFGterm : (fun t : ℝ ↦ dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t +
      (2 * dataFourierG R θ f 0 t - dataFourierG R θ f 2 t)) = decoupledData1 R θ f 0 := by
    ext t
    rw [radialTraceBump_dataFourierF_eq_zero hf_disk (by decide) t,
      radialTraceBump_dataFourierF_eq_zero hf_disk (by decide) t,
      radialTraceBump_dataFourierG_eq_zero hf_disk (m := 2) (by decide) t,
      sub_self, zero_add, sub_zero, radialTraceBump_two_mul_dataFourierG_zero hf_disk t]
  refine ⟨R, θ, f, by norm_num [R], by positivity, by dsimp only [θ]; linarith [Real.pi_pos],
    hf_disk, ?_, ?_, ?_⟩
  · rw [hB0, hHsum, hFGterm, hm0, mul_zero, zero_sub]
    exact Ne.symm (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hdec1_ne))
      mellin_unrepaired_den_pi_div_six_ne)
  · rw [hB0, hHsum, hFdiff, hGterm, hm0, mul_zero, mul_zero, sub_self, zero_add]
    exact Ne.symm (div_ne_zero hdec1_ne mellin_unrepaired_den_pi_div_six_ne)
  · have hc1 : (fun t : ℝ ↦
        2 * dataFourierF R θ f 0 t - dataFourierF R θ f (-2) t -
          dataFourierF R θ f 2 t + 2 * dataFourierG R θ f 0 t +
          dataFourierG R θ f (-2) t + dataFourierG R θ f 2 t) =
        (2 : ℂ) • decoupledData1 R θ f 0 := by
      ext t
      rw [Pi.smul_apply, smul_eq_mul,
        radialTraceBump_dataFourierF_eq_zero hf_disk (by decide : (-2 : ℤ) ≠ 0) t,
        radialTraceBump_dataFourierF_eq_zero hf_disk (by decide : (2 : ℤ) ≠ 0) t,
        radialTraceBump_dataFourierG_eq_zero hf_disk (m := -2) (by decide) t,
        radialTraceBump_dataFourierG_eq_zero hf_disk (m := 2) (by decide) t,
        decoupledData1_apply]
      ring
    have hc2 : (fun t : ℝ ↦
        dataFourierH R θ f 2 t - dataFourierH R θ f (-2) t) = (0 : ℝ → ℂ) := by
      ext t
      rw [Pi.zero_apply, radialTraceBump_dataFourierH_eq_zero hf_disk 2 t,
        radialTraceBump_dataFourierH_eq_zero hf_disk (-2) t, sub_self]
    rw [hCA, hc1, hc2, mellin_two_smul_decoupledData1_radialTraceBump_2_1, hm0, mul_zero, add_zero]
    exact mellin_radialTraceBump_2_1_unrepaired_ratio_ne

private lemma isSmoothCompactInDisk_sub {R : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂) :
    IsSmoothCompactInDisk R (f₁ - f₂) :=
  ⟨hf₁.1.sub hf₂.1, hf₁.2.1.sub hf₂.2.1,
    (tsupport_sub f₁ f₂).trans (Set.union_subset hf₁.2.2 hf₂.2.2)⟩

/-- **Counterexample to `(0, R]` Mellin truncation on $\mathbb{D}_R$**:
for $R = 5$ and $\theta = \pi / 6$, there exists a smooth radial symmetric $2$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ supported in the outer annulus
$\mathbb{D}_R \setminus \mathbb{D}_{R\sin\theta}$ such that $F_0(t) \neq 0$ at
$t = 6 \in (R, R / \sin\theta)$ (corresponding to $d = R - t = -1 \notin [0, R]$). Hence
evaluating the Mellin transform $\mathcal{P}F_0(s - 1)$ on $(0, \infty)$ for general
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ requires data beyond $d \in [0, R]$. -/
theorem exists_partial_data_annulus_truncation_counterexample :
    ∃ (R θ t : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      R < t ∧ t < R / Real.sin θ ∧
      IsSmoothCompactInDisk R f ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < R * Real.sin θ → f x = 0) ∧
      dataFourierF R θ f 0 t ≠ 0 := by
  let R : ℝ := 5
  let θ : ℝ := Real.pi / 6
  let t : ℝ := 6
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 :=
    radialTraceBump 2 4 - radialTraceBump 2 3
  have hR_pos : (0 : ℝ) < R := by norm_num [R]
  have hθ₀ : (0 : ℝ) < θ := by positivity
  have hθ₁ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hsin_eq : Real.sin θ = 1 / 2 := Real.sin_pi_div_six
  have hf_disk : IsSmoothCompactInDisk R f :=
    isSmoothCompactInDisk_sub
      (radialTraceBump_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (4 : ℝ) < R))
      (radialTraceBump_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (3 : ℝ) < R))
  have hf_ann : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < R * Real.sin θ → f x = 0 := by
    intro x hx
    have hlt2 : ‖x‖ < 5 / 2 := by
      have h1 : R * Real.sin θ = 5 / 2 := by dsimp only [R]; rw [hsin_eq]; norm_num
      linarith
    have hst1 : Real.smoothTransition (2 * (4 - ‖x‖)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hst2 : Real.smoothTransition (2 * (3 - ‖x‖)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [f, radialTraceBump, radialBumpScalar, hst1, hst2]
  have hF0_pos : 0 < (dataFourierF R θ f 0 t).re := by
    have hF := four_mul_dataFourierF_eq (θ := θ) hf_disk 0 t
    simp only [Int.reduceAdd, Int.reduceSub] at hF
    have hAC : ∀ (m : ℤ) (r : ℝ), tensorFourierA f m r = tensorFourierC f m r := fun m r ↦ by
      rw [tensorFourierA_apply, tensorFourierC_apply]
      congr 1
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp [f, polarComp11_apply, polarComp22_apply, radialTraceBump, SymmetricTensor.comp_smul,
        traceTensor2_comp_00, traceTensor2_comp_11]
    have hB0 : ∀ (m : ℤ) (r : ℝ), tensorFourierB f m r = 0 := fun m r ↦ by
      rw [tensorFourierB_apply]
      have h0 : ∀ β : ℝ, (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * m * β) = 0 :=
        fun β ↦ by
          simp [f, polarComp12_apply, radialTraceBump, SymmetricTensor.comp_smul,
            traceTensor2_comp_01]
      rw [intervalIntegral.integral_congr fun β _ ↦ h0 β, intervalIntegral.integral_zero, smul_zero]
    have hP0 : ∀ r : ℝ, uPlus f 0 r =
        (2 : ℂ) * (Real.smoothTransition (2 * (4 - |r|)) -
          Real.smoothTransition (2 * (3 - |r|))) := fun r ↦ by
      have hA : tensorFourierA f 0 r =
          (Real.smoothTransition (2 * (4 - |r|)) : ℂ) -
            (Real.smoothTransition (2 * (3 - |r|)) : ℂ) := by
        rw [tensorFourierA_apply]
        have hcongr : ∀ β : ℝ,
            (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * (0 : ℤ) * β) =
              ((Real.smoothTransition (2 * (4 - |r|)) : ℂ) -
                (Real.smoothTransition (2 * (3 - |r|)) : ℂ)) := fun β ↦ by
          have hrad : ‖!₂[r * Real.cos β, r * Real.sin β]‖ = |r| := by
            rw [show !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β from rfl,
              norm_circlePoint]
          simp [f, polarComp11_apply, radialTraceBump, radialBumpScalar,
            SymmetricTensor.comp_smul, traceTensor2_comp_00, hrad]
        rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_const,
          sub_zero]
        simp only [Complex.real_smul]
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [uPlus_apply, ← hAC 0 r, hA]; ring
    have hMP2 : uMinusPlus f 2 = 0 := by
      ext r; rw [Pi.zero_apply, uMinusPlus_apply, hAC 2 r, hB0 2 r]; ring
    have hMMm2 : uMinusMinus f (-2) = 0 := by
      ext r; rw [Pi.zero_apply, uMinusMinus_apply, hAC (-2) r, hB0 (-2) r]; ring
    rw [hMP2, hMMm2] at hF
    simp only [channelIntegral_apply, brokenRayAngularIntegral_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, MeasureTheory.integral_zero, Int.cast_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, add_zero] at hF
    have hrad0 : (∫ r in t..R, uPlus f 0 r) = 0 := by
      rw [intervalIntegral.integral_symm (a := R) (b := t),
        intervalIntegral.integral_of_le (by norm_num [t, R]), neg_eq_zero]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [hP0]
      have habs : |r| = r := abs_of_pos (by linarith [hr.1])
      rw [habs,
        Real.smoothTransition.zero_of_nonpos (by linarith [hr.1] : 2 * (4 - r) ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith [hr.1] : 2 * (3 - r) ≤ 0)]
      simp
    rw [hrad0, zero_add] at hF
    let ψ : ℝ → ℝ := fun s ↦
      Real.smoothTransition (2 * (4 - ‖scatterPoint t θ s‖)) -
        Real.smoothTransition (2 * (3 - ‖scatterPoint t θ s‖))
    have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦
      sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
    have hψ_cont : Continuous ψ := by
      have hsp : Continuous (scatterPoint t θ) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
      exact (Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_const.sub (continuous_norm.comp hsp)))).sub
        (Real.smoothTransition.continuous.comp
          (continuous_const.mul (continuous_const.sub (continuous_norm.comp hsp))))
    have hψ_zero : ∀ s : ℝ, 12 ≤ s → ψ s = 0 := fun s hs ↦ by
      have hge : (4 : ℝ) ≤ ‖scatterPoint t θ s‖ := by
        have hsq : (4 : ℝ) ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [scatterPoint_zero, scatterPoint_one]
          have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
          have h1 : (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
              s ^ 2 - 2 * t * s * Real.cos θ + t ^ 2 := by
            linear_combination s ^ 2 * Real.cos_sq_add_sin_sq θ
          dsimp only [t] at h1 ⊢
          nlinarith
        nlinarith [norm_nonneg (scatterPoint t θ s)]
      dsimp only [ψ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    have hψ_int : IntegrableOn ψ (Set.Ioi (0 : ℝ)) := by
      have hIoc : IntegrableOn ψ (Set.Ioc 0 12) :=
        hψ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
        (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hIoc).congr
          (Filter.Eventually.of_forall fun s ↦ ?_))
      by_cases hs0 : 0 < s
      · by_cases hs12 : s ≤ 12
        · simp [ψ, hs0, hs12]
        · push Not at hs12; simp [ψ, hs0, hs12.not_ge, hψ_zero s hs12.le]
      · simp [ψ, hs0]
    have hF_val : dataFourierF R θ f 0 t =
        ((∫ s in Set.Ioi (0 : ℝ), ψ s : ℝ) : ℂ) := by
      have hscat_eq : (∫ s in Set.Ioi (0 : ℝ), uPlus f 0 ‖scatterPoint t θ s‖) =
          (2 : ℂ) * ((∫ s in Set.Ioi (0 : ℝ), ψ s : ℝ) : ℂ) := by
        simp_rw [hP0, abs_of_nonneg (norm_nonneg _), ← Complex.ofReal_sub]
        rw [MeasureTheory.integral_const_mul]
        exact congrArg ((2 : ℂ) * ·) (Complex.ofRealCLM.integral_comp_comm hψ_int)
      rw [hscat_eq] at hF
      linear_combination (1 / 4 : ℂ) * hF
    rw [hF_val, Complex.ofReal_re]
    let s₀ : ℝ := t * Real.cos θ
    have hs₀_pos : 0 < s₀ := by
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
      dsimp only [s₀, t]; positivity
    have hIoc_sub : Set.Ioc s₀ (s₀ + 1 / 4) ⊆ Set.Ioi 0 :=
      fun _ hr ↦ lt_trans hs₀_pos hr.1
    have hmono : (∫ s in Set.Ioc s₀ (s₀ + 1 / 4), ψ s) ≤ ∫ s in Set.Ioi (0 : ℝ), ψ s := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_mono
        ((hψ_int.mono_set hIoc_sub).integrable_indicator measurableSet_Ioc)
        (hψ_int.integrable_indicator measurableSet_Ioi) fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioc s₀ (s₀ + 1 / 4)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hIoc_sub hs)]
      · simp only [Set.indicator_of_notMem hs]
        by_cases hs0' : s ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs0']
          exact hψ_nn s
        · simp [hs0']
    have hsub_val : (∫ s in Set.Ioc s₀ (s₀ + 1 / 4), ψ s) = 1 / 4 := by
      have hcongr : Set.EqOn ψ (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc s₀ (s₀ + 1 / 4)) := fun s hs ↦ by
        have hnorm_lo : 3 ≤ ‖scatterPoint t θ s‖ := by
          have hsq : (3 : ℝ) ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            simp only [scatterPoint_zero, scatterPoint_one]
            have h1 : (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
                (s - s₀) ^ 2 + (t * Real.sin θ) ^ 2 := by
              dsimp only [s₀]
              linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ
            have h2 : t * Real.sin θ = 3 := by dsimp only [t]; rw [hsin_eq]; norm_num
            rw [h1, h2]
            nlinarith [sq_nonneg (s - s₀)]
          nlinarith [norm_nonneg (scatterPoint t θ s)]
        have hnorm_hi : ‖scatterPoint t θ s‖ ≤ 7 / 2 := by
          have hsq : ‖scatterPoint t θ s‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            simp only [scatterPoint_zero, scatterPoint_one]
            have h1 : (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
                (s - s₀) ^ 2 + (t * Real.sin θ) ^ 2 := by
              dsimp only [s₀]
              linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ
            have h2 : t * Real.sin θ = 3 := by dsimp only [t]; rw [hsin_eq]; norm_num
            rw [h1, h2]
            have hs_lo : 0 ≤ s - s₀ := sub_nonneg.mpr hs.1.le
            have hs_hi : s - s₀ ≤ 1 / 4 := by linarith [hs.2]
            nlinarith
          nlinarith [norm_nonneg (scatterPoint t θ s)]
        dsimp only [ψ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
        Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal (by norm_num), mul_one]
    linarith
  refine ⟨R, θ, t, f, hR_pos, hθ₀, hθ₁, by norm_num [R, t], ?_, hf_disk, hf_ann, fun h0 ↦ ?_⟩
  · dsimp only [R, t]; rw [hsin_eq]; norm_num
  · rw [h0, Complex.zero_re] at hF0_pos
    exact lt_irrefl 0 hF0_pos

private lemma mixedVLineTransform_pi_div_two_zero {m : ℕ} {R θ : ℝ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f) :
    mixedVLineTransform R θ k f (0 + Real.pi / 2) 0 = 0 := by
  rw [mixedVLineTransform_eq_eval, intervalIntegral.integral_same, zero_add]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
  have hsq : (R * Real.sin θ) ^ 2 ≤
      ‖circlePoint R (0 + Real.pi / 2) + (0 : ℝ) • inwardRadial (0 + Real.pi / 2) +
        s • scatteredDir θ (0 + Real.pi / 2)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [zero_smul, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      circlePoint_zero, circlePoint_one, scatteredDir_zero, scatteredDir_one, zero_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one,
      show Real.pi / 2 + θ = θ + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, neg_neg, zero_add]
    have hid : (s * Real.sin θ) ^ 2 + (R + s * (-Real.cos θ)) ^ 2 =
        (s - R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 := by
      linear_combination (s ^ 2 - R ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [hid]
    linarith [sq_nonneg (s - R * Real.cos θ)]
  have hnorm : R * Real.sin θ ≤
      ‖circlePoint R (0 + Real.pi / 2) + (0 : ℝ) • inwardRadial (0 + Real.pi / 2) +
        s • scatteredDir θ (0 + Real.pi / 2)‖ := by
    by_cases hnn : 0 ≤ R * Real.sin θ
    · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    · exact (le_of_not_ge hnn).trans (norm_nonneg _)
  rw [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm, SymmetricTensor.zero_apply]

private lemma transverseVLineTransform_pi_div_two_zero {m : ℕ} {R θ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f) :
    transverseVLineTransform R θ f (0 + Real.pi / 2) 0 = 0 := by
  rw [transverseVLineTransform_apply]
  exact mixedVLineTransform_pi_div_two_zero m hf

private lemma exit_ray_zero_norm_sq (R θ s : ℝ) :
    ‖circlePoint R 0 + (2 * R) • inwardRadial 0 + s • scatteredDir θ 0‖ ^ 2 =
      R ^ 2 + 2 * R * s * Real.cos θ + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
    inwardRadial_zero, inwardRadial_one, scatteredDir_zero, scatteredDir_one, Real.cos_zero,
    Real.sin_zero, zero_add]
  linear_combination s ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma mixedVLineTransform_radialBump_two_mul_radius {m : ℕ} (k : ℕ)
    (T : SymmetricTensor m) (c : ℝ)
    (hT : T (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) m k) = c) :
    mixedVLineTransform 2 (Real.pi / 6) k (fun x ↦ radialBumpScalar 4 (1 / 2) x • T) 0 (2 * 2) =
      c * ∫ s in (0 : ℝ)..(2 * 2), Real.smoothTransition (4 * (1 / 2 - |2 - s|)) := by
  have hRsin : (2 : ℝ) * Real.sin (Real.pi / 6) = 1 := by rw [Real.sin_pi_div_six]; norm_num
  have hf_disk : IsSmoothCompactInDisk ((2 : ℝ) * Real.sin (Real.pi / 6))
      (fun x ↦ radialBumpScalar 4 (1 / 2) x • T) := by
    rw [hRsin]
    exact isSmoothCompactInDisk_smul_const
      (radialBumpScalar_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)) T
  rw [mixedVLineTransform_eq_eval]
  have htail : (∫ s in Set.Ioi (0 : ℝ),
      (radialBumpScalar 4 (1 / 2)
        (circlePoint 2 0 + (2 * 2 : ℝ) • inwardRadial 0 + s • scatteredDir (Real.pi / 6) 0) • T)
        (mixedDirVec (scatteredDir (Real.pi / 6) 0) (scatteredDirPerp (Real.pi / 6) 0) m k)) =
      0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hcos_pos : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsq : ((2 : ℝ) * Real.sin (Real.pi / 6)) ^ 2 ≤
        ‖circlePoint 2 0 + (2 * 2 : ℝ) • inwardRadial 0 +
          s • scatteredDir (Real.pi / 6) 0‖ ^ 2 := by
      rw [exit_ray_zero_norm_sq 2 (Real.pi / 6) s, Real.sin_pi_div_six]
      have h1 : 0 < 2 * 2 * s * Real.cos (Real.pi / 6) := by
        have hpos_s : 0 < s := hs; positivity
      have h2 : 0 < s ^ 2 := sq_pos_of_pos hs
      linarith
    have hge := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    have h0 := eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf_disk hge
    rw [h0, SymmetricTensor.zero_apply]
  rw [htail, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [radialBumpScalar, SymmetricTensor.smul_apply, hT, diameter_pt_norm, mul_comm]

private lemma scatterPoint_norm_sq_eq (t θ s : ℝ) :
    ‖scatterPoint t θ s‖ ^ 2 = (s - t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [scatterPoint_zero, scatterPoint_one]
  linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ

/-- **Counterexample to evaluating the transverse diameter boundary term at $(\phi + \pi / 2, 0)$**:
for $R = 2$, $\theta = \pi / 6$, $\phi = 0$, and $d = R$, there exist smooth compactly supported
symmetric $2$-tensor and $1$-tensor fields in $\mathbb{D}_{R\sin\theta}$ refuting both the
even-rank and odd-rank formulas that evaluate $\mathcal{T}$ at $(\phi + \pi / 2, 0)$ (and, for odd
rank, flip the sign on $\mathcal{T}(\phi, d)$) instead of using $\mathcal{T}(\phi, 2R)$. -/
theorem exists_errata_transverse_scatter_counterexample :
    ∃ (R θ : ℝ) (f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
      (f₁ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 1),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f₂ ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f₁ ∧
      transverseRayTransform f₂ (scatterAngle θ 0) (scatterOffset R θ R) ≠
        transverseVLineTransform R θ f₂ 0 R +
          transverseVLineTransform R θ f₂ (0 + Real.pi) (2 * R - R) -
          transverseVLineTransform R θ f₂ (0 + Real.pi / 2) 0 ∧
      transverseRayTransform f₁ (scatterAngle θ 0) (scatterOffset R θ R) ≠
        -transverseVLineTransform R θ f₁ 0 R +
          transverseVLineTransform R θ f₁ (0 + Real.pi) (2 * R - R) -
          transverseVLineTransform R θ f₁ (0 + Real.pi / 2) 0 := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  have hR_pos : (0 : ℝ) < R := by norm_num [R]
  have hθ₀ : (0 : ℝ) < θ := by positivity
  have hθ₁ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hRsin : R * Real.sin θ = 1 := by
    dsimp only [R, θ]; rw [Real.sin_pi_div_six]; norm_num
  have hle_R : R * Real.sin θ ≤ R := by rw [hRsin]; norm_num [R]
  let f₂ := radialTraceBump 4 (1 / 2)
  let T₁ : SymmetricTensor 1 := SymmetricTensor.symPow (EuclideanSpace.single 1 (1 : ℝ)) 1
  let f₁ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 1 := fun x ↦ radialBumpScalar 4 (1 / 2) x • T₁
  have hf₂_disk : IsSmoothCompactInDisk (R * Real.sin θ) f₂ := by
    rw [hRsin]
    exact radialTraceBump_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hf₁_disk : IsSmoothCompactInDisk (R * Real.sin θ) f₁ := by
    rw [hRsin]
    exact isSmoothCompactInDisk_smul_const
      (radialBumpScalar_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)) T₁
  have hf₂_R : IsSmoothCompactInDisk R f₂ := isSmoothCompactInDisk_mono hle_R hf₂_disk
  have hf₁_R : IsSmoothCompactInDisk R f₁ := isSmoothCompactInDisk_mono hle_R hf₁_disk
  have hpi2_f₂ := transverseVLineTransform_pi_div_two_zero hf₂_disk
  have hpi2_f₁ := transverseVLineTransform_pi_div_two_zero hf₁_disk
  have hI_pos := integral_smoothTransition_4_half_pos (2 * 2) (by norm_num)
  have hT₂_pos : 0 < transverseVLineTransform R θ f₂ 0 (2 * R) := by
    rw [transverseVLineTransform_apply]
    have heval : traceTensor2 (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) 2 2) = 1 := by
      rw [mixedDirVec_self]; exact traceTensor2_eval_unit _ (norm_sq_inwardRadialPerp 0)
    have hval := mixedVLineTransform_radialBump_two_mul_radius 2 traceTensor2 1 heval
    change 0 < mixedVLineTransform 2 (Real.pi / 6) 2
      (fun x ↦ radialBumpScalar 4 (1 / 2) x • traceTensor2) 0 (2 * 2)
    rw [hval, one_mul]; linarith
  have hT₁_neg : transverseVLineTransform R θ f₁ 0 (2 * R) < 0 := by
    rw [transverseVLineTransform_apply]
    have heval : T₁ (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) 1 1) = -1 := by
      rw [mixedDirVec_self]
      simp only [T₁, SymmetricTensor.symPow_apply, Fin.prod_univ_one, inner_single_one_left,
        inwardRadialPerp_one, Real.cos_zero]
    have hval := mixedVLineTransform_radialBump_two_mul_radius 1 T₁ (-1) heval
    change mixedVLineTransform 2 (Real.pi / 6) 1
      (fun x ↦ radialBumpScalar 4 (1 / 2) x • T₁) 0 (2 * 2) < 0
    rw [hval]; linarith
  refine ⟨R, θ, f₂, f₁, hR_pos, hθ₀, hθ₁, hf₂_disk, hf₁_disk, ?_, ?_⟩
  · have hev := transverseRayTransform_scatter_of_even (by decide : Even 2) hR_pos hθ₀ hθ₁ 0 R hf₂_R
    rw [hev, hpi2_f₂]; intro heq; linarith
  · have hod := transverseRayTransform_scatter_of_odd (by decide : Odd 1) hR_pos hθ₀ hθ₁ 0 R hf₁_R
    rw [hod, hpi2_f₁]; intro heq; linarith

/-- **Counterexample to evaluating the mixed diameter boundary term at $(\phi + \pi / 2, 0)$**:
for $R = 2$, $\theta = \pi / 6$, $\phi = 0$, $d = R$, and $k = 1$, there exist smooth compactly
supported symmetric $2$-tensor and $3$-tensor fields in $\mathbb{D}_{R\sin\theta}$ refuting both
the even-rank and odd-rank mixed ray-recovery formulas that evaluate $\mathcal{M}^{(1)}$ at
$(\phi + \pi / 2, 0)$ instead of using $\mathcal{M}^{(1)}(\phi, 2R)$. -/
theorem exists_errata_mixed_scatter_counterexample :
    ∃ (R θ : ℝ) (f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2)
      (f₃ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 3),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f₂ ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f₃ ∧
      (-1 : ℝ) ^ (1 : ℕ) *
          mixedRayTransform 1 f₂ (scatterAngle θ 0) (scatterOffset R θ R) ≠
        mixedVLineTransform R θ 1 f₂ 0 R +
          mixedVLineTransform R θ 1 f₂ (0 + Real.pi) (2 * R - R) -
          (-1 : ℝ) ^ (1 : ℕ) * mixedVLineTransform R θ 1 f₂ (0 + Real.pi / 2) 0 ∧
      mixedRayTransform 1 f₃ (scatterAngle θ 0) (scatterOffset R θ R) ≠
        (-1 : ℝ) ^ (1 : ℕ) * mixedVLineTransform R θ 1 f₃ 0 R -
          (-1 : ℝ) ^ (1 : ℕ) * mixedVLineTransform R θ 1 f₃ (0 + Real.pi) (2 * R - R) -
          mixedVLineTransform R θ 1 f₃ (0 + Real.pi / 2) 0 := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  have hR_pos : (0 : ℝ) < R := by norm_num [R]
  have hθ₀ : (0 : ℝ) < θ := by positivity
  have hθ₁ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hRsin : R * Real.sin θ = 1 := by
    dsimp only [R, θ]; rw [Real.sin_pi_div_six]; norm_num
  have hle_R : R * Real.sin θ ≤ R := by rw [hRsin]; norm_num [R]
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hv₀_eval : ∀ (m k : ℕ),
      SymmetricTensor.symPow v₀ m (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) m k) =
        (-1 : ℝ) ^ m := fun m k ↦ by
    rw [SymmetricTensor.symPow_apply]
    have hterm : ∀ j : Fin m,
        inner ℝ v₀ (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) m k j) = -1 := fun j ↦ by
      rw [mixedDirVec_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      split_ifs <;> simp [v₀]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 :=
    fun x ↦ radialBumpScalar 4 (1 / 2) x • SymmetricTensor.symPow v₀ 2
  let f₃ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 3 :=
    fun x ↦ radialBumpScalar 4 (1 / 2) x • SymmetricTensor.symPow v₀ 3
  have hf₂_disk : IsSmoothCompactInDisk (R * Real.sin θ) f₂ := by
    rw [hRsin]
    exact isSmoothCompactInDisk_smul_const
      (radialBumpScalar_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)) _
  have hf₃_disk : IsSmoothCompactInDisk (R * Real.sin θ) f₃ := by
    rw [hRsin]
    exact isSmoothCompactInDisk_smul_const
      (radialBumpScalar_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num)) _
  have hf₂_R : IsSmoothCompactInDisk R f₂ := isSmoothCompactInDisk_mono hle_R hf₂_disk
  have hf₃_R : IsSmoothCompactInDisk R f₃ := isSmoothCompactInDisk_mono hle_R hf₃_disk
  have hpi2_f₂ := mixedVLineTransform_pi_div_two_zero 1 hf₂_disk
  have hpi2_f₃ := mixedVLineTransform_pi_div_two_zero 1 hf₃_disk
  have hI_pos := integral_smoothTransition_4_half_pos (2 * 2) (by norm_num)
  have hM₂_pos : 0 < mixedVLineTransform R θ 1 f₂ 0 (2 * R) := by
    have hval := mixedVLineTransform_radialBump_two_mul_radius 1
      (SymmetricTensor.symPow v₀ 2) ((-1 : ℝ) ^ 2) (hv₀_eval 2 1)
    change 0 < mixedVLineTransform 2 (Real.pi / 6) 1 f₂ 0 (2 * 2)
    rw [hval]; norm_num; linarith
  have hM₃_neg : mixedVLineTransform R θ 1 f₃ 0 (2 * R) < 0 := by
    have hval := mixedVLineTransform_radialBump_two_mul_radius 1
      (SymmetricTensor.symPow v₀ 3) ((-1 : ℝ) ^ 3) (hv₀_eval 3 1)
    change mixedVLineTransform 2 (Real.pi / 6) 1 f₃ 0 (2 * 2) < 0
    rw [hval]; norm_num; linarith
  refine ⟨R, θ, f₂, f₃, hR_pos, hθ₀, hθ₁, hf₂_disk, hf₃_disk, ?_, ?_⟩
  · have hev := mixedRayTransform_scatter_of_even (by decide : Even 2)
      hR_pos hθ₀ hθ₁ 0 R (by decide : 1 ≤ 2) hf₂_R
    rw [hev, hpi2_f₂]
    intro heq
    simp only [pow_one] at heq
    linarith
  · have hod := mixedRayTransform_scatter_of_odd (by decide : Odd 3)
      hR_pos hθ₀ hθ₁ 0 R (by decide : 1 ≤ 3) hf₃_R
    rw [hod, hpi2_f₃]
    intro heq
    simp only [pow_one] at heq
    linarith

/-- **Counterexample to the uniform $e^{2i\theta}$-weighted off-diagonal radial-scattered
formula**: for $R = 2$, $\theta = \pi / 6 \in (0, \pi / 2)$, $t = 1 / 4 \in (0, R)$, and $n = 0$,
there exists a smooth radial off-diagonal symmetric $2$-tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ refuting the un-repaired
$e^{2i\theta}$-weighted formula for $b_n$. -/
theorem exists_errata_prop_4_1_b_counterexample :
    ∃ (R θ t : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < t ∧ t < R ∧
      IsSmoothCompactInDisk R f ∧
      (dataFourierF R θ f (-2) t - dataFourierF R θ f 2 t) -
        (dataFourierG R θ f (-2) t - dataFourierG R θ f 2 t) +
        2 * Complex.I * (dataFourierH R θ f (-2) t + dataFourierH R θ f 2 t) ≠
        4 * Complex.I * ((∫ r in t..R, tensorFourierB f 0 r) +
          Complex.exp (2 * Complex.I * θ) *
            brokenRayAngularIntegral θ 0 (tensorFourierB f 0) t) := by
  let R : ℝ := 2
  let θ : ℝ := Real.pi / 6
  let t : ℝ := 1 / 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let T₁ : SymmetricTensor 2 := (2 : ℝ) • SymmetricTensor.mixedSymProd e₀ e₁ 2 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hT₁_00 : T₁.comp ![0, 0] = 0 := by
    simp only [T₁, SymmetricTensor.comp_apply, SymmetricTensor.smul_apply,
      SymmetricTensor.mixedSymProd_apply, huniv, Finset.sum_pair hne_swap, Fin.prod_univ_two,
      mixedDirVec_apply]
    simp [e₀, e₁, inner_single_single]
  have hT₁_01 : T₁.comp ![0, 1] = 1 := by
    simp only [T₁, SymmetricTensor.comp_apply, SymmetricTensor.smul_apply,
      SymmetricTensor.mixedSymProd_apply, huniv, Finset.sum_pair hne_swap, Fin.prod_univ_two,
      mixedDirVec_apply]
    simp [e₀, e₁, inner_single_single]
  have hT₁_11 : T₁.comp ![1, 1] = 0 := by
    simp only [T₁, SymmetricTensor.comp_apply, SymmetricTensor.smul_apply,
      SymmetricTensor.mixedSymProd_apply, huniv, Finset.sum_pair hne_swap, Fin.prod_univ_two,
      mixedDirVec_apply]
    simp [e₀, e₁, inner_single_single]
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ radialBumpScalar 2 1 x • T₁
  have hf_disk : IsSmoothCompactInDisk R f :=
    isSmoothCompactInDisk_smul_const
      (radialBumpScalar_isSmoothCompactInDisk (by norm_num) (by norm_num) (by norm_num [R])) T₁
  have hA0 : tensorFourierA f 0 = 0 := by
    ext r; rw [Pi.zero_apply, tensorFourierA_apply]
    have hcongr : ∀ β : ℝ,
        (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * (0 : ℤ) * β) = 0 := fun β ↦ by
      simp [f, polarComp11_apply, SymmetricTensor.comp_smul, hT₁_00]
    rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_zero,
      smul_zero]
  have hC0 : tensorFourierC f 0 = 0 := by
    ext r; rw [Pi.zero_apply, tensorFourierC_apply]
    have hcongr : ∀ β : ℝ,
        (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * (0 : ℤ) * β) = 0 := fun β ↦ by
      simp [f, polarComp22_apply, SymmetricTensor.comp_smul, hT₁_11]
    rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_zero,
      smul_zero]
  have hB0 : ∀ r : ℝ, tensorFourierB f 0 r = (Real.smoothTransition (2 * (1 - |r|)) : ℂ) :=
    fun r ↦ by
      rw [tensorFourierB_apply]
      have hrad : ∀ β : ℝ, ‖!₂[r * Real.cos β, r * Real.sin β]‖ = |r| := fun β ↦ by
        rw [show !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β from rfl, norm_circlePoint]
      have hcongr : ∀ β : ℝ,
          (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * (0 : ℤ) * β) =
            (Real.smoothTransition (2 * (1 - |r|)) : ℂ) := fun β ↦ by
        simp [f, polarComp12_apply, radialBumpScalar, SymmetricTensor.comp_smul, hT₁_01, hrad]
      rw [intervalIntegral.integral_congr fun β _ ↦ hcongr β, intervalIntegral.integral_const,
        sub_zero]
      simp only [Complex.real_smul]
      push_cast
      field_simp [Real.pi_ne_zero]
  have hMP0 : uMinusPlus f 0 = fun r ↦ 2 * Complex.I * tensorFourierB f 0 r := by
    ext r; rw [uMinusPlus_apply, hA0, hC0]; simp
  have hMM0 : uMinusMinus f 0 = fun r ↦ -(2 * Complex.I) * tensorFourierB f 0 r := by
    ext r; rw [uMinusMinus_apply, hA0, hC0]; simp
  have hbrMP : brokenRayAngularIntegral θ 0 (uMinusPlus f 0) t =
      2 * Complex.I * brokenRayAngularIntegral θ 0 (tensorFourierB f 0) t := by
    rw [brokenRayAngularIntegral_apply, brokenRayAngularIntegral_apply, hMP0]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      MeasureTheory.integral_const_mul]
  have hbrMM : brokenRayAngularIntegral θ 0 (uMinusMinus f 0) t =
      -(2 * Complex.I) * brokenRayAngularIntegral θ 0 (tensorFourierB f 0) t := by
    rw [brokenRayAngularIntegral_apply, brokenRayAngularIntegral_apply, hMM0]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      MeasureTheory.integral_const_mul]
  let Iscat : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.smoothTransition (2 * (1 - ‖scatterPoint t θ s‖))
  have hIscat_pos : 0 < Iscat := by
    let g : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 * (1 - ‖scatterPoint t θ s‖))
    have hsp : Continuous (scatterPoint t θ) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    have hg_cont : Continuous g :=
      Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_const.sub (continuous_norm.comp hsp)))
    have hg_zero : ∀ s : ℝ, 3 ≤ s → g s = 0 := fun s hs ↦ by
      have hge : (1 : ℝ) ≤ ‖scatterPoint t θ s‖ := by
        have hsq : (1 : ℝ) ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
          rw [scatterPoint_norm_sq_eq]
          have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
          have hsin_sq : 0 ≤ (t * Real.sin θ) ^ 2 := sq_nonneg _
          have h1 : 1 ≤ s - t * Real.cos θ := by dsimp only [t]; nlinarith
          nlinarith
        nlinarith [norm_nonneg (scatterPoint t θ s)]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
      have hIoc : IntegrableOn g (Set.Ioc 0 3) :=
        hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
        (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hIoc).congr
          (Filter.Eventually.of_forall fun s ↦ ?_))
      by_cases hs0 : 0 < s
      · by_cases hs3 : s ≤ 3
        · simp [g, hs0, hs3]
        · push Not at hs3; simp [g, hs0, hs3.not_ge, hg_zero s hs3.le]
      · simp [g, hs0]
    have hg_one : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 4), g s = 1 := fun s hs ↦ by
      have hsp_sq : ‖scatterPoint t θ s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [scatterPoint_norm_sq_eq]
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by dsimp only [θ]; linarith [Real.pi_pos], by dsimp only [θ]; linarith [Real.pi_pos]⟩
        dsimp only [t]
        nlinarith [hs.1, hs.2, Real.cos_le_one θ, Real.cos_sq_add_sin_sq θ]
      exact Real.smoothTransition.one_of_one_le
        (by linarith [le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsp_sq])
    have hmono : (∫ s in Set.Ioc (0 : ℝ) (1 / 4), g s) ≤ Iscat :=
      MeasureTheory.setIntegral_mono_set hg_int
        (Filter.Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)
        (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hval : (∫ s in Set.Ioc (0 : ℝ) (1 / 4), g s) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg_one,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hbrB : brokenRayAngularIntegral θ 0 (tensorFourierB f 0) t = (Iscat : ℂ) := by
    rw [brokenRayAngularIntegral_apply]
    simp_rw [hB0, abs_of_nonneg (norm_nonneg _), Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
    exact _root_.integral_ofReal (𝕜 := ℂ)
  refine ⟨R, θ, t, f, by norm_num [R], by positivity, by dsimp only [θ]; linarith [Real.pi_pos],
    by norm_num [t], by norm_num [t, R], hf_disk, fun heq ↦ ?_⟩
  have hrep := repaired_fourierCoeff_b (θ := θ) hf_disk 0 t
  norm_num only at hrep
  rw [hrep, hbrMP, hbrMM, hbrB] at heq
  have hdiff : (Complex.exp (-2 * Complex.I * θ) - Complex.exp (2 * Complex.I * θ)) *
      (2 * Complex.I * (Iscat : ℂ)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with hexp | hfac
  · have hpi3 : (2 * Complex.I * (θ : ℂ)) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hnpi3 : (-2 * Complex.I * (θ : ℂ)) = (-((Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have him := congrArg Complex.im hexp
    rw [hnpi3, hpi3, Complex.exp_mul_I, Complex.exp_mul_I] at him
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      ← Complex.ofReal_neg, Real.sin_neg, Complex.zero_im] at him
    nlinarith [Real.sin_pi_div_three, Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  · exact hIscat_pos.ne' (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)))

end WitnessesAndErrata

end Papers.arxiv_2502_05128
