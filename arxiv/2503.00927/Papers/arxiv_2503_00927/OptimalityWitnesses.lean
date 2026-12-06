module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00927.SecondOrderSufficient

import PaperLib.Optimization.VariationalAnalysis.SecondOrderTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimality Witnesses and Counterexamples (`arXiv:2503.00927`)

Concrete non-$C^2$ $C^{1,1}$ multiobjective optimization witness and counterexamples validating the
joint consistency and sharpness of the optimality theorems in N. V. Tuyen, *On second-order
Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems*
(`arXiv:2503.00927`):

1. `nonC2_c11_multiobjective_witness`: a non-$C^2$ $C^{1,1}$ multiobjective problem with nonlinear
   inequality constraints on $\mathbb{R}^2$ ($n = 2, m = 2, p = 2$) where `(ACQ)`, `(ASCQ)` for
   all critical directions, first-order no-descent, non-trivial directional critical cone
   $\mathcal{C}(\bar{x}, u) \cap u^\perp \setminus \{0\}$, and strong second-order KKT multipliers
   $(\lambda, \mu) = ((2, 1), (1, 0))$ hold simultaneously at $\bar{x} = (0, 0)$, certifying
   `IsLocalEfficient` via Theorem 3.9.
2. `counterexample_theorem_3_9_without_firstOrder`: a compiling counterexample on $\mathbb{R}$
   showing that the literal statement of Theorem 3.9 in `arXiv:2503.00927v1` (`main.tex` lines
   559–573) fails without the first-order no-descent hypothesis because $\mathcal{C}(\bar{x}) =
   \{0\}$ makes $\mathcal{C}(\bar{x}) \setminus \{0\}$ empty while $\bar{x}$ is not locally
   efficient.
3. `firstOrderKKT_insufficient_without_secondOrder`: a sharpness witness on $\mathbb{R}$ where
   first-order KKT and `(ACQ)` hold at $\bar{x} = 0$, while Theorem 3.7 rules out local weak
   efficiency along $\bar{u} = 1$.
-/

open Filter Topology Set InnerProductSpace

namespace Papers.arxiv_2503_00927

public section

private noncomputable def e2 (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single j 1

private lemma e2_apply (j k : Fin 2) : (e2 j) k = if j = k then 1 else 0 := by
  simp [e2, eq_comm]

private lemma inner_e2_left (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪e2 j, x⟫_ℝ = x j := by
  simp [e2, EuclideanSpace.inner_single_left]

private lemma eq_of_fin2_coords {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

private lemma not_contDiff_two_c11NegHalfAbsSq :
    ¬ ContDiff ℝ 2 VariationalAnalysis.c11NegHalfAbsSq := by
  intro hc2
  have ⟨hc1, hlip, hset⟩ := VariationalAnalysis.innerSecondOrderSubdiff_c11NegHalfAbsSq_zero
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ VariationalAnalysis.c11NegHalfAbsSq) :=
    hc2.fderiv_right (m := 1) le_rfl
  have hgrad_strict : HasStrictFDerivAt (gradient VariationalAnalysis.c11NegHalfAbsSq)
      ((InnerProductSpace.toDual ℝ ℝ).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ VariationalAnalysis.c11NegHalfAbsSq) 0)) 0 :=
    (InnerProductSpace.toDual ℝ ℝ).symm.toContinuousLinearEquiv.hasStrictFDerivAt.comp 0
      ((hfderiv_c1.contDiffAt (x := 0)).hasStrictFDerivAt
        ((hfderiv_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt) one_ne_zero)
  have hcomp_strict : HasStrictFDerivAt
      (fun z : ℝ ↦ ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ)
      ((innerSL ℝ (1 : ℝ)).comp
        ((InnerProductSpace.toDual ℝ ℝ).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ VariationalAnalysis.c11NegHalfAbsSq) 0))) 0 :=
    (innerSL ℝ (1 : ℝ)).hasStrictFDerivAt.comp 0 hgrad_strict
  have hstrict : HasStrictFDerivAt
      (fun z : ℝ ↦ ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ)
      (innerSL ℝ (gradient (fun z : ℝ ↦
        ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ) 0)) 0 := by
    let L := ((innerSL ℝ (1 : ℝ)).comp
      ((InnerProductSpace.toDual ℝ ℝ).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ VariationalAnalysis.c11NegHalfAbsSq) 0)))
    have hgrad_val : gradient (fun z : ℝ ↦
        ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ) 0 = L 1 := by
      have hf0 : fderiv ℝ (fun z : ℝ ↦
          ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ) 0 = L :=
        hcomp_strict.hasFDerivAt.fderiv
      rw [gradient, hf0, ← mul_one ((toDual ℝ ℝ).symm L), ← conj_trivial (1 : ℝ),
        ← RCLike.inner_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply, conj_trivial]
    refine hcomp_strict.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hgrad_val, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    calc L v = L (v • (1 : ℝ)) := by simp
      _ = v * L 1 := by rw [L.map_smul, smul_eq_mul]
  rw [VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
    hc1.contDiffAt (hlip.locallyLipschitz.locallyLipschitzAt 0) 1,
    VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hstrict] at hset
  have hsub : ({gradient (fun z : ℝ ↦
      ⟪(1 : ℝ), gradient VariationalAnalysis.c11NegHalfAbsSq z⟫_ℝ) 0} : Set ℝ).Subsingleton :=
    Set.subsingleton_singleton
  rw [hset] at hsub
  have heq : (-1 : ℝ) = 1 := hsub (by simp) (by simp)
  norm_num at heq

private noncomputable def witnessPhi (t : ℝ) : ℝ :=
  t ^ 2 + VariationalAnalysis.c11NegHalfAbsSq t

private lemma witnessPhi_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    witnessPhi t = (1 / 2 : ℝ) * t ^ 2 := by
  simp only [witnessPhi, VariationalAnalysis.c11NegHalfAbsSq_of_nonneg ht]
  ring

private lemma witnessPhi_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    witnessPhi t = (3 / 2 : ℝ) * t ^ 2 := by
  simp only [witnessPhi, VariationalAnalysis.c11NegHalfAbsSq_of_nonpos ht]
  ring

private lemma witnessPhi_deriv_formula (t : ℝ) :
    2 * t - |t| = if 0 ≤ t then t else 3 * t := by
  split_ifs with ht
  · rw [abs_of_nonneg ht]; ring
  · rw [abs_of_neg (not_le.1 ht)]; ring

private lemma hasDerivAt_witnessPhi (t : ℝ) : HasDerivAt witnessPhi (2 * t - |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : witnessPhi =ᶠ[𝓝 t] fun s ↦ (3 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ witnessPhi_of_nonpos hs.le
    have h : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) (3 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)) using 1; ring
    have hval : 2 * t - |t| = 3 * t := by rw [abs_of_neg ht]; ring
    rw [hval]
    exact h.congr_of_eventuallyEq hev
  · simp only [mul_zero, abs_zero, sub_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun s : ℝ ↦ s⁻¹ • (witnessPhi (0 + s) - witnessPhi 0)) =
        fun s ↦ s - (1 / 2 : ℝ) * |s| := by
      ext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp [witnessPhi]
      · simp only [witnessPhi, VariationalAnalysis.c11NegHalfAbsSq_def, zero_add, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero, sub_zero,
          smul_eq_mul]
        field_simp [hs]
        ring
    rw [hev]
    have h : Tendsto (fun s : ℝ ↦ s - (1 / 2 : ℝ) * |s|) (𝓝 (0 : ℝ))
        (𝓝 (0 - (1 / 2 : ℝ) * |0|)) :=
      tendsto_id.sub ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul (1 / 2 : ℝ))
    simpa only [abs_zero, mul_zero, sub_zero] using h.mono_left nhdsWithin_le_nhds
  · have hev : witnessPhi =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ witnessPhi_of_nonneg hs.le
    have h : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)) using 1; ring
    have hval : 2 * t - |t| = t := by rw [abs_of_pos ht]; ring
    rw [hval]
    exact h.congr_of_eventuallyEq hev

private lemma witnessPhi_deriv_mono_diff (s t : ℝ) :
    (s - t) ^ 2 ≤ ((2 * s - |s|) - (2 * t - |t|)) * (s - t) := by
  rw [witnessPhi_deriv_formula s, witnessPhi_deriv_formula t]
  split_ifs with hs ht ht
  · nlinarith
  · push Not at ht
    nlinarith [sq_nonneg t]
  · push Not at hs
    nlinarith [sq_nonneg s]
  · push Not at hs ht
    nlinarith

/-- Non-$C^2$ $C^{1,1}$ bi-objective function `f(x_0, x_1) = (x_0 + φ(x_1), -x_0 + φ(x_1))` where
`φ(t) = t^2 - (1/2) t |t|`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessF (x : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) : ℝ :=
  if l = 0 then x 0 + witnessPhi (x 1) else -x 0 + witnessPhi (x 1)

/-- Nonlinear inequality constraint map `g(x_0, x_1) = (-x_0, x_0^2 - x_1)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessG (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  if i = 0 then -x 0 else (x 0) ^ 2 - x 1

private lemma hasGradientAt_witnessF0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ witnessF z 0) (e2 0 + (2 * x 1 - |x 1|) • e2 1) x := by
  have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ witnessPhi (z 1))
      ((2 * x 1 - |x 1|) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    convert (hasDerivAt_witnessPhi (x 1)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    rfl
  have hsum : (fun z ↦ witnessF z 0) = fun z ↦ z 0 + witnessPhi (z 1) := by
    ext z; simp [witnessF]
  rw [hsum, hasGradientAt_iff_hasFDerivAt]
  refine (hx0.add hx1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [inner_e2_left]

private lemma hasGradientAt_witnessF1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ witnessF z 1) (-(e2 0) + (2 * x 1 - |x 1|) • e2 1) x := by
  have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg
  have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ witnessPhi (z 1))
      ((2 * x 1 - |x 1|) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    convert (hasDerivAt_witnessPhi (x 1)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    rfl
  have hsum : (fun z ↦ witnessF z 1) = fun z ↦ -z 0 + witnessPhi (z 1) := by
    ext z; simp [witnessF]
  rw [hsum, hasGradientAt_iff_hasFDerivAt]
  refine (hx0.add hx1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [inner_e2_left]

private lemma hasGradientAt_witnessG0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ witnessG z 0) (-(e2 0)) x := by
  have hsum : (fun z ↦ witnessG z 0) = fun z ↦ -z 0 := by
    ext z; simp [witnessG]
  rw [hsum, hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [inner_e2_left]

private lemma hasGradientAt_witnessG1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ witnessG z 1) ((2 * x 0) • e2 0 - e2 1) x := by
  have hx0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    refine ((hasDerivAt_pow 2 (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
    ring
  have hx1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsum : (fun z ↦ witnessG z 1) = fun z ↦ (z 0) ^ 2 - z 1 := by
    ext z; simp [witnessG]
  rw [hsum, hasGradientAt_iff_hasFDerivAt]
  refine (hx0.sub hx1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [inner_e2_left]

private lemma gradient_witnessF0_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ witnessF z 0) x = e2 0 + (2 * x 1 - |x 1|) • e2 1 :=
  (hasGradientAt_witnessF0 x).gradient

private lemma gradient_witnessF1_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ witnessF z 1) x = -(e2 0) + (2 * x 1 - |x 1|) • e2 1 :=
  (hasGradientAt_witnessF1 x).gradient

private lemma gradient_witnessG0_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ witnessG z 0) x = -(e2 0) :=
  (hasGradientAt_witnessG0 x).gradient

private lemma gradient_witnessG1_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ witnessG z 1) x = (2 * x 0) • e2 0 - e2 1 :=
  (hasGradientAt_witnessG1 x).gradient

private lemma isC11_witnessF (l : Fin 2) : IsC11 (fun z ↦ witnessF z l) := by
  have h0 : IsC11 (fun z ↦ witnessF z 0) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hasGradientAt_witnessF0 x).hasFDerivAt.differentiableAt, ?_⟩
      have hfd : fderiv ℝ (fun z ↦ witnessF z 0) =
          fun x ↦ innerSL ℝ (e2 0 + (2 * x 1 - |x 1|) • e2 1) :=
        funext fun x ↦ (hasGradientAt_witnessF0 x).hasFDerivAt.fderiv
      rw [hfd]
      have hcont_c : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 1 - |x 1| :=
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).continuous.comp
        (continuous_const.add (hcont_c.smul continuous_const))
    · rw [show gradient (fun z ↦ witnessF z 0) =
          fun x ↦ e2 0 + (2 * x 1 - |x 1|) • e2 1 from funext gradient_witnessF0_eq]
      refine (LipschitzWith.of_dist_le_mul (K := 3) fun x y ↦ ?_).locallyLipschitz
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        show ‖e2 1‖ = 1 by simp [e2], mul_one, Real.norm_eq_abs, NNReal.coe_ofNat]
      have h1 : |(2 * x 1 - |x 1|) - (2 * y 1 - |y 1|)| ≤ 3 * |x 1 - y 1| := by
        have htri : |(2 * x 1 - |x 1|) - (2 * y 1 - |y 1|)| ≤
            2 * |x 1 - y 1| + |(|x 1| - |y 1|)| := by
          have heq : (2 * x 1 - |x 1|) - (2 * y 1 - |y 1|) =
              2 * (x 1 - y 1) - (|x 1| - |y 1|) := by ring
          rw [heq]
          calc |2 * (x 1 - y 1) - (|x 1| - |y 1|)|
              ≤ |2 * (x 1 - y 1)| + |(|x 1| - |y 1|)| := abs_sub _ _
            _ = 2 * |x 1 - y 1| + |(|x 1| - |y 1|)| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have habs : |(|x 1| - |y 1|)| ≤ |x 1 - y 1| := abs_abs_sub_abs_le_abs_sub _ _
        linarith
      have hcoord : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
      linarith
  have h1 : IsC11 (fun z ↦ witnessF z 1) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hasGradientAt_witnessF1 x).hasFDerivAt.differentiableAt, ?_⟩
      have hfd : fderiv ℝ (fun z ↦ witnessF z 1) =
          fun x ↦ innerSL ℝ (-(e2 0) + (2 * x 1 - |x 1|) • e2 1) :=
        funext fun x ↦ (hasGradientAt_witnessF1 x).hasFDerivAt.fderiv
      rw [hfd]
      have hcont_c : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 1 - |x 1| :=
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).continuous.comp
        (continuous_const.add (hcont_c.smul continuous_const))
    · rw [show gradient (fun z ↦ witnessF z 1) =
          fun x ↦ -(e2 0) + (2 * x 1 - |x 1|) • e2 1 from funext gradient_witnessF1_eq]
      refine (LipschitzWith.of_dist_le_mul (K := 3) fun x y ↦ ?_).locallyLipschitz
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        show ‖e2 1‖ = 1 by simp [e2], mul_one, Real.norm_eq_abs, NNReal.coe_ofNat]
      have h1 : |(2 * x 1 - |x 1|) - (2 * y 1 - |y 1|)| ≤ 3 * |x 1 - y 1| := by
        have htri : |(2 * x 1 - |x 1|) - (2 * y 1 - |y 1|)| ≤
            2 * |x 1 - y 1| + |(|x 1| - |y 1|)| := by
          have heq : (2 * x 1 - |x 1|) - (2 * y 1 - |y 1|) =
              2 * (x 1 - y 1) - (|x 1| - |y 1|) := by ring
          rw [heq]
          calc |2 * (x 1 - y 1) - (|x 1| - |y 1|)|
              ≤ |2 * (x 1 - y 1)| + |(|x 1| - |y 1|)| := abs_sub _ _
            _ = 2 * |x 1 - y 1| + |(|x 1| - |y 1|)| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have habs : |(|x 1| - |y 1|)| ≤ |x 1 - y 1| := abs_abs_sub_abs_le_abs_sub _ _
        linarith
      have hcoord : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
      linarith
  fin_cases l
  · exact h0
  · exact h1

private lemma isC11_witnessG (i : Fin 2) : IsC11 (fun z ↦ witnessG z i) := by
  have h0 : IsC11 (fun z ↦ witnessG z 0) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hasGradientAt_witnessG0 x).hasFDerivAt.differentiableAt, ?_⟩
      have hfd : fderiv ℝ (fun z ↦ witnessG z 0) = fun _ ↦ innerSL ℝ (-(e2 0)) :=
        funext fun x ↦ (hasGradientAt_witnessG0 x).hasFDerivAt.fderiv
      rw [hfd]
      exact continuous_const
    · rw [show gradient (fun z ↦ witnessG z 0) = fun _ ↦ -(e2 0) from
        funext gradient_witnessG0_eq]
      exact (LipschitzWith.const (-(e2 0))).locallyLipschitz
  have h1 : IsC11 (fun z ↦ witnessG z 1) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hasGradientAt_witnessG1 x).hasFDerivAt.differentiableAt, ?_⟩
      have hfd : fderiv ℝ (fun z ↦ witnessG z 1) =
          fun x ↦ innerSL ℝ ((2 * x 0) • e2 0 - e2 1) :=
        funext fun x ↦ (hasGradientAt_witnessG1 x).hasFDerivAt.fderiv
      rw [hfd]
      have hcont_c : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 :=
        continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).continuous.comp
        ((hcont_c.smul continuous_const).sub continuous_const)
    · rw [show gradient (fun z ↦ witnessG z 1) =
          fun x ↦ (2 * x 0) • e2 0 - e2 1 from funext gradient_witnessG1_eq]
      refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, ← sub_smul, norm_smul,
        show ‖e2 0‖ = 1 by simp [e2], mul_one, Real.norm_eq_abs, NNReal.coe_ofNat]
      have heq : |2 * x 0 - 2 * y 0| = 2 * |x 0 - y 0| := by
        rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by norm_num)]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
      linarith
  fin_cases i
  · exact h0
  · exact h1

private lemma secondOrderInner_witnessF_ge (l : Fin 2) (u : EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = 0) (hu1 : 0 < u 1)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff
      (fun y ↦ (witnessF y l : EReal)) 0 (gradient (fun x ↦ witnessF x l) 0) u) :
    (u 1) ^ 2 ≤ ⟪ξ, u⟫_ℝ := by
  have hfl := isC11_witnessF l
  rw [VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
    hfl.1.contDiffAt (hfl.2 0) u] at hξ
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (⟪u, gradient (fun x ↦ witnessF x l) z⟫_ℝ : EReal)) =
      fun z ↦ ((u 1 * (2 * z 1 - |z 1|) : ℝ) : EReal) := by
    ext z
    congr 1
    have hu_eq : u = u 1 • e2 1 := eq_of_fin2_coords (by simp [hu0, e2_apply])
      (by simp [e2_apply])
    have he21 : (e2 1) 1 = 1 := by simp [e2_apply]
    have he20 : (e2 0) 1 = 0 := by simp [e2_apply]
    have h0 : ⟪u, gradient (fun x ↦ witnessF x 0) z⟫_ℝ = u 1 * (2 * z 1 - |z 1|) := by
      rw [gradient_witnessF0_eq, hu_eq, inner_smul_left, inner_add_right, inner_smul_right,
        inner_e2_left, inner_e2_left]
      simp [he20, he21]
    have h1 : ⟪u, gradient (fun x ↦ witnessF x 1) z⟫_ℝ = u 1 * (2 * z 1 - |z 1|) := by
      rw [gradient_witnessF1_eq, hu_eq, inner_smul_left, inner_add_right, inner_neg_right,
        inner_smul_right, inner_e2_left, inner_e2_left]
      simp [he20, he21]
    fin_cases l
    · exact h0
    · exact h1
  rw [hfun] at hξ
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hξ
  rcases hξ with ⟨_, _, xn, dn, hfre, _, _, hd⟩
  have hdn_ge : ∀ k : ℕ, (u 1) ^ 2 ≤ ⟪dn k, u⟫_ℝ := by
    intro k
    have hk := VariationalAnalysis.mem_frechetSubdiff_coe_iff.1
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 (hfre k))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu_ne
    have hε' : 0 < ε / ‖u‖ := div_pos hε (norm_pos_iff.2 hu_ne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hk (ε / ‖u‖) hε')
    let t : ℝ := min (δ / (2 * ‖u‖)) 1
    have ht_pos : 0 < t := lt_min (div_pos hδ (by positivity)) zero_lt_one
    have hy_mem : xn k - t • u ∈ Metric.ball (xn k) δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg u)
        _ = δ / 2 := by field_simp [hu_norm_ne]
        _ < δ := half_lt_self hδ
    have hineq := hball hy_mem
    have hsub_eq : (xn k - t • u) - xn k = -(t • u) := sub_sub_cancel_left _ _
    rw [hsub_eq, map_neg, map_smul, smul_eq_mul, innerSL_apply_apply, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hineq
    have hcoord_y : (xn k - t • u) 1 = xn k 1 - t * u 1 := by simp
    rw [hcoord_y] at hineq
    have hmono := witnessPhi_deriv_mono_diff (xn k 1) (xn k 1 - t * u 1)
    have hdiff_coord : xn k 1 - (xn k 1 - t * u 1) = t * u 1 := by ring
    rw [hdiff_coord] at hmono
    have hdiff_val : u 1 * (2 * (xn k 1 - t * u 1) - |xn k 1 - t * u 1|) -
        u 1 * (2 * xn k 1 - |xn k 1|) ≤ -t * (u 1) ^ 2 := by
      have hmul : (t * u 1) ^ 2 ≤ ((2 * xn k 1 - |xn k 1|) -
          (2 * (xn k 1 - t * u 1) - |xn k 1 - t * u 1|)) * (t * u 1) := hmono
      nlinarith [ht_pos, hu1]
    have hdiv : t * (u 1) ^ 2 ≤ t * (⟪dn k, u⟫_ℝ + ε) := by
      have h1 : -(ε / ‖u‖ * (t * ‖u‖)) = -t * ε := by
        field_simp [hu_norm_ne]
      linarith
    exact le_of_mul_le_mul_left hdiv ht_pos
  exact ge_of_tendsto' ((hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u)))) hdn_ge

/-- **Joint intended-domain non-vacuity witness** on a genuine non-$C^2$ $C^{1,1}$ multiobjective
problem with nonlinear inequality constraints on $\mathbb{R}^2$ ($n = 2, m = 2, p = 2$):
- $f_0(x_0, x_1) = x_0 + x_1^2 + \psi(x_1)$ and $f_1(x_0, x_1) = -x_0 + x_1^2 + \psi(x_1)$ with
  $\psi(t) = -\frac{1}{2} t |t|$, so $f_0, f_1 \in C^{1,1}$ and $f_0 \notin C^2$;
- $g_0(x_0, x_1) = -x_0$ and $g_1(x_0, x_1) = x_0^2 - x_1$;
- at $\bar{x} = (0, 0)$, `(ACQ)` holds, `(ASCQ)` holds at every $u \in \mathcal{C}(\bar{x})$ via
  Theorem 3.4, first-order no-descent holds, $(\mathcal{C}(\bar{x}, u) \cap u^\perp) \setminus
  \{0\}$ is nonempty for every $u \in \mathcal{C}(\bar{x}) \setminus \{0\}$, and $(\lambda, \mu)
  = ((2, 1), (1, 0))$ satisfies the strong second-order KKT conditions, so Theorem 3.9 yields
  `IsLocalEfficient witnessF witnessG 0`. -/
theorem nonC2_c11_multiobjective_witness :
    (∀ l : Fin 2, IsC11 (fun x ↦ witnessF x l)) ∧
    (∀ i : Fin 2, IsC11 (fun x ↦ witnessG x i)) ∧
    ¬ ContDiff ℝ 2 (fun x ↦ witnessF x 0) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet witnessG ∧
    SatisfiesACQ witnessG 0 ∧
    (∀ u ∈ criticalDirections witnessF witnessG 0, SatisfiesASOCQ witnessG 0 u) ∧
    (¬ ∃ u, (∀ l : Fin 2, ⟪gradient (fun x ↦ witnessF x l) 0, u⟫_ℝ < 0) ∧
      ∀ i ∈ activeIndices witnessG 0, ⟪gradient (fun x ↦ witnessG x i) 0, u⟫_ℝ ≤ 0) ∧
    (∀ u ∈ criticalDirections witnessF witnessG 0 \ {0},
      ((dirCriticalCone witnessG 0 u ∩ orthogonalComplement u) \ {0}).Nonempty ∧
      IsStrongSecondOrderKKT witnessF witnessG 0 u ![2, 1] ![1, 0]) ∧
    IsLocalEfficient witnessF witnessG 0 := by
  have hf := isC11_witnessF
  have hg := isC11_witnessG
  have hnot_c2 : ¬ ContDiff ℝ 2 (fun x ↦ witnessF x 0) := by
    intro hc2
    have hline : ContDiff ℝ 2 (fun t : ℝ ↦ witnessF (t • e2 1) 0 - t ^ 2) := by
      have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ t • e2 1) :=
        contDiff_id.smul contDiff_const
      exact (hc2.comp h1).sub (contDiff_id.pow 2)
    have heq : (fun t : ℝ ↦ witnessF (t • e2 1) 0 - t ^ 2) =
        VariationalAnalysis.c11NegHalfAbsSq := by
      ext t
      simp [witnessF, witnessPhi, e2_apply]
    rw [heq] at hline
    exact not_contDiff_two_c11NegHalfAbsSq hline
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet witnessG := by
    intro i; fin_cases i <;> simp [witnessG]
  have hgradF0 : gradient (fun x ↦ witnessF x 0) 0 = e2 0 := by
    simp [gradient_witnessF0_eq]
  have hgradF1 : gradient (fun x ↦ witnessF x 1) 0 = -(e2 0) := by
    simp [gradient_witnessF1_eq]
  have hgradG0 : gradient (fun x ↦ witnessG x 0) 0 = -(e2 0) := by
    simp [gradient_witnessG0_eq]
  have hgradG1 : gradient (fun x ↦ witnessG x 1) 0 = -(e2 1) := by
    simp [gradient_witnessG1_eq]
  have hcrit_char : ∀ u ∈ criticalDirections witnessF witnessG 0, u 0 = 0 ∧ 0 ≤ u 1 := by
    intro u ⟨hfu, _, hgu⟩
    have h0le : u 0 ≤ 0 := by simpa [hgradF0, inner_e2_left] using hfu 0
    have h0ge : 0 ≤ u 0 := by simpa [hgradF1, inner_neg_left, inner_e2_left] using hfu 1
    have h1mem : (1 : Fin 2) ∈ activeIndices witnessG 0 :=
      mem_activeIndices_iff.2 (by simp [witnessG])
    have h1ge : 0 ≤ u 1 := by simpa [hgradG1, inner_neg_left, inner_e2_left] using hgu 1 h1mem
    exact ⟨le_antisymm h0le h0ge, h1ge⟩
  have hasocq_all : ∀ u ∈ criticalDirections witnessF witnessG 0, SatisfiesASOCQ witnessG 0 u := by
    intro u hu
    obtain ⟨hu0, _⟩ := hcrit_char u hu
    have hmaxG0 : maxSecondOrderInner (fun x ↦ witnessG x 0) 0 u = 0 := by
      obtain ⟨ζ, hζ, hmax_eq, _⟩ := exists_eq_maxSecondOrderInner (hg 0) 0 u
      rw [← hmax_eq]
      have hstrict : HasStrictFDerivAt
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, gradient (fun x ↦ witnessG x 0) z⟫_ℝ)
          (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2)) := by
        have hconst : (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ⟪u, gradient (fun x ↦ witnessG x 0) z⟫_ℝ) = fun _ ↦ ⟪u, -(e2 0)⟫_ℝ := by
          ext z; simp [gradient_witnessG0_eq]
        rw [hconst]
        exact (hasStrictFDerivAt_const ⟪u, -(e2 0)⟫_ℝ (0 : EuclideanSpace ℝ (Fin 2))).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      have hsub_eq : VariationalAnalysis.innerSecondOrderSubdiff
          (fun y ↦ (witnessG y 0 : EReal)) 0 (gradient (fun x ↦ witnessG x 0) 0) u = {0} := by
        rw [VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
          (hg 0).1.contDiffAt ((hg 0).2 0) u,
          VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hstrict]
      rw [hsub_eq, Set.mem_singleton_iff] at hζ
      simp [hζ]
    have hmaxG1 : maxSecondOrderInner (fun x ↦ witnessG x 1) 0 u = 0 := by
      obtain ⟨ζ, hζ, hmax_eq, _⟩ := exists_eq_maxSecondOrderInner (hg 1) 0 u
      rw [← hmax_eq]
      have hstrict : HasStrictFDerivAt
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, gradient (fun x ↦ witnessG x 1) z⟫_ℝ)
          (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2)) := by
        have hconst : (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ⟪u, gradient (fun x ↦ witnessG x 1) z⟫_ℝ) = fun _ ↦ -(u 1) := by
          ext z
          rw [gradient_witnessG1_eq, inner_sub_right, inner_smul_right, real_inner_comm,
            inner_e2_left, real_inner_comm, inner_e2_left, hu0]
          ring
        rw [hconst]
        exact (hasStrictFDerivAt_const (-(u 1)) (0 : EuclideanSpace ℝ (Fin 2))).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      have hsub_eq : VariationalAnalysis.innerSecondOrderSubdiff
          (fun y ↦ (witnessG y 1 : EReal)) 0 (gradient (fun x ↦ witnessG x 1) 0) u = {0} := by
        rw [VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
          (hg 1).1.contDiffAt ((hg 1).2 0) u,
          VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hstrict]
      rw [hsub_eq, Set.mem_singleton_iff] at hζ
      simp [hζ]
    refine satisfiesASOCQ_of_exists_strict_secondOrder_dir hg h0_feas
      ⟨e2 0 + e2 1, fun i _ ↦ ?_⟩
    have hi0 : ⟪gradient (fun x ↦ witnessG x 0) 0, e2 0 + e2 1⟫_ℝ +
        maxSecondOrderInner (fun x ↦ witnessG x 0) 0 u < 0 := by
      rw [hmaxG0, add_zero, hgradG0, inner_neg_left, inner_add_right, inner_e2_left,
        inner_e2_left, e2_apply, e2_apply]
      norm_num
    have hi1 : ⟪gradient (fun x ↦ witnessG x 1) 0, e2 0 + e2 1⟫_ℝ +
        maxSecondOrderInner (fun x ↦ witnessG x 1) 0 u < 0 := by
      rw [hmaxG1, add_zero, hgradG1, inner_neg_left, inner_add_right, inner_e2_left,
        inner_e2_left, e2_apply, e2_apply]
      norm_num
    fin_cases i
    · exact hi0
    · exact hi1
  have hacq : SatisfiesACQ witnessG 0 :=
    (satisfiesASOCQ_zero_iff_satisfiesACQ hg 0).1
      (hasocq_all 0 (zero_mem_criticalDirections witnessF witnessG 0))
  have hfirst : ¬ ∃ u, (∀ l : Fin 2, ⟪gradient (fun x ↦ witnessF x l) 0, u⟫_ℝ < 0) ∧
      ∀ i ∈ activeIndices witnessG 0, ⟪gradient (fun x ↦ witnessG x i) 0, u⟫_ℝ ≤ 0 := by
    rintro ⟨u, hfu, _⟩
    have h0lt : u 0 < 0 := by simpa [hgradF0, inner_e2_left] using hfu 0
    have h0gt : 0 < u 0 := by simpa [hgradF1, inner_neg_left, inner_e2_left] using hfu 1
    linarith
  have hkkt : ∀ u ∈ criticalDirections witnessF witnessG 0 \ {0},
      ((dirCriticalCone witnessG 0 u ∩ orthogonalComplement u) \ {0}).Nonempty ∧
      IsStrongSecondOrderKKT witnessF witnessG 0 u ![2, 1] ![1, 0] := by
    rintro u ⟨hu, hu_ne⟩
    obtain ⟨hu0, hu1_nn⟩ := hcrit_char u hu
    have hu1_pos : 0 < u 1 := by
      refine lt_of_le_of_ne hu1_nn fun h10 ↦ hu_ne ?_
      exact eq_of_fin2_coords (by simp [hu0]) (by simp [← h10])
    have hu_eq : u = u 1 • e2 1 :=
      eq_of_fin2_coords (by simp [hu0, e2_apply]) (by simp [e2_apply])
    have hact0 : (0 : Fin 2) ∈ dirActiveIndices witnessG 0 u :=
      mem_dirActiveIndices_iff.2 ⟨by simp [witnessG], by
        rw [hgradG0, inner_neg_left, inner_e2_left, hu0, neg_zero]⟩
    have hnact1 : (1 : Fin 2) ∉ dirActiveIndices witnessG 0 u := by
      rw [mem_dirActiveIndices_iff, hgradG1, inner_neg_left, inner_e2_left]
      rintro ⟨_, h0⟩
      linarith
    have hdir_act : dirActiveIndices witnessG 0 u = {0} := by
      ext i
      rw [Finset.mem_singleton]
      fin_cases i
      · exact iff_of_true hact0 rfl
      · exact iff_of_false hnact1 (by decide)
    refine ⟨⟨e2 0, ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · rw [hdir_act, Finset.mem_singleton] at hi
      subst hi
      rw [hgradG0, inner_neg_left, inner_e2_left, e2_apply]
      norm_num
    · rw [mem_orthogonalComplement_iff, hu_eq, inner_smul_left, inner_e2_left, e2_apply]
      simp
    · intro h0
      have h1 : (e2 0) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x ↦ x 0) h0
      simp [e2_apply] at h1
    · refine ⟨fun l ↦ by fin_cases l <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
        ?_, ?_, fun i hi ↦ ?_, ?_⟩
      · simp [Fin.sum_univ_two, hgradF0, hgradF1, hgradG0, hgradG1]
        module
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, zero_mul, add_zero]
        have hmin0 : (u 1) ^ 2 ≤ minSecondOrderInner (fun x ↦ witnessF x 0) 0 u := by
          obtain ⟨ξ, hξ, hmin_eq, _⟩ := exists_eq_minSecondOrderInner (hf 0) 0 u
          rw [← hmin_eq]
          exact secondOrderInner_witnessF_ge 0 u hu0 hu1_pos hξ
        have hmin1 : (u 1) ^ 2 ≤ minSecondOrderInner (fun x ↦ witnessF x 1) 0 u := by
          obtain ⟨ξ, hξ, hmin_eq, _⟩ := exists_eq_minSecondOrderInner (hf 1) 0 u
          rw [← hmin_eq]
          exact secondOrderInner_witnessF_ge 1 u hu0 hu1_pos hξ
        have hminG0 : 0 ≤ minSecondOrderInner (fun x ↦ witnessG x 0) 0 u := by
          obtain ⟨ζ, hζ, hmin_eq, _⟩ := exists_eq_minSecondOrderInner (hg 0) 0 u
          rw [← hmin_eq]
          have hstrict : HasStrictFDerivAt
              (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, gradient (fun x ↦ witnessG x 0) z⟫_ℝ)
              (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2)) := by
            have hconst : (fun z : EuclideanSpace ℝ (Fin 2) ↦
                ⟪u, gradient (fun x ↦ witnessG x 0) z⟫_ℝ) = fun _ ↦ ⟪u, -(e2 0)⟫_ℝ := by
              ext z; simp [gradient_witnessG0_eq]
            rw [hconst]
            exact (hasStrictFDerivAt_const ⟪u, -(e2 0)⟫_ℝ
              (0 : EuclideanSpace ℝ (Fin 2))).congr_fderiv
              (ContinuousLinearMap.ext fun _ ↦ by simp)
          have hsub_eq : VariationalAnalysis.innerSecondOrderSubdiff
              (fun y ↦ (witnessG y 0 : EReal)) 0 (gradient (fun x ↦ witnessG x 0) 0) u =
              {0} := by
            rw [VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
              (hg 0).1.contDiffAt ((hg 0).2 0) u,
              VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt
                hstrict]
          rw [hsub_eq, Set.mem_singleton_iff] at hζ
          simp [hζ]
        nlinarith [sq_pos_of_pos hu1_pos]
      · rw [hdir_act, Finset.mem_singleton] at hi
        fin_cases i
        · exact (hi rfl).elim
        · simp
      · rintro w ⟨⟨hgw, horth⟩, hw_ne⟩
        have hw0_ge : 0 ≤ w 0 := by
          have h0 : (0 : Fin 2) ∈ dirActiveIndices witnessG 0 u := by simp [hdir_act]
          simpa [hgradG0, inner_neg_left, inner_e2_left] using hgw 0 h0
        have hw1 : w 1 = 0 := by
          rw [mem_orthogonalComplement_iff, hu_eq, inner_smul_left, inner_e2_left] at horth
          simp only [conj_trivial, mul_eq_zero] at horth
          exact horth.resolve_left hu1_pos.ne'
        have hw0_pos : 0 < w 0 := by
          refine lt_of_le_of_ne hw0_ge fun h00 ↦ hw_ne ?_
          exact eq_of_fin2_coords (by simp [← h00]) (by simp [hw1])
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          hgradF0, hgradF1, inner_e2_left, inner_neg_left]
        linarith
  have heff : IsLocalEfficient witnessF witnessG 0 :=
    isLocalEfficient_of_strongSecondOrderKKT hf hg (xBar := 0) h0_feas hfirst
      (fun u hu ↦ ⟨![2, 1], ![1, 0], (hkkt u hu).2⟩)
  exact ⟨hf, hg, hnot_c2, h0_feas, hacq, hasocq_all, hfirst, hkkt, heff⟩

/-- **Compiling counterexample for Theorem 3.9 (`main.tex:559-573`) in `arXiv:2503.00927v1`**:
on $\mathbb{R}$ ($n = 1, m = 1, p = 1$) with $f_0(x) = -x_0$ and $g_0(x) = -x_0$ at $\bar{x} = 0$:
1. $f_0$ and $g_0$ are smooth (hence $C^{1,1}$), $\bar{x} = 0 \in X$, and `(ACQ)` holds at $0$.
2. $\mathcal{C}(0) = \{0\}$, so $\mathcal{C}(0) \setminus \{0\} = \emptyset$ and the strong
   second-order KKT hypothesis over $u \in \mathcal{C}(0) \setminus \{0\}$ holds vacuously.
3. Yet $\bar{x} = 0$ is **not** a local efficient solution (nor even locally weakly efficient),
   because $x = \delta / 2 > 0$ is feasible ($g_0(x) = -\delta / 2 \le 0$) with $f_0(x) =
   -\delta / 2 < 0 = f_0(0)$ for every $\delta > 0$.

This demonstrates why `isLocalEfficient_of_strongSecondOrderKKT` requires the explicit first-order
no-descent hypothesis (equivalently first-order KKT stationarity under `(ACQ)`). -/
theorem counterexample_theorem_3_9_without_firstOrder :
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -x 0
    let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -x 0
    let xBar : EuclideanSpace ℝ (Fin 1) := 0
    (∀ l : Fin 1, IsC11 (fun x ↦ f x l)) ∧
    (∀ i : Fin 1, IsC11 (fun x ↦ g x i)) ∧
    xBar ∈ feasibleSet g ∧
    SatisfiesACQ g xBar ∧
    (∀ u ∈ criticalDirections f g xBar \ {0},
      ∃ lam μ, IsStrongSecondOrderKKT f g xBar u lam μ) ∧
    ¬ IsLocalEfficient f g xBar := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -x 0
  let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -x 0
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (fun z ↦ -z 0) x = -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  have hc11 : IsC11 (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.differentiableAt,
        ?_⟩
      have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0) =
          fun _ ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
        funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.fderiv
      rw [hfd]
      exact continuous_const
    · rw [show gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0) =
          fun _ ↦ -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) from funext hgrad]
      exact (LipschitzWith.const _).locallyLipschitz
  have hxBar : xBar ∈ feasibleSet g := fun _ ↦ by simp [g, xBar]
  have hacq : SatisfiesACQ g xBar := by
    rw [← satisfiesASOCQ_zero_iff_satisfiesACQ (fun _ ↦ hc11) xBar]
    refine satisfiesASOCQ_of_exists_strict_secondOrder_dir (fun _ ↦ hc11) hxBar
      ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), fun i _ ↦ ?_⟩
    rw [maxSecondOrderInner_zero hc11 xBar, add_zero]
    change ⟪gradient (fun z ↦ -z 0) 0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ < 0
    rw [hgrad 0, inner_neg_left, EuclideanSpace.inner_single_left]
    simp
  have hcrit_empty : criticalDirections f g xBar \ {0} = ∅ := by
    ext u
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    rintro ⟨_, ⟨l, hl⟩, _⟩
    change ⟪gradient (fun z ↦ -z 0) 0, u⟫_ℝ = 0 at hl
    rw [hgrad 0, inner_neg_left, EuclideanSpace.inner_single_left] at hl
    simp only [conj_trivial, one_mul, neg_eq_zero] at hl
    ext j
    fin_cases j
    simpa [xBar] using hl
  have hnot_eff : ¬ IsLocalEfficient f g xBar := by
    rintro ⟨_, U, hU, hmin⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    let x : EuclideanSpace ℝ (Fin 1) := (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hx_ball : x ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
        show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hx0_val : x 0 = δ / 2 := by simp [x, EuclideanSpace.single]
    have hx_feas : x ∈ feasibleSet g := fun _ ↦ by
      simp only [g, hx0_val, Left.neg_nonpos_iff]
      exact (half_pos hδ).le
    have hx_lt : VecLtNe (f x) (f xBar) := by
      refine ⟨fun _ ↦ ?_, fun heq ↦ ?_⟩
      · simp [f, xBar, hx0_val, (half_pos hδ).le]
      · have h0 := congrFun heq 0
        simp [f, xBar, hx0_val] at h0
        linarith
    exact hmin ⟨x, ⟨hx_ball, hx_feas⟩, hx_lt⟩
  exact ⟨fun _ ↦ hc11, fun _ ↦ hc11, hxBar, hacq,
    fun u hu ↦ by rw [hcrit_empty] at hu; exact False.elim hu, hnot_eff⟩

/-- **Sharpness witness for Theorem 3.7 vs. first-order KKT**: on $\mathbb{R}$ ($n = 1, m = 1,
p = 1$) with $f_0(x) = -x_0^2$ and $g_0(x) = -1$ at $\bar{x} = 0$, first-order KKT multipliers
$(\lambda, \mu) = (1, 0)$ exist and `(ACQ)` holds, yet $\bar{u} = 1 \in \mathcal{C}(0) \setminus
\{0\}$ has $\max_{\xi \in \partial^2 f_0(0)(\bar{u})} \langle \xi, \bar{u} \rangle = -2 < 0$,
so Theorem 3.7 rules out local weak efficiency. -/
theorem firstOrderKKT_insufficient_without_secondOrder :
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -(x 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun _ _ ↦ -1
    let xBar : EuclideanSpace ℝ (Fin 1) := 0
    (∀ l : Fin 1, IsC11 (fun x ↦ f x l)) ∧
    (∀ i : Fin 1, IsC11 (fun x ↦ g x i)) ∧
    xBar ∈ feasibleSet g ∧
    (0 < (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
      ∑ l : Fin 1, (1 : ℝ) • gradient (fun x ↦ f x l) xBar +
        ∑ i : Fin 1, (0 : ℝ) • gradient (fun x ↦ g x i) xBar = 0) ∧
    ¬ IsLocalWeakEfficient f g xBar := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ -(x 0) ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun _ _ ↦ -1
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  have hasGrad_f : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z ↦ -(z 0) ^ 2)
        ((-2 * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      refine ((hasDerivAt_pow 2 (x 0)).hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
      ring
    refine h1.neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  have hgrad_f : ∀ x, gradient (fun z ↦ -(z 0) ^ 2) x =
      (-2 * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    fun x ↦ (hasGrad_f x).gradient
  have hc11_f : IsC11 (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0) ^ 2) := by
    refine ⟨?_, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun x ↦ (hasGrad_f x).hasFDerivAt.differentiableAt, ?_⟩
      have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0) ^ 2) =
          fun x ↦ innerSL ℝ ((-2 * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        funext fun x ↦ (hasGrad_f x).hasFDerivAt.fderiv
      rw [hfd]
      exact (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _).continuous.comp
        (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).smul
          continuous_const)
    · rw [show gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0) ^ 2) =
          fun x ↦ (-2 * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from funext hgrad_f]
      refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
        show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, NNReal.coe_ofNat]
      have heq : |-2 * x 0 - -2 * y 0| = 2 * |x 0 - y 0| := by
        rw [show -2 * x 0 - -2 * y 0 = -2 * (x 0 - y 0) by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num)]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
      linarith
  have hc11_g : IsC11 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) := by
    refine ⟨contDiff_const, ?_⟩
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) = fun _ ↦ 0 := by
      ext x; simp
    rw [hg0]
    exact (LipschitzWith.const 0).locallyLipschitz
  have hxBar : xBar ∈ feasibleSet g := fun _ ↦ by norm_num [g]
  have hstat : ∑ l : Fin 1, (1 : ℝ) • gradient (fun x ↦ f x l) xBar +
      ∑ i : Fin 1, (0 : ℝ) • gradient (fun x ↦ g x i) xBar = 0 := by
    simp [f, hgrad_f, xBar]
  have hnot_weak : ¬ IsLocalWeakEfficient f g xBar := by
    rintro ⟨_, U, hU, hmin⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    let x : EuclideanSpace ℝ (Fin 1) := (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hx_ball : x ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
        show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hx0_val : x 0 = δ / 2 := by simp [x, EuclideanSpace.single]
    have hx_feas : x ∈ feasibleSet g := fun _ ↦ by norm_num [g]
    have hx_slt : VecStrictLt (f x) (f xBar) := fun l ↦ by
      have h0 : f xBar l = 0 := by simp [f, xBar]
      have h1 : f x l = -(δ / 2) ^ 2 := by simp [f, hx0_val]
      rw [h0, h1]
      nlinarith [half_pos hδ]
    exact hmin ⟨x, ⟨hx_ball, hx_feas⟩, hx_slt⟩
  exact ⟨fun _ ↦ hc11_f, fun _ ↦ hc11_g, hxBar, ⟨zero_lt_one, le_refl 0, hstat⟩, hnot_weak⟩

end

end Papers.arxiv_2503_00927
