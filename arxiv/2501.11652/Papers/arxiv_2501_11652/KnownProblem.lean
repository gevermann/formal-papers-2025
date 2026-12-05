module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2501_11652.Comparison
public import Papers.arxiv_2501_11652.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Verification on the First-Order Periodic Piecewise-Constant Problem (Section 4.3)

Formalizes Section 4.3 of `arXiv:2501.11652v2`: Problems `\label{comprobar}` and
`\label{comprobar2}`, Green's functions `G_m` and `H_{m, M}`, existence/uniqueness for `T ∈ (0,
1]`, Proposition 4.6,
Remark 4.7, Proposition 4.8, Lemma 4.9, `qSimple`
and fixed-point `T̄_m^0` analysis, constant-sign characterizations, and Lemma 4.3. Also
instantiates `IsGreenKernelFor`, `IsGreenFunctionOn`, and the
`IsIntervalNonlocalBVPSol` bridge on `simpleGreen` and `simplePieceGreen`.

## Formalization Notes and scope notes

- Remark 4.7 (L911–913) claims Proposition 4.6 holds for all `T > 0`,
  whereas for `T > 1` `\eqref{ehm}` violates Proposition 4.6(3) when `[t] ≠ 0`
  (`simplePieceGreen_remark911_discrepancy`).
- Proposition 4.8 (`\label{simetriafacil}`, L919) prints `\hat{J} × \hat{J}` instead of
  `I × I`; the proof (L946) uses `I = [0, T]`, and `simplePieceGreen_symm` holds for all
  `0 < T`, `t ≠ s`.
- At `M = m / (exp (-m * T) - 1)` (or `-1 / T` for `m = 0`), `simplePieceGreen` is negative
  pointwise on `I × I` while `simplePieceGreenLower T m M 0 0 = 0`; `simplePieceGreen_neg_iff` and
  `simplePieceGreen_bdd_neg_iff` capture negativity on both closed triangles / off the diagonal.
  `qSimple T m M s := simplePieceGreenUpper T m M s s` models `q(s) = H_{m, M}(s⁻, s)`.
  Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

/-! ### Auxiliary problem `\label{comprobar2}` and Green's function `G_m` -/

/-- Solution of the first-order periodic ODE `v'(t) + m v(t) = σ(t)` a.e. on `[0, T]`,
`v(0) = v(T)`, `v ∈ AC([0, T])`. -/
@[expose] def IsSimpleSolution (T m : ℝ) (σ v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (σ t - m * v t) t) ∧ v 0 = v T

/-- Definitional unfolding of `IsSimpleSolution`. -/
theorem isSimpleSolution_def (T m : ℝ) (σ v : ℝ → ℝ) : IsSimpleSolution T m σ v ↔
    AbsolutelyContinuousOnInterval v 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (σ t - m * v t) t) ∧ v 0 = v T := Iff.rfl

/-- Lower branch (`s < t`) of the periodic first-order Green's function `G_m`. -/
@[expose] noncomputable def simpleGreenLower (T m t s : ℝ) : ℝ :=
  Real.exp (m * (s - t + T)) / (Real.exp (m * T) - 1)

/-- Upper branch (`t ≤ s`) of the periodic first-order Green's function `G_m`. -/
@[expose] noncomputable def simpleGreenUpper (T m t s : ℝ) : ℝ :=
  Real.exp (m * (s - t)) / (Real.exp (m * T) - 1)

/-- Periodic Green's function `G_m(t, s)` for `v'(t) + m v(t) = σ(t)` on `[0, T]`. -/
@[expose] noncomputable def simpleGreen (T m t s : ℝ) : ℝ :=
  if s < t then simpleGreenLower T m t s else simpleGreenUpper T m t s

/-- Definitional unfolding of `simpleGreenLower`. -/
theorem simpleGreenLower_def (T m t s : ℝ) :
    simpleGreenLower T m t s = Real.exp (m * (s - t + T)) / (Real.exp (m * T) - 1) := rfl

/-- Definitional unfolding of `simpleGreenUpper`. -/
theorem simpleGreenUpper_def (T m t s : ℝ) :
    simpleGreenUpper T m t s = Real.exp (m * (s - t)) / (Real.exp (m * T) - 1) := rfl

/-- Definitional unfolding of `simpleGreen`. -/
theorem simpleGreen_def (T m t s : ℝ) : simpleGreen T m t s =
    if s < t then simpleGreenLower T m t s else simpleGreenUpper T m t s := rfl

/-- Single-fraction `if` expression for `simpleGreen`. -/
theorem simpleGreen_eq_ite (T m t s : ℝ) : simpleGreen T m t s =
    (if s < t then Real.exp (m * (s - t + T)) else Real.exp (m * (s - t))) /
      (Real.exp (m * T) - 1) := by
  rw [simpleGreen_def]; split_ifs <;> simp [simpleGreenLower_def, simpleGreenUpper_def]

@[simp] theorem simpleGreen_of_lt {T m t s : ℝ} (hst : s < t) :
    simpleGreen T m t s = simpleGreenLower T m t s := ite_eq_left_iff.mpr fun h ↦ absurd hst h

@[simp] theorem simpleGreen_of_le {T m t s : ℝ} (hts : t ≤ s) :
    simpleGreen T m t s = simpleGreenUpper T m t s :=
  ite_eq_right_iff.mpr fun h ↦ absurd hts (not_le.mpr h)

private lemma ae_ne (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]

private lemma integrableOn_const_Icc {T : ℝ} (c : ℝ) : IntegrableOn (fun _ : ℝ ↦ c) (Icc 0 T) :=
  integrableOn_const (C := c) measure_Icc_lt_top.ne

private lemma exp_sub_one_ne_zero {T m : ℝ} (hT : 0 < T) (hm : m ≠ 0) : Real.exp (m * T) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ mul_ne_zero hm hT.ne' (Real.exp_injective (h.trans Real.exp_zero.symm))

private lemma exp_diff_div_pos {T m a b : ℝ} (hT : 0 < T) (hm : m ≠ 0) (hab : a < b) :
    0 < (Real.exp (m * b) - Real.exp (m * a)) / (Real.exp (m * T) - 1) := by
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hm0 hT)))
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hm0 hT)))

/-- Strict positivity of `m * simpleGreen T m t s` for `0 < T`, `m ≠ 0`, and all `t, s : ℝ`. -/
theorem simpleGreen_mul_pos {T m : ℝ} (hT : 0 < T) (hm : m ≠ 0) (t s : ℝ) :
    0 < m * simpleGreen T m t s := by
  have hdiv : 0 < m / (Real.exp (m * T) - 1) := by
    rcases lt_or_gt_of_ne hm with hm0 | hm0
    · exact div_pos_of_neg_of_neg hm0 (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    · exact div_pos hm0 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hm0 hT)))
  rw [show m * simpleGreen T m t s = (m / (Real.exp (m * T) - 1)) * (if s < t then
      Real.exp (m * (s - t + T)) else Real.exp (m * (s - t))) by rw [simpleGreen_eq_ite]; ring]
  exact mul_pos hdiv (by split_ifs <;> exact Real.exp_pos _)

private lemma cont_simpleGreenLower (T m t : ℝ) : Continuous (simpleGreenLower T m t) := by
  change Continuous fun s ↦ Real.exp (m * (s - t + T)) / (Real.exp (m * T) - 1); fun_prop

private lemma cont_simpleGreenUpper (T m t : ℝ) : Continuous (simpleGreenUpper T m t) := by
  change Continuous fun s ↦ Real.exp (m * (s - t)) / (Real.exp (m * T) - 1); fun_prop

private lemma intervalIntegrable_sub_Icc {T t : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable f volume 0 t ∧ IntervalIntegrable f volume t T :=
  ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht)),
    hf.mono_set (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ ht) right_mem_uIcc)⟩

private lemma intervalIntegrable_ite_mul {T t : ℝ} (hT : 0 < T) {σ g₁ g₂ : ℝ → ℝ}
    (hσ : IntegrableOn σ (Icc 0 T)) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IntervalIntegrable (fun s ↦ (if s < t then g₁ s else g₂ s) * σ s) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂.continuousOn
  refine (hσ.norm.mul_const (max (max B₁ B₂) 0)).mono' ((Measurable.piecewise
    isOpen_Iio.measurableSet hg₁.measurable hg₂.measurable).aestronglyMeasurable.mul
    hσ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split_ifs
  · exact (hB₁ s hs).trans ((le_max_left B₁ B₂).trans (le_max_left _ 0))
  · exact (hB₂ s hs).trans ((le_max_right B₁ B₂).trans (le_max_left _ 0))

private lemma intervalIntegral_split_piece {T t : ℝ} (hT : 0 < T) {σ g₁ g₂ : ℝ → ℝ}
    (hσ : IntegrableOn σ (Icc 0 T)) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (ht : t ∈ Icc 0 T) : ∫ s in (0)..T, (if s < t then g₁ s else g₂ s) * σ s =
      (∫ s in (0)..t, g₁ s * σ s) + (∫ s in t..T, g₂ s * σ s) := by
  obtain ⟨h1, h2⟩ := intervalIntegrable_sub_Icc hT ht (intervalIntegrable_ite_mul hT hσ hg₁ hg₂)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; congr 1
  · refine intervalIntegral.integral_congr_ae ?_; filter_upwards [ae_ne t] with s hne hs
    rw [uIoc_of_le ht.1] at hs; simp only [lt_of_le_of_ne hs.2 hne, ↓reduceIte]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs; simp only [not_lt.mpr hs.1.le, ↓reduceIte]

private lemma simpleGreen_integral_decomp {T m : ℝ} {σ : ℝ → ℝ} (hT : 0 < T) (hm : m ≠ 0)
    (hσ : IntegrableOn σ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hexp_i : IntervalIntegrable (fun s ↦ Real.exp (m * s) * σ s) volume 0 T) :
    (∫ s in (0)..T, simpleGreen T m t s * σ s) = Real.exp (-m * t) * ((∫ s in (0)..t,
      Real.exp (m * s) * σ s) + (∫ s in (0)..T, Real.exp (m * s) * σ s) /
      (Real.exp (m * T) - 1)) := by
  obtain ⟨h1, h2⟩ := intervalIntegrable_sub_Icc hT ht hexp_i
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [show (fun s ↦ simpleGreen T m t s * σ s) = fun s ↦ (if s < t then
        simpleGreenLower T m t s else simpleGreenUpper T m t s) * σ s from rfl,
    intervalIntegral_split_piece hT hσ (cont_simpleGreenLower T m t)
      (cont_simpleGreenUpper T m t) ht,
    show (fun s ↦ simpleGreenLower T m t s * σ s) = fun s ↦ (Real.exp (m * (T - t)) /
        (Real.exp (m * T) - 1)) * (Real.exp (m * s) * σ s) by
      ext s; rw [simpleGreenLower_def, show m * (s - t + T) = m * (T - t) + m * s by ring,
        Real.exp_add]; ring,
    show (fun s ↦ simpleGreenUpper T m t s * σ s) = fun s ↦ (Real.exp (-m * t) /
        (Real.exp (m * T) - 1)) * (Real.exp (m * s) * σ s) by
      ext s; rw [simpleGreenUpper_def, show m * (s - t) = -m * t + m * s by ring,
        Real.exp_add]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show ∫ s in t..T, Real.exp (m * s) * σ s = (∫ s in (0)..T, Real.exp (m * s) * σ s) -
      (∫ s in (0)..t, Real.exp (m * s) * σ s) by linarith,
    show Real.exp (m * (T - t)) = Real.exp (-m * t) * Real.exp (m * T) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [exp_sub_one_ne_zero hT hm]; ring

/-- Existence and uniqueness for the first-order periodic problem (`0 < T`, `m ≠ 0`,
`σ ∈ L¹([0, T])`). -/
theorem existsUnique_isSimpleSolution {T m : ℝ} {σ : ℝ → ℝ} (hT : 0 < T) (hm : m ≠ 0)
    (hσ : IntegrableOn σ (Icc 0 T)) :
    ∃ v : ℝ → ℝ, IsSimpleSolution T m σ v ∧
      (∀ t ∈ Icc 0 T, v t = ∫ s in (0)..T, simpleGreen T m t s * σ s) ∧
      ∀ w : ℝ → ℝ, IsSimpleSolution T m σ w → EqOn w v (Icc 0 T) := by
  have hden := exp_sub_one_ne_zero hT hm
  have hexp_c : Continuous (fun s ↦ Real.exp (m * s)) := by fun_prop
  have hexp_i : IntervalIntegrable (fun s ↦ Real.exp (m * s) * σ s) volume 0 T := by
    simpa only [ite_self] using intervalIntegrable_ite_mul (t := 0) hT hσ hexp_c hexp_c
  let W : ℝ → ℝ := fun t ↦ Real.exp (-m * t) * ((∫ s in (0)..t, Real.exp (m * s) * σ s) +
    (∫ s in (0)..T, Real.exp (m * s) * σ s) / (Real.exp (m * T) - 1))
  let v : ℝ → ℝ := fun t ↦ ∫ s in (0)..T, simpleGreen T m t s * σ s
  have hv_eq : ∀ t ∈ Icc 0 T, v t = W t := fun t ht ↦ simpleGreen_integral_decomp hT hm hσ ht hexp_i
  have hW_ac : AbsolutelyContinuousOnInterval W 0 T :=
    ((show ContDiff ℝ 1 fun t ↦ Real.exp (-m * t) by fun_prop).contDiffOn
      |>.absolutelyContinuousOnInterval).mul
      ((hexp_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).add
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hv_sol : IsSimpleSolution T m σ v := by
    refine ⟨hW_ac.congr fun t ht ↦ (hv_eq t (uIcc_of_le hT.le ▸ ht)).symm, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hexp_i.ae_hasDerivAt_integral, ae_ne 0, ae_ne T] with t hdJ ht0 htT ht
      have dW : HasDerivAt W (σ t - m * W t) t := by
        refine ((((hasDerivAt_id t).const_mul (-m)).exp.mul
          ((hdJ (uIcc_of_le hT.le ▸ ht) 0 left_mem_uIcc).add_const _))).congr_deriv ?_
        have h1 : Real.exp (-m * t) * Real.exp (m * t) = 1 := by
          rw [← Real.exp_add, show -m * t + m * t = 0 by ring, Real.exp_zero]
        dsimp only [W]; simp only [id_eq, mul_one]; linear_combination (σ t) * h1
      exact ((dW.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds (ht.1.lt_of_ne' ht0)
        (ht.2.lt_of_ne htT)) fun _ hx ↦ hv_eq _ (Ioo_subset_Icc_self hx))).congr_deriv
        (by rw [hv_eq t ht]))
    · rw [hv_eq 0 (left_mem_Icc.mpr hT.le), hv_eq T (right_mem_Icc.mpr hT.le)]
      dsimp only [W]; rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul,
        zero_add, show -m * T = -(m * T) by ring, Real.exp_neg]
      field_simp [Real.exp_ne_zero (m * T), hden]; ring
  refine ⟨v, hv_sol, fun _ _ ↦ rfl, fun w hw t ht ↦ ?_⟩
  let Φ : ℝ → ℝ := fun x ↦ Real.exp (m * x) * (w x - v x)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T := (show ContDiff ℝ 1 fun x ↦
    Real.exp (m * x) by fun_prop).contDiffOn.absolutelyContinuousOnInterval.mul (hw.1.sub hv_sol.1)
  obtain ⟨c, hc⟩ := hΦ_ac.const_of_ae_hasDerivAt_zero (by
    rw [uIcc_of_le hT.le, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw.2.1, hv_sol.2.1] with x hdw hdv
    exact (((hasDerivAt_id x).const_mul m).exp.mul (hdw.sub hdv)).congr_deriv
      (by simp only [id_eq, mul_one, Pi.sub_apply]; ring))
  have hc0 : c = 0 := (mul_eq_zero.mp (by
    have h0 := hc 0 left_mem_uIcc; have hT' := hc T right_mem_uIcc
    simp only [Φ, mul_zero, Real.exp_zero, one_mul] at h0; rw [hw.2.2, hv_sol.2.2] at h0
    dsimp only [Φ] at hT'; rw [h0] at hT'; linarith)).resolve_left hden
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by
    rw [hc t (uIcc_of_le hT.le ▸ ht), hc0] : Φ t = 0)).resolve_left (Real.exp_ne_zero _))

/-- Equivalence between `IsSimpleSolution T m σ v` and the general `n = 1` two-point periodic
linear boundary value problem predicate `IsLinearBVPSolution` on `[0, T]`. -/
theorem isSimpleSolution_iff_isLinearBVPSolution {T m : ℝ} (hT : 0 < T) {σ v : ℝ → ℝ} :
    IsSimpleSolution T m σ v ↔
      IsLinearBVPSolution 1 (fun _ ↦ fun _ ↦ m) (fun _ _ ↦ 1) (fun _ _ ↦ -1) 0 T σ 0 v := by
  constructor
  · rintro ⟨hac, hode, hper⟩
    refine ⟨(inSobolevW1_one_iff hT.le).mpr hac, ?_, fun _ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero]
      linarith
  · rintro ⟨hw1, hode, hbc⟩
    have hac := (inSobolevW1_one_iff hT.le).mp hw1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le hT.le] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff, ae_ne 0, ae_ne T]
        with t ht hd ht0 htT ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht0,
        ht_mem.2.lt_of_ne htT⟩)).hasDerivAt
      have ht1 := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, hd1.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT t ht_mem)] at ht1
      exact hd1.congr_deriv (by linarith)
    · have hbc0 := hbc 0
      rw [twoPointBC_def, Fin.sum_univ_one] at hbc0
      simp only [Fin.isValue, Fin.val_zero, Pi.zero_apply, iteratedDerivWithin_zero] at hbc0
      linarith

/-- The periodic first-order kernel `simpleGreen T m` satisfies both `IsGreenKernelFor` and
`IsGreenFunctionOn` on `[0, T]` (`n = 1`, `v'(t) + m v(t) = σ(t)`, `v(0) - v(T) = 0`). -/
theorem isGreenKernelFor_and_isGreenFunctionOn_simpleGreen {T m : ℝ} (hT : 0 < T) (hm : m ≠ 0) :
    IsGreenKernelFor 1 (fun _ ↦ fun _ ↦ m) (fun _ _ ↦ 1) (fun _ _ ↦ -1) 0 T (simpleGreen T m) ∧
    IsGreenFunctionOn 1 (fun _ ↦ fun _ ↦ m) (fun _ _ ↦ 1) (fun _ _ ↦ -1) 0 T (simpleGreen T m) := by
  have hker : IsGreenKernelFor 1 (fun _ ↦ fun _ ↦ m) (fun _ _ ↦ 1) (fun _ _ ↦ -1)
      0 T (simpleGreen T m) := fun σ hσ ↦ by
    obtain ⟨v, hv_sol, hv_int, hv_uniq⟩ := existsUnique_isSimpleSolution hT hm hσ
    have hsol' : IsSimpleSolution T m σ (fun t ↦ ∫ s in (0)..T, simpleGreen T m t s * σ s) := by
      have hac : AbsolutelyContinuousOnInterval
          (fun t ↦ ∫ s in (0)..T, simpleGreen T m t s * σ s) 0 T :=
        hv_sol.1.congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact hv_int t ht
      refine ⟨hac, ?_, by dsimp only; rw [← hv_int 0 (left_mem_Icc.mpr hT.le),
        ← hv_int T (right_mem_Icc.mpr hT.le), hv_sol.2.2]⟩
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv_sol.2.1, ae_ne 0, ae_ne T]
        with t hdv ht0 htT ht
      have hd1 := (hdv ht).congr_of_eventuallyEq (Eventually.mono
        (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT))
        fun _ hx ↦ (hv_int _ (Ioo_subset_Icc_self hx)).symm)
      exact hd1.congr_deriv (by rw [← hv_int t ht])
    exact ⟨(isSimpleSolution_iff_isLinearBVPSolution hT).mp hsol', fun w hw t ht ↦
      (hv_uniq w ((isSimpleSolution_iff_isLinearBVPSolution hT).mpr hw) ht).trans (hv_int t ht)⟩
  refine ⟨hker, le_rfl, fun h2 ↦ absurd h2 (by decide), ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · have hL : ContDiff ℝ 1 (Function.uncurry (simpleGreenLower T m)) := by
      rw [show Function.uncurry (simpleGreenLower T m) =
        fun p : ℝ × ℝ ↦ Real.exp (m * (p.2 - p.1 + T)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    have hU : ContDiff ℝ 1 (Function.uncurry (simpleGreenUpper T m)) := by
      rw [show Function.uncurry (simpleGreenUpper T m) =
        fun p : ℝ × ℝ ↦ Real.exp (m * (p.2 - p.1)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    rintro ⟨t, s⟩ ⟨_, hne⟩
    rcases lt_or_gt_of_ne hne with hts | hst
    · refine (hU.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hts] with q hq
      exact simpleGreen_of_le hq.le
    · refine (hL.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hst] with q hq
      exact simpleGreen_of_lt hq
  · have hder : ∀ t ∈ Icc 0 T \ {s}, HasDerivWithinAt (fun τ ↦ simpleGreen T m τ s)
        (-m * simpleGreen T m t s) (Icc 0 T \ {s}) t := fun t ht ↦ by
      rcases lt_or_gt_of_ne ht.2 with hts | hst
      · have hd1 : HasDerivAt (fun τ ↦ simpleGreenUpper T m τ s)
            (-m * simpleGreenUpper T m t s) t := by
          have ha : HasDerivAt (fun τ ↦ m * (s - τ)) (-m) t := by
            simpa using ((hasDerivAt_id t).const_sub s).const_mul m
          exact (((Real.hasDerivAt_exp _).comp t ha).div_const _).congr_deriv
            (by simp only [simpleGreenUpper_def]; ring)
        rw [simpleGreen_of_le hts.le]
        exact hd1.hasDerivWithinAt.congr_of_eventuallyEq (mem_nhdsWithin.mpr
          ⟨Iio s, isOpen_Iio, hts, fun τ hτ ↦ simpleGreen_of_le hτ.1.le⟩)
          (simpleGreen_of_le hts.le)
      · have hd1 : HasDerivAt (fun τ ↦ simpleGreenLower T m τ s)
            (-m * simpleGreenLower T m t s) t := by
          have ha : HasDerivAt (fun τ ↦ m * (s - τ + T)) (-m) t := by
            simpa using (((hasDerivAt_id t).const_sub s).add_const T).const_mul m
          exact (((Real.hasDerivAt_exp _).comp t ha).div_const _).congr_deriv
            (by simp only [simpleGreenLower_def]; ring)
        rw [simpleGreen_of_lt hst]
        exact hd1.hasDerivWithinAt.congr_of_eventuallyEq (mem_nhdsWithin.mpr
          ⟨Ioi s, isOpen_Ioi, hst, fun τ hτ ↦ simpleGreen_of_lt hτ.1⟩)
          (simpleGreen_of_lt hst)
    have hud : ∀ t ∈ Icc 0 T \ {s}, UniqueDiffWithinAt ℝ (Icc 0 T \ {s}) t := fun t ht ↦
      (uniqueDiffOn_Icc hT t ht.1).mono_nhds (by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ht.2))) fun z hz ↦ ⟨hz.1, hz.2⟩)
    refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_⟩
    · rw [Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, (hder t ht).derivWithin (hud t ht)]
      ring
    · rw [Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero, one_mul, neg_one_mul]
      rw [simpleGreen_of_le hs.1.le, simpleGreen_of_lt hs.2,
        simpleGreenUpper_def, simpleGreenLower_def, sub_zero, show s - T + T = s by ring]
      ring
  · have hc_U1 : Continuous (fun τ ↦ simpleGreenUpper T m τ t) := by
      rw [show (fun τ ↦ simpleGreenUpper T m τ t) =
        fun τ ↦ Real.exp (m * (t - τ)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    have hc_L1 : Continuous (fun τ ↦ simpleGreenLower T m τ t) := by
      rw [show (fun τ ↦ simpleGreenLower T m τ t) =
        fun τ ↦ Real.exp (m * (t - τ + T)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    have hc_U2 : Continuous (fun s ↦ simpleGreenUpper T m t s) := by
      rw [show (fun s ↦ simpleGreenUpper T m t s) =
        fun s ↦ Real.exp (m * (s - t)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    have hc_L2 : Continuous (fun s ↦ simpleGreenLower T m t s) := by
      rw [show (fun s ↦ simpleGreenLower T m t s) =
        fun s ↦ Real.exp (m * (s - t + T)) / (Real.exp (m * T) - 1) from rfl]
      fun_prop
    let lv : ℝ := Real.exp (m * T) / (Real.exp (m * T) - 1)
    let uv : ℝ := 1 / (Real.exp (m * T) - 1)
    have hdiff : lv - uv = 1 := by
      dsimp only [lv, uv]; field_simp [exp_sub_one_ne_zero hT hm]
    refine ⟨uv, lv, ?_, ?_, ?_, ?_, hdiff⟩
    · have hc : Tendsto (fun τ ↦ simpleGreenUpper T m τ t) (𝓝[<] t) (𝓝 uv) := by
        have h0 := hc_U1.continuousAt (x := t) |>.tendsto
        simpa [simpleGreenUpper_def, uv] using h0.mono_left nhdsWithin_le_nhds
      exact hc.congr' (Eventually.mono self_mem_nhdsWithin fun τ (hτ : τ < t) ↦ by
        simp only [Nat.sub_self, iteratedDerivWithin_zero, simpleGreen_of_le hτ.le])
    · have hc : Tendsto (fun τ ↦ simpleGreenLower T m τ t) (𝓝[>] t) (𝓝 lv) := by
        have h0 := hc_L1.continuousAt (x := t) |>.tendsto
        simpa [simpleGreenLower_def, lv] using h0.mono_left nhdsWithin_le_nhds
      exact hc.congr' (Eventually.mono self_mem_nhdsWithin fun τ (hτ : t < τ) ↦ by
        simp only [Nat.sub_self, iteratedDerivWithin_zero, simpleGreen_of_lt hτ])
    · have hc : Tendsto (fun s ↦ simpleGreenUpper T m t s) (𝓝[>] t) (𝓝 uv) := by
        have h0 := hc_U2.continuousAt (x := t) |>.tendsto
        simpa [simpleGreenUpper_def, uv] using h0.mono_left nhdsWithin_le_nhds
      exact hc.congr' (Eventually.mono self_mem_nhdsWithin fun s (hs : t < s) ↦ by
        simp only [Nat.sub_self, iteratedDerivWithin_zero, simpleGreen_of_le hs.le])
    · have hc : Tendsto (fun s ↦ simpleGreenLower T m t s) (𝓝[<] t) (𝓝 lv) := by
        have h0 := hc_L2.continuousAt (x := t) |>.tendsto
        simpa [simpleGreenLower_def, lv] using h0.mono_left nhdsWithin_le_nhds
      exact hc.congr' (Eventually.mono self_mem_nhdsWithin fun s (hs : s < t) ↦ by
        simp only [Nat.sub_self, iteratedDerivWithin_zero, simpleGreen_of_lt hs])

/-- Constant-forcing integral identity: `∫ r in (0)..T, G_m(t, r) dr = 1 / m`. -/
theorem integral_simpleGreen_eq_inv {T m t : ℝ} (hT : 0 < T) (hm : m ≠ 0) (ht : t ∈ Icc 0 T) :
    ∫ r in (0)..T, simpleGreen T m t r = 1 / m := by
  have hsol : IsSimpleSolution T m (fun _ ↦ 1) (fun _ ↦ 1 / m) :=
    ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,
      Eventually.of_forall fun x ↦ by
        rw [show 1 - m * (1 / m) = 0 by field_simp [hm]; ring]; exact hasDerivAt_const x _, rfl⟩
  obtain ⟨v, _, hv_int, hv_uniq⟩ := existsUnique_isSimpleSolution hT hm (integrableOn_const_Icc 1)
  simpa only [mul_one] using ((hv_uniq _ hsol ht).trans (hv_int t ht)).symm

/-! ### Piecewise-constant problem `\label{comprobar}` and explicit kernel `H_{m, M}` -/

/-- Solution of the first-order periodic piecewise-constant BVP:
`v'(t) + m v(t) + M v([t]) = σ(t)` a.e. on `[0, T]`, `v(0) = v(T)`, `v ∈ AC([0, T])`. -/
@[expose] def IsSimplePiecewiseSolution (T m M : ℝ) (σ v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt v (σ t - m * v t - M * v (truncZero t)) t) ∧ v 0 = v T

/-- Definitional unfolding of `IsSimplePiecewiseSolution`. -/
theorem isSimplePiecewiseSolution_def (T m M : ℝ) (σ v : ℝ → ℝ) :
    IsSimplePiecewiseSolution T m M σ v ↔ AbsolutelyContinuousOnInterval v 0 T ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt v (σ t - m * v t - M * v (truncZero t)) t) ∧ v 0 = v T := Iff.rfl

/-- Equivalence between `IsSimplePiecewiseSolution` on `[0, T]` and `IsIntervalNonlocalBVPSol`
from the `[a, b]` comparison framework. -/
theorem isSimplePiecewiseSolution_iff_isIntervalNonlocalBVPSol {T m M : ℝ} (hT : 0 < T)
    {σ v : ℝ → ℝ} :
    IsSimplePiecewiseSolution T m M σ v ↔
      IsIntervalNonlocalBVPSol (fun _ ↦ m) 1 (-1) 0 T M σ v := by
  constructor
  · rintro ⟨hac, hode, hper⟩
    refine ⟨(inSobolevW1_one_iff hT.le).mpr hac, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode] with t ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero]
      rw [(ht ht_mem).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht_mem)]
      ring
    · rw [twoPointBC_def, Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero]
      linarith
  · rintro ⟨hw1, hode, hbc⟩
    have hac := (inSobolevW1_one_iff hT.le).mp hw1
    refine ⟨hac, ?_, ?_⟩
    · have hdiff := hac.ae_differentiableAt; rw [uIcc_of_le hT.le] at hdiff
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hode, hdiff, ae_ne 0, ae_ne T]
        with t ht hd ht0 htT ht_mem
      have hd1 := (hd (Ioo_subset_Icc_self ⟨ht_mem.1.lt_of_ne' ht0,
        ht_mem.2.lt_of_ne htT⟩)).hasDerivAt
      have ht1 := ht ht_mem
      rw [linearDiffOp_def, Fin.sum_univ_one] at ht1
      simp only [Fin.isValue, Fin.val_zero, Nat.sub_self, iteratedDerivWithin_one,
        iteratedDerivWithin_zero, hd1.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT t ht_mem)] at ht1
      exact hd1.congr_deriv (by linarith)
    · rw [twoPointBC_def, Fin.sum_univ_one] at hbc
      simp only [Fin.isValue, Fin.val_zero, iteratedDerivWithin_zero] at hbc
      linarith

/-- Lower branch (`s < t`) of `H_{m, M}` combining `m ≠ 0` and `m = 0`. -/
@[expose] noncomputable def simplePieceGreenLower (T m M t s : ℝ) : ℝ :=
  if m = 0 then (1 - M * t + M * T) / (M * T)
  else simpleGreenLower T m t s - (M / (m + M)) * simpleGreenUpper T m 0 s

/-- Upper branch (`t ≤ s`) of `H_{m, M}` combining `m ≠ 0` and `m = 0`. -/
@[expose] noncomputable def simplePieceGreenUpper (T m M t s : ℝ) : ℝ :=
  if m = 0 then (1 - M * t) / (M * T)
  else simpleGreenUpper T m t s - (M / (m + M)) * simpleGreenUpper T m 0 s

/-- Explicit Green's function `H_{m, M}(t, s)` for the piecewise-constant periodic problem on
`[0, T]` (`T ∈ (0, 1]`). -/
@[expose] noncomputable def simplePieceGreen (T m M t s : ℝ) : ℝ :=
  if s < t then simplePieceGreenLower T m M t s else simplePieceGreenUpper T m M t s

/-- Definitional unfolding of `simplePieceGreenLower`. -/
theorem simplePieceGreenLower_def (T m M t s : ℝ) :
    simplePieceGreenLower T m M t s = if m = 0 then (1 - M * t + M * T) / (M * T)
      else simpleGreenLower T m t s - (M / (m + M)) * simpleGreenUpper T m 0 s := rfl

/-- Definitional unfolding of `simplePieceGreenUpper`. -/
theorem simplePieceGreenUpper_def (T m M t s : ℝ) :
    simplePieceGreenUpper T m M t s = if m = 0 then (1 - M * t) / (M * T)
      else simpleGreenUpper T m t s - (M / (m + M)) * simpleGreenUpper T m 0 s := rfl

/-- Definitional unfolding of `simplePieceGreen`. -/
theorem simplePieceGreen_def (T m M t s : ℝ) : simplePieceGreen T m M t s =
    if s < t then simplePieceGreenLower T m M t s else simplePieceGreenUpper T m M t s := rfl

@[simp] theorem simplePieceGreen_of_lt {T m M t s : ℝ} (hst : s < t) :
    simplePieceGreen T m M t s = simplePieceGreenLower T m M t s :=
  ite_eq_left_iff.mpr fun h ↦ absurd hst h

@[simp] theorem simplePieceGreen_of_le {T m M t s : ℝ} (hts : t ≤ s) :
    simplePieceGreen T m M t s = simplePieceGreenUpper T m M t s :=
  ite_eq_right_iff.mpr fun h ↦ absurd hts (not_le.mpr h)

/-- For `m ≠ 0` and `0 ≤ s`, `H_{m, M}(t, s) = G_m(t, s) - M / (m + M) * G_m(0, s)`. -/
theorem simplePieceGreen_eq_simpleGreen_sub {T m M t s : ℝ} (hm : m ≠ 0) (hs : 0 ≤ s) :
    simplePieceGreen T m M t s = simpleGreen T m t s - (M / (m + M)) * simpleGreen T m 0 s := by
  rw [simpleGreen_of_le hs, simplePieceGreen_def]; split_ifs with hst
  · simp only [simplePieceGreenLower_def, hm, ↓reduceIte, simpleGreen_of_lt hst]
  · simp only [simplePieceGreenUpper_def, hm, ↓reduceIte, simpleGreen_of_le (not_lt.mp hst)]

/-- Closed-form expression for `m = 0` and `s < t`. -/
theorem simplePieceGreen_zero_of_lt {T M t s : ℝ} (hst : s < t) :
    simplePieceGreen T 0 M t s = (1 - M * t + M * T) / (M * T) := by
  simp only [simplePieceGreen_of_lt hst, simplePieceGreenLower_def, ↓reduceIte]

/-- Closed-form expression for `m = 0` and `t ≤ s`. -/
theorem simplePieceGreen_zero_of_le {T M t s : ℝ} (hts : t ≤ s) :
    simplePieceGreen T 0 M t s = (1 - M * t) / (M * T) := by
  simp only [simplePieceGreen_of_le hts, simplePieceGreenUpper_def, ↓reduceIte]

private lemma ae_truncZero_eq_zero_Icc {T : ℝ} (hT1 : T ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), truncZero t = 0 := by
  rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [ae_ne T] with t htT ht
  exact truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr
    ⟨by linarith [ht.1], (ht.2.lt_of_ne htT).trans_le hT1⟩)

private lemma truncZero_eq_zero_of_mem_Ico {T t : ℝ} (hT1 : T ≤ 1) (ht : t ∈ Ico 0 T) :
    truncZero t = 0 :=
  truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith [ht.1], ht.2.trans_le hT1⟩)

/-- Existence and uniqueness for the piecewise-constant first-order periodic BVP
(`0 < T ≤ 1`, `m + M ≠ 0`, `σ ∈ L¹([0, T])`), covering both `m ≠ 0` and `m = 0`. -/
theorem existsUnique_isSimplePiecewiseSolution {T m M : ℝ} {σ : ℝ → ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hmM : m + M ≠ 0) (hσ : IntegrableOn σ (Icc 0 T)) :
    ∃ v : ℝ → ℝ, IsSimplePiecewiseSolution T m M σ v ∧
      (∀ t ∈ Icc 0 T, v t = ∫ s in (0)..T, simplePieceGreen T m M t s * σ s) ∧
      ∀ w : ℝ → ℝ, IsSimplePiecewiseSolution T m M σ w → EqOn w v (Icc 0 T) := by
  have hae_tr := ae_truncZero_eq_zero_Icc hT1
  by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; have hMT : M * T ≠ 0 := mul_ne_zero hmM hT.ne'
    have hσ_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hσ
    let J : ℝ → ℝ := fun t ↦ ∫ s in (0)..t, σ s; let C : ℝ := ∫ s in (0)..T, σ s
    let W : ℝ → ℝ := fun t ↦ J t + ((1 - M * t) / (M * T)) * C
    let v : ℝ → ℝ := fun t ↦ ∫ s in (0)..T, simplePieceGreen T 0 M t s * σ s
    have hv_eq : ∀ t ∈ Icc 0 T, v t = W t := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := intervalIntegrable_sub_Icc hT ht hσ_i
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [v]; rw [show (fun s ↦ simplePieceGreen T 0 M t s * σ s) = fun s ↦ (if s < t then
          (1 - M * t + M * T) / (M * T) else (1 - M * t) / (M * T)) * σ s by
          ext s; simp [simplePieceGreen_def, simplePieceGreenLower_def, simplePieceGreenUpper_def],
        intervalIntegral_split_piece hT hσ continuous_const continuous_const ht,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∫ s in t..T, σ s = C - J t by dsimp only [C, J]; linarith]
      dsimp only [W, J, C]; field_simp [hMT]; ring
    have hv_sol : IsSimplePiecewiseSolution T 0 M σ v := by
      have hW_ac := (hσ_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).add
        (show ContDiff ℝ 1 fun t ↦ ((1 - M * t) / (M * T)) * C by
          fun_prop).contDiffOn.absolutelyContinuousOnInterval
      refine ⟨hW_ac.congr fun t ht ↦ (hv_eq t (uIcc_of_le hT.le ▸ ht)).symm, ?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hσ_i.ae_hasDerivAt_integral, ae_ne 0, ae_ne T,
          (ae_restrict_iff' measurableSet_Icc).mp hae_tr] with t hdJ ht0 htT htr ht
        have dL : HasDerivAt (fun x ↦ ((1 - M * x) / (M * T)) * C) (-(C / T)) t :=
          ((((hasDerivAt_id t).const_mul M).const_sub 1).div_const (M * T)).mul_const C
            |>.congr_deriv (by field_simp [hMT])
        have hv0 : v 0 = C / (M * T) := by
          rw [hv_eq 0 (left_mem_Icc.mpr hT.le)]; dsimp only [W, J]
          rw [intervalIntegral.integral_same]; ring
        refine (((hdJ (uIcc_of_le hT.le ▸ ht) 0 left_mem_uIcc).add dL).congr_of_eventuallyEq
          (Eventually.mono (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT))
            fun _ hx ↦ hv_eq _ (Ioo_subset_Icc_self hx))).congr_deriv ?_
        rw [htr ht, Int.cast_zero, hv0, zero_mul, sub_zero]; field_simp [hMT]; ring
      · rw [hv_eq 0 (left_mem_Icc.mpr hT.le), hv_eq T (right_mem_Icc.mpr hT.le)]
        dsimp only [W, J, C]; rw [intervalIntegral.integral_same, zero_add]; field_simp [hMT]; ring
    refine ⟨v, hv_sol, fun _ _ ↦ rfl, fun w hw t ht ↦ ?_⟩
    have hw_g : ∀ᵐ x ∂volume.restrict (Icc 0 T), HasDerivAt w (σ x - M * w 0) x := by
      filter_upwards [hw.2.1, hae_tr] with x hdx htrx; simpa [htrx] using hdx
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le (hσ.sub (integrableOn_const_Icc (M * w 0)))).mp ⟨hw.1, hw_g⟩
    have hsplit : ∀ r ∈ Icc 0 T, w r = w 0 + J r - M * w 0 * r := fun r hr ↦ by
      have hr_eq := heq r hr; change w r = w 0 + ∫ s in (0)..r, (σ s - M * w 0) at hr_eq
      rw [intervalIntegral.integral_sub (intervalIntegrable_sub_Icc hT hr hσ_i).1
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hr_eq
      dsimp only [J]; linarith
    have hT_eq := hsplit T (right_mem_Icc.mpr hT.le); rw [← hw.2.2] at hT_eq
    have hw0 : w 0 = C / (M * T) := eq_div_of_mul_eq hMT (by dsimp only [C, J] at hT_eq ⊢; linarith)
    rw [hsplit t ht, hw0, hv_eq t ht]; dsimp only [W]; field_simp [hMT]; ring
  · obtain ⟨u, hu_sol, hu_int, hu_uniq⟩ := existsUnique_isSimpleSolution hT hm hσ
    let v : ℝ → ℝ := fun t ↦ ∫ s in (0)..T, simplePieceGreen T m M t s * σ s
    have hG_i : ∀ r : ℝ, IntervalIntegrable (fun s ↦ simpleGreen T m r s * σ s) volume 0 T :=
      fun r ↦ intervalIntegrable_ite_mul (t := r) hT hσ
        (cont_simpleGreenLower T m r) (cont_simpleGreenUpper T m r)
    have hv_eq : ∀ t ∈ Icc 0 T, v t = u t - (M / (m + M)) * u 0 := fun t ht ↦ by
      have hcongr : ∫ s in (0)..T, simplePieceGreen T m M t s * σ s = ∫ s in (0)..T,
          (simpleGreen T m t s * σ s - (M / (m + M)) * (simpleGreen T m 0 s * σ s)) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hT.le] at hs; rw [simplePieceGreen_eq_simpleGreen_sub hm hs.1.le]; ring
      dsimp only [v]; rw [hcongr, intervalIntegral.integral_sub (hG_i t) ((hG_i 0).const_mul _),
        intervalIntegral.integral_const_mul, ← hu_int t ht, ← hu_int 0 (left_mem_Icc.mpr hT.le)]
    have hv_sol : IsSimplePiecewiseSolution T m M σ v := by
      have hW_ac := hu_sol.1.sub
        (LipschitzWith.const ((M / (m + M)) * u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      refine ⟨hW_ac.congr fun t ht ↦ (hv_eq t (uIcc_of_le hT.le ▸ ht)).symm, ?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_sol.2.1,
          (ae_restrict_iff' measurableSet_Icc).mp hae_tr, ae_ne 0, ae_ne T]
          with t hdu htr ht0 htT ht
        have hv0 : v 0 = (m / (m + M)) * u 0 := by
          rw [hv_eq 0 (left_mem_Icc.mpr hT.le)]; field_simp [hmM]; ring
        refine (((hdu ht).sub_const _).congr_of_eventuallyEq (Eventually.mono
          (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT))
          fun _ hx ↦ hv_eq _ (Ioo_subset_Icc_self hx))).congr_deriv ?_
        rw [htr ht, Int.cast_zero, hv0, hv_eq t ht]; field_simp [hmM]; ring
      · rw [hv_eq 0 (left_mem_Icc.mpr hT.le), hv_eq T (right_mem_Icc.mpr hT.le), hu_sol.2.2]
    refine ⟨v, hv_sol, fun _ _ ↦ rfl, fun w hw t ht ↦ ?_⟩
    let c₀ : ℝ := M * w 0 / m
    have hw_tilde : IsSimpleSolution T m σ (fun x ↦ w x + c₀) := by
      refine ⟨hw.1.add (LipschitzWith.const c₀).lipschitzOnWith.absolutelyContinuousOnInterval,
        ?_, by dsimp only; rw [hw.2.2]⟩
      filter_upwards [hw.2.1, hae_tr] with x hdx htrx
      refine (hdx.add_const c₀).congr_deriv ?_
      rw [htrx, Int.cast_zero]; dsimp only [c₀]; field_simp [hm]; ring
    have hu_eq : ∀ r ∈ Icc 0 T, w r + c₀ = u r := hu_uniq _ hw_tilde
    have hw0_eq := hu_eq 0 (left_mem_Icc.mpr hT.le)
    have hw0_val : w 0 = (m / (m + M)) * u 0 := by
      rw [show (m / (m + M)) * u 0 = (m * u 0) / (m + M) by ring]
      exact eq_div_of_mul_eq hmM (by dsimp only [c₀] at hw0_eq; field_simp [hm] at hw0_eq; linarith)
    have hwt := hu_eq t ht; dsimp only [c₀] at hwt; rw [hw0_val] at hwt; rw [hv_eq t ht]
    field_simp [hm, hmM] at hwt ⊢; linarith

/-! ### Proposition 4.6, Remark 4.7, Proposition 4.8, and Lemma 4.9 -/

private lemma contDiff_simplePieceGreenLower (T m M : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ simplePieceGreenLower T m M p.1 p.2) := by
  by_cases hm : m = 0 <;> simp only [simplePieceGreenLower_def, hm, ↓reduceIte,
    simpleGreenLower_def, simpleGreenUpper_def] <;> fun_prop

private lemma contDiff_simplePieceGreenUpper (T m M : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ simplePieceGreenUpper T m M p.1 p.2) := by
  by_cases hm : m = 0 <;> simp only [simplePieceGreenUpper_def, hm, ↓reduceIte,
    simpleGreenUpper_def] <;> fun_prop

/-- `C^1` regularity of `H_{m, M}` off `t = s`, covering both triangles. -/
theorem contDiffOn_simplePieceGreen_off_diag (T m M : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ simplePieceGreen T m M p.1 p.2) {p : ℝ × ℝ | p.1 ≠ p.2} := by
  intro p hp; rcases lt_or_gt_of_ne hp.symm with hst | hts
  · exact ((contDiff_simplePieceGreenLower T m M).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono ((isOpen_lt continuous_snd continuous_fst).mem_nhds hst)
        fun _ hq ↦ simplePieceGreen_of_lt hq)).contDiffWithinAt
  · exact ((contDiff_simplePieceGreenUpper T m M).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono ((isOpen_lt continuous_fst continuous_snd).mem_nhds hts)
        fun _ hq ↦ simplePieceGreen_of_le hq.le)).contDiffWithinAt

/-- Continuity of `H_{m, M}` off `t = s`. -/
theorem continuousOn_simplePieceGreen_off_diag (T m M : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ simplePieceGreen T m M p.1 p.2) {p : ℝ × ℝ | p.1 ≠ p.2} :=
  (contDiffOn_simplePieceGreen_off_diag T m M).continuousOn

/-- Partial derivative `∂_t H_{m, M}(t, s)` off `t = s`: `-1 / T` (`m = 0`) or `-m G_m(t, s)`. -/
theorem hasDerivAt_simplePieceGreen_fst {T m M t s : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0)
    (hne : t ≠ s) : HasDerivAt (fun τ ↦ simplePieceGreen T m M τ s)
      (if m = 0 then -(1 / T) else -m * simpleGreen T m t s) t := by
  by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp only [↓reduceIte]
    have hMT : M * T ≠ 0 := mul_ne_zero hmM hT.ne'
    rcases lt_or_gt_of_ne hne with hts | hst
    · exact ((((hasDerivAt_id t).const_mul M).const_sub 1).div_const (M * T)).congr_deriv
        (by simp; field_simp [hMT]) |>.congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hts) fun _ hτ ↦ simplePieceGreen_zero_of_le hτ.le)
    · exact (((((hasDerivAt_id t).const_mul M).const_sub 1).add_const (M * T)).div_const
        (M * T)).congr_deriv (by simp; field_simp [hMT]) |>.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hst) fun _ hτ ↦ simplePieceGreen_zero_of_lt hτ)
  · simp only [hm, ↓reduceIte]
    have hd (a : ℝ) : HasDerivAt (fun τ ↦ Real.exp (m * (s - τ + a)) / (Real.exp (m * T) - 1) -
        (M / (m + M)) * simpleGreenUpper T m 0 s)
        (-m * (Real.exp (m * (s - t + a)) / (Real.exp (m * T) - 1))) t :=
      (((((hasDerivAt_id t).const_sub s).add_const a |>.const_mul m).exp.div_const _).sub_const
        _).congr_deriv (by simp only [id_eq]; ring)
    rcases lt_or_gt_of_ne hne with hts | hst
    · rw [simpleGreen_of_le hts.le]
      exact ((hd 0).congr_deriv
        (by simp only [add_zero, simpleGreenUpper_def])).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hts) fun _ hτ ↦ by
          simp only [simplePieceGreen_of_le hτ.le, simplePieceGreenUpper_def, hm, ↓reduceIte,
            simpleGreenUpper_def, add_zero])
    · rw [simpleGreen_of_lt hst]
      exact ((hd T).congr_deriv (by simp only [simpleGreenLower_def])).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hst) fun _ hτ ↦ by
          simp only [simplePieceGreen_of_lt hτ, simplePieceGreenLower_def, hm, ↓reduceIte,
            simpleGreenLower_def])

/-- Strict negativity of `∂_t H_{m, M}(t, s)` off `t = s` for all `0 < T`, `m + M ≠ 0`. -/
theorem deriv_fst_simplePieceGreen_neg {T m M t s : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0)
    (hne : t ≠ s) : deriv (fun τ ↦ simplePieceGreen T m M τ s) t < 0 := by
  rw [(hasDerivAt_simplePieceGreen_fst hT hmM hne).deriv]; split_ifs with hm
  · rw [neg_lt_zero]; positivity
  · linarith [simpleGreen_mul_pos hT hm t s]

/-- Continuity of `(t, s) ↦ ∂_t H_{m, M}(t, s)` off `t = s`. -/
theorem continuousOn_deriv_fst_simplePieceGreen_off_diag {T m M : ℝ} (hT : 0 < T)
    (hmM : m + M ≠ 0) : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (fun τ ↦ simplePieceGreen T m M τ p.2) p.1) {p : ℝ × ℝ | p.1 ≠ p.2} := by
  refine ContinuousOn.congr ?_ fun p hp ↦ (hasDerivAt_simplePieceGreen_fst hT hmM hp).deriv
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte]; exact continuousOn_const
  · have hcL : Continuous fun q : ℝ × ℝ ↦ simpleGreenLower T m q.1 q.2 := by
      simp only [simpleGreenLower_def]; fun_prop
    have hcU : Continuous fun q : ℝ × ℝ ↦ simpleGreenUpper T m q.1 q.2 := by
      simp only [simpleGreenUpper_def]; fun_prop
    simp only [hm, ↓reduceIte]; intro p hp; rcases lt_or_gt_of_ne hp.symm with hst | hts
    · exact (((continuous_const (y := -m)).mul hcL).continuousAt.congr
        (Eventually.mono ((isOpen_lt continuous_snd continuous_fst).mem_nhds hst)
          fun _ hq ↦ by simp only [Pi.mul_apply, simpleGreen_of_lt hq])).continuousWithinAt
    · exact (((continuous_const (y := -m)).mul hcU).continuousAt.congr
        (Eventually.mono ((isOpen_lt continuous_fst continuous_snd).mem_nhds hts)
          fun _ hq ↦ by simp only [Pi.mul_apply, simpleGreen_of_le hq.le])).continuousWithinAt

/-- Periodicity of `H_{m, M}` in `t` for `s ∈ (0, T)`: `H_{m, M}(0, s) = H_{m, M}(T, s)`. -/
theorem simplePieceGreen_period_fst {T m M s : ℝ} (hs : s ∈ Ioo 0 T) :
    simplePieceGreen T m M 0 s = simplePieceGreen T m M T s := by
  rw [simplePieceGreen_of_le hs.1.le, simplePieceGreen_of_lt hs.2]
  by_cases hm : m = 0
  · simp only [simplePieceGreenUpper_def, simplePieceGreenLower_def, hm, ↓reduceIte]; ring_nf
  · simp only [simplePieceGreenUpper_def, simplePieceGreenLower_def, hm, ↓reduceIte,
      simpleGreenLower_def, simpleGreenUpper_def, sub_zero, show s - T + T = s by ring]

/-- Differential equation in `t` for `s ∈ (0, T)`: for `0 < T ≤ 1`, `m + M ≠ 0`,
and `t ∈ [0, T] \ {s}`, `∂_t H_{m, M}(t, s) + m H_{m, M}(t, s) + M H_{m, M}([t], s) = 0`. -/
theorem deriv_fst_simplePieceGreen_ode {T m M t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) (hs : s ∈ Ioo 0 T) (ht : t ∈ Icc 0 T \ {s}) :
    deriv (fun τ ↦ simplePieceGreen T m M τ s) t +
      m * simplePieceGreen T m M t s + M * simplePieceGreen T m M (truncZero t : ℝ) s = 0 := by
  have h0s : simplePieceGreen T m M (truncZero t : ℝ) s = simplePieceGreen T m M 0 s := by
    rcases eq_or_lt_of_le ht.1.2 with rfl | htT
    · rcases eq_or_lt_of_le hT1 with rfl | hT_lt
      · rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, truncZero_intCast, Int.cast_one,
          ← simplePieceGreen_period_fst hs]
      · rw [truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hT_lt⟩), Int.cast_zero]
    · rw [truncZero_eq_zero_of_mem_Ico hT1 ⟨ht.1.1, htT⟩, Int.cast_zero]
  rw [h0s, (hasDerivAt_simplePieceGreen_fst hT hmM ht.2).deriv]; by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp only [↓reduceIte, simplePieceGreen_zero_of_le hs.1.le]
    field_simp [mul_ne_zero hmM hT.ne']; ring
  · simp only [hm, ↓reduceIte]; rw [simplePieceGreen_eq_simpleGreen_sub hm hs.1.le,
      simplePieceGreen_eq_simpleGreen_sub hm hs.1.le]; field_simp [hmM]; ring

private lemma tendsto_piece_branch {F : ℝ → ℝ → ℝ}
    (hc : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2)) {g : ℝ → ℝ} {s : Filter ℝ} {x : ℝ}
    {p : ℝ → ℝ × ℝ} (hp : Continuous p) (hpx : p x = (x, x)) (hs : s ≤ 𝓝 x)
    (heq : ∀ᶠ y in s, F (p y).1 (p y).2 = g y) : Tendsto g s (𝓝 (F x x)) := by
  have ht := (hc.continuous.comp hp).continuousAt.tendsto (x := x)
  dsimp only [Function.comp_apply] at ht
  rw [hpx] at ht
  exact (ht.mono_left hs).congr' heq

/-- Left lateral limit in `t` (`H_{m, M}(t⁻, t)`). -/
theorem tendsto_simplePieceGreen_fst_left (T m M t : ℝ) :
    Tendsto (fun τ ↦ simplePieceGreen T m M τ t) (𝓝[<] t)
      (𝓝 (simplePieceGreenUpper T m M t t)) :=
  tendsto_piece_branch (contDiff_simplePieceGreenUpper T m M)
    (continuous_id.prodMk continuous_const) rfl nhdsWithin_le_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ (hτ : _ < t) ↦ (simplePieceGreen_of_le hτ.le).symm)

/-- Right lateral limit in `t` (`H_{m, M}(t⁺, t)`). -/
theorem tendsto_simplePieceGreen_fst_right (T m M t : ℝ) :
    Tendsto (fun τ ↦ simplePieceGreen T m M τ t) (𝓝[>] t)
      (𝓝 (simplePieceGreenLower T m M t t)) :=
  tendsto_piece_branch (contDiff_simplePieceGreenLower T m M)
    (continuous_id.prodMk continuous_const) rfl nhdsWithin_le_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ (hτ : t < _) ↦ (simplePieceGreen_of_lt hτ).symm)

/-- Left lateral limit in `s` (`H_{m, M}(t, t⁻)`). -/
theorem tendsto_simplePieceGreen_snd_left (T m M t : ℝ) :
    Tendsto (simplePieceGreen T m M t) (𝓝[<] t) (𝓝 (simplePieceGreenLower T m M t t)) :=
  tendsto_piece_branch (contDiff_simplePieceGreenLower T m M)
    (continuous_const.prodMk continuous_id) rfl nhdsWithin_le_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ (hσ : _ < t) ↦ (simplePieceGreen_of_lt hσ).symm)

/-- Right lateral limit in `s` (`H_{m, M}(t, t⁺)`). -/
theorem tendsto_simplePieceGreen_snd_right (T m M t : ℝ) :
    Tendsto (simplePieceGreen T m M t) (𝓝[>] t) (𝓝 (simplePieceGreenUpper T m M t t)) :=
  tendsto_piece_branch (contDiff_simplePieceGreenUpper T m M)
    (continuous_const.prodMk continuous_id) rfl nhdsWithin_le_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ (hσ : t < _) ↦ (simplePieceGreen_of_le hσ.le).symm)

/-- Diagonal jump of `H_{m, M}`: `H_{m, M}(t⁺, t) - H_{m, M}(t⁻, t) = 1`. -/
theorem simplePieceGreenLower_sub_simplePieceGreenUpper_diag {T m M : ℝ} (hT : 0 < T)
    (hmM : m + M ≠ 0) (t : ℝ) :
    simplePieceGreenLower T m M t t - simplePieceGreenUpper T m M t t = 1 := by
  by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp only [simplePieceGreenLower_def,
      simplePieceGreenUpper_def, ↓reduceIte]; field_simp [mul_ne_zero hmM hT.ne']; ring
  · simp only [simplePieceGreenLower_def, simplePieceGreenUpper_def, hm, ↓reduceIte,
      simpleGreenLower_def, simpleGreenUpper_def, sub_self, zero_add, mul_zero, Real.exp_zero]
    field_simp [exp_sub_one_ne_zero hT hm]; ring

/-- Counterexample for `T = 2, m = 1, M = 1` at `(3/2, 1/2)`:
`[t] = 1`, `G_1(1, 1/2) ≠ G_1(0, 1/2)`, and `H_{1, 1}` violates the `[t]` ODE on `T > 1`. -/
theorem simplePieceGreen_remark911_discrepancy :
    (truncZero (3 / 2 : ℝ) : ℝ) = 1 ∧
    simpleGreen 2 1 1 (1 / 2) ≠ simpleGreen 2 1 0 (1 / 2) ∧
    deriv (fun τ ↦ simplePieceGreen 2 1 1 τ (1 / 2)) (3 / 2) +
      1 * simplePieceGreen 2 1 1 (3 / 2) (1 / 2) +
      1 * simplePieceGreen 2 1 1 (truncZero (3 / 2 : ℝ) : ℝ) (1 / 2) ≠ 0 := by
  have htrR : (truncZero (3 / 2 : ℝ) : ℝ) = 1 := by
    have htr : truncZero (3 / 2 : ℝ) = 1 := by
      rw [truncZero_of_nonneg (by norm_num), Int.floor_eq_iff]; norm_num
    rw [htr, Int.cast_one]
  have hG_ne : simpleGreen 2 1 1 (1 / 2) ≠ simpleGreen 2 1 0 (1 / 2) := by
    rw [simpleGreen_of_lt (by norm_num), simpleGreen_of_le (by norm_num),
      simpleGreenLower_def, simpleGreenUpper_def]
    intro heq
    have hmul := congr_arg (· * (Real.exp (1 * 2 : ℝ) - 1)) heq
    rw [div_mul_cancel₀ _ (exp_sub_one_ne_zero (by norm_num) (by norm_num)),
      div_mul_cancel₀ _ (exp_sub_one_ne_zero (by norm_num) (by norm_num))] at hmul
    have harg := Real.exp_injective hmul; norm_num at harg
  refine ⟨htrR, hG_ne, ?_⟩
  rw [htrR, (hasDerivAt_simplePieceGreen_fst (by norm_num) (by norm_num) (by norm_num)).deriv]
  simp only [one_ne_zero, ↓reduceIte]
  rw [simplePieceGreen_eq_simpleGreen_sub one_ne_zero (by norm_num),
    simplePieceGreen_eq_simpleGreen_sub one_ne_zero (by norm_num)]
  intro heq; apply hG_ne; linarith

/-- Branch symmetry between `simplePieceGreenLower` and `-simplePieceGreenUpper`. -/
theorem simplePieceGreenLower_neg_param {T m M t s : ℝ} (hT : 0 < T) :
    simplePieceGreenLower T m M t s = -simplePieceGreenUpper T (-m) (-M) (T - t) (T - s) := by
  by_cases hm : m = 0
  · subst hm; simp only [simplePieceGreenLower_def, simplePieceGreenUpper_def, neg_zero, ↓reduceIte]
    ring
  · have hm' : -m ≠ 0 := neg_ne_zero.mpr hm
    simp only [simplePieceGreenLower_def, simplePieceGreenUpper_def, hm, hm', ↓reduceIte,
      simpleGreenLower_def, simpleGreenUpper_def]
    have hden1 := exp_sub_one_ne_zero hT hm; have hexpT : Real.exp (m * T) ≠ 0 := Real.exp_ne_zero _
    rw [show Real.exp (-m * (T - s - (T - t))) =
        Real.exp (m * (s - t + T)) / Real.exp (m * T) by rw [← Real.exp_sub]; congr 1; ring,
      show Real.exp (-m * (T - s - 0)) = Real.exp (m * (s - 0)) / Real.exp (m * T) by
        rw [← Real.exp_sub]; congr 1; ring,
      show Real.exp (-m * T) - 1 = -(Real.exp (m * T) - 1) / Real.exp (m * T) by
        rw [show -m * T = -(m * T) by ring, Real.exp_neg]; field_simp [hexpT]; ring]
    by_cases hmM : m + M = 0
    · rw [hmM, show -m + -M = 0 by linarith]; field_simp [hden1, hexpT]; ring
    · have h1 : -m + -M ≠ 0 := fun h ↦ hmM (by linarith)
      field_simp [hden1, hexpT, hmM, h1]; ring

/-- Branch symmetry between `simplePieceGreenUpper` and `-simplePieceGreenLower`. -/
theorem simplePieceGreenUpper_neg_param {T m M t s : ℝ} (hT : 0 < T) :
    simplePieceGreenUpper T m M t s = -simplePieceGreenLower T (-m) (-M) (T - t) (T - s) := by
  have h := simplePieceGreenLower_neg_param (T := T) (m := -m) (M := -M)
    (t := T - t) (s := T - s) hT
  simp only [neg_neg, sub_sub_cancel] at h; linarith

/-- Symmetry of `H_{m, M}` under `(t, s) ↦ (T - t, T - s)` and parameter negation:
for `0 < T` and `t ≠ s`, `H_{m, M}(t, s) = -H_{-m, -M}(T - t, T - s)`. -/
theorem simplePieceGreen_symm {T m M t s : ℝ} (hT : 0 < T) (hne : t ≠ s) :
    simplePieceGreen T m M t s = -simplePieceGreen T (-m) (-M) (T - t) (T - s) := by
  rcases lt_or_gt_of_ne hne with hts | hst
  · rw [simplePieceGreen_of_le hts.le, simplePieceGreen_of_lt (by linarith),
      simplePieceGreenUpper_neg_param hT]
  · rw [simplePieceGreen_of_lt hst, simplePieceGreen_of_le (by linarith),
      simplePieceGreenLower_neg_param hT]

/-- Integral of `H_{m, M}(t, ·)` over `[0, T]` equals `1 / (m + M)` for `0 < T ≤ 1`,
`m + M ≠ 0`, and `t ∈ [0, T]`. -/
theorem integral_simplePieceGreen_eq_inv {T m M t : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) (ht : t ∈ Icc 0 T) :
    ∫ s in (0)..T, simplePieceGreen T m M t s = 1 / (m + M) := by
  have hsol : IsSimplePiecewiseSolution T m M (fun _ ↦ 1) (fun _ ↦ 1 / (m + M)) :=
    ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,
      Eventually.of_forall fun x ↦ by
        rw [show 1 - m * (1 / (m + M)) - M * (1 / (m + M)) = 0 by field_simp [hmM]; ring]
        exact hasDerivAt_const x (1 / (m + M)), rfl⟩
  obtain ⟨v, _, hv_int, hv_uniq⟩ := existsUnique_isSimplePiecewiseSolution hT hT1 hmM
    (integrableOn_const_Icc 1)
  simpa only [mul_one] using ((hv_uniq _ hsol ht).trans (hv_int t ht)).symm

/-- Nonnegative off-diagonal `H_{m, M}` implies `m + M > 0` (`0 < T ≤ 1`, `m + M ≠ 0`). -/
theorem add_pos_of_simplePieceGreen_nonneg {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) (hnonneg : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
      0 ≤ simplePieceGreen T m M t s) : 0 < m + M := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hi_nonneg : 0 ≤ ∫ s in (0)..T, simplePieceGreen T m M 0 s := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      hnonneg 0 h0_mem s (Ioc_subset_Icc_self hs) hs.1.ne
  rw [integral_simplePieceGreen_eq_inv hT hT1 hmM h0_mem] at hi_nonneg
  exact (lt_or_gt_of_ne hmM).resolve_left fun hneg ↦
    not_lt.mpr hi_nonneg (one_div_neg.mpr hneg)

/-- Positive off-diagonal `H_{m, M}` implies `m + M > 0` (`0 < T ≤ 1`, `m + M ≠ 0`). -/
theorem add_pos_of_simplePieceGreen_pos {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) (hpos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
      0 < simplePieceGreen T m M t s) : 0 < m + M :=
  add_pos_of_simplePieceGreen_nonneg hT hT1 hmM fun t ht s hs hne ↦ (hpos t ht s hs hne).le

/-- Negative off-diagonal `H_{m, M}` implies `m + M < 0` (`0 < T ≤ 1`, `m + M ≠ 0`). -/
theorem add_neg_of_simplePieceGreen_neg {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmM : m + M ≠ 0) (hneg : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
      simplePieceGreen T m M t s < 0) : m + M < 0 := by
  have hpos : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≠ v → 0 < simplePieceGreen T (-m) (-M) u v :=
    fun u hu v hv huv ↦ by
      have h1 := simplePieceGreen_symm (m := -m) (M := -M) hT huv
      have h2 := hneg (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (T - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (fun h ↦ huv (by linarith))
      rw [neg_neg, neg_neg] at h1; linarith
  linarith [add_pos_of_simplePieceGreen_pos hT hT1 (fun h ↦ hmM (by linarith)) hpos]

/-! ### Minimum `qSimple`, fixed-point `T̄_m^0`, sign regions, and Lemma 4.3 -/

/-- Diagonal left-limit `q(s) := H_{m, M}(s⁻, s) = simplePieceGreenUpper T m M s s`. -/
@[expose] noncomputable def qSimple (T m M s : ℝ) : ℝ := simplePieceGreenUpper T m M s s

/-- Definitional unfolding of `qSimple`. -/
theorem qSimple_def (T m M s : ℝ) : qSimple T m M s = simplePieceGreenUpper T m M s s := rfl

/-- Explicit formula for `qSimple`: `(1 - M s) / (M T)` (`m = 0`) and
`(m + M - M exp(m s)) / ((exp(m T) - 1) (m + M))` (`m ≠ 0`). -/
theorem qSimple_eq {T m M : ℝ} (hmM : m + M ≠ 0) (s : ℝ) :
    qSimple T m M s = if m = 0 then (1 - M * s) / (M * T)
      else (m + M - M * Real.exp (m * s)) / ((Real.exp (m * T) - 1) * (m + M)) := by
  rw [qSimple_def, simplePieceGreenUpper_def]; split_ifs with hm
  · rfl
  · simp only [simpleGreenUpper_def, sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp [hmM]

/-- Lateral limit confirmation: `lim_{t → s⁻} H_{m, M}(t, s) = qSimple T m M s`. -/
theorem tendsto_simplePieceGreen_fst_left_eq_qSimple (T m M s : ℝ) :
    Tendsto (fun τ ↦ simplePieceGreen T m M τ s) (𝓝[<] s) (𝓝 (qSimple T m M s)) :=
  tendsto_simplePieceGreen_fst_left T m M s

/-- Derivative of `qSimple` on `[0, ∞)`: `-1 / T` (`m = 0`) and
`-(m * M / (m + M)) * simpleGreen T m 0 s` (`m ≠ 0`). -/
theorem hasDerivAt_qSimple {T m M s : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0) (hs : 0 ≤ s) :
    HasDerivAt (qSimple T m M)
      (if m = 0 then -(1 / T) else -(m * M / (m + M)) * simpleGreen T m 0 s) s := by
  by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp only [↓reduceIte]
    rw [show qSimple T 0 M = fun x ↦ (1 - M * x) / (M * T) by
      ext x; rw [qSimple_eq (by rw [zero_add]; exact hmM)]; simp only [↓reduceIte]]
    exact ((((hasDerivAt_id s).const_mul M).const_sub 1).div_const (M * T)).congr_deriv
      (by simp; field_simp [mul_ne_zero hmM hT.ne'])
  · simp only [hm, ↓reduceIte, simpleGreen_of_le hs, simpleGreenUpper_def, sub_zero]
    rw [show qSimple T m M = fun x ↦
        (1 - (M / (m + M)) * Real.exp (m * x)) / (Real.exp (m * T) - 1) by
      ext x; simp only [qSimple_def, simplePieceGreenUpper_def, hm, ↓reduceIte,
        simpleGreenUpper_def, sub_self, mul_zero, Real.exp_zero, sub_zero]; ring]
    exact (((((hasDerivAt_id s).const_mul m).exp.const_mul (M / (m + M))).const_sub 1).div_const
      (Real.exp (m * T) - 1)).congr_deriv (by simp only [id_eq, mul_one]; ring)

/-- Sign of the derivative of `qSimple`: `M * deriv (qSimple T m M) s < 0` for `0 < T`,
`0 < m + M`, `m ≠ 0`, `M ≠ 0`, `0 ≤ s`. -/
theorem mul_deriv_qSimple_neg {T m M s : ℝ} (hT : 0 < T) (hmM : 0 < m + M) (hm : m ≠ 0)
    (hM : M ≠ 0) (hs : 0 ≤ s) : M * deriv (qSimple T m M) s < 0 := by
  rw [(hasDerivAt_qSimple hT hmM.ne' hs).deriv]; simp only [hm, ↓reduceIte]
  rw [show M * (-(m * M / (m + M)) * simpleGreen T m 0 s) =
    -(M ^ 2 / (m + M) * (m * simpleGreen T m 0 s)) by ring, neg_lt_zero]
  exact mul_pos (div_pos (sq_pos_of_ne_zero hM) hmM) (simpleGreen_mul_pos hT hm 0 s)

private lemma simplePieceGreenUpper_strictAnti_fst {T m M s : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0) :
    StrictAnti (fun t ↦ simplePieceGreenUpper T m M t s) := fun t₁ t₂ ht ↦ by
  by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM
    have hdiff : simplePieceGreenUpper T 0 M t₁ s - simplePieceGreenUpper T 0 M t₂ s =
        (t₂ - t₁) / T := by
      simp only [simplePieceGreenUpper_def, ↓reduceIte]; field_simp [mul_ne_zero hmM hT.ne']; ring
    linarith [div_pos (sub_pos.mpr ht) hT]
  · have hsub : simplePieceGreenUpper T m M t₁ s - simplePieceGreenUpper T m M t₂ s =
        (Real.exp (m * (s - t₁)) - Real.exp (m * (s - t₂))) / (Real.exp (m * T) - 1) := by
      simp only [simplePieceGreenUpper_def, hm, ↓reduceIte, simpleGreenUpper_def]; ring
    linarith [exp_diff_div_pos hT hm (show s - t₂ < s - t₁ by linarith)]

private lemma simplePieceGreenLower_eq_upper_shift (T m M t s : ℝ) :
    simplePieceGreenLower T m M t s = simplePieceGreenUpper T m M (t - T) s := by
  by_cases hm : m = 0 <;> simp only [simplePieceGreenLower_def, simplePieceGreenUpper_def, hm,
    ↓reduceIte, simpleGreenLower_def, simpleGreenUpper_def] <;> ring_nf

/-- For `0 < T` and `m + M ≠ 0`, `qSimple T m M s ≤ simplePieceGreen T m M t s` on `[0, T]`. -/
theorem qSimple_le_simplePieceGreen {T m M t s : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) : qSimple T m M s ≤ simplePieceGreen T m M t s := by
  rcases le_or_gt t s with hts | hst
  · rw [simplePieceGreen_of_le hts, qSimple_def]
    exact (simplePieceGreenUpper_strictAnti_fst hT hmM).antitone hts
  · rw [simplePieceGreen_of_lt hst, qSimple_def]
    have h1 := (simplePieceGreenUpper_strictAnti_fst (s := s) hT hmM).antitone
      (show t - T ≤ 0 by linarith [ht.2])
    rw [← simplePieceGreenLower_eq_upper_shift] at h1
    exact ((simplePieceGreenUpper_strictAnti_fst (s := s) hT hmM).antitone hs.1).trans h1

private lemma qSimple_diff_pos {T m M s₁ s₂ : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0) (hm : m ≠ 0)
    (hs : s₁ < s₂) : 0 < (Real.exp (m * s₂) - Real.exp (m * s₁)) / (Real.exp (m * T) - 1) ∧
    qSimple T m M s₂ - qSimple T m M s₁ =
      -(M / (m + M)) * ((Real.exp (m * s₂) - Real.exp (m * s₁)) / (Real.exp (m * T) - 1)) := by
  refine ⟨exp_diff_div_pos hT hm hs, ?_⟩
  simp only [qSimple_eq hmM, hm, ↓reduceIte]; field_simp [hmM, exp_sub_one_ne_zero hT hm]; ring

private lemma qSimple_strictMono_of_neg {T m M : ℝ} (hT : 0 < T) (hmM : 0 < m + M)
    (hm : m ≠ 0) (hM : M < 0) : StrictMono (qSimple T m M) := fun _ _ hs ↦ by
  obtain ⟨hfrac, heq⟩ := qSimple_diff_pos (M := M) hT hmM.ne' hm hs
  linarith [mul_pos ((div_pos (neg_pos.mpr hM) hmM).trans_eq (neg_div _ _)) hfrac]

private lemma qSimple_strictAnti_of_pos {T m M : ℝ} (hT : 0 < T) (hmM : 0 < m + M)
    (hM : m = 0 ∨ 0 < M) : StrictAnti (qSimple T m M) := fun s₁ s₂ hs ↦ by
  by_cases hm : m = 0
  · subst hm
    have hdiff : qSimple T 0 M s₁ - qSimple T 0 M s₂ = (s₂ - s₁) / T := by
      rw [qSimple_eq hmM.ne', qSimple_eq hmM.ne']; simp only [↓reduceIte]
      rw [zero_add] at hmM; field_simp [mul_ne_zero hmM.ne' hT.ne']; ring
    linarith [div_pos (sub_pos.mpr hs) hT]
  · obtain ⟨hfrac, heq⟩ := qSimple_diff_pos (M := M) hT hmM.ne' hm hs
    linarith [mul_pos (div_pos (hM.resolve_left hm) hmM) hfrac]

/-- Explicit minimum of `simplePieceGreen T m M` on `Icc 0 T ×ˢ Icc 0 T` when `0 < T` and
`0 < m + M`. -/
theorem isLeast_simplePieceGreen_image {T m M : ℝ} (hT : 0 < T) (hmM : 0 < m + M) :
    IsLeast ((fun p : ℝ × ℝ ↦ simplePieceGreen T m M p.1 p.2) '' (Icc 0 T ×ˢ Icc 0 T))
      (if m = 0 then (1 - M * T) / (M * T)
       else if M < 0 then m / ((Real.exp (m * T) - 1) * (m + M))
       else (m + M - Real.exp (m * T) * M) / ((Real.exp (m * T) - 1) * (m + M))) := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  by_cases hm : m = 0
  · subst hm; refine ⟨⟨(T, T), ⟨hTT, hTT⟩, ?_⟩, fun y ⟨⟨t, s⟩, ⟨ht, hs⟩, hxy⟩ ↦ hxy ▸ ?_⟩
    · dsimp only; rw [simplePieceGreen_of_le le_rfl, ← qSimple_def, qSimple_eq hmM.ne']; simp
    · have h3 := ((qSimple_strictAnti_of_pos hT hmM (Or.inl rfl)).antitone hs.2).trans
        (qSimple_le_simplePieceGreen hT hmM.ne' ht hs)
      rw [qSimple_eq hmM.ne'] at h3; simpa only [↓reduceIte] using h3
  · simp only [hm, ↓reduceIte]; split_ifs with hM
    · refine ⟨⟨(0, 0), ⟨h0T, h0T⟩, ?_⟩, fun y ⟨⟨t, s⟩, ⟨ht, hs⟩, hxy⟩ ↦ hxy ▸ ?_⟩
      · dsimp only; rw [simplePieceGreen_of_le le_rfl, ← qSimple_def, qSimple_eq hmM.ne']; simp [hm]
      · have h3 := ((qSimple_strictMono_of_neg hT hmM hm hM).monotone hs.1).trans
          (qSimple_le_simplePieceGreen hT hmM.ne' ht hs)
        rw [qSimple_eq hmM.ne'] at h3; simpa [hm] using h3
    · push Not at hM; refine ⟨⟨(T, T), ⟨hTT, hTT⟩, ?_⟩, fun y ⟨⟨t, s⟩, ⟨ht, hs⟩, hxy⟩ ↦ hxy ▸ ?_⟩
      · dsimp only; rw [simplePieceGreen_of_le le_rfl, ← qSimple_def, qSimple_eq hmM.ne']
        simp only [hm, ↓reduceIte, mul_comm (Real.exp (m * T)) M]
      · have h1 := qSimple_le_simplePieceGreen (M := M) hT hmM.ne' ht hs
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · simpa only [qSimple_eq hmM.ne', hm, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
            using h1
        · have h3 := ((qSimple_strictAnti_of_pos hT hmM (Or.inr hMpos)).antitone hs.2).trans h1
          rw [qSimple_eq hmM.ne'] at h3; simp only [hm, ↓reduceIte] at h3
          simpa [mul_comm (Real.exp (m * T)) M] using h3

/-- Lateral limits of `qSimple` at `0⁺` and `T⁻`. -/
theorem tendsto_qSimple_zero_and_T (T m M : ℝ) :
    Tendsto (qSimple T m M) (𝓝[>] 0) (𝓝 (qSimple T m M 0)) ∧
      Tendsto (qSimple T m M) (𝓝[<] T) (𝓝 (qSimple T m M T)) :=
  have hc : Continuous (qSimple T m M) :=
    (contDiff_simplePieceGreenUpper T m M).continuous.comp (continuous_id.prodMk continuous_id)
  ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The fixed-point operator `T̄_m^0(M, t, s)` restricted to `[0, T]`. -/
@[expose] noncomputable def simpleFixedPointOpZero (T : ℝ) (G H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  G t s / (∫ r in (0)..T, G t r * H (truncZero r) s)

/-- Definitional unfolding of `simpleFixedPointOpZero`. -/
theorem simpleFixedPointOpZero_def (T : ℝ) (G H : ℝ → ℝ → ℝ) (t s : ℝ) :
    simpleFixedPointOpZero T G H t s = G t s / (∫ r in (0)..T, G t r * H (truncZero r) s) := rfl

/-- Connection with `Comparison.fixedPointOpZero` via zero-extension on `r < 0`. -/
theorem simpleFixedPointOpZero_eq_fixedPointOpZero {T : ℝ} (hT : 0 ≤ T) (G H : ℝ → ℝ → ℝ)
    {t s : ℝ} (hs : 0 ≤ s) : simpleFixedPointOpZero T G H t s =
      fixedPointOpZero T (fun x r ↦ if 0 ≤ r then G x r else 0) H t s := by
  rw [simpleFixedPointOpZero_def, fixedPointOpZero_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  congr 1
  have hneg_ae : ∀ᵐ r, r ∈ uIoc (-T) 0 →
      (0 : ℝ) = (if 0 ≤ r then G t r else 0) * H (truncZero r) s := by
    filter_upwards [ae_ne 0] with r hr0 hr; rw [uIoc_of_le (by linarith)] at hr
    simp only [not_le.mpr (lt_of_le_of_ne hr.2 hr0), ↓reduceIte, zero_mul]
  have hi1 : IntervalIntegrable (fun r ↦ (if 0 ≤ r then G t r else 0) * H (truncZero r) s)
      volume (-T) 0 := (intervalIntegrable_const :
    IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (-T) 0).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr hneg_ae)
  have hpos_congr : EqOn (fun r ↦ (if 0 ≤ r then G t r else 0) * H (truncZero r) s)
      (fun r ↦ G t r * H (truncZero r) s) (uIcc 0 T) := fun r hr ↦ by
    rw [uIcc_of_le hT] at hr; simp only [hr.1, ↓reduceIte]
  by_cases hi2 : IntervalIntegrable (fun r ↦ G t r * H (truncZero r) s) volume 0 T
  · rw [← intervalIntegral.integral_add_adjacent_intervals hi1
      (hi2.congr (hpos_congr.mono uIoc_subset_uIcc).symm),
      intervalIntegral.integral_congr_ae (hneg_ae.mono fun _ h hx ↦ (h hx).symm),
      intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_congr hpos_congr]
  · rw [intervalIntegral.integral_undef fun h ↦ hi2 ((h.mono_set
      (uIcc_subset_uIcc (by simp [hT]) right_mem_uIcc)).congr (hpos_congr.mono uIoc_subset_uIcc)),
      intervalIntegral.integral_undef hi2]

/-- Evaluation of `simpleFixedPointOpZero` on `0 ≤ t ≤ s ≤ T`: equals `exp(-m t) (m + M₀)`. -/
theorem simpleFixedPointOpZero_eq_exp_mul {T m M₀ t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : m ≠ 0) (hmM : m + M₀ ≠ 0) (ht : t ∈ Icc 0 T) (hts : t ≤ s) :
    simpleFixedPointOpZero T (simpleGreen T m) (simplePieceGreen T m M₀) t s =
      Real.exp (-m * t) * (m + M₀) := by
  have hs0 : 0 ≤ s := ht.1.trans hts
  have hint : ∫ r in (0)..T, simpleGreen T m t r * simplePieceGreen T m M₀ (truncZero r : ℝ) s =
      simpleGreen T m 0 s / (m + M₀) := by
    have hcongr : (∫ r in (0)..T,
          simpleGreen T m t r * simplePieceGreen T m M₀ (truncZero r : ℝ) s) =
        ∫ r in (0)..T, simpleGreen T m t r * simplePieceGreen T m M₀ 0 s := by
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards [ae_ne T] with r hrT hr
      rw [uIoc_of_le hT.le] at hr
      rw [truncZero_eq_zero_of_mem_Ico hT1 ⟨hr.1.le, hr.2.lt_of_ne hrT⟩, Int.cast_zero]
    rw [hcongr, intervalIntegral.integral_mul_const, integral_simpleGreen_eq_inv hT hm ht,
      simplePieceGreen_eq_simpleGreen_sub hm hs0, simpleGreen_of_le hs0]; field_simp [hm, hmM]; ring
  rw [simpleFixedPointOpZero_def, hint, simpleGreen_of_le hts, simpleGreen_of_le hs0,
    simpleGreenUpper_def, simpleGreenUpper_def, sub_zero, show Real.exp (m * (s - t)) =
      Real.exp (-m * t) * Real.exp (m * s) by rw [← Real.exp_add]; congr 1; ring]
  field_simp [exp_sub_one_ne_zero hT hm, hmM, Real.exp_ne_zero (m * s)]

/-- Diagonal limits of `T̄_m^0(M₀, s, s)` as `s → 0⁺` (`m + M₀`) and `s → T⁻`
(`exp (-m * T) * (m + M₀)`), together with the fixed-point characterizations. -/
theorem simpleFixedPointOpZero_diag_limits_and_fixed {T m M₀ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : m ≠ 0) (hmM : m + M₀ ≠ 0) :
    Tendsto (fun s ↦ simpleFixedPointOpZero T (simpleGreen T m) (simplePieceGreen T m M₀) s s)
      (𝓝[>] 0) (𝓝 (m + M₀)) ∧
    Tendsto (fun s ↦ simpleFixedPointOpZero T (simpleGreen T m) (simplePieceGreen T m M₀) s s)
      (𝓝[<] T) (𝓝 (Real.exp (-m * T) * (m + M₀))) ∧ M₀ ≠ m + M₀ ∧
    (M₀ = Real.exp (-m * T) * (m + M₀) ↔ M₀ = m / (Real.exp (m * T) - 1)) := by
  have hcont : Continuous (fun s ↦ Real.exp (-m * s) * (m + M₀)) := by fun_prop
  have ht0 : Tendsto (fun s ↦ simpleFixedPointOpZero T (simpleGreen T m)
      (simplePieceGreen T m M₀) s s) (𝓝[>] 0) (𝓝 (m + M₀)) := by
    have h0 := hcont.continuousAt.tendsto (x := 0)
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).congr' (Eventually.mono (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT))) fun s hs ↦
      (simpleFixedPointOpZero_eq_exp_mul hT hT1 hm hmM ⟨hs.1.le, hs.2.le⟩ le_rfl).symm)
  have htT : Tendsto (fun s ↦ simpleFixedPointOpZero T (simpleGreen T m)
      (simplePieceGreen T m M₀) s s) (𝓝[<] T) (𝓝 (Real.exp (-m * T) * (m + M₀))) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Eventually.mono
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)) self_mem_nhdsWithin) fun s hs ↦
      (simpleFixedPointOpZero_eq_exp_mul hT hT1 hm hmM ⟨hs.1.le, hs.2.le⟩ le_rfl).symm)
  refine ⟨ht0, htT, fun h ↦ hm (by linarith), ?_⟩
  have hden := exp_sub_one_ne_zero hT hm; have hexp0 : Real.exp (m * T) ≠ 0 := Real.exp_ne_zero _
  rw [show Real.exp (-m * T) = (Real.exp (m * T))⁻¹ by
    rw [show -m * T = -(m * T) by ring, Real.exp_neg]]
  exact ⟨fun heq ↦ eq_div_of_mul_eq hden (by
      have := congr_arg (· * Real.exp (m * T)) heq; field_simp [hexp0] at this; linarith),
    fun heq ↦ by rw [heq]; field_simp [hden, hexp0]; ring⟩

/-- Equivalence between `qSimple T m M₀ T = 0` and the fixed-point boundary. -/
theorem qSimple_T_eq_zero_iff {T m M₀ : ℝ} (hT : 0 < T) (hmM : m + M₀ ≠ 0) :
    qSimple T m M₀ T = 0 ↔ (m = 0 ∧ M₀ = 1 / T) ∨ (m ≠ 0 ∧ M₀ = m / (Real.exp (m * T) - 1)) := by
  rw [qSimple_eq hmM]; by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, div_eq_zero_iff,
      mul_ne_zero hmM hT.ne']
    exact ⟨fun h ↦ ⟨trivial, eq_div_of_mul_eq hT.ne' (by linarith)⟩,
      fun ⟨_, h⟩ ↦ by rw [h, div_mul_cancel₀ _ hT.ne', sub_self]⟩
  · simp only [hm, ↓reduceIte, false_and, false_or, div_eq_zero_iff,
      mul_ne_zero (exp_sub_one_ne_zero hT hm) hmM, or_false]
    exact ⟨fun h ↦ ⟨hm, eq_div_of_mul_eq (exp_sub_one_ne_zero hT hm) (by linarith)⟩,
      fun ⟨_, h⟩ ↦ by rw [h]; field_simp [exp_sub_one_ne_zero hT hm]; ring⟩

private lemma qSimple_0_pos {T m M : ℝ} (hT : 0 < T) (hm : m ≠ 0) (hmM : 0 < m + M) (hM : M ≤ 0) :
    0 < qSimple T m M 0 := by
  simp only [qSimple_eq hmM.ne', hm, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
    add_sub_cancel_right]
  exact div_pos (by linarith) (mul_pos (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hT))) hmM)

private lemma qSimple_T_eq_div {T m M : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0) :
    qSimple T m M T = if m = 0 then (1 / T - M) / M
      else (m / (Real.exp (m * T) - 1) - M) / (m + M) := by
  rw [qSimple_eq hmM]; split_ifs with hm
  · subst hm; rw [zero_add] at hmM; field_simp [hmM, hT.ne']
  · field_simp [hmM, exp_sub_one_ne_zero hT hm]; ring

private lemma qSimple_T_nonneg_iff {T m M : ℝ} (hT : 0 < T) (hmM : 0 < m + M) :
    0 ≤ qSimple T m M T ↔ (m ≠ 0 ∧ M ≤ m / (Real.exp (m * T) - 1)) ∨ (m = 0 ∧ M ≤ 1 / T) := by
  rw [qSimple_T_eq_div hT hmM.ne']; by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp [le_div_iff₀ hmM, sub_nonneg]
  · simp [hm, le_div_iff₀ hmM, sub_nonneg]

private lemma qSimple_T_pos_iff {T m M : ℝ} (hT : 0 < T) (hmM : 0 < m + M) :
    0 < qSimple T m M T ↔ (m ≠ 0 ∧ M < m / (Real.exp (m * T) - 1)) ∨ (m = 0 ∧ M < 1 / T) := by
  rw [qSimple_T_eq_div hT hmM.ne']; by_cases hm : m = 0
  · subst hm; rw [zero_add] at hmM; simp [lt_div_iff₀ hmM, sub_pos]
  · simp [hm, lt_div_iff₀ hmM, sub_pos]

private lemma simplePieceGreen_ge_min_qSimple {T m M t s : ℝ} (hT : 0 < T) (hmM : 0 < m + M)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    (if m = 0 then qSimple T 0 M T else if M < 0 then qSimple T m M 0 else qSimple T m M T) ≤
      simplePieceGreen T m M t s := by
  have hle := (isLeast_simplePieceGreen_image (M := M) hT hmM).2 ⟨(t, s), ⟨ht, hs⟩, rfl⟩
  dsimp only at hle; by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, qSimple_eq hmM.ne'] at hle ⊢; exact hle
  · simp only [hm, ↓reduceIte] at hle ⊢; split_ifs at hle ⊢
    · simpa only [qSimple_eq hmM.ne', hm, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
        add_sub_cancel_right] using hle
    · simpa only [qSimple_eq hmM.ne', hm, ↓reduceIte, mul_comm (Real.exp (m * T)) M] using hle

/-- Complete characterization of nonnegativity of `H_{m, M}` on `[0, T] × [0, T]`. -/
theorem simplePieceGreen_nonneg_iff {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, 0 ≤ simplePieceGreen T m M t s) ↔
      (m ≠ 0 ∧ -m < M ∧ M ≤ m / (Real.exp (m * T) - 1)) ∨ (m = 0 ∧ 0 < M ∧ M ≤ 1 / T) := by
  constructor
  · intro hnn
    have hmM_pos := add_pos_of_simplePieceGreen_nonneg hT hT1 hmM fun t ht s hs _ ↦ hnn t ht s hs
    have hTT : 0 ≤ qSimple T m M T := by
      rw [qSimple_def, ← simplePieceGreen_of_le (le_refl T)]
      exact hnn T (right_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le)
    rcases (qSimple_T_nonneg_iff hT hmM_pos).mp hTT with ⟨hm, hle⟩ | ⟨rfl, hle⟩
    · exact Or.inl ⟨hm, by linarith, hle⟩
    · exact Or.inr ⟨rfl, by linarith, hle⟩
  · rintro (⟨hm, _, hle⟩ | ⟨rfl, _, hle⟩) t ht s hs
    · have hmM_pos : 0 < m + M := by linarith
      have hge := simplePieceGreen_ge_min_qSimple hT hmM_pos ht hs
      simp only [hm, ↓reduceIte] at hge; split_ifs at hge with hM
      · exact (qSimple_0_pos hT hm hmM_pos hM.le).le.trans hge
      · exact ((qSimple_T_nonneg_iff hT hmM_pos).mpr (Or.inl ⟨hm, hle⟩)).trans hge
    · have hmM_pos : 0 < 0 + M := by linarith
      have hge := simplePieceGreen_ge_min_qSimple hT hmM_pos ht hs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hge
      exact ((qSimple_T_nonneg_iff hT hmM_pos).mpr (Or.inr ⟨rfl, hle⟩)).trans hge

/-- Complete characterization of strict positivity of `H_{m, M}` on `[0, T] × [0, T]`. -/
theorem simplePieceGreen_pos_iff {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, 0 < simplePieceGreen T m M t s) ↔
      (m ≠ 0 ∧ -m < M ∧ M < m / (Real.exp (m * T) - 1)) ∨ (m = 0 ∧ 0 < M ∧ M < 1 / T) := by
  constructor
  · intro hpos
    have hmM_pos := add_pos_of_simplePieceGreen_pos hT hT1 hmM fun t ht s hs _ ↦ hpos t ht s hs
    have hTT : 0 < qSimple T m M T := by
      rw [qSimple_def, ← simplePieceGreen_of_le (le_refl T)]
      exact hpos T (right_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le)
    rcases (qSimple_T_pos_iff hT hmM_pos).mp hTT with ⟨hm, hlt⟩ | ⟨rfl, hlt⟩
    · exact Or.inl ⟨hm, by linarith, hlt⟩
    · exact Or.inr ⟨rfl, by linarith, hlt⟩
  · rintro (⟨hm, _, hlt⟩ | ⟨rfl, _, hlt⟩) t ht s hs
    · have hmM_pos : 0 < m + M := by linarith
      have hge := simplePieceGreen_ge_min_qSimple hT hmM_pos ht hs
      simp only [hm, ↓reduceIte] at hge; split_ifs at hge with hM
      · exact (qSimple_0_pos hT hm hmM_pos hM.le).trans_le hge
      · exact ((qSimple_T_pos_iff hT hmM_pos).mpr (Or.inl ⟨hm, hlt⟩)).trans_le hge
    · have hmM_pos : 0 < 0 + M := by linarith
      have hge := simplePieceGreen_ge_min_qSimple hT hmM_pos ht hs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hge
      exact ((qSimple_T_pos_iff hT hmM_pos).mpr (Or.inr ⟨rfl, hlt⟩)).trans_le hge

private lemma simplePieceGreen_pos_branches_iff {T m M : ℝ} (hT : 0 < T) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      (s ≤ t → 0 < simplePieceGreenLower T m M t s) ∧
      (t ≤ s → 0 < simplePieceGreenUpper T m M t s)) ↔
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, 0 < simplePieceGreen T m M t s) := by
  refine ⟨fun h t ht s hs ↦ ?_, fun h t ht s hs ↦ ⟨fun hst ↦ ?_, fun hts ↦ ?_⟩⟩
  · rw [simplePieceGreen_def]; split_ifs with hst
    · exact (h t ht s hs).1 hst.le
    · exact (h t ht s hs).2 (not_lt.mp hst)
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · have hd := simplePieceGreenLower_sub_simplePieceGreenUpper_diag (M := M) hT hmM s
      have hu := h s hs s hs; rw [simplePieceGreen_of_le le_rfl] at hu; linarith
    · simpa [simplePieceGreen_of_lt hlt] using h t ht s hs
  · simpa [simplePieceGreen_of_le hts] using h t ht s hs

/-- Complete characterization of strict negativity of `H_{m, M}` on both closed triangles
(including lateral limits along the diagonal) for `0 < T ≤ 1` and `m + M ≠ 0`. -/
theorem simplePieceGreen_neg_iff {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hmM : m + M ≠ 0) :
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      (s ≤ t → simplePieceGreenLower T m M t s < 0) ∧
      (t ≤ s → simplePieceGreenUpper T m M t s < 0)) ↔
    (m ≠ 0 ∧ m / (Real.exp (-m * T) - 1) < M ∧ M < -m) ∨
      (m = 0 ∧ -(1 / T) < M ∧ M < 0) := by
  have hmM' : -m + -M ≠ 0 := fun h ↦ hmM (by linarith)
  have hsymm : (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      (s ≤ t → simplePieceGreenLower T m M t s < 0) ∧
      (t ≤ s → simplePieceGreenUpper T m M t s < 0)) ↔
      (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
        (v ≤ u → 0 < simplePieceGreenLower T (-m) (-M) u v) ∧
        (u ≤ v → 0 < simplePieceGreenUpper T (-m) (-M) u v)) := by
    constructor <;> intro h a ha b hb
    · have h1 := h (T - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
        (T - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      rw [simplePieceGreenLower_neg_param (T := T) (m := -m) (M := -M) hT,
        simplePieceGreenUpper_neg_param (T := T) (m := -m) (M := -M) hT]; simp only [neg_neg]
      exact ⟨fun _ ↦ neg_pos.mpr (h1.2 (by linarith)), fun _ ↦ neg_pos.mpr (h1.1 (by linarith))⟩
    · have h1 := h (T - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
        (T - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      rw [simplePieceGreenLower_neg_param (T := T) (m := m) (M := M) hT,
        simplePieceGreenUpper_neg_param (T := T) (m := m) (M := M) hT]
      exact ⟨fun _ ↦ neg_lt_zero.mpr (h1.2 (by linarith)),
        fun _ ↦ neg_lt_zero.mpr (h1.1 (by linarith))⟩
  rw [hsymm, simplePieceGreen_pos_branches_iff hT hmM', simplePieceGreen_pos_iff hT hT1 hmM']
  constructor
  · rintro (⟨hm, _, h2⟩ | ⟨hm, _, h2⟩)
    · left; refine ⟨neg_ne_zero.mp hm, ?_, by linarith⟩
      rw [show m / (Real.exp (-m * T) - 1) = -((-m) / (Real.exp (-m * T) - 1)) by ring]; linarith
    · right; exact ⟨neg_eq_zero.mp hm, by linarith, by linarith⟩
  · rintro (⟨hm, _, h2⟩ | ⟨hm, _, h2⟩)
    · left; refine ⟨neg_ne_zero.mpr hm, by linarith, ?_⟩
      rw [show (-m) / (Real.exp (-m * T) - 1) = -(m / (Real.exp (-m * T) - 1)) by ring]; linarith
    · right; exact ⟨neg_eq_zero.mpr hm, by linarith, by linarith⟩

private lemma simplePieceGreenUpper_diag_le {T m M c t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hle : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≠ b → simplePieceGreen T m M a b ≤ c) :
    simplePieceGreenUpper T m M t t ≤ c := by
  rcases lt_or_ge t T with htT | htT
  · refine le_of_tendsto (tendsto_simplePieceGreen_snd_right T m M t) ?_
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT))]
      with σ hσ; exact hle t ht σ ⟨ht.1.trans hσ.1.le, hσ.2.le⟩ hσ.1.ne
  · refine le_of_tendsto (tendsto_simplePieceGreen_fst_left T m M t) ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 0 < t)))
      self_mem_nhdsWithin] with τ hτ; exact hle τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ t ht hτ.2.ne

private lemma simplePieceGreenLower_diag_le {T m M c s : ℝ} (hT : 0 < T) (hs : s ∈ Icc 0 T)
    (hle : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≠ b → simplePieceGreen T m M a b ≤ c) :
    simplePieceGreenLower T m M s s ≤ c := by
  rcases lt_or_ge s T with hsT | hsT
  · refine le_of_tendsto (tendsto_simplePieceGreen_fst_right T m M s) ?_
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsT))]
      with τ hτ; exact hle τ ⟨hs.1.trans hτ.1.le, hτ.2.le⟩ s hs hτ.1.ne'
  · refine le_of_tendsto (tendsto_simplePieceGreen_snd_left T m M s) ?_
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 0 < s)))
      self_mem_nhdsWithin] with σ hσ; exact hle s hs σ ⟨hσ.1.le, hσ.2.le.trans hs.2⟩ hσ.2.ne'

/-- Uniform off-diagonal strict negativity equivalence (`sup < 0` on `I × I \ diag`). -/
theorem simplePieceGreen_bdd_neg_iff {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hmM : m + M ≠ 0) :
    (∃ c : ℝ, c < 0 ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s → simplePieceGreen T m M t s ≤ c) ↔
    (m ≠ 0 ∧ m / (Real.exp (-m * T) - 1) < M ∧ M < -m) ∨
      (m = 0 ∧ -(1 / T) < M ∧ M < 0) := by
  constructor
  · rw [← simplePieceGreen_neg_iff hT hT1 hmM]
    rintro ⟨c, hc, hle⟩ t ht s hs; constructor
    · intro hst; rcases eq_or_lt_of_le hst with rfl | hlt
      · exact (simplePieceGreenLower_diag_le hT hs hle).trans_lt hc
      · rw [← simplePieceGreen_of_lt hlt]; exact (hle t ht s hs hlt.ne').trans_lt hc
    · intro hts; rcases eq_or_lt_of_le hts with rfl | hlt
      · exact (simplePieceGreenUpper_diag_le hT ht hle).trans_lt hc
      · rw [← simplePieceGreen_of_le hlt.le]; exact (hle t ht s hs hlt.ne).trans_lt hc
  · intro h
    have hmM'_pos : 0 < -m + -M := by rcases h with ⟨_, _, _⟩ | ⟨rfl, _, _⟩ <;> linarith
    have hpos' : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, 0 < simplePieceGreen T (-m) (-M) u v := by
      rw [simplePieceGreen_pos_iff hT hT1 hmM'_pos.ne']
      rcases h with ⟨hm, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · left; refine ⟨neg_ne_zero.mpr hm, by linarith, ?_⟩
        rw [show (-m) / (Real.exp (-m * T) - 1) = -(m / (Real.exp (-m * T) - 1)) by ring]; linarith
      · right; exact ⟨neg_zero, by linarith, by linarith⟩
    obtain ⟨⟨⟨u₀, v₀⟩, huv₀, hval⟩, hmin⟩ :=
      isLeast_simplePieceGreen_image (T := T) (m := -m) (M := -M) hT hmM'_pos
    refine ⟨-simplePieceGreen T (-m) (-M) u₀ v₀, neg_lt_zero.mpr (hpos' u₀ huv₀.1 v₀ huv₀.2),
      fun t ht s hs hne ↦ ?_⟩
    have hge := hmin ⟨(T - t, T - s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, rfl⟩
    dsimp only at hval hge; rw [← hval] at hge; rw [simplePieceGreen_symm hT hne]; linarith

/-- Equivalence between nonnegative solutions for all nonnegative `σ ∈ L¹([0, 1])` and
nonnegativity of `simplePieceGreen 1 m M` on `[0, 1] × [0, 1]`. -/
theorem isSimplePiecewiseSolution_nonneg_iff_green_nonneg {m M : ℝ} (hmM : m + M ≠ 0) :
    (∀ σ : ℝ → ℝ, IntegrableOn σ (Icc 0 1) → (∀ s ∈ Icc 0 1, 0 ≤ σ s) →
      ∀ v : ℝ → ℝ, IsSimplePiecewiseSolution 1 m M σ v → ∀ t ∈ Icc 0 1, 0 ≤ v t) ↔
    (∀ t ∈ Icc 0 1, ∀ s ∈ Icc 0 1, 0 ≤ simplePieceGreen 1 m M t s) := by
  constructor
  · intro hall
    have hoff : ∀ t ∈ Icc 0 1, ∀ s ∈ Icc 0 1, t ≠ s → 0 ≤ simplePieceGreen 1 m M t s := by
      intro t ht s hs hne; by_contra hlt; push Not at hlt
      have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
      have hcont : ContinuousAt (simplePieceGreen 1 m M t) s :=
        ((continuousOn_simplePieceGreen_off_diag 1 m M).continuousAt
          (hopen.mem_nhds hne)).comp (continuous_const.prodMk continuous_id).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto.eventually (Iio_mem_nhds hlt))
      let r := min (δ / 2) (|s - t| / 2)
      have hr : 0 < r := lt_min (half_pos hδ) (half_pos (abs_sub_pos.mpr hne.symm))
      have hr1 : r ≤ δ / 2 := min_le_left _ _; have hr2 : r ≤ |s - t| / 2 := min_le_right _ _
      let a := max 0 (s - r); let b := min 1 (s + r)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith [hs.2, hr]⟩, ⟨by linarith [hs.1, hr], by linarith⟩⟩
      have hIcc_ball : ∀ x ∈ Icc a b, x ∈ Metric.ball s δ := fun x hx ↦ Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        have h1 := (le_max_right (0 : ℝ) (s - r)).trans hx.1
        have h2 := hx.2.trans (min_le_right (1 : ℝ) (s + r)); exact ⟨by linarith, by linarith⟩)
      have ht_not : t ∉ Icc a b := fun hxt ↦ by
        have h1 := (le_max_right (0 : ℝ) (s - r)).trans hxt.1
        have h2 := hxt.2.trans (min_le_right (1 : ℝ) (s + r))
        have h3 : |s - t| ≤ r := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith [abs_sub_pos.mpr hne.symm]
      have hcont_Icc : ContinuousOn (simplePieceGreen 1 m M t) (Icc a b) := fun x hx ↦
        (((continuousOn_simplePieceGreen_off_diag 1 m M).continuousAt
          (hopen.mem_nhds fun htx : t = x ↦ ht_not (by simpa [htx] using hx))).comp
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
      obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
        hcont_Icc
      let σ : ℝ → ℝ := (Ioc a b).indicator (fun _ ↦ (1 : ℝ))
      have hσ : IntegrableOn σ (Icc 0 1) := (integrableOn_const_Icc 1).indicator measurableSet_Ioc
      obtain ⟨v, hv_sol, hv_int, _⟩ := existsUnique_isSimplePiecewiseSolution
        zero_lt_one le_rfl hmM hσ
      have hv_nn := hall σ hσ (fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        v hv_sol t ht
      have hmul : (fun x ↦ simplePieceGreen 1 m M t x * σ x) =
          (Ioc a b).indicator (simplePieceGreen 1 m M t) := by
        ext x; dsimp only [σ]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> ring
      have hv_le : v t ≤ simplePieceGreen 1 m M t x₀ * (b - a) := by
        rw [hv_int t ht, intervalIntegral.integral_of_le zero_le_one, hmul,
          setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
            (Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _))]
        exact (setIntegral_mono_on (hcont_Icc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          fun x hx ↦ hx₀_max (Ioc_subset_Icc_self hx)).trans_eq (by
            rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const,
              smul_eq_mul, mul_comm])
      have hc : simplePieceGreen 1 m M t x₀ < 0 := hball (hIcc_ball x₀ hx₀)
      nlinarith [sub_pos.mpr hab]
    intro t ht s hs; rcases ne_or_eq t s with hne | rfl
    · exact hoff t ht s hs hne
    · rw [simplePieceGreen_of_le le_rfl]; rcases lt_or_ge t 1 with ht1 | ht1
      · refine ge_of_tendsto (tendsto_simplePieceGreen_snd_right 1 m M t) ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht1))] with σ hσ
        exact hoff t ht σ ⟨ht.1.trans hσ.1.le, hσ.2.le⟩ hσ.1.ne
      · refine ge_of_tendsto (tendsto_simplePieceGreen_fst_left 1 m M t) ?_
        filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 0 < t)))
          self_mem_nhdsWithin] with τ hτ; exact hoff τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ t ht hτ.2.ne
  · intro hnn σ hσ hσ_nn v hv t ht
    obtain ⟨v₀, _, hv₀_int, hv₀_uniq⟩ := existsUnique_isSimplePiecewiseSolution
      zero_lt_one le_rfl hmM hσ
    rw [hv₀_uniq v hv ht, hv₀_int t ht, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (hnn t ht s (Ioc_subset_Icc_self hs)) (hσ_nn s (Ioc_subset_Icc_self hs))

/-- Characterization of positivity-preserving piecewise-constant problems on `[0, 1]`:
for `m + M ≠ 0`, every nonnegative `σ ∈ L¹([0, 1])` yields a nonnegative solution `v ≥ 0` on
`[0, 1]` iff `(0 ≠ -m ∧ -m < M ∧ M ≤ m / (exp m - 1)) ∨ (0 = -m ∧ 0 < M ∧ M ≤ 1)`. -/
theorem lemcomproba {m M : ℝ} (hmM : m + M ≠ 0) :
    (∀ σ : ℝ → ℝ, IntegrableOn σ (Icc 0 1) → (∀ s ∈ Icc 0 1, 0 ≤ σ s) →
      ∀ v : ℝ → ℝ, IsSimplePiecewiseSolution 1 m M σ v → ∀ t ∈ Icc 0 1, 0 ≤ v t) ↔
    (0 ≠ -m ∧ -m < M ∧ M ≤ m / (Real.exp m - 1)) ∨ (0 = -m ∧ 0 < M ∧ M ≤ 1) := by
  rw [isSimplePiecewiseSolution_nonneg_iff_green_nonneg hmM,
    simplePieceGreen_nonneg_iff zero_lt_one le_rfl hmM]
  simp only [mul_one, one_div, inv_one, ne_eq, neg_eq_zero, eq_comm]

end

end Papers.arxiv_2501_11652
