module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2512_02745.CosMethod1D

import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# $L^2$ Convergence of the One-Dimensional COS Method under COS-Admissibility

This module formalizes the one-dimensional $L^2(\mathbb{R})$ convergence theorem from Section 2
of Wang, Shen, and Fang (`arXiv:2512.02745v1`): if $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
is COS-admissible, then the $L^2(\mathbb{R})$ error of the truncated COS approximation $f_1^N$ on
$[-L, L]$ satisfies
$$\lim_{L \to \infty} \limsup_{N \to \infty} \|f - f_1^N\|_{L^2(\mathbb{R})} = 0.$$
All proofs rely strictly on standard Lean axioms.

## Main declarations

* `cosApproxTrunc_memLp_two`: square-integrability of the truncated COS approximation $f_1^N$ on
  $[-L, L]$ for $L > 0$.
* `cosApproxTrunc_L2_error_isBoundedUnder`: eventual boundedness in $N$ of the $L^2(\mathbb{R})$
  error for COS-admissible $f$, guarding `Filter.limsup` in `ℝ`.
* `cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D`: asymptotic $L^2(\mathbb{R})$ convergence
  $\lim_{L \to \infty} \limsup_{N \to \infty} \sqrt{\int_{\mathbb{R}} (f - f_1^N)^2} = 0$ for
  $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ satisfying `IsCosAdmissible1D f`.
* `cosApproxTrunc_tendsto_eLpNorm_two_of_isCosAdmissible1D`,
  `cosApproxTrunc_tendsto_ennreal_eLpNorm_two_of_isCosAdmissible1D`: companion formulations stated
  in terms of `(eLpNorm ... 2 volume).toReal` and extended-real `eLpNorm ... 2 volume : ℝ≥0∞`.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 2):
  * Theorem 1 (lines 125–130): `cosApproxTrunc_memLp_two`,
    `cosApproxTrunc_L2_error_isBoundedUnder`,
    `cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D`,
    `cosApproxTrunc_tendsto_eLpNorm_two_of_isCosAdmissible1D`,
    `cosApproxTrunc_tendsto_ennreal_eLpNorm_two_of_isCosAdmissible1D`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2512_02745

private def natToFin1Equiv : ℕ ≃ (Fin 1 → ℕ) where
  toFun k _ := k
  invFun κ := κ 0
  left_inv _ := rfl
  right_inv κ := funext fun i ↦ by fin_cases i; rfl

private def cosUnitWeight (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) else (Real.sqrt 2)⁻¹

private lemma cosUnitWeight_mul_normFactor (k : ℕ) :
    cosUnitWeight k * (if k = 0 then (1 : ℝ) else Real.sqrt 2) =
      if k = 0 then (1 / 2 : ℝ) else 1 := by
  dsimp only [cosUnitWeight]
  split_ifs with hk
  · ring
  · exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)

private lemma two_mul_cosUnitWeight_sq (L : ℝ) (hL : 0 < L) (k : ℕ) (r : ℝ) :
    2 * L * (cosUnitWeight k * ((2 / (L - -L)) * r)) ^ 2 =
      (if k = 0 then 1 / (2 * L) else 1 / L) * r ^ 2 := by
  have h2L : L - -L = 2 * L := by ring
  rw [h2L]
  dsimp only [cosUnitWeight]
  split_ifs with hk
  · field_simp [hL.ne']
  · have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
    rw [mul_pow, hsq]
    field_simp [hL.ne']

private def cosApproxUnitLp (f : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube 1)) :=
  ∑ k ∈ Finset.range N,
    (cosUnitWeight k * cosCharApproxCoeff f (-L) L k) •
      SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)

private lemma ae_ball_range {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : ℕ → α → Prop}
    (hP : ∀ k : ℕ, ∀ᵐ x ∂μ, P k x) (N : ℕ) :
    ∀ᵐ x ∂μ, ∀ k ∈ Finset.range N, P k x := by
  induction N with
  | zero => exact Filter.Eventually.of_forall fun _ _ hk ↦ absurd hk (Finset.notMem_empty _)
  | succ n ih =>
    filter_upwards [ih, hP n] with x hx hxn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
    · exact hx k (Finset.mem_range.mpr hlt)
    · exact hxn

private lemma coeFn_cosApproxUnitLp (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ⇑(cosApproxUnitLp f L N) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube 1)]
      fun u ↦ cosApproxTrunc f (-L) L N (toUnitCube1D (-L) L u) := by
  dsimp only [cosApproxUnitLp]
  have hsum := Lp.coeFn_finsetSum (Finset.range N)
    (fun k ↦ (cosUnitWeight k * cosCharApproxCoeff f (-L) L k) •
      SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k))
  have hmodes : ∀ k : ℕ,
      ∀ᵐ u ∂volume.restrict (SpectralBarron.unitOpenCube 1),
        ((cosUnitWeight k * cosCharApproxCoeff f (-L) L k) •
          SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)) u =
        (cosUnitWeight k * cosCharApproxCoeff f (-L) L k) *
          SpectralBarron.normCosineMode (fun _ ↦ k) u := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (cosUnitWeight k * cosCharApproxCoeff f (-L) L k)
        (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)),
      SpectralBarron.coeFn_cosineHilbertBasis (d := 1) (fun _ ↦ k)] with u hu1 hu2
    rw [hu1, Pi.smul_apply, smul_eq_mul, hu2]
  have hall := ae_ball_range hmodes N
  have hmem_cube : ∀ᵐ u ∂volume.restrict (SpectralBarron.unitOpenCube 1),
      u ∈ SpectralBarron.unitOpenCube 1 :=
    ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube 1).measurableSet
  filter_upwards [hsum, hall, hmem_cube] with u hu_sum hu_all hu_mem
  rw [hu_sum, Finset.sum_apply]
  have hu0 : u 0 ∈ Ioo (0 : ℝ) 1 := (SpectralBarron.mem_unitOpenCube_iff.mp hu_mem) 0
  have hto_mem : toUnitCube1D (-L) L u ∈ Icc (-L) L := by
    rw [toUnitCube1D_def, mem_Icc]
    exact ⟨by nlinarith [hu0.1, hL], by nlinarith [hu0.2, hL]⟩
  rw [cosApproxTrunc_of_mem N hto_mem]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hu_all k hk, SpectralBarron.normCosineMode_eq_prod]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, toUnitCube1D_def]
  have harg : Real.pi * (k : ℝ) * u 0 =
      (k : ℝ) * Real.pi * ((-L + 2 * L * u 0 - -L) / (L - -L)) := by
    have h2L : L - -L = 2 * L := by ring
    rw [h2L]
    field_simp [hL.ne']
    ring
  rw [harg]
  have hfactor_eq : cosUnitWeight k * cosCharApproxCoeff f (-L) L k *
      ((if k = 0 then (1 : ℝ) else Real.sqrt 2) *
        Real.cos ((k : ℝ) * Real.pi * ((-L + 2 * L * u 0 - -L) / (L - -L)))) =
      (cosUnitWeight k * (if k = 0 then (1 : ℝ) else Real.sqrt 2)) *
        cosCharApproxCoeff f (-L) L k *
        Real.cos ((k : ℝ) * Real.pi * ((-L + 2 * L * u 0 - -L) / (L - -L))) := by ring
  rw [hfactor_eq, cosUnitWeight_mul_normFactor]

/-- Square-integrability of the truncated COS approximation `cosApproxTrunc f (-L) L N` on `ℝ`
for `0 < L`. -/
theorem cosApproxTrunc_memLp_two (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (N : ℕ) :
    MemLp (cosApproxTrunc f (-L) L N) 2 volume := by
  have hunit_lp : MemLp (fun u ↦ cosApproxTrunc f (-L) L N (toUnitCube1D (-L) L u)) 2
      (volume.restrict (SpectralBarron.unitOpenCube 1)) :=
    (Lp.memLp (cosApproxUnitLp f L N)).ae_eq (coeFn_cosApproxUnitLp f hL N)
  have hpull : MemLp (fun x ↦ cosApproxTrunc f (-L) L N
        (toUnitCube1D (-L) L (fromUnitCube1D (-L) L x))) 2
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo (-L) (-L + 2 * L))) :=
    hunit_lp.comp_measurePreserving (measurePreserving_fromUnitCube1D (a := -L) hL)
  have hcomp_eq : (fun x ↦ cosApproxTrunc f (-L) L N
        (toUnitCube1D (-L) L (fromUnitCube1D (-L) L x))) = cosApproxTrunc f (-L) L N := by
    ext x
    rw [toUnitCube1D_fromUnitCube1D hL]
  rw [hcomp_eq] at hpull
  have hscale := hpull.smul_measure (ENNReal.ofReal_ne_top (r := 2 * L))
  have h2L_pos : 0 < 2 * L := by positivity
  rw [smul_smul, ← ENNReal.ofReal_mul h2L_pos.le, mul_inv_cancel₀ h2L_pos.ne', ENNReal.ofReal_one,
    one_smul, show -L + 2 * L = L by ring] at hscale
  have hrestrict_icc : MemLp (cosApproxTrunc f (-L) L N) 2 (volume.restrict (Icc (-L) L)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hscale
  have hind : (Icc (-L) L).indicator (cosApproxTrunc f (-L) L N) = cosApproxTrunc f (-L) L N := by
    ext x
    by_cases hx : x ∈ Icc (-L) L
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, cosApproxTrunc_of_notMem N hx]
  rw [← hind]
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hrestrict_icc

private lemma memLp_restrict_Icc_symm {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) (L : ℝ) :
    MemLp f 2 (volume.restrict (Icc (-L) (-L + 2 * L))) := by
  have h : -L + 2 * L = L := by ring
  rw [h]
  exact hf2.restrict (Icc (-L) L)

private def unitRescaledLp (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (hf2 : MemLp f 2 volume) :
    Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube 1)) :=
  (memLp_rescaleToUnit1D hL (memLp_restrict_Icc_symm hf2 L)).toLp
    (fun u ↦ f (toUnitCube1D (-L) L u))

private def cosExactProjUnitLp (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (hf2 : MemLp f 2 volume)
    (N : ℕ) : Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube 1)) :=
  ∑ k ∈ Finset.range N,
    (inner ℝ (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)) (unitRescaledLp f hL hf2)) •
      SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)

private lemma inner_cosineHilbertBasis_eq_weight_mul_exactCoeff {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf2 : MemLp f 2 volume) (k : ℕ) :
    inner ℝ (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)) (unitRescaledLp f hL hf2) =
      cosUnitWeight k * cosExactCoeff f (-L) L k := by
  dsimp only [unitRescaledLp]
  rw [L2.inner_def]
  have h1 := SpectralBarron.coeFn_cosineHilbertBasis (d := 1) (fun _ ↦ k)
  have h2 := (memLp_rescaleToUnit1D hL (memLp_restrict_Icc_symm hf2 L)).coeFn_toLp
  have hae : (fun u ↦ inner ℝ (SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k) u)
        ((memLp_rescaleToUnit1D hL (memLp_restrict_Icc_symm hf2 L)).toLp
          (fun u ↦ f (toUnitCube1D (-L) L u)) u)) =ᵐ[
      volume.restrict (SpectralBarron.unitOpenCube 1)]
      fun u ↦ (if k = 0 then 1 else Real.sqrt 2) *
        (f (toUnitCube1D (-L) L u) *
          Real.cos ((k : ℝ) * Real.pi * ((toUnitCube1D (-L) L u - -L) / (L - -L)))) := by
    filter_upwards [h1, h2] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, conj_trivial, SpectralBarron.normCosineMode_eq_prod]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, toUnitCube1D_def]
    have h2L : L - -L = 2 * L := by ring
    have harg : Real.pi * (k : ℝ) * u 0 =
        (k : ℝ) * Real.pi * ((-L + 2 * L * u 0 - -L) / (L - -L)) := by
      rw [h2L]; field_simp [hL.ne']; ring
    rw [harg]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_rescaleToUnit1D_eq
      (fun x ↦ f x * Real.cos ((k : ℝ) * Real.pi * ((x - -L) / (L - -L)))) hL,
    show -L + 2 * L = L by ring, cosExactCoeff_def]
  have h2L : L - -L = 2 * L := by ring
  rw [h2L]
  dsimp only [cosUnitWeight]
  split_ifs with hk
  · field_simp [hL.ne']
  · have hsqrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
            rw [Real.mul_self_sqrt zero_le_two]
        _ = Real.sqrt 2 := inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr zero_lt_two) _
    rw [← hsqrt]
    field_simp [hL.ne']
    rw [Real.sq_sqrt zero_le_two]

private lemma orthonormal_norm_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} (hv : Orthonormal ℝ v) (c : ℕ → ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, c k • v k‖ ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hv,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left (Finset.mem_range.mp hk), sq]

private lemma setIntegral_Icc_sub_cosApproxTrunc_sq_eq {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∫ x in Icc (-L) L, (f x - cosApproxTrunc f (-L) L N x) ^ 2 =
      2 * L * ‖unitRescaledLp f hL hf2 - cosExactProjUnitLp f hL hf2 N‖ ^ 2 +
      ∑ k ∈ Finset.range N, (if k = 0 then 1 / (2 * L) else 1 / L) *
        (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 := by
  let gLp := unitRescaledLp f hL hf2
  let v : ℕ → Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube 1)) :=
    fun k ↦ SpectralBarron.cosineHilbertBasis 1 (fun _ ↦ k)
  have hv_orth : Orthonormal ℝ v :=
    (SpectralBarron.cosineHilbertBasis 1).orthonormal.comp natToFin1Equiv natToFin1Equiv.injective
  let projN := cosExactProjUnitLp f hL hf2 N
  let approxN := cosApproxUnitLp f L N
  have hint_eq : ∫ x in Icc (-L) L, (f x - cosApproxTrunc f (-L) L N x) ^ 2 =
      2 * L * ‖gLp - approxN‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun u ↦ inner ℝ ((gLp - approxN) u) ((gLp - approxN) u)) =ᵐ[
        volume.restrict (SpectralBarron.unitOpenCube 1)]
        fun u ↦ (f (toUnitCube1D (-L) L u) -
          cosApproxTrunc f (-L) L N (toUnitCube1D (-L) L u)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub gLp approxN,
        (memLp_rescaleToUnit1D hL (memLp_restrict_Icc_symm hf2 L)).coeFn_toLp,
        coeFn_cosApproxUnitLp f hL N] with u hu_sub hu_g hu_a
      rw [hu_sub, Pi.sub_apply]
      dsimp only [gLp, unitRescaledLp, approxN]
      rw [hu_g, hu_a, RCLike.inner_apply, conj_trivial, sq]
    rw [integral_congr_ae hae,
      setIntegral_rescaleToUnit1D_eq (fun x ↦ (f x - cosApproxTrunc f (-L) L N x) ^ 2) hL,
      show -L + 2 * L = L by ring]
    field_simp [hL.ne']
  have hdiff_sum : projN - approxN =
      ∑ k ∈ Finset.range N,
        (cosUnitWeight k * (cosExactCoeff f (-L) L k - cosCharApproxCoeff f (-L) L k)) • v k := by
    dsimp only [projN, cosExactProjUnitLp, approxN, cosApproxUnitLp, v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_cosineHilbertBasis_eq_weight_mul_exactCoeff hL hf2 k, ← sub_smul, mul_sub]
  have horth_rem : ∀ m ∈ Finset.range N, inner ℝ (gLp - projN) (v m) = 0 := by
    intro m hm
    have hproj_eq : projN = ∑ k ∈ Finset.range N, (inner ℝ (v k) gLp) • v k := rfl
    rw [inner_sub_left, hproj_eq, sum_inner]
    simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp hv_orth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', ite_eq_left hm, real_inner_comm (v m) gLp, sub_self]
  have horth_diff : inner ℝ (gLp - projN) (projN - approxN) = 0 := by
    rw [hdiff_sum, inner_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [real_inner_smul_right, horth_rem m hm, mul_zero]
  have hpyth : ‖gLp - approxN‖ ^ 2 = ‖gLp - projN‖ ^ 2 + ‖projN - approxN‖ ^ 2 := by
    have hsplit : gLp - approxN = (gLp - projN) + (projN - approxN) := by abel
    rw [hsplit, norm_add_sq_real, horth_diff, mul_zero, add_zero]
  have hab : (-L : ℝ) ≠ L := by linarith
  have hnorm_diff : 2 * L * ‖projN - approxN‖ ^ 2 =
      ∑ k ∈ Finset.range N, (if k = 0 then 1 / (2 * L) else 1 / L) *
        (∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 := by
    rw [hdiff_sum, orthonormal_norm_sum_sq hv_orth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff : cosExactCoeff f (-L) L k - cosCharApproxCoeff f (-L) L k =
        -(cosCharApproxCoeff f (-L) L k - cosExactCoeff f (-L) L k) := by ring
    rw [hcoeff, mul_neg, neg_sq, cosCharApproxCoeff_sub_cosExactCoeff hab hf1 k,
      two_mul_cosUnitWeight_sq L hL k]
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc.compl fun x _ ↦ ?_
    congr 2
    have h2L : L - -L = 2 * L := by ring
    rw [h2L]
    ring
  rw [hint_eq, hpyth, mul_add, hnorm_diff]

private lemma tendsto_proj_error_sq_zero {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) {L : ℝ}
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ 2 * L * ‖unitRescaledLp f hL hf2 - cosExactProjUnitLp f hL hf2 N‖ ^ 2)
      atTop (𝓝 0) := by
  let gLp := unitRescaledLp f hL hf2
  let b := SpectralBarron.cosineHilbertBasis 1
  have hhas : HasSum (fun k : ℕ ↦ (inner ℝ (b (fun _ ↦ k)) gLp) • b (fun _ ↦ k)) gLp := by
    have hrepr := natToFin1Equiv.hasSum_iff.mpr (b.hasSum_repr gLp)
    refine hrepr.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def, natToFin1Equiv]
    rw [b.repr_apply_apply]
    rfl
  have htend_sum : Tendsto (cosExactProjUnitLp f hL hf2) atTop (𝓝 gLp) := hhas.tendsto_sum_nat
  have htend_sub : Tendsto (fun N : ℕ ↦ gLp - cosExactProjUnitLp f hL hf2 N) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := gLp)).sub htend_sum
    rwa [sub_self] at h
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖gLp - cosExactProjUnitLp f hL hf2 N‖) atTop (𝓝 0) := by
    have h := htend_sub.norm
    rwa [norm_zero] at h
  have htend_sq :
      Tendsto (fun N : ℕ ↦ ‖gLp - cosExactProjUnitLp f hL hf2 N‖ ^ 2) atTop (𝓝 0) := by
    have h := htend_norm.pow 2
    rwa [zero_pow (by norm_num)] at h
  have hmul := htend_sq.const_mul (2 * L)
  rwa [mul_zero] at hmul

private lemma tendsto_L2_error_of_summable {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) {L : ℝ} (hL : 0 < L) (hsum : SummableCosTailEnergy1D f L) :
    ∃ c : ℝ, 0 ≤ c ∧
      c ≤ Real.sqrt ((∫ x in (Icc (-L) L)ᶜ, f x ^ 2) + cosTailEnergy1D f L) ∧
      Tendsto (fun N : ℕ ↦ Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2))
        atTop (𝓝 c) := by
  let tailSq : ℝ := ∫ x in (Icc (-L) L)ᶜ, f x ^ 2
  let projErr : ℕ → ℝ := fun N ↦
    2 * L * ‖unitRescaledLp f hL hf2 - cosExactProjUnitLp f hL hf2 N‖ ^ 2
  let Ik : ℕ → ℝ := fun k ↦
    ∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))
  let termW : ℕ → ℝ := fun k ↦ (if k = 0 then 1 / (2 * L) else 1 / L) * (Ik k) ^ 2
  let termB : ℕ → ℝ := fun k ↦ (1 / L) * (Ik k) ^ 2
  have hsumB : Summable termB := summableCosTailEnergy1D_iff.mp hsum
  have hfull_eq : ∀ N : ℕ,
      ∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2 =
        tailSq + projErr N + ∑ k ∈ Finset.range N, termW k := by
    intro N
    have hd : MemLp (fun x ↦ f x - cosApproxTrunc f (-L) L N x) 2 volume :=
      hf2.sub (cosApproxTrunc_memLp_two f hL N)
    have hsplit := integral_add_compl (s := Icc (-L) L) measurableSet_Icc hd.integrable_sq
    rw [← hsplit]
    have hcompl : ∫ x in (Icc (-L) L)ᶜ, (f x - cosApproxTrunc f (-L) L N x) ^ 2 = tailSq := by
      refine setIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ ?_
      rw [cosApproxTrunc_of_notMem N hx, sub_zero]
    rw [hcompl, setIntegral_Icc_sub_cosApproxTrunc_sq_eq hf1 hf2 hL N]
    ring
  have htermW_nn : ∀ k : ℕ, 0 ≤ termW k := fun k ↦ by
    dsimp only [termW]
    refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs <;> positivity
  have htermW_le : ∀ k : ℕ, termW k ≤ termB k := fun k ↦ by
    dsimp only [termW, termB]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs
    · exact div_le_div_of_nonneg_left zero_le_one hL (by linarith)
    · exact le_rfl
  have hsumW : Summable termW := Summable.of_nonneg_of_le htermW_nn htermW_le hsumB
  have htend_W :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, termW k) atTop (𝓝 (∑' k, termW k)) :=
    hsumW.hasSum.tendsto_sum_nat
  have htend_proj : Tendsto projErr atTop (𝓝 0) := tendsto_proj_error_sq_zero hf2 hL
  have htend_inside : Tendsto (fun N : ℕ ↦ ∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2)
      atTop (𝓝 (tailSq + ∑' k, termW k)) := by
    simp_rw [hfull_eq]
    have h1 := ((tendsto_const_nhds (x := tailSq)).add htend_proj).add htend_W
    rwa [add_zero] at h1
  have htend_sqrt : Tendsto
      (fun N : ℕ ↦ Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2))
      atTop (𝓝 (Real.sqrt (tailSq + ∑' k, termW k))) :=
    (Real.continuous_sqrt.tendsto _).comp htend_inside
  have htsum_le : ∑' k, termW k ≤ cosTailEnergy1D f L := by
    rw [cosTailEnergy1D_def]
    exact Summable.tsum_le_tsum htermW_le hsumW hsumB
  refine ⟨Real.sqrt (tailSq + ∑' k, termW k), Real.sqrt_nonneg _,
    Real.sqrt_le_sqrt (by dsimp only [tailSq]; linarith), htend_sqrt⟩

private lemma tendsto_setIntegral_compl_Icc_sq_zero {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    Tendsto (fun L : ℝ ↦ ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) atTop (𝓝 0) := by
  have hsq_int : Integrable (fun x : ℝ ↦ f x ^ 2) volume := hf2.integrable_sq
  have heq : (fun L : ℝ ↦ ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) =
      fun L : ℝ ↦ ∫ x : ℝ, (Icc (-L) L)ᶜ.indicator (fun y ↦ f y ^ 2) x := by
    ext L
    exact (integral_indicator measurableSet_Icc.compl).symm
  rw [heq, ← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ f x ^ 2)
    (Filter.Eventually.of_forall fun L ↦ hsq_int.aestronglyMeasurable.indicator
      measurableSet_Icc.compl)
    (Filter.Eventually.of_forall fun L ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    hsq_int (Filter.Eventually.of_forall fun x ↦ ?_)
  · refine (norm_indicator_le_norm_self (fun y ↦ f y ^ 2) x).trans ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |x|] with L hL
    have hx_mem : x ∈ Icc (-L) L := by
      rw [mem_Icc]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    symm
    exact indicator_of_notMem (not_not_intro hx_mem) _

/-- For COS-admissible $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the $L^2(\mathbb{R})$ error
sequence in $N$ is eventually bounded above (and convergent) for all sufficiently large $L$,
guarding `Filter.limsup` in `ℝ`. -/
theorem cosApproxTrunc_L2_error_isBoundedUnder {f : ℝ → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hadm : IsCosAdmissible1D f) :
    ∀ᶠ L : ℝ in atTop,
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (isCosAdmissible1D_iff.mp hadm).2.1] with L hL hsum
  obtain ⟨_, _, _, htend⟩ := tendsto_L2_error_of_summable hf1 hf2 hL hsum
  exact htend.isBoundedUnder_le

/-- Asymptotic $L^2(\mathbb{R})$ convergence of the truncated COS approximation $f_1^N$ on
$[-L, L]$ for COS-admissible $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D {f : ℝ → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hadm : IsCosAdmissible1D f) :
    Tendsto (fun L : ℝ ↦
        Filter.limsup (fun N : ℕ ↦
          Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2)) atTop)
      atTop (𝓝 0) := by
  obtain ⟨_, hsumm, hB⟩ := isCosAdmissible1D_iff.mp hadm
  have htail : Tendsto (fun L : ℝ ↦ ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) atTop (𝓝 0) :=
    tendsto_setIntegral_compl_Icc_sq_zero hf2
  have hsum_zero : Tendsto
      (fun L : ℝ ↦ Real.sqrt ((∫ x in (Icc (-L) L)ᶜ, f x ^ 2) + cosTailEnergy1D f L))
      atTop (𝓝 0) := by
    have hadd : Tendsto (fun L : ℝ ↦ (∫ x in (Icc (-L) L)ᶜ, f x ^ 2) + cosTailEnergy1D f L)
        atTop (𝓝 0) := by
      have h := htail.add hB
      rwa [add_zero] at h
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hadd
    rwa [Real.sqrt_zero] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hsum
    obtain ⟨c, hc_nn, _, htend⟩ := tendsto_L2_error_of_summable hf1 hf2 hL hsum
    rwa [htend.limsup_eq]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hsum
    obtain ⟨_, _, hc_le, htend⟩ := tendsto_L2_error_of_summable hf1 hf2 hL hsum
    rwa [htend.limsup_eq]

private lemma eLpNorm_two_toReal_eq_sqrt_integral_sq {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    (eLpNorm g 2 volume).toReal = Real.sqrt (∫ x : ℝ, g x ^ 2) := by
  rw [← Lp.norm_toLp g hg, ← Real.sqrt_sq (norm_nonneg (hg.toLp g))]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

/-- Companion $L^2(\mathbb{R})$ convergence statement expressed via `MeasureTheory.eLpNorm` for
COS-admissible $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem cosApproxTrunc_tendsto_eLpNorm_two_of_isCosAdmissible1D {f : ℝ → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hadm : IsCosAdmissible1D f) :
    Tendsto (fun L : ℝ ↦
        Filter.limsup (fun N : ℕ ↦
          (eLpNorm (fun x ↦ f x - cosApproxTrunc f (-L) L N x) 2 volume).toReal) atTop)
      atTop (𝓝 0) := by
  refine (cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D hf1 hf2 hadm).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  congr 1
  ext N
  exact (eLpNorm_two_toReal_eq_sqrt_integral_sq
    (hf2.sub (cosApproxTrunc_memLp_two f hL N))).symm

/-- Extended-real `ℝ≥0∞` $L^2(\mathbb{R})$ convergence statement via `MeasureTheory.eLpNorm`
(where `Filter.limsup` lives in the complete lattice `ℝ≥0∞` without boundedness side conditions). -/
theorem cosApproxTrunc_tendsto_ennreal_eLpNorm_two_of_isCosAdmissible1D {f : ℝ → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hadm : IsCosAdmissible1D f) :
    Tendsto (fun L : ℝ ↦
        Filter.limsup (fun N : ℕ ↦
          eLpNorm (fun x ↦ f x - cosApproxTrunc f (-L) L N x) 2 volume) atTop)
      atTop (𝓝 0) := by
  have hreal := cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D hf1 hf2 hadm
  have hofReal : Tendsto (fun L : ℝ ↦ ENNReal.ofReal (Filter.limsup (fun N : ℕ ↦
      Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2)) atTop)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine hofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), (isCosAdmissible1D_iff.mp hadm).2.1] with L hL hsum
  obtain ⟨c, _, _, htend⟩ := tendsto_L2_error_of_summable hf1 hf2 hL hsum
  rw [htend.limsup_eq]
  have htend_enn : Tendsto (fun N : ℕ ↦
      eLpNorm (fun x ↦ f x - cosApproxTrunc f (-L) L N x) 2 volume)
      atTop (𝓝 (ENNReal.ofReal c)) := by
    have hcomp : Tendsto (fun N : ℕ ↦ ENNReal.ofReal
        (Real.sqrt (∫ x : ℝ, (f x - cosApproxTrunc f (-L) L N x) ^ 2)))
        atTop (𝓝 (ENNReal.ofReal c)) :=
      (ENNReal.continuous_ofReal.tendsto c).comp htend
    refine hcomp.congr fun N ↦ ?_
    have hd : MemLp (fun x ↦ f x - cosApproxTrunc f (-L) L N x) 2 volume :=
      hf2.sub (cosApproxTrunc_memLp_two f hL N)
    rw [← eLpNorm_two_toReal_eq_sqrt_integral_sq hd, ENNReal.ofReal_toReal hd.eLpNorm_ne_top]
  exact htend_enn.limsup_eq.symm

end Papers.arxiv_2512_02745
