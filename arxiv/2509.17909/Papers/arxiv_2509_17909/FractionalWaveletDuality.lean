module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.SchwartzYSpaces

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Continuity of the Fractional Wavelet Transform

This module formalizes Repaired Theorem 4.1 of Section 4.1 (*Continuity
theorems for the FRWT of distributions*) of Snježana Maksimović, *Asymptotic results for the
distributional fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`) under
standard Lean axioms, together with the repaired spaces and operators documented in
`README.md#formalization-notes`. The flat-submodule bridge and radial-weight operators
(`schwartzYPlusToYCLM`, `schwartzYToPlusCLM`, `rpowMulYCLM`) live in
`Papers.arxiv_2509_17909.SchwartzYSpaces`, while Theorems 4.2–4.4 (`\label{wte2}`, dual
pairings, and distributional inversion `\label{ivw}`) live in
`Papers.arxiv_2509_17909.FractionalWaveletInversion` and
`Papers.arxiv_2509_17909.FractionalWaveletDistInversion`.

## Main declarations

* **Operator building blocks**: `chirpLizorkinToLizorkinCLM`, `lizorkinToPsiSymmCLM`, and
  `chirpMultYCLM`.
* **Repaired Theorem 4.1**: `frwtFullSchwartzCLM` and `frwtSchwartzCLM`
  establishing continuity (for `Real.sin α ≠ 0` and `g ∈ SchwartzMap.lizorkinSubmodule ℝ`) of
  `W_g^α` on `chirpLizorkinSubmodule α` into `schwartzYSubmodule` and `schwartzYPlusSubmodule`,
  together with the joint `(g, f)` continuity theorems `continuous_frwtFullSchwartzCLM` and
  `continuous_frwtSchwartzCLM`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.1 (Theorem 4.1 `\label{wte1}`, lines 354–361).

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2509_17909/Errata.lean`, and
`Papers/arxiv_2509_17909/ErrataWavelet.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform LineDeriv NNReal RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Repaired Theorem 4.1: FRWT continuity on `chirpLizorkinSubmodule` -/

/-- Inclusion `chirpLizorkinSubmodule α →L[ℂ] SchwartzMap.lizorkinSubmodule ℝ` via `chirpCLM`,
guarded by `Real.sin α ≠ 0`. -/
def chirpLizorkinToLizorkinCLM (α : ℝ) (_hsin : Real.sin α ≠ 0) :
    chirpLizorkinSubmodule α →L[ℂ] SchwartzMap.lizorkinSubmodule ℝ where
  toFun f := ⟨chirpCLM (frftCot α) (f : 𝓢(ℝ, ℂ)), mem_chirpLizorkinSubmodule_iff.mp f.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c _ := Subtype.ext (map_smul _ c _)
  cont := ((chirpCLM (frftCot α)).continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem chirpLizorkinToLizorkinCLM_apply_coe (α : ℝ) (_hsin : Real.sin α ≠ 0)
    (f : chirpLizorkinSubmodule α) :
    ((chirpLizorkinToLizorkinCLM α _hsin f : SchwartzMap.lizorkinSubmodule ℝ) : 𝓢(ℝ, ℂ)) =
      chirpCLM (frftCot α) (f : 𝓢(ℝ, ℂ)) := by
  rw [chirpLizorkinToLizorkinCLM]; rfl

/-- Symmetric Fourier transform `SchwartzMap.lizorkinSubmodule ℝ →L[ℂ]
SchwartzMap.psiSubmodule ℝ`. -/
def lizorkinToPsiSymmCLM :
    SchwartzMap.lizorkinSubmodule ℝ →L[ℂ] SchwartzMap.psiSubmodule ℝ where
  toFun F := ⟨fourierSymmCLM (F : 𝓢(ℝ, ℂ)),
    mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp F.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c _ := Subtype.ext (map_smul _ c _)
  cont := (fourierSymmCLM.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem lizorkinToPsiSymmCLM_apply_coe (F : SchwartzMap.lizorkinSubmodule ℝ) :
    ((lizorkinToPsiSymmCLM F : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) =
      fourierSymmCLM (F : 𝓢(ℝ, ℂ)) := by
  rw [lizorkinToPsiSymmCLM]; rfl

private theorem hasTemperateGrowth_chirp_fst (c : ℝ) :
    (fun p : ℝ × ℝ ↦ chirpFun c p.1).HasTemperateGrowth :=
  (hasTemperateGrowth_chirpFun c).comp (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth

/-- Multiplication on `schwartzYSubmodule` by `p ↦ chirpFun c p.1`. -/
def chirpMultYCLM (c : ℝ) : schwartzYSubmodule →L[ℂ] schwartzYSubmodule where
  toFun Φ :=
    ⟨SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦ chirpFun c p.1) (Φ : 𝓢(ℝ × ℝ, ℂ)), by
      have hΦ : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {p : ℝ × ℝ | p.2 = 0} := by
        simpa only [schwartzYSubmodule_def] using Φ.2
      have hres := SchwartzMap.smulLeftCLM_mem_flatSubmodule (𝕜 := ℂ) (F := ℂ)
        (fun p : ℝ × ℝ ↦ chirpFun c p.1) hΦ
      simpa only [schwartzYSubmodule_def] using hres⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a _ := Subtype.ext (map_smul _ a _)
  cont := ((SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦ chirpFun c p.1)).continuous.comp
    continuous_subtype_val).subtype_mk _

@[simp]
theorem chirpMultYCLM_apply_coe (c : ℝ) (Φ : schwartzYSubmodule) (p : ℝ × ℝ) :
    ((chirpMultYCLM c Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      chirpFun c p.1 * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  rw [chirpMultYCLM]
  change SchwartzMap.smulLeftCLM ℂ (fun q : ℝ × ℝ ↦ chirpFun c q.1) (Φ : 𝓢(ℝ × ℝ, ℂ)) p = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirp_fst c), smul_eq_mul]

private theorem continuous_sum_range {α G : Type*} [TopologicalSpace α] [AddCommMonoid G]
    [TopologicalSpace G] [ContinuousAdd G] (n : ℕ) (f : ℕ → α → G)
    (hf : ∀ i ∈ Finset.range n, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ Finset.range n, f i a) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi)
      (Nat.lt_succ_self n)))).add (hf n (Finset.self_mem_range_succ n))

private def fstYCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def sndYCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def waveletPsiCoeff :
    (m : ℕ) → ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ
  | 0, 0 => ContinuousMultilinearMap.uncurry0 ℝ (ℝ × ℝ) (1 : ℂ)
  | 0, _ + 1 => 0
  | m + 1, b =>
    (if b ≤ m then ((Complex.I • fstYCLM).smulRight (waveletPsiCoeff m b)).uncurryLeft else 0) +
      (if 0 < b then (sndYCLM.smulRight (waveletPsiCoeff m (b - 1))).uncurryLeft else 0)

private theorem waveletPsiCoeff_curryLeft (m b : ℕ) :
    (waveletPsiCoeff (m + 1) b).curryLeft =
      (if b ≤ m then (Complex.I • fstYCLM).smulRight (waveletPsiCoeff m b) else 0) +
        (if 0 < b then sndYCLM.smulRight (waveletPsiCoeff m (b - 1)) else 0) := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
  dsimp [waveletPsiCoeff]
  simp only [add_apply]
  congr 1 <;> split_ifs <;> simp

private def waveletPsiInt (ψ Fhat : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ :=
  ∫ w : ℝ, Fhat w * star (ψ (p.2 * w)) * Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))

private def waveletPsiSeries (ψ Fhat : 𝓢(ℝ, ℂ)) (w : ℝ) (p : ℝ × ℝ) (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ :=
  ∑ b ∈ Finset.range (m + 1),
    (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)) *
      Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))) • waveletPsiCoeff m b

private theorem hasFDerivAt_waveletPsiSeries (ψ Fhat : 𝓢(ℝ, ℂ)) (w : ℝ) (p : ℝ × ℝ) (m : ℕ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ waveletPsiSeries ψ Fhat w q m)
      (waveletPsiSeries ψ Fhat w p (m + 1)).curryLeft p := by
  let coeff (k b : ℕ) (q : ℝ × ℝ) : ℂ :=
    Fhat w * (w : ℂ) ^ k * star (iteratedDeriv b (ψ : ℝ → ℂ) (q.2 * w)) *
      Complex.exp (Complex.I * (q.1 : ℂ) * (w : ℂ))
  have hterm (b : ℕ) :
      HasFDerivAt (fun q : ℝ × ℝ ↦ coeff m b q • waveletPsiCoeff m b)
        ((coeff (m + 1) b p • (Complex.I • fstYCLM) +
          coeff (m + 1) (b + 1) p • sndYCLM).smulRight (waveletPsiCoeff m b)) p := by
    have hexp : HasFDerivAt (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (q.1 : ℂ) * (w : ℂ)))
        ((Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ)) * (w : ℂ)) •
          (Complex.I • fstYCLM)) p := by
      have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ Complex.I * (q.1 : ℂ) * (w : ℂ))
          ((w : ℂ) • (Complex.I • fstYCLM)) p := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) fstYCLM p :=
          Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
        refine ((h1.const_smul Complex.I).smul_const (w : ℂ)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [fstYCLM, smul_eq_mul]; ring
      refine harg.cexp.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [fstYCLM]; ring
    have hpsi : HasFDerivAt (fun q : ℝ × ℝ ↦ star (iteratedDeriv b (ψ : ℝ → ℂ) (q.2 * w)))
        (((w : ℂ) * star (iteratedDeriv (b + 1) (ψ : ℝ → ℂ) (p.2 * w))) • sndYCLM) p := by
      have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 * w) (w • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [smul_eq_mul] using (hasFDerivAt_snd (p := p)).mul_const w
      have hd0 : HasDerivAt (iteratedDeriv b (ψ : ℝ → ℂ))
          (iteratedDeriv (b + 1) (ψ : ℝ → ℂ) (p.2 * w)) (p.2 * w) := by
        rw [iteratedDeriv_succ]
        exact ((ψ.smooth (b + 1)).differentiable_iteratedDeriv' b (p.2 * w)).hasDerivAt
      have hd2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
        (hd0.hasFDerivAt.comp p harg)
      refine hd2.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [sndYCLM]; ring
    have hmul := (hpsi.mul hexp).const_mul (Fhat w * (w : ℂ) ^ m)
    have hmul_eq : (fun q : ℝ × ℝ ↦ coeff m b q) =
        fun q ↦ (Fhat w * (w : ℂ) ^ m) *
          (star (iteratedDeriv b (ψ : ℝ → ℂ) (q.2 * w)) *
            Complex.exp (Complex.I * (q.1 : ℂ) * (w : ℂ))) := by
      ext q; simp only [coeff]; ring
    refine ((hmul.smul_const (waveletPsiCoeff m b)).congr_of_eventuallyEq
      (.of_forall fun q ↦ congrArg (· • waveletPsiCoeff m b) (congrFun hmul_eq q))).congr_fderiv
      ?_
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, fstYCLM, sndYCLM, coeff, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
      pow_succ, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.range (m + 1)) ↦ hterm b
  refine hsum.congr_fderiv ?_
  have hrew : (waveletPsiSeries ψ Fhat w p (m + 1)).curryLeft =
      ∑ b ∈ Finset.range (m + 2), coeff (m + 1) b p • (waveletPsiCoeff (m + 1) b).curryLeft := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
    simp [waveletPsiSeries, coeff]
  rw [hrew]
  simp_rw [waveletPsiCoeff_curryLeft, smul_add]
  rw [Finset.sum_add_distrib]
  have hsmul0 (c : ℂ) :
      c • (0 : (ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ) = 0 := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
    simp
  have h1 : (∑ b ∈ Finset.range (m + 2), coeff (m + 1) b p •
        (if b ≤ m then (Complex.I • fstYCLM).smulRight (waveletPsiCoeff m b) else 0)) =
      ∑ b ∈ Finset.range (m + 1),
        (coeff (m + 1) b p • (Complex.I • fstYCLM)).smulRight (waveletPsiCoeff m b) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.not_succ_le_self, ↓reduceIte, hsmul0, add_zero]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) h]
    refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
    simp [mul_assoc]
  have h2 : (∑ b ∈ Finset.range (m + 2), coeff (m + 1) b p •
        (if 0 < b then sndYCLM.smulRight (waveletPsiCoeff m (b - 1)) else 0)) =
      ∑ b ∈ Finset.range (m + 1),
        (coeff (m + 1) (b + 1) p • sndYCLM).smulRight (waveletPsiCoeff m b) := by
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, hsmul0, add_zero, Nat.succ_pos,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
    simp [mul_assoc]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun mv ↦ ?_
  simp [add_mul]

private theorem hasFTaylorSeriesUpToOn_waveletPsiInt (ψ Fhat : 𝓢(ℝ, ℂ)) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (waveletPsiInt ψ Fhat)
      (fun p m ↦ ∫ w : ℝ, waveletPsiSeries ψ Fhat w p m) Set.univ := by
  let bound (m : ℕ) (w : ℝ) : ℝ :=
    (∑ b ∈ Finset.range (m + 1), SchwartzMap.seminorm ℂ 0 b ψ * ‖waveletPsiCoeff m b‖) *
      (|w| ^ m * ‖Fhat w‖)
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ (bound := bound)
    ?_ ?_ ?_ ?_
  · intro p _ i _
    have hc : Continuous fun w : ℝ ↦ waveletPsiSeries ψ Fhat w p i :=
      continuous_sum_range (i + 1) _ fun b _ ↦
        ((((Fhat.continuous.mul (Complex.continuous_ofReal.pow i)).mul
          ((ψ.smooth b).continuous_iteratedDeriv' b |>.comp (continuous_const.mul continuous_id)
            |>.star)).mul (by fun_prop)).smul continuous_const)
    exact hc.aestronglyMeasurable
  · refine .of_forall fun w p _ i _ ↦ ?_
    dsimp only [waveletPsiSeries, bound]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_star,
      show Complex.I * (p.1 : ℂ) * (w : ℂ) = Complex.I * ((p.1 * w : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hψb : ‖iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)‖ ≤ SchwartzMap.seminorm ℂ 0 b ψ := by
      simpa using ψ.le_seminorm' ℂ 0 b (p.2 * w)
    calc ‖Fhat w‖ * |w| ^ i * ‖iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)‖ *
          ‖waveletPsiCoeff i b‖
        ≤ ‖Fhat w‖ * |w| ^ i * SchwartzMap.seminorm ℂ 0 b ψ * ‖waveletPsiCoeff i b‖ := by
          gcongr
      _ = SchwartzMap.seminorm ℂ 0 b ψ * ‖waveletPsiCoeff i b‖ * (|w| ^ i * ‖Fhat w‖) := by ring
  · intro i _
    have hint := Fhat.integrable_pow_mul volume i
    exact (hint.congr (.of_forall fun w ↦ by simp [Real.norm_eq_abs])).const_mul _
  · refine .of_forall fun w ↦ ⟨fun p _ ↦ ?_, fun i _ p _ ↦ ?_, fun i _ ↦ ?_⟩
    · simp [waveletPsiSeries, waveletPsiCoeff, mul_comm (Fhat w)]
    · exact (hasFDerivAt_waveletPsiSeries ψ Fhat w p i).hasFDerivWithinAt
    · refine (continuous_sum_range (i + 1) _ fun b _ ↦ ?_).continuousOn
      have hψc : Continuous fun q : ℝ × ℝ ↦
          star (iteratedDeriv b (ψ : ℝ → ℂ) (q.2 * w)) :=
        ((ψ.smooth b).continuous_iteratedDeriv' b).comp
          (continuous_snd.mul continuous_const) |>.star
      exact (((continuous_const.mul hψc).mul (by fun_prop)).smul continuous_const)

private theorem contDiff_waveletPsiInt (ψ Fhat : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ ∞ (waveletPsiInt ψ Fhat) :=
  contDiffOn_univ.mp (hasFTaylorSeriesUpToOn_waveletPsiInt ψ Fhat).contDiffOn

private theorem iteratedFDeriv_waveletPsiInt (ψ Fhat : 𝓢(ℝ, ℂ)) (m : ℕ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) p =
      ∑ b ∈ Finset.range (m + 1),
        (∫ w : ℝ, (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w))) *
          Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))) • waveletPsiCoeff m b := by
  have heq := (hasFTaylorSeriesUpToOn_waveletPsiInt ψ Fhat).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := m) (by simp) uniqueDiffOn_univ (Set.mem_univ p)
  rw [iteratedFDerivWithin_univ] at heq
  rw [← heq]
  have hint (b : ℕ) : Integrable (fun w : ℝ ↦
      (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)) *
        Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))) • waveletPsiCoeff m b) volume := by
    have hc : Continuous fun w : ℝ ↦
        (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)) *
          Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))) • waveletPsiCoeff m b :=
      ((((Fhat.continuous.mul (Complex.continuous_ofReal.pow m)).mul
        (((ψ.smooth b).continuous_iteratedDeriv' b).comp
          (continuous_const.mul continuous_id) |>.star)).mul (by fun_prop)).smul
        continuous_const)
    have hdom : Integrable (fun w : ℝ ↦
        (SchwartzMap.seminorm ℂ 0 b ψ * ‖waveletPsiCoeff m b‖) * (|w| ^ m * ‖Fhat w‖)) volume :=
      ((Fhat.integrable_pow_mul volume m).congr
        (.of_forall fun w ↦ by simp [Real.norm_eq_abs])).const_mul _
    refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_star,
      show Complex.I * (p.1 : ℂ) * (w : ℂ) = Complex.I * ((p.1 * w : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hψb : ‖iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)‖ ≤ SchwartzMap.seminorm ℂ 0 b ψ := by
      simpa using ψ.le_seminorm' ℂ 0 b (p.2 * w)
    calc ‖Fhat w‖ * |w| ^ m * ‖iteratedDeriv b (ψ : ℝ → ℂ) (p.2 * w)‖ * ‖waveletPsiCoeff m b‖
        ≤ ‖Fhat w‖ * |w| ^ m * SchwartzMap.seminorm ℂ 0 b ψ * ‖waveletPsiCoeff m b‖ := by gcongr
      _ = _ := by ring
  dsimp only [waveletPsiSeries]
  rw [integral_finsetSum _ fun b _ ↦ hint b]
  exact Finset.sum_congr rfl fun b _ ↦ integral_smul_const _ _

private theorem exists_pow_lineDeriv_bound (m r a b : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ Fhat : 𝓢(ℝ, ℂ),
        (Finset.Iic (a, b)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
            (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ r)
              (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ (w : ℂ) ^ m) Fhat)) ≤
          C * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat) := by
  let L_op : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ r).comp
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ (w : ℂ) ^ m))
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    ((Finset.Iic (a, b)).sup (schwartzSeminormFamily ℂ ℝ ℂ)).comp L_op.toLinearMap
  have hq : Continuous ⇑q :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm _).comp L_op.continuous
  obtain ⟨I, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq
  exact ⟨I, C, C.2, fun Fhat ↦ hC Fhat⟩

private theorem waveletPsiInt_term_bound (ψ : 𝓢(ℝ, ℂ)) (m k b : ℕ) (Fhat : 𝓢(ℝ, ℂ))
    (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    |x| ^ k * ‖∫ w : ℝ, (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
        Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
      ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * |ξ| ^ c *
        ∫ w : ℝ, ‖iteratedDeriv (k - c)
            ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ *
          ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ := by
  let Fhat_m : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ (w : ℂ) ^ m) Fhat
  let ψ_b : 𝓢(ℝ, ℂ) := ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ b) ψ
  let tail : 𝓢(ℝ, ℂ) := conjSchwartz (dilateCLM ξ hξ ψ_b)
  let σ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (Fhat_m : ℝ → ℂ) tail
  have htg_m : (fun w : ℝ ↦ (w : ℂ) ^ m).HasTemperateGrowth := by fun_prop
  have hσ_eq (w : ℝ) :
      σ w = Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w)) := by
    simp only [σ, SchwartzMap.smulLeftCLM_apply_apply Fhat_m.hasTemperateGrowth, tail,
      conjSchwartz_apply, dilateCLM_apply, dilateFun_apply, ψ_b, iterate_lineDerivOp_one_apply,
      Fhat_m, SchwartzMap.smulLeftCLM_apply_apply htg_m, smul_eq_mul]
    ring
  have hint_eq : (∫ w : ℝ, (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
        Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) =
      ∫ w : ℝ, σ w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) :=
    integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hσ_eq w])
  rw [hint_eq]
  refine (integral_mul_cexp_bound_of_schwartz σ k x).trans ?_
  have hσ_fun : (σ : ℝ → ℂ) = (fun w : ℝ ↦ star ((ψ_b : ℝ → ℂ) (ξ * w))) * (Fhat_m : ℝ → ℂ) := by
    ext w
    simp [σ, SchwartzMap.smulLeftCLM_apply_apply Fhat_m.hasTemperateGrowth, tail,
      dilateCLM_apply, dilateFun_apply, mul_comm]
  have hstar_cd : ContDiff ℝ ∞ (fun w : ℝ ↦ star ((ψ_b : ℝ → ℂ) (ξ * w))) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      ((ψ_b.smooth ⊤).comp (contDiff_const.mul contDiff_id))
  have h_leib (w : ℝ) : ‖iteratedDeriv k (σ : ℝ → ℂ) w‖ ≤
      ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * |ξ| ^ c *
        (‖iteratedDeriv (k - c) (Fhat_m : ℝ → ℂ) w‖ *
          ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖) := by
    rw [hσ_fun, iteratedDeriv_mul (hstar_cd.contDiffAt.of_le (by simp))
      ((Fhat_m.smooth k).contDiffAt)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      norm_iteratedDeriv_star_comp_mul (f := ψ_b) c ξ w]
    have hψbc : iteratedDeriv c (ψ_b : ℝ → ℂ) (ξ * w) =
        iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w) := by
      have hψ_fun : (ψ_b : ℝ → ℂ) = iteratedDeriv b (ψ : ℝ → ℂ) :=
        funext fun u ↦ iterate_lineDerivOp_one_apply ψ b u
      rw [hψ_fun, iteratedDeriv_comp_iteratedDeriv]
    rw [hψbc]
    exact le_of_eq (by ring)
  have hint_c (c : ℕ) : Integrable (fun w : ℝ ↦
      ‖iteratedDeriv (k - c) (Fhat_m : ℝ → ℂ) w‖ *
        ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖) volume := by
    have hF_int : Integrable (fun w : ℝ ↦
        ‖iteratedDeriv (k - c) (Fhat_m : ℝ → ℂ) w‖) volume := by
      simpa [iterate_lineDerivOp_one_apply] using
        (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ (k - c)) Fhat_m).integrable.norm
    refine (hF_int.const_mul (SchwartzMap.seminorm ℂ 0 (b + c) ψ)).mono' ?_ (.of_forall fun w ↦ ?_)
    · exact (((Fhat_m.smooth (k - c)).continuous_iteratedDeriv' (k - c)).norm.mul
        (((ψ.smooth (b + c)).continuous_iteratedDeriv' (b + c)).comp
          (continuous_const.mul continuous_id) |>.norm)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), mul_comm (SchwartzMap.seminorm ℂ 0 (b + c) ψ)]
      exact mul_le_mul_of_nonneg_left (by simpa using ψ.le_seminorm' ℂ 0 (b + c) (ξ * w))
        (norm_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (integrable_finsetSum _ fun c _ ↦ (hint_c c).const_mul _) (.of_forall h_leib)).trans_eq ?_
  rw [integral_finsetSum _ fun c _ ↦ (hint_c c).const_mul _]
  exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _

private theorem waveletPsiInt_seminorm_small (k m N : ℕ) :
    ∃ (I_ψ I_F : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ψ Fhat : 𝓢(ℝ, ℂ)), ψ ∈ SchwartzMap.psiSubmodule ℝ →
        Fhat ∈ SchwartzMap.psiSubmodule ℝ →
      ∀ (x ξ : ℝ), ξ ≠ 0 → |ξ| ≤ 1 →
        |x| ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          C * (I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) * |ξ| ^ N *
            (I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat) := by
  choose Ic Cc hCc0 hCc using fun c : ℕ ↦ exists_pow_lineDeriv_bound m (k - c) (N + 2) 0
  let I_ψ : Finset (ℕ × ℕ) := Finset.Iic (0, m + k + N)
  let I_F : Finset (ℕ × ℕ) := (Finset.range (k + 1)).biUnion Ic
  let I₀ : ℝ := ∫ w : ℝ, (1 + w ^ 2)⁻¹
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let C : ℝ := ∑ b ∈ Finset.range (m + 1), ‖waveletPsiCoeff m b‖ *
    ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (2 ^ (N + 2) * Cc c * I₀)
  refine ⟨I_ψ, I_F, C, Finset.sum_nonneg fun b _ ↦ mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun c _ ↦ by have := hCc0 c; positivity),
    fun ψ Fhat hψ _ x ξ hξ hξ1 ↦ ?_⟩
  let S_ψ : ℝ := I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
  let S_F : ℝ := I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat
  have hS_ψ0 : 0 ≤ S_ψ := apply_nonneg _ _
  have hS_F0 : 0 ≤ S_F := apply_nonneg _ _
  rw [iteratedFDeriv_waveletPsiInt]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have h_b (b : ℕ) (hb : b ∈ Finset.range (m + 1)) :
      |x| ^ k * ‖(∫ w : ℝ, (Fhat w * (w : ℂ) ^ m * star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) • waveletPsiCoeff m b‖ ≤
        ‖waveletPsiCoeff m b‖ *
          (∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (2 ^ (N + 2) * Cc c * I₀)) *
          S_ψ * |ξ| ^ N * S_F := by
    have hb_le : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [norm_smul, ← mul_assoc, mul_comm (|x| ^ k)]
    have hb_sum : |x| ^ k * ‖∫ w : ℝ, (Fhat w * (w : ℂ) ^ m *
        star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
        ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (2 ^ (N + 2) * Cc c * I₀) *
          S_ψ * |ξ| ^ N * S_F := by
      refine (waveletPsiInt_term_bound ψ m k b Fhat x hξ).trans (Finset.sum_le_sum fun c hc ↦ ?_)
      have hc_le : c ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hψ_sem : SchwartzMap.seminorm ℂ 0 (b + c + N) ψ ≤ S_ψ := by
        have hmem : (0, b + c + N) ∈ I_ψ :=
          Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩)
        rw [← SchwartzMap.schwartzSeminormFamily_apply]
        exact Seminorm.le_def.mp (Finset.le_sup hmem) ψ
      let Q : 𝓢(ℝ, ℂ) := ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ (k - c))
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat)
      have hQ_bd : (Finset.Iic (N + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q ≤ Cc c * S_F :=
        (hCc c Fhat).trans (mul_le_mul_of_nonneg_left
          (Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_biUnion_of_mem Ic hc)) Fhat)
          (hCc0 c))
      have h_int : ∫ w : ℝ, ‖iteratedDeriv (k - c)
            ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ *
            ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ ≤
          (SchwartzMap.seminorm ℂ 0 (b + c + N) ψ * (2 ^ (N + 2) * Cc c) * I₀) *
            |ξ| ^ N * S_F := by
        have hint_dom : Integrable (fun w : ℝ ↦
            (SchwartzMap.seminorm ℂ 0 (b + c + N) ψ * |ξ| ^ N *
              (2 ^ (N + 2) * (Cc c * S_F))) * (1 + w ^ 2)⁻¹) volume :=
          integrable_inv_one_add_sq.const_mul _
        refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hint_dom
          (.of_forall fun w ↦ ?_)).trans_eq ?_
        · have hψ_flat := norm_iteratedDeriv_le_seminorm_mul_pow_zero hψ (b + c) N (ξ * w)
          rw [abs_mul, mul_pow] at hψ_flat
          have hQ_w := psi_pow_mul_bound Q N w
          have hQ_eq : ‖Q w‖ = ‖iteratedDeriv (k - c)
              ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ :=
            by simp [Q, iterate_lineDerivOp_one_apply]
          rw [hQ_eq] at hQ_w
          have hpos : 0 < 1 + w ^ 2 := by positivity
          calc ‖iteratedDeriv (k - c) _ w‖ * ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖
              ≤ ‖iteratedDeriv (k - c) _ w‖ *
                  (SchwartzMap.seminorm ℂ 0 (b + c + N) ψ * (|ξ| ^ N * |w| ^ N)) := by gcongr
            _ = (SchwartzMap.seminorm ℂ 0 (b + c + N) ψ * |ξ| ^ N) *
                  ((1 + w ^ 2) * |w| ^ N * ‖iteratedDeriv (k - c) _ w‖) * (1 + w ^ 2)⁻¹ := by
                  field_simp [hpos.ne']
            _ ≤ (SchwartzMap.seminorm ℂ 0 (b + c + N) ψ * |ξ| ^ N) *
                  (2 ^ (N + 2) * (Cc c * S_F)) * (1 + w ^ 2)⁻¹ := by
                  have hQ_w' : (1 + w ^ 2) * |w| ^ N * ‖iteratedDeriv (k - c) _ w‖ ≤
                      2 ^ (N + 2) * (Cc c * S_F) :=
                    hQ_w.trans (mul_le_mul_of_nonneg_left hQ_bd (by positivity))
                  gcongr
        · rw [integral_const_mul]; dsimp [I₀]; ring
      have hξc : |ξ| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ1
      have h_int' : ∫ w : ℝ, ‖iteratedDeriv (k - c)
            ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ *
            ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ ≤
          (S_ψ * (2 ^ (N + 2) * Cc c) * I₀) * |ξ| ^ N * S_F :=
        h_int.trans (by have := hCc0 c; gcongr)
      calc (k.choose c : ℝ) * |ξ| ^ c * ∫ w : ℝ, _
          ≤ (k.choose c : ℝ) * 1 * ((S_ψ * (2 ^ (N + 2) * Cc c) * I₀) * |ξ| ^ N * S_F) := by
              have := hCc0 c; gcongr
        _ = _ := by ring
    calc ‖∫ w : ℝ, _‖ * |x| ^ k * ‖waveletPsiCoeff m b‖
        = ‖waveletPsiCoeff m b‖ * (|x| ^ k * ‖∫ w : ℝ, _‖) := by ring
      _ ≤ ‖waveletPsiCoeff m b‖ * (∑ c ∈ Finset.range (k + 1),
            (k.choose c : ℝ) * (2 ^ (N + 2) * Cc c * I₀) * S_ψ * |ξ| ^ N * S_F) := by gcongr
      _ = (‖waveletPsiCoeff m b‖ * ∑ c ∈ Finset.range (k + 1),
            (k.choose c : ℝ) * (2 ^ (N + 2) * Cc c * I₀)) * S_ψ * |ξ| ^ N * S_F := by
          simp only [← Finset.sum_mul]; ring
  refine (Finset.sum_le_sum fun b hb ↦ h_b b hb).trans_eq ?_
  simp only [C, Finset.sum_mul, S_ψ, S_F]

private theorem waveletPsiInt_seminorm_large (k m s : ℕ) :
    ∃ (I_ψ I_F : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ψ Fhat : 𝓢(ℝ, ℂ)), Fhat ∈ SchwartzMap.psiSubmodule ℝ →
      ∀ (x ξ : ℝ), 1 ≤ |ξ| →
        |x| ^ k * |ξ| ^ s * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          C * (I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) *
            (I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat) := by
  choose Ic Cc hCc0 hCc using fun c : ℕ ↦ exists_pow_lineDeriv_bound m (k - c) 2 (s + k)
  let I_ψ : Finset (ℕ × ℕ) := Finset.Iic (s + k, m + k)
  let I_F : Finset (ℕ × ℕ) := (Finset.range (k + 1)).biUnion Ic
  let I₀ : ℝ := ∫ w : ℝ, (1 + w ^ 2)⁻¹
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let C : ℝ := ∑ b ∈ Finset.range (m + 1), ‖waveletPsiCoeff m b‖ *
    ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (10 * Cc c * I₀)
  refine ⟨I_ψ, I_F, C, Finset.sum_nonneg fun b _ ↦ mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun c _ ↦ by have := hCc0 c; positivity),
    fun ψ Fhat hFhat x ξ hξ1 ↦ ?_⟩
  let S_ψ : ℝ := I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
  let S_F : ℝ := I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat
  have hS_ψ0 : 0 ≤ S_ψ := apply_nonneg _ _
  have hS_F0 : 0 ≤ S_F := apply_nonneg _ _
  have hξ : ξ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ1; linarith
  rw [iteratedFDeriv_waveletPsiInt]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have h_b (b : ℕ) (hb : b ∈ Finset.range (m + 1)) :
      |x| ^ k * |ξ| ^ s * ‖(∫ w : ℝ, (Fhat w * (w : ℂ) ^ m *
          star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
            Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) • waveletPsiCoeff m b‖ ≤
        ‖waveletPsiCoeff m b‖ *
          (∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (10 * Cc c * I₀)) *
          S_ψ * S_F := by
    have hb_le : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [norm_smul]
    have hb_sum : |x| ^ k * ‖∫ w : ℝ, (Fhat w * (w : ℂ) ^ m *
        star (iteratedDeriv b (ψ : ℝ → ℂ) (ξ * w))) *
          Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ * |ξ| ^ s ≤
        ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) * (10 * Cc c * I₀) * S_ψ * S_F := by
      refine (mul_le_mul_of_nonneg_right (waveletPsiInt_term_bound ψ m k b Fhat x hξ)
        (by positivity)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hc_le : c ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hψ_sem : SchwartzMap.seminorm ℂ (s + c) (b + c) ψ ≤ S_ψ := by
        have hmem : (s + c, b + c) ∈ I_ψ :=
          Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩)
        rw [← SchwartzMap.schwartzSeminormFamily_apply]
        exact Seminorm.le_def.mp (Finset.le_sup hmem) ψ
      let Q : 𝓢(ℝ, ℂ) := ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ (k - c))
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat)
      have hQ_mem : Q ∈ SchwartzMap.psiSubmodule ℝ := iterate_lineDerivOp_one_mem_psi
        (SchwartzMap.smulLeftCLM_mem_psiSubmodule _ hFhat) (k - c)
      have hIic_sub : Finset.Iic (2, s + c) ⊆ Finset.Iic (2, s + k) := fun p hp ↦
        Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨(Finset.mem_Iic.mp hp).1,
          (Finset.mem_Iic.mp hp).2.trans (by omega)⟩)
      have hQ_bd : (Finset.Iic (2, s + c)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q ≤ Cc c * S_F :=
        (Seminorm.le_def.mp (Finset.sup_mono hIic_sub) Q).trans ((hCc c Fhat).trans
          (mul_le_mul_of_nonneg_left
            (Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_biUnion_of_mem Ic hc)) Fhat)
            (hCc0 c)))
      have h_int : |ξ| ^ (s + c) * ∫ w : ℝ, ‖iteratedDeriv (k - c)
            ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ *
            ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ ≤
          (10 * Cc c * SchwartzMap.seminorm ℂ (s + c) (b + c) ψ * I₀) * S_F := by
        rw [← integral_const_mul]
        have hint_dom : Integrable (fun w : ℝ ↦
            (10 * (Cc c * S_F) * SchwartzMap.seminorm ℂ (s + c) (b + c) ψ) *
              (1 + w ^ 2)⁻¹) volume :=
          integrable_inv_one_add_sq.const_mul _
        refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hint_dom
          (.of_forall fun w ↦ ?_)).trans_eq ?_
        · have hQ_poly := psi_poly_decay_bound hQ_mem (s + c) w
          have hQ_eq : ‖Q w‖ = ‖iteratedDeriv (k - c)
              ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ :=
            by simp [Q, iterate_lineDerivOp_one_apply]
          rw [hQ_eq] at hQ_poly
          have hψ_w : |ξ * w| ^ (s + c) * ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ ≤
              SchwartzMap.seminorm ℂ (s + c) (b + c) ψ := by
            simpa using ψ.le_seminorm' ℂ (s + c) (b + c) (ξ * w)
          rw [abs_mul, mul_pow] at hψ_w
          have hpos : 0 < 1 + w ^ 2 := by positivity
          calc |ξ| ^ (s + c) * (‖iteratedDeriv (k - c) _ w‖ *
                ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖)
              = ((1 + w ^ 2) * ‖iteratedDeriv (k - c) _ w‖) * (|ξ| ^ (s + c) *
                  ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖) * (1 + w ^ 2)⁻¹ := by
                  field_simp [hpos.ne']
            _ ≤ (10 * (Cc c * S_F) * |w| ^ (s + c)) *
                  (|ξ| ^ (s + c) * ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖) *
                  (1 + w ^ 2)⁻¹ := by
                  have hQ_poly' : (1 + w ^ 2) * ‖iteratedDeriv (k - c) _ w‖ ≤
                      10 * (Cc c * S_F) * |w| ^ (s + c) :=
                    hQ_poly.trans (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hQ_bd (by positivity)) (by positivity))
                  gcongr
            _ = 10 * (Cc c * S_F) *
                  (|ξ| ^ (s + c) * |w| ^ (s + c) * ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖) *
                  (1 + w ^ 2)⁻¹ := by ring
            _ ≤ (10 * (Cc c * S_F) *
                  SchwartzMap.seminorm ℂ (s + c) (b + c) ψ) * (1 + w ^ 2)⁻¹ := by
                  have := hCc0 c; gcongr
        · rw [integral_const_mul]; dsimp [I₀]; ring
      have h_int' : |ξ| ^ (s + c) * ∫ w : ℝ, ‖iteratedDeriv (k - c)
            ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ m) Fhat : 𝓢(ℝ, ℂ)) : ℝ → ℂ) w‖ *
            ‖iteratedDeriv (b + c) (ψ : ℝ → ℂ) (ξ * w)‖ ≤
          (10 * Cc c * S_ψ * I₀) * S_F :=
        h_int.trans (by have := hCc0 c; gcongr)
      calc (k.choose c : ℝ) * |ξ| ^ c * (∫ w : ℝ, _) * |ξ| ^ s
          = (k.choose c : ℝ) * (|ξ| ^ (s + c) * ∫ w : ℝ, _) := by rw [pow_add]; ring
        _ ≤ (k.choose c : ℝ) * ((10 * Cc c * S_ψ * I₀) * S_F) := by
              have := hCc0 c; gcongr
        _ = _ := by ring
    calc |x| ^ k * |ξ| ^ s * (‖∫ w : ℝ, _‖ * ‖waveletPsiCoeff m b‖)
        = ‖waveletPsiCoeff m b‖ * (|x| ^ k * ‖∫ w : ℝ, _‖ * |ξ| ^ s) := by ring
      _ ≤ ‖waveletPsiCoeff m b‖ * (∑ c ∈ Finset.range (k + 1),
            (k.choose c : ℝ) * (10 * Cc c * I₀) * S_ψ * S_F) := by gcongr
      _ = _ := by simp only [← Finset.sum_mul]; ring
  refine (Finset.sum_le_sum fun b hb ↦ h_b b hb).trans_eq ?_
  simp only [C, Finset.sum_mul, S_ψ, S_F]

private theorem waveletPsiInt_flat_zero (ψ : 𝓢(ℝ, ℂ)) (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ)
    (Fhat : 𝓢(ℝ, ℂ)) (m : ℕ) (x : ℝ) :
    iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, 0) = 0 := by
  rw [iteratedFDeriv_waveletPsiInt]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have h0 : iteratedDeriv b (ψ : ℝ → ℂ) 0 = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      SchwartzMap.mem_psiSubmodule_iff.mp hψ b, norm_zero]
  simp [h0]

private theorem waveletPsiInt_bilinear_bound (k m : ℕ) :
    ∃ (I_ψ I_F : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (ψ Fhat : 𝓢(ℝ, ℂ)), ψ ∈ SchwartzMap.psiSubmodule ℝ →
        Fhat ∈ SchwartzMap.psiSubmodule ℝ → ∀ p : ℝ × ℝ,
          ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) p‖ ≤
            C * (I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ) *
              (I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat) := by
  obtain ⟨Is_ψ, Is_F, Cs, hCs0, hCs⟩ := waveletPsiInt_seminorm_small k m 0
  obtain ⟨Is0_ψ, Is0_F, Cs0, hCs00, hCs0'⟩ := waveletPsiInt_seminorm_small 0 m 0
  obtain ⟨Il1_ψ, Il1_F, Cl1, hCl10, hCl1⟩ := waveletPsiInt_seminorm_large k m 0
  obtain ⟨Il2_ψ, Il2_F, Cl2, hCl20, hCl2⟩ := waveletPsiInt_seminorm_large 0 m k
  let I_ψ : Finset (ℕ × ℕ) := Is_ψ ∪ Is0_ψ ∪ (Il1_ψ ∪ Il2_ψ)
  let I_F : Finset (ℕ × ℕ) := Is_F ∪ Is0_F ∪ (Il1_F ∪ Il2_F)
  let C : ℝ := 2 ^ k * max (Cs + Cs0) (Cl1 + Cl2)
  refine ⟨I_ψ, I_F, C, by positivity, fun ψ Fhat hψ hFhat ⟨x, ξ⟩ ↦ ?_⟩
  let S_ψ := I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
  let S_F := I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat
  have hS_ψ : 0 ≤ S_ψ := apply_nonneg _ _
  have hS_F : 0 ≤ S_F := apply_nonneg _ _
  by_cases hξ0 : ξ = 0
  · subst hξ0; rw [waveletPsiInt_flat_zero ψ hψ Fhat m x, norm_zero, mul_zero]; positivity
  have h_norm : ‖((x, ξ) : ℝ × ℝ)‖ ^ k ≤ (2 ^ k : ℝ) * (|x| ^ k + |ξ| ^ k) := by
    have h1 : ‖((x, ξ) : ℝ × ℝ)‖ ≤ |x| + |ξ| := by
      simp only [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (by linarith [abs_nonneg ξ]) (by linarith [abs_nonneg x])
    calc ‖((x, ξ) : ℝ × ℝ)‖ ^ k ≤ (|x| + |ξ|) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
      _ ≤ (2 ^ k : ℝ) * (|x| ^ k + |ξ| ^ k) := by
          rcases le_total |x| |ξ| with h | h
          · calc (|x| + |ξ|) ^ k ≤ (|ξ| + |ξ|) ^ k := by gcongr
              _ = 2 ^ k * |ξ| ^ k := by rw [← two_mul, mul_pow]
              _ ≤ 2 ^ k * (|x| ^ k + |ξ| ^ k) := by gcongr; linarith [pow_nonneg (abs_nonneg x) k]
          · calc (|x| + |ξ|) ^ k ≤ (|x| + |x|) ^ k := by gcongr
              _ = 2 ^ k * |x| ^ k := by rw [← two_mul, mul_pow]
              _ ≤ 2 ^ k * (|x| ^ k + |ξ| ^ k) := by gcongr; linarith [pow_nonneg (abs_nonneg ξ) k]
  have h_bd : (|x| ^ k + |ξ| ^ k) * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
      max (Cs + Cs0) (Cl1 + Cl2) * S_ψ * S_F := by
    by_cases hξ1 : |ξ| ≤ 1
    · have hIs_ψ : Is_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ ≤ S_ψ :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left.trans
          Finset.subset_union_left)) ψ
      have hIs_F : Is_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat ≤ S_F :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left.trans
          Finset.subset_union_left)) Fhat
      have hIs0_ψ : Is0_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ ≤ S_ψ :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_right.trans
          Finset.subset_union_left)) ψ
      have hIs0_F : Is0_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat ≤ S_F :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_right.trans
          Finset.subset_union_left)) Fhat
      have h1 := hCs ψ Fhat hψ hFhat x ξ hξ0 hξ1
      have h2 := hCs0' ψ Fhat hψ hFhat x ξ hξ0 hξ1
      simp only [pow_zero, mul_one, one_mul] at h1 h2
      have h1S : |x| ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          Cs * S_ψ * S_F :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hIs_ψ hCs0) hIs_F (apply_nonneg _ _)
          (mul_nonneg hCs0 hS_ψ))
      have hxi : |ξ| ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          Cs0 * S_ψ * S_F :=
        (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg ξ) hξ1) (norm_nonneg _)).trans
          (by
            rw [one_mul]
            exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hIs0_ψ hCs00) hIs0_F
              (apply_nonneg _ _) (mul_nonneg hCs00 hS_ψ)))
      rw [add_mul]
      exact (add_le_add h1S hxi).trans (by
        rw [show Cs * S_ψ * S_F + Cs0 * S_ψ * S_F = (Cs + Cs0) * S_ψ * S_F by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_ψ) hS_F)
    · have hgt : 1 ≤ |ξ| := (lt_of_not_ge hξ1).le
      have hIl1_ψ : Il1_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ ≤ S_ψ :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left.trans
          Finset.subset_union_right)) ψ
      have hIl1_F : Il1_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat ≤ S_F :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left.trans
          Finset.subset_union_right)) Fhat
      have hIl2_ψ : Il2_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ ≤ S_ψ :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_right.trans
          Finset.subset_union_right)) ψ
      have hIl2_F : Il2_F.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat ≤ S_F :=
        Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_right.trans
          Finset.subset_union_right)) Fhat
      have h1 := hCl1 ψ Fhat hFhat x ξ hgt
      have h2 := hCl2 ψ Fhat hFhat x ξ hgt
      simp only [pow_zero, mul_one, one_mul] at h1 h2
      have h1S : |x| ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          Cl1 * S_ψ * S_F :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hIl1_ψ hCl10) hIl1_F (apply_nonneg _ _)
          (mul_nonneg hCl10 hS_ψ))
      have h2S : |ξ| ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖ ≤
          Cl2 * S_ψ * S_F :=
        h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hIl2_ψ hCl20) hIl2_F (apply_nonneg _ _)
          (mul_nonneg hCl20 hS_ψ))
      rw [add_mul]
      exact (add_le_add h1S h2S).trans (by
        rw [show Cl1 * S_ψ * S_F + Cl2 * S_ψ * S_F = (Cl1 + Cl2) * S_ψ * S_F by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_ψ) hS_F)
  calc ‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) (x, ξ)‖
      ≤ 2 ^ k * (|x| ^ k + |ξ| ^ k) * ‖iteratedFDeriv ℝ m _ (x, ξ)‖ := by gcongr
    _ = 2 ^ k * ((|x| ^ k + |ξ| ^ k) * ‖iteratedFDeriv ℝ m _ (x, ξ)‖) := by ring
    _ ≤ 2 ^ k * (max (Cs + Cs0) (Cl1 + Cl2) * S_ψ * S_F) := by gcongr
    _ = C * S_ψ * S_F := by dsimp [C]; ring

private theorem waveletPsiInt_uniform_bound (ψ : 𝓢(ℝ, ℂ)) (hψ : ψ ∈ SchwartzMap.psiSubmodule ℝ)
    (k m : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (Fhat : 𝓢(ℝ, ℂ)), Fhat ∈ SchwartzMap.psiSubmodule ℝ → ∀ p : ℝ × ℝ,
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (waveletPsiInt ψ Fhat) p‖ ≤
          C * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ) Fhat) := by
  obtain ⟨I_ψ, I_F, C, hC0, hC⟩ := waveletPsiInt_bilinear_bound k m
  refine ⟨I_F, C * (I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ),
    mul_nonneg hC0 (apply_nonneg _ _), fun Fhat hFhat p ↦ ?_⟩
  exact hC ψ Fhat hψ hFhat p

private theorem integrable_waveletPsiInt_integrand (ψ G : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    Integrable (fun w : ℝ ↦
      G w * star (ψ (p.2 * w)) * Complex.exp (Complex.I * (p.1 : ℂ) * (w : ℂ))) volume := by
  refine (G.integrable (μ := volume)).norm.const_mul
    (SchwartzMap.seminorm ℂ 0 0 ψ) |>.mono' ?_ (.of_forall fun w ↦ ?_)
  · exact ((G.continuous.mul (ψ.continuous.comp
      (continuous_const.mul continuous_id) |>.star)).mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_star,
      show Complex.I * (p.1 : ℂ) * (w : ℂ) = Complex.I * ((p.1 * w : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, mul_comm (SchwartzMap.seminorm ℂ 0 0 ψ)]
    exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℂ _) (norm_nonneg _)

private theorem waveletPsiInt_sub_left (ψ₁ ψ₂ Fhat : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    waveletPsiInt (ψ₁ - ψ₂) Fhat p = waveletPsiInt ψ₁ Fhat p - waveletPsiInt ψ₂ Fhat p := by
  simp only [waveletPsiInt, sub_apply, star_sub, mul_sub, sub_mul]
  exact integral_sub (integrable_waveletPsiInt_integrand ψ₁ Fhat p)
    (integrable_waveletPsiInt_integrand ψ₂ Fhat p)

private theorem waveletPsiInt_sub_right (ψ F₁ F₂ : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    waveletPsiInt ψ (F₁ - F₂) p = waveletPsiInt ψ F₁ p - waveletPsiInt ψ F₂ p := by
  simp only [waveletPsiInt, sub_apply, sub_mul]
  exact integral_sub (integrable_waveletPsiInt_integrand ψ F₁ p)
    (integrable_waveletPsiInt_integrand ψ F₂ p)

private def waveletPsiIntCLM (ψ : SchwartzMap.psiSubmodule ℝ) :
    SchwartzMap.psiSubmodule ℝ →L[ℂ] schwartzYSubmodule :=
  let toSch (Fhat : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (Fhat : 𝓢(ℝ, ℂ))
      smooth' := contDiff_waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (Fhat : 𝓢(ℝ, ℂ))
      decay' := fun k m ↦ by
        obtain ⟨I, C, _, hC⟩ := waveletPsiInt_uniform_bound (ψ : 𝓢(ℝ, ℂ)) ψ.2 k m
        exact ⟨C * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ) (Fhat : 𝓢(ℝ, ℂ))), hC _ Fhat.2⟩ }
  let L : SchwartzMap.psiSubmodule ℝ →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := toSch
      map_add' := fun F₁ F₂ ↦ by
        ext ⟨x, ξ⟩
        change waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (F₁ + F₂ : 𝓢(ℝ, ℂ)) (x, ξ) =
          waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (F₁ : 𝓢(ℝ, ℂ)) (x, ξ) +
            waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (F₂ : 𝓢(ℝ, ℂ)) (x, ξ)
        simp only [waveletPsiInt, add_apply, add_mul]
        exact integral_add
          (integrable_waveletPsiInt_integrand (ψ : 𝓢(ℝ, ℂ)) (F₁ : 𝓢(ℝ, ℂ)) (x, ξ))
          (integrable_waveletPsiInt_integrand (ψ : 𝓢(ℝ, ℂ)) (F₂ : 𝓢(ℝ, ℂ)) (x, ξ))
      map_smul' := fun c F ↦ by
        ext ⟨x, ξ⟩
        change waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) ((c • F : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))
            (x, ξ) =
          c * waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (F : 𝓢(ℝ, ℂ)) (x, ξ)
        simp only [waveletPsiInt, Submodule.coe_smul, smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul] }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ ℝ ℂ)
        (f := (SchwartzMap.psiSubmodule ℝ).subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ) L fun ⟨k, m⟩ ↦ ?_
    obtain ⟨I, C, hC0, hC⟩ := waveletPsiInt_uniform_bound (ψ : 𝓢(ℝ, ℂ)) ψ.2 k m
    refine ⟨I, ⟨C, hC0⟩, fun Fhat ↦ ?_⟩
    simp only [Seminorm.comp_apply, SchwartzMap.schwartzSeminormFamily_apply,
      ← SeminormFamily.finset_sup_comp]
    exact SchwartzMap.seminorm_le_bound ℂ k m (L Fhat) (mul_nonneg hC0 (apply_nonneg _ _))
      (hC _ Fhat.2)
  { toFun := fun Fhat ↦ ⟨L Fhat, mem_schwartzYSubmodule_iff.mpr fun m x ↦
      waveletPsiInt_flat_zero (ψ : 𝓢(ℝ, ℂ)) ψ.2 (Fhat : 𝓢(ℝ, ℂ)) m x⟩
    map_add' := fun F₁ F₂ ↦ Subtype.ext (L.map_add F₁ F₂)
    map_smul' := fun c F ↦ Subtype.ext (L.map_smul c F)
    cont := hcont.subtype_mk _ }

private theorem waveletPsiIntCLM_apply_coe (ψ Fhat : SchwartzMap.psiSubmodule ℝ) (p : ℝ × ℝ) :
    ((waveletPsiIntCLM ψ Fhat : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      waveletPsiInt (ψ : 𝓢(ℝ, ℂ)) (Fhat : 𝓢(ℝ, ℂ)) p := by
  rw [waveletPsiIntCLM]; rfl

private theorem continuous_waveletPsiIntCLM :
    Continuous (fun p : SchwartzMap.psiSubmodule ℝ × SchwartzMap.psiSubmodule ℝ ↦
      waveletPsiIntCLM p.1 p.2) := by
  have hws_Y :
      WithSeminorms ((schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ).comp schwartzYSubmodule.subtype) :=
    Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ)
      (f := schwartzYSubmodule.subtype) .subtypeVal
  have hws_psi :
      WithSeminorms ((schwartzSeminormFamily ℂ ℝ ℂ).comp
        (SchwartzMap.psiSubmodule ℝ).subtype) :=
    Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ ℝ ℂ)
      (f := (SchwartzMap.psiSubmodule ℝ).subtype) .subtypeVal
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, hws_Y.tendsto_nhds _ (waveletPsiIntCLM p₀.1 p₀.2)]
  intro ⟨k, m⟩ ε hε
  obtain ⟨I_ψ, I_F, C, hC0, hC⟩ := waveletPsiInt_bilinear_bound k m
  let q_ψ : Seminorm ℂ 𝓢(ℝ, ℂ) := I_ψ.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  let q_F : Seminorm ℂ 𝓢(ℝ, ℂ) := I_F.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  let K : ℝ := (C + 1) * (q_F (p₀.2 : 𝓢(ℝ, ℂ)) + 1 + q_ψ (p₀.1 : 𝓢(ℝ, ℂ)))
  have hK : 0 < K := by
    have h1 : 0 ≤ q_F (p₀.2 : 𝓢(ℝ, ℂ)) := apply_nonneg _ _
    have h2 : 0 ≤ q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) := apply_nonneg _ _
    positivity
  let δ : ℝ := min 1 (ε / (2 * K))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have h1 : ∀ᶠ p : SchwartzMap.psiSubmodule ℝ × SchwartzMap.psiSubmodule ℝ in 𝓝 p₀,
      q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) < δ := by
    have ht := (hws_psi.tendsto_nhds' Prod.fst p₀.1).mp continuous_fst.continuousAt I_ψ δ hδ
    refine ht.mono fun p hp ↦ ?_
    simpa only [q_ψ, ← SeminormFamily.finset_sup_comp, Seminorm.comp_apply,
      Submodule.coe_subtype] using hp
  have h2 : ∀ᶠ p : SchwartzMap.psiSubmodule ℝ × SchwartzMap.psiSubmodule ℝ in 𝓝 p₀,
      q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) < δ := by
    have ht := (hws_psi.tendsto_nhds' Prod.snd p₀.2).mp continuous_snd.continuousAt I_F δ hδ
    refine ht.mono fun p hp ↦ ?_
    simpa only [q_F, ← SeminormFamily.finset_sup_comp, Seminorm.comp_apply,
      Submodule.coe_subtype] using hp
  refine (h1.and h2).mono fun p ⟨hp1, hp2⟩ ↦ ?_
  have hsplit : ((waveletPsiIntCLM p.1 p.2 - waveletPsiIntCLM p₀.1 p₀.2 :
      schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) =
      ((waveletPsiIntCLM (p.1 - p₀.1) p.2 : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) +
        ((waveletPsiIntCLM p₀.1 (p.2 - p₀.2) : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) := by
    ext q
    simp only [Submodule.coe_sub, sub_apply, add_apply, waveletPsiIntCLM_apply_coe]
    rw [waveletPsiInt_sub_left, waveletPsiInt_sub_right]
    ring
  have hbd1 : SchwartzMap.seminorm ℂ k m
      ((waveletPsiIntCLM (p.1 - p₀.1) p.2 : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) ≤
      C * q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) * q_F (p.2 : 𝓢(ℝ, ℂ)) :=
    SchwartzMap.seminorm_le_bound ℂ k m _
      (mul_nonneg (mul_nonneg hC0 (apply_nonneg _ _)) (apply_nonneg _ _))
      (hC _ _ (p.1 - p₀.1).2 p.2.2)
  have hbd2 : SchwartzMap.seminorm ℂ k m
      ((waveletPsiIntCLM p₀.1 (p.2 - p₀.2) : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) ≤
      C * q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) * q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) :=
    SchwartzMap.seminorm_le_bound ℂ k m _
      (mul_nonneg (mul_nonneg hC0 (apply_nonneg _ _)) (apply_nonneg _ _))
      (hC _ _ p₀.1.2 (p.2 - p₀.2).2)
  have hqF_p2 : q_F (p.2 : 𝓢(ℝ, ℂ)) ≤ q_F (p₀.2 : 𝓢(ℝ, ℂ)) + 1 := by
    have heq : (p.2 : 𝓢(ℝ, ℂ)) =
        ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) + (p₀.2 : 𝓢(ℝ, ℂ)) := by
      simp
    rw [heq]
    refine (map_add_le_add q_F _ _).trans ?_
    linarith [hp2.le.trans (min_le_left 1 (ε / (2 * K)))]
  have hsem_eq : ((schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ).comp schwartzYSubmodule.subtype) (k, m)
      (waveletPsiIntCLM p.1 p.2 - waveletPsiIntCLM p₀.1 p₀.2) =
      SchwartzMap.seminorm ℂ k m
        ((waveletPsiIntCLM p.1 p.2 - waveletPsiIntCLM p₀.1 p₀.2 :
          schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) := by
    simp only [SeminormFamily.comp_apply, Seminorm.comp_apply,
      SchwartzMap.schwartzSeminormFamily_apply, Submodule.coe_subtype]
  rw [hsem_eq, hsplit]
  have htri := map_add_le_add (SchwartzMap.seminorm ℂ k m)
    ((waveletPsiIntCLM (p.1 - p₀.1) p.2 : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ))
    ((waveletPsiIntCLM p₀.1 (p.2 - p₀.2) : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ))
  have hp1_le : q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) ≤ δ := hp1.le
  have hp2_le : q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) ≤ δ := hp2.le
  have hq1_nn : 0 ≤ q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) :=
    apply_nonneg _ _
  have hq2_nn : 0 ≤ q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) :=
    apply_nonneg _ _
  have hqF_nn : 0 ≤ q_F (p.2 : 𝓢(ℝ, ℂ)) := apply_nonneg _ _
  have hqpsi0_nn : 0 ≤ q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) := apply_nonneg _ _
  have h_le : C * q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) *
        q_F (p.2 : 𝓢(ℝ, ℂ)) +
      C * q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) *
        q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) ≤
      δ * K := by
    calc C * q_ψ ((p.1 - p₀.1 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ)) * q_F (p.2 : 𝓢(ℝ, ℂ)) +
          C * q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) *
            q_F ((p.2 - p₀.2 : SchwartzMap.psiSubmodule ℝ) : 𝓢(ℝ, ℂ))
        ≤ C * δ * (q_F (p₀.2 : 𝓢(ℝ, ℂ)) + 1) + C * q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) * δ := by
            gcongr
      _ = δ * (C * (q_F (p₀.2 : 𝓢(ℝ, ℂ)) + 1 + q_ψ (p₀.1 : 𝓢(ℝ, ℂ)))) := by ring
      _ ≤ δ * K := by
            have hsum_nn : 0 ≤ q_F (p₀.2 : 𝓢(ℝ, ℂ)) + 1 + q_ψ (p₀.1 : 𝓢(ℝ, ℂ)) := by
              have := apply_nonneg q_F (p₀.2 : 𝓢(ℝ, ℂ))
              linarith
            dsimp only [K]
            gcongr
            linarith
  have hδK : δ * K ≤ ε / 2 := by
    calc δ * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right ..) hK.le
      _ = ε / 2 := by field_simp [hK.ne']
  linarith

/-- **Repaired Theorem 4.1 (`\label{wte1}`, full plane)**: for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`, the full-plane FRWT
`f ↦ (p ↦ if p.2 = 0 then 0 else frwtFullFun α g f p.1 p.2)` maps `chirpLizorkinSubmodule α`
continuously linearly into `schwartzYSubmodule`. -/
def frwtFullSchwartzCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    chirpLizorkinSubmodule α →L[ℂ] schwartzYSubmodule :=
  (chirpMultYCLM (-frftCot α)).comp
    ((rpowMulYCLM (1 / 2 : ℝ)).comp
      ((waveletPsiIntCLM ⟨fourierSymmCLM g,
        mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hg⟩).comp
        (lizorkinToPsiSymmCLM.comp (chirpLizorkinToLizorkinCLM α hsin))))

@[simp]
theorem frwtFullSchwartzCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : chirpLizorkinSubmodule α) (p : ℝ × ℝ) :
    ((frwtFullSchwartzCLM α hsin hg f : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      if p.2 = 0 then 0 else frwtFullFun α g (f : 𝓢(ℝ, ℂ)) p.1 p.2 := by
  rw [frwtFullSchwartzCLM, ContinuousLinearMap.comp_apply, chirpMultYCLM_apply_coe,
    ContinuousLinearMap.comp_apply, rpowMulYCLM_apply_coe]
  by_cases hp : p.2 = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    change chirpFun (-frftCot α) p.1 * (((|p.2| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        waveletPsiInt (fourierSymmCLM g) (fourierSymmCLM (chirpCLM (frftCot α) (f : 𝓢(ℝ, ℂ))))
          p) = _
    dsimp only [waveletPsiInt]
    rw [← Real.sqrt_eq_rpow, frwtFullFun_eq_fourier_integral hsin g (f : 𝓢(ℝ, ℂ)) p.1 hp]
    ring

/-- **Repaired Theorem 4.1 (`\label{wte1}`, upper half-plane)**: for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`, the half-plane FRWT
`f ↦ (p ↦ if 0 < p.2 then frwtFun α g f p.1 p.2 else 0)` maps `chirpLizorkinSubmodule α`
continuously linearly into `schwartzYPlusSubmodule`. -/
def frwtSchwartzCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    chirpLizorkinSubmodule α →L[ℂ] schwartzYPlusSubmodule :=
  schwartzYToPlusCLM.comp (frwtFullSchwartzCLM α hsin hg)

@[simp]
theorem frwtSchwartzCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (f : chirpLizorkinSubmodule α) (p : ℝ × ℝ) :
    ((frwtSchwartzCLM α hsin hg f : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      if 0 < p.2 then frwtFun α g (f : 𝓢(ℝ, ℂ)) p.1 p.2 else 0 := by
  rw [frwtSchwartzCLM, ContinuousLinearMap.comp_apply, schwartzYToPlusCLM_apply_coe,
    frwtFullSchwartzCLM_apply_coe]
  by_cases hp : 0 < p.2
  · simp [hp, hp.ne', frwtFullFun_eq_frwtFun_of_pos]
  · simp [hp]

/-- **Repaired Theorem 4.1 (`\label{wte1}`, joint continuity, full plane)**: for `Real.sin α ≠ 0`,
`(g, f) ↦ frwtFullSchwartzCLM α hsin g.2 f` is jointly continuous from
`SchwartzMap.lizorkinSubmodule ℝ × chirpLizorkinSubmodule α` into `schwartzYSubmodule`. -/
theorem continuous_frwtFullSchwartzCLM (α : ℝ) (hsin : Real.sin α ≠ 0) :
    Continuous (fun p : SchwartzMap.lizorkinSubmodule ℝ × chirpLizorkinSubmodule α ↦
      frwtFullSchwartzCLM α hsin p.1.2 p.2) := by
  have hcomp :
      (fun p : SchwartzMap.lizorkinSubmodule ℝ × chirpLizorkinSubmodule α ↦
        frwtFullSchwartzCLM α hsin p.1.2 p.2) =
      fun p ↦ chirpMultYCLM (-frftCot α) (rpowMulYCLM (1 / 2 : ℝ)
        (waveletPsiIntCLM (lizorkinToPsiSymmCLM p.1)
          (lizorkinToPsiSymmCLM (chirpLizorkinToLizorkinCLM α hsin p.2)))) := by
    ext p q
    rfl
  rw [hcomp]
  exact (chirpMultYCLM (-frftCot α)).continuous.comp
    ((rpowMulYCLM (1 / 2 : ℝ)).continuous.comp
      (continuous_waveletPsiIntCLM.comp
        ((lizorkinToPsiSymmCLM.continuous.comp continuous_fst).prodMk
          ((lizorkinToPsiSymmCLM.comp (chirpLizorkinToLizorkinCLM α hsin)).continuous.comp
            continuous_snd))))

/-- **Repaired Theorem 4.1 (`\label{wte1}`, joint continuity, upper half-plane)**: for
`Real.sin α ≠ 0`, `(g, f) ↦ frwtSchwartzCLM α hsin g.2 f` is jointly continuous from
`SchwartzMap.lizorkinSubmodule ℝ × chirpLizorkinSubmodule α` into `schwartzYPlusSubmodule`. -/
theorem continuous_frwtSchwartzCLM (α : ℝ) (hsin : Real.sin α ≠ 0) :
    Continuous (fun p : SchwartzMap.lizorkinSubmodule ℝ × chirpLizorkinSubmodule α ↦
      frwtSchwartzCLM α hsin p.1.2 p.2) :=
  schwartzYToPlusCLM.continuous.comp (continuous_frwtFullSchwartzCLM α hsin)

end Papers.arxiv_2509_17909
