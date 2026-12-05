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

public import Papers.arxiv_2502_05128.PartialDataFullDiskUniqueness

import PaperLib.Analysis.MellinTransform.Inversion
import Mathlib.Analysis.MellinInversion

/-!
# Partial-Data Mellin Reconstruction and Uniqueness for Symmetric 2-Tensor Fields

This module formalizes the partial-data Mellin coefficient formulas, unconditional Mellin-Fourier
series recovery, and full-disk partial-data uniqueness theorems for `arXiv:2502.05128` under
standard Lean axioms:

1. **Repaired Mellin-domain Fourier coefficient formulas (`mellinFourierCoeffA`,
   `mellinFourierCoeffB`, `mellinFourierCoeffC`)**:
   `repaired_mellin_decoupledData1`, `repaired_mellin_decoupledData2`,
   `repaired_mellin_decoupledData3`, and `repaired_mellin_tensorFourierA`,
   `repaired_mellin_tensorFourierB`, `repaired_mellin_tensorFourierC` expressing
   $\mathcal{P}a_n(s)$, $\mathcal{P}b_n(s)$, $\mathcal{P}c_n(s)$ for $\mathrm{Re}(s) > 1$ in terms
   of the channel Mellin symbols $M_{\theta,n,\alpha}(s)$ with
   $\alpha \in \{1, e^{-2i\theta}, e^{2i\theta}\}$.
2. **Symmetric vertical-line Mellin inversion and unconditional series recovery**:
   `repaired_mellinInv_tensorFourierA`, `repaired_mellinInv_tensorFourierB`,
   `repaired_mellinInv_tensorFourierC` recovering $a_n(r)$, $b_n(r)$, $c_n(r)$ for $r > 0$ via
   `MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv` and `mellinInv_mellin_eq`, together
   with the unconditional series recovery theorem `exists_repaired_mellin_series_recovery`.
3. **Full-disk partial-data uniqueness theorems**:
   - `eq_zero_of_partial_vlineTransform_eq_zero` and `partial_data_recovery_unique` for smooth
     symmetric $2$-tensor fields supported in the full disk $\mathbb{D}_R$ from data on
     $\phi \in [0, 2\pi)$ and $d \in [0, R]$ (Theorem 2.10, `th:partial data recovery`);
   - `partial_data_recovery_unique_extended` as an immediate corollary on the extended vertex
     locus $d \in (R(1 - (\sin\theta)^{-1}), R]$.

## Source correspondence

From `main.tex`:
- Section 2 (`th:partial data recovery`): `partial_data_recovery_unique`,
  `eq_zero_of_partial_vlineTransform_eq_zero`, `partial_data_recovery_unique_extended`.
- Section 4 (`th: Melin transforms for Fourier coefficients`):
  `repaired_mellin_tensorFourierA`, `repaired_mellin_tensorFourierB`,
  `repaired_mellin_tensorFourierC`.
- Section 4 (`eq: Fourier coefficient of f_11`, `eq: Fourier coefficient of f_22`,
  `eq: Fourier coefficient of f_12`, Eqs. `(44)-(46)`): `repaired_mellinInv_tensorFourierA`,
  `repaired_mellinInv_tensorFourierB`, `repaired_mellinInv_tensorFourierC`,
  `exists_repaired_mellin_series_recovery`.
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section PartialDataMellinFormulas

/-- Repaired Mellin-domain reconstruction formula $\mathcal{A}_n(s)$ for the Fourier coefficient
$a_n$ of $f_{11}$. -/
noncomputable def mellinFourierCoeffA (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (s : ℂ) : ℂ :=
  (2 * (mellin (decoupledData1 R θ f n) (s - 1) / mellinSymbol θ n 1 s) +
    (mellin (decoupledData2 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s) +
    (mellin (decoupledData3 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s)) / 4

/-- Repaired Mellin-domain reconstruction formula $\mathcal{B}_n(s)$ for the Fourier coefficient
$b_n$ of $f_{12}$. -/
noncomputable def mellinFourierCoeffB (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (s : ℂ) : ℂ :=
  ((mellin (decoupledData2 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s) -
    (mellin (decoupledData3 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s)) / (4 * Complex.I)

/-- Repaired Mellin-domain reconstruction formula $\mathcal{C}_n(s)$ for the Fourier coefficient
$c_n$ of $f_{22}$. -/
noncomputable def mellinFourierCoeffC (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2) (n : ℤ) (s : ℂ) : ℂ :=
  (2 * (mellin (decoupledData1 R θ f n) (s - 1) / mellinSymbol θ n 1 s) -
    (mellin (decoupledData2 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s) -
    (mellin (decoupledData3 R θ f n) (s - 1) /
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s)) / 4

private lemma continuous_uPlus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (uPlus f n) := by
  rw [uPlus_def]
  exact (continuous_tensorFourierA hf n).add (continuous_tensorFourierC hf n)

private lemma continuous_uMinusPlus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (uMinusPlus f n) := by
  rw [uMinusPlus_def]
  exact ((continuous_tensorFourierA hf n).sub (continuous_tensorFourierC hf n)).add
    (continuous_const.mul (continuous_tensorFourierB hf n))

private lemma continuous_uMinusMinus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : Continuous f) (n : ℤ) : Continuous (uMinusMinus f n) := by
  rw [uMinusMinus_def]
  exact ((continuous_tensorFourierA hf n).sub (continuous_tensorFourierC hf n)).sub
    (continuous_const.mul (continuous_tensorFourierB hf n))

private lemma uPlus_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    uPlus f n r = 0 := by
  rw [uPlus_apply, tensorFourierA_eq_zero_of_le hf n hr, tensorFourierC_eq_zero_of_le hf n hr,
    add_zero]

private lemma uMinusPlus_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    uMinusPlus f n r = 0 := by
  rw [uMinusPlus_apply, tensorFourierA_eq_zero_of_le hf n hr, tensorFourierB_eq_zero_of_le hf n hr,
    tensorFourierC_eq_zero_of_le hf n hr]
  ring

private lemma uMinusMinus_eq_zero_of_le {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {r : ℝ} (hr : R ≤ r) :
    uMinusMinus f n r = 0 := by
  rw [uMinusMinus_apply, tensorFourierA_eq_zero_of_le hf n hr, tensorFourierB_eq_zero_of_le hf n hr,
    tensorFourierC_eq_zero_of_le hf n hr]
  ring

private lemma mellinConvergent_of_cont_supp {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent u s := by
  have hbigO_top : u =O[atTop] (fun r : ℝ ↦ r ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    simp [hu_supp r hr]
  have hbigO_bot : u =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ (-(0 : ℝ))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact (hC r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
  exact mellinConvergent_of_isBigO_rpow (hu_cont.locallyIntegrable.locallyIntegrableOn _)
    hbigO_top (by linarith) hbigO_bot (by linarith)

/-- Mellin transform of the first decoupled channel `decoupledData1 R θ f n = F_n + G_n` at
`s - 1` for `Re(s) > 1`. -/
theorem repaired_mellin_decoupledData1 {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (decoupledData1 R θ f n) (s - 1) ∧
      mellin (decoupledData1 R θ f n) (s - 1) =
        mellinSymbol θ n 1 s * mellin (uPlus f n) s := by
  have hfun : decoupledData1 R θ f n = channelIntegral R θ n 1 (uPlus f n) := by
    ext t; exact decoupledData1_eq_channelIntegral hf n t
  rw [hfun]
  exact mellin_channelIntegral hR hθ₀ hθ₁ (continuous_uPlus hf.1.continuous n)
    (fun r hr ↦ uPlus_eq_zero_of_le hf n hr) n 1 hs

/-- Mellin transform of the second decoupled channel
`decoupledData2 R θ f n = F_{n-2} - G_{n-2} + 2 i H_{n-2}` at `s - 1` for `Re(s) > 1`. -/
theorem repaired_mellin_decoupledData2 {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (decoupledData2 R θ f n) (s - 1) ∧
      mellin (decoupledData2 R θ f n) (s - 1) =
        mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s *
          mellin (uMinusPlus f n) s := by
  have hfun : decoupledData2 R θ f n =
      channelIntegral R θ n (Complex.exp (-2 * Complex.I * θ)) (uMinusPlus f n) := by
    ext t; exact decoupledData2_eq_channelIntegral hf n t
  rw [hfun]
  exact mellin_channelIntegral hR hθ₀ hθ₁ (continuous_uMinusPlus hf.1.continuous n)
    (fun r hr ↦ uMinusPlus_eq_zero_of_le hf n hr) n (Complex.exp (-2 * Complex.I * θ)) hs

/-- Mellin transform of the third decoupled channel
`decoupledData3 R θ f n = F_{n+2} - G_{n+2} - 2 i H_{n+2}` at `s - 1` for `Re(s) > 1`. -/
theorem repaired_mellin_decoupledData3 {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (decoupledData3 R θ f n) (s - 1) ∧
      mellin (decoupledData3 R θ f n) (s - 1) =
        mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s *
          mellin (uMinusMinus f n) s := by
  have hfun : decoupledData3 R θ f n =
      channelIntegral R θ n (Complex.exp (2 * Complex.I * θ)) (uMinusMinus f n) := by
    ext t; exact decoupledData3_eq_channelIntegral hf n t
  rw [hfun]
  exact mellin_channelIntegral hR hθ₀ hθ₁ (continuous_uMinusMinus hf.1.continuous n)
    (fun r hr ↦ uMinusMinus_eq_zero_of_le hf n hr) n (Complex.exp (2 * Complex.I * θ)) hs

private lemma mellin_channel_linear_relations {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re) :
    2 * mellin (uPlus f n) s + mellin (uMinusPlus f n) s + mellin (uMinusMinus f n) s =
        4 * mellin (tensorFourierA f n) s ∧
      mellin (uMinusPlus f n) s - mellin (uMinusMinus f n) s =
        4 * Complex.I * mellin (tensorFourierB f n) s ∧
      2 * mellin (uPlus f n) s - mellin (uMinusPlus f n) s - mellin (uMinusMinus f n) s =
        4 * mellin (tensorFourierC f n) s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hA := mellinConvergent_of_cont_supp hR (continuous_tensorFourierA hf.1.continuous n)
    (fun r hr ↦ tensorFourierA_eq_zero_of_le hf n hr) hs0
  have hB := mellinConvergent_of_cont_supp hR (continuous_tensorFourierB hf.1.continuous n)
    (fun r hr ↦ tensorFourierB_eq_zero_of_le hf n hr) hs0
  have hC := mellinConvergent_of_cont_supp hR (continuous_tensorFourierC hf.1.continuous n)
    (fun r hr ↦ tensorFourierC_eq_zero_of_le hf n hr) hs0
  have hmP : mellin (uPlus f n) s =
      mellin (tensorFourierA f n) s + mellin (tensorFourierC f n) s := by
    have hfun : uPlus f n = fun r ↦ tensorFourierA f n r + tensorFourierC f n r := uPlus_def f n
    rw [hfun, (hasMellin_add hA hC).2]
  have hmMP : mellin (uMinusPlus f n) s =
      mellin (tensorFourierA f n) s - mellin (tensorFourierC f n) s +
        2 * Complex.I * mellin (tensorFourierB f n) s := by
    have hfun : uMinusPlus f n =
        (tensorFourierA f n - tensorFourierC f n) +
          (2 * Complex.I) • tensorFourierB f n := by
      ext r; simp [uMinusPlus_apply, smul_eq_mul]
    have hlin : mellin ((tensorFourierA f n - tensorFourierC f n) +
        (2 * Complex.I) • tensorFourierB f n) s =
        mellin (tensorFourierA f n - tensorFourierC f n) s +
          mellin ((2 * Complex.I) • tensorFourierB f n) s :=
      (hasMellin_add (hasMellin_sub hA hC).1 (hasMellin_const_smul hB (2 * Complex.I)).1).2
    have hsub : mellin (tensorFourierA f n - tensorFourierC f n) s =
        mellin (tensorFourierA f n) s - mellin (tensorFourierC f n) s :=
      (hasMellin_sub hA hC).2
    have hsmul : mellin ((2 * Complex.I) • tensorFourierB f n) s =
        (2 * Complex.I) * mellin (tensorFourierB f n) s :=
      ((hasMellin_const_smul hB (2 * Complex.I)).2).trans (smul_eq_mul _ _)
    rw [hfun, hlin, hsub, hsmul]
  have hmMM : mellin (uMinusMinus f n) s =
      mellin (tensorFourierA f n) s - mellin (tensorFourierC f n) s -
        2 * Complex.I * mellin (tensorFourierB f n) s := by
    have hfun : uMinusMinus f n =
        (tensorFourierA f n - tensorFourierC f n) -
          (2 * Complex.I) • tensorFourierB f n := by
      ext r; simp [uMinusMinus_apply, smul_eq_mul]
    have hlin : mellin ((tensorFourierA f n - tensorFourierC f n) -
        (2 * Complex.I) • tensorFourierB f n) s =
        mellin (tensorFourierA f n - tensorFourierC f n) s -
          mellin ((2 * Complex.I) • tensorFourierB f n) s :=
      (hasMellin_sub (hasMellin_sub hA hC).1 (hasMellin_const_smul hB (2 * Complex.I)).1).2
    have hsub : mellin (tensorFourierA f n - tensorFourierC f n) s =
        mellin (tensorFourierA f n) s - mellin (tensorFourierC f n) s :=
      (hasMellin_sub hA hC).2
    have hsmul : mellin ((2 * Complex.I) • tensorFourierB f n) s =
        (2 * Complex.I) * mellin (tensorFourierB f n) s :=
      ((hasMellin_const_smul hB (2 * Complex.I)).2).trans (smul_eq_mul _ _)
    rw [hfun, hlin, hsub, hsmul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmP, hmMP, hmMM]; ring
  · rw [hmMP, hmMM]; ring
  · rw [hmP, hmMP, hmMM]; ring

private lemma mellin_channels_div_eq {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re)
    (hM₁ : mellinSymbol θ n 1 s ≠ 0)
    (hM₂ : mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s ≠ 0)
    (hM₃ : mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s ≠ 0) :
    mellin (uPlus f n) s = mellin (decoupledData1 R θ f n) (s - 1) / mellinSymbol θ n 1 s ∧
      mellin (uMinusPlus f n) s =
        mellin (decoupledData2 R θ f n) (s - 1) /
          mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s ∧
      mellin (uMinusMinus f n) s =
        mellin (decoupledData3 R θ f n) (s - 1) /
          mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s := by
  have h1 := (repaired_mellin_decoupledData1 hR hθ₀ hθ₁ hf n hs).2
  have h2 := (repaired_mellin_decoupledData2 hR hθ₀ hθ₁ hf n hs).2
  have h3 := (repaired_mellin_decoupledData3 hR hθ₀ hθ₁ hf n hs).2
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_div_cancel_left₀ _ hM₁]
  · rw [h2, mul_div_cancel_left₀ _ hM₂]
  · rw [h3, mul_div_cancel_left₀ _ hM₃]

/-- **Repaired Mellin-domain formula for $a_n$**:
for $\mathrm{Re}(s) > 1$ away from zeros of the three channel Mellin symbols,
$\mathcal{P}a_n(s) = \mathcal{A}_n(s)$. -/
theorem repaired_mellin_tensorFourierA {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re)
    (hM₁ : mellinSymbol θ n 1 s ≠ 0)
    (hM₂ : mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s ≠ 0)
    (hM₃ : mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s ≠ 0) :
    mellin (tensorFourierA f n) s = mellinFourierCoeffA R θ f n s := by
  obtain ⟨hc1, hc2, hc3⟩ := mellin_channels_div_eq hR hθ₀ hθ₁ hf n hs hM₁ hM₂ hM₃
  have hlin := (mellin_channel_linear_relations hR hf n hs).1
  rw [mellinFourierCoeffA, ← hc1, ← hc2, ← hc3, hlin]
  ring

/-- **Repaired Mellin-domain formula for $b_n$**:
for $\mathrm{Re}(s) > 1$ away from zeros of the channel Mellin symbols,
$\mathcal{P}b_n(s) = \mathcal{B}_n(s)$. -/
theorem repaired_mellin_tensorFourierB {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re)
    (hM₁ : mellinSymbol θ n 1 s ≠ 0)
    (hM₂ : mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s ≠ 0)
    (hM₃ : mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s ≠ 0) :
    mellin (tensorFourierB f n) s = mellinFourierCoeffB R θ f n s := by
  obtain ⟨_, hc2, hc3⟩ := mellin_channels_div_eq hR hθ₀ hθ₁ hf n hs hM₁ hM₂ hM₃
  have hlin := (mellin_channel_linear_relations hR hf n hs).2.1
  rw [mellinFourierCoeffB, ← hc2, ← hc3, hlin]
  have h4I : (4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h4I]

/-- **Repaired Mellin-domain formula for $c_n$**:
for $\mathrm{Re}(s) > 1$ away from zeros of the three channel Mellin symbols,
$\mathcal{P}c_n(s) = \mathcal{C}_n(s)$. -/
theorem repaired_mellin_tensorFourierC {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ) {s : ℂ} (hs : 1 < s.re)
    (hM₁ : mellinSymbol θ n 1 s ≠ 0)
    (hM₂ : mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s ≠ 0)
    (hM₃ : mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s ≠ 0) :
    mellin (tensorFourierC f n) s = mellinFourierCoeffC R θ f n s := by
  obtain ⟨hc1, hc2, hc3⟩ := mellin_channels_div_eq hR hθ₀ hθ₁ hf n hs hM₁ hM₂ hM₃
  have hlin := (mellin_channel_linear_relations hR hf n hs).2.2
  rw [mellinFourierCoeffC, ← hc1, ← hc2, ← hc3, hlin]
  ring

end PartialDataMellinFormulas

section MellinInversionSeries

private lemma verticalLine_re_gt_one {c : ℝ} (hc : 1 < c) (y : ℝ) :
    1 < ((c : ℂ) + (y : ℂ) * Complex.I).re := by
  simpa using hc

/-- **Repaired Mellin inversion formula for $a_n(r)$**: along any
vertical contour $\mathrm{Re}(s) = c > 1$ where the three channel Mellin symbols are nonvanishing,
symmetric vertical-segment integrals of $\mathcal{A}_n(s)\,r^{-s}$ converge to $a_n(r)$ for every
$r > 0$. -/
theorem repaired_mellinInv_tensorFourierA {R θ c r : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hc : 1 < c) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ)
    (hM₁ : ∀ y : ℝ, mellinSymbol θ n 1 ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₂ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₃ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ y in (-T)..T, mellinFourierCoeffA R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
          (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
      atTop (𝓝 (tensorFourierA f n r)) := by
  have heq_line : ∀ y : ℝ,
      mellin (tensorFourierA f n) ((c : ℂ) + (y : ℂ) * Complex.I) =
        mellinFourierCoeffA R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    repaired_mellin_tensorFourierA hR hθ₀ hθ₁ hf n (verticalLine_re_gt_one hc y)
      (hM₁ y) (hM₂ y) (hM₃ y)
  have hvi_m : Complex.VerticalIntegrable (mellin (tensorFourierA f n)) c :=
    verticalIntegrable_mellin_of_contDiff_supp hR hc
      ((contDiff_tensorFourierA hf.1 n).of_le (by simp))
      (fun ρ hρ ↦ tensorFourierA_eq_zero_of_le hf n hρ)
  have hconv := mellinConvergent_of_cont_supp hR (continuous_tensorFourierA hf.1.continuous n)
    (fun ρ hρ ↦ tensorFourierA_eq_zero_of_le hf n hρ) (s := (c : ℂ)) (by simp; linarith)
  have hinv := mellinInv_mellin_eq c (tensorFourierA f n) hr hconv hvi_m
    (continuous_tensorFourierA hf.1.continuous n).continuousAt
  rw [← hinv]
  refine (MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv hr hvi_m).congr' ?_
  refine Filter.Eventually.of_forall fun T ↦ ?_
  dsimp only
  congr 1
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [heq_line y]

/-- **Repaired Mellin inversion formula for $b_n(r)$**: along any
vertical contour $\mathrm{Re}(s) = c > 1$ where the three channel Mellin symbols are nonvanishing,
symmetric vertical-segment integrals of $\mathcal{B}_n(s)\,r^{-s}$ converge to $b_n(r)$ for every
$r > 0$. -/
theorem repaired_mellinInv_tensorFourierB {R θ c r : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hc : 1 < c) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ)
    (hM₁ : ∀ y : ℝ, mellinSymbol θ n 1 ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₂ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₃ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ y in (-T)..T, mellinFourierCoeffB R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
          (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
      atTop (𝓝 (tensorFourierB f n r)) := by
  have heq_line : ∀ y : ℝ,
      mellin (tensorFourierB f n) ((c : ℂ) + (y : ℂ) * Complex.I) =
        mellinFourierCoeffB R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    repaired_mellin_tensorFourierB hR hθ₀ hθ₁ hf n (verticalLine_re_gt_one hc y)
      (hM₁ y) (hM₂ y) (hM₃ y)
  have hvi_m : Complex.VerticalIntegrable (mellin (tensorFourierB f n)) c :=
    verticalIntegrable_mellin_of_contDiff_supp hR hc
      ((contDiff_tensorFourierB hf.1 n).of_le (by simp))
      (fun ρ hρ ↦ tensorFourierB_eq_zero_of_le hf n hρ)
  have hconv := mellinConvergent_of_cont_supp hR (continuous_tensorFourierB hf.1.continuous n)
    (fun ρ hρ ↦ tensorFourierB_eq_zero_of_le hf n hρ) (s := (c : ℂ)) (by simp; linarith)
  have hinv := mellinInv_mellin_eq c (tensorFourierB f n) hr hconv hvi_m
    (continuous_tensorFourierB hf.1.continuous n).continuousAt
  rw [← hinv]
  refine (MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv hr hvi_m).congr' ?_
  refine Filter.Eventually.of_forall fun T ↦ ?_
  dsimp only
  congr 1
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [heq_line y]

/-- **Repaired Mellin inversion formula for $c_n(r)$**: along any
vertical contour $\mathrm{Re}(s) = c > 1$ where the three channel Mellin symbols are nonvanishing,
symmetric vertical-segment integrals of $\mathcal{C}_n(s)\,r^{-s}$ converge to $c_n(r)$ for every
$r > 0$. -/
theorem repaired_mellinInv_tensorFourierC {R θ c r : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hc : 1 < c) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) (n : ℤ)
    (hM₁ : ∀ y : ℝ, mellinSymbol θ n 1 ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₂ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (hM₃ : ∀ y : ℝ,
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ y in (-T)..T, mellinFourierCoeffC R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
          (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
      atTop (𝓝 (tensorFourierC f n r)) := by
  have heq_line : ∀ y : ℝ,
      mellin (tensorFourierC f n) ((c : ℂ) + (y : ℂ) * Complex.I) =
        mellinFourierCoeffC R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    repaired_mellin_tensorFourierC hR hθ₀ hθ₁ hf n (verticalLine_re_gt_one hc y)
      (hM₁ y) (hM₂ y) (hM₃ y)
  have hvi_m : Complex.VerticalIntegrable (mellin (tensorFourierC f n)) c :=
    verticalIntegrable_mellin_of_contDiff_supp hR hc
      ((contDiff_tensorFourierC hf.1 n).of_le (by simp))
      (fun ρ hρ ↦ tensorFourierC_eq_zero_of_le hf n hρ)
  have hconv := mellinConvergent_of_cont_supp hR (continuous_tensorFourierC hf.1.continuous n)
    (fun ρ hρ ↦ tensorFourierC_eq_zero_of_le hf n hρ) (s := (c : ℂ)) (by simp; linarith)
  have hinv := mellinInv_mellin_eq c (tensorFourierC f n) hr hconv hvi_m
    (continuous_tensorFourierC hf.1.continuous n).continuousAt
  rw [← hinv]
  refine (MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv hr hvi_m).congr' ?_
  refine Filter.Eventually.of_forall fun T ↦ ?_
  dsimp only
  congr 1
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [heq_line y]

/-- **Unconditional Mellin-Fourier series recovery**: for every $R > 0$, $\theta \in (0, \pi / 2)$,
and $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$, there exists a vertical contour
abscissa $c > 1$ along which the Mellin inversion integrals of $\mathcal{A}_n, \mathcal{B}_n,
\mathcal{C}_n$ recover $a_n(r), b_n(r), c_n(r)$ for all $n \in \mathbb{Z}$ and $r > 0$, and the
corresponding angular Fourier series converge pointwise to $f_{11}(\beta, r), f_{12}(\beta, r),
f_{22}(\beta, r)$ for all $\beta \in \mathbb{R}$ and $r > 0$. -/
theorem exists_repaired_mellin_series_recovery {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f) :
    ∃ c : ℝ, 1 < c ∧
      (∀ (n : ℤ) {r : ℝ}, 0 < r →
        Tendsto
          (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
            ∫ y in (-T)..T, mellinFourierCoeffA R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
              (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
          atTop (𝓝 (tensorFourierA f n r)) ∧
        Tendsto
          (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
            ∫ y in (-T)..T, mellinFourierCoeffB R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
              (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
          atTop (𝓝 (tensorFourierB f n r)) ∧
        Tendsto
          (fun T : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
            ∫ y in (-T)..T, mellinFourierCoeffC R θ f n ((c : ℂ) + (y : ℂ) * Complex.I) *
              (r : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.I)
          atTop (𝓝 (tensorFourierC f n r))) ∧
      (∀ (β r : ℝ), 0 < r →
        HasSum (fun n : ℤ ↦ tensorFourierA f n r * Complex.exp (Complex.I * n * β))
          (polarComp11 f β r : ℂ) ∧
        HasSum (fun n : ℤ ↦ tensorFourierB f n r * Complex.exp (Complex.I * n * β))
          (polarComp12 f β r : ℂ) ∧
        HasSum (fun n : ℤ ↦ tensorFourierC f n r * Complex.exp (Complex.I * n * β))
          (polarComp22 f β r : ℂ)) := by
  obtain ⟨c, hc_mem, hc_ne⟩ := exists_contour_mellinSymbol_ne_zero hθ₀ hθ₁
    (a := 2) (b := 3) (by norm_num) (by norm_num)
  have hc : 1 < c := by linarith [hc_mem.1]
  have hf2 : ContDiff ℝ 2 f := hf.1.of_le (by simp)
  refine ⟨c, hc, fun n {r} hr ↦ ?_, fun β r _ ↦ ?_⟩
  · exact ⟨repaired_mellinInv_tensorFourierA hR hθ₀ hθ₁ hc hr hf n
        (fun y ↦ (hc_ne n y).1) (fun y ↦ (hc_ne n y).2.1) (fun y ↦ (hc_ne n y).2.2),
      repaired_mellinInv_tensorFourierB hR hθ₀ hθ₁ hc hr hf n
        (fun y ↦ (hc_ne n y).1) (fun y ↦ (hc_ne n y).2.1) (fun y ↦ (hc_ne n y).2.2),
      repaired_mellinInv_tensorFourierC hR hθ₀ hθ₁ hc hr hf n
        (fun y ↦ (hc_ne n y).1) (fun y ↦ (hc_ne n y).2.1) (fun y ↦ (hc_ne n y).2.2)⟩
  · exact ⟨hasSum_fourier_polarComp11 hf2 β r,
      hasSum_fourier_polarComp12 hf2 β r,
      hasSum_fourier_polarComp22 hf2 β r⟩

end MellinInversionSeries

section PartialDataUniqueness

private lemma isSmoothCompactInDisk_sub {R : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂) :
    IsSmoothCompactInDisk R (f₁ - f₂) := by
  refine ⟨hf₁.1.sub hf₂.1, hf₁.2.1.sub hf₂.2.1, ?_⟩
  exact (tsupport_sub f₁ f₂).trans (Set.union_subset hf₁.2.2 hf₂.2.2)

private lemma forall_real_of_forall_Ico_two_pi {P : ℝ → Prop}
    (hper : ∀ φ : ℝ, P (φ + 2 * Real.pi) ↔ P φ)
    (hIco : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), P φ) (φ : ℝ) : P φ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hshift : ∀ (k : ℤ) (x : ℝ), P (x + (k : ℝ) * (2 * Real.pi)) ↔ P x := fun k x ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper, ih]
    | pred n ih =>
      have hstep : x + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (x + ((-↑n : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by
        push_cast; ring
      rw [hstep, ← hper (x + ((-↑n : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi), sub_add_cancel]
      exact ih
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  set φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hlo : 0 ≤ φ₀ := by
    have hk : (k : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
    have h1 := (le_div_iff₀ h2pi).mp hk
    dsimp only [φ₀]; linarith
  have hhi : φ₀ < 2 * Real.pi := by
    have hk : φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := (div_lt_iff₀ h2pi).mp hk
    dsimp only [φ₀]; linarith
  have hdecomp : φ = φ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ₀]; ring
  rw [hdecomp, hshift k φ₀]
  exact hIco φ₀ ⟨hlo, hhi⟩

private lemma continuous_eval_symmetricTensor
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2} (hf : Continuous f)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x v) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ v).continuous.comp
    continuous_induced_dom).comp hf

private lemma integrableOn_ray_eval_Ioi {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f)
    (x₀ u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ f (x₀ + s • u) v) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun s ↦ f (x₀ + s • u) v
  have hg_cont : Continuous g :=
    (continuous_eval_symmetricTensor hf.1.continuous v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  let S : ℝ := max 0 (‖x₀‖ + R)
  have hg_zero : ∀ s : ℝ, S ≤ s → g s = 0 := fun s hs ↦ by
    have hs_nn : 0 ≤ s := (le_max_left 0 _).trans hs
    have hR_le : R ≤ ‖x₀ + s • u‖ := by
      have htri : s ≤ ‖x₀‖ + ‖x₀ + s • u‖ := by
        calc s = ‖s • u‖ := by rw [norm_smul, Real.norm_of_nonneg hs_nn, hu, mul_one]
          _ = ‖(x₀ + s • u) - x₀‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x₀ + s • u‖ + ‖x₀‖ := norm_sub_le _ _
          _ = ‖x₀‖ + ‖x₀ + s • u‖ := add_comm _ _
      linarith [(le_max_right 0 (‖x₀‖ + R)).trans hs]
    dsimp only [g]
    rw [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hR_le, SymmetricTensor.zero_apply]
  have hIoc : MeasureTheory.Integrable (Set.indicator (Set.Ioc 0 S) g) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
    (hIoc.congr (Filter.Eventually.of_forall fun s ↦ ?_))
  by_cases hs0 : 0 < s
  · by_cases hsS : s ≤ S
    · simp [g, hs0, hsS]
    · push Not at hsS
      simp [g, hs0, hsS.not_ge, hg_zero s hsS.le]
  · simp [hs0]

private lemma longitudinalVLineTransform_sub {R θ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂)
    (φ d : ℝ) :
    longitudinalVLineTransform R θ (f₁ - f₂) φ d =
      longitudinalVLineTransform R θ f₁ φ d - longitudinalVLineTransform R θ f₂ φ d := by
  have hline : Continuous (fun s : ℝ ↦ circlePoint R φ + s • inwardRadial φ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint1_1 := ((continuous_eval_symmetricTensor hf₁.1.continuous
    (fun _ : Fin 2 ↦ inwardRadial φ)).comp hline).intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint1_2 := ((continuous_eval_symmetricTensor hf₂.1.continuous
    (fun _ : Fin 2 ↦ inwardRadial φ)).comp hline).intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint2_1 := integrableOn_ray_eval_Ioi hf₁ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ) (fun _ : Fin 2 ↦ scatteredDir θ φ)
  have hint2_2 := integrableOn_ray_eval_Ioi hf₂ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ) (fun _ : Fin 2 ↦ scatteredDir θ φ)
  simp_rw [longitudinalVLineTransform_apply, mixedVLineTransform_apply,
    SymmetricTensor.frobInner_mixedSymProd, mixedDirVec_zero]
  have h1 : (∫ s in (0 : ℝ)..d, (f₁ - f₂) (circlePoint R φ + s • inwardRadial φ)
      (fun _ ↦ inwardRadial φ)) =
      (∫ s in (0 : ℝ)..d, f₁ (circlePoint R φ + s • inwardRadial φ) (fun _ ↦ inwardRadial φ)) -
      (∫ s in (0 : ℝ)..d, f₂ (circlePoint R φ + s • inwardRadial φ) (fun _ ↦ inwardRadial φ)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact intervalIntegral.integral_sub hint1_1 hint1_2
  have h2 : (∫ s in Set.Ioi (0 : ℝ),
      (f₁ - f₂) (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
        (fun _ ↦ scatteredDir θ φ)) =
      (∫ s in Set.Ioi (0 : ℝ),
        f₁ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDir θ φ)) -
      (∫ s in Set.Ioi (0 : ℝ),
        f₂ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDir θ φ)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact MeasureTheory.integral_sub hint2_1 hint2_2
  rw [h1, h2]; ring

private lemma transverseVLineTransform_sub {R θ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂)
    (φ d : ℝ) :
    transverseVLineTransform R θ (f₁ - f₂) φ d =
      transverseVLineTransform R θ f₁ φ d - transverseVLineTransform R θ f₂ φ d := by
  have hline : Continuous (fun s : ℝ ↦ circlePoint R φ + s • inwardRadial φ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint1_1 := ((continuous_eval_symmetricTensor hf₁.1.continuous
    (fun _ : Fin 2 ↦ inwardRadialPerp φ)).comp hline).intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint1_2 := ((continuous_eval_symmetricTensor hf₂.1.continuous
    (fun _ : Fin 2 ↦ inwardRadialPerp φ)).comp hline).intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint2_1 := integrableOn_ray_eval_Ioi hf₁ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ) (fun _ : Fin 2 ↦ scatteredDirPerp θ φ)
  have hint2_2 := integrableOn_ray_eval_Ioi hf₂ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ) (fun _ : Fin 2 ↦ scatteredDirPerp θ φ)
  simp_rw [transverseVLineTransform_apply, mixedVLineTransform_apply,
    SymmetricTensor.frobInner_mixedSymProd, mixedDirVec_self]
  have h1 : (∫ s in (0 : ℝ)..d, (f₁ - f₂) (circlePoint R φ + s • inwardRadial φ)
      (fun _ ↦ inwardRadialPerp φ)) =
      (∫ s in (0 : ℝ)..d, f₁ (circlePoint R φ + s • inwardRadial φ)
        (fun _ ↦ inwardRadialPerp φ)) -
      (∫ s in (0 : ℝ)..d, f₂ (circlePoint R φ + s • inwardRadial φ)
        (fun _ ↦ inwardRadialPerp φ)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact intervalIntegral.integral_sub hint1_1 hint1_2
  have h2 : (∫ s in Set.Ioi (0 : ℝ),
      (f₁ - f₂) (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
        (fun _ ↦ scatteredDirPerp θ φ)) =
      (∫ s in Set.Ioi (0 : ℝ),
        f₁ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDirPerp θ φ)) -
      (∫ s in Set.Ioi (0 : ℝ),
        f₂ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDirPerp θ φ)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact MeasureTheory.integral_sub hint2_1 hint2_2
  rw [h1, h2]; ring

private lemma mixedVLineTransform_sub {R θ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂)
    (φ d : ℝ) :
    mixedVLineTransform R θ 1 (f₁ - f₂) φ d =
      mixedVLineTransform R θ 1 f₁ φ d - mixedVLineTransform R θ 1 f₂ φ d := by
  have hline : Continuous (fun s : ℝ ↦ circlePoint R φ + s • inwardRadial φ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint1_1 := ((continuous_eval_symmetricTensor hf₁.1.continuous
    (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) 2 1)).comp
      hline).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint1_2 := ((continuous_eval_symmetricTensor hf₂.1.continuous
    (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) 2 1)).comp
      hline).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) d
  have hint2_1 := integrableOn_ray_eval_Ioi hf₁ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ)
    (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) 2 1)
  have hint2_2 := integrableOn_ray_eval_Ioi hf₂ (circlePoint R φ + d • inwardRadial φ)
    (scatteredDir θ φ) (norm_scatteredDir θ φ)
    (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) 2 1)
  simp_rw [mixedVLineTransform_apply, SymmetricTensor.frobInner_mixedSymProd]
  have h1 : (∫ s in (0 : ℝ)..d, (f₁ - f₂) (circlePoint R φ + s • inwardRadial φ)
      (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) 2 1)) =
      (∫ s in (0 : ℝ)..d, f₁ (circlePoint R φ + s • inwardRadial φ)
        (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) 2 1)) -
      (∫ s in (0 : ℝ)..d, f₂ (circlePoint R φ + s • inwardRadial φ)
        (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) 2 1)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact intervalIntegral.integral_sub hint1_1 hint1_2
  have h2 : (∫ s in Set.Ioi (0 : ℝ),
      (f₁ - f₂) (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
        (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) 2 1)) =
      (∫ s in Set.Ioi (0 : ℝ),
        f₁ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) 2 1)) -
      (∫ s in Set.Ioi (0 : ℝ),
        f₂ (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) 2 1)) := by
    simp only [Pi.sub_apply, SymmetricTensor.sub_apply]
    exact MeasureTheory.integral_sub hint2_1 hint2_2
  rw [h1, h2]; ring

private lemma norm_exp_mul_I_real (c : ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma tensorFourier_eq_zero_of_forall_norm_ge {R₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₀ : ∀ x : EuclideanSpace ℝ (Fin 2), R₀ ≤ ‖x‖ → f x = 0) (n : ℤ) {r : ℝ} (hr : R₀ ≤ r) :
    tensorFourierA f n r = 0 ∧ tensorFourierB f n r = 0 ∧ tensorFourierC f n r = 0 := by
  have hpoint : ∀ β : ℝ, f !₂[r * Real.cos β, r * Real.sin β] = 0 := fun β ↦ by
    refine hf₀ _ ?_
    rw [show !₂[r * Real.cos β, r * Real.sin β] = circlePoint r β from rfl, norm_circlePoint]
    exact hr.trans (le_abs_self r)
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorFourierA_apply]
    have h0 : ∀ β : ℝ, (polarComp11 f β r : ℂ) * Complex.exp (-Complex.I * n * β) = 0 := fun β ↦ by
      simp [polarComp11_apply, hpoint β]
    rw [intervalIntegral.integral_congr fun β _ ↦ h0 β, intervalIntegral.integral_zero, smul_zero]
  · rw [tensorFourierB_apply]
    have h0 : ∀ β : ℝ, (polarComp12 f β r : ℂ) * Complex.exp (-Complex.I * n * β) = 0 := fun β ↦ by
      simp [polarComp12_apply, hpoint β]
    rw [intervalIntegral.integral_congr fun β _ ↦ h0 β, intervalIntegral.integral_zero, smul_zero]
  · rw [tensorFourierC_apply]
    have h0 : ∀ β : ℝ, (polarComp22 f β r : ℂ) * Complex.exp (-Complex.I * n * β) = 0 := fun β ↦ by
      simp [polarComp22_apply, hpoint β]
    rw [intervalIntegral.integral_congr fun β _ ↦ h0 β, intervalIntegral.integral_zero, smul_zero]

/-- **Kernel injectivity for partial-data V-line transforms on the full disk $\mathbb{D}_R$**:
if $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ has vanishing longitudinal,
transverse, and mixed V-line transforms for all $\phi \in [0, 2\pi)$ and $d \in [0, R]$, then
$\mathbf{f} = 0$. -/
theorem eq_zero_of_partial_vlineTransform_eq_zero {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : IsSmoothCompactInDisk R f)
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      longitudinalVLineTransform R θ f φ d = 0)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      transverseVLineTransform R θ f φ d = 0)
    (hM : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      mixedVLineTransform R θ 1 f φ d = 0) :
    f = 0 := by
  obtain ⟨R₀, hR₀_pos, hR₀_lt, hf_R₀⟩ := exists_radius_lt_of_isSmoothCompactInDisk hR hf
  have hL0 : ∀ (φ : ℝ), ∀ d ∈ Set.Icc 0 R,
      longitudinalVLineTransform R θ f φ d = 0 := fun φ d hd ↦
    forall_real_of_forall_Ico_two_pi
      (P := fun ψ ↦ longitudinalVLineTransform R θ f ψ d = 0)
      (fun ψ ↦ by rw [longitudinalVLineTransform_add_two_pi])
      (fun ψ hψ ↦ hL ψ hψ d hd) φ
  have hT0 : ∀ (φ : ℝ), ∀ d ∈ Set.Icc 0 R,
      transverseVLineTransform R θ f φ d = 0 := fun φ d hd ↦
    forall_real_of_forall_Ico_two_pi
      (P := fun ψ ↦ transverseVLineTransform R θ f ψ d = 0)
      (fun ψ ↦ by rw [transverseVLineTransform_add_two_pi])
      (fun ψ hψ ↦ hT ψ hψ d hd) φ
  have hM0 : ∀ (φ : ℝ), ∀ d ∈ Set.Icc 0 R,
      mixedVLineTransform R θ 1 f φ d = 0 := fun φ d hd ↦
    forall_real_of_forall_Ico_two_pi
      (P := fun ψ ↦ mixedVLineTransform R θ 1 f ψ d = 0)
      (fun ψ ↦ by rw [mixedVLineTransform_add_two_pi])
      (fun ψ hψ ↦ hM ψ hψ d hd) φ
  have hd_mem : ∀ {t : ℝ}, t ∈ Set.Ioo 0 R → R - t ∈ Set.Icc 0 R := fun {t} ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hF0 : ∀ (n : ℤ) (t : ℝ), t ∈ Set.Ioo 0 R → dataFourierF R θ f n t = 0 := fun n t ht ↦ by
    rw [dataFourierF_apply]
    have hcongr : ∀ φ : ℝ,
        (vLineF R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) = 0 := fun φ ↦ by
      rw [vLineF_apply, hL0 φ (R - t) (hd_mem ht), Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun φ _ ↦ hcongr φ, intervalIntegral.integral_zero,
      smul_zero]
  have hG0 : ∀ (n : ℤ) (t : ℝ), t ∈ Set.Ioo 0 R → dataFourierG R θ f n t = 0 := fun n t ht ↦ by
    rw [dataFourierG_apply]
    have hcongr : ∀ φ : ℝ,
        (vLineG R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) = 0 := fun φ ↦ by
      rw [vLineG_apply, hT0 φ (R - t) (hd_mem ht), Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun φ _ ↦ hcongr φ, intervalIntegral.integral_zero,
      smul_zero]
  have hH0 : ∀ (n : ℤ) (t : ℝ), t ∈ Set.Ioo 0 R → dataFourierH R θ f n t = 0 := fun n t ht ↦ by
    rw [dataFourierH_apply]
    have hcongr : ∀ φ : ℝ,
        (vLineH R θ f φ t : ℂ) * Complex.exp (-Complex.I * n * φ) = 0 := fun φ ↦ by
      rw [vLineH_apply, hM0 φ (R - t) (hd_mem ht), Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun φ _ ↦ hcongr φ, intervalIntegral.integral_zero,
      smul_zero]
  have hα₂ : ‖Complex.exp (-2 * Complex.I * θ)‖ = 1 := by
    rw [show (-2 : ℂ) * Complex.I * (θ : ℂ) = (((-2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact norm_exp_mul_I_real (-2 * θ)
  have hα₃ : ‖Complex.exp (2 * Complex.I * θ)‖ = 1 := by
    rw [show (2 : ℂ) * Complex.I * (θ : ℂ) = (((2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact norm_exp_mul_I_real (2 * θ)
  have huP : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → uPlus f n r = 0 := fun n ↦
    eq_zero_of_channelIntegral_eqOn_Ioo hR hθ₀ hθ₁ n norm_one
      (contDiff_uPlus hf.1 n)
      ⟨R₀, hR₀_pos, hR₀_lt, fun r hr ↦ by
        obtain ⟨hA, _, hC⟩ := tensorFourier_eq_zero_of_forall_norm_ge hf_R₀ n hr
        rw [uPlus_apply, hA, hC, add_zero]⟩
      fun t ht ↦ by
        rw [← decoupledData1_eq_channelIntegral hf n t, decoupledData1_apply,
          hF0 n t ht, hG0 n t ht, add_zero]
  have huMP : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → uMinusPlus f n r = 0 := fun n ↦
    eq_zero_of_channelIntegral_eqOn_Ioo hR hθ₀ hθ₁ n hα₂
      (contDiff_uMinusPlus hf.1 n)
      ⟨R₀, hR₀_pos, hR₀_lt, fun r hr ↦ by
        obtain ⟨hA, hB, hC⟩ := tensorFourier_eq_zero_of_forall_norm_ge hf_R₀ n hr
        rw [uMinusPlus_apply, hA, hB, hC]; ring⟩
      fun t ht ↦ by
        rw [← decoupledData2_eq_channelIntegral hf n t, decoupledData2_apply,
          hF0 (n - 2) t ht, hG0 (n - 2) t ht, hH0 (n - 2) t ht]
        ring
  have huMM : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → uMinusMinus f n r = 0 := fun n ↦
    eq_zero_of_channelIntegral_eqOn_Ioo hR hθ₀ hθ₁ n hα₃
      (contDiff_uMinusMinus hf.1 n)
      ⟨R₀, hR₀_pos, hR₀_lt, fun r hr ↦ by
        obtain ⟨hA, hB, hC⟩ := tensorFourier_eq_zero_of_forall_norm_ge hf_R₀ n hr
        rw [uMinusMinus_apply, hA, hB, hC]; ring⟩
      fun t ht ↦ by
        rw [← decoupledData3_eq_channelIntegral hf n t, decoupledData3_apply,
          hF0 (n + 2) t ht, hG0 (n + 2) t ht, hH0 (n + 2) t ht]
        ring
  have hA0 : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → tensorFourierA f n r = 0 := fun n r hr ↦ by
    have h4 := uPlus_add_uMinusPlus_add_uMinusMinus f n r
    rw [huP n r hr, huMP n r hr, huMM n r hr] at h4
    simp only [mul_zero, add_zero] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left (by norm_num)
  have hB0 : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → tensorFourierB f n r = 0 := fun n r hr ↦ by
    have h4I := uMinusPlus_sub_uMinusMinus f n r
    rw [huMP n r hr, huMM n r hr] at h4I
    simp only [sub_zero] at h4I
    exact (mul_eq_zero.mp h4I.symm).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hC0 : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → tensorFourierC f n r = 0 := fun n r hr ↦ by
    have h4 := uPlus_sub_uMinusPlus_sub_uMinusMinus f n r
    rw [huP n r hr, huMP n r hr, huMM n r hr] at h4
    simp only [mul_zero, sub_zero] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left (by norm_num)
  exact fourier_uniqueness_polarComp hf.1.continuous hA0 hB0 hC0

/-- **Partial-data uniqueness on the full disk $\mathbb{D}_R$** (Theorem 2.10):
for any smooth symmetric $2$-tensor fields $\mathbf{f}_1, \mathbf{f}_2 \in
C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$, knowledge of $\mathcal{L}\mathbf{f}$,
$\mathcal{T}\mathbf{f}$, and $\mathcal{M}^{(1)}\mathbf{f}$ on the half-diameter vertex locus
$d \in [0, R]$ and $\phi \in [0, 2\pi)$ uniquely determines $\mathbf{f}_1 = \mathbf{f}_2$. -/
theorem partial_data_recovery_unique {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁)
    (hf₂ : IsSmoothCompactInDisk R f₂)
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      longitudinalVLineTransform R θ f₁ φ d = longitudinalVLineTransform R θ f₂ φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      transverseVLineTransform R θ f₁ φ d = transverseVLineTransform R θ f₂ φ d)
    (hM : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 R,
      mixedVLineTransform R θ 1 f₁ φ d = mixedVLineTransform R θ 1 f₂ φ d) :
    f₁ = f₂ := by
  have hf_sub : IsSmoothCompactInDisk R (f₁ - f₂) := isSmoothCompactInDisk_sub hf₁ hf₂
  have hzero := eq_zero_of_partial_vlineTransform_eq_zero hR hθ₀ hθ₁ hf_sub
    (fun φ hφ d hd ↦ by
      rw [longitudinalVLineTransform_sub hf₁ hf₂, hL φ hφ d hd, sub_self])
    (fun φ hφ d hd ↦ by
      rw [transverseVLineTransform_sub hf₁ hf₂, hT φ hφ d hd, sub_self])
    (fun φ hφ d hd ↦ by
      rw [mixedVLineTransform_sub hf₁ hf₂, hM φ hφ d hd, sub_self])
  exact sub_eq_zero.mp hzero

/-- **Partial-data uniqueness on the full disk $\mathbb{D}_R$ with extended vertex locus**:
if $\mathbf{f}_1, \mathbf{f}_2 \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ have identical
longitudinal, transverse, and mixed V-line transforms for all $\phi \in [0, 2\pi)$ and
$d \in (R(1 - (\sin\theta)^{-1}), R]$, then $\mathbf{f}_1 = \mathbf{f}_2$. -/
theorem partial_data_recovery_unique_extended {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf₁ : IsSmoothCompactInDisk R f₁) (hf₂ : IsSmoothCompactInDisk R f₂)
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi),
      ∀ d ∈ Set.Ioc (R * (1 - (Real.sin θ)⁻¹)) R,
        longitudinalVLineTransform R θ f₁ φ d = longitudinalVLineTransform R θ f₂ φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi),
      ∀ d ∈ Set.Ioc (R * (1 - (Real.sin θ)⁻¹)) R,
        transverseVLineTransform R θ f₁ φ d = transverseVLineTransform R θ f₂ φ d)
    (hM : ∀ φ ∈ Set.Ico 0 (2 * Real.pi),
      ∀ d ∈ Set.Ioc (R * (1 - (Real.sin θ)⁻¹)) R,
        mixedVLineTransform R θ 1 f₁ φ d = mixedVLineTransform R θ 1 f₂ φ d) :
    f₁ = f₂ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have hsub : Set.Icc 0 R ⊆ Set.Ioc (R * (1 - (Real.sin θ)⁻¹)) R := fun d hd ↦
    ⟨by nlinarith [hd.1], hd.2⟩
  exact partial_data_recovery_unique hR hθ₀ hθ₁ hf₁ hf₂
    (fun φ hφ d hd ↦ hL φ hφ d (hsub hd))
    (fun φ hφ d hd ↦ hT φ hφ d (hsub hd))
    (fun φ hφ d hd ↦ hM φ hφ d (hsub hd))

end PartialDataUniqueness

end Papers.arxiv_2502_05128
