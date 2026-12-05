module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17232.Defs
public import PaperLib.NumericalAnalysis.Approximation.CubicConvolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

/-!
# Classical Interpolation Kernels ($S_0$, $S_1$, $S_3$)

Formalization of the three classical finite-support interpolation kernels from Section 2 of
`arXiv:2511.17232v1`:

1. **Nearest-neighbor kernel (`S0`)**: discontinuous kernel supported on $(-1/2, 1/2)$, cardinal
   $\mathrm{sinc}$ interpolation, failure of pointwise partition of unity at half-integers,
   almost-everywhere partition of unity, $\int_{\mathbb{R}} S_0 = 1$, and exact approximation order
   `1` (not `2`).
2. **Linear (triangular) kernel (`S1`)**: $C^0$ non-$C^1$ kernel supported on $[-1, 1]$, cardinal
   interpolation, pointwise partition of unity, $\int_{\mathbb{R}} S_1 = 1$, and exact
   approximation order `2` (not `3`).
3. **Cubic interpolation kernel (`S3Init`, `S3`)**: derivation of the 1-parameter family $S_3$ from
   the 8-parameter piecewise cubic ansatz `S3Init` via cardinal interpolation and $C^1$
   continuity, exact identification with `CubicConvolution.keysKernel (-(3 + a02))`, $C^1$ and
   non-$C^2$ regularity, slope `-(3 + a02)` at $t = 1$ (matching `deriv normSinc 1` at
   $a_{02} = -2$), $\int_{\mathbb{R}} S_3 = 1$, and exact characterization of approximation
   orders `2` and `3` (failing `4`) at Keys's value $a_{02} = -5/2$.

## Main declarations

* `S0`, `hasSincInterp_S0`, `not_continuousAt_S0_half`, `not_hasPartitionOfUnity_S0`,
  `hasAePartitionOfUnity_S0`, `integrable_S0_and_integral_eq_one`, `hasApproxOrder_one_S0`,
  `not_hasApproxOrder_two_S0`
* `S1`, `hasSincInterp_S1`, `continuous_S1`, `not_contDiff_one_S1`, `hasPartitionOfUnity_S1`,
  `integrable_S1_and_integral_eq_one`, `hasApproxOrder_two_S1`, `not_hasApproxOrder_three_S1`
* `S3Init`, `S3`, `S3Init_eq_S3_of_sincInterp_contDiff_one`, `S3_eq_keysKernel`, `contDiff_one_S3`,
  `not_contDiff_two_S3`, `deriv_S3_one`, `deriv_S3_neg_two_one`, `hasSincInterp_S3`,
  `hasPartitionOfUnity_S3`, `integrable_S3_and_integral_eq_one`, `hasApproxOrder_three_S3`,
  `hasApproxOrder_two_S3_iff`, `hasApproxOrder_three_S3_iff`,
  `not_hasApproxOrder_four_S3_neg_five_halves`, `not_hasApproxOrder_four_S3`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 2: `eqn:nearest neighbor kernel` ($S_0$), `eqn: linear kernel` ($S_1$),
  `eqn:cubic with 9 parameter` ($S_3^{\mathrm{init}}$), `eqn:cubic interpolation kernel` ($S_3$),
  and lines 387–406.

## Formalization Notes

* Equation `eqn:cubic interpolation kernel` prints `-(3+a02)(2-|t|)^2(1-|t|)` on `1 ≤ |t| < 2`;
  `S3` uses the positive sign `(3 + a02) * (2 - |t|) ^ 2 * (1 - |t|)` matching Keys (1981),
  Table 1 (`S3'(1) = -3 - a02`), and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial

/-! ### 1. Nearest-Neighbor Interpolation Kernel $S_0$ -/

/-- The nearest-neighbor interpolation kernel $S_0(t) = 1$ for $|t| < 1/2$ and $0$ for
$|t| \ge 1/2$. -/
noncomputable def S0 (t : ℝ) : ℝ :=
  if |t| < 1 / 2 then 1 else 0

/-- Definitional unfolding of `S0`. -/
theorem S0_def (t : ℝ) : S0 t = if |t| < 1 / 2 then 1 else 0 :=
  by rfl

/-- Evaluation of `S0` on $|t| < 1/2$. -/
theorem S0_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) : S0 t = 1 := by
  rw [S0_def, ite_eq_left ht]

/-- Vanishing of `S0` on $|t| \ge 1/2$. -/
theorem S0_eq_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ |t|) : S0 t = 0 := by
  rw [S0_def, ite_eq_right (not_lt.mpr ht)]

/-- Evenness of `S0`. -/
@[simp]
theorem S0_neg (t : ℝ) : S0 (-t) = S0 t := by
  simp [S0_def, abs_neg]

/-- Value of `S0` at `0`. -/
@[simp]
theorem S0_zero : S0 0 = 1 :=
  S0_of_abs_lt_half (by norm_num)

/-- Value of `S0` at `1/2`. -/
theorem S0_half : S0 (1 / 2) = 0 :=
  S0_eq_zero_of_half_le (by norm_num)

/-- Value of `S0` at `1`. -/
@[simp]
theorem S0_one : S0 1 = 0 :=
  S0_eq_zero_of_half_le (by norm_num)

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S0`. -/
theorem hasSincInterp_S0 : HasSincInterp S0 := by
  rw [hasSincInterp_iff]
  refine ⟨S0_zero, fun k hk ↦ ?_⟩
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have h1R : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  exact S0_eq_zero_of_half_le (by linarith)

/-- `S0` is discontinuous at $t = 1/2$ (left limit `1`, value `0`). -/
theorem not_continuousAt_S0_half : ¬ ContinuousAt S0 (1 / 2) := by
  intro hc
  have htend : Tendsto S0 (𝓝[Iio (1 / 2 : ℝ)] (1 / 2)) (𝓝 (0 : ℝ)) := by
    rw [← S0_half]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto S0 (𝓝[Iio (1 / 2 : ℝ)] (1 / 2)) (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact (S0_of_abs_lt_half (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).symm
  have _ : (𝓝[Iio (1 / 2 : ℝ)] (1 / 2 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend hconst
  norm_num at h01

/-- `S0` is not $C^0$ on $\mathbb{R}$. -/
theorem not_contDiff_zero_S0 : ¬ ContDiff ℝ 0 S0 := by
  intro h0
  exact not_continuousAt_S0_half (contDiff_zero.mp h0).continuousAt

/-- `S0` fails the pointwise partition of unity property at $t = 1/2$. -/
theorem not_hasPartitionOfUnity_S0 : ¬ HasPartitionOfUnity S0 := by
  rw [hasPartitionOfUnity_def]
  intro hpu
  have hhalf := hpu (1 / 2)
  have hzero : (fun i : ℤ ↦ S0 ((1 / 2 : ℝ) - (i : ℝ))) = 0 := by
    ext i
    have hne : (1 - 2 * i : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |1 - 2 * i| := Int.one_le_abs hne
    have habsR : (1 : ℝ) ≤ |1 - 2 * (i : ℝ)| := by exact_mod_cast habs
    have hge : 1 / 2 ≤ |(1 / 2 : ℝ) - (i : ℝ)| := by
      have heq : |(1 / 2 : ℝ) - (i : ℝ)| = |1 - 2 * (i : ℝ)| / 2 := by
        rw [show (1 / 2 : ℝ) - (i : ℝ) = (1 - 2 * (i : ℝ)) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact S0_eq_zero_of_half_le hge
  rw [hzero] at hhalf
  have h01 : (0 : ℝ) = 1 := hasSum_zero.unique hhalf
  norm_num at h01

private lemma S0_sub_int_of_not_mem_half {t : ℝ}
    (ht : t ∉ Set.range (fun k : ℤ ↦ (k : ℝ) + 1 / 2)) :
    HasSum (fun i : ℤ ↦ S0 (t - (i : ℝ))) 1 := by
  let k : ℤ := ⌊t + 1 / 2⌋
  have hle : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hlt : t + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  have hne : t + 1 / 2 ≠ (k : ℝ) := by
    intro heq
    apply ht
    refine ⟨k - 1, ?_⟩
    push_cast
    linarith
  have hlt_k : (k : ℝ) < t + 1 / 2 := lt_of_le_of_ne hle hne.symm
  have hk_mem : |t - (k : ℝ)| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfun : (fun i : ℤ ↦ S0 (t - (i : ℝ))) = fun i : ℤ ↦ if i = k then (1 : ℝ) else 0 := by
    ext i
    split_ifs with hi
    · subst hi
      exact S0_of_abs_lt_half hk_mem
    · have hge : 1 / 2 ≤ |t - (i : ℝ)| := by
        rcases lt_or_gt_of_ne hi with hlt_i | hgt_i
        · have hiR : (i : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : i ≤ k - 1)
          exact le_trans (by linarith) (le_abs_self _)
        · have hiR : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ i)
          exact le_trans (by linarith) (neg_le_abs _)
      exact S0_eq_zero_of_half_le hge
  rw [hfun]
  exact hasSum_ite_eq k 1

/-- `S0` satisfies the almost-everywhere partition of unity property (failing only on the
countable set $\mathbb{Z} + 1/2$). -/
theorem hasAePartitionOfUnity_S0 : HasAePartitionOfUnity S0 := by
  rw [hasAePartitionOfUnity_def]
  have hnull : volume (Set.range (fun k : ℤ ↦ (k : ℝ) + 1 / 2)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∉ Set.range (fun k : ℤ ↦ (k : ℝ) + 1 / 2) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with t ht
  exact S0_sub_int_of_not_mem_half ht

/-- `S0` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_0(t)\,\mathrm{d}t = 1$. -/
theorem integrable_S0_and_integral_eq_one : Integrable S0 ∧ ∫ t : ℝ, S0 t = 1 := by
  have hind : (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator (fun _ : ℝ ↦ (1 : ℝ)) = S0 := by
    ext t
    by_cases ht : |t| < 1 / 2
    · have hmem : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := mem_Ioo.mpr (abs_lt.mp ht)
      rw [indicator_of_mem hmem, S0_of_abs_lt_half ht]
    · have hnot : t ∉ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun hm ↦ ht (abs_lt.mpr (mem_Ioo.mp hm))
      rw [indicator_of_notMem hnot, S0_eq_zero_of_half_le (not_lt.mp ht)]
  have hint_on : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← hind]
    exact hint_on.integrable_indicator measurableSet_Ioo
  · rw [← hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

/-- `S0` has approximation order `1`. -/
theorem hasApproxOrder_one_S0 : HasApproxOrder S0 1 :=
  hasApproxOrder_one_of_aePartition integrable_S0_and_integral_eq_one.1
    (by rw [integrable_S0_and_integral_eq_one.2]; norm_num) hasAePartitionOfUnity_S0

/-- `S0` does not have approximation order `2`. -/
theorem not_hasApproxOrder_two_S0 : ¬ HasApproxOrder S0 2 := by
  rw [hasApproxOrder_def]
  intro hao
  obtain ⟨C, hC⟩ := hao.2.2 Polynomial.X (by simp)
  have hsum_Ioo : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasSum (fun i : ℤ ↦ (Polynomial.X : ℝ[X]).eval (t - (i : ℝ)) * S0 (t - (i : ℝ))) t := by
    intro t ht
    have hfun : (fun i : ℤ ↦ (t - (i : ℝ)) * S0 (t - (i : ℝ))) =
        fun i : ℤ ↦ if i = 0 then t else 0 := by
      ext i
      split_ifs with hi
      · subst hi
        simp [S0_of_abs_lt_half (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)]
      · have hge : 1 / 2 ≤ |t - (i : ℝ)| := by
          rcases lt_or_gt_of_ne hi with hlt_i | hgt_i
          · have hiR : (i : ℝ) ≤ -1 := by exact_mod_cast (by omega : i ≤ -1)
            exact le_trans (by linarith [ht.1]) (le_abs_self _)
          · have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
            exact le_trans (by linarith [ht.2]) (neg_le_abs _)
        rw [S0_eq_zero_of_half_le hge, mul_zero]
    simpa only [Polynomial.eval_X, hfun] using hasSum_ite_eq (0 : ℤ) t
  have hae_eq : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) (1 / 2) → t = C := by
    filter_upwards [hC] with t ht htIoo
    exact (hsum_Ioo t htIoo).unique ht
  rw [ae_iff] at hae_eq
  have hae_set : volume {t : ℝ | t ∈ Ioo (0 : ℝ) (1 / 2) ∧ t ≠ C} = 0 := by
    simpa only [Classical.not_imp] using hae_eq
  have hmem1 : ∃ t₁ ∈ Ioo (0 : ℝ) (1 / 4), t₁ = C := by
    by_contra hnone
    push Not at hnone
    have hsub : Ioo (0 : ℝ) (1 / 4) ⊆ {t : ℝ | t ∈ Ioo (0 : ℝ) (1 / 2) ∧ t ≠ C} :=
      fun t ht ↦ ⟨⟨ht.1, by linarith [ht.2]⟩, hnone t ht⟩
    have hzero : volume (Ioo (0 : ℝ) (1 / 4)) = 0 := measure_mono_null hsub hae_set
    have hpos : 0 < volume (Ioo (0 : ℝ) (1 / 4)) := by
      rw [Real.volume_Ioo]
      norm_num
    exact hpos.ne' hzero
  have hmem2 : ∃ t₂ ∈ Ioo (1 / 4 : ℝ) (1 / 2), t₂ = C := by
    by_contra hnone
    push Not at hnone
    have hsub : Ioo (1 / 4 : ℝ) (1 / 2) ⊆ {t : ℝ | t ∈ Ioo (0 : ℝ) (1 / 2) ∧ t ≠ C} :=
      fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2⟩, hnone t ht⟩
    have hzero : volume (Ioo (1 / 4 : ℝ) (1 / 2)) = 0 := measure_mono_null hsub hae_set
    have hpos : 0 < volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo]
      norm_num
    exact hpos.ne' hzero
  obtain ⟨t₁, ht₁, rfl⟩ := hmem1
  obtain ⟨t₂, ht₂, ht12⟩ := hmem2
  linarith [ht₁.2, ht₂.1]

/-! ### 2. Linear (Triangular) Interpolation Kernel $S_1$ -/

/-- The linear (triangular) interpolation kernel $S_1(t) = 1 - |t|$ for $|t| < 1$ and $0$ for
$|t| \ge 1$. -/
noncomputable def S1 (t : ℝ) : ℝ :=
  radialKernel (fun r ↦ 1 - r) (fun _ ↦ 0) t

/-- Definitional unfolding of `S1`. -/
theorem S1_def (t : ℝ) : S1 t = radialKernel (fun r ↦ 1 - r) (fun _ ↦ 0) t :=
  by rfl

/-- Piecewise explicit formula for `S1`. -/
theorem S1_apply (t : ℝ) : S1 t = if |t| < 1 then 1 - |t| else 0 := by
  rw [S1_def, radialKernel_def]
  split_ifs <;> rfl

/-- Evenness of `S1`. -/
@[simp]
theorem S1_neg (t : ℝ) : S1 (-t) = S1 t := by
  simp [S1_def]

/-- Value of `S1` at `0`. -/
@[simp]
theorem S1_zero : S1 0 = 1 := by
  simp [S1_def]

/-- Value of `S1` at `1`. -/
@[simp]
theorem S1_one : S1 1 = 0 := by
  simp [S1_def]

/-- Value of `S1` at `2`. -/
@[simp]
theorem S1_two : S1 2 = 0 := by
  simp [S1_def]

/-- Vanishing of `S1` on $|t| \ge 1$. -/
theorem S1_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : S1 t = 0 := by
  rw [S1_apply, ite_eq_right (not_lt.mpr ht)]

/-- Evaluation of `S1` on $|t| < 1$. -/
theorem S1_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : S1 t = 1 - |t| := by
  rw [S1_apply, ite_eq_left ht]

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S1`. -/
theorem hasSincInterp_S1 : HasSincInterp S1 :=
  hasSincInterp_radialKernel (by norm_num) rfl

/-- Global continuity ($C^0$) of `S1`. -/
theorem continuous_S1 : Continuous S1 :=
  continuous_radialKernel (by fun_prop) continuousOn_const (by norm_num) rfl

/-- `S1` is not differentiable at $t = 0$ (left derivative `1`, right derivative `-1`). -/
theorem not_differentiableAt_S1_zero : ¬ DifferentiableAt ℝ S1 0 := by
  intro hd
  have hL : HasDerivWithinAt S1 (1 : ℝ) (Iic 0) 0 := by
    have hp : HasDerivWithinAt (fun s : ℝ ↦ 1 + s) (1 : ℝ) (Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt (s := Iic 0)
    refine hp.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      self_mem_nhdsWithin] with s hs1 hs0
    have habs : |s| < 1 := abs_lt.mpr ⟨hs1, by linarith [mem_Iic.mp hs0]⟩
    rw [S1_of_abs_lt_one habs, abs_of_nonpos (mem_Iic.mp hs0)]
    ring
  have hR : HasDerivWithinAt S1 (-1 : ℝ) (Ici 0) 0 := by
    have hp : HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt (s := Ici 0)
    refine hp.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with s hs1 hs0
    have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [mem_Ici.mp hs0], hs1⟩
    rw [S1_of_abs_lt_one habs, abs_of_nonneg (mem_Ici.mp hs0)]
  have e1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  linarith

/-- `S1` is not differentiable at $t = 1$ (left derivative `-1`, right derivative `0`). -/
theorem not_differentiableAt_S1_one : ¬ DifferentiableAt ℝ S1 1 :=
  not_differentiableAt_radialKernel_one_of_deriv_ne (by norm_num) rfl
    (by simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1) (hasDerivAt_const 1 0) (by norm_num)

/-- `S1` is not $C^1$ on $\mathbb{R}$. -/
theorem not_contDiff_one_S1 : ¬ ContDiff ℝ 1 S1 := fun h1 ↦
  not_differentiableAt_S1_zero ((h1.differentiable one_ne_zero) 0)

/-- `S1` satisfies the pointwise partition of unity property. -/
theorem hasPartitionOfUnity_S1 : HasPartitionOfUnity S1 :=
  hasPartitionOfUnity_radialKernel (by norm_num) rfl fun t _ ↦ by ring

/-- `S1` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_1(t)\,\mathrm{d}t = 1$. -/
theorem integrable_S1_and_integral_eq_one : Integrable S1 ∧ ∫ t : ℝ, S1 t = 1 :=
  integral_radialKernel_eq_one_of_partition continuous_S1 hasPartitionOfUnity_S1

/-- `S1` has approximation order `2`. -/
theorem hasApproxOrder_two_S1 : HasApproxOrder S1 2 := by
  have ⟨hint, hne⟩ := integrable_S1_and_integral_eq_one
  have hS1 : S1 = radialKernel (fun r ↦ 1 - r) (fun _ ↦ 0) := funext S1_def
  rw [hS1] at hint hne ⊢
  refine hasApproxOrder_radialKernel_of_moments hint (by rw [hne]; norm_num) fun k hk ↦ ?_
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · refine ⟨1, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) rfl 0 ht.1 ht.2]
    ring
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) rfl 1 ht.1 ht.2]
    ring

/-- `S1` does not have approximation order `3`. -/
theorem not_hasApproxOrder_three_S1 : ¬ HasApproxOrder S1 3 := by
  have hcont := continuous_S1
  have hS1 : S1 = radialKernel (fun r ↦ 1 - r) (fun _ ↦ 0) := funext S1_def
  rw [hS1] at hcont ⊢
  refine not_hasApproxOrder_of_moment_ne (k := 2) (by norm_num) hcont
    (by norm_num) rfl (t₀ := 1 / 2) (by constructor <;> norm_num) ?_
  rw [radialKernel_moment_eq (by norm_num) rfl 2 (by norm_num) (by norm_num)]
  norm_num

/-! ### 3. Initial and Reduced Cubic Interpolation Kernels ($S_3^{\mathrm{init}}$, $S_3$) -/

/-- The 8-parameter initial piecewise cubic kernel $S_3^{\mathrm{init}}$ supported on $[-2, 2]$. -/
noncomputable def S3Init (a00 a01 a02 a03 a10 a11 a12 a13 t : ℝ) : ℝ :=
  radialKernel (fun r ↦ a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3)
    (fun r ↦ a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3) t

/-- Definitional unfolding of `S3Init`. -/
theorem S3Init_def (a00 a01 a02 a03 a10 a11 a12 a13 t : ℝ) :
    S3Init a00 a01 a02 a03 a10 a11 a12 a13 t =
      radialKernel (fun r ↦ a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3)
        (fun r ↦ a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3) t :=
  by rfl

/-- The 1-parameter $C^1$ piecewise cubic interpolation kernel $S_3(a_{02}, t)$ supported on
$[-2, 2]$. -/
noncomputable def S3 (a02 t : ℝ) : ℝ :=
  radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
    (fun r ↦ (3 + a02) * (2 - r) ^ 2 * (1 - r)) t

/-- Definitional unfolding of `S3`. -/
theorem S3_def (a02 t : ℝ) :
    S3 a02 t = radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
      (fun r ↦ (3 + a02) * (2 - r) ^ 2 * (1 - r)) t :=
  by rfl

/-- Exact bridge between `S3` and the canonical `CubicConvolution.keysKernel`:
$S_3(a_{02}, t) = \mathrm{keysKernel}(-(3 + a_{02}), t)$. -/
theorem S3_eq_keysKernel (a02 t : ℝ) :
    S3 a02 t = CubicConvolution.keysKernel (-(3 + a02)) t := by
  rw [S3_def, radialKernel_def, CubicConvolution.keysKernel_def]
  split_ifs <;> ring

/-- Evenness of `S3`. -/
@[simp]
theorem S3_neg (a02 t : ℝ) : S3 a02 (-t) = S3 a02 t := by
  simp [S3_def]

/-- Value of `S3` at `0`. -/
@[simp]
theorem S3_zero (a02 : ℝ) : S3 a02 0 = 1 := by
  simp [S3_def]

/-- Value of `S3` at `1`. -/
@[simp]
theorem S3_one (a02 : ℝ) : S3 a02 1 = 0 := by
  simp [S3_def]

/-- Value of `S3` at `2`. -/
@[simp]
theorem S3_two (a02 : ℝ) : S3 a02 2 = 0 := by
  simp [S3_def]

/-- Derivation of `S3` from the 8-parameter ansatz `S3Init`: cardinal $\mathrm{sinc}$
interpolation and $C^1(\mathbb{R})$ continuity uniquely determine the 7 dependent coefficients and
reduce `S3Init` to `S3 a02`. -/
theorem S3Init_eq_S3_of_sincInterp_contDiff_one {a00 a01 a02 a03 a10 a11 a12 a13 : ℝ}
    (hsinc : HasSincInterp (S3Init a00 a01 a02 a03 a10 a11 a12 a13))
    (hc1 : ContDiff ℝ 1 (S3Init a00 a01 a02 a03 a10 a11 a12 a13)) :
    a00 = 1 ∧ a01 = 0 ∧ a03 = -(1 + a02) ∧ a10 = 4 * (3 + a02) ∧
      a11 = -8 * (3 + a02) ∧ a12 = 5 * (3 + a02) ∧ a13 = -(3 + a02) ∧
      ∀ t : ℝ, S3Init a00 a01 a02 a03 a10 a11 a12 a13 t = S3 a02 t := by
  let p₀ : ℝ → ℝ := fun r ↦ a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3
  let p₁ : ℝ → ℝ := fun r ↦ a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3
  let φ : ℝ → ℝ := S3Init a00 a01 a02 a03 a10 a11 a12 a13
  have hφ_def : φ = radialKernel p₀ p₁ := by ext t; exact S3Init_def _ _ _ _ _ _ _ _ t
  rw [hasSincInterp_iff] at hsinc
  have ha00 : a00 = 1 := by simpa [φ, hφ_def, p₀] using hsinc.1
  have hp1_1 : a10 + a11 + a12 + a13 = 0 := by
    have h1 := hsinc.2 1 one_ne_zero
    simpa [φ, hφ_def, p₁] using h1
  have hcont : Continuous φ := hc1.continuous
  have hp0_lim1 : Tendsto φ (𝓝[Iio (1 : ℝ)] 1) (𝓝 (a00 + a01 + a02 + a03)) := by
    have hp0c : Tendsto p₀ (𝓝[Iio (1 : ℝ)] 1) (𝓝 (a00 + a01 + a02 + a03)) := by
      have hc : ContinuousAt p₀ 1 := by dsimp [p₀]; fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
      dsimp [p₀]; ring
    refine hp0c.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hφ_def, radialKernel_of_abs_lt_one p₀ p₁ (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩),
      abs_of_nonneg hr.1.le]
  have hp0_1 : a00 + a01 + a02 + a03 = 0 := by
    have hφ1 : Tendsto φ (𝓝[Iio (1 : ℝ)] 1) (𝓝 (0 : ℝ)) := by
      have h1 : φ 1 = 0 := by simpa [φ, hφ_def, p₁] using hsinc.2 1 one_ne_zero
      simpa [h1] using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have _ : (𝓝[Iio (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact tendsto_nhds_unique hp0_lim1 hφ1
  have hp1_lim2 : Tendsto φ (𝓝[Iio (2 : ℝ)] 2) (𝓝 (a10 + 2 * a11 + 4 * a12 + 8 * a13)) := by
    have hp1c : Tendsto p₁ (𝓝[Iio (2 : ℝ)] 2)
        (𝓝 (a10 + 2 * a11 + 4 * a12 + 8 * a13)) := by
      have hc : ContinuousAt p₁ 2 := by dsimp [p₁]; fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
      dsimp [p₁]; ring
    refine hp1c.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with r hr
    rw [hφ_def, radialKernel_of_one_le_of_abs_lt_two p₀ p₁
      (by rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.1.le)
      (by rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.2),
      abs_of_nonneg (by linarith [hr.1])]
  have hp1_2 : a10 + 2 * a11 + 4 * a12 + 8 * a13 = 0 := by
    have hφ2 : Tendsto φ (𝓝[Iio (2 : ℝ)] 2) (𝓝 (0 : ℝ)) := by
      have h2 : φ 2 = 0 := by rw [hφ_def, radialKernel_two]
      simpa [h2] using (hcont.continuousAt (x := 2)).tendsto.mono_left nhdsWithin_le_nhds
    have _ : (𝓝[Iio (2 : ℝ)] (2 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact tendsto_nhds_unique hp1_lim2 hφ2
  have hdiff : Differentiable ℝ φ := hc1.differentiable one_ne_zero
  have hdp0 : ∀ r : ℝ, HasDerivAt p₀ (a01 + 2 * a02 * r + 3 * a03 * r ^ 2) r := fun r ↦ by
    have h1 := ((hasDerivAt_id' r).const_mul a01).const_add a00
    have h2 := ((hasDerivAt_pow 2 r).const_mul a02).add ((hasDerivAt_pow 3 r).const_mul a03)
    have h12 : HasDerivAt (fun x ↦ a00 + a01 * x + (a02 * x ^ 2 + a03 * x ^ 3))
        (a01 * 1 + (a02 * (↑2 * r ^ (2 - 1)) + a03 * (↑3 * r ^ (3 - 1)))) r :=
      h1.fun_add h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
      (by ring)
    dsimp [p₀]; ring
  have hdp1 : ∀ r : ℝ, HasDerivAt p₁ (a11 + 2 * a12 * r + 3 * a13 * r ^ 2) r := fun r ↦ by
    have h1 := ((hasDerivAt_id' r).const_mul a11).const_add a10
    have h2 := ((hasDerivAt_pow 2 r).const_mul a12).add ((hasDerivAt_pow 3 r).const_mul a13)
    have h12 : HasDerivAt (fun x ↦ a10 + a11 * x + (a12 * x ^ 2 + a13 * x ^ 3))
        (a11 * 1 + (a12 * (↑2 * r ^ (2 - 1)) + a13 * (↑3 * r ^ (3 - 1)))) r :=
      h1.fun_add h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
      (by ring)
    dsimp [p₁]; ring
  have ha01 : a01 = 0 := by
    have hderiv0 : HasDerivWithinAt φ a01 (Ici 0) 0 := by
      have hp : HasDerivWithinAt p₀ a01 (Ici 0) 0 := by
        simpa using (hdp0 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (by simp [φ, hφ_def, p₀])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with r hr1 hr0
      rw [hφ_def, radialKernel_of_abs_lt_one p₀ p₁ (abs_lt.mpr ⟨by linarith [mem_Ici.mp hr0], hr1⟩),
        abs_of_nonneg (mem_Ici.mp hr0)]
    have heven : ∀ r : ℝ, φ (-r) = φ r := fun r ↦ by simp [φ, hφ_def]
    have hderiv0' : HasDerivWithinAt φ (-a01) (Iic 0) 0 := by
      have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ hs ↦
        mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
      have h0' : HasDerivWithinAt φ a01 (Ici (0 : ℝ)) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hderiv0
      have hcomp := h0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmap
      simpa [Function.comp_def, heven] using hcomp
    have eR := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hdiff 0).hasDerivAt.hasDerivWithinAt
      hderiv0
    have eL := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ (hdiff 0).hasDerivAt.hasDerivWithinAt
      hderiv0'
    linarith
  have hd1 : a01 + 2 * a02 + 3 * a03 = a11 + 2 * a12 + 3 * a13 := by
    have hlimL : HasDerivWithinAt φ (a01 + 2 * a02 + 3 * a03) (Iic 1) 1 := by
      have hp : HasDerivWithinAt p₀ (a01 + 2 * a02 + 3 * a03) (Iic 1) 1 := by
        convert (hdp0 1).hasDerivWithinAt (s := Iic 1) using 1
        ring
      refine hp.congr_of_eventuallyEq ?_
        (by rw [hφ_def, radialKernel_one]; dsimp [p₀, p₁]; linarith)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with r hr0 hr1
      rcases (mem_Iic.mp hr1).eq_or_lt with rfl | hlt
      · rw [hφ_def, radialKernel_one]; dsimp [p₀, p₁]; linarith
      · rw [hφ_def, radialKernel_of_abs_lt_one p₀ p₁
          (abs_lt.mpr ⟨by linarith [mem_Ioi.mp hr0], hlt⟩),
          abs_of_nonneg (mem_Ioi.mp hr0).le]
    have hlimR : HasDerivWithinAt φ (a11 + 2 * a12 + 3 * a13) (Ici 1) 1 := by
      have hp : HasDerivWithinAt p₁ (a11 + 2 * a12 + 3 * a13) (Ici 1) 1 := by
        convert (hdp1 1).hasDerivWithinAt (s := Ici 1) using 1
        ring
      refine hp.congr_of_eventuallyEq ?_ (by rw [hφ_def, radialKernel_one])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with r hr2 hr1
      rw [hφ_def, radialKernel_of_one_le_of_abs_lt_two p₀ p₁
        (by rw [abs_of_nonneg (by linarith [mem_Ici.mp hr1])]; exact mem_Ici.mp hr1)
        (by rw [abs_of_nonneg (by linarith [mem_Ici.mp hr1])]; exact hr2),
        abs_of_nonneg (by linarith [mem_Ici.mp hr1])]
    have e1 :=
      (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ (hdiff 1).hasDerivAt.hasDerivWithinAt hlimL
    have e2 :=
      (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ (hdiff 1).hasDerivAt.hasDerivWithinAt hlimR
    exact e1.symm.trans e2
  have hd2 : a11 + 4 * a12 + 12 * a13 = 0 := by
    have hlimL : HasDerivWithinAt φ (a11 + 4 * a12 + 12 * a13) (Iic 2) 2 := by
      have hp : HasDerivWithinAt p₁ (a11 + 4 * a12 + 12 * a13) (Iic 2) 2 := by
        convert (hdp1 2).hasDerivWithinAt (s := Iic 2) using 1
        ring
      refine hp.congr_of_eventuallyEq ?_ (by rw [hφ_def, radialKernel_two]; dsimp [p₁]; linarith)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with r hr1 hr2
      rcases (mem_Iic.mp hr2).eq_or_lt with rfl | hlt
      · rw [hφ_def, radialKernel_two]; dsimp [p₁]; linarith
      · rw [hφ_def, radialKernel_of_one_le_of_abs_lt_two p₀ p₁
          (by rw [abs_of_nonneg (by linarith [mem_Ioi.mp hr1])]; linarith [mem_Ioi.mp hr1])
          (by rw [abs_of_nonneg (by linarith [mem_Ioi.mp hr1])]; exact hlt),
          abs_of_nonneg (by linarith [mem_Ioi.mp hr1])]
    have hlimR : HasDerivWithinAt φ (0 : ℝ) (Ici 2) 2 := by
      refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun r hr ↦ ?_)
        (by rw [hφ_def, radialKernel_two])
      rw [hφ_def, radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hr (le_abs_self r))]
    have e1 :=
      (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _ (hdiff 2).hasDerivAt.hasDerivWithinAt hlimL
    have e2 :=
      (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ (hdiff 2).hasDerivAt.hasDerivWithinAt hlimR
    exact e1.symm.trans e2
  have ha03 : a03 = -(1 + a02) := by linarith
  have ha13 : a13 = -(3 + a02) := by linarith
  have ha12 : a12 = 5 * (3 + a02) := by linarith
  have ha11 : a11 = -8 * (3 + a02) := by linarith
  have ha10 : a10 = 4 * (3 + a02) := by linarith
  refine ⟨ha00, ha01, ha03, ha10, ha11, ha12, ha13, fun t ↦ ?_⟩
  rw [S3Init_def, S3_def, radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_)]
  · rw [ha00, ha01, ha03]; ring
  · rw [ha10, ha11, ha12, ha13]; ring

/-- Global $C^1(\mathbb{R})$ regularity of `S3 a02` for every parameter `a02 : ℝ`. -/
theorem contDiff_one_S3 (a02 : ℝ) : ContDiff ℝ 1 (S3 a02) := by
  have heq : S3 a02 = CubicConvolution.keysKernel (-(3 + a02)) := funext (S3_eq_keysKernel a02)
  rw [heq]
  exact CubicConvolution.contDiff_one_keysKernel (-(3 + a02))

/-- Global failure of $C^2(\mathbb{R})$ regularity for `S3 a02` for every `a02 : ℝ`. -/
theorem not_contDiff_two_S3 (a02 : ℝ) : ¬ ContDiff ℝ 2 (S3 a02) := by
  have heq : S3 a02 = CubicConvolution.keysKernel (-(3 + a02)) := funext (S3_eq_keysKernel a02)
  rw [heq]
  exact CubicConvolution.not_contDiff_two_keysKernel (-(3 + a02))

/-- First derivative of `S3 a02` at $t = 1$ equals `-(3 + a02)`. -/
theorem deriv_S3_one (a02 : ℝ) : deriv (S3 a02) 1 = -(3 + a02) := by
  have heq : S3 a02 = CubicConvolution.keysKernel (-(3 + a02)) := funext (S3_eq_keysKernel a02)
  rw [heq, CubicConvolution.deriv_keysKernel, CubicConvolution.keysKernelDeriv_one]

/-- At $a_{02} = -2$, the derivative of `S3 (-2)` at $t = 1$ matches `deriv normSinc 1 = -1`. -/
theorem deriv_S3_neg_two_one : deriv (S3 (-2)) 1 = deriv normSinc 1 := by
  rw [deriv_S3_one, deriv_normSinc_one]
  norm_num

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S3 a02`. -/
theorem hasSincInterp_S3 (a02 : ℝ) : HasSincInterp (S3 a02) :=
  hasSincInterp_radialKernel (by norm_num) (by ring)

/-- `S3 a02` satisfies the pointwise partition of unity property for every `a02 : ℝ`. -/
theorem hasPartitionOfUnity_S3 (a02 : ℝ) : HasPartitionOfUnity (S3 a02) :=
  hasPartitionOfUnity_radialKernel (by norm_num) (by ring) fun t _ ↦ by ring

/-- `S3 a02` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_3(a_{02}, t)\,\mathrm{d}t = 1$
for every `a02 : ℝ`. -/
theorem integrable_S3_and_integral_eq_one (a02 : ℝ) :
    Integrable (S3 a02) ∧ ∫ t : ℝ, S3 a02 t = 1 :=
  integral_radialKernel_eq_one_of_partition (contDiff_one_S3 a02).continuous
    (hasPartitionOfUnity_S3 a02)

/-- For Keys's parameter $a_{02} = -5/2$, `S3 (-5 / 2)` attains approximation order `3`. -/
theorem hasApproxOrder_three_S3 : HasApproxOrder (S3 (-5 / 2)) 3 := by
  have ⟨hint, hne⟩ := integrable_S3_and_integral_eq_one (-5 / 2)
  have hS3 : S3 (-5 / 2) = radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + -5 / 2) * r ^ 2))
      (fun r ↦ (3 + -5 / 2) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-5 / 2))
  rw [hS3] at hint hne ⊢
  refine hasApproxOrder_radialKernel_of_moments hint (by rw [hne]; norm_num) fun k hk ↦ ?_
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl
  · refine ⟨1, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) (by ring) 0 ht.1 ht.2]
    ring
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) (by ring) 1 ht.1 ht.2]
    ring
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) (by ring) 2 ht.1 ht.2]
    ring

/-- Characterization of approximation order `2` for `S3 a02`: it holds if and only if
$a_{02} = -5/2$. -/
theorem hasApproxOrder_two_S3_iff (a02 : ℝ) :
    HasApproxOrder (S3 a02) 2 ↔ a02 = -5 / 2 := by
  constructor
  · intro hao
    have hcont := (contDiff_one_S3 a02).continuous
    have hS3 : S3 a02 = radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
        (fun r ↦ (3 + a02) * (2 - r) ^ 2 * (1 - r)) :=
      funext (S3_def a02)
    rw [hS3] at hcont hao
    have hm := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont (by norm_num) (by ring) hao
      (t := 1 / 4) (by constructor <;> norm_num)
    rw [radialKernel_moment_eq (by norm_num) (by ring) 1 (by norm_num) (by norm_num)] at hm
    linarith
  · rintro rfl
    exact hasApproxOrder_mono (by norm_num) hasApproxOrder_three_S3

/-- Characterization of approximation order `3` for `S3 a02`: it holds if and only if
$a_{02} = -5/2$. -/
theorem hasApproxOrder_three_S3_iff (a02 : ℝ) :
    HasApproxOrder (S3 a02) 3 ↔ a02 = -5 / 2 :=
  ⟨fun h ↦ (hasApproxOrder_two_S3_iff a02).mp (hasApproxOrder_mono (by norm_num) h),
    fun h ↦ h ▸ hasApproxOrder_three_S3⟩

/-- For Keys's parameter $a_{02} = -5/2$, `S3 (-5 / 2)` does not attain approximation order `4`
(the third shift moment at $t_0 = 1/4$ equals `-3 / 32 ≠ 0`). -/
theorem not_hasApproxOrder_four_S3_neg_five_halves : ¬ HasApproxOrder (S3 (-5 / 2)) 4 := by
  have hcont := (contDiff_one_S3 (-5 / 2)).continuous
  have hS3 : S3 (-5 / 2) = radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + -5 / 2) * r ^ 2))
      (fun r ↦ (3 + -5 / 2) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-5 / 2))
  rw [hS3] at hcont ⊢
  refine not_hasApproxOrder_of_moment_ne (k := 3) (by norm_num) hcont (by norm_num) (by norm_num)
    (t₀ := 1 / 4) ⟨by norm_num, by norm_num⟩ ?_
  rw [radialKernel_moment_eq (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)]
  norm_num

/-- No cubic kernel `S3 a02` attains approximation order `4` (`3` is the highest achievable
order). -/
theorem not_hasApproxOrder_four_S3 (a02 : ℝ) : ¬ HasApproxOrder (S3 a02) 4 := by
  intro hao4
  have ha : a02 = -5 / 2 :=
    (hasApproxOrder_three_S3_iff a02).mp (hasApproxOrder_mono (by norm_num) hao4)
  exact not_hasApproxOrder_four_S3_neg_five_halves (ha ▸ hao4)

end

end Papers.arxiv_2511_17232
