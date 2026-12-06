module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Yuanwei Liu, Arumugam
   Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)", arXiv:2502.12365
   (v1), https://arxiv.org/abs/2502.12365. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2502_12365.SystemModel

/-!
# Multiple Pinching Antennas for a Single User (MPSU)

This module formalizes Section III-A and Appendices A and B of Tianwei Hou, Yuanwei Liu, and
Arumugam Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)"
(`arXiv:2502.12365v1`), covering coherent PA placement in the near-zone (NZ) and far-zone (FZ)
regimes, non-uniformity and asymmetry of the optimal PA spacing, effective far-zone array gain,
closed-form ergodic rate, high-SNR asymptotic approximation, and high-SNR slope.

## Main declarations

- `Papers.arxiv_2502_12365.isCoPhased`, `smallScalePhase_cophased`,
  `discreteEffectiveChannelGain_cophased`: waveguide-plus-free-space co-phasing condition, phase
  alignment at the access point, and coherent discrete array gain sum (eqs. 8, 9, 13, A.1, A.4).
- `Papers.arxiv_2502_12365.optimizedPALocation`, `lemma_optimizedPALocation_iff`,
  `lemma_optimizedPALocation`: Lemma 1, closed-form optimal PA offsets
  `x_n = n λ (2 d_0 + n λ) / (2 (d_0 + n λ))` (eq. 10).
- `Papers.arxiv_2502_12365.prop_nonUniformDistribution_deriv_strictAnti`,
  `prop_nonUniformDistribution_spacing_strictAnti`: Proposition 1, strictly decreasing spacing
  derivative (eq. 11).
- `Papers.arxiv_2502_12365.prop_asymmetricDistribution`: Proposition 2, asymmetry between near
  and far arrays.
- `Papers.arxiv_2502_12365.prop_farFieldLocation_tendsto`: Proposition 3, far-zone convergence
  `x_n → n λ` (eq. 12).
- `Papers.arxiv_2502_12365.lemma_fzEffectiveChannelGain`,
  `tendsto_fzEffectiveArrayGainIntegral_mul`: Lemma 2, far-zone effective array gain integral
  `(2 / λ) ln (N λ / d_0 + √(1 + (N λ / d_0) ^ 2))` (eq. 15) and far-zone asymptotic `(B.1)`.
- `Papers.arxiv_2502_12365.integral_logb_two_sq_add`, `integral_logb_two_one_add_div`:
  exact logarithmic-quadratic antiderivative and definite integral (eq. B.4).
- `Papers.arxiv_2502_12365.ergodicRateMPSU`, `theorem_ergodicRateMPSU`: Theorem 1, closed-form
  MPSU ergodic rate (eq. 20).
- `Papers.arxiv_2502_12365.ergodicRateMPSUHighSNR`, `corollary_ergodicRateMPSU_highSNR`:
  Corollary 1, high-SNR asymptotic rate (eq. 21).
- `Papers.arxiv_2502_12365.proposition_highSNRSlope_MPSU`: Proposition 4, high-SNR slope `1 / I`
  (eqs. 23–24).

## Source correspondence

Compiled source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`,
Section III-A, equations `(6)`–`(24)` at `Perform_PA_LoS.tex:175-373`, and Appendices A–B).
-/

public section

namespace Papers.arxiv_2502_12365

open Filter MeasureTheory Set Topology

/-! ### Lemma 1: Coherent PA placement in MPSU (Appendix A) -/

/-- Co-phasing path-length condition `x_n + √(x_n ^ 2 + d_0 ^ 2) = d_0 + n * λ`
(Equations `(A.1)` and `(A.4)`, `Perform_PA_LoS.tex:718-736`). -/
def isCoPhased (lam d0 : ℝ) (n : ℤ) (x : ℝ) : Prop :=
  x + Real.sqrt (x ^ 2 + d0 ^ 2) = d0 + (n : ℝ) * lam

theorem isCoPhased_iff (lam d0 : ℝ) (n : ℤ) (x : ℝ) :
    isCoPhased lam d0 n x ↔ x + Real.sqrt (x ^ 2 + d0 ^ 2) = d0 + (n : ℝ) * lam := by
  unfold isCoPhased
  rfl

/-- Co-phased PAs yield identical received phase at the AP `(0, 0, h)` for every index `n : ℤ`. -/
theorem smallScalePhase_cophased {lam : ℝ} (hlam : lam ≠ 0) {d0 : ℝ} {n : ℤ} {x : ℝ}
    (hcp : isCoPhased lam d0 n x) (x_u : ℝ) :
    smallScalePhase lam (Real.sqrt (x ^ 2 + d0 ^ 2)) (x_u + x) = smallScalePhase lam d0 x_u := by
  have hsum : Real.sqrt (x ^ 2 + d0 ^ 2) + (x_u + x) = d0 + x_u + (n : ℝ) * lam := by
    linarith [show x + Real.sqrt (x ^ 2 + d0 ^ 2) = d0 + (n : ℝ) * lam from hcp]
  rw [smallScalePhase_def, smallScalePhase_def]
  have harg : (-Complex.I * (2 * Real.pi * ((Real.sqrt (x ^ 2 + d0 ^ 2) + (x_u + x) : ℝ) : ℂ) /
      lam)) = (-Complex.I * (2 * Real.pi * ((d0 + x_u : ℝ) : ℂ) / lam)) +
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hsum]
    push_cast
    field_simp [hlam]
    ring
  norm_cast at harg ⊢
  rw [harg, Complex.exp_add]
  push_cast
  rw [← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Equation `(10)` (`Perform_PA_LoS.tex:208`): optimal horizontal offset
`x_n = n λ (2 d_0 + n λ) / (2 (d_0 + n λ))` of the `n`-th PA relative to `x_{ui}`. -/
noncomputable def optimizedPALocation (lam d0 : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) * lam * (2 * d0 + (n : ℝ) * lam) / (2 * (d0 + (n : ℝ) * lam))

theorem optimizedPALocation_def (lam d0 : ℝ) (n : ℤ) :
    optimizedPALocation lam d0 n =
      (n : ℝ) * lam * (2 * d0 + (n : ℝ) * lam) / (2 * (d0 + (n : ℝ) * lam)) := by
  unfold optimizedPALocation
  rfl

@[simp]
theorem optimizedPALocation_zero (lam d0 : ℝ) : optimizedPALocation lam d0 0 = 0 := by
  simp [optimizedPALocation]

/-- Equivalence between the co-phasing condition `isCoPhased lam d0 n x` and the closed-form
position `x = optimizedPALocation lam d0 n` whenever `0 < d0 + n * λ`. -/
theorem lemma_optimizedPALocation_iff {lam d0 : ℝ} (hd0 : 0 < d0) {n : ℤ}
    (hpos : 0 < d0 + (n : ℝ) * lam) (x : ℝ) :
    isCoPhased lam d0 n x ↔ x = optimizedPALocation lam d0 n := by
  have hden : 2 * (d0 + (n : ℝ) * lam) ≠ 0 := by positivity
  constructor
  · intro hcp
    unfold isCoPhased at hcp
    have hsqrt : Real.sqrt (x ^ 2 + d0 ^ 2) = d0 + (n : ℝ) * lam - x := by linarith
    have hsq : x ^ 2 + d0 ^ 2 = (d0 + (n : ℝ) * lam - x) ^ 2 := by
      rw [← hsqrt, Real.sq_sqrt (by positivity)]
    have hlin : 2 * (d0 + (n : ℝ) * lam) * x = (n : ℝ) * lam * (2 * d0 + (n : ℝ) * lam) := by
      linarith
    rw [optimizedPALocation_def, eq_div_iff hden]
    linarith
  · rintro rfl
    unfold isCoPhased
    rw [optimizedPALocation_def]
    have hdiff : d0 + (n : ℝ) * lam -
        (n : ℝ) * lam * (2 * d0 + (n : ℝ) * lam) / (2 * (d0 + (n : ℝ) * lam)) =
        (d0 ^ 2 + (d0 + (n : ℝ) * lam) ^ 2) / (2 * (d0 + (n : ℝ) * lam)) := by
      field_simp [hden]
      ring
    have hrad : ((n : ℝ) * lam * (2 * d0 + (n : ℝ) * lam) / (2 * (d0 + (n : ℝ) * lam))) ^ 2 +
        d0 ^ 2 = ((d0 ^ 2 + (d0 + (n : ℝ) * lam) ^ 2) / (2 * (d0 + (n : ℝ) * lam))) ^ 2 := by
      field_simp [hden]
      ring
    have hnum_nonneg : 0 ≤ (d0 ^ 2 + (d0 + (n : ℝ) * lam) ^ 2) / (2 * (d0 + (n : ℝ) * lam)) := by
      positivity
    rw [hrad, Real.sqrt_sq hnum_nonneg]
    linarith

/-- **Lemma 1** (`Perform_PA_LoS.tex:206-215`, Equation `(10)`):
when `d_0 > N * λ` and `λ > 0`, for every `n ∈ {-N, ..., N}`, the unique co-phased PA offset is
`x_n = n λ (2 d_0 + n λ) / (2 (d_0 + n λ))`. -/
theorem lemma_optimizedPALocation {N : ℕ} {lam d0 : ℝ} (hlam : 0 < lam)
    (hdN : (N : ℝ) * lam < d0) {n : ℤ} (hn : n ∈ Icc (-(N : ℤ)) N) (x : ℝ) :
    isCoPhased lam d0 n x ↔ x = optimizedPALocation lam d0 n := by
  have hd0 : 0 < d0 := lt_of_le_of_lt (by positivity) hdN
  have hn_lower : -(N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hpos : 0 < d0 + (n : ℝ) * lam := by
    nlinarith
  exact lemma_optimizedPALocation_iff hd0 hpos x

/-- Equations `(8)` and `(13)` (`Perform_PA_LoS.tex:188-193, 272-277`): under the co-phased PA
offsets `x_n = optimizedPALocation lam d0 n` (`n ∈ {-N, ..., N}`), the magnitude of the coherent
discrete channel sum equals `(c / (4 * π * f_c)) * ∑ n, (√(x_n ^ 2 + d_0 ^ 2))⁻¹`. -/
theorem discreteEffectiveChannelGain_cophased {N : ℕ} {c f_c lam d0 : ℝ}
    (hc : 0 ≤ c) (hf : 0 ≤ f_c) (hlam : 0 < lam) (hdN : (N : ℝ) * lam < d0) (x_u : ℝ) :
    ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        passChannel c f_c lam (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2))
          (x_u + optimizedPALocation lam d0 n)‖ =
      (c / (4 * Real.pi * f_c)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2))⁻¹ := by
  have hsum :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        passChannel c f_c lam (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2))
          (x_u + optimizedPALocation lam d0 n)) =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (losChannelGain c f_c (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2)) : ℂ)) *
          smallScalePhase lam d0 x_u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_mem : n ∈ Icc (-(N : ℤ)) N := Finset.mem_Icc.mp hn
    have hcp : isCoPhased lam d0 n (optimizedPALocation lam d0 n) :=
      (lemma_optimizedPALocation hlam hdN hn_mem _).mpr rfl
    rw [passChannel_def, smallScalePhase_cophased hlam.ne' hcp x_u]
  rw [hsum, norm_mul, norm_smallScalePhase, mul_one]
  have hreal :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (losChannelGain c f_c (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2)) : ℂ)) =
        ((∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          losChannelGain c f_c (Real.sqrt (optimizedPALocation lam d0 n ^ 2 + d0 ^ 2))) : ℝ) := by
    push_cast
    rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [losChannelGain_def, div_eq_mul_inv, mul_inv, ← mul_assoc]
    ring
  · refine Finset.sum_nonneg fun n _ => ?_
    rw [losChannelGain_def]
    positivity

/-! ### Propositions 1–3: Spatial distribution in Near-Zone and Far-Zone -/

/-- Continuous index interpolation `x(t) = t λ (2 d_0 + t λ) / (2 (d_0 + t λ))` used in
Proposition 1 (Equation `(11)`, `Perform_PA_LoS.tex:223`). -/
noncomputable def optimizedPALocationCont (lam d0 t : ℝ) : ℝ :=
  t * lam * (2 * d0 + t * lam) / (2 * (d0 + t * lam))

theorem optimizedPALocationCont_def (lam d0 t : ℝ) :
    optimizedPALocationCont lam d0 t =
      t * lam * (2 * d0 + t * lam) / (2 * (d0 + t * lam)) := by
  unfold optimizedPALocationCont
  rfl

/-- Equation `(11)` (`Perform_PA_LoS.tex:223`): derivative of `optimizedPALocationCont`
with respect to the antenna index `t`. -/
theorem hasDerivAt_optimizedPALocationCont {lam d0 t : ℝ} (hden : d0 + t * lam ≠ 0) :
    HasDerivAt (optimizedPALocationCont lam d0)
      (lam / 2 + lam * d0 ^ 2 / (2 * (d0 + t * lam) ^ 2)) t := by
  unfold optimizedPALocationCont
  have h2 : 2 * (d0 + t * lam) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s => s * lam * (2 * d0 + s * lam))
      (1 * lam * (2 * d0 + t * lam) + t * lam * (0 + 1 * lam)) t := by
    refine ((hasDerivAt_id' t).mul_const lam).mul ?_
    exact (hasDerivAt_const t (2 * d0)).add ((hasDerivAt_id' t).mul_const lam)
  have hden' : HasDerivAt (fun s => 2 * (d0 + s * lam)) (2 * (0 + 1 * lam)) t := by
    exact ((hasDerivAt_const t d0).add ((hasDerivAt_id' t).mul_const lam)).const_mul 2
  convert hnum.div hden' h2 using 1
  have hsq : (2 * (d0 + t * lam)) ^ 2 ≠ 0 := by positivity
  have hsq2 : 2 * (d0 + t * lam) ^ 2 ≠ 0 := by positivity
  rw [div_add_div _ _ two_ne_zero hsq2, div_eq_div_iff (by positivity) hsq]
  ring

/-- **Proposition 1** (`Perform_PA_LoS.tex:219-231`, part 1):
the spacing derivative `t ↦ λ / 2 + λ d_0 ^ 2 / (2 (d_0 + t λ) ^ 2)` is strictly decreasing on
`{t | 0 < d_0 + t λ}`, proving that PA spacing is non-uniform in the near zone. -/
theorem prop_nonUniformDistribution_deriv_strictAnti {lam d0 : ℝ} (hlam : 0 < lam) (hd0 : 0 < d0) :
    StrictAntiOn (fun t => lam / 2 + lam * d0 ^ 2 / (2 * (d0 + t * lam) ^ 2))
      {t : ℝ | 0 < d0 + t * lam} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [mem_ofPred_eq] at ht₁ ht₂
  have h1 : d0 + t₁ * lam < d0 + t₂ * lam := by nlinarith
  have hsq : (d0 + t₁ * lam) ^ 2 < (d0 + t₂ * lam) ^ 2 := by nlinarith
  have hdiv : lam * d0 ^ 2 / (2 * (d0 + t₂ * lam) ^ 2) <
      lam * d0 ^ 2 / (2 * (d0 + t₁ * lam) ^ 2) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    linarith
  linarith

/-- Discrete PA spacing `Δ x_n = x_{n+1} - x_n`. -/
noncomputable def paSpacing (lam d0 : ℝ) (n : ℤ) : ℝ :=
  optimizedPALocation lam d0 (n + 1) - optimizedPALocation lam d0 n

theorem paSpacing_def (lam d0 : ℝ) (n : ℤ) :
    paSpacing lam d0 n = optimizedPALocation lam d0 (n + 1) - optimizedPALocation lam d0 n := by
  unfold paSpacing
  rfl

/-- **Proposition 1** (`Perform_PA_LoS.tex:219-231`, part 2):
the discrete PA spacings `Δ x_n = x_{n+1} - x_n` strictly decrease with `n` (`Δ x_{n+1} < Δ x_n`),
so the PA spacing is non-constant. -/
theorem prop_nonUniformDistribution_spacing_strictAnti {lam d0 : ℝ} (hlam : 0 < lam) (hd0 : 0 < d0)
    {n : ℤ} (h0 : 0 < d0 + (n : ℝ) * lam) (h2 : 0 < d0 + ((n + 2 : ℤ) : ℝ) * lam) :
    paSpacing lam d0 (n + 1) < paSpacing lam d0 n := by
  set u : ℝ := (n : ℝ) * lam
  have h0u : 0 < d0 + u := h0
  have h2u : 0 < d0 + u + 2 * lam := by
    convert h2 using 1
    simp only [u]
    push_cast
    ring
  have h1u : 0 < d0 + u + lam := by linarith
  have hloc0 : optimizedPALocation lam d0 n = u * (2 * d0 + u) / (2 * (d0 + u)) := by
    simp [optimizedPALocation, u]
  have hloc1 : optimizedPALocation lam d0 (n + 1) =
      (u + lam) * (2 * d0 + (u + lam)) / (2 * (d0 + u + lam)) := by
    unfold optimizedPALocation
    simp only [u]
    push_cast
    congr 1 <;> ring
  have hloc2 : optimizedPALocation lam d0 (n + 1 + 1) =
      (u + 2 * lam) * (2 * d0 + (u + 2 * lam)) / (2 * (d0 + u + 2 * lam)) := by
    unfold optimizedPALocation
    simp only [u]
    push_cast
    congr 1 <;> ring
  have hdiff : paSpacing lam d0 n - paSpacing lam d0 (n + 1) =
      lam ^ 2 * d0 ^ 2 / ((d0 + u) * (d0 + u + lam) * (d0 + u + 2 * lam)) := by
    unfold paSpacing
    rw [hloc0, hloc1, hloc2]
    have hd0' : 2 * (d0 + u) ≠ 0 := by positivity
    have hd1' : 2 * (d0 + u + lam) ≠ 0 := by positivity
    have hd2' : 2 * (d0 + u + 2 * lam) ≠ 0 := by positivity
    field_simp [hd0', hd1', hd2']
    ring
  have hpos : 0 < paSpacing lam d0 n - paSpacing lam d0 (n + 1) := by
    rw [hdiff]
    positivity
  linarith

/-- **Proposition 2**:
for `0 < |n| λ < d_0`, the near-array distance `|x_{-|n|}|` strictly exceeds the far-array
distance `x_{|n|}`, so the NA and FA distributions are asymmetric (`|x_{-|n|}| ≠ x_{|n|}`). -/
theorem prop_asymmetricDistribution {lam d0 : ℝ} (hlam : 0 < lam) (hd0 : 0 < d0) {n : ℤ}
    (hn : n ≠ 0) (hdn : ((|n| : ℤ) : ℝ) * lam < d0) :
    optimizedPALocation lam d0 |n| < |optimizedPALocation lam d0 (-|n|)| ∧
      |optimizedPALocation lam d0 (-|n|)| ≠ optimizedPALocation lam d0 |n| := by
  set m : ℝ := ((|n| : ℤ) : ℝ)
  have hm_pos : 0 < m := Int.cast_pos.mpr (abs_pos.mpr hn)
  have hsub_pos : 0 < d0 - m * lam := sub_pos.mpr hdn
  have hadd_pos : 0 < d0 + m * lam := by positivity
  have hpos_val : optimizedPALocation lam d0 |n| =
      m * lam * (2 * d0 + m * lam) / (2 * (d0 + m * lam)) := by
    simp [optimizedPALocation, m]
  have hneg_val : optimizedPALocation lam d0 (-|n|) =
      -(m * lam * (2 * d0 - m * lam) / (2 * (d0 - m * lam))) := by
    unfold optimizedPALocation
    simp only [m]
    push_cast
    ring
  have hneg_nonpos : optimizedPALocation lam d0 (-|n|) ≤ 0 := by
    rw [hneg_val]
    have hnum : 0 ≤ m * lam * (2 * d0 - m * lam) :=
      mul_nonneg (mul_nonneg hm_pos.le hlam.le) (by linarith)
    have hq : 0 ≤ m * lam * (2 * d0 - m * lam) / (2 * (d0 - m * lam)) :=
      div_nonneg hnum (by linarith)
    linarith
  have habs_eq : |optimizedPALocation lam d0 (-|n|)| =
      m * lam * (2 * d0 - m * lam) / (2 * (d0 - m * lam)) := by
    rw [abs_of_nonpos hneg_nonpos, hneg_val, neg_neg]
  have hgap : |optimizedPALocation lam d0 (-|n|)| - optimizedPALocation lam d0 |n| =
      m ^ 2 * lam ^ 2 * d0 / ((d0 - m * lam) * (d0 + m * lam)) := by
    rw [habs_eq, hpos_val]
    have h1 : 2 * (d0 - m * lam) ≠ 0 := by positivity
    have h2 : 2 * (d0 + m * lam) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hgt : optimizedPALocation lam d0 |n| < |optimizedPALocation lam d0 (-|n|)| := by
    have hpos : 0 < |optimizedPALocation lam d0 (-|n|)| - optimizedPALocation lam d0 |n| := by
      rw [hgap]
      positivity
    linarith
  exact ⟨hgt, hgt.ne'⟩

/-- Exact far-zone approximation residual `x_n - n λ = -(n λ) ^ 2 / (2 (d_0 + n λ))`. -/
theorem prop_farFieldLocation_error {lam d0 : ℝ} {n : ℤ} (hden : d0 + (n : ℝ) * lam ≠ 0) :
    optimizedPALocation lam d0 n - (n : ℝ) * lam =
      -(((n : ℝ) * lam) ^ 2 / (2 * (d0 + (n : ℝ) * lam))) := by
  rw [optimizedPALocation_def]
  have h2 : 2 * (d0 + (n : ℝ) * lam) ≠ 0 := by positivity
  field_simp [h2]
  ring

/-- **Proposition 3** (`Perform_PA_LoS.tex:256-264`, Equation `(12)`):
in the far-zone regime `d_0 → ∞`, the optimal PA offset `x_n` converges to `n λ`. -/
theorem prop_farFieldLocation_tendsto (lam : ℝ) (n : ℤ) :
    Tendsto (fun d0 => optimizedPALocation lam d0 n) atTop (nhds ((n : ℝ) * lam)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : (fun d0 => ‖optimizedPALocation lam d0 n - (n : ℝ) * lam‖) =ᶠ[atTop]
      (fun d0 => ((n : ℝ) * lam) ^ 2 / (2 * (d0 + (n : ℝ) * lam))) := by
    filter_upwards [eventually_gt_atTop (|(n : ℝ) * lam|)] with d0 hd0
    have hpos : 0 < d0 + (n : ℝ) * lam := by
      linarith [neg_abs_le ((n : ℝ) * lam)]
    rw [prop_farFieldLocation_error hpos.ne', Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hden : Tendsto (fun d0 => 2 * (d0 + (n : ℝ) * lam)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop _ tendsto_id).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop hden

/-! ### Lemma 2: Effective far-zone array gain integral -/

/-- Continuous-aperture far-zone array gain integral
`∫_{-N}^N (d_0 ^ 2 + t ^ 2 λ ^ 2)^{-1/2} dt` (Equation `(14)`, `Perform_PA_LoS.tex:280`). -/
noncomputable def fzEffectiveArrayGainIntegral (N lam d0 : ℝ) : ℝ :=
  ∫ t in (-N)..N, (Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2))⁻¹

theorem fzEffectiveArrayGainIntegral_def (N lam d0 : ℝ) :
    fzEffectiveArrayGainIntegral N lam d0 =
      ∫ t in (-N)..N, (Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2))⁻¹ := by
  unfold fzEffectiveArrayGainIntegral
  rfl

private theorem hasDerivAt_arsinh_scaled {lam d0 : ℝ} (hlam : 0 < lam) (hd0 : 0 < d0) (t : ℝ) :
    HasDerivAt (fun s => lam⁻¹ * Real.log (s * lam / d0 + Real.sqrt (1 + (s * lam / d0) ^ 2)))
      (Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2))⁻¹ t := by
  set u := t * lam / d0
  set r := Real.sqrt (1 + u ^ 2)
  have hu : HasDerivAt (fun s => s * lam / d0) (lam / d0) t := by
    simpa using ((hasDerivAt_id' t).mul_const lam).div_const d0
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have hsq : HasDerivAt (fun s => (s * lam / d0) ^ 2) (2 * u * (lam / d0)) t := by
    have hm := hu.mul hu
    have hfn : ((fun s => s * lam / d0) * fun s => s * lam / d0) =
        fun s => (s * lam / d0) ^ 2 := by
      ext s
      simp [sq]
    rw [hfn] at hm
    convert hm using 1
    ring
  have hinner : HasDerivAt (fun s => 1 + (s * lam / d0) ^ 2) (2 * u * (lam / d0)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).add hsq
    have hfn : ((fun _ : ℝ => (1 : ℝ)) + fun s => (s * lam / d0) ^ 2) =
        fun s => 1 + (s * lam / d0) ^ 2 := rfl
    rw [hfn] at h1
    simpa [u] using h1
  have hr : HasDerivAt (fun s => Real.sqrt (1 + (s * lam / d0) ^ 2))
      ((1 / (2 * Real.sqrt (1 + u ^ 2))) * (2 * u * (lam / d0))) t :=
    (Real.hasDerivAt_sqrt h1u2.ne').comp t hinner
  have harg_pos : 0 < u + r := by
    have habs : |u| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    linarith [neg_abs_le u]
  have hsum_deriv : HasDerivAt (fun s => s * lam / d0 + Real.sqrt (1 + (s * lam / d0) ^ 2))
      (lam / d0 + (1 / (2 * r)) * (2 * u * (lam / d0))) t := by
    have h1 := hu.add hr
    have hfn : ((fun s => s * lam / d0) + fun s => Real.sqrt (1 + (s * lam / d0) ^ 2)) =
        fun s => s * lam / d0 + Real.sqrt (1 + (s * lam / d0) ^ 2) := rfl
    rw [hfn] at h1
    simpa [r] using h1
  have hlog : HasDerivAt
      (fun s => Real.log (s * lam / d0 + Real.sqrt (1 + (s * lam / d0) ^ 2)))
      ((lam / d0 + (1 / (2 * r)) * (2 * u * (lam / d0))) / (u + r)) t :=
    hsum_deriv.log harg_pos.ne'
  convert hlog.const_mul lam⁻¹ using 1
  have hr_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr h1u2
  have hur_ne : u + r ≠ 0 := harg_pos.ne'
  have hsqrt_eq : Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2) = d0 * r := by
    calc
      Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2)
        = Real.sqrt (d0 ^ 2 * (1 + u ^ 2)) := by
            congr 1
            simp only [u]
            field_simp [hd0.ne']
      _ = Real.sqrt (d0 ^ 2) * Real.sqrt (1 + u ^ 2) := Real.sqrt_mul (sq_nonneg d0) _
      _ = d0 * r := by rw [Real.sqrt_sq hd0.le]
  rw [hsqrt_eq]
  field_simp [hlam.ne', hd0.ne', hr_ne, hur_ne]
  exact add_comm u r

/-- **Lemma 2** (`Perform_PA_LoS.tex:288-305`, Equation `(15)`):
for `λ > 0` and `d_0 > 0`,
`∫_{-N}^N (d_0 ^ 2 + t ^ 2 λ ^ 2)^{-1/2} dt = (2 / λ) ln (N λ / d_0 + √(1 + (N λ / d_0) ^ 2))`. -/
theorem lemma_fzEffectiveChannelGain (N : ℝ) {lam d0 : ℝ} (hlam : 0 < lam) (hd0 : 0 < d0) :
    fzEffectiveArrayGainIntegral N lam d0 =
      (2 / lam) * Real.log (N * lam / d0 + Real.sqrt (1 + (N * lam / d0) ^ 2)) := by
  unfold fzEffectiveArrayGainIntegral
  have hcont : Continuous fun t : ℝ => (Real.sqrt (d0 ^ 2 + t ^ 2 * lam ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -N) (b := N)
    (fun t _ => hasDerivAt_arsinh_scaled hlam hd0 t)
    (hcont.intervalIntegrable (-N) N)
  rw [hftc]
  set a := N * lam / d0
  set r := Real.sqrt (1 + a ^ 2)
  have hr2 : r ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a + r := by
    have habs : |a| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    linarith [neg_abs_le a]
  have hneg_pos : 0 < -a + r := by
    have habs : |a| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    linarith [le_abs_self a]
  have hneg_simp : -N * lam / d0 + Real.sqrt (1 + (-N * lam / d0) ^ 2) = -a + r := by
    simp only [a, r]
    ring_nf
  rw [hneg_simp, ← mul_sub, ← Real.log_div ha_pos.ne' hneg_pos.ne']
  have hquot : (a + r) / (-a + r) = (a + r) ^ 2 := by
    rw [div_eq_iff hneg_pos.ne']
    nlinarith [hr2]
  rw [hquot, Real.log_pow]
  ring

/-- Far-zone asymptotic limit (Appendix B, Equation `(B.1)`, `Perform_PA_LoS.tex:749-750`):
for `λ > 0` and `0 ≤ N`, `d_0 * fzEffectiveArrayGainIntegral N λ d_0 → 2 * N` as `d_0 → ∞`,
corresponding to `ln(N λ / d_0 + √(1 + (N λ / d_0)^2)) / (N λ / d_0) → 1`. -/
theorem tendsto_fzEffectiveArrayGainIntegral_mul {N lam : ℝ} (hN : 0 ≤ N) (hlam : 0 < lam) :
    Tendsto (fun d0 => d0 * fzEffectiveArrayGainIntegral N lam d0) atTop (nhds (2 * N)) := by
  rcases eq_or_lt_of_le hN with rfl | hN_pos
  · have hzero : ∀ᶠ d0 : ℝ in atTop, d0 * fzEffectiveArrayGainIntegral 0 lam d0 = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d0 hd0
      rw [lemma_fzEffectiveChannelGain 0 hlam hd0]
      simp
    refine Tendsto.congr' (Filter.EventuallyEq.symm hzero) ?_
    simp
  · set c : ℝ := N * lam
    have hc : 0 < c := mul_pos hN_pos hlam
    have hlog_deriv : HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (1 + x ^ 2))) 1 0 := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
        have hm := (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
        have hfn : ((fun x : ℝ => x) * fun x : ℝ => x) = fun x : ℝ => x ^ 2 := by
          ext x; simp [sq]
        rw [hfn] at hm
        convert hm using 1
        ring
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := by
        have ha := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hsq
        have hfn : ((fun _ : ℝ => (1 : ℝ)) + fun x : ℝ => x ^ 2) = fun x : ℝ => 1 + x ^ 2 := rfl
        rw [hfn] at ha
        simpa using ha
      have hr : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) 0 0 := by
        have h := h1.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
        convert h using 1
        ring
      have hsum : HasDerivAt (fun x : ℝ => x + Real.sqrt (1 + x ^ 2)) 1 0 := by
        have ha := (hasDerivAt_id' 0).add hr
        have hfn : ((fun x : ℝ => x) + fun x : ℝ => Real.sqrt (1 + x ^ 2)) =
            fun x : ℝ => x + Real.sqrt (1 + x ^ 2) := rfl
        rw [hfn] at ha
        simpa using ha
      have hlog := hsum.log (by norm_num : ((0 : ℝ) + Real.sqrt (1 + (0 : ℝ) ^ 2)) ≠ 0)
      simpa using hlog
    have hslope : Tendsto (fun x : ℝ => Real.log (x + Real.sqrt (1 + x ^ 2)) / x)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
    have hu : Tendsto (fun d0 : ℝ => c / d0) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hu_ne : ∀ᶠ d0 : ℝ in atTop, c / d0 ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d0 hd0
      exact div_ne_zero hc.ne' hd0.ne'
    have hu_within : Tendsto (fun d0 : ℝ => c / d0) atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, hu_ne⟩
    have hcomp := hslope.comp hu_within
    have hrew : ∀ᶠ d0 : ℝ in atTop,
        d0 * fzEffectiveArrayGainIntegral N lam d0 =
          (2 * N) * (Real.log (c / d0 + Real.sqrt (1 + (c / d0) ^ 2)) / (c / d0)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d0 hd0
      rw [lemma_fzEffectiveChannelGain N hlam hd0]
      simp only [c]
      field_simp [hlam.ne', hN_pos.ne', hd0.ne']
    refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
    simpa using hcomp.const_mul (2 * N)

/-- Algebraic far-zone SNR step combining Equation `(18)` (`Perform_PA_LoS.tex:308`) with the
`(B.1)` limit `ln(N λ / d_0 + √(1 + (N λ / d_0)^2)) ≈ N λ / d_0` to yield Equation `(B.2)`
(`Perform_PA_LoS.tex:754-755`): `2 N γ P_i / d_0 ^ 2`. -/
theorem snr_fzEffective_eq {N : ℕ} (hN : 0 < N) {lam d0 gamma P : ℝ}
    (hlam : lam ≠ 0) (hd0 : d0 ≠ 0) :
    ((2 / lam) * ((N : ℝ) * lam / d0)) ^ 2 * gamma * P / (2 * (N : ℝ)) =
      2 * (N : ℝ) * gamma * P / d0 ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hlam, hd0, hN']

/-! ### Exact logarithmic-quadratic integral (Appendix B, Equation `(B.4)`) -/

private theorem hasDerivAt_x_log_sq_add {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t => t * Real.log (t ^ 2 + a) +
      2 * Real.sqrt a * Real.arctan (t / Real.sqrt a) - 2 * t)
      (Real.log (x ^ 2 + a)) x := by
  have hxa : 0 < x ^ 2 + a := by positivity
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq_deriv : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    have hm := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hfn : ((fun t : ℝ => t) * fun t : ℝ => t) = fun t : ℝ => t ^ 2 := by
      ext t
      simp [sq]
    rw [hfn] at hm
    convert hm using 1
    ring
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + a) (2 * x) x := by
    simpa using hsq_deriv.add_const a
  have hlog : HasDerivAt (fun t => Real.log (t ^ 2 + a)) (2 * x / (x ^ 2 + a)) x :=
    hinner.log hxa.ne'
  have h1 : HasDerivAt (fun t => t * Real.log (t ^ 2 + a))
      (1 * Real.log (x ^ 2 + a) + x * (2 * x / (x ^ 2 + a))) x :=
    (hasDerivAt_id' x).mul hlog
  have h2 : HasDerivAt (fun t => 2 * Real.sqrt a * Real.arctan (t / Real.sqrt a))
      (2 * Real.sqrt a * (1 / (1 + (x / Real.sqrt a) ^ 2) * (1 / Real.sqrt a))) x :=
    (HasDerivAt.arctan ((hasDerivAt_id' x).div_const (Real.sqrt a))).const_mul (2 * Real.sqrt a)
  have h3 : HasDerivAt (fun t => 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  convert (h1.add h2).sub h3 using 1
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  field_simp [hxa.ne', hsqa.ne']
  nlinarith [hsq]

/-- Equation `(B.4)` (`Perform_PA_LoS.tex:769-774`): for `a > 0`,
`∫_0^D log_2(y^2 + a) dy = D log_2(D^2 + a) + (2 / ln 2) √a arctan(D / √a) - 2 D / ln 2`. -/
theorem integral_logb_two_sq_add (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ y in (0 : ℝ)..D, Real.logb 2 (y ^ 2 + a) =
      D * Real.logb 2 (D ^ 2 + a) +
        (2 / Real.log 2) * Real.sqrt a * Real.arctan (D / Real.sqrt a) -
        2 * D / Real.log 2 := by
  have hcont : ContinuousOn (fun y : ℝ => Real.log (y ^ 2 + a)) (uIcc 0 D) := by
    refine ContinuousOn.log ?_ (fun y _ => by positivity)
    fun_prop
  have hint : ∫ y in (0 : ℝ)..D, Real.log (y ^ 2 + a) =
      D * Real.log (D ^ 2 + a) + 2 * Real.sqrt a * Real.arctan (D / Real.sqrt a) - 2 * D := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_x_log_sq_add ha y)
      hcont.intervalIntegrable]
    simp
  simp only [Real.logb, div_eq_mul_inv, intervalIntegral.integral_mul_const, hint]
  ring

/-- Normalized definite integral `(1 / D) ∫_0^D log_2(1 + c / (y^2 + h^2)) dy` appearing in both
Theorem 1 (`c = 2 N γ P_i`) and Theorem 2 (`c = γ P_i`). -/
theorem integral_logb_two_one_add_div {D h c : ℝ} (hD : 0 < D) (hh : 0 < h) (hc : 0 ≤ c) :
    D⁻¹ * ∫ y in (0 : ℝ)..D, Real.logb 2 (1 + c / (y ^ 2 + h ^ 2)) =
      Real.logb 2 (1 + c / (D ^ 2 + h ^ 2)) +
        (2 / (D * Real.log 2)) *
          (Real.sqrt (h ^ 2 + c) * Real.arctan (D / Real.sqrt (h ^ 2 + c)) -
            h * Real.arctan (D / h)) := by
  have hrewrite : ∀ y ∈ uIcc (0 : ℝ) D,
      Real.logb 2 (1 + c / (y ^ 2 + h ^ 2)) =
        Real.logb 2 (y ^ 2 + (h ^ 2 + c)) - Real.logb 2 (y ^ 2 + h ^ 2) := by
    intro y _
    have hyh : 0 < y ^ 2 + h ^ 2 := by positivity
    have hyhc : 0 < y ^ 2 + (h ^ 2 + c) := by positivity
    have h1 : 1 + c / (y ^ 2 + h ^ 2) = (y ^ 2 + (h ^ 2 + c)) / (y ^ 2 + h ^ 2) := by
      field_simp [hyh.ne']
      ring
    rw [h1, Real.logb_div hyhc.ne' hyh.ne']
  rw [intervalIntegral.integral_congr hrewrite]
  have hint1 : IntervalIntegrable (fun y : ℝ => Real.logb 2 (y ^ 2 + (h ^ 2 + c))) volume 0 D := by
    refine ContinuousOn.intervalIntegrable ?_
    unfold Real.logb
    refine (ContinuousOn.log ?_ (fun y _ => by positivity)).div_const _
    fun_prop
  have hint2 : IntervalIntegrable (fun y : ℝ => Real.logb 2 (y ^ 2 + h ^ 2)) volume 0 D := by
    refine ContinuousOn.intervalIntegrable ?_
    unfold Real.logb
    refine (ContinuousOn.log ?_ (fun y _ => by positivity)).div_const _
    fun_prop
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_logb_two_sq_add D (by positivity),
    integral_logb_two_sq_add D (by positivity),
    Real.sqrt_sq hh.le]
  have hDh : 0 < D ^ 2 + h ^ 2 := by positivity
  have hDhc : 0 < D ^ 2 + (h ^ 2 + c) := by positivity
  have hlog_eq : Real.logb 2 (1 + c / (D ^ 2 + h ^ 2)) =
      Real.logb 2 (D ^ 2 + (h ^ 2 + c)) - Real.logb 2 (D ^ 2 + h ^ 2) := by
    have h1 : 1 + c / (D ^ 2 + h ^ 2) = (D ^ 2 + (h ^ 2 + c)) / (D ^ 2 + h ^ 2) := by
      field_simp [hDh.ne']
      ring
    rw [h1, Real.logb_div hDhc.ne' hDh.ne']
  rw [hlog_eq]
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hD.ne', hln2]
  ring

/-! ### Theorem 1, Corollary 1, and Proposition 4: MPSU Ergodic Rate and High-SNR Regime -/

/-- Instantaneous achievable rate `(1 / I) log_2(1 + 2 N γ P_i / (y_{ui}^2 + h^2))` of user `i` in
the far-zone MPSU scenario (Appendix B, Equation `(B.2)`, `Perform_PA_LoS.tex:754`). -/
noncomputable def instRateMPSU (I N : ℕ) (gamma P h y : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (y ^ 2 + h ^ 2))

theorem instRateMPSU_def (I N : ℕ) (gamma P h y : ℝ) :
    instRateMPSU I N gamma P h y =
      (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (y ^ 2 + h ^ 2)) := by
  unfold instRateMPSU
  rfl

/-- Equation `(20)` (`Perform_PA_LoS.tex:327`): closed-form ergodic rate
`R_{i,mPAs}` of user `i` in the MPSU scenario. -/
noncomputable def ergodicRateMPSU (I N : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) +
    (2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
          Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
        h * Real.arctan (D / h))

theorem ergodicRateMPSU_def (I N : ℕ) (gamma P D h : ℝ) :
    ergodicRateMPSU I N gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) +
        (2 / ((I : ℝ) * D * Real.log 2)) *
          (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
              Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
            h * Real.arctan (D / h)) := by
  unfold ergodicRateMPSU
  rfl

/-- **Theorem 1** (`Perform_PA_LoS.tex:325-336`, Equation `(20)`):
under uniform floor placement `y_{ui} ~ Uniform(0, D)`, the ergodic rate
`𝔼{instRateMPSU I N gamma P h y_{ui}}` equals `ergodicRateMPSU I N gamma P D h`. -/
theorem theorem_ergodicRateMPSU {I N : ℕ} (hI : 0 < I) {gamma P D h : ℝ} (hgamma : 0 ≤ gamma)
    (hP : 0 ≤ P) (hD : 0 < D) (hh : 0 < h) :
    ∫ y, instRateMPSU I N gamma P h y ∂floorCoordMeasure D = ergodicRateMPSU I N gamma P D h := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  rw [integral_floorCoordMeasure hD]
  simp only [instRateMPSU, intervalIntegral.integral_const_mul]
  have hmain := integral_logb_two_one_add_div hD hh (c := 2 * (N : ℝ) * gamma * P) (by positivity)
  calc
    D⁻¹ * ((1 / (I : ℝ)) * ∫ y in (0 : ℝ)..D,
          Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (y ^ 2 + h ^ 2)))
      = (1 / (I : ℝ)) * (D⁻¹ * ∫ y in (0 : ℝ)..D,
          Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (y ^ 2 + h ^ 2))) := by ring
    _ = (1 / (I : ℝ)) * (Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) +
          (2 / (D * Real.log 2)) *
            (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
                Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
              h * Real.arctan (D / h))) := by rw [hmain]
    _ = ergodicRateMPSU I N gamma P D h := by
          unfold ergodicRateMPSU
          field_simp [hI'.ne', hD.ne']

/-- Equation `(21)` (`Perform_PA_LoS.tex:341`): high-SNR asymptotic approximation
`\bar{R}_{i,mPAs}` of the MPSU ergodic rate. -/
noncomputable def ergodicRateMPSUHighSNR (I N : ℕ) (gamma P D h : ℝ) : ℝ :=
  (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) +
    2 / ((I : ℝ) * Real.log 2) -
    2 * h / ((I : ℝ) * D * Real.log 2) * Real.arctan (D / h)

theorem ergodicRateMPSUHighSNR_def (I N : ℕ) (gamma P D h : ℝ) :
    ergodicRateMPSUHighSNR I N gamma P D h =
      (1 / (I : ℝ)) * Real.logb 2 (1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2)) +
        2 / ((I : ℝ) * Real.log 2) -
        2 * h / ((I : ℝ) * D * Real.log 2) * Real.arctan (D / h) := by
  unfold ergodicRateMPSUHighSNR
  rfl

/-- Helper limit `√(h^2 + c * P) * arctan(D / √(h^2 + c * P)) → D` as `P → ∞` for `c > 0`. -/
theorem tendsto_sqrt_mul_arctan_div {D h c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    Tendsto (fun P => Real.sqrt (h ^ 2 + c * P) * Real.arctan (D / Real.sqrt (h ^ 2 + c * P)))
      atTop (nhds D) := by
  have hinner : Tendsto (fun P => h ^ 2 + c * P) atTop atTop :=
    tendsto_atTop_add_const_left atTop (h ^ 2) (tendsto_id.const_mul_atTop hc)
  have hsq : Tendsto (fun P => Real.sqrt (h ^ 2 + c * P)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hinner
  have hu : Tendsto (fun P => D / Real.sqrt (h ^ 2 + c * P)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hderiv : HasDerivAt Real.arctan 1 0 := by
    simpa using Real.hasDerivAt_arctan (0 : ℝ)
  have hslope : Tendsto (fun u => Real.arctan u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hu_ne : ∀ᶠ P in atTop, D / Real.sqrt (h ^ 2 + c * P) ≠ 0 := by
    filter_upwards [hsq.eventually_gt_atTop 0] with P hP
    exact div_ne_zero hD.ne' hP.ne'
  have hu_within : Tendsto (fun P => D / Real.sqrt (h ^ 2 + c * P)) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hu_ne⟩
  have hcomp : Tendsto (fun P => Real.arctan (D / Real.sqrt (h ^ 2 + c * P)) /
      (D / Real.sqrt (h ^ 2 + c * P))) atTop (nhds 1) :=
    hslope.comp hu_within
  have hrew : ∀ᶠ P in atTop,
      Real.sqrt (h ^ 2 + c * P) * Real.arctan (D / Real.sqrt (h ^ 2 + c * P)) =
        D * (Real.arctan (D / Real.sqrt (h ^ 2 + c * P)) /
          (D / Real.sqrt (h ^ 2 + c * P))) := by
    filter_upwards [hsq.eventually_gt_atTop 0] with P hP
    field_simp [hD.ne', hP.ne']
  refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
  simpa using hcomp.const_mul D

/-- **Corollary 1** (`Perform_PA_LoS.tex:339-350`, Equation `(21)`):
as `P_i → ∞`, the difference `R_{i,mPAs}(P_i) - \bar{R}_{i,mPAs}(P_i)` converges to `0`. -/
theorem corollary_ergodicRateMPSU_highSNR {I N : ℕ} (hI : 0 < I) (hN : 0 < N) {gamma D h : ℝ}
    (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) :
    Tendsto (fun P => ergodicRateMPSU I N gamma P D h - ergodicRateMPSUHighSNR I N gamma P D h)
      atTop (nhds 0) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiff : (fun P => ergodicRateMPSU I N gamma P D h - ergodicRateMPSUHighSNR I N gamma P D h) =
      fun P => (2 / ((I : ℝ) * D * Real.log 2)) *
        (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
            Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) - D) := by
    ext P
    unfold ergodicRateMPSU ergodicRateMPSUHighSNR
    field_simp [hI'.ne', hD.ne', hln2]
    ring
  rw [hdiff]
  have hbase := tendsto_sqrt_mul_arctan_div (h := h) hD (c := 2 * (N : ℝ) * gamma) (by positivity)
  simpa using (hbase.sub_const D).const_mul (2 / ((I : ℝ) * D * Real.log 2))

/-- Helper limit `log_2(1 + a * P) / log_2(1 + b * P) → 1` as `P → ∞` for `a > 0, b > 0`. -/
theorem tendsto_logb_two_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun P => Real.logb 2 (1 + a * P) / Real.logb 2 (1 + b * P)) atTop (nhds 1) := by
  have hlog_eq : ∀ᶠ P in atTop,
      Real.logb 2 (1 + a * P) / Real.logb 2 (1 + b * P) =
        (Real.log (1 / P + a) + Real.log P) / (Real.log (1 / P + b) + Real.log P) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have hpa : 0 < 1 / P + a := by positivity
    have hpb : 0 < 1 / P + b := by positivity
    have hfa : 1 + a * P = (1 / P + a) * P := by field_simp [hP.ne']
    have hfb : 1 + b * P = (1 / P + b) * P := by field_simp [hP.ne']
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.logb]
    rw [hfa, hfb, Real.log_mul hpa.ne' hP.ne', Real.log_mul hpb.ne' hP.ne']
    field_simp [hln2]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hlog_eq) ?_
  have hlim_a : Tendsto (fun P : ℝ => Real.log (1 / P + a)) atTop (nhds (Real.log a)) := by
    refine (Real.continuousAt_log ha.ne').tendsto.comp ?_
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add_const a
  have hlim_b : Tendsto (fun P : ℝ => Real.log (1 / P + b)) atTop (nhds (Real.log b)) := by
    refine (Real.continuousAt_log hb.ne').tendsto.comp ?_
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add_const b
  have hrew2 : ∀ᶠ P in atTop,
      (Real.log (1 / P + a) + Real.log P) / (Real.log (1 / P + b) + Real.log P) =
        (Real.log (1 / P + a) / Real.log P + 1) / (Real.log (1 / P + b) / Real.log P + 1) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with P hP
    have hlogP : Real.log P ≠ 0 := by linarith
    field_simp [hlogP]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hrew2) ?_
  have hq_a : Tendsto (fun P : ℝ => Real.log (1 / P + a) / Real.log P) atTop (nhds 0) :=
    hlim_a.div_atTop Real.tendsto_log_atTop
  have hq_b : Tendsto (fun P : ℝ => Real.log (1 / P + b) / Real.log P) atTop (nhds 0) :=
    hlim_b.div_atTop Real.tendsto_log_atTop
  have hq_a1 : Tendsto (fun P : ℝ => Real.log (P⁻¹ + a) / Real.log P + 1) atTop (nhds 1) := by
    simpa [one_div] using hq_a.add_const 1
  have hq_b1 : Tendsto (fun P : ℝ => Real.log (P⁻¹ + b) / Real.log P + 1) atTop (nhds 1) := by
    simpa [one_div] using hq_b.add_const 1
  have hdiv : Tendsto (fun P : ℝ => (Real.log (P⁻¹ + a) / Real.log P + 1) /
      (Real.log (P⁻¹ + b) / Real.log P + 1)) atTop (nhds (1 / 1)) := by
    change Tendsto ((fun P : ℝ => Real.log (P⁻¹ + a) / Real.log P + 1) /
        (fun P : ℝ => Real.log (P⁻¹ + b) / Real.log P + 1)) atTop (nhds (1 / 1))
    exact hq_a1.div hq_b1 (by norm_num)
  simpa [one_div] using hdiv

/-- **Proposition 4** (`Perform_PA_LoS.tex:362-376`, Equations `(23)`–`(24)`):
the high-SNR slope `Λ_{i,mPAs} = lim_{P_i → ∞} R_{i,mPAs} / log_2(1 + P_i / σ^2)` equals `1 / I`. -/
theorem proposition_highSNRSlope_MPSU {I N : ℕ} (hI : 0 < I) (hN : 0 < N)
    {gamma D h sigma : ℝ} (hgamma : 0 < gamma) (hD : 0 < D) (hh : 0 < h) (hsigma : 0 < sigma) :
    Tendsto (fun P => ergodicRateMPSU I N gamma P D h / Real.logb 2 (1 + P / sigma ^ 2))
      atTop (nhds (1 / (I : ℝ))) := by
  have hI' : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha : 0 < 2 * (N : ℝ) * gamma / (D ^ 2 + h ^ 2) := by positivity
  have hb : 0 < (sigma ^ 2)⁻¹ := by positivity
  have hdenom : Tendsto (fun P => Real.logb 2 (1 + P / sigma ^ 2)) atTop atTop := by
    have hlin : Tendsto (fun P => 1 + (sigma ^ 2)⁻¹ * P) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hb)
    have hlog : Tendsto (fun P => Real.log (1 + (sigma ^ 2)⁻¹ * P)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlin
    have hrew : (fun P => Real.logb 2 (1 + P / sigma ^ 2)) =
        fun P => Real.log (1 + (sigma ^ 2)⁻¹ * P) * (Real.log 2)⁻¹ := by
      ext P
      simp [Real.logb, div_eq_mul_inv, mul_comm]
    rw [hrew]
    exact hlog.atTop_mul_const (inv_pos.mpr (Real.log_pos (by norm_num)))
  have hrew : ∀ᶠ P in atTop,
      ergodicRateMPSU I N gamma P D h / Real.logb 2 (1 + P / sigma ^ 2) =
        (1 / (I : ℝ)) * (Real.logb 2 (1 + (2 * (N : ℝ) * gamma / (D ^ 2 + h ^ 2)) * P) /
          Real.logb 2 (1 + (sigma ^ 2)⁻¹ * P)) +
        ((2 / ((I : ℝ) * D * Real.log 2)) *
          (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
              Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
            h * Real.arctan (D / h))) / Real.logb 2 (1 + P / sigma ^ 2) := by
    filter_upwards [hdenom.eventually_gt_atTop 1] with P hP
    have hPne : Real.logb 2 (1 + P / sigma ^ 2) ≠ 0 := by linarith
    unfold ergodicRateMPSU
    have h1 : 1 + 2 * (N : ℝ) * gamma * P / (D ^ 2 + h ^ 2) =
        1 + 2 * (N : ℝ) * gamma / (D ^ 2 + h ^ 2) * P := by ring
    have h2 : 1 + P / sigma ^ 2 = 1 + (sigma ^ 2)⁻¹ * P := by ring
    rw [h1, h2]
    field_simp [hPne]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hrew) ?_
  have hterm1 : Tendsto (fun P => (1 / (I : ℝ)) *
      (Real.logb 2 (1 + (2 * (N : ℝ) * gamma / (D ^ 2 + h ^ 2)) * P) /
        Real.logb 2 (1 + (sigma ^ 2)⁻¹ * P))) atTop (nhds (1 / (I : ℝ))) := by
    simpa using (tendsto_logb_two_ratio ha hb).const_mul (1 / (I : ℝ))
  have hnum2 : Tendsto (fun P => (2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
          Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
        h * Real.arctan (D / h))) atTop
      (nhds ((2 / ((I : ℝ) * D * Real.log 2)) * (D - h * Real.arctan (D / h)))) := by
    have hbase := tendsto_sqrt_mul_arctan_div (h := h) hD (c := 2 * (N : ℝ) * gamma) (by positivity)
    exact (hbase.sub_const (h * Real.arctan (D / h))).const_mul _
  have hterm2 : Tendsto (fun P => ((2 / ((I : ℝ) * D * Real.log 2)) *
      (Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P) *
          Real.arctan (D / Real.sqrt (h ^ 2 + 2 * (N : ℝ) * gamma * P)) -
        h * Real.arctan (D / h))) / Real.logb 2 (1 + P / sigma ^ 2)) atTop (nhds 0) :=
    hnum2.div_atTop hdenom
  simpa using hterm1.add hterm2

end Papers.arxiv_2502_12365
