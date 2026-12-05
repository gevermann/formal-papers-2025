module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "On the
   Analysis of Qualitative Nyquist Plots", arXiv:2503.23805 (v1),
   https://arxiv.org/abs/2503.23805, DOI: https://doi.org/10.1016/j.sysconle.2025.106164.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23805.LowFrequencyPhase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm

/-!
# Low-Frequency Modulus Monotonicity and Exit Directions (`s ≈ 0`)

Formalizes Sections 3.2–3.3 of Tebaldi and Zanasi (2025), *On the Analysis of Qualitative Nyquist
Plots* (`arXiv:2503.23805v1`), covering:

- `\label{Prop_Mod_Gjw}` (Theorem 2, repaired): leading asymptotics and strict monotonicity of
  $|G_{\mathrm{ev}}(\omega)|$ at the first nonzero even index $h \ge 2$, together with the exact
  classification of $|G(j\omega)|$ comparing $h$ against $2k$ (where $k$ is the first nonzero odd
  index), including the $k > h$ regime and the all-odd-vanishing case.
- `\label{Th1_Lm1}`, `\label{partenze_G0}` (Lemmas 1–2 and Figure 3):
  perpendicular ($k < h$) vs. parallel ($k > h$) exit tangents from $P_0$ and $\bar{P}_0$,
  normalized secant vector limits, and the four quadrant sign combinations.

## Main declarations

- `Papers.arxiv_2503_23805.isEquivalent_abs_evenPart_sub_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.strictMonoOn_abs_evenPart_of_pos`,
  `Papers.arxiv_2503_23805.strictAntiOn_abs_evenPart_of_neg`.
- `Papers.arxiv_2503_23805.strictMonoOn_norm_freqResp_of_lt_two_mul`,
  `Papers.arxiv_2503_23805.strictAntiOn_norm_freqResp_of_lt_two_mul`,
  `Papers.arxiv_2503_23805.strictMonoOn_norm_freqResp_of_eq_two_mul`,
  `Papers.arxiv_2503_23805.strictAntiOn_norm_freqResp_of_eq_two_mul`,
  `Papers.arxiv_2503_23805.strictMonoOn_norm_freqResp_of_two_mul_lt`,
  `Papers.arxiv_2503_23805.strictMonoOn_norm_freqResp_of_odd_vanish`,
  `Papers.arxiv_2503_23805.strictAntiOn_norm_freqResp_of_odd_vanish`,
  `Papers.arxiv_2503_23805.strictMonoOn_norm_freqResp_of_lt_odd`,
  `Papers.arxiv_2503_23805.strictAntiOn_norm_freqResp_of_lt_odd`.
- `Papers.arxiv_2503_23805.tendsto_perpendicular_exit_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_unit_secant_perpendicular_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_unit_secant_fullFreqResp_perpendicular_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_parallel_exit_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_unit_secant_parallel_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_unit_secant_fullFreqResp_parallel_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.lowFreq_quadrant_signs`.

## Formalization Notes

Theorem 2 includes $k = 0$ (where $\Delta_{\tau_0} = 1 > 0$ identically)
and drops $(\omega G_{\mathrm{od}}(\omega))^2$ in Eq. (19), which affects
the monotonicity of $|G(j\omega)|$ when $2k \le h$. We establish the unconditional monotonicity
of $|G_{\mathrm{ev}}(\omega)|$ for all even $h \ge 2$ and the exact repaired criteria for
$|G(j\omega)|$.
-/

@[expose] public section

open Complex Filter Polynomial Asymptotics
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Repaired Theorem 2: real-part modulus monotonicity -/

lemma real_sign_eq_div_abs (x : ℝ) : Real.sign x = x / |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rw [real_sign_eq_div_abs, real_sign_eq_div_abs x, real_sign_eq_div_abs y, abs_mul,
    div_mul_div_comm]

private lemma deriv_re_freqResp_eq {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ),
      deriv (fun t ↦ (freqResp A B t).re) ω = (deriv (freqResp A B) ω).re := by
  filter_upwards [differentiableAt_freqResp_eventually (A := A) hB] with ω hfd
  exact (hasDerivAt_re_and_im hfd.hasDerivAt).1.deriv

private lemma deriv_im_freqResp_eq {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ),
      deriv (fun t ↦ (freqResp A B t).im) ω = (deriv (freqResp A B) ω).im := by
  filter_upwards [differentiableAt_freqResp_eventually (A := A) hB] with ω hfd
  exact (hasDerivAt_re_and_im hfd.hasDerivAt).2.deriv

private lemma strictMono_or_anti_of_deriv_div_pow_tendsto {f : ℝ → ℝ} {L : ℝ} {m : ℕ}
    (hf_diff : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f ω)
    (hf_lim : Tendsto (fun ω : ℝ ↦ deriv f ω / ω ^ m) (𝓝[>] 0) (𝓝 L)) :
    (0 < L → ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn f (Set.Icc 0 δ)) ∧
      (L < 0 → ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn f (Set.Icc 0 δ)) := by
  have mk_delta : ∀ P : ℝ → Prop, (∀ᶠ ω in 𝓝[>] 0, P ω) →
      ∃ δ : ℝ, 0 < δ ∧ (∀ ω ∈ Set.Icc (0 : ℝ) δ, DifferentiableAt ℝ f ω) ∧
        ∀ ω ∈ Set.Ioo (0 : ℝ) δ, P ω := by
    intro P hP
    rw [eventually_nhdsWithin_iff] at hP
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.mp hP
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.mp hf_diff
    set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun ω ⟨h0, hle⟩ ↦ h₂ ?_, fun ω ⟨h0, hlt⟩ ↦ h₁ ?_ h0⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg h0.le]
      linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
  constructor
  · intro hL
    have hev := eventually_sign_eq_of_div_pow_tendsto (ne_of_gt hL) hf_lim
    obtain ⟨δ, hδ, hdiff, hpos⟩ := mk_delta (fun ω ↦ Real.sign (deriv f ω) = Real.sign L) hev
    refine ⟨δ, hδ, strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (fun ω hω ↦ (hdiff ω hω).continuousAt.continuousWithinAt) fun ω hω ↦ ?_⟩
    rw [interior_Icc] at hω
    have hs := hpos ω hω
    rw [Real.sign_of_pos hL] at hs
    rcases lt_trichotomy (deriv f ω) 0 with hlt | heq | hgt
    · simp [Real.sign_of_neg hlt] at hs
      norm_num at hs
    · simp [heq] at hs
    · exact hgt
  · intro hL
    have hev := eventually_sign_eq_of_div_pow_tendsto (ne_of_lt hL) hf_lim
    obtain ⟨δ, hδ, hdiff, hneg⟩ := mk_delta (fun ω ↦ Real.sign (deriv f ω) = Real.sign L) hev
    refine ⟨δ, hδ, strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
      (fun ω hω ↦ (hdiff ω hω).continuousAt.continuousWithinAt) fun ω hω ↦ ?_⟩
    rw [interior_Icc] at hω
    have hs := hneg ω hω
    rw [Real.sign_of_neg hL] at hs
    rcases lt_trichotomy (deriv f ω) 0 with hlt | heq | hgt
    · exact hlt
    · simp [heq] at hs
    · simp [Real.sign_of_pos hgt] at hs
      norm_num at hs

/-- Asymptotic equivalence of the real-part modulus deviation
$|G_{\mathrm{ev}}(\omega)| - |G_0| \sim |G_0|\,\Delta_{\tau_h}\,\omega^h$ as $\omega \to 0^+$. -/
theorem isEquivalent_abs_evenPart_sub_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) :
    (fun ω : ℝ ↦ |evenPart A B ω| - |staticGain A B|) ~[𝓝[>] 0]
      fun ω ↦ |staticGain A B| * deltaTau A B h * ω ^ h := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hvanG : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan j hj h2 hlt)
  obtain ⟨R, hR, hev_eq⟩ := re_freqResp_eq_evenPart (A := A) hB
  have hR_ev : ∀ᶠ ω : ℝ in 𝓝[>] 0, |ω| < R :=
    ((Metric.eventually_nhds_iff.mpr ⟨R, hR, fun {ω} hω ↦ by
      simpa [Real.dist_eq] using hω⟩).filter_mono nhdsWithin_le_nhds)
  have hre_one : Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).re) (𝓝[>] 0) (𝓝 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one hA hB)).mono_left nhdsWithin_le_nhds
  have h_pos : ∀ᶠ ω : ℝ in 𝓝[>] 0, 0 < evenPart A B ω / staticGain A B := by
    filter_upwards [hR_ev, hre_one.eventually (lt_mem_nhds zero_lt_one)] with ω hωR hpos
    rwa [← hev_eq ω hωR, ← Complex.div_ofReal_re]
  have h_abs_eq : (fun ω : ℝ ↦ |evenPart A B ω| - |staticGain A B|) =ᶠ[𝓝[>] 0]
      fun ω ↦ |staticGain A B| * ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) := by
    filter_upwards [hR_ev, h_pos] with ω hωR hpos
    have hev_sign : |evenPart A B ω| = |staticGain A B| * (evenPart A B ω / staticGain A B) := by
      calc |evenPart A B ω| = |staticGain A B * (evenPart A B ω / staticGain A B)| := by
              rw [mul_div_cancel₀ _ hG0]
        _ = |staticGain A B| * |evenPart A B ω / staticGain A B| := abs_mul _ _
        _ = |staticGain A B| * (evenPart A B ω / staticGain A B) := by rw [abs_of_pos hpos]
    rw [hev_sign, ← hev_eq ω hωR, ← Complex.div_ofReal_re]
    ring
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim0 : Tendsto (fun ω : ℝ ↦
      ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) / ω ^ h / deltaTau A B h)
      (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self hh_ne] using
      (tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvanG).div_const
        (deltaTau A B h)
  refine hlim0.congr' ?_
  filter_upwards [h_abs_eq] with ω hω
  have hGabs : |staticGain A B| ≠ 0 := abs_ne_zero.mpr hG0
  dsimp only [Pi.div_apply]
  rw [hω]
  field_simp [hGabs, hh_ne]

private lemma tendsto_deriv_re_div_pow {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ deriv (fun t ↦ (freqResp A B t).re) ω / ω ^ (h - 1))
      (𝓝[>] 0) (𝓝 ((h : ℝ) * staticGain A B * deltaTau A B h)) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hderiv_err := deriv_freqResp_sub_taylorPartialSum_isBigO (A := A) hB h
  have hpoly_fun : (fun t : ℝ ↦
      (((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))).re) =
      fun t ↦ staticGain A B + staticGain A B * deltaTau A B h * t ^ h := by
    ext t
    have hh1 : 1 ≤ h := by omega
    rw [re_eval_taylorPartialSum_I_mul, Finset.sum_range_succ, ← Nat.sub_add_cancel hh1,
      Finset.sum_range_succ']
    have hmid : ∑ j ∈ Finset.range (h - 1),
        (if Even (j + 1) then taylorCoeff A B (j + 1) * (-1 : ℝ) ^ ((j + 1) / 2) *
          t ^ (j + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < h - 1 := Finset.mem_range.mp hj
      split_ifs with hev
      · rcases hev with ⟨m, hm⟩
        rw [hvan (j + 1) ⟨m, hm⟩ (by omega) (by omega), zero_mul, zero_mul]
      · rfl
    have hev0 : Even 0 := ⟨0, rfl⟩
    have h0 : (if Even 0 then taylorCoeff A B 0 * (-1 : ℝ) ^ (0 / 2) * t ^ 0 else 0) =
        staticGain A B := by simp [hev0]
    rw [Nat.sub_add_cancel hh1, h0, hmid, zero_add]
    simp only [hh_even, ↓reduceIte]
    rw [deltaTau_def]
    field_simp [hG0]
  have hpoly_der : ∀ ω : ℝ,
      deriv (fun t : ℝ ↦ (((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval
        (I * (t : ℂ))).re) ω = (h : ℝ) * staticGain A B * deltaTau A B h * ω ^ (h - 1) := by
    intro ω
    rw [hpoly_fun]
    have hp := (hasDerivAt_pow h ω).const_mul (staticGain A B * deltaTau A B h)
    have hsum := (hasDerivAt_const ω (staticGain A B)).add hp
    convert hsum.deriv using 1
    ring
  have hre_deriv_sub :
      (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).re) ω -
          (h : ℝ) * staticGain A B * deltaTau A B h * ω ^ (h - 1))
        =O[𝓝 0] fun ω ↦ ω ^ h := by
    have heq : (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).re) ω -
        (h : ℝ) * staticGain A B * deltaTau A B h * ω ^ (h - 1)) =ᶠ[𝓝 0]
        fun ω ↦ (deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
          ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω).re := by
      filter_upwards [deriv_re_freqResp_eq (A := A) hB] with ω hre1
      have hp_fd := hasDerivAt_poly_I_mul (taylorPartialSum A B h) ω
      have hre2 : deriv (fun t : ℝ ↦ (((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval
          (I * (t : ℂ))).re) ω =
          (deriv (fun t : ℝ ↦ ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval
            (I * (t : ℂ))) ω).re :=
        (hasDerivAt_re_and_im hp_fd).1.deriv.trans (congrArg Complex.re hp_fd.deriv.symm)
      rw [← hpoly_der ω, hre1, hre2, Complex.sub_re]
    refine Asymptotics.IsBigO.congr' ?_ heq.symm (EventuallyEq.refl _ _)
    have hre_le : (fun ω : ℝ ↦ (deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
        ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω).re)
        =O[𝓝 0] fun ω ↦ deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
          ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω :=
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, one_mul]
        exact Complex.abs_re_le_norm _⟩
    exact hre_le.trans hderiv_err
  have hpow : h = (h - 1) + 1 := by omega
  have hre_deriv_sub' :
      (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).re) ω -
          (h : ℝ) * staticGain A B * deltaTau A B h * ω ^ (h - 1))
        =O[𝓝 0] fun ω ↦ ω ^ ((h - 1) + 1) := by
    simpa only [← hpow] using hre_deriv_sub
  exact tendsto_add_const_of_sub_isBigO hre_deriv_sub'

private lemma tendsto_deriv_im_div_pow {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    {k : ℕ} (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ deriv (fun t ↦ (freqResp A B t).im) ω / ω ^ (k - 1))
      (𝓝[>] 0) (𝓝 ((k : ℝ) * staticGain A B * deltaTau A B k)) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hderiv_err := deriv_freqResp_sub_taylorPartialSum_isBigO (A := A) hB k
  have hpoly_fun : (fun t : ℝ ↦
      (((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))).im) =
      fun t ↦ staticGain A B * deltaTau A B k * t ^ k := by
    ext t
    rw [im_eval_taylorPartialSum_I_mul, Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range k,
        (if Odd j then taylorCoeff A B j * (-1 : ℝ) ^ ((j - 1) / 2) * t ^ j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hod
      · rw [hvan j hod (Finset.mem_range.mp hj), zero_mul, zero_mul]
      · rfl
    rw [hhead, zero_add]
    simp only [hk_odd, ↓reduceIte]
    rw [deltaTau_odd A B hk_odd]
    field_simp [hG0]
  have hpoly_der : ∀ ω : ℝ,
      deriv (fun t : ℝ ↦ (((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval
        (I * (t : ℂ))).im) ω = (k : ℝ) * staticGain A B * deltaTau A B k * ω ^ (k - 1) := by
    intro ω
    rw [hpoly_fun]
    have hp := (hasDerivAt_pow k ω).const_mul (staticGain A B * deltaTau A B k)
    convert hp.deriv using 1
    ring
  have him_deriv_sub :
      (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).im) ω -
          (k : ℝ) * staticGain A B * deltaTau A B k * ω ^ (k - 1))
        =O[𝓝 0] fun ω ↦ ω ^ k := by
    have heq : (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).im) ω -
        (k : ℝ) * staticGain A B * deltaTau A B k * ω ^ (k - 1)) =ᶠ[𝓝 0]
        fun ω ↦ (deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
          ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω).im := by
      filter_upwards [deriv_im_freqResp_eq (A := A) hB] with ω him1
      have hp_fd := hasDerivAt_poly_I_mul (taylorPartialSum A B k) ω
      have him2 : deriv (fun t : ℝ ↦ (((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval
          (I * (t : ℂ))).im) ω =
          (deriv (fun t : ℝ ↦ ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval
            (I * (t : ℂ))) ω).im :=
        (hasDerivAt_re_and_im hp_fd).2.deriv.trans (congrArg Complex.im hp_fd.deriv.symm)
      rw [← hpoly_der ω, him1, him2, Complex.sub_im]
    refine Asymptotics.IsBigO.congr' ?_ heq.symm (EventuallyEq.refl _ _)
    have him_le : (fun ω : ℝ ↦ (deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
        ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω).im)
        =O[𝓝 0] fun ω ↦ deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
          ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω :=
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, one_mul]
        exact Complex.abs_im_le_norm _⟩
    exact him_le.trans hderiv_err
  have hpow : k = (k - 1) + 1 := by
    have hk1 := hk_odd.pos
    omega
  have him_deriv_sub' :
      (fun ω : ℝ ↦ deriv (fun t : ℝ ↦ (freqResp A B t).im) ω -
          (k : ℝ) * staticGain A B * deltaTau A B k * ω ^ (k - 1))
        =O[𝓝 0] fun ω ↦ ω ^ ((k - 1) + 1) := by
    simpa only [← hpow] using him_deriv_sub
  exact tendsto_add_const_of_sub_isBigO him_deriv_sub'

private lemma strictMono_or_anti_abs_evenPart {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0) :
    (0 < deltaTau A B h → ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ |evenPart A B ω|) (Set.Icc 0 δ)) ∧
      (deltaTau A B h < 0 → ∃ δ : ℝ, 0 < δ ∧
        StrictAntiOn (fun ω ↦ |evenPart A B ω|) (Set.Icc 0 δ)) := by
  have hvanG : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan j hj h2 hlt)
  obtain ⟨R, hR, hev_eq⟩ := re_freqResp_eq_evenPart (A := A) hB
  have hfreq_diff := differentiableAt_freqResp_eventually (A := A) hB
  have hR_nhds : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), |ω| < R :=
    Metric.eventually_nhds_iff.mpr ⟨R, hR, fun {ω} hω ↦ by simpa [Real.dist_eq] using hω⟩
  have heq_ev : (fun t ↦ evenPart A B t ^ 2) =ᶠ[𝓝 0] fun t ↦ (freqResp A B t).re ^ 2 := by
    filter_upwards [hR_nhds] with t ht
    rw [hev_eq t ht]
  have hev_diff : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t ↦ evenPart A B t ^ 2) ω := by
    filter_upwards [hfreq_diff, eventually_eventually_nhds.mpr heq_ev] with ω hfd hev_loc
    have hre_fd : DifferentiableAt ℝ (fun t ↦ (freqResp A B t).re) ω :=
      (hasDerivAt_re_and_im hfd.hasDerivAt).1.differentiableAt
    exact (hre_fd.pow 2).congr_of_eventuallyEq hev_loc
  have hre_at_0 : Tendsto (fun ω : ℝ ↦ (freqResp A B ω).re) (𝓝[>] 0) (𝓝 (staticGain A B)) := by
    have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
    have hlim := ((Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one hA hB)).mul_const (staticGain A B)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Complex.one_re, one_mul] at hlim
    refine hlim.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.div_ofReal_re, div_mul_cancel₀ _ hG0]
  have hre_div := tendsto_deriv_re_div_pow hA hB hh_even hh2 hvanG
  have hsq_eq : (fun ω : ℝ ↦ deriv (fun t ↦ evenPart A B t ^ 2) ω / ω ^ (h - 1)) =ᶠ[𝓝[>] 0]
      fun ω ↦ 2 * (freqResp A B ω).re *
        (deriv (fun t ↦ (freqResp A B t).re) ω / ω ^ (h - 1)) := by
    filter_upwards [(eventually_eventually_nhds.mpr heq_ev).filter_mono nhdsWithin_le_nhds,
      hfreq_diff.filter_mono nhdsWithin_le_nhds] with ω hev_loc hfd
    have hre_fd := (hasDerivAt_re_and_im hfd.hasDerivAt).1
    have hp := hre_fd.pow 2
    have hsq_der : deriv (fun t ↦ (freqResp A B t).re ^ 2) ω =
        2 * (freqResp A B ω).re * deriv (fun t ↦ (freqResp A B t).re) ω := by
      rw [show (fun t ↦ (freqResp A B t).re ^ 2) = (fun t ↦ (freqResp A B t).re) ^ 2 from rfl,
        hp.deriv]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, hre_fd.deriv]
    rw [Filter.EventuallyEq.deriv_eq hev_loc, hsq_der]
    ring
  have hlim : Tendsto (fun ω : ℝ ↦ deriv (fun t ↦ evenPart A B t ^ 2) ω / ω ^ (h - 1))
      (𝓝[>] 0) (𝓝 (2 * staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h)) := by
    have hprod := ((tendsto_const_nhds (x := (2 : ℝ))).mul hre_at_0).mul hre_div
    rw [show 2 * staticGain A B * ((h : ℝ) * staticGain A B * deltaTau A B h) =
        2 * staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h by ring] at hprod
    exact hprod.congr' hsq_eq.symm
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hc_pos : 0 < 2 * staticGain A B ^ 2 * (h : ℝ) := by positivity
  have hpair := strictMono_or_anti_of_deriv_div_pow_tendsto hev_diff hlim
  constructor
  · intro hpos
    obtain ⟨δ, hδ, hmono⟩ := hpair.1 (mul_pos hc_pos hpos)
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hsqrt : √(evenPart A B x ^ 2) < √(evenPart A B y ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (hmono hx hy hxy)
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  · intro hneg
    obtain ⟨δ, hδ, hanti⟩ := hpair.2 (mul_neg_of_pos_of_neg hc_pos hneg)
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hsqrt : √(evenPart A B y ^ 2) < √(evenPart A B x ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (hanti hx hy hxy)
    simpa [Real.sqrt_sq_eq_abs] using hsqrt

/-- Repaired Theorem 2 for $|G_{\mathrm{ev}}(\omega)|$: if $h \ge 2$ is
the first non-zero even index and $\Delta_{\tau_h} > 0$, then $|G_{\mathrm{ev}}(\omega)|$ is
strictly increasing on $[0, \delta]$ for some $\delta > 0$. -/
theorem strictMonoOn_abs_evenPart_of_pos {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hh_pos : 0 < deltaTau A B h) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ |evenPart A B ω|) (Set.Icc 0 δ) :=
  (strictMono_or_anti_abs_evenPart hA hB hh_even hh2 hvan).1 hh_pos

/-- Repaired Theorem 2 for $|G_{\mathrm{ev}}(\omega)|$: if $h \ge 2$ is
the first non-zero even index and $\Delta_{\tau_h} < 0$, then $|G_{\mathrm{ev}}(\omega)|$ is
strictly decreasing on $[0, \delta]$ for some $\delta > 0$. -/
theorem strictAntiOn_abs_evenPart_of_neg {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hh_neg : deltaTau A B h < 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ |evenPart A B ω|) (Set.Icc 0 δ) :=
  (strictMono_or_anti_abs_evenPart hA hB hh_even hh2 hvan).2 hh_neg

/-! ### Exact modulus monotonicity for $|G(j\omega)|$ comparing $h$ vs. $2k$ -/

private lemma normSq_freqResp_deriv_split {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    (∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t ↦ Complex.normSq (freqResp A B t)) ω) ∧
      ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ),
        deriv (fun t ↦ Complex.normSq (freqResp A B t)) ω =
          2 * ((freqResp A B ω).re * deriv (fun t ↦ (freqResp A B t).re) ω +
            (freqResp A B ω).im * deriv (fun t ↦ (freqResp A B t).im) ω) := by
  have hfreq_diff := differentiableAt_freqResp_eventually (A := A) hB
  refine ⟨?_, ?_⟩
  · filter_upwards [hfreq_diff] with ω hfd
    have hre := (hasDerivAt_re_and_im hfd.hasDerivAt).1.differentiableAt
    have him := (hasDerivAt_re_and_im hfd.hasDerivAt).2.differentiableAt
    have heq : (fun t ↦ Complex.normSq (freqResp A B t)) =
        fun t ↦ (freqResp A B t).re ^ 2 + (freqResp A B t).im ^ 2 := by
      ext t
      simp [Complex.normSq_apply, sq]
    rw [heq]
    exact (hre.pow 2).add (him.pow 2)
  · filter_upwards [hfreq_diff] with ω hfd
    have hre := (hasDerivAt_re_and_im hfd.hasDerivAt).1
    have him := (hasDerivAt_re_and_im hfd.hasDerivAt).2
    have hsq : HasDerivAt (fun t ↦ (freqResp A B t).re ^ 2 + (freqResp A B t).im ^ 2)
        (2 * (freqResp A B ω).re * deriv (fun t ↦ (freqResp A B t).re) ω +
          2 * (freqResp A B ω).im * deriv (fun t ↦ (freqResp A B t).im) ω) ω := by
      have hp1 := hre.pow 2
      have hp2 := him.pow 2
      have h12 := hp1.add hp2
      change HasDerivAt (fun t ↦ (freqResp A B t).re ^ 2 + (freqResp A B t).im ^ 2) _ ω at h12
      simpa only [hre.deriv, him.deriv, Nat.reduceSub, pow_one, Nat.cast_ofNat] using h12
    have heq : (fun t ↦ Complex.normSq (freqResp A B t)) =
        fun t ↦ (freqResp A B t).re ^ 2 + (freqResp A B t).im ^ 2 := by
      ext t
      simp [Complex.normSq_apply, sq]
    rw [heq, hsq.deriv]
    ring

private lemma tendsto_re_mul_deriv_re {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0) :
    Tendsto (fun ω : ℝ ↦
        (freqResp A B ω).re * deriv (fun t ↦ (freqResp A B t).re) ω / ω ^ (h - 1))
      (𝓝[>] 0) (𝓝 (staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h)) := by
  have hvanG : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_even j hj h2 hlt)
  have hre0 : Tendsto (fun ω : ℝ ↦ (freqResp A B ω).re) (𝓝[>] 0) (𝓝 (staticGain A B)) := by
    have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
    have hlim := ((Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one hA hB)).mul_const (staticGain A B)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Complex.one_re, one_mul] at hlim
    refine hlim.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.div_ofReal_re, div_mul_cancel₀ _ hG0]
  have hlim := hre0.mul (tendsto_deriv_re_div_pow hA hB hh_even hh2 hvanG)
  rw [show staticGain A B * ((h : ℝ) * staticGain A B * deltaTau A B h) =
      staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h by ring] at hlim
  exact hlim.congr' (Eventually.of_forall fun ω ↦ by dsimp only; ring)

private lemma tendsto_im_mul_deriv_im {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    {k : ℕ} (hk_odd : Odd k) (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) :
    Tendsto (fun ω : ℝ ↦
        (freqResp A B ω).im * deriv (fun t ↦ (freqResp A B t).im) ω / ω ^ (2 * k - 1))
      (𝓝[>] 0) (𝓝 (staticGain A B ^ 2 * (k : ℝ) * deltaTau A B k ^ 2)) := by
  have hvanG : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_odd j hj hlt)
  have him_div : Tendsto (fun ω : ℝ ↦ (freqResp A B ω).im / ω ^ k)
      (𝓝[>] 0) (𝓝 (staticGain A B * deltaTau A B k)) := by
    have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
    have hlim := ((tendsto_im_div_staticGain_div_pow hA hB hk_odd hvanG).mul_const
      (staticGain A B))
    rw [mul_comm (deltaTau A B k) (staticGain A B)] at hlim
    refine hlim.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Complex.div_ofReal_im, div_mul_eq_mul_div, div_mul_cancel₀ _ hG0]
  have hlim := him_div.mul (tendsto_deriv_im_div_pow hA hB hk_odd hvanG)
  rw [show staticGain A B * deltaTau A B k * ((k : ℝ) * staticGain A B * deltaTau A B k) =
      staticGain A B ^ 2 * (k : ℝ) * deltaTau A B k ^ 2 by ring] at hlim
  refine hlim.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω hω ↦ ?_)
  have hk1 : 1 ≤ k := hk_odd.pos
  have hpow : k + (k - 1) = 2 * k - 1 := by omega
  dsimp only
  rw [div_mul_div_comm, ← pow_add, hpow]

private lemma strictMono_or_anti_norm_of_normSq_deriv {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0)
    {L : ℝ} {m : ℕ}
    (hlim : Tendsto (fun ω : ℝ ↦ deriv (fun t ↦ Complex.normSq (freqResp A B t)) ω / ω ^ m)
      (𝓝[>] 0) (𝓝 L)) :
    (0 < L → ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) ∧
      (L < 0 → ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) := by
  have hpair := strictMono_or_anti_of_deriv_div_pow_tendsto (normSq_freqResp_deriv_split hB).1 hlim
  constructor
  · intro hpos
    obtain ⟨δ, hδ, hmono⟩ := hpair.1 hpos
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hsqrt : √(Complex.normSq (freqResp A B x)) < √(Complex.normSq (freqResp A B y)) :=
      Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) (hmono hx hy hxy)
    simpa [← Complex.norm_def] using hsqrt
  · intro hneg
    obtain ⟨δ, hδ, hanti⟩ := hpair.2 hneg
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hsqrt : √(Complex.normSq (freqResp A B y)) < √(Complex.normSq (freqResp A B x)) :=
      Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) (hanti hx hy hxy)
    simpa [← Complex.norm_def] using hsqrt

private lemma tendsto_pow_nhdsGT_zero_of_pos {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ω : ℝ ↦ ω ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun ω : ℝ ↦ ω ^ d) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ d)) :=
    (continuous_pow d).continuousAt (x := (0 : ℝ))
  rw [zero_pow hd.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma norm_freqResp_mono_or_anti_of_lt_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) :
    (0 < deltaTau A B h → ∃ δ : ℝ, 0 < δ ∧
      StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) ∧
    (deltaTau A B h < 0 → ∃ δ : ℝ, 0 < δ ∧
      StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) := by
  have hre := tendsto_re_mul_deriv_re hA hB hh_even hh2 hvan_even
  have him := tendsto_im_mul_deriv_im hA hB hk_odd hvan_odd
  have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (2 * k - h)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_nhdsGT_zero_of_pos (by omega)
  have hsum := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hre.add (hpow.mul him)))
  rw [zero_mul, add_zero] at hsum
  have hderiv_lim : Tendsto
      (fun ω : ℝ ↦ deriv (fun t ↦ Complex.normSq (freqResp A B t)) ω / ω ^ (h - 1))
      (𝓝[>] 0) (𝓝 (2 * (staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h))) := by
    refine hsum.congr' ?_
    filter_upwards [(normSq_freqResp_deriv_split hB).2.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hder (hω : 0 < ω)
    have hexp : (2 * k - h) + (h - 1) = 2 * k - 1 := by
      have hk1 : 1 ≤ k := hk_odd.pos
      omega
    rw [hder]
    have hω_ne : ω ≠ 0 := hω.ne'
    have hdiv : ω ^ (2 * k - h) * ((freqResp A B ω).im *
        deriv (fun t ↦ (freqResp A B t).im) ω / ω ^ (2 * k - 1)) =
        (freqResp A B ω).im * deriv (fun t ↦ (freqResp A B t).im) ω / ω ^ (h - 1) := by
      rw [← hexp, pow_add]
      field_simp [hω_ne]
    rw [hdiv]
    ring
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hc_pos : 0 < 2 * (staticGain A B ^ 2 * (h : ℝ)) := by positivity
  have hpair := strictMono_or_anti_norm_of_normSq_deriv hB hderiv_lim
  exact ⟨fun hp ↦ hpair.1 (by nlinarith [hc_pos, hp]),
    fun hn ↦ hpair.2 (by nlinarith [hc_pos, hn])⟩

/-- Repaired Theorem 2, regime $h < 2k$: $|G(j\omega)|$ is strictly
increasing on $[0, \delta]$ when $\Delta_{\tau_h} > 0$. -/
theorem strictMonoOn_norm_freqResp_of_lt_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_pos : 0 < deltaTau A B h) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  (norm_freqResp_mono_or_anti_of_lt_two_mul hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd).1
    hh_pos

/-- Repaired Theorem 2, regime $h < 2k$: $|G(j\omega)|$ is strictly
decreasing on $[0, \delta]$ when $\Delta_{\tau_h} < 0$. -/
theorem strictAntiOn_norm_freqResp_of_lt_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_neg : deltaTau A B h < 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  (norm_freqResp_mono_or_anti_of_lt_two_mul hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd).2
    hh_neg

private lemma norm_freqResp_mono_or_anti_of_eq_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) :
    (0 < 2 * deltaTau A B h + deltaTau A B k ^ 2 → ∃ δ : ℝ, 0 < δ ∧
      StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) ∧
    (2 * deltaTau A B h + deltaTau A B k ^ 2 < 0 → ∃ δ : ℝ, 0 < δ ∧
      StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) := by
  have hre := tendsto_re_mul_deriv_re hA hB hh_even hh2 hvan_even
  have him := tendsto_im_mul_deriv_im hA hB hk_odd hvan_odd
  have hsum := (tendsto_const_nhds (x := (2 : ℝ))).mul (hre.add him)
  have hderiv_lim : Tendsto
      (fun ω : ℝ ↦ deriv (fun t ↦ Complex.normSq (freqResp A B t)) ω / ω ^ (h - 1))
      (𝓝[>] 0) (𝓝 (2 * (staticGain A B ^ 2 * (k : ℝ) *
        (2 * deltaTau A B h + deltaTau A B k ^ 2)))) := by
    have hL : 2 * (staticGain A B ^ 2 * (h : ℝ) * deltaTau A B h +
        staticGain A B ^ 2 * (k : ℝ) * deltaTau A B k ^ 2) =
        2 * (staticGain A B ^ 2 * (k : ℝ) * (2 * deltaTau A B h + deltaTau A B k ^ 2)) := by
      have hk_cast : (h : ℝ) = 2 * (k : ℝ) := by exact_mod_cast heq
      rw [hk_cast]
      ring
    rw [← hL]
    refine hsum.congr' ?_
    filter_upwards [(normSq_freqResp_deriv_split hB).2.filter_mono nhdsWithin_le_nhds] with ω hder
    rw [hder, heq]
    ring
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_odd.pos
  have hc_pos : 0 < 2 * (staticGain A B ^ 2 * (k : ℝ)) := by positivity
  have hpair := strictMono_or_anti_norm_of_normSq_deriv hB hderiv_lim
  exact ⟨fun hp ↦ hpair.1 (by nlinarith [hc_pos, hp]),
    fun hn ↦ hpair.2 (by nlinarith [hc_pos, hn])⟩

/-- Repaired Theorem 2, boundary regime $h = 2k$: $|G(j\omega)|$ is
strictly increasing on $[0, \delta]$ when $2\Delta_{\tau_h} + \Delta_{\tau_k}^2 > 0$. -/
theorem strictMonoOn_norm_freqResp_of_eq_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hpos : 0 < 2 * deltaTau A B h + deltaTau A B k ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  (norm_freqResp_mono_or_anti_of_eq_two_mul hA hB hh_even hh2 hk_odd heq hvan_even hvan_odd).1 hpos

/-- Repaired Theorem 2, boundary regime $h = 2k$: $|G(j\omega)|$ is
strictly decreasing on $[0, \delta]$ when $2\Delta_{\tau_h} + \Delta_{\tau_k}^2 < 0$. -/
theorem strictAntiOn_norm_freqResp_of_eq_two_mul {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hneg : 2 * deltaTau A B h + deltaTau A B k ^ 2 < 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  (norm_freqResp_mono_or_anti_of_eq_two_mul hA hB hh_even hh2 hk_odd heq hvan_even hvan_odd).2 hneg

/-- Repaired Theorem 2, odd-dominated regime $2k < h$: whenever
$\Delta_{\tau_k} \neq 0$ and $2k < h$, $|G(j\omega)|$ is strictly increasing on $[0, \delta]$
regardless of the sign of $\Delta_{\tau_h}$. -/
theorem strictMonoOn_norm_freqResp_of_two_mul_lt {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : 2 * k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  have hre := tendsto_re_mul_deriv_re hA hB hh_even hh2 hvan_even
  have him := tendsto_im_mul_deriv_im hA hB hk_odd hvan_odd
  have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (h - 2 * k)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_nhdsGT_zero_of_pos (by omega)
  have hsum := ((tendsto_const_nhds (x := (2 : ℝ))).mul ((hpow.mul hre).add him))
  rw [zero_mul, zero_add] at hsum
  have hderiv_lim : Tendsto
      (fun ω : ℝ ↦ deriv (fun t ↦ Complex.normSq (freqResp A B t)) ω / ω ^ (2 * k - 1))
      (𝓝[>] 0) (𝓝 (2 * (staticGain A B ^ 2 * (k : ℝ) * deltaTau A B k ^ 2))) := by
    refine hsum.congr' ?_
    filter_upwards [(normSq_freqResp_deriv_split hB).2.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hder (hω : 0 < ω)
    have hexp : (h - 2 * k) + (2 * k - 1) = h - 1 := by
      have hk1 : 1 ≤ k := hk_odd.pos
      omega
    rw [hder]
    have hω_ne : ω ≠ 0 := hω.ne'
    have hdiv : ω ^ (h - 2 * k) * ((freqResp A B ω).re *
        deriv (fun t ↦ (freqResp A B t).re) ω / ω ^ (h - 1)) =
        (freqResp A B ω).re * deriv (fun t ↦ (freqResp A B t).re) ω / ω ^ (2 * k - 1) := by
      rw [← hexp, pow_add]
      field_simp [hω_ne]
    rw [hdiv]
    ring
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_odd.pos
  have hL : 0 < 2 * (staticGain A B ^ 2 * (k : ℝ) * deltaTau A B k ^ 2) :=
    mul_pos two_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hG0) hk0) (sq_pos_of_ne_zero hk_ne))
  exact (strictMono_or_anti_norm_of_normSq_deriv hB hderiv_lim).1 hL

/-- When all odd coefficients vanish, $|G(j\omega)| = |G_{\mathrm{ev}}(\omega)|$ near
$\omega = 0$. -/
theorem norm_freqResp_eq_abs_evenPart_of_odd_vanish {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    (hvan_odd : ∀ j : ℕ, Odd j → deltaTau A B j = 0) :
    ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), ‖freqResp A B ω‖ = |evenPart A B ω| := by
  obtain ⟨R, hR, hsplit⟩ := freqResp_eq_evenPart_add_I_mul_oddPart (A := A) hB
  have hR_nhds : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), |ω| < R :=
    Metric.eventually_nhds_iff.mpr ⟨R, hR, fun {ω} hω ↦ by simpa [Real.dist_eq] using hω⟩
  filter_upwards [hR_nhds] with ω hω
  rcases hsplit ω hω with ⟨_, _, heq⟩
  have hodd0 : oddPart A B ω = 0 := by
    rw [oddPart_def]
    have hzero : ∀ n : ℕ, taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) = 0 := by
      intro n
      have hcoeff : taylorCoeff A B (2 * n + 1) = 0 :=
        (deltaTau_eq_zero_iff hA hB (2 * n + 1)).mp (hvan_odd (2 * n + 1) ⟨n, rfl⟩)
      simp [hcoeff]
    simp_rw [hzero, tsum_zero]
  rw [heq, hodd0]
  simp [Complex.norm_real, Real.norm_eq_abs]

private lemma shrink_Icc_norm_eq_abs_evenPart {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    (hvan_odd : ∀ j : ℕ, Odd j → deltaTau A B j = 0) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ ∀ ω ∈ Set.Icc 0 δ, ‖freqResp A B ω‖ = |evenPart A B ω| := by
  obtain ⟨δ₂, hδ₂, heq_ev⟩ := Metric.eventually_nhds_iff.mp
    (norm_freqResp_eq_abs_evenPart_of_odd_vanish hA hB hvan_odd)
  set δ : ℝ := min δ₁ (δ₂ / 2)
  refine ⟨δ, lt_min hδ₁ (by positivity), min_le_left _ _, fun ω hω ↦ heq_ev ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hω.1]
  linarith [hω.2, min_le_right δ₁ (δ₂ / 2)]

/-- Repaired Theorem 2, all-odd-vanishing case: if all odd
$\Delta_{\tau_j}$ vanish and $\Delta_{\tau_h} > 0$, $|G(j\omega)|$ is strictly increasing on
$[0, \delta]$. -/
theorem strictMonoOn_norm_freqResp_of_odd_vanish {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → deltaTau A B j = 0)
    (hh_pos : 0 < deltaTau A B h) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  obtain ⟨δ₁, hδ₁, hmono⟩ := strictMonoOn_abs_evenPart_of_pos hA hB hh_even hh2 hvan_even hh_pos
  obtain ⟨δ, hδ, hle, heq⟩ := shrink_Icc_norm_eq_abs_evenPart hA hB hvan_odd hδ₁
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  rw [heq x hx, heq y hy]
  exact hmono ⟨hx.1, hx.2.trans hle⟩ ⟨hy.1, hy.2.trans hle⟩ hxy

/-- Repaired Theorem 2, all-odd-vanishing case: if all odd
$\Delta_{\tau_j}$ vanish and $\Delta_{\tau_h} < 0$, $|G(j\omega)|$ is strictly decreasing on
$[0, \delta]$. -/
theorem strictAntiOn_norm_freqResp_of_odd_vanish {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → deltaTau A B j = 0)
    (hh_neg : deltaTau A B h < 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  obtain ⟨δ₁, hδ₁, hanti⟩ := strictAntiOn_abs_evenPart_of_neg hA hB hh_even hh2 hvan_even hh_neg
  obtain ⟨δ, hδ, hle, heq⟩ := shrink_Icc_norm_eq_abs_evenPart hA hB hvan_odd hδ₁
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  rw [heq x hx, heq y hy]
  exact hanti ⟨hx.1, hx.2.trans hle⟩ ⟨hy.1, hy.2.trans hle⟩ hxy

/-- Repaired Theorem 2, Lemma 2 regime $h < k$: since $h < k \implies
h < 2k$, $|G(j\omega)|$ is strictly increasing when $\Delta_{\tau_h} > 0$. -/
theorem strictMonoOn_norm_freqResp_of_lt_odd {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_pos : 0 < deltaTau A B h) :
    ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  strictMonoOn_norm_freqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd (by omega) hvan_even
    hvan_odd hh_pos

/-- Repaired Theorem 2, Lemma 2 regime $h < k$: since $h < k \implies
h < 2k$, $|G(j\omega)|$ is strictly decreasing when $\Delta_{\tau_h} < 0$. -/
theorem strictAntiOn_norm_freqResp_of_lt_odd {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_neg : deltaTau A B h < 0) :
    ∃ δ : ℝ, 0 < δ ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
  strictAntiOn_norm_freqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd (by omega) hvan_even
    hvan_odd hh_neg

/-! ### Section 3.3: Exiting $P_0$ (`\label{Th1_Lm1}`, Fig. 3) -/

private lemma div_pow_add_mul (a ω : ℝ) (m n : ℕ) (hω : ω ≠ 0) :
    (a / ω ^ (m + n)) * ω ^ n = a / ω ^ m := by
  rw [pow_add, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero n hω)]

private lemma div_pow_add_div_div_pow_mul (a b ω : ℝ) (m n : ℕ) (hω : ω ≠ 0) :
    (a / ω ^ (m + n)) / (b / ω ^ m) * ω ^ n = a / b := by
  have hm : ω ^ m ≠ 0 := pow_ne_zero m hω
  have hn : ω ^ n ≠ 0 := pow_ne_zero n hω
  rw [pow_add, mul_comm (ω ^ m), div_mul_eq_div_div, div_div_div_cancel_right₀ hm,
    div_right_comm, div_mul_cancel₀ _ hn]

private lemma tendsto_secant_div_pow_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) :
    (k < h → Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ) - 1) / (ω ^ k : ℂ))
      (𝓝[>] 0) (𝓝 ((deltaTau A B k : ℂ) * I))) ∧
    (h < k → Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ) - 1) / (ω ^ h : ℂ))
      (𝓝[>] 0) (𝓝 (deltaTau A B h : ℂ))) := by
  have hvanGe : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_even j hj h2 hlt)
  have hvanGo : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_odd j hj hlt)
  have hre_div := tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvanGe
  have him_div := tendsto_im_div_staticGain_div_pow hA hB hk_odd hvanGo
  constructor
  · intro hlt
    have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (h - k)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_pow_nhdsGT_zero_of_pos (by omega)
    have hre0 : Tendsto (fun ω : ℝ ↦ ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) / ω ^ k)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul := hre_div.mul hpow
      rw [mul_zero] at hmul
      refine hmul.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω hω ↦ ?_)
      rw [show h = k + (h - k) by omega, Nat.add_sub_cancel_left]
      exact div_pow_add_mul _ ω k (h - k) (Set.mem_Ioi.mp hω).ne'
    have hcomplex := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre0).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_div).mul
        (tendsto_const_nhds (x := I)))
    rw [Complex.ofReal_zero, zero_add] at hcomplex
    refine hcomplex.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    set z : ℂ := freqResp A B ω / (staticGain A B : ℂ)
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  · intro hlt
    have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (k - h)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_pow_nhdsGT_zero_of_pos (by omega)
    have him0 : Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im / ω ^ h)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul := him_div.mul hpow
      rw [mul_zero] at hmul
      refine hmul.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω hω ↦ ?_)
      rw [show k = h + (k - h) by omega, Nat.add_sub_cancel_left]
      exact div_pow_add_mul _ ω h (k - h) (Set.mem_Ioi.mp hω).ne'
    have hcomplex := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_div).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him0).mul
        (tendsto_const_nhds (x := I)))
    rw [Complex.ofReal_zero, zero_mul, add_zero] at hcomplex
    refine hcomplex.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    set z : ℂ := freqResp A B ω / (staticGain A B : ℂ)
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    ring

private lemma unit_secant_limit_of_div_pow {f : ℝ → ℂ} {w : ℂ} {m : ℕ} (hw : w ≠ 0)
    (hlim : Tendsto (fun ω : ℝ ↦ f ω / (ω ^ m : ℂ)) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun ω : ℝ ↦ f ω / (‖f ω‖ : ℂ)) (𝓝[>] 0) (𝓝 (w / (‖w‖ : ℂ))) := by
  have hnorm : Tendsto (fun ω : ℝ ↦ (‖f ω / (ω ^ m : ℂ)‖ : ℂ)) (𝓝[>] 0) (𝓝 (‖w‖ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim.norm
  have hdiv := hlim.div hnorm (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
  refine hdiv.congr'
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only [Pi.div_apply]
  have hωp : 0 < ω ^ m := pow_pos hω m
  have hω_norm : ‖(ω ^ m : ℂ)‖ = ω ^ m := by
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg hωp.le]
  rw [norm_div, hω_norm]
  have hωc : (ω : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hω.ne')
  push_cast
  field_simp [hωc, hωp.ne']

/-- Lemma 1: when $k < h$, the slope ratio $\frac{\mathrm{Re}(G/G_0) - 1}
{\mathrm{Im}(G/G_0)}$ tends to $0$ as $\omega \to 0^+$ (exit direction perpendicular to the
real axis). -/
theorem tendsto_perpendicular_exit_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) /
          (freqResp A B ω / (staticGain A B : ℂ)).im) (𝓝[>] 0) (𝓝 0) := by
  have hvanGe : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_even j hj h2 hjlt)
  have hvanGo : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_odd j hj hjlt)
  have hre := tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvanGe
  have him := tendsto_im_div_staticGain_div_pow hA hB hk_odd hvanGo
  have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (h - k)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_nhdsGT_zero_of_pos (by omega)
  have hdiv := (hre.div him hk_ne).mul hpow
  rw [mul_zero] at hdiv
  refine hdiv.congr'
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [show h = k + (h - k) by omega, Nat.add_sub_cancel_left]
  exact div_pow_add_div_div_pow_mul _ _ ω k (h - k) hω.ne'

/-- Lemma 1 (`\label{Th1_Lm1}`, normalized secant): when $k < h$, the unit secant vector
$(G(j\omega)/G_0 - 1) / |G(j\omega)/G_0 - 1|$ converges to $\mathrm{sign}(\Delta_{\tau_k})\, i$
along $\omega \to 0^+$. -/
theorem tendsto_unit_secant_perpendicular_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ) - 1) /
        (‖freqResp A B ω / (staticGain A B : ℂ) - 1‖ : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.sign (deltaTau A B k) : ℂ) * I)) := by
  have hsec := (tendsto_secant_div_pow_nhdsGT_zero hA hB hh_even hh2 hk_odd hvan_even hvan_odd).1
    hlt
  have hw0 : (deltaTau A B k : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk_ne) Complex.I_ne_zero
  have hunit := unit_secant_limit_of_div_pow hw0 hsec
  have heq : (deltaTau A B k : ℂ) * I / (‖(deltaTau A B k : ℂ) * I‖ : ℂ) =
      (Real.sign (deltaTau A B k) : ℂ) * I := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_div_right_comm, ← Complex.ofReal_div, real_sign_eq_div_abs]
  rwa [heq] at hunit

private lemma unit_secant_fullFreqResp_zero_eq {K : ℝ} (hK : K ≠ 0) {A B : ℝ[X]}
    (hG0 : staticGain A B ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    (Real.sign (K * staticGain A B) : ℂ) *
        ((freqResp A B ω / (staticGain A B : ℂ) - 1) /
          (‖freqResp A B ω / (staticGain A B : ℂ) - 1‖ : ℂ)) =
      (fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)) /
        (‖fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)‖ : ℂ) := by
  have hdiv := fullFreqResp_div_initApprox_eq (K := K) (h := 0) (A := A) (B := B) hK hω
  have hinit : initApprox K 0 A B (I * (ω : ℂ)) = ((K * staticGain A B : ℝ) : ℂ) := by
    simp [initApprox_def, Complex.ofReal_mul]
  have hinit_ne : initApprox K 0 A B (I * (ω : ℂ)) ≠ 0 := by
    rw [hinit]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hK hG0)
  have hrew : fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ) =
      ((K * staticGain A B : ℝ) : ℂ) * (freqResp A B ω / (staticGain A B : ℂ) - 1) := by
    rw [← hdiv, ← hinit, mul_sub, mul_one, mul_div_cancel₀ _ hinit_ne]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, real_sign_eq_div_abs, Complex.ofReal_div,
    div_mul_div_comm, ← Complex.ofReal_mul]

/-- Extension of Lemma 1 to $\bar{G}(j\omega)$ when $h_0 = 0$: the unit secant vector from
$\bar{P}_0 = K G_0$ converges to $\mathrm{sign}(K G_0 \Delta_{\tau_k})\, i$. -/
theorem tendsto_unit_secant_fullFreqResp_perpendicular_nhdsGT_zero {K : ℝ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)) /
          (‖fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)‖ : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.sign (K * staticGain A B * deltaTau A B k) : ℂ) * I)) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hbase := tendsto_unit_secant_perpendicular_nhdsGT_zero hA hB hh_even hh2 hk_odd hlt
    hvan_even hvan_odd hk_ne
  have hmul := (tendsto_const_nhds (x := (Real.sign (K * staticGain A B) : ℂ))).mul hbase
  have hsign : (Real.sign (K * staticGain A B) : ℂ) * ((Real.sign (deltaTau A B k) : ℂ) * I) =
      (Real.sign (K * staticGain A B * deltaTau A B k) : ℂ) * I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← real_sign_mul]
  rw [hsign] at hmul
  exact hmul.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono
    fun ω (hω : 0 < ω) ↦ unit_secant_fullFreqResp_zero_eq hK hG0 hω.ne')

/-- Lemma 2: when $h < k$, the slope ratio $\frac{\mathrm{Im}(G/G_0)}
{\mathrm{Re}(G/G_0) - 1}$ tends to $0$ as $\omega \to 0^+$ (exit direction parallel to the real
axis). -/
theorem tendsto_parallel_exit_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (freqResp A B ω / (staticGain A B : ℂ)).im /
          ((freqResp A B ω / (staticGain A B : ℂ)).re - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hvanGe : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_even j hj h2 hjlt)
  have hvanGo : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_odd j hj hjlt)
  have hre := tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvanGe
  have him := tendsto_im_div_staticGain_div_pow hA hB hk_odd hvanGo
  have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (k - h)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_nhdsGT_zero_of_pos (by omega)
  have hdiv := (him.div hre hh_ne).mul hpow
  rw [mul_zero] at hdiv
  refine hdiv.congr'
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [show k = h + (k - h) by omega, Nat.add_sub_cancel_left]
  exact div_pow_add_div_div_pow_mul _ _ ω h (k - h) hω.ne'

/-- Lemma 2 (`\label{Th1_Lm2}`, normalized secant): when $h < k$, the unit secant vector
$(G(j\omega)/G_0 - 1) / |G(j\omega)/G_0 - 1|$ converges to $\mathrm{sign}(\Delta_{\tau_h})$
(purely real) along $\omega \to 0^+$. -/
theorem tendsto_unit_secant_parallel_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ) - 1) /
        (‖freqResp A B ω / (staticGain A B : ℂ) - 1‖ : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sign (deltaTau A B h) : ℂ)) := by
  have hsec := (tendsto_secant_div_pow_nhdsGT_zero hA hB hh_even hh2 hk_odd hvan_even hvan_odd).2
    hlt
  have hw0 : (deltaTau A B h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
  have hunit := unit_secant_limit_of_div_pow hw0 hsec
  have heq : (deltaTau A B h : ℂ) / (‖(deltaTau A B h : ℂ)‖ : ℂ) =
      (Real.sign (deltaTau A B h) : ℂ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_div, real_sign_eq_div_abs]
  rwa [heq] at hunit

/-- Extension of Lemma 2 to $\bar{G}(j\omega)$ when $h_0 = 0$: the unit secant vector from
$\bar{P}_0 = K G_0$ converges to $\mathrm{sign}(K G_0 \Delta_{\tau_h})$. -/
theorem tendsto_unit_secant_fullFreqResp_parallel_nhdsGT_zero {K : ℝ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)) /
          (‖fullFreqResp K 0 A B ω - ((K * staticGain A B : ℝ) : ℂ)‖ : ℂ))
      (𝓝[>] 0) (𝓝 (Real.sign (K * staticGain A B * deltaTau A B h) : ℂ)) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hbase := tendsto_unit_secant_parallel_nhdsGT_zero hA hB hh_even hh2 hk_odd hlt
    hvan_even hvan_odd hh_ne
  have hmul := (tendsto_const_nhds (x := (Real.sign (K * staticGain A B) : ℂ))).mul hbase
  have hsign : (Real.sign (K * staticGain A B) : ℂ) * (Real.sign (deltaTau A B h) : ℂ) =
      (Real.sign (K * staticGain A B * deltaTau A B h) : ℂ) := by
    rw [← Complex.ofReal_mul, ← real_sign_mul]
  rw [hsign] at hmul
  exact hmul.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono
    fun ω (hω : 0 < ω) ↦ unit_secant_fullFreqResp_zero_eq hK hG0 hω.ne')

/-- Figure 3 low-frequency quadrant classification: for $\omega \to 0^+$,
the signs of $\mathrm{Re}(G(j\omega) / G_0) - 1$ and $\mathrm{Im}(G(j\omega) / G_0)$ match
$(\mathrm{sign}(\Delta_{\tau_h}), \mathrm{sign}(\Delta_{\tau_k}))$ across curves 1–4. -/
theorem lowFreq_quadrant_signs {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → deltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) (hk_ne : deltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝[>] 0,
      Real.sign ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) = Real.sign (deltaTau A B h) ∧
      Real.sign ((freqResp A B ω / (staticGain A B : ℂ)).im) = Real.sign (deltaTau A B k) := by
  have hvanGe : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0 := fun j hj h2 hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_even j hj h2 hjlt)
  have hvanGo : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hjlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan_odd j hj hjlt)
  have h1 := eventually_sign_eq_of_div_pow_tendsto hh_ne
    (tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvanGe)
  have h2 := eventually_sign_eq_of_div_pow_tendsto hk_ne
    (tendsto_im_div_staticGain_div_pow hA hB hk_odd hvanGo)
  exact h1.and h2

end Papers.arxiv_2503_23805
