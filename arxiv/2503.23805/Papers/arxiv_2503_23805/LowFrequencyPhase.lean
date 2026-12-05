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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2503_23805.PowerSeriesRecursion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Low-Frequency Phase Asymptotics and Analytic Truncation (`s ≈ 0`)

Formalizes Section 3.1 and analytic Taylor truncation/derivative remainder bounds for
$G(j\omega)$ at $\omega \to 0^+$ from Tebaldi and Zanasi (2025), *On the Analysis of Qualitative
Nyquist Plots* (`arXiv:2503.23805v1`).

## Main declarations

- `Papers.arxiv_2503_23805.relPhase0`, `Papers.arxiv_2503_23805.relPhase0_eq_arctan`,
  `Papers.arxiv_2503_23805.arg_freqResp_eq_relPhase0_of_pos`,
  `Papers.arxiv_2503_23805.fullFreqResp_div_initApprox_eq`,
  `Papers.arxiv_2503_23805.arg_fullFreqResp_div_initApprox_eq`.
- `Papers.arxiv_2503_23805.tendsto_re_div_staticGain_sub_one_div_pow`,
  `Papers.arxiv_2503_23805.tendsto_im_div_staticGain_div_pow`,
  `Papers.arxiv_2503_23805.isEquivalent_re_div_staticGain_sub_one`,
  `Papers.arxiv_2503_23805.isEquivalent_im_div_staticGain`.
- `Papers.arxiv_2503_23805.tendsto_relPhase0_div_pow_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.isEquivalent_relPhase0_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.isEquivalent_arg_freqResp_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.sign_relPhase0_eventually_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.sign_arg_fullFreqResp_div_initApprox_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.deltaTau_odd_of_vanishing_deltaTau`.

## Source correspondence

- `\label{varphiw}`: `relPhase0`, `relPhase0_eq_arctan`.
- `\label{Prop_Delta_tau}`, `\label{varphiwi}`: `tendsto_relPhase0_div_pow_nhdsGT_zero`,
  `isEquivalent_relPhase0_nhdsGT_zero`, `isEquivalent_arg_freqResp_nhdsGT_zero`.
- `\label{Prop_napla_all}`, `\label{New_Delta_tau}`:
  `sign_relPhase0_eventually_nhdsGT_zero`, `sign_arg_fullFreqResp_div_initApprox_nhdsGT_zero`,
  `deltaTau_odd_of_vanishing_deltaTau`.

## Formalization Notes

None in Section 3.1.
-/

@[expose] public section

open Complex Filter Polynomial Asymptotics
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Relative phase $\varphi_0(\omega)$ and $\bar{G}/\bar{G}_0$ bridge -/

/-- Relative phase $\varphi_0(\omega) = \arg(G(j\omega) / G_0)$ around the initial phase
$\varphi_0 = \arg(G_0)$. When $G_0 > 0$, this coincides with $\arg(G(j\omega))$. -/
noncomputable def relPhase0 (A B : ℝ[X]) (ω : ℝ) : ℝ :=
  Complex.arg (freqResp A B ω / (staticGain A B : ℂ))

theorem relPhase0_def (A B : ℝ[X]) (ω : ℝ) :
    relPhase0 A B ω = Complex.arg (freqResp A B ω / (staticGain A B : ℂ)) := rfl

lemma deltaTau_eq_zero_iff {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) (k : ℕ) :
    deltaTau A B k = 0 ↔ taylorCoeff A B k = 0 := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hpow : (-1 : ℝ) ^ (k / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [deltaTau_def, hpow, hG0]

lemma arg_eq_arctan_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h_abs : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [abs_lt] at h_abs
  rw [← Complex.tan_arg z, Real.arctan_tan h_abs.1 h_abs.2]

lemma tendsto_freqResp_div_staticGain_nhds_one {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun ω : ℝ ↦ freqResp A B ω / (staticGain A B : ℂ)) (𝓝 0) (𝓝 1) := by
  have hG0 : (staticGain A B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (staticGain_ne_zero hA hB)
  have hI : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝 0) (𝓝 (I * ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul Complex.continuous_ofReal.continuousAt.tendsto
    simpa using h0
  have hlim := ((tendsto_evalComplex_nhds_staticGain (A := A) hB).comp hI).div_const
    (staticGain A B : ℂ)
  rw [div_self hG0] at hlim
  simpa [freqResp_def, Function.comp_def] using hlim

/-- Formula `\label{varphiw}`: for small $|\omega|$,
$\varphi_0(\omega) = \arctan(\omega G_{\mathrm{od}}(\omega) / G_{\mathrm{ev}}(\omega))$. -/
theorem relPhase0_eq_arctan {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝 0,
      relPhase0 A B ω = Real.arctan (ω * oddPart A B ω / evenPart A B ω) := by
  rcases freqResp_eq_evenPart_add_I_mul_oddPart (A := A) hB with ⟨R, hR, heq⟩
  have hR_nhds : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), |ω| < R := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨R, hR, fun {ω} hω ↦ ?_⟩
    simpa [Real.dist_eq, abs_sub_comm] using hω
  have hre_pos : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ),
      0 < (freqResp A B ω / (staticGain A B : ℂ)).re :=
    ((Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one hA hB)).eventually
      (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)))
  filter_upwards [hR_nhds, hre_pos] with ω hωR hpos
  rcases heq ω hωR with ⟨_, _, hsplit⟩
  rw [relPhase0_def, arg_eq_arctan_div_of_re_pos hpos]
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hre : (freqResp A B ω / (staticGain A B : ℂ)).re = evenPart A B ω / staticGain A B := by
    rw [hsplit]
    simp [Complex.div_ofReal_re]
  have him : (freqResp A B ω / (staticGain A B : ℂ)).im =
      (ω * oddPart A B ω) / staticGain A B := by
    rw [hsplit]
    simp [Complex.div_ofReal_im]
  rw [him, hre, div_div_div_cancel_right₀ hG0]

/-- When $G_0 > 0$, $\arg(G(j\omega)) = \varphi_0(\omega)$ for all $\omega \in \mathbb{R}$. -/
theorem arg_freqResp_eq_relPhase0_of_pos {A B : ℝ[X]} (hG : 0 < staticGain A B) (ω : ℝ) :
    Complex.arg (freqResp A B ω) = relPhase0 A B ω := by
  rw [relPhase0_def, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.arg_mul_real (inv_pos.mpr hG)]

/-- Exact bridge `\label{eq:TransferFunction}`–`\label{M_varphi_0_infty}`:
$\bar{G}(j\omega) / \bar{G}_0(j\omega) = G(j\omega) / G_0$ for all $\omega \neq 0$. -/
theorem fullFreqResp_div_initApprox_eq {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : K ≠ 0) {ω : ℝ}
    (hω : ω ≠ 0) :
    fullFreqResp K h A B ω / initApprox K h A B (I * (ω : ℂ)) =
      freqResp A B ω / (staticGain A B : ℂ) := by
  have hKz : ((K : ℂ) / (I * (ω : ℂ)) ^ h) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hK)
      (zpow_ne_zero h (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)))
  simp only [fullFreqResp_def, fullEvalComplex_def, initApprox_def, freqResp_def]
  rw [mul_div_mul_left _ _ hKz]

/-- For $\omega \neq 0$, the phase deviation of $\bar{G}(j\omega)$ from $\bar{G}_0(j\omega)$
coincides with $\varphi_0(\omega)$. -/
theorem arg_fullFreqResp_div_initApprox_eq {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : K ≠ 0) {ω : ℝ}
    (hω : ω ≠ 0) :
    Complex.arg (fullFreqResp K h A B ω / initApprox K h A B (I * (ω : ℂ))) =
      relPhase0 A B ω := by
  rw [fullFreqResp_div_initApprox_eq hK hω, relPhase0_def]

/-! ### Taylor truncation asymptotics and derivative remainder bounds -/

private lemma coeff_I_mul_ofReal_re (c : ℝ) (k : ℕ) (ω : ℝ) :
    ((c : ℂ) * (I * (ω : ℂ)) ^ k).re =
      if Even k then c * (-1 : ℝ) ^ (k / 2) * ω ^ k else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [show m + m = 2 * m by omega, show 2 * m / 2 = m by omega,
      mul_pow, pow_mul, Complex.I_sq]
    norm_cast
    ring
  · have hodd : ¬Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]
    have hmul : (c : ℂ) * ((-1 : ℂ) ^ m * (ω : ℂ) ^ (2 * m) * (I * (ω : ℂ))) =
        (((c * (-1 : ℝ) ^ m * ω ^ (2 * m + 1) : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma coeff_I_mul_ofReal_im (c : ℝ) (k : ℕ) (ω : ℝ) :
    ((c : ℂ) * (I * (ω : ℂ)) ^ k).im =
      if Odd k then c * (-1 : ℝ) ^ ((k - 1) / 2) * ω ^ k else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hne : ¬Odd (m + m) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨m, rfl⟩
    simp only [hne, ↓reduceIte]
    rw [show m + m = 2 * m by omega, mul_pow, pow_mul, Complex.I_sq]
    have hmul : (c : ℂ) * ((-1 : ℂ) ^ m * (ω : ℂ) ^ (2 * m)) =
        (((c * (-1 : ℝ) ^ m * ω ^ (2 * m) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hmul, Complex.ofReal_im]
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [show (2 * m + 1 - 1) / 2 = m by omega,
      pow_succ, mul_pow, pow_mul, Complex.I_sq]
    have hmul : (c : ℂ) * ((-1 : ℂ) ^ m * (ω : ℂ) ^ (2 * m) * (I * (ω : ℂ))) =
        (((c * (-1 : ℝ) ^ m * ω ^ (2 * m + 1) : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_im, Complex.ofReal_re]

lemma eval_taylorPartialSum_I_mul (A B : ℝ[X]) (N : ℕ) (ω : ℝ) :
    ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) =
      ∑ k ∈ Finset.range (N + 1), (taylorCoeff A B k : ℂ) * (I * (ω : ℂ)) ^ k := by
  let φ : ℝ[X] →+* ℂ :=
    (Polynomial.evalRingHom (I * (ω : ℂ))).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  change φ (taylorPartialSum A B N) = _
  rw [taylorPartialSum_def]
  simp [map_sum, φ]

lemma re_eval_taylorPartialSum_I_mul (A B : ℝ[X]) (N : ℕ) (ω : ℝ) :
    (((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))).re =
      ∑ k ∈ Finset.range (N + 1),
        if Even k then taylorCoeff A B k * (-1 : ℝ) ^ (k / 2) * ω ^ k else 0 := by
  rw [eval_taylorPartialSum_I_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ coeff_I_mul_ofReal_re _ k ω

lemma im_eval_taylorPartialSum_I_mul (A B : ℝ[X]) (N : ℕ) (ω : ℝ) :
    (((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))).im =
      ∑ k ∈ Finset.range (N + 1),
        if Odd k then taylorCoeff A B k * (-1 : ℝ) ^ ((k - 1) / 2) * ω ^ k else 0 := by
  rw [eval_taylorPartialSum_I_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ coeff_I_mul_ofReal_im _ k ω

lemma isBigO_freqResp_sub_taylorPartialSum {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (N : ℕ) :
    (fun ω : ℝ ↦ freqResp A B ω -
        ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)))
      =O[𝓝 0] fun ω ↦ ω ^ (N + 1) := by
  have hBcont : Continuous (fun ω : ℝ ↦ (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) :=
    ((B.map (algebraMap ℝ ℂ)).continuous).comp
      (continuous_const.mul Complex.continuous_ofReal)
  have hB0c : (B.map (algebraMap ℝ ℂ)).eval (I * ((0 : ℝ) : ℂ)) ≠ 0 := by
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_zero] using hB
  have hQcont : ContinuousAt
      (fun ω : ℝ ↦ ((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) /
        (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) 0 :=
    (((remainderPoly A B N).map (algebraMap ℝ ℂ)).continuous.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousAt.div hBcont.continuousAt hB0c
  set q0 : ℂ := ((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval (I * ((0 : ℝ) : ℂ)) /
    (B.map (algebraMap ℝ ℂ)).eval (I * ((0 : ℝ) : ℂ))
  set c : ℝ := ‖q0‖ + 1
  have h_bound : ∀ᶠ ω : ℝ in 𝓝 0,
      ‖((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) /
        (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ≤ c :=
    hQcont.norm.tendsto.eventually_le_const (lt_add_one ‖q0‖)
  have hB_ne : ∀ᶠ ω : ℝ in 𝓝 0, (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) ≠ 0 :=
    hBcont.continuousAt.eventually_ne hB0c
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [h_bound, hB_ne] with ω hs_bound hBs
  rw [freqResp_def, evalComplex_sub_taylorPartialSum hB N hBs, div_eq_mul_inv, mul_assoc,
    ← div_eq_mul_inv, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hs_bound (pow_nonneg (abs_nonneg ω) _)

lemma tendsto_div_pow_nhds_zero_of_isBigO {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝 0] fun ω ↦ ω ^ (k + 1)) :
    Tendsto (fun ω : ℝ ↦ f ω / ω ^ k) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hf
  have h_bound : ∀ᶠ ω : ℝ in 𝓝[≠] 0, ‖f ω / ω ^ k‖ ≤ |C| * |ω| := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with ω hω (hω0 : ω ≠ 0)
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hω0) k)]
    have hnorm : ‖f ω‖ ≤ C * |ω| ^ (k + 1) := by
      simpa only [Real.norm_eq_abs, norm_pow] using hω
    calc
      |f ω| = ‖f ω‖ := (Real.norm_eq_abs _).symm
      _ ≤ C * |ω| ^ (k + 1) := hnorm
      _ ≤ |C| * |ω| ^ (k + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * |ω| * |ω| ^ k := by rw [pow_succ']; ring
  have h_lim : Tendsto (fun ω : ℝ ↦ |C| * |ω|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ω : ℝ ↦ |C| * |ω|) (𝓝 0) (𝓝 (|C| * |(0 : ℝ)|)) :=
      tendsto_const_nhds.mul continuous_abs.continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bound h_lim)

lemma tendsto_add_const_of_sub_isBigO {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hf : (fun ω ↦ f ω - c * ω ^ m) =O[𝓝 0] fun ω ↦ ω ^ (m + 1)) :
    Tendsto (fun ω : ℝ ↦ f ω / ω ^ m) (𝓝[>] 0) (𝓝 c) := by
  have h0 := (tendsto_div_pow_nhds_zero_of_isBigO hf).mono_left
    (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  have heq : (fun ω : ℝ ↦ f ω / ω ^ m) =ᶠ[𝓝[>] 0]
      fun ω ↦ (f ω - c * ω ^ m) / ω ^ m + c :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ by
      have hωm : ω ^ m ≠ 0 := pow_ne_zero m hω.ne'
      dsimp only
      field_simp [hωm]
      ring
  have hlim := h0.add (tendsto_const_nhds (x := c))
  rw [zero_add] at hlim
  exact hlim.congr' heq.symm

lemma eventually_sign_eq_of_div_pow_tendsto {f : ℝ → ℝ} {c : ℝ} {m : ℕ} (hc : c ≠ 0)
    (hlim : Tendsto (fun ω : ℝ ↦ f ω / ω ^ m) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ ω : ℝ in 𝓝[>] 0, Real.sign (f ω) = Real.sign c := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hev := hlim.eventually (gt_mem_nhds hc_neg)
    filter_upwards [hev, eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hω (hω0 : 0 < ω)
    have hf_neg : f ω < 0 := (div_neg_iff.mp hω).elim
      (fun ⟨_, h2⟩ ↦ (not_lt_of_ge (pow_pos hω0 m).le h2).elim) (fun ⟨h1, _⟩ ↦ h1)
    rw [Real.sign_of_neg hf_neg, Real.sign_of_neg hc_neg]
  · have hev := hlim.eventually (lt_mem_nhds hc_pos)
    filter_upwards [hev, eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hω (hω0 : 0 < ω)
    have hf_pos : 0 < f ω := (div_pos_iff.mp hω).elim (fun ⟨h1, _⟩ ↦ h1)
      fun ⟨_, h2⟩ ↦ (not_lt_of_ge (pow_pos hω0 m).le h2).elim
    rw [Real.sign_of_pos hf_pos, Real.sign_of_pos hc_pos]

private lemma re_div_staticGain_isBigO_sub {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0) :
    (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).re - 1 - deltaTau A B h * ω ^ h)
      =O[𝓝 0] fun ω ↦ ω ^ (h + 1) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hpoly : ∀ ω : ℝ,
      (((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))).re /
          staticGain A B - 1 = deltaTau A B h * ω ^ h := by
    intro ω
    have hh1 : 1 ≤ h := by omega
    rw [re_eval_taylorPartialSum_I_mul, Finset.sum_range_succ, ← Nat.sub_add_cancel hh1,
      Finset.sum_range_succ']
    have hmid : ∑ j ∈ Finset.range (h - 1),
        (if Even (j + 1) then taylorCoeff A B (j + 1) * (-1 : ℝ) ^ ((j + 1) / 2) *
          ω ^ (j + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < h - 1 := Finset.mem_range.mp hj
      split_ifs with hev
      · rw [hvan (j + 1) hev (by
          rcases hev with ⟨m, hm⟩
          omega) (by omega), zero_mul, zero_mul]
      · rfl
    have hev0 : Even 0 := ⟨0, rfl⟩
    have h0 : (if Even 0 then taylorCoeff A B 0 * (-1 : ℝ) ^ (0 / 2) * ω ^ 0 else 0) =
        staticGain A B := by
      simp [hev0]
    rw [Nat.sub_add_cancel hh1, h0, hmid, zero_add]
    simp only [hh_even, ↓reduceIte]
    rw [deltaTau_def]
    field_simp [hG0]
    ring
  have hre : (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).re - 1 - deltaTau A B h * ω ^ h) =
      fun ω : ℝ ↦
        (freqResp A B ω - ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval
          (I * (ω : ℂ))).re / staticGain A B := by
    ext ω
    rw [← hpoly ω]
    simp only [Complex.div_ofReal_re, Complex.sub_re]
    ring
  rw [hre]
  have hre_le : (fun ω : ℝ ↦
      (freqResp A B ω - ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval
        (I * (ω : ℂ))).re / staticGain A B)
      =O[𝓝 0] fun ω ↦
        (freqResp A B ω - ((taylorPartialSum A B h).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|staticGain A B|⁻¹, Eventually.of_forall fun ω ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  exact hre_le.trans (isBigO_freqResp_sub_taylorPartialSum (A := A) hB h)

private lemma im_div_staticGain_isBigO_sub {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im - deltaTau A B k * ω ^ k)
      =O[𝓝 0] fun ω ↦ ω ^ (k + 1) := by
  have hG0 : staticGain A B ≠ 0 := staticGain_ne_zero hA hB
  have hpoly : ∀ ω : ℝ,
      (((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))).im /
          staticGain A B = deltaTau A B k * ω ^ k := by
    intro ω
    rw [im_eval_taylorPartialSum_I_mul, Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range k,
        (if Odd j then taylorCoeff A B j * (-1 : ℝ) ^ ((j - 1) / 2) * ω ^ j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hod
      · rw [hvan j hod (Finset.mem_range.mp hj), zero_mul, zero_mul]
      · rfl
    rw [hhead, zero_add]
    simp only [hk_odd, ↓reduceIte]
    rw [deltaTau_odd A B hk_odd]
    field_simp [hG0]
  have him : (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im - deltaTau A B k * ω ^ k) =
      fun ω : ℝ ↦
        (freqResp A B ω - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval
          (I * (ω : ℂ))).im / staticGain A B := by
    ext ω
    rw [← hpoly ω]
    simp only [Complex.div_ofReal_im, Complex.sub_im]
    ring
  rw [him]
  have him_le : (fun ω : ℝ ↦
      (freqResp A B ω - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval
        (I * (ω : ℂ))).im / staticGain A B)
      =O[𝓝 0] fun ω ↦
        (freqResp A B ω - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|staticGain A B|⁻¹, Eventually.of_forall fun ω ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
  exact him_le.trans (isBigO_freqResp_sub_taylorPartialSum (A := A) hB k)

/-- Asymptotic limit of the normalized real displacement
$\bigl(\mathrm{Re}(G(j\omega) / G_0) - 1\bigr) / \omega^h \to \Delta_{\tau_h}$ as $\omega \to 0^+$
at the first non-zero even index $h \ge 2$. -/
theorem tendsto_re_div_staticGain_sub_one_div_pow {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ ((freqResp A B ω / (staticGain A B : ℂ)).re - 1) / ω ^ h)
      (𝓝[>] 0) (𝓝 (deltaTau A B h)) :=
  tendsto_add_const_of_sub_isBigO (re_div_staticGain_isBigO_sub hA hB hh_even hh2 hvan)

/-- Asymptotic limit of the normalized imaginary part
$\mathrm{Im}(G(j\omega) / G_0) / \omega^k \to \Delta_{\tau_k}$ as $\omega \to 0^+$ when all smaller
odd coefficients vanish. -/
theorem tendsto_im_div_staticGain_div_pow {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im / ω ^ k)
      (𝓝[>] 0) (𝓝 (deltaTau A B k)) :=
  tendsto_add_const_of_sub_isBigO (im_div_staticGain_isBigO_sub hA hB hk_odd hvan)

/-- Real displacement asymptotic equivalence
$\mathrm{Re}(G(j\omega) / G_0) - 1 \sim \Delta_{\tau_h} \omega^h$ as $\omega \to 0^+$. -/
theorem isEquivalent_re_div_staticGain_sub_one {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → taylorCoeff A B j = 0)
    (hh_ne : deltaTau A B h ≠ 0) :
    (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).re - 1) ~[𝓝[>] 0]
      fun ω ↦ deltaTau A B h * ω ^ h := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_re_div_staticGain_sub_one_div_pow hA hB hh_even hh2 hvan).div_const
    (deltaTau A B h)
  rw [div_self hh_ne] at hlim
  exact hlim.congr' (Eventually.of_forall fun ω ↦ by
    simp only [Pi.div_apply]
    rw [div_div, mul_comm (ω ^ h)])

/-- Imaginary part asymptotic equivalence
$\mathrm{Im}(G(j\omega) / G_0) \sim \Delta_{\tau_k} \omega^k$ as $\omega \to 0^+$. -/
theorem isEquivalent_im_div_staticGain {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im) ~[𝓝[>] 0]
      fun ω ↦ deltaTau A B k * ω ^ k := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_im_div_staticGain_div_pow hA hB hk_odd hvan).div_const (deltaTau A B k)
  rw [div_self hk_ne] at hlim
  exact hlim.congr' (Eventually.of_forall fun ω ↦ by
    simp only [Pi.div_apply]
    rw [div_div, mul_comm (ω ^ k)])

/-! ### Property 1 and Theorem 1 -/

private lemma isLittleO_arctan_sub_self :
    (fun x : ℝ ↦ Real.arctan x - x) =o[𝓝 0] (fun x : ℝ ↦ x) := by
  have hd : HasDerivAt Real.arctan (1 : ℝ) 0 := by
    simpa using Real.hasDerivAt_arctan (0 : ℝ)
  simpa using hd.isLittleO

/-- Phase-quotient limit: for any odd $k$ such that $G_j = 0$ for all odd $j < k$,
$\varphi_0(\omega) / \omega^k \to \Delta_{\tau_k}$ as $\omega \to 0^+$. -/
theorem tendsto_relPhase0_div_pow_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ relPhase0 A B ω / ω ^ k) (𝓝[>] 0) (𝓝 (deltaTau A B k)) := by
  set u : ℝ → ℝ := fun ω ↦ (freqResp A B ω / (staticGain A B : ℂ)).im /
    (freqResp A B ω / (staticGain A B : ℂ)).re
  have hre : Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).re) (𝓝[>] 0) (𝓝 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one hA hB)).mono_left nhdsWithin_le_nhds
  have him_div : Tendsto (fun ω : ℝ ↦ (freqResp A B ω / (staticGain A B : ℂ)).im / ω ^ k)
      (𝓝[>] 0) (𝓝 (deltaTau A B k)) :=
    tendsto_im_div_staticGain_div_pow hA hB hk_odd hvan
  have hu_div : Tendsto (fun ω : ℝ ↦ u ω / ω ^ k) (𝓝[>] 0) (𝓝 (deltaTau A B k)) := by
    have hdiv := him_div.div hre one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun ω ↦ ?_)
    dsimp [u]
    ring
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ω : ℝ ↦ ω ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hk0 : k ≠ 0 := hk_odd.pos.ne'
      have hc : Tendsto (fun ω : ℝ ↦ ω ^ k) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k)) :=
        (continuous_pow k).continuousAt (x := (0 : ℝ))
      rw [zero_pow hk0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa [mul_zero] using (hu_div.mul hpow).congr'
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦
        div_mul_cancel₀ _ (pow_ne_zero k hω.ne'))
  have hu_O : u =O[𝓝[>] 0] (fun ω ↦ ω ^ k) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|deltaTau A B k| + 1, ?_⟩
    have hbd := hu_div.norm.eventually_le_const (lt_add_one ‖deltaTau A B k‖)
    filter_upwards [hbd, eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hω (hω0 : 0 < ω)
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hω0.ne') k)] at hω
    simpa [Real.norm_eq_abs] using hω
  have h_o : (fun ω ↦ Real.arctan (u ω) - u ω) =o[𝓝[>] 0] (fun ω ↦ ω ^ k) :=
    (isLittleO_arctan_sub_self.comp_tendsto hu0).trans_isBigO hu_O
  have h_diff_lim : Tendsto (fun ω ↦ (Real.arctan (u ω) - u ω) / ω ^ k) (𝓝[>] 0) (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto'
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) hpow0 ↦
        (pow_ne_zero k hω.ne' hpow0).elim)).mp h_o
  have harc_lim : Tendsto (fun ω ↦ Real.arctan (u ω) / ω ^ k) (𝓝[>] 0) (𝓝 (deltaTau A B k)) := by
    have hsum := h_diff_lim.add hu_div
    rw [zero_add] at hsum
    exact hsum.congr' (Eventually.of_forall fun ω ↦ by dsimp only; ring)
  have heq : (fun ω ↦ relPhase0 A B ω / ω ^ k) =ᶠ[𝓝[>] 0] fun ω ↦ Real.arctan (u ω) / ω ^ k := by
    have hre_pos : ∀ᶠ ω : ℝ in 𝓝[>] 0, 0 < (freqResp A B ω / (staticGain A B : ℂ)).re :=
      hre.eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [hre_pos] with ω hpos
    rw [relPhase0_def, arg_eq_arctan_div_of_re_pos hpos]
  exact harc_lim.congr' heq.symm

/-- Property 1: when $k$ is odd, all odd
coefficients $G_j$ with $j < k$ vanish, and $\Delta_{\tau_k} \neq 0$, then
$\varphi_0(\omega) \sim \Delta_{\tau_k} \omega^k$ as $\omega \to 0^+$. -/
theorem isEquivalent_relPhase0_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    relPhase0 A B ~[𝓝[>] 0] fun ω ↦ deltaTau A B k * ω ^ k := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_relPhase0_div_pow_nhdsGT_zero hA hB hk_odd hvan).div_const
    (deltaTau A B k)
  rw [div_self hk_ne] at hlim
  exact hlim.congr' (Eventually.of_forall fun ω ↦ by
    simp only [Pi.div_apply]
    rw [div_div, mul_comm (ω ^ k)])

/-- When $G_0 > 0$, Property 1 applies directly to $\arg(G(j\omega))$. -/
theorem isEquivalent_arg_freqResp_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) (hG : 0 < staticGain A B) {k : ℕ}
    (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    (fun ω : ℝ ↦ Complex.arg (freqResp A B ω)) ~[𝓝[>] 0] fun ω ↦ deltaTau A B k * ω ^ k := by
  simpa only [arg_freqResp_eq_relPhase0_of_pos hG] using
    isEquivalent_relPhase0_nhdsGT_zero hA hB hk_odd hvan hk_ne

/-- Theorem 1: at the first non-zero odd index
$k$, eventually as $\omega \to 0^+$,
$\mathrm{sign}(\varphi_0(\omega)) = \mathrm{sign}(\Delta_{\tau_k})$. -/
theorem sign_relPhase0_eventually_nhdsGT_zero {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0)
    (hk_ne : deltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝[>] 0, Real.sign (relPhase0 A B ω) = Real.sign (deltaTau A B k) := by
  have hvanG : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0 := fun j hj hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan j hj hlt)
  exact eventually_sign_eq_of_div_pow_tendsto hk_ne
    (tendsto_relPhase0_div_pow_nhdsGT_zero hA hB hk_odd hvanG)

/-- Extension of Theorem 1 to the full transfer function `\label{eq:TransferFunction}`:
for all $K \neq 0$ and $h \in \mathbb{Z}$, the phase deviation of $\bar{G}(j\omega)$ relative to
$\bar{G}_0(j\omega)$ has sign equal to $\mathrm{sign}(\Delta_{\tau_k})$ as $\omega \to 0^+$. -/
theorem sign_arg_fullFreqResp_div_initApprox_nhdsGT_zero {K : ℝ} {h₀ : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) (hk_ne : deltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝[>] 0,
      Real.sign (Complex.arg (fullFreqResp K h₀ A B ω / initApprox K h₀ A B (I * (ω : ℂ)))) =
        Real.sign (deltaTau A B k) := by
  filter_upwards [sign_relPhase0_eventually_nhdsGT_zero hA hB hk_odd hvan hk_ne,
    eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ω hsign (hω : 0 < ω)
  rwa [arg_fullFreqResp_div_initApprox_eq hK hω.ne']

/-- Second formula `\label{New_Delta_tau}` of Theorem 1 expressed directly in terms of vanishing
odd $\Delta_{\tau_j}$ for $j < k$:
$\Delta_{\tau_k} = (-1)^{(k-1)/2} \frac{\nabla_k}{a_0 b_0}$. -/
theorem deltaTau_odd_of_vanishing_deltaTau {A B : ℝ[X]}
    (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → deltaTau A B j = 0) :
    deltaTau A B k = (-1 : ℝ) ^ ((k - 1) / 2) * (nablaCoeff A B k / (A.coeff 0 * B.coeff 0)) :=
  deltaTau_odd_of_vanishing hA hB hk_odd fun j hj hlt ↦
    (deltaTau_eq_zero_iff hA hB j).mp (hvan j hj hlt)

/-! ### Derivative remainder helpers for modulus monotonicity -/

lemma hasDerivAt_I_mul_ofReal (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) ω :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa only [mul_one] using h1.const_mul I

lemma hasDerivAt_poly_I_mul (P : ℝ[X]) (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval (I * (t : ℂ)))
      (I * ((P.map (algebraMap ℝ ℂ)).derivative.eval (I * (ω : ℂ)))) ω := by
  have hp := (P.map (algebraMap ℝ ℂ)).hasDerivAt (I * (ω : ℂ))
  simpa only [Function.comp_def, smul_eq_mul] using hp.scomp ω (hasDerivAt_I_mul_ofReal ω)

lemma hasDerivAt_freqResp_sub_taylorPartialSum {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (N : ℕ) :
    ∃ D : ℝ → ℂ, ContinuousAt D 0 ∧
      ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ freqResp A B t -
            ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ)))
          ((ω : ℂ) ^ N * D ω) ω := by
  set Qc : ℂ[X] := (remainderPoly A B N).map (algebraMap ℝ ℂ)
  set Bc : ℂ[X] := B.map (algebraMap ℝ ℂ)
  set fQ : ℝ → ℂ := fun t ↦ Qc.eval (I * (t : ℂ))
  set fB : ℝ → ℂ := fun t ↦ Bc.eval (I * (t : ℂ))
  set fQ' : ℝ → ℂ := fun t ↦ I * Qc.derivative.eval (I * (t : ℂ))
  set fB' : ℝ → ℂ := fun t ↦ I * Bc.derivative.eval (I * (t : ℂ))
  set R : ℝ → ℂ := fun t ↦ fQ t / fB t
  set R' : ℝ → ℂ := fun t ↦ (fQ' t * fB t - fQ t * fB' t) / fB t ^ 2
  set D : ℝ → ℂ := fun t ↦ I ^ (N + 1) * (((N + 1 : ℂ) * R t) + (t : ℂ) * R' t)
  have hB0 : fB 0 ≠ 0 := by
    simpa [fB, Bc, Polynomial.eval_map, Polynomial.eval₂_at_zero] using hB
  have hfB_cont : Continuous fB :=
    Bc.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  have hfQ_cont : Continuous fQ :=
    Qc.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  have hfB'_cont : Continuous fB' :=
    continuous_const.mul (Bc.derivative.continuous.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hfQ'_cont : Continuous fQ' :=
    continuous_const.mul (Qc.derivative.continuous.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hR_cont : ContinuousAt R 0 := hfQ_cont.continuousAt.div hfB_cont.continuousAt hB0
  have hR'_cont : ContinuousAt R' 0 :=
    ((hfQ'_cont.mul hfB_cont).sub (hfQ_cont.mul hfB'_cont)).continuousAt.div
      (hfB_cont.pow 2).continuousAt (pow_ne_zero 2 hB0)
  have hD_cont : ContinuousAt D 0 :=
    continuousAt_const.mul ((continuousAt_const.mul hR_cont).add
      (Complex.continuous_ofReal.continuousAt.mul hR'_cont))
  refine ⟨D, hD_cont, ?_⟩
  have hB_ne : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), fB ω ≠ 0 := hfB_cont.continuousAt.eventually_ne hB0
  obtain ⟨δ, hδ0, hδ_raw⟩ := Metric.eventually_nhds_iff.mp hB_ne
  have hδ : ∀ ω : ℝ, |ω| < δ → fB ω ≠ 0 := fun ω hω ↦ hδ_raw (by simpa [Real.dist_eq] using hω)
  have h_ball : ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), |ω| < δ := by
    rw [Metric.eventually_nhds_iff]
    exact ⟨δ, hδ0, fun {ω} hω ↦ by simpa [Real.dist_eq] using hω⟩
  filter_upwards [h_ball] with ω hω
  have hω_ne : fB ω ≠ 0 := hδ ω hω
  have hQ_der : HasDerivAt fQ (fQ' ω) ω := hasDerivAt_poly_I_mul (remainderPoly A B N) ω
  have hB_der : HasDerivAt fB (fB' ω) ω := hasDerivAt_poly_I_mul B ω
  have hR_der : HasDerivAt R (R' ω) ω := hQ_der.div hB_der hω_ne
  have hpow_der : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (N + 1))
      (((N + 1 : ℕ) : ℂ) * (ω : ℂ) ^ N) ω := by
    have hp := (hasDerivAt_pow (N + 1) (ω : ℂ)).scomp ω Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [Function.comp_def, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_one,
      one_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hp
  have hprod_der : HasDerivAt (fun t : ℝ ↦ I ^ (N + 1) * ((t : ℂ) ^ (N + 1) * R t))
      ((ω : ℂ) ^ N * D ω) ω := by
    have hconst := (hpow_der.mul hR_der).const_mul (I ^ (N + 1))
    convert hconst using 1
    dsimp [D]
    push_cast
    ring
  refine hprod_der.congr_of_eventuallyEq ?_
  have h_mem : ∀ᶠ t : ℝ in 𝓝 ω, |t| < δ := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ - |ω|, sub_pos.mpr hω, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht
    have habs : |t| ≤ |t - ω| + |ω| := by
      calc |t| = |(t - ω) + ω| := by ring_nf
        _ ≤ |t - ω| + |ω| := abs_add_le _ _
    linarith
  filter_upwards [h_mem] with t ht
  have ht_ne : fB t ≠ 0 := hδ t ht
  rw [freqResp_def, evalComplex_sub_taylorPartialSum hB N ht_ne, mul_pow, mul_div_assoc, mul_assoc]

lemma deriv_freqResp_sub_taylorPartialSum_isBigO {A B : ℝ[X]}
    (hB : B.coeff 0 ≠ 0) (N : ℕ) :
    (fun ω : ℝ ↦ deriv (freqResp A B) ω -
        deriv (fun t : ℝ ↦ ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval
          (I * (t : ℂ))) ω)
      =O[𝓝 0] fun ω ↦ ω ^ N := by
  obtain ⟨D, hD_cont, hD_ev⟩ := hasDerivAt_freqResp_sub_taylorPartialSum (A := A) hB N
  have hD_bd : ∃ M : ℝ, ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), ‖D ω‖ ≤ M :=
    ⟨‖D 0‖ + 1, hD_cont.norm.eventually_le_const (lt_add_one ‖D 0‖)⟩
  rcases hD_bd with ⟨M, hM⟩
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [hD_ev, hM] with ω hder hbd
  have hp_der : DifferentiableAt ℝ
      (fun t : ℝ ↦ ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω :=
    (hasDerivAt_poly_I_mul (taylorPartialSum A B N) ω).differentiableAt
  have hf_der : DifferentiableAt ℝ (freqResp A B) ω := by
    have hsum := hder.differentiableAt.add hp_der
    convert hsum using 1
    ext t
    dsimp only [Pi.add_apply]
    ring
  have hsub_der : deriv (fun t : ℝ ↦ freqResp A B t -
      ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω =
      deriv (freqResp A B) ω - deriv (fun t : ℝ ↦
        ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ))) ω :=
    deriv_sub hf_der hp_der
  rw [← hsub_der, hder.deriv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (abs_nonneg ω) N)

lemma hasDerivAt_re_and_im {f : ℝ → ℂ} {f' : ℂ} {ω : ℝ} (hf : HasDerivAt f f' ω) :
    HasDerivAt (fun t ↦ (f t).re) f'.re ω ∧ HasDerivAt (fun t ↦ (f t).im) f'.im ω :=
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω hf).congr_deriv rfl,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω hf).congr_deriv rfl⟩

lemma differentiableAt_freqResp_eventually {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∀ᶠ ω : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (freqResp A B) ω := by
  obtain ⟨_, _, hD⟩ := hasDerivAt_freqResp_sub_taylorPartialSum (A := A) hB 0
  filter_upwards [hD] with ω hder
  have hp := (hasDerivAt_poly_I_mul (taylorPartialSum A B 0) ω).differentiableAt
  have hsum := hder.differentiableAt.add hp
  convert hsum using 1
  ext t
  dsimp only [Pi.add_apply]
  ring

end Papers.arxiv_2503_23805
