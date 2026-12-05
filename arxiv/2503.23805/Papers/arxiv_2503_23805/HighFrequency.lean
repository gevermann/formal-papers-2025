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

public import Mathlib.Algebra.Polynomial.Reverse
public import Papers.arxiv_2503_23805.LowFrequency

import Mathlib.Analysis.Complex.Norm
import TauCeti.Algebra.Polynomial.Reverse

/-!
# High-Frequency Phase, Modulus Monotonicity, and Entry Directions (`s ≈ ∞`)

Formalizes Section 4 of Tebaldi and Zanasi (2025),
*On the Analysis of Qualitative Nyquist Plots* (`arXiv:2503.23805v1`), covering:

- Dual polynomial transfer function $\tilde{G}(s) = \tilde{A}(s^{-1}) / \tilde{B}(s^{-1})$ with
  reversed coefficients $\tilde{a}_i = a_{m-i}$, $\tilde{b}_j = b_{n-j}$, exact relation
  $\bar{G}(s) = (K / s^r)\tilde{G}(s)$,
  and conjugation bridge $\tilde{G}(j\omega) = \overline{G_{\mathrm{dual}}(j\omega^{-1})}$.
- Dual Taylor series $\tilde{G}_k$, $\tilde{\Delta}_{\tau_k}$, $\tilde{\Delta}_{ij}$,
  $\tilde{\nabla}_k$, $\tilde{B}_h$, even/odd decomposition, and Theorem 3.
- Repaired Theorem 4: strict monotonicity/antitonicity and
  comparison against $|G_\infty|$ on $[M, \infty)$ under the reversed $\omega \mapsto \omega^{-1}$
  orientation, incorporating the $h$ vs. $2k$ competition from $(\tilde{\omega}
  \tilde{G}_{\mathrm{od}}(\tilde{\omega}))^2$.
- Lemmas 3–4 and Figure 4:
  perpendicular vs. parallel entry directions into $P_\infty$ and $\bar{P}_\infty$, unit secant
  limits, and the four high-frequency quadrant sign combinations.

## Formalization Notes

Theorem 4 carries over the $k = 0$ and dropped-odd-term issues of
Theorem 2 and reverses high-frequency monotonicity direction because $\tilde{\omega} = \omega^{-1}$
decreases as $\omega \to +\infty$ (so $\tilde{\Delta}_{\tau_h} > 0$ gives $M_\infty(\omega) >
|G_\infty|$ strictly decreasing toward $|G_\infty|$, matching Fig. 4). The text following Lemma 4
also cites Theorem 2 where Theorem 4 applies.
-/

@[expose] public section

open Complex Filter Polynomial Asymptotics
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Dual polynomials, reciprocal transfer function, and conjugation bridge -/

/-- Dual numerator polynomial $\tilde{A}(X) = X^m A(X^{-1}) = \sum_{i=0}^m a_{m-i} X^i$ from
`\label{Def_a_b_bar}`. -/
noncomputable def dualNumer (A : ℝ[X]) : ℝ[X] := A.reverse

theorem dualNumer_def (A : ℝ[X]) : dualNumer A = A.reverse := rfl

/-- Dual denominator polynomial $\tilde{B}(X) = X^n B(X^{-1}) = \sum_{j=0}^n b_{n-j} X^j$ from
`\label{Def_a_b_bar}`. -/
noncomputable def dualDenom (B : ℝ[X]) : ℝ[X] := B.reverse

theorem dualDenom_def (B : ℝ[X]) : dualDenom B = B.reverse := rfl

/-- Reciprocal transfer function $\tilde{G}(s) = \tilde{A}(s^{-1}) / \tilde{B}(s^{-1})$ from
`\label{G_di_p}` and `\label{G_di_p_dual_form}`. -/
noncomputable def dualEvalComplex (A B : ℝ[X]) (s : ℂ) : ℂ :=
  evalComplex (dualNumer A) (dualDenom B) s⁻¹

theorem dualEvalComplex_def (A B : ℝ[X]) (s : ℂ) :
    dualEvalComplex A B s = evalComplex (dualNumer A) (dualDenom B) s⁻¹ := rfl

/-- High-frequency dual response $\tilde{G}(j\omega)$ for $\omega \in \mathbb{R}$. -/
noncomputable def dualFreqResp (A B : ℝ[X]) (ω : ℝ) : ℂ :=
  dualEvalComplex A B (I * (ω : ℂ))

theorem dualFreqResp_def (A B : ℝ[X]) (ω : ℝ) :
    dualFreqResp A B ω = dualEvalComplex A B (I * (ω : ℂ)) := rfl

/-- $k$-th dual Taylor coefficient $\tilde{G}_k$ of $\tilde{G}$ in $\tilde{s} = s^{-1}$. -/
noncomputable def dualTaylorCoeff (A B : ℝ[X]) (k : ℕ) : ℝ :=
  taylorCoeff (dualNumer A) (dualDenom B) k

theorem dualTaylorCoeff_def (A B : ℝ[X]) (k : ℕ) :
    dualTaylorCoeff A B k = taylorCoeff (dualNumer A) (dualDenom B) k := rfl

/-- Dual parameter $\tilde{\Delta}_{\tau_k} = (-1)^{\lfloor k/2 \rfloor} \tilde{G}_k / \tilde{G}_0$
from `\label{Sec_Freq_Res_s_oo}`. -/
noncomputable def dualDeltaTau (A B : ℝ[X]) (k : ℕ) : ℝ :=
  deltaTau (dualNumer A) (dualDenom B) k

theorem dualDeltaTau_def (A B : ℝ[X]) (k : ℕ) :
    dualDeltaTau A B k = deltaTau (dualNumer A) (dualDenom B) k := rfl

/-- Dual determinant $\tilde{\Delta}_{ij} = a_{m-i} b_{n-j} - a_{m-j} b_{n-i}$ from
`\label{dual_Delta_ij_def}`. -/
noncomputable def dualDetCoeff (A B : ℝ[X]) (i j : ℕ) : ℝ :=
  detCoeff (dualNumer A) (dualDenom B) i j

theorem dualDetCoeff_def (A B : ℝ[X]) (i j : ℕ) :
    dualDetCoeff A B i j = detCoeff (dualNumer A) (dualDenom B) i j := rfl

/-- Dual alternating determinant sum $\tilde{\nabla}_k$. -/
noncomputable def dualNablaCoeff (A B : ℝ[X]) (k : ℕ) : ℝ :=
  nablaCoeff (dualNumer A) (dualDenom B) k

theorem dualNablaCoeff_def (A B : ℝ[X]) (k : ℕ) :
    dualNablaCoeff A B k = nablaCoeff (dualNumer A) (dualDenom B) k := rfl

/-- Dual denominator quadratic form $\tilde{B}_h$. -/
noncomputable def dualDenomQuadCoeff (B : ℝ[X]) (h : ℕ) : ℝ :=
  denomQuadCoeff (dualDenom B) h

theorem dualDenomQuadCoeff_def (B : ℝ[X]) (h : ℕ) :
    dualDenomQuadCoeff B h = denomQuadCoeff (dualDenom B) h := rfl

/-- High-frequency relative phase $\varphi_\infty(\omega) = \arg(\tilde{G}(j\omega) / G_\infty)$
around the final phase. -/
noncomputable def relPhaseInf (A B : ℝ[X]) (ω : ℝ) : ℝ :=
  Complex.arg (dualFreqResp A B ω / (highFreqGain A B : ℂ))

theorem relPhaseInf_def (A B : ℝ[X]) (ω : ℝ) :
    relPhaseInf A B ω = Complex.arg (dualFreqResp A B ω / (highFreqGain A B : ℂ)) := rfl

lemma dualNumer_coeff_zero (A : ℝ[X]) : (dualNumer A).coeff 0 = A.leadingCoeff := by
  rw [dualNumer_def, Polynomial.coeff_zero_reverse]

lemma dualDenom_coeff_zero (B : ℝ[X]) : (dualDenom B).coeff 0 = B.leadingCoeff := by
  rw [dualDenom_def, Polynomial.coeff_zero_reverse]

lemma dualNumer_coeff_zero_ne_zero {A : ℝ[X]} (hA : A ≠ 0) : (dualNumer A).coeff 0 ≠ 0 := by
  rw [dualNumer_coeff_zero]
  exact Polynomial.leadingCoeff_ne_zero.mpr hA

lemma dualDenom_coeff_zero_ne_zero {B : ℝ[X]} (hB : B ≠ 0) : (dualDenom B).coeff 0 ≠ 0 := by
  rw [dualDenom_coeff_zero]
  exact Polynomial.leadingCoeff_ne_zero.mpr hB

@[simp]
lemma staticGain_dual (A B : ℝ[X]) :
    staticGain (dualNumer A) (dualDenom B) = highFreqGain A B := by
  rw [staticGain_def, highFreqGain_def, dualNumer_coeff_zero, dualDenom_coeff_zero]

lemma dualNumer_coeff_eq {A : ℝ[X]} {i : ℕ} (hi : i ≤ A.natDegree) :
    (dualNumer A).coeff i = A.coeff (A.natDegree - i) := by
  rw [dualNumer_def, Polynomial.coeff_reverse, Polynomial.revAt_le hi]

lemma dualDenom_coeff_eq {B : ℝ[X]} {j : ℕ} (hj : j ≤ B.natDegree) :
    (dualDenom B).coeff j = B.coeff (B.natDegree - j) := by
  rw [dualDenom_def, Polynomial.coeff_reverse, Polynomial.revAt_le hj]

/-- Explicit reversed-index determinant formula `\label{dual_Delta_ij_def}`:
$\tilde{\Delta}_{ij} = a_{m-i} b_{n-j} - a_{m-j} b_{n-i}$. -/
theorem dualDetCoeff_eq {A B : ℝ[X]} {i j : ℕ}
    (hiA : i ≤ A.natDegree) (hjA : j ≤ A.natDegree)
    (hiB : i ≤ B.natDegree) (hjB : j ≤ B.natDegree) :
    dualDetCoeff A B i j =
      A.coeff (A.natDegree - i) * B.coeff (B.natDegree - j) -
        A.coeff (A.natDegree - j) * B.coeff (B.natDegree - i) := by
  rw [dualDetCoeff_def, detCoeff_def, dualNumer_coeff_eq hiA, dualNumer_coeff_eq hjA,
    dualDenom_coeff_eq hiB, dualDenom_coeff_eq hjB]

/-- Characterization of `dualDetCoeff A B i j` as the $2 \times 2$ determinant of the dual
polynomial coefficients. -/
theorem dualDetCoeff_eq_matrix_det (A B : ℝ[X]) (i j : ℕ) :
    dualDetCoeff A B i j =
      Matrix.det (Matrix.of
        ![![(dualNumer A).coeff i, (dualNumer A).coeff j],
          ![(dualDenom B).coeff i, (dualDenom B).coeff j]]) := by
  rw [dualDetCoeff_def, detCoeff_eq_matrix_det]

@[simp]
lemma dualTaylorCoeff_zero (A B : ℝ[X]) : dualTaylorCoeff A B 0 = highFreqGain A B := by
  rw [dualTaylorCoeff_def, taylorCoeff_zero, staticGain_dual]

/-- Dual odd-index coefficient recursion (`\label{Sec_Freq_Res_s_oo}` / Property 2). -/
theorem dualTaylorCoeff_odd_eq {A B : ℝ[X]} (hB : B ≠ 0) {k : ℕ} (hk : Odd k) :
    dualTaylorCoeff A B k = (1 / B.leadingCoeff ^ 2) * (dualNablaCoeff A B k -
      ∑ h ∈ Finset.Icc 1 ((k - 1) / 2),
        (-1 : ℝ) ^ h * dualTaylorCoeff A B (k - 2 * h) * dualDenomQuadCoeff B h) := by
  rw [dualTaylorCoeff_def, dualNablaCoeff_def, ← dualDenom_coeff_zero B]
  simpa only [dualTaylorCoeff_def, dualDenomQuadCoeff_def] using
    taylorCoeff_odd_eq (A := dualNumer A) (dualDenom_coeff_zero_ne_zero hB) hk

/-- Dual all-index coefficient recursion for $k \ge 1$ (`\label{Sec_Freq_Res_s_oo}` /
Property 3). -/
theorem dualTaylorCoeff_rec {A B : ℝ[X]} (hB : B ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    dualTaylorCoeff A B k = (1 / B.leadingCoeff ^ 2) * (dualDetCoeff A B k 0 -
      B.leadingCoeff * ∑ j ∈ Finset.Icc 1 (k - 1),
        dualTaylorCoeff A B (k - j) * (dualDenom B).coeff j) := by
  rw [dualTaylorCoeff_def, dualDetCoeff_def, ← dualDenom_coeff_zero B]
  simpa only [dualTaylorCoeff_def] using
    taylorCoeff_rec (A := dualNumer A) (dualDenom_coeff_zero_ne_zero hB) hk

/-- Exact relation `\label{Gt_di_p}`: for $s \neq 0$,
$\bar{G}(s) = \frac{K}{s^r} \tilde{G}(s)$ where $r = h + n - m$. -/
theorem fullEvalComplex_eq_zpow_mul_dualEvalComplex {K : ℝ} {h : ℤ} {A B : ℝ[X]} {s : ℂ}
    (hs : s ≠ 0) :
    fullEvalComplex K h A B s =
      ((K : ℂ) / s ^ relDegree h A B) * dualEvalComplex A B s := by
  have hAe : (A.reverse.map (algebraMap ℝ ℂ)).eval s⁻¹ * s ^ A.natDegree =
      (A.map (algebraMap ℝ ℂ)).eval s := by
    simpa only [Polynomial.eval_map] using
      Polynomial.eval₂_inv_reverse_mul_pow A (algebraMap ℝ ℂ) hs
  have hBe : (B.reverse.map (algebraMap ℝ ℂ)).eval s⁻¹ * s ^ B.natDegree =
      (B.map (algebraMap ℝ ℂ)).eval s := by
    simpa only [Polynomial.eval_map] using
      Polynomial.eval₂_inv_reverse_mul_pow B (algebraMap ℝ ℂ) hs
  rw [fullEvalComplex_def, evalComplex_def, dualEvalComplex_def, evalComplex_def,
    dualNumer_def, dualDenom_def, ← hAe, ← hBe, relDegree_def]
  set b : ℂ := (B.reverse.map (algebraMap ℝ ℂ)).eval s⁻¹
  by_cases hb : b = 0
  · simp [hb]
  · have hrpow : s ^ (h + (B.natDegree : ℤ) - (A.natDegree : ℤ)) =
        s ^ h * s ^ B.natDegree / s ^ A.natDegree := by
      rw [zpow_sub₀ hs, zpow_add₀ hs, zpow_natCast, zpow_natCast]
    rw [hrpow]
    field_simp [hs, hb]

/-- When $m = n$, $G(s) = \tilde{G}(s)$ for all $s \neq 0$. -/
theorem evalComplex_eq_dualEvalComplex_of_natDegree_eq {A B : ℝ[X]}
    (hdeg : A.natDegree = B.natDegree) {s : ℂ} (hs : s ≠ 0) :
    evalComplex A B s = dualEvalComplex A B s := by
  have h := fullEvalComplex_eq_zpow_mul_dualEvalComplex (K := 1) (h := 0) (A := A) (B := B) hs
  have hr : relDegree 0 A B = 0 := by
    rw [relDegree_def, hdeg]
    ring
  simpa [fullEvalComplex_def, hr] using h

/-- When $m = n$, $G(j\omega) = \tilde{G}(j\omega)$ for all $\omega \neq 0$. -/
theorem freqResp_eq_dualFreqResp_of_natDegree_eq {A B : ℝ[X]}
    (hdeg : A.natDegree = B.natDegree) {ω : ℝ} (hω : ω ≠ 0) :
    freqResp A B ω = dualFreqResp A B ω := by
  rw [freqResp_def, dualFreqResp_def]
  exact evalComplex_eq_dualEvalComplex_of_natDegree_eq hdeg
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))

/-- Conjugation bridge: for every $\omega \in \mathbb{R}$,
$\tilde{G}(j\omega) = \overline{G_{\mathrm{dual}}(j\omega^{-1})}$. -/
theorem dualFreqResp_eq_star_freqResp (A B : ℝ[X]) (ω : ℝ) :
    dualFreqResp A B ω = star (freqResp (dualNumer A) (dualDenom B) ω⁻¹) := by
  rw [dualFreqResp_def, dualEvalComplex_def, freqResp_def, ← evalComplex_star]
  congr 1
  apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq]

/-- Exact high-frequency ratio $\bar{G}(j\omega) / \bar{G}_\infty(j\omega) =
\tilde{G}(j\omega) / G_\infty$ for $\omega \neq 0$. -/
theorem fullFreqResp_div_finalApprox_eq {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : K ≠ 0)
    {ω : ℝ} (hω : ω ≠ 0) :
    fullFreqResp K h A B ω / finalApprox K h A B (I * (ω : ℂ)) =
      dualFreqResp A B ω / (highFreqGain A B : ℂ) := by
  have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hKz : ((K : ℂ) / (I * (ω : ℂ)) ^ relDegree h A B) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hK) (zpow_ne_zero _ hIω)
  rw [fullFreqResp_def, fullEvalComplex_eq_zpow_mul_dualEvalComplex hIω, ← dualFreqResp_def,
    finalApprox_def, mul_div_mul_left _ _ hKz]

/-- For $\omega \neq 0$, the phase deviation of $\bar{G}(j\omega)$ from $\bar{G}_\infty(j\omega)$
coincides with $\varphi_\infty(\omega)$. -/
theorem arg_fullFreqResp_div_finalApprox_eq {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : K ≠ 0)
    {ω : ℝ} (hω : ω ≠ 0) :
    Complex.arg (fullFreqResp K h A B ω / finalApprox K h A B (I * (ω : ℂ))) =
      relPhaseInf A B ω := by
  rw [fullFreqResp_div_finalApprox_eq hK hω, relPhaseInf_def]

/-- When $m = n$ and $G_\infty > 0$, $\arg(G(j\omega)) = \varphi_\infty(\omega)$ for
$\omega \neq 0$. -/
theorem arg_freqResp_eq_relPhaseInf_of_pos {A B : ℝ[X]} (hdeg : A.natDegree = B.natDegree)
    (hG : 0 < highFreqGain A B) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.arg (freqResp A B ω) = relPhaseInf A B ω := by
  rw [freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hω, relPhaseInf_def, div_eq_mul_inv,
    ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr hG)]

/-! ### High-frequency series `\label{Gjw_oo}` and Theorem 3 -/

private lemma tendsto_inv_atTop_nhdsGT_zero :
    Tendsto (fun ω : ℝ ↦ ω⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ inv_pos.mpr h⟩

/-- High-frequency even/odd decomposition `\label{Gjw_oo}`: for sufficiently large $|\omega|$,
$\tilde{G}(j\omega) = \tilde{G}_{\mathrm{ev}}(\omega^{-1}) - j \omega^{-1}
\tilde{G}_{\mathrm{od}}(\omega^{-1})$. -/
theorem dualFreqResp_eq_evenPart_sub_I_mul_oddPart {A B : ℝ[X]} (hB : B ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ ω : ℝ, M < |ω| →
      dualFreqResp A B ω =
        (evenPart (dualNumer A) (dualDenom B) ω⁻¹ : ℂ) -
          I * (ω⁻¹ : ℂ) * (oddPart (dualNumer A) (dualDenom B) ω⁻¹ : ℂ) := by
  obtain ⟨R, hR, hsplit⟩ :=
    freqResp_eq_evenPart_add_I_mul_oddPart (A := dualNumer A) (dualDenom_coeff_zero_ne_zero hB)
  refine ⟨R⁻¹, inv_pos.mpr hR, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < |ω| := lt_trans (inv_pos.mpr hR) hω
  have hinv_lt : |ω⁻¹| < R := by
    rw [abs_inv, ← inv_inv R]
    exact inv_strictAnti₀ (inv_pos.mpr hR) hω
  rcases hsplit ω⁻¹ hinv_lt with ⟨_, _, heq⟩
  rw [dualFreqResp_eq_star_freqResp, heq, Complex.star_def, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_inv]
  ring

private lemma arg_star_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg (star z) = -Complex.arg z := by
  have hz' : 0 < (star z).re := by
    rw [Complex.star_def, Complex.conj_re]
    exact hz
  rw [arg_eq_arctan_div_of_re_pos hz', arg_eq_arctan_div_of_re_pos hz, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_div, Real.arctan_neg]

private lemma relPhaseInf_eq_neg_relPhase0 {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∀ᶠ ω : ℝ in atTop, relPhaseInf A B ω = -relPhase0 (dualNumer A) (dualDenom B) ω⁻¹ := by
  have hre : Tendsto (fun ω : ℝ ↦
      (freqResp (dualNumer A) (dualDenom B) ω⁻¹ / (highFreqGain A B : ℂ)).re)
      atTop (𝓝 1) := by
    have h1 := ((Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_freqResp_div_staticGain_nhds_one (dualNumer_coeff_zero_ne_zero hA)
        (dualDenom_coeff_zero_ne_zero hB))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).comp tendsto_inv_atTop_nhdsGT_zero
    simpa [Function.comp_def] using h1
  filter_upwards [hre.eventually (lt_mem_nhds zero_lt_one)] with ω hpos
  have hdiv : star (freqResp (dualNumer A) (dualDenom B) ω⁻¹) / (highFreqGain A B : ℂ) =
      star (freqResp (dualNumer A) (dualDenom B) ω⁻¹ / (highFreqGain A B : ℂ)) := by
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
  rw [relPhaseInf_def, relPhase0_def, staticGain_dual, dualFreqResp_eq_star_freqResp, hdiv,
    arg_star_of_re_pos hpos]

/-- Dual Property 1: when $k$ is odd and $\tilde{G}_j = 0$ for all odd
$j < k$, $\varphi_\infty(\omega)\, \omega^k \to -\tilde{\Delta}_{\tau_k}$ as
$\omega \to +\infty$. -/
theorem tendsto_relPhaseInf_mul_pow_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {k : ℕ} (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → dualTaylorCoeff A B j = 0) :
    Tendsto (fun ω : ℝ ↦ relPhaseInf A B ω * ω ^ k) atTop (𝓝 (-dualDeltaTau A B k)) := by
  have hvan' : ∀ j : ℕ, Odd j → j < k → taylorCoeff (dualNumer A) (dualDenom B) j = 0 :=
    fun j hj hlt ↦ by simpa only [dualTaylorCoeff_def] using hvan j hj hlt
  have hlim := ((tendsto_relPhase0_div_pow_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hk_odd hvan').comp tendsto_inv_atTop_nhdsGT_zero).neg
  rw [← dualDeltaTau_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [relPhaseInf_eq_neg_relPhase0 hA hB, eventually_gt_atTop (0 : ℝ)]
    with ω hrel hω
  dsimp only [Function.comp_def]
  rw [hrel, inv_pow, div_inv_eq_mul, neg_mul]

/-- Dual asymptotic equivalence:
$\varphi_\infty(\omega) \sim -\tilde{\Delta}_{\tau_k} / \omega^k$ as $\omega \to +\infty$. -/
theorem isEquivalent_relPhaseInf_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {k : ℕ}
    (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → dualTaylorCoeff A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    relPhaseInf A B ~[atTop] fun ω ↦ -dualDeltaTau A B k / ω ^ k := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_relPhaseInf_mul_pow_atTop hA hB hk_odd hvan).div_const
    (-dualDeltaTau A B k)
  rw [div_self (neg_ne_zero.mpr hk_ne)] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ω (hω : 0 < ω) ↦ ?_)
  dsimp only [Pi.div_apply]
  field_simp [pow_ne_zero k hω.ne', neg_ne_zero.mpr hk_ne]

/-- When $m = n$ and $G_\infty > 0$, $\arg(G(j\omega)) \sim -\tilde{\Delta}_{\tau_k} / \omega^k$
as $\omega \to +\infty$. -/
theorem isEquivalent_arg_freqResp_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) (hG : 0 < highFreqGain A B) {k : ℕ}
    (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → dualTaylorCoeff A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    (fun ω : ℝ ↦ Complex.arg (freqResp A B ω)) ~[atTop] fun ω ↦ -dualDeltaTau A B k / ω ^ k := by
  refine (isEquivalent_relPhaseInf_atTop hA hB hk_odd hvan hk_ne).congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω (hω : 0 < ω)
  exact (arg_freqResp_eq_relPhaseInf_of_pos hdeg hG hω.ne').symm

/-- Theorem 3: at the first non-zero odd
index $k$, eventually as $\omega \to +\infty$,
$\mathrm{sign}(\varphi_\infty(\omega)) = \mathrm{sign}(-\tilde{\Delta}_{\tau_k})$. -/
theorem sign_relPhaseInf_eventually_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {k : ℕ}
    (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in atTop, Real.sign (relPhaseInf A B ω) = Real.sign (-dualDeltaTau A B k) := by
  have hvan' : ∀ j : ℕ, Odd j → j < k → deltaTau (dualNumer A) (dualDenom B) j = 0 :=
    fun j hj hlt ↦ by simpa only [dualDeltaTau_def] using hvan j hj hlt
  have hsign := tendsto_inv_atTop_nhdsGT_zero.eventually
    (sign_relPhase0_eventually_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hk_odd hvan' hk_ne)
  filter_upwards [hsign, relPhaseInf_eq_neg_relPhase0 hA hB] with ω hs hrel
  rw [hrel, Real.sign_neg, hs, Real.sign_neg, ← dualDeltaTau_def]

/-- Extension of Theorem 3 to the full transfer function `\label{eq:TransferFunction}`: for all
$K \neq 0$ and $h_0 \in \mathbb{Z}$, the high-frequency phase deviation of $\bar{G}(j\omega)$
relative to $\bar{G}_\infty(j\omega)$ has sign $\mathrm{sign}(-\tilde{\Delta}_{\tau_k})$. -/
theorem sign_arg_fullFreqResp_div_finalApprox_atTop {K : ℝ} {h₀ : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) {k : ℕ} (hk_odd : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in atTop,
      Real.sign (Complex.arg (fullFreqResp K h₀ A B ω / finalApprox K h₀ A B (I * (ω : ℂ)))) =
        Real.sign (-dualDeltaTau A B k) := by
  filter_upwards [sign_relPhaseInf_eventually_atTop hA hB hk_odd hvan hk_ne,
    eventually_gt_atTop (0 : ℝ)] with ω hsign (hω : 0 < ω)
  rwa [arg_fullFreqResp_div_finalApprox_eq hK hω.ne']

/-- Second formula `\label{New_Delta_tau_oo}` of Theorem 3 expressed directly in terms of
vanishing odd $\tilde{\Delta}_{\tau_j}$ for $j < k$:
$\tilde{\Delta}_{\tau_k} = (-1)^{\lfloor k/2 \rfloor} \frac{\tilde{\nabla}_k}{a_m b_n}$. -/
theorem dualDeltaTau_odd_of_vanishing_dualDeltaTau {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {k : ℕ} (hk_odd : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0) :
    dualDeltaTau A B k =
      (-1 : ℝ) ^ (k / 2) * (dualNablaCoeff A B k / (A.leadingCoeff * B.leadingCoeff)) := by
  have h := deltaTau_odd_of_vanishing_deltaTau (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hk_odd fun j hj hlt ↦ by
      simpa only [dualDeltaTau_def] using hvan j hj hlt
  have hdiv : k / 2 = (k - 1) / 2 := by
    rcases hk_odd with ⟨m, rfl⟩
    omega
  rw [hdiv, dualDeltaTau_def, h, dualNablaCoeff_def, dualNumer_coeff_zero, dualDenom_coeff_zero]

/-! ### Repaired Theorem 4: modulus monotonicity and comparisons -/

private lemma strictAntiOn_comp_inv_of_strictMonoOn_Icc {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmono : StrictMonoOn f (Set.Icc 0 δ)) :
    StrictAntiOn (fun ω : ℝ ↦ f ω⁻¹) (Set.Ici δ⁻¹) := by
  intro x hx y hy hxy
  have hM : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hx_pos : 0 < x := lt_of_lt_of_le hM (Set.mem_Ici.mp hx)
  have hy_pos : 0 < y := lt_trans hx_pos hxy
  have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx_pos hxy
  have hx_le : x⁻¹ ≤ δ := by
    have := inv_anti₀ hM (Set.mem_Ici.mp hx)
    rwa [inv_inv] at this
  have hy_mem : y⁻¹ ∈ Set.Icc (0 : ℝ) δ := ⟨(inv_pos.mpr hy_pos).le, hinv_lt.le.trans hx_le⟩
  have hx_mem : x⁻¹ ∈ Set.Icc (0 : ℝ) δ := ⟨(inv_pos.mpr hx_pos).le, hx_le⟩
  exact hmono hy_mem hx_mem hinv_lt

private lemma strictMonoOn_comp_inv_of_strictAntiOn_Icc {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hanti : StrictAntiOn f (Set.Icc 0 δ)) :
    StrictMonoOn (fun ω : ℝ ↦ f ω⁻¹) (Set.Ici δ⁻¹) := by
  intro x hx y hy hxy
  have hM : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hx_pos : 0 < x := lt_of_lt_of_le hM (Set.mem_Ici.mp hx)
  have hy_pos : 0 < y := lt_trans hx_pos hxy
  have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx_pos hxy
  have hx_le : x⁻¹ ≤ δ := by
    have := inv_anti₀ hM (Set.mem_Ici.mp hx)
    rwa [inv_inv] at this
  have hy_mem : y⁻¹ ∈ Set.Icc (0 : ℝ) δ := ⟨(inv_pos.mpr hy_pos).le, hinv_lt.le.trans hx_le⟩
  have hx_mem : x⁻¹ ∈ Set.Icc (0 : ℝ) δ := ⟨(inv_pos.mpr hx_pos).le, hx_le⟩
  exact hanti hy_mem hx_mem hinv_lt

private lemma norm_dualFreqResp_eq_norm_freqResp (A B : ℝ[X]) (ω : ℝ) :
    ‖dualFreqResp A B ω‖ = ‖freqResp (dualNumer A) (dualDenom B) ω⁻¹‖ := by
  rw [dualFreqResp_eq_star_freqResp, norm_star]

private lemma strictAntiOn_norm_dualFreqResp_of_mono {A B : ℝ[X]}
    (hex : ∃ δ : ℝ, 0 < δ ∧
      StrictMonoOn (fun ω ↦ ‖freqResp (dualNumer A) (dualDenom B) ω‖) (Set.Icc 0 δ)) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) := by
  obtain ⟨δ, hδ, hmono⟩ := hex
  refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
  simpa only [norm_dualFreqResp_eq_norm_freqResp] using
    strictAntiOn_comp_inv_of_strictMonoOn_Icc hδ hmono

private lemma strictMonoOn_norm_dualFreqResp_of_anti {A B : ℝ[X]}
    (hex : ∃ δ : ℝ, 0 < δ ∧
      StrictAntiOn (fun ω ↦ ‖freqResp (dualNumer A) (dualDenom B) ω‖) (Set.Icc 0 δ)) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) := by
  obtain ⟨δ, hδ, hanti⟩ := hex
  refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
  simpa only [norm_dualFreqResp_eq_norm_freqResp] using
    strictMonoOn_comp_inv_of_strictAntiOn_Icc hδ hanti

private lemma tendsto_norm_dualFreqResp_atTop {A B : ℝ[X]} (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖dualFreqResp A B ω‖) atTop (𝓝 |highFreqGain A B|) := by
  have h1 : Tendsto (fun ω : ℝ ↦ ‖freqResp (dualNumer A) (dualDenom B) ω‖) (𝓝[>] 0)
      (𝓝 |highFreqGain A B|) := by
    have hI : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (I * ((0 : ℝ) : ℂ))) :=
        (tendsto_const_nhds (x := I)).mul (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hG := (tendsto_evalComplex_nhds_staticGain (A := dualNumer A)
      (dualDenom_coeff_zero_ne_zero hB)).comp hI
    simpa [freqResp_def, Function.comp_def, Complex.norm_real, Real.norm_eq_abs,
      staticGain_dual] using hG.norm
  refine (h1.comp tendsto_inv_atTop_nhdsGT_zero).congr' (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  exact (norm_dualFreqResp_eq_norm_freqResp A B ω).symm

private lemma eventually_lt_of_strictAntiOn_tendsto {f : ℝ → ℝ} {M L : ℝ}
    (hanti : StrictAntiOn f (Set.Ici M)) (hlim : Tendsto f atTop (𝓝 L)) :
    ∀ᶠ ω : ℝ in atTop, L < f ω := by
  refine (eventually_ge_atTop M).mono fun x (hx : M ≤ x) ↦ ?_
  have hle : ∀ᶠ z : ℝ in atTop, f (x + 1) ≥ f z :=
    (eventually_ge_atTop (x + 1)).mono fun z hz ↦
      hanti.antitoneOn (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) hz
  have hL : L ≤ f (x + 1) := le_of_tendsto hlim hle
  have hfx : f (x + 1) < f x := hanti hx (by dsimp [Set.Ici]; linarith) (lt_add_one x)
  exact lt_of_le_of_lt hL hfx

private lemma eventually_gt_of_strictMonoOn_tendsto {f : ℝ → ℝ} {M L : ℝ}
    (hmono : StrictMonoOn f (Set.Ici M)) (hlim : Tendsto f atTop (𝓝 L)) :
    ∀ᶠ ω : ℝ in atTop, f ω < L := by
  refine (eventually_ge_atTop M).mono fun x (hx : M ≤ x) ↦ ?_
  have hge : ∀ᶠ z : ℝ in atTop, f (x + 1) ≤ f z :=
    (eventually_ge_atTop (x + 1)).mono fun z hz ↦
      hmono.monotoneOn (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) hz
  have hL : f (x + 1) ≤ L := ge_of_tendsto hlim hge
  have hfx : f x < f (x + 1) := hmono hx (by dsimp [Set.Ici]; linarith) (lt_add_one x)
  exact lt_of_lt_of_le hfx hL

/-- Asymptotic equivalence of the high-frequency real-part modulus deviation
$|\tilde{G}_{\mathrm{ev}}(\omega^{-1})| - |G_\infty| \sim
|G_\infty|\,\tilde{\Delta}_{\tau_h} / \omega^h$ as $\omega \to +\infty$. -/
theorem isEquivalent_abs_dualEvenPart_sub_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hh_ne : dualDeltaTau A B h ≠ 0) :
    (fun ω : ℝ ↦ |evenPart (dualNumer A) (dualDenom B) ω⁻¹| - |highFreqGain A B|) ~[atTop]
      fun ω ↦ |highFreqGain A B| * dualDeltaTau A B h / ω ^ h := by
  have heq := (isEquivalent_abs_evenPart_sub_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2
    (fun j hj h2 hlt ↦ by simpa only [dualDeltaTau_def] using hvan j hj h2 hlt)
    hh_ne).comp_tendsto tendsto_inv_atTop_nhdsGT_zero
  simpa only [Function.comp_def, staticGain_dual, ← dualDeltaTau_def, inv_pow,
    div_inv_eq_mul, ← div_eq_mul_inv] using heq

/-- Repaired Theorem 4 for $|\tilde{G}_{\mathrm{ev}}(\omega^{-1})|$:
if $\tilde{\Delta}_{\tau_h} > 0$, then $|\tilde{G}_{\mathrm{ev}}(\omega^{-1})|$ is strictly
decreasing toward $|G_\infty|$ on $[M, \infty)$. -/
theorem strictAntiOn_abs_dualEvenPart_of_pos {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hh_pos : 0 < dualDeltaTau A B h) :
    ∃ M : ℝ, 0 < M ∧
      StrictAntiOn (fun ω ↦ |evenPart (dualNumer A) (dualDenom B) ω⁻¹|) (Set.Ici M) := by
  obtain ⟨δ, hδ, hmono⟩ := strictMonoOn_abs_evenPart_of_pos (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2
    (fun j hj h2 hlt ↦ by simpa only [dualDeltaTau_def] using hvan j hj h2 hlt) hh_pos
  exact ⟨δ⁻¹, inv_pos.mpr hδ, strictAntiOn_comp_inv_of_strictMonoOn_Icc hδ hmono⟩

/-- Repaired Theorem 4 for $|\tilde{G}_{\mathrm{ev}}(\omega^{-1})|$:
if $\tilde{\Delta}_{\tau_h} < 0$, then $|\tilde{G}_{\mathrm{ev}}(\omega^{-1})|$ is strictly
increasing toward $|G_\infty|$ on $[M, \infty)$. -/
theorem strictMonoOn_abs_dualEvenPart_of_neg {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hh_neg : dualDeltaTau A B h < 0) :
    ∃ M : ℝ, 0 < M ∧
      StrictMonoOn (fun ω ↦ |evenPart (dualNumer A) (dualDenom B) ω⁻¹|) (Set.Ici M) := by
  obtain ⟨δ, hδ, hanti⟩ := strictAntiOn_abs_evenPart_of_neg (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2
    (fun j hj h2 hlt ↦ by simpa only [dualDeltaTau_def] using hvan j hj h2 hlt) hh_neg
  exact ⟨δ⁻¹, inv_pos.mpr hδ, strictMonoOn_comp_inv_of_strictAntiOn_Icc hδ hanti⟩

/-- Repaired Theorem 4, regime $h < 2k$: when
$\tilde{\Delta}_{\tau_h} > 0$, $|\tilde{G}(j\omega)|$ is strictly decreasing toward $|G_\infty|$
on $[M, \infty)$. -/
theorem strictAntiOn_norm_dualFreqResp_of_lt_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_pos : 0 < dualDeltaTau A B h) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_dualFreqResp_of_mono <|
    strictMonoOn_norm_freqResp_of_lt_two_mul (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hh_pos

/-- Repaired Theorem 4, regime $h < 2k$: when
$\tilde{\Delta}_{\tau_h} < 0$, $|\tilde{G}(j\omega)|$ is strictly increasing toward $|G_\infty|$
on $[M, \infty)$. -/
theorem strictMonoOn_norm_dualFreqResp_of_lt_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_neg : dualDeltaTau A B h < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_dualFreqResp_of_anti <|
    strictAntiOn_norm_freqResp_of_lt_two_mul (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hh_neg

/-- Repaired Theorem 4, comparison with $|G_\infty|$ when $h < 2k$
and $\tilde{\Delta}_{\tau_h} > 0$: eventually $|G_\infty| < |\tilde{G}(j\omega)|$. -/
theorem eventually_highFreqGain_lt_norm_dualFreqResp_of_lt_two_mul {A B : ℝ[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k)
    (hlt : h < 2 * k) (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_pos : 0 < dualDeltaTau A B h) :
    ∀ᶠ ω : ℝ in atTop, |highFreqGain A B| < ‖dualFreqResp A B ω‖ := by
  obtain ⟨_, _, hanti⟩ := strictAntiOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd
    hlt hvan_even hvan_odd hh_pos
  exact eventually_lt_of_strictAntiOn_tendsto hanti (tendsto_norm_dualFreqResp_atTop hB)

/-- Repaired Theorem 4, comparison with $|G_\infty|$ when $h < 2k$
and $\tilde{\Delta}_{\tau_h} < 0$: eventually $|\tilde{G}(j\omega)| < |G_\infty|$. -/
theorem eventually_norm_dualFreqResp_lt_highFreqGain_of_lt_two_mul {A B : ℝ[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k)
    (hlt : h < 2 * k) (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_neg : dualDeltaTau A B h < 0) :
    ∀ᶠ ω : ℝ in atTop, ‖dualFreqResp A B ω‖ < |highFreqGain A B| := by
  obtain ⟨_, _, hmono⟩ := strictMonoOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd
    hlt hvan_even hvan_odd hh_neg
  exact eventually_gt_of_strictMonoOn_tendsto hmono (tendsto_norm_dualFreqResp_atTop hB)

/-- Repaired Theorem 4, boundary regime $h = 2k$: when
$2\tilde{\Delta}_{\tau_h} + \tilde{\Delta}_{\tau_k}^2 > 0$, $|\tilde{G}(j\omega)|$ is strictly
decreasing toward $|G_\infty|$ on $[M, \infty)$. -/
theorem strictAntiOn_norm_dualFreqResp_of_eq_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hpos : 0 < 2 * dualDeltaTau A B h + dualDeltaTau A B k ^ 2) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_dualFreqResp_of_mono <|
    strictMonoOn_norm_freqResp_of_eq_two_mul (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd heq
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hpos

/-- Repaired Theorem 4, boundary regime $h = 2k$: when
$2\tilde{\Delta}_{\tau_h} + \tilde{\Delta}_{\tau_k}^2 < 0$, $|\tilde{G}(j\omega)|$ is strictly
increasing toward $|G_\infty|$ on $[M, \infty)$. -/
theorem strictMonoOn_norm_dualFreqResp_of_eq_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hneg : 2 * dualDeltaTau A B h + dualDeltaTau A B k ^ 2 < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_dualFreqResp_of_anti <|
    strictAntiOn_norm_freqResp_of_eq_two_mul (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd heq
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hneg

/-- Repaired Theorem 4, odd-dominated regime $2k < h$: whenever
$\tilde{\Delta}_{\tau_k} \neq 0$ and $2k < h$, $|\tilde{G}(j\omega)|$ is strictly decreasing toward
$|G_\infty|$ on $[M, \infty)$ regardless of the sign of $\tilde{\Delta}_{\tau_h}$. -/
theorem strictAntiOn_norm_dualFreqResp_of_two_mul_lt {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : 2 * k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_dualFreqResp_of_mono <|
    strictMonoOn_norm_freqResp_of_two_mul_lt (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hk_ne

/-- Repaired Theorem 4, all-odd-vanishing case ($\tilde{\Delta}_{\tau_h}
> 0$): $|\tilde{G}(j\omega)|$ is strictly decreasing on $[M, \infty)$. -/
theorem strictAntiOn_norm_dualFreqResp_of_odd_vanish {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → dualDeltaTau A B j = 0) (hh_pos : 0 < dualDeltaTau A B h) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_dualFreqResp_of_mono <|
    strictMonoOn_norm_freqResp_of_odd_vanish (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj) hh_pos

/-- Repaired Theorem 4, all-odd-vanishing case ($\tilde{\Delta}_{\tau_h}
< 0$): $|\tilde{G}(j\omega)|$ is strictly increasing on $[M, \infty)$. -/
theorem strictMonoOn_norm_dualFreqResp_of_odd_vanish {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → dualDeltaTau A B j = 0) (hh_neg : dualDeltaTau A B h < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_dualFreqResp_of_anti <|
    strictAntiOn_norm_freqResp_of_odd_vanish (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2
      (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
      (fun j hj ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj) hh_neg

/-- Repaired Theorem 4, Lemma 4 regime $h < k$: since $h < k \implies
h < 2k$, $|\tilde{G}(j\omega)|$ is strictly decreasing when $\tilde{\Delta}_{\tau_h} > 0$. -/
theorem strictAntiOn_norm_dualFreqResp_of_lt_odd {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_pos : 0 < dualDeltaTau A B h) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd (by omega) hvan_even
    hvan_odd hh_pos

/-- Repaired Theorem 4, Lemma 4 regime $h < k$: since $h < k \implies
h < 2k$, $|\tilde{G}(j\omega)|$ is strictly increasing when $\tilde{\Delta}_{\tau_h} < 0$. -/
theorem strictMonoOn_norm_dualFreqResp_of_lt_odd {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_neg : dualDeltaTau A B h < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd (by omega) hvan_even
    hvan_odd hh_neg

private lemma strictAntiOn_norm_freqResp_atTop_of_dual {A B : ℝ[X]}
    (hdeg : A.natDegree = B.natDegree)
    (hex : ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M)) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) := by
  obtain ⟨M, hM, hanti⟩ := hex
  refine ⟨M, hM, fun x hx y hy hxy ↦ ?_⟩
  have hx0 : x ≠ 0 := (lt_of_lt_of_le hM (Set.mem_Ici.mp hx)).ne'
  have hy0 : y ≠ 0 := (lt_of_lt_of_le hM (Set.mem_Ici.mp hy)).ne'
  dsimp only
  rw [freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hx0,
    freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hy0]
  exact hanti hx hy hxy

private lemma strictMonoOn_norm_freqResp_atTop_of_dual {A B : ℝ[X]}
    (hdeg : A.natDegree = B.natDegree)
    (hex : ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖dualFreqResp A B ω‖) (Set.Ici M)) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) := by
  obtain ⟨M, hM, hmono⟩ := hex
  refine ⟨M, hM, fun x hx y hy hxy ↦ ?_⟩
  have hx0 : x ≠ 0 := (lt_of_lt_of_le hM (Set.mem_Ici.mp hx)).ne'
  have hy0 : y ≠ 0 := (lt_of_lt_of_le hM (Set.mem_Ici.mp hy)).ne'
  dsimp only
  rw [freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hx0,
    freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hy0]
  exact hmono hx hy hxy

/-- When $m = n$, $h < 2k$, and $\tilde{\Delta}_{\tau_h} > 0$, $|G(j\omega)|$ is strictly
decreasing on $[M, \infty)$. -/
theorem strictAntiOn_norm_freqResp_atTop_of_lt_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_pos : 0 < dualDeltaTau A B h) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_freqResp_atTop_of_dual hdeg <|
    strictAntiOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd
      hh_pos

/-- When $m = n$, $h < 2k$, and $\tilde{\Delta}_{\tau_h} < 0$, $|G(j\omega)|$ is strictly
increasing on $[M, \infty)$. -/
theorem strictMonoOn_norm_freqResp_atTop_of_lt_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hk_odd : Odd k) (hlt : h < 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_neg : dualDeltaTau A B h < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_freqResp_atTop_of_dual hdeg <|
    strictMonoOn_norm_dualFreqResp_of_lt_two_mul hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd
      hh_neg

/-- When $m = n$, $h = 2k$, and $2\tilde{\Delta}_{\tau_h} + \tilde{\Delta}_{\tau_k}^2 > 0$,
$|G(j\omega)|$ is strictly decreasing on $[M, \infty)$. -/
theorem strictAntiOn_norm_freqResp_atTop_of_eq_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hpos : 0 < 2 * dualDeltaTau A B h + dualDeltaTau A B k ^ 2) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_freqResp_atTop_of_dual hdeg <|
    strictAntiOn_norm_dualFreqResp_of_eq_two_mul hA hB hh_even hh2 hk_odd heq hvan_even hvan_odd
      hpos

/-- When $m = n$, $h = 2k$, and $2\tilde{\Delta}_{\tau_h} + \tilde{\Delta}_{\tau_k}^2 < 0$,
$|G(j\omega)|$ is strictly increasing on $[M, \infty)$. -/
theorem strictMonoOn_norm_freqResp_atTop_of_eq_two_mul {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hk_odd : Odd k) (heq : h = 2 * k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hneg : 2 * dualDeltaTau A B h + dualDeltaTau A B k ^ 2 < 0) :
    ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
  strictMonoOn_norm_freqResp_atTop_of_dual hdeg <|
    strictMonoOn_norm_dualFreqResp_of_eq_two_mul hA hB hh_even hh2 hk_odd heq hvan_even hvan_odd
      hneg

/-- When $m = n$, $2k < h$, and $\tilde{\Delta}_{\tau_k} \neq 0$, $|G(j\omega)|$ is strictly
decreasing on $[M, \infty)$. -/
theorem strictAntiOn_norm_freqResp_atTop_of_two_mul_lt {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree) {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h)
    (hk_odd : Odd k) (hlt : 2 * k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
  strictAntiOn_norm_freqResp_atTop_of_dual hdeg <|
    strictAntiOn_norm_dualFreqResp_of_two_mul_lt hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd
      hk_ne

/-! ### Section 4.1: Entering $P_\infty$ (`\label{Th3_Lm1}`, Fig. 4) -/

private lemma dual_ratio_eq_star (A B : ℝ[X]) (ω : ℝ) :
    dualFreqResp A B ω / (highFreqGain A B : ℂ) =
      star (freqResp (dualNumer A) (dualDenom B) ω⁻¹ /
        (staticGain (dualNumer A) (dualDenom B) : ℂ)) := by
  rw [dualFreqResp_eq_star_freqResp, staticGain_dual, Complex.star_def, map_div₀,
    Complex.conj_ofReal]

private lemma unit_secant_dual_eq_star (A B : ℝ[X]) (ω : ℝ) :
    (dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1) /
        (‖dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1‖ : ℂ) =
      star ((freqResp (dualNumer A) (dualDenom B) ω⁻¹ /
          (staticGain (dualNumer A) (dualDenom B) : ℂ) - 1) /
        (‖freqResp (dualNumer A) (dualDenom B) ω⁻¹ /
          (staticGain (dualNumer A) (dualDenom B) : ℂ) - 1‖ : ℂ)) := by
  rw [dual_ratio_eq_star]
  set z : ℂ := freqResp (dualNumer A) (dualDenom B) ω⁻¹ /
    (staticGain (dualNumer A) (dualDenom B) : ℂ)
  have hnorm : ‖star z - 1‖ = ‖z - 1‖ := by
    calc ‖star z - 1‖ = ‖star (z - 1)‖ := by rw [star_sub, star_one]
      _ = ‖z - 1‖ := norm_star _
  rw [hnorm]
  simp only [Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_ofReal]

private lemma unit_secant_fullFreqResp_inf_eq {K : ℝ} {h₀ : ℤ} (hK : K ≠ 0)
    {A B : ℝ[X]} (hr : relDegree h₀ A B = 0) (hG : highFreqGain A B ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    (Real.sign (K * highFreqGain A B) : ℂ) *
        ((dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1) /
          (‖dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1‖ : ℂ)) =
      (fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)) /
        (‖fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)‖ : ℂ) := by
  have hdiv := fullFreqResp_div_finalApprox_eq (K := K) (h := h₀) (A := A) (B := B) hK hω
  have hfin : finalApprox K h₀ A B (I * (ω : ℂ)) = ((K * highFreqGain A B : ℝ) : ℂ) := by
    simp [finalApprox_def, hr, Complex.ofReal_mul]
  have hfin_ne : finalApprox K h₀ A B (I * (ω : ℂ)) ≠ 0 := by
    rw [hfin]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hK hG)
  have hrew : fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ) =
      ((K * highFreqGain A B : ℝ) : ℂ) * (dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1) := by
    rw [← hdiv, ← hfin, mul_sub, mul_one, mul_div_cancel₀ _ hfin_ne]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, real_sign_eq_div_abs, Complex.ofReal_div,
    div_mul_div_comm, ← Complex.ofReal_mul]

/-- Lemma 3: when $k < h$, the slope ratio $\frac{\mathrm{Re}(\tilde{G}/
G_\infty) - 1}{\mathrm{Im}(\tilde{G}/G_\infty)}$ tends to $0$ as $\omega \to +\infty$ (entry
direction perpendicular to the real axis). -/
theorem tendsto_perpendicular_entry_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        ((dualFreqResp A B ω / (highFreqGain A B : ℂ)).re - 1) /
          (dualFreqResp A B ω / (highFreqGain A B : ℂ)).im) atTop (𝓝 0) := by
  have hbase := ((tendsto_perpendicular_exit_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
    (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
    (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hk_ne).comp
    tendsto_inv_atTop_nhdsGT_zero).neg
  rw [neg_zero] at hbase
  refine hbase.congr' (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  rw [dual_ratio_eq_star, Complex.star_def, Complex.conj_re, Complex.conj_im, div_neg]

/-- Lemma 3 (`\label{Th3_Lm1}`, normalized secant): when $k < h$, the unit secant vector
$(\tilde{G}(j\omega)/G_\infty - 1) / |\tilde{G}(j\omega)/G_\infty - 1|$ converges to
$-\mathrm{sign}(\tilde{\Delta}_{\tau_k})\, i$ as $\omega \to +\infty$. -/
theorem tendsto_unit_secant_perpendicular_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1) /
        (‖dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1‖ : ℂ))
      atTop (𝓝 (-(Real.sign (dualDeltaTau A B k) : ℂ) * I)) := by
  have hbase := (tendsto_unit_secant_perpendicular_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
    (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
    (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hk_ne).comp
    tendsto_inv_atTop_nhdsGT_zero
  have hconj := continuous_star.continuousAt.tendsto.comp hbase
  have hlim : star ((Real.sign (deltaTau (dualNumer A) (dualDenom B) k) : ℂ) * I) =
      -(Real.sign (dualDeltaTau A B k) : ℂ) * I := by
    rw [← dualDeltaTau_def, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hlim] at hconj
  refine hconj.congr' (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  exact (unit_secant_dual_eq_star A B ω).symm

/-- Extension of Lemma 3 to $\bar{G}(j\omega)$ when $r = 0$: the unit secant vector from
$\bar{P}_\infty = K G_\infty$ converges to $-\mathrm{sign}(K G_\infty \tilde{\Delta}_{\tau_k})\, i$
as $\omega \to +\infty$. -/
theorem tendsto_unit_secant_fullFreqResp_perpendicular_atTop {K : ℝ} {h₀ : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hr : relDegree h₀ A B = 0) (hA : A ≠ 0) (hB : B ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : k < h)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hk_ne : dualDeltaTau A B k ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)) /
          (‖fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)‖ : ℂ))
      atTop (𝓝 (-(Real.sign (K * highFreqGain A B * dualDeltaTau A B k) : ℂ) * I)) := by
  have hG : highFreqGain A B ≠ 0 := highFreqGain_ne_zero hA hB
  have hbase := tendsto_unit_secant_perpendicular_atTop hA hB hh_even hh2 hk_odd hlt hvan_even
    hvan_odd hk_ne
  have hmul := (tendsto_const_nhds (x := (Real.sign (K * highFreqGain A B) : ℂ))).mul hbase
  have hsign : (Real.sign (K * highFreqGain A B) : ℂ) *
      (-(Real.sign (dualDeltaTau A B k) : ℂ) * I) =
      -(Real.sign (K * highFreqGain A B * dualDeltaTau A B k) : ℂ) * I := by
    rw [neg_mul, mul_neg, ← mul_assoc, ← Complex.ofReal_mul, ← real_sign_mul, neg_mul]
  rw [hsign] at hmul
  exact hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ω (hω : 0 < ω) ↦
    unit_secant_fullFreqResp_inf_eq hK hr hG hω.ne')

/-- Lemma 4: when $h < k$, the slope ratio
$\frac{\mathrm{Im}(\tilde{G}/G_\infty)}{\mathrm{Re}(\tilde{G}/G_\infty) - 1}$ tends to $0$ as
$\omega \to +\infty$ (entry direction parallel to the real axis). -/
theorem tendsto_parallel_entry_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_ne : dualDeltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (dualFreqResp A B ω / (highFreqGain A B : ℂ)).im /
          ((dualFreqResp A B ω / (highFreqGain A B : ℂ)).re - 1)) atTop (𝓝 0) := by
  have hbase := ((tendsto_parallel_exit_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
    (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
    (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hh_ne).comp
    tendsto_inv_atTop_nhdsGT_zero).neg
  rw [neg_zero] at hbase
  refine hbase.congr' (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  rw [dual_ratio_eq_star, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_div]

/-- Lemma 4 (`\label{Th3_Lm2}`, normalized secant): when $h < k$, the unit secant vector
$(\tilde{G}(j\omega)/G_\infty - 1) / |\tilde{G}(j\omega)/G_\infty - 1|$ converges to
$\mathrm{sign}(\tilde{\Delta}_{\tau_h})$ (purely real) as $\omega \to +\infty$. -/
theorem tendsto_unit_secant_parallel_atTop {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    {h k : ℕ} (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_ne : dualDeltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1) /
        (‖dualFreqResp A B ω / (highFreqGain A B : ℂ) - 1‖ : ℂ))
      atTop (𝓝 (Real.sign (dualDeltaTau A B h) : ℂ)) := by
  have hbase := (tendsto_unit_secant_parallel_nhdsGT_zero (dualNumer_coeff_zero_ne_zero hA)
    (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd hlt
    (fun j hj h2 hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt')
    (fun j hj hlt' ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt') hh_ne).comp
    tendsto_inv_atTop_nhdsGT_zero
  have hconj := continuous_star.continuousAt.tendsto.comp hbase
  have hlim : star (Real.sign (deltaTau (dualNumer A) (dualDenom B) h) : ℂ) =
      (Real.sign (dualDeltaTau A B h) : ℂ) := by
    rw [← dualDeltaTau_def, Complex.star_def, Complex.conj_ofReal]
  rw [hlim] at hconj
  refine hconj.congr' (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  exact (unit_secant_dual_eq_star A B ω).symm

/-- Extension of Lemma 4 to $\bar{G}(j\omega)$ when $r = 0$: the unit secant vector from
$\bar{P}_\infty = K G_\infty$ converges to $\mathrm{sign}(K G_\infty \tilde{\Delta}_{\tau_h})$ as
$\omega \to +\infty$. -/
theorem tendsto_unit_secant_fullFreqResp_parallel_atTop {K : ℝ} {h₀ : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hr : relDegree h₀ A B = 0) (hA : A ≠ 0) (hB : B ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k) (hlt : h < k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_ne : dualDeltaTau A B h ≠ 0) :
    Tendsto (fun ω : ℝ ↦
        (fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)) /
          (‖fullFreqResp K h₀ A B ω - ((K * highFreqGain A B : ℝ) : ℂ)‖ : ℂ))
      atTop (𝓝 (Real.sign (K * highFreqGain A B * dualDeltaTau A B h) : ℂ)) := by
  have hG : highFreqGain A B ≠ 0 := highFreqGain_ne_zero hA hB
  have hbase := tendsto_unit_secant_parallel_atTop hA hB hh_even hh2 hk_odd hlt hvan_even hvan_odd
    hh_ne
  have hmul := (tendsto_const_nhds (x := (Real.sign (K * highFreqGain A B) : ℂ))).mul hbase
  have hsign : (Real.sign (K * highFreqGain A B) : ℂ) * (Real.sign (dualDeltaTau A B h) : ℂ) =
      (Real.sign (K * highFreqGain A B * dualDeltaTau A B h) : ℂ) := by
    rw [← Complex.ofReal_mul, ← real_sign_mul]
  rw [hsign] at hmul
  exact hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ω (hω : 0 < ω) ↦
    unit_secant_fullFreqResp_inf_eq hK hr hG hω.ne')

/-- Figure 4 high-frequency quadrant classification: as $\omega \to +\infty$,
the signs of $\mathrm{Re}(\tilde{G}(j\omega) / G_\infty) - 1$ and
$\mathrm{Im}(\tilde{G}(j\omega) / G_\infty)$ match
$(\mathrm{sign}(\tilde{\Delta}_{\tau_h}), \mathrm{sign}(-\tilde{\Delta}_{\tau_k}))$ across curves
1–4. -/
theorem highFreq_quadrant_signs {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {h k : ℕ}
    (hh_even : Even h) (hh2 : 2 ≤ h) (hk_odd : Odd k)
    (hvan_even : ∀ j : ℕ, Even j → 2 ≤ j → j < h → dualDeltaTau A B j = 0)
    (hvan_odd : ∀ j : ℕ, Odd j → j < k → dualDeltaTau A B j = 0)
    (hh_ne : dualDeltaTau A B h ≠ 0) (hk_ne : dualDeltaTau A B k ≠ 0) :
    ∀ᶠ ω : ℝ in atTop,
      Real.sign ((dualFreqResp A B ω / (highFreqGain A B : ℂ)).re - 1) =
          Real.sign (dualDeltaTau A B h) ∧
      Real.sign ((dualFreqResp A B ω / (highFreqGain A B : ℂ)).im) =
          Real.sign (-dualDeltaTau A B k) := by
  have hbase := tendsto_inv_atTop_nhdsGT_zero.eventually
    (lowFreq_quadrant_signs (dualNumer_coeff_zero_ne_zero hA)
      (dualDenom_coeff_zero_ne_zero hB) hh_even hh2 hk_odd
      (fun j hj h2 hlt ↦ by simpa only [dualDeltaTau_def] using hvan_even j hj h2 hlt)
      (fun j hj hlt ↦ by simpa only [dualDeltaTau_def] using hvan_odd j hj hlt)
      hh_ne hk_ne)
  filter_upwards [hbase] with ω ⟨h1, h2⟩
  rw [dual_ratio_eq_star, Complex.star_def, Complex.conj_re, Complex.conj_im, Real.sign_neg,
    Real.sign_neg, h1, h2, ← dualDeltaTau_def, ← dualDeltaTau_def]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2503_23805
