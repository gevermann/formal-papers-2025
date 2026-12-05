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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational Transfer Functions and Initial/Final Nyquist Asymptotics

Formalizes Section 2 of Tebaldi and Zanasi (2025),
*On the Analysis of Qualitative Nyquist Plots* (`arXiv:2503.23805v1`).

A real rational transfer function is represented canonically as
$\bar{G}(s) = \frac{K}{s^h} G(s)$ with $G(s) = A(s) / B(s)$ for polynomials $A, B \in \mathbb{R}[X]$
satisfying $A(0) \neq 0$ and $B(0) \neq 0$, nonzero gain $K \in \mathbb{R}$, and pole excess
$h \in \mathbb{Z}$ at the origin.

## Main declarations

- `Papers.arxiv_2503_23805.evalComplex`, `Papers.arxiv_2503_23805.fullEvalComplex`,
  `Papers.arxiv_2503_23805.freqResp`, `Papers.arxiv_2503_23805.fullFreqResp`,
  `Papers.arxiv_2503_23805.ratFuncOf`, `Papers.arxiv_2503_23805.evalComplex_eq_ratFunc_eval`.
- `Papers.arxiv_2503_23805.staticGain`, `Papers.arxiv_2503_23805.highFreqGain`,
  `Papers.arxiv_2503_23805.relDegree`, `Papers.arxiv_2503_23805.initApprox`,
  `Papers.arxiv_2503_23805.finalApprox`, `Papers.arxiv_2503_23805.initPhase`,
  `Papers.arxiv_2503_23805.finalPhase`.
- `Papers.arxiv_2503_23805.tendsto_fullEvalComplex_div_initApprox`,
  `Papers.arxiv_2503_23805.tendsto_fullEvalComplex_div_finalApprox`.
- `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_nhdsGT_zero_of_pos`,
  `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_nhdsGT_zero_of_zero`,
  `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_nhdsGT_zero_of_neg`,
  `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_atTop_of_pos`,
  `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_atTop_of_zero`,
  `Papers.arxiv_2503_23805.tendsto_norm_fullFreqResp_atTop_of_neg`,
  `Papers.arxiv_2503_23805.tendsto_arg_fullFreqResp_angle_nhdsGT_zero`,
  `Papers.arxiv_2503_23805.tendsto_arg_fullFreqResp_angle_atTop`.

## Source correspondence

- `\label{eq:TransferFunction}`, `\label{Gs_base}`: `evalComplex`, `fullEvalComplex`,
  `freqResp`, `fullFreqResp`, `ratFuncOf`.
- `\label{eq:KDefinition}`, `\label{eq:K1Definition}`: `staticGain`, `highFreqGain`,
  `relDegree`, `initApprox`, `finalApprox`, `tendsto_fullEvalComplex_div_initApprox`,
  `tendsto_fullEvalComplex_div_finalApprox`.
- `\label{M_varphi_0_infty}`, `\label{fig:InitEndPolarPlot}`: `initPhase`, `finalPhase`,
  magnitude limits, angle limits, and initial/final ray approximations.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Complex Filter Polynomial Bornology Asymptotics
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Transfer function evaluation and algebraic carrier bridge -/

/-- Complex evaluation $G(s) = A(s) / B(s)$ of a real rational function at $s \in \mathbb{C}$. -/
noncomputable def evalComplex (A B : ℝ[X]) (s : ℂ) : ℂ :=
  (A.map (algebraMap ℝ ℂ)).eval s / (B.map (algebraMap ℝ ℂ)).eval s

theorem evalComplex_def (A B : ℝ[X]) (s : ℂ) :
    evalComplex A B s = (A.map (algebraMap ℝ ℂ)).eval s / (B.map (algebraMap ℝ ℂ)).eval s :=
  rfl

/-- Full complex transfer function $\bar{G}(s) = \frac{K}{s^h} G(s)$ at $s \in \mathbb{C}$. -/
noncomputable def fullEvalComplex (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) : ℂ :=
  (K : ℂ) / s ^ h * evalComplex A B s

theorem fullEvalComplex_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) :
    fullEvalComplex K h A B s = (K : ℂ) / s ^ h * evalComplex A B s := rfl

/-- Frequency response $G(j\omega)$ for $\omega \in \mathbb{R}$. -/
noncomputable def freqResp (A B : ℝ[X]) (ω : ℝ) : ℂ :=
  evalComplex A B (I * (ω : ℂ))

theorem freqResp_def (A B : ℝ[X]) (ω : ℝ) :
    freqResp A B ω = evalComplex A B (I * (ω : ℂ)) := rfl

/-- Full frequency response $\bar{G}(j\omega)$ for $\omega \in \mathbb{R}$. -/
noncomputable def fullFreqResp (K : ℝ) (h : ℤ) (A B : ℝ[X]) (ω : ℝ) : ℂ :=
  fullEvalComplex K h A B (I * (ω : ℂ))

theorem fullFreqResp_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) (ω : ℝ) :
    fullFreqResp K h A B ω = fullEvalComplex K h A B (I * (ω : ℂ)) := rfl

/-- Canonical element $A / B \in \mathbb{R}(X)$ associated with $A, B \in \mathbb{R}[X]$. -/
noncomputable def ratFuncOf (A B : ℝ[X]) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) A / algebraMap ℝ[X] (RatFunc ℝ) B

theorem ratFuncOf_def (A B : ℝ[X]) :
    ratFuncOf A B = algebraMap ℝ[X] (RatFunc ℝ) A / algebraMap ℝ[X] (RatFunc ℝ) B := rfl

/-- Away from the roots of $B$, `evalComplex A B s` coincides with `RatFunc.eval` of
`ratFuncOf A B`. -/
theorem evalComplex_eq_ratFunc_eval {A B : ℝ[X]} {s : ℂ}
    (hB : (B.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    evalComplex A B s = RatFunc.eval (algebraMap ℝ ℂ) s (ratFuncOf A B) := by
  have hBne : B ≠ 0 := by
    intro h0
    apply hB
    simp [h0]
  have hf_num : (RatFunc.num (ratFuncOf A B)).map (algebraMap ℝ ℂ) *
      (B.map (algebraMap ℝ ℂ)) =
      A.map (algebraMap ℝ ℂ) * (RatFunc.denom (ratFuncOf A B)).map (algebraMap ℝ ℂ) := by
    have hnd : algebraMap ℝ[X] (RatFunc ℝ) (RatFunc.num (ratFuncOf A B) * B) =
        algebraMap ℝ[X] (RatFunc ℝ) (A * RatFunc.denom (ratFuncOf A B)) := by
      have h1 : algebraMap ℝ[X] (RatFunc ℝ) (RatFunc.num (ratFuncOf A B)) /
          algebraMap ℝ[X] (RatFunc ℝ) (RatFunc.denom (ratFuncOf A B)) =
          algebraMap ℝ[X] (RatFunc ℝ) A / algebraMap ℝ[X] (RatFunc ℝ) B := by
        rw [RatFunc.num_div_denom, ratFuncOf_def]
      have hd0 : algebraMap ℝ[X] (RatFunc ℝ) (RatFunc.denom (ratFuncOf A B)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      have hB0 : algebraMap ℝ[X] (RatFunc ℝ) B ≠ 0 := RatFunc.algebraMap_ne_zero hBne
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hd0 hB0).mp h1
    have hpoly : RatFunc.num (ratFuncOf A B) * B = A * RatFunc.denom (ratFuncOf A B) :=
      IsFractionRing.injective ℝ[X] (RatFunc ℝ) hnd
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hpoly
    simpa only [Polynomial.map_mul] using hmap
  have heval := congrArg (Polynomial.eval s) hf_num
  simp only [Polynomial.eval_mul] at heval
  have hd : Polynomial.eval₂ (algebraMap ℝ ℂ) s (RatFunc.denom (ratFuncOf A B)) ≠ 0 := by
    intro hd0
    apply hB
    have hdiv : RatFunc.denom (ratFuncOf A B) ∣ B := RatFunc.denom_div_dvd A B
    rcases hdiv with ⟨q, hq⟩
    have hq_eval : (B.map (algebraMap ℝ ℂ)).eval s =
        Polynomial.eval₂ (algebraMap ℝ ℂ) s (RatFunc.denom (ratFuncOf A B)) *
          Polynomial.eval₂ (algebraMap ℝ ℂ) s q := by
      conv_lhs => rw [hq, Polynomial.eval_map, Polynomial.eval₂_mul]
    rw [hq_eval, hd0, zero_mul]
  rw [evalComplex_def, RatFunc.eval]
  simp only [Polynomial.eval_map] at heval hB ⊢
  exact (div_eq_div_iff hB hd).mpr heval.symm

@[simp]
lemma evalComplex_zero (A B : ℝ[X]) :
    evalComplex A B 0 = (A.coeff 0 : ℂ) / (B.coeff 0 : ℂ) := by
  simp [evalComplex_def, Polynomial.eval_map, Polynomial.eval₂_at_zero]

@[simp]
lemma freqResp_zero (A B : ℝ[X]) :
    freqResp A B 0 = (A.coeff 0 : ℂ) / (B.coeff 0 : ℂ) := by
  simp [freqResp_def]

/-- Conjugation symmetry $G(\overline{s}) = \overline{G(s)}$ for real rational transfer
functions. -/
theorem evalComplex_star (A B : ℝ[X]) (s : ℂ) :
    evalComplex A B (star s) = star (evalComplex A B s) := by
  have hconj : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x
    simp
  simp only [evalComplex_def, star_div₀]
  congr 1 <;>
  · rw [Polynomial.eval_map, Polynomial.eval_map, Complex.star_def,
      Polynomial.hom_eval₂ _ (algebraMap ℝ ℂ) (starRingEnd ℂ) s, hconj, ← Complex.star_def]

/-- Negative-frequency conjugation symmetry $G(-j\omega) = \overline{G(j\omega)}$. -/
theorem freqResp_neg (A B : ℝ[X]) (ω : ℝ) :
    freqResp A B (-ω) = star (freqResp A B ω) := by
  rw [freqResp_def, freqResp_def, ← evalComplex_star]
  congr 1
  simp

/-! ### Static gain, high-frequency gain, relative degree, and initial/final points -/

/-- Static gain $G_0 = a_0 / b_0$ of $G(s) = A(s) / B(s)$. -/
noncomputable def staticGain (A B : ℝ[X]) : ℝ := A.coeff 0 / B.coeff 0

theorem staticGain_def (A B : ℝ[X]) : staticGain A B = A.coeff 0 / B.coeff 0 := rfl

lemma staticGain_ne_zero {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    staticGain A B ≠ 0 :=
  div_ne_zero hA hB

/-- High-frequency gain $G_\infty = a_m / b_n$ of $G(s) = A(s) / B(s)$. -/
noncomputable def highFreqGain (A B : ℝ[X]) : ℝ := A.leadingCoeff / B.leadingCoeff

theorem highFreqGain_def (A B : ℝ[X]) :
    highFreqGain A B = A.leadingCoeff / B.leadingCoeff := rfl

lemma highFreqGain_ne_zero {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    highFreqGain A B ≠ 0 :=
  div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA) (Polynomial.leadingCoeff_ne_zero.mpr hB)

/-- Relative degree $r = h + n - m$ of $\bar{G}(s) = \frac{K}{s^h} \frac{A(s)}{B(s)}$. -/
def relDegree (h : ℤ) (A B : ℝ[X]) : ℤ :=
  h + (B.natDegree : ℤ) - (A.natDegree : ℤ)

theorem relDegree_def (h : ℤ) (A B : ℝ[X]) :
    relDegree h A B = h + (B.natDegree : ℤ) - (A.natDegree : ℤ) := rfl

/-- Low-frequency approximating function $\bar{G}_0(s) = \frac{K}{s^h} G_0$. -/
noncomputable def initApprox (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) : ℂ :=
  ((K : ℂ) / s ^ h) * (staticGain A B : ℂ)

theorem initApprox_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) :
    initApprox K h A B s = ((K : ℂ) / s ^ h) * (staticGain A B : ℂ) := rfl

/-- High-frequency approximating function $\bar{G}_\infty(s) = \frac{K}{s^r} G_\infty$. -/
noncomputable def finalApprox (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) : ℂ :=
  ((K : ℂ) / s ^ relDegree h A B) * (highFreqGain A B : ℂ)

theorem finalApprox_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) (s : ℂ) :
    finalApprox K h A B s = ((K : ℂ) / s ^ relDegree h A B) * (highFreqGain A B : ℂ) := rfl

/-- Initial Nyquist phase $\bar{\varphi}_0 = \arg(K) - h \frac{\pi}{2} + \arg(G_0)$. -/
noncomputable def initPhase (K : ℝ) (h : ℤ) (A B : ℝ[X]) : ℝ :=
  Complex.arg (K : ℂ) - (h : ℝ) * (Real.pi / 2) + Complex.arg (staticGain A B : ℂ)

theorem initPhase_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) :
    initPhase K h A B =
      Complex.arg (K : ℂ) - (h : ℝ) * (Real.pi / 2) + Complex.arg (staticGain A B : ℂ) := rfl

/-- Final Nyquist phase $\bar{\varphi}_\infty = \arg(K) - r \frac{\pi}{2} + \arg(G_\infty)$. -/
noncomputable def finalPhase (K : ℝ) (h : ℤ) (A B : ℝ[X]) : ℝ :=
  Complex.arg (K : ℂ) - (relDegree h A B : ℝ) * (Real.pi / 2) +
    Complex.arg (highFreqGain A B : ℂ)

theorem finalPhase_def (K : ℝ) (h : ℤ) (A B : ℝ[X]) :
    finalPhase K h A B = Complex.arg (K : ℂ) - (relDegree h A B : ℝ) * (Real.pi / 2) +
      Complex.arg (highFreqGain A B : ℂ) := rfl

lemma coeff_zero_ne_zero_imp_ne_zero {P : ℝ[X]} (hP : P.coeff 0 ≠ 0) : P ≠ 0 := by
  intro h0
  apply hP
  simp [h0]

/-- As $s \to 0$, $G(s) \to G_0 = a_0 / b_0$ whenever $b_0 \neq 0$. -/
theorem tendsto_evalComplex_nhds_staticGain {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    Tendsto (evalComplex A B) (𝓝 (0 : ℂ)) (𝓝 (staticGain A B : ℂ)) := by
  have hBc : (B.map (algebraMap ℝ ℂ)).eval (0 : ℂ) ≠ 0 := by
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_zero] using hB
  have hlim : Tendsto (evalComplex A B) (𝓝 (0 : ℂ))
      (𝓝 ((A.map (algebraMap ℝ ℂ)).eval 0 / (B.map (algebraMap ℝ ℂ)).eval 0)) :=
    (Polynomial.continuous _).continuousAt.div (Polynomial.continuous _).continuousAt hBc
  have heq : (A.map (algebraMap ℝ ℂ)).eval 0 / (B.map (algebraMap ℝ ℂ)).eval 0 =
      (staticGain A B : ℂ) := by
    simp [staticGain_def, Polynomial.eval_map, Polynomial.eval₂_at_zero]
  rwa [heq] at hlim

/-- $\bar{G}(s) / \bar{G}_0(s) \to 1$ as $s \to 0$, $s \neq 0$. -/
theorem tendsto_fullEvalComplex_div_initApprox {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun s : ℂ ↦ fullEvalComplex K h A B s / initApprox K h A B s)
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hG0 : (staticGain A B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (staticGain_ne_zero hA hB)
  have hev : (fun s : ℂ ↦ fullEvalComplex K h A B s / initApprox K h A B s) =ᶠ[𝓝[≠] 0]
      fun s ↦ evalComplex A B s / (staticGain A B : ℂ) :=
    (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)).mono fun s (hs : s ≠ 0) ↦ by
      have hKz : ((K : ℂ) / s ^ h) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hK) (zpow_ne_zero h hs)
      simp only [fullEvalComplex_def, initApprox_def]
      rw [mul_div_mul_left _ _ hKz]
  have hlim := ((tendsto_evalComplex_nhds_staticGain (A := A) hB).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).div_const (staticGain A B : ℂ)
  rw [div_self hG0] at hlim
  exact hlim.congr' hev.symm

private lemma tendsto_eval_div_leading_cobounded (P : ℝ[X]) (hP : P ≠ 0) :
    Tendsto (fun s : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval s /
      ((P.leadingCoeff : ℂ) * s ^ P.natDegree)) (cobounded ℂ) (𝓝 1) := by
  set Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPc : Pc ≠ 0 := Polynomial.map_ne_zero hP
  have hlead : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    rfl
  have hdeg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  have hlead0 : Pc.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPc
  have heq : (fun s : ℂ ↦ Pc.eval s) ~[cobounded ℂ]
      fun s ↦ Pc.leadingCoeff * s ^ Pc.natDegree :=
    Polynomial.isEquivalent_cobounded_leading_monomial
  have hsub : Tendsto (fun s : ℂ ↦
      (Pc.eval s - Pc.leadingCoeff * s ^ Pc.natDegree) /
        (Pc.leadingCoeff * s ^ Pc.natDegree)) (cobounded ℂ) (𝓝 0) :=
    heq.isLittleO.tendsto_div_nhds_zero
  have hadd : Tendsto (fun s : ℂ ↦
      (Pc.eval s - Pc.leadingCoeff * s ^ Pc.natDegree) /
        (Pc.leadingCoeff * s ^ Pc.natDegree) + 1) (cobounded ℂ) (𝓝 (0 + 1)) :=
    hsub.add tendsto_const_nhds
  rw [zero_add] at hadd
  refine hadd.congr' ((eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)).mono fun s hs ↦ ?_)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg0 : Pc.leadingCoeff * s ^ Pc.natDegree ≠ 0 := mul_ne_zero hlead0 (pow_ne_zero _ hs0)
  dsimp only
  rw [sub_div, div_self hg0, sub_add_cancel, ← hlead, ← hdeg]

/-- Ratio $G(s) / (s^{m - n} G_\infty) \to 1$ as $|s| \to \infty$. -/
theorem tendsto_evalComplex_div_zpow_highFreqGain {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun s : ℂ ↦ evalComplex A B s /
      (s ^ ((A.natDegree : ℤ) - (B.natDegree : ℤ)) * (highFreqGain A B : ℂ)))
      (cobounded ℂ) (𝓝 1) := by
  have hA_lim := tendsto_eval_div_leading_cobounded A hA
  have hB_lim := tendsto_eval_div_leading_cobounded B hB
  have hdiv : Tendsto (fun s : ℂ ↦
      ((A.map (algebraMap ℝ ℂ)).eval s / ((A.leadingCoeff : ℂ) * s ^ A.natDegree)) /
      ((B.map (algebraMap ℝ ℂ)).eval s / ((B.leadingCoeff : ℂ) * s ^ B.natDegree)))
      (cobounded ℂ) (𝓝 (1 / 1)) := hA_lim.div hB_lim one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  refine (eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)).mono fun s hs ↦ ?_
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hAl : (A.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hBl : (B.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB)
  simp only [evalComplex_def, highFreqGain_def, Complex.ofReal_div]
  rw [zpow_sub₀ hs0, zpow_natCast, zpow_natCast]
  field_simp [hAl, hBl, hs0]

/-- $\bar{G}(s) / \bar{G}_\infty(s) \to 1$ as $|s| \to \infty$. -/
theorem tendsto_fullEvalComplex_div_finalApprox {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun s : ℂ ↦ fullEvalComplex K h A B s / finalApprox K h A B s)
      (cobounded ℂ) (𝓝 1) := by
  refine (tendsto_evalComplex_div_zpow_highFreqGain hA hB).congr' ?_
  refine (eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)).mono fun s hs ↦ ?_
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hG : (highFreqGain A B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (highFreqGain_ne_zero hA hB)
  have hpow1 : s ^ ((A.natDegree : ℤ) - (B.natDegree : ℤ)) =
      s ^ A.natDegree / s ^ B.natDegree := by
    rw [zpow_sub₀ hs0, zpow_natCast, zpow_natCast]
  have hpow2 : s ^ relDegree h A B = s ^ h * (s ^ B.natDegree / s ^ A.natDegree) := by
    rw [relDegree_def, show h + (B.natDegree : ℤ) - (A.natDegree : ℤ) =
      h + ((B.natDegree : ℤ) - (A.natDegree : ℤ)) by omega, zpow_add₀ hs0, zpow_sub₀ hs0,
      zpow_natCast, zpow_natCast]
  simp only [fullEvalComplex_def, finalApprox_def]
  rw [hpow1, hpow2]
  field_simp [hKc, hG, hs0]

/-! ### Initial and final magnitude and phase limits along $s = j\omega$ -/

private lemma norm_I_mul_ofReal {ω : ℝ} (hω : 0 ≤ ω) :
    ‖I * (ω : ℂ)‖ = ω := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω]

private lemma norm_fullFreqResp_eq {K : ℝ} {h : ℤ} {A B : ℝ[X]} {ω : ℝ} (hω : 0 < ω) :
    ‖fullFreqResp K h A B ω‖ = (|K| / ω ^ h) * ‖freqResp A B ω‖ := by
  rw [fullFreqResp_def, fullEvalComplex_def, freqResp_def, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_zpow, norm_I_mul_ofReal hω.le]

private lemma tendsto_I_mul_ofReal_nhdsGT_zero :
    Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝 0) (𝓝 (I * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul Complex.continuous_ofReal.continuousAt.tendsto
  simpa using hlim.mono_left nhdsWithin_le_nhds

/-- At low frequency ($\omega \to 0^+$), if $h > 0$ then $\bar{M}_0(\omega) \to +\infty$. -/
theorem tendsto_norm_fullFreqResp_nhdsGT_zero_of_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hh : 0 < h) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) (𝓝[>] 0) atTop := by
  have h_eq : (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) =ᶠ[𝓝[>] 0]
      fun ω ↦ (|K| * ‖freqResp A B ω‖) * (ω⁻¹) ^ h :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ by
      dsimp only
      rw [norm_fullFreqResp_eq hω, div_eq_mul_inv, ← inv_zpow]
      ring
  have h_freq : Tendsto (fun ω : ℝ ↦ ‖freqResp A B ω‖) (𝓝[>] 0)
      (𝓝 |staticGain A B|) := by
    have hG := (tendsto_evalComplex_nhds_staticGain (A := A) hB).comp
      tendsto_I_mul_ofReal_nhdsGT_zero
    simpa [freqResp_def, Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using hG.norm
  have h_pos : 0 < |K| * |staticGain A B| :=
    mul_pos (abs_pos.mpr hK) (abs_pos.mpr (staticGain_ne_zero hA hB))
  have h_inv : Tendsto (fun ω : ℝ ↦ (ω⁻¹) ^ h) (𝓝[>] 0) atTop := by
    lift h to ℕ using hh.le
    have h_nat : 0 < h := by omega
    have hlim := (tendsto_pow_atTop (α := ℝ) h_nat.ne').comp tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, zpow_natCast] using hlim
  exact (((tendsto_const_nhds.mul h_freq).pos_mul_atTop h_pos h_inv)).congr' h_eq.symm

/-- At low frequency ($\omega \to 0^+$), if $h = 0$ then $\bar{M}_0(\omega) \to |K|\,|G_0|$. -/
theorem tendsto_norm_fullFreqResp_nhdsGT_zero_of_zero {K : ℝ} {A B : ℝ[X]}
    (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K 0 A B ω‖) (𝓝[>] 0)
      (𝓝 (|K| * |staticGain A B|)) := by
  have h_eq : (fun ω : ℝ ↦ ‖fullFreqResp K 0 A B ω‖) =ᶠ[𝓝[>] 0]
      fun ω ↦ |K| * ‖freqResp A B ω‖ :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ by
      dsimp only
      rw [norm_fullFreqResp_eq hω, zpow_zero, div_one]
  have hG := (tendsto_evalComplex_nhds_staticGain (A := A) hB).comp
    tendsto_I_mul_ofReal_nhdsGT_zero
  have h_norm : Tendsto (fun ω : ℝ ↦ |K| * ‖freqResp A B ω‖) (𝓝[>] 0)
      (𝓝 (|K| * |staticGain A B|)) := by
    simpa [freqResp_def, Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using
      (tendsto_const_nhds (x := |K|)).mul hG.norm
  exact h_norm.congr' h_eq.symm

/-- At low frequency ($\omega \to 0^+$), if $h < 0$ then $\bar{M}_0(\omega) \to 0$. -/
theorem tendsto_norm_fullFreqResp_nhdsGT_zero_of_neg {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hh : h < 0) (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) (𝓝[>] 0) (𝓝 0) := by
  have h_eq : (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) =ᶠ[𝓝[>] 0]
      fun ω ↦ (|K| * ‖freqResp A B ω‖) * ω ^ (-h) :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ by
      dsimp only
      rw [norm_fullFreqResp_eq hω, div_eq_mul_inv, ← zpow_neg]
      ring
  have hG := (tendsto_evalComplex_nhds_staticGain (A := A) hB).comp
    tendsto_I_mul_ofReal_nhdsGT_zero
  have h_pow : Tendsto (fun ω : ℝ ↦ ω ^ (-h)) (𝓝[>] 0) (𝓝 0) := by
    lift -h to ℕ using (by omega) with k hk
    have hk0 : k ≠ 0 := by omega
    have hlim : Tendsto (fun ω : ℝ ↦ ω ^ k) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow hk0] at hlim
    simpa only [zpow_natCast] using hlim
  have h_mul := ((tendsto_const_nhds (x := |K|)).mul hG.norm).mul h_pow
  rw [mul_zero] at h_mul
  exact h_mul.congr' h_eq.symm

private lemma tendsto_I_mul_ofReal_cobounded :
    Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_id.congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ (norm_I_mul_ofReal hω).symm

private lemma tendsto_norm_fullFreqResp_div_finalApprox {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω / finalApprox K h A B (I * ω)‖)
      atTop (𝓝 1) := by
  have h1 := ((tendsto_fullEvalComplex_div_finalApprox (K := K) (h := h) hK hA hB).comp
    tendsto_I_mul_ofReal_cobounded).norm
  simpa [Function.comp_def, fullFreqResp_def] using h1

private lemma norm_fullFreqResp_eventuallyEq_mul_finalApprox {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) =ᶠ[atTop]
      fun ω ↦ ‖fullFreqResp K h A B ω / finalApprox K h A B (I * ω)‖ *
        ‖finalApprox K h A B (I * ω)‖ :=
  (eventually_gt_atTop (0 : ℝ)).mono fun ω hω ↦ by
    have hfin0 : finalApprox K h A B (I * ω) ≠ 0 := by
      rw [finalApprox_def]
      exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hK)
        (zpow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne'))))
        (Complex.ofReal_ne_zero.mpr (highFreqGain_ne_zero hA hB))
    dsimp only
    rw [← norm_mul, div_mul_cancel₀ _ hfin0]

/-- At high frequency ($\omega \to +\infty$), if $r > 0$ then $\bar{M}_\infty(\omega) \to 0$. -/
theorem tendsto_norm_fullFreqResp_atTop_of_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hr : 0 < relDegree h A B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) atTop (𝓝 0) := by
  by_cases hK : K = 0
  · simp [fullFreqResp_def, fullEvalComplex_def, hK]
  have h_ratio := tendsto_norm_fullFreqResp_div_finalApprox (K := K) (h := h) hK hA hB
  have h_fin : Tendsto (fun ω : ℝ ↦ ‖finalApprox K h A B (I * ω)‖) atTop (𝓝 0) := by
    have heq : (fun ω : ℝ ↦ ‖finalApprox K h A B (I * ω)‖) =ᶠ[atTop]
        fun ω ↦ (|K| * |highFreqGain A B|) * (ω⁻¹) ^ (relDegree h A B) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun ω hω ↦ by
        dsimp only
        rw [finalApprox_def, norm_mul, norm_div, norm_zpow, norm_I_mul_ofReal hω.le,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          div_eq_mul_inv, ← inv_zpow]
        ring
    lift relDegree h A B to ℕ using hr.le with r_nat hr_eq
    have hr0 : r_nat ≠ 0 := by omega
    have h_lim : Tendsto (fun ω : ℝ ↦ (|K| * |highFreqGain A B|) * (ω⁻¹) ^ r_nat)
        atTop (𝓝 ((|K| * |highFreqGain A B|) * (0 : ℝ) ^ r_nat)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow r_nat)
    rw [zero_pow hr0, mul_zero] at h_lim
    exact h_lim.congr' (by simpa [← hr_eq] using heq.symm)
  have heq2 := norm_fullFreqResp_eventuallyEq_mul_finalApprox (K := K) (h := h) hK hA hB
  simpa using (h_ratio.mul h_fin).congr' heq2.symm

/-- At high frequency ($\omega \to +\infty$), if $r = 0$ then
$\bar{M}_\infty(\omega) \to |K|\,|G_\infty|$. -/
theorem tendsto_norm_fullFreqResp_atTop_of_zero {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hr : relDegree h A B = 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) atTop (𝓝 (|K| * |highFreqGain A B|)) := by
  by_cases hK : K = 0
  · simp [fullFreqResp_def, fullEvalComplex_def, hK]
  have h_ratio := tendsto_norm_fullFreqResp_div_finalApprox (K := K) (h := h) hK hA hB
  have h_fin : (fun ω : ℝ ↦ ‖finalApprox K h A B (I * ω)‖) =ᶠ[atTop]
      fun _ ↦ |K| * |highFreqGain A B| :=
    (eventually_gt_atTop (0 : ℝ)).mono fun ω _ ↦ by
      simp [finalApprox_def, hr, Complex.norm_real, Real.norm_eq_abs]
  have heq2 := norm_fullFreqResp_eventuallyEq_mul_finalApprox (K := K) (h := h) hK hA hB
  have hlim := h_ratio.mul (tendsto_const_nhds.congr' h_fin.symm)
  rw [one_mul] at hlim
  exact hlim.congr' heq2.symm

/-- At high frequency ($\omega \to +\infty$), if $r < 0$ then
$\bar{M}_\infty(\omega) \to +\infty$. -/
theorem tendsto_norm_fullFreqResp_atTop_of_neg {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hr : relDegree h A B < 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ‖fullFreqResp K h A B ω‖) atTop atTop := by
  have h_ratio := tendsto_norm_fullFreqResp_div_finalApprox (K := K) (h := h) hK hA hB
  have h_fin : Tendsto (fun ω : ℝ ↦ ‖finalApprox K h A B (I * ω)‖) atTop atTop := by
    have heq : (fun ω : ℝ ↦ ‖finalApprox K h A B (I * ω)‖) =ᶠ[atTop]
        fun ω ↦ (|K| * |highFreqGain A B|) * ω ^ (-relDegree h A B) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun ω hω ↦ by
        dsimp only
        rw [finalApprox_def, norm_mul, norm_div, norm_zpow, norm_I_mul_ofReal hω.le,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          div_eq_mul_inv, ← zpow_neg]
        ring
    lift -relDegree h A B to ℕ using (by omega) with r_nat hr_eq
    have hr0 : r_nat ≠ 0 := by omega
    have h_pos : 0 < |K| * |highFreqGain A B| :=
      mul_pos (abs_pos.mpr hK) (abs_pos.mpr (highFreqGain_ne_zero hA hB))
    have h_pow : Tendsto (fun ω : ℝ ↦ (|K| * |highFreqGain A B|) * ω ^ r_nat) atTop atTop :=
      Tendsto.const_mul_atTop h_pos (tendsto_pow_atTop hr0)
    exact h_pow.congr' (by simpa [← hr_eq] using heq.symm)
  have heq2 := norm_fullFreqResp_eventuallyEq_mul_finalApprox (K := K) (h := h) hK hA hB
  exact (h_ratio.pos_mul_atTop one_pos h_fin).congr' heq2.symm

private lemma complex_ofReal_eq_abs_mul_exp (x : ℝ) :
    (x : ℂ) = ((|x| : ℝ) : ℂ) * Complex.exp ((Complex.arg (x : ℂ) : ℂ) * I) := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (Complex.norm_mul_exp_arg_mul_I (x : ℂ)).symm

private lemma complex_I_eq_exp_pi_div_two :
    I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- Polar expression of $\bar{G}_0(j\omega)$ for $\omega \in \mathbb{R}$ matching (5):
$\bar{G}_0(j\omega) = \frac{|K|}{\omega^h} |G_0|\, e^{j\bar{\varphi}_0}$. -/
theorem initApprox_freqResp_eq (K : ℝ) (h : ℤ) (A B : ℝ[X]) (ω : ℝ) :
    initApprox K h A B (I * (ω : ℂ)) =
      ((|K| / ω ^ h * |staticGain A B| : ℝ) : ℂ) *
        Complex.exp ((initPhase K h A B : ℂ) * I) := by
  rw [initApprox_def, initPhase_def]
  have hIpow : I ^ h = Complex.exp (((h : ℝ) * (Real.pi / 2) : ℂ) * I) := by
    conv_lhs => rw [complex_I_eq_exp_pi_div_two]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [mul_zpow, hIpow, ← Complex.ofReal_zpow]
  calc
    (K : ℂ) / (Complex.exp (((h : ℝ) * (Real.pi / 2) : ℂ) * I) * ((ω ^ h : ℝ) : ℂ)) *
        (staticGain A B : ℂ)
      = (((|K| : ℝ) : ℂ) * Complex.exp ((Complex.arg (K : ℂ) : ℂ) * I)) /
          (Complex.exp (((h : ℝ) * (Real.pi / 2) : ℂ) * I) * ((ω ^ h : ℝ) : ℂ)) *
          (((|staticGain A B| : ℝ) : ℂ) *
            Complex.exp ((Complex.arg (staticGain A B : ℂ) : ℂ) * I)) := by
        rw [← complex_ofReal_eq_abs_mul_exp K, ← complex_ofReal_eq_abs_mul_exp (staticGain A B)]
    _ = ((|K| / ω ^ h * |staticGain A B| : ℝ) : ℂ) *
          (Complex.exp ((Complex.arg (K : ℂ) : ℂ) * I) *
            (Complex.exp (((h : ℝ) * (Real.pi / 2) : ℂ) * I))⁻¹ *
            Complex.exp ((Complex.arg (staticGain A B : ℂ) : ℂ) * I)) := by
        push_cast
        ring
    _ = ((|K| / ω ^ h * |staticGain A B| : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (K : ℂ) - (h : ℝ) * (Real.pi / 2) +
            Complex.arg (staticGain A B : ℂ) : ℝ) : ℂ) * I) := by
        congr 1
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring

/-- Polar expression of $\bar{G}_\infty(j\omega)$ for $\omega \in \mathbb{R}$ matching (5):
$\bar{G}_\infty(j\omega) = \frac{|K|}{\omega^r} |G_\infty|\, e^{j\bar{\varphi}_\infty}$. -/
theorem finalApprox_freqResp_eq (K : ℝ) (h : ℤ) (A B : ℝ[X]) (ω : ℝ) :
    finalApprox K h A B (I * (ω : ℂ)) =
      ((|K| / ω ^ relDegree h A B * |highFreqGain A B| : ℝ) : ℂ) *
        Complex.exp ((finalPhase K h A B : ℂ) * I) := by
  rw [finalApprox_def, finalPhase_def]
  have hIpow : I ^ relDegree h A B =
      Complex.exp (((relDegree h A B : ℝ) * (Real.pi / 2) : ℂ) * I) := by
    conv_lhs => rw [complex_I_eq_exp_pi_div_two]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [mul_zpow, hIpow, ← Complex.ofReal_zpow]
  calc
    (K : ℂ) / (Complex.exp (((relDegree h A B : ℝ) * (Real.pi / 2) : ℂ) * I) *
        ((ω ^ relDegree h A B : ℝ) : ℂ)) * (highFreqGain A B : ℂ)
      = (((|K| : ℝ) : ℂ) * Complex.exp ((Complex.arg (K : ℂ) : ℂ) * I)) /
          (Complex.exp (((relDegree h A B : ℝ) * (Real.pi / 2) : ℂ) * I) *
            ((ω ^ relDegree h A B : ℝ) : ℂ)) *
          (((|highFreqGain A B| : ℝ) : ℂ) *
            Complex.exp ((Complex.arg (highFreqGain A B : ℂ) : ℂ) * I)) := by
        rw [← complex_ofReal_eq_abs_mul_exp K, ← complex_ofReal_eq_abs_mul_exp (highFreqGain A B)]
    _ = ((|K| / ω ^ relDegree h A B * |highFreqGain A B| : ℝ) : ℂ) *
          (Complex.exp ((Complex.arg (K : ℂ) : ℂ) * I) *
            (Complex.exp (((relDegree h A B : ℝ) * (Real.pi / 2) : ℂ) * I))⁻¹ *
            Complex.exp ((Complex.arg (highFreqGain A B : ℂ) : ℂ) * I)) := by
        push_cast
        ring
    _ = ((|K| / ω ^ relDegree h A B * |highFreqGain A B| : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (K : ℂ) - (relDegree h A B : ℝ) * (Real.pi / 2) +
            Complex.arg (highFreqGain A B : ℂ) : ℝ) : ℂ) * I) := by
        congr 1
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring

private lemma tendsto_arg_angle_of_div_exp {f : ℝ → ℂ} {r : ℝ → ℝ} {θ : ℝ} {l : Filter ℝ}
    (hr : ∀ᶠ ω in l, 0 < r ω)
    (hlim : Tendsto (fun ω ↦ f ω / ((r ω : ℂ) * Complex.exp ((θ : ℂ) * I))) l (𝓝 1)) :
    Tendsto (fun ω ↦ (Complex.arg (f ω) : Real.Angle)) l (𝓝 (θ : Real.Angle)) := by
  have harg : Tendsto (fun ω ↦ Complex.arg (f ω / ((r ω : ℂ) * Complex.exp ((θ : ℂ) * I))))
      l (𝓝 0) := by
    have hcont : ContinuousAt Complex.arg (1 : ℂ) :=
      Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])
    simpa [Function.comp_def, Complex.arg_one] using hcont.tendsto.comp hlim
  have hcoe : Tendsto (fun ω ↦ ((Complex.arg (f ω / ((r ω : ℂ) *
      Complex.exp ((θ : ℂ) * I))) : ℝ) : Real.Angle)) l (𝓝 (0 : Real.Angle)) :=
    (Real.Angle.continuous_coe.continuousAt.tendsto.comp harg).trans (by simp)
  have heq : (fun ω ↦ ((Complex.arg (f ω / ((r ω : ℂ) * Complex.exp ((θ : ℂ) * I))) : ℝ) :
      Real.Angle)) =ᶠ[l] fun ω ↦ (Complex.arg (f ω) : Real.Angle) - (θ : Real.Angle) := by
    have hne : ∀ᶠ ω in l, f ω ≠ 0 := by
      filter_upwards [hr, hlim.eventually_ne one_ne_zero] with ω _ hf
      intro hf0
      apply hf
      simp [hf0]
    filter_upwards [hr, hne] with ω hω hf
    have hden0 : (r ω : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') (Complex.exp_ne_zero _)
    rw [Complex.arg_div_coe_angle hf hden0, Complex.arg_real_mul _ hω, Complex.arg_exp_mul_I]
    simp
  have hsub := hcoe.congr' heq
  have hadd := hsub.add (tendsto_const_nhds (x := (θ : Real.Angle)))
  simpa [sub_add_cancel] using hadd

/-- At low frequency ($\omega \to 0^+$), the phase of $\bar{G}(j\omega)$ converges modulo $2\pi$
to $\bar{\varphi}_0$. -/
theorem tendsto_arg_fullFreqResp_angle_nhdsGT_zero {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (Complex.arg (fullFreqResp K h A B ω) : Real.Angle))
      (𝓝[>] 0) (𝓝 (initPhase K h A B : Real.Angle)) := by
  have hI : Tendsto (fun ω : ℝ ↦ I * (ω : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_I_mul_ofReal_nhdsGT_zero, ?_⟩
    exact (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ by
      simp [hω.ne']
  have hlim : Tendsto (fun ω : ℝ ↦ fullFreqResp K h A B ω /
      (((|K| / ω ^ h * |staticGain A B| : ℝ) : ℂ) *
        Complex.exp ((initPhase K h A B : ℂ) * I))) (𝓝[>] 0) (𝓝 1) := by
    refine ((tendsto_fullEvalComplex_div_initApprox (K := K) (h := h) hK hA hB).comp hI).congr'
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [fullFreqResp_def, initApprox_freqResp_eq]
  refine tendsto_arg_angle_of_div_exp ?_ hlim
  exact (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦
    mul_pos (div_pos (abs_pos.mpr hK) (zpow_pos hω h))
      (abs_pos.mpr (staticGain_ne_zero hA hB))

/-- At high frequency ($\omega \to +\infty$), the phase of $\bar{G}(j\omega)$ converges modulo
$2\pi$ to $\bar{\varphi}_\infty$. -/
theorem tendsto_arg_fullFreqResp_angle_atTop {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hK : K ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ (Complex.arg (fullFreqResp K h A B ω) : Real.Angle))
      atTop (𝓝 (finalPhase K h A B : Real.Angle)) := by
  have hlim : Tendsto (fun ω : ℝ ↦ fullFreqResp K h A B ω /
      (((|K| / ω ^ relDegree h A B * |highFreqGain A B| : ℝ) : ℂ) *
        Complex.exp ((finalPhase K h A B : ℂ) * I))) atTop (𝓝 1) := by
    refine ((tendsto_fullEvalComplex_div_finalApprox (K := K) (h := h) hK hA hB).comp
      tendsto_I_mul_ofReal_cobounded).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ω _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [fullFreqResp_def, finalApprox_freqResp_eq]
  refine tendsto_arg_angle_of_div_exp ?_ hlim
  exact (eventually_gt_atTop (0 : ℝ)).mono fun ω (hω : 0 < ω) ↦
    mul_pos (div_pos (abs_pos.mpr hK) (zpow_pos hω _))
      (abs_pos.mpr (highFreqGain_ne_zero hA hB))

/-- When $K > 0$ and $G_0 > 0$, $\bar{\varphi}_0 = -h \frac{\pi}{2}$ in $\mathbb{R}$. -/
theorem initPhase_of_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : 0 < K) (hG : 0 < staticGain A B) :
    initPhase K h A B = -(h : ℝ) * (Real.pi / 2) := by
  rw [initPhase_def, Complex.arg_ofReal_of_nonneg hK.le, Complex.arg_ofReal_of_nonneg hG.le]
  ring

/-- When $K G_0 > 0$, $\bar{\varphi}_0 \equiv -h \frac{\pi}{2} \pmod{2\pi}$ (matching Fig. 1(a)
for $h \in \{-1, 0, 1, 2\}$). -/
theorem initPhase_angle_of_mul_staticGain_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hpos : 0 < K * staticGain A B) :
    (initPhase K h A B : Real.Angle) = ((-(h : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
  rw [initPhase_def]
  rcases mul_pos_iff.mp hpos with ⟨hK, hG⟩ | ⟨hK, hG⟩
  · rw [Complex.arg_ofReal_of_nonneg hK.le, Complex.arg_ofReal_of_nonneg hG.le]
    ring_nf
  · rw [Complex.arg_ofReal_of_neg hK, Complex.arg_ofReal_of_neg hG,
      show Real.pi - (h : ℝ) * (Real.pi / 2) + Real.pi =
        -(h : ℝ) * (Real.pi / 2) + (2 * Real.pi) by ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- When $K > 0$ and $G_\infty > 0$, $\bar{\varphi}_\infty = -r \frac{\pi}{2}$ in $\mathbb{R}$. -/
theorem finalPhase_of_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]} (hK : 0 < K)
    (hG : 0 < highFreqGain A B) :
    finalPhase K h A B = -(relDegree h A B : ℝ) * (Real.pi / 2) := by
  rw [finalPhase_def, Complex.arg_ofReal_of_nonneg hK.le, Complex.arg_ofReal_of_nonneg hG.le]
  ring

/-- When $K G_\infty > 0$, $\bar{\varphi}_\infty \equiv -r \frac{\pi}{2} \pmod{2\pi}$ (matching
Fig. 1(b) for $r \in \{-1, 0, 1, 2\}$). -/
theorem finalPhase_angle_of_mul_highFreqGain_pos {K : ℝ} {h : ℤ} {A B : ℝ[X]}
    (hpos : 0 < K * highFreqGain A B) :
    (finalPhase K h A B : Real.Angle) =
      ((-(relDegree h A B : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
  rw [finalPhase_def]
  rcases mul_pos_iff.mp hpos with ⟨hK, hG⟩ | ⟨hK, hG⟩
  · rw [Complex.arg_ofReal_of_nonneg hK.le, Complex.arg_ofReal_of_nonneg hG.le]
    ring_nf
  · rw [Complex.arg_ofReal_of_neg hK, Complex.arg_ofReal_of_neg hG,
      show Real.pi - (relDegree h A B : ℝ) * (Real.pi / 2) + Real.pi =
        -(relDegree h A B : ℝ) * (Real.pi / 2) + (2 * Real.pi) by ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

end Papers.arxiv_2503_23805
