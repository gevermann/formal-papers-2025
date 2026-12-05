module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, Angel Piotrowski, Ian
   Anderson, "Valuation Measure of the Stock Market using Stochastic Volatility and Stock
   Earnings", arXiv:2508.06010 (v2), https://arxiv.org/abs/2508.06010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06010.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Logarithmic Moments, Concave Majorant, and Trailing Growth Bounds

Logarithmic moment bounds and closure properties for random variables with finite
$\mathbb{E}[\max(\ln |X|, 0)]$, developed in Section 6.5 of Andrey Sarantsev, Angel Piotrowski,
and Ian Anderson, *Valuation Measure of the Stock Market using Stochastic Volatility and Stock
Earnings* (`arXiv:2508.06010v2`, `simulator.tex`).

## Main declarations

* `Papers.arxiv_2508_06010.phiLogPos`: the positive-logarithm function
  $\varphi(x) = (\ln x)_+ = \max(\ln x, 0)$.
* `Papers.arxiv_2508_06010.psiConcaveMajorant`: the piecewise linear-logarithmic concave
  majorant $\psi(x) = x / e$ for $x \le e$ and $\psi(x) = \ln x$ for $x > e$ (`simulator.tex:773`).
* `Papers.arxiv_2508_06010.psiConcaveMajorant_add_le`: subadditivity
  $\psi(x + y) \le \psi(x) + \psi(y)$ for $x, y \ge 0$ (`eq:psi-linearity`).
* `Papers.arxiv_2508_06010.phiLogPos_mul_le`: subadditivity under multiplication
  $\varphi(xy) \le \varphi(x) + \varphi(y)$ for $x, y \ge 0$ (`eq:varphi-product`).
* `Papers.arxiv_2508_06010.abs_avgEarningsGrowth_le_sum`: deterministic bound
  $|\overline{G}(t)| \le \sum_{k=0}^{L-1} |G(t - k)|$ for positive earnings (`eq:x-y`, `eq:AS`).
* `Papers.arxiv_2508_06010.integrable_phiLogPos_of_integrable`: $L^1$ integrability implies
  $\mathbb{E}[\varphi(|X|)] < \infty$ (`eq:X-log`).
* `Papers.arxiv_2508_06010.integrable_phiLogPos_exp_of_integrable`: $L^1$ integrability of $Y$
  implies $\mathbb{E}[\varphi(\exp(Y))] < \infty$ (`eq:ar-varphi`).
* `Papers.arxiv_2508_06010.integrable_phiLogPos_iff_psiConcaveMajorant`: equivalence
  $\mathbb{E}[\varphi(|X|)] < \infty \iff \mathbb{E}[\psi(|X|)] < \infty$ (`eq:phi-psi`).
* `Papers.arxiv_2508_06010.lemma_sum_product`: closure of
  $\{X : \mathbb{E}[\varphi(|X|)] < \infty\}$ under sums and products (`lemma:sum-product`).

## Source correspondence

* Section 6.5 (`eq:X-log`–`eq:ar-varphi`, `simulator.tex:696-713`): `phiLogPos`,
  `integrable_phiLogPos_of_integrable`, `integrable_phiLogPos_exp_of_integrable`
* Section 6.5 (`eq:min-max`–`eq:AS`, `simulator.tex:721-748`): `abs_avgEarningsGrowth_le_sum`,
  `integrable_phiLogPos_avgEarningsGrowth`
* Section 6.5 (`lemma:sum-product`, `eq:psi-linearity`–`eq:varphi-product`,
  `simulator.tex:751-813`): `psiConcaveMajorant`, `psiConcaveMajorant_add_le`,
  `integrable_phiLogPos_iff_psiConcaveMajorant`, `phiLogPos_mul_le`, `lemma_sum_product`
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_06010

/-! ### Positive logarithm and its concave majorant (Section 6.5) -/

/-- Positive logarithm function $\varphi(x) = (\ln x)_+ = \max(\ln x, 0)$
(`simulator.tex:696`). -/
noncomputable def phiLogPos (x : ℝ) : ℝ :=
  max (Real.log x) 0

/-- Definitional unfolding of `phiLogPos`. -/
lemma phiLogPos_def : phiLogPos = fun x ↦ max (Real.log x) 0 := rfl

/-- Evaluation of `phiLogPos`. -/
@[simp, grind =]
lemma phiLogPos_apply (x : ℝ) : phiLogPos x = max (Real.log x) 0 := rfl

/-- Concave majorant $\psi(x) = x / e$ for $x \le e$ and $\psi(x) = \ln x$ for $x > e$
(`simulator.tex:773`). -/
noncomputable def psiConcaveMajorant (x : ℝ) : ℝ :=
  if x ≤ Real.exp 1 then x / Real.exp 1 else Real.log x

/-- Definitional unfolding of `psiConcaveMajorant`. -/
lemma psiConcaveMajorant_def :
    psiConcaveMajorant = fun x ↦ if x ≤ Real.exp 1 then x / Real.exp 1 else Real.log x := rfl

/-- Evaluation of `psiConcaveMajorant`. -/
@[simp, grind =]
lemma psiConcaveMajorant_apply (x : ℝ) :
    psiConcaveMajorant x = if x ≤ Real.exp 1 then x / Real.exp 1 else Real.log x := rfl

/-- Measurability of `phiLogPos`. -/
lemma measurable_phiLogPos : Measurable phiLogPos :=
  Real.measurable_log.max measurable_const

/-- Measurability of `psiConcaveMajorant`. -/
lemma measurable_psiConcaveMajorant : Measurable psiConcaveMajorant :=
  Measurable.ite measurableSet_Iic (measurable_id.div_const _) Real.measurable_log

/-! ### Real-variable inequalities for $\varphi$ and $\psi$ -/

/-- Nonnegativity of $\varphi(x)$. -/
lemma phiLogPos_nonneg (x : ℝ) : 0 ≤ phiLogPos x :=
  le_max_right _ _

/-- Monotonicity of $\varphi$ on $[0, \infty)$. -/
lemma phiLogPos_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phiLogPos x ≤ phiLogPos y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [phiLogPos_apply]
  · exact max_le_max_right 0 (Real.log_le_log hxpos hxy)

/-- $\varphi(x) = 0$ for all $x \in [0, 1]$ (`simulator.tex:768`). -/
lemma phiLogPos_eq_zero_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : phiLogPos x = 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [phiLogPos_apply]
  · exact max_eq_right (Real.log_nonpos hx0 hx1)

/-- $\varphi(x) = \ln x$ for all $x \ge 1$ (`simulator.tex:767`). -/
lemma phiLogPos_eq_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : phiLogPos x = Real.log x :=
  max_eq_left (Real.log_nonneg hx)

/-- Linear bound $\varphi(|x|) \le |x|$ for all $x \in \mathbb{R}$. -/
lemma phiLogPos_abs_le_abs (x : ℝ) : phiLogPos |x| ≤ |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [phiLogPos_apply]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    have hlog : Real.log |x| ≤ |x| := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    exact max_le hlog (abs_nonneg x)

/-- Exponential bound $\varphi(\exp(y)) \le |y|$ for all $y \in \mathbb{R}$. -/
lemma phiLogPos_exp_le_abs (y : ℝ) : phiLogPos (Real.exp y) ≤ |y| := by
  rw [phiLogPos_apply, Real.log_exp]
  exact max_le (le_abs_self y) (abs_nonneg y)

private lemma log_le_div_exp_one {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ x / Real.exp 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hdiv_pos : 0 < x / Real.exp 1 := div_pos hxpos hexp_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hxpos.ne' hexp_pos.ne', Real.log_exp] at h1
    linarith

/-- Pointwise dominance $\varphi(x) \le \psi(x)$ for all $x \ge 0$ (`simulator.tex:773`). -/
lemma phiLogPos_le_psiConcaveMajorant {x : ℝ} (hx : 0 ≤ x) :
    phiLogPos x ≤ psiConcaveMajorant x := by
  rw [phiLogPos_apply, psiConcaveMajorant_apply]
  split_ifs with hxe
  · exact max_le (log_le_div_exp_one hx) (div_nonneg hx (Real.exp_pos 1).le)
  · push Not at hxe
    have h1x : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hxe.le
    exact max_le le_rfl (Real.log_nonneg h1x)

/-- Nonnegativity of $\psi(x)$ for $x \ge 0$. -/
lemma psiConcaveMajorant_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiConcaveMajorant x :=
  le_trans (phiLogPos_nonneg x) (phiLogPos_le_psiConcaveMajorant hx)

/-- Upper bound $\psi(x) \le \varphi(x) + 1$ for all $x \in \mathbb{R}$. -/
lemma psiConcaveMajorant_le_phiLogPos_add_one (x : ℝ) :
    psiConcaveMajorant x ≤ phiLogPos x + 1 := by
  rw [phiLogPos_apply, psiConcaveMajorant_apply]
  split_ifs with hxe
  · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hdiv : x / Real.exp 1 ≤ 1 := (div_le_one hexp_pos).mpr hxe
    linarith [le_max_right (Real.log x) 0]
  · linarith [le_max_left (Real.log x) 0]

/-- Monotonicity of $\psi$ on $[0, \infty)$. -/
lemma psiConcaveMajorant_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    psiConcaveMajorant x ≤ psiConcaveMajorant y := by
  have hy : 0 ≤ y := le_trans hx hxy
  rw [psiConcaveMajorant_apply, psiConcaveMajorant_apply]
  split_ifs with hxe hye hye
  · exact div_le_div_of_nonneg_right hxy (Real.exp_pos 1).le
  · push Not at hye
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : x / Real.exp 1 ≤ 1 := (div_le_one hexp_pos).mpr hxe
    have h2 : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log hexp_pos hye.le
    exact le_trans h1 h2
  · exfalso
    exact hxe (le_trans hxy hye)
  · push Not at hxe
    exact Real.log_le_log (lt_trans (Real.exp_pos 1) hxe) hxy

private lemma log_add_le_log_add_div_exp {x y : ℝ} (hx : Real.exp 1 < x) (hy : 0 ≤ y) :
    Real.log (x + y) ≤ Real.log x + y / Real.exp 1 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hx_pos : 0 < x := lt_trans hexp_pos hx
  have hxy_pos : 0 < x + y := by linarith
  have hdiv_pos : 0 < (x + y) / x := div_pos hxy_pos hx_pos
  have hlog : Real.log ((x + y) / x) ≤ y / x := by
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have h2 : (x + y) / x - 1 = y / x := by
      field_simp [hx_pos.ne']
      ring
    linarith
  rw [Real.log_div hxy_pos.ne' hx_pos.ne'] at hlog
  have hdiv_le : y / x ≤ y / Real.exp 1 :=
    div_le_div_of_nonneg_left hy hexp_pos hx.le
  linarith

/-- Subadditivity of the concave majorant $\psi(x + y) \le \psi(x) + \psi(y)$ for $x, y \ge 0$
(`eq:psi-linearity`, `simulator.tex:782`). -/
theorem psiConcaveMajorant_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    psiConcaveMajorant (x + y) ≤ psiConcaveMajorant x + psiConcaveMajorant y := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  by_cases hxye : x + y ≤ Real.exp 1
  · have hxe : x ≤ Real.exp 1 := by linarith
    have hye : y ≤ Real.exp 1 := by linarith
    simp only [psiConcaveMajorant_apply, hxye, hxe, hye, ↓reduceIte]
    ring_nf
    exact le_rfl
  · push Not at hxye
    rw [psiConcaveMajorant_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hxye)]
    by_cases hxe : x ≤ Real.exp 1
    · by_cases hye : y ≤ Real.exp 1
      · simp only [psiConcaveMajorant_apply, hxe, hye, ↓reduceIte]
        have h1 := log_le_div_exp_one hxy
        have h2 : (x + y) / Real.exp 1 = x / Real.exp 1 + y / Real.exp 1 := by ring
        linarith
      · push Not at hye
        simp only [psiConcaveMajorant_apply, hxe, not_le.mpr hye, ↓reduceIte]
        rw [add_comm x y, add_comm (x / Real.exp 1) (Real.log y)]
        exact log_add_le_log_add_div_exp hye hx
    · push Not at hxe
      by_cases hye : y ≤ Real.exp 1
      · simp only [psiConcaveMajorant_apply, not_le.mpr hxe, hye, ↓reduceIte]
        exact log_add_le_log_add_div_exp hxe hy
      · push Not at hye
        simp only [psiConcaveMajorant_apply, not_le.mpr hxe, not_le.mpr hye, ↓reduceIte]
        have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hx2 : (2 : ℝ) ≤ x := by linarith
        have hy2 : (2 : ℝ) ≤ y := by linarith
        have hsum_le_mul : x + y ≤ x * y := by nlinarith
        have hx_pos : 0 < x := by linarith
        have hy_pos : 0 < y := by linarith
        rw [← Real.log_mul hx_pos.ne' hy_pos.ne']
        exact Real.log_le_log (add_pos hx_pos hy_pos) hsum_le_mul

/-- Subadditivity of $\varphi$ under multiplication: $\varphi(xy) \le \varphi(x) + \varphi(y)$
for $x, y \ge 0$ (`eq:varphi-product`, `simulator.tex:797`). -/
theorem phiLogPos_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phiLogPos (x * y) ≤ phiLogPos x + phiLogPos y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [phiLogPos_apply]
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [phiLogPos_apply]
    · simp only [phiLogPos_apply]
      rw [Real.log_mul hxpos.ne' hypos.ne']
      refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      exact add_le_add (le_max_left _ _) (le_max_left _ _)

/-! ### Deterministic bound on averaged earnings growth (Section 6.5) -/

/-- For positive earnings $E(s) > 0$ and $L \ge 1$, the trailing $L$-period averaged log-earnings
growth satisfies $|\overline{G}(t)| \le \sum_{k=0}^{L-1} |G(t - k)|$ (`eq:x-y`, `eq:AS`,
`simulator.tex:737-742`). -/
theorem abs_avgEarningsGrowth_le_sum {L : ℕ} (hL : 1 ≤ L) {E : ℤ → ℝ} (hE : ∀ s, 0 < E s)
    (t : ℤ) :
    |avgEarningsGrowth L E t| ≤ ∑ k ∈ Finset.range L, |earningsGrowth E (t - (k : ℤ))| := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  set S1 : ℝ := ∑ s ∈ Finset.range L, E (t - (s : ℤ))
  set S0 : ℝ := ∑ s ∈ Finset.range L, E (t - 1 - (s : ℤ))
  let B : ℝ := ∑ k ∈ Finset.range L, |earningsGrowth E (t - (k : ℤ))|
  have hS1_pos : 0 < S1 := Finset.sum_pos (fun s _ ↦ hE _) hne
  have hS0_pos : 0 < S0 := Finset.sum_pos (fun s _ ↦ hE _) hne
  have havg : avgEarningsGrowth L E t = Real.log S1 - Real.log S0 := by
    simp only [avgEarningsGrowth_apply, trailingAvgEarnings_apply]
    rw [Real.log_mul (inv_ne_zero hL_pos.ne') hS1_pos.ne',
      Real.log_mul (inv_ne_zero hL_pos.ne') hS0_pos.ne']
    ring
  have hterm_lower : ∀ s ∈ Finset.range L,
      Real.exp (-B) * E (t - 1 - (s : ℤ)) ≤ E (t - (s : ℤ)) := by
    intro s hs
    have hGs : earningsGrowth E (t - (s : ℤ)) =
        Real.log (E (t - (s : ℤ))) - Real.log (E (t - 1 - (s : ℤ))) := by
      simp only [earningsGrowth_apply]
      ring_nf
    have h_abs : |earningsGrowth E (t - (s : ℤ))| ≤ B := by
      dsimp only [B]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ |earningsGrowth E (t - (k : ℤ))|)
        (fun k _ ↦ abs_nonneg _) hs
    have h_ge : -B ≤ earningsGrowth E (t - (s : ℤ)) := (abs_le.mp h_abs).1
    have h_exp : Real.exp (-B) ≤ Real.exp (earningsGrowth E (t - (s : ℤ))) :=
      Real.exp_le_exp.mpr h_ge
    have h_id : Real.exp (earningsGrowth E (t - (s : ℤ))) * E (t - 1 - (s : ℤ)) =
        E (t - (s : ℤ)) := by
      rw [hGs, Real.exp_sub, Real.exp_log (hE _), Real.exp_log (hE _)]
      exact div_mul_cancel₀ _ (hE _).ne'
    calc
      Real.exp (-B) * E (t - 1 - (s : ℤ))
          ≤ Real.exp (earningsGrowth E (t - (s : ℤ))) * E (t - 1 - (s : ℤ)) :=
        mul_le_mul_of_nonneg_right h_exp (hE _).le
      _ = E (t - (s : ℤ)) := h_id
  have hterm_upper : ∀ s ∈ Finset.range L,
      E (t - (s : ℤ)) ≤ Real.exp B * E (t - 1 - (s : ℤ)) := by
    intro s hs
    have hGs : earningsGrowth E (t - (s : ℤ)) =
        Real.log (E (t - (s : ℤ))) - Real.log (E (t - 1 - (s : ℤ))) := by
      simp only [earningsGrowth_apply]
      ring_nf
    have h_abs : |earningsGrowth E (t - (s : ℤ))| ≤ B := by
      dsimp only [B]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ |earningsGrowth E (t - (k : ℤ))|)
        (fun k _ ↦ abs_nonneg _) hs
    have h_le : earningsGrowth E (t - (s : ℤ)) ≤ B := (abs_le.mp h_abs).2
    have h_exp : Real.exp (earningsGrowth E (t - (s : ℤ))) ≤ Real.exp B :=
      Real.exp_le_exp.mpr h_le
    have h_id : Real.exp (earningsGrowth E (t - (s : ℤ))) * E (t - 1 - (s : ℤ)) =
        E (t - (s : ℤ)) := by
      rw [hGs, Real.exp_sub, Real.exp_log (hE _), Real.exp_log (hE _)]
      exact div_mul_cancel₀ _ (hE _).ne'
    calc
      E (t - (s : ℤ))
          = Real.exp (earningsGrowth E (t - (s : ℤ))) * E (t - 1 - (s : ℤ)) := h_id.symm
      _ ≤ Real.exp B * E (t - 1 - (s : ℤ)) :=
        mul_le_mul_of_nonneg_right h_exp (hE _).le
  have hS_lower : Real.exp (-B) * S0 ≤ S1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_lower
  have hS_upper : S1 ≤ Real.exp B * S0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_upper
  have hlog_lower : -B ≤ Real.log S1 - Real.log S0 := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hS0_pos) hS_lower
    rw [Real.log_mul (Real.exp_ne_zero _) hS0_pos.ne', Real.log_exp] at h1
    linarith
  have hlog_upper : Real.log S1 - Real.log S0 ≤ B := by
    have h1 := Real.log_le_log hS1_pos hS_upper
    rw [Real.log_mul (Real.exp_ne_zero _) hS0_pos.ne', Real.log_exp] at h1
    linarith
  rw [havg]
  exact abs_le.mpr ⟨hlog_lower, hlog_upper⟩

/-! ### Integrability of positive logarithmic moments (`lemma:sum-product`, Section 6.5) -/

/-- Any integrable real random variable satisfies $\mathbb{E}[\varphi(|X|)] < \infty$
(`eq:X-log`, `simulator.tex:699`). -/
theorem integrable_phiLogPos_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) :
    Integrable (fun ω ↦ phiLogPos |X ω|) μ := by
  refine hX.norm.mono' ?_ ?_
  · exact (measurable_phiLogPos.comp_aemeasurable hX.aemeasurable.norm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (phiLogPos_nonneg _), Real.norm_eq_abs]
    exact phiLogPos_abs_le_abs (X ω)

/-- Any integrable real random variable $Y$ satisfies $\mathbb{E}[\varphi(\exp(Y))] < \infty$
(`eq:ar-varphi`, `simulator.tex:711`). -/
theorem integrable_phiLogPos_exp_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Integrable Y μ) :
    Integrable (fun ω ↦ phiLogPos (Real.exp (Y ω))) μ := by
  refine hY.norm.mono' ?_ ?_
  · exact (measurable_phiLogPos.comp_aemeasurable hY.aemeasurable.exp).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (phiLogPos_nonneg _), Real.norm_eq_abs]
    exact phiLogPos_exp_le_abs (Y ω)

/-- On a probability space, $\mathbb{E}[\varphi(|X|)] < \infty$ if and only if
$\mathbb{E}[\psi(|X|)] < \infty$ (`eq:phi-psi`, `simulator.tex:787`). -/
theorem integrable_phiLogPos_iff_psiConcaveMajorant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    Integrable (fun ω ↦ phiLogPos |X ω|) μ ↔
      Integrable (fun ω ↦ psiConcaveMajorant |X ω|) μ := by
  constructor
  · intro hphi
    refine (hphi.add (integrable_const (1 : ℝ))).mono' ?_ ?_
    · exact (measurable_psiConcaveMajorant.comp_aemeasurable
        hX.aemeasurable.norm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (psiConcaveMajorant_nonneg (abs_nonneg _))]
      exact psiConcaveMajorant_le_phiLogPos_add_one _
  · intro hpsi
    refine hpsi.mono' ?_ ?_
    · exact (measurable_phiLogPos.comp_aemeasurable hX.aemeasurable.norm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (phiLogPos_nonneg _)]
      exact phiLogPos_le_psiConcaveMajorant (abs_nonneg _)

/-- **Lemma 1** (`lemma:sum-product`, `simulator.tex:751-761`): if $X$ and $Y$ are real random
variables on a probability space with $\mathbb{E}[\varphi(|X|)] < \infty$ and
$\mathbb{E}[\varphi(|Y|)] < \infty$, then $\mathbb{E}[\varphi(|X + Y|)] < \infty$ and
$\mathbb{E}[\varphi(|X Y|)] < \infty$. -/
theorem lemma_sum_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX : Integrable (fun ω ↦ phiLogPos |X ω|) μ)
    (hY : Integrable (fun ω ↦ phiLogPos |Y ω|) μ) :
    Integrable (fun ω ↦ phiLogPos |X ω + Y ω|) μ ∧
      Integrable (fun ω ↦ phiLogPos |X ω * Y ω|) μ := by
  refine ⟨?_, ?_⟩
  · have hX_psi := (integrable_phiLogPos_iff_psiConcaveMajorant hX_meas).mp hX
    have hY_psi := (integrable_phiLogPos_iff_psiConcaveMajorant hY_meas).mp hY
    have hsum_psi : Integrable (fun ω ↦ psiConcaveMajorant |X ω + Y ω|) μ := by
      refine (hX_psi.add hY_psi).mono' ?_ ?_
      · exact (measurable_psiConcaveMajorant.comp_aemeasurable
          (hX_meas.add hY_meas).aemeasurable.norm).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_of_nonneg (psiConcaveMajorant_nonneg (abs_nonneg _))]
        exact le_trans
          (psiConcaveMajorant_le_of_le (abs_nonneg _) (abs_add_le (X ω) (Y ω)))
          (psiConcaveMajorant_add_le (abs_nonneg _) (abs_nonneg _))
    exact (integrable_phiLogPos_iff_psiConcaveMajorant (hX_meas.add hY_meas)).mpr hsum_psi
  · refine (hX.add hY).mono' ?_ ?_
    · exact (measurable_phiLogPos.comp_aemeasurable
        (hX_meas.mul hY_meas).aemeasurable.norm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (phiLogPos_nonneg _), abs_mul]
      exact phiLogPos_mul_le (abs_nonneg _) (abs_nonneg _)

/-- Closure of $\mathbb{E}[\varphi(|X|)] < \infty$ under deterministic scalar multiplication. -/
theorem integrable_phiLogPos_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ} {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ)
    (hX : Integrable (fun ω ↦ phiLogPos |X ω|) μ) :
    Integrable (fun ω ↦ phiLogPos |c * X ω|) μ :=
  (lemma_sum_product aestronglyMeasurable_const hX_meas
    (integrable_phiLogPos_of_integrable (integrable_const c)) hX).2

private lemma aestronglyMeasurable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {X : ι → Ω → ℝ}
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [aestronglyMeasurable_const]
  | insert a s ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [h_eq]
    exact (hX_meas a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hX_meas i (Finset.mem_insert_of_mem hi))

/-- Closure of $\mathbb{E}[\varphi(|X|)] < \infty$ under finite sums. -/
theorem integrable_phiLogPos_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) {X : ι → Ω → ℝ}
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX : ∀ i ∈ s, Integrable (fun ω ↦ phiLogPos |X i ω|) μ) :
    Integrable (fun ω ↦ phiLogPos |∑ i ∈ s, X i ω|) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [phiLogPos_apply]
  | insert a s ha ih =>
    have h_eq : (fun ω ↦ phiLogPos |∑ i ∈ insert a s, X i ω|) =
        fun ω ↦ phiLogPos |X a ω + ∑ i ∈ s, X i ω| := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [h_eq]
    have ha_meas := hX_meas a (Finset.mem_insert_self a s)
    have ha_int := hX a (Finset.mem_insert_self a s)
    have hs_meas := aestronglyMeasurable_finset_sum s fun i hi ↦
      hX_meas i (Finset.mem_insert_of_mem hi)
    have hs_int := ih (fun i hi ↦ hX_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))
    exact (lemma_sum_product ha_meas hs_meas ha_int hs_int).1

/-- Integrability of $\varphi(|\overline{G}(t)|)$ from integrability of $\varphi(|G(t - k)|)$ for
$k = 0, \dots, L - 1$ (`eq:G`, `simulator.tex:718-748`). -/
theorem integrable_phiLogPos_avgEarningsGrowth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℕ} (hL : 1 ≤ L) {E : ℤ → Ω → ℝ}
    (hE_pos : ∀ s, ∀ᵐ ω ∂μ, 0 < E s ω)
    (hE_meas : ∀ s, AEStronglyMeasurable (E s) μ)
    (t : ℤ)
    (hG : ∀ k ∈ Finset.range L,
      Integrable (fun ω ↦ phiLogPos |earningsGrowth (fun s ↦ E s ω) (t - (k : ℤ))|) μ) :
    Integrable (fun ω ↦ phiLogPos |avgEarningsGrowth L (fun s ↦ E s ω) t|) μ := by
  have hsum_int : Integrable (fun ω ↦
      phiLogPos (abs (∑ k ∈ Finset.range L, |earningsGrowth (fun s ↦ E s ω) (t - (k : ℤ))|)))
      μ := by
    refine integrable_phiLogPos_sum (Finset.range L) ?_ ?_
    · intro k _
      have hm1 : AEStronglyMeasurable (fun ω ↦ Real.log (E (t - (k : ℤ)) ω)) μ :=
        (hE_meas (t - (k : ℤ))).aemeasurable.log.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun ω ↦ Real.log (E (t - (k : ℤ) - 1) ω)) μ :=
        (hE_meas (t - (k : ℤ) - 1)).aemeasurable.log.aestronglyMeasurable
      simpa [earningsGrowth_apply] using (hm1.sub hm2).norm
    · intro k hk
      simpa [abs_abs] using hG k hk
  have hall_pos : ∀ᵐ ω ∂μ, ∀ s, 0 < E s ω := ae_all_iff.mpr hE_pos
  have hmeas_avg :
      AEStronglyMeasurable (fun ω ↦ phiLogPos |avgEarningsGrowth L (fun s ↦ E s ω) t|) μ := by
    have hm_sum1 : AEStronglyMeasurable
        (fun ω ↦ (L : ℝ)⁻¹ * ∑ s ∈ Finset.range L, E (t - (s : ℤ)) ω) μ :=
      (aestronglyMeasurable_finset_sum (Finset.range L) fun s _ ↦ hE_meas _).const_mul _
    have hm_sum0 : AEStronglyMeasurable
        (fun ω ↦ (L : ℝ)⁻¹ * ∑ s ∈ Finset.range L, E (t - 1 - (s : ℤ)) ω) μ :=
      (aestronglyMeasurable_finset_sum (Finset.range L) fun s _ ↦ hE_meas _).const_mul _
    have hm_avg : AEStronglyMeasurable (fun ω ↦ avgEarningsGrowth L (fun s ↦ E s ω) t) μ := by
      simp only [avgEarningsGrowth_apply, trailingAvgEarnings_apply]
      exact hm_sum1.aemeasurable.log.aestronglyMeasurable.sub
        hm_sum0.aemeasurable.log.aestronglyMeasurable
    exact (measurable_phiLogPos.comp_aemeasurable hm_avg.aemeasurable.norm).aestronglyMeasurable
  refine hsum_int.mono' hmeas_avg ?_
  filter_upwards [hall_pos] with ω hω
  rw [Real.norm_of_nonneg (phiLogPos_nonneg _)]
  have hbound := abs_avgEarningsGrowth_le_sum hL hω t
  have hnonneg_sum :
      0 ≤ ∑ k ∈ Finset.range L, |earningsGrowth (fun s ↦ E s ω) (t - (k : ℤ))| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  rw [abs_of_nonneg hnonneg_sum]
  exact phiLogPos_le_of_le (abs_nonneg _) hbound

end Papers.arxiv_2508_06010
