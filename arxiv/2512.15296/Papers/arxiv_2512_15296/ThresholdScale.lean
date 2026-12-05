module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ControlledSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zvonkin Scale Transformation, Smooth Decomposition, and Regularization

This module develops the one-dimensional Zvonkin scale transformation and smooth regularization
machinery used to establish strong existence for the discontinuous-drift threshold feedback SDE
in Section 3.2 of Ceci and Semerari (`arXiv:2512.15296v1`):

1. **Zvonkin scale transformation (`zvonkinScale`, `zvonkinScaleDeriv`, `zvonkinInv`)**:
   a globally `C^1`, bi-Lipschitz homeomorphism `S(y)` with `1 ≤ S'(y) ≤ 1 + K` that removes the
   drift discontinuity at `y = 0`.
2. **Smooth decomposition (`zvonkinH`, `zvonkinHDeriv`, `zvonkinHDeriv2`)**:
   splitting `S⁻¹(z) = H(z) - (K / 2) * z * |z|` where `H ∈ C^2(ℝ)` satisfies `|H''(z)| ≤ K`.
3. **Transformed SDE coefficients (`zvonkinBaseDrift`, `zvonkinTildeDrift`, `zvonkinTildeDiff`)**:
   globally Lipschitz coefficients `b̃(z)` and `σ̃(z)` satisfying
   `IsLipschitzBrownianSDECoeff_zvonkin`.
4. **Hyperbolic regularization (`rhoReg`, `rhoRegDeriv`, `rhoRegDeriv2`)**:
   the `C^2` approximation `ρ_ε(z) = z √(z² + ε²)` of `z |z|` together with uniform error bounds
   and pointwise second-derivative limits as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2512_15296.zvonkinScale`, `Papers.arxiv_2512_15296.zvonkinInv`
* `Papers.arxiv_2512_15296.zvonkinH`, `Papers.arxiv_2512_15296.contDiff_zvonkinH`
* `Papers.arxiv_2512_15296.zvonkinTildeDrift`, `Papers.arxiv_2512_15296.zvonkinTildeDiff`
* `Papers.arxiv_2512_15296.isLipschitzBrownianSDECoeff_zvonkin`
* `Papers.arxiv_2512_15296.rhoReg`, `Papers.arxiv_2512_15296.contDiff_rhoReg`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Section 3.2, Theorem 3.6 / feedback admissibility preliminaries.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Zvonkin scale transformation and its inverse -/

/-- Zvonkin scale transform `S_K(y)` removing the drift jump at `y = 0`. -/
def zvonkinScale (K y : ℝ) : ℝ :=
  if y ≤ 0 then (1 + K) * y - K * (Real.exp y - 1)
  else (1 + K) * y + K * (Real.exp (-y) - 1)

/-- Unfolding lemma for `zvonkinScale`. -/
theorem zvonkinScale_def (K y : ℝ) :
    zvonkinScale K y =
      if y ≤ 0 then (1 + K) * y - K * (Real.exp y - 1)
      else (1 + K) * y + K * (Real.exp (-y) - 1) := by rfl

/-- Derivative `S_K'(y) = 1 + K (1 - e^{-|y|})` of `zvonkinScale K`. -/
def zvonkinScaleDeriv (K y : ℝ) : ℝ :=
  1 + K * (1 - Real.exp (-|y|))

/-- Unfolding lemma for `zvonkinScaleDeriv`. -/
theorem zvonkinScaleDeriv_def (K y : ℝ) :
    zvonkinScaleDeriv K y = 1 + K * (1 - Real.exp (-|y|)) := by rfl

/-- Value of `zvonkinScale` at the origin. -/
theorem zvonkinScale_zero (K : ℝ) : zvonkinScale K 0 = 0 := by
  simp [zvonkinScale]

private lemma zvonkinScale_of_nonpos (K : ℝ) {y : ℝ} (hy : y ≤ 0) :
    zvonkinScale K y = (1 + K) * y - K * (Real.exp y - 1) := by
  simp [zvonkinScale, hy]

private lemma zvonkinScale_of_nonneg (K : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    zvonkinScale K y = (1 + K) * y + K * (Real.exp (-y) - 1) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [zvonkinScale]
  · simp [zvonkinScale, hpos.not_ge]

/-- Lower bound `1 ≤ zvonkinScaleDeriv K y` for `K > 0`. -/
theorem one_le_zvonkinScaleDeriv {K : ℝ} (hK : 0 < K) (y : ℝ) :
    1 ≤ zvonkinScaleDeriv K y := by
  have hexp : Real.exp (-|y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))
  have hmul : 0 ≤ K * (1 - Real.exp (-|y|)) := mul_nonneg hK.le (sub_nonneg.mpr hexp)
  dsimp [zvonkinScaleDeriv]
  linarith

/-- Upper bound `zvonkinScaleDeriv K y ≤ 1 + K` for `K > 0`. -/
theorem zvonkinScaleDeriv_le {K : ℝ} (hK : 0 < K) (y : ℝ) :
    zvonkinScaleDeriv K y ≤ 1 + K := by
  have hexp : 0 ≤ Real.exp (-|y|) := (Real.exp_pos _).le
  have hle : 1 - Real.exp (-|y|) ≤ 1 := by linarith
  have hmul : K * (1 - Real.exp (-|y|)) ≤ K := by nlinarith
  dsimp [zvonkinScaleDeriv]
  linarith

/-- Strict positivity of `zvonkinScaleDeriv K y` for `K > 0`. -/
theorem zvonkinScaleDeriv_pos {K : ℝ} (hK : 0 < K) (y : ℝ) :
    0 < zvonkinScaleDeriv K y :=
  lt_of_lt_of_le zero_lt_one (one_le_zvonkinScaleDeriv hK y)

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (Real.exp (-u)), abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  have hsub_nonneg : 0 ≤ Real.exp (-u) - Real.exp (-v) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))
  rw [abs_of_nonneg hsub_nonneg, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (u - v)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have h1 : 1 - Real.exp (u - v) ≤ v - u := by
    linarith [Real.add_one_le_exp (u - v)]
  have h1_nonneg : 0 ≤ 1 - Real.exp (u - v) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr huv))
  rw [hfac]
  calc Real.exp (-u) * (1 - Real.exp (u - v))
      ≤ 1 * (1 - Real.exp (u - v)) := mul_le_mul_of_nonneg_right hexp_le1 h1_nonneg
    _ ≤ v - u := by linarith

private lemma abs_zvonkinScaleDeriv_sub_le {K : ℝ} (hK : 0 ≤ K) (y₁ y₂ : ℝ) :
    |zvonkinScaleDeriv K y₁ - zvonkinScaleDeriv K y₂| ≤ K * |y₁ - y₂| := by
  have heq : zvonkinScaleDeriv K y₁ - zvonkinScaleDeriv K y₂ =
      -K * (Real.exp (-|y₁|) - Real.exp (-|y₂|)) := by
    dsimp [zvonkinScaleDeriv]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left
    ((abs_exp_neg_sub_exp_neg_le (abs_nonneg y₁) (abs_nonneg y₂)).trans
      (abs_abs_sub_abs_le_abs_sub y₁ y₂)) hK

/-- Continuity of `zvonkinScaleDeriv K`. -/
theorem continuous_zvonkinScaleDeriv (K : ℝ) : Continuous (zvonkinScaleDeriv K) := by
  unfold zvonkinScaleDeriv
  fun_prop

private lemma hasDerivAt_zvonkinScale (K y : ℝ) :
    HasDerivAt (zvonkinScale K) (zvonkinScaleDeriv K y) y := by
  have h1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + K) * s) (1 + K) t := by
    simpa using (hasDerivAt_id t).const_mul (1 + K)
  have hL (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + K) * s - K * (Real.exp s - 1))
      ((1 + K) - K * Real.exp t) t :=
    ((h1 t).fun_sub (((Real.hasDerivAt_exp t).sub_const 1).const_mul K)).congr_deriv (by ring)
  have hR (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + K) * s + K * (Real.exp (-s) - 1))
      ((1 + K) - K * Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact ((h1 t).fun_add ((hexp.sub_const 1).const_mul K)).congr_deriv (by ring)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine ((hL y).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_lt_nhds hy] with t ht; exact zvonkinScale_of_nonpos K ht.le
    · dsimp [zvonkinScaleDeriv]; rw [abs_of_neg hy, neg_neg]; ring
  · have hw1 : HasDerivWithinAt (zvonkinScale K) 1 (Iic 0) 0 :=
      ((hL 0).congr_deriv (by simp)).hasDerivWithinAt.congr
        (fun t ht ↦ zvonkinScale_of_nonpos K ht) (by simp [zvonkinScale])
    have hw2 : HasDerivWithinAt (zvonkinScale K) 1 (Ici 0) 0 :=
      ((hR 0).congr_deriv (by simp)).hasDerivWithinAt.congr
        (fun t ht ↦ zvonkinScale_of_nonneg K ht) (by simp [zvonkinScale])
    have hu := hw1.union hw2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [zvonkinScaleDeriv] using hu
  · refine ((hR y).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_gt_nhds hy] with t ht; exact zvonkinScale_of_nonneg K ht.le
    · dsimp [zvonkinScaleDeriv]; rw [abs_of_pos hy]; ring

private lemma continuous_zvonkinScale (K : ℝ) : Continuous (zvonkinScale K) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_zvonkinScale K y).continuousAt

private lemma hasDerivAt_zvonkinScaleDeriv_neg (K : ℝ) {y : ℝ} (hy : y < 0) :
    HasDerivAt (zvonkinScaleDeriv K) (-K * Real.exp y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + K * (1 - Real.exp t)) (-K * Real.exp y) y :=
    (((Real.hasDerivAt_exp y).const_sub 1).const_mul K |>.const_add 1).congr_deriv (by ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hy] with t ht
  dsimp [zvonkinScaleDeriv]
  rw [abs_of_neg ht, neg_neg]

private lemma hasDerivAt_zvonkinScaleDeriv_pos (K : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (zvonkinScaleDeriv K) (K * Real.exp (-y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + K * (1 - Real.exp (-t))) (K * Real.exp (-y)) y := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
      show HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y
      exact ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
    exact ((hexp.const_sub 1).const_mul K |>.const_add 1).congr_deriv (by ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with t ht
  dsimp [zvonkinScaleDeriv]
  rw [abs_of_pos ht]

private lemma sub_le_zvonkinScale_sub {K : ℝ} (hK : 0 < K) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    y₂ - y₁ ≤ zvonkinScale K y₂ - zvonkinScale K y₁ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (zvonkinScale K) (zvonkinScaleDeriv K) hlt
    (continuous_zvonkinScale K).continuousOn (fun t _ ↦ hasDerivAt_zvonkinScale K t)
  have hdiff : 0 < y₂ - y₁ := sub_pos.mpr hlt
  rw [eq_div_iff hdiff.ne'] at hc
  have h1 : 1 ≤ zvonkinScaleDeriv K c := one_le_zvonkinScaleDeriv hK c
  nlinarith

private lemma strictMono_zvonkinScale {K : ℝ} (hK : 0 < K) : StrictMono (zvonkinScale K) := by
  intro y₁ y₂ hlt
  have h := sub_le_zvonkinScale_sub hK hlt.le
  linarith

private lemma surjective_zvonkinScale {K : ℝ} (hK : 0 < K) :
    Function.Surjective (zvonkinScale K) := by
  have htop : Tendsto (zvonkinScale K) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simpa [zvonkinScale_zero] using sub_le_zvonkinScale_sub hK hy
  have hbot : Tendsto (zvonkinScale K) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have h := sub_le_zvonkinScale_sub hK hy
    rw [zvonkinScale_zero] at h
    change zvonkinScale K y ≤ y; linarith
  exact (continuous_zvonkinScale K).surjective htop hbot

/-- Inverse `S_K⁻¹` of the Zvonkin scale transformation `zvonkinScale K`. -/
def zvonkinInv (K z : ℝ) : ℝ :=
  Function.invFun (zvonkinScale K) z

/-- Unfolding lemma for `zvonkinInv`. -/
theorem zvonkinInv_def (K z : ℝ) :
    zvonkinInv K z = Function.invFun (zvonkinScale K) z := by rfl

/-- Right-inverse identity `S_K(S_K⁻¹(z)) = z` for `K > 0`. -/
theorem zvonkinScale_zvonkinInv {K : ℝ} (hK : 0 < K) (z : ℝ) :
    zvonkinScale K (zvonkinInv K z) = z :=
  Function.invFun_eq (surjective_zvonkinScale hK z)

/-- Left-inverse identity `S_K⁻¹(S_K(y)) = y` for `K > 0`. -/
theorem zvonkinInv_zvonkinScale {K : ℝ} (hK : 0 < K) (y : ℝ) :
    zvonkinInv K (zvonkinScale K y) = y :=
  (strictMono_zvonkinScale hK).injective (zvonkinScale_zvonkinInv hK (zvonkinScale K y))

/-- Value of `zvonkinInv` at the origin for `K > 0`. -/
theorem zvonkinInv_zero {K : ℝ} (hK : 0 < K) : zvonkinInv K 0 = 0 := by
  calc zvonkinInv K 0 = zvonkinInv K (zvonkinScale K 0) := by rw [zvonkinScale_zero]
    _ = 0 := zvonkinInv_zvonkinScale hK 0

private lemma strictMono_zvonkinInv {K : ℝ} (hK : 0 < K) : StrictMono (zvonkinInv K) := by
  intro z₁ z₂ hlt
  by_contra hnot
  have hle : zvonkinInv K z₂ ≤ zvonkinInv K z₁ := le_of_not_gt hnot
  have hmon := (strictMono_zvonkinScale hK).monotone hle
  rw [zvonkinScale_zvonkinInv hK, zvonkinScale_zvonkinInv hK] at hmon
  linarith

/-- Sign-preservation `S_K⁻¹(z) ≤ 0 ↔ z ≤ 0` for `K > 0`. -/
theorem zvonkinInv_nonpos_iff {K : ℝ} (hK : 0 < K) (z : ℝ) :
    zvonkinInv K z ≤ 0 ↔ z ≤ 0 := by
  rw [← zvonkinInv_zero hK, (strictMono_zvonkinInv hK).le_iff_le, zvonkinInv_zero hK]

/-- Sign-preservation `0 < S_K⁻¹(z) ↔ 0 < z` for `K > 0`. -/
theorem zvonkinInv_pos_iff {K : ℝ} (hK : 0 < K) (z : ℝ) :
    0 < zvonkinInv K z ↔ 0 < z := by
  rw [← not_le, ← not_le, zvonkinInv_nonpos_iff hK]

/-- Sign-preservation `S_K⁻¹(z) < 0 ↔ z < 0` for `K > 0`. -/
theorem zvonkinInv_neg_iff {K : ℝ} (hK : 0 < K) (z : ℝ) :
    zvonkinInv K z < 0 ↔ z < 0 := by
  rw [← zvonkinInv_zero hK, (strictMono_zvonkinInv hK).lt_iff_lt, zvonkinInv_zero hK]

/-- Global `1`-Lipschitz bound `|S_K⁻¹(z₁) - S_K⁻¹(z₂)| ≤ |z₁ - z₂|` for `K > 0`. -/
theorem abs_zvonkinInv_sub_le {K : ℝ} (hK : 0 < K) (z₁ z₂ : ℝ) :
    |zvonkinInv K z₁ - zvonkinInv K z₂| ≤ |z₁ - z₂| := by
  wlog hz : z₁ ≤ z₂ generalizing z₁ z₂
  · rw [abs_sub_comm (zvonkinInv K z₁), abs_sub_comm z₁ z₂]
    exact this z₂ z₁ (le_of_not_ge hz)
  have hy : zvonkinInv K z₁ ≤ zvonkinInv K z₂ := (strictMono_zvonkinInv hK).monotone hz
  have h := sub_le_zvonkinScale_sub hK hy
  rw [zvonkinScale_zvonkinInv hK, zvonkinScale_zvonkinInv hK] at h
  rw [abs_sub_comm (zvonkinInv K z₁), abs_sub_comm z₁ z₂,
    abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hz)]
  exact h

/-- Continuity of `zvonkinInv K` for `K > 0`. -/
theorem continuous_zvonkinInv {K : ℝ} (hK : 0 < K) : Continuous (zvonkinInv K) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  exact (abs_zvonkinInv_sub_le hK z z₀).trans_lt hz

private lemma hasDerivAt_zvonkinInv {K : ℝ} (hK : 0 < K) (z : ℝ) :
    HasDerivAt (zvonkinInv K) (1 / zvonkinScaleDeriv K (zvonkinInv K z)) z := by
  have hS := hasDerivAt_zvonkinScale K (zvonkinInv K z)
  have hne : zvonkinScaleDeriv K (zvonkinInv K z) ≠ 0 := (zvonkinScaleDeriv_pos hK _).ne'
  have hcont := (continuous_zvonkinInv hK).continuousAt (x := z)
  have hinv := hS.of_local_left_inverse hcont hne (.of_forall fun w ↦ zvonkinScale_zvonkinInv hK w)
  simpa [one_div] using hinv

private lemma hasDerivAt_mul_abs (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |z|) z := by
  have hsq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s * s) (2 * t) t :=
    ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).congr_deriv (by simp; ring)
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine ((hsq z).fun_neg.congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_neg hz]; ring)
    filter_upwards [eventually_lt_nhds hz] with t ht; rw [abs_of_neg ht]; ring
  · have hw1 : HasDerivWithinAt (fun t : ℝ ↦ t * |t|) 0 (Iic 0) 0 :=
      ((hsq 0).fun_neg.congr_deriv (by simp)).hasDerivWithinAt.congr
        (fun t ht ↦ by rw [abs_of_nonpos ht]; ring) (by norm_num)
    have hw2 : HasDerivWithinAt (fun t : ℝ ↦ t * |t|) 0 (Ici 0) 0 :=
      ((hsq 0).congr_deriv (by simp)).hasDerivWithinAt.congr
        (fun t ht ↦ by rw [abs_of_nonneg ht]) (by norm_num)
    have hu := hw1.union hw2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa using hu
  · refine ((hsq z).congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_pos hz])
    filter_upwards [eventually_gt_nhds hz] with t ht; rw [abs_of_pos ht]

/-! ### 2. Globally `C^2` decomposition `H(z) = S_K⁻¹(z) + (K / 2) z |z|` -/

/-- Smooth component `H_K(z) = S_K⁻¹(z) + (K / 2) z |z|` of `zvonkinInv K`. -/
def zvonkinH (K z : ℝ) : ℝ :=
  zvonkinInv K z + (K / 2) * (z * |z|)

/-- Unfolding lemma for `zvonkinH`. -/
theorem zvonkinH_def (K z : ℝ) :
    zvonkinH K z = zvonkinInv K z + (K / 2) * (z * |z|) := by rfl

/-- First derivative `H_K'(z) = 1 / S_K'(S_K⁻¹(z)) + K |z|` of `zvonkinH K`. -/
def zvonkinHDeriv (K z : ℝ) : ℝ :=
  1 / zvonkinScaleDeriv K (zvonkinInv K z) + K * |z|

/-- Unfolding lemma for `zvonkinHDeriv`. -/
theorem zvonkinHDeriv_def (K z : ℝ) :
    zvonkinHDeriv K z = 1 / zvonkinScaleDeriv K (zvonkinInv K z) + K * |z| := by rfl

/-- Second derivative `H_K''(z)` of `zvonkinH K`, vanishing continuously at `z = 0`. -/
def zvonkinHDeriv2 (K z : ℝ) : ℝ :=
  if z = 0 then 0
  else
    let y := zvonkinInv K z
    if 0 < z then K * (1 - Real.exp (-y) / zvonkinScaleDeriv K y ^ 3)
    else K * (Real.exp y / zvonkinScaleDeriv K y ^ 3 - 1)

/-- Unfolding lemma for `zvonkinHDeriv2`. -/
theorem zvonkinHDeriv2_def (K z : ℝ) :
    zvonkinHDeriv2 K z =
      if z = 0 then 0
      else
        let y := zvonkinInv K z
        if 0 < z then K * (1 - Real.exp (-y) / zvonkinScaleDeriv K y ^ 3)
        else K * (Real.exp y / zvonkinScaleDeriv K y ^ 3 - 1) := by rfl

/-- First derivative relation for `zvonkinH K` when `K > 0`. -/
theorem hasDerivAt_zvonkinH {K : ℝ} (hK : 0 < K) (z : ℝ) :
    HasDerivAt (zvonkinH K) (zvonkinHDeriv K z) z := by
  have h1 := hasDerivAt_zvonkinInv hK z
  have h2 := (hasDerivAt_mul_abs z).const_mul (K / 2)
  refine ((h1.fun_add h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp [zvonkinHDeriv]; ring

private lemma hasDerivAt_zvonkinHDeriv_ne {K : ℝ} (hK : 0 < K) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (zvonkinHDeriv K) (zvonkinHDeriv2 K z) z := by
  have hinv := hasDerivAt_zvonkinInv hK z
  have hS_ne : zvonkinScaleDeriv K (zvonkinInv K z) ≠ 0 := (zvonkinScaleDeriv_pos hK _).ne'
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hcomp := ((hasDerivAt_zvonkinScaleDeriv_neg K ((zvonkinInv_neg_iff hK z).mpr hneg)).comp
      z hinv).fun_inv hS_ne
    have habs : HasDerivAt (fun t : ℝ ↦ K * |t|) (-K) z := by
      have hd : HasDerivAt (fun t : ℝ ↦ -(K * t)) (-K) z := by
        simpa using ((hasDerivAt_id z).const_mul K).fun_neg
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hneg] with t ht; rw [abs_of_neg ht]; ring
    refine ((hcomp.fun_add habs).congr_of_eventuallyEq (.of_forall fun _ ↦ ?_)).congr_deriv ?_
    · simp [zvonkinHDeriv, one_div]
    · simp only [zvonkinHDeriv2, hz, ↓reduceIte, hneg.not_gt, Function.comp_apply]
      field_simp [hS_ne]; ring
  · have hcomp := ((hasDerivAt_zvonkinScaleDeriv_pos K ((zvonkinInv_pos_iff hK z).mpr hpos)).comp
      z hinv).fun_inv hS_ne
    have habs : HasDerivAt (fun t : ℝ ↦ K * |t|) K z := by
      have hd : HasDerivAt (fun t : ℝ ↦ K * t) K z := by
        simpa using (hasDerivAt_id z).const_mul K
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hpos] with t ht; rw [abs_of_pos ht]
    refine ((hcomp.fun_add habs).congr_of_eventuallyEq (.of_forall fun _ ↦ ?_)).congr_deriv ?_
    · simp [zvonkinHDeriv, one_div]
    · simp only [zvonkinHDeriv2, hz, ↓reduceIte, hpos, Function.comp_apply]
      field_simp [hS_ne]; ring

private lemma tendsto_zvonkinHDeriv2_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (zvonkinHDeriv2 K) (𝓝 0) (𝓝 0) := by
  have hc := continuous_zvonkinInv hK
  have hcS := (continuous_zvonkinScaleDeriv K).comp hc
  have hne (z : ℝ) : zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (zvonkinScaleDeriv_pos hK _).ne'
  let g₁ : ℝ → ℝ := fun z ↦
    K * (1 - Real.exp (-zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3)
  let g₂ : ℝ → ℝ := fun z ↦
    K * (Real.exp (zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 - 1)
  have hg₁_c : Continuous g₁ :=
    continuous_const.mul (continuous_const.sub ((Real.continuous_exp.comp hc.neg).div (hcS.pow 3)
      hne))
  have hg₂_c : Continuous g₂ :=
    continuous_const.mul (((Real.continuous_exp.comp hc).div (hcS.pow 3) hne).sub continuous_const)
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁, zvonkinInv_zero hK, zvonkinScaleDeriv]
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂, zvonkinInv_zero hK, zvonkinScaleDeriv]
  have hnorm_t : Tendsto (fun z ↦ max (‖g₁ z‖) (‖g₂ z‖)) (𝓝 0) (𝓝 0) := by
    have ht1 : Tendsto g₁ (𝓝 0) (𝓝 0) := by
      simpa [hg₁_0] using (hg₁_c.continuousAt (x := 0)).tendsto
    have ht2 : Tendsto g₂ (𝓝 0) (𝓝 0) := by
      simpa [hg₂_0] using (hg₂_c.continuousAt (x := 0)).tendsto
    simpa using ht1.norm.max ht2.norm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hnorm_t (fun _ ↦ norm_nonneg _) fun z ↦ ?_)
  dsimp [zvonkinHDeriv2]
  split_ifs
  · simp [le_max_iff]
  · exact le_max_of_le_left le_rfl
  · exact le_max_of_le_right le_rfl

private lemma continuous_zvonkinHDeriv {K : ℝ} (hK : 0 < K) : Continuous (zvonkinHDeriv K) :=
  (continuous_const.div ((continuous_zvonkinScaleDeriv K).comp (continuous_zvonkinInv hK))
    fun _ ↦ (zvonkinScaleDeriv_pos hK _).ne').add (continuous_const.mul continuous_abs)

private lemma hasDerivAt_zvonkinHDeriv_zero {K : ℝ} (hK : 0 < K) :
    HasDerivAt (zvonkinHDeriv K) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_zvonkinHDeriv2_zero hK) ε hε
  refine ⟨δ, hδ, fun {z} hz_ne hz_dist ↦ ?_⟩
  rw [mem_compl_iff, mem_singleton_iff] at hz_ne
  rw [dist_zero_right] at hz_dist
  rw [slope_def_field, sub_zero]
  rcases lt_or_gt_of_ne hz_ne with hz_neg | hz_pos
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (zvonkinHDeriv K) (zvonkinHDeriv2 K)
      hz_neg (continuous_zvonkinHDeriv hK).continuousOn
      (fun t ht ↦ hasDerivAt_zvonkinHDeriv_ne hK ht.2.ne)
    rw [show (zvonkinHDeriv K z - zvonkinHDeriv K 0) / z = zvonkinHDeriv2 K c by
      rw [hc_eq]; field_simp [hz_ne]; ring]
    apply hball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg hc_mem.2]
    rw [Real.norm_eq_abs, abs_of_neg hz_neg] at hz_dist; linarith [hc_mem.1]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (zvonkinHDeriv K) (zvonkinHDeriv2 K)
      hz_pos (continuous_zvonkinHDeriv hK).continuousOn
      (fun t ht ↦ hasDerivAt_zvonkinHDeriv_ne hK ht.1.ne')
    rw [show (zvonkinHDeriv K z - zvonkinHDeriv K 0) / z = zvonkinHDeriv2 K c by
      simpa using hc_eq.symm]
    apply hball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hc_mem.1]
    rw [Real.norm_eq_abs, abs_of_pos hz_pos] at hz_dist; linarith [hc_mem.2]

/-- Second derivative relation for `zvonkinH K` when `K > 0`. -/
theorem hasDerivAt_zvonkinHDeriv {K : ℝ} (hK : 0 < K) (z : ℝ) :
    HasDerivAt (zvonkinHDeriv K) (zvonkinHDeriv2 K z) z := by
  by_cases hz : z = 0
  · subst hz; simpa [zvonkinHDeriv2] using hasDerivAt_zvonkinHDeriv_zero hK
  · exact hasDerivAt_zvonkinHDeriv_ne hK hz

private lemma continuous_zvonkinHDeriv2 {K : ℝ} (hK : 0 < K) : Continuous (zvonkinHDeriv2 K) := by
  have hi := continuous_zvonkinInv hK
  have hS := (continuous_zvonkinScaleDeriv K).comp hi
  have hne (w : ℝ) : zvonkinScaleDeriv K (zvonkinInv K w) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (zvonkinScaleDeriv_pos hK _).ne'
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hc : Continuous (fun t : ℝ ↦ K * (Real.exp (zvonkinInv K t) /
        zvonkinScaleDeriv K (zvonkinInv K t) ^ 3 - 1)) :=
      continuous_const.mul (((Real.continuous_exp.comp hi).div (hS.pow 3) hne).sub continuous_const)
    refine hc.continuousAt.congr ?_
    filter_upwards [eventually_lt_nhds hz] with t ht; simp [zvonkinHDeriv2, ht.ne, ht.not_gt]
  · simpa [ContinuousAt, zvonkinHDeriv2] using tendsto_zvonkinHDeriv2_zero hK
  · have hc : Continuous (fun t : ℝ ↦ K * (1 - Real.exp (-zvonkinInv K t) /
        zvonkinScaleDeriv K (zvonkinInv K t) ^ 3)) :=
      continuous_const.mul (continuous_const.sub ((Real.continuous_exp.comp hi.neg).div (hS.pow 3)
        hne))
    refine hc.continuousAt.congr ?_
    filter_upwards [eventually_gt_nhds hz] with t ht; simp [zvonkinHDeriv2, ht.ne', ht]

/-- `zvonkinH K` is globally `C^2` on `ℝ` for `K > 0`. -/
theorem contDiff_zvonkinH {K : ℝ} (hK : 0 < K) : ContDiff ℝ 2 (zvonkinH K) := by
  have h1 : deriv (zvonkinH K) = zvonkinHDeriv K := by
    ext z; exact (hasDerivAt_zvonkinH hK z).deriv
  have h2 : deriv (zvonkinHDeriv K) = zvonkinHDeriv2 K := by
    ext z; exact (hasDerivAt_zvonkinHDeriv hK z).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_zvonkinH hK z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h1, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_zvonkinHDeriv hK z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h2, contDiff_zero]
  exact continuous_zvonkinHDeriv2 hK

/-- Uniform bound `|zvonkinHDeriv2 K z| ≤ K` for `K > 0`. -/
theorem abs_zvonkinHDeriv2_le {K : ℝ} (hK : 0 < K) (z : ℝ) :
    |zvonkinHDeriv2 K z| ≤ K := by
  have hS3 : 1 ≤ zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 :=
    one_le_pow₀ (one_le_zvonkinScaleDeriv hK _)
  dsimp [zvonkinHDeriv2]
  split_ifs with hz hpos
  · simpa using hK.le
  · have hy : 0 < zvonkinInv K z := (zvonkinInv_pos_iff hK z).mpr hpos
    have hdiv_nn : 0 ≤ Real.exp (-zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 :=
      div_nonneg (Real.exp_pos _).le (by positivity)
    have hdiv_le : Real.exp (-zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 ≤ 1 :=
      (div_le_one (by positivity)).mpr ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)).trans hS3)
    rw [abs_mul, abs_of_pos hK, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]; nlinarith
  · have hy : zvonkinInv K z < 0 :=
      (zvonkinInv_neg_iff hK z).mpr (lt_of_le_of_ne (le_of_not_gt hpos) hz)
    have hdiv_nn : 0 ≤ Real.exp (zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 :=
      div_nonneg (Real.exp_pos _).le (by positivity)
    have hdiv_le : Real.exp (zvonkinInv K z) / zvonkinScaleDeriv K (zvonkinInv K z) ^ 3 ≤ 1 :=
      (div_le_one (by positivity)).mpr ((Real.exp_le_one_iff.mpr hy.le).trans hS3)
    rw [abs_mul, abs_of_pos hK, abs_of_nonpos (sub_nonpos.mpr hdiv_le)]; nlinarith

/-! ### 3. Transformed globally Lipschitz SDE coefficients -/

/-- Transformed drift in original `y`-coordinates prior to inverting `zvonkinScale`. -/
def zvonkinBaseDrift (a₁ a₂ y : ℝ) : ℝ :=
  let K := a₁ - a₂
  if y ≤ 0 then a₁ * (1 + K) - (K / 2 + a₁ * K) * Real.exp y
  else a₂ * (1 + K) + (K / 2 - a₂ * K) * Real.exp (-y)

/-- Unfolding lemma for `zvonkinBaseDrift`. -/
theorem zvonkinBaseDrift_def (a₁ a₂ y : ℝ) :
    zvonkinBaseDrift a₁ a₂ y =
      let K := a₁ - a₂
      if y ≤ 0 then a₁ * (1 + K) - (K / 2 + a₁ * K) * Real.exp y
      else a₂ * (1 + K) + (K / 2 - a₂ * K) * Real.exp (-y) := by rfl

private lemma zvonkinBaseDrift_of_nonpos (a₁ a₂ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    zvonkinBaseDrift a₁ a₂ y =
      (a₁ + a₂) / 2 + ((a₁ - a₂) / 2 + a₁ * (a₁ - a₂)) * (1 - Real.exp y) := by
  simp only [zvonkinBaseDrift, hy, ↓reduceIte]
  ring

private lemma zvonkinBaseDrift_of_nonneg (a₁ a₂ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    zvonkinBaseDrift a₁ a₂ y =
      (a₁ + a₂) / 2 + ((a₁ - a₂) / 2 - a₂ * (a₁ - a₂)) * (Real.exp (-y) - 1) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp only [zvonkinBaseDrift, le_refl, ↓reduceIte, Real.exp_zero, neg_zero]
    ring
  · simp only [zvonkinBaseDrift, hpos.not_ge, ↓reduceIte]
    ring

private lemma zvonkinBaseDrift_zero (a₁ a₂ : ℝ) :
    zvonkinBaseDrift a₁ a₂ 0 = (a₁ + a₂) / 2 := by
  simp [zvonkinBaseDrift_of_nonpos a₁ a₂ le_rfl]

/-- Uniform bound on `|zvonkinBaseDrift a₁ a₂ y|`. -/
theorem abs_zvonkinBaseDrift_le (a₁ a₂ y : ℝ) :
    |zvonkinBaseDrift a₁ a₂ y| ≤
      |(a₁ + a₂) / 2| +
        max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)| := by
  set c₀ := (a₁ + a₂) / 2
  set c₁ := (a₁ - a₂) / 2 + a₁ * (a₁ - a₂)
  set c₂ := (a₁ - a₂) / 2 - a₂ * (a₁ - a₂)
  by_cases hy : y ≤ 0
  · rw [zvonkinBaseDrift_of_nonpos a₁ a₂ hy]
    have h1 : |1 - Real.exp y| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy))]
      linarith [Real.exp_pos y]
    calc |c₀ + c₁ * (1 - Real.exp y)| ≤ |c₀| + |c₁| * |1 - Real.exp y| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |c₀| + max |c₁| |c₂| := by
          nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c₁), le_max_left |c₁| |c₂|]
  · have hy0 : 0 ≤ y := le_of_not_ge hy
    rw [zvonkinBaseDrift_of_nonneg a₁ a₂ hy0]
    have h1 : |Real.exp (-y) - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0)))]
      linarith [Real.exp_pos (-y)]
    calc |c₀ + c₂ * (Real.exp (-y) - 1)| ≤ |c₀| + |c₂| * |Real.exp (-y) - 1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |c₀| + max |c₁| |c₂| := by
          nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c₂), le_max_right |c₁| |c₂|]

/-- Global Lipschitz bound on `zvonkinBaseDrift a₁ a₂`. -/
theorem abs_zvonkinBaseDrift_sub_le (a₁ a₂ y₁ y₂ : ℝ) :
    |zvonkinBaseDrift a₁ a₂ y₁ - zvonkinBaseDrift a₁ a₂ y₂| ≤
      max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)| * |y₁ - y₂| := by
  set c₁ := (a₁ - a₂) / 2 + a₁ * (a₁ - a₂)
  set c₂ := (a₁ - a₂) / 2 - a₂ * (a₁ - a₂)
  set L := max |c₁| |c₂|
  have hnonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
      |zvonkinBaseDrift a₁ a₂ u - zvonkinBaseDrift a₁ a₂ v| ≤ L * |u - v| := by
    rw [zvonkinBaseDrift_of_nonpos a₁ a₂ hu, zvonkinBaseDrift_of_nonpos a₁ a₂ hv]
    have heq : ((a₁ + a₂) / 2 + c₁ * (1 - Real.exp u)) -
        ((a₁ + a₂) / 2 + c₁ * (1 - Real.exp v)) = -c₁ * (Real.exp (-(-u)) - Real.exp (-(-v))) := by
      simp only [neg_neg]; ring
    rw [heq, abs_mul, abs_neg]
    have hle := abs_exp_neg_sub_exp_neg_le (neg_nonneg.mpr hu) (neg_nonneg.mpr hv)
    rw [show |-u - -v| = |u - v| by rw [show -u - -v = -(u - v) by ring, abs_neg]] at hle
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hnonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      |zvonkinBaseDrift a₁ a₂ u - zvonkinBaseDrift a₁ a₂ v| ≤ L * |u - v| := by
    rw [zvonkinBaseDrift_of_nonneg a₁ a₂ hu, zvonkinBaseDrift_of_nonneg a₁ a₂ hv]
    rw [show ((a₁ + a₂) / 2 + c₂ * (Real.exp (-u) - 1)) -
        ((a₁ + a₂) / 2 + c₂ * (Real.exp (-v) - 1)) = c₂ * (Real.exp (-u) - Real.exp (-v)) by ring,
      abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_exp_neg_sub_exp_neg_le hu hv) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  wlog hy : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [abs_sub_comm (zvonkinBaseDrift a₁ a₂ y₁), abs_sub_comm y₁ y₂]
    exact this y₂ y₁ (le_of_not_ge hy)
  by_cases h1 : y₁ ≤ 0 <;> by_cases h2 : y₂ ≤ 0
  · exact hnonpos h1 h2
  · have h2' : 0 ≤ y₂ := le_of_not_ge h2
    calc |zvonkinBaseDrift a₁ a₂ y₁ - zvonkinBaseDrift a₁ a₂ y₂|
        ≤ |zvonkinBaseDrift a₁ a₂ y₁ - zvonkinBaseDrift a₁ a₂ 0| +
            |zvonkinBaseDrift a₁ a₂ 0 - zvonkinBaseDrift a₁ a₂ y₂| := abs_sub_le _ _ _
      _ ≤ L * |y₁ - 0| + L * |0 - y₂| := add_le_add (hnonpos h1 le_rfl) (hnonneg le_rfl h2')
      _ = L * |y₁ - y₂| := by
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos h1, abs_of_nonneg h2',
            abs_of_nonpos (by linarith)]; ring
  · exact False.elim (h1 ((le_of_not_ge h1).trans' (h2.trans' hy) |> fun _ ↦ by linarith))
  · exact hnonneg (le_of_not_ge h1) (le_of_not_ge h2)

/-- Itô drift cancellation identity for `zvonkinBaseDrift` when `y < 0`. -/
theorem zvonkinBaseDrift_eq_neg (a₁ a₂ : ℝ) {y : ℝ} (hy : y < 0) :
    zvonkinBaseDrift a₁ a₂ y =
      a₁ * zvonkinScaleDeriv (a₁ - a₂) y + (1 / 2) * (-(a₁ - a₂) * Real.exp y) := by
  simp only [zvonkinBaseDrift, hy.le, ↓reduceIte, zvonkinScaleDeriv, abs_of_neg hy, neg_neg]
  ring

/-- Itô drift cancellation identity for `zvonkinBaseDrift` when `y > 0`. -/
theorem zvonkinBaseDrift_eq_pos (a₁ a₂ : ℝ) {y : ℝ} (hy : 0 < y) :
    zvonkinBaseDrift a₁ a₂ y =
      a₂ * zvonkinScaleDeriv (a₁ - a₂) y + (1 / 2) * ((a₁ - a₂) * Real.exp (-y)) := by
  simp only [zvonkinBaseDrift, hy.not_ge, ↓reduceIte, zvonkinScaleDeriv, abs_of_pos hy]
  ring

/-- Drift coefficient `b̃(z)` of the Zvonkin-transformed Brownian SDE. -/
def zvonkinTildeDrift (a₁ a₂ z : ℝ) : ℝ :=
  zvonkinBaseDrift a₁ a₂ (zvonkinInv (a₁ - a₂) z)

/-- Unfolding lemma for `zvonkinTildeDrift`. -/
theorem zvonkinTildeDrift_def (a₁ a₂ z : ℝ) :
    zvonkinTildeDrift a₁ a₂ z = zvonkinBaseDrift a₁ a₂ (zvonkinInv (a₁ - a₂) z) := by rfl

/-- Diffusion coefficient `σ̃(z)` of the Zvonkin-transformed Brownian SDE. -/
def zvonkinTildeDiff (a₁ a₂ z : ℝ) : ℝ :=
  zvonkinScaleDeriv (a₁ - a₂) (zvonkinInv (a₁ - a₂) z)

/-- Unfolding lemma for `zvonkinTildeDiff`. -/
theorem zvonkinTildeDiff_def (a₁ a₂ z : ℝ) :
    zvonkinTildeDiff a₁ a₂ z = zvonkinScaleDeriv (a₁ - a₂) (zvonkinInv (a₁ - a₂) z) := by rfl

/-- Continuity of `zvonkinTildeDrift a₁ a₂` when `a₂ < a₁`. -/
theorem continuous_zvonkinTildeDrift {a₁ a₂ : ℝ} (ha : a₂ < a₁) :
    Continuous (zvonkinTildeDrift a₁ a₂) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  set L := max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)|
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  refine ⟨δ / (L + 1), div_pos hδ (by positivity), fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hL_nn : 0 ≤ L := le_max_of_le_left (abs_nonneg _)
  have hlip : |zvonkinTildeDrift a₁ a₂ z - zvonkinTildeDrift a₁ a₂ z₀| ≤ L * |z - z₀| :=
    (abs_zvonkinBaseDrift_sub_le a₁ a₂ _ _).trans
      (mul_le_mul_of_nonneg_left (abs_zvonkinInv_sub_le hK z z₀) hL_nn)
  by_cases hL : L = 0
  · rw [hL, zero_mul] at hlip
    exact hlip.trans_lt hδ
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL)
    calc |zvonkinTildeDrift a₁ a₂ z - zvonkinTildeDrift a₁ a₂ z₀|
        ≤ L * |z - z₀| := hlip
      _ < L * (δ / (L + 1)) := mul_lt_mul_of_pos_left hz hL_pos
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith

/-- Continuity of `zvonkinTildeDiff a₁ a₂` when `a₂ < a₁`. -/
theorem continuous_zvonkinTildeDiff {a₁ a₂ : ℝ} (ha : a₂ < a₁) :
    Continuous (zvonkinTildeDiff a₁ a₂) :=
  (continuous_zvonkinScaleDeriv _).comp (continuous_zvonkinInv (sub_pos.mpr ha))

/-- The Zvonkin-transformed coefficients `(zvonkinTildeDrift, zvonkinTildeDiff)` are globally
Lipschitz and `L²`-integrable Brownian SDE coefficients whenever `a₂ < a₁`. -/
theorem isLipschitzBrownianSDECoeff_zvonkin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) {a₁ a₂ : ℝ} (ha : a₂ < a₁) :
    IsLipschitzBrownianSDECoeff ℱ P (fun _ _ ↦ zvonkinTildeDrift a₁ a₂)
      (fun _ _ ↦ zvonkinTildeDiff a₁ a₂) := by
  have hK : 0 < a₁ - a₂ := sub_pos.mpr ha
  set L₀ := max |(a₁ - a₂) / 2 + a₁ * (a₁ - a₂)| |(a₁ - a₂) / 2 - a₂ * (a₁ - a₂)|
  refine isLipschitzBrownianSDECoeff_iff.mpr
    ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
      fun _ ↦ ⟨max L₀ (a₁ - a₂), by positivity, fun _ _ _ x y ↦ ⟨?_, ?_⟩⟩⟩
  · exact ((abs_zvonkinBaseDrift_sub_le a₁ a₂ _ _).trans
      (mul_le_mul_of_nonneg_left (abs_zvonkinInv_sub_le hK x y)
        (le_max_of_le_left (abs_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact ((abs_zvonkinScaleDeriv_sub_le hK.le _ _).trans
      (mul_le_mul_of_nonneg_left (abs_zvonkinInv_sub_le hK x y) hK.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-! ### 4. Smooth hyperbolic regularization `ρ_ε(z) = z √(z² + ε²)` of `z |z|` -/

/-- Smooth `C^2` regularization `ρ_ε(z) = z √(z² + ε²)` approximating `z |z|`. -/
def rhoReg (ε z : ℝ) : ℝ :=
  z * Real.sqrt (z ^ 2 + ε ^ 2)

/-- Unfolding lemma for `rhoReg`. -/
theorem rhoReg_def (ε z : ℝ) :
    rhoReg ε z = z * Real.sqrt (z ^ 2 + ε ^ 2) := by rfl

/-- First derivative `ρ_ε'(z) = (2 z² + ε²) / √(z² + ε²)` of `rhoReg ε`. -/
def rhoRegDeriv (ε z : ℝ) : ℝ :=
  (2 * z ^ 2 + ε ^ 2) / Real.sqrt (z ^ 2 + ε ^ 2)

/-- Unfolding lemma for `rhoRegDeriv`. -/
theorem rhoRegDeriv_def (ε z : ℝ) :
    rhoRegDeriv ε z = (2 * z ^ 2 + ε ^ 2) / Real.sqrt (z ^ 2 + ε ^ 2) := by rfl

/-- Second derivative `ρ_ε''(z) = (2 z³ + 3 z ε²) / (z² + ε²)^{3/2}` of `rhoReg ε`. -/
def rhoRegDeriv2 (ε z : ℝ) : ℝ :=
  (2 * z ^ 3 + 3 * z * ε ^ 2) / (z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)

/-- Unfolding lemma for `rhoRegDeriv2`. -/
theorem rhoRegDeriv2_def (ε z : ℝ) :
    rhoRegDeriv2 ε z = (2 * z ^ 3 + 3 * z * ε ^ 2) / (z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by rfl

private lemma rpow_three_halves_eq_mul_sqrt {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- First derivative relation for `rhoReg ε` when `ε > 0`. -/
theorem hasDerivAt_rhoReg {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (rhoReg ε) (rhoRegDeriv ε z) z := by
  have hpos : 0 < z ^ 2 + ε ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (z ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hrad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * z) z := by
    simpa using (((hasDerivAt_id z).pow 2).add_const (ε ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2))
      (2 * z / (2 * Real.sqrt (z ^ 2 + ε ^ 2))) z := by
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hrad.sqrt hpos.ne'
  refine ((hasDerivAt_id z).fun_mul hsqrt).congr_deriv ?_
  dsimp [rhoRegDeriv]
  have hsq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsqrt_pos.ne']
  rw [hsq]
  ring

/-- Second derivative relation for `rhoReg ε` when `ε > 0`. -/
theorem hasDerivAt_rhoRegDeriv {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (rhoRegDeriv ε) (rhoRegDeriv2 ε z) z := by
  have hpos : 0 < z ^ 2 + ε ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (z ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + ε ^ 2) (4 * z) z := by
    have hpow := ((hasDerivAt_id z).pow 2).const_mul 2
    simpa [mul_assoc] using (hpow.add_const (ε ^ 2)).congr_deriv (by simp; ring)
  have hrad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * z) z := by
    simpa using (((hasDerivAt_id z).pow 2).add_const (ε ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2))
      (2 * z / (2 * Real.sqrt (z ^ 2 + ε ^ 2))) z := by
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hrad.sqrt hpos.ne'
  refine (hnum.fun_div hsqrt hsqrt_pos.ne').congr_deriv ?_
  dsimp [rhoRegDeriv2]
  rw [rpow_three_halves_eq_mul_sqrt hpos]
  have hsq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsqrt_pos.ne']
  rw [hsq]
  ring

/-- `rhoReg ε` is globally `C^2` on `ℝ` for `ε > 0`. -/
theorem contDiff_rhoReg {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (rhoReg ε) := by
  have h1 : deriv (rhoReg ε) = rhoRegDeriv ε := by
    ext z
    exact (hasDerivAt_rhoReg hε z).deriv
  have h2 : deriv (rhoRegDeriv ε) = rhoRegDeriv2 ε := by
    ext z
    exact (hasDerivAt_rhoRegDeriv hε z).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_rhoReg hε z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h1, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_rhoRegDeriv hε z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [h2, contDiff_zero]
  unfold rhoRegDeriv2
  have hnum : Continuous (fun z : ℝ ↦ 2 * z ^ 3 + 3 * z * ε ^ 2) := by fun_prop
  have hden : Continuous (fun z : ℝ ↦ (z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) :=
    ((continuous_pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  exact hnum.div hden fun z ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma rhoReg_sqrt_props {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 < Real.sqrt (z ^ 2 + ε ^ 2) ∧ Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 ∧
      |z| ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
  have hpos : 0 < z ^ 2 + ε ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le, ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- Uniform approximation bound `|ρ_ε(z) - z |z|| ≤ ε² / 2` for `ε > 0`. -/
theorem abs_rhoReg_sub_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |rhoReg ε z - z * (|z|)| ≤ ε ^ 2 / 2 := by
  set s := Real.sqrt (z ^ 2 + ε ^ 2)
  obtain ⟨hs_pos, hsq, hz_le_s⟩ := rhoReg_sqrt_props hε z
  have hs_add_pos : 0 < s + |z| := by linarith [abs_nonneg z]
  have hdiff_eq : s - |z| = ε ^ 2 / (s + |z|) := by
    rw [eq_div_iff hs_add_pos.ne']
    nlinarith [sq_abs z, hsq]
  have hrhs_le : |z| / (s + |z|) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hs_add_pos zero_lt_two]
    linarith
  rw [rhoReg_def, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz_le_s), hdiff_eq]
  calc |z| * (ε ^ 2 / (s + |z|)) = ε ^ 2 * (|z| / (s + |z|)) := by ring
    _ ≤ ε ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hrhs_le (sq_nonneg ε)
    _ = ε ^ 2 / 2 := by ring

/-- Uniform derivative error bound `|ρ_ε'(z) - 2 |z|| ≤ ε` for `ε > 0`. -/
theorem abs_rhoRegDeriv_sub_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |rhoRegDeriv ε z - 2 * (|z|)| ≤ ε := by
  set s := Real.sqrt (z ^ 2 + ε ^ 2)
  obtain ⟨hs_pos, hsq, hz_le_s⟩ := rhoReg_sqrt_props hε z
  have hs_le_add : s ≤ |z| + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs z, abs_nonneg z, hε.le]⟩
  have hnum_id : 2 * z ^ 2 + ε ^ 2 - 2 * |z| * s = (s - |z|) ^ 2 := by nlinarith [sq_abs z, hsq]
  have hsq_le : (s - |z|) ^ 2 ≤ ε * s := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith [abs_nonneg z]) (sub_nonneg.mpr hz_le_s) hε.le
  have hsub_eq : rhoRegDeriv ε z - 2 * |z| = (s - |z|) ^ 2 / s := by
    rw [rhoRegDeriv_def, div_sub' hs_pos.ne']
    congr 1; linarith [hnum_id]
  rw [hsub_eq, abs_of_nonneg (div_nonneg (sq_nonneg _) hs_pos.le)]
  exact (div_le_iff₀ hs_pos).mpr hsq_le

/-- Uniform second-derivative bound `|ρ_ε''(z)| ≤ 3` for `ε > 0`. -/
theorem abs_rhoRegDeriv2_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |rhoRegDeriv2 ε z| ≤ 3 := by
  set s := Real.sqrt (z ^ 2 + ε ^ 2)
  obtain ⟨hs_pos, hsq, hz_le_s⟩ := rhoReg_sqrt_props hε z
  have hden : (z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt (by positivity), ← hsq, Real.sqrt_sq hs_pos.le]; ring
  rw [rhoRegDeriv2_def, hden, abs_div, abs_of_pos (pow_pos hs_pos 3)]
  have hfac_nn : 0 ≤ 2 * z ^ 2 + 3 * ε ^ 2 := by positivity
  rw [show 2 * z ^ 3 + 3 * z * ε ^ 2 = z * (2 * z ^ 2 + 3 * ε ^ 2) by ring, abs_mul,
    abs_of_nonneg hfac_nn, div_le_iff₀ (pow_pos hs_pos 3)]
  calc |z| * (2 * z ^ 2 + 3 * ε ^ 2) ≤ s * (3 * s ^ 2) :=
        mul_le_mul hz_le_s (by nlinarith [hsq]) hfac_nn hs_pos.le
    _ = 3 * s ^ 3 := by ring

private lemma tendsto_rhoRegDeriv2_of_den0 {z lim : ℝ}
    (hden0 : (z ^ 2 + (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0)
    (hval : (2 * z ^ 3 + 3 * z * (0 : ℝ) ^ 2) / (z ^ 2 + (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = lim) :
    Tendsto (fun ε ↦ rhoRegDeriv2 ε z) (𝓝[>] 0) (𝓝 lim) := by
  have hfun : ContinuousAt
      (fun ε : ℝ ↦ (2 * z ^ 3 + 3 * z * ε ^ 2) / (z ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) 0 := by
    fun_prop (disch := exact hden0)
  have hlim : Tendsto (fun ε ↦ rhoRegDeriv2 ε z) (𝓝 0) (𝓝 lim) := by
    have hc := hfun.tendsto
    simpa only [rhoRegDeriv2_def, hval] using hc
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Pointwise limit `ρ_ε''(z) → 2` as `ε → 0⁺` for `z > 0`. -/
theorem tendsto_rhoRegDeriv2_pos {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ε ↦ rhoRegDeriv2 ε z) (𝓝[>] 0) (𝓝 2) := by
  have hden0 : (z ^ 2 + (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = z ^ 3 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [rpow_three_halves_eq_mul_sqrt (sq_pos_of_pos hz), Real.sqrt_sq hz.le]; ring
  refine tendsto_rhoRegDeriv2_of_den0 (by rw [hden0]; exact (pow_pos hz 3).ne') ?_
  rw [hden0]; field_simp [hz.ne']; ring

/-- Pointwise limit `ρ_ε''(z) → -2` as `ε → 0⁺` for `z < 0`. -/
theorem tendsto_rhoRegDeriv2_neg {z : ℝ} (hz : z < 0) :
    Tendsto (fun ε ↦ rhoRegDeriv2 ε z) (𝓝[>] 0) (𝓝 (-2)) := by
  have hden0 : (z ^ 2 + (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = -(z ^ 3) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [rpow_three_halves_eq_mul_sqrt (sq_pos_of_neg hz), Real.sqrt_sq_eq_abs, abs_of_neg hz]; ring
  refine tendsto_rhoRegDeriv2_of_den0
    (by rw [hden0]; exact neg_ne_zero.mpr (pow_ne_zero 3 hz.ne)) ?_
  rw [hden0]; field_simp [hz.ne]; ring

end Papers.arxiv_2512_15296
