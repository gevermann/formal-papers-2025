module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vasin, Valery Krivchenko, Dmitry
   Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita
   Kornilov, Alexander Gasnikov, "On Solving Minimization and Min-Max Problems by First-Order
   Methods with Relative Error in Gradients", arXiv:2503.06628,
   https://arxiv.org/abs/2503.06628. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06628.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convergence and Lower Bounds for Inexact Sim-GDA on Saddle Point Problems

This module formalizes the theoretical results for Inexact Simultaneous Gradient Descent-Ascent
(Sim-GDA, Algorithm 2) from Section 3 and Appendices B.1–B.2 of Vasin et al.,
*On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in
Gradients* (`arXiv:2503.06628`), proved under standard Lean axioms.

## Main results

* `simGda_contraction_strongly_monotone_lip`: one-step contraction inequality for Inexact Sim-GDA
  on `μ`-strongly monotone, `L`-Lipschitz saddle point problems (Lemma B.2).
* `simGda_contraction_opt_step` and `simGda_upper_bound_strongly_monotone_lip`: optimal step-size
  geometric contraction and iteration complexity bound for `α < μ / L` (Theorem 3).
* `simGda_lower_bound_alpha` and `simGda_lower_bound_alpha_no_linear_convergence`: sharp lower bound
  showing Inexact Sim-GDA fails to converge linearly for any constant step size when `α ≥ μ / L`
  (Theorem 4).
* `simGda_contraction_scsc_smooth`: Lyapunov contraction inequality for Inexact Sim-GDA on
  `(μ_x, μ_y)`-strongly-convex-strongly-concave `(L_x, L_y, L_xy)`-smooth problems (Lemma B.1).
* `simGda_upper_bound_scsc_smooth`: sufficient relative-error thresholds for linear convergence of
  Inexact Sim-GDA in the separated-constant regime (Theorem 7).
* `simGda_scsc_nonvacuity_witness`: concrete quadratic saddle point instance witnessing joint
  satisfiability of the hypotheses of Theorems 3 and 7.
-/

public section

namespace Papers.arxiv_2503_06628

open scoped RealInnerProductSpace
open Set

/-! ### Auxiliary algebraic and calculus helpers -/

private theorem norm_sq_sub_two_norm_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ^ 2 - 2 * ‖b‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa [sub_add_cancel] using norm_add_le (a - b) b
  have hsq : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg a) htri 2
  have hdiff : 0 ≤ (‖a - b‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith

private theorem hasFDerivAt_real_innerSL {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x := by
  have hfd := h.hasFDerivAt
  convert hfd using 1
  ext
  simp [innerSL_apply_apply]

private theorem withLp_prod_inner_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (u v : WithLp 2 (E₁ × E₂)) :
    ⟪u, v⟫ = ⟪u.fst, v.fst⟫ + ⟪u.snd, v.snd⟫ := by
  rw [WithLp.prod_inner_apply]
  rfl

private theorem withLp_prod_sub_fst {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (u v : WithLp 2 (E₁ × E₂)) : (u - v).fst = u.fst - v.fst := rfl

private theorem withLp_prod_sub_snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (u v : WithLp 2 (E₁ × E₂)) : (u - v).snd = u.snd - v.snd := rfl

private theorem withLp_toLp_fst {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).fst = a := rfl

private theorem withLp_toLp_snd {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).snd = b := rfl

private theorem norm_sub_sq_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (η : ℝ) :
    ‖u - η • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * η * ⟪v, u⟫ + η ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

private theorem norm_add_sq_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (η : ℝ) :
    ‖u + η • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * η * ⟪v, u⟫ + η ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

private theorem geom_induction (a : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k : ℕ, a (k + 1) ≤ q * a k) (N : ℕ) :
    a N ≤ q ^ N * a 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    calc
      a (k + 1) ≤ q * a k := hstep k
      _ ≤ q * (q ^ k * a 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * a 0 := by ring

/-! ### Strongly Monotone Lipschitz Regime (Lemma B.2, Theorem 3, Theorem 4) -/

/-- Lemma B.2 (`lem:contraction_stongly_monotone_Lipshitz`): one-step squared-distance recurrence
for Inexact Sim-GDA with equal step size `η ≥ 0` on a `μ`-strongly monotone, `L`-Lipschitz saddle
point problem under relative gradient error `α`. -/
theorem simGda_contraction_strongly_monotone_lip {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α η : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hzStar : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hη : 0 ≤ η) (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    ‖simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - 2 * (μ - α * L) * η + (1 + α) ^ 2 * L ^ 2 * η ^ 2) *
        ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 := by
  set z := simGdaSeq η η gxTilde gyTilde z₀ k
  set g := saddleOp gx gy
  set gTilde := saddleOp gxTilde gyTilde
  have hrel' : HasRelativeError α g gTilde :=
    hasPartialRelativeError_iff_hasRelativeError.mp hrel
  have hstep : simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar = (z - zStar) - η • gTilde z := by
    rw [simGdaSeq_succ_eq_sub_smul]
    abel
  rw [hstep, norm_sub_sq_expand]
  have hsplit : ⟪gTilde z, z - zStar⟫ =
      ⟪gTilde z - g z, z - zStar⟫ + ⟪g z - g zStar, z - zStar⟫ := by
    rw [hzStar, sub_zero, ← inner_add_left, sub_add_cancel]
  have hmon : μ * ‖z - zStar‖ ^ 2 ≤ ⟪g z - g zStar, z - zStar⟫ :=
    hf.stronglyMonotone zStar z
  have hlip : ‖g z‖ ≤ L * ‖z - zStar‖ := by
    simpa [g, hzStar] using hf.lipschitz zStar z
  have hcs : -⟪gTilde z - g z, z - zStar⟫ ≤ ‖gTilde z - g z‖ * ‖z - zStar‖ := by
    calc
      -⟪gTilde z - g z, z - zStar⟫ ≤ |⟪gTilde z - g z, z - zStar⟫| := neg_le_abs _
      _ ≤ ‖gTilde z - g z‖ * ‖z - zStar‖ := abs_real_inner_le_norm _ _
  have herr_inner : -⟪gTilde z - g z, z - zStar⟫ ≤ α * L * ‖z - zStar‖ ^ 2 := by
    have h1 : ‖gTilde z - g z‖ ≤ α * ‖g z‖ := hrel'.rel_bound z
    have h2 : α * ‖g z‖ ≤ α * (L * ‖z - zStar‖) :=
      mul_le_mul_of_nonneg_left hlip hrel.alpha_nonneg
    have h3 : ‖gTilde z - g z‖ * ‖z - zStar‖ ≤ α * (L * ‖z - zStar‖) * ‖z - zStar‖ :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
    nlinarith
  have hgtilde_norm : ‖gTilde z‖ ≤ (1 + α) * (L * ‖z - zStar‖) := by
    have h1 : ‖gTilde z‖ ≤ (1 + α) * ‖g z‖ := (growth_condition hrel' z).2.1
    have h1α : 0 ≤ 1 + α := by linarith [hrel.alpha_nonneg]
    exact h1.trans (mul_le_mul_of_nonneg_left hlip h1α)
  have hgtilde_sq : ‖gTilde z‖ ^ 2 ≤ (1 + α) ^ 2 * L ^ 2 * ‖z - zStar‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgtilde_norm 2
    nlinarith
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  have hterm1 : -2 * η * ⟪gTilde z - g z, z - zStar⟫ ≤ 2 * η * α * L * ‖z - zStar‖ ^ 2 := by
    nlinarith
  have hterm2 : -2 * η * ⟪g z - g zStar, z - zStar⟫ ≤ -2 * η * μ * ‖z - zStar‖ ^ 2 := by
    nlinarith
  have hterm3 : η ^ 2 * ‖gTilde z‖ ^ 2 ≤ (1 + α) ^ 2 * L ^ 2 * η ^ 2 * ‖z - zStar‖ ^ 2 := by
    nlinarith
  rw [hsplit]
  nlinarith

/-- Optimal step-size geometric contraction for Inexact Sim-GDA on `μ`-strongly monotone,
`L`-Lipschitz saddle point problems with `α < μ / L` (core of Theorem 3). -/
theorem simGda_contraction_opt_step {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hL : 0 < L) (hμL : μ ≤ L)
    (hzStar : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα : α < μ / L) (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ) :
    let η := (μ - α * L) / ((1 + α) ^ 2 * L ^ 2)
    ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2 ≤
      (1 - (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2)) ^ N * ‖z₀ - zStar‖ ^ 2 := by
  intro η
  have hα0 : 0 ≤ α := hrel.alpha_nonneg
  have h1α : 0 < 1 + α := by linarith
  have hnum : 0 < μ - α * L := by
    have hαL : α * L < μ := (lt_div_iff₀ hL).mp hα
    linarith
  have hden : 0 < (1 + α) ^ 2 * L ^ 2 := by positivity
  have hη : 0 ≤ η := div_nonneg (le_of_lt hnum) (le_of_lt hden)
  have hq_nonneg : 0 ≤ 1 - (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2) := by
    have hle : μ - α * L ≤ (1 + α) * L := by nlinarith
    have hsq : (μ - α * L) ^ 2 ≤ (1 + α) ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hnum) hle 2
      nlinarith
    have hdiv : (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2) ≤ 1 :=
      (div_le_one hden).mpr hsq
    linarith
  have hcoef :
      1 - 2 * (μ - α * L) * η + (1 + α) ^ 2 * L ^ 2 * η ^ 2 =
        1 - (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2) := by
    have hden_ne : (1 + α) ^ 2 * L ^ 2 ≠ 0 := ne_of_gt hden
    dsimp only [η]
    field_simp [hden_ne]
    ring
  have hstep : ∀ k : ℕ,
      ‖simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - zStar‖ ^ 2 ≤
        (1 - (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2)) *
          ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 := by
    intro k
    simpa [hcoef] using
      simGda_contraction_strongly_monotone_lip hf hzStar hrel hη z₀ k
  simpa using
    geom_induction (fun k ↦ ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2) hq_nonneg hstep N

/-- Theorem 3 (`corollary:upper_bound_stongly_monotone_Lipshitz`): explicit iteration complexity
bound for Inexact Sim-GDA with optimal step size `η = (μ - α L) / ((1 + α)² L²)` when `α < μ / L`.
-/
theorem simGda_upper_bound_strongly_monotone_lip {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L α ε : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {zStar : WithLp 2 (E₁ × E₂)}
    (hf : IsStronglyMonotoneLipSaddle μ L f gx gy)
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hzStar : saddleOp gx gy zStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα : α < μ / L) (hε : 0 < ε) (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ)
    (hN : 8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
      Real.log (‖z₀ - zStar‖ / ε) ≤ (N : ℝ)) :
    let η := (μ - α * L) / ((1 + α) ^ 2 * L ^ 2)
    ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ≤ ε := by
  intro η
  have hα0 : 0 ≤ α := hrel.alpha_nonneg
  have hα1 : α < 1 := hrel.alpha_lt_one
  have h1α : 0 < 1 + α := by linarith
  have hnum : 0 < μ - α * L := by
    have hαL : α * L < μ := (lt_div_iff₀ hL).mp hα
    linarith
  have hden : 0 < (1 + α) ^ 2 * L ^ 2 := by positivity
  set t : ℝ := (μ - α * L) ^ 2 / ((1 + α) ^ 2 * L ^ 2)
  have ht_pos : 0 < t := div_pos (sq_pos_of_pos hnum) hden
  have hq_nonneg : 0 ≤ 1 - t := by
    have hle : μ - α * L ≤ (1 + α) * L := by nlinarith
    have hsq : (μ - α * L) ^ 2 ≤ (1 + α) ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hnum) hle 2
      nlinarith
    have hdiv : t ≤ 1 := (div_le_one hden).mpr hsq
    linarith
  have hgeom : ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2 ≤
      (1 - t) ^ N * ‖z₀ - zStar‖ ^ 2 :=
    simGda_contraction_opt_step hf hL hμL hzStar hrel hα z₀ N
  by_cases h0 : ‖z₀ - zStar‖ ≤ ε
  · have hq_le : (1 - t) ^ N ≤ 1 := pow_le_one₀ hq_nonneg (by linarith)
    have hsq : ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2 ≤ ε ^ 2 := by
      have h1 : (1 - t) ^ N * ‖z₀ - zStar‖ ^ 2 ≤ 1 * ‖z₀ - zStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
      have h2 : ‖z₀ - zStar‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
      linarith
    exact le_of_sq_le_sq hsq (le_of_lt hε)
  · push Not at h0
    have hr_gt : 1 < ‖z₀ - zStar‖ / ε := (one_lt_div hε).mpr h0
    have hr_pos : 0 < ‖z₀ - zStar‖ / ε := by linarith
    have hlog_pos : 0 < Real.log (‖z₀ - zStar‖ / ε) := Real.log_pos hr_gt
    have h1ma : 0 < 1 - α * L / μ := by
      have h1 : α * L / μ < 1 := (div_lt_one hμ).mpr (by linarith)
      linarith
    have ht_lower : μ ^ 2 * (1 - α * L / μ) ^ 2 / (4 * L ^ 2) ≤ t := by
      have hnum_eq : μ - α * L = μ * (1 - α * L / μ) := by
        field_simp [ne_of_gt hμ]
      have h1α_sq : (1 + α) ^ 2 ≤ 4 := by nlinarith
      have hden_le : (1 + α) ^ 2 * L ^ 2 ≤ 4 * L ^ 2 :=
        mul_le_mul_of_nonneg_right h1α_sq (sq_nonneg L)
      have hnum_sq : (μ - α * L) ^ 2 = μ ^ 2 * (1 - α * L / μ) ^ 2 := by
        rw [hnum_eq, mul_pow]
      dsimp only [t]
      rw [hnum_sq]
      exact div_le_div_of_nonneg_left (by positivity) hden hden_le
    have hNt : 2 * Real.log (‖z₀ - zStar‖ / ε) ≤ (N : ℝ) * t := by
      have hprod_id :
          8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
            (μ ^ 2 * (1 - α * L / μ) ^ 2 / (4 * L ^ 2)) = 2 := by
        have h1 : (L ^ 2 / μ ^ 2) * (μ ^ 2 / (4 * L ^ 2)) = 1 / 4 := by
          field_simp [ne_of_gt hμ, ne_of_gt hL]
        have h2 : (1 / (1 - α * L / μ) ^ 2) * (1 - α * L / μ) ^ 2 = 1 := by
          field_simp [ne_of_gt h1ma]
        calc
          8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
              (μ ^ 2 * (1 - α * L / μ) ^ 2 / (4 * L ^ 2))
              = 8 * ((L ^ 2 / μ ^ 2) * (μ ^ 2 / (4 * L ^ 2))) *
                  ((1 / (1 - α * L / μ) ^ 2) * (1 - α * L / μ) ^ 2) := by ring
          _ = 8 * (1 / 4) * 1 := by rw [h1, h2]
          _ = 2 := by norm_num
      have hcoef_nonneg : 0 ≤ 8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
          Real.log (‖z₀ - zStar‖ / ε) := by positivity
      calc
        2 * Real.log (‖z₀ - zStar‖ / ε)
            = 8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
                Real.log (‖z₀ - zStar‖ / ε) *
                (μ ^ 2 * (1 - α * L / μ) ^ 2 / (4 * L ^ 2)) := by
              calc
                2 * Real.log (‖z₀ - zStar‖ / ε)
                    = (8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
                        (μ ^ 2 * (1 - α * L / μ) ^ 2 / (4 * L ^ 2))) *
                        Real.log (‖z₀ - zStar‖ / ε) := by rw [hprod_id]
                _ = _ := by ring
        _ ≤ 8 * (L ^ 2 / μ ^ 2) * (1 / (1 - α * L / μ) ^ 2) *
              Real.log (‖z₀ - zStar‖ / ε) * t :=
            mul_le_mul_of_nonneg_left ht_lower hcoef_nonneg
        _ ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right hN (le_of_lt ht_pos)
    have hpow_exp : (1 - t) ^ N ≤ Real.exp (-(N : ℝ) * t) := by
      have h1 : 1 - t ≤ Real.exp (-t) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
      calc
        (1 - t) ^ N ≤ (Real.exp (-t)) ^ N := pow_le_pow_left₀ hq_nonneg h1 N
        _ = Real.exp ((N : ℝ) * (-t)) := (Real.exp_nat_mul (-t) N).symm
        _ = Real.exp (-(N : ℝ) * t) := by ring_nf
    have hexp_bound : Real.exp (-(N : ℝ) * t) ≤ (ε / ‖z₀ - zStar‖) ^ 2 := by
      have hle : Real.exp (-(N : ℝ) * t) ≤ Real.exp (-(2 * Real.log (‖z₀ - zStar‖ / ε))) :=
        Real.exp_le_exp.mpr (by linarith)
      have heq : Real.exp (-(2 * Real.log (‖z₀ - zStar‖ / ε))) = (ε / ‖z₀ - zStar‖) ^ 2 := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (‖z₀ - zStar‖ / ε) =
            ((2 : ℕ) : ℝ) * Real.log (‖z₀ - zStar‖ / ε) by norm_num,
          Real.exp_nat_mul, Real.exp_log hr_pos, ← inv_pow, inv_div]
      exact hle.trans_eq heq
    have hz0_ne : ‖z₀ - zStar‖ ≠ 0 := ne_of_gt (lt_trans hε h0)
    have hsq : ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2 ≤ ε ^ 2 := by
      calc
        ‖simGdaSeq η η gxTilde gyTilde z₀ N - zStar‖ ^ 2
            ≤ (1 - t) ^ N * ‖z₀ - zStar‖ ^ 2 := hgeom
        _ ≤ Real.exp (-(N : ℝ) * t) * ‖z₀ - zStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)
        _ ≤ (ε / ‖z₀ - zStar‖) ^ 2 * ‖z₀ - zStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg _)
        _ = ε ^ 2 := by field_simp [hz0_ne]
    exact le_of_sq_le_sq hsq (le_of_lt hε)

/-- Theorem 4 (`teo:sim_gda_lower_bound_alpha`): sharpness of the relative-error threshold
`α < μ / L`. For any `0 < μ < L` and `μ / L ≤ α < 1`, there exists a `1`-dimensional
`μ`-strongly monotone, `L`-Lipschitz saddle point problem and an `α`-relative-error oracle for
which Inexact Sim-GDA satisfies the exact expansion identity
`‖z^k - z*‖² = (1 + η² (L² - μ²))^k ‖z^0 - z*‖²` for every constant step size `η : ℝ`, every
initial point `z₀`, and every `k : ℕ`. -/
theorem simGda_lower_bound_alpha {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα_ge : μ / L ≤ α) (hα_lt : α < 1) :
    ∃ (f : ℝ → ℝ → ℝ) (gx gy gxTilde gyTilde : ℝ → ℝ → ℝ) (zStar : WithLp 2 (ℝ × ℝ)),
      IsStronglyMonotoneLipSaddle μ L f gx gy ∧
      saddleOp gx gy zStar = 0 ∧
      HasPartialRelativeError α gx gy gxTilde gyTilde ∧
      ∀ (η : ℝ) (z₀ : WithLp 2 (ℝ × ℝ)) (k : ℕ),
        ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 =
          (1 + η ^ 2 * (L ^ 2 - μ ^ 2)) ^ k * ‖z₀ - zStar‖ ^ 2 := by
  have hL : 0 < L := lt_trans hμ hμL
  have hL2μ2 : 0 < L ^ 2 - μ ^ 2 := by nlinarith
  set c : ℝ := Real.sqrt (L ^ 2 - μ ^ 2)
  have hc2 : c ^ 2 = L ^ 2 - μ ^ 2 := Real.sq_sqrt (le_of_lt hL2μ2)
  let f : ℝ → ℝ → ℝ := fun x y ↦ μ / 2 * x ^ 2 + c * x * y - μ / 2 * y ^ 2
  let gx : ℝ → ℝ → ℝ := fun x y ↦ μ * x + c * y
  let gy : ℝ → ℝ → ℝ := fun x y ↦ c * x - μ * y
  let gxTilde : ℝ → ℝ → ℝ := fun _ y ↦ c * y
  let gyTilde : ℝ → ℝ → ℝ := fun x _ ↦ c * x
  let zStar : WithLp 2 (ℝ × ℝ) := 0
  refine ⟨f, gx, gy, gxTilde, gyTilde, zStar, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, f]
      have hquad :
          a * (μ / 2 * x₁ ^ 2 + c * x₁ * y - μ / 2 * y ^ 2) +
            b * (μ / 2 * x₂ ^ 2 + c * x₂ * y - μ / 2 * y ^ 2) -
            (μ / 2 * (a * x₁ + b * x₂) ^ 2 + c * (a * x₁ + b * x₂) * y - μ / 2 * y ^ 2) =
          μ / 2 * a * b * (x₁ - x₂) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        rw [hb']
        ring
      have hnn : 0 ≤ μ / 2 * a * b * (x₁ - x₂) ^ 2 := by positivity
      linarith
    · intro x
      refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, f]
      have hquad :
          (μ / 2 * x ^ 2 + c * x * (a * y₁ + b * y₂) - μ / 2 * (a * y₁ + b * y₂) ^ 2) -
            (a * (μ / 2 * x ^ 2 + c * x * y₁ - μ / 2 * y₁ ^ 2) +
             b * (μ / 2 * x ^ 2 + c * x * y₂ - μ / 2 * y₂ ^ 2)) =
          μ / 2 * a * b * (y₁ - y₂) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        rw [hb']
        ring
      have hnn : 0 ≤ μ / 2 * a * b * (y₁ - y₂) ^ 2 := by positivity
      linarith
    · intro x y
      apply hasFDerivAt_real_innerSL
      have h1 : HasDerivAt (fun x' : ℝ ↦ μ / 2 * x' ^ 2) (μ / 2 * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul (μ / 2)
      have h2 : HasDerivAt (fun x' : ℝ ↦ c * x' * y) (c * y) x := by
        have := ((hasDerivAt_id x).const_mul c).mul_const y
        simpa [mul_one] using this
      have h3 : HasDerivAt (fun _ : ℝ ↦ μ / 2 * y ^ 2) 0 x := hasDerivAt_const x _
      convert (h1.add h2).sub h3 using 1
      simp only [gx]
      ring
    · intro x y
      apply hasFDerivAt_real_innerSL
      have h1 : HasDerivAt (fun _ : ℝ ↦ μ / 2 * x ^ 2) 0 y := hasDerivAt_const y _
      have h2 : HasDerivAt (fun y' : ℝ ↦ c * x * y') (c * x) y := by
        have := (hasDerivAt_id y).const_mul (c * x)
        simpa [mul_one] using this
      have h3 : HasDerivAt (fun y' : ℝ ↦ μ / 2 * y' ^ 2) (μ / 2 * (2 * y ^ 1)) y :=
        (hasDerivAt_pow 2 y).const_mul (μ / 2)
      convert (h1.add h2).sub h3 using 1
      simp only [gy]
      ring
    · intro z₀ z₁
      rw [WithLp.prod_norm_sq_eq_of_L2, withLp_prod_inner_eq]
      simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd, gx, gy,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      linarith
    · intro z₀ z₁
      have hsq : ‖saddleOp gx gy z₁ - saddleOp gx gy z₀‖ ^ 2 ≤ (L * ‖z₁ - z₀‖) ^ 2 := by
        rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd, gx, gy,
          Real.norm_eq_abs, sq_abs]
        have heq :
            (μ * z₁.fst + c * z₁.snd - (μ * z₀.fst + c * z₀.snd)) ^ 2 +
              (-(c * z₁.fst - μ * z₁.snd) - -(c * z₀.fst - μ * z₀.snd)) ^ 2 =
            (μ ^ 2 + c ^ 2) * ((z₁.fst - z₀.fst) ^ 2 + (z₁.snd - z₀.snd) ^ 2) := by ring
        rw [heq, hc2]
        have : μ ^ 2 + (L ^ 2 - μ ^ 2) = L ^ 2 := by ring
        rw [this]
      exact le_of_sq_le_sq hsq (mul_nonneg (le_of_lt hL) (norm_nonneg _))
  · apply WithLp.ofLp_injective
    ext <;> simp [zStar, gx, gy]
  · refine ⟨le_trans (div_nonneg (le_of_lt hμ) (le_of_lt hL)) hα_ge, hα_lt, fun x y ↦ ?_⟩
    simp only [gx, gy, gxTilde, gyTilde, Real.norm_eq_abs, sq_abs]
    have hlhs : (c * y - (μ * x + c * y)) ^ 2 + (c * x - (c * x - μ * y)) ^ 2 =
        μ ^ 2 * (x ^ 2 + y ^ 2) := by ring
    have hrhs : (μ * x + c * y) ^ 2 + (c * x - μ * y) ^ 2 =
        L ^ 2 * (x ^ 2 + y ^ 2) := by
      have : (μ * x + c * y) ^ 2 + (c * x - μ * y) ^ 2 =
          (μ ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2) := by ring
      rw [this, hc2]
      ring
    rw [hlhs, hrhs]
    have hμ_le : μ ≤ α * L := (div_le_iff₀ hL).mp hα_ge
    have hμ2 : μ ^ 2 ≤ α ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hμ) hμ_le 2
      nlinarith
    have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    nlinarith
  · intro η z₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [zStar, sub_zero] at ih ⊢
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [simGdaSeq_succ_fst, simGdaSeq_succ_snd, gxTilde, gyTilde, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      set xk := (simGdaSeq η η gxTilde gyTilde z₀ k).fst
      set yk := (simGdaSeq η η gxTilde gyTilde z₀ k).snd
      have hstep : (xk - η * (c * yk)) ^ 2 + (yk + η * (c * xk)) ^ 2 =
          (1 + η ^ 2 * (L ^ 2 - μ ^ 2)) * (xk ^ 2 + yk ^ 2) := by
        calc
          (xk - η * (c * yk)) ^ 2 + (yk + η * (c * xk)) ^ 2
              = (1 + η ^ 2 * c ^ 2) * (xk ^ 2 + yk ^ 2) := by ring
          _ = (1 + η ^ 2 * (L ^ 2 - μ ^ 2)) * (xk ^ 2 + yk ^ 2) := by rw [hc2]
      have hprev : xk ^ 2 + yk ^ 2 = ‖simGdaSeq η η gxTilde gyTilde z₀ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [xk, yk, Real.norm_eq_abs, sq_abs]
      rw [hstep, hprev, ih]
      ring

/-- Corollary of Theorem 4 (`teo:sim_gda_lower_bound_alpha`): on the lower-bound instance, for any
non-optimal starting point `z₀ ≠ zStar` and any constant step size `η : ℝ`, the distance to the
saddle point never decreases and no linear convergence rate `q ∈ [0, 1)` holds. -/
theorem simGda_lower_bound_alpha_no_linear_convergence {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα_ge : μ / L ≤ α) (hα_lt : α < 1) :
    ∃ (f : ℝ → ℝ → ℝ) (gx gy gxTilde gyTilde : ℝ → ℝ → ℝ) (zStar : WithLp 2 (ℝ × ℝ)),
      IsStronglyMonotoneLipSaddle μ L f gx gy ∧
      saddleOp gx gy zStar = 0 ∧
      HasPartialRelativeError α gx gy gxTilde gyTilde ∧
      ∀ (η : ℝ) (z₀ : WithLp 2 (ℝ × ℝ)), z₀ ≠ zStar →
        (∀ k : ℕ, ‖z₀ - zStar‖ ^ 2 ≤ ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2) ∧
        ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
          ∀ k : ℕ, ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 ≤
            q ^ k * ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨f, gx, gy, gxTilde, gyTilde, zStar, hf, hzStar, hrel, hnorm⟩ :=
    simGda_lower_bound_alpha hμ hμL hα_ge hα_lt
  refine ⟨f, gx, gy, gxTilde, gyTilde, zStar, hf, hzStar, hrel, fun η z₀ hz₀ ↦ ?_⟩
  have hge1 : 1 ≤ 1 + η ^ 2 * (L ^ 2 - μ ^ 2) := by
    have hL2μ2 : 0 ≤ L ^ 2 - μ ^ 2 := by nlinarith
    have hnn : 0 ≤ η ^ 2 * (L ^ 2 - μ ^ 2) := mul_nonneg (sq_nonneg η) hL2μ2
    linarith
  have hmon : ∀ k : ℕ, ‖z₀ - zStar‖ ^ 2 ≤ ‖simGdaSeq η η gxTilde gyTilde z₀ k - zStar‖ ^ 2 := by
    intro k
    rw [hnorm η z₀ k]
    have hpow : 1 ≤ (1 + η ^ 2 * (L ^ 2 - μ ^ 2)) ^ k := one_le_pow₀ hge1
    nlinarith [sq_nonneg ‖z₀ - zStar‖]
  refine ⟨hmon, ?_⟩
  rintro ⟨q, _, hq1, hrate⟩
  have h1 := hmon 1
  have h2 := hrate 1
  simp only [pow_one] at h2
  have hpos : 0 < ‖z₀ - zStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₀))
  nlinarith

/-! ### Separated-Constant SCSC Smooth Regime (Lemma B.1 and Theorem 7) -/

/-- Lemma B.1 (`lem:contraction_scsc_smooth`): Lyapunov contraction inequality for Inexact Sim-GDA
on `(μ_x, μ_y)`-strongly-convex-strongly-concave `(L_x, L_y, L_xy)`-smooth saddle point problems.
-/
theorem simGda_contraction_scsc_smooth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μx μy Lx Ly Lxy α ηx ηy : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {xStar : E₁} {yStar : E₂}
    (hf : IsSCSCSmooth μx μy Lx Ly Lxy f gx gy)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hηx : 0 < ηx) (hηy : 0 < ηy)
    (hxStar : gx xStar yStar = 0) (hyStar : gy xStar yStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hstep : max ηx ηy ≤ 1 / (2 * (α + (α + 1) ^ 2)) * min (1 / Lx) (1 / Ly))
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let z := simGdaSeq ηx ηy gxTilde gyTilde z₀
    let M := max ηx ηy
    let A := (1 + α) ^ 2 + α
    1 / ηx * ‖(z (k + 1)).fst - xStar‖ ^ 2 + 1 / ηy * ‖(z (k + 1)).snd - yStar‖ ^ 2 ≤
      (1 / ηx + α / M - μx + 2 * M * A * Lxy ^ 2) * ‖(z k).fst - xStar‖ ^ 2 +
      (1 / ηy + α / M - μy + 2 * M * A * Lxy ^ 2) * ‖(z k).snd - yStar‖ ^ 2 := by
  intro z M A
  set xk := (z k).fst
  set yk := (z k).snd
  set zk := z k
  set zStar : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (xStar, yStar)
  set g := saddleOp gx gy
  set gTilde := saddleOp gxTilde gyTilde
  have hα0 : 0 ≤ α := hrel.alpha_nonneg
  have hM_pos : 0 < M := lt_of_lt_of_le hηx (le_max_left ηx ηy)
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hrel' : HasRelativeError α g gTilde :=
    hasPartialRelativeError_iff_hasRelativeError.mp hrel
  -- Step 1: expand both Lyapunov terms
  have hx_exp : 1 / ηx * ‖(z (k + 1)).fst - xStar‖ ^ 2 =
      1 / ηx * ‖xk - xStar‖ ^ 2 - 2 * ⟪gxTilde xk yk, xk - xStar⟫ +
        ηx * ‖gxTilde xk yk‖ ^ 2 := by
    have hupd : (z (k + 1)).fst - xStar = (xk - xStar) - ηx • gxTilde xk yk := by
      simp only [z, xk, yk, simGdaSeq_succ_fst]
      abel
    rw [hupd, norm_sub_sq_expand]
    have hηx_ne : ηx ≠ 0 := ne_of_gt hηx
    field_simp [hηx_ne]
  have hy_exp : 1 / ηy * ‖(z (k + 1)).snd - yStar‖ ^ 2 =
      1 / ηy * ‖yk - yStar‖ ^ 2 + 2 * ⟪gyTilde xk yk, yk - yStar⟫ +
        ηy * ‖gyTilde xk yk‖ ^ 2 := by
    have hupd : (z (k + 1)).snd - yStar = (yk - yStar) + ηy • gyTilde xk yk := by
      simp only [z, xk, yk, simGdaSeq_succ_snd]
      abel
    rw [hupd, norm_add_sq_expand]
    have hηy_ne : ηy ≠ 0 := ne_of_gt hηy
    field_simp [hηy_ne]
  -- Step 2: quadratic gradient term bound via relative error
  have hg_sq : ‖g zk‖ ^ 2 = ‖gx xk yk‖ ^ 2 + ‖gy xk yk‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [g, zk, xk, yk, saddleOp_fst, saddleOp_snd]
  have hgtilde_sq : ‖gTilde zk‖ ^ 2 = ‖gxTilde xk yk‖ ^ 2 + ‖gyTilde xk yk‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [gTilde, zk, xk, yk, saddleOp_fst, saddleOp_snd]
  have hquad_bound : ηx * ‖gxTilde xk yk‖ ^ 2 + ηy * ‖gyTilde xk yk‖ ^ 2 ≤
      M * (1 + α) ^ 2 * (‖gx xk yk‖ ^ 2 + ‖gy xk yk‖ ^ 2) := by
    have hleM : ηx * ‖gxTilde xk yk‖ ^ 2 + ηy * ‖gyTilde xk yk‖ ^ 2 ≤
        M * ‖gTilde zk‖ ^ 2 := by
      rw [hgtilde_sq]
      have hxM := mul_le_mul_of_nonneg_right (le_max_left ηx ηy) (sq_nonneg ‖gxTilde xk yk‖)
      have hyM := mul_le_mul_of_nonneg_right (le_max_right ηx ηy) (sq_nonneg ‖gyTilde xk yk‖)
      linarith only [hxM, hyM]
    have hnorm : ‖gTilde zk‖ ^ 2 ≤ (1 + α) ^ 2 * ‖g zk‖ ^ 2 := by
      have h1 := (growth_condition hrel' zk).2.1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      exact h2
    have hMnorm := mul_le_mul_of_nonneg_left hnorm (le_of_lt hM_pos)
    rw [← hg_sq]
    linarith only [hleM, hMnorm]
  -- Step 3: linear inner-product error bound via Cauchy-Schwarz and Young's inequality
  have hinner_split :
      -2 * ⟪gxTilde xk yk, xk - xStar⟫ + 2 * ⟪gyTilde xk yk, yk - yStar⟫ =
        -2 * ⟪gx xk yk, xk - xStar⟫ + 2 * ⟪gy xk yk, yk - yStar⟫ -
          2 * ⟪gTilde zk - g zk, zk - zStar⟫ := by
    have hdiff : ⟪gTilde zk - g zk, zk - zStar⟫ =
        ⟪gxTilde xk yk - gx xk yk, xk - xStar⟫ -
          ⟪gyTilde xk yk - gy xk yk, yk - yStar⟫ := by
      rw [withLp_prod_inner_eq]
      simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, withLp_toLp_fst, withLp_toLp_snd,
        gTilde, g, zStar, zk, xk, yk, saddleOp_fst, saddleOp_snd]
      have hsnd : -gyTilde (z k).fst (z k).snd - -gy (z k).fst (z k).snd =
          -(gyTilde (z k).fst (z k).snd - gy (z k).fst (z k).snd) := by abel
      rw [hsnd, inner_neg_left]
      ring
    rw [hdiff, inner_sub_left, inner_sub_left]
    ring
  have hz_sq : ‖zk - zStar‖ ^ 2 = ‖xk - xStar‖ ^ 2 + ‖yk - yStar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [zStar, zk, xk, yk]
  have hinner_err : -2 * ⟪gTilde zk - g zk, zk - zStar⟫ ≤
      α * M * (‖gx xk yk‖ ^ 2 + ‖gy xk yk‖ ^ 2) +
        α / M * (‖xk - xStar‖ ^ 2 + ‖yk - yStar‖ ^ 2) := by
    have hcs : -⟪gTilde zk - g zk, zk - zStar⟫ ≤ ‖gTilde zk - g zk‖ * ‖zk - zStar‖ := by
      calc
        -⟪gTilde zk - g zk, zk - zStar⟫ ≤ |⟪gTilde zk - g zk, zk - zStar⟫| := neg_le_abs _
        _ ≤ ‖gTilde zk - g zk‖ * ‖zk - zStar‖ := abs_real_inner_le_norm _ _
    have hrel_zk : ‖gTilde zk - g zk‖ ≤ α * ‖g zk‖ := hrel'.rel_bound zk
    have hyoung : 2 * ‖g zk‖ * ‖zk - zStar‖ ≤ M * ‖g zk‖ ^ 2 + 1 / M * ‖zk - zStar‖ ^ 2 := by
      have hsq : 0 ≤ (M * ‖g zk‖ - ‖zk - zStar‖) ^ 2 := sq_nonneg _
      have hexp : (M * ‖g zk‖ - ‖zk - zStar‖) ^ 2 =
          M ^ 2 * ‖g zk‖ ^ 2 - 2 * M * ‖g zk‖ * ‖zk - zStar‖ + ‖zk - zStar‖ ^ 2 := by ring
      have h1 : 2 * M * ‖g zk‖ * ‖zk - zStar‖ ≤ M ^ 2 * ‖g zk‖ ^ 2 + ‖zk - zStar‖ ^ 2 := by
        linarith only [hsq, hexp]
      have h2 := (div_le_div_iff_of_pos_right hM_pos).mpr h1
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hlhs : 2 * M * ‖g zk‖ * ‖zk - zStar‖ / M = 2 * ‖g zk‖ * ‖zk - zStar‖ := by
        field_simp [hM_ne]
      have hrhs : (M ^ 2 * ‖g zk‖ ^ 2 + ‖zk - zStar‖ ^ 2) / M =
          M * ‖g zk‖ ^ 2 + 1 / M * ‖zk - zStar‖ ^ 2 := by
        field_simp [hM_ne]
      linarith only [h2, hlhs, hrhs]
    have hstep1 : -2 * ⟪gTilde zk - g zk, zk - zStar⟫ ≤ α * (2 * ‖g zk‖ * ‖zk - zStar‖) := by
      have hmul := mul_le_mul_of_nonneg_right hrel_zk (norm_nonneg (zk - zStar))
      linarith only [hcs, hmul]
    have hstep2 : α * (2 * ‖g zk‖ * ‖zk - zStar‖) ≤
        α * (M * ‖g zk‖ ^ 2 + 1 / M * ‖zk - zStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hyoung hα0
    rw [← hg_sq, ← hz_sq]
    have heq : α * (M * ‖g zk‖ ^ 2 + 1 / M * ‖zk - zStar‖ ^ 2) =
        α * M * ‖g zk‖ ^ 2 + α / M * ‖zk - zStar‖ ^ 2 := by ring
    linarith only [hstep1, hstep2, heq]
  -- Step 4: strong convexity in x and strong concavity in y
  have hsc_x : -2 * ⟪gx xk yk, xk - xStar⟫ ≤
      -μx * ‖xk - xStar‖ ^ 2 - 2 * (f xk yk - f xStar yk) := by
    have h := (hf.strongConvex_x yk).add_inner_add_half_le_of_hasFDerivAt
      (g := fun x ↦ gx x yk) (hf.hasGrad_x xk yk) xStar
    rw [norm_sub_rev, ← neg_sub xk xStar, inner_neg_right] at h
    linarith only [h]
  have hsc_y : 2 * ⟪gy xk yk, yk - yStar⟫ ≤
      -μy * ‖yk - yStar‖ ^ 2 - 2 * (f xk yStar - f xk yk) := by
    have hgrad_neg : HasFDerivAt (fun y' ↦ -f xk y') (innerSL ℝ (-gy xk yk)) yk := by
      rw [map_neg]
      exact (hf.hasGrad_y xk yk).neg
    have h := (hf.strongConcave_y xk).add_inner_add_half_le_of_hasFDerivAt
      (g := fun y ↦ -gy xk y) hgrad_neg yStar
    rw [norm_sub_rev, inner_neg_left, ← neg_sub yk yStar, inner_neg_right, neg_neg] at h
    linarith only [h]
  -- Step 5: smoothness descent inequalities at (xStar, yStar)
  have hdesc_x : -2 * (f xk yStar - f xStar yStar) ≤ -(‖gx xk yStar‖ ^ 2 / Lx) := by
    have hmin_x : IsMinOn (fun x ↦ f x yStar) univ xStar := by
      intro x _
      have h := (hf.strongConvex_x yStar).add_inner_add_half_le_of_hasFDerivAt
        (g := fun x' ↦ gx x' yStar) (hf.hasGrad_x xStar yStar) x
      rw [hxStar, inner_zero_left, add_zero] at h
      have hnn : 0 ≤ μx / 2 * ‖x - xStar‖ ^ 2 := by
        have := hf.μx_nonneg
        positivity
      change f xStar yStar ≤ f x yStar
      linarith only [h, hnn]
    have hlip_x : TauCeti.HasLipschitzGrad Lx (fun x ↦ f x yStar) (fun x ↦ gx x yStar) :=
      TauCeti.hasLipschitzGrad_iff.mpr
        ⟨le_of_lt hLx, fun x ↦ hf.hasGrad_x x yStar, fun x₁ x₂ ↦ hf.lip_xx x₁ x₂ yStar⟩
    have hsq := hlip_x.norm_grad_sq_le_two_mul_sub_of_isMin hmin_x xk
    have hdiv : ‖gx xk yStar‖ ^ 2 / Lx ≤ 2 * (f xk yStar - f xStar yStar) :=
      (div_le_iff₀ hLx).mpr (by linarith only [hsq])
    linarith only [hdiv]
  have hdesc_y : -2 * (f xStar yStar - f xStar yk) ≤ -(‖gy xStar yk‖ ^ 2 / Ly) := by
    have hgrad_neg : ∀ y : E₂,
        HasFDerivAt (fun y' ↦ -f xStar y') (innerSL ℝ (-gy xStar y)) y := fun y ↦ by
      rw [map_neg]
      exact (hf.hasGrad_y xStar y).neg
    have hmin_y : IsMinOn (fun y ↦ -f xStar y) univ yStar := by
      intro y _
      have h := (hf.strongConcave_y xStar).add_inner_add_half_le_of_hasFDerivAt
        (g := fun y' ↦ -gy xStar y') (hgrad_neg yStar) y
      rw [hyStar, neg_zero, inner_zero_left, add_zero] at h
      have hnn : 0 ≤ μy / 2 * ‖y - yStar‖ ^ 2 := by
        have := hf.μy_nonneg
        positivity
      change -f xStar yStar ≤ -f xStar y
      linarith only [h, hnn]
    have hlip_y : TauCeti.HasLipschitzGrad Ly (fun y ↦ -f xStar y) (fun y ↦ -gy xStar y) := by
      refine TauCeti.hasLipschitzGrad_iff.mpr ⟨le_of_lt hLy, hgrad_neg, fun y₁ y₂ ↦ ?_⟩
      have heq : -gy xStar y₁ - -gy xStar y₂ = -(gy xStar y₁ - gy xStar y₂) := by abel
      rw [heq, norm_neg]
      exact hf.lip_yy xStar y₁ y₂
    have hsq := hlip_y.norm_grad_sq_le_two_mul_sub_of_isMin hmin_y yk
    simp only [norm_neg, sub_neg_eq_add] at hsq
    have hdiv : ‖gy xStar yk‖ ^ 2 / Ly ≤ 2 * (f xStar yStar - f xStar yk) :=
      (div_le_iff₀ hLy).mpr (by linarith only [hsq])
    linarith only [hdiv]
  -- Step 6: cross-Lipschitz coupling using the step-size restriction
  have hA_eq : α + (α + 1) ^ 2 = A := by dsimp only [A]; ring
  have h2MA_Lx : 2 * M * A ≤ 1 / Lx := by
    have h1 : M ≤ 1 / (2 * A) * (1 / Lx) := by
      rw [← hA_eq]
      exact hstep.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    have h2A : 0 < 2 * A := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h2A)
    have h2A_ne : 2 * A ≠ 0 := ne_of_gt h2A
    have hrhs : 2 * A * (1 / (2 * A) * (1 / Lx)) = 1 / Lx := by field_simp [h2A_ne]
    linarith only [h2, hrhs]
  have h2MA_Ly : 2 * M * A ≤ 1 / Ly := by
    have h1 : M ≤ 1 / (2 * A) * (1 / Ly) := by
      rw [← hA_eq]
      exact hstep.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have h2A : 0 < 2 * A := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h2A)
    have h2A_ne : 2 * A ≠ 0 := ne_of_gt h2A
    have hrhs : 2 * A * (1 / (2 * A) * (1 / Ly)) = 1 / Ly := by field_simp [h2A_ne]
    linarith only [h2, hrhs]
  have hMA : 0 ≤ M * A := mul_nonneg (le_of_lt hM_pos) (le_of_lt hA_pos)
  have hcross_x : M * A * ‖gx xk yk‖ ^ 2 - ‖gx xk yStar‖ ^ 2 / Lx ≤
      2 * M * A * Lxy ^ 2 * ‖yk - yStar‖ ^ 2 := by
    have hdiv : ‖gx xk yStar‖ ^ 2 / Lx = 1 / Lx * ‖gx xk yStar‖ ^ 2 := by ring
    have hmul_b := mul_le_mul_of_nonneg_right h2MA_Lx (sq_nonneg ‖gx xk yStar‖)
    have h1 : M * A * ‖gx xk yk‖ ^ 2 - ‖gx xk yStar‖ ^ 2 / Lx ≤
        M * A * (‖gx xk yk‖ ^ 2 - 2 * ‖gx xk yStar‖ ^ 2) := by
      rw [hdiv]
      linarith only [hmul_b]
    have h2 : ‖gx xk yk‖ ^ 2 - 2 * ‖gx xk yStar‖ ^ 2 ≤
        2 * ‖gx xk yk - gx xk yStar‖ ^ 2 :=
      norm_sq_sub_two_norm_sq_le _ _
    have h3 : ‖gx xk yk - gx xk yStar‖ ^ 2 ≤ Lxy ^ 2 * ‖yk - yStar‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hf.lip_xy xk yk yStar) 2
      rw [mul_pow] at hsq
      exact hsq
    have h23 : ‖gx xk yk‖ ^ 2 - 2 * ‖gx xk yStar‖ ^ 2 ≤ 2 * (Lxy ^ 2 * ‖yk - yStar‖ ^ 2) := by
      linarith only [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h23 hMA
    linarith only [h1, h4]
  have hcross_y : M * A * ‖gy xk yk‖ ^ 2 - ‖gy xStar yk‖ ^ 2 / Ly ≤
      2 * M * A * Lxy ^ 2 * ‖xk - xStar‖ ^ 2 := by
    have hdiv : ‖gy xStar yk‖ ^ 2 / Ly = 1 / Ly * ‖gy xStar yk‖ ^ 2 := by ring
    have hmul_b := mul_le_mul_of_nonneg_right h2MA_Ly (sq_nonneg ‖gy xStar yk‖)
    have h1 : M * A * ‖gy xk yk‖ ^ 2 - ‖gy xStar yk‖ ^ 2 / Ly ≤
        M * A * (‖gy xk yk‖ ^ 2 - 2 * ‖gy xStar yk‖ ^ 2) := by
      rw [hdiv]
      linarith only [hmul_b]
    have h2 : ‖gy xk yk‖ ^ 2 - 2 * ‖gy xStar yk‖ ^ 2 ≤
        2 * ‖gy xk yk - gy xStar yk‖ ^ 2 :=
      norm_sq_sub_two_norm_sq_le _ _
    have h3 : ‖gy xk yk - gy xStar yk‖ ^ 2 ≤ Lxy ^ 2 * ‖xk - xStar‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hf.lip_yx xk xStar yk) 2
      rw [mul_pow] at hsq
      exact hsq
    have h23 : ‖gy xk yk‖ ^ 2 - 2 * ‖gy xStar yk‖ ^ 2 ≤ 2 * (Lxy ^ 2 * ‖xk - xStar‖ ^ 2) := by
      linarith only [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h23 hMA
    linarith only [h1, h4]
  -- Step 7: combine all bounds
  have hA_comb : M * (1 + α) ^ 2 * (‖gx xk yk‖ ^ 2 + ‖gy xk yk‖ ^ 2) +
      α * M * (‖gx xk yk‖ ^ 2 + ‖gy xk yk‖ ^ 2) =
      M * A * ‖gx xk yk‖ ^ 2 + M * A * ‖gy xk yk‖ ^ 2 := by
    dsimp only [A]; ring
  linarith only [hx_exp, hy_exp, hquad_bound, hinner_split, hinner_err, hsc_x, hsc_y,
    hdesc_x, hdesc_y, hcross_x, hcross_y, hA_comb]

/-- Theorem 7 (`corollary:upper_bound_scsc_smooth`): sufficient relative-error thresholds for
linear convergence of Inexact Sim-GDA in the symmetric separated-constant SCSC smooth regime
`S_{μ, μ, L, L, L_{xy}}`. -/
theorem simGda_upper_bound_scsc_smooth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {μ L Lxy α : ℝ} {f : E₁ → E₂ → ℝ}
    {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂}
    {xStar : E₁} {yStar : E₂}
    (hf : IsSCSCSmooth μ μ L L Lxy f gx gy)
    (hμ : 0 < μ) (hL : 0 < L)
    (hxStar : gx xStar yStar = 0) (hyStar : gy xStar yStar = 0)
    (hrel : HasPartialRelativeError α gx gy gxTilde gyTilde)
    (hα_le : Lxy ^ 2 ≤ μ * L / 2 →
      α * ((1 + α) ^ 2 + α) < μ / (2 * L) - Lxy ^ 2 / (2 * L ^ 2))
    (hα_gt : μ * L / 2 < Lxy ^ 2 →
      α * ((1 + α) ^ 2 + α) < μ ^ 2 / (8 * Lxy ^ 2)) :
    ∃ η q : ℝ, 0 < η ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ),
        ‖simGdaSeq η η gxTilde gyTilde z₀ N - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤
          q ^ N * ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
  set A : ℝ := (1 + α) ^ 2 + α
  have hα0 : 0 ≤ α := hrel.alpha_nonneg
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hA_eq : α + (α + 1) ^ 2 = A := by dsimp only [A]; ring
  have hfrom_step : ∀ η : ℝ, 0 < η → η ≤ 1 / (2 * A * L) →
      1 + α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2 < 1 →
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ (z₀ : WithLp 2 (E₁ × E₂)) (N : ℕ),
          ‖simGdaSeq η η gxTilde gyTilde z₀ N - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤
            q ^ N * ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
    intro η hη hη_le hρ_lt
    set ρ : ℝ := 1 + α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2
    set q : ℝ := max 0 ρ
    have hq_nonneg : 0 ≤ q := le_max_left 0 ρ
    have hq_lt : q < 1 := max_lt (by norm_num) hρ_lt
    refine ⟨q, hq_nonneg, hq_lt, fun z₀ N ↦ ?_⟩
    have hstep_cond :
        max η η ≤ 1 / (2 * (α + (α + 1) ^ 2)) * min (1 / L) (1 / L) := by
      rw [max_self, min_self, hA_eq]
      have heq : 1 / (2 * A) * (1 / L) = 1 / (2 * A * L) := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hL]
      rwa [heq]
    have hone : ∀ k : ℕ,
        ‖simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤
          q * ‖simGdaSeq η η gxTilde gyTilde z₀ k - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
      intro k
      have hB1 := simGda_contraction_scsc_smooth hf hL hL hη hη hxStar hyStar hrel hstep_cond z₀ k
      simp only [max_self] at hB1
      have hmul := mul_le_mul_of_nonneg_left hB1 (le_of_lt hη)
      have hη_ne : η ≠ 0 := ne_of_gt hη
      have hlhs :
          η * (1 / η * ‖(simGdaSeq η η gxTilde gyTilde z₀ (k + 1)).fst - xStar‖ ^ 2 +
            1 / η * ‖(simGdaSeq η η gxTilde gyTilde z₀ (k + 1)).snd - yStar‖ ^ 2) =
          ‖simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, withLp_toLp_fst, withLp_toLp_snd]
        field_simp [hη_ne]
      have hrhs :
          η * ((1 / η + α / η - μ + 2 * η * A * Lxy ^ 2) *
              ‖(simGdaSeq η η gxTilde gyTilde z₀ k).fst - xStar‖ ^ 2 +
            (1 / η + α / η - μ + 2 * η * A * Lxy ^ 2) *
              ‖(simGdaSeq η η gxTilde gyTilde z₀ k).snd - yStar‖ ^ 2) =
          ρ * ‖simGdaSeq η η gxTilde gyTilde z₀ k - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, withLp_toLp_fst, withLp_toLp_snd]
        dsimp only [ρ]
        field_simp [hη_ne]
      have hle_ρ :
          ‖simGdaSeq η η gxTilde gyTilde z₀ (k + 1) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤
            ρ * ‖simGdaSeq η η gxTilde gyTilde z₀ k - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 := by
        linarith only [hmul, hlhs, hrhs]
      exact hle_ρ.trans (mul_le_mul_of_nonneg_right (le_max_right 0 ρ) (sq_nonneg _))
    simpa using
      geom_induction
        (fun k ↦ ‖simGdaSeq η η gxTilde gyTilde z₀ k - WithLp.toLp 2 (xStar, yStar)‖ ^ 2)
        hq_nonneg hone N
  by_cases hcase : Lxy ^ 2 ≤ μ * L / 2
  · set η : ℝ := 1 / (2 * A * L)
    have hη_pos : 0 < η := by positivity
    have hρ_lt : 1 + α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2 < 1 := by
      have hα_bound : α * A < μ / (2 * L) - Lxy ^ 2 / (2 * L ^ 2) := hα_le hcase
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      have hL_ne : L ≠ 0 := ne_of_gt hL
      have hrew : α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2 =
          (α * A - (μ / (2 * L) - Lxy ^ 2 / (2 * L ^ 2))) / A := by
        dsimp only [η]
        field_simp [hA_ne, hL_ne]
        ring
      have hneg : (α * A - (μ / (2 * L) - Lxy ^ 2 / (2 * L ^ 2))) / A < 0 :=
        div_neg_of_neg_of_pos (by linarith) hA_pos
      linarith
    obtain ⟨q, hq0, hq1, hrate⟩ := hfrom_step η hη_pos le_rfl hρ_lt
    exact ⟨η, q, hη_pos, hq0, hq1, hrate⟩
  · push Not at hcase
    have hLxy2_pos : 0 < Lxy ^ 2 := lt_trans (by positivity) hcase
    set η : ℝ := μ / (4 * A * Lxy ^ 2)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / (2 * A * L) := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hρ_lt : 1 + α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2 < 1 := by
      have hα_bound : α * A < μ ^ 2 / (8 * Lxy ^ 2) := hα_gt hcase
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      have hLxy2_ne : Lxy ^ 2 ≠ 0 := ne_of_gt hLxy2_pos
      have hrew : α - μ * η + 2 * A * Lxy ^ 2 * η ^ 2 =
          (α * A - μ ^ 2 / (8 * Lxy ^ 2)) / A := by
        dsimp only [η]
        field_simp [hA_ne, hLxy2_ne]
        ring
      have hneg : (α * A - μ ^ 2 / (8 * Lxy ^ 2)) / A < 0 :=
        div_neg_of_neg_of_pos (by linarith) hA_pos
      linarith
    obtain ⟨q, hq0, hq1, hrate⟩ := hfrom_step η hη_pos hη_le hρ_lt
    exact ⟨η, q, hη_pos, hq0, hq1, hrate⟩

/-! ### Non-vacuity Witness -/

/-- Non-vacuity witness for Theorems 3 and 7: the concrete quadratic saddle point problem
`f(x, y) = x² + x y - y²` with relative noise `α = 1 / 100` simultaneously satisfies all
hypotheses of `simGda_upper_bound_strongly_monotone_lip` (with `μ = 2`, `L = 3`) and
`simGda_upper_bound_scsc_smooth` (with `μ = 2`, `L = 2`, `Lxy = 1`). -/
theorem simGda_scsc_nonvacuity_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + x * y - y ^ 2
    let gx : ℝ → ℝ → ℝ := fun x y ↦ 2 * x + y
    let gy : ℝ → ℝ → ℝ := fun x y ↦ x - 2 * y
    let gxTilde : ℝ → ℝ → ℝ := fun x y ↦ (101 / 100 : ℝ) * (2 * x + y)
    let gyTilde : ℝ → ℝ → ℝ := fun x y ↦ (101 / 100 : ℝ) * (x - 2 * y)
    let α : ℝ := 1 / 100
    IsStronglyMonotoneLipSaddle 2 3 f gx gy ∧
    saddleOp gx gy (0 : WithLp 2 (ℝ × ℝ)) = 0 ∧
    IsSCSCSmooth 2 2 2 2 1 f gx gy ∧
    gx 0 0 = 0 ∧ gy 0 0 = 0 ∧
    HasPartialRelativeError α gx gy gxTilde gyTilde ∧
    α < (2 : ℝ) / 3 ∧
    (1 : ℝ) ^ 2 ≤ 2 * 2 / 2 ∧
    α * ((1 + α) ^ 2 + α) < (2 : ℝ) / (2 * 2) - 1 ^ 2 / (2 * 2 ^ 2) := by
  intro f gx gy gxTilde gyTilde α
  have hgrad_x : ∀ x y : ℝ, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := by
    intro x y
    apply hasFDerivAt_real_innerSL
    have h1 : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun x' : ℝ ↦ x' * y) y x := by
      simpa [one_mul] using (hasDerivAt_id x).mul_const y
    have h3 : HasDerivAt (fun _ : ℝ ↦ y ^ 2) 0 x := hasDerivAt_const x _
    convert (h1.add h2).sub h3 using 1
    simp only [gx]
    ring
  have hgrad_y : ∀ x y : ℝ, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := by
    intro x y
    apply hasFDerivAt_real_innerSL
    have h1 : HasDerivAt (fun _ : ℝ ↦ x ^ 2) 0 y := hasDerivAt_const y _
    have h2 : HasDerivAt (fun y' : ℝ ↦ x * y') x y := by
      simpa [mul_one] using (hasDerivAt_id y).const_mul x
    have h3 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y ^ 1) y := hasDerivAt_pow 2 y
    convert (h1.add h2).sub h3 using 1
    simp only [gy]
    ring
  have hsc_x : ∀ y : ℝ, StrongConvexOn univ (2 : ℝ) (fun x ↦ f x y) := by
    intro y
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, f]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    linarith [show a * (x₁ ^ 2 + x₁ * y - y ^ 2) +
        (1 - a) * (x₂ ^ 2 + x₂ * y - y ^ 2) -
        ((a * x₁ + (1 - a) * x₂) ^ 2 + (a * x₁ + (1 - a) * x₂) * y - y ^ 2) =
        2 / 2 * a * (1 - a) * (x₁ - x₂) ^ 2 by ring]
  have hsc_y : ∀ x : ℝ, StrongConvexOn univ (2 : ℝ) (fun y ↦ -f x y) := by
    intro x
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, f]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    linarith [show a * -(x ^ 2 + x * y₁ - y₁ ^ 2) +
        (1 - a) * -(x ^ 2 + x * y₂ - y₂ ^ 2) -
        -(x ^ 2 + x * (a * y₁ + (1 - a) * y₂) - (a * y₁ + (1 - a) * y₂) ^ 2) =
        2 / 2 * a * (1 - a) * (y₁ - y₂) ^ 2 by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun y ↦ (hsc_x y).convexOn (fun r ↦ by dsimp; positivity),
      fun x ↦ ?_, hgrad_x, hgrad_y, ?_, ?_⟩
    · have hconv := (hsc_y x).convexOn (fun r ↦ by dsimp; positivity)
      exact neg_convexOn_iff.mp hconv
    · intro z₀ z₁
      rw [WithLp.prod_norm_sq_eq_of_L2, withLp_prod_inner_eq]
      simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd, gx, gy,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      linarith
    · intro z₀ z₁
      have hsq : ‖saddleOp gx gy z₁ - saddleOp gx gy z₀‖ ^ 2 ≤ (3 * ‖z₁ - z₀‖) ^ 2 := by
        rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp only [withLp_prod_sub_fst, withLp_prod_sub_snd, saddleOp_fst, saddleOp_snd, gx, gy,
          Real.norm_eq_abs, sq_abs]
        have heq :
            (2 * z₁.fst + z₁.snd - (2 * z₀.fst + z₀.snd)) ^ 2 +
              (-(z₁.fst - 2 * z₁.snd) - -(z₀.fst - 2 * z₀.snd)) ^ 2 =
            5 * ((z₁.fst - z₀.fst) ^ 2 + (z₁.snd - z₀.snd) ^ 2) := by ring
        rw [heq]
        have hnn : 0 ≤ (z₁.fst - z₀.fst) ^ 2 + (z₁.snd - z₀.snd) ^ 2 := by positivity
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  · apply WithLp.ofLp_injective
    ext <;> simp [gx, gy]
  · refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, hsc_x, hsc_y,
      hgrad_x, hgrad_y, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [gx, Real.norm_eq_abs]
      have : 2 * x₁ + y - (2 * x₂ + y) = 2 * (x₁ - x₂) := by ring
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · intro x y₁ y₂
      simp only [gx, Real.norm_eq_abs]
      have : 2 * x + y₁ - (2 * x + y₂) = y₁ - y₂ := by ring
      rw [this, one_mul]
    · intro x y₁ y₂
      simp only [gy, Real.norm_eq_abs]
      have : x - 2 * y₁ - (x - 2 * y₂) = -(2 * (y₁ - y₂)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · intro x₁ x₂ y
      simp only [gy, Real.norm_eq_abs]
      have : x₁ - 2 * y - (x₂ - 2 * y) = x₁ - x₂ := by ring
      rw [this, one_mul]
  · simp [gx]
  · simp [gy]
  · refine ⟨by norm_num [α], by norm_num [α], fun x y ↦ ?_⟩
    simp only [gx, gy, gxTilde, gyTilde, α, Real.norm_eq_abs, sq_abs]
    linarith [show ((101 / 100 : ℝ) * (2 * x + y) - (2 * x + y)) ^ 2 +
        ((101 / 100 : ℝ) * (x - 2 * y) - (x - 2 * y)) ^ 2 =
        (1 / 100 : ℝ) ^ 2 * ((2 * x + y) ^ 2 + (x - 2 * y) ^ 2) by ring]
  · norm_num [α]
  · norm_num
  · norm_num [α]

end Papers.arxiv_2503_06628

end
