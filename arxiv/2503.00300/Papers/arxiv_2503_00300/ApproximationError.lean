module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2503_00300.CauchyFeatureSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert-Space Bernstein Concentration and Random Feature Approximation Error

Formalizes Section 3.3 and Lemma 3.7 of Chunyang Liao, Deanna Needell, and Hayden Schaeffer,
*Cauchy Random Features for Operator Learning in Sobolev Space* (`arXiv:2503.00300v2`). All
results are proved under standard Lean axioms.

1. **Pinelis Hilbert-space Bernstein inequality**: using Pinelis's smooth hyperbolic-cosine
   majorant on separable real Hilbert spaces together with Bennett's rate dominance, proves
   centered and uncentered empirical-average tail bounds with prefactor `2`.
2. **Variance concentration of the best random feature model**: proves the high-probability
   deviation bound between `bestRFModel` and `expectedBestRFModel`.
3. **Pointwise and `L²(D)` approximation error bounds**: combines truncation bias with
   Hilbert-space concentration in `ℂ` and `L²(D; ℂ)` to bound `|f(x) - f^*(x)|²` and
   `∫_{D} |f(x) - f^*(x)|² dx`.
4. **Decay rate of the best random feature coefficients**: defines `bestRFCoeff` and bounds
   `∑ k, ‖c_k^*‖²` with probability at least `1 - δ`.

## Main declarations

- `Papers.arxiv_2503_00300.probReal_norm_average_ge_le`,
  `Papers.arxiv_2503_00300.probReal_norm_average_sub_mean_ge_le`
- `Papers.arxiv_2503_00300.probReal_norm_bestRFModel_sub_expected_sq_ge_le`,
  `Papers.arxiv_2503_00300.probReal_norm_bestRFModel_sub_expected_sq_gt_le`
- `Papers.arxiv_2503_00300.probReal_norm_sub_bestRFModel_sq_gt_le`,
  `Papers.arxiv_2503_00300.probReal_sum_norm_sub_bestRFModel_sq_gt_le`,
  `Papers.arxiv_2503_00300.probReal_lintegral_norm_sub_bestRFModel_sq_gt_le`
- `Papers.arxiv_2503_00300.bestRFCoeff`,
  `Papers.arxiv_2503_00300.bestRFModel_eq_sum_bestRFCoeff`,
  `Papers.arxiv_2503_00300.probReal_sum_norm_bestRFCoeff_sq_gt_le`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:RF}`:
  - Pinelis / Lanthaler–Nelsen Hilbert-space Bernstein concentration:
    `probReal_norm_average_ge_le`, `probReal_norm_average_sub_mean_ge_le`.
  - Lemma `\ref{term1_lem2}`: `probReal_norm_bestRFModel_sub_expected_sq_ge_le`,
    `probReal_norm_bestRFModel_sub_expected_sq_gt_le`.
  - Theorem `\ref{rf_term1}` and Eq. `\eqref{first_term}`:
    `probReal_norm_sub_bestRFModel_sq_gt_le`,
    `probReal_sum_norm_sub_bestRFModel_sq_gt_le`,
    `probReal_lintegral_norm_sub_bestRFModel_sq_gt_le`.
  - Lemma `\ref{decay_c}`: `bestRFCoeff`, `probReal_sum_norm_bestRFCoeff_sq_gt_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_00300

/-! ### Pinelis Hilbert-space Bernstein inequality -/

section HilbertBernstein

private noncomputable def bennettPhi (u : ℝ) : ℝ :=
  Real.exp u - 1 - u

private lemma bennettPhi_nonneg (u : ℝ) : 0 ≤ bennettPhi u := by
  dsimp only [bennettPhi]
  linarith [Real.add_one_le_exp u]

private noncomputable def bennettRate (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u

private lemma bennettPhi_eq_sq_mul_intervalIntegral (u : ℝ) :
    bennettPhi u = u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) := by
  let F : ℝ → ℝ := fun s ↦ ((1 - s) * u + 1) * Real.exp (s * u)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (u ^ 2 * ((1 - s) * Real.exp (s * u))) s := fun s _ ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + 1) (-u) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).mul_const u).add_const 1
    have hh : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) (Real.exp (s * u) * u) s :=
      (((hasDerivAt_id s).mul_const u).exp).congr_deriv (by simp)
    exact (hg.mul hh).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ u ^ 2 * ((1 - s) * Real.exp (s * u))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = Real.exp u := by dsimp only [F]; simp
  have hF0 : F 0 = u + 1 := by dsimp only [F]; simp
  dsimp only [bennettPhi]
  linarith

private lemma bennettPhi_mul_le_div_sq_mul_bennettPhi {b t x : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ b) : bennettPhi (t * x) ≤ (x ^ 2 / b ^ 2) * bennettPhi (t * b) := by
  rw [bennettPhi_eq_sq_mul_intervalIntegral (t * x),
    bennettPhi_eq_sq_mul_intervalIntegral (t * b)]
  have hrhs : (x ^ 2 / b ^ 2) * ((t * b) ^ 2 *
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b))) =
      (t * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b)) := by
    field_simp [hb.ne']
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (t * x))
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr hs.2)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht) hs.1

private lemma mul_sub_bennettPhi_log_one_add {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) * u - bennettPhi (Real.log (1 + u)) = bennettRate u := by
  dsimp only [bennettPhi, bennettRate]
  rw [Real.exp_log (by linarith)]
  ring

private lemma bernstein_quad_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (x + 3) ^ 2)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((1 + x)⁻¹ - 27 / (x + 3) ^ 3) x := fun x hx ↦ by
    have hx_nn : 0 ≤ x := hx
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      exact (h1.log (by linarith)).congr_deriv (by simp)
    have hden : HasDerivAt (fun t : ℝ ↦ (t + 3) ^ 2) (2 * (x + 3)) x :=
      (((hasDerivAt_id x).add_const 3).pow 2).congr_deriv (by simp [two_mul])
    have hfrac : HasDerivAt (fun t : ℝ ↦ 9 / (t + 3) ^ 2) (-18 / (x + 3) ^ 3) x :=
      ((hasDerivAt_const x (9 : ℝ)).div hden (by positivity)).congr_deriv (by
        field_simp; ring)
    have hrat : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * (1 - 9 / (t + 3) ^ 2))
        (27 / (x + 3) ^ 3) x :=
      ((hfrac.const_sub 1).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    exact hlog.sub hrat
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx_nn : 0 ≤ x := interior_subset hx
        rw [(hg_deriv x hx_nn).deriv]
        have halg : (1 + x)⁻¹ - 27 / (x + 3) ^ 3 =
            (x ^ 3 + 9 * x ^ 2) / ((1 + x) * (x + 3) ^ 3) := by
          field_simp; ring
        rw [halg]
        positivity
  have hg_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x := fun x hx ↦ by
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    linarith
  let h : ℝ → ℝ := fun x ↦ bennettRate x - x ^ 2 / (2 * (1 + x / 3))
  have hh_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h (g x) x := fun x hx ↦ by
    have hx_nn : 0 ≤ x := hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x :=
      (h1.log (by linarith)).congr_deriv (by simp)
    have hrate : HasDerivAt bennettRate (Real.log (1 + x)) x :=
      ((h1.mul hlog).sub (hasDerivAt_id x)).congr_deriv (by
        field_simp; ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t / 3)) (2 / 3) x :=
      ((((hasDerivAt_id x).div_const 3).const_add 1).const_mul 2).congr_deriv (by ring)
    have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 + t / 3)))
        ((3 / 2 : ℝ) * (1 - 9 / (x + 3) ^ 2)) x :=
      (hnum.div hden (by positivity)).congr_deriv (by
        field_simp; ring)
    exact hrate.sub hquad
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hh_deriv x (interior_subset hx)).deriv]
        exact hg_nonneg x (interior_subset hx)
  have h0 := hh_mono (Set.mem_Ici.mpr le_rfl) hu hu
  have hh0 : h 0 = 0 := by dsimp only [h, bennettRate]; norm_num
  rw [hh0] at h0
  dsimp only [h] at h0
  linarith

private lemma exp_neg_bennettRate_le_exp_neg_bernstein {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hε : 0 ≤ ε) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  refine Real.exp_le_exp.mpr ?_
  have hle := mul_le_mul_of_nonneg_left
    (bernstein_quad_le_bennettRate (by positivity : 0 ≤ b * ε / v))
    (by positivity : 0 ≤ v / b ^ 2)
  have halg : (v / b ^ 2) * ((b * ε / v) ^ 2 / (2 * (1 + b * ε / v / 3))) =
      ε ^ 2 / (2 * (v + b * ε / 3)) := by
    field_simp [hb.ne', hv.ne']
  rw [neg_mul, neg_div, neg_le_neg_iff, ← halg]
  exact hle

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hf_d : ∀ x : ℝ, HasDerivAt f (x * Real.sinh x) x := fun x ↦
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by simp)
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hf_d x).deriv]
        exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have hle := hf_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at hle; simp only [zero_mul, Real.sinh_zero, sub_self] at hle; linarith

private lemma cosh_add_le_cosh_mul_exp (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq, show -(a + b) = -a + -b by ring, Real.exp_add, Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (by linarith : -b ≤ b), Real.exp_pos (-a)]

private lemma cosh_sqrt_norm_add_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y v : E) {ε l B : ℝ} (hε : 0 < ε) (hl : 0 ≤ l) (hB : 0 < B) (hv : ‖v‖ ≤ B) :
    Real.cosh (l * Real.sqrt (‖y + v‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (l * Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) *
        (1 + (bennettPhi (l * B) / B ^ 2) * ‖v‖ ^ 2) +
      l * (⟪y, v⟫ / Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) *
        Real.sinh (l * Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) := by
  set c₀ : ℝ := ‖y‖ ^ 2 + ε ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set c₁ : ℝ := ⟪y, v⟫
  set c₂ : ℝ := ‖v‖ ^ 2
  let q : ℝ → ℝ := fun t ↦ c₀ + 2 * c₁ * t + c₂ * t ^ 2
  have hq_eq : ∀ t : ℝ, q t = ‖y + t • v‖ ^ 2 + ε ^ 2 := fun t ↦ by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [q, c₀, c₁, c₂]; ring
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by rw [hq_eq]; positivity
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (hq_pos t)
  have hr0 : r 0 = Real.sqrt c₀ := by dsimp only [r, q]; simp
  let r' : ℝ → ℝ := fun t ↦ (c₁ + c₂ * t) / r t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * (c₁ + c₂ * t)) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ c₀ + 2 * c₁ * s) (2 * c₁) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c₁)).const_add c₀
    have hp2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (c₂ * (2 * t)) t :=
      (((hasDerivAt_id t).pow 2).const_mul c₂).congr_deriv (by simp [two_mul])
    exact (hp1.add hp2).congr_deriv (by ring)
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦
    ((hq_deriv t).sqrt (hq_pos t).ne').congr_deriv (by
      dsimp only [r, r']; field_simp [(hr_pos t).ne'])
  let h : ℝ → ℝ := fun t ↦ Real.cosh (l * r t)
  let h₁ : ℝ → ℝ := fun t ↦ l * (c₁ + c₂ * t) * Real.sinh (l * r t) * (r t)⁻¹
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h₁ t) t := fun t ↦
    (((hr_deriv t).const_mul l).cosh).congr_deriv (by dsimp only [h₁, r']; ring)
  let h₂ : ℝ → ℝ := fun t ↦
    ((l * c₂) * Real.sinh (l * r t) +
      l * (c₁ + c₂ * t) * (Real.cosh (l * r t) * (l * r' t))) * (r t)⁻¹ +
    (l * (c₁ + c₂ * t) * Real.sinh (l * r t)) * (-r' t / r t ^ 2)
  have hh₁_deriv : ∀ t : ℝ, HasDerivAt h₁ (h₂ t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ l * (c₁ + c₂ * s)) (l * c₂) t := by
      simpa using (((hasDerivAt_id t).const_mul c₂).const_add c₁).const_mul l
    exact ((hd1.mul ((hr_deriv t).const_mul l).sinh).mul ((hr_deriv t).inv (hr_pos t).ne'))
  let F : ℝ → ℝ := fun t ↦ (1 - t) * h₁ t + h t
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * h₂ t) t := fun t _ ↦
    ((((hasDerivAt_id t).const_sub 1).mul (hh₁_deriv t)).add (hh_deriv t)).congr_deriv
      (by simp only [id_eq]; ring)
  have hr_cont : Continuous r := Real.continuous_sqrt.comp (by dsimp only [q]; fun_prop)
  have hr'_cont : Continuous r' :=
    (by fun_prop : Continuous fun t ↦ c₁ + c₂ * t).div hr_cont fun t ↦ (hr_pos t).ne'
  have hh₂_cont : Continuous h₂ := by
    dsimp only [h₂]
    refine Continuous.add (Continuous.mul ?_ (hr_cont.inv₀ fun t ↦ (hr_pos t).ne'))
      (Continuous.mul ?_ (hr'_cont.neg.div (hr_cont.pow 2) fun t ↦ pow_ne_zero 2 (hr_pos t).ne'))
    · exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul hr_cont))).add
        ((by fun_prop : Continuous fun t ↦ l * (c₁ + c₂ * t)).mul
          ((Real.continuous_cosh.comp (continuous_const.mul hr_cont)).mul
            (continuous_const.mul hr'_cont)))
    · exact (by fun_prop : Continuous fun t ↦ l * (c₁ + c₂ * t)).mul
        (Real.continuous_sinh.comp (continuous_const.mul hr_cont))
  have hint_h₂ : IntervalIntegrable (fun t ↦ (1 - t) * h₂ t) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hh₂_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_h₂
  have hc₁_sq : c₁ ^ 2 ≤ c₀ * c₂ := by
    have hsq : c₁ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← sq_abs c₁, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    dsimp only [c₀, c₂]; nlinarith [sq_nonneg ε, sq_nonneg ‖v‖]
  have hh₂_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * h₂ t ≤
        Real.cosh (l * r 0) * ((l * ‖v‖) ^ 2 * ((1 - t) * Real.exp (t * (l * ‖v‖)))) := by
    intro t ht
    have hr_ne : r t ≠ 0 := (hr_pos t).ne'
    have hh₂_alg : h₂ t = l * (c₂ - r' t ^ 2) * Real.sinh (l * r t) / r t +
        l ^ 2 * r' t ^ 2 * Real.cosh (l * r t) := by
      dsimp only [h₂, r']; field_simp [hr_ne]; ring
    have hr'_le : r' t ^ 2 ≤ c₂ := by
      have hsq_r : r t ^ 2 = q t := Real.sq_sqrt (hq_pos t).le
      have hdiff : c₂ - r' t ^ 2 = (c₀ * c₂ - c₁ ^ 2) / q t := by
        rw [show r' t = (c₁ + c₂ * t) / r t from rfl, div_pow, hsq_r,
          eq_div_iff (hq_pos t).ne', sub_mul, div_mul_cancel₀ _ (hq_pos t).ne']
        dsimp only [q]; ring
      linarith [div_nonneg (sub_nonneg.mpr hc₁_sq) (hq_pos t).le]
    have hterm1 : l * (c₂ - r' t ^ 2) * Real.sinh (l * r t) / r t ≤
        l ^ 2 * (c₂ - r' t ^ 2) * Real.cosh (l * r t) := by
      rw [div_le_iff₀ (hr_pos t)]
      have hm := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh (mul_nonneg hl (hr_pos t).le))
        (mul_nonneg hl (sub_nonneg.mpr hr'_le))
      nlinarith
    have hh₂_cosh : h₂ t ≤ l ^ 2 * c₂ * Real.cosh (l * r t) := by rw [hh₂_alg]; linarith
    have ht_nn : 0 ≤ t := ht.1
    have hr0_pos : 0 < r 0 := hr_pos 0
    have hr_tri : r t ≤ r 0 + t * ‖v‖ := by
      have hy_r0 : ‖y‖ ≤ r 0 := by
        rw [hr0]; exact Real.le_sqrt_of_sq_le (by dsimp only [c₀]; linarith [sq_nonneg ε])
      have hc₁_le : c₁ ≤ r 0 * ‖v‖ :=
        (le_abs_self c₁).trans ((abs_real_inner_le_norm y v).trans
          (mul_le_mul_of_nonneg_right hy_r0 (norm_nonneg v)))
      refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
      have hr0_sq : r 0 ^ 2 = c₀ := by rw [hr0]; exact Real.sq_sqrt hc₀_pos.le
      dsimp only [q, c₂]; nlinarith
    have hcosh_le : Real.cosh (l * r t) ≤ Real.cosh (l * r 0) * Real.exp (t * (l * ‖v‖)) := by
      have h1 : Real.cosh (l * r t) ≤ Real.cosh (l * r 0 + t * (l * ‖v‖)) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hl (hr_pos t).le),
          abs_of_nonneg (by positivity)]
        nlinarith
      exact h1.trans (cosh_add_le_cosh_mul_exp (l * r 0) (by positivity))
    have hh₂_step : h₂ t ≤ (l * ‖v‖) ^ 2 * (Real.cosh (l * r 0) * Real.exp (t * (l * ‖v‖))) :=
      hh₂_cosh.trans ((mul_le_mul_of_nonneg_left hcosh_le (by positivity)).trans_eq
        (by dsimp only [c₂]; ring))
    have hmul := mul_le_mul_of_nonneg_left hh₂_step (sub_nonneg.mpr ht.2)
    linarith
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_h₂
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hh₂_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← bennettPhi_eq_sq_mul_intervalIntegral (l * ‖v‖), hftc] at hint_le
  have hphi_mul := mul_le_mul_of_nonneg_left
    (bennettPhi_mul_le_div_sq_mul_bennettPhi hB hl hv) (Real.cosh_pos (l * r 0)).le
  have hF1 : F 1 = Real.cosh (l * Real.sqrt (‖y + v‖ ^ 2 + ε ^ 2)) := by
    dsimp only [F, h, r]; rw [hq_eq 1]; simp
  have hF0 : F 0 = l * (⟪y, v⟫ / Real.sqrt c₀) * Real.sinh (l * Real.sqrt c₀) +
      Real.cosh (l * Real.sqrt c₀) := by
    dsimp only [F, h₁, h, c₁]; rw [hr0]; ring
  rw [hF1, hF0, hr0] at hint_le; rw [hr0] at hphi_mul
  have hrhs_eq : Real.cosh (l * Real.sqrt c₀) * (1 + (bennettPhi (l * B) / B ^ 2) * c₂) =
      Real.cosh (l * Real.sqrt c₀) +
        Real.cosh (l * Real.sqrt c₀) * ((‖v‖ ^ 2 / B ^ 2) * bennettPhi (l * B)) := by
    dsimp only [c₂]; ring
  dsimp only [c₁]; linarith

private noncomputable def pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℝ) (y : E) : E :=
  (l * Real.sinh (l * ‖y‖) / ‖y‖) • y

private lemma norm_pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 ≤ l) (y : E) : ‖pinelisGrad l y‖ = l * Real.sinh (l * ‖y‖) := by
  dsimp only [pinelisGrad]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hl
      (Real.sinh_nonneg_iff.mpr (by positivity))) hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']

private lemma continuous_pinelisGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 ≤ l) : Continuous (pinelisGrad l : E → E) := by
  rw [continuous_iff_continuousAt]; intro y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, show pinelisGrad l (0 : E) = 0 by simp [pinelisGrad],
      tendsto_zero_iff_norm_tendsto_zero]
    have ht := (by fun_prop : Continuous fun z : E ↦ l * Real.sinh (l * ‖z‖)).continuousAt
      (x := (0 : E))
    simp only [ContinuousAt, norm_zero, mul_zero, Real.sinh_zero] at ht
    simpa only [norm_pinelisGrad hl] using ht
  · refine ContinuousAt.smul (ContinuousAt.div ?_ continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hy)) continuousAt_id
    exact continuousAt_const.mul
      (Real.continuous_sinh.continuousAt.comp (continuousAt_const.mul continuous_norm.continuousAt))

private lemma cosh_norm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y v : E) {l B : ℝ} (hl : 0 ≤ l) (hB : 0 < B) (hv : ‖v‖ ≤ B) :
    Real.cosh (l * ‖y + v‖) ≤
      Real.cosh (l * ‖y‖) * (1 + (bennettPhi (l * B) / B ^ 2) * ‖v‖ ^ 2) +
        ⟪pinelisGrad l y, v⟫ := by
  let εs : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εs n := fun n ↦ by dsimp only [εs]; positivity
  have hsqrt_lim : ∀ x : E,
      Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + εs n ^ 2)) atTop (nhds ‖x‖) := fun x ↦ by
    have hεsq : Tendsto (fun n : ℕ ↦ εs n ^ 2) atTop (nhds 0) := by
      simpa only [sq, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 + εs n ^ 2) atTop (nhds (‖x‖ ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hεsq
    have h2 : Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + εs n ^ 2)) atTop (nhds (Real.sqrt (‖x‖ ^ 2))) :=
      (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp h1
    rwa [Real.sqrt_sq (norm_nonneg x)] at h2
  have hlhs : Tendsto (fun n ↦ Real.cosh (l * Real.sqrt (‖y + v‖ ^ 2 + εs n ^ 2)))
      atTop (nhds (Real.cosh (l * ‖y + v‖))) :=
    (Real.continuous_cosh.continuousAt.tendsto).comp ((hsqrt_lim (y + v)).const_mul l)
  have hrhs1 : Tendsto (fun n ↦ Real.cosh (l * Real.sqrt (‖y‖ ^ 2 + εs n ^ 2)) *
        (1 + (bennettPhi (l * B) / B ^ 2) * ‖v‖ ^ 2))
      atTop (nhds (Real.cosh (l * ‖y‖) * (1 + (bennettPhi (l * B) / B ^ 2) * ‖v‖ ^ 2))) :=
    ((Real.continuous_cosh.continuousAt.tendsto).comp ((hsqrt_lim y).const_mul l)).mul_const _
  have hrhs2 : Tendsto (fun n ↦ l * (⟪y, v⟫ / Real.sqrt (‖y‖ ^ 2 + εs n ^ 2)) *
        Real.sinh (l * Real.sqrt (‖y‖ ^ 2 + εs n ^ 2)))
      atTop (nhds ⟪pinelisGrad l y, v⟫) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [pinelisGrad]
    · have hprod := (((tendsto_const_nhds (x := ⟪y, v⟫)).div (hsqrt_lim y)
          (norm_ne_zero_iff.mpr hy)).const_mul l).mul
          ((Real.continuous_sinh.continuousAt.tendsto).comp ((hsqrt_lim y).const_mul l))
      have hval : l * (⟪y, v⟫ / ‖y‖) * Real.sinh (l * ‖y‖) = ⟪pinelisGrad l y, v⟫ := by
        dsimp only [pinelisGrad]; rw [real_inner_smul_left]; ring
      rwa [hval] at hprod
  exact le_of_tendsto_of_tendsto hlhs (hrhs1.add hrhs2)
    (Eventually.of_forall fun n ↦ cosh_sqrt_norm_add_sq_le y v (hε_pos n) hl hB hv)

private lemma integrable_cosh_norm_of_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {Y : Ω → E} (hY : AEStronglyMeasurable Y P)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ M) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω ↦ Real.cosh (l * ‖Y ω‖)) P := by
  refine (integrable_const (Real.cosh (l * max M 0))).mono'
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hY) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg hl (norm_nonneg _)), abs_of_nonneg (mul_nonneg hl (le_max_right M 0))]
  exact mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) hl

private lemma indepFun_integral_cosh_add_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y V : Ω → E} (hYV : IndepFun Y V P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P)
    {M B σSq l : ℝ} (hV_mean : ∫ ω, V ω ∂P = 0) (hY_bd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ M)
    (hV_bd : ∀ᵐ ω ∂P, ‖V ω‖ ≤ B) (hV_sq : ∫ ω, ‖V ω‖ ^ 2 ∂P ≤ σSq) (hB : 0 < B) (hl : 0 ≤ l) :
    ∫ ω, Real.cosh (l * ‖Y ω + V ω‖) ∂P ≤
      (∫ ω, Real.cosh (l * ‖Y ω‖) ∂P) * Real.exp ((bennettPhi (l * B) / B ^ 2) * σSq) := by
  set k : ℝ := bennettPhi (l * B) / B ^ 2
  have hk_nn : 0 ≤ k := div_nonneg (bennettPhi_nonneg _) (sq_nonneg B)
  have hsum_bd : ∀ᵐ ω ∂P, ‖Y ω + V ω‖ ≤ M + B := by
    filter_upwards [hY_bd, hV_bd] with ω h1 h2; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hint_lhs := integrable_cosh_norm_of_bound
    (hY.aestronglyMeasurable.add hV.aestronglyMeasurable) hsum_bd hl
  have hint_coshY := integrable_cosh_norm_of_bound hY.aestronglyMeasurable hY_bd hl
  have hint_V : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable B hV_bd
  have hint_Vsq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := by
    refine (integrable_const (B ^ 2)).mono' (hV.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hV_bd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hg_cont : Continuous (pinelisGrad l : E → E) := continuous_pinelisGrad hl
  have hint_gY : Integrable (fun ω ↦ pinelisGrad l (Y ω)) P := by
    refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (l * Real.cosh (l * max M 0)) ?_
    filter_upwards [hY_bd] with ω hω
    rw [norm_pinelisGrad hl]
    have h1 : Real.sinh (l * ‖Y ω‖) ≤ Real.cosh (l * ‖Y ω‖) := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(l * ‖Y ω‖))]
    refine mul_le_mul_of_nonneg_left (h1.trans (Real.cosh_le_cosh.mpr ?_)) hl
    rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hl (le_max_right M 0))]
    exact mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) hl
  have h_indep_gV : IndepFun (fun ω ↦ pinelisGrad l (Y ω)) V P :=
    hYV.comp hg_cont.measurable measurable_id
  have hint_inner : Integrable (fun ω ↦ ⟪pinelisGrad l (Y ω), V ω⟫) P :=
    (h_indep_gV.integrable_bilin hint_gY hint_V (innerSL ℝ)).congr
      (Eventually.of_forall fun _ ↦ innerSL_apply_apply ℝ _ _)
  have h_inner_zero : ∫ ω, ⟪pinelisGrad l (Y ω), V ω⟫ ∂P = 0 := by
    have h := h_indep_gV.integral_bilin hint_gY hint_V (innerSL ℝ)
    rwa [hV_mean, ContinuousLinearMap.map_zero] at h
  let f₁ : E → ℝ := fun y ↦ Real.cosh (l * ‖y‖)
  let f₂ : E → ℝ := fun v ↦ 1 + k * ‖v‖ ^ 2
  have hf₁_meas : Measurable f₁ := by dsimp only [f₁]; fun_prop
  have hf₂_meas : Measurable f₂ := by dsimp only [f₂]; fun_prop
  have hint_prod : Integrable (fun ω ↦ f₁ (Y ω) * f₂ (V ω)) P := by
    refine (hint_coshY.mul_const (1 + k * B ^ 2)).mono'
      ((hf₁_meas.comp_aemeasurable hY).aestronglyMeasurable.mul
        (hf₂_meas.comp_aemeasurable hV).aestronglyMeasurable) ?_
    filter_upwards [hV_bd] with ω hω
    have hf₁_pos : 0 < f₁ (Y ω) := Real.cosh_pos _
    have hf₂_le : f₂ (V ω) ≤ 1 + k * B ^ 2 := add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) hk_nn) 1
    rw [Real.norm_of_nonneg (mul_nonneg hf₁_pos.le (by dsimp only [f₂]; positivity))]
    dsimp only [f₁]
    exact mul_le_mul_of_nonneg_left hf₂_le hf₁_pos.le
  calc
    ∫ ω, Real.cosh (l * ‖Y ω + V ω‖) ∂P
      ≤ ∫ ω, (f₁ (Y ω) * f₂ (V ω) + ⟪pinelisGrad l (Y ω), V ω⟫) ∂P :=
        integral_mono_ae hint_lhs (hint_prod.add hint_inner)
          (by filter_upwards [hV_bd] with ω hω; exact cosh_norm_add_le (Y ω) (V ω) hl hB hω)
    _ = (∫ ω, f₁ (Y ω) ∂P) * (∫ ω, f₂ (V ω) ∂P) := by
        rw [integral_add hint_prod hint_inner, h_inner_zero, add_zero]
        exact (hYV.comp hf₁_meas hf₂_meas).integral_mul_eq_mul_integral
          (hf₁_meas.comp_aemeasurable hY).aestronglyMeasurable
          (hf₂_meas.comp_aemeasurable hV).aestronglyMeasurable
    _ = (∫ ω, Real.cosh (l * ‖Y ω‖) ∂P) * (1 + k * ∫ ω, ‖V ω‖ ^ 2 ∂P) := by
        dsimp only [f₁, f₂]
        rw [integral_add (integrable_const 1) (hint_Vsq.const_mul k), integral_const,
          smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    _ ≤ (∫ ω, Real.cosh (l * ‖Y ω‖) ∂P) * Real.exp (k * σSq) := by
        refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ (Real.cosh_pos _).le)
        linarith [mul_le_mul_of_nonneg_left hV_sq hk_nn, Real.add_one_le_exp (k * σSq)]

private lemma integral_cosh_mul_norm_sum_le {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    (s : Finset ι) {B σSq l : ℝ} (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bd : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ B) (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σSq)
    (hB : 0 < B) (hl : 0 ≤ l) :
    ∫ ω, Real.cosh (l * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      Real.exp (((#s : ℝ) * σSq / B ^ 2) * bennettPhi (l * B)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    let Y : Ω → E := ∑ i ∈ t, X i
    have hY_eq : ∀ ω, Y ω = ∑ i ∈ t, X i ω := fun ω ↦ Finset.sum_apply ω t X
    have hY_bd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ (#t : ℝ) * B := by
      have hlist : ∀ᵐ ω ∂P, ∀ i ∈ t, ‖X i ω‖ ≤ B :=
        (ae_ball_iff t.countable_toSet).mpr fun i hi ↦ h_bd i (mem_insert_of_mem hi)
      filter_upwards [hlist] with ω hω
      rw [hY_eq]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hω).trans_eq (by simp))
    have hstep := indepFun_integral_cosh_add_le
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas ha)
      (t.aemeasurable_sum fun i _ ↦ h_meas i) (h_meas a)
      (h_mean a (mem_insert_self a t)) hY_bd (h_bd a (mem_insert_self a t))
      (h_sq a (mem_insert_self a t)) hB hl
    have hsum_rw : (fun ω ↦ Real.cosh (l * ‖∑ i ∈ insert a t, X i ω‖)) =
        fun ω ↦ Real.cosh (l * ‖Y ω + X a ω‖) := by
      ext ω; rw [Finset.sum_insert ha, ← hY_eq, add_comm]
    rw [hsum_rw, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hih : ∫ ω, Real.cosh (l * ‖Y ω‖) ∂P ≤
        Real.exp (((#t : ℝ) * σSq / B ^ 2) * bennettPhi (l * B)) := by
      simpa only [hY_eq] using ih (fun i hi ↦ h_mean i (mem_insert_of_mem hi))
        (fun i hi ↦ h_bd i (mem_insert_of_mem hi)) (fun i hi ↦ h_sq i (mem_insert_of_mem hi))
    exact hstep.trans ((mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring))

private lemma probReal_norm_average_ge_le_two_thirds {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → E} (h_indep : iIndepFun X P)
    (h_meas : ∀ k, AEMeasurable (X k) P) {B σSq δ : ℝ}
    (h_mean : ∀ k, ∫ ω, X k ω ∂P = 0) (h_bd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ B)
    (h_sq : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ σSq)
    (hB : 0 < B) (hσ : 0 ≤ σSq) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 2 * B * Real.log (2 / δ) / (3 * (N : ℝ)) +
        Real.sqrt (2 * σSq * Real.log (2 / δ) / (N : ℝ)) ≤
      ‖((N : ℝ)⁻¹) • ∑ k : Fin N, X k ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set s : ℝ := Real.log (2 / δ)
  have hs_pos : 0 < s := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  set r : ℝ := 2 * B * s / 3 + Real.sqrt (2 * (N : ℝ) * σSq * s)
  have hr_pos : 0 < r := by positivity
  have hset_eq :
      {ω | 2 * B * s / (3 * (N : ℝ)) + Real.sqrt (2 * σSq * s / (N : ℝ)) ≤
        ‖((N : ℝ)⁻¹) • ∑ k : Fin N, X k ω‖} = {ω | r ≤ ‖∑ k : Fin N, X k ω‖} := by
    have hsqrt_scale : Real.sqrt (2 * σSq * s / (N : ℝ)) =
        (N : ℝ)⁻¹ * Real.sqrt (2 * (N : ℝ) * σSq * s) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hN_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hN_pos.ne']
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      hsqrt_scale, r]
    rw [show 2 * B * s / (3 * (N : ℝ)) + (N : ℝ)⁻¹ * Real.sqrt (2 * (N : ℝ) * σSq * s) =
        (N : ℝ)⁻¹ * (2 * B * s / 3 + Real.sqrt (2 * (N : ℝ) * σSq * s)) by field_simp [hN_pos.ne']]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr hN_pos)
  rw [hset_eq]
  have h_chernoff : ∀ l : ℝ, 0 ≤ l → P.real {ω | r ≤ ‖∑ k : Fin N, X k ω‖} ≤
      2 * Real.exp (-l * r + ((N : ℝ) * σSq / B ^ 2) * bennettPhi (l * B)) := by
    intro l hl
    let Ysum : Ω → E := fun ω ↦ ∑ k : Fin N, X k ω
    have hY_aesm : AEStronglyMeasurable Ysum P :=
      (Finset.univ.aemeasurable_sum fun k _ ↦ h_meas k).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ X)
    have hY_bd : ∀ᵐ ω ∂P, ‖Ysum ω‖ ≤ (N : ℝ) * B := by
      filter_upwards [ae_all_iff.mpr h_bd] with ω hω
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hω k).trans_eq (by simp))
    have hexp_int : Integrable (fun ω ↦ Real.exp (l * ‖Ysum ω‖)) P := by
      refine (integrable_const (Real.exp (l * ((N : ℝ) * B)))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable (hY_aesm.norm.const_mul l)) ?_
      filter_upwards [hY_bd] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hω hl
    have hcosh_int := integrable_cosh_norm_of_bound hY_aesm hY_bd hl
    have hmgf_le : mgf (fun ω ↦ ‖Ysum ω‖) P l ≤ 2 * ∫ ω, Real.cosh (l * ‖Ysum ω‖) ∂P := by
      rw [mgf, ← integral_const_mul]
      refine integral_mono hexp_int (hcosh_int.const_mul 2) fun ω ↦ ?_
      dsimp only; rw [Real.cosh_eq]; linarith [Real.exp_pos (-(l * ‖Ysum ω‖))]
    have hcosh_bd := integral_cosh_mul_norm_sum_le h_indep h_meas Finset.univ
      (fun k _ ↦ h_mean k) (fun k _ ↦ h_bd k) (fun k _ ↦ h_sq k) hB hl
    simp only [Finset.card_univ, Fintype.card_fin] at hcosh_bd
    exact (measure_ge_le_exp_mul_mgf r hl hexp_int).trans
      ((mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcosh_bd zero_le_two)
          (Real.exp_pos _).le).trans_eq (by rw [← mul_left_comm, ← Real.exp_add])))
  have h2exp_neg_s : 2 * Real.exp (-s) = δ := by
    dsimp only [s]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ₀.ne']
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · refine (h_chernoff (s / r) (by positivity)).trans ?_
    rw [mul_zero, zero_div, zero_mul, add_zero,
      show -(s / r) * r = -s by field_simp [hr_pos.ne'], h2exp_neg_s]
  · set v : ℝ := (N : ℝ) * σSq
    have hv_pos : 0 < v := mul_pos hN_pos hσ_pos
    set u : ℝ := B * r / v
    have hu_pos : 0 < u := by positivity
    let l : ℝ := Real.log (1 + u) / B
    have hl_nn : 0 ≤ l := div_nonneg (Real.log_nonneg (by linarith)) hB.le
    have hexp_eq : -l * r + (v / B ^ 2) * bennettPhi (l * B) = -(v / B ^ 2) * bennettRate u := by
      have hlb : l * B = Real.log (1 + u) := div_mul_cancel₀ _ hB.ne'
      have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
      have hlr : -l * r = -(v / B ^ 2 * (Real.log (1 + u) * u)) := by
        dsimp only [l, u]; field_simp [hB.ne', hv_pos.ne']
      rw [hlb, hlr, ← hdual]; ring
    have hquad : 2 * s * (v + B * r / 3) ≤ r ^ 2 := by
      set w : ℝ := Real.sqrt (2 * v * s)
      have hw_sq : w ^ 2 = 2 * v * s := Real.sq_sqrt (by positivity)
      have hr_def : r = 2 * B * s / 3 + w := by dsimp only [r, v, w]; ring_nf
      have hBSw : 0 ≤ B * s * w := mul_nonneg (mul_nonneg hB.le hs_pos.le) (Real.sqrt_nonneg _)
      rw [hr_def]; nlinarith
    refine (h_chernoff l hl_nn).trans ?_
    rw [hexp_eq]
    refine (mul_le_mul_of_nonneg_left
      (exp_neg_bennettRate_le_exp_neg_bernstein hB hv_pos hr_pos.le) zero_le_two).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two).trans_eq h2exp_neg_s
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith

/-- **Hilbert-space Bernstein inequality with prefactor `2`.** For mutually independent centered
random variables `X : Fin N → Ω → E` (`0 < N`) in a separable real Hilbert space with
`‖X k ω‖ ≤ B` a.s. (`0 < B`) and `∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ σSq` (`0 ≤ σSq`), and any `δ ∈ (0, 1)`,
`P.real {ω | 2 * B * log (2 / δ) / N + √(2 * σSq * log (2 / δ) / N) ≤ ‖N⁻¹ • ∑ k, X k ω‖} ≤ δ`. -/
theorem probReal_norm_average_ge_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → E} (h_indep : iIndepFun X P)
    (h_meas : ∀ k, AEMeasurable (X k) P) {B σSq δ : ℝ}
    (h_mean : ∀ k, ∫ ω, X k ω ∂P = 0) (h_bd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ B)
    (h_sq : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ σSq)
    (hB : 0 < B) (hσ : 0 ≤ σSq) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 2 * B * Real.log (2 / δ) / (N : ℝ) +
        Real.sqrt (2 * σSq * Real.log (2 / δ) / (N : ℝ)) ≤
      ‖((N : ℝ)⁻¹) • ∑ k : Fin N, X k ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_norm_average_ge_le_two_thirds hN h_indep h_meas h_mean h_bd h_sq hB hσ hδ₀ hδ₁)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * B * Real.log (2 / δ))
    hN_pos (by linarith : (N : ℝ) ≤ 3 * (N : ℝ))]

private lemma probReal_norm_average_sub_mean_ge_le_four_thirds {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → E} (h_indep : iIndepFun Z P)
    (h_meas : ∀ k, AEMeasurable (Z k) P) {m : E} {T σSq δ : ℝ}
    (h_mean : ∀ k, ∫ ω, Z k ω ∂P = m) (h_bd : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ T)
    (h_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ σSq)
    (hT : 0 < T) (hσ : 0 ≤ σSq) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 4 * T * Real.log (2 / δ) / (3 * (N : ℝ)) +
        Real.sqrt (2 * σSq * Real.log (2 / δ) / (N : ℝ)) ≤
      ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - m‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let X : Fin N → Ω → E := fun k ω ↦ Z k ω - m
  have hZ_int : ∀ k, Integrable (Z k) P :=
    fun k ↦ Integrable.of_bound (h_meas k).aestronglyMeasurable T (h_bd k)
  have hm_le : ‖m‖ ≤ T := by
    rw [← h_mean ⟨0, hN⟩]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hZ_int ⟨0, hN⟩).norm (integrable_const T) (h_bd ⟨0, hN⟩)).trans_eq
        (by simp))
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    dsimp only [X]
    rw [integral_sub (hZ_int k) (integrable_const m), h_mean k, integral_const, probReal_univ,
      one_smul, sub_self]
  have hX_bd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 2 * T := fun k ↦ by
    filter_upwards [h_bd k] with ω hω
    exact (norm_sub_le _ _).trans (by linarith)
  have hX_sq : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ σSq := fun k ↦ by
    have hZ_sq_int : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := by
      refine (integrable_const (T ^ 2)).mono' ((h_meas k).aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [h_bd k] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have h_inner_int : Integrable (fun ω ↦ ⟪Z k ω, m⟫) P := (hZ_int k).inner_const m
    have hexp : (fun ω ↦ ‖X k ω‖ ^ 2) = fun ω ↦ (‖Z k ω‖ ^ 2 - 2 * ⟪Z k ω, m⟫) + ‖m‖ ^ 2 := by
      ext ω; dsimp only [X]; rw [norm_sub_sq_real]
    rw [hexp, integral_add (f := fun ω ↦ ‖Z k ω‖ ^ 2 - 2 * ⟪Z k ω, m⟫) (g := fun _ ↦ ‖m‖ ^ 2)
        (hZ_sq_int.sub (h_inner_int.const_mul 2)) (integrable_const _),
      integral_sub (f := fun ω ↦ ‖Z k ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪Z k ω, m⟫)
        hZ_sq_int (h_inner_int.const_mul 2),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h1 : ∫ ω, ⟪m, Z k ω⟫ ∂P = ⟪m, ∫ ω, Z k ω ∂P⟫ := integral_inner (hZ_int k) m
    have hcomm : ∀ x : E, ⟪x, m⟫ = ⟪m, x⟫ := fun x ↦ real_inner_comm m x
    simp_rw [hcomm]
    rw [h1, h_mean k, real_inner_self_eq_norm_sq]; nlinarith [h_sq k, sq_nonneg ‖m‖]
  have havg_eq : ∀ ω, ((N : ℝ)⁻¹ • ∑ k : Fin N, X k ω) =
      ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - m := fun ω ↦ by
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    dsimp only [X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ N m, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  dsimp only [X] at havg_eq
  simpa only [Function.comp_apply, havg_eq, show 2 * (2 * T) = 4 * T by ring] using
    probReal_norm_average_ge_le_two_thirds hN
      (h_indep.comp (fun _ z ↦ z - m) (fun _ ↦ measurable_id.sub measurable_const))
      (fun k ↦ (measurable_id.sub measurable_const).comp_aemeasurable (h_meas k))
      hX_mean hX_bd hX_sq (by positivity : 0 < 2 * T) hσ hδ₀ hδ₁

/-- **Uncentered Hilbert-space Bernstein inequality.** For mutually independent random variables
`Z : Fin N → Ω → E` (`0 < N`) in a separable real Hilbert space sharing common expectation
`m = ∫ ω, Z k ω ∂P`, with `‖Z k ω‖ ≤ T` a.s. (`0 < T`) and second moment
`∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ σSq` (`0 ≤ σSq`), and any `δ ∈ (0, 1)`,
`P.real {ω | 4 * T * log (2 / δ) / N + √(2 * σSq * log (2 / δ) / N) ≤`
`‖(N⁻¹ • ∑ k, Z k ω) - m‖} ≤ δ`. -/
theorem probReal_norm_average_sub_mean_ge_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → E} (h_indep : iIndepFun Z P)
    (h_meas : ∀ k, AEMeasurable (Z k) P) {m : E} {T σSq δ : ℝ}
    (h_mean : ∀ k, ∫ ω, Z k ω ∂P = m) (h_bd : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ T)
    (h_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ σSq)
    (hT : 0 < T) (hσ : 0 ≤ σSq) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 4 * T * Real.log (2 / δ) / (N : ℝ) +
        Real.sqrt (2 * σSq * Real.log (2 / δ) / (N : ℝ)) ≤
      ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - m‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_norm_average_sub_mean_ge_le_four_thirds hN h_indep h_meas h_mean h_bd h_sq
      hT hσ hδ₀ hδ₁)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * T * Real.log (2 / δ))
    hN_pos (by linarith : (N : ℝ) ≤ 3 * (N : ℝ))]

end HilbertBernstein

/-! ### Variance concentration and approximation error bounds -/

section ApproximationErrorBounds

private lemma norm_exp_inner_eq_one' {d : ℕ} (ξ x : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ))‖ = 1 := by
  have hcast : (∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) = ((∑ j : Fin d, ξ j * x j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_exp_I_mul_ofReal]

private lemma integral_norm_truncLe_sq_le_rhoNormSq {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) (T : ℝ) :
    (∫ ξ : Fin d → ℝ, ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 ∂tensorCauchyMeasure d γ) ≤
      rhoNormSq d γ f.fourierDensity := by
  have hle : ∀ ξ, ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 ≤
      ‖featureRatio d γ f.fourierDensity ξ‖ ^ 2 :=
    fun ξ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_truncLe_le_norm d γ f.fourierDensity T ξ) 2
  have hint := f.integrable_ratio_sq.mono'
    ((measurable_truncLe f T).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle ξ))
  rw [rhoNormSq_def]
  exact integral_mono hint f.integrable_ratio_sq hle

private lemma probReal_norm_bestRFModel_sub_expected_ge_le_four_thirds {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (x : Fin d → ℝ)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 4 * T * Real.log (2 / δ) / (3 * (N : ℝ)) +
        Real.sqrt (2 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) ≤
      ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        expectedBestRFModel d γ f.fourierDensity T x‖} ≤ δ := by
  let ψ : (Fin d → ℝ) → ℂ := fun ξ ↦ truncLe d γ f.fourierDensity T ξ *
    Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ))
  have hψ_meas : Measurable ψ := (measurable_truncLe f T).mul (by fun_prop)
  let Z : Fin N → Ω → ℂ := fun k ω ↦ ψ (ωs k ω)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = expectedBestRFModel d γ f.fourierDensity T x := fun k ↦ by
    change P[ψ ∘ ωs k] = expectedBestRFModel d γ f.fourierDensity T x
    rw [(h_law k).integral_comp hψ_meas.aestronglyMeasurable, expectedBestRFModel_apply]
  have hZ_bd : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ T := fun k ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [Z, ψ]; rw [norm_mul, norm_exp_inner_eq_one', mul_one]
    exact norm_truncLe_le_of_nonneg f.fourierDensity hT.le (ωs k ω)
  have hZ_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ rhoNormSq d γ f.fourierDensity := fun k ↦ by
    have hnorm_eq : (fun ω ↦ ‖Z k ω‖ ^ 2) =
        (fun ξ ↦ ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2) ∘ ωs k := by
      ext ω; dsimp only [Function.comp_apply, Z, ψ]; rw [norm_mul, norm_exp_inner_eq_one', mul_one]
    rw [hnorm_eq,
      (h_law k).integral_comp ((measurable_truncLe f T).norm.pow_const 2).aestronglyMeasurable]
    exact integral_norm_truncLe_sq_le_rhoNormSq f T
  have havg_eq : ∀ ω, ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) =
      bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x := fun ω ↦ by
    rw [bestRFModel_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  dsimp only [Z] at havg_eq
  simpa only [Function.comp_apply, havg_eq] using
    probReal_norm_average_sub_mean_ge_le_four_thirds hN
      (h_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas))
      (fun k ↦ hψ_meas.comp_aemeasurable (h_law k).aemeasurable)
      hZ_mean hZ_bd hZ_sq hT (rhoNormSq_nonneg d γ f.fourierDensity) hδ₀ hδ₁

/-- **High-probability squared variance bound for the empirical best random feature model.**
For `f : CauchyFeatureSpec d γ`, `0 < T`, `0 < N`, `δ ∈ (0, 1)`, `x : Fin d → ℝ`, and mutually
independent Cauchy random features `ωs`,
`P.real {ω | 32 * T ^ 2 * log (2 / δ) ^ 2 / N ^ 2 + 4 * ‖f‖_ρ ^ 2 * log (2 / δ) / N ≤`
`‖f^*(x) - E[f^*(x)]‖ ^ 2} ≤ δ`. -/
theorem probReal_norm_bestRFModel_sub_expected_sq_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (x : Fin d → ℝ)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ) ≤
      ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        expectedBestRFModel d γ f.fourierDensity T x‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrho_nn : 0 ≤ rhoNormSq d γ f.fourierDensity := rhoNormSq_nonneg d γ f.fourierDensity
  set a : ℝ := 4 * T * Real.log (2 / δ) / (N : ℝ)
  set b : ℝ := Real.sqrt (2 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ))
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_norm_bestRFModel_sub_expected_ge_le_four_thirds f hT hN hδ₀ hδ₁ x h_indep h_law)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hab_nn : 0 ≤ a + b := by positivity
  have h2b_sq : 2 * b ^ 2 = 4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have h2a_sq : 2 * a ^ 2 = 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 := by
    dsimp only [a]; ring
  have hsq_le : (a + b) ^ 2 ≤ ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
      expectedBestRFModel d γ f.fourierDensity T x‖ ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have ha_le : 4 * T * Real.log (2 / δ) / (3 * (N : ℝ)) ≤ a :=
    div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith)
  nlinarith [norm_nonneg (bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
    expectedBestRFModel d γ f.fourierDensity T x)]

/-- Strict-inequality tail form of `probReal_norm_bestRFModel_sub_expected_sq_ge_le`. -/
theorem probReal_norm_bestRFModel_sub_expected_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (x : Fin d → ℝ)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ) <
      ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        expectedBestRFModel d γ f.fourierDensity T x‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (measureReal_mono fun _ h ↦ ?_).trans
    (probReal_norm_bestRFModel_sub_expected_sq_ge_le f hT hN hδ₀ hδ₁ x h_indep h_law)
  simp only [Set.mem_ofPred_eq] at h ⊢
  exact le_of_lt h

private lemma approx_error_quad_lt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    (u + 4 * v / 3 + Real.sqrt (2 * u * v)) ^ 2 < 2 * u ^ 2 + 32 * v ^ 2 + 4 * u * v := by
  set p : ℝ := Real.sqrt u
  set q : ℝ := Real.sqrt (2 * v)
  have hp_sq : p ^ 2 = u := Real.sq_sqrt hu
  have hq_sq : q ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
  have hpq : Real.sqrt (2 * u * v) = p * q := by
    rw [show 2 * u * v = u * (2 * v) by ring, Real.sqrt_mul hu]
  have hq4_pos : 0 < q ^ 4 := pow_pos (Real.sqrt_pos.mpr (by positivity)) 4
  have hid : (2 * u ^ 2 + 32 * v ^ 2 + 4 * u * v) - (u + 4 * v / 3 + Real.sqrt (2 * u * v)) ^ 2 =
      (p ^ 2 - p * q - 2 * q ^ 2) ^ 2 + (8 / 3 : ℝ) * q ^ 2 * (p - q) ^ 2 +
        (8 / 9 : ℝ) * q ^ 4 := by
    rw [hpq, ← hp_sq, show v = q ^ 2 / 2 by linarith]; ring
  nlinarith [sq_nonneg (p ^ 2 - p * q - 2 * q ^ 2), sq_nonneg (p - q)]

private lemma approx_error_scale_tail_le {N : ℕ} {rhoSq T δ s err diff : ℝ}
    (hrho : 0 ≤ rhoSq) (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs : 0 < s)
    (herr_nn : 0 ≤ err)
    (hquad_lt : (2 * rhoSq ^ 2 / T ^ 2 + 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
      4 * rhoSq * Real.log (2 / δ) / (N : ℝ)) * s < err ^ 2)
    (htri : err ≤ (rhoSq / T) * Real.sqrt s + diff) :
    4 * (T * Real.sqrt s) * Real.log (2 / δ) / (3 * (N : ℝ)) +
      Real.sqrt (2 * (rhoSq * s) * Real.log (2 / δ) / (N : ℝ)) ≤ diff := by
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set u : ℝ := rhoSq / T
  set v : ℝ := T * Real.log (2 / δ) / (N : ℝ)
  have hu_nn : 0 ≤ u := div_nonneg hrho hT.le
  have hv_pos : 0 < v := by positivity
  have hrhs_eq : (2 * u ^ 2 + 32 * v ^ 2 + 4 * u * v) * s =
      (2 * rhoSq ^ 2 / T ^ 2 + 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoSq * Real.log (2 / δ) / (N : ℝ)) * s := by
    congr 1; dsimp only [u, v]; field_simp [hT.ne', hN_pos.ne']
  have hquad := (mul_lt_mul_of_pos_right (approx_error_quad_lt hu_nn hv_pos) hs).trans
    (hrhs_eq.trans_lt hquad_lt)
  rw [← Real.sq_sqrt hs.le, ← mul_pow] at hquad
  have hthresh_eq : (u + 4 * v / 3 + Real.sqrt (2 * u * v)) * Real.sqrt s =
      u * Real.sqrt s + (4 * (T * Real.sqrt s) * Real.log (2 / δ) / (3 * (N : ℝ)) +
        Real.sqrt (2 * (rhoSq * s) * Real.log (2 / δ) / (N : ℝ))) := by
    have hsqrt_eq : Real.sqrt (2 * u * v) * Real.sqrt s =
        Real.sqrt (2 * (rhoSq * s) * Real.log (2 / δ) / (N : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1
      dsimp only [u, v]; field_simp [hT.ne', hN_pos.ne']
    have h4_eq : (4 * v / 3) * Real.sqrt s =
        4 * (T * Real.sqrt s) * Real.log (2 / δ) / (3 * (N : ℝ)) := by dsimp only [v]; ring
    linarith
  rw [hthresh_eq] at hquad
  have hlt_norm : u * Real.sqrt s + (4 * (T * Real.sqrt s) * Real.log (2 / δ) / (3 * (N : ℝ)) +
      Real.sqrt (2 * (rhoSq * s) * Real.log (2 / δ) / (N : ℝ))) < err := by
    by_contra! hge; linarith [pow_le_pow_left₀ herr_nn hge 2]
  linarith

/-- **Pointwise approximation error bound between `f` and `bestRFModel`.** For
`f : CauchyFeatureSpec d γ`, `0 < T`, `0 < N`, `δ ∈ (0, 1)`, `x : Fin d → ℝ`, and i.i.d. Cauchy
random features `ωs`,
`P.real {ω | 2 * ‖f‖_ρ ^ 4 / T ^ 2 + 32 * T ^ 2 * log (2 / δ) ^ 2 / N ^ 2 +`
`4 * ‖f‖_ρ ^ 2 * log (2 / δ) / N < ‖f x - f^*(x)‖ ^ 2} ≤ δ`. -/
theorem probReal_norm_sub_bestRFModel_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (x : Fin d → ℝ)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 +
        32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ) <
      ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hrho_nn : 0 ≤ rhoNormSq d γ f.fourierDensity := rhoNormSq_nonneg d γ f.fourierDensity
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_norm_bestRFModel_sub_expected_ge_le_four_thirds f hT hN hδ₀ hδ₁ x h_indep h_law)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri : ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ≤
      (rhoNormSq d γ f.fourierDensity / T) * Real.sqrt 1 +
        ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
          expectedBestRFModel d γ f.fourierDensity T x‖ := by
    have h1 := norm_sub_le (f x - expectedBestRFModel d γ f.fourierDensity T x)
      (bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        expectedBestRFModel d γ f.fourierDensity T x)
    rw [sub_sub_sub_cancel_right] at h1
    rw [Real.sqrt_one, mul_one]
    linarith [norm_sub_expectedBestRFModel_le f hT x]
  simpa only [Real.sqrt_one, mul_one] using approx_error_scale_tail_le hrho_nn hT hN hδ₀ hδ₁
    one_pos (norm_nonneg _) (by simpa only [mul_one] using hω) htri

private lemma norm_L2_sq_eq_integral_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (L2.integrable_inner (𝕜 := ℂ) u u)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u x)]
  norm_cast

private lemma continuous_integral_mul_exp {d : ℕ} {ν : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℂ}
    (hg_meas : Measurable g) (hg_int : Integrable g ν) :
    Continuous (fun x : Fin d → ℝ ↦ ∫ ξ, g ξ *
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) ∂ν) :=
  MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hg_meas.mul (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [norm_mul, norm_exp_inner_eq_one', mul_one])
    hg_int.norm
    (Eventually.of_forall fun _ ↦ continuous_const.mul (by fun_prop))

/-- **Integrated `L²(D)` approximation error bound between `f` and `bestRFModel`.** For any
domain `D : Set (Fin d → ℝ)` of finite Lebesgue measure (`volume D ≠ ⊤`),
`f : CauchyFeatureSpec d γ`, `0 < T`, `0 < N`, `δ ∈ (0, 1)`, and i.i.d. Cauchy random features
`ωs`, the squared `L²(D)` error exceeds
`(2 * ‖f‖_ρ ^ 4 / T ^ 2 + 32 * T ^ 2 * log (2 / δ) ^ 2 / N ^ 2 +`
`4 * ‖f‖_ρ ^ 2 * log (2 / δ) / N) * volume.real D` with probability at most `δ`. -/
theorem probReal_lintegral_norm_sub_bestRFModel_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | (2 * rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 +
        32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) * volume.real D <
      ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases (measureReal_nonneg : 0 ≤ volume.real D).eq_or_lt with hvol0 | hvol_pos
  · have hrest_zero : (volume : Measure (Fin d → ℝ)).restrict D = 0 :=
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (h := hD_fin)).mp hvol0.symm)
    have hempty : {ω | (2 * rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 +
        32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) * volume.real D <
      ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2} = ∅ := by
      ext ω; simp [← hvol0, hrest_zero]
    rw [hempty, measureReal_empty]; exact hδ₀.le
  · let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict D
    have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin.lt_top⟩
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have hμ_univ : μ.real Set.univ = volume.real D := by simp [μ, Measure.real]
    let instMeasLp : MeasurableSpace (Lp ℂ 2 μ) := borel (Lp ℂ 2 μ)
    let instBorelLp : BorelSpace (Lp ℂ 2 μ) := ⟨rfl⟩
    let instIPSLp : InnerProductSpace ℝ (Lp ℂ 2 μ) :=
      { toNormedSpace := inferInstance
        inner x y := (@inner ℂ _ _ x y).re
        norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x
        conj_inner_symm x y := by
          simpa [RCLike.conj_to_real, RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) y x
        add_left x y z := by simp [inner_add_left]
        smul_left x y r := by
          have hsmul : (r : ℝ) • x = ((r : ℂ) • x : Lp ℂ 2 μ) := by
            ext1
            filter_upwards [Lp.coeFn_smul r x, Lp.coeFn_smul (r : ℂ) x] with a h1 h2
            rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [hsmul, inner_smul_left]; simp }
    let eFun : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun ξ x ↦
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ))
    have he_cont : ∀ ξ, Continuous (eFun ξ) := fun _ ↦ by dsimp only [eFun]; fun_prop
    have he_memLp : ∀ ξ, MemLp (eFun ξ) 2 μ := fun ξ ↦
      MemLp.of_bound (he_cont ξ).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ (norm_exp_inner_eq_one' ξ x).le)
    let eLp : (Fin d → ℝ) → Lp ℂ 2 μ := fun ξ ↦ (he_memLp ξ).toLp (eFun ξ)
    have heLp_cont : Continuous eLp := by
      rw [continuous_iff_seqContinuous]; intro ξs ξ hξs
      rw [tendsto_iff_norm_sub_tendsto_zero]
      dsimp only [Function.comp_apply]
      have hsq_lim : Tendsto (fun n ↦ ‖eLp (ξs n) - eLp ξ‖ ^ 2) atTop (nhds 0) := by
        have hfn_eq : (fun n ↦ ‖eLp (ξs n) - eLp ξ‖ ^ 2) =
            fun n ↦ ∫ x, ‖eFun (ξs n) x - eFun ξ x‖ ^ 2 ∂μ := funext fun n ↦ by
          rw [norm_L2_sq_eq_integral_norm_sq]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (eLp (ξs n)) (eLp ξ),
            (he_memLp (ξs n)).coeFn_toLp, (he_memLp ξ).coeFn_toLp] with x hsub h1 h2
          rw [Pi.sub_apply] at hsub; rw [hsub, h1, h2]
        rw [hfn_eq, show (0 : ℝ) = ∫ _x : Fin d → ℝ, (0 : ℝ) ∂μ by simp]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4)
          (fun n ↦ (((he_cont (ξs n)).sub (he_cont ξ)).norm.pow 2).aestronglyMeasurable)
          (integrable_const 4) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h2 : ‖eFun (ξs n) x - eFun ξ x‖ ≤ 2 := (norm_sub_le _ _).trans
            (by rw [norm_exp_inner_eq_one', norm_exp_inner_eq_one']; norm_num)
          nlinarith [norm_nonneg (eFun (ξs n) x - eFun ξ x)]
        · have he_pt : Continuous (fun ω : Fin d → ℝ ↦ eFun ω x) := by dsimp only [eFun]; fun_prop
          have hsub_lim := ((he_pt.tendsto ξ).comp hξs).sub_const (eFun ξ x)
          rw [sub_self] at hsub_lim; simpa using hsub_lim.norm.pow 2
      have hnorm_lim : Tendsto (fun n ↦ Real.sqrt (‖eLp (ξs n) - eLp ξ‖ ^ 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n ↦ Real.sqrt (‖eLp (ξs n) - eLp ξ‖ ^ 2)) atTop
            (nhds (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        rwa [Real.sqrt_zero] at h0
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hnorm_lim
    let Φ : (Fin d → ℝ) → Lp ℂ 2 μ := fun ξ ↦ truncLe d γ f.fourierDensity T ξ • eLp ξ
    have hΦ_meas : Measurable Φ :=
      continuous_smul.measurable.comp ((measurable_truncLe f T).prodMk heLp_cont.measurable)
    have hΦ_coe : ∀ ξ, ∀ᵐ x ∂μ, Φ ξ x = truncLe d γ f.fourierDensity T ξ * eFun ξ x := fun ξ ↦ by
      filter_upwards [Lp.coeFn_smul (truncLe d γ f.fourierDensity T ξ) (eLp ξ),
        (he_memLp ξ).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    have hΦ_norm_sq : ∀ ξ, ‖Φ ξ‖ ^ 2 = ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 * volume.real D := by
      intro ξ; rw [norm_L2_sq_eq_integral_norm_sq]
      have hcongr : (fun x ↦ ‖Φ ξ x‖ ^ 2) =ᵐ[μ] fun _ ↦ ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 := by
        filter_upwards [hΦ_coe ξ] with x hx; rw [hx, norm_mul, norm_exp_inner_eq_one', mul_one]
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, hμ_univ, mul_comm]
    have hf_cont : Continuous f := by
      have hfn : (f : (Fin d → ℝ) → ℂ) = fun x ↦ ∫ ξ, featureRatio d γ f.fourierDensity ξ *
          eFun ξ x ∂tensorCauchyMeasure d γ := funext f.repr_eq
      rw [hfn]; exact continuous_integral_mul_exp (measurable_featureRatio f)
        (integrable_featureRatio f)
    have htrunc_int : Integrable (truncLe d γ f.fourierDensity T) (tensorCauchyMeasure d γ) :=
      (integrable_const T).mono' (measurable_truncLe f T).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ norm_truncLe_le_of_nonneg f.fourierDensity hT.le ξ)
    have hexp_cont : Continuous (expectedBestRFModel d γ f.fourierDensity T) := by
      rw [expectedBestRFModel_def]
      exact continuous_integral_mul_exp (measurable_truncLe f T) htrunc_int
    have hf_memLp : MemLp f 2 μ := MemLp.of_bound hf_cont.aestronglyMeasurable
      (∫ ξ, ‖featureRatio d γ f.fourierDensity ξ‖ ∂tensorCauchyMeasure d γ)
      (Eventually.of_forall fun x ↦ by
        rw [f.repr_eq x]; refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))
        dsimp only; rw [norm_mul, norm_exp_inner_eq_one', mul_one])
    have hexp_memLp : MemLp (expectedBestRFModel d γ f.fourierDensity T) 2 μ :=
      MemLp.of_bound hexp_cont.aestronglyMeasurable T (Eventually.of_forall fun x ↦ by
        rw [expectedBestRFModel_apply]
        exact (norm_integral_le_integral_norm _).trans
          ((integral_mono (integrable_truncLe_mul_exp f T x).norm (integrable_const T) fun ξ ↦ by
            rw [norm_mul, norm_exp_inner_eq_one', mul_one]
            exact norm_truncLe_le_of_nonneg f.fourierDensity hT.le ξ).trans_eq (by simp)))
    let fLp : Lp ℂ 2 μ := hf_memLp.toLp f
    let mLp : Lp ℂ 2 μ := hexp_memLp.toLp (expectedBestRFModel d γ f.fourierDensity T)
    set T' : ℝ := T * Real.sqrt (volume.real D)
    set σSq' : ℝ := rhoNormSq d γ f.fourierDensity * volume.real D
    have hT'_pos : 0 < T' := by positivity
    have hΦ_bd : ∀ ξ, ‖Φ ξ‖ ≤ T' := fun ξ ↦ by
      have hle : ‖Φ ξ‖ ^ 2 ≤ T' ^ 2 := by
        rw [hΦ_norm_sq, show T' ^ 2 = T ^ 2 * volume.real D by
          dsimp only [T']; rw [mul_pow, Real.sq_sqrt hvol_pos.le]]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_truncLe_le_of_nonneg f.fourierDensity hT.le ξ) 2) hvol_pos.le
      exact (Real.le_sqrt_of_sq_le hle).trans_eq (Real.sqrt_sq hT'_pos.le)
    have hΦ_int : Integrable Φ (tensorCauchyMeasure d γ) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable T' (Eventually.of_forall hΦ_bd)
    have hint_Φ_eq : (∫ ξ, Φ ξ ∂tensorCauchyMeasure d γ) = mLp := by
      refine ext_inner_left ℂ fun g ↦ ?_
      rw [(integral_inner (𝕜 := ℂ) hΦ_int g).symm]
      have hlhs_inner : ∀ ξ, @inner ℂ _ _ g (Φ ξ) =
          ∫ x, starRingEnd ℂ (g x) * (truncLe d γ f.fourierDensity T ξ * eFun ξ x) ∂μ := fun ξ ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hΦ_coe ξ] with x hx; rw [hx, RCLike.inner_apply, mul_comm]
      simp_rw [hlhs_inner]
      have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          starRingEnd ℂ (g p.2) * (truncLe d γ f.fourierDensity T p.1 * eFun p.1 p.2))
          ((tensorCauchyMeasure d γ).prod μ) := by
        have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ T * ‖g p.2‖)
            ((tensorCauchyMeasure d γ).prod μ) :=
          (((Lp.memLp g).integrable one_le_two).norm.comp_snd (tensorCauchyMeasure d γ)).const_mul T
        have hmeas : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            starRingEnd ℂ (g p.2) * (truncLe d γ f.fourierDensity T p.1 * eFun p.1 p.2))
            ((tensorCauchyMeasure d γ).prod μ) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable g).comp_snd).mul
            (((measurable_truncLe f T).comp measurable_fst).mul
              (by dsimp only [eFun]; fun_prop)).aestronglyMeasurable
        exact hdom.mono' hmeas (Eventually.of_forall fun p ↦ by
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_exp_inner_eq_one', mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (norm_truncLe_le_of_nonneg f.fourierDensity hT.le p.1) (norm_nonneg _))
      rw [integral_integral_swap hprod_int, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hexp_memLp.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, expectedBestRFModel_apply, integral_const_mul, mul_comm]
    let Z : Fin N → Ω → Lp ℂ 2 μ := fun k ω ↦ Φ (ωs k ω)
    have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = mLp := fun k ↦ by
      change P[Φ ∘ ωs k] = mLp
      rw [(h_law k).integral_comp hΦ_meas.aestronglyMeasurable, hint_Φ_eq]
    have hZ_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ σSq' := fun k ↦ by
      have hnorm_eq : (fun ω ↦ ‖Z k ω‖ ^ 2) =
          (fun ξ ↦ ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 * volume.real D) ∘ ωs k :=
        funext fun ω ↦ hΦ_norm_sq (ωs k ω)
      rw [hnorm_eq, (h_law k).integral_comp
        (((measurable_truncLe f T).norm.pow_const 2).mul_const _).aestronglyMeasurable,
        integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_norm_truncLe_sq_le_rhoNormSq f T) hvol_pos.le
    have hrho_nn : 0 ≤ rhoNormSq d γ f.fourierDensity := rhoNormSq_nonneg d γ f.fourierDensity
    have hbias_L2 : ‖fLp - mLp‖ ≤
        (rhoNormSq d γ f.fourierDensity / T) * Real.sqrt (volume.real D) := by
      have hsq : ‖fLp - mLp‖ ^ 2 ≤
          ((rhoNormSq d γ f.fourierDensity / T) * Real.sqrt (volume.real D)) ^ 2 := by
        rw [norm_L2_sq_eq_integral_norm_sq, mul_pow, Real.sq_sqrt hvol_pos.le, div_pow]
        have hint_sub : Integrable (fun x ↦ ‖(fLp - mLp) x‖ ^ 2) μ := by
          refine (L2.integrable_inner (𝕜 := ℂ) (fLp - mLp) (fLp - mLp)).norm.congr
            (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((fLp - mLp) x)]
          simp [Complex.norm_real]
        refine (integral_mono_ae hint_sub (integrable_const _) ?_).trans_eq
          (by rw [integral_const, smul_eq_mul, hμ_univ, mul_comm])
        filter_upwards [Lp.coeFn_sub fLp mLp, hf_memLp.coeFn_toLp, hexp_memLp.coeFn_toLp]
          with x hsub h1 h2
        rw [Pi.sub_apply] at hsub; rw [hsub, h1, h2]
        exact norm_sub_expectedBestRFModel_sq_le f hT x
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    have havg_L2_sq : ∀ ω, ‖fLp - ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω)‖ ^ 2 =
        ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2 := fun ω ↦ by
      rw [norm_L2_sq_eq_integral_norm_sq]; refine integral_congr_ae ?_
      have hsum_coe : ∀ s : Finset (Fin N), ∀ᵐ x ∂μ, (∑ k ∈ s, Z k ω) x =
          ∑ k ∈ s, truncLe d γ f.fourierDensity T (ωs k ω) * eFun (ωs k ω) x := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
          rw [Finset.sum_empty, hx]; simp
        | insert a t ha ih =>
          filter_upwards [Lp.coeFn_add (Z a ω) (∑ k ∈ t, Z k ω), hΦ_coe (ωs a ω), ih]
            with x hadd ha_c ht_c
          rw [Finset.sum_insert ha, hadd, Pi.add_apply, ha_c, ht_c, Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_sub fLp ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω),
        hf_memLp.coeFn_toLp, Lp.coeFn_smul (N : ℝ)⁻¹ (∑ k : Fin N, Z k ω),
        hsum_coe Finset.univ] with x hsub hf_x hsmul hsum_x
      rw [Pi.sub_apply] at hsub
      rw [hsub, hf_x, hsmul, Pi.smul_apply, hsum_x, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast, bestRFModel_apply]
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (probReal_norm_average_sub_mean_ge_le_four_thirds hN
        (h_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas))
        (fun k ↦ hΦ_meas.comp_aemeasurable (h_law k).aemeasurable)
        hZ_mean (fun k ↦ Eventually.of_forall fun ω ↦ hΦ_bd (ωs k ω)) hZ_sq
        hT'_pos (by positivity) hδ₀ hδ₁)
    simp only [Set.mem_ofPred_eq, Function.comp_apply, ← havg_L2_sq ω] at hω ⊢
    have htri : ‖fLp - ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω)‖ ≤
        (rhoNormSq d γ f.fourierDensity / T) * Real.sqrt (volume.real D) +
          ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - mLp‖ := by
      have h1 := norm_sub_le (fLp - mLp) (((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - mLp)
      rw [sub_sub_sub_cancel_right] at h1; linarith [hbias_L2]
    exact approx_error_scale_tail_le hrho_nn hT hN hδ₀ hδ₁ hvol_pos (norm_nonneg _) hω htri

/-- **Simultaneous `ℓ²` collocation approximation error bound between `f` and `bestRFModel`.**
Applying Hilbert-space Bernstein concentration directly in `EuclideanSpace ℂ (Fin m)` bounds
`∑ j : Fin m, ‖f (xs j) - f^*(xs j)‖ ^ 2` by `m * I₁(δ)` on a single event of failure
probability at most `δ` (with no `m` union-bound factor and no `δ / m` rescaling). -/
theorem probReal_sum_norm_sub_bestRFModel_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (xs : Fin m → Fin d → ℝ)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | (m : ℝ) * (2 * rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 +
        32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) <
      ∑ j : Fin m,
        ‖f (xs j) - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) (xs j)‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hempty : {ω | ((0 : ℕ) : ℝ) * (2 * rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 +
          32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
          4 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) <
        ∑ j : Fin 0,
          ‖f (xs j) - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) (xs j)‖ ^ 2} =
        ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]; exact hδ₀.le
  · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let eFun : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun ξ x ↦
      Complex.exp (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (x i : ℂ))
    let Φ : (Fin d → ℝ) → EuclideanSpace ℂ (Fin m) := fun ξ ↦
      WithLp.toLp 2 (fun j : Fin m ↦ truncLe d γ f.fourierDensity T ξ * eFun ξ (xs j))
    have hΦ_meas : Measurable Φ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℂ)).measurable.comp ?_
      refine measurable_pi_iff.mpr fun j ↦ ?_
      exact (measurable_truncLe f T).mul (by dsimp only [eFun]; fun_prop)
    have hΦ_norm_sq : ∀ ξ, ‖Φ ξ‖ ^ 2 =
        ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 * (m : ℝ) := fun ξ ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin m, ‖(Φ ξ).ofLp j‖ ^ 2 =
          ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 := fun j ↦ by
        dsimp only [Φ]
        rw [norm_mul, norm_exp_inner_eq_one', mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_comm]
    set T' : ℝ := T * Real.sqrt m
    set σSq' : ℝ := rhoNormSq d γ f.fourierDensity * m
    have hT'_pos : 0 < T' := by positivity
    have hΦ_bd : ∀ ξ, ‖Φ ξ‖ ≤ T' := fun ξ ↦ by
      have hle : ‖Φ ξ‖ ^ 2 ≤ T' ^ 2 := by
        rw [hΦ_norm_sq, show T' ^ 2 = T ^ 2 * (m : ℝ) by
          dsimp only [T']; rw [mul_pow, Real.sq_sqrt hm_r.le]]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_truncLe_le_of_nonneg f.fourierDensity hT.le ξ) 2) hm_r.le
      exact (Real.le_sqrt_of_sq_le hle).trans_eq (Real.sqrt_sq hT'_pos.le)
    have hΦ_int : Integrable Φ (tensorCauchyMeasure d γ) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable T' (Eventually.of_forall hΦ_bd)
    let fVec : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun j ↦ f (xs j))
    let mVec : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 (fun j ↦ expectedBestRFModel d γ f.fourierDensity T (xs j))
    have hint_Φ_eq : (∫ ξ, Φ ξ ∂tensorCauchyMeasure d γ) = mVec := by
      ext j
      let L : EuclideanSpace ℂ (Fin m) →L[ℝ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
      change L (∫ ξ, Φ ξ ∂tensorCauchyMeasure d γ) =
        expectedBestRFModel d γ f.fourierDensity T (xs j)
      rw [← L.integral_comp_comm hΦ_int, expectedBestRFModel_apply]
      rfl
    let Z : Fin N → Ω → EuclideanSpace ℂ (Fin m) := fun k ω ↦ Φ (ωs k ω)
    have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = mVec := fun k ↦ by
      change P[Φ ∘ ωs k] = mVec
      rw [(h_law k).integral_comp hΦ_meas.aestronglyMeasurable, hint_Φ_eq]
    have hZ_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ σSq' := fun k ↦ by
      have hnorm_eq : (fun ω ↦ ‖Z k ω‖ ^ 2) =
          (fun ξ ↦ ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2 * (m : ℝ)) ∘ ωs k :=
        funext fun ω ↦ hΦ_norm_sq (ωs k ω)
      rw [hnorm_eq, (h_law k).integral_comp
        (((measurable_truncLe f T).norm.pow_const 2).mul_const _).aestronglyMeasurable,
        integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_norm_truncLe_sq_le_rhoNormSq f T) hm_r.le
    have hrho_nn : 0 ≤ rhoNormSq d γ f.fourierDensity := rhoNormSq_nonneg d γ f.fourierDensity
    have hbias : ‖fVec - mVec‖ ≤ (rhoNormSq d γ f.fourierDensity / T) * Real.sqrt m := by
      have hsq : ‖fVec - mVec‖ ^ 2 ≤
          ((rhoNormSq d γ f.fourierDensity / T) * Real.sqrt m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hm_r.le, div_pow]
        have hsum_le : ∑ j : Fin m, ‖(fVec - mVec).ofLp j‖ ^ 2 ≤
            ∑ _j : Fin m, rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [WithLp.ofLp_sub]
          exact norm_sub_expectedBestRFModel_sq_le f hT (xs j)
        refine hsum_le.trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    have havg_sq : ∀ ω, ‖fVec - ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω)‖ ^ 2 =
        ∑ j : Fin m,
          ‖f (xs j) - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) (xs j)‖ ^ 2 :=
      fun ω ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let L : EuclideanSpace ℂ (Fin m) →L[ℝ] ℂ :=
          (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
        change ‖L fVec - L ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω)‖ ^ 2 = _
        rw [map_smul, map_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
          bestRFModel_apply]
        rfl
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (probReal_norm_average_sub_mean_ge_le_four_thirds hN
        (h_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas))
        (fun k ↦ hΦ_meas.comp_aemeasurable (h_law k).aemeasurable)
        hZ_mean (fun k ↦ Eventually.of_forall fun ω ↦ hΦ_bd (ωs k ω)) hZ_sq
        hT'_pos (by positivity) hδ₀ hδ₁)
    simp only [Set.mem_ofPred_eq, Function.comp_apply, ← havg_sq ω] at hω ⊢
    have htri : ‖fVec - ((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω)‖ ≤
        (rhoNormSq d γ f.fourierDensity / T) * Real.sqrt m +
          ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - mVec‖ := by
      have h1 := norm_sub_le (fVec - mVec) (((N : ℝ)⁻¹ • ∑ k : Fin N, Z k ω) - mVec)
      rw [sub_sub_sub_cancel_right] at h1; linarith [hbias]
    exact approx_error_scale_tail_le hrho_nn hT hN hδ₀ hδ₁ hm_r (norm_nonneg _)
      (by rw [mul_comm]; exact hω) htri

end ApproximationErrorBounds

/-! ### Decay rate of best random feature coefficients -/

section BestRFCoefficients

/-- Individual coefficient `c_k^* = N⁻¹ * truncLe d γ fHat T ω` of the empirical best random
feature model `bestRFModel`. -/
@[expose] noncomputable def bestRFCoeff (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ω : Fin d → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * truncLe d γ fHat T ω

/-- Unapplied definitional expansion of `bestRFCoeff`. -/
theorem bestRFCoeff_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) (N : ℕ) :
    bestRFCoeff d γ fHat T N = fun ω ↦ (N : ℂ)⁻¹ * truncLe d γ fHat T ω := rfl

/-- Pointwise evaluation of `bestRFCoeff`. -/
@[simp, grind =]
theorem bestRFCoeff_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ω : Fin d → ℝ) :
    bestRFCoeff d γ fHat T N ω = (N : ℂ)⁻¹ * truncLe d γ fHat T ω := rfl

/-- Expansion of `bestRFModel` as the random feature linear combination with coefficients
`bestRFCoeff`. -/
theorem bestRFModel_eq_sum_bestRFCoeff (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ)
    (T : ℝ) (N : ℕ) (ωs : Fin N → Fin d → ℝ) (x : Fin d → ℝ) :
    bestRFModel d γ fHat T N ωs x =
      ∑ k : Fin N, bestRFCoeff d γ fHat T N (ωs k) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ)) := by
  rw [bestRFModel_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bestRFCoeff_apply, mul_assoc]

/-- **High-probability `ℓ²` decay bound for `bestRFCoeff`.** For `f : CauchyFeatureSpec d γ`,
`0 < T`, `0 < N`, `δ ∈ (0, 1)`, and mutually independent Cauchy random features `ωs`,
`∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2` exceeds
`N⁻¹ * (‖f‖_ρ ^ 2 + 4 * T ^ 2 * log (2 / δ) / N + √(2 * T ^ 2 * ‖f‖_ρ ^ 2 * log (2 / δ) / N))`
with probability at most `δ`. -/
theorem probReal_sum_norm_bestRFCoeff_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T δ : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {ωs : Fin N → Ω → Fin d → ℝ} (h_indep : iIndepFun ωs P)
    (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | (N : ℝ)⁻¹ * (rhoNormSq d γ f.fourierDensity +
        4 * T ^ 2 * Real.log (2 / δ) / (N : ℝ) +
        Real.sqrt (2 * T ^ 2 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ))) <
      ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let φ : (Fin d → ℝ) → ℝ := fun ξ ↦ ‖truncLe d γ f.fourierDensity T ξ‖ ^ 2
  have hφ_meas : Measurable φ := (measurable_truncLe f T).norm.pow_const 2
  let Z : Fin N → Ω → ℝ := fun k ω ↦ φ (ωs k ω)
  set m : ℝ := ∫ ξ, φ ξ ∂tensorCauchyMeasure d γ
  have hm_le : m ≤ rhoNormSq d γ f.fourierDensity := integral_norm_truncLe_sq_le_rhoNormSq f T
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = m := fun k ↦
    (h_law k).integral_comp (f := φ) hφ_meas.aestronglyMeasurable
  have hZ_bd : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ T ^ 2 := fun k ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [Z, φ]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_truncLe_le_of_nonneg f.fourierDensity hT.le (ωs k ω)) 2
  have hφ2_bd : ∀ ξ, φ ξ ^ 2 ≤ T ^ 2 * ‖featureRatio d γ f.fourierDensity ξ‖ ^ 2 := fun ξ ↦ by
    dsimp only [φ]; rw [sq (‖truncLe d γ f.fourierDensity T ξ‖ ^ 2)]
    exact mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (norm_truncLe_le_of_nonneg f.fourierDensity hT.le ξ) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_truncLe_le_norm d γ f.fourierDensity T ξ) 2)
      (sq_nonneg _) (sq_nonneg T)
  have hZ_sq : ∀ k, ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ T ^ 2 * rhoNormSq d γ f.fourierDensity := fun k ↦ by
    have hfn : (fun ω ↦ ‖Z k ω‖ ^ 2) = (fun ξ ↦ φ ξ ^ 2) ∘ ωs k := funext fun ω ↦ by
      dsimp only [Function.comp_apply, Z]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hfn, (h_law k).integral_comp (hφ_meas.pow_const 2).aestronglyMeasurable, rhoNormSq_def,
      ← integral_const_mul]
    exact integral_mono ((f.integrable_ratio_sq.const_mul (T ^ 2)).mono'
      (hφ_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hφ2_bd ξ)))
      (f.integrable_ratio_sq.const_mul (T ^ 2)) hφ2_bd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_norm_average_sub_mean_ge_le hN (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas))
      (fun k ↦ hφ_meas.comp_aemeasurable (h_law k).aemeasurable) hZ_mean hZ_bd hZ_sq
      (sq_pos_of_pos hT) (mul_nonneg (sq_nonneg T) (rhoNormSq_nonneg d γ f.fourierDensity))
      hδ₀ hδ₁)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum_eq : ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2 =
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ k : Fin N, Z k ω) := by
    have hterm : ∀ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * Z k ω := fun k ↦ by
      rw [bestRFCoeff_apply, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hsum_eq] at hω
  have hlt := (mul_lt_mul_iff_right₀ (inv_pos.mpr hN_pos)).mp hω
  rw [Real.norm_eq_abs, smul_eq_mul,
    show 2 * (T ^ 2 * rhoNormSq d γ f.fourierDensity) =
      2 * T ^ 2 * rhoNormSq d γ f.fourierDensity by ring]
  exact (by linarith : 4 * T ^ 2 * Real.log (2 / δ) / (N : ℝ) +
    Real.sqrt (2 * T ^ 2 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) / (N : ℝ)) ≤
      (N : ℝ)⁻¹ * (∑ k : Fin N, Z k ω) - m).trans (le_abs_self _)

end BestRFCoefficients

end Papers.arxiv_2503_00300
