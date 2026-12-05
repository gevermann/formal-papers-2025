module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.KernelReduction
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnitRegions
public import Papers.arxiv_2501_11652.ConstantSignGeneral
public import Papers.arxiv_2501_11652.ConstantSignGeneralMin
public import Papers.arxiv_2501_11652.ConstantSignGeneralAnalysis
public import Papers.arxiv_2501_11652.MonotoneMethod

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_11652.Example2Cert
import Papers.arxiv_2501_11652.ReflectionGreen
import Papers.arxiv_2501_11652.ReflectionGreenSign
import Papers.arxiv_2501_11652.SecondOrderGreen
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Practical Nonlinear Examples for the Monotone Method (Examples 6.5 and 6.6)

Formalization of Examples 6.5 and 6.6 in Section 6 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 2356–2493) under standard Lean
axioms:

- **Example 6.5**:
  `v'(t) = λ tanh(t^2 - 2 v(-t) + v([t]))` a.e. on `[-1, 1]`, `v(-1) = v(1)`, with lower/upper
  solutions `α ≡ 1`, `β ≡ -1`, partial derivative bounds `|∂_x f| ≤ 2 |λ|`, `|∂_y f| ≤ |λ|`,
  general existence of extremal solutions for `0 ≤ λ ≤ min(m / 2, M)` when `\overline{H}_{m, M} ≥ 0`
  off `D_t`, unconditional positivity of `\overline{H}_{1/2, 1/5}` on `[-1, 1]^2` and existence of
  extremal solutions at `λ = 1 / 5` (`example1Particular_has_extremal_solutions`), and the
  uniqueness conjecture `example1UniqueSolutionConjecture`.
- **Example 6.6**:
  `v'(t) = λ tanh(t - v(-t) - v([t]))` a.e. on `[-T, T]`, `v(-T) = v(T)`, with lower/upper
  solutions `α ≡ T / 2`, `β ≡ -T / 2`, partial derivative bounds `|∂_x f| ≤ |λ|`, `|∂_y f| ≤ |λ|`,
  general existence of extremal solutions for `0 ≤ λ ≤ min(m, M)` when `\overline{H}_{m, M} ≥ 0`,
  rigorous analytical certification of `IsUnit (pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5)
  (21 / 100))).det` and uniform positivity `0 < reflPieceGreen (8 / 5) (21 / 100) (1 / 5) t s` on
  `[-8 / 5, 8 / 5]^2`, unconditional existence of extremal solutions on `[-4 / 5, 4 / 5]` for all
  `0 ≤ λ ≤ 1 / 5` and at `λ = 1 / 5` (`example2_has_extremal_solutions_eight_fifths`,
  `example2Particular_has_extremal_solutions`), and the uniqueness conjecture
  `example2UniqueSolutionConjecture`.

Source discrepancies: none in Examples 6.5–6.6 (at line 2424, `A_{1, 1}` is rounded to two
decimals as
`1.23`, matching `1.2289...`; our formalization proves exact rational interval enclosures of all
nine entries of `pieceMatrix (8 / 5) (1 / 5) (reflGreen (8 / 5) (21 / 100))`).
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2501_11652

public section

/-! ### 1. Hyperbolic tangent and trigonometric polynomial bounds -/

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  have h1 : 1 + Real.tanh u = Real.exp u / Real.cosh u := Real.one_add_tanh u
  have h2 : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := Real.one_sub_tanh u
  have hp1 : 0 < 1 + Real.tanh u := h1 ▸ div_pos (Real.exp_pos u) hcosh
  have hp2 : 0 < 1 - Real.tanh u := h2 ▸ div_pos (Real.exp_pos (-u)) hcosh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma deriv_tanh_mem_Icc (u : ℝ) : 1 / Real.cosh u ^ 2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [← Real.one_sub_tanh_sq u]
  linarith [sq_nonneg (Real.tanh u)]

private lemma abs_tanh_sub_le (u₁ u₂ : ℝ) : |Real.tanh u₁ - Real.tanh u₂| ≤ |u₁ - u₂| := by
  have hd : ∀ x, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := Real.hasDerivAt_tanh
  have hle : ∀ a b : ℝ, a ≤ b → |Real.tanh b - Real.tanh a| ≤ b - a := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.tanh hlt
        Real.continuous_tanh.continuousOn fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
      rw [(hd c).deriv] at hc
      have hslope : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc).symm
      rw [hslope, abs_mul, abs_of_nonneg (deriv_tanh_mem_Icc c).1, abs_of_pos (sub_pos.mpr hlt)]
      nlinarith [(deriv_tanh_mem_Icc c).2]
  rcases le_total u₂ u₁ with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hle u₂ u₁ h
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle u₁ u₂ h

private lemma nonneg_on_Ici_of_deriv {f df : ℝ → ℝ} (h0 : f 0 = 0)
    (hdf : ∀ t, HasDerivAt f (df t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ df t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hdf u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by rw [(hdf u).deriv]; exact hnn u (interior_Ici (α := ℝ) ▸ hu).le
  simpa [h0] using hm (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

private lemma sin_cos_poly_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
      x - x ^ 3 / 6 ≤ Real.sin x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_on_Ici_of_deriv (by simp) (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      fun t _ ↦ by linarith [Real.cos_le_one t]
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_on_Ici_of_deriv (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (df := fun t ↦ t - Real.sin t) (by norm_num)
      (fun t ↦ ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_on_Ici_of_deriv (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (df := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by norm_num)
      (fun t ↦ ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_on_Ici_of_deriv (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (df := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
      (fun t ↦ ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      h3
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_on_Ici_of_deriv (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (df := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by norm_num)
      (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
      h4
  exact ⟨by linarith [h2 x hx], by linarith [h5 x hx], by linarith [h3 x hx], by linarith [h4 x hx]⟩

/-! ### 2. Example 6.5 -/

/-- Nonlinearity `f(t, x, y) = λ tanh(t^2 - 2 x + y)` on `[-1, 1]`. -/
@[expose] noncomputable def example1RHS (lam t x y : ℝ) : ℝ :=
  lam * Real.tanh (t ^ 2 - 2 * x + y)

/-- Definitional unfolding of `example1RHS`. -/
theorem example1RHS_def (lam t x y : ℝ) :
    example1RHS lam t x y = lam * Real.tanh (t ^ 2 - 2 * x + y) := rfl

/-- `example1RHS lam` is a Carathéodory function on `[-T, T]` for every `T` and `lam`. -/
theorem isCaratheodoryFun_example1RHS (T lam : ℝ) :
    IsCaratheodoryFun T (example1RHS lam) := by
  refine ⟨Eventually.of_forall fun t ↦ ?_, fun x y ↦ ?_, fun R _ ↦ ?_⟩
  · simp only [example1RHS_def]
    exact continuous_const.mul (Real.continuous_tanh.comp
      ((continuous_const.sub (continuous_const.mul continuous_fst)).add continuous_snd))
  · simp only [example1RHS_def]
    exact (continuous_const.mul (Real.continuous_tanh.comp
      (((continuous_pow 2).sub continuous_const).add
        continuous_const))).aestronglyMeasurable.restrict
  · refine ⟨fun _ ↦ |lam|, integrableOn_const measure_Icc_lt_top.ne, fun x y _ _ ↦
      Eventually.of_forall fun t ↦ ?_⟩
    rw [example1RHS_def, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg lam) (abs_tanh_le_one _)

/-- Partial derivatives of `example1RHS lam` and uniform bounds `|∂_x f| ≤ 2 |λ|`,
`|∂_y f| ≤ |λ|`. -/
theorem hasDerivAt_example1RHS (lam t x y : ℝ) :
    HasDerivAt (fun ξ ↦ example1RHS lam t ξ y)
      (-2 * lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) x ∧
    HasDerivAt (fun η ↦ example1RHS lam t x η)
      (lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) y ∧
    |-2 * lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2| ≤ 2 * |lam| ∧
    |lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2| ≤ |lam| := by
  have hd_in_x : HasDerivAt (fun ξ ↦ t ^ 2 - 2 * ξ + y) (-2) x :=
    (((hasDerivAt_const x (t ^ 2)).sub ((hasDerivAt_id x).const_mul 2)).add
      (hasDerivAt_const x y)).congr_deriv (by ring)
  have hd_in_y : HasDerivAt (fun η ↦ t ^ 2 - 2 * x + η) 1 y :=
    ((hasDerivAt_const y (t ^ 2 - 2 * x)).add (hasDerivAt_id y)).congr_deriv (by ring)
  have hdx : HasDerivAt (fun ξ ↦ example1RHS lam t ξ y)
      (-2 * lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) x :=
    (((Real.hasDerivAt_tanh _).comp x hd_in_x).const_mul lam).congr_deriv (by ring)
  have hdy : HasDerivAt (fun η ↦ example1RHS lam t x η)
      (lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) y :=
    (((Real.hasDerivAt_tanh _).comp y hd_in_y).const_mul lam).congr_deriv (by ring)
  have hc := deriv_tanh_mem_Icc (t ^ 2 - 2 * x + y)
  refine ⟨hdx, hdy, ?_, ?_⟩
  · rw [show -2 * lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2 =
        (-2 * lam) * (1 / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg hc.1]
    nlinarith [abs_nonneg lam, hc.2]
  · rw [show lam / Real.cosh (t ^ 2 - 2 * x + y) ^ 2 =
        lam * (1 / Real.cosh (t ^ 2 - 2 * x + y) ^ 2) by ring,
      abs_mul, abs_of_nonneg hc.1]
    nlinarith [abs_nonneg lam, hc.2]

/-- Global Lipschitz bound for `example1RHS lam` matching `|∂_x f| ≤ 2 |λ|` and `|∂_y f| ≤ |λ|`. -/
theorem abs_example1RHS_sub_le (lam t x₁ y₁ x₂ y₂ : ℝ) :
    |example1RHS lam t x₁ y₁ - example1RHS lam t x₂ y₂| ≤
      2 * |lam| * |x₁ - x₂| + |lam| * |y₁ - y₂| := by
  rw [example1RHS_def, example1RHS_def, ← mul_sub, abs_mul]
  have h := abs_tanh_sub_le (t ^ 2 - 2 * x₁ + y₁) (t ^ 2 - 2 * x₂ + y₂)
  have harg : |(t ^ 2 - 2 * x₁ + y₁) - (t ^ 2 - 2 * x₂ + y₂)| ≤ 2 * |x₁ - x₂| + |y₁ - y₂| := by
    rw [show (t ^ 2 - 2 * x₁ + y₁) - (t ^ 2 - 2 * x₂ + y₂) = -2 * (x₁ - x₂) + (y₁ - y₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos two_pos]
  nlinarith [abs_nonneg lam]

/-- For every `lam ≥ 0`, the constant function `α ≡ 1` is a lower solution for `example1RHS lam`
on `[-1, 1]`. -/
theorem isLowerSolution_example1RHS_one {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLowerSolution 1 (example1RHS lam) (fun _ ↦ 1) := by
  refine ⟨(LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨0, hasDerivAt_const t 1, ?_⟩
  rw [example1RHS_def]
  have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hneg : Real.tanh (t ^ 2 - 2 * 1 + 1) ≤ 0 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono.monotone (by linarith : t ^ 2 - 2 * 1 + 1 ≤ 0)
  exact mul_nonpos_of_nonneg_of_nonpos hlam hneg

/-- For every `lam ≥ 0`, the constant function `β ≡ -1` is an upper solution for `example1RHS lam`
on `[-1, 1]`. -/
theorem isUpperSolution_example1RHS_neg_one {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUpperSolution 1 (example1RHS lam) (fun _ ↦ -1) := by
  refine ⟨(LipschitzWith.const (-1)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
  refine ⟨0, hasDerivAt_const t (-1), ?_⟩
  rw [example1RHS_def]
  exact mul_nonneg hlam (Real.tanh_nonneg (by nlinarith [sq_nonneg t]))

/-- General existence of extremal solutions for `v'(t) = λ tanh(t^2 - 2 v(-t) + v([t]))`: if
`\overline{H}_{m, M} ≥ 0` off `D_t` for `T = 1` and `0 ≤ lam ≤ min (m / 2) M`, then the problem has
maximal and minimal solutions in the sector `[-1, 1]`, approximated uniformly by monotone iterates
starting at `1` and `-1`. -/
theorem example1_has_extremal_solutions {m M lam : ℝ}
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / 1)
    (hdet : IsUnit (pieceMatrix 1 M (reflGreen 1 m)).det)
    (hH : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, s ∉ reflBreakSetAt 1 t →
      0 ≤ reflPieceGreen 1 m M t s)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ min (m / 2) M) :
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = (fun _ ↦ 1) ∧ βSeq 0 = (fun _ ↦ -1) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
        -1 ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ 1) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-1 : ℝ) 1) ∧
      IsNonlinearReflPieceSolution 1 (example1RHS lam) φ ∧
      IsNonlinearReflPieceSolution 1 (example1RHS lam) ψ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ 1) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS lam) u →
        (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ u t ∧ u t ≤ 1) →
        ∀ t ∈ Icc (-1 : ℝ) 1, ψ t ≤ u t ∧ u t ≤ φ t := by
  have hm_ge : 2 * lam ≤ m := by linarith [le_min_iff.mp hlam]
  have hM_ge : lam ≤ M := (le_min_iff.mp hlam).2
  refine monotoneMethod_of_nonneg zero_lt_one hm hdet hH
    (isCaratheodoryFun_example1RHS 1 lam) (isLowerSolution_example1RHS_one hlam0)
    (isUpperSolution_example1RHS_neg_one hlam0) (fun _ _ ↦ by norm_num) ?_
  refine Eventually.of_forall fun t x₁ x₂ y₁ y₂ _ hx _ _ hy _ ↦ ?_
  have hlip := abs_example1RHS_sub_le lam t x₁ y₁ x₂ y₂
  rw [abs_of_nonneg hlam0, abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
  have hlow := (abs_le.mp hlip).1
  nlinarith [sub_nonneg.mpr hx, sub_nonneg.mpr hy]

/-- Unconditional positivity of `\overline{H}_{1/2, 1/5}` for `T = 1` and unconditional
existence of extremal solutions for `v'(t) = tanh(t^2 - 2 v(-t) + v([t])) / 5` on `[-1, 1]`,
`v(-1) = v(1)`. -/
theorem example1Particular_has_extremal_solutions :
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      c ≤ reflPieceGreen 1 (1 / 2) (1 / 5) t s) ∧
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = (fun _ ↦ 1) ∧ βSeq 0 = (fun _ ↦ -1) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
        -1 ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ 1) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-1 : ℝ) 1) ∧
      IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) φ ∧
      IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) ψ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ 1) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) u →
        (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ u t ∧ u t ≤ 1) →
        ∀ t ∈ Icc (-1 : ℝ) 1, ψ t ≤ u t ∧ u t ≤ φ t := by
  have hpi := Real.pi_gt_three
  have hmT : (1 / 2 : ℝ) * 1 ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := ⟨by linarith, by linarith⟩
  have hpoly := sin_cos_poly_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsin_pos : 0 < Real.sin (1 / 2) := by linarith [hpoly.2.1]
  have hupp : (1 / 5 : ℝ) < (1 / 2) * (1 / 2) * (-1 + Real.cot ((1 / 2) * 1)) := by
    rw [mul_one, Real.cot_eq_cos_div_sin]
    have h95 : 9 * Real.sin (1 / 2) < 5 * Real.cos (1 / 2) := by linarith [hpoly.1, hpoly.2.1]
    have : 9 / 5 < Real.cos (1 / 2) / Real.sin (1 / 2) :=
      (div_lt_div_iff₀ (by norm_num) hsin_pos).mpr (by linarith)
    linarith
  obtain ⟨hm_ne, hmM, c, hc, hH⟩ := reflPieceGreen_pos_of_le_one zero_lt_one le_rfl hmT
    (by norm_num) (by norm_num) hupp
  have hdet := (isUnit_det_pieceMatrix_reflGreen_iff_of_le_one zero_lt_one le_rfl hm_ne).mpr hmM
  refine ⟨⟨c, hc, hH⟩, example1_has_extremal_solutions hm_ne hdet
    (fun t ht s hs _ ↦ hc.le.trans (hH t ht s hs)) (by norm_num) (by norm_num)⟩

/-- Uniqueness conjecture in the sector `[-1, 1]` on `[-1, 1]` for
`v'(t) = tanh(t^2 - 2 v(-t) + v([t])) / 5`, `v(-1) = v(1)`. -/
def example1UniqueSolutionConjecture : Prop :=
  ∃ v : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) v ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ v t ∧ v t ≤ 1) ∧
    ∀ w : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) w →
      (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ w t ∧ w t ≤ 1) → EqOn w v (Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `example1UniqueSolutionConjecture`. -/
theorem example1UniqueSolutionConjecture_def :
    example1UniqueSolutionConjecture ↔
      ∃ v : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) v ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ v t ∧ v t ≤ 1) ∧
        ∀ w : ℝ → ℝ, IsNonlinearReflPieceSolution 1 (example1RHS (1 / 5)) w →
          (∀ t ∈ Icc (-1 : ℝ) 1, -1 ≤ w t ∧ w t ≤ 1) → EqOn w v (Icc (-1 : ℝ) 1) := Iff.rfl

/-! ### 3. Example 6.6 -/

/-- Nonlinearity `f(t, x, y) = λ tanh(t - x - y)` on `[-T, T]`. -/
@[expose] noncomputable def example2RHS (lam t x y : ℝ) : ℝ :=
  lam * Real.tanh (t - x - y)

/-- Definitional unfolding of `example2RHS`. -/
theorem example2RHS_def (lam t x y : ℝ) :
    example2RHS lam t x y = lam * Real.tanh (t - x - y) := rfl

/-- `example2RHS lam` is a Carathéodory function on `[-T, T]` for every `T` and `lam`. -/
theorem isCaratheodoryFun_example2RHS (T lam : ℝ) :
    IsCaratheodoryFun T (example2RHS lam) :=
  ⟨Eventually.of_forall fun _ ↦ continuous_const.mul (Real.continuous_tanh.comp
    ((continuous_const.sub continuous_fst).sub continuous_snd)),
   fun _ _ ↦ (continuous_const.mul (Real.continuous_tanh.comp
    ((continuous_id.sub continuous_const).sub continuous_const))).aestronglyMeasurable.restrict,
   fun _ _ ↦ ⟨fun _ ↦ |lam|, integrableOn_const measure_Icc_lt_top.ne, fun _ _ _ _ ↦
    Eventually.of_forall fun _ ↦ by
      rw [example2RHS_def, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg lam) (abs_tanh_le_one _)⟩⟩

/-- Partial derivatives of `example2RHS lam` and uniform bounds `|∂_x f| ≤ |λ|`,
`|∂_y f| ≤ |λ|`. -/
theorem hasDerivAt_example2RHS (lam t x y : ℝ) :
    HasDerivAt (fun ξ ↦ example2RHS lam t ξ y)
      (-lam / Real.cosh (t - x - y) ^ 2) x ∧
    HasDerivAt (fun η ↦ example2RHS lam t x η)
      (-lam / Real.cosh (t - x - y) ^ 2) y ∧
    |deriv (fun ξ ↦ example2RHS lam t ξ y) x| ≤ |lam| ∧
    |deriv (fun η ↦ example2RHS lam t x η) y| ≤ |lam| := by
  have hdx_in : HasDerivAt (fun ξ ↦ t - ξ - y) (-1) x :=
    (((hasDerivAt_const x t).sub (hasDerivAt_id x)).sub
      (hasDerivAt_const x y)).congr_deriv (by ring)
  have hdy_in : HasDerivAt (fun η ↦ t - x - η) (-1) y :=
    ((hasDerivAt_const y (t - x)).sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hdx : HasDerivAt (fun ξ ↦ example2RHS lam t ξ y)
      (-lam / Real.cosh (t - x - y) ^ 2) x :=
    (((Real.hasDerivAt_tanh _).comp x hdx_in).const_mul lam).congr_deriv (by ring)
  have hdy : HasDerivAt (fun η ↦ example2RHS lam t x η)
      (-lam / Real.cosh (t - x - y) ^ 2) y :=
    (((Real.hasDerivAt_tanh _).comp y hdy_in).const_mul lam).congr_deriv (by ring)
  have hbnd : |-lam / Real.cosh (t - x - y) ^ 2| ≤ |lam| := by
    have hc := deriv_tanh_mem_Icc (t - x - y)
    rw [show -lam / Real.cosh (t - x - y) ^ 2 = (-lam) * (1 / Real.cosh (t - x - y) ^ 2) by ring,
      abs_mul, abs_neg, abs_of_nonneg hc.1]
    nlinarith [abs_nonneg lam, hc.2]
  exact ⟨hdx, hdy, by rw [hdx.deriv]; exact hbnd, by rw [hdy.deriv]; exact hbnd⟩

/-- Global Lipschitz bound for `example2RHS lam` matching `|∂_x f| ≤ |λ|` and `|∂_y f| ≤ |λ|`. -/
theorem abs_example2RHS_sub_le (lam t x₁ y₁ x₂ y₂ : ℝ) :
    |example2RHS lam t x₁ y₁ - example2RHS lam t x₂ y₂| ≤
      |lam| * |x₁ - x₂| + |lam| * |y₁ - y₂| := by
  rw [example2RHS_def, example2RHS_def, ← mul_sub, abs_mul]
  have h := abs_tanh_sub_le (t - x₁ - y₁) (t - x₂ - y₂)
  have harg : |(t - x₁ - y₁) - (t - x₂ - y₂)| ≤ |x₁ - x₂| + |y₁ - y₂| := by
    rw [show (t - x₁ - y₁) - (t - x₂ - y₂) = -(x₁ - x₂) + -(y₁ - y₂) by ring]
    simpa only [abs_neg] using abs_add_le (-(x₁ - x₂)) (-(y₁ - y₂))
  nlinarith [abs_nonneg lam]

/-- For every `T` and `lam ≥ 0`, the constant function `α ≡ T / 2` is a lower solution for
`example2RHS lam` on `[-T, T]`. -/
theorem isLowerSolution_example2RHS_half (T : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLowerSolution T (example2RHS lam) (fun _ ↦ T / 2) := by
  refine ⟨(LipschitzWith.const (T / 2)).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨0, hasDerivAt_const t (T / 2), ?_⟩
  have hneg : Real.tanh (t - T / 2 - T / 2) ≤ 0 := by
    simpa [Real.tanh_zero] using
      Real.tanh_strictMono.monotone (by linarith [ht.2] : t - T / 2 - T / 2 ≤ 0)
  exact mul_nonpos_of_nonneg_of_nonpos hlam hneg

/-- For every `T` and `lam ≥ 0`, the constant function `β ≡ -T / 2` is an upper solution for
`example2RHS lam` on `[-T, T]`. -/
theorem isUpperSolution_example2RHS_neg_half (T : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUpperSolution T (example2RHS lam) (fun _ ↦ -(T / 2)) := by
  refine ⟨(LipschitzWith.const (-(T / 2))).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨0, hasDerivAt_const t (-(T / 2)),
    mul_nonneg hlam (Real.tanh_nonneg (by linarith [ht.1]))⟩

/-- General existence of extremal solutions for `v'(t) = λ tanh(t - v(-t) - v([t]))`: for `T > 0`,
if `\overline{H}_{m, M} ≥ 0` off `D_t` and `0 ≤ lam ≤ min m M`, then the problem has maximal and
minimal solutions in `[-(T / 2), T / 2]`, approximated uniformly by monotone iterates starting at
`T / 2` and `-(T / 2)`. -/
theorem example2_has_extremal_solutions {T m M lam : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hH : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ min m M) :
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = (fun _ ↦ T / 2) ∧ βSeq 0 = (fun _ ↦ -(T / 2)) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-T) T,
        -(T / 2) ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ T / 2) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-T) T) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-T) T) ∧
      IsNonlinearReflPieceSolution T (example2RHS lam) φ ∧
      IsNonlinearReflPieceSolution T (example2RHS lam) ψ ∧
      (∀ t ∈ Icc (-T) T, -(T / 2) ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ T / 2) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution T (example2RHS lam) u →
        (∀ t ∈ Icc (-T) T, -(T / 2) ≤ u t ∧ u t ≤ T / 2) →
        ∀ t ∈ Icc (-T) T, ψ t ≤ u t ∧ u t ≤ φ t := by
  obtain ⟨hm_ge, hM_ge⟩ := le_min_iff.mp hlam
  refine monotoneMethod_of_nonneg hT hm hdet hH (isCaratheodoryFun_example2RHS T lam)
    (isLowerSolution_example2RHS_half T hlam0) (isUpperSolution_example2RHS_neg_half T hlam0)
    (fun _ _ ↦ by linarith) (Eventually.of_forall fun t x₁ x₂ y₁ y₂ _ hx _ _ hy _ ↦ ?_)
  have hlip := abs_example2RHS_sub_le lam t x₁ y₁ x₂ y₂
  rw [abs_of_nonneg hlam0, abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
  nlinarith [(abs_le.mp hlip).1, sub_nonneg.mpr hx, sub_nonneg.mpr hy]

/-- Certified existence of extremal solutions at `T = 8 / 5` (`1.6`) for all `0 ≤ lam ≤ 1 / 5`
(`min (21 / 100) (1 / 5) = 1 / 5`): `v'(t) = lam * tanh(t - v(-t) - v([t]))` unconditionally admits
extremal solutions in `[-(4 / 5), 4 / 5]` approximated uniformly by monotone iterates starting at
`4 / 5` and `-(4 / 5)`. -/
theorem example2_has_extremal_solutions_eight_fifths {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5) :
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = (fun _ ↦ 4 / 5) ∧ βSeq 0 = (fun _ ↦ -(4 / 5)) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5),
        -(4 / 5) ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ 4 / 5) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-(8 / 5 : ℝ)) (8 / 5)) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-(8 / 5 : ℝ)) (8 / 5)) ∧
      IsNonlinearReflPieceSolution (8 / 5) (example2RHS lam) φ ∧
      IsNonlinearReflPieceSolution (8 / 5) (example2RHS lam) ψ ∧
      (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ 4 / 5) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS lam) u →
        (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ u t ∧ u t ≤ 4 / 5) →
        ∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ψ t ≤ u t ∧ u t ≤ φ t := by
  have h := example2_has_extremal_solutions (by norm_num : (0 : ℝ) < 8 / 5)
    nonEigenvalue_twenty_one_hundredths_eight_fifths isUnit_det_pieceMatrix_eight_fifths
    (fun t ht s hs _ ↦ (reflPieceGreen_eight_fifths_pos t ht s hs).2.le) hlam0
    (le_min (hlam.trans (by norm_num)) hlam)
  simpa only [show ((8 / 5 : ℝ) / 2) = 4 / 5 by norm_num] using h

/-- Certified positivity of `\overline{H}_{21/100, 1/5}` on `[-(8 / 5), 8 / 5]^2` and unconditional
existence of extremal solutions for `v'(t) = tanh(t - v(-t) - v([t])) / 5` on `[-8 / 5, 8 / 5]`,
`v(-8 / 5) = v(8 / 5)`. -/
theorem example2Particular_has_extremal_solutions :
    (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ∀ s ∈ Icc (-(8 / 5 : ℝ)) (8 / 5),
      1 / 20 ≤ reflPieceGreen (8 / 5) (21 / 100) (1 / 5) t s) ∧
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = (fun _ ↦ 4 / 5) ∧ βSeq 0 = (fun _ ↦ -(4 / 5)) ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5),
        -(4 / 5) ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ 4 / 5) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-(8 / 5 : ℝ)) (8 / 5)) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-(8 / 5 : ℝ)) (8 / 5)) ∧
      IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) φ ∧
      IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) ψ ∧
      (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ 4 / 5) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) u →
        (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ u t ∧ u t ≤ 4 / 5) →
        ∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), ψ t ≤ u t ∧ u t ≤ φ t :=
  ⟨fun t ht s hs ↦ (reflPieceGreen_eight_fifths_pos t ht s hs).1,
   example2_has_extremal_solutions_eight_fifths (by norm_num) le_rfl⟩

/-- Uniqueness conjecture in the sector `[-(4 / 5), 4 / 5]` on `[-(8 / 5), 8 / 5]` for
`v'(t) = tanh(t - v(-t) - v([t])) / 5`, `v(-8 / 5) = v(8 / 5)`. -/
def example2UniqueSolutionConjecture : Prop :=
  ∃ v : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) v ∧
    (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ v t ∧ v t ≤ 4 / 5) ∧
    ∀ w : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) w →
      (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ w t ∧ w t ≤ 4 / 5) →
      EqOn w v (Icc (-(8 / 5 : ℝ)) (8 / 5))

/-- Definitional unfolding of `example2UniqueSolutionConjecture`. -/
theorem example2UniqueSolutionConjecture_def :
    example2UniqueSolutionConjecture ↔
      ∃ v : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) v ∧
        (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ v t ∧ v t ≤ 4 / 5) ∧
        ∀ w : ℝ → ℝ, IsNonlinearReflPieceSolution (8 / 5) (example2RHS (1 / 5)) w →
          (∀ t ∈ Icc (-(8 / 5 : ℝ)) (8 / 5), -(4 / 5) ≤ w t ∧ w t ≤ 4 / 5) →
          EqOn w v (Icc (-(8 / 5 : ℝ)) (8 / 5)) := Iff.rfl

end

end Papers.arxiv_2501_11652
