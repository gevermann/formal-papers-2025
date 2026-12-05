module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.GeneralRecurrence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform and Small-Degree Chromatic-Root Bounds for Bounded-Degree Graphs

Formalization of the extremal chromatic-root constant $K_\Delta$, Section 4.1
(`\label{lem:bound log(1+x)}` and `\label{prop:main general}`), the uniform $4.25 \Delta(G)$
chromatic-root bound, and the certified small-degree upper bounds on
$K_\Delta$ of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

Re-exports `Papers.arxiv_2505_04366.GeneralRecurrence`.

## Main declarations

- **Extremal maximum-degree chromatic-root constant $K_\Delta$**: `maxDegreeRootConstant`,
  `maxDegreeRootConstant_def`, `isLeast_maxDegreeRootConstant`,
  `norm_le_maxDegreeRootConstant_mul`, `maxDegreeRootConstant_le_iff`,
  `one_le_maxDegreeRootConstant`, `maxDegreeRootConstant_le`.
- **Logarithmic and uniform exponential zero-free disk**: `exp_sub_sq_lt_one_add`,
  `exp_sub_sq_le_one_add`, `lem_bound_log_one_add_counterexample`,
  `forestPolynomial_aeval_ne_zero_of_exp_le`, `forestPolynomial_aeval_ne_zero_of_exp_le_lt`.
- **Uniform chromatic-root bound**: `norm_le_of_aeval_chromaticPolynomial_eq_zero`.
- **Certified upper bounds on $K_\Delta$**: `maxDegreeRootConstant_three_le`,
  `maxDegreeRootConstant_four_le`, `maxDegreeRootConstant_five_le`,
  `maxDegreeRootConstant_six_le`, `maxDegreeRootConstant_twenty_le`,
  `maxDegreeRootConstant_hundred_le`.

## Source correspondence

- Section 1 ($K_\Delta$, lower bound $K_\Delta \ge 1$ from $K_{\Delta + 1}$):
  `maxDegreeRootConstant`, `isLeast_maxDegreeRootConstant`, `norm_le_maxDegreeRootConstant_mul`,
  `maxDegreeRootConstant_le_iff`, `one_le_maxDegreeRootConstant`.
- `\label{lem:bound log(1+x)}`: `exp_sub_sq_lt_one_add` (interior `(0, 1/2]`),
  `exp_sub_sq_le_one_add` (sharp non-strict form on `[0, 1/2]`),
  `lem_bound_log_one_add_counterexample` (endpoint `x = 0`).
- `\label{prop:main general}`: `forestPolynomial_aeval_ne_zero_of_exp_le`,
  `forestPolynomial_aeval_ne_zero_of_exp_le_lt`.
- `\label{thm:main}`: `norm_le_of_aeval_chromaticPolynomial_eq_zero`, `maxDegreeRootConstant_le`.
- `\label{tab:main general}`: `maxDegreeRootConstant_three_le`, `maxDegreeRootConstant_four_le`,
  `maxDegreeRootConstant_five_le`, `maxDegreeRootConstant_six_le`,
  `maxDegreeRootConstant_twenty_le`, `maxDegreeRootConstant_hundred_le`.

## Formalization notes

- **Lemma 4.4 (`\label{lem:bound log(1+x)}`, `SubmissionCTrervision.tex:730-732`,
  `arXiv:2505.04366v2`)**: the preprint states $1 - x > \exp(-x - x^2)$ on the closed interval
  $x \in [0, 1/2]$, whereas at $x = 0$ both sides equal $1$
  (`lem_bound_log_one_add_counterexample`).
  The sharp non-strict inequality $\exp(-x - x^2) \le 1 - x$ holds on $[0, 1/2]$
  (`exp_sub_sq_le_one_add` under $y = -x \in [-1/2, 0]$), and the strict inequality holds on
  $(0, 1/2]$ (`exp_sub_sq_lt_one_add` for $y \in [-1/2, 0)$). Because `\label{prop:main general}`
  applies Lemma 4.4 only to strictly positive terms $\alpha_i > 0$,
  `forestPolynomial_aeval_ne_zero_of_exp_le` and all downstream results hold unmodified.
- `forestPolynomial_aeval_ne_zero_of_exp_le` holds for all `2 ≤ Δ` and any $a \in (0, 1)$, and
  `forestPolynomial_aeval_ne_zero_of_exp_le_lt` records the stated `2 ≤ Δ` and $a < 1 - 1 / \Delta$
  form from `\label{prop:main general}`.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Extremal Maximum-Degree Chromatic-Root Constant $K_\Delta$ -/

section RootConstantDef

/-- Extremal chromatic-root constant $K_\Delta$: the infimum of all real constants $K$ such that
every complex root $z$ of the chromatic polynomial of every finite graph of maximum degree at most
$\Delta$ satisfies $\|z\| \le K \Delta$. -/
noncomputable def maxDegreeRootConstant (Δ : ℕ) : ℝ :=
  sInf {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ → ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 →
      ‖z‖ ≤ K * (Δ : ℝ)}

/-- Definitional unfolding of `maxDegreeRootConstant`. -/
theorem maxDegreeRootConstant_def (Δ : ℕ) :
    maxDegreeRootConstant Δ =
      sInf {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.maxDegree ≤ Δ → ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 →
          ‖z‖ ≤ K * (Δ : ℝ)} := by rfl

private def rootConstantSet (Δ : ℕ) : Set ℝ :=
  {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ → ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 →
      ‖z‖ ≤ K * (Δ : ℝ)}

private lemma one_mem_lowerBounds_rootConstantSet {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (1 : ℝ) ∈ lowerBounds (rootConstantSet Δ) := by
  intro K hK
  let G : SimpleGraph (Fin (Δ + 1)) := completeGraph (Fin (Δ + 1))
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg : ∀ v : Fin (Δ + 1), G.degree v = Δ := fun v ↦ by
    have hnb : G.neighborSet v = ({v}ᶜ : Set (Fin (Δ + 1))) := by ext w; simp [G]
    rw [← G.ncard_neighborSet, hnb, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    omega
  have hmax : G.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ Δ fun v ↦ (hdeg v).le
  have hroot : Polynomial.aeval (Δ : ℂ) G.chromaticPolynomial = 0 := by
    rw [show G = (⊤ : SimpleGraph (Fin (Δ + 1))) from rfl, chromaticPolynomial_top_eq_prod,
      Nat.card_fin, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self Δ)) (by simp)
  have hbound : ‖(Δ : ℂ)‖ ≤ K * (Δ : ℝ) := hK (Δ + 1) G hmax (Δ : ℂ) hroot
  rw [Complex.norm_natCast] at hbound
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  nlinarith

private lemma bddBelow_rootConstantSet {Δ : ℕ} (hΔ : 1 ≤ Δ) : BddBelow (rootConstantSet Δ) :=
  ⟨1, one_mem_lowerBounds_rootConstantSet hΔ⟩

end RootConstantDef

/-! ### 2. Quadratic Exponential Lower Bounds and Geometric Degree Sums -/

section LogBounds

/-- Strict inequality for `\label{lem:bound log(1+x)}` on `[-1 / 2, 0)` (equivalently
`y ∈ (0, 1 / 2]`): $\exp(x - x^2) < 1 + x$. The `0` endpoint is covered by
`exp_sub_sq_le_one_add` and `lem_bound_log_one_add_counterexample`. -/
theorem exp_sub_sq_lt_one_add {x : ℝ} (hx_ge : -1 / 2 ≤ x) (hx_lt : x < 0) :
    Real.exp (x - x ^ 2) < 1 + x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hg_deriv : ∀ {t : ℝ}, 1 + t ≠ 0 →
      HasDerivAt g ((1 + t)⁻¹ - (1 - 2 * t)) t := fun {t} hne ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t) using 1 <;> [rfl; ring]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      convert h1.log hne using 1; rw [one_div]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    exact hlog.sub ((hasDerivAt_id t).sub hsq)
  let D : Set ℝ := Set.Icc (-1 / 2) 0
  have hcont : ContinuousOn g D := fun t ht ↦
    (hg_deriv (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g D := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1 / 2) 0) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hpos1 : 0 < 1 + t := by linarith [ht.1]
    have hpos2 : 0 < 1 + 2 * t := by linarith [ht.1]
    rw [(hg_deriv hpos1.ne').deriv,
      show (1 + t)⁻¹ - (1 - 2 * t) = t * (1 + 2 * t) / (1 + t) by field_simp [hpos1.ne']; ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht.2 hpos2) hpos1
  have hlt : g 0 < g x := hanti ⟨hx_ge, hx_lt.le⟩ ⟨by norm_num, le_rfl⟩ hx_lt
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_gt : x - x ^ 2 < Real.log (1 + x) := by rw [hg0] at hlt; dsimp [g] at hlt; linarith
  exact (Real.exp_lt_exp.mpr hlog_gt).trans_eq (Real.exp_log (by linarith))

/-- Sharp non-strict form of `\label{lem:bound log(1+x)}` on `[-1 / 2, 0]`: for every real
`x` with `-1 / 2 ≤ x` and `x ≤ 0`, `Real.exp (x - x ^ 2) ≤ 1 + x`. -/
theorem exp_sub_sq_le_one_add {x : ℝ} (hx_ge : -1 / 2 ≤ x) (hx_le : x ≤ 0) :
    Real.exp (x - x ^ 2) ≤ 1 + x := by
  rcases eq_or_lt_of_le hx_le with rfl | hx_lt
  · simp
  · exact (exp_sub_sq_lt_one_add hx_ge hx_lt).le

/-- Counterexample at `x = 0` showing that the strict inequality claimed in
`\label{lem:bound log(1+x)}` fails on the closed interval `[0, 1 / 2]`. -/
theorem lem_bound_log_one_add_counterexample :
    ¬ (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp (-x - x ^ 2) < 1 - x) := by
  intro h
  have h0 := h 0 ⟨le_rfl, by norm_num⟩
  norm_num at h0

private lemma exp_neg_sub_div_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-x - x ^ 2 / (2 * (1 - x))) ≤ 1 - x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / (2 * (1 - x))
    have hφ_deriv : ∀ {t : ℝ}, 1 - t ≠ 0 →
        HasDerivAt φ (-(1 - t)⁻¹ + 1 + t / (1 - x)) t := fun {t} hne ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1 <;> [rfl; ring]
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
        convert h1.log hne using 1; rw [neg_div, one_div]
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; ring
      have hsq' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (1 - x))) (t / (1 - x)) t :=
        (hsq.div_const (2 * (1 - x))).congr_deriv (by field_simp [h1x_pos.ne'])
      exact (hlog.add (hasDerivAt_id t)).add hsq'
    let D : Set ℝ := Set.Icc 0 x
    have hcont : ContinuousOn φ D := fun t ht ↦
      (hφ_deriv (by linarith [ht.2])).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn φ D := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      rw [(hφ_deriv h1t_pos.ne').deriv, show -(1 - t)⁻¹ + 1 + t / (1 - x) =
        t * (x - t) / ((1 - t) * (1 - x)) by field_simp [h1t_pos.ne', h1x_pos.ne']; ring]
      exact div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (mul_pos h1t_pos h1x_pos)
    have h0x : φ 0 < φ x := hmono ⟨le_rfl, hx_pos.le⟩ ⟨hx_pos.le, le_rfl⟩ hx_pos
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hlog_ge : -x - x ^ 2 / (2 * (1 - x)) ≤ Real.log (1 - x) := by
      rw [hφ0] at h0x; dsimp [φ] at h0x; linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log h1x_pos)

private lemma degFactor_bounds {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 < b) {i : ℕ} (hi : i ∈ Finset.range m) :
    let f : ℝ := 1 + b / (m : ℝ)
    0 < b * (f ^ i - a) / ((m : ℝ) * f ^ m) ∧
      b * (f ^ i - a) / ((m : ℝ) * f ^ m) ≤ b / ((m : ℝ) + b) := by
  intro f
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hf1 : 1 ≤ f := le_add_of_nonneg_right (div_nonneg hb0.le hm_pos.le)
  have hf_pos : 0 < f := lt_of_lt_of_le zero_lt_one hf1
  have h1fi : 1 ≤ f ^ i := one_le_pow₀ hf1
  have hpos : 0 < b * (f ^ i - a) / ((m : ℝ) * f ^ m) :=
    div_pos (mul_pos hb0 (by linarith)) (by positivity)
  have hpow_le : f ^ i ≤ f ^ (m - 1) :=
    pow_le_pow_right₀ hf1 (by have := Finset.mem_range.mp hi; omega)
  have hfm_split : f ^ m = f * f ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hle : b * (f ^ i - a) / ((m : ℝ) * f ^ m) ≤ b / ((m : ℝ) + b) := by
    calc b * (f ^ i - a) / ((m : ℝ) * f ^ m)
        ≤ b * f ^ (m - 1) / ((m : ℝ) * f ^ m) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hb0.le) (by positivity)
      _ = b / ((m : ℝ) * f) := by
          rw [hfm_split]
          have hfp_ne : f ^ (m - 1) ≠ 0 := (pow_pos hf_pos _).ne'
          field_simp [hm_pos.ne', hf_pos.ne', hfp_ne]
      _ = b / ((m : ℝ) + b) := by congr 1; dsimp [f]; field_simp [hm_pos.ne']
  exact ⟨hpos, hle⟩

private lemma sum_degFactor_eq {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hb : 0 < b) :
    let f : ℝ := 1 + b / (m : ℝ)
    (∑ i ∈ Finset.range m, b * (f ^ i - a) / ((m : ℝ) * f ^ m)) =
      1 - (a * b + 1) / f ^ m := by
  intro f
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfm_pos : 0 < f ^ m := pow_pos (by dsimp [f]; positivity) m
  have hf_sub : f - 1 = b / (m : ℝ) := by dsimp [f]; ring
  have hf_ne : f ≠ 1 := fun h ↦ hb.ne' <|
    (div_eq_zero_iff.mp (by linarith [hf_sub] : b / (m : ℝ) = 0)).resolve_right hm_pos.ne'
  have hsum : (∑ i ∈ Finset.range m, (f ^ i - a)) = (f ^ m - 1) / (f - 1) - (m : ℝ) * a := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hf_ne, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hpull : (∑ i ∈ Finset.range m, b * (f ^ i - a) / ((m : ℝ) * f ^ m)) =
      (b / ((m : ℝ) * f ^ m)) * ∑ i ∈ Finset.range m, (f ^ i - a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, hsum, hf_sub]
  field_simp [hm_pos.ne', hb.ne', hfm_pos.ne']
  ring

end LogBounds

/-! ### 3. Uniform Exponential Zero-Free Disk -/

section UniformExponentialDisk

/-- **Uniform exponential zero-free disk for `SimpleGraph.forestPolynomial`**: if `2 ≤ Δ`,
`a ∈ (0, 1)`, and `b ∈ (0, 1)` satisfy $\exp(1 - (a b + 1) \exp(-b)) \le 1 / (1 - a)$, then
`Polynomial.aeval z G.forestPolynomial ≠ 0` for every finite graph `G` with `G.maxDegree ≤ Δ` and
every complex `z` with `‖z‖ ≤ b * (1 - a) / (Real.exp b * Δ)`. -/
theorem forestPolynomial_aeval_ne_zero_of_exp_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hexp : Real.exp (1 - (a * b + 1) * Real.exp (-b)) ≤ 1 / (1 - a))
    {z : ℂ} (hz : ‖z‖ ≤ b * (1 - a) / (Real.exp b * (Δ : ℝ)))
    (hmax : G.maxDegree ≤ Δ) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by linarith
  let m : ℕ := Δ - 1
  have hm_cast : (m : ℝ) = (Δ - 1 : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let aΔ : ℝ := a + (1 - a) / (Δ : ℝ)
  have haΔ_gt : a < aΔ := by dsimp [aΔ]; linarith [div_pos (sub_pos.mpr ha1) hΔ_pos]
  have haΔ_pos : 0 < aΔ := ha0.trans haΔ_gt
  have h1_sub_aΔ : 1 - aΔ = (1 - a) * ((Δ - 1 : ℝ) / (Δ : ℝ)) := by
    dsimp [aΔ]; field_simp [hΔ_pos.ne']; ring
  have haΔ_lt_one : aΔ < 1 := by
    have hpos : 0 < 1 - aΔ := by rw [h1_sub_aΔ]; positivity
    linarith
  let f : ℝ := 1 + b / (Δ - 1 : ℝ)
  have hf_pos : 0 < f := by dsimp [f]; positivity
  have hpow_le_exp : f ^ m ≤ Real.exp b := by
    calc f ^ m
        ≤ (Real.exp (b / (Δ - 1 : ℝ))) ^ m := pow_le_pow_left₀ hf_pos.le
            (by dsimp [f]; linarith [Real.add_one_le_exp (b / (Δ - 1 : ℝ))]) m
      _ = Real.exp ((m : ℝ) * (b / (Δ - 1 : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp b := by rw [hm_cast]; congr 1; field_simp [hm_pos.ne']
  have hz_disk : ‖z‖ ≤ b * (1 - aΔ) / ((Δ - 1 : ℝ) * f ^ (Δ - 1)) := by
    have heq : b * (1 - a) / (Real.exp b * (Δ : ℝ)) =
        b * (1 - aΔ) / ((Δ - 1 : ℝ) * Real.exp b) := by
      rw [h1_sub_aΔ]; field_simp [hΔ_pos.ne', hm_pos.ne', (Real.exp_pos b).ne']
    exact hz.trans <| heq.trans_le <| div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpow_le_exp hm_pos.le)
  let α : ℕ → ℝ := fun i ↦ b * (f ^ i - aΔ) / ((Δ - 1 : ℝ) * f ^ m)
  have hα_props : ∀ i ∈ Finset.range m, 0 < α i ∧ α i ≤ 1 / (Δ : ℝ) := fun i hi ↦ by
    have hbnd := degFactor_bounds (m := m) (by omega) haΔ_pos.le haΔ_lt_one hb0 hi
    rw [hm_cast] at hbnd
    refine ⟨hbnd.1, hbnd.2.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) hΔ_pos]; nlinarith
  have hprod_ge : 1 - aΔ ≤ ∏ i ∈ Finset.range m, (1 - α i) := by
    have hfactor : ∀ i ∈ Finset.range m, Real.exp (-α i - α i ^ 2) ≤ 1 - α i := fun i hi ↦ by
      obtain ⟨hpos, hleΔ⟩ := hα_props i hi
      have hle_half : 1 / (Δ : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hΔ_real
      have hstrict := exp_sub_sq_lt_one_add (x := -α i) (by linarith) (neg_lt_zero.mpr hpos)
      rw [neg_sq, ← sub_eq_add_neg] at hstrict; exact hstrict.le
    have hprod_exp : Real.exp (∑ i ∈ Finset.range m, (-α i - α i ^ 2)) ≤
        ∏ i ∈ Finset.range m, (1 - α i) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfactor
    have hsq_le : (∑ i ∈ Finset.range m, α i ^ 2) ≤
        (1 / (Δ : ℝ)) * ∑ i ∈ Finset.range m, α i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hα_props i hi).2 (hα_props i hi).1.le
    have hsum_α : (∑ i ∈ Finset.range m, α i) = 1 - (aΔ * b + 1) / f ^ m := by
      simpa [α, f, hm_cast] using sum_degFactor_eq (m := m) (by omega) (a := aΔ) hb0
    have hsum_neg : -(1 + 1 / (Δ : ℝ)) * (∑ i ∈ Finset.range m, α i) ≤
        ∑ i ∈ Finset.range m, (-α i - α i ^ 2) := by
      have hsplit : (∑ i ∈ Finset.range m, (-α i - α i ^ 2)) =
          -(∑ i ∈ Finset.range m, α i) - ∑ i ∈ Finset.range m, α i ^ 2 := by
        simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith
    have hexp_arg_ge : -1 + (a * b + 1) * Real.exp (-b) - 1 / (Δ : ℝ) ≤
        -(1 + 1 / (Δ : ℝ)) * (∑ i ∈ Finset.range m, α i) := by
      rw [hsum_α]
      have hpos_extra : 0 ≤ (aΔ * b + 1) / ((Δ : ℝ) * f ^ m) := by positivity
      have hexpand : -(1 + 1 / (Δ : ℝ)) * (1 - (aΔ * b + 1) / f ^ m) =
          -1 + (aΔ * b + 1) / f ^ m - 1 / (Δ : ℝ) + (aΔ * b + 1) / ((Δ : ℝ) * f ^ m) := by
        field_simp [hΔ_pos.ne', (pow_pos hf_pos m).ne']; ring
      have hab_lt : (a * b + 1) / f ^ m ≤ (aΔ * b + 1) / f ^ m :=
        div_le_div_of_nonneg_right (by nlinarith) (pow_pos hf_pos m).le
      have hexp_le_fm : (a * b + 1) * Real.exp (-b) ≤ (a * b + 1) / f ^ m := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hf_pos m) hpow_le_exp
      linarith
    have hexp_inv_ge : 1 - a ≤ Real.exp (-(1 - (a * b + 1) * Real.exp (-b))) := by
      rw [Real.exp_neg, le_inv_comm₀ (sub_pos.mpr ha1) (Real.exp_pos _)]
      simpa [one_div] using hexp
    have hexp_Δ_ge : (Δ - 1 : ℝ) / (Δ : ℝ) ≤ Real.exp (-1 / (Δ : ℝ)) := by
      have h1 := Real.add_one_le_exp (-1 / (Δ : ℝ))
      have heq : -1 / (Δ : ℝ) + 1 = (Δ - 1 : ℝ) / (Δ : ℝ) := by field_simp [hΔ_pos.ne']; ring
      linarith
    calc 1 - aΔ
        = (1 - a) * ((Δ - 1 : ℝ) / (Δ : ℝ)) := h1_sub_aΔ
      _ ≤ Real.exp (-(1 - (a * b + 1) * Real.exp (-b))) * Real.exp (-1 / (Δ : ℝ)) :=
          mul_le_mul hexp_inv_ge hexp_Δ_ge (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-1 + (a * b + 1) * Real.exp (-b) - 1 / (Δ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (∑ i ∈ Finset.range m, (-α i - α i ^ 2)) :=
          Real.exp_le_exp.mpr (hexp_arg_ge.trans hsum_neg)
      _ ≤ ∏ i ∈ Finset.range m, (1 - α i) := hprod_exp
  exact forestPolynomial_aeval_ne_zero_of_prod_le G (by omega) haΔ_pos haΔ_lt_one hb0.le
    hprod_ge hz_disk hmax

/-- Specialization of `forestPolynomial_aeval_ne_zero_of_exp_le` under the explicit hypothesis
`a < 1 - 1 / Δ`. -/
theorem forestPolynomial_aeval_ne_zero_of_exp_le_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (haΔ : a < 1 - 1 / (Δ : ℝ)) (hb0 : 0 < b) (hb1 : b < 1)
    (hexp : Real.exp (1 - (a * b + 1) * Real.exp (-b)) ≤ 1 / (1 - a))
    {z : ℂ} (hz : ‖z‖ ≤ b * (1 - a) / (Real.exp b * (Δ : ℝ)))
    (hmax : G.maxDegree ≤ Δ) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  exact forestPolynomial_aeval_ne_zero_of_exp_le G hΔ ha0
    (haΔ.trans (sub_lt_self 1 (div_pos one_pos hΔ_pos))) hb0 hb1 hexp hz hmax

end UniformExponentialDisk

/-! ### 4. Uniform $4.25 \Delta(G)$ Bound and Extremal Properties of $K_\Delta$ -/

section MainTheoremAndConstant

private lemma real_exp_le_of_bound8 {x U : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hU : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 * 9 / 322560 ≤ U) :
    Real.exp x ≤ U := by
  refine (Real.exp_bound' hx0 hx1 (n := 8) (by decide)).trans (le_trans ?_ hU)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

private lemma exp_cert_main_params :
    let a : ℝ := 333 / 1000
    let b : ℝ := 739 / 1000
    Real.exp (1 - (a * b + 1) * Real.exp (-b)) ≤ 1 / (1 - a) ∧
      1 / (4.25 : ℝ) ≤ b * (1 - a) / Real.exp b := by
  intro a b
  have heb_pos : 0 < Real.exp b := Real.exp_pos b
  have heb_hi : Real.exp b ≤ 2093841 / 1000000 := by
    dsimp [b]; exact real_exp_le_of_bound8 (by norm_num) (by norm_num) (by norm_num)
  have heb_neg_lo : (1000000 / 2093841 : ℝ) ≤ Real.exp (-b) := by
    rw [Real.exp_neg]; simpa using inv_anti₀ heb_pos heb_hi
  have harg_hi : 1 - (a * b + 1) * Real.exp (-b) ≤ 404886 / 1000000 := by
    have hmul := mul_le_mul_of_nonneg_left heb_neg_lo (by dsimp [a, b]; norm_num : 0 ≤ a * b + 1)
    dsimp [a, b] at hmul ⊢; linarith
  refine ⟨(Real.exp_le_exp.mpr harg_hi).trans ?_, ?_⟩
  · dsimp [a]; exact real_exp_le_of_bound8 (by norm_num) (by norm_num) (by norm_num)
  · exact (by dsimp [a, b]; norm_num : 1 / (4.25 : ℝ) ≤ b * (1 - a) / (2093841 / 1000000 : ℝ)).trans
      (div_le_div_of_nonneg_left (by dsimp [a, b]; positivity) heb_pos heb_hi)

example : Polynomial.aeval (1 / 10 : ℂ) (completeGraph (Fin 3)).forestPolynomial ≠ 0 := by
  let G := completeGraph (Fin 3)
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hmax : G.maxDegree ≤ 2 := maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by
    have hnb : G.neighborSet v = ({v}ᶜ : Set (Fin 3)) := by ext w; simp [G]
    rw [← G.ncard_neighborSet, hnb, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  obtain ⟨hexp, hrad⟩ := exp_cert_main_params
  refine forestPolynomial_aeval_ne_zero_of_exp_le_lt G (Δ := 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp ?_ hmax
  have hnorm : ‖(1 / 10 : ℂ)‖ ≤ (1 / (4.25 : ℝ)) / (2 : ℝ) := by
    rw [norm_div, norm_one]; norm_num
  exact hnorm.trans ((div_le_div_of_nonneg_right hrad (by norm_num)).trans_eq (by ring))

/-- **Uniform chromatic-root bound for finite graphs**: if `z : ℂ` is a root of the chromatic
polynomial `G.chromaticPolynomial` of a finite simple graph `G`, then
`‖z‖ ≤ 4.25 * G.maxDegree`. -/
theorem norm_le_of_aeval_chromaticPolynomial_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : ℂ}
    (hz : Polynomial.aeval z G.chromaticPolynomial = 0) :
    ‖z‖ ≤ (4.25 : ℝ) * (G.maxDegree : ℝ) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [norm_zero]; positivity
  · have hf0 : Polynomial.aeval (-1 / z) G.forestPolynomial = 0 :=
      (G.aeval_chromaticPolynomial_eq_zero_iff hz0).mp hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hdeg0 : G.maxDegree = 0
    · have hbot : G = ⊥ := by
        ext u v; refine ⟨fun hadj ↦ ?_, False.elim⟩
        have hle := hdeg0 ▸ G.degree_le_maxDegree u
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        omega
      rw [hbot, forestPolynomial_bot, map_one] at hf0; exact False.elim (one_ne_zero hf0)
    · by_cases hdeg2 : G.maxDegree ≤ 2
      · have hnot_lt : ¬ ‖(-1 / z : ℂ)‖ < 1 / 2 := fun hlt ↦
          forestPolynomial_aeval_ne_zero_of_maxDegree_le_two G hdeg2 hlt hf0
        push Not at hnot_lt
        rw [norm_div, norm_neg, norm_one, le_div_iff₀ hz_pos] at hnot_lt
        have h1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.maxDegree)
        linarith
      · have hΔ3 : 3 ≤ G.maxDegree := by omega
        obtain ⟨hexp, hrad⟩ := exp_cert_main_params
        by_contra hgt; push Not at hgt
        have hΔ_real : (3 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ3
        have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by linarith
        have haΔ : (333 / 1000 : ℝ) < 1 - 1 / (G.maxDegree : ℝ) := by
          linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) hΔ_real]
        have hnorm_w : ‖(-1 / z : ℂ)‖ ≤
            (739 / 1000 : ℝ) * (1 - 333 / 1000) /
              (Real.exp (739 / 1000) * (G.maxDegree : ℝ)) := by
          rw [norm_div, norm_neg, norm_one]
          have h1 : 1 / ‖z‖ ≤ (1 / (4.25 : ℝ)) / (G.maxDegree : ℝ) :=
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hgt.le).trans_eq (by ring)
          exact h1.trans ((div_le_div_of_nonneg_right hrad hΔ_pos.le).trans_eq (by ring))
        exact forestPolynomial_aeval_ne_zero_of_exp_le_lt G (by omega : 2 ≤ G.maxDegree)
          (by norm_num) haΔ (by norm_num) (by norm_num) hexp hnorm_w le_rfl hf0

private lemma four_point_two_five_mem_rootConstantSet (Δ : ℕ) :
    (4.25 : ℝ) ∈ rootConstantSet Δ := by
  intro n G _ hmax z hz
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact (norm_le_of_aeval_chromaticPolynomial_eq_zero G hz).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax) (by norm_num))

private lemma nonempty_rootConstantSet (Δ : ℕ) : (rootConstantSet Δ).Nonempty :=
  ⟨4.25, four_point_two_five_mem_rootConstantSet Δ⟩

/-- For `1 ≤ Δ`, `maxDegreeRootConstant Δ` is the least real constant `K` such that every complex
chromatic root `z` of every finite graph of maximum degree at most `Δ` satisfies
`‖z‖ ≤ K * Δ`. -/
theorem isLeast_maxDegreeRootConstant {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    IsLeast {K : ℝ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      G.maxDegree ≤ Δ → ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 →
        ‖z‖ ≤ K * (Δ : ℝ)} (maxDegreeRootConstant Δ) := by
  change IsLeast (rootConstantSet Δ) (maxDegreeRootConstant Δ)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  refine ⟨fun n G hmax z hz ↦ ?_, fun K hK ↦ ?_⟩
  · rw [← div_le_iff₀ hΔ_pos, maxDegreeRootConstant_def]
    exact le_csInf (nonempty_rootConstantSet Δ) fun K hK ↦
      (div_le_iff₀ hΔ_pos).mpr (hK n G hmax z hz)
  · rw [maxDegreeRootConstant_def]
    exact csInf_le (bddBelow_rootConstantSet hΔ) hK

/-- Universe-polymorphic chromatic-root bound in terms of `maxDegreeRootConstant`: for `1 ≤ Δ`,
every finite graph `G` with `G.maxDegree ≤ Δ` and every root `z : ℂ` of `G.chromaticPolynomial`
satisfies `‖z‖ ≤ maxDegreeRootConstant Δ * Δ`. -/
theorem norm_le_maxDegreeRootConstant_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ) {z : ℂ}
    (hz : Polynomial.aeval z G.chromaticPolynomial = 0) :
    ‖z‖ ≤ maxDegreeRootConstant Δ * (Δ : ℝ) := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hdeg_eq : ∀ u : V, G'.degree (e u) = G.degree u := fun u ↦ by
    have himg : G'.neighborSet (e u) = e '' G.neighborSet u := by
      ext w; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩,
        fun ⟨x, hx, hxw⟩ ↦ hxw ▸ iso.map_adj_iff.mpr hx⟩
      change G.Adj (e.symm (e u)) (e.symm w) at hw; rwa [e.symm_apply_apply] at hw
    rw [← G'.ncard_neighborSet, ← G.ncard_neighborSet, himg,
      Set.ncard_image_of_injective _ e.injective]
  have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ Δ fun w ↦ by
    obtain ⟨u, rfl⟩ : ∃ u, e u = w := ⟨e.symm w, e.apply_symm_apply w⟩
    exact (hdeg_eq u).le.trans ((G.degree_le_maxDegree u).trans hmax)
  exact (isLeast_maxDegreeRootConstant hΔ).1 n G' hmax' z (iso.chromaticPolynomial_eq ▸ hz)

/-- Optimality characterization of `maxDegreeRootConstant`: for `1 ≤ Δ`, `maxDegreeRootConstant Δ`
is at most `K` if and only if every complex chromatic root of every finite graph of maximum degree
at most `Δ` has norm at most `K * Δ`. -/
theorem maxDegreeRootConstant_le_iff {Δ : ℕ} (hΔ : 1 ≤ Δ) {K : ℝ} :
    maxDegreeRootConstant Δ ≤ K ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.maxDegree ≤ Δ → ∀ z : ℂ, Polynomial.aeval z G.chromaticPolynomial = 0 →
          ‖z‖ ≤ K * (Δ : ℝ) := by
  refine ⟨fun hle n G hmax z hz ↦ ?_, fun hK ↦ (isLeast_maxDegreeRootConstant hΔ).2 hK⟩
  exact ((isLeast_maxDegreeRootConstant hΔ).1 n G hmax z hz).trans
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg Δ))

/-- Lower bound `1 ≤ maxDegreeRootConstant Δ` for `1 ≤ Δ`, witnessed by the root `z = Δ` of the
complete graph `completeGraph (Fin (Δ + 1))`. -/
theorem one_le_maxDegreeRootConstant {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    1 ≤ maxDegreeRootConstant Δ := by
  rw [maxDegreeRootConstant_def]
  exact le_csInf (nonempty_rootConstantSet Δ) (one_mem_lowerBounds_rootConstantSet hΔ)

/-- Uniform upper bound `maxDegreeRootConstant Δ ≤ 4.25` for `3 ≤ Δ`. -/
theorem maxDegreeRootConstant_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    maxDegreeRootConstant Δ ≤ 4.25 :=
  (maxDegreeRootConstant_le_iff (by omega)).mpr (four_point_two_five_mem_rootConstantSet Δ)

end MainTheoremAndConstant

/-! ### 5. Certified Small-Degree Upper Bounds on $K_\Delta$ -/

section SmallDegreeTable

private lemma maxDegreeRootConstant_le_of_prod_le {Δ : ℕ} (hΔ : 2 ≤ Δ) {K a b : ℝ}
    (hK : 0 < K) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hprod : 1 - a ≤ ∏ i ∈ Finset.range (Δ - 1),
      (1 - b * ((1 + b / (Δ - 1 : ℝ)) ^ i - a) /
        ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))))
    (hrad : 1 / (K * (Δ : ℝ)) ≤
      b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))) :
    maxDegreeRootConstant Δ ≤ K := by
  rw [maxDegreeRootConstant_le_iff (by omega)]
  intro n G _ hmax z hz
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_contra hgt; push Not at hgt
  have hKD_pos : 0 < K * (Δ : ℝ) := mul_pos hK (by exact_mod_cast (by omega : 0 < Δ))
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hKD_pos.trans hgt)
  have hf0 : Polynomial.aeval (-1 / z) G.forestPolynomial = 0 :=
    (G.aeval_chromaticPolynomial_eq_zero_iff hz_ne).mp hz
  have hw_norm : ‖(-1 / z : ℂ)‖ ≤
      b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) := by
    rw [norm_div, norm_neg, norm_one]
    exact (div_le_div_of_nonneg_left zero_le_one hKD_pos hgt.le).trans hrad
  exact forestPolynomial_aeval_ne_zero_of_prod_le G hΔ ha0 ha1 hb.le hprod hw_norm hmax hf0

/-- Certified upper bound $K_3 \le 2.321$ (`a = 0.388`, `b = 1.207`). -/
theorem maxDegreeRootConstant_three_le : maxDegreeRootConstant 3 ≤ 2321 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 388 / 1000) (b := 1207 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]; norm_num

/-- Certified upper bound $K_4 \le 2.816$ (`a = 0.367`, `b = 0.990`). -/
theorem maxDegreeRootConstant_four_le : maxDegreeRootConstant 4 ≤ 2816 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 367 / 1000) (b := 990 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]; norm_num

/-- Certified upper bound $K_5 \le 3.107$ (`a = 0.358`, `b = 0.913`). -/
theorem maxDegreeRootConstant_five_le : maxDegreeRootConstant 5 ≤ 3107 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 358 / 1000) (b := 913 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]; norm_num

/-- Certified upper bound $K_6 \le 3.298$ (`a = 0.353`, `b = 0.874`). -/
theorem maxDegreeRootConstant_six_le : maxDegreeRootConstant 6 ≤ 3298 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 353 / 1000) (b := 874 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]; norm_num

private lemma prod_ge_of_geom_quad_cert {m : ℕ} (hm : 2 ≤ m) {a b q : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 < b) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hquad :
      let f : ℝ := 1 + b / (m : ℝ)
      let fm : ℝ := f ^ m
      let s1 : ℝ := 1 - (a * b + 1) / fm
      let s2 : ℝ := (b / ((m : ℝ) * fm)) ^ 2 *
        ((fm ^ 2 - 1) / (f ^ 2 - 1) - 2 * a * (fm - 1) / (f - 1) + (m : ℝ) * a ^ 2)
      s1 + s2 / (2 * (1 - b / ((m : ℝ) + b))) ≤ q)
    (hexp : (1 - a) * (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 +
      q ^ 6 / 720 + q ^ 7 / 5040 + q ^ 8 * 9 / 322560) ≤ 1) :
    1 - a ≤ ∏ i ∈ Finset.range m,
      (1 - b * ((1 + b / (m : ℝ)) ^ i - a) / ((m : ℝ) * (1 + b / (m : ℝ)) ^ m)) := by
  let f : ℝ := 1 + b / (m : ℝ)
  let fm : ℝ := f ^ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hf_gt : 1 < f := by dsimp [f]; linarith [div_pos hb0 hm_pos]
  have hf_ne : f ≠ 1 := hf_gt.ne'
  have hf2_ne : f ^ 2 ≠ 1 := by nlinarith
  let α : ℕ → ℝ := fun i ↦ b * (f ^ i - a) / ((m : ℝ) * fm)
  have hcap_lt : b / ((m : ℝ) + b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsum1 : (∑ i ∈ Finset.range m, α i) = 1 - (a * b + 1) / fm :=
    sum_degFactor_eq (by omega) hb0
  have hsum2 : (∑ i ∈ Finset.range m, α i ^ 2) = (b / ((m : ℝ) * fm)) ^ 2 *
      ((fm ^ 2 - 1) / (f ^ 2 - 1) - 2 * a * (fm - 1) / (f - 1) + (m : ℝ) * a ^ 2) := by
    have hpull : (∑ i ∈ Finset.range m, α i ^ 2) =
        (b / ((m : ℝ) * fm)) ^ 2 * ∑ i ∈ Finset.range m, (f ^ i - a) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [α]; ring
    have hexp_sq : (∑ i ∈ Finset.range m, (f ^ i - a) ^ 2) =
        (∑ i ∈ Finset.range m, (f ^ 2) ^ i) - 2 * a * (∑ i ∈ Finset.range m, f ^ i) +
          (m : ℝ) * a ^ 2 := by
      have hcongr : (∑ i ∈ Finset.range m, (f ^ i - a) ^ 2) =
          ∑ i ∈ Finset.range m, ((f ^ 2) ^ i - 2 * a * f ^ i + a ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [pow_right_comm]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpull, hexp_sq, geom_sum_eq hf2_ne, geom_sum_eq hf_ne]; dsimp [fm]
    rw [pow_right_comm f 2 m]; ring
  have hprod_ge_exp : Real.exp (-q) ≤ ∏ i ∈ Finset.range m, (1 - α i) := by
    have hstep : ∀ i ∈ Finset.range m,
        Real.exp (-α i - α i ^ 2 / (2 * (1 - b / ((m : ℝ) + b)))) ≤ 1 - α i := fun i hi ↦ by
      obtain ⟨h0, hcap⟩ := degFactor_bounds (by omega) ha0 ha1 hb0 hi
      have hdiv_le : α i ^ 2 / (2 * (1 - α i)) ≤
          α i ^ 2 / (2 * (1 - b / ((m : ℝ) + b))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [sub_pos.mpr hcap_lt])
      exact (Real.exp_le_exp.mpr (by linarith)).trans
        (exp_neg_sub_div_le_one_sub h0.le (hcap.trans_lt hcap_lt))
    have hsum_le : -q ≤ ∑ i ∈ Finset.range m,
        (-α i - α i ^ 2 / (2 * (1 - b / ((m : ℝ) + b)))) := by
      have hsplit : (∑ i ∈ Finset.range m, (-α i - α i ^ 2 / (2 * (1 - b / ((m : ℝ) + b))))) =
          -((∑ i ∈ Finset.range m, α i) +
            (∑ i ∈ Finset.range m, α i ^ 2) / (2 * (1 - b / ((m : ℝ) + b)))) := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          div_eq_mul_inv, ← Finset.sum_mul]; ring
      rw [hsplit, hsum1, hsum2]; dsimp only at hquad; linarith
    exact (Real.exp_le_exp.mpr hsum_le).trans <| (Real.exp_sum _ _).trans_le <|
      Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hstep
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hexp_q : Real.exp q ≤ 1 / (1 - a) :=
    real_exp_le_of_bound8 hq0 hq1 (by rw [le_div_iff₀ h1a_pos]; linarith)
  have h1a_le : 1 - a ≤ Real.exp (-q) := by
    rw [Real.exp_neg, le_inv_comm₀ h1a_pos (Real.exp_pos q)]; simpa [one_div] using hexp_q
  exact h1a_le.trans hprod_ge_exp

/-- Certified upper bound $K_{20} \le 3.965$ (`a = 0.340`, `b = 0.779`). -/
theorem maxDegreeRootConstant_twenty_le : maxDegreeRootConstant 20 ≤ 3965 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 340 / 1000) (b := 779 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  have h := prod_ge_of_geom_quad_cert (m := 19) (by decide) (a := 340 / 1000) (b := 779 / 1000)
    (q := 4155 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [show ((20 : ℕ) : ℝ) - 1 = ((19 : ℕ) : ℝ) by norm_num]

/-- Certified upper bound $K_{100} \le 4.192$ (`a = 0.334`, `b = 0.745`). -/
theorem maxDegreeRootConstant_hundred_le : maxDegreeRootConstant 100 ≤ 4192 / 1000 := by
  refine maxDegreeRootConstant_le_of_prod_le (by decide) (a := 334 / 1000) (b := 745 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  have h := prod_ge_of_geom_quad_cert (m := 99) (by decide) (a := 334 / 1000) (b := 745 / 1000)
    (q := 4064 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [show ((100 : ℕ) : ℝ) - 1 = ((99 : ℕ) : ℝ) by norm_num]

end SmallDegreeTable

end Papers.arxiv_2505_04366
