module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10788.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Auxiliary Monotonicity Inequality and Lebesgue Differentiation Bounds on `(0, 1)`

This module formalizes two analytic ingredients used in Section 2 of Nikolidakis and Tolias
(`arXiv:2507.10788`):
1. Monotonicity and the sharp lower bound (`\eqref{ineqh}`) for the auxiliary function
   $h_y(t) = p y t^{p - 1} - (p - 1) t^p$ on $[y, c y]$, together with nonnegativity of its
   truncation at $N > 0$ for $p \in [1, \frac{c}{c - 1})$.
2. Lebesgue differentiation lower bound $\varphi(x) \le \mathcal{M}\varphi(x)$ and two-sided
   almost-everywhere bounds $\varphi(x) \le \mathcal{M}\varphi(x) \le c\,\varphi(x)$ and
   $\int_0^1 \varphi \le \mathcal{M}\varphi(x)$ on $(0, 1)$ for $\varphi \in A_1((0, 1), c)$.

## Main declarations

* `Papers.arxiv_2507_10788.auxWeightPoly`: the auxiliary function
  $h_y(t) = p y t^{p - 1} - (p - 1) t^p$.
* `Papers.arxiv_2507_10788.strictAntiOn_auxWeightPoly`,
  `Papers.arxiv_2507_10788.auxWeightPoly_ge_of_mem_Icc`,
  `Papers.arxiv_2507_10788.auxWeightPoly_min_nonneg`: strict antitonicity, lower bound
  `\eqref{ineqh}`, and truncation nonnegativity for `auxWeightPoly`.
* `Papers.arxiv_2507_10788.ae_ofReal_le_unitMaximalFunction`,
  `Papers.arxiv_2507_10788.ae_unitMaximalFunction_bounds`: Lebesgue differentiation and
  almost-everywhere maximal-function bounds on $(0, 1)$.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788`): Section 2, `\label{ineqh}`
  and `\label{eq:2p7}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

public section

/-! ### 1. Auxiliary Function $h_y(t) = p y t^{p - 1} - (p - 1) t^p$ (`\eqref{ineqh}`) -/

section AuxiliaryCalculus

/-- The auxiliary function $h_y(t) = p y t^{p - 1} - (p - 1) t^p$ used to bound
$p \varphi(x)(\mathcal{M}\varphi(x))^{p-1} - (p-1)(\mathcal{M}\varphi(x))^p$ from below. -/
@[expose] noncomputable def auxWeightPoly (y p t : ℝ) : ℝ :=
  p * y * t ^ (p - 1) - (p - 1) * t ^ p

/-- Definitional unfolding of `auxWeightPoly`. -/
theorem auxWeightPoly_def (y p t : ℝ) :
    auxWeightPoly y p t = p * y * t ^ (p - 1) - (p - 1) * t ^ p := rfl

private lemma hasDerivAt_auxWeightPoly {y p t : ℝ} (ht : 0 < t) :
    HasDerivAt (auxWeightPoly y p) (p * (p - 1) * t ^ (p - 2) * (y - t)) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ ((p - 1) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_sub := (hd1.const_mul (p * y)).sub (hd2.const_mul (p - 1))
  have hident : p * y * ((p - 1) * t ^ ((p - 1) - 1)) - (p - 1) * (p * t ^ (p - 1)) =
      p * (p - 1) * t ^ (p - 2) * (y - t) := by
    have hexp1 : (p - 1) - 1 = p - 2 := by ring
    have hexp2 : p - 1 = (p - 2) + 1 := by ring
    rw [hexp1, hexp2, Real.rpow_add ht, Real.rpow_one]
    ring
  rw [← hident]
  exact hd_sub

/-- For $y > 0$ and $p > 1$, $t \mapsto h_y(t)$ is strictly decreasing on $[y, +\infty)$. -/
theorem strictAntiOn_auxWeightPoly {y p : ℝ} (hy : 0 < y) (hp : 1 < p) :
    StrictAntiOn (auxWeightPoly y p) (Ici y) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici y) ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hy ht
    exact (hasDerivAt_auxWeightPoly ht_pos).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hy.trans ht
    rw [(hasDerivAt_auxWeightPoly ht_pos).deriv]
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have htpow : 0 < t ^ (p - 2) := Real.rpow_pos_of_pos ht_pos _
    have hyt : y - t < 0 := sub_neg.mpr ht
    nlinarith [mul_pos (mul_pos hp0 hp1) htpow]

/-- Evaluation of $h_y(c y) = y^p c^{p - 1}(c + p - c p)$ for $y > 0$ and $c > 0$. -/
theorem auxWeightPoly_mul_eq {y p c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    auxWeightPoly y p (c * y) = y ^ p * c ^ (p - 1) * (c + p - c * p) := by
  rw [auxWeightPoly_def, Real.mul_rpow hc.le hy.le, Real.mul_rpow hc.le hy.le]
  have hy_pow : y * y ^ (p - 1) = y ^ p := by
    have h := Real.rpow_add hy 1 (p - 1)
    rw [Real.rpow_one, add_sub_cancel] at h
    exact h.symm
  have hc_pow : c ^ p = c ^ (p - 1) * c := by
    have h := Real.rpow_add hc (p - 1) 1
    rwa [sub_add_cancel, Real.rpow_one] at h
  calc p * y * (c ^ (p - 1) * y ^ (p - 1)) - (p - 1) * (c ^ p * y ^ p)
      = p * (y * y ^ (p - 1)) * c ^ (p - 1) - (p - 1) * c ^ p * y ^ p := by ring
    _ = p * y ^ p * c ^ (p - 1) - (p - 1) * (c ^ (p - 1) * c) * y ^ p := by
        rw [hy_pow, hc_pow]
    _ = y ^ p * c ^ (p - 1) * (c + p - c * p) := by ring

/-- Pointwise lower bound (`\eqref{ineqh}`): for $y > 0$, $p \ge 1$, $c > 1$, and $y \le t \le c y$,
$$p y t^{p - 1} - (p - 1) t^p \ge y^p c^{p - 1}(c + p - c p).$$ -/
theorem auxWeightPoly_ge_of_mem_Icc {y p c t : ℝ} (hy : 0 < y) (hp : 1 ≤ p) (hc : 1 < c)
    (ht : t ∈ Icc y (c * y)) :
    y ^ p * c ^ (p - 1) * (c + p - c * p) ≤ auxWeightPoly y p t := by
  have hc_pos : 0 < c := by linarith
  rcases hp.eq_or_lt with rfl | hp_gt
  · simp [auxWeightPoly_def]
  · rw [← auxWeightPoly_mul_eq hy hc_pos]
    have hcy : y ≤ c * y := by nlinarith
    exact (strictAntiOn_auxWeightPoly hy hp_gt).antitoneOn ht.1 hcy ht.2

/-- Nonnegativity of the truncated auxiliary integrand $p y \min(M, N)^{p - 1} - (p - 1)
\min(M, N)^p$ whenever $0 < y \le M \le c y$, $1 \le p < \frac{c}{c - 1}$, and $N > 0$. -/
theorem auxWeightPoly_min_nonneg {y M N p c : ℝ} (hy : 0 < y) (hyM : y ≤ M)
    (hMc : M ≤ c * y) (hN : 0 < N) (hp : 1 ≤ p) (hc : 1 < c) (hpc : p < c / (c - 1)) :
    0 ≤ auxWeightPoly y p (min M N) := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have hden_pos : 0 < c + p - c * p := by
    have h1 : p * (c - 1) < c := (lt_div_iff₀ hc1_pos).mp hpc
    linarith
  by_cases hMN : M ≤ N
  · rw [min_eq_left hMN]
    have hlow := auxWeightPoly_ge_of_mem_Icc hy hp hc ⟨hyM, hMc⟩
    have hpos : 0 < y ^ p * c ^ (p - 1) * (c + p - c * p) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hc_pos _)) hden_pos
    exact hpos.le.trans hlow
  · push Not at hMN
    rw [min_eq_right hMN.le, auxWeightPoly_def]
    have hp_pos : 0 < p := by linarith
    have hy_ge : N / c ≤ y := by
      rw [div_le_iff₀ hc_pos]
      nlinarith
    have hN_pow : N ^ p = N * N ^ (p - 1) := by
      have h := Real.rpow_add hN 1 (p - 1)
      rwa [Real.rpow_one, add_sub_cancel] at h
    have hstep1 : p * (N / c) * N ^ (p - 1) ≤ p * y * N ^ (p - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN.le _)
      exact mul_le_mul_of_nonneg_left hy_ge hp_pos.le
    have hstep2 : 0 ≤ p * (N / c) * N ^ (p - 1) - (p - 1) * N ^ p := by
      rw [hN_pow]
      have hfactor : p * (N / c) * N ^ (p - 1) - (p - 1) * (N * N ^ (p - 1)) =
          ((c + p - c * p) / c) * N * N ^ (p - 1) := by
        field_simp
        ring
      rw [hfactor]
      exact mul_nonneg (mul_nonneg (div_nonneg hden_pos.le hc_pos.le) hN.le)
        (Real.rpow_nonneg hN.le _)
    linarith

end AuxiliaryCalculus

/-! ### 2. Lebesgue Differentiation and Pointwise Maximal Bounds on `(0, 1)` -/

section LebesgueDifferentiation

/-- Lebesgue differentiation lower bound on $(0, 1)$: for every nonnegative integrable function
$\varphi$ on $(0, 1)$, $\varphi(x) \le \mathcal{M}\varphi(x)$ for almost every $x \in (0, 1)$. -/
theorem ae_ofReal_le_unitMaximalFunction {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1)) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ENNReal.ofReal (φ x) ≤ unitMaximalFunction φ x := by
  have hint_uIoc : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hφ_int
  have hderiv := hint_uIoc.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hderiv] with x hx_deriv hx_mem
  have hx_icc : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hx_mem
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, φ u) (φ x) x :=
    hx_deriv hx_icc 0 left_mem_uIcc
  let δ : ℝ := min x (1 - x)
  have hδ_pos : 0 < δ := lt_min hx_mem.1 (sub_pos.mpr hx_mem.2)
  have havg_tend : Tendsto (fun n : ℕ ↦
      (2 * (δ / (n + 2 : ℝ)))⁻¹ *
        ((∫ u in (0 : ℝ)..(x + δ / (n + 2 : ℝ)), φ u) -
          (∫ u in (0 : ℝ)..(x - δ / (n + 2 : ℝ)), φ u))) atTop (𝓝 (φ x)) := by
    have hr_tend : Tendsto (fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_ne : ∀ᶠ n : ℕ in atTop, δ / (n + 2 : ℝ) ≠ 0 :=
      Eventually.of_forall fun n ↦ (div_pos hδ_pos (by positivity)).ne'
    have hplus : Tendsto (fun n : ℕ ↦
        (δ / (n + 2 : ℝ))⁻¹ *
          ((∫ u in (0 : ℝ)..(x + δ / (n + 2 : ℝ)), φ u) -
            (∫ u in (0 : ℝ)..x, φ u))) atTop (𝓝 (φ x)) := by
      refine (hd.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend hr_ne)).congr
        fun n ↦ ?_
      simp [smul_eq_mul]
    have hminus : Tendsto (fun n : ℕ ↦
        (-(δ / (n + 2 : ℝ)))⁻¹ *
          ((∫ u in (0 : ℝ)..(x + -(δ / (n + 2 : ℝ))), φ u) -
            (∫ u in (0 : ℝ)..x, φ u))) atTop (𝓝 (φ x)) := by
      have hneg_tend : Tendsto (fun n : ℕ ↦ -(δ / (n + 2 : ℝ))) atTop (𝓝 0) := by
        simpa using hr_tend.neg
      have hneg_ne : ∀ᶠ n : ℕ in atTop, -(δ / (n + 2 : ℝ)) ≠ 0 :=
        Eventually.of_forall fun n ↦ neg_ne_zero.mpr (div_pos hδ_pos (by positivity)).ne'
      refine (hd.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg_tend hneg_ne)).congr
        fun n ↦ ?_
      simp [smul_eq_mul]
    have hcomb := (hplus.add hminus).const_mul (1 / 2 : ℝ)
    have hlim : (1 / 2 : ℝ) * (φ x + φ x) = φ x := by ring
    rw [hlim] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have hr_pos : 0 < δ / (n + 2 : ℝ) := div_pos hδ_pos (by positivity)
    have hsub_eq : x + -(δ / (n + 2 : ℝ)) = x - δ / (n + 2 : ℝ) := sub_eq_add_neg _ _
    rw [hsub_eq]
    field_simp [hr_pos.ne']
    ring
  have hbound : ∀ n : ℕ, ENNReal.ofReal
      ((2 * (δ / (n + 2 : ℝ)))⁻¹ *
        ((∫ u in (0 : ℝ)..(x + δ / (n + 2 : ℝ)), φ u) -
          (∫ u in (0 : ℝ)..(x - δ / (n + 2 : ℝ)), φ u))) ≤
      unitMaximalFunction φ x := by
    intro n
    let r : ℝ := δ / (n + 2 : ℝ)
    have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
    have hr_lt : r < δ := div_lt_self hδ_pos (by linarith)
    have ha0 : 0 ≤ x - r := by
      have : r ≤ x := hr_lt.le.trans (min_le_left _ _)
      linarith
    have hb1 : x + r ≤ 1 := by
      have : r ≤ 1 - x := hr_lt.le.trans (min_le_right _ _)
      linarith
    have hab : x - r < x + r := by linarith
    have hsub_Ioo : Ioo (x - r) (x + r) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha0 hb1
    have hx_sub : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have hint_eq : (∫ u in (0 : ℝ)..(x + r), φ u) - (∫ u in (0 : ℝ)..(x - r), φ u) =
        ∫ u in Ioo (x - r) (x + r), φ u := by
      have hsub1 : uIcc (0 : ℝ) (x - r) ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl (by linarith)
      have hsub2 : uIcc (x - r) (x + r) ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc ha0 hb1
      have hi1 : IntervalIntegrable φ volume 0 (x - r) := hint_uIoc.mono_set hsub1
      have hi2 : IntervalIntegrable φ volume (x - r) (x + r) := hint_uIoc.mono_set hsub2
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hadj
      linarith
    have hvol : volume.real (Ioo (x - r) (x + r)) = 2 * r := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    have havg_eq : (2 * r)⁻¹ *
        ((∫ u in (0 : ℝ)..(x + r), φ u) - (∫ u in (0 : ℝ)..(x - r), φ u)) =
        ⨍ u in Ioo (x - r) (x + r), φ u := by
      rw [hint_eq, setAverage_eq, smul_eq_mul, hvol]
    have hae_enorm : ∀ᵐ u ∂volume.restrict (Ioo (x - r) (x + r)),
        ‖φ u‖ₑ = ENNReal.ofReal (φ u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg u (hsub_Ioo hu))]
    have hlint : (∫⁻ u in Ioo (x - r) (x + r), ‖φ u‖ₑ) =
        ENNReal.ofReal (∫ u in Ioo (x - r) (x + r), φ u) := by
      rw [lintegral_congr_ae hae_enorm,
        ofReal_integral_eq_lintegral_ofReal (hφ_int.mono_set hsub_Ioo)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hφ_nonneg u (hsub_Ioo hu)
    have hsetl : ENNReal.ofReal (⨍ u in Ioo (x - r) (x + r), φ u) =
        ⨍⁻ u in Ioo (x - r) (x + r), ‖φ u‖ₑ := by
      rw [laverage_eq, setAverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo, hvol,
        smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
        ENNReal.ofReal_inv_of_pos (by linarith), hlint, div_eq_mul_inv, mul_comm]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r]
    rw [havg_eq, hsetl]
    exact setLAverage_Ioo_le_intervalMaximalFunction hab hsub_Ioo hx_sub
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp havg_tend) hbound

private lemma uncenteredMaximalFunction_ofReal_eq_unitMaximalFunction {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo (0 : ℝ) 1))
        (fun y ↦ ENNReal.ofReal (φ y)) x = unitMaximalFunction φ x := by
  rw [show unitMaximalFunction φ x =
    TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo (0 : ℝ) 1)) φ x from
      intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hx]
  simp only [TauCeti.uncenteredMaximalFunction_def]
  refine iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ laverage_congr ?_
  have hae : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1), ‖ENNReal.ofReal (φ z)‖ₑ = ‖φ z‖ₑ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg z hz)]
    rfl
  exact ae_restrict_of_ae hae

/-- Almost-everywhere two-sided and global-average bounds for $M(x) = (\mathcal{M}\varphi(x))_+$
when $\varphi : (0, 1) \to \mathbb{R}^+$ belongs to $A_1((0, 1), c)$ ($c > 1$). -/
theorem ae_unitMaximalFunction_bounds {c : ℝ} (hc : 1 < c) {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : IsEssInfA1On (Ioo (0 : ℝ) 1) c φ) :
    let f : ℝ := ∫ x in Ioo (0 : ℝ) 1, φ x
    let M : ℝ → ℝ := fun x ↦ (unitMaximalFunction φ x).toReal
    0 < f ∧ ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      unitMaximalFunction φ x < ⊤ ∧
      ENNReal.ofReal (M x) = unitMaximalFunction φ x ∧
      φ x ≤ M x ∧ M x ≤ c * φ x ∧ f ≤ M x := by
  intro f M
  have hc_pos : 0 < c := by linarith
  have hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x := fun x hx ↦ (hφ_pos x hx).le
  have hf_pos : 0 < f := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun x hx ↦ hφ_nonneg x hx) hφ_int]
    have hsupp : Ioo (0 : ℝ) 1 ⊆ Function.support φ := fun x hx ↦ ne_of_gt (hφ_pos x hx)
    have hinter : Function.support φ ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := inter_eq_right.mpr hsupp
    rw [hinter, Real.volume_Ioo]
    simp
  refine ⟨hf_pos, ?_⟩
  let C : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hM1 : MeasureTheory.IsMuckenhouptOneWith C (volume.restrict (Ioo (0 : ℝ) 1))
      (fun x ↦ ENNReal.ofReal (φ x)) :=
    (isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int).mp hA1
  rw [MeasureTheory.isMuckenhouptOneWith_iff] at hM1
  have hle_diff := ae_ofReal_le_unitMaximalFunction hφ_nonneg hφ_int
  filter_upwards [hM1, hle_diff, ae_restrict_mem measurableSet_Ioo] with x hx_ub hx_lb hx_mem
  have hx_ub' : unitMaximalFunction φ x ≤ ENNReal.ofReal (c * φ x) := by
    rw [← uncenteredMaximalFunction_ofReal_eq_unitMaximalFunction hφ_nonneg hx_mem]
    calc TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo (0 : ℝ) 1))
            (fun y ↦ ENNReal.ofReal (φ y)) x
        ≤ (C : ℝ≥0∞) * ENNReal.ofReal (φ x) := hx_ub
      _ = ENNReal.ofReal (c * φ x) := by
          rw [ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_coe_nnreal]
          rfl
  have hx_lt_top : unitMaximalFunction φ x < ⊤ :=
    lt_of_le_of_lt hx_ub' ENNReal.ofReal_lt_top
  have hofReal_M : ENNReal.ofReal (M x) = unitMaximalFunction φ x :=
    ENNReal.ofReal_toReal hx_lt_top.ne
  have hφ_le_M : φ x ≤ M x := by
    rw [← hofReal_M] at hx_lb
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx_lb
  have hM_le_cφ : M x ≤ c * φ x := by
    rw [← hofReal_M] at hx_ub'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le (hφ_nonneg x hx_mem))).mp hx_ub'
  have hf_le_M : f ≤ M x := by
    have hae_enorm : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), ‖φ y‖ₑ = ENNReal.ofReal (φ y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg y hy)]
    have hlint : (∫⁻ y in Ioo (0 : ℝ) 1, ‖φ y‖ₑ) = ENNReal.ofReal f := by
      rw [lintegral_congr_ae hae_enorm, ofReal_integral_eq_lintegral_ofReal hφ_int]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hφ_nonneg y hy
    have hle_enn : ENNReal.ofReal f ≤ ENNReal.ofReal (M x) := by
      rw [hofReal_M]
      calc ENNReal.ofReal f
          = ⨍⁻ y in Ioo (0 : ℝ) 1, ‖φ y‖ₑ := by
              rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo, hlint]
              simp
        _ ≤ unitMaximalFunction φ x :=
              setLAverage_Ioo_le_intervalMaximalFunction zero_lt_one Subset.rfl hx_mem
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn
  exact ⟨hx_lt_top, hofReal_M, hφ_le_M, hM_le_cφ, hf_le_M⟩

end LebesgueDifferentiation

end

end Papers.arxiv_2507_10788
