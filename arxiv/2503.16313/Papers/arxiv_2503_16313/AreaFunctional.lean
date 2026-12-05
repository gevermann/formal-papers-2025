module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16313.WeightedSubordination

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Area Functional Estimates for Bounded and Lacunary Holomorphic Functions (`arXiv:2503.16313`)

Formalizes Section 3 of R. S. Khasyanov, *Area functional and majorant series estimates in the class
of bounded functions in the disk* (`arXiv:2503.16313v1`): `(m, p)`-lacunary series
`IsLacunarySeries` and compressed-series factorization, E. Reich's `f 0 = 0` area bound, the sharp
lacunary area inequality `S_r f ≤ π (m s + p) r^{2(m s + p)} ‖f‖_∞^2` with its cleared
denominator form and Möbius witness, the `m = 1, p = 0` area inequality with refutation of
closed-interval uniqueness and sharp open-interval / right-endpoint characterizations, and the
Bohr-type area inequality `S_r f ≤ π ‖f‖_∞^2` on `[0, 3^{-1/6}]` with sharpness and extremals.

## Main declarations

- `IsLacunarySeries`, `isLacunarySeries_def`, `isLacunarySeries_iff`, `IsLacunarySeries.congr`,
  `IsLacunarySeries.const_mul`, `isLacunarySeries_one_zero`, `isLacunarySeries_const_mul_pow`,
  `isLacunarySeries_iff_exists_hasSum`, `IsLacunarySeries.exists_compressed_series`,
  `IsLacunarySeries.discAreaFunctional_eq`.
- `discAreaFunctional_le_of_map_zero`, `discAreaFunctional_le_of_isLacunarySeries`,
  `discAreaFunctional_le_of_isLacunarySeries_mul`, `discAreaFunctional_lacunary_extremal`,
  `discAreaFunctional_lacunary_moebius_witness`.
- `discAreaFunctional_le_pi_mul_pow_mul_discSupNorm_sq`,
  `not_forall_extremal_eq_const_mul_pow_on_Icc`,
  `discAreaFunctional_eq_pi_mul_pow_iff_of_mem_Ioo`,
  `discAreaFunctional_eq_pi_mul_pow_iff_at_right_endpoint`,
  `discAreaFunctional_le_pi_mul_discSupNorm_sq`,
  `exists_discAreaFunctional_gt_pi_mul_discSupNorm_sq`,
  `discAreaFunctional_eq_pi_mul_discSupNorm_sq_iff`,
  `exists_eqOn_const_mul_pow_three_of_discAreaFunctional_eq`.

## Source correspondence

In `main.tex` (`arXiv:2503.16313v1`): Section 3, and `\label{cons3}`.

## Formalization Notes

- Line 341: closed-interval uniqueness `f(z) = C z^s` fails at the endpoints
  (`s = 1`, `r = √(1 / 2)`, `f(z) = z^2`; `not_forall_extremal_eq_const_mul_pow_on_Icc`); repaired
  on `(s - 1) / s < r ^ 2 < s / (s + 1)` (`discAreaFunctional_eq_pi_mul_pow_iff_of_mem_Ioo`) and
  at `r ^ 2 = s / (s + 1)` (`discAreaFunctional_eq_pi_mul_pow_iff_at_right_endpoint`).
- Proof of `\label{Area}`: line 383 prints `ρ^{2s}` for `ρ^2` at `s = 0`, line 391 prints
  `I_0 = [0, m / (m + p)]` for `[0, p / (m + p)]`, line 414 retains `-6 b^2 p x^2` in `g(x)`, and
  line 526 writes `φ_s(b_0)` for `φ_{s-1}(b_0)`; differentiating `b ↦ k'_x(x, b) b^s` directly on
  `I_s` establishes `\label{h_sless}`.
-/

public section
open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Lacunary Power Series and Compressed-Series Factorization -/

section LacunarySeries
/-- `(m, p)`-lacunary power-series predicate: `taylorCoeffZero f k = 0` whenever `k ≠ m * n + p`. -/
def IsLacunarySeries (m p : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, (∀ n : ℕ, k ≠ m * n + p) → taylorCoeffZero f k = 0
/-- Definitional expansion of `IsLacunarySeries`. -/
theorem isLacunarySeries_def (m p : ℕ) (f : ℂ → ℂ) :
    IsLacunarySeries m p f = (∀ k : ℕ, (∀ n : ℕ, k ≠ m * n + p) → taylorCoeffZero f k = 0) := by
  rw [IsLacunarySeries]
@[simp, grind =] theorem isLacunarySeries_iff {m p : ℕ} {f : ℂ → ℂ} :
    IsLacunarySeries m p f ↔ ∀ k : ℕ, (∀ n : ℕ, k ≠ m * n + p) → taylorCoeffZero f k = 0 := by
  rw [IsLacunarySeries]
private lemma taylorCoeffZero_congr_ball {f g : ℂ → ℂ}
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    taylorCoeffZero f k = taylorCoeffZero g k := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]
/-- `IsLacunarySeries` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLacunarySeries.congr {m p : ℕ} {f g : ℂ → ℂ} (h : IsLacunarySeries m p f)
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) : IsLacunarySeries m p g := fun k hk ↦ by
  rw [← taylorCoeffZero_congr_ball heq k]; exact h k hk
/-- Scalar multiplication preserves `IsLacunarySeries`. -/
theorem IsLacunarySeries.const_mul {m p : ℕ} {f : ℂ → ℂ} (h : IsLacunarySeries m p f) (c : ℂ) :
    IsLacunarySeries m p (fun z ↦ c * f z) := fun k hk ↦ by
  rw [taylorCoeffZero_const_mul, h k hk, mul_zero]
/-- Every function `f : ℂ → ℂ` satisfies `IsLacunarySeries 1 0 f`. -/
theorem isLacunarySeries_one_zero (f : ℂ → ℂ) : IsLacunarySeries 1 0 f :=
  fun k hk ↦ (hk k (by omega)).elim
private lemma taylorCoeffZero_const_mul_pow_eq (C : ℂ) (d k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ C * z ^ d) k = if k = d then C else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun j ↦ if j = d then C else 0) (fun z _ ↦ ?_) k
  refine (hasSum_ite_eq d (C * z ^ d)).congr_fun fun j ↦ ?_
  split_ifs with hjd; · subst hjd; rfl
  · simp
/-- Every monomial `z ↦ C * z ^ (m * s + p)` satisfies `IsLacunarySeries m p`. -/
theorem isLacunarySeries_const_mul_pow (m p s : ℕ) (C : ℂ) :
    IsLacunarySeries m p (fun z ↦ C * z ^ (m * s + p)) := fun k hk ↦ by
  rw [taylorCoeffZero_const_mul_pow_eq]; simp [hk s]
private lemma injective_mul_add {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    Function.Injective (fun n : ℕ ↦ m * n + p) := fun _ _ h ↦
  Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_right_cancel h)
/-- For `1 ≤ m` and `f` holomorphic on `Metric.ball 0 1`, `IsLacunarySeries m p f` holds iff `f`
admits a convergent series `∑_{n ≥ 0} c n * z ^ (m * n + p)` on `Metric.ball 0 1`. -/
theorem isLacunarySeries_iff_exists_hasSum {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    IsLacunarySeries m p f ↔ ∃ c : ℕ → ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ (m * n + p)) (f z) := by
  have hinj := injective_mul_add hm p
  refine ⟨fun hlac ↦ ⟨fun n ↦ taylorCoeffZero f (m * n + p), fun z hz ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · exact (hinj.hasSum_iff (f := fun k ↦ taylorCoeffZero f k * z ^ k) fun k hk ↦ by
      rw [hlac k (fun n hn ↦ hk ⟨n, hn.symm⟩), zero_mul]).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
  · let a : ℕ → ℂ := fun k ↦ if p ≤ k ∧ m ∣ k - p then c ((k - p) / m) else 0
    have ha_comp : ∀ n : ℕ, a (m * n + p) = c n := fun n ↦ by
      simp only [a, Nat.le_add_left p (m * n), Nat.add_sub_cancel, dvd_mul_right, and_self,
        ite_true, Nat.mul_div_cancel_left n (by omega : 0 < m)]
    have ha_out : ∀ k ∉ Set.range (fun n : ℕ ↦ m * n + p), a k = 0 := fun k hk ↦ by
      dsimp only [a]; split_ifs with hcond
      · rcases hcond with ⟨_, n, _⟩; exact (hk ⟨n, by dsimp; omega⟩).elim
      · rfl
    have hsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) :=
      fun z hz ↦ (hinj.hasSum_iff (f := fun k ↦ a k * z ^ k) fun k hk ↦ by
        rw [ha_out k hk, zero_mul]).mp
          ((hc z hz).congr_fun fun n ↦ by dsimp only [Function.comp_apply]; rw [ha_comp])
    exact fun k hk ↦ (taylorCoeffZero_eq_of_hasSum_on_ball hsum_ball k).trans
      (ha_out k fun ⟨n, hn⟩ ↦ hk n hn.symm)
private lemma exists_pow_eq_in_ball {m : ℕ} (hm : 1 ≤ m) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ m = w := by
  by_cases hw0 : w = 0
  · subst hw0; exact ⟨0, mem_ball_self one_pos, zero_pow (by omega)⟩
  · refine ⟨Complex.exp (Complex.log w / (m : ℂ)), ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      rw [Complex.norm_exp, show (Complex.log w / (m : ℂ)).re = Real.log ‖w‖ / (m : ℝ) by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, div_ofReal_re, Complex.log_re],
        Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hw0) hw)
        (Nat.cast_pos.mpr (by omega))
    · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        Complex.exp_log hw0]
/-- Compressed-series factorization `f z = z ^ p * F (z ^ m)` for `(m, p)`-lacunary holomorphic
functions (`1 ≤ m`), transferring unit-disc modulus bounds `‖f z‖ ≤ 1` to `‖F w‖ ≤ 1`. -/
theorem IsLacunarySeries.exists_compressed_series {m p : ℕ} {f : ℂ → ℂ}
    (hlac : IsLacunarySeries m p f) (hm : 1 ≤ m)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      (∀ n : ℕ, taylorCoeffZero F n = taylorCoeffZero f (m * n + p)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z ^ p * F (z ^ m)) ∧
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1) := by
  let c : ℕ → ℂ := fun n ↦ taylorCoeffZero f (m * n + p)
  let ps := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ ps.radius := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    let s : ℝ := (ρ : ℝ) ^ (1 / (m : ℝ))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hsum_f : Summable (fun n : ℕ ↦ ‖c n‖ * (ρ : ℝ) ^ n) := by
      rcases eq_or_lt_of_le ρ.coe_nonneg with hρ0 | hρ_pos
      · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp [← hρ0, zero_pow (Finset.mem_singleton.not.mp hn)]
      · have hs_lt : s < 1 := Real.rpow_lt_one hρ_pos.le hρ1 (div_pos one_pos hm_pos)
        have hs_pos : 0 < s := Real.rpow_pos_of_pos hρ_pos _
        have hs_pow : s ^ m = (ρ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, one_div_mul_cancel hm_pos.ne',
            Real.rpow_one]
        have hsf :=
          (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hs_pos.le hs_lt).comp_injective
            (injective_mul_add hm p)
        refine (hsf.mul_left (s ^ p)⁻¹).congr fun n ↦ ?_
        dsimp only [Function.comp_apply, c]
        rw [pow_add, pow_mul, hs_pow]; field_simp [(pow_pos hs_pos p).ne']
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using hsum_f.tendsto_cofinite_zero
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [ps, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg ρ.coe_nonneg,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have hps_ball := (ps.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  let F : ℂ → ℂ := ps.sum
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := heball ▸ hps_ball.differentiableOn
  have hF_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) :=
    fun w hw ↦ by
      have h := hps_ball.hasSum (y := w) (heball.symm ▸ hw); rw [zero_add] at h
      exact h.congr_fun fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hmaps_m : Set.MapsTo (fun z : ℂ ↦ z ^ m) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hF_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z ^ p * F (z ^ m) := fun z hz ↦ by
    have hs1 : HasSum (fun n : ℕ ↦ c n * z ^ (m * n + p)) (f z) :=
      (injective_mul_add hm p).hasSum_iff (f := fun k ↦ taylorCoeffZero f k * z ^ k)
        (fun k hk ↦ by rw [hlac k (fun n hn ↦ hk ⟨n, hn.symm⟩), zero_mul]) |>.mpr
        (hasSum_taylorCoeffZero_mul_pow hf hz)
    exact hs1.unique (((hF_hasSum (z ^ m) (hmaps_m hz)).mul_left (z ^ p)).congr_fun fun _ ↦ by
      rw [pow_add, pow_mul]; ring)
  refine ⟨F, hF_diff, taylorCoeffZero_eq_of_hasSum_on_ball hF_hasSum, hF_eq, fun hb w hw ↦ ?_⟩
  obtain ⟨z₀, hz₀, rfl⟩ := exists_pow_eq_in_ball hm hw
  have hG_diff : DifferentiableOn ℂ (fun z ↦ F (z ^ m)) (Metric.ball (0 : ℂ) 1) :=
    hF_diff.comp (differentiableOn_id.pow m) hmaps_m
  have htend : Tendsto (fun R : ℝ ↦ (R ^ p)⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using (((continuous_pow p).tendsto (1 : ℝ)).inv₀ (by positivity)).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz₀)] with R ⟨hR_lo, hR_hi⟩
  have hR_pos : 0 < R := (norm_nonneg z₀).trans_lt hR_lo
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨hG_diff.mono (ball_subset_ball hR_hi.le), hG_diff.continuousOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_hi))⟩ (fun z hz ↦ ?_)
    (closure_ball (0 : ℂ) hR_pos.ne' |>.symm ▸ mem_closedBall_zero_iff.mpr hR_lo.le)
  rw [frontier_ball (0 : ℂ) hR_pos.ne', mem_sphere_zero_iff_norm] at hz
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hR_hi
  have hf_le := hb z hzb; rw [hF_eq z hzb, norm_mul, norm_pow, hz] at hf_le
  exact ((le_inv_mul_iff₀ (pow_pos hR_pos p)).mpr hf_le).trans_eq (mul_one _)
/-- Area decomposition `S_r f = π r^{2p} (p ‖F 0‖^2 + weightedCoeffSq (m * · + p) (r^m) F)` for
`(m, p)`-lacunary holomorphic functions (`1 ≤ m`, `0 ≤ r < 1`). -/
theorem IsLacunarySeries.discAreaFunctional_eq {m p : ℕ} {f F : ℂ → ℂ}
    (hlac : IsLacunarySeries m p f) (hm : 1 ≤ m) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hF : ∀ n : ℕ, taylorCoeffZero F n = taylorCoeffZero f (m * n + p)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : discAreaFunctional r f = Real.pi * r ^ (2 * p) *
      ((p : ℝ) * ‖taylorCoeffZero F 0‖ ^ 2 +
        weightedCoeffSq (fun n ↦ (m * n + p : ℝ)) (r ^ m) F) := by
  have hinj := injective_mul_add hm p
  have hsum_comp := (summable_natCast_mul_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1).comp_injective
    hinj
  rw [discAreaFunctional_eq_pi_mul_tsum hf hr0 hr1, ← hinj.tsum_eq fun k hk ↦ by
    by_contra hnot; exact hk (by dsimp only; rw [hlac k (fun n hn ↦ hnot ⟨n, hn.symm⟩)]; simp)]
  have hrew : (fun n : ℕ ↦ ((m * n + p : ℕ) : ℝ) * ‖taylorCoeffZero f (m * n + p)‖ ^ 2 *
      r ^ (2 * (m * n + p))) = fun n : ℕ ↦ r ^ (2 * p) *
        (((m : ℝ) * (n : ℝ) + (p : ℝ)) * ‖taylorCoeffZero F n‖ ^ 2 * (r ^ m) ^ (2 * n)) := by
    ext n; rw [← hF n, show 2 * (m * n + p) = m * (2 * n) + 2 * p by ring, pow_add, pow_mul]
    push_cast; ring
  have hsum_inner : Summable (fun n : ℕ ↦
      ((m : ℝ) * (n : ℝ) + (p : ℝ)) * ‖taylorCoeffZero F n‖ ^ 2 * (r ^ m) ^ (2 * n)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
      simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * n ≠ 0)]
    · have hrp : r ^ (2 * p) ≠ 0 := pow_ne_zero _ hr_pos.ne'
      have hsc : Summable (fun n : ℕ ↦ ((m * n + p : ℕ) : ℝ) *
          ‖taylorCoeffZero f (m * n + p)‖ ^ 2 * r ^ (2 * (m * n + p))) := hsum_comp
      exact ((hrew ▸ hsc).mul_left (r ^ (2 * p))⁻¹).congr fun _ ↦ inv_mul_cancel_left₀ hrp _
  rw [hrew, tsum_mul_left, hsum_inner.tsum_eq_zero_add, weightedCoeffSq_def]
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]; ring
end LacunarySeries

/-! ### 2. Reich's Origin-Vanishing Area Estimate (`f 0 = 0`) -/

section OriginVanishingArea
private lemma eqOn_zero_of_discSupNorm_eq_zero {f : ℂ → ℂ}
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (h0 : discSupNorm f = 0) :
    Set.EqOn f (fun _ ↦ 0) (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  norm_eq_zero.mp (le_antisymm ((norm_le_discSupNorm hbdd hz).trans h0.le) (norm_nonneg _))
private lemma discAreaFunctional_le_mul_discSupNorm_sq_of_unit {r C : ℝ} (hr1 : r < 1) {f : ℂ → ℂ}
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    (hunit : ∀ c : ℂ, (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖c * f z‖ ≤ 1) →
      discAreaFunctional r (fun z ↦ c * f z) ≤ C) :
    discAreaFunctional r f ≤ C * discSupNorm f ^ 2 := by
  rcases eq_or_lt_of_le (discSupNorm_nonneg f) with hM0 | hM_pos
  · rw [discAreaFunctional_congr hr1.le (eqOn_zero_of_discSupNorm_eq_zero hbdd hM0.symm),
      show (fun _ : ℂ ↦ (0 : ℂ)) = fun z : ℂ ↦ (0 : ℂ) * z by ext; simp,
      discAreaFunctional_const_mul, ← hM0]; simp
  · set M : ℝ := discSupNorm f
    have hle := hunit (M : ℂ)⁻¹ fun z hz ↦ by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM_pos.le, inv_mul_le_iff₀ hM_pos,
        mul_one]; exact norm_le_discSupNorm hbdd hz
    have hf_eq : f = fun z ↦ (M : ℂ) * ((M : ℂ)⁻¹ * f z) := by
      ext z; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM_pos.ne'), one_mul]
    rw [hf_eq, discAreaFunctional_const_mul, norm_real, Real.norm_of_nonneg hM_pos.le]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg M)]
private lemma isSubordinate_weightedCoeffSq_lacunary_norm_le {m p s : ℕ} (hm : 1 ≤ m) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hlo : ((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p) ≤ ρ ^ 2)
    (hhi : ρ ^ 2 ≤ ((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p)) {G H : ℂ → ℂ}
    (hsub : IsSubordinate G H) (hH : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ (((m : ℝ) * (n + 1 : ℕ) + p) / (m + p)) *
      ‖taylorCoeffZero H (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)))) :
    weightedCoeffSq (fun n ↦ ((m : ℝ) * n + p) / (m + p)) ρ G ≤
      (if s = 0 then 1 else (((m : ℝ) * s + p) / (m + p)) * ρ ^ (2 * s - 2)) *
        weightedCoeffSq (fun n ↦ ((m : ℝ) * n + p) / (m + p)) ρ H := by
  let c : ℕ → ℝ := fun n ↦ ((m : ℝ) * n + p) / (m + p)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  have hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < c n := fun _ _ ↦ div_pos (by positivity) hmp_pos
  have hc1 : c 1 = 1 := by dsimp [c]; simp [hmp_pos.ne']
  have hmono : MonotoneOn (fun n : ℕ ↦ c n / c (n + 1)) (Set.Ici 1) := fun j _ k _ hjk ↦ by
    dsimp only [c]; rw [div_div_div_cancel_right₀ hmp_pos.ne',
      div_div_div_cancel_right₀ hmp_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : ((m : ℝ) * k + p) * ((m : ℝ) * (j + 1) + p) -
        ((m : ℝ) * j + p) * ((m : ℝ) * (k + 1) + p) = (m : ℝ) ^ 2 * ((k : ℝ) - j) := by ring
    have hdiff : 0 ≤ (m : ℝ) ^ 2 * ((k : ℝ) - j) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hjk))
    push_cast; linarith
  have hc_inf : ∀ k : ℕ, 1 ≤ k →
      weightRatioInf c k = ((m : ℝ) * k + p) / ((m : ℝ) * (k + 1) + p) := fun k hk ↦ by
    rw [weightRatioInf_eq_div_of_monotoneOn (hmono.mono (Set.Ici_subset_Ici.mpr hk))]
    dsimp only [c]; rw [div_div_div_cancel_right₀ hmp_pos.ne']; push_cast; rfl
  rcases Nat.lt_or_ge s 2 with hs_small | hs2
  · have hhi1 : ρ ^ 2 ≤ weightRatioInf c 1 := by
      rw [hc_inf 1 le_rfl]; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact hhi.trans
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by norm_num; nlinarith))
      · simpa using hhi
    have hle := weightedCoeffSq_le_of_isSubordinate hsub hH hc_pos hρ0 hhi1 hsum
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simpa [c] using hle
    · simp only [Nat.one_ne_zero, ite_false, Nat.cast_one, mul_one, div_self hmp_pos.ne',
        Nat.sub_self, pow_zero, one_mul]; exact hle
  · have hlo_c : weightRatioInf c (s - 1) ≤ ρ ^ 2 := by
      rw [hc_inf (s - 1) (by omega), show ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one], sub_add_cancel]; exact hlo
    have hhi_c : ρ ^ 2 ≤ weightRatioInf c s := by rw [hc_inf s (by omega)]; exact hhi
    have hr2_c2 : 1 / c 2 ≤ ρ ^ 2 := by
      rw [show 1 / c 2 = weightRatioInf c 1 by
        rw [hc_inf 1 le_rfl]; dsimp [c]; field_simp [hmp_pos.ne']; ring]
      exact (weightRatioInf_mono (by omega : 1 ≤ s - 1) fun n hn ↦
        div_nonneg (hc_pos n hn).le (hc_pos (n + 1) (by omega)).le).trans hlo_c
    simpa [c, show s ≠ 0 by omega] using weightedCoeffSq_le_mul_of_isSubordinate hsub hH hs2 hρ0
      hc_pos hc1 (cond_theorem_one_of_monotoneOn_div hs2 hρ0 hc_pos hc1 hr2_c2 hlo_c
        (hmono.mono (Set.Ici_subset_Ici.mpr (by omega)))) ⟨hlo_c, hhi_c⟩ hsum
/-- Reich's area functional inequality `S_r f ≤ π s r^{2s} ‖f‖_∞^2` for bounded holomorphic
functions with `f 0 = 0` on `(s - 1) / s ≤ r ^ 2 ≤ s / (s + 1)` (`1 ≤ s`, `0 ≤ r`). -/
theorem discAreaFunctional_le_of_map_zero {s : ℕ} (hs : 1 ≤ s) {r : ℝ} (hr0 : 0 ≤ r)
    (hlo : ((s : ℝ) - 1) / s ≤ r ^ 2) (hhi : r ^ 2 ≤ (s : ℝ) / (s + 1)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hf0 : f 0 = 0) :
    discAreaFunctional r f ≤ Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hr2_lt : r ^ 2 < 1 := hhi.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hr1 : r < 1 := by nlinarith
  refine discAreaFunctional_le_mul_discSupNorm_sq_of_unit hr1 hbdd fun c hc_le ↦ ?_
  have hsub : IsSubordinate (fun z ↦ c * f z) (fun z ↦ 0 + (1 : ℂ) * z ^ 1) :=
    isSubordinate_iff_exists_mapsTo_closedBall.mpr ⟨fun z ↦ c * f z, hf.const_mul c,
      fun z hz ↦ mem_closedBall_zero_iff.mpr (hc_le z hz), by simp [hf0], fun _ _ ↦ by simp⟩
  have hle := isSubordinate_weightedCoeffSq_lacunary_norm_le (m := 1) (p := 0) (s := s) le_rfl
    hr0 (by simpa using hlo) (by simpa using hhi) hsub (by fun_prop)
    (by simpa using summable_weightedCoeffSq_add_const_mul_pow (fun n ↦ (n : ℝ)) r 0 1 le_rfl)
  rw [weightedCoeffSq_add_const_mul_pow _ r 0 1 le_rfl] at hle
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, div_one, show s ≠ 0 by omega,
    ite_false, norm_one, one_pow] at hle
  have hr_pow : r ^ (2 * s - 2) * r ^ (2 * 1) = r ^ (2 * s) := by rw [← pow_add]; congr 1; omega
  rw [discAreaFunctional_eq_pi_mul_weightedCoeffSq (hf.const_mul c) hr0 hr1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle.trans_eq (by rw [mul_assoc, hr_pow])) Real.pi_pos.le
end OriginVanishingArea

/-! ### 3. Lacunary Area Functional Estimate and Non-Vacuity Witness -/

section LacunaryArea
private lemma antitoneOn_of_hasDerivAt_nonpos_on {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hf' x (interior_subset hx))
private noncomputable def lacunaryAuxK (m p : ℕ) (x b : ℝ) : ℝ :=
  (1 - x) ^ 2 * ((m : ℝ) + (p : ℝ) * (1 - b * x)) / (1 - b * x) ^ 2
private def lacunaryAuxKTilde (m p : ℕ) (x b : ℝ) : ℝ :=
  -(p : ℝ) * b ^ 2 * x ^ 2 + (p : ℝ) * b * (3 - b) * x -
    2 * (m : ℝ) - 2 * (p : ℝ) + (p : ℝ) * b + 2 * b * (m : ℝ)
private noncomputable def lacunaryAuxH (m p s : ℕ) (x b : ℝ) : ℝ :=
  if s = 0 then (p : ℝ) * x + lacunaryAuxK m p x b * b
  else (p : ℝ) * x + lacunaryAuxK m p x b * (((m : ℝ) * s + p) / (m + p)) * b ^ s
private lemma lacunaryAuxH_at_zero {m p s : ℕ} (hm : 1 ≤ m) (hs : s ≠ 0) (b : ℝ) :
    lacunaryAuxH m p s 0 b = ((m : ℝ) * s + p) * b ^ s := by
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
  simp only [lacunaryAuxH, lacunaryAuxK, hs, ite_false]; field_simp [hmp_pos.ne']; ring
private lemma hasDerivAt_lacunaryAuxK (m p : ℕ) {x b : ℝ} (hden : 1 - b * x ≠ 0) :
    HasDerivAt (fun t ↦ lacunaryAuxK m p t b)
      ((1 - x) * lacunaryAuxKTilde m p x b / (1 - b * x) ^ 3) x := by
  have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2
  have h2 := (((hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_id x).const_mul b)).const_mul (p : ℝ)).const_add (m : ℝ)
  have h3 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul b)).pow 2
  have hdiv := (h1.mul h2).div h3 (by dsimp; exact pow_ne_zero 2 hden)
  change HasDerivAt (fun t ↦ lacunaryAuxK m p t b) _ x at hdiv; refine hdiv.congr_deriv ?_
  dsimp only [lacunaryAuxKTilde, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hden)) (pow_ne_zero 3 hden)]; ring
private lemma lacunaryAuxH_zero_le_p {m p : ℕ} {x b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hbp : ((m : ℝ) + p) * b ≤ p) : lacunaryAuxH m p 0 x b ≤ p := by
  simp only [lacunaryAuxH, lacunaryAuxK, ite_true]
  have hden : 0 < 1 - b * x := by nlinarith [hx.1, hx.2, hb0, hb1]
  have hid : ((p : ℝ) - ((p : ℝ) * x + (1 - x) ^ 2 * ((m : ℝ) + (p : ℝ) * (1 - b * x)) /
      (1 - b * x) ^ 2 * b)) * (1 - b * x) ^ 2 =
      (1 - x) ^ 2 * ((p : ℝ) - ((m : ℝ) + p) * b) + x * (1 - x) * (p : ℝ) * (1 - b) ^ 2 := by
    rw [sub_mul, add_mul, mul_right_comm (_ / _) b, div_mul_cancel₀ _ (pow_ne_zero 2 hden.ne')]
    ring
  have hnn : 0 ≤ ((p : ℝ) - ((p : ℝ) * x + (1 - x) ^ 2 *
      ((m : ℝ) + (p : ℝ) * (1 - b * x)) / (1 - b * x) ^ 2 * b)) * (1 - b * x) ^ 2 := by
    rw [hid]; exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbp))
      (mul_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (Nat.cast_nonneg p))
        (sq_nonneg _))
  nlinarith [pow_pos hden 2]
private lemma lacunaryAuxH_one_le_at_zero {m p : ℕ} (hm : 1 ≤ m) {x b : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (hbp : (p : ℝ) ≤ ((m : ℝ) + p) * b) :
    lacunaryAuxH m p 1 x b ≤ lacunaryAuxH m p 1 0 b := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  rw [lacunaryAuxH_at_zero hm Nat.one_ne_zero, Nat.cast_one, mul_one, pow_one]
  simp only [lacunaryAuxH, lacunaryAuxK, Nat.one_ne_zero, ite_false, Nat.cast_one, mul_one,
    div_self hmp_pos.ne', pow_one]
  have hden : 0 < 1 - b * x := by nlinarith [hx.1, hx.2, hb0, hb1]
  have hid : (((m : ℝ) + p) * b - ((p : ℝ) * x + (1 - x) ^ 2 *
      ((m : ℝ) + (p : ℝ) * (1 - b * x)) / (1 - b * x) ^ 2 * b)) * (1 - b * x) ^ 2 =
      (((m : ℝ) + p) * b - p) * x * (1 - b) * (2 - (1 + b) * x) +
        x * (1 - x) * (p : ℝ) * (1 - b) ^ 2 := by field_simp [hden.ne']; ring
  have hnn : 0 ≤ (((m : ℝ) + p) * b - ((p : ℝ) * x + (1 - x) ^ 2 *
      ((m : ℝ) + (p : ℝ) * (1 - b * x)) / (1 - b * x) ^ 2 * b)) * (1 - b * x) ^ 2 := by
    rw [hid]; exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hbp) hx.1)
      (sub_pos.mpr hb1).le) (by nlinarith [hx.2, hb1]))
      (mul_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (Nat.cast_nonneg p))
        (sq_nonneg _))
  nlinarith [pow_pos hden 2]
private lemma deriv_kx_mul_pow_antitone {m p s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun b : ℝ ↦ (1 - x) * lacunaryAuxKTilde m p x b * b ^ s / (1 - b * x) ^ 3)
      (Set.Icc 0 (((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set b_hi : ℝ := ((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p)
  have hden_hi : (0 : ℝ) < (m : ℝ) * (s + 1) + p := by positivity
  have hb_hi_lt : b_hi < 1 := (div_lt_one hden_hi).mpr (by linarith)
  let dkt : ℝ → ℝ := fun b ↦
    -2 * (p : ℝ) * b * x ^ 2 + (p : ℝ) * (3 - 2 * b) * x + (p : ℝ) + 2 * (m : ℝ)
  let num : ℝ → ℝ := fun b ↦
    ((s : ℝ) * lacunaryAuxKTilde m p x b + b * dkt b) * (1 - b * x) +
      3 * x * b * lacunaryAuxKTilde m p x b
  refine antitoneOn_of_hasDerivAt_nonpos_on (convex_Icc _ _)
    (f' := fun b ↦ (1 - x) * b ^ (s - 1) * num b / (1 - b * x) ^ 4)
    (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · have hden : 0 < 1 - b * x := by nlinarith [hx.1, hx.2, hb.1, hb.2.trans_lt hb_hi_lt]
    have hd1 : HasDerivAt (fun t : ℝ ↦ lacunaryAuxKTilde m p x t) (dkt b) b := by
      rw [show (fun t : ℝ ↦ lacunaryAuxKTilde m p x t) = fun t ↦
        (-(p : ℝ) * x ^ 2 - (p : ℝ) * x) * t ^ 2 +
          (3 * (p : ℝ) * x + (p : ℝ) + 2 * (m : ℝ)) * t + (-2 * (m : ℝ) - 2 * (p : ℝ)) from
        funext fun _ ↦ by dsimp only [lacunaryAuxKTilde]; ring]
      have hd_p := ((((hasDerivAt_pow 2 b).const_mul (-(p : ℝ) * x ^ 2 - (p : ℝ) * x)).add
        ((hasDerivAt_id b).const_mul (3 * (p : ℝ) * x + (p : ℝ) + 2 * (m : ℝ)))).add_const
          (-2 * (m : ℝ) - 2 * (p : ℝ)))
      change HasDerivAt (fun t ↦ (-(p : ℝ) * x ^ 2 - (p : ℝ) * x) * t ^ 2 +
        (3 * (p : ℝ) * x + (p : ℝ) + 2 * (m : ℝ)) * t + (-2 * (m : ℝ) - 2 * (p : ℝ))) _ b at hd_p
      exact hd_p.congr_deriv (by dsimp only [dkt]; ring)
    have hd3 := ((hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).mul_const x)).pow 3
    have hdiv := ((hd1.const_mul (1 - x)).mul (hasDerivAt_pow s b)).div hd3
      (by dsimp; exact pow_ne_zero 3 hden.ne')
    change HasDerivAt (fun t ↦ (1 - x) * lacunaryAuxKTilde m p x t * t ^ s / (1 - t * x) ^ 3) _ b
      at hdiv
    refine hdiv.congr_deriv ?_
    have hbs : b ^ s = b * b ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    dsimp only [num, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hden.ne')) (pow_ne_zero 4 hden.ne'), hbs]; ring
  · have hb1 : b < 1 := hb.2.trans_lt hb_hi_lt
    have hden : 0 < 1 - b * x := by nlinarith [hx.1, hx.2, hb.1]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hs1 : 0 ≤ (s : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ s from Nat.ofNat_le_cast.mpr hs]
    have hhi_lin : (((s : ℝ) + 1) * m + p) * b - ((s : ℝ) * m + p) ≤ 0 := by
      linarith [(le_div_iff₀ hden_hi).mp hb.2]
    have hid : num b = 2 * (1 - b * x) * ((((s : ℝ) + 1) * m + p) * b - ((s : ℝ) * m + p)) -
        6 * (m : ℝ) * x * b * (1 - b) - (p : ℝ) * ((s : ℝ) - 1) * (1 - b * x) *
          (2 * (1 - b) ^ 2 + (1 - x) * b * (3 - b - b * (1 + x))) := by
      dsimp only [num, lacunaryAuxKTilde, dkt]; ring
    have hnum_le : num b ≤ 0 := by
      rw [hid]
      have t1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * (1 - b * x)) hhi_lin
      have t2 : 0 ≤ 6 * (m : ℝ) * x * b * (1 - b) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hx.1) hb.1) (sub_pos.mpr hb1).le
      have t3 : 0 ≤ (p : ℝ) * ((s : ℝ) - 1) * (1 - b * x) *
          (2 * (1 - b) ^ 2 + (1 - x) * b * (3 - b - b * (1 + x))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hs1) hden.le) (add_nonneg
          (by positivity) (mul_nonneg (mul_nonneg h1x hb.1) (by nlinarith [hx.2, hb.1, hb1])))
      linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1x (pow_nonneg hb.1 _)) hnum_le)
      (pow_nonneg hden.le 4)
private lemma hasDerivAt_lacunaryAuxH_pos (m p : ℕ) {s : ℕ} (hs : s ≠ 0) {t β : ℝ}
    (hden : 1 - β * t ≠ 0) :
    HasDerivAt (fun u ↦ lacunaryAuxH m p s u β)
      ((p : ℝ) + ((1 - t) * lacunaryAuxKTilde m p t β / (1 - β * t) ^ 3) *
        (((m : ℝ) * s + p) / (m + p)) * β ^ s) t := by
  simp only [lacunaryAuxH, hs, ite_false]
  have hd := ((hasDerivAt_id t).const_mul (p : ℝ)).add
    (((hasDerivAt_lacunaryAuxK m p hden).mul_const (((m : ℝ) * s + p) / (m + p))).mul_const (β ^ s))
  change HasDerivAt (fun u ↦ (p : ℝ) * u + lacunaryAuxK m p u β *
    (((m : ℝ) * s + p) / (m + p)) * β ^ s) _ t at hd
  exact hd.congr_deriv (by ring)
private lemma lacunaryAuxH_sless {m p s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) {x b : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hb_lo : ((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p) ≤ b)
    (hb_hi : b ≤ ((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p)) :
    lacunaryAuxH m p s x b ≤
      lacunaryAuxH m p (s - 1) x (((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p)) +
        lacunaryAuxH m p s 0 b -
        lacunaryAuxH m p (s - 1) 0 (((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs_ge1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr (by omega)
  set b₀ : ℝ := ((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p)
  have hms_pos : (0 : ℝ) < (m : ℝ) * s + p := by positivity
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  have hb₀_nn : 0 ≤ b₀ := div_nonneg (add_nonneg (mul_nonneg hm_pos.le (by linarith))
    (Nat.cast_nonneg p)) hms_pos.le
  have hb_lt : b < 1 := hb_hi.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hb₀_lt : b₀ < 1 := hb_lo.trans_lt hb_lt
  have hb₀_pow : ((m : ℝ) * ((s - 1 : ℕ) : ℝ) + p) * b₀ ^ (s - 1) =
      ((m : ℝ) * s + p) * b₀ ^ s := by
    rw [show ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one],
      show b₀ ^ s = b₀ * b₀ ^ (s - 1) by rw [← pow_succ']; congr 1; omega]
    dsimp only [b₀]; field_simp [hms_pos.ne']
  have hcont_H : ∀ t : ℝ, lacunaryAuxH m p (s - 1) t b₀ = lacunaryAuxH m p s t b₀ := fun t ↦ by
    dsimp only [lacunaryAuxH]; simp only [show s - 1 ≠ 0 by omega, show s ≠ 0 by omega, ite_false]
    have : lacunaryAuxK m p t b₀ * (((m : ℝ) * ((s - 1 : ℕ) : ℝ) + p) / (m + p)) * b₀ ^ (s - 1) =
        lacunaryAuxK m p t b₀ * (((m : ℝ) * s + p) / (m + p)) * b₀ ^ s := by
      field_simp [hmp_pos.ne']; linear_combination lacunaryAuxK m p t b₀ * hb₀_pow
    linarith
  simp_rw [hcont_H]
  let diffH : ℝ → ℝ := fun t ↦ lacunaryAuxH m p s t b - lacunaryAuxH m p s t b₀
  have hanti : AntitoneOn diffH (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivAt_nonpos_on (convex_Icc 0 1)
      (f' := fun t ↦ (((m : ℝ) * s + p) / (m + p)) *
        ((1 - t) * lacunaryAuxKTilde m p t b * b ^ s / (1 - b * t) ^ 3 -
          (1 - t) * lacunaryAuxKTilde m p t b₀ * b₀ ^ s / (1 - b₀ * t) ^ 3))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hs0 : s ≠ 0 := by omega
      have hsub := (hasDerivAt_lacunaryAuxH_pos m p hs0
        (by nlinarith [ht.1, ht.2] : 1 - b * t ≠ 0)).sub
        (hasDerivAt_lacunaryAuxH_pos m p hs0 (by nlinarith [ht.1, ht.2] : 1 - b₀ * t ≠ 0))
      change HasDerivAt diffH _ t at hsub; exact hsub.congr_deriv (by ring)
    · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hms_pos.le hmp_pos.le)
        (sub_nonpos.mpr (deriv_kx_mul_pow_antitone hm hs ht ⟨hb₀_nn, hb_lo.trans hb_hi⟩
          ⟨hb₀_nn.trans hb_lo, hb_hi⟩ hb_lo))
  have hle := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1; dsimp only [diffH] at hle; linarith
private lemma lacunaryAuxH_le_at_zero {m p : ℕ} (hm : 1 ≤ m) {s : ℕ} (hs : 1 ≤ s) :
    ∀ {x b : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      ((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p) ≤ b →
      b ≤ ((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p) →
      lacunaryAuxH m p s x b ≤ ((m : ℝ) * s + p) * b ^ s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  induction s, hs using Nat.le_induction with
  | base =>
    intro x b hx hb_lo hb_hi
    have hb_lt : b < 1 := hb_hi.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
    have hlo' : (p : ℝ) / ((m : ℝ) + p) ≤ b := by simpa using hb_lo
    exact (lacunaryAuxH_one_le_at_zero hm hx ((div_nonneg (Nat.cast_nonneg p) hmp_pos.le).trans
      hlo') hb_lt (by linarith [(div_le_iff₀ hmp_pos).mp hlo'])).trans_eq
      (lacunaryAuxH_at_zero hm Nat.one_ne_zero b)
  | succ k hk ih =>
    intro x b hx hb_lo hb_hi
    set b₀ : ℝ := ((m : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) + p) / ((m : ℝ) * (k + 1 : ℕ) + p)
    have hs_step := lacunaryAuxH_sless (s := k + 1) hm (by omega) hx hb_lo hb_hi
    have hb₀_lo : ((m : ℝ) * ((k : ℝ) - 1) + p) / ((m : ℝ) * k + p) ≤ b₀ := by
      dsimp only [b₀]; have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    have hb₀_hi : b₀ ≤ ((m : ℝ) * k + p) / ((m : ℝ) * (k + 1) + p) := by
      dsimp only [b₀]; push_cast; ring_nf; exact le_rfl
    have ih_b₀ := ih hx hb₀_lo hb₀_hi
    simp only [Nat.add_sub_cancel, lacunaryAuxH_at_zero hm (show k ≠ 0 by omega),
      lacunaryAuxH_at_zero hm (Nat.add_one_ne_zero k)] at hs_step
    linarith
private lemma hasSum_weightedCoeffSq_moebius_lacunary {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {a ρ : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (((m : ℝ) * (n + 1 : ℕ) + p) / (m + p)) *
      ‖taylorCoeffZero (fun w : ℂ ↦ (w + (a : ℂ)) / (1 + (a : ℂ) * w)) (n + 1)‖ ^ 2 *
        ρ ^ (2 * (n + 1))) (lacunaryAuxK m p (a ^ 2) (ρ ^ 2) * ρ ^ 2 / ((m : ℝ) + p)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  set q : ℝ := a ^ 2 * ρ ^ 2; have hq_nn : 0 ≤ q := by positivity
  have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hq_lt : q < 1 := by dsimp only [q]; nlinarith [sq_nonneg a, sq_nonneg ρ]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
  have hlin := (((hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hq_nn])).mul_left (m : ℝ)).add
    ((hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left ((m : ℝ) + p))).mul_left
    ((1 - a ^ 2) ^ 2 * ρ ^ 2 / ((m : ℝ) + p))
  have hval : (1 - a ^ 2) ^ 2 * ρ ^ 2 / ((m : ℝ) + p) *
      ((m : ℝ) * (q / (1 - q) ^ 2) + ((m : ℝ) + p) * (1 - q)⁻¹) =
      lacunaryAuxK m p (a ^ 2) (ρ ^ 2) * ρ ^ 2 / ((m : ℝ) + p) := by
    dsimp only [lacunaryAuxK, q]; field_simp [h1q, hmp_pos.ne']; ring
  rw [← hval]; refine hlin.congr_fun fun n ↦ ?_
  rw [norm_taylorCoeffZero_add_div_one_add_mul_of_one_le ha (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; dsimp only [q]
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, mul_pow (a ^ 2) (ρ ^ 2) n,
    ← pow_mul a 2 n, mul_comm 2 n, pow_mul a n 2, ← pow_mul ρ 2 n]; ring
private lemma lacunary_quad_le_auxH {m p s : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlo : ((m : ℝ) * ((s : ℝ) - 1) + p) / ((m : ℝ) * s + p) ≤ r ^ (2 * m))
    (hhi : r ^ (2 * m) ≤ ((m : ℝ) * s + p) / ((m : ℝ) * (s + 1) + p)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1) :
    (p : ℝ) * ‖F 0‖ ^ 2 + weightedCoeffSq (fun n ↦ (m * n + p : ℝ)) (r ^ m) F ≤
      lacunaryAuxH m p s (‖F 0‖ ^ 2) (r ^ (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  set ρ : ℝ := r ^ m; set b : ℝ := r ^ (2 * m); set a : ℝ := ‖F 0‖
  have hρ0 : 0 ≤ ρ := pow_nonneg hr0 m; have hρ1 : ρ < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hb_eq : ρ ^ 2 = b := by dsimp only [ρ, b]; rw [← pow_mul, mul_comm]
  have ha0 : 0 ≤ a := norm_nonneg _; have ha1 : a ≤ 1 := hF_le 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le ha1 with ha_eq | ha_lt
  · have hparseval := tsum_norm_taylorCoeffZero_sq_le_of_norm_le hF_diff hF_le
    have hsum_sq := summable_norm_taylorCoeffZero_sq_of_norm_le hF_diff hF_le
    rw [hsum_sq.tsum_eq_zero_add, taylorCoeffZero_zero] at hparseval
    have htail0 : ∑' n : ℕ, ‖taylorCoeffZero F (n + 1)‖ ^ 2 ≤ 0 := by
      have : ‖F 0‖ ^ 2 = 1 := by dsimp [a] at ha_eq; rw [ha_eq, one_pow]
      linarith
    have hcoeff0 : ∀ n : ℕ, taylorCoeffZero F (n + 1) = 0 := fun n ↦ by
      have hle := ((summable_nat_add_iff 1).mpr hsum_sq).le_tsum n fun _ _ ↦ sq_nonneg _
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans htail0) (sq_nonneg _)))
    rw [show weightedCoeffSq (fun n ↦ (m * n + p : ℝ)) ρ F = 0 by
      rw [weightedCoeffSq_def]; simp [hcoeff0], ha_eq, one_pow]
    dsimp only [lacunaryAuxH, lacunaryAuxK]; split_ifs <;> simp
  · obtain ⟨u, hu, hsub⟩ := exists_norm_eq_one_isSubordinate_add_div_one_add_mul hF_diff hF_le ha_lt
    let g_a : ℂ → ℂ := fun w ↦ (w + (a : ℂ)) / (1 + (a : ℂ) * w)
    have hga_diff : DifferentiableOn ℂ g_a (Metric.ball (0 : ℂ) 1) := by
      rw [show g_a = discMoebius (-(a : ℂ)) from funext fun z ↦
        (discMoebius_neg_ofReal a z).symm]
      exact differentiableOn_discMoebius (by simp [Real.norm_of_nonneg ha0, ha_lt])
    have hga_cn := hasSum_weightedCoeffSq_moebius_lacunary hm p ⟨ha0, ha_lt⟩ ⟨hρ0, hρ1⟩
    let c_norm : ℕ → ℝ := fun n ↦ ((m : ℝ) * n + p) / (m + p)
    have hw_u : weightedCoeffSq c_norm ρ (fun w ↦ u * F w) = weightedCoeffSq c_norm ρ F := by
      rw [weightedCoeffSq_def, weightedCoeffSq_def]
      exact tsum_congr fun _ ↦ by rw [norm_taylorCoeffZero_const_mul_of_norm_eq_one hu]
    have hle_cn := hw_u ▸ isSubordinate_weightedCoeffSq_lacunary_norm_le hm hρ0
      (hb_eq.symm ▸ hlo) (hb_eq.symm ▸ hhi) hsub hga_diff hga_cn.summable
    change weightedCoeffSq c_norm ρ F ≤ _ * weightedCoeffSq c_norm ρ g_a at hle_cn
    rw [weightedCoeffSq_def c_norm ρ g_a, hga_cn.tsum_eq, hb_eq] at hle_cn
    have hw_scale : weightedCoeffSq (fun n ↦ (m * n + p : ℝ)) ρ F =
        ((m : ℝ) + p) * weightedCoeffSq c_norm ρ F := by
      rw [weightedCoeffSq_def, weightedCoeffSq_def, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by dsimp only [c_norm]; field_simp [hmp_pos.ne']
    have hle_raw := hw_scale ▸ mul_le_mul_of_nonneg_left hle_cn hmp_pos.le
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · simp only [lacunaryAuxH, ite_true, one_mul] at hle_raw ⊢
      rw [mul_div_cancel₀ _ hmp_pos.ne'] at hle_raw; linarith
    · have hpow_b : ρ ^ (2 * s - 2) * b = b ^ s := by
        rw [← hb_eq, ← pow_add, show 2 * s - 2 + 2 = 2 * s by omega, pow_mul]
      simp only [lacunaryAuxH, show s ≠ 0 by omega, ite_false] at hle_raw ⊢
      rw [show ((m : ℝ) + p) * ((((m : ℝ) * s + p) / ((m : ℝ) + p) * ρ ^ (2 * s - 2)) *
          (lacunaryAuxK m p (a ^ 2) b * b / ((m : ℝ) + p))) =
          lacunaryAuxK m p (a ^ 2) b * (((m : ℝ) * s + p) / ((m : ℝ) + p)) * b ^ s by
        rw [← hpow_b]; field_simp [hmp_pos.ne']] at hle_raw
      linarith
/-- Sharp area functional bound `S_r f ≤ π (m s + p) r^{2(m s + p)} ‖f‖_∞^2` for bounded `(m, p)`-
lacunary holomorphic functions (`1 ≤ m`, `p ≤ m`, `0 < m * s + p`, `0 ≤ r`). -/
theorem discAreaFunctional_le_of_isLacunarySeries {m p s : ℕ} (hm : 1 ≤ m) (hpm : p ≤ m)
    (hms : 0 < m * s + p) {r : ℝ} (hr0 : 0 ≤ r)
    (hlo : ((m : ℝ) * ((s : ℝ) - 1) + p) / (m * s + p) ≤ r ^ (2 * m))
    (hhi : r ^ (2 * m) ≤ (m * s + p) / (m * (s + 1) + p)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hlac : IsLacunarySeries m p f) :
    discAreaFunctional r f ≤
      Real.pi * (m * s + p : ℝ) * r ^ (2 * (m * s + p)) * discSupNorm f ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpm_r : (p : ℝ) ≤ m := Nat.cast_le.mpr hpm
  have hb_s12 : r ^ (2 * m) ≤ ((s : ℝ) + 1) / ((s : ℝ) + 2) :=
    hhi.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
  have hr2m_lt : r ^ (2 * m) < 1 := hb_s12.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hr1 : r < 1 := by by_contra hge; push Not at hge; exact hr2m_lt.not_ge (one_le_pow₀ hge)
  refine discAreaFunctional_le_mul_discSupNorm_sq_of_unit hr1 hbdd fun c hc_le ↦ ?_
  let f₁ : ℂ → ℂ := fun z ↦ c * f z
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) 1) := hf.const_mul c
  obtain ⟨F, hF_diff, hF_coeff, _, hF_mod⟩ := (hlac.const_mul c).exists_compressed_series hm
    hf₁_diff
  have hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := hF_mod hc_le
  have hquad := lacunary_quad_le_auxH hm hr0 hr1 hlo hhi hF_diff hF_le
  have hx_mem : ‖F 0‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [norm_nonneg (F 0), hF_le 0 (mem_ball_self one_pos)]⟩
  have hmp_pos : (0 : ℝ) < (m : ℝ) + p := by positivity
  have hH_max : lacunaryAuxH m p s (‖F 0‖ ^ 2) (r ^ (2 * m)) ≤
      ((m : ℝ) * s + p) * (r ^ (2 * m)) ^ s := by
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · have hhi0 : r ^ (2 * m) ≤ (p : ℝ) / ((m : ℝ) + p) := by simpa using hhi
      simpa using lacunaryAuxH_zero_le_p hx_mem (pow_nonneg hr0 _) hr2m_lt
        (by linarith [(le_div_iff₀ hmp_pos).mp hhi0])
    · exact lacunaryAuxH_le_at_zero hm hs_pos hx_mem hlo hhi
  have harea_f₁ := (hlac.const_mul c).discAreaFunctional_eq hm hf₁_diff hF_coeff hr0 hr1
  rw [taylorCoeffZero_zero] at harea_f₁
  have hpow_r : r ^ (2 * p) * (r ^ (2 * m)) ^ s = r ^ (2 * (m * s + p)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [show discAreaFunctional r (fun z ↦ c * f z) = discAreaFunctional r f₁ from rfl, harea_f₁]
  exact (mul_le_mul_of_nonneg_left (hquad.trans hH_max) (by positivity)).trans_eq
    (by rw [← hpow_r]; ring)
/-- Denominator-cleared lacunary area bound covering `s = 0, p = 0` (`r = 0`) without division. -/
theorem discAreaFunctional_le_of_isLacunarySeries_mul {m p s : ℕ} (hm : 1 ≤ m) (hpm : p ≤ m)
    {r : ℝ} (hr0 : 0 ≤ r) (hlo : (m : ℝ) * ((s : ℝ) - 1) + p ≤ r ^ (2 * m) * (m * s + p))
    (hhi : r ^ (2 * m) * (m * ((s : ℝ) + 1) + p) ≤ m * s + p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hlac : IsLacunarySeries m p f) :
    discAreaFunctional r f ≤
      Real.pi * (m * s + p : ℝ) * r ^ (2 * (m * s + p)) * discSupNorm f ^ 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le (m * s + p)) with hzero | hms
  · obtain ⟨hms0, hp0⟩ := Nat.add_eq_zero_iff.mp hzero.symm
    have hs0 : s = 0 := (mul_eq_zero.mp hms0).resolve_left (by omega); subst hp0 hs0
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, mul_one] at hhi
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr2m_zero : r ^ (2 * m) = 0 := le_antisymm (by nlinarith) (pow_nonneg hr0 _)
    have hr_eq : r = 0 := by by_contra hr_ne; exact pow_ne_zero (2 * m) hr_ne hr2m_zero
    subst hr_eq; simp
  · have hms_pos : (0 : ℝ) < (m : ℝ) * s + p := by exact_mod_cast hms
    have hms1_pos : (0 : ℝ) < (m : ℝ) * ((s : ℝ) + 1) + p := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
    exact discAreaFunctional_le_of_isLacunarySeries hm hpm hms hr0
      ((div_le_iff₀ hms_pos).mpr hlo) ((le_div_iff₀ hms1_pos).mpr hhi) hf hbdd hlac
/-- Extremality of `z ↦ C * z ^ (m * s + p)` (`0 ≤ r < 1`) in the lacunary area bound. -/
theorem discAreaFunctional_lacunary_extremal (m p s : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (C : ℂ) : discAreaFunctional r (fun z ↦ C * z ^ (m * s + p)) =
      Real.pi * (m * s + p : ℝ) * r ^ (2 * (m * s + p)) *
        discSupNorm (fun z ↦ C * z ^ (m * s + p)) ^ 2 := by
  rw [discAreaFunctional_const_mul_pow hr0 hr1 C (m * s + p), discSupNorm_const_mul,
    discSupNorm_pow_eq_one, mul_one]; push_cast; ring
/-- Non-vacuity witness on `m = 2, p = 1, s = 2` at `r = (3 / 5) ^ (1 / 4)` via the non-monomial
odd bounded Möbius map `f(z) = z * (z ^ 2 + 1 / 2) / (1 + (1 / 2) * z ^ 2)`. -/
theorem discAreaFunctional_lacunary_moebius_witness :
    let f : ℂ → ℂ := fun z ↦ z * (z ^ 2 + (1 / 2 : ℂ)) / (1 + (1 / 2 : ℂ) * z ^ 2)
    let r : ℝ := (3 / 5 : ℝ) ^ (1 / 4 : ℝ)
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧
      IsLacunarySeries 2 1 f ∧ discSupNorm f = 1 ∧
      (¬ ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ 5) (Metric.ball (0 : ℂ) 1)) ∧
      discAreaFunctional r f ≤ Real.pi * 5 * r ^ 10 := by
  intro f r; have ha_lt : ‖(-(1 / 2 : ℂ))‖ < 1 := by norm_num
  have hf_moeb : ∀ z : ℂ, f z = z * discMoebius (-(1 / 2 : ℂ)) (z ^ 2) := fun z ↦ by
    dsimp only [f]; have h := discMoebius_neg_ofReal (1 / 2 : ℝ) (z ^ 2)
    push_cast at h; rw [h, mul_div_assoc]
  have hmaps_sq : Set.MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    rw [show f = fun z ↦ z * discMoebius (-(1 / 2 : ℂ)) (z ^ 2) from funext hf_moeb]
    exact differentiableOn_id.mul
      ((differentiableOn_discMoebius ha_lt).comp (differentiableOn_id.pow 2) hmaps_sq)
  have hf_mod : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦ by
    rw [hf_moeb, norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg (discMoebius (-(1 / 2 : ℂ)) (z ^ 2)),
      (mem_ball_zero_iff.mp hz).le,
      (mem_ball_zero_iff.mp (mapsTo_discMoebius_ball ha_lt (hmaps_sq hz))).le]
  have hbdd := bddAbove_norm_image_ball_of_forall_norm_le hf_mod
  have hlac : IsLacunarySeries 2 1 f := (isLacunarySeries_iff_exists_hasSum (by omega) 1
    hf_diff).mpr ⟨fun n ↦ if n = 0 then -(-(1 / 2 : ℂ)) else ((1 - ‖(-(1 / 2 : ℂ))‖ ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (-(1 / 2 : ℂ))) ^ (n - 1), fun z hz ↦ by
    rw [hf_moeb]; exact ((hasSum_discMoebius ha_lt (hmaps_sq hz)).mul_left z).congr_fun fun _ ↦ by
      rw [pow_add, pow_mul, pow_one]; ring⟩
  have hsup : discSupNorm f = 1 := by
    refine le_antisymm (discSupNorm_le hf_mod) ?_
    have htend : Tendsto (fun t : ℝ ↦ t * (t ^ 2 + 1 / 2) / (1 + 1 / 2 * t ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t * (t ^ 2 + 1 / 2) / (1 + 1 / 2 * t ^ 2)) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
    have hbound := norm_le_discSupNorm hbdd ht_mem
    rwa [show f (t : ℂ) = ((t * (t ^ 2 + 1 / 2) / (1 + 1 / 2 * t ^ 2) : ℝ) : ℂ) by
      dsimp only [f]; push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)] at hbound
  have hnot_mono : ¬ ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ 5) (Metric.ball (0 : ℂ) 1) := by
    rintro ⟨C, hC⟩
    have e1 := hC (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1)
    have e2 := hC (by rw [mem_ball_zero_iff]; norm_num : (1 / 3 : ℂ) ∈ Metric.ball 0 1)
    dsimp only [f] at e1 e2; norm_num at e1 e2
    rw [show C = 32 / 3 by linear_combination -32 * e1] at e2; norm_num at e2
  have hr4 : r ^ (2 * 2) = 3 / 5 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have harea := discAreaFunctional_le_of_isLacunarySeries (m := 2) (p := 1) (s := 2)
    (by omega) (by omega) (by omega) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) _)
    (by rw [hr4]; norm_num) (by rw [hr4]; norm_num) hf_diff hbdd hlac
  rw [hsup] at harea; norm_num at harea; exact ⟨hf_diff, hbdd, hlac, hsup, hnot_mono, harea⟩
end LacunaryArea

/-! ### 4. General Area Estimate, Erratum Refutation, and Sharp Extremals -/

section GeneralAreaAndExtremals
/-- Area functional bound `S_r f ≤ π s r^{2s} ‖f‖_∞^2` for arbitrary bounded holomorphic functions
on `Metric.ball 0 1` when `1 ≤ s`, `0 ≤ r`, and `(s - 1) / s ≤ r ^ 2 ≤ s / (s + 1)`. -/
theorem discAreaFunctional_le_pi_mul_pow_mul_discSupNorm_sq {s : ℕ} (hs : 1 ≤ s) {r : ℝ}
    (hr0 : 0 ≤ r) (hlo : ((s : ℝ) - 1) / s ≤ r ^ 2) (hhi : r ^ 2 ≤ (s : ℝ) / (s + 1)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional r f ≤ Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2 := by
  simpa using discAreaFunctional_le_of_isLacunarySeries (m := 1) (p := 0) (s := s) le_rfl
    (Nat.zero_le 1) (by omega) hr0 (by simpa using hlo) (by simpa using hhi) hf hbdd
    (isLacunarySeries_one_zero f)
/-- Refutation of closed-interval extremal uniqueness on `[(s - 1) / s, s / (s + 1)]`: at `s = 1`,
`r = √(1 / 2)`, `f(z) = z ^ 2` attains `π s r^{2s} ‖f‖_∞^2` yet is not of the form `C * z ^ 1`. -/
theorem not_forall_extremal_eq_const_mul_pow_on_Icc :
    ¬ ∀ (s : ℕ), 1 ≤ s → ∀ (r : ℝ), 0 ≤ r → ((s : ℝ) - 1) / s ≤ r ^ 2 →
      r ^ 2 ≤ (s : ℝ) / (s + 1) → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) →
      discAreaFunctional r f = Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2 →
      ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ s) (Metric.ball (0 : ℂ) 1) := by
  intro hall; let r : ℝ := Real.sqrt (1 / 2); have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have harea : discAreaFunctional r (fun z ↦ z ^ 2) =
      Real.pi * (1 : ℕ) * r ^ (2 * 1) * discSupNorm (fun z ↦ z ^ 2) ^ 2 := by
    rw [discSupNorm_pow_eq_one, show (fun z : ℂ ↦ z ^ 2) = fun z ↦ (1 : ℂ) * z ^ 2 by ext; simp,
      discAreaFunctional_const_mul_pow hr0 (by nlinarith) 1 2]
    norm_num; rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]; ring
  obtain ⟨C, hC⟩ := hall 1 le_rfl r hr0 (by rw [hr_sq]; norm_num) (by rw [hr_sq]; norm_num)
    (fun z ↦ z ^ 2) (by fun_prop) (bddAbove_norm_image_ball_pow 2) harea
  have e1 := hC (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1)
  have e2 := hC (by rw [mem_ball_zero_iff]; norm_num : (1 / 3 : ℂ) ∈ Metric.ball 0 1)
  dsimp only at e1 e2; norm_num at e1 e2
  rw [show C = 1 / 2 by linear_combination -2 * e1] at e2; norm_num at e2
private lemma nat_mul_pow_lt_of_lt {s : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hlo : ((s : ℝ) - 1) / s < b) {n : ℕ} (hn1 : 1 ≤ n) (hns : n < s) :
    (n : ℝ) * b ^ n < (s : ℝ) * b ^ s := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k < s → (k : ℝ) * b ^ k < ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) := by
    intro k _ hks; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv_le : (k : ℝ) / ((k : ℝ) + 1) ≤ ((s : ℝ) - 1) / s := by
      rw [div_le_div_iff₀ hk1_pos hs_pos]; linarith [show (k : ℝ) + 1 ≤ s by exact_mod_cast hks]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact (mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ hk1_pos).mp (hdiv_le.trans_lt hlo)] :
      (k : ℝ) < ((k : ℝ) + 1) * b) (pow_pos hb0 k)).trans_eq (by ring)
  have hchain : ∀ {m : ℕ}, n < m → m ≤ s → (n : ℝ) * b ^ n < (m : ℝ) * b ^ m := by
    intro m hnm hms; induction m, hnm using Nat.le_induction with
    | base => exact hstep n hn1 hms
    | succ d _ ih => exact (ih (by omega)).trans (hstep d (by omega) hms)
  exact hchain hns le_rfl
private lemma nat_mul_pow_lt_of_gt {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 < b)
    (hhi : b < (k : ℝ) / (k + 1)) {n : ℕ} (hkn : k < n) :
    (n : ℝ) * b ^ n < (k : ℝ) * b ^ k := by
  have hstep : ∀ m : ℕ, k ≤ m → ((m + 1 : ℕ) : ℝ) * b ^ (m + 1) < (m : ℝ) * b ^ m := by
    intro m hkm; have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv_le : (k : ℝ) / ((k : ℝ) + 1) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hm1_pos]
      linarith [show (k : ℝ) ≤ m from Nat.cast_le.mpr hkm]
    rw [pow_succ, Nat.cast_add, Nat.cast_one, show ((m : ℝ) + 1) * (b ^ m * b) =
      (((m : ℝ) + 1) * b) * b ^ m by ring]
    exact mul_lt_mul_of_pos_right (by linarith [(lt_div_iff₀ hm1_pos).mp (hhi.trans_le hdiv_le)])
      (pow_pos hb0 m)
  induction n, hkn using Nat.le_induction with
  | base => exact hstep k le_rfl
  | succ m _ ih => exact (hstep m (by omega)).trans ih
private lemma support_and_parseval_of_discAreaFunctional_eq {s : ℕ} (hs : 1 ≤ s) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    (heq : discAreaFunctional r f = Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2)
    (S : Finset ℕ) (hle : ∀ n : ℕ, (n : ℝ) * (r ^ 2) ^ n ≤ (s : ℝ) * (r ^ 2) ^ s)
    (hlt : ∀ n ∉ S, (n : ℝ) * (r ^ 2) ^ n < (s : ℝ) * (r ^ 2) ^ s) :
    (∀ n ∉ S, taylorCoeffZero f n = 0) ∧
      (∑ n ∈ S, ‖taylorCoeffZero f n‖ ^ 2 = discSupNorm f ^ 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ∑ n ∈ S, taylorCoeffZero f n * z ^ n) := by
  set b : ℝ := r ^ 2; set M : ℝ := discSupNorm f
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega); have hb0 : 0 < b := pow_pos hr0 2
  have hs_sq := summable_norm_taylorCoeffZero_sq_of_norm_le hf
    (fun _ hz ↦ norm_le_discSupNorm hbdd hz)
  have htsum_sq := tsum_norm_taylorCoeffZero_sq_le_of_norm_le hf
    (fun _ hz ↦ norm_le_discSupNorm hbdd hz)
  have hs_area : Summable (fun n : ℕ ↦ (n : ℝ) * b ^ n * ‖taylorCoeffZero f n‖ ^ 2) :=
    (summable_natCast_mul_norm_taylorCoeffZero_sq_mul_pow hf hr0.le hr1).congr fun n ↦ by
      dsimp only [b]; rw [← pow_mul]; ring
  have harea_eq : (∑' n : ℕ, (n : ℝ) * b ^ n * ‖taylorCoeffZero f n‖ ^ 2) =
      (s : ℝ) * b ^ s * M ^ 2 := by
    rw [discAreaFunctional_eq_pi_mul_tsum hf hr0.le hr1] at heq
    have hrew : (∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) =
        ∑' n : ℕ, (n : ℝ) * b ^ n * ‖taylorCoeffZero f n‖ ^ 2 :=
      tsum_congr fun n ↦ by dsimp only [b]; rw [← pow_mul]; ring
    rw [hrew, show r ^ (2 * s) = b ^ s by dsimp [b]; rw [pow_mul]] at heq
    exact mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
  let w : ℕ → ℝ := fun n ↦ ((s : ℝ) * b ^ s - (n : ℝ) * b ^ n) * ‖taylorCoeffZero f n‖ ^ 2
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ mul_nonneg (sub_nonneg.mpr (hle n)) (sq_nonneg _)
  have hw_sum : Summable w :=
    ((hs_sq.mul_left ((s : ℝ) * b ^ s)).sub hs_area).congr fun n ↦ by dsimp [w]; ring
  have hw_decomp : (∑' n : ℕ, w n) =
      (s : ℝ) * b ^ s * (∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2) - (s : ℝ) * b ^ s * M ^ 2 := by
    rw [← harea_eq, ← tsum_mul_left, ← (hs_sq.mul_left ((s : ℝ) * b ^ s)).tsum_sub hs_area]
    exact tsum_congr fun n ↦ by dsimp [w]; ring
  have hw_zero : ∑' n : ℕ, w n = 0 := le_antisymm
    (hw_decomp ▸ sub_nonpos.mpr (mul_le_mul_of_nonneg_left htsum_sq (by positivity)))
    (tsum_nonneg hw_nn)
  have hcoeff0 : ∀ n ∉ S, taylorCoeffZero f n = 0 := fun n hnS ↦ by
    have hwn0 := le_antisymm ((hw_sum.le_tsum n fun k _ ↦ hw_nn k).trans hw_zero.le) (hw_nn n)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hwn0).resolve_left (sub_pos.mpr (hlt n hnS)).ne'))
  have hparseval_eq : (∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2) = M ^ 2 := by
    nlinarith [hw_decomp, hw_zero, mul_pos hs_pos (pow_pos hb0 s)]
  refine ⟨hcoeff0, ?_, fun z hz ↦ (hasSum_taylorCoeffZero_mul_pow hf hz).unique
    (hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hcoeff0 n hn, zero_mul])⟩
  rw [← hparseval_eq, tsum_eq_sum fun n hn ↦ by simp [hcoeff0 n hn]]
/-- Sharp open-interval extremal characterization (`(s - 1) / s < r ^ 2 < s / (s + 1)`): equality
`S_r f = π s r^{2s} ‖f‖_∞^2` holds iff `f` agrees on `Metric.ball 0 1` with `z ↦ C * z ^ s`. -/
theorem discAreaFunctional_eq_pi_mul_pow_iff_of_mem_Ioo {s : ℕ} (hs : 1 ≤ s) {r : ℝ} (hr0 : 0 < r)
    (hlo : ((s : ℝ) - 1) / s < r ^ 2) (hhi : r ^ 2 < (s : ℝ) / (s + 1)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional r f = Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2 ↔
      ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ s) (Metric.ball (0 : ℂ) 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hr2_lt : r ^ 2 < 1 := hhi.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hr1 : r < 1 := by nlinarith
  have hb0 : 0 < r ^ 2 := pow_pos hr0 2
  have hstrict : ∀ n : ℕ, n ≠ s → (n : ℝ) * (r ^ 2) ^ n < (s : ℝ) * (r ^ 2) ^ s := fun n hns ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp only [Nat.cast_zero, zero_mul]; exact mul_pos hs_pos (pow_pos hb0 s)
    · exact (lt_or_gt_of_ne hns).elim (nat_mul_pow_lt_of_lt hb0 hlo hn_pos)
        (nat_mul_pow_lt_of_gt hs hb0 hhi)
  refine ⟨fun heq ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨_, _, hf_sum⟩ := support_and_parseval_of_discAreaFunctional_eq hs hr0 hr1 hf hbdd heq
      {s} (fun n ↦ if h : n = s then h ▸ le_rfl else (hstrict n h).le)
      (fun n hn ↦ hstrict n (Finset.mem_singleton.not.mp hn))
    exact ⟨taylorCoeffZero f s, fun z hz ↦ by simpa using hf_sum z hz⟩
  · rw [discAreaFunctional_congr hr1.le hC, discSupNorm_congr hC]
    simpa using discAreaFunctional_lacunary_extremal 1 0 s hr0.le hr1 C
/-- Sharp right-endpoint extremal characterization (`r ^ 2 = s / (s + 1)`): equality holds iff `f`
agrees on `Metric.ball 0 1` with either `z ↦ C * z ^ s` or `z ↦ C * z ^ (s + 1)`. -/
theorem discAreaFunctional_eq_pi_mul_pow_iff_at_right_endpoint {s : ℕ} (hs : 1 ≤ s) {r : ℝ}
    (hr0 : 0 ≤ r) (hr_eq : r ^ 2 = (s : ℝ) / (s + 1)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional r f = Real.pi * (s : ℝ) * r ^ (2 * s) * discSupNorm f ^ 2 ↔
      (∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ s) (Metric.ball (0 : ℂ) 1)) ∨
        (∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ (s + 1)) (Metric.ball (0 : ℂ) 1)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hb0 : 0 < r ^ 2 := by rw [hr_eq]; positivity
  have hr_pos : 0 < r := by nlinarith
  have hr2_lt : r ^ 2 < 1 := by rw [hr_eq, div_lt_one hs1_pos]; linarith
  have hr1 : r < 1 := by nlinarith
  refine ⟨fun heq ↦ ?_, ?_⟩
  · set b : ℝ := r ^ 2
    have hbs_eq : ((s + 1 : ℕ) : ℝ) * b ^ (s + 1) = (s : ℝ) * b ^ s := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one, show ((s : ℝ) + 1) * (b ^ s * b) =
        (((s : ℝ) + 1) * b) * b ^ s by ring,
        show ((s : ℝ) + 1) * b = s by rw [hr_eq]; field_simp [hs1_pos.ne']]
    have hlo_s : ((s : ℝ) - 1) / s < b := by rw [hr_eq, div_lt_div_iff₀ hs_pos hs1_pos]; nlinarith
    have hhi_s1 : b < ((s + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) + 1) := by
      rw [hr_eq]; push_cast; rw [div_lt_div_iff₀ hs1_pos (by positivity)]; nlinarith
    have hstrict : ∀ n : ℕ, n ≠ s → n ≠ s + 1 → (n : ℝ) * b ^ n < (s : ℝ) * b ^ s := by
      intro n hns _
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp only [Nat.cast_zero, zero_mul]; exact mul_pos hs_pos (pow_pos hb0 s)
      · exact (lt_or_gt_of_ne hns).elim (nat_mul_pow_lt_of_lt hb0 hlo_s hn_pos)
          fun _ ↦ (nat_mul_pow_lt_of_gt (by omega) hb0 hhi_s1 (by omega)).trans_eq hbs_eq
    obtain ⟨_, hsq_sum, hf_two⟩ := support_and_parseval_of_discAreaFunctional_eq hs hr_pos hr1
      hf hbdd heq {s, s + 1}
      (fun n ↦ if h1 : n = s then h1 ▸ le_rfl else if h2 : n = s + 1 then h2 ▸ hbs_eq.le
        else (hstrict n h1 h2).le)
      (fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact hstrict n hn.1 hn.2)
    rw [Finset.sum_pair (by omega : s ≠ s + 1)] at hsq_sum
    have hf_pair : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = taylorCoeffZero f s * z ^ s + taylorCoeffZero f (s + 1) * z ^ (s + 1) :=
      fun z hz ↦ by rw [hf_two z hz, Finset.sum_pair (by omega : s ≠ s + 1)]
    set c₀ : ℂ := taylorCoeffZero f s; set c₁ : ℂ := taylorCoeffZero f (s + 1)
    by_cases hc₀ : c₀ = 0
    · exact Or.inr ⟨c₁, fun z hz ↦ by simp [hf_pair z hz, hc₀]⟩
    · by_cases hc₁ : c₁ = 0
      · exact Or.inl ⟨c₀, fun z hz ↦ by simp [hf_pair z hz, hc₁]⟩
      · exfalso
        have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
        have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
        set u : ℂ := (c₀ / (‖c₀‖ : ℂ)) * ((‖c₁‖ : ℂ) / c₁) with hu_def
        have hu_norm : ‖u‖ = 1 := by
          rw [hu_def, norm_mul, norm_div, norm_div, norm_real, norm_real,
            Real.norm_of_nonneg hc₀_pos.le, Real.norm_of_nonneg hc₁_pos.le,
            div_self hc₀_pos.ne', div_self hc₁_pos.ne', mul_one]
        have hc₁u : c₁ * u = ((‖c₁‖ / ‖c₀‖ : ℝ) : ℂ) * c₀ := by
          rw [hu_def]; push_cast
          calc c₁ * ((c₀ / (‖c₀‖ : ℂ)) * ((‖c₁‖ : ℂ) / c₁))
              = ((‖c₁‖ : ℂ) / (‖c₀‖ : ℂ)) * c₀ * (c₁ / c₁) := by ring
            _ = ((‖c₁‖ : ℂ) / (‖c₀‖ : ℂ)) * c₀ := by rw [div_self hc₁, mul_one]
        have htend : Tendsto (fun ρ : ℝ ↦ ‖c₀‖ * ρ ^ s + ‖c₁‖ * ρ ^ (s + 1))
            (𝓝[<] (1 : ℝ)) (𝓝 (‖c₀‖ + ‖c₁‖)) := by
          have hcont : Continuous (fun ρ : ℝ ↦ ‖c₀‖ * ρ ^ s + ‖c₁‖ * ρ ^ (s + 1)) := by fun_prop
          simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
        have hsum_le : ‖c₀‖ + ‖c₁‖ ≤ discSupNorm f := by
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
          have hz_mem : (ρ : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, hu_norm,
              mul_one]; exact hρ1
          have hval : f ((ρ : ℂ) * u) =
              (((ρ ^ s + (‖c₁‖ / ‖c₀‖) * ρ ^ (s + 1) : ℝ)) : ℂ) * (c₀ * u ^ s) := by
            rw [hf_pair _ hz_mem, mul_pow (ρ : ℂ) u s, mul_pow (ρ : ℂ) u (s + 1), pow_succ u s]
            calc c₀ * ((ρ : ℂ) ^ s * u ^ s) + c₁ * ((ρ : ℂ) ^ (s + 1) * (u ^ s * u))
                = (ρ : ℂ) ^ s * (c₀ * u ^ s) + (c₁ * u) * (ρ : ℂ) ^ (s + 1) * u ^ s := by ring
              _ = (((ρ ^ s + (‖c₁‖ / ‖c₀‖) * ρ ^ (s + 1) : ℝ)) : ℂ) * (c₀ * u ^ s) := by
                  rw [hc₁u]; push_cast; ring
          have hbound := norm_le_discSupNorm hbdd hz_mem
          rw [hval, norm_mul, norm_mul, norm_pow, hu_norm, one_pow, mul_one, norm_real,
            Real.norm_of_nonneg (by positivity)] at hbound
          linarith [show (ρ ^ s + ‖c₁‖ / ‖c₀‖ * ρ ^ (s + 1)) * ‖c₀‖ =
            ‖c₀‖ * ρ ^ s + ‖c₁‖ * ρ ^ (s + 1) by field_simp [hc₀_pos.ne']]
        nlinarith [mul_pos hc₀_pos hc₁_pos]
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · rw [discAreaFunctional_congr hr1.le hC, discSupNorm_congr hC]
      simpa using discAreaFunctional_lacunary_extremal 1 0 s hr0 hr1 C
    · rw [discAreaFunctional_congr hr1.le hC, discSupNorm_congr hC,
        discAreaFunctional_const_mul_pow hr0 hr1 C (s + 1), discSupNorm_const_mul,
        discSupNorm_pow_eq_one, mul_one, show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, hr_eq]
      push_cast; field_simp [hs1_pos.ne']
end GeneralAreaAndExtremals

/-! ### 5. Bohr-Type Area Inequality (`r ≤ 3^{-1/6}`), Sharpness, and Extremals -/

section BohrArea
private lemma three_rpow_neg_sixth_pow_six : ((3 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 6 = (1 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
private lemma three_rpow_neg_sixth_pos : 0 < (3 : ℝ) ^ (-(1 / 6 : ℝ)) :=
  Real.rpow_pos_of_pos (by norm_num) _
private lemma three_rpow_neg_sixth_sq_mem_Ioo :
    ((3 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 ∈ Set.Ioo (2 / 3 : ℝ) (3 / 4) := by
  set r₀ : ℝ := (3 : ℝ) ^ (-(1 / 6 : ℝ))
  have hr₀6 : (r₀ ^ 2) ^ 3 = 1 / 3 := by rw [← pow_mul]; exact three_rpow_neg_sixth_pow_six
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hpow := pow_le_pow_left₀ (sq_nonneg r₀) hle 3; rw [hr₀6] at hpow; norm_num at hpow
  · by_contra hge; push Not at hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 3; rw [hr₀6] at hpow; norm_num at hpow
private lemma discAreaFunctional_le_max_mul {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (3 : ℝ) ^ (-(1 / 6 : ℝ))) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional r f ≤ max (8 / 9 : ℝ) (3 * r ^ 6) * (Real.pi * discSupNorm f ^ 2) := by
  have hr6_le : r ^ 6 ≤ 1 / 3 := (pow_le_pow_left₀ hr0 hr 6).trans_eq three_rpow_neg_sixth_pow_six
  have hpiM_nn : 0 ≤ Real.pi * discSupNorm f ^ 2 := by positivity
  rcases le_total (r ^ 2) (1 / 2 : ℝ) with hb1 | hb1
  · have h1 := discAreaFunctional_le_pi_mul_pow_mul_discSupNorm_sq (s := 1) le_rfl hr0
      (by norm_num; positivity) (by norm_num; exact hb1) hf hbdd
    have hle : r ^ 2 ≤ max (8 / 9 : ℝ) (3 * r ^ 6) :=
      (hb1.trans (by norm_num : (1 / 2 : ℝ) ≤ 8 / 9)).trans (le_max_left _ _)
    norm_num at h1; nlinarith [mul_le_mul_of_nonneg_right hle hpiM_nn]
  · rcases le_total (r ^ 2) (2 / 3 : ℝ) with hb2 | hb2
    · have h2 := discAreaFunctional_le_pi_mul_pow_mul_discSupNorm_sq (s := 2) (by omega) hr0
        (by norm_num; exact hb1) (by norm_num; exact hb2) hf hbdd
      have h2r4 : 2 * r ^ 4 ≤ max (8 / 9 : ℝ) (3 * r ^ 6) := by
        have : (r ^ 2) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg r) hb2 2
        exact (by nlinarith : 2 * r ^ 4 ≤ (8 / 9 : ℝ)).trans (le_max_left _ _)
      norm_num at h2; nlinarith [mul_le_mul_of_nonneg_right h2r4 hpiM_nn]
    · have hb3 : r ^ 2 ≤ 3 / 4 := by
        by_contra hgt; push Not at hgt
        have hpow : (3 / 4 : ℝ) ^ 3 ≤ (r ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hgt.le 3
        rw [← pow_mul] at hpow; norm_num at hpow; linarith
      have h3 := discAreaFunctional_le_pi_mul_pow_mul_discSupNorm_sq (s := 3) (by omega) hr0
        (by norm_num; exact hb2) (by norm_num; exact hb3) hf hbdd
      norm_num at h3
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right (8 / 9 : ℝ) (3 * r ^ 6)) hpiM_nn]
/-- Bohr-type area inequality `S_r f ≤ π ‖f‖_∞^2` for bounded holomorphic functions on `0 ≤ r` and
`r ≤ 3 ^ (-(1 / 6))`. -/
theorem discAreaFunctional_le_pi_mul_discSupNorm_sq {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (3 : ℝ) ^ (-(1 / 6 : ℝ))) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional r f ≤ Real.pi * discSupNorm f ^ 2 := by
  have hr6_le : r ^ 6 ≤ 1 / 3 := (pow_le_pow_left₀ hr0 hr 6).trans_eq three_rpow_neg_sixth_pow_six
  exact (discAreaFunctional_le_max_mul hr0 hr hf hbdd).trans
    (mul_le_of_le_one_left (by positivity) (max_le (by norm_num) (by linarith)))
/-- Sharpness of `3 ^ (-(1 / 6))`: for `r ∈ (3 ^ (-(1 / 6)), 1)`, `f(z) = z ^ 3` satisfies
`π * discSupNorm f ^ 2 < discAreaFunctional r f`. -/
theorem exists_discAreaFunctional_gt_pi_mul_discSupNorm_sq {r : ℝ}
    (hr : r ∈ Set.Ioo ((3 : ℝ) ^ (-(1 / 6 : ℝ))) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧
      Real.pi * discSupNorm f ^ 2 < discAreaFunctional r f := by
  have hr0_pos : 0 < (3 : ℝ) ^ (-(1 / 6 : ℝ)) := three_rpow_neg_sixth_pos
  have hr6_gt : (1 / 3 : ℝ) < r ^ 6 := by
    rw [← three_rpow_neg_sixth_pow_six]; exact pow_lt_pow_left₀ hr.1 hr0_pos.le (by omega)
  refine ⟨fun z ↦ z ^ 3, by fun_prop, bddAbove_norm_image_ball_pow 3, ?_⟩
  rw [discSupNorm_pow_eq_one, show (fun z : ℂ ↦ z ^ 3) = fun z ↦ (1 : ℂ) * z ^ 3 by ext; simp,
    discAreaFunctional_const_mul_pow (hr0_pos.trans hr.1).le hr.2 1 3]
  norm_num; nlinarith [Real.pi_pos]
/-- At the critical radius `r = 3 ^ (-(1 / 6))`, `S_r f = π ‖f‖_∞^2` holds iff `f` agrees on
`Metric.ball 0 1` with `z ↦ C * z ^ 3` for some `C : ℂ`. -/
theorem discAreaFunctional_eq_pi_mul_discSupNorm_sq_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) :
    discAreaFunctional ((3 : ℝ) ^ (-(1 / 6 : ℝ))) f = Real.pi * discSupNorm f ^ 2 ↔
      ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ 3) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hlo, hhi⟩ := three_rpow_neg_sixth_sq_mem_Ioo
  rw [show Real.pi * discSupNorm f ^ 2 =
      Real.pi * (3 : ℕ) * ((3 : ℝ) ^ (-(1 / 6 : ℝ))) ^ (2 * 3) * discSupNorm f ^ 2 by
    rw [show 2 * 3 = 6 from rfl, three_rpow_neg_sixth_pow_six, Nat.cast_ofNat]; ring]
  exact discAreaFunctional_eq_pi_mul_pow_iff_of_mem_Ioo (s := 3) (by omega)
    three_rpow_neg_sixth_pos (by norm_num; exact hlo) (by norm_num; exact hhi) hf hbdd
/-- Across `r ∈ [0, 3 ^ (-(1 / 6))]`, equality `S_r f = π ‖f‖_∞^2` forces `f` to agree on
`Metric.ball 0 1` with `z ↦ C * z ^ 3` (`C = 0` when `r < 3 ^ (-(1 / 6))`). -/
theorem exists_eqOn_const_mul_pow_three_of_discAreaFunctional_eq {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) ((3 : ℝ) ^ (-(1 / 6 : ℝ)))) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    (heq : discAreaFunctional r f = Real.pi * discSupNorm f ^ 2) :
    ∃ C : ℂ, Set.EqOn f (fun z ↦ C * z ^ 3) (Metric.ball (0 : ℂ) 1) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · exact (discAreaFunctional_eq_pi_mul_discSupNorm_sq_iff hf hbdd).mp heq
  · have hr6_lt : r ^ 6 < 1 / 3 := by
      rw [← three_rpow_neg_sixth_pow_six]; exact pow_lt_pow_left₀ hr_lt hr.1 (by omega)
    have hmax_lt : max (8 / 9 : ℝ) (3 * r ^ 6) < 1 := max_lt (by norm_num) (by linarith)
    have hle := discAreaFunctional_le_max_mul hr.1 hr_lt.le hf hbdd; rw [heq] at hle
    have hM0 : discSupNorm f = 0 := by
      by_contra hne
      have hpos : 0 < Real.pi * discSupNorm f ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hne)
      linarith [mul_lt_of_lt_one_left hpos hmax_lt]
    exact ⟨0, fun z hz ↦ by simpa using eqOn_zero_of_discSupNorm_eq_zero hbdd hM0 hz⟩
end BohrArea

end Papers.arxiv_2503_16313
