module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_11910.AlgebraicIdentities
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Worked Examples: Example 2 (Cotangent Series, Cosecant Integral, and Divergence)

Formalizes Section 3, Example 2 (Equations (19)–(20)) of `arXiv:2512.11910v1`:

- `example2_cotangent_series`: the partial-fraction expansion
  `π / tan(π x) = 1 / x + ∑' k : ℕ+, (1 / (x - k) + 1 / (x + k))` for `x ∉ ℤ`.
- `example2_truncated_map_eq` & `example2_truncated_reduction`: finite symmetric pole
  truncation `u_N(x) = x - ∑_{j=0}^{2N} 1 / (x - (j - N))` and its `m = 1` reduction
  `∫ x, x * F (u_N(x)) = ∫ x, x * F x`.
- `example2_csch_integral_eq`: evaluation `∫_{0}^{∞} x * Real.csch x dx = π^2 / 4` (Eq. (20)).
- `example2_not_integrableOn`: non-integrability of `x * Real.csch (x - π / tan(π x))` on
  `(0, ∞)` due to the interior zero `r₀ ∈ (1/4, 1/2)` of `x - π / tan(π x)`.
- `example2_alpha_one_diverges` & `example2_second_moment_not_integrableOn`: divergence of
  `α_1` and of second-moment integrals `∫_{0}^{∞} x^2 * F (x - π / tan(π x)) dx`.

## Main declarations

- `Papers.«arxiv-2512.11910».example2_cotangent_series`: cotangent partial-fraction series.
- `Papers.«arxiv-2512.11910».example2_truncated_reduction`: degree-1 finite-truncation identity.
- `Papers.«arxiv-2512.11910».example2_truncated_map_eq`: finite-pole sum identity.
- `Papers.«arxiv-2512.11910».example2_csch_integral_eq`: `∫_0^∞ x * Real.csch x dx = π^2 / 4`.
- `Papers.«arxiv-2512.11910».example2_not_integrableOn`: non-integrability of `I_2` on `(0, ∞)`.
- `Papers.«arxiv-2512.11910».example2_alpha_one_diverges`: divergence of `α_1` and positive poles.
- `Papers.«arxiv-2512.11910».example2_second_moment_not_integrableOn`: second-moment divergence.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 3, Example 2
  (`EIMT.tex:88–94`, Equations (19)–(20)).

## Source discrepancies

- In Equation (19) (`EIMT.tex:89–94`), the integral `I_2 = ∫_0^∞ x csch(x - π / tan(π x)) dx`
  fails to be Lebesgue-integrable near the interior zeros of `x - π / tan(π x)`
  (`example2_not_integrableOn`), and because `α_1` and the positive-pole sum diverge
  (`example2_alpha_one_diverges`), second-moment integrands `x^2 F(x - π / tan(π x))` also diverge
  on `(0, ∞)` (`example2_second_moment_not_integrableOn`).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

/-- **Example 2 cotangent partial-fraction series (`EIMT.tex:91`, Equation (20a))**:
For every non-integer real `x`, the symmetric series `∑_{k=1}^∞ (1 / (x - k) + 1 / (x + k))`
converges to `π / tan(π x) - 1 / x`, so
`π / tan(π x) = 1 / x + ∑' k : ℕ+, (1 / (x - k) + 1 / (x + k))`. -/
theorem example2_cotangent_series {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    HasSum (fun k : ℕ+ => (1 : ℝ) / (x - (k : ℝ)) + 1 / (x + (k : ℝ)))
        (Real.pi / Real.tan (Real.pi * x) - 1 / x) ∧
      Real.pi / Real.tan (Real.pi * x) =
        1 / x + ∑' k : ℕ+, ((1 : ℝ) / (x - (k : ℝ)) + 1 / (x + (k : ℝ))) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨k, hk⟩
    exact hx k (Complex.ofReal_injective hk.symm)
  have hcot := _root_.cot_series_rep hz
  let f : ℕ+ → ℝ := fun k => 1 / (x - (k : ℝ)) + 1 / (x + (k : ℝ))
  have hsum_nat : Summable (fun n : ℕ => ((f (Equiv.pnatEquivNat.symm n) : ℝ) : ℂ)) := by
    simpa [f, _root_.cotTerm] using _root_.summable_cotTerm hz
  have hsum_c : Summable (fun k : ℕ+ => ((f k : ℝ) : ℂ)) :=
    (Equiv.pnatEquivNat.symm.summable_iff).mp hsum_nat
  have hcot_lhs : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) =
      ((Real.pi / Real.tan (Real.pi * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      Real.tan_eq_sin_div_cos, mul_div_assoc', div_div_eq_mul_div]
  have hsum_eq : (∑' k : ℕ+, ((f k : ℝ) : ℂ)) =
      ∑' n : ℕ+, ((1 : ℂ) / ((x : ℂ) - n) + 1 / ((x : ℂ) + n)) := by
    congr 1; ext k; simp [f]
  have htsum_eq : (∑' k : ℕ+, ((f k : ℝ) : ℂ)) =
      ((Real.pi / Real.tan (Real.pi * x) - 1 / x : ℝ) : ℂ) := by
    rw [hcot_lhs, ← hsum_eq, ← Complex.ofReal_one, ← Complex.ofReal_div] at hcot
    rw [Complex.ofReal_sub]
    exact eq_sub_iff_add_eq'.mpr hcot.symm
  have hhas_c : HasSum (fun k : ℕ+ => ((f k : ℝ) : ℂ))
      ((Real.pi / Real.tan (Real.pi * x) - 1 / x : ℝ) : ℂ) :=
    htsum_eq ▸ hsum_c.hasSum
  have hhas_r : HasSum f (Real.pi / Real.tan (Real.pi * x) - 1 / x) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hhas_c
  refine ⟨hhas_r, ?_⟩
  linarith [hhas_r.tsum_eq]

/-- **Example 2 (finite truncation, Equations (12) & (19))**:
For every `N : ℕ`, the symmetric pole truncation `u_N(x) = x - ∑_{j=0}^{2N} 1 / (x - (j - N))`
of `x - π / tan(π x)` satisfies the degree-1 identity `∫ x, x * F (u_N(x)) = ∫ x, x * F x`
whenever `x ↦ x * F (u_N(x))` is integrable on `ℝ` (for instance, `F(y) = y * Real.exp (-y^2)`).
For the singular kernel `F(y) = Real.csch y` (where `x * Real.csch (u_N(x))` has simple poles
at the zeros of `u_N` and is non-integrable), see `ExampleTwoPV.lean` for the Cauchy principal
value evaluation. -/
theorem example2_truncated_reduction (N : ℕ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ =>
      x * F (glasserMap (2 * N + 1) (fun _ => 1) (fun j : Fin (2 * N + 1) => (j : ℝ) - N) x))) :
    ∫ x : ℝ,
      x * F (glasserMap (2 * N + 1) (fun _ => 1) (fun j : Fin (2 * N + 1) => (j : ℝ) - N) x) =
      ∫ x : ℝ, x * F x :=
  glasser_integral_deg_one (fun _ => zero_le_one) hF

private lemma sum_truncated_cot_poles (N : ℕ) (x : ℝ) :
    (∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - ((j : ℝ) - N))) =
      1 / x + ∑ k ∈ Finset.Icc 1 N, (1 / (x - k) + 1 / (x + k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (∑ j : Fin (2 * (N + 1) + 1),
        (1 : ℝ) / (x - ((j : ℝ) - ((N + 1 : ℕ) : ℝ)))) =
        (1 : ℝ) / (x - ((0 : ℝ) - ((N + 1 : ℕ) : ℝ))) +
          (∑ j : Fin (2 * N + 1),
            (1 : ℝ) / (x - (((j : ℝ) + 1) - ((N + 1 : ℕ) : ℝ)))) +
          (1 : ℝ) / (x - ((2 * (N : ℝ) + 2) - ((N + 1 : ℕ) : ℝ))) := by
      have hcast : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
      have hcong : (∑ j : Fin (2 * (N + 1) + 1),
          (1 : ℝ) / (x - ((j : ℝ) - ((N + 1 : ℕ) : ℝ)))) =
          ∑ j : Fin ((2 * N + 1) + 1 + 1),
            (1 : ℝ) / (x - ((j : ℝ) - ((N + 1 : ℕ) : ℝ))) := by
        simpa only [Fin.val_cast] using Fin.sum_congr' (fun j : Fin ((2 * N + 1) + 1 + 1) =>
          (1 : ℝ) / (x - ((j : ℝ) - ((N + 1 : ℕ) : ℝ)))) hcast
      rw [hcong, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hmid : (∑ j : Fin (2 * N + 1),
        (1 : ℝ) / (x - (((j : ℝ) + 1) - ((N + 1 : ℕ) : ℝ)))) =
        ∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - ((j : ℝ) - N)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring_nf
    rw [hsplit, hmid, ih,
      show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext k; simp; omega,
      Finset.sum_insert (by simp)]
    push_cast
    have h0 : (1 : ℝ) / (x - ((0 : ℝ) - ((N : ℝ) + 1))) = 1 / (x + ((N : ℝ) + 1)) := by
      congr 1; ring
    have htop : (1 : ℝ) / (x - ((2 * (N : ℝ) + 2) - ((N : ℝ) + 1))) =
        1 / (x - ((N : ℝ) + 1)) := by
      congr 1; ring
    rw [h0, htop]
    ring

/-- **Example 2 finite-pole sum identity (`EIMT.tex:89–92`)**:
The `(2 * N + 1)`-pole Glasser map `glasserMap (2 * N + 1) (fun _ => 1) (fun j => j - N) x`
coincides with `x - (1 / x + ∑ k ∈ Finset.Icc 1 N, (1 / (x - k) + 1 / (x + k)))`. -/
theorem example2_truncated_map_eq (N : ℕ) (x : ℝ) :
    glasserMap (2 * N + 1) (fun _ => 1) (fun j : Fin (2 * N + 1) => (j : ℝ) - N) x =
      x - (1 / x + ∑ k ∈ Finset.Icc 1 N, (1 / (x - k) + 1 / (x + k))) := by
  rw [glasserMap_apply, sum_truncated_cot_poles]

private lemma sum_range_two_mul_inv_sq (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ)) ^ 2)) +
      (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) =
      ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / ((n : ℝ) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    push_cast
    ring

private lemma hasSum_odd_inv_sq :
    HasSum (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 8) := by
  have hzeta := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ)) ^ 2)) (Real.pi ^ 2 / 24) := by
    have hmul := hzeta.mul_left (1 / 4 : ℝ)
    convert hmul using 1
    · ext k; ring
    · ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).mpr ?_
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩)
  have htot : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / ((n : ℝ) ^ 2))
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hzeta.tendsto_sum_nat.comp h2N
  have hev : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ)) ^ 2))
      atTop (𝓝 (Real.pi ^ 2 / 24)) :=
    heven.tendsto_sum_nat
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range (2 * N), (1 : ℝ) / ((n : ℝ) ^ 2)) -
        (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ)) ^ 2)))
      atTop (𝓝 (Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24)) :=
    htot.sub hev
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) =
      fun N : ℕ =>
        (∑ n ∈ Finset.range (2 * N), (1 : ℝ) / ((n : ℝ) ^ 2)) -
          (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * (k : ℝ)) ^ 2)) := by
    ext N; linarith [sum_range_two_mul_inv_sq N]
  rw [heq, show Real.pi ^ 2 / 8 = Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 by ring]
  exact hdiff

/-- **Example 2 evaluation (Equation (20) of `EIMT.tex`)**:
`∫_{x ∈ (0, ∞)} x * Real.csch x = π^2 / 4`. -/
theorem example2_csch_integral_eq :
    (∫ x : ℝ in Ioi 0, x * Real.csch x) = Real.pi ^ 2 / 4 := by
  simp_rw [Real.csch_def]
  let F : ℕ → ℝ → ℝ := fun k x => 2 * (x * Real.exp (-((2 * (k : ℝ) + 1) * x)))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k => by
    have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-((2 * (k : ℝ) + 1) * x))) (Ioi 0) := by
      simpa [pow_one] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1
        (by positivity : 0 < 2 * (k : ℝ) + 1)
    exact h1.const_mul 2
  have hF_eval : ∀ k : ℕ, ∫ x : ℝ in Ioi 0, ‖F k x‖ = 2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have hc : 0 < 2 * (k : ℝ) + 1 := by positivity
    have hnonneg : ∀ x ∈ Ioi (0 : ℝ), ‖F k x‖ = F k x := fun x hx =>
      Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le))
    rw [setIntegral_congr_fun measurableSet_Ioi hnonneg]
    have htau := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hc
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at htau
    dsimp [F]
    rw [integral_const_mul, htau]
  have hF_sum : Summable (fun k : ℕ => ∫ x : ℝ in Ioi 0, ‖F k x‖) := by
    simp_rw [hF_eval]
    exact hasSum_odd_inv_sq.summable.mul_left 2
  have htsum := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi 0)) hF_int hF_sum
  have hpointwise : ∀ x ∈ Ioi (0 : ℝ), ∑' k : ℕ, F k x = x * (Real.sinh x)⁻¹ := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hr : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : HasSum (fun k : ℕ => (Real.exp (-2 * x)) ^ k) (1 - Real.exp (-2 * x))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.exp_pos _).le hr
    have hterm : ∀ k : ℕ, F k x = (2 * x * Real.exp (-x)) * (Real.exp (-2 * x)) ^ k := by
      intro k; dsimp [F]; rw [← Real.exp_nat_mul, mul_assoc (2 * x), ← Real.exp_add]
      rw [show -x + (k : ℝ) * (-2 * x) = -((2 * (k : ℝ) + 1) * x) by ring]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, hgeom.tsum_eq, Real.sinh_eq]
    have hexp_ne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    have hsinh_ne : Real.exp x - Real.exp (-x) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by linarith)))
    have h1m_ne : 1 - Real.exp (-2 * x) ≠ 0 := ne_of_gt (sub_pos.mpr hr)
    rw [Real.exp_neg, show Real.exp (-2 * x) = (Real.exp x)⁻¹ ^ 2 by
      rw [show -2 * x = -(2 * x) by ring, Real.exp_neg,
        show 2 * x = ((2 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul, inv_pow]]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpointwise] at htsum
  rw [← htsum]
  have htsum_val : ∀ k : ℕ, ∫ x : ℝ in Ioi 0, F k x = 2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    rw [← hF_eval k]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact (Real.norm_of_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le))).symm
  simp_rw [htsum_val, tsum_mul_left, hasSum_odd_inv_sq.tsum_eq]
  ring

private noncomputable def cotShift (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) + t - Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)

private lemma sub_pi_div_tan_eq_cotShift (k : ℕ) (x : ℝ) :
    x - Real.pi / Real.tan (Real.pi * x) = cotShift k (x - k) := by
  have htan : Real.tan (Real.pi * x) = Real.tan (Real.pi * (x - k)) := by
    have harg : Real.pi * x = Real.pi * (x - k) + (k : ℤ) * Real.pi := by push_cast; ring
    rw [harg, Real.tan_add_int_mul_pi]
  rw [htan, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
  simp only [cotShift]
  ring

private lemma sin_pi_mul_pos_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])

private lemma hasDerivAt_cotShift (k : ℕ) {t : ℝ} (ht : Real.sin (Real.pi * t) ≠ 0) :
    HasDerivAt (cotShift k) (1 + Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2) t := by
  have harg : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t := (Real.hasDerivAt_cos _).comp t harg
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
      (Real.cos (Real.pi * t) * Real.pi) t := (Real.hasDerivAt_sin _).comp t harg
  have hquot := (hcos.const_mul Real.pi).div hsin ht
  have hmain := ((hasDerivAt_const t (k : ℝ)).add (hasDerivAt_id t)).sub hquot
  refine hmain.congr_deriv ?_
  have htrig : Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.pi * t)
  field_simp
  have hpi : Real.pi ^ 2 * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) =
      Real.pi ^ 2 := by rw [htrig, mul_one]
  linarith

private lemma continuousOn_cotShift (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (cotShift k) (Icc a b) := fun _ ht =>
  (hasDerivAt_cotShift k (ne_of_gt (sin_pi_mul_pos_of_mem_Ioo
    (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)))).continuousAt.continuousWithinAt

private lemma strictMonoOn_cotShift (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    StrictMonoOn (cotShift k) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_cotShift k ha hb) fun t ht => ?_
  have ht_mem : t ∈ Icc a b := interior_subset ht
  have hsin : Real.sin (Real.pi * t) ≠ 0 :=
    ne_of_gt (sin_pi_mul_pos_of_mem_Ioo (lt_of_lt_of_le ha ht_mem.1) (lt_of_le_of_lt ht_mem.2 hb))
  rw [(hasDerivAt_cotShift k hsin).deriv]
  positivity

private lemma cotShift_sub_le_mul (k : ℕ) {a b C : ℝ} (ha : 0 < a) (hb : b < 1)
    (hC : ∀ t ∈ Icc a b, 1 + Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hle : t₁ ≤ t₂) :
    cotShift k t₂ - cotShift k t₁ ≤ C * (t₂ - t₁) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (continuousOn_cotShift k ha hb) ?_ ?_
    t₁ ht₁ t₂ ht₂ hle
  · intro t ht
    have ht_mem : t ∈ Icc a b := interior_subset ht
    have hsin : Real.sin (Real.pi * t) ≠ 0 :=
      ne_of_gt (sin_pi_mul_pos_of_mem_Ioo (lt_of_lt_of_le ha ht_mem.1) (lt_of_le_of_lt ht_mem.2 hb))
    exact (hasDerivAt_cotShift k hsin).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem : t ∈ Icc a b := interior_subset ht
    have hsin : Real.sin (Real.pi * t) ≠ 0 :=
      ne_of_gt (sin_pi_mul_pos_of_mem_Ioo (lt_of_lt_of_le ha ht_mem.1) (lt_of_le_of_lt ht_mem.2 hb))
    rw [(hasDerivAt_cotShift k hsin).deriv]
    exact hC t ht_mem

private lemma sinh_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.sinh y ≤ 2 * y := by
  have hle : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → deriv Real.sinh t ≤ 2 := by
    intro t ht
    rw [(Real.hasDerivAt_sinh t).deriv, Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    linarith [Real.exp_one_lt_d9]
  have hmvt := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (fun t ht => hle t (interior_subset ht)) 0 (left_mem_Icc.mpr zero_le_one) y ⟨hy0, hy1⟩ hy0
  simpa using hmvt

private lemma setIntegral_Ioc_ge_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf_int : IntegrableOn f (Ioc a b)) (hf_ge : ∀ x ∈ Ioc a b, c ≤ f x) :
    c * (b - a) ≤ ∫ x in Ioc a b, f x := by
  have hc_int : IntegrableOn (fun _ : ℝ => c) (Ioc a b) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hle := setIntegral_mono_on hc_int hf_int measurableSet_Ioc hf_ge
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at hle
  linarith

/-- **Example 2 non-integrability (`EIMT.tex:89–94`)**:
The integrand `x * Real.csch (x - Real.pi / Real.tan (Real.pi * x))` fails to be
Lebesgue-integrable on `(0, ∞)` because `x - π / tan(π x)` has a simple interior zero
`r₀ ∈ (1/4, 1/2)`. -/
theorem example2_not_integrableOn :
    ¬ IntegrableOn (fun x : ℝ => x * Real.csch (x - Real.pi / Real.tan (Real.pi * x)))
      (Ioi 0) := by
  simp_rw [Real.csch_def]
  intro hint
  let f : ℝ → ℝ := fun x => x * (Real.sinh (x - Real.pi / Real.tan (Real.pi * x)))⁻¹
  have hcont : ContinuousOn (cotShift 0) (Icc (1 / 4 : ℝ) (1 / 2)) :=
    continuousOn_cotShift 0 (by norm_num) (by norm_num)
  have hmono : StrictMonoOn (cotShift 0) (Icc (1 / 4 : ℝ) (1 / 2)) :=
    strictMonoOn_cotShift 0 (by norm_num) (by norm_num)
  have hderiv_le : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2),
      1 + Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 ≤ 1 + 2 * Real.pi ^ 2 := by
    intro t ht
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi * t) := by
      have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi * (1 / 4))
        (y := Real.pi * t) (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ht.2])
        (by nlinarith [Real.pi_pos, ht.1])
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hle
      exact hle
    have hsq_ge : 1 / 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
      have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hdiv : Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 ≤ Real.pi ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hsq_ge
    linarith
  have hv_lo : cotShift 0 (1 / 4) < 0 := by
    simp only [cotShift, Nat.cast_zero, zero_add,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [mul_div_assoc, div_self (by positivity), mul_one]
    linarith [Real.pi_gt_three]
  have hv_hi : 0 < cotShift 0 (1 / 2) := by
    simp only [cotShift, Nat.cast_zero, zero_add,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, sub_zero]
    norm_num
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hcont ⟨hv_lo.le, hv_hi.le⟩
  have hr₀_gt : 1 / 4 < r₀ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) hr₀_mem.1] at hr₀_eq; linarith
  have hr₀_lt : r₀ < 1 / 2 := by
    by_contra hle
    rw [le_antisymm hr₀_mem.2 (not_lt.mp hle)] at hr₀_eq; linarith
  let M : ℝ := 1 + 2 * Real.pi ^ 2
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2 - r₀) (1 / M)
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos one_pos hM_pos)
  let c : ℝ := (8 * M)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hsub_Ioi : Ioc r₀ (r₀ + δ) ⊆ Ioi 0 := fun x hx =>
    lt_trans (by linarith [hr₀_gt]) hx.1
  have hf_int_Ioc : IntegrableOn f (Ioc r₀ (r₀ + δ)) := hint.mono_set hsub_Ioi
  have hf_bound : ∀ x ∈ Ioc r₀ (r₀ + δ), 0 ≤ f x ∧ c / (x - r₀) ≤ f x := by
    intro x hx
    have hx_mem : x ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
      have : δ ≤ 1 / 2 - r₀ := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hu_pos : 0 < cotShift 0 x := hr₀_eq ▸ hmono hr₀_mem hx_mem hx.1
    have hu_le : cotShift 0 x ≤ M * (x - r₀) := by
      have h := cotShift_sub_le_mul 0 (by norm_num) (by norm_num) hderiv_le
        hr₀_mem hx_mem (le_of_lt hx.1)
      rwa [hr₀_eq, sub_zero] at h
    have hu_le_one : cotShift 0 x ≤ 1 := by
      have h1 : x - r₀ ≤ 1 / M := le_trans (by linarith [hx.2]) (min_le_right _ _)
      have h2 : M * (x - r₀) ≤ M * (1 / M) := mul_le_mul_of_nonneg_left h1 hM_pos.le
      rw [mul_one_div_cancel (ne_of_gt hM_pos)] at h2
      linarith
    have hsinh_pos : 0 < Real.sinh (cotShift 0 x) := Real.sinh_pos_iff.mpr hu_pos
    have hsinh_le : Real.sinh (cotShift 0 x) ≤ 2 * M * (x - r₀) := by
      have hs := sinh_le_two_mul hu_pos.le hu_le_one; linarith
    have hf_eq : f x = x * (Real.sinh (cotShift 0 x))⁻¹ := by
      dsimp [f]; rw [sub_pi_div_tan_eq_cotShift 0 x, Nat.cast_zero, sub_zero]
    rw [hf_eq]
    refine ⟨mul_nonneg (by linarith [hx_mem.1]) (inv_nonneg.mpr hsinh_pos.le), ?_⟩
    have hinv : (2 * M * (x - r₀))⁻¹ ≤ (Real.sinh (cotShift 0 x))⁻¹ :=
      inv_anti₀ hsinh_pos hsinh_le
    have hxr : 0 < x - r₀ := sub_pos.mpr hx.1
    have hmul : (1 / 4 : ℝ) * (2 * M * (x - r₀))⁻¹ ≤ x * (Real.sinh (cotShift 0 x))⁻¹ :=
      mul_le_mul (by linarith [hx.1]) hinv (by positivity) (by linarith [hx_mem.1])
    have hceq : c / (x - r₀) = (1 / 4 : ℝ) * (2 * M * (x - r₀))⁻¹ := by
      dsimp [c]; field_simp; ring
    linarith
  have hdyadic : ∀ N : ℕ,
      (N : ℝ) * (c / 2) ≤ ∫ x in Ioc (r₀ + δ * (1 / 2 : ℝ) ^ N) (r₀ + δ), f x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      let a0 : ℝ := r₀ + δ * (1 / 2 : ℝ) ^ (N + 1)
      let a1 : ℝ := r₀ + δ * (1 / 2 : ℝ) ^ N
      have hpow_lt : (1 / 2 : ℝ) ^ (N + 1) < (1 / 2 : ℝ) ^ N := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N]
      have ha0_lt_a1 : a0 < a1 := by dsimp [a0, a1]; nlinarith
      have ha1_le : a1 ≤ r₀ + δ := by
        dsimp [a1]; have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have ha0_gt : r₀ < a0 := by
        dsimp [a0]; have : 0 < δ * (1 / 2 : ℝ) ^ (N + 1) := mul_pos hδ_pos (by positivity)
        linarith
      have hsub1 : Ioc a0 a1 ⊆ Ioc r₀ (r₀ + δ) := fun x hx =>
        ⟨lt_trans ha0_gt hx.1, le_trans hx.2 ha1_le⟩
      have hsub2 : Ioc a1 (r₀ + δ) ⊆ Ioc r₀ (r₀ + δ) := fun x hx =>
        ⟨lt_trans (lt_trans ha0_gt ha0_lt_a1) hx.1, hx.2⟩
      have hshell : c / 2 ≤ ∫ x in Ioc a0 a1, f x := by
        have hge : ∀ x ∈ Ioc a0 a1, c / (δ * (1 / 2 : ℝ) ^ N) ≤ f x := by
          intro x hx
          have hx_mem := hsub1 hx
          have hxr : 0 < x - r₀ := sub_pos.mpr hx_mem.1
          have hxr_le : x - r₀ ≤ δ * (1 / 2 : ℝ) ^ N := by
            have := hx.2; dsimp [a1] at this; linarith
          exact le_trans (div_le_div_of_nonneg_left hc_pos.le hxr hxr_le) (hf_bound x hx_mem).2
        have hint_shell := setIntegral_Ioc_ge_const ha0_lt_a1.le (hf_int_Ioc.mono_set hsub1) hge
        have hcalc : c / (δ * (1 / 2 : ℝ) ^ N) * (a1 - a0) = c / 2 := by
          dsimp [a0, a1]
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          have hpow_ne : (1 / 2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
          rw [pow_succ]; field_simp; ring
        rwa [hcalc] at hint_shell
      have hsplit : ∫ x in Ioc a0 (r₀ + δ), f x =
          (∫ x in Ioc a0 a1, f x) + ∫ x in Ioc a1 (r₀ + δ), f x := by
        rw [← Ioc_union_Ioc_eq_Ioc ha0_lt_a1.le ha1_le]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf_int_Ioc.mono_set hsub1) (hf_int_Ioc.mono_set hsub2)
      change ((N + 1 : ℕ) : ℝ) * (c / 2) ≤ ∫ x in Ioc a0 (r₀ + δ), f x
      rw [hsplit]; push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x in Ioc r₀ (r₀ + δ), f x) / (c / 2))
  have hle_tot : ∫ x in Ioc (r₀ + δ * (1 / 2 : ℝ) ^ N) (r₀ + δ), f x ≤
      ∫ x in Ioc r₀ (r₀ + δ), f x := by
    refine setIntegral_mono_set hf_int_Ioc ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hf_bound x hx).1
    · refine Filter.Eventually.of_forall fun x hx => ?_
      have : 0 < δ * (1 / 2 : ℝ) ^ N := mul_pos hδ_pos (by positivity)
      exact ⟨by linarith [hx.1], hx.2⟩
  have hN_mul : ∫ x in Ioc r₀ (r₀ + δ), f x < (N : ℝ) * (c / 2) :=
    (div_lt_iff₀ (half_pos hc_pos)).mp hN
  linarith [hdyadic N]

/-- **Example 2 coefficient divergence (`EIMT.tex:94`)**:
Both the total residue weight `α_1` of the `(2 * N + 1)`-pole truncation and the positive-pole
sum `∑_{k=1}^N k` diverge to `+∞` as `N → ∞`. -/
theorem example2_alpha_one_diverges :
    Tendsto (fun N : ℕ => glasserCoeffAlpha (2 * N + 1) (fun _ => 1) 1) atTop atTop ∧
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (k : ℝ)) atTop atTop := by
  refine ⟨?_, ?_⟩
  · have heq : (fun N : ℕ => glasserCoeffAlpha (2 * N + 1) (fun _ => 1) 1) =
        fun N : ℕ => 2 * (N : ℝ) + 1 := by
      ext N; rw [glasserCoeffAlpha_one]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  · refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt B
    refine ⟨max M 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right M 1).trans hN
    have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left M 1).trans hN)
    have hle : (N : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) :=
      Finset.single_le_sum (fun k _ => Nat.cast_nonneg k) (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)
    linarith

/-- **Example 2 second-moment non-integrability (`EIMT.tex:94`)**:
For any continuous nonnegative `F : ℝ → ℝ` with `0 < ∫ y, F y`, the second-moment integrand
`x^2 * F (x - π / tan(π x))` fails to be integrable on `(0, ∞)`. -/
theorem example2_second_moment_not_integrableOn {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ y, 0 ≤ F y) (hF_pos : 0 < ∫ y : ℝ, F y) :
    ¬ IntegrableOn (fun x : ℝ => x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x))) (Ioi 0) := by
  intro hint
  have hex_pos : ∃ y₀ : ℝ, 0 < F y₀ := by
    by_contra hle; push Not at hle
    have hzero : F = 0 := funext fun y => le_antisymm (hle y) (hF_nn y)
    rw [hzero] at hF_pos; simp at hF_pos
  obtain ⟨y₀, hy₀_pos⟩ := hex_pos
  obtain ⟨δF, hδF_pos, hδF⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (F y₀ / 2)
    (half_pos hy₀_pos)
  let ε : ℝ := δF / 2
  have hε_pos : 0 < ε := half_pos hδF_pos
  let cF : ℝ := F y₀ / 2
  have hcF_pos : 0 < cF := half_pos hy₀_pos
  have hF_band : ∀ y ∈ Icc (y₀ - ε) (y₀ + ε), cF ≤ F y := by
    intro y hy
    have hdist : dist y y₀ < δF := by
      rw [Real.dist_eq, abs_lt]; dsimp [ε] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdiff := hδF hdist
    rw [Real.dist_eq, abs_lt] at hdiff; dsimp [cF]; linarith [hdiff.1]
  let K₀ : ℕ := Nat.ceil (2 * |y₀| + 2 * ε + 10)
  let c₀ : ℝ := 2 * cF * ε / (1 + 4 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hstep : ∀ k : ℕ, K₀ ≤ k → ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 / 4 ∧
      c₀ ≤ ∫ x in Ioc ((k : ℝ) + t₁) ((k : ℝ) + t₂),
        x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) := by
    intro k hk
    have hk_ge : 2 * |y₀| + 2 * ε + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hk_pos : (0 : ℝ) < k := by linarith [abs_nonneg y₀]
    let a : ℝ := 1 / (8 * (k : ℝ))
    have ha_pos : 0 < a := by positivity
    have ha_lt : a < 1 / 4 := by
      dsimp [a]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg y₀]
    have hcont : ContinuousOn (cotShift k) (Icc a (1 / 4)) :=
      continuousOn_cotShift k ha_pos (by norm_num)
    have hmono : StrictMonoOn (cotShift k) (Icc a (1 / 4)) :=
      strictMonoOn_cotShift k ha_pos (by norm_num)
    have hsin_bounds : ∀ t ∈ Icc a (1 / 4),
        2 * t ≤ Real.sin (Real.pi * t) ∧ Real.sin (Real.pi * t) ≤ Real.pi * t := by
      intro t ht
      have hpi0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le (le_trans ha_pos.le ht.1)
      have hpi2 : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht.2]
      refine ⟨?_, Real.sin_le hpi0⟩
      have h := Real.mul_le_sin hpi0 hpi2
      have hmul : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      linarith
    have hcos_ge : ∀ t ∈ Icc a (1 / 4), (1 / 2 : ℝ) ≤ Real.cos (Real.pi * t) := by
      intro t ht
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (le_trans ha_pos.le ht.1))
          (by nlinarith [Real.pi_pos, Real.pi_gt_three]) (by nlinarith [Real.pi_pos, ht.2])
      rw [Real.cos_pi_div_four] at h1
      have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    have hv_lo : cotShift k a ≤ y₀ - ε := by
      have ha_mem : a ∈ Icc a (1 / 4) := ⟨le_rfl, ha_lt.le⟩
      have hsin_pos : 0 < Real.sin (Real.pi * a) :=
        sin_pi_mul_pos_of_mem_Ioo ha_pos (by linarith)
      have hquot : 4 * (k : ℝ) ≤ Real.pi * Real.cos (Real.pi * a) / Real.sin (Real.pi * a) := by
        have h1 : Real.pi * (1 / 2) ≤ Real.pi * Real.cos (Real.pi * a) :=
          mul_le_mul_of_nonneg_left (hcos_ge a ha_mem) Real.pi_pos.le
        have h2 : Real.pi * (1 / 2) / (Real.pi * a) ≤
            Real.pi * Real.cos (Real.pi * a) / Real.sin (Real.pi * a) :=
          le_trans (div_le_div_of_nonneg_left (by positivity) hsin_pos (hsin_bounds a ha_mem).2)
            (div_le_div_of_nonneg_right h1 hsin_pos.le)
        have hcalc : Real.pi * (1 / 2) / (Real.pi * a) = 4 * (k : ℝ) := by
          dsimp [a]; field_simp; norm_num
        linarith
      have hy0_abs : -|y₀| ≤ y₀ := neg_abs_le y₀
      dsimp [cotShift]; linarith
    have hv_hi : y₀ + ε < cotShift k (1 / 4) := by
      have hval : cotShift k (1 / 4) = (k : ℝ) + 1 / 4 - Real.pi := by
        simp only [cotShift, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        rw [mul_div_assoc, div_self (by positivity), mul_one]
      have hy0_abs : y₀ ≤ |y₀| := le_abs_self y₀
      linarith [Real.pi_lt_four]
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc ha_lt.le hcont ⟨hv_lo, by linarith⟩
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ha_lt.le hcont ⟨by linarith, hv_hi.le⟩
    have ht₁_lt_t₂ : t₁ < t₂ := by
      by_contra hle; have hval := hmono.monotoneOn ht₂_mem ht₁_mem (not_lt.mp hle); linarith
    have ht₂_lt_quarter : t₂ < 1 / 4 :=
      lt_of_le_of_ne ht₂_mem.2 fun h => by rw [h] at ht₂_eq; linarith
    have hderiv_band : ∀ t ∈ Icc t₁ t₂,
        1 + Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 ≤ (1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2 := by
      intro t ht
      have ht_mem : t ∈ Icc a (1 / 4) :=
        ⟨le_trans ht₁_mem.1 ht.1, le_trans ht.2 ht₂_mem.2⟩
      have hvt_ge : y₀ - ε ≤ cotShift k t := ht₁_eq ▸ hmono.monotoneOn ht₁_mem ht_mem ht.1
      have hsin_pos : 0 < Real.sin (Real.pi * t) :=
        sin_pi_mul_pos_of_mem_Ioo (lt_of_lt_of_le ha_pos ht_mem.1) (by linarith [ht_mem.2])
      have hquot_ge : 1 / (2 * t) ≤
          Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := by
        have h1 : Real.pi * (1 / 2) ≤ Real.pi * Real.cos (Real.pi * t) :=
          mul_le_mul_of_nonneg_left (hcos_ge t ht_mem) Real.pi_pos.le
        have h2 : Real.pi * (1 / 2) / (Real.pi * t) ≤
            Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) :=
          le_trans (div_le_div_of_nonneg_left (by positivity) hsin_pos (hsin_bounds t ht_mem).2)
            (div_le_div_of_nonneg_right h1 hsin_pos.le)
        have hcalc : Real.pi * (1 / 2) / (Real.pi * t) = 1 / (2 * t) := by field_simp
        linarith
      have hquot_le : Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ 2 * (k : ℝ) := by
        have hdef : Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) =
            (k : ℝ) + t - cotShift k t := by dsimp [cotShift]; ring
        have hy0_abs : -|y₀| ≤ y₀ := neg_abs_le y₀
        linarith [ht_mem.2]
      have ht_ge : 1 / (4 * (k : ℝ)) ≤ t := by
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_mem.1
        have hinv : 1 / (2 * t) ≤ 2 * (k : ℝ) := le_trans hquot_ge hquot_le
        have hmul : 1 ≤ 4 * (k : ℝ) * t := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp hinv; linarith
        exact (div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr (by linarith)
      have hsin_ge : 1 / (2 * (k : ℝ)) ≤ Real.sin (Real.pi * t) := by
        have h2t : 1 / (2 * (k : ℝ)) ≤ 2 * t := by
          have hcalc : (1 / (2 * (k : ℝ))) = 2 * (1 / (4 * (k : ℝ))) := by ring
          linarith
        linarith [(hsin_bounds t ht_mem).1]
      have hsq_ge : 1 / (4 * (k : ℝ) ^ 2) ≤ Real.sin (Real.pi * t) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hsin_ge 2
        have hcalc : (1 / (2 * (k : ℝ))) ^ 2 = 1 / (4 * (k : ℝ) ^ 2) := by ring
        linarith
      have hdiv_le : Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
        have h := div_le_div_of_nonneg_left (sq_nonneg Real.pi) (by positivity) hsq_ge
        have hcalc : Real.pi ^ 2 / (1 / (4 * (k : ℝ) ^ 2)) = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
          field_simp
        linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [abs_nonneg y₀]
      nlinarith
    have hmvt : 2 * ε ≤ (1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2 * (t₂ - t₁) := by
      have h := cotShift_sub_le_mul k (lt_of_lt_of_le ha_pos ht₁_mem.1)
        (by linarith [ht₂_mem.2]) hderiv_band (left_mem_Icc.mpr ht₁_lt_t₂.le)
        (right_mem_Icc.mpr ht₁_lt_t₂.le) ht₁_lt_t₂.le
      rw [ht₂_eq, ht₁_eq] at h; linarith
    have hwidth : 2 * ε / ((1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2) ≤ t₂ - t₁ :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨t₁, t₂, lt_of_lt_of_le ha_pos ht₁_mem.1, ht₁_lt_t₂, ht₂_lt_quarter, ?_⟩
    have hsub : Ioc ((k : ℝ) + t₁) ((k : ℝ) + t₂) ⊆ Ioi 0 := fun x hx =>
      lt_trans (by linarith [lt_of_lt_of_le ha_pos ht₁_mem.1]) hx.1
    have hge : ∀ x ∈ Ioc ((k : ℝ) + t₁) ((k : ℝ) + t₂),
        (k : ℝ) ^ 2 * cF ≤ x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) := by
      intro x hx
      have ht_mem : x - k ∈ Icc a (1 / 4) :=
        ⟨le_trans ht₁_mem.1 (by linarith [hx.1]), le_trans (by linarith [hx.2]) ht₂_mem.2⟩
      have hcot_mem : cotShift k (x - k) ∈ Icc (y₀ - ε) (y₀ + ε) := by
        rw [← ht₁_eq, ← ht₂_eq]
        exact ⟨hmono.monotoneOn ht₁_mem ht_mem (by linarith [hx.1]),
          hmono.monotoneOn ht_mem ht₂_mem (by linarith [hx.2])⟩
      rw [sub_pi_div_tan_eq_cotShift k x]
      have hx_ge : (k : ℝ) ≤ x := by linarith [hx.1, lt_of_lt_of_le ha_pos ht₁_mem.1]
      exact mul_le_mul (pow_le_pow_left₀ hk_pos.le hx_ge 2)
        (hF_band (cotShift k (x - k)) hcot_mem) hcF_pos.le (sq_nonneg x)
    have hint_k := setIntegral_Ioc_ge_const (by linarith) (hint.mono_set hsub) hge
    have hcalc2 : c₀ ≤ (k : ℝ) ^ 2 * cF * (2 * ε / ((1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2)) := by
      dsimp [c₀]; have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk_pos)
      field_simp; rfl
    have hmul : (k : ℝ) ^ 2 * cF * (2 * ε / ((1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2)) ≤
        (k : ℝ) ^ 2 * cF * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_left hwidth (by positivity)
    linarith
  choose t₁ t₂ ht₁_pos ht₁_lt ht₂_lt hint_k using hstep
  let A : ℕ → Set ℝ := fun k =>
    if hk : K₀ ≤ k then Ioc ((k : ℝ) + t₁ k hk) ((k : ℝ) + t₂ k hk) else ∅
  obtain ⟨M, hM⟩ := exists_nat_gt ((∫ x in Ioi (0 : ℝ),
    x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x))) / c₀)
  let S : Finset ℕ := Finset.Ico K₀ (K₀ + M)
  have hS_sub : ∀ k ∈ S, A k ⊆ Ioi 0 := fun k hk => by
    have hhk : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
    dsimp [A]; rw [dite_eq_left hhk]
    exact fun x hx => lt_trans (by have := ht₁_pos k hhk; positivity) hx.1
  have hS_meas : ∀ k ∈ S, MeasurableSet (A k) := fun k hk => by
    have hhk : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
    dsimp [A]; rw [dite_eq_left hhk]; exact measurableSet_Ioc
  have hS_disj : Set.Pairwise (S : Set ℕ) fun i j => Disjoint (A i) (A j) := by
    intro i hi j hj hij
    have hi0 : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
    have hj0 : K₀ ≤ j := (Finset.mem_Ico.mp hj).1
    dsimp [A]; rw [dite_eq_left hi0, dite_eq_left hj0]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Ioc_disjoint_Ioc_of_le ?_
      have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [ht₂_lt i hi0, ht₁_pos j hj0]
    · refine (Ioc_disjoint_Ioc_of_le ?_).symm
      have hji_le : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [ht₂_lt j hj0, ht₁_pos i hi0]
  have hS_int : ∀ k ∈ S,
      IntegrableOn (fun x : ℝ => x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x))) (A k) :=
    fun k hk => hint.mono_set (hS_sub k hk)
  have hunion_eq : ∫ x in ⋃ k ∈ S, A k,
      x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) =
      ∑ k ∈ S, ∫ x in A k, x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) :=
    integral_biUnion_finset S hS_meas hS_disj hS_int
  have hunion_le : ∫ x in ⋃ k ∈ S, A k,
      x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) ≤
      ∫ x in Ioi (0 : ℝ), x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) := by
    refine setIntegral_mono_set hint ?_ ?_
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (hF_nn _)
    · exact Filter.Eventually.of_forall fun x hx => iUnion₂_subset hS_sub hx
  have hsum_ge : (M : ℝ) * c₀ ≤
      ∑ k ∈ S, ∫ x in A k, x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) := by
    have hterm : ∀ k ∈ S,
        c₀ ≤ ∫ x in A k, x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) := fun k hk => by
      have hhk : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
      dsimp [A]; rw [dite_eq_left hhk]; exact hint_k k hhk
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, S, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul] at hsum
    exact hsum
  have hM_mul : ∫ x in Ioi (0 : ℝ),
      x ^ 2 * F (x - Real.pi / Real.tan (Real.pi * x)) < (M : ℝ) * c₀ :=
    (div_lt_iff₀ hc₀_pos).mp hM
  linarith

end

end Papers.arxiv_2512_11910
