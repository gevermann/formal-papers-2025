module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.FirstOrderSoliton
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Inner Rescaling, Two-Term Laurent Matching, and Pole-Shift Cancellation

This module formalizes the inner variable rescaling around complex singularities of `q₀`, the
leading-order inner equation and nonlinearity, the two-term outer-to-inner Laurent matching, and
the `O(ε)` pole-shift cancellation from Section 3 (lines 336–339) and Section 5.2 (lines 656–671)
of Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `innerRescaledQ`, `innerRescaledQPrinted`: exact inner rescaling `q̂(η) = ε q(z_s + ε η)`
  (line 661) and printed rescaling `q̂_printed(η) = q(z_s + ε η) / ε` (line 336).
- `tendsto_innerRescaledQ_q0C`, `tendsto_sq_mul_innerRescaledQPrinted_q0C`: convergence of
  `ε q₀(z_s + ε η)` to `-i √2 β / η` and `ε⁻²` blowup of the printed `q / ε` normalization.
- `iteratedDeriv_inner_rescaled`, `inner_nnnTruncated_rescaling`: exact inner derivative
  rescaling pulling out `ε⁻³` around `\eqref{e:innereq3}` with `q̂³`.
- `inner_leading_cube_vs_abs_discrepancy`: verification that `q̂₀(η) = -i √2 β / η` solves
  `c₁ q̂₀'' + q̂₀³ = 0`, whereas `c₁ q̂₀'' + |q̂₀|² q̂₀ ≠ 0` along `ℝ \ {0}` (line 338).
- `outer_twoTerm_inner_laurent_isBigO`: two-term outer-to-inner Laurent matching of
  `ε (q₀ + ε² q₁)(z_s + ε η)` to `O(ε²)` (lines 658–663).
- `inner_shift_leading_pole_cancellation`, `inner_shift_pole_cancellation`,
  `inner_shift_twoTerm_not_isBigO_sq`: exact `O(ε)` pole-shift cancellation under
  `η = η̂ + (π i / (48 β³)) (1 + 16 μ) ε` on `-i √2 β / η + ε π (1 + 16 μ) / (24 β² √2 η²)`,
  together with the shifted `O(ε / η̂⁴)` residual coming from `1 / η³` in the two-term truncation.
- `inner_printed_expansion_discrepancy`: disproof of both discrepancies in line 663 (the omitted
  `1 + 16 μ` factor in the `η⁻³` term and the `η` denominator in the `O(ε)` term).

## Source correspondence

- `Main_ArXiv.tex`, Section 3 (lines 336–339) and Section 5.2
  (lines 656–671).

## Formalization notes

- In `Main_ArXiv.tex` lines 336–338, the inner rescaling is printed as `q̂ = q / ε` (whereas line
  661 uses `q̂ = ε q`) and the inner cubic nonlinearity is printed as `|q̂|² q̂` rather than `q̂³`.
- In `Main_ArXiv.tex` line 663, the two-term inner Laurent expansion omits `(1 + 16 μ)` on the
  `η⁻³` term and writes `η` instead of `η²` in the denominator of the `O(ε)` term.
- In `Main_ArXiv.tex` line 670, truncating the outer series at `q₀ + ε² q₁` leaves an uncanceled
  `O(ε / η̂⁴)` term from shifting `η⁻³` (which is only canceled once `ε⁴ q₂` is included, or
  when `μ = -1 / 16`).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Exact inner variable rescaling `q̂(η) = ε q(z_s + ε η)` around a complex singularity `z_s`
(line 661). -/
noncomputable def innerRescaledQ (q : ℂ → ℂ) (zs ε η : ℂ) : ℂ :=
  ε * q (zs + ε * η)

/-- Printed inner variable rescaling `q̂_printed(η) = q(z_s + ε η) / ε` from line 336. -/
noncomputable def innerRescaledQPrinted (q : ℂ → ℂ) (zs ε η : ℂ) : ℂ :=
  q (zs + ε * η) / ε

theorem innerRescaledQ_apply (q : ℂ → ℂ) (zs ε η : ℂ) :
    innerRescaledQ q zs ε η = ε * q (zs + ε * η) := by
  rfl

theorem innerRescaledQPrinted_apply (q : ℂ → ℂ) (zs ε η : ℂ) :
    innerRescaledQPrinted q zs ε η = q (zs + ε * η) / ε := by
  rfl

/-- Under the exact inner rescaling `q̂(η) = ε q(z_s + ε η)` (line 661), the leading-order
solution `q₀` converges as `ε → 0` (`ε ≠ 0`) to `-i √2 β / η` for every `η ≠ 0`. -/
theorem tendsto_innerRescaledQ_q0C {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) {η : ℂ} (hη : η ≠ 0) :
    Tendsto (fun ε : ℂ ↦ innerRescaledQ (q0C μ z0) (singularityPoint μ z0 true 0) ε η)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / η)) := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hmul_tendsto : Tendsto (fun ε : ℂ ↦ ε * η) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    simpa only [zero_mul] using
      ((by fun_prop : Continuous (fun ε : ℂ ↦ ε * η)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hbig := (q0C_laurent_near_singularity hμ z0).comp_tendsto hmul_tendsto
  have hbig_eps : (fun ε : ℂ ↦
      ε * (q0C μ z0 (singularityPoint μ z0 true 0 + ε * η) -
        (-(Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)) / (ε * η) +
          (Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))))) =O[
        nhdsWithin 0 {(0 : ℂ)}ᶜ]
      fun ε : ℂ ↦ ε * (ε * η) ^ 3 :=
    (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε) _).mul hbig
  have hrhs_zero : Tendsto (fun ε : ℂ ↦ ε * (ε * η) ^ 3) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    have h := ((by fun_prop : Continuous (fun ε : ℂ ↦ ε * (ε * η) ^ 3)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa only [zero_mul] using h
  have hrem1 := hbig_eps.trans_tendsto hrhs_zero
  have hrem2 : Tendsto
      (fun ε : ℂ ↦ ε * ((Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    have h := ((by fun_prop : Continuous (fun ε : ℂ ↦
      ε * ((Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))))).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa only [zero_mul] using h
  have hdiff : Tendsto (fun ε : ℂ ↦
      innerRescaledQ (q0C μ z0) (singularityPoint μ z0 true 0) ε η -
        (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / η))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    have hsum := hrem1.add hrem2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [innerRescaledQ_apply]
    field_simp; ring
  simpa only [zero_add, sub_add_cancel] using
    hdiff.add_const (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / η)

/-- The printed inner normalization `q̂_printed(η) = q(z_s + ε η) / ε` (line 336) satisfies
`ε² q̂_printed(η) → -i √2 β / η ≠ 0`, so `q̂_printed` blows up like `ε⁻²` as `ε → 0`. -/
theorem tendsto_sq_mul_innerRescaledQPrinted_q0C {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ)
    {η : ℂ} (hη : η ≠ 0) :
    Tendsto
        (fun ε : ℂ ↦ ε ^ 2 * innerRescaledQPrinted (q0C μ z0) (singularityPoint μ z0 true 0) ε η)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / η)) ∧
      -Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / η ≠ 0 := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine ⟨?_, div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrt2) hb)
    hη⟩
  refine (tendsto_innerRescaledQ_q0C hμ z0 hη).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
  simp only [innerRescaledQ_apply, innerRescaledQPrinted_apply]
  field_simp

/-- Exact inner derivative rescaling for `q(z) = ε⁻¹ q̂((z - z_s) / ε)` at `z = z_s + ε η`. -/
theorem iteratedDeriv_inner_rescaled (qhat : ℂ → ℂ) (zs ε η : ℂ) (hε : ε ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun z ↦ ε⁻¹ * qhat ((z - zs) / ε)) (zs + ε * η) =
      ε⁻¹ * ε⁻¹ ^ n * iteratedDeriv n qhat η := by
  rw [iteratedDeriv_const_mul_field]
  let g : ℂ → ℂ := fun u ↦ qhat (ε⁻¹ * u)
  have hsub : (fun z : ℂ ↦ qhat ((z - zs) / ε)) = fun z ↦ g (z - zs) := by
    ext z; simp [g, div_eq_inv_mul]
  rw [hsub]
  have h1 := congrFun (iteratedDeriv_comp_sub_const (f := g) (s := zs) (n := n)) (zs + ε * η)
  have h2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left n ε⁻¹ qhat) (zs + ε * η - zs)
  rw [h1, h2]
  simp only [add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ hε]
  ring

/-- Substituting `q(z) = ε⁻¹ q̂((z - z_s) / ε)` into the truncated NNN operator pulls out `ε⁻³`
around the inner equation `\eqref{e:innereq3}` (with `q̂³` instead of `|q̂|² q̂`). -/
theorem inner_nnnTruncated_rescaling (μ : ℝ) (M : ℕ) (qhat : ℂ → ℂ) (zs ε η : ℂ)
    (hε : ε ≠ 0) :
    let q : ℂ → ℂ := fun z ↦ ε⁻¹ * qhat ((z - zs) / ε)
    2 * ∑ m ∈ Finset.Icc 1 M,
        ((cm μ m : ℂ) * ε ^ (2 * m - 2) / ((2 * m).factorial : ℂ)) *
          iteratedDeriv (2 * m) q (zs + ε * η) +
      ((q (zs + ε * η)) ^ 3 - q (zs + ε * η)) =
      ε⁻¹ ^ 3 *
        (2 * ∑ m ∈ Finset.Icc 1 M,
          ((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) * iteratedDeriv (2 * m) qhat η +
          (qhat η) ^ 3) -
        ε⁻¹ * qhat η := by
  intro q
  have hq_val : q (zs + ε * η) = ε⁻¹ * qhat η := by
    dsimp [q]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε]
  have hsum :
      ∑ m ∈ Finset.Icc 1 M,
        ((cm μ m : ℂ) * ε ^ (2 * m - 2) / ((2 * m).factorial : ℂ)) *
          iteratedDeriv (2 * m) q (zs + ε * η) =
      ε⁻¹ ^ 3 * ∑ m ∈ Finset.Icc 1 M,
        ((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) * iteratedDeriv (2 * m) qhat η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    dsimp [q]; rw [iteratedDeriv_inner_rescaled qhat zs ε η hε (2 * m)]
    have hpow : ε ^ (2 * m - 2) * (ε⁻¹ * ε⁻¹ ^ (2 * m)) = ε⁻¹ ^ 3 := by
      have hm2 : 2 * m = (2 * m - 2) + 2 := by omega
      conv_lhs => arg 2; arg 2; rw [hm2, pow_add]
      calc ε ^ (2 * m - 2) * (ε⁻¹ * (ε⁻¹ ^ (2 * m - 2) * ε⁻¹ ^ 2)) =
            (ε * ε⁻¹) ^ (2 * m - 2) * ε⁻¹ ^ 3 := by rw [mul_pow]; ring
        _ = ε⁻¹ ^ 3 := by rw [mul_inv_cancel₀ hε, one_pow, one_mul]
    calc ((cm μ m : ℂ) * ε ^ (2 * m - 2) / ((2 * m).factorial : ℂ)) *
          (ε⁻¹ * ε⁻¹ ^ (2 * m) * iteratedDeriv (2 * m) qhat η)
        = (ε ^ (2 * m - 2) * (ε⁻¹ * ε⁻¹ ^ (2 * m))) *
          (((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) * iteratedDeriv (2 * m) qhat η) := by ring
      _ = ε⁻¹ ^ 3 * (((cm μ m : ℂ) / ((2 * m).factorial : ℂ)) *
          iteratedDeriv (2 * m) qhat η) := by rw [hpow]
  rw [hsum, hq_val]; ring

/-- On the leading-order inner profile `q̂₀(η) = -i √2 β / η` along the real axis `η ∈ ℝ \ {0}`,
`c₁ q̂₀''(η) + q̂₀(η)³ = 0`, whereas the printed `|q̂|² q̂` nonlinearity in `\eqref{e:innereq3}`
(line 338) yields `c₁ q̂₀''(η) + |q̂₀(η)|² q̂₀(η) ≠ 0`. -/
theorem inner_leading_cube_vs_abs_discrepancy {μ : ℝ} (hμ : -1 / 4 < μ) {η : ℝ} (hη : η ≠ 0) :
    let qhat0 : ℂ → ℂ := fun ζ ↦ -Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / ζ
    (cm μ 1 : ℂ) * iteratedDeriv 2 qhat0 (η : ℂ) + (qhat0 (η : ℂ)) ^ 3 = 0 ∧
      (cm μ 1 : ℂ) * iteratedDeriv 2 qhat0 (η : ℂ) +
        ((‖qhat0 (η : ℂ)‖ : ℂ) ^ 2) * qhat0 (η : ℂ) ≠ 0 := by
  intro qhat0
  let c : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ)
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hq_eq : qhat0 = fun ζ : ℂ ↦ c * ζ⁻¹ := by ext ζ; simp [qhat0, c, div_eq_mul_inv]
  have hd1_ev : deriv qhat0 =ᶠ[nhds (η : ℂ)] fun ζ : ℂ ↦ -c * (ζ ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hηC] with ζ hζ
    rw [hq_eq, ((hasDerivAt_inv hζ).const_mul c).deriv]; ring
  have hd2 : iteratedDeriv 2 qhat0 (η : ℂ) = 2 * c / (η : ℂ) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
    have hpow : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2) (2 * (η : ℂ)) (η : ℂ) := by
      convert hasDerivAt_pow 2 (η : ℂ) using 1; norm_num
    have hd := ((hpow.inv (pow_ne_zero 2 hηC)).const_mul (-c))
    convert hd.deriv using 1; field_simp
  have hcm1 : (cm μ 1 : ℂ) = (beta μ : ℂ) ^ 2 := by
    rw [cm_one]; exact_mod_cast (beta_sq hμ.le).symm
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hd2, hcm1]
  refine ⟨?_, ?_⟩
  · have hcube : (qhat0 (η : ℂ)) ^ 3 = -2 * (beta μ : ℂ) ^ 2 * c / (η : ℂ) ^ 3 := by
      dsimp [qhat0, c]
      calc (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) / (η : ℂ)) ^ 3
          = (-(Complex.I ^ 3) * (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) ^ 3) /
              (η : ℂ) ^ 3 := by ring
        _ = -2 * (beta μ : ℂ) ^ 2 * (-Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ)) /
              (η : ℂ) ^ 3 := by rw [hI3, hrt2_sq]; ring
    rw [hcube]; ring
  · have hnorm_sq : ((‖qhat0 (η : ℂ)‖ : ℂ) ^ 2) = 2 * (beta μ : ℂ) ^ 2 / (η : ℂ) ^ 2 := by
      have hreal : ‖qhat0 (η : ℂ)‖ = Real.sqrt 2 * beta μ / |η| := by
        dsimp [qhat0]
        rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.norm_of_nonneg (beta_pos hμ).le, Real.norm_eq_abs]
      rw [hreal]
      have hsq_real : (Real.sqrt 2 * beta μ / |η|) ^ 2 = 2 * (beta μ) ^ 2 / η ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      exact_mod_cast hsq_real
    rw [hnorm_sq, show qhat0 (η : ℂ) = c / (η : ℂ) from rfl]
    have hsum_eq : (beta μ : ℂ) ^ 2 * (2 * c / (η : ℂ) ^ 3) +
        2 * (beta μ : ℂ) ^ 2 / (η : ℂ) ^ 2 * (c / (η : ℂ)) =
        4 * (beta μ : ℂ) ^ 2 * c / (η : ℂ) ^ 3 := by ring
    rw [hsum_eq]
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrt2) hb
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hc_ne)
      (pow_ne_zero 3 hηC)

/-- Two-term outer-to-inner Laurent matching near `z_s = z₀ + i β π / 2` (Section 5.2, lines
658–663): for `η ≠ 0`, `ε (q₀(z_s + ε η) + ε² q₁(z_s + ε η))` equals
`-i β √2 / η + i √2 (1 + 16 μ) / (3 β η³) + ε π (1 + 16 μ) / (24 β² √2 η²) + O(ε²)` as
`ε → 0` (`ε ≠ 0`). -/
theorem outer_twoTerm_inner_laurent_isBigO {μ : ℝ} (hμ : -1 / 4 < μ) (z0 : ℝ) {η : ℂ}
    (hη : η ≠ 0) :
    (fun ε : ℂ ↦
      ε * (q0C μ z0 (singularityPoint μ z0 true 0 + ε * η) +
        ε ^ 2 * q1C μ z0 (singularityPoint μ z0 true 0 + ε * η)) -
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / η +
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * η ^ 3) +
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η ^ 2)))) =O[
      nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hmul_tendsto : Tendsto (fun ε : ℂ ↦ ε * η) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    simpa only [zero_mul] using
      ((by fun_prop : Continuous (fun ε : ℂ ↦ ε * η)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hq0_err : (fun ε : ℂ ↦
      ε * (q0C μ z0 (singularityPoint μ z0 true 0 + ε * η) -
        (-(Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)) / (ε * η) +
          (Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))))) =O[
        nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    have h1 := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε) (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mul
      ((q0C_laurent_near_singularity hμ z0).comp_tendsto hmul_tendsto)
    have h2 : (fun ε : ℂ ↦ ε * (ε * η) ^ 3) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
      have hcont : Tendsto (fun ε : ℂ ↦ ε ^ 2 * η ^ 3) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
          (nhds (0 ^ 2 * η ^ 3)) :=
        ((by fun_prop : Continuous (fun ε : ℂ ↦ ε ^ 2 * η ^ 3)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hmul := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mul
        (hcont.isBigO_one ℂ)
      simpa only [mul_one, show ∀ ε : ℂ, ε * (ε * η) ^ 3 = ε ^ 2 * (ε ^ 2 * η ^ 3) from
        fun _ ↦ by ring] using hmul
    exact h1.trans h2
  have hq0_lin : (fun ε : ℂ ↦
      ε * ((Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)))) =O[
        nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    let c0 : ℂ := Complex.I * η / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ))
    have hcongr : (fun ε : ℂ ↦
        ε * ((Complex.I * (ε * η)) / (3 * (beta μ : ℂ) * (Real.sqrt 2 : ℂ)))) =
        fun ε : ℂ ↦ ε ^ 2 * c0 := by ext ε; dsimp [c0]; ring
    rw [hcongr]
    simpa using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) _).mul
      ((tendsto_const_nhds (x := c0)).isBigO_one ℂ)
  have hq1_err : (fun ε : ℂ ↦
      ε ^ 3 * (q1C μ z0 (singularityPoint μ z0 true 0 + ε * η) -
        (Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) /
            (3 * (beta μ : ℂ) * (ε * η) ^ 3) +
          (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
            (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * (ε * η) ^ 2)))) =O[
        nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    have h1 := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 3) (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mul
      ((q1C_laurent_near_singularity hμ z0).comp_tendsto hmul_tendsto)
    have h2 : (fun ε : ℂ ↦ ε ^ 3 * (ε * η)⁻¹) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
      have hbase : (fun ε : ℂ ↦ ε ^ 2 * η⁻¹) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
        simpa using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) _).mul
          ((tendsto_const_nhds (x := η⁻¹)).isBigO_one ℂ)
      refine hbase.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
      field_simp
    exact h1.trans h2
  refine ((hq0_err.add hq0_lin).add hq1_err).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
  field_simp; ring

/-- Exact `O(ε)` pole-shift cancellation (Section 5.2, lines 667–670) on the leading `η⁻¹` pole
and `O(ε η⁻²)` correction: substituting `η = η̂ + (π i / (48 β³)) (1 + 16 μ) ε` reduces
`-i β √2 / η + ε π (1 + 16 μ) / (24 β² √2 η²)` to `-i β √2 / η̂ + O(ε²)` for `η̂ ≠ 0`. -/
theorem inner_shift_leading_pole_cancellation {μ : ℝ} (hμ : -1 / 4 < μ) {ηhat : ℂ}
    (hη : ηhat ≠ 0) :
    let shift : ℂ := ((Real.pi : ℂ) * Complex.I / (48 * (beta μ : ℂ) ^ 3)) * (1 + 16 * (μ : ℂ))
    (fun ε : ℂ ↦
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / (ηhat + shift * ε) +
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * (ηhat + shift * ε) ^ 2))) -
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / ηhat)) =O[
      nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
  intro shift
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  let g : ℂ → ℂ := fun ε ↦ -((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) * shift) /
    (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * ηhat * (ηhat + shift * ε) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.div continuousAt_const (ContinuousAt.mul continuousAt_const ?_) ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousAt
    · simp [hb, hrt2, hη]
  have hbig : (fun ε : ℂ ↦ ε ^ 2 * g ε) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    have h := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mul
      ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)
    simpa only [mul_one] using h
  have hev_ne : ∀ᶠ ε : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ, ηhat + shift * ε ≠ 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (by simpa using hη)
  refine hbig.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hev_ne] with ε hε_ne
  have hε_ne' : ηhat + ε * shift ≠ 0 := by rwa [mul_comm]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  dsimp [g]; field_simp
  dsimp [shift]; field_simp; rw [hrt2_sq]; ring_nf; simp only [Complex.I_sq, hI3]; ring

/-- Substituting `η = η̂ + (π i / (48 β³)) (1 + 16 μ) ε` into the two-term outer-to-inner
Laurent expansion cancels the `O(ε / η̂²)` pole and yields
`-i β √2 / η̂ + i √2 (1 + 16 μ) / (3 β η̂³) + ε π (1 + 16 μ)² / (24 β⁴ √2 η̂⁴) + O(ε²)`,
where the `O(ε / η̂⁴)` remainder comes from expanding `η⁻³` around `η̂` (vanishing at `μ = -1 / 16`
and balanced by `ε⁴ q₂` in the full series). -/
theorem inner_shift_pole_cancellation {μ : ℝ} (hμ : -1 / 4 < μ) {ηhat : ℂ} (hη : ηhat ≠ 0) :
    let shift : ℂ := ((Real.pi : ℂ) * Complex.I / (48 * (beta μ : ℂ) ^ 3)) * (1 + 16 * (μ : ℂ))
    (fun ε : ℂ ↦
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / (ηhat + shift * ε) +
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) /
          (3 * (beta μ : ℂ) * (ηhat + shift * ε) ^ 3) +
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * (ηhat + shift * ε) ^ 2))) -
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / ηhat +
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * ηhat ^ 3) +
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) ^ 2 /
          (24 * (beta μ : ℂ) ^ 4 * (Real.sqrt 2 : ℂ) * ηhat ^ 4)))) =O[
      nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
  intro shift
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  let g3 : ℂ → ℂ := fun ε ↦ Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) * shift ^ 2 *
      (6 * ηhat ^ 2 + 8 * ηhat * shift * ε + 3 * shift ^ 2 * ε ^ 2) /
    (3 * (beta μ : ℂ) * ηhat ^ 4 * (ηhat + shift * ε) ^ 3)
  have hg3_cont : ContinuousAt g3 0 := by
    refine ContinuousAt.div ?_ (ContinuousAt.mul continuousAt_const ?_) ?_
    · fun_prop
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 3).continuousAt
    · simp [hb, hη]
  have hbig3 : (fun ε : ℂ ↦ ε ^ 2 * g3 ε) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    have h := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ 2) (nhdsWithin 0 {(0 : ℂ)}ᶜ)).mul
      ((hg3_cont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)
    simpa only [mul_one] using h
  have hev_ne : ∀ᶠ ε : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ, ηhat + shift * ε ≠ 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (by simpa using hη)
  have hcub : (fun ε : ℂ ↦
      Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) /
          (3 * (beta μ : ℂ) * (ηhat + shift * ε) ^ 3) -
        (Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * ηhat ^ 3) +
          ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) ^ 2 /
            (24 * (beta μ : ℂ) ^ 4 * (Real.sqrt 2 : ℂ) * ηhat ^ 4)))) =O[
      nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    refine hbig3.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev_ne] with ε hε_ne
    have hε_ne' : ηhat + ε * shift ≠ 0 := by rwa [mul_comm]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
    have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
    dsimp [g3]; field_simp
    dsimp [shift]; field_simp
    rw [hrt2_sq]; ring_nf; simp only [Complex.I_sq, hI3, hI4, hI5]; ring
  refine ((inner_shift_leading_pole_cancellation hμ hη).add hcub).congr'
    (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp [shift]; ring

/-- For `μ ≠ -1 / 16` and `η̂ ≠ 0`, omitting the `O(ε / η̂⁴)` shift residual from `η⁻³` in the
two-term outer truncation (`Main_ArXiv.tex` line 670 without `q₂`) does not give `O(ε²)`. -/
theorem inner_shift_twoTerm_not_isBigO_sq {μ : ℝ} (hμ : -1 / 4 < μ) (hμ16 : μ ≠ -1 / 16)
    {ηhat : ℂ} (hη : ηhat ≠ 0) :
    let shift : ℂ := ((Real.pi : ℂ) * Complex.I / (48 * (beta μ : ℂ) ^ 3)) * (1 + 16 * (μ : ℂ))
    ¬ (fun ε : ℂ ↦
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / (ηhat + shift * ε) +
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) /
          (3 * (beta μ : ℂ) * (ηhat + shift * ε) ^ 3) +
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * (ηhat + shift * ε) ^ 2))) -
      (-Complex.I * (beta μ : ℂ) * (Real.sqrt 2 : ℂ) / ηhat +
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * ηhat ^ 3))) =O[
      nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
  intro shift hbad
  let c4 : ℂ := (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) ^ 2 /
    (24 * (beta μ : ℂ) ^ 4 * (Real.sqrt 2 : ℂ) * ηhat ^ 4)
  have hlin : (fun ε : ℂ ↦ ε * c4) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun ε : ℂ ↦ ε ^ 2 := by
    have hsub := hbad.sub (inner_shift_pole_cancellation hμ hη)
    refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp [c4, shift]; ring
  have hc4_ne : c4 ≠ 0 := by
    have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
    have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h16 : (1 + 16 * (μ : ℂ)) ≠ 0 := by
      intro h0
      apply hμ16
      have hr : 1 + 16 * μ = 0 := by exact_mod_cast h0
      linarith
    dsimp [c4]
    exact div_ne_zero (mul_ne_zero hpi (pow_ne_zero 2 h16))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb)) hrt2)
        (pow_ne_zero 4 hη))
  have hc4_pos : 0 < ‖c4‖ := norm_pos_iff.mpr hc4_ne
  rw [Asymptotics.isBigO_iff] at hlin
  rcases hlin with ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨r, hr_pos, hr⟩
  let δ : ℝ := min (r / 2) (‖c4‖ / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hc4_pos (by positivity))
  have hδ_lt_r : ‖(δ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    linarith [min_le_left (r / 2) (‖c4‖ / (2 * (|C| + 1)))]
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  have hbound := hr (mem_ball_zero_iff.mpr hδ_lt_r) hδ_ne
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hbound
  have hle : ‖c4‖ ≤ C * δ := by
    nlinarith [mul_le_mul_of_nonneg_left (le_refl (1 : ℝ)) hδ_pos.le]
  have hδ_le : δ ≤ ‖c4‖ / (2 * (|C| + 1)) := min_le_right _ _
  have hC_le : C * δ ≤ |C| * (‖c4‖ / (2 * (|C| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hδ_pos.le).trans
      (mul_le_mul_of_nonneg_left hδ_le (abs_nonneg C))
  have hhalf : |C| * (‖c4‖ / (2 * (|C| + 1))) < ‖c4‖ / 2 := by
    have hfrac : |C| / (2 * (|C| + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg C]
    calc |C| * (‖c4‖ / (2 * (|C| + 1))) = ‖c4‖ * (|C| / (2 * (|C| + 1))) := by ring
      _ < ‖c4‖ * (1 / 2) := mul_lt_mul_of_pos_left hfrac hc4_pos
      _ = ‖c4‖ / 2 := by ring
  linarith

/-- Disproof of both errors in the printed inner expansion (`Main_ArXiv.tex` line 663):
(a) for `μ ≠ 0` and `η ≠ 0`, omitting the `1 + 16 μ` factor in the `η⁻³` term disagrees with
`i √2 (1 + 16 μ) / (3 β η³)`; (b) for `μ ≠ -1 / 16`, `ε ≠ 0`, `η ≠ 0`, `η ≠ 1`, printing `η`
instead of `η²` in the denominator of the `O(ε)` term disagrees with the true `η⁻²` term. -/
theorem inner_printed_expansion_discrepancy {μ : ℝ} (hμ : -1 / 4 < μ) :
    (μ ≠ 0 → ∀ {η : ℂ}, η ≠ 0 →
      Complex.I * (Real.sqrt 2 : ℂ) / (3 * (beta μ : ℂ) * η ^ 3) ≠
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * η ^ 3)) ∧
      (μ ≠ -1 / 16 → ∀ {ε η : ℂ}, ε ≠ 0 → η ≠ 0 → η ≠ 1 →
        (ε * (Real.pi : ℂ) * (1 + 16 * (μ : ℂ))) /
            (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η) ≠
          ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
            (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η ^ 2))) := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨fun hμ0 η hη h => ?_, fun hμ16 ε η hε hη hη1 h => ?_⟩
  · have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
    have hdiff : Complex.I * (Real.sqrt 2 : ℂ) / (3 * (beta μ : ℂ) * η ^ 3) -
        Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ) * η ^ 3) =
        -(Complex.I * (Real.sqrt 2 : ℂ) * (16 * (μ : ℂ))) / (3 * (beta μ : ℂ) * η ^ 3) := by ring
    have hne : -(Complex.I * (Real.sqrt 2 : ℂ) * (16 * (μ : ℂ))) /
        (3 * (beta μ : ℂ) * η ^ 3) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hrt2)
        (mul_ne_zero (by norm_num) hμC)))
        (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 3 hη))
    exact hne (by rw [← hdiff, h, sub_self])
  · have h16 : (1 + 16 * (μ : ℂ)) ≠ 0 := by
      intro h0
      apply hμ16
      have hr : 1 + 16 * μ = 0 := by exact_mod_cast h0
      linarith
    have hdiff : (ε * (Real.pi : ℂ) * (1 + 16 * (μ : ℂ))) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η) -
        ε * ((Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η ^ 2)) =
        ε * (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) * (η - 1) /
          (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η ^ 2) := by
      field_simp
    have hne : ε * (Real.pi : ℂ) * (1 + 16 * (μ : ℂ)) * (η - 1) /
        (24 * (beta μ : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) * η ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hε hpi) h16) (sub_ne_zero.mpr hη1))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hrt2)
          (pow_ne_zero 2 hη))
    exact hne (by rw [← hdiff, h, sub_self])

end

end Papers.arxiv_2506_21120
