module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import Papers.arxiv_2510_04558.WindingFunctions
public import Papers.arxiv_2510_04558.SigmaZetaPullback
public import PaperLib.Analysis.QCalculus.RamanujanPsi11

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

/-!
# Pullback Formulas for $\wp$, $\wp'$, Borcherds Expansion, and Bilateral ${}_2\psi_2$

This module formalizes Section 6 Assertion B (equations (9)–(10)), the Borcherds Fourier
expansion and surjectivity argument, the Remark (lines 449–453) on divergence of the naive
negative parts, and Remark 6.3(3) (the bilateral basic hypergeometric ${}_2\psi_2$ identity for
$\mathcal{W}$) of Kyoji Saito's preprint *Winding quotients for virtual period maps of rank 1*
(`arXiv:2510.04558`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2510_04558.mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero`:
  characterization of the lattice `τ.periodPair.lattice` as the pole locus of
  `𝒲(exp(2πi u), exp(2πi τ))`.
* `Papers.arxiv_2510_04558.not_multipliable_one_sub_zpow_neg`,
  `Papers.arxiv_2510_04558.not_summable_windingV_naive_neg`,
  `Papers.arxiv_2510_04558.not_summable_windingV_naive`: divergence of the naive `m < 0`
  infinite product and sum (Remark, lines 449–453).
* `Papers.arxiv_2510_04558.weierstrassP_periodPair_eq`,
  `Papers.arxiv_2510_04558.derivWeierstrassP_periodPair_eq`: Section 6 Assertion B equations
  (9)–(10) pulling back `℘[τ.periodPair]` and `℘'[τ.periodPair]` to `𝒲(w, q)` and `w ∂_w 𝒲(w, q)`.
* `Papers.arxiv_2510_04558.weierstrassP_eq_borcherds_fourier`,
  `Papers.arxiv_2510_04558.borcherds_strip_surjective_onto_upperHalfPlane`: Borcherds Fourier
  expansion on `{u | ∀ m : ℤ, Im(u + m τ) ≠ 0}` and surjectivity of its projection onto `ℍ`.
* `Papers.arxiv_2510_04558.summable_psi22_windingW`,
  `Papers.arxiv_2510_04558.psi22_eq_windingW`: Remark 6.3(3) bilateral `${}_2\psi_2` formula
  for `𝒲(w, q)`.
* `Papers.arxiv_2510_04558.witness_ellipticPullback_I`: joint non-vacuity witness at `τ = i`.

## Source correspondence

Formalizes Section 6 Remark (lines 449–453), Assertion B equations (9)–(10) and Borcherds proof
(lines 469–503), and Remark 6.3(3) (lines 526–547) of
`WindMorphism12_5Final.tex`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2510_04558

/-! ### Pole-lattice correspondence -/

/-- A complex number `u` belongs to `τ.periodPair.lattice` if and only if
`1 - exp(2πi u) * exp(2πi τ) ^ m = 0` for some `m : ℤ`. -/
theorem mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero (τ : ℍ) (u : ℂ) :
    u ∈ τ.periodPair.lattice ↔
      ∃ m : ℤ, 1 - cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m = 0 := by
  constructor
  · intro hu
    rw [PeriodPair.mem_lattice] at hu
    obtain ⟨m, n, hmn⟩ := hu
    refine ⟨-m, ?_⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    have hexp : cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ (-m) = 1 := by
      rw [monodromyMultiplier_def, ← Complex.exp_int_mul, ← Complex.exp_add]
      have harg : 2 * π * Complex.I * u + ((-m : ℤ) : ℂ) * (2 * π * Complex.I * (τ : ℂ)) =
          (n : ℂ) * (2 * π * Complex.I) := by
        push_cast
        linear_combination (2 * π * Complex.I) * (-hmn)
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, sub_self]
  · rintro ⟨m, hm⟩
    have h1 : cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m = 1 :=
      (sub_eq_zero.mp hm).symm
    have hexp : cexp (2 * π * Complex.I * (u + (m : ℂ) * (τ : ℂ))) = 1 := by
      rw [mul_add, Complex.exp_add, monodromyMultiplier_def, ← Complex.exp_int_mul] at *
      convert h1 using 2
      congr 1
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hu_eq : u + (m : ℂ) * (τ : ℂ) = n := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hn]
      ring
    rw [PeriodPair.mem_lattice]
    refine ⟨-m, n, ?_⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    push_cast
    linear_combination -hu_eq

/-- For `u ∉ τ.periodPair.lattice`, every denominator `1 - exp(2πi u) * q^m` is nonzero. -/
theorem one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem (τ : ℍ) {u : ℂ}
    (hu : u ∉ τ.periodPair.lattice) (m : ℤ) :
    1 - cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m ≠ 0 :=
  fun hm ↦ hu ((mem_lattice_iff_exists_one_sub_cexp_mul_monodromy_eq_zero τ u).mpr ⟨m, hm⟩)

/-! ### Remark (lines 449–453): Divergence of the naive negative infinite product and sum -/

/-- The norms of the naive negative factors `1 - w q^(-(m + 1))` diverge to `+∞` whenever `w ≠ 0`,
`q ≠ 0`, and `‖q‖ < 1`. -/
theorem tendsto_norm_one_sub_zpow_neg_atTop {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    Tendsto (fun m : ℕ ↦ ‖1 - w * q ^ (-(m + 1 : ℤ))‖) atTop atTop := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hinv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hqpos).mpr hq
  have hpow : Tendsto (fun m : ℕ ↦ ‖q‖⁻¹ ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hinv_gt).comp (tendsto_add_atTop_nat 1)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hterm : Tendsto (fun m : ℕ ↦ ‖w * q ^ (-(m + 1 : ℤ))‖) atTop atTop := by
    refine (hpow.const_mul_atTop hwpos).congr fun m ↦ ?_
    rw [norm_mul, show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      norm_inv, norm_pow, inv_pow]
  refine tendsto_atTop_mono (fun m ↦ ?_) (hterm.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hsub := norm_sub_norm_le (w * q ^ (-(m + 1 : ℤ))) (1 : ℂ)
  rw [norm_sub_rev, norm_one] at hsub
  linarith

/-- Consequently, the naive negative product factors do not tend to `1`, and assuming no factor
vanishes (otherwise an early zero makes every finite product containing it `0`), the naive
negative product `∏_{m < 0} (1 - w q^m)` is not `Multipliable`. -/
theorem not_multipliable_one_sub_zpow_neg {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    ¬ Multipliable fun m : ℕ ↦ 1 - w * q ^ (-(m + 1 : ℤ)) := by
  intro hmul
  let f : ℕ → ℂ := fun m ↦ 1 - w * q ^ (-(m + 1 : ℤ))
  obtain ⟨P, hP⟩ := hmul
  have hbd : ∃ s₀ : Finset ℕ, ∀ s : Finset ℕ, s₀ ⊆ s → ‖∏ i ∈ s, f i‖ ≤ ‖P‖ + 1 := by
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hP 1 one_pos)
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hd : ‖(∏ i ∈ s, f i) - P‖ < 1 := by simpa only [dist_eq_norm] using hs₀ s hs
    have htr := norm_sub_norm_le (∏ i ∈ s, f i) P
    linarith
  obtain ⟨s₀, hs₀⟩ := hbd
  have hprod_ne : (∏ i ∈ s₀, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiv i
  set c : ℝ := ‖∏ i ∈ s₀, f i‖
  have hcpos : 0 < c := norm_pos_iff.mpr hprod_ne
  have htend := tendsto_norm_one_sub_zpow_neg_atTop hw hq0 hq
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop ((‖P‖ + 1) / c))
  set m : ℕ := max N₁ (s₀.sup id + 1)
  have hm_not : m ∉ s₀ := fun hm ↦ by
    have hle := Finset.le_sup (f := id) hm
    dsimp [id] at hle
    omega
  have hm_norm : (‖P‖ + 1) / c < ‖f m‖ := hN₁ m (le_max_left _ _)
  have hmul_gt : ‖P‖ + 1 < ‖∏ i ∈ insert m s₀, f i‖ := by
    rw [Finset.prod_insert hm_not, norm_mul]
    calc
      ‖P‖ + 1 = ((‖P‖ + 1) / c) * c := by field_simp [hcpos.ne']
      _ < ‖f m‖ * c := by gcongr
  have hle := hs₀ (insert m s₀) (Finset.subset_insert m s₀)
  linarith

/-- Any tail of the naive negative product `(1 - w q^{-(m + 1)})` (`m ≥ N` avoiding the finitely
many possible zeros) fails to be `Multipliable`. -/
theorem exists_not_multipliable_tail_one_sub_zpow_neg {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    ∃ N : ℕ, ¬ Multipliable fun k : ℕ ↦ 1 - w * q ^ (-((k + N + 1 : ℕ) : ℤ)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_norm_one_sub_zpow_neg_atTop hw hq0 hq).eventually_gt_atTop (1 : ℝ))
  refine ⟨N, ?_⟩
  have hdiv : ∀ k : ℕ, 1 - (w * q ^ (-(N : ℤ))) * q ^ (-(k + 1 : ℤ)) ≠ 0 := fun k h0 ↦ by
    have hgt : 1 < ‖1 - w * q ^ (-(k + N + 1 : ℤ))‖ := hN (k + N) (Nat.le_add_left N k)
    have heq : 1 - (w * q ^ (-(N : ℤ))) * q ^ (-(k + 1 : ℤ)) =
        1 - w * q ^ (-(k + N + 1 : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ hq0,
        show (-(N : ℤ)) + -(k + 1 : ℤ) = -(k + N + 1 : ℤ) by ring]
    rw [← heq, h0, norm_zero] at hgt
    linarith
  have hnot := not_multipliable_one_sub_zpow_neg (mul_ne_zero hw (zpow_ne_zero _ hq0)) hq0 hq hdiv
  refine fun hmul ↦ hnot (hmul.congr fun k ↦ ?_)
  rw [mul_assoc, ← zpow_add₀ hq0,
    show (-(N : ℤ)) + -(k + 1 : ℤ) = -((k + N + 1 : ℕ) : ℤ) by push_cast; ring]

/-- The naive negative series `∑_{m < 0} w q^m / (1 - w q^m)` diverges unconditionally because its
summand converges to `-1 ≠ 0` as `m → -∞` (Remark, lines 449–453). -/
theorem not_summable_windingV_naive_neg {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ¬ Summable fun m : ℕ ↦ w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))) := by
  intro hsum
  have hlim0 : Tendsto (fun m : ℕ ↦ w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ))))
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hqpow : Tendsto (fun m : ℕ ↦ w⁻¹ * q ^ (m + 1)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, mul_zero] using hp.const_mul w⁻¹
  have hlim_neg1 : Tendsto (fun m : ℕ ↦ (w⁻¹ * q ^ (m + 1) - 1)⁻¹) atTop (𝓝 (-1 : ℂ)) := by
    have hsub := hqpow.sub (tendsto_const_nhds (x := (1 : ℂ)))
    have hinv := hsub.inv₀ (by norm_num)
    simpa using hinv
  have hev : (fun m : ℕ ↦ w * q ^ (-(m + 1 : ℤ)) / (1 - w * q ^ (-(m + 1 : ℤ)))) =ᶠ[atTop]
      fun m : ℕ ↦ (w⁻¹ * q ^ (m + 1) - 1)⁻¹ := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hqpow) (1 / 2) (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hlt : ‖w⁻¹ * q ^ (m + 1)‖ < 1 / 2 := by simpa [dist_zero_right] using hN m hm
    have hden2 : w⁻¹ * q ^ (m + 1) - 1 ≠ 0 := fun h0 ↦ by
      have heq : w⁻¹ * q ^ (m + 1) = 1 := sub_eq_zero.mp h0
      rw [heq, norm_one] at hlt
      linarith
    have hqp : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hzw : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hden1 : 1 - w * (q ^ (m + 1))⁻¹ ≠ 0 := fun h0 ↦ hden2 (by
      have heq : w * (q ^ (m + 1))⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have heq' : q ^ (m + 1) = w := by
        field_simp [hw, hqp] at heq
        exact heq.symm
      exact sub_eq_zero.mpr (by rw [heq', inv_mul_cancel₀ hw]))
    rw [hzw]
    field_simp [hw, hqp, hden1, hden2]
  have h10 : (-1 : ℂ) = 0 := tendsto_nhds_unique hlim_neg1 (hlim0.congr' hev)
  norm_num at h10

/-- The naive bilateral series `∑_{m ∈ ℤ} w q^m / (1 - w q^m)` diverges unconditionally
(Remark, lines 449–453). -/
theorem not_summable_windingV_naive {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ¬ Summable fun m : ℤ ↦ w * q ^ m / (1 - w * q ^ m) := by
  intro hsum
  have hinj : Function.Injective (fun m : ℕ ↦ -(m + 1 : ℤ)) := fun a b hab ↦ by
    exact_mod_cast (show (a : ℤ) = b by linarith)
  exact not_summable_windingV_naive_neg hw hq0 hq (hsum.comp_injective hinj)

/-! ### Assertion B: Equations (9)–(10) and double periodicity -/

/-- **Assertion B, Equations (9)–(10)**: for `τ ∈ ℍ` and `u ∉ τ.periodPair.lattice`, with
`w = exp(2πi u)` and `q = monodromyMultiplier τ = exp(2πi τ)`,
`℘(u, τ) = (2πi)^2 𝒲(w, q) - (π^2 / 3) E_2(τ)`. -/
theorem weierstrassP_periodPair_eq (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    τ.periodPair.weierstrassP u =
      (2 * π * Complex.I) ^ 2 *
          windingW (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) -
        π ^ 2 / 3 * EisensteinSeries.E2 τ := by
  set q : ℂ := monodromyMultiplier τ
  let g : ℂ → ℂ := fun z ↦ cexp (2 * π * Complex.I * z)
  set w : ℂ := g u
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := monodromyMultiplier_ne_zero τ
  have hq : ‖q‖ < 1 := norm_monodromyMultiplier_lt_one τ
  have hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0 :=
    one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem τ hu
  have hV_deriv : HasDerivAt (fun z : ℂ ↦ windingV z q)
      (deriv (fun z : ℂ ↦ windingV z q) w) w :=
    (hasDerivAt_windingV hw hq0 hq hdiv).differentiableAt.hasDerivAt
  have hg_deriv : HasDerivAt g (2 * π * Complex.I * w) u := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * π * Complex.I * z) (2 * π * Complex.I) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π * Complex.I)
    exact hlin.cexp.congr_deriv (by dsimp [g, w]; ring)
  have hcomp : HasDerivAt (fun z : ℂ ↦ windingV (g z) q)
      (2 * π * Complex.I * windingW w q) u := by
    refine (hV_deriv.comp u hg_deriv).congr_deriv ?_
    rw [windingW_eq_mul_deriv hw hq0 hq hdiv]
    ring
  have hrhs : HasDerivAt
      (fun z : ℂ ↦ -2 * π * Complex.I * windingV (g z) q +
        π ^ 2 / 3 * EisensteinSeries.E2 τ * z - π * Complex.I)
      (-(2 * π * Complex.I) ^ 2 * windingW w q + π ^ 2 / 3 * EisensteinSeries.E2 τ) u := by
    have h1 := hcomp.const_mul (-2 * π * Complex.I)
    have h2 : HasDerivAt (fun z : ℂ ↦ π ^ 2 / 3 * EisensteinSeries.E2 τ * z)
        (π ^ 2 / 3 * EisensteinSeries.E2 τ) u := by
      simpa using (hasDerivAt_id u).const_mul (π ^ 2 / 3 * EisensteinSeries.E2 τ)
    exact ((h1.add h2).sub (hasDerivAt_const u (π * Complex.I))).congr_deriv (by ring)
  have hzeta := τ.periodPair.hasDerivAt_weierstrassZeta hu
  have hev : τ.periodPair.weierstrassZeta =ᶠ[𝓝 u]
      fun z : ℂ ↦ -2 * π * Complex.I * windingV (g z) q +
        π ^ 2 / 3 * EisensteinSeries.E2 τ * z - π * Complex.I := by
    filter_upwards [τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hu] with z hz
    exact weierstrassZeta_periodPair_eq τ hz
  have huniq := (hzeta.congr_of_eventuallyEq hev.symm).unique hrhs
  linear_combination -huniq

/-- Derivative pullback accompanying Equations (9)–(10) (used in Section 7): for `τ ∈ ℍ` and
`u ∉ τ.periodPair.lattice`, with `w = exp(2πi u)` and `q = monodromyMultiplier τ`,
`℘'(u, τ) = (2πi)^3 · w ∂_w 𝒲(w, q)`. -/
theorem derivWeierstrassP_periodPair_eq (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    τ.periodPair.derivWeierstrassP u =
      (2 * π * Complex.I) ^ 3 *
        (cexp (2 * π * Complex.I * u) *
          deriv (fun z : ℂ ↦ windingW z (monodromyMultiplier τ))
            (cexp (2 * π * Complex.I * u))) := by
  set q : ℂ := monodromyMultiplier τ
  let g : ℂ → ℂ := fun z ↦ cexp (2 * π * Complex.I * z)
  set w : ℂ := g u
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := monodromyMultiplier_ne_zero τ
  have hq : ‖q‖ < 1 := norm_monodromyMultiplier_lt_one τ
  have hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0 :=
    one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem τ hu
  have hW_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingW z q) w :=
    (analyticAt_windingW hw hq0 hq hdiv).differentiableAt
  have hg_deriv : HasDerivAt g (2 * π * Complex.I * w) u := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * π * Complex.I * z) (2 * π * Complex.I) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π * Complex.I)
    exact hlin.cexp.congr_deriv (by dsimp [g, w]; ring)
  have hrhs : HasDerivAt
      (fun z : ℂ ↦ (2 * π * Complex.I) ^ 2 * windingW (g z) q -
        π ^ 2 / 3 * EisensteinSeries.E2 τ)
      ((2 * π * Complex.I) ^ 3 * (w * deriv (fun z : ℂ ↦ windingW z q) w)) u := by
    have hc := (hW_diff.hasDerivAt.comp u hg_deriv).const_mul ((2 * π * Complex.I) ^ 2)
    exact (hc.sub (hasDerivAt_const u _)).congr_deriv (by ring)
  have hp_deriv : HasDerivAt τ.periodPair.weierstrassP (τ.periodPair.derivWeierstrassP u) u := by
    rw [← τ.periodPair.deriv_weierstrassP]
    exact ((τ.periodPair.differentiableOn_weierstrassP u hu).differentiableAt
      (τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hu)).hasDerivAt
  have hev : τ.periodPair.weierstrassP =ᶠ[𝓝 u]
      fun z : ℂ ↦ (2 * π * Complex.I) ^ 2 * windingW (g z) q -
        π ^ 2 / 3 * EisensteinSeries.E2 τ := by
    filter_upwards [τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hu] with z hz
    exact weierstrassP_periodPair_eq τ hz
  exact (hp_deriv.congr_of_eventuallyEq hev.symm).unique hrhs

/-- Double periodicity of the pulled-back right-hand side of equation (9) (Assertion B proof,
line 488): invariance under `u ↦ u + 1` and `u ↦ u + τ` for `u ∉ τ.periodPair.lattice`. -/
theorem pullback_windingW_periodic (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    windingW (cexp (2 * π * Complex.I * (u + 1))) (monodromyMultiplier τ) =
        windingW (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) ∧
      windingW (cexp (2 * π * Complex.I * (u + (τ : ℂ)))) (monodromyMultiplier τ) =
        windingW (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) := by
  refine ⟨?_, ?_⟩
  · rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [mul_add, Complex.exp_add, mul_comm (cexp (2 * π * Complex.I * u)),
      ← monodromyMultiplier_def, windingW_mul_left (Complex.exp_ne_zero _)
        (monodromyMultiplier_ne_zero τ) (norm_monodromyMultiplier_lt_one τ)
        (one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem τ hu)]

/-! ### Borcherds Fourier expansion (Assertion B, lines 494–502) -/

private lemma tsum_pnat_coe_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ+, (n : ℂ) * z ^ (n : ℕ)) = z / (1 - z) ^ 2 := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hz
  rw [← Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ (n : ℂ) * z ^ (n : ℕ)),
    ← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, pow_zero, zero_mul, zero_add]
  exact tsum_congr fun k ↦ by simp

/-- **Borcherds Fourier expansion** (Assertion B proof, lines 494–500): on the open domain where
`Im(u + m τ) ≠ 0` for all `m : ℤ`, `℘(u, τ)` is expanded by the iterated Fourier series
`(2πi)^2 ∑_{m ∈ ℤ} ∑_{n ≥ 1} n exp(± 2πi n (u + m τ)) - (π^2 / 3) E_2(τ)`, with `+` when
`Im(u + m τ) > 0` (`|exp(2πi(u + m τ))| < 1`) and `-` when `Im(u + m τ) < 0`
(`|exp(2πi(u + m τ))| > 1`). -/
theorem weierstrassP_eq_borcherds_fourier (τ : ℍ) {u : ℂ}
    (hstrip : ∀ m : ℤ, (u + (m : ℂ) * (τ : ℂ)).im ≠ 0) :
    u ∉ τ.periodPair.lattice ∧
      τ.periodPair.weierstrassP u =
        (2 * π * Complex.I) ^ 2 *
          (∑' m : ℤ, ∑' n : ℕ+, (n : ℂ) *
            cexp ((if 0 < (u + (m : ℂ) * (τ : ℂ)).im then (1 : ℂ) else -1) *
              (2 * π * Complex.I * (n : ℂ) * (u + (m : ℂ) * (τ : ℂ))))) -
          π ^ 2 / 3 * EisensteinSeries.E2 τ := by
  have hu : u ∉ τ.periodPair.lattice := fun hmem ↦ by
    rw [PeriodPair.mem_lattice] at hmem
    obtain ⟨m, n, hmn⟩ := hmem
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    have him : (u + ((-m : ℤ) : ℂ) * (τ : ℂ)).im = 0 := by
      have heq : u + ((-m : ℤ) : ℂ) * (τ : ℂ) = (n : ℂ) := by
        push_cast
        linear_combination -hmn
      rw [heq, Complex.intCast_im]
    exact hstrip (-m) him
  refine ⟨hu, ?_⟩
  rw [weierstrassP_periodPair_eq τ hu, windingW_def]
  have hterm : ∀ m : ℤ,
      cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m /
          (1 - cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m) ^ 2 =
        ∑' n : ℕ+, (n : ℂ) *
          cexp ((if 0 < (u + (m : ℂ) * (τ : ℂ)).im then (1 : ℂ) else -1) *
            (2 * π * Complex.I * (n : ℂ) * (u + (m : ℂ) * (τ : ℂ)))) := fun m ↦ by
    let z : ℂ := cexp (2 * π * Complex.I * (u + (m : ℂ) * (τ : ℂ)))
    have hz_eq : cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m = z := by
      dsimp [z]
      rw [mul_add, Complex.exp_add, monodromyMultiplier_def, ← Complex.exp_int_mul]
      congr 2
      ring
    have hz_norm : ‖z‖ = Real.exp (-2 * π * (u + (m : ℂ) * (τ : ℂ)).im) := by
      dsimp [z]
      have h2pi_re : (2 * (π : ℂ) * Complex.I).re = 0 := by
        simp [Complex.mul_re]
      have h2pi_im : (2 * (π : ℂ) * Complex.I).im = 2 * π := by
        simp [Complex.mul_im]
      rw [Complex.norm_exp]
      congr 1
      rw [Complex.mul_re, h2pi_re, h2pi_im, Complex.add_im]
      ring
    rw [hz_eq]
    rcases lt_or_gt_of_ne (hstrip m) with hneg | hpos
    · simp only [hneg.not_gt, ↓reduceIte]
      have hzinv_lt : ‖z⁻¹‖ < 1 := by
        rw [norm_inv, hz_norm, ← Real.exp_neg, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have hz1 : 1 - z * (1 : ℂ) ^ (-(0 : ℤ)) ≠ 0 := fun h0 ↦ by
        rw [neg_zero, zpow_zero, mul_one, sub_eq_zero] at h0
        rw [← h0, inv_one, norm_one] at hzinv_lt
        exact lt_irrefl 1 hzinv_lt
      have hsymm : z / (1 - z) ^ 2 = z⁻¹ / (1 - z⁻¹) ^ 2 := by
        simpa using windingW_neg_term_eq_inv_term (Complex.exp_ne_zero _) one_ne_zero 0 hz1
      rw [hsymm, ← tsum_pnat_coe_mul_pow hzinv_lt]
      refine tsum_congr fun n ↦ ?_
      dsimp [z]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 2
      ring
    · simp only [hpos, ↓reduceIte]
      have hz_lt : ‖z‖ < 1 := by
        rw [hz_norm, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      rw [← tsum_pnat_coe_mul_pow hz_lt]
      refine tsum_congr fun n ↦ ?_
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 2
      ring
  simp_rw [hterm]

/-- The open set `{(u, τ) ∈ ℂ × ℍ | ∀ m : ℤ, Im(u + m τ) ≠ 0}` projects surjectively onto `ℍ`
(Assertion B proof, lines 501–502): for every `τ ∈ ℍ`, `u = τ / 2` satisfies the strip condition
(with `(τ / 2 + m τ).im = (m + 1 / 2) Im(τ) ≠ 0`). -/
theorem borcherds_strip_surjective_onto_upperHalfPlane (τ : ℍ) :
    ∃ u : ℂ, ∀ m : ℤ, (u + (m : ℂ) * (τ : ℂ)).im ≠ 0 := by
  refine ⟨(τ : ℂ) / 2, fun m him ↦ ?_⟩
  have heq : ((τ : ℂ) / 2 + (m : ℂ) * (τ : ℂ)).im = ((m : ℝ) + 1 / 2) * τ.im := by
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    ring
  rw [heq, mul_eq_zero] at him
  rcases him with hhalf | him0
  · have h2m : (2 * m + 1 : ℤ) = 0 := by
      have hR : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast hR
    omega
  · exact τ.im_ne_zero him0

/-! ### Remark 6.3(3): Bilateral basic hypergeometric `${}_2\psi_2` identity -/

/-- Termwise comparison between the bilateral `${}_2\psi_2[w, w; w q, w q; q, q]` summand and
both right-hand forms in Remark 6.3(3). -/
theorem psi22_term_eq_windingW_term {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0)
    (hdiv : ∀ n : ℤ, 1 - w * q ^ n ≠ 0) (n : ℤ) :
    QCalculus.psi11Ratio w (w * q) q n ^ 2 * q ^ n =
        ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n ∧
      ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n =
        ((1 - w) ^ 2 / w) * (w * q ^ n / (1 - w * q ^ n) ^ 2) := by
  rw [QCalculus.psi11Ratio_mul_self hq0 hdiv n, div_pow]
  refine ⟨rfl, ?_⟩
  have h1 : 1 - w * q ^ n ≠ 0 := hdiv n
  field_simp [hw, h1]

/-- Summability of the bilateral `${}_2\psi_2[w, w; w q, w q; q, q]` series for `w ≠ 0`,
`q ≠ 0`, `‖q‖ < 1`, and `∀ n : ℤ, 1 - w q^n ≠ 0`. -/
theorem summable_psi22_windingW {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ n : ℤ, 1 - w * q ^ n ≠ 0) :
    Summable fun n : ℤ ↦ QCalculus.psi11Ratio w (w * q) q n ^ 2 * q ^ n := by
  have hs := (summable_windingW hw hq0 hq).mul_left ((1 - w) ^ 2 / w)
  refine hs.congr fun n ↦ ?_
  have hterm := psi22_term_eq_windingW_term hw hq0 hdiv n
  exact (hterm.1.trans hterm.2).symm

/-- **Remark 6.3(3)**: for `w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`, and `∀ n : ℤ, 1 - w q^n ≠ 0`, the
bilateral basic hypergeometric series `${}_2\psi_2[w, w; w q, w q; q, q]` equals
`((1 - w)^2 / w) 𝒲(w, q)`. -/
theorem psi22_eq_windingW {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ n : ℤ, 1 - w * q ^ n ≠ 0) :
    (∑' n : ℤ, QCalculus.psi11Ratio w (w * q) q n ^ 2 * q ^ n) =
        (∑' n : ℤ, ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n) ∧
      (∑' n : ℤ, ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n) =
        ((1 - w) ^ 2 / w) * windingW w q := by
  have h1 : (∑' n : ℤ, QCalculus.psi11Ratio w (w * q) q n ^ 2 * q ^ n) =
      ∑' n : ℤ, ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n :=
    ((summable_psi22_windingW hw hq0 hq hdiv).hasSum.congr_fun
      fun n ↦ (psi22_term_eq_windingW_term hw hq0 hdiv n).1.symm).tsum_eq.symm
  have h2 : (∑' n : ℤ, ((1 - w) ^ 2 / (1 - w * q ^ n) ^ 2) * q ^ n) =
      ((1 - w) ^ 2 / w) * windingW w q := by
    rw [windingW_def]
    exact (((summable_windingW hw hq0 hq).hasSum.mul_left ((1 - w) ^ 2 / w)).congr_fun
      fun n ↦ (psi22_term_eq_windingW_term hw hq0 hdiv n).2).tsum_eq
  exact ⟨h1, h2⟩

/-! ### Non-vacuity witness at `τ = i` -/

/-- Joint non-vacuity witness at `τ = UpperHalfPlane.I`:
* `u₁ = i / 2` lies in the Borcherds strip (`∀ m : ℤ, Im(i/2 + m i) ≠ 0`), so both
  `weierstrassP_periodPair_eq` and `weierstrassP_eq_borcherds_fourier` hold;
* `u₂ = 1 / 2` lies outside `Λ_i` with `w = -1`, `wp'(1/2, i) = 0` (so `deriv 𝒲(·, q) (-1) = 0`),
  `wp(1/2, i) = -4π² 𝒲(-1, q) - π`, and Remark 6.3(3) evaluates
  `∑' n : ℤ, psi11Ratio (-1) (-q) q n ^ 2 * q ^ n = -4 𝒲(-1, q)`. -/
theorem witness_ellipticPullback_I :
    let q : ℂ := monodromyMultiplier UpperHalfPlane.I
    (∀ m : ℤ, (((UpperHalfPlane.I : ℂ) / 2) + (m : ℂ) * (UpperHalfPlane.I : ℂ)).im ≠ 0) ∧
      UpperHalfPlane.I.periodPair.weierstrassP ((UpperHalfPlane.I : ℂ) / 2) =
        (2 * π * Complex.I) ^ 2 *
            (∑' m : ℤ, ∑' n : ℕ+, (n : ℂ) *
              cexp ((if 0 < (((UpperHalfPlane.I : ℂ) / 2) + (m : ℂ) * (UpperHalfPlane.I : ℂ)).im
                  then (1 : ℂ) else -1) *
                (2 * π * Complex.I * (n : ℂ) *
                  (((UpperHalfPlane.I : ℂ) / 2) + (m : ℂ) * (UpperHalfPlane.I : ℂ))))) -
          π ^ 2 / 3 * EisensteinSeries.E2 UpperHalfPlane.I ∧
      UpperHalfPlane.I.periodPair.weierstrassP (1 / 2) =
        -4 * π ^ 2 * windingW (-1) q - π ∧
      deriv (fun z : ℂ ↦ windingW z q) (-1) = 0 ∧
      (∑' n : ℤ, QCalculus.psi11Ratio (-1) (-1 * q) q n ^ 2 * q ^ n) = -4 * windingW (-1) q := by
  intro q
  have hstrip : ∀ m : ℤ,
      (((UpperHalfPlane.I : ℂ) / 2) + (m : ℂ) * (UpperHalfPlane.I : ℂ)).im ≠ 0 := by
    intro m him
    have heq : (((UpperHalfPlane.I : ℂ) / 2) + (m : ℂ) * (UpperHalfPlane.I : ℂ)).im =
        (m : ℝ) + 1 / 2 := by
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im, UpperHalfPlane.I_im]
      ring
    rw [heq] at him
    have h2m : (2 * m + 1 : ℤ) = 0 := by
      have hR : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast hR
    omega
  have hborch := weierstrassP_eq_borcherds_fourier UpperHalfPlane.I hstrip
  have hu₂ : (1 / 2 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₂] using
      UpperHalfPlane.I.periodPair.ω₂_div_two_notMem_lattice
  have hw_neg1 : cexp (2 * π * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring, Complex.exp_pi_mul_I]
  have hp_half : UpperHalfPlane.I.periodPair.weierstrassP (1 / 2) =
      -4 * π ^ 2 * windingW (-1) q - π := by
    rw [weierstrassP_periodPair_eq UpperHalfPlane.I hu₂, hw_neg1, EisensteinSeries.E2_I]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hi2 : (2 * (π : ℂ) * Complex.I) ^ 2 = -4 * π ^ 2 := by
      rw [mul_pow, mul_pow, Complex.I_sq]; ring
    rw [hi2]
    field_simp [hpi]
    ring
  have hderiv_zero : deriv (fun z : ℂ ↦ windingW z q) (-1) = 0 := by
    have hp'_eq := derivWeierstrassP_periodPair_eq UpperHalfPlane.I hu₂
    rw [hw_neg1] at hp'_eq
    have hp'_half : UpperHalfPlane.I.periodPair.derivWeierstrassP (1 / 2) = 0 := by
      have hadd := UpperHalfPlane.I.periodPair.derivWeierstrassP_add_coe (-1 / 2 : ℂ)
        ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩
      have h12 : (-1 / 2 : ℂ) + 1 = 1 / 2 := by ring
      have hneg := UpperHalfPlane.I.periodPair.derivWeierstrassP_neg (1 / 2 : ℂ)
      rw [h12] at hadd
      rw [show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by ring] at hneg
      rw [hadd] at hneg
      have h2p : 2 * UpperHalfPlane.I.periodPair.derivWeierstrassP (1 / 2) = 0 := by
        rw [hadd]
        linear_combination hneg
      exact (mul_eq_zero.mp h2p).resolve_left two_ne_zero
    rw [hp'_half] at hp'_eq
    have hpre : (2 * π * Complex.I) ^ 3 * (-1 : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 Complex.two_pi_I_ne_zero) (by norm_num)
    exact (mul_eq_zero.mp (by linear_combination -hp'_eq :
      ((2 * π * Complex.I) ^ 3 * (-1 : ℂ)) * deriv (fun z ↦ windingW z q) (-1) = 0)).resolve_left
      hpre
  have hdiv : ∀ n : ℤ, 1 - (-1 : ℂ) * q ^ n ≠ 0 := fun n ↦ by
    simpa only [hw_neg1] using
      one_sub_cexp_mul_monodromy_zpow_ne_zero_of_notMem UpperHalfPlane.I hu₂ n
  have hpsi := psi22_eq_windingW (w := (-1 : ℂ)) (q := q) (by norm_num)
    (monodromyMultiplier_ne_zero _) (norm_monodromyMultiplier_lt_one _) hdiv
  have hpsi_val : (∑' n : ℤ, QCalculus.psi11Ratio (-1) (-1 * q) q n ^ 2 * q ^ n) =
      -4 * windingW (-1) q := by
    rw [hpsi.1, hpsi.2]
    ring
  exact ⟨hstrip, hborch.2, hp_half, hderiv_zero, hpsi_val⟩

end Papers.arxiv_2510_04558

end
