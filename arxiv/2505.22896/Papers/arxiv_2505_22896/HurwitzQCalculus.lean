module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2505_22896.QCalculus

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jackson Integral of the Hurwitz Zeta Function (Section 7.3)

Formalizes Section 7.3 (`paper2.tex:851-884`) of R. D. George and
C. Vignat, "Exploring Integration by Differentiation" (`arXiv:2505.22896`), together with the
divergence counterexamples at `L856-857` and `L865` and the two repaired identities:

1. **Shifted Hurwitz zeta (`hurwitzZetaShiftOne`)**: since Mathlib's `UnitAddCircle` is `ℝ ⧸ ℤ`,
   `((a + 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle)` (`hurwitzZeta_add_one`), so the shifted
   sum `ζ(s, a + 1)` is modeled by
   `hurwitzZetaShiftOne a s = HurwitzZeta.hurwitzZeta a s - a^(-s)` (`hurwitzZetaShiftOne_def`,
   `hurwitzZetaShiftOne_zero_left`, `hurwitzZetaShiftOne_one_left`,
   `hurwitzZetaShiftOne_hasSum_of_one_lt_re`).
2. **Divergence in the stated region (`paper2.tex:856-857, 865`)**: `paper2.tex` states the
   Kurokawa–Mimachi–Wakayama (2007, Thm. 2) identity under `Re(s) > 1`, where both the Jackson
   integral `∫_0^1 ζ(s, a) d_q a` (`not_summable_hurwitzZeta_jackson`,
   `not_summable_hurwitzZeta_jackson_at_two`) and the right-hand series
   `∑_k \binom{-s}{k} ζ(s + k) / [k + 1]_q` (`not_summable_hurwitzZeta_kurokawa_rhs`,
   `not_summable_hurwitzZeta_kurokawa_rhs_at_two`) diverge.
3. **Repair 1 (`Re(s) > 1`, `0 ≤ b < 1`)**: for `1 < s.re` and `0 ≤ a < 1`,
   `hurwitzZetaShiftOne a s = ∑' k, \binom{-s}{k} ζ(s + k) a^k`
   (`hurwitzZetaShiftOne_eq_tsum_of_one_lt_re`), yielding the convergent Jackson integral
   `jacksonIntegral_hurwitzZetaShiftOne_of_lt_one` on `[0, b]`.
4. **Repair 2 (`Re(s) < 1`, `s + k ≠ 1`)**: via Taylor's theorem with integral remainder,
   `∑_{k < N} \binom{-s}{k} → 2^{-s}` (`tendsto_sum_range_choose_neg_one`, and unconditionally
   `hasSum_choose_neg_one_of_re_lt_zero` when `s.re < 0`). Analytic continuation across
   `ℂ \ {1 - k | k : ℕ}` extends the shifted expansion (`hurwitzZetaShiftOne_hasSum_of_Ioo`,
   `tendsto_sum_range_hurwitzZetaShiftOne_one`, `hurwitzZetaShiftOne_eq_tsum_of_re_lt_zero`),
   giving the repaired Kurokawa–Mimachi–Wakayama formula (`jacksonIntegral_hurwitzZeta_kurokawa`,
   `jacksonIntegral_hurwitzZeta_kurokawa_of_re_lt_zero`) and the `s = 0` removable-singularity
   evaluations (`hurwitzZeta_zero_eval`, `jacksonIntegral_hurwitzZeta_zero`).

## Source correspondence

* `paper2.tex` Section 7.3 (`L851-884`), `L856-857` and `L865` errata.
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### Shifted Hurwitz zeta on `UnitAddCircle` -/

section ShiftedHurwitzZeta

/-- In `UnitAddCircle = ℝ ⧸ ℤ`, shifting a real representative by `1` leaves the point unchanged,
so `HurwitzZeta.hurwitzZeta ((a + 1 : ℝ) : UnitAddCircle) s` equals
`HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s`. -/
theorem hurwitzZeta_add_one (a : ℝ) (s : ℂ) :
    HurwitzZeta.hurwitzZeta ((a + 1 : ℝ) : UnitAddCircle) s =
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  rw [show (a + 1 : ℝ) = a + (1 : ℝ) by rfl, AddCircle.coe_add_period]

/-- Analytic continuation of `ζ(s, a + 1) = ζ(s, a) - a^{-s}` for `a ≥ 0`, avoiding the
periodicity identification `((a + 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle)`. -/
noncomputable def hurwitzZetaShiftOne (a : ℝ) (s : ℂ) : ℂ :=
  HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s)

theorem hurwitzZetaShiftOne_def (a : ℝ) (s : ℂ) :
    hurwitzZetaShiftOne a s = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s) := by
  rfl

theorem hurwitzZetaShiftOne_zero_left {s : ℂ} (hs : s ≠ 0) :
    hurwitzZetaShiftOne 0 s = riemannZeta s := by
  simp [hurwitzZetaShiftOne_def, HurwitzZeta.hurwitzZeta_zero, neg_ne_zero.mpr hs]

theorem hurwitzZetaShiftOne_one_left (s : ℂ) :
    hurwitzZetaShiftOne 1 s = riemannZeta s - 1 := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  simp [hurwitzZetaShiftOne_def, h1, HurwitzZeta.hurwitzZeta_zero]

/-- For `a ∈ [0, 1]` and `1 < s.re`, `hurwitzZetaShiftOne a s` equals
`∑' m : ℕ, (m + 1 + a)^{-s}`. -/
theorem hurwitzZetaShiftOne_hasSum_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (((m + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-s)) (hurwitzZetaShiftOne a s) := by
  have hsum := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs
  rw [← hasSum_nat_add_iff' 1] at hsum
  refine hsum.congr_fun (fun m ↦ ?_) |>.trans_eq ?_
  · rw [one_div, Complex.cpow_neg]
  · simp [hurwitzZetaShiftOne_def, one_div, Complex.cpow_neg]

private lemma summable_nat_add_rpow_neg {k : ℕ} {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℕ ↦ ((m : ℝ) + (k : ℝ)) ^ (-p) := by
  refine ((Real.summable_one_div_nat_add_rpow (k : ℝ) p).mpr hp).congr fun m ↦ ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) + (k : ℝ) := by positivity
  rw [abs_of_nonneg hm, one_div, Real.rpow_neg hm]

private lemma summable_nat_add_cpow_neg {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ ↦ ((m + k : ℕ) : ℂ) ^ (-s) := by
  have h1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) ^ (-s) :=
    ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)).congr
      fun m ↦ by rw [one_div, Complex.cpow_neg]
  exact ((summable_nat_add_iff (k - 1)).mpr h1).congr fun m ↦ by
    rw [show m + (k - 1) + 1 = m + k by omega]

private lemma riemannZeta_sub_one_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s - 1 = ∑' m : ℕ, ((m + 2 : ℕ) : ℂ) ^ (-s) := by
  have hsum := summable_nat_add_cpow_neg (k := 1) le_rfl hs
  have h1 : riemannZeta s = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact tsum_congr fun m ↦ by rw [one_div, Complex.cpow_neg]; push_cast; rfl
  rw [h1, hsum.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, Complex.one_cpow, add_sub_cancel_left]

private lemma norm_hurwitzZetaShiftOne_le_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    ‖hurwitzZetaShiftOne a s‖ ≤ ∑' m : ℕ, ((m : ℝ) + 1) ^ (-s.re) := by
  have hmaj : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-s.re) := by
    simpa using summable_nat_add_rpow_neg (k := 1) hs
  refine (hurwitzZetaShiftOne_hasSum_of_one_lt_re ha hs).norm_le_of_bounded hmaj.hasSum fun m ↦ ?_
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (m : ℝ) + 1 + a := by linarith [ha.1]
  rw [show (((m + 1 : ℕ) : ℂ) + (a : ℂ)) = (((m : ℝ) + 1 + a : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos2 (-s), Complex.neg_re]
  exact Real.rpow_le_rpow_of_nonpos hpos1 (by linarith [ha.1]) (by linarith)

private lemma choose_succ_mul {R : Type*} [Field R] [CharZero R] [BinomialRing R]
    (a : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose a (k + 1) = Ring.choose a k * (a - (k : R)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose a k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, h0] at h1
  simp only [pow_one, pow_zero, mul_one, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at h1
  have hfac : ((k.factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  exact mul_left_cancel₀ hfac (by linear_combination -h1)

private lemma norm_choose_neg_le (s : ℂ) (k : ℕ) :
    ‖Ring.choose (-s) k‖ ≤ (-1 : ℝ) ^ k * Ring.choose (-‖s‖) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnorm : ((k + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (k + 1)‖ =
        ‖Ring.choose (-s) k‖ * ‖-s - (k : ℂ)‖ := by
      have h := congrArg norm (choose_succ_mul (-s) k)
      rwa [norm_mul, norm_mul, Complex.norm_natCast] at h
    have hsub : ‖-s - (k : ℂ)‖ ≤ ‖s‖ + (k : ℝ) := (norm_sub_le _ _).trans (by simp)
    have hR := choose_succ_mul (-‖s‖) k
    have hk1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hmul : ((k + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (k + 1)‖ ≤
        ((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k + 1) * Ring.choose (-‖s‖) (k + 1)) := by
      calc
        ((k + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (k + 1)‖
            = ‖Ring.choose (-s) k‖ * ‖-s - (k : ℂ)‖ := hnorm
        _ ≤ ((-1 : ℝ) ^ k * Ring.choose (-‖s‖) k) * (‖s‖ + (k : ℝ)) :=
          mul_le_mul ih hsub (norm_nonneg _) ((norm_nonneg _).trans ih)
        _ = (-1 : ℝ) ^ (k + 1) * (Ring.choose (-‖s‖) k * (-‖s‖ - (k : ℝ))) := by
          rw [hk1]; ring
        _ = ((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k + 1) * Ring.choose (-‖s‖) (k + 1)) := by
          rw [← hR]; ring
    exact le_of_mul_le_mul_left hmul (by positivity)

private lemma pow_neg_one_mul_choose_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * Ring.choose (-r) k := by
  have h := (norm_nonneg (Ring.choose (-(r : ℂ)) k)).trans (norm_choose_neg_le (r : ℂ) k)
  simpa only [Complex.norm_real, Real.norm_of_nonneg hr] using h

private lemma norm_riemannZeta_add_nat_le_of_le {s : ℂ} {p : ℝ} (hp : 1 < p) (hps : p ≤ s.re)
    (k : ℕ) :
    ‖riemannZeta (s + (k : ℂ))‖ ≤ ∑' m : ℕ, ((m : ℝ) + 1) ^ (-p) := by
  have hm_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-p) := by
    simpa using summable_nat_add_rpow_neg (k := 1) hp
  have hsk : 1 < (s + (k : ℂ)).re := by simp; linarith
  have hzs := summable_nat_add_cpow_neg (k := 1) le_rfl hsk
  have hzeta : riemannZeta (s + (k : ℂ)) = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-(s + (k : ℂ))) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsk]
    exact tsum_congr fun m ↦ by rw [one_div, Complex.cpow_neg]; push_cast; rfl
  rw [hzeta]
  refine hzs.hasSum.norm_le_of_bounded hm_sum.hasSum fun m ↦ ?_
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  rw [show ((m + 1 : ℕ) : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hm1 (-(s + (k : ℂ))), Complex.neg_re,
    show (s + (k : ℂ)).re = s.re + (k : ℝ) by simp]
  exact Real.rpow_le_rpow_of_exponent_le hm1_ge (by linarith)

end ShiftedHurwitzZeta

/-! ### Divergence in the stated region (`paper2.tex:856-857, 865`) -/

section DivergenceErrata

private lemma norm_one_sub_ofReal {r : ℝ} (hr : r ≤ 1) : ‖1 - (r : ℂ)‖ = 1 - r := by
  rw [show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr)]

/-- Counterexample at `paper2.tex:856-857, 865`: for `0 < q < 1` and `1 < s.re`, the Jackson
sum `∑_{n ≥ 0} q^n ζ(s, q^n)` defining `∫_0^1 ζ(s, a) d_q a` diverges because `q^n (q^n)^{-s}`
has norm `(q^{1 - s.re})^n ≥ 1`. -/
theorem not_summable_hurwitzZeta_jackson {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 1 < s.re) :
    ¬ Summable fun n : ℕ ↦
      (q : ℂ) ^ n * HurwitzZeta.hurwitzZeta ((q ^ n : ℝ) : UnitAddCircle) s := by
  intro hsum
  let g : ℕ → ℂ := fun n ↦ (q : ℂ) ^ n * hurwitzZetaShiftOne (q ^ n) s
  let f : ℕ → ℂ := fun n ↦ (q : ℂ) ^ n * ((q ^ n : ℝ) : ℂ) ^ (-s)
  have hg_sum : Summable g := by
    let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-s.re)
    refine (((summable_geometric_of_lt_one hq0.le hq1).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
    have hqn : q ^ n ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hq0.le n, pow_le_one₀ hq0.le hq1.le⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (norm_hurwitzZetaShiftOne_le_of_one_lt_re hqn hs)
      (pow_nonneg hq0.le n)
  have hf_sum : Summable f := by
    have hfg : (fun n : ℕ ↦
        (q : ℂ) ^ n * HurwitzZeta.hurwitzZeta ((q ^ n : ℝ) : UnitAddCircle) s - g n) = f := by
      ext n; dsimp only [g, f]; rw [hurwitzZetaShiftOne_def]; ring
    simpa only [hfg] using hsum.sub hg_sum
  have hf_ge : ∀ n : ℕ, 1 ≤ ‖f n‖ := by
    intro n
    have hqn_pos : 0 < q ^ n := pow_pos hq0 n
    have hqn_le : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    dsimp only [f]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hqn_pos (-s), Complex.neg_re]
    have h1 : (1 : ℝ) ≤ (q ^ n) ^ (1 - s.re) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hqn_pos hqn_le (by linarith)
    have h2 : (q ^ n) ^ (1 - s.re) = q ^ n * (q ^ n) ^ (-s.re) := by
      rw [sub_eq_add_neg, Real.rpow_add hqn_pos, Real.rpow_one]
    linarith
  have hlim_norm := hf_sum.tendsto_atTop_zero.norm
  rw [norm_zero] at hlim_norm
  linarith [ge_of_tendsto hlim_norm (.of_forall hf_ge)]

/-- Concrete `q = 1/2, s = 2` refutation of the LHS Jackson integral at `paper2.tex:857`. -/
theorem not_summable_hurwitzZeta_jackson_at_two :
    ¬ Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) : ℂ) ^ n *
        HurwitzZeta.hurwitzZeta (((1 / 2 : ℝ) ^ n : ℝ) : UnitAddCircle) 2 :=
  not_summable_hurwitzZeta_jackson (by norm_num) (by norm_num) (by norm_num)

private lemma norm_choose_neg_ge_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    1 ≤ ‖Ring.choose (-s) k‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnorm : ((k + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (k + 1)‖ =
        ‖Ring.choose (-s) k‖ * ‖-s - (k : ℂ)‖ := by
      have h := congrArg norm (choose_succ_mul (-s) k)
      rwa [norm_mul, norm_mul, Complex.norm_natCast] at h
    have hre : ((k + 1 : ℕ) : ℝ) ≤ ‖-s - (k : ℂ)‖ := by
      have h1 : s.re + (k : ℝ) ≤ ‖s + (k : ℂ)‖ := by simpa using Complex.re_le_norm (s + (k : ℂ))
      rw [show -s - (k : ℂ) = -(s + (k : ℂ)) by ring, norm_neg]
      push_cast; linarith
    have hmul : ((k + 1 : ℕ) : ℝ) * 1 ≤ ((k + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (k + 1)‖ := by
      rw [hnorm, mul_comm _ 1]; exact mul_le_mul ih hre (by positivity) (by positivity)
    exact le_of_mul_le_mul_left hmul (by positivity)

private lemma tendsto_riemannZeta_add_nat_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun k : ℕ ↦ riemannZeta (s + (k : ℂ))) atTop (𝓝 1) := by
  have hmaj : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-s.re) := by
    simpa using summable_nat_add_rpow_neg (k := 2) hs
  let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ (-s.re)
  have hbound : ∀ k : ℕ, ‖riemannZeta (s + (k : ℂ)) - 1‖ ≤ C * (1 / 2 : ℝ) ^ k := by
    intro k
    have hsk : 1 < (s + (k : ℂ)).re := by simp; linarith
    rw [riemannZeta_sub_one_eq_tsum hsk]
    have htail := summable_nat_add_cpow_neg (k := 2) (by norm_num) hsk
    refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
    have hterm : ∀ m : ℕ, ‖((m + 2 : ℕ) : ℂ) ^ (-(s + (k : ℂ)))‖ ≤
        ((m : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ k := by
      intro m
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [show ((m + 2 : ℕ) : ℂ) = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hm0 (-(s + (k : ℂ))), Complex.neg_re,
        show (s + (k : ℂ)).re = s.re + (k : ℝ) by simp, neg_add, Real.rpow_add hm0,
        Real.rpow_neg hm0.le (k : ℝ), Real.rpow_natCast]
      have hpow : (((m : ℝ) + 2) ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
        rw [← inv_pow]
        simpa only [one_div] using
          pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hm2) k
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      ∑' m : ℕ, ‖((m + 2 : ℕ) : ℂ) ^ (-(s + (k : ℂ)))‖
          ≤ ∑' m : ℕ, ((m : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ k :=
        htail.norm.tsum_le_tsum hterm (hmaj.mul_right _)
      _ = C * (1 / 2 : ℝ) ^ k := tsum_mul_right
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C)

/-- Counterexample at `paper2.tex:856-857`: for `0 < q < 1` and `1 < s.re`, the right-hand
Kurokawa series `∑_k \binom{-s}{k} ζ(s + k) / [k + 1]_q` also diverges because
`|\binom{-s}{k}| ≥ 1`, `ζ(s + k) → 1`, and `[k + 1]_q → (1 - q)⁻¹`. -/
theorem not_summable_hurwitzZeta_kurokawa_rhs {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 1 < s.re) :
    ¬ Summable fun k : ℕ ↦
      Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) / QAnalogue.qInt (q : ℂ) (k + 1) := by
  intro hsum
  have hzero := hsum.tendsto_atTop_zero.norm
  rw [norm_zero] at hzero
  have hzeta : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ ‖riemannZeta (s + (k : ℂ))‖ := by
    have h1 := (tendsto_riemannZeta_add_nat_of_one_lt_re hs).norm
    rw [norm_one] at h1; exact h1.eventually (Ici_mem_nhds (by norm_num))
  have hqne1 : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq1.ne
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hlower : ∀ᶠ k : ℕ in atTop,
      (1 - q) / 2 ≤
        ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) / QAnalogue.qInt (q : ℂ) (k + 1)‖ := by
    filter_upwards [hzeta] with k hk
    have hqint_pos : 0 < ‖QAnalogue.qInt (q : ℂ) (k + 1)‖ :=
      norm_pos_iff.mpr (QCalculus.qInt_ne_zero_of_norm_lt_one
        (by simpa [Real.norm_of_nonneg hq0.le] using hq1) (Nat.succ_ne_zero k))
    have hqint_le : ‖QAnalogue.qInt (q : ℂ) (k + 1)‖ ≤ (1 - q)⁻¹ := by
      rw [QCalculus.qInt_eq_one_sub_pow_div hqne1, norm_div]
      have hnum : ‖1 - (q : ℂ) ^ (k + 1)‖ ≤ 1 := by
        rw [← Complex.ofReal_pow, norm_one_sub_ofReal (pow_le_one₀ hq0.le hq1.le)]
        linarith [pow_pos hq0 (k + 1)]
      rw [norm_one_sub_ofReal hq1.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_right hnum h1q_pos.le
    rw [norm_div, norm_mul]
    calc
      (1 - q) / 2 = (1 * (1 / 2 : ℝ)) / (1 - q)⁻¹ := by field_simp [h1q_pos.ne']
      _ ≤ (‖Ring.choose (-s) k‖ * ‖riemannZeta (s + (k : ℂ))‖) /
            ‖QAnalogue.qInt (q : ℂ) (k + 1)‖ :=
        div_le_div₀ (by positivity) (mul_le_mul (norm_choose_neg_ge_one_of_one_lt_re hs k) hk
          (by positivity) (by positivity)) hqint_pos hqint_le
  linarith [ge_of_tendsto hzero hlower]

/-- Concrete `q = 1/2, s = 2` refutation of the RHS Kurokawa series at `paper2.tex:857`. -/
theorem not_summable_hurwitzZeta_kurokawa_rhs_at_two :
    ¬ Summable fun k : ℕ ↦
      Ring.choose (-(2 : ℂ)) k * riemannZeta (2 + (k : ℂ)) /
        QAnalogue.qInt (1 / 2 : ℂ) (k + 1) := by
  simpa using not_summable_hurwitzZeta_kurokawa_rhs (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (s := (2 : ℂ)) (by norm_num)

end DivergenceErrata

/-! ### Repair 1: `1 < s.re` and `0 ≤ a, b < 1` -/

section RepairOne

private lemma summable_prod_of_mul_nonneg {a b : ℕ → ℝ} {B : ℝ}
    (ha : Summable a) (ha0 : ∀ m, 0 ≤ a m) (hb : HasSum b B) (hb0 : ∀ k, 0 ≤ b k) :
    Summable fun p : ℕ × ℕ ↦ a p.1 * b p.2 := by
  rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (ha0 p.1) (hb0 p.2)]
  refine ⟨fun m ↦ hb.summable.mul_left (a m), ?_⟩
  have heq : (fun m : ℕ ↦ ∑' k : ℕ, a m * b k) = fun m ↦ a m * B :=
    funext fun m ↦ by rw [tsum_mul_left, hb.tsum_eq]
  rw [heq]; exact ha.mul_right B

private lemma tsum_comm_of_summable_norm {f : ℕ → ℕ → ℂ}
    (hf : Summable fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :
    (∑' m : ℕ, ∑' k : ℕ, f m k) = ∑' k : ℕ, ∑' m : ℕ, f m k :=
  (hf.congr fun _ ↦ rfl).of_norm.tsum_comm.symm

private noncomputable def shiftTerm (m₀ : ℕ) (a : ℝ) (w : ℂ) (m k : ℕ) : ℂ :=
  Ring.choose (-w) k * ((m + m₀ : ℕ) : ℂ) ^ (-w - (k : ℂ)) * (a : ℂ) ^ k

private lemma summable_norm_shiftTerm {m₀ : ℕ} (hm0 : 1 ≤ m₀) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < (m₀ : ℝ)) {w : ℂ} (hw : 1 < w.re) :
    Summable fun p : ℕ × ℕ ↦ ‖shiftTerm m₀ a w p.1 p.2‖ := by
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hr0 : 0 ≤ a / (m₀ : ℝ) := div_nonneg ha0 hm0_pos.le
  have hr1 : a / (m₀ : ℝ) < 1 := (div_lt_one hm0_pos).mpr ha1
  have hb_hasSum : HasSum
      (fun k : ℕ ↦ ((-1 : ℝ) ^ k * Ring.choose (-‖w‖) k) * (a / (m₀ : ℝ)) ^ k)
      ((1 - a / (m₀ : ℝ)) ^ (-‖w‖)) := by
    have h0 := Real.hasSum_choose_mul_pow (-‖w‖) (t := -(a / (m₀ : ℝ)))
      (by simpa [abs_of_nonneg hr0] using hr1)
    rw [← sub_eq_add_neg] at h0
    refine h0.congr_fun fun k ↦ ?_
    rw [neg_eq_neg_one_mul (a / (m₀ : ℝ)), mul_pow]; ring
  have hm_sum : Summable fun m : ℕ ↦ ((m : ℝ) + (m₀ : ℝ)) ^ (-w.re) := by
    simpa using summable_nat_add_rpow_neg (k := m₀) hw
  have hmaj := summable_prod_of_mul_nonneg hm_sum (fun _ ↦ by positivity) hb_hasSum fun k ↦
    mul_nonneg (pow_neg_one_mul_choose_nonneg (norm_nonneg w) k) (pow_nonneg hr0 k)
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, k⟩ ↦ ?_
  dsimp only [shiftTerm]
  have hm_pos : (0 : ℝ) < (m : ℝ) + (m₀ : ℝ) := by positivity
  have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) + (m₀ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow : ‖((m + m₀ : ℕ) : ℂ) ^ (-w - (k : ℂ))‖ ≤
      ((m : ℝ) + (m₀ : ℝ)) ^ (-w.re) * ((m₀ : ℝ)⁻¹) ^ k := by
    rw [show ((m + m₀ : ℕ) : ℂ) = (((m : ℝ) + (m₀ : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hm_pos (-w - (k : ℂ)),
      show (-w - (k : ℂ)).re = -w.re + -(k : ℝ) by simp [sub_eq_add_neg],
      Real.rpow_add hm_pos, Real.rpow_neg hm_pos.le (k : ℝ), Real.rpow_natCast]
    have hinv : (((m : ℝ) + (m₀ : ℝ)) ^ k)⁻¹ ≤ ((m₀ : ℝ)⁻¹) ^ k := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hm0_pos hm_ge) k
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0]
  calc
    ‖Ring.choose (-w) k‖ * ‖((m + m₀ : ℕ) : ℂ) ^ (-w - (k : ℂ))‖ * a ^ k
        ≤ ((-1 : ℝ) ^ k * Ring.choose (-‖w‖) k) *
            (((m : ℝ) + (m₀ : ℝ)) ^ (-w.re) * ((m₀ : ℝ)⁻¹) ^ k) * a ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul (norm_choose_neg_le w k) hpow (norm_nonneg _)
        (pow_neg_one_mul_choose_nonneg (norm_nonneg w) k)) (pow_nonneg ha0 k)
    _ = ((m : ℝ) + (m₀ : ℝ)) ^ (-w.re) *
          (((-1 : ℝ) ^ k * Ring.choose (-‖w‖) k) * (a / (m₀ : ℝ)) ^ k) := by
        rw [div_pow, inv_pow]; ring

private lemma shiftTerm_tsum_k {m₀ : ℕ} (hm0 : 1 ≤ m₀) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < (m₀ : ℝ)) (w : ℂ) (m : ℕ) :
    (∑' k : ℕ, shiftTerm m₀ a w m k) = (((m + m₀ : ℕ) : ℂ) + (a : ℂ)) ^ (-w) := by
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hz : ‖(a : ℂ) / ((m + m₀ : ℕ) : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0, Complex.norm_natCast]
    have hden : (m₀ : ℝ) ≤ ((m + m₀ : ℕ) : ℝ) := by push_cast; linarith
    exact (div_le_div_of_nonneg_left ha0 hm0_pos hden).trans_lt ((div_lt_one hm0_pos).mpr ha1)
  have hbin := (Complex.hasSum_choose_mul_pow (-w) hz).mul_left (((m + m₀ : ℕ) : ℂ) ^ (-w))
  have hprod_pow : ((m + m₀ : ℕ) : ℂ) ^ (-w) * (1 + (a : ℂ) / ((m + m₀ : ℕ) : ℂ)) ^ (-w) =
      (((m + m₀ : ℕ) : ℂ) + (a : ℂ)) ^ (-w) := by
    have hm_pos : (0 : ℝ) < ((m + m₀ : ℕ) : ℝ) := by positivity
    have h1z_pos : (0 : ℝ) < 1 + a / ((m + m₀ : ℕ) : ℝ) := by positivity
    have hz_real : (1 + (a : ℂ) / ((m + m₀ : ℕ) : ℂ)) =
        ((1 + a / ((m + m₀ : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hm_real : ((m + m₀ : ℕ) : ℂ) = (((m + m₀ : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hz_real, hm_real, ← Complex.mul_cpow_ofReal_nonneg hm_pos.le h1z_pos.le]
    congr 1; rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; rw [mul_add, mul_div_cancel₀ _ hm_pos.ne', mul_one]
  refine (hbin.congr_fun fun k ↦ ?_).tsum_eq.trans hprod_pow
  dsimp only [shiftTerm]
  have hm_ne : ((m + m₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow, ← Complex.cpow_natCast ((m + m₀ : ℕ) : ℂ) k,
    sub_eq_add_neg, Complex.cpow_add _ _ hm_ne, Complex.cpow_neg, Complex.cpow_neg]; ring

private lemma shift_fubini_of_one_lt_re {m₀ : ℕ} (hm0 : 1 ≤ m₀) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < (m₀ : ℝ)) {w : ℂ} (hw : 1 < w.re) :
    (∑' m : ℕ, (((m + m₀ : ℕ) : ℂ) + (a : ℂ)) ^ (-w)) =
      ∑' k : ℕ, Ring.choose (-w) k * (∑' m : ℕ, ((m + m₀ : ℕ) : ℂ) ^ (-w - (k : ℂ))) *
        (a : ℂ) ^ k := by
  calc (∑' m : ℕ, (((m + m₀ : ℕ) : ℂ) + (a : ℂ)) ^ (-w))
      = ∑' m : ℕ, ∑' k : ℕ, shiftTerm m₀ a w m k :=
        tsum_congr fun m ↦ (shiftTerm_tsum_k hm0 ha0 ha1 w m).symm
    _ = ∑' k : ℕ, ∑' m : ℕ, shiftTerm m₀ a w m k :=
        tsum_comm_of_summable_norm (summable_norm_shiftTerm hm0 ha0 ha1 hw)
    _ = _ := tsum_congr fun k ↦ by
        rw [show (fun m : ℕ ↦ shiftTerm m₀ a w m k) = fun m ↦
          (Ring.choose (-w) k * (a : ℂ) ^ k) * ((m + m₀ : ℕ) : ℂ) ^ (-w - (k : ℂ)) by
          ext m; dsimp only [shiftTerm]; ring, tsum_mul_left]; ring

private lemma summable_choose_zeta_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun k : ℕ ↦ ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ * a ^ k := by
  let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-s.re)
  have hbinom : HasSum (fun k : ℕ ↦ Ring.choose (-‖s‖) k * (-a) ^ k) ((1 - a) ^ (-‖s‖)) := by
    simpa [sub_eq_add_neg] using Real.hasSum_choose_mul_pow (-‖s‖) (t := -a)
      (by simpa [abs_of_nonneg ha0] using ha1)
  refine (hbinom.summable.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [norm_mul, show Ring.choose (-‖s‖) k * (-a) ^ k =
      ((-1 : ℝ) ^ k * Ring.choose (-‖s‖) k) * a ^ k by
      rw [neg_eq_neg_one_mul a, mul_pow]; ring]
  calc
    ‖Ring.choose (-s) k‖ * ‖riemannZeta (s + (k : ℂ))‖ * a ^ k
        ≤ ((-1 : ℝ) ^ k * Ring.choose (-‖s‖) k) * C * a ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_choose_neg_le s k) (norm_riemannZeta_add_nat_le_of_le hs le_rfl k)
          (norm_nonneg _) (pow_neg_one_mul_choose_nonneg (norm_nonneg s) k)) (pow_nonneg ha0 k)
    _ = C * (((-1 : ℝ) ^ k * Ring.choose (-‖s‖) k) * a ^ k) := by ring

/-- Repaired shifted Hurwitz zeta expansion for `1 < s.re` and `0 ≤ a < 1`
(`paper2.tex:868-870` repair): `ζ(s, a + 1) = ∑' k, \binom{-s}{k} ζ(s + k) a^k`. -/
theorem hurwitzZetaShiftOne_eq_tsum_of_one_lt_re {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k)
      (hurwitzZetaShiftOne a s) := by
  have hk_sum : Summable fun k : ℕ ↦
      Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k :=
    ((summable_choose_zeta_real ha0 ha1 hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0]).of_norm
  have hfub := shift_fubini_of_one_lt_re (m₀ := 1) le_rfl ha0 (by simpa using ha1) hs
  have hzeta : ∀ k : ℕ, (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-s - (k : ℂ))) =
      riemannZeta (s + (k : ℂ)) := fun k ↦ by
    have hsk : 1 < (s + (k : ℂ)).re := by simp; linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsk]
    exact tsum_congr fun m ↦ by
      rw [one_div, ← Complex.cpow_neg, show -(s + (k : ℂ)) = -s - (k : ℂ) by ring]; push_cast; rfl
  have heq : (∑' k : ℕ, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k) =
      hurwitzZetaShiftOne a s := by
    calc (∑' k : ℕ, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k)
        = ∑' k : ℕ, Ring.choose (-s) k *
            (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-s - (k : ℂ))) * (a : ℂ) ^ k :=
          tsum_congr fun k ↦ by rw [hzeta k]
      _ = ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) + (a : ℂ)) ^ (-s) := hfub.symm
      _ = hurwitzZetaShiftOne a s :=
          (hurwitzZetaShiftOne_hasSum_of_one_lt_re ⟨ha0, ha1.le⟩ hs).tsum_eq
  rw [← heq]; exact hk_sum.hasSum

/-- Repaired Jackson integral of `ζ(s, a + 1)` on `[0, b]` for `1 < s.re` and `0 ≤ b < 1`:
shifting the upper limit away from `1` restores absolute convergence. -/
theorem jacksonIntegral_hurwitzZetaShiftOne_of_lt_one {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) {s : ℂ} (hs : 1 < s.re) :
    QCalculus.jacksonIntegral (q : ℂ) (fun a : ℂ ↦ hurwitzZetaShiftOne a.re s) (b : ℂ) =
      ∑' k : ℕ, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) *
        ((b : ℂ) ^ (k + 1) / QAnalogue.qInt (q : ℂ) (k + 1)) := by
  let c : ℕ → ℂ := fun k ↦ Ring.choose (-s) k * riemannZeta (s + (k : ℂ))
  have habs : Summable fun k : ℕ ↦ ‖c k‖ * (max ‖(0 : ℂ)‖ ‖(b : ℂ)‖) ^ k := by
    have hmax : max ‖(0 : ℂ)‖ ‖(b : ℂ)‖ = b := by
      simp [Complex.norm_real, Real.norm_of_nonneg hb0, hb0]
    rw [hmax]; exact summable_choose_zeta_real hb0 hb1 hs
  have hint := jacksonIntegralInterval_tsum (q := (q : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1) habs
  rw [QCalculus.jacksonIntegralInterval_def, QCalculus.jacksonIntegral_zero_right, sub_zero]
    at hint
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero] at hint
  rw [← hint, QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hre_val : ((b : ℂ) * (q : ℂ) ^ n).re = b * q ^ n := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm := (hurwitzZetaShiftOne_eq_tsum_of_one_lt_re (mul_nonneg hb0 (pow_nonneg hq0.le n))
    ((mul_le_of_le_one_right hb0 (pow_le_one₀ hq0.le hq1.le)).trans_lt hb1) hs).tsum_eq
  rw [hre_val, ← hterm]
  congr 1; exact tsum_congr fun k ↦ by push_cast; ring

end RepairOne

/-! ### Repair 2: Kurokawa–Mimachi–Wakayama (`s.re < 1`, `s + k ≠ 1`) and `s = 0` -/

section RepairTwo

private lemma norm_choose_neg_le_rpow (s : ℂ) (p : ℝ) (hp : 0 < p) (hps : p < 1 - s.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖Ring.choose (-s) N‖ ≤ C * ((N : ℝ) + 1) ^ (-p) := by
  have hcoeff : 0 < 2 * (1 - p - s.re) := by linarith
  obtain ⟨J₁, hJ1⟩ := exists_nat_gt (|((1 - p) ^ 2 - s.re ^ 2 - s.im ^ 2)| / (2 * (1 - p - s.re)))
  obtain ⟨J₂, hJ2⟩ := exists_nat_gt p
  let J₀ : ℕ := max J₁ J₂
  have hstep : ∀ j : ℕ, J₀ ≤ j →
      ‖-s - (j : ℂ)‖ / (j + 1 : ℝ) ≤ Real.exp (-p / (j + 1 : ℝ)) := by
    intro j hj
    have hj1 : (J₁ : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_left _ _) hj)
    have hj2 : (J₂ : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_right _ _) hj)
    have hnonneg : 0 ≤ (j : ℝ) + 1 - p := by linarith
    have hpoly : 0 ≤ 2 * (1 - p - s.re) * j + ((1 - p) ^ 2 - s.re ^ 2 - s.im ^ 2) := by
      have hm : |((1 - p) ^ 2 - s.re ^ 2 - s.im ^ 2)| < 2 * (1 - p - s.re) * j := by
        rw [div_lt_iff₀ hcoeff] at hJ1
        exact hJ1.trans_le (by
          rw [mul_comm (J₁ : ℝ)]; exact mul_le_mul_of_nonneg_left hj1 hcoeff.le)
      linarith [neg_abs_le ((1 - p) ^ 2 - s.re ^ 2 - s.im ^ 2)]
    have hsq : ‖-s - (j : ℂ)‖ ^ 2 ≤ ((j : ℝ) + 1 - p) ^ 2 := by
      rw [show -s - (j : ℂ) = -(s + (j : ℂ)) by ring, norm_neg,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
      linarith
    have hnorm : ‖-s - (j : ℂ)‖ ≤ (j : ℝ) + 1 - p := by nlinarith [norm_nonneg (-s - (j : ℂ))]
    have hjpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hdiv : ‖-s - (j : ℂ)‖ / (j + 1 : ℝ) ≤ 1 + -p / (j + 1 : ℝ) := by
      calc ‖-s - (j : ℂ)‖ / (j + 1 : ℝ) ≤ ((j : ℝ) + 1 - p) / (j + 1 : ℝ) :=
          div_le_div_of_nonneg_right hnorm hjpos.le
        _ = 1 + -p / (j + 1 : ℝ) := by field_simp [hjpos.ne']; ring
    linarith [Real.add_one_le_exp (-p / (j + 1 : ℝ))]
  have hexp_bound : ∀ N : ℕ, J₀ ≤ N →
      ‖Ring.choose (-s) N‖ ≤ ‖Ring.choose (-s) J₀‖ *
        Real.exp (-p * ∑ j ∈ Finset.Ico J₀ N, (1 : ℝ) / (j + 1 : ℝ)) := by
    intro N hJN
    induction N, hJN using Nat.le_induction with
    | base => simp
    | succ N hJN ih =>
      have hC := congrArg norm (choose_succ_mul (-s) N)
      rw [norm_mul, norm_mul, Complex.norm_natCast] at hC
      have hnext : ‖Ring.choose (-s) (N + 1)‖ =
          ‖Ring.choose (-s) N‖ * (‖-s - (N : ℂ)‖ / (N + 1 : ℝ)) := by
        rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring] at hC
        field_simp [show (0 : ℝ) < (N : ℝ) + 1 by positivity]; linarith [hC]
      rw [hnext, Finset.sum_Ico_succ_top hJN]
      calc ‖Ring.choose (-s) N‖ * (‖-s - (N : ℂ)‖ / (N + 1 : ℝ))
          ≤ (‖Ring.choose (-s) J₀‖ *
              Real.exp (-p * ∑ j ∈ Finset.Ico J₀ N, (1 : ℝ) / (j + 1 : ℝ))) *
              Real.exp (-p / (N + 1 : ℝ)) :=
            mul_le_mul ih (hstep N hJN) (by positivity) (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrpow_tail : ∀ N : ℕ, J₀ ≤ N →
      ‖Ring.choose (-s) N‖ ≤ ‖Ring.choose (-s) J₀‖ * (J₀ + 1 : ℝ) ^ p * (N + 1 : ℝ) ^ (-p) := by
    intro N hJN
    have hsum_ge : Real.log (N + 1 : ℝ) - Real.log (J₀ + 1 : ℝ) ≤
        ∑ j ∈ Finset.Ico J₀ N, (1 : ℝ) / (j + 1 : ℝ) := by
      induction N, hJN using Nat.le_induction with
      | base => simp
      | succ N hJN ih =>
        have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
        have hN2 : (0 : ℝ) < (N + 2 : ℝ) := by positivity
        have hstep_log : Real.log (N + 2 : ℝ) - Real.log (N + 1 : ℝ) ≤ (1 : ℝ) / (N + 1 : ℝ) := by
          rw [← Real.log_div hN2.ne' hN1.ne']
          exact (Real.log_le_sub_one_of_pos (div_pos hN2 hN1)).trans_eq
            (by field_simp [hN1.ne']; ring)
        rw [Finset.sum_Ico_succ_top hJN,
          show ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 by push_cast; ring]
        linarith
    have hexp_le : Real.exp (-p * ∑ j ∈ Finset.Ico J₀ N, (1 : ℝ) / (j + 1 : ℝ)) ≤
        (J₀ + 1 : ℝ) ^ p * (N + 1 : ℝ) ^ (-p) := by
      calc Real.exp (-p * ∑ j ∈ Finset.Ico J₀ N, (1 : ℝ) / (j + 1 : ℝ))
          ≤ Real.exp (-p * (Real.log (N + 1 : ℝ) - Real.log (J₀ + 1 : ℝ))) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (p * Real.log (J₀ + 1 : ℝ)) * Real.exp ((-p) * Real.log (N + 1 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (J₀ + 1 : ℝ) ^ p * (N + 1 : ℝ) ^ (-p) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
              mul_comm p, mul_comm (-p)]
    exact (hexp_bound N hJN).trans
      ((mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)).trans_eq (by ring))
  let C₀ : ℝ := ∑ k ∈ Finset.range (J₀ + 1), ‖Ring.choose (-s) k‖ * (k + 1 : ℝ) ^ p
  let C : ℝ := C₀ + ‖Ring.choose (-s) J₀‖ * (J₀ + 1 : ℝ) ^ p
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, by positivity, fun N ↦ ?_⟩
  by_cases hN : N ≤ J₀
  · have hterm_le := Finset.single_le_sum
      (f := fun k : ℕ ↦ ‖Ring.choose (-s) k‖ * (k + 1 : ℝ) ^ p)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
    have heq1 : ‖Ring.choose (-s) N‖ =
        (‖Ring.choose (-s) N‖ * ((N : ℝ) + 1) ^ p) * ((N : ℝ) + 1) ^ (-p) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    rw [heq1]
    exact mul_le_mul_of_nonneg_right (hterm_le.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)
  · exact (hrpow_tail N (Nat.le_of_not_ge hN)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity))

private noncomputable def chooseRemainder (s : ℂ) (N : ℕ) : ℂ :=
  ((N : ℂ) * Ring.choose (-s) N) *
    ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) ^ (N - 1) * (1 + (t : ℂ)) ^ (-s - (N : ℂ))

private lemma hasDerivAt_one_add_ofReal_cpow {t : ℝ} (ht : 0 ≤ t) (c : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (1 + (x : ℂ)) ^ c) (c * (1 + (t : ℂ)) ^ (c - 1)) t := by
  have hbase : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_add 1
  have hslit : (1 + (t : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  simpa only [mul_one] using (hbase.cpow_const hslit).comp_ofReal

private lemma chooseRemainder_one (s : ℂ) : chooseRemainder s 1 = (2 : ℂ) ^ (-s) - 1 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (-s) * (1 + (t : ℂ)) ^ (-s - 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ContinuousOn.const_mul (ContinuousOn.cpow_const
      (continuous_const.add Complex.continuous_ofReal).continuousOn
      fun t ht ↦ Or.inl (by simp; linarith [ht.1])) (-s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_one_add_ofReal_cpow (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact ht.1) (-s)) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [chooseRemainder, Nat.cast_one, one_mul, Ring.choose_one_right,
    Nat.sub_self, pow_zero]
  simpa [one_add_one_eq_two] using hftc

private lemma chooseRemainder_succ (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    chooseRemainder s N = Ring.choose (-s) N + chooseRemainder s (N + 1) := by
  let u : ℝ → ℂ := fun t ↦ -(((1 - t : ℝ) : ℂ) ^ N) / (N : ℂ)
  let v : ℝ → ℂ := fun t ↦ (1 + (t : ℂ)) ^ (-s - (N : ℂ))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ∀ t : ℝ, HasDerivAt u (((1 - t : ℝ) : ℂ) ^ (N - 1)) t := fun t ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).ofReal_comp
    convert (hsub.pow N).neg.div_const (N : ℂ) using 1
    field_simp [hN0]
  have huv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ u x * v x)
        (((1 - t : ℝ) : ℂ) ^ (N - 1) * (1 + (t : ℂ)) ^ (-s - (N : ℂ)) -
          ((-s - (N : ℂ)) / (N : ℂ)) *
            (((1 - t : ℝ) : ℂ) ^ N * (1 + (t : ℂ)) ^ (-s - ((N + 1 : ℕ) : ℂ)))) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hv : HasDerivAt v ((-s - (N : ℂ)) * (1 + (t : ℂ)) ^ (-s - ((N + 1 : ℕ) : ℂ))) t := by
      have h := hasDerivAt_one_add_ofReal_cpow ht.1 (-s - (N : ℂ))
      rwa [show -s - (N : ℂ) - 1 = -s - ((N + 1 : ℕ) : ℂ) by push_cast; ring] at h
    convert (hu t).mul hv using 1; dsimp only [u, v]; ring
  have hint_fn : ∀ (m : ℕ) (w : ℂ), ContinuousOn
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ m * (1 + (t : ℂ)) ^ w) (Icc 0 1) := fun m w ↦
    ContinuousOn.mul
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow m).continuousOn
      (ContinuousOn.cpow_const (continuous_const.add Complex.continuous_ofReal).continuousOn
        fun t ht ↦ Or.inl (by simp; linarith [ht.1]))
  have hint1 := (hint_fn (N - 1) (-s - (N : ℂ))).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num)
  have hint2 := ((hint_fn N (-s - ((N + 1 : ℕ) : ℂ))).const_mul
    ((-s - (N : ℂ)) / (N : ℂ))).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt huv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hu1 : u 1 * v 1 - u 0 * v 0 = 1 / (N : ℂ) := by
    simp only [u, v, sub_self, Complex.ofReal_zero, zero_pow (by omega : N ≠ 0), neg_zero,
      zero_div, zero_mul, sub_zero, Complex.ofReal_one, one_pow, add_zero, Complex.one_cpow,
      mul_one, zero_sub]
    ring
  rw [hu1] at hftc
  have hscaled := congrArg (fun z : ℂ ↦ ((N : ℂ) * Ring.choose (-s) N) * z) hftc
  have hcoeff : ((N : ℂ) * Ring.choose (-s) N) * ((-s - (N : ℂ)) / (N : ℂ)) =
      ((N + 1 : ℕ) : ℂ) * Ring.choose (-s) (N + 1) := by
    calc
      ((N : ℂ) * Ring.choose (-s) N) * ((-s - (N : ℂ)) / (N : ℂ))
          = Ring.choose (-s) N * (-s - (N : ℂ)) * ((N : ℂ) / (N : ℂ)) := by ring
      _ = ((N + 1 : ℕ) : ℂ) * Ring.choose (-s) (N + 1) := by
          rw [div_self hN0, mul_one, ← choose_succ_mul]
  have h1 : ((N : ℂ) * Ring.choose (-s) N) * (1 / (N : ℂ)) = Ring.choose (-s) N := by
    field_simp [hN0]
  dsimp only [chooseRemainder]; rw [Nat.add_sub_cancel]
  rw [mul_sub, ← mul_assoc, hcoeff, h1] at hscaled
  linear_combination hscaled

private lemma chooseRemainder_eq_sub_sum (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℂ) ^ (-s) - ∑ k ∈ Finset.range N, Ring.choose (-s) k = chooseRemainder s N := by
  induction N, hN using Nat.le_induction with
  | base => simp [chooseRemainder_one]
  | succ N hN ih =>
    rw [Finset.sum_range_succ]; rw [chooseRemainder_succ s hN] at ih; linear_combination ih

/-- Repaired binomial series at `z = 1` (`s.re < 1`): partial sums `∑_{k < N} \binom{-s}{k}`
converge conditionally to `2^{-s}`. -/
theorem tendsto_sum_range_choose_neg_one {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Ring.choose (-s) k) atTop
      (𝓝 ((2 : ℂ) ^ (-s))) := by
  let p : ℝ := (1 - s.re) / 2
  have hp0 : 0 < p := by change 0 < (1 - s.re) / 2; linarith
  obtain ⟨C, _, hbound⟩ := norm_choose_neg_le_rpow s p hp0
    (by change (1 - s.re) / 2 < 1 - s.re; linarith)
  have hchoose_zero : Tendsto (fun N : ℕ ↦ ‖Ring.choose (-s) N‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) + 1) ^ (-p)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hp0).comp h1).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound ht
  let N₀ : ℕ := max 1 (Nat.ceil (-s.re) + 1)
  have hrem_le : ∀ N : ℕ, N₀ ≤ N → ‖chooseRemainder s N‖ ≤ ‖Ring.choose (-s) N‖ := by
    intro N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNre : 0 ≤ s.re + (N : ℝ) := by
      have hceil : -s.re ≤ (Nat.ceil (-s.re) : ℝ) := Nat.le_ceil (-s.re)
      have hle : (Nat.ceil (-s.re) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      linarith
    have hint1 : ContinuousOn (fun t : ℝ ↦
        ‖((1 - t : ℝ) : ℂ) ^ (N - 1) * (1 + (t : ℂ)) ^ (-s - (N : ℂ))‖) (Icc 0 1) :=
      (ContinuousOn.mul ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).pow (N - 1)).continuousOn
        (ContinuousOn.cpow_const (continuous_const.add Complex.continuous_ofReal).continuousOn
          fun t ht ↦ Or.inl (by simp; linarith [ht.1]))).norm
    have hint2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (N - 1)) (Icc 0 1) :=
      ((continuous_const.sub continuous_id).pow (N - 1)).continuousOn
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖((1 - t : ℝ) : ℂ) ^ (N - 1) * (1 + (t : ℂ)) ^ (-s - (N : ℂ))‖ ≤ (1 - t) ^ (N - 1) := by
      intro t ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1t,
        show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1]) (-s - (N : ℂ)),
        show (-s - (N : ℂ)).re = -(s.re + (N : ℝ)) by simp; ring]
      exact mul_le_of_le_one_right (pow_nonneg h1t _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith))
    have heval : ∫ t in (0 : ℝ)..1, (1 - t) ^ (N - 1) = 1 / (N : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (N - 1)) 1,
        sub_self, sub_zero, integral_pow, Nat.sub_add_cancel hN1, one_pow,
        zero_pow (by omega), sub_zero]
      have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN1
      rw [this]
    have hnorm_int := ((intervalIntegral.norm_integral_le_integral_norm
      (by norm_num : (0 : ℝ) ≤ 1)).trans (intervalIntegral.integral_mono_on (μ := volume)
        (by norm_num : (0 : ℝ) ≤ 1) (hint1.intervalIntegrable_of_Icc (by norm_num))
        (hint2.intervalIntegrable_of_Icc (by norm_num)) hpt)).trans_eq heval
    dsimp only [chooseRemainder]; rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc (N : ℝ) * ‖Ring.choose (-s) N‖ * _ ≤ (N : ℝ) * ‖Ring.choose (-s) N‖ * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = ‖Ring.choose (-s) N‖ := by field_simp [hNpos.ne']
  have hsub_zero : Tendsto (fun N : ℕ ↦ (2 : ℂ) ^ (-s) - ∑ k ∈ Finset.range N, Ring.choose (-s) k)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hchoose_zero
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [chooseRemainder_eq_sub_sum s (le_trans (le_max_left _ _) hN)]; exact hrem_le N hN
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (2 : ℂ) ^ (-s))).sub hsub_zero

/-- For `s.re < 0`, `∑_{k ≥ 0} \binom{-s}{k}` converges unconditionally to `2^{-s}`. -/
theorem hasSum_choose_neg_one_of_re_lt_zero {s : ℂ} (hs : s.re < 0) :
    HasSum (fun k : ℕ ↦ Ring.choose (-s) k) ((2 : ℂ) ^ (-s)) := by
  let p : ℝ := 1 - s.re / 2
  have hp1 : 1 < p := by change 1 < 1 - s.re / 2; linarith
  obtain ⟨C, _, hbound⟩ := norm_choose_neg_le_rpow s p (by linarith)
    (by change 1 - s.re / 2 < 1 - s.re; linarith)
  have hsum_norm : Summable fun k : ℕ ↦ ‖Ring.choose (-s) k‖ :=
    ((summable_nat_add_rpow_neg (k := 1) hp1).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ (hbound k).trans_eq (by push_cast; rfl)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr
    (tendsto_sum_range_choose_neg_one (by linarith))

private def kurokawaDomain : Set ℂ := {w : ℂ | ∀ k : ℕ, w + (k : ℂ) ≠ 1}

private lemma isOpen_kurokawaDomain : IsOpen kurokawaDomain := by
  rw [isOpen_iff_mem_nhds]; intro w hw
  let N : ℕ := Nat.ceil ‖w‖ + 3
  let V : Set ℂ := Metric.ball w 1 ∩ ⋂ k ∈ Finset.range N, {z : ℂ | z + (k : ℂ) ≠ 1}
  have hV_open : IsOpen V := Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦
    (continuous_id.add continuous_const).isOpen_preimage {1}ᶜ isClosed_singleton.isOpen_compl)
  refine mem_nhds_iff.mpr ⟨V, fun z hz k ↦ ?_, hV_open,
    ⟨Metric.mem_ball_self one_pos, Set.mem_iInter₂.mpr fun k _ ↦ hw k⟩⟩
  by_cases hk : k < N
  · exact Set.mem_iInter₂.mp hz.2 k (Finset.mem_range.mpr hk)
  · have hball : ‖z - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hz_le : ‖z‖ < ‖w‖ + 1 := by
      calc ‖z‖ = ‖w + (z - w)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        _ < ‖w‖ + 1 := by linarith
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hk
    have hceil : ‖w‖ ≤ (Nat.ceil ‖w‖ : ℝ) := Nat.le_ceil ‖w‖
    have hk_norm : 1 < ‖z + (k : ℂ)‖ := by
      have hrev := norm_sub_norm_le (k : ℂ) (-z)
      simp only [norm_neg, Complex.norm_natCast] at hrev
      rw [show z + (k : ℂ) = (k : ℂ) - (-z) by ring]
      have hNcast : (N : ℝ) = (Nat.ceil ‖w‖ : ℝ) + 3 := by dsimp only [N]; push_cast; ring
      linarith
    intro heq; rw [heq, norm_one] at hk_norm; exact lt_irrefl 1 hk_norm

private lemma isPreconnected_kurokawaDomain : IsPreconnected kurokawaDomain := by
  have heq : kurokawaDomain = (Set.range fun k : ℕ ↦ (1 - (k : ℂ)))ᶜ := by
    ext w
    simp only [kurokawaDomain, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
    exact forall_congr' fun k ↦
      ⟨fun h heq ↦ h (by linear_combination -heq), fun h heq ↦ h (by linear_combination -heq)⟩
  rw [heq]
  exact ((Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
    (Set.countable_range _)).isConnected).isPreconnected

private lemma differentiable_choose_neg (k : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ Ring.choose (-w) k := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih =>
    have hfun : (fun w : ℂ ↦ Ring.choose (-w) (k + 1)) =
        fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * (Ring.choose (-w) k * (-w - (k : ℂ))) := by
      ext w; rw [← choose_succ_mul (-w) k]
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk0]
    rw [hfun]; exact (ih.mul (differentiable_id.neg.sub (differentiable_const _))).const_mul _

private lemma exists_choose_geom_bound {M r : ℝ} (hM : 0 ≤ M) (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), ‖w‖ ≤ M → ∀ k : ℕ, ‖Ring.choose (-w) k‖ ≤ C * r ^ k := by
  obtain ⟨J₀, hJ0⟩ := exists_nat_gt ((M - r) / (r - 1))
  have hstep : ∀ j : ℕ, J₀ ≤ j → (M + (j : ℝ)) / (j + 1 : ℝ) ≤ r := fun j hj ↦ by
    have hj_ge : (J₀ : ℝ) ≤ j := Nat.cast_le.mpr hj
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hlt : M - r < (r - 1) * j := by
      rw [div_lt_iff₀ hr1] at hJ0
      exact hJ0.trans_le (by
        rw [mul_comm (J₀ : ℝ)]; exact mul_le_mul_of_nonneg_left hj_ge hr1.le)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℝ))]; linarith
  refine ⟨(M + 1) ^ J₀, by positivity, fun w hw k ↦ ?_⟩
  have hmul_step : ∀ j : ℕ,
      ‖Ring.choose (-w) (j + 1)‖ = ‖Ring.choose (-w) j‖ * (‖-w - (j : ℂ)‖ / (j + 1 : ℝ)) := by
    intro j
    have hC := congrArg norm (choose_succ_mul (-w) j)
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring] at hC
    field_simp [show (0 : ℝ) < (j : ℝ) + 1 by positivity]; linarith [hC]
  have hsub_le : ∀ j : ℕ, ‖-w - (j : ℂ)‖ ≤ M + (j : ℝ) := fun j ↦
    (norm_sub_le _ _).trans (by simp; linarith)
  have hsmall : ∀ j : ℕ, j ≤ J₀ → ‖Ring.choose (-w) j‖ ≤ (M + 1) ^ j := by
    intro j _
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : (M + (j : ℝ)) / (j + 1 : ℝ) ≤ M + 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℝ))]
        nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
      rw [hmul_step j, pow_succ]
      exact mul_le_mul (ih (by omega))
        ((div_le_div_of_nonneg_right (hsub_le j) (by positivity)).trans hj_le)
        (by positivity) (by positivity)
  by_cases hk : k ≤ J₀
  · calc ‖Ring.choose (-w) k‖ ≤ (M + 1) ^ k := hsmall k hk
      _ ≤ (M + 1) ^ J₀ := pow_le_pow_right₀ (by linarith) hk
      _ ≤ (M + 1) ^ J₀ * r ^ k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr.le)
  · have hJk : J₀ ≤ k := Nat.le_of_not_ge hk; clear hk
    induction k, hJk using Nat.le_induction with
    | base =>
      exact (hsmall J₀ le_rfl).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr.le))
    | succ k hk_ge ih =>
      rw [hmul_step k, pow_succ]
      have hdiv : ‖-w - (k : ℂ)‖ / (k + 1 : ℝ) ≤ r :=
        (div_le_div_of_nonneg_right (hsub_le k) (by positivity)).trans (hstep k hk_ge)
      exact (mul_le_mul ih hdiv (by positivity) (by positivity)).trans_eq (by ring)

private lemma exists_zeta_sub_one_bound (M : ℝ) :
    ∃ (K₀ : ℕ) (Cz : ℝ), 0 ≤ Cz ∧ ∀ (w : ℂ), ‖w‖ ≤ M → ∀ k : ℕ, K₀ ≤ k →
      ‖riemannZeta (w + (k : ℂ)) - 1‖ ≤ Cz * (1 / 2 : ℝ) ^ k := by
  let K₀ : ℕ := Nat.ceil M + 3
  have hmaj : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-2 : ℝ) := by
    simpa using summable_nat_add_rpow_neg (k := 2) (by norm_num : (1 : ℝ) < 2)
  let S2 : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ (-2 : ℝ)
  let Cz : ℝ := (2 : ℝ) ^ (M + 2) * S2
  refine ⟨K₀, Cz, by positivity, fun w hw k hk ↦ ?_⟩
  have hM_le : -w.re ≤ M := (neg_le_abs w.re).trans ((Complex.abs_re_le_norm w).trans hw)
  have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hk_cast : (Nat.ceil M : ℝ) + 3 ≤ (k : ℝ) := by
    simpa [K₀] using (Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)
  have hsk : 1 < (w + (k : ℂ)).re := by simp; linarith
  rw [riemannZeta_sub_one_eq_tsum hsk]
  have htail := summable_nat_add_cpow_neg (k := 2) (by norm_num) hsk
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  let α : ℝ := (2 : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ k
  have hterm : ∀ m : ℕ, ‖((m + 2 : ℕ) : ℂ) ^ (-(w + (k : ℂ)))‖ ≤
      α * ((m : ℝ) + 2) ^ (-2 : ℝ) := by
    intro m
    have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    rw [show ((m + 2 : ℕ) : ℂ) = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hm0 (-(w + (k : ℂ))), Complex.neg_re,
      show -(w + (k : ℂ)).re = (-((w + (k : ℂ)).re - 2)) + (-2 : ℝ) by ring, Real.rpow_add hm0]
    have hexp_le : ((m : ℝ) + 2) ^ (-((w + (k : ℂ)).re - 2)) ≤ α := by
      have h1 : ((m : ℝ) + 2) ^ (-((w + (k : ℂ)).re - 2)) ≤
          (2 : ℝ) ^ (-((w + (k : ℂ)).re - 2)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by simp; linarith)
      have h2 : (2 : ℝ) ^ (-((w + (k : ℂ)).re - 2)) ≤ (2 : ℝ) ^ (M + 2 - (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp; linarith)
      have h3 : (2 : ℝ) ^ (M + 2 - (k : ℝ)) = α := by
        dsimp only [α]
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, ← inv_pow, one_div]
      exact (h1.trans h2).trans_eq h3
    exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
  calc ∑' m : ℕ, ‖((m + 2 : ℕ) : ℂ) ^ (-(w + (k : ℂ)))‖
      ≤ ∑' m : ℕ, α * ((m : ℝ) + 2) ^ (-2 : ℝ) := htail.norm.tsum_le_tsum hterm (hmaj.mul_left α)
    _ = Cz * (1 / 2 : ℝ) ^ k := by rw [tsum_mul_left]; dsimp only [α, Cz, S2]; ring

private lemma differentiableOn_kurokawa_series {term : ℕ → ℂ → ℂ}
    (hterm : ∀ k : ℕ, DifferentiableOn ℂ (term k) kurokawaDomain)
    (htail : ∀ (M : ℝ), 0 ≤ M → ∃ (K₀ : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ (w : ℂ), w ∈ kurokawaDomain → ‖w‖ ≤ M → ∀ k : ℕ, ‖term (k + K₀) w‖ ≤ u k) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, term k w) kurokawaDomain := by
  intro w₀ hw₀
  let M : ℝ := ‖w₀‖ + 1
  let V : Set ℂ := kurokawaDomain ∩ Metric.ball 0 M
  have hV_open : IsOpen V := isOpen_kurokawaDomain.inter Metric.isOpen_ball
  obtain ⟨K₀, u, hu, hbound⟩ := htail M (by positivity)
  have hV_term : ∀ k : ℕ, DifferentiableOn ℂ (term k) V :=
    fun k ↦ (hterm k).mono inter_subset_left
  have hball_le : ∀ w ∈ V, ‖w‖ ≤ M := fun w hw ↦ by
    have := Metric.mem_ball.mp hw.2; rw [dist_zero_right] at this; exact this.le
  have htail_diff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, term (k + K₀) w) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun k ↦ hV_term (k + K₀)) hV_open
      fun k w hw ↦ hbound w hw.1 (hball_le w hw) k
  have hV_sum : ∀ w ∈ V, Summable fun k : ℕ ↦ term k w := fun w hw ↦ by
    rw [← summable_nat_add_iff K₀]
    exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound w hw.1 (hball_le w hw))).of_norm
  have hfin_diff : DifferentiableOn ℂ (fun w ↦ ∑ k ∈ Finset.range K₀, term k w) V := by
    have hs := @DifferentiableOn.sum ℂ _ ℂ _ _ ℂ _ _ V ℕ (Finset.range K₀) term
      fun k _ ↦ hV_term k
    exact hs.congr fun w _ ↦ (Finset.sum_apply w (Finset.range K₀) term).symm
  have hsum_diff : DifferentiableOn ℂ
      (fun w ↦ (∑ k ∈ Finset.range K₀, term k w) + ∑' k : ℕ, term (k + K₀) w) V :=
    hfin_diff.add htail_diff
  have htot_diff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, term k w) V :=
    hsum_diff.congr fun w hw ↦ ((hV_sum w hw).sum_add_tsum_nat_add K₀).symm
  exact (htot_diff.differentiableAt
    (hV_open.mem_nhds ⟨hw₀, by simp [M]⟩)).differentiableWithinAt

private lemma analytic_eqOn_kurokawaDomain {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f kurokawaDomain) (hg : DifferentiableOn ℂ g kurokawaDomain)
    (hgt : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g kurokawaDomain := by
  have h2 : (2 : ℂ) ∈ kurokawaDomain := fun k heq ↦ by
    have hre := congrArg Complex.re heq; simp at hre; linarith
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)) fun w hw ↦ hgt w ?_
    have h1 : ‖w - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h2' : |w.re - 2| ≤ ‖w - 2‖ := by simpa using Complex.abs_re_le_norm (w - 2)
    linarith [(abs_sub_lt_iff.mp (h2'.trans_lt h1)).2]
  exact (hf.analyticOnNhd isOpen_kurokawaDomain).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_kurokawaDomain) isPreconnected_kurokawaDomain h2 hev

private lemma summable_choose_zeta_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ (K₀ : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ (w : ℂ), ‖w‖ ≤ M → ∀ k : ℕ,
        ‖Ring.choose (-w) (k + K₀) * riemannZeta (w + ((k + K₀ : ℕ) : ℂ)) * (a : ℂ) ^ (k + K₀)‖ ≤
          u k := by
  have hr : 1 < (1 + a⁻¹) / 2 := by have : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1; linarith
  obtain ⟨Cc, hCc, hC_le⟩ := exists_choose_geom_bound hM hr
  obtain ⟨K₀, Cz, hCz, hzeta_le⟩ := exists_zeta_sub_one_bound M
  let ρ : ℝ := (1 + a) / 2
  let Ctot : ℝ := Cc * (1 + Cz) * (((1 + a⁻¹) / 2) ^ K₀ * a ^ K₀)
  refine ⟨K₀, fun k ↦ Ctot * ρ ^ k,
    (summable_geometric_of_lt_one (by dsimp only [ρ]; linarith)
      (by dsimp only [ρ]; linarith)).mul_left Ctot, fun w hw k ↦ ?_⟩
  have hz1 : ‖riemannZeta (w + ((k + K₀ : ℕ) : ℂ))‖ ≤ 1 + Cz := by
    have hsub := hzeta_le w hw (k + K₀) (Nat.le_add_left K₀ k)
    have htri := norm_add_le (riemannZeta (w + ((k + K₀ : ℕ) : ℂ)) - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have hpow : (1 / 2 : ℝ) ^ (k + K₀) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hρeq : ((1 + a⁻¹) / 2) * a = ρ := by dsimp only [ρ]; field_simp [ha0.ne']; ring
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc
    ‖Ring.choose (-w) (k + K₀)‖ * ‖riemannZeta (w + ((k + K₀ : ℕ) : ℂ))‖ * a ^ (k + K₀)
        ≤ (Cc * ((1 + a⁻¹) / 2) ^ (k + K₀)) * (1 + Cz) * a ^ (k + K₀) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC_le w hw (k + K₀)) hz1 (norm_nonneg _) (by positivity))
        (pow_nonneg ha0.le _)
    _ = Cc * (1 + Cz) * (((1 + a⁻¹) / 2) ^ K₀ * a ^ K₀) * (((1 + a⁻¹) / 2 * a) ^ k) := by
      rw [pow_add, pow_add, mul_pow]; ring
    _ = Ctot * ρ ^ k := by rw [hρeq]

/-- Analytic continuation of the shifted Hurwitz zeta expansion to all `a ∈ (0, 1)` and
`s ∈ ℂ \ {1 - k | k : ℕ}`. -/
theorem hurwitzZetaShiftOne_hasSum_of_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {s : ℂ}
    (hs : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k)
      (hurwitzZetaShiftOne a s) := by
  let f : ℂ → ℂ := fun w ↦ hurwitzZetaShiftOne a w
  let term : ℕ → ℂ → ℂ := fun k w ↦ Ring.choose (-w) k * riemannZeta (w + (k : ℂ)) * (a : ℂ) ^ k
  let g : ℂ → ℂ := fun w ↦ ∑' k : ℕ, term k w
  have hf_diff : DifferentiableOn ℂ f kurokawaDomain := fun w hw ↦ by
    have hw1 : w ≠ 1 := by simpa using hw 0
    have h1 := HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hw1
    have h2 := ((differentiableAt_id (𝕜 := ℂ) (x := w)).neg).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))
    change DifferentiableWithinAt ℂ
      (fun z ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z - (a : ℂ) ^ (-z)) kurokawaDomain w
    exact (h1.sub h2).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g kurokawaDomain := by
    refine differentiableOn_kurokawa_series (fun k w hw ↦ ?_) fun M hM ↦ ?_
    · exact (((differentiable_choose_neg k w).mul ((differentiableAt_riemannZeta (hw k)).comp w
        (differentiableAt_id.add (differentiableAt_const _)))).mul_const
          ((a : ℂ) ^ k)).differentiableWithinAt
    · obtain ⟨K₀, u, hu, hbd⟩ := summable_choose_zeta_of_lt_one ha0 ha1 hM
      exact ⟨K₀, u, hu, fun w _ hwM k ↦ hbd w hwM k⟩
  have heq_on := analytic_eqOn_kurokawaDomain hf_diff hg_diff fun w hw_re ↦
    (hurwitzZetaShiftOne_eq_tsum_of_one_lt_re ha0.le ha1 hw_re).tsum_eq.symm
  obtain ⟨K₀, u, hu, hbd⟩ := summable_choose_zeta_of_lt_one ha0 ha1 (norm_nonneg s)
  have hsummable_s : Summable fun k : ℕ ↦ term k s := by
    rw [← summable_nat_add_iff K₀]
    exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd s le_rfl)).of_norm
  have hgs : g s = hurwitzZetaShiftOne a s := (heq_on hs).symm
  rw [← hgs]; exact hsummable_s.hasSum

private lemma hurwitzZetaShiftOne_one_sub_two_hasSum {s : ℂ} (hs : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (-s) k * (riemannZeta (s + (k : ℂ)) - 1))
      (hurwitzZetaShiftOne 1 s - (2 : ℂ) ^ (-s)) := by
  let H : ℂ → ℂ := fun w ↦ hurwitzZetaShiftOne 1 w - (2 : ℂ) ^ (-w)
  let term : ℕ → ℂ → ℂ := fun k w ↦ Ring.choose (-w) k * (riemannZeta (w + (k : ℂ)) - 1)
  let G : ℂ → ℂ := fun w ↦ ∑' k : ℕ, term k w
  have hH_diff : DifferentiableOn ℂ H kurokawaDomain := fun w hw ↦ by
    have hw1 : w ≠ 1 := by simpa using hw 0
    have h1 := (differentiableAt_riemannZeta hw1).sub (differentiableAt_const 1)
    have h2 := ((differentiableAt_id (𝕜 := ℂ) (x := w)).neg).const_cpow
      (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    have heq : H = fun z ↦ (riemannZeta z - 1) - (2 : ℂ) ^ (-z) := by
      ext z; dsimp only [H]; rw [hurwitzZetaShiftOne_one_left]
    rw [heq]; exact (h1.sub h2).differentiableWithinAt
  have hG_bd : ∀ (M : ℝ), 0 ≤ M → ∃ (K₀ : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ (w : ℂ), ‖w‖ ≤ M → ∀ k : ℕ, ‖term (k + K₀) w‖ ≤ u k := by
    intro M hM
    obtain ⟨Cc, _, hC_le⟩ := exists_choose_geom_bound hM (by norm_num : (1 : ℝ) < 3 / 2)
    obtain ⟨K₀, Cz, _, hzeta_le⟩ := exists_zeta_sub_one_bound M
    refine ⟨K₀, fun k ↦ (Cc * Cz * (3 / 4 : ℝ) ^ K₀) * (3 / 4 : ℝ) ^ k,
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left _,
      fun w hw k ↦ ?_⟩
    dsimp only [term]; rw [norm_mul]
    have hk34 : (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hK34 : (3 / 2 : ℝ) ^ K₀ * (1 / 2 : ℝ) ^ K₀ = (3 / 4 : ℝ) ^ K₀ := by
      rw [← mul_pow]; norm_num
    calc
      ‖Ring.choose (-w) (k + K₀)‖ * ‖riemannZeta (w + ((k + K₀ : ℕ) : ℂ)) - 1‖
          ≤ (Cc * (3 / 2 : ℝ) ^ (k + K₀)) * (Cz * (1 / 2 : ℝ) ^ (k + K₀)) :=
        mul_le_mul (hC_le w hw (k + K₀)) (hzeta_le w hw (k + K₀) (Nat.le_add_left K₀ k))
          (norm_nonneg _) (by positivity)
      _ = Cc * Cz * ((3 / 2 : ℝ) ^ K₀ * (1 / 2 : ℝ) ^ K₀) *
            ((3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [pow_add, pow_add]; ring
      _ = (Cc * Cz * (3 / 4 : ℝ) ^ K₀) * (3 / 4 : ℝ) ^ k := by rw [hk34, hK34]
  have hG_diff : DifferentiableOn ℂ G kurokawaDomain := by
    refine differentiableOn_kurokawa_series (fun k w hw ↦ ?_) fun M hM ↦ ?_
    · exact ((differentiable_choose_neg k w).mul (((differentiableAt_riemannZeta (hw k)).comp w
        (differentiableAt_id.add (differentiableAt_const _))).sub
          (differentiableAt_const 1))).differentiableWithinAt
    · obtain ⟨K₀, u, hu, hbd⟩ := hG_bd M hM
      exact ⟨K₀, u, hu, fun w _ hwM k ↦ hbd w hwM k⟩
  have hH_gt : ∀ w : ℂ, 1 < w.re → H w = G w := by
    intro w hw
    have hzm2 := summable_nat_add_cpow_neg (k := 2) (by norm_num) hw
    have hH_sum : H w = ∑' m : ℕ, (((m + 2 : ℕ) : ℂ) + (1 : ℝ)) ^ (-w) := by
      dsimp only [H]
      rw [hurwitzZetaShiftOne_one_left, riemannZeta_sub_one_eq_tsum hw, hzm2.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_ofNat, add_sub_cancel_left, Complex.ofReal_one]
      exact tsum_congr fun m ↦ by congr 1; push_cast; ring
    have hfub := shift_fubini_of_one_lt_re (m₀ := 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < (2 : ℕ)) hw
    rw [hH_sum, hfub]
    refine tsum_congr fun k ↦ ?_
    have hwk : 1 < (w + (k : ℂ)).re := by simp; linarith
    have hz_sub : riemannZeta (w + (k : ℂ)) - 1 =
        ∑' m : ℕ, ((m + 2 : ℕ) : ℂ) ^ (-w - (k : ℂ)) := by
      rw [riemannZeta_sub_one_eq_tsum hwk]; exact tsum_congr fun m ↦ by congr 1; ring
    dsimp only [term]; rw [hz_sub, Complex.ofReal_one, one_pow, mul_one]
  have heq_on := analytic_eqOn_kurokawaDomain hH_diff hG_diff hH_gt
  obtain ⟨K₀, u, hu, hbd⟩ := hG_bd ‖s‖ (norm_nonneg s)
  have hsummable_s : Summable fun k : ℕ ↦ term k s := by
    rw [← summable_nat_add_iff K₀]
    exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd s le_rfl)).of_norm
  have hGs : G s = hurwitzZetaShiftOne 1 s - (2 : ℂ) ^ (-s) := (heq_on hs).symm
  rw [← hGs]; exact hsummable_s.hasSum

/-- Conditional boundary expansion at `a = 1` for `s.re < 1` and `s + k ≠ 1`:
`∑_{k < N} \binom{-s}{k} ζ(s + k) → hurwitzZetaShiftOne 1 s`. -/
theorem tendsto_sum_range_hurwitzZetaShiftOne_one {s : ℂ} (hs : s.re < 1)
    (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)))
      atTop (𝓝 (hurwitzZetaShiftOne 1 s)) := by
  have h1 := (hurwitzZetaShiftOne_one_sub_two_hasSum hsU).tendsto_sum_nat
  have h2 := tendsto_sum_range_choose_neg_one hs
  simpa only [sub_add_cancel, ← Finset.sum_add_distrib, show ∀ k : ℕ,
    Ring.choose (-s) k * (riemannZeta (s + (k : ℂ)) - 1) + Ring.choose (-s) k =
      Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) by intro k; ring] using h1.add h2

/-- Unconditional shifted Hurwitz zeta expansion on `(0, 1]` when `s.re < 0` and `s + k ≠ 1`. -/
theorem hurwitzZetaShiftOne_eq_tsum_of_re_lt_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {s : ℂ} (hs : s.re < 0) (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * (a : ℂ) ^ k)
      (hurwitzZetaShiftOne a s) := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have h := (hurwitzZetaShiftOne_one_sub_two_hasSum hsU).add
      (hasSum_choose_neg_one_of_re_lt_zero hs)
    simpa only [sub_add_cancel, Complex.ofReal_one, one_pow, mul_one, show ∀ k : ℕ,
      Ring.choose (-s) k * (riemannZeta (s + (k : ℂ)) - 1) + Ring.choose (-s) k =
        Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) by intro k; ring] using h
  · exact hurwitzZetaShiftOne_hasSum_of_Ioo ha0 ha_lt hsU

private lemma cpow_ofReal_pow_neg {q : ℝ} (hq0 : 0 < q) (n : ℕ) (s : ℂ) :
    ((q ^ n : ℝ) : ℂ) ^ (-s) = ((q : ℂ) ^ (-s)) ^ n := by
  have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq0.le
  rw [Complex.ofReal_pow, ← Complex.cpow_nat_mul' (by simp [harg, Real.pi_pos])
    (by simp [harg, Real.pi_pos.le]), Complex.cpow_nat_mul]

private noncomputable def kurokawaTailTerm (q : ℝ) (s : ℂ) (m k : ℕ) : ℂ :=
  (1 - (q : ℂ)) * (q : ℂ) ^ (m + 1) *
    (Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) * ((q ^ (m + 1) : ℝ) : ℂ) ^ k)

private lemma summable_norm_choose_zeta_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℂ) :
    Summable fun k : ℕ ↦ ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ * q ^ k := by
  obtain ⟨K₀, u, hu, hbd⟩ := summable_choose_zeta_of_lt_one hq0 hq1 (norm_nonneg s)
  rw [← summable_nat_add_iff K₀]
  refine hu.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have h := hbd s le_rfl k
  rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h

private lemma summable_norm_kurokawaTailTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℂ) :
    Summable fun p : ℕ × ℕ ↦ ‖kurokawaTailTerm q s p.1 p.2‖ := by
  have hq_norm : Summable fun m : ℕ ↦ (1 - q) * q ^ (m + 1) :=
    (((summable_geometric_of_lt_one hq0.le hq1).mul_left q).congr fun m ↦ by
      rw [pow_succ']).mul_left (1 - q)
  have hmaj := summable_prod_of_mul_nonneg hq_norm (fun _ ↦ by positivity)
    (summable_norm_choose_zeta_pow hq0 hq1 s).hasSum (fun _ ↦ by positivity)
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, k⟩ ↦ ?_
  dsimp only [kurokawaTailTerm]
  have hqpow : (q ^ (m + 1)) ^ k ≤ q ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_left k (Nat.succ_pos m))
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_one_sub_ofReal hq1.le,
    Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)) (by positivity)

private lemma kurokawaTailTerm_tsum_k {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) (m : ℕ) :
    (∑' k : ℕ, kurokawaTailTerm q s m k) =
      (1 - (q : ℂ)) * (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s := by
  have hshift := (hurwitzZetaShiftOne_hasSum_of_Ioo (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)) hsU).tsum_eq
  dsimp only [kurokawaTailTerm]; rw [tsum_mul_left, hshift]

private lemma kurokawaTailTerm_tsum_m {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s : ℂ) (k : ℕ) :
    (∑' m : ℕ, kurokawaTailTerm q s m k) =
      Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) *
        ((1 - (q : ℂ)) * (q : ℂ) ^ (k + 1) / (1 - (q : ℂ) ^ (k + 1))) := by
  have hqk_norm : ‖(q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
  have hterm : (fun m : ℕ ↦ kurokawaTailTerm q s m k) = fun m : ℕ ↦
      ((1 - (q : ℂ)) * (q : ℂ) ^ (k + 1) *
        (Ring.choose (-s) k * riemannZeta (s + (k : ℂ)))) * ((q : ℂ) ^ (k + 1)) ^ m := by
    ext m; dsimp only [kurokawaTailTerm]; push_cast; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqk_norm]; ring

private lemma summable_shiftOne_tail {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    Summable fun m : ℕ ↦ (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s := by
  have hk_norm := summable_norm_choose_zeta_pow hq0 hq1 s
  let C : ℝ := ∑' k : ℕ, ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ * q ^ k
  refine ((((summable_geometric_of_lt_one hq0.le hq1).mul_left q).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_).of_norm
  have hshift := hurwitzZetaShiftOne_hasSum_of_Ioo (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)) hsU
  have hbd : ‖hurwitzZetaShiftOne (q ^ (m + 1)) s‖ ≤ C :=
    hshift.norm_le_of_bounded hk_norm.hasSum fun k ↦ by
      have hqpow : (q ^ (m + 1)) ^ k ≤ q ^ k := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_left k (Nat.succ_pos m))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
      exact mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, mul_comm C]
  calc q ^ (m + 1) * ‖hurwitzZetaShiftOne (q ^ (m + 1)) s‖
      ≤ q ^ (m + 1) * C := mul_le_mul_of_nonneg_left hbd (pow_nonneg hq0.le _)
    _ = (q * q ^ m) * C := by rw [pow_succ']

private lemma kurokawa_tail_hasSum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    Summable (fun n : ℕ ↦ (q : ℂ) ^ n * hurwitzZetaShiftOne (q ^ n) s) ∧
      HasSum (fun k : ℕ ↦ Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) *
          ((1 - (q : ℂ)) * (q : ℂ) ^ (k + 1) / (1 - (q : ℂ) ^ (k + 1))))
        ((1 - (q : ℂ)) * ∑' m : ℕ, (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s) := by
  have hk_sum_T : Summable fun k : ℕ ↦ ∑' m : ℕ, kurokawaTailTerm q s m k := by
    have hden_pos : 0 < 1 - q := sub_pos.mpr hq1
    refine (((summable_norm_choose_zeta_pow hq0 hq1 s).mul_left q).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [kurokawaTailTerm_tsum_m hq0 hq1 s k, norm_mul, norm_div, norm_mul (1 - (q : ℂ)),
      norm_pow, norm_one_sub_ofReal hq1.le, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hden : 1 - q ≤ ‖1 - (q : ℂ) ^ (k + 1)‖ := by
      rw [← Complex.ofReal_pow, norm_one_sub_ofReal (pow_le_one₀ hq0.le hq1.le)]
      have hqp : q ^ (k + 1) ≤ q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos k)
      linarith
    calc ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ *
          ((1 - q) * q ^ (k + 1) / ‖1 - (q : ℂ) ^ (k + 1)‖)
        ≤ ‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ *
            ((1 - q) * (q * q ^ k) / (1 - q)) := by gcongr; rw [pow_succ']
      _ = q * (‖Ring.choose (-s) k * riemannZeta (s + (k : ℂ))‖ * q ^ k) := by
          field_simp [hden_pos.ne']
  refine ⟨(summable_nat_add_iff 1).mp (summable_shiftOne_tail hq0 hq1 hsU), ?_⟩
  have hsum_eq : (∑' k : ℕ, ∑' m : ℕ, kurokawaTailTerm q s m k) =
      (1 - (q : ℂ)) * ∑' m : ℕ, (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s := by
    calc (∑' k : ℕ, ∑' m : ℕ, kurokawaTailTerm q s m k)
        = ∑' m : ℕ, ∑' k : ℕ, kurokawaTailTerm q s m k :=
          (tsum_comm_of_summable_norm (summable_norm_kurokawaTailTerm hq0 hq1 s)).symm
      _ = ∑' m : ℕ, (1 - (q : ℂ)) * ((q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s) :=
        tsum_congr fun m ↦ (kurokawaTailTerm_tsum_k hq0 hq1 hsU m).trans (mul_assoc _ _ _)
      _ = (1 - (q : ℂ)) * ∑' m : ℕ, (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s :=
        tsum_mul_left
  rw [← hsum_eq]
  exact hk_sum_T.hasSum.congr_fun fun k ↦ (kurokawaTailTerm_tsum_m hq0 hq1 s k).symm

private lemma qInt_kurokawa_split {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℂ) (k : ℕ) :
    (1 - (q : ℂ)) * c +
      c * ((1 - (q : ℂ)) * (q : ℂ) ^ (k + 1) / (1 - (q : ℂ) ^ (k + 1))) =
      c / QAnalogue.qInt (q : ℂ) (k + 1) := by
  have hqne1 : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq1.ne
  have hqk1 : 1 - (q : ℂ) ^ (k + 1) ≠ 0 := by
    have h := QCalculus.qInt_ne_zero_of_norm_lt_one (q := (q : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1) (Nat.succ_ne_zero k)
    rw [QCalculus.qInt_eq_one_sub_pow_div hqne1] at h
    exact fun h0 ↦ h (by rw [h0, zero_div])
  rw [QCalculus.qInt_eq_one_sub_pow_div hqne1]; field_simp [hqk1]; ring

/-- Repaired Kurokawa–Mimachi–Wakayama (2007, Thm. 2) formula for `0 < q < 1`, `s.re < 1`,
and `s + k ≠ 1`: the Jackson integral `∫_0^1 ζ(s, a) d_q a` equals `(1 - q) / (1 - q^{1 - s})`
plus `lim_{N → ∞} ∑_{k < N} \binom{-s}{k} ζ(s + k) / [k + 1]_q`. -/
theorem jacksonIntegral_hurwitzZeta_kurokawa {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : s.re < 1) (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    Tendsto
      (fun N : ℕ ↦ (1 - (q : ℂ)) / (1 - (q : ℂ) ^ (1 - s)) +
        ∑ k ∈ Finset.range N,
          Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) / QAnalogue.qInt (q : ℂ) (k + 1))
      atTop
      (𝓝 (QCalculus.jacksonIntegral (q : ℂ)
        (fun a : ℂ ↦ HurwitzZeta.hurwitzZeta (a.re : UnitAddCircle) s) 1)) := by
  obtain ⟨hshift_sum, htail_k⟩ := kurokawa_tail_hasSum hq0 hq1 hsU
  have h1q_pow : ‖(q : ℂ) ^ (1 - s)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0 (1 - s), show (1 - s).re = 1 - s.re by simp]
    exact Real.rpow_lt_one hq0.le hq1 (by linarith)
  have hterm_pow : (fun n : ℕ ↦ (q : ℂ) ^ n * ((q ^ n : ℝ) : ℂ) ^ (-s)) =
      fun n : ℕ ↦ ((q : ℂ) ^ (1 - s)) ^ n := funext fun n ↦ by
    rw [cpow_ofReal_pow_neg hq0 n s, ← mul_pow, sub_eq_add_neg,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_one]
  have hpow_sum : Summable fun n : ℕ ↦ (q : ℂ) ^ n * ((q ^ n : ℝ) : ℂ) ^ (-s) := by
    rw [hterm_pow]; exact summable_geometric_of_norm_lt_one h1q_pow
  have hpow_val : (1 - (q : ℂ)) * ∑' n : ℕ, (q : ℂ) ^ n * ((q ^ n : ℝ) : ℂ) ^ (-s) =
      (1 - (q : ℂ)) / (1 - (q : ℂ) ^ (1 - s)) := by
    rw [hterm_pow, tsum_geometric_of_norm_lt_one h1q_pow, div_eq_mul_inv]
  have hjack :
      QCalculus.jacksonIntegral (q : ℂ)
        (fun a : ℂ ↦ HurwitzZeta.hurwitzZeta (a.re : UnitAddCircle) s) 1 =
      (1 - (q : ℂ)) / (1 - (q : ℂ) ^ (1 - s)) +
        (1 - (q : ℂ)) * ∑' n : ℕ, (q : ℂ) ^ n * hurwitzZetaShiftOne (q ^ n) s := by
    rw [QCalculus.jacksonIntegral_def, mul_one]
    have hsplit : (fun n : ℕ ↦ (q : ℂ) ^ n * HurwitzZeta.hurwitzZeta
        ((((1 : ℂ) * (q : ℂ) ^ n).re : ℝ) : UnitAddCircle) s) =
        fun n : ℕ ↦ (q : ℂ) ^ n * ((q ^ n : ℝ) : ℂ) ^ (-s) +
          (q : ℂ) ^ n * hurwitzZetaShiftOne (q ^ n) s := funext fun n ↦ by
      rw [one_mul, ← Complex.ofReal_pow, Complex.ofReal_re, hurwitzZetaShiftOne_def]; ring
    rw [hsplit, hpow_sum.tsum_add hshift_sum, mul_add, hpow_val]
  have hsum_lim := ((tendsto_sum_range_hurwitzZetaShiftOne_one hs hsU).const_mul
    (1 - (q : ℂ))).add htail_k.tendsto_sum_nat
  have hlim_eq : (1 - (q : ℂ)) * hurwitzZetaShiftOne 1 s +
      (1 - (q : ℂ)) * ∑' m : ℕ, (q : ℂ) ^ (m + 1) * hurwitzZetaShiftOne (q ^ (m + 1)) s =
      (1 - (q : ℂ)) * ∑' n : ℕ, (q : ℂ) ^ n * hurwitzZetaShiftOne (q ^ n) s := by
    rw [hshift_sum.tsum_eq_zero_add]; simp only [pow_zero, one_mul, mul_add]
  have hfun_eq : (fun N : ℕ ↦
      (1 - (q : ℂ)) * ∑ k ∈ Finset.range N, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) +
      ∑ k ∈ Finset.range N, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) *
        ((1 - (q : ℂ)) * (q : ℂ) ^ (k + 1) / (1 - (q : ℂ) ^ (k + 1)))) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) / QAnalogue.qInt (q : ℂ) (k + 1) := by
    ext N; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ qInt_kurokawa_split hq0 hq1 _ k
  rw [hlim_eq, hfun_eq] at hsum_lim; rw [hjack]; exact tendsto_const_nhds.add hsum_lim

/-- Unconditional `tsum` form of Kurokawa–Mimachi–Wakayama (2007, Thm. 2) when `s.re < 0`
and `s + k ≠ 1`. -/
theorem jacksonIntegral_hurwitzZeta_kurokawa_of_re_lt_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {s : ℂ} (hs : s.re < 0) (hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1) :
    QCalculus.jacksonIntegral (q : ℂ)
        (fun a : ℂ ↦ HurwitzZeta.hurwitzZeta (a.re : UnitAddCircle) s) 1 =
      (1 - (q : ℂ)) / (1 - (q : ℂ) ^ (1 - s)) +
        ∑' k : ℕ, Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) /
          QAnalogue.qInt (q : ℂ) (k + 1) := by
  have ht := jacksonIntegral_hurwitzZeta_kurokawa hq0 hq1 (by linarith) hsU
  have h1 := (hurwitzZetaShiftOne_one_sub_two_hasSum hsU).add
    (hasSum_choose_neg_one_of_re_lt_zero hs)
  have hn0_sum : Summable fun k : ℕ ↦
      (1 - (q : ℂ)) * (Ring.choose (-s) k * riemannZeta (s + (k : ℂ))) :=
    (h1.summable.mul_left (1 - (q : ℂ))).congr fun k ↦ by ring
  have htot_sum : Summable fun k : ℕ ↦
      Ring.choose (-s) k * riemannZeta (s + (k : ℂ)) / QAnalogue.qInt (q : ℂ) (k + 1) :=
    (hn0_sum.add (kurokawa_tail_hasSum hq0 hq1 hsU).2.summable).congr fun k ↦
      qInt_kurokawa_split hq0 hq1 _ k
  exact tendsto_nhds_unique ht (tendsto_const_nhds.add htot_sum.hasSum.tendsto_sum_nat)

/-- Removable-singularity evaluation `ζ(0, a) = 1 / 2 - a` for `a ∈ (0, 1]` via the `s → 0`
limit of `hurwitzZetaShiftOne_hasSum_of_Ioo`. -/
theorem hurwitzZeta_zero_eval {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 0 = 1 / 2 - (a : ℂ) := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
    rw [h1, HurwitzZeta.hurwitzZeta_zero, riemannZeta_zero]; norm_num
  · have hlhs : Tendsto (fun s : ℂ ↦ hurwitzZetaShiftOne a s) (𝓝[≠] 0)
        (𝓝 (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 0 - 1)) := by
      have hdiff : ContinuousAt (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
          (a : ℂ) ^ (-s)) 0 :=
        ((HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) (by norm_num)).sub
          (((differentiableAt_id (𝕜 := ℂ) (x := (0 : ℂ))).neg).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne')))).continuousAt
      rw [show HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 0 - 1 = hurwitzZetaShiftOne a 0 by
        simp [hurwitzZetaShiftOne_def]]
      exact hdiff.continuousWithinAt
    have hterm0 : Tendsto (fun s : ℂ ↦ riemannZeta s) (𝓝[≠] 0) (𝓝 (-1 / 2 : ℂ)) := by
      rw [← riemannZeta_zero]
      exact (differentiableAt_riemannZeta (by norm_num)).continuousAt.continuousWithinAt
    have hterm1 : Tendsto (fun s : ℂ ↦ (-s) * riemannZeta (s + 1) * (a : ℂ))
        (𝓝[≠] 0) (𝓝 (-(a : ℂ))) := by
      have hadd : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
        have hadd_cont : ContinuousAt (fun s : ℂ ↦ s + 1) 0 :=
          continuousAt_id.add continuousAt_const
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using hadd_cont.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by simpa using hs)
      have hneg := ((riemannZeta_residue_one.comp hadd).neg).mul_const (a : ℂ)
      rw [neg_one_mul] at hneg
      exact hneg.congr fun s ↦ by dsimp only [Function.comp_apply]; ring
    let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    have hmaj : Summable fun k : ℕ ↦ C * a ^ (k + 2) :=
      (((summable_geometric_of_lt_one ha0.le ha_lt).mul_left (a ^ 2)).congr fun k ↦ by
        rw [pow_add, mul_comm (a ^ k)]).mul_left C
    have htail_lim : Tendsto
        (fun s : ℂ ↦ ∑' k : ℕ, Ring.choose (-s) (k + 2) *
          riemannZeta (s + ((k + 2 : ℕ) : ℂ)) * (a : ℂ) ^ (k + 2)) (𝓝[≠] 0) (𝓝 0) := by
      suffices Tendsto (fun s : ℂ ↦ ∑' k : ℕ, Ring.choose (-s) (k + 2) *
          riemannZeta (s + ((k + 2 : ℕ) : ℂ)) * (a : ℂ) ^ (k + 2))
          (𝓝[≠] 0) (𝓝 (∑' _ : ℕ, (0 : ℂ))) by simpa only [tsum_zero] using this
      refine tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ ?_) ?_
      · have hk_cont : ContinuousAt (fun s : ℂ ↦ s + ((k + 2 : ℕ) : ℂ)) 0 :=
          continuousAt_id.add continuousAt_const
        have hcont : ContinuousAt (fun s : ℂ ↦ Ring.choose (-s) (k + 2) *
            riemannZeta (s + ((k + 2 : ℕ) : ℂ)) * (a : ℂ) ^ (k + 2)) 0 :=
          (((differentiable_choose_neg (k + 2) 0).continuousAt.mul
            ((differentiableAt_riemannZeta
              (by rw [zero_add]; exact_mod_cast (by omega : k + 2 ≠ 1))).continuousAt.comp
              hk_cont)).mul continuousAt_const)
        have hval0 : Ring.choose (-(0 : ℂ)) (k + 2) * riemannZeta (0 + ((k + 2 : ℕ) : ℂ)) *
            (a : ℂ) ^ (k + 2) = 0 := by simp [Ring.choose_zero_succ]
        exact hcont.continuousWithinAt.trans_eq (congrArg 𝓝 hval0)
      · filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with s hs k
        have hs_norm : ‖s‖ ≤ 1 / 2 := by
          have := Metric.mem_ball.mp hs; rw [dist_zero_right] at this; exact this.le
        have hchoose_le : ∀ m : ℕ, ‖Ring.choose (-s) m‖ ≤ 1 := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            have hnorm := congrArg norm (choose_succ_mul (-s) m)
            rw [norm_mul, norm_mul, Complex.norm_natCast] at hnorm
            have hsub : ‖-s - (m : ℂ)‖ ≤ ((m + 1 : ℕ) : ℝ) :=
              (norm_sub_le _ _).trans (by
                rw [norm_neg, Complex.norm_natCast]; push_cast; linarith)
            have hmul : ((m + 1 : ℕ) : ℝ) * ‖Ring.choose (-s) (m + 1)‖ ≤
                ((m + 1 : ℕ) : ℝ) * 1 := by
              rw [hnorm, mul_comm _ 1]; exact mul_le_mul ihm hsub (norm_nonneg _) (by positivity)
            exact le_of_mul_le_mul_left hmul (by positivity)
        have hs_re : -s.re ≤ 1 / 2 :=
          (neg_le_abs s.re).trans ((Complex.abs_re_le_norm s).trans hs_norm)
        have hzeta_le : ‖riemannZeta (s + ((k + 2 : ℕ) : ℂ))‖ ≤ C := by
          rw [show s + ((k + 2 : ℕ) : ℂ) = (s + 2) + (k : ℂ) by push_cast; ring]
          exact norm_riemannZeta_add_nat_le_of_le (by norm_num : (1 : ℝ) < 3 / 2)
            (by simp; linarith) k
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul (hchoose_le (k + 2)) hzeta_le
          (norm_nonneg _) (by positivity)).trans_eq (one_mul C)) (pow_nonneg ha0.le _)
    have hrhs : Tendsto (fun s : ℂ ↦ hurwitzZetaShiftOne a s) (𝓝[≠] 0)
        (𝓝 (-1 / 2 + -(a : ℂ) + 0)) := by
      refine ((hterm0.add hterm1).add htail_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with s hs0 hs_ball
      have hsU : ∀ k : ℕ, s + (k : ℂ) ≠ 1 := fun k heq ↦ by
        have hnorm : ‖s‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hs_ball
        rcases k with _ | _ | k
        · simp only [Nat.cast_zero, add_zero] at heq; rw [heq, norm_one] at hnorm; linarith
        · exact hs0 (show s = 0 by push_cast at heq; linear_combination heq)
        · have hs_eq : s = -((k + 1 : ℕ) : ℂ) := by
            push_cast at heq ⊢; linear_combination heq
          have hns : ‖s‖ = (k + 1 : ℝ) := by
            rw [hs_eq, norm_neg, Complex.norm_natCast]; push_cast; ring
          linarith [show (1 : ℝ) ≤ (k + 1 : ℝ) by exact_mod_cast Nat.succ_pos k]
      have hsum := hurwitzZetaShiftOne_hasSum_of_Ioo ha0 ha_lt hsU
      rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add,
        ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add]
      simp [add_assoc]
    linear_combination tendsto_nhds_unique hlhs hrhs

/-- Explicit `s = 0` Kurokawa evaluation for `0 < q < 1`:
`∫_0^1 ζ(0, a) d_q a = 1 / 2 - 1 / (1 + q)`. -/
theorem jacksonIntegral_hurwitzZeta_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    QCalculus.jacksonIntegral (q : ℂ)
        (fun a : ℂ ↦ HurwitzZeta.hurwitzZeta (a.re : UnitAddCircle) 0) 1 =
      1 / 2 - 1 / (1 + (q : ℂ)) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hq2_norm : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hsum1 : Summable fun n : ℕ ↦ (1 / 2 : ℂ) * (q : ℂ) ^ n :=
    (summable_geometric_of_norm_lt_one hq_norm).mul_left _
  have hsum2 : Summable fun n : ℕ ↦ ((q : ℂ) ^ 2) ^ n :=
    summable_geometric_of_norm_lt_one hq2_norm
  have hterm : (fun n : ℕ ↦ (q : ℂ) ^ n * HurwitzZeta.hurwitzZeta
      ((((1 : ℂ) * (q : ℂ) ^ n).re : ℝ) : UnitAddCircle) 0) =
      fun n : ℕ ↦ (1 / 2 : ℂ) * (q : ℂ) ^ n - ((q : ℂ) ^ 2) ^ n := funext fun n ↦ by
    rw [one_mul, ← Complex.ofReal_pow, Complex.ofReal_re,
      hurwitzZeta_zero_eval (pow_pos hq0 n) (pow_le_one₀ hq0.le hq1.le),
      ← pow_mul, mul_comm 2 n, pow_mul, Complex.ofReal_pow]; ring
  rw [QCalculus.jacksonIntegral_def, mul_one, hterm, hsum1.tsum_sub hsum2,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hq_norm, tsum_geometric_of_norm_lt_one hq2_norm]
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have h1qp : 1 + (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + q).ne'
  have h1q2 : 1 - (q : ℂ) ^ 2 ≠ 0 := by
    rw [show 1 - (q : ℂ) ^ 2 = (1 - (q : ℂ)) * (1 + (q : ℂ)) by ring]
    exact mul_ne_zero h1q h1qp
  field_simp [h1q, h1qp, h1q2]; ring

end RepairTwo

end Papers.arxiv_2505_22896
