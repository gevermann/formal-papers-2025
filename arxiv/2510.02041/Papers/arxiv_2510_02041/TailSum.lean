module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_02041.TrigIntegrals
public import Papers.arxiv_2510_02041.ZetaRepresentation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Euler Summation on `(t, t²]` and Tail Estimate (Lemma 2.4)

This module formalizes the Euler–Maclaurin summation decomposition on `(t, t²]` and the explicit
bound on `∑_{t < n ≤ t²} (log n) n^{-s}` (Lemma 2.4) from Section 2 of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.euler_summation_Ioc`: Euler summation formula on `(a, b]` for
  continuously differentiable complex-valued functions.
- `Papers.arxiv_2510_02041.tailI1`, `Papers.arxiv_2510_02041.tailI2`,
  `Papers.arxiv_2510_02041.tailI3`, `Papers.arxiv_2510_02041.tailI4`,
  `Papers.arxiv_2510_02041.tailI5`,
  `Papers.arxiv_2510_02041.sum_Ioc_log_cpow_eq_I1_add_I5`: decomposition of
  `∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t^2⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)` as `I₁ + I₂ + I₃ + I₄ + I₅`.
- `Papers.arxiv_2510_02041.norm_neg_tailI1_add_zetaTermD_le`,
  `Papers.arxiv_2510_02041.norm_tailI2_add_tailI3_le`,
  `Papers.arxiv_2510_02041.norm_tailI4_le`, `Papers.arxiv_2510_02041.norm_tailI5_le`,
  `Papers.arxiv_2510_02041.lemma2_4`: component bounds and Lemma 2.4 (`≤ 2 * Real.log t + 1.944`
  for `t ≥ exp 2`).

## Source correspondence

- `riemann-zeta.tex` Section 2, Eq. `\label{6}` (lines 234–251): `euler_summation_Ioc`,
  `tailI1`–`tailI5`, `sum_Ioc_log_cpow_eq_I1_add_I5`.
- `riemann-zeta.tex` Section 2, Lemma `\label{lemma2.4}` (Eqs. `\label{40}`, lines 224–325):
  `lemma2_4`.

## Formalization Notes

1. In `riemann-zeta.tex` line 368 (Eq. `\label{8}`), the intermediate inequality
   `|\sum_{n=1}^{[t]} (\log n)/n^s| \le \int_0^t (\log u)/u^{1/2} du = 2 t^{1/2}(\log t - 2)`
   fails near `t = e^2` because `u \mapsto (\log u)/u^{1/2}` increases on `[1, e^2]`. Splitting the
   lower tail at `n = 8` and pairing `I₁` with `D(⌊t²⌋₊, s)` yields the exact bound of
   Theorem `\label{theorem1.1}` for all `t ≥ e^2`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Euler summation formula on `(a, b]` (Eq. `\label{6}`) -/

private noncomputable def eulerRemainder (Φ Φ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (∫ x in a..b, Φ x) +
    ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a -
    ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b +
    ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x

private lemma integrableOn_sawtooth_mul_continuous {u v : ℝ} (huv : u ≤ v) {Ψ : ℝ → ℂ}
    (hΨ : ContinuousOn Ψ (uIcc u v)) :
    IntervalIntegrable (fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Ψ x) volume u v := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2 ?_
  have hΨ_icc : ContinuousOn Ψ (Icc u v) := uIcc_of_le huv ▸ hΨ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ_icc
  have hm1 : Measurable (fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_id.sub
        (Monotone.measurable fun a b h ↦ Int.cast_le.mpr (Int.floor_mono h))).sub measurable_const)
  refine ⟨hm1.aestronglyMeasurable.restrict.mul (hΨ_icc.aestronglyMeasurable measurableSet_Icc),
    .restrict_of_bounded (C := M) measure_Icc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsaw : |x - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  exact (mul_le_mul hsaw (hM x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)

private lemma eulerRemainder_unit_lt {k : ℕ} {u v : ℝ} (hku : (k : ℝ) ≤ u) (huv : u ≤ v)
    (hvk : v < (k : ℝ) + 1) {Φ Φ' : ℝ → ℂ}
    (hΦ : ∀ x ∈ uIcc u v, HasDerivAt Φ (Φ' x) x)
    (hΦ'_cont : ContinuousOn Φ' (uIcc u v)) :
    eulerRemainder Φ Φ' u v = 0 := by
  have hfl_u : ⌊u⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hku, lt_of_le_of_lt huv hvk⟩
  have hfl_v : ⌊v⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hku.trans huv, hvk⟩
  have hΦ_cont : ContinuousOn Φ (uIcc u v) := fun x hx ↦
    (hΦ x hx).continuousAt.continuousWithinAt
  let w : ℝ → ℂ := fun x ↦ ((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)
  have hw_deriv : ∀ x ∈ uIcc u v, HasDerivAt w 1 x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ) - 1 / 2) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    simpa [w] using hd.ofReal_comp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x hx ↦ (hw_deriv x hx).continuousAt.continuousWithinAt) hΦ_cont
    (fun x hx ↦ hw_deriv x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ hΦ x (Ioo_subset_Icc_self hx))
    (Continuous.intervalIntegrable (by fun_prop) u v)
    hΦ'_cont.intervalIntegrable
  have hint_congr : (∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
      ∫ x in u..v, w x * Φ' x := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hfl_x : ⌊x⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hku.trans hx.1.le, lt_of_le_of_lt hx.2 hvk⟩
    simp [w, hfl_x]
  dsimp [eulerRemainder]
  simp only [Int.fract]
  rw [hint_congr, hibp, hfl_u, hfl_v]
  simp only [Int.cast_natCast, one_mul, w]
  ring

private lemma eulerRemainder_unit_end {k : ℕ} {u : ℝ} (hku : (k : ℝ) ≤ u)
    (hlt : u < (k : ℝ) + 1) {Φ Φ' : ℝ → ℂ}
    (hΦ : ∀ x ∈ uIcc u ((k : ℝ) + 1), HasDerivAt Φ (Φ' x) x)
    (hΦ'_cont : ContinuousOn Φ' (uIcc u ((k : ℝ) + 1))) :
    eulerRemainder Φ Φ' u ((k : ℝ) + 1) = Φ (k + 1) := by
  have huk1 : u ≤ (k : ℝ) + 1 := hlt.le
  have hfl_k1 : ⌊(k : ℝ) + 1⌋ = (k : ℤ) + 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfl_u : ⌊u⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hku, hlt⟩
  have hΦ_cont : ContinuousOn Φ (uIcc u ((k : ℝ) + 1)) := fun x hx ↦
    (hΦ x hx).continuousAt.continuousWithinAt
  let w : ℝ → ℂ := fun x ↦ ((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)
  have hw_deriv : ∀ x ∈ uIcc u ((k : ℝ) + 1), HasDerivAt w 1 x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ) - 1 / 2) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    simpa [w] using hd.ofReal_comp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x hx ↦ (hw_deriv x hx).continuousAt.continuousWithinAt) hΦ_cont
    (fun x hx ↦ hw_deriv x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ hΦ x (Ioo_subset_Icc_self hx))
    (Continuous.intervalIntegrable (by fun_prop) u ((k : ℝ) + 1))
    hΦ'_cont.intervalIntegrable
  have hint_congr : (∫ x in u..((k : ℝ) + 1), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
      ∫ x in u..((k : ℝ) + 1), w x * Φ' x := by
    rw [intervalIntegral.integral_of_le huk1, intervalIntegral.integral_of_le huk1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hfl_x : ⌊x⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨hku.trans hx.1.le, hx.2⟩
    simp [w, hfl_x]
  dsimp [eulerRemainder]
  simp only [Int.fract]
  rw [hint_congr, hibp, hfl_u, hfl_k1]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, one_mul, w]
  push_cast
  ring

private lemma eulerRemainder_add {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {Φ Φ' : ℝ → ℂ}
    (hΦ : ∀ x ∈ uIcc a b, HasDerivAt Φ (Φ' x) x)
    (hΦ'_cont : ContinuousOn Φ' (uIcc a b)) :
    eulerRemainder Φ Φ' a c + eulerRemainder Φ Φ' c b = eulerRemainder Φ Φ' a b := by
  have hΦ_cont : ContinuousOn Φ (uIcc a b) := fun x hx ↦
    (hΦ x hx).continuousAt.continuousWithinAt
  have hsub_ac : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb
  have hsub_cb : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac
  have hint1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ContinuousOn.intervalIntegrable (hΦ_cont.mono hsub_ac))
    (ContinuousOn.intervalIntegrable (hΦ_cont.mono hsub_cb))
  have hint2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (integrableOn_sawtooth_mul_continuous hac (hΦ'_cont.mono hsub_ac))
    (integrableOn_sawtooth_mul_continuous hcb (hΦ'_cont.mono hsub_cb))
  dsimp [eulerRemainder]
  simp only [Int.fract]
  rw [← hint1, ← hint2]
  ring

/-- **Euler summation formula on `(a, b]`** (`riemann-zeta.tex` Eq. `\label{6}`, lines 234–235):
for `0 ≤ a ≤ b` and any `C¹` function `Φ : ℝ → ℂ` on `[a, b]`,
`∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Φ n` equals the integral plus sawtooth boundary and remainder terms. -/
theorem euler_summation_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {Φ Φ' : ℝ → ℂ}
    (hΦ : ∀ x ∈ uIcc a b, HasDerivAt Φ (Φ' x) x)
    (hΦ'_cont : ContinuousOn Φ' (uIcc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Φ n =
      (∫ x in a..b, Φ x) +
        ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a -
        ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b +
        ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x := by
  change ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Φ n = eulerRemainder Φ Φ' a b
  have hb : 0 ≤ b := ha.trans hab
  have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hfl_le
  induction d generalizing b with
  | zero =>
    simp only [add_zero] at hd
    have hIoc : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hIoc, Finset.sum_empty]
    have hka : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    have hbk : b < (⌊a⌋₊ : ℝ) + 1 := by
      rw [← hd]; exact Nat.lt_floor_add_one b
    exact (eulerRemainder_unit_lt hka hab hbk hΦ hΦ'_cont).symm
  | succ d ih =>
    let k : ℕ := ⌊a⌋₊ + d
    have hk_eq : ⌊b⌋₊ = k + 1 := by dsimp [k]; omega
    have hk_ge1 : 1 ≤ k + 1 := by omega
    have hka : a ≤ (k : ℝ) + 1 := by
      have ha_lt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
      have h1 : (⌊a⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ⌊a⌋₊ ≤ k by dsimp [k]; omega)
      linarith
    have hkb : (k : ℝ) + 1 ≤ b := by
      have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
      rw [hk_eq] at h1
      push_cast at h1
      exact h1
    have hbk2 : b < ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [← hk_eq]; exact Nat.lt_floor_add_one b
    have hsub_ak : uIcc a ((k : ℝ) + 1) ⊆ uIcc a b := by
      rw [uIcc_of_le hka, uIcc_of_le hab]; exact Icc_subset_Icc_right hkb
    have hsub_kb : uIcc ((k : ℝ) + 1) b ⊆ uIcc a b := by
      rw [uIcc_of_le hkb, uIcc_of_le hab]; exact Icc_subset_Icc_left hka
    have hsplit1 := eulerRemainder_add hka hkb hΦ hΦ'_cont
    have hrem_kb : eulerRemainder Φ Φ' ((k : ℝ) + 1) b = 0 := by
      have h1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      rw [← h1]
      exact eulerRemainder_unit_lt (by rw [h1]) (by rw [h1]; exact hkb) hbk2
        (fun x hx ↦ hΦ x (hsub_kb (by rwa [h1] at hx)))
        (hΦ'_cont.mono (by rw [h1]; exact hsub_kb))
    have hIoc_split : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = insert (k + 1) (Finset.Ioc ⌊a⌋₊ k) := by
      rw [hk_eq]
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [k]; omega
    have hnotmem : k + 1 ∉ Finset.Ioc ⌊a⌋₊ k := by simp
    rw [hIoc_split, Finset.sum_insert hnotmem, ← hsplit1, hrem_kb, add_zero]
    by_cases hak : a ≤ (k : ℝ)
    · have hfl_k : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
      have hsub_ak0 : uIcc a (k : ℝ) ⊆ uIcc a b := by
        rw [uIcc_of_le hak, uIcc_of_le hab]; exact Icc_subset_Icc_right (by linarith)
      have hsub_kk1 : uIcc (k : ℝ) ((k : ℝ) + 1) ⊆ uIcc a b := by
        rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1), uIcc_of_le hab]
        exact Icc_subset_Icc hak hkb
      have hih := ih hak (fun x hx ↦ hΦ x (hsub_ak0 hx)) (hΦ'_cont.mono hsub_ak0)
        (Nat.cast_nonneg k) (by rw [hfl_k]; dsimp [k]; omega) (by rw [hfl_k])
      rw [hfl_k] at hih
      have hsplit2 := eulerRemainder_add hak (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
        (fun x hx ↦ hΦ x (hsub_ak hx)) (hΦ'_cont.mono hsub_ak)
      have hunit := eulerRemainder_unit_end (le_rfl : (k : ℝ) ≤ k)
        (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x hx ↦ hΦ x (hsub_kk1 hx)) (hΦ'_cont.mono hsub_kk1)
      rw [← hsplit2, hunit, ← hih, add_comm]
      push_cast
      rfl
    · rw [not_le] at hak
      have ha_lt_k1 : a < (k : ℝ) + 1 := by
        by_contra hge
        rw [not_lt] at hge
        have : k + 1 ≤ ⌊a⌋₊ := Nat.le_floor (by push_cast; linarith)
        omega
      have hfl_a_eq_k : ⌊a⌋₊ = k := (Nat.floor_eq_iff ha).mpr ⟨hak.le, ha_lt_k1⟩
      have hIoc_empty : Finset.Ioc ⌊a⌋₊ k = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hIoc_empty, Finset.sum_empty, add_zero]
      push_cast
      exact (eulerRemainder_unit_end hak.le ha_lt_k1
        (fun x hx ↦ hΦ x (hsub_ak hx)) (hΦ'_cont.mono hsub_ak)).symm

/-! ### Decomposition and bounds for `I₁, I₂, I₃, I₄, I₅` (Lemma 2.4) -/

/-- First Euler summation term `I₁(t) = ∫_t^{t²} (log x) x^{-s} dx` (Eq. `\label{6}`). -/
noncomputable def tailI1 (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  ∫ x in t..(t ^ 2), (Real.log x : ℂ) * (x : ℂ) ^ (-s)

/-- Second Euler summation boundary term `I₂(t) = ((t)) (log t) t^{-s}`. -/
noncomputable def tailI2 (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  (((t - (⌊t⌋ : ℝ) - 1 / 2 : ℝ) * Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s)

/-- Third Euler summation boundary term `I₃(t) = -((t²)) (log t²) t^{-2s}`. -/
noncomputable def tailI3 (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  (-1 : ℂ) * ((((t ^ 2 - (⌊t ^ 2⌋ : ℝ) - 1 / 2 : ℝ) * Real.log (t ^ 2) : ℝ) : ℂ) *
    ((t ^ 2 : ℝ) : ℂ) ^ (-s))

/-- Fourth Euler summation remainder integral `I₄(t) = ∫_t^{t²} ((x)) x^{-(s + 1)} dx`. -/
noncomputable def tailI4 (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  ∫ x in t..(t ^ 2), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- Fifth Euler summation remainder integral `I₅(t) = -s ∫_t^{t²} ((x)) (log x) x^{-(s + 1)} dx`. -/
noncomputable def tailI5 (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  (-s) * ∫ x in t..(t ^ 2),
    ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)

/-- **Eq. `\label{6}`** (`riemann-zeta.tex` lines 237–251): for `t ≥ exp 2` and `s = 1/2 + i t`,
the dyadic tail sum decomposes into `tailI1 t + tailI2 t + tailI3 t + tailI4 t + tailI5 t`. -/
theorem sum_Ioc_log_cpow_eq_I1_add_I5 {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t ^ 2⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) =
      tailI1 t + tailI2 t + tailI3 t + tailI4 t + tailI5 t := by
  intro s
  have ht_gt2 : 2 < t := by linarith [Real.add_one_le_exp 2]
  have ht_pos : 0 < t := by linarith
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  let Φ : ℝ → ℂ := fun x ↦ (Real.log x : ℂ) * (x : ℂ) ^ (-s)
  let Φ' : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (-(s + 1)) - s * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)
  have hΦ_deriv : ∀ x ∈ uIcc t (t ^ 2), HasDerivAt Φ (Φ' x) x := by
    intro x hx; rw [uIcc_of_le ht_le_t2] at hx
    have hx_pos : 0 < x := ht_pos.trans_le hx.1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
    have hd_log : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((x : ℂ)⁻¹) x := by
      have h1 := (Real.hasDerivAt_log hx_pos.ne').ofReal_comp
      refine h1.congr_deriv ?_
      simp [Complex.ofReal_inv]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s)) ((x : ℂ) ^ (-s - 1) * (-s)) x := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (-s)) ((x : ℂ) ^ (-s - 1) * (-s)) (x : ℂ) := by
        simpa [mul_comm] using
          HasDerivAt.cpow_const (c := -s) (hasDerivAt_id (x : ℂ)) (Or.inl (by simp [hx_pos]))
      simpa using h1.comp_ofReal
    refine (hd_log.mul hd_pow).congr_deriv ?_
    have hpow_rel1 : (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s + 1)) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hx0]; congr 1; ring
    have hpow_rel2 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-(s + 1)) := by congr 1; ring
    dsimp [Φ']
    rw [hpow_rel2, ← hpow_rel1]
    ring
  have hΦ'_cont : ContinuousOn Φ' (uIcc t (t ^ 2)) := by
    intro x hx; rw [uIcc_of_le ht_le_t2] at hx
    have hx_pos : 0 < x := ht_pos.trans_le hx.1
    have hp : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) x :=
      Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx_pos.ne')
    have hl : ContinuousAt (fun u : ℝ ↦ (Real.log u : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx_pos.ne')
    exact (hp.sub ((continuousAt_const.mul hp).mul hl)).continuousWithinAt
  have heul := euler_summation_Ioc ht_pos.le ht_le_t2 hΦ_deriv hΦ'_cont
  have hsum_congr : (∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t ^ 2⌋₊, Φ n) =
      ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t ^ 2⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [Φ]
  rw [← hsum_congr, heul]
  have hint_split : (∫ x in t..(t ^ 2), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
      tailI4 t + tailI5 t := by
    have hi1 : IntervalIntegrable
        (fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
        volume t (t ^ 2) := by
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      have hx' : x ∈ Icc t (t ^ 2) := (uIcc_of_le ht_le_t2) ▸ hx
      exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
        (Or.inr (ht_pos.trans_le hx'.1).ne')).continuousWithinAt
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
          (-s * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)))
        volume t (t ^ 2) := by
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      have hx' : x ∈ Icc t (t ^ 2) := (uIcc_of_le ht_le_t2) ▸ hx
      have hx_pos : 0 < x := ht_pos.trans_le hx'.1
      have hp : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) x :=
        Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr hx_pos.ne')
      have hl : ContinuousAt (fun u : ℝ ↦ (Real.log u : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx_pos.ne')
      exact ((continuousAt_const.mul hp).mul hl).continuousWithinAt
    have hcongr : (∫ x in t..(t ^ 2), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
        (∫ x in t..(t ^ 2), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) +
        ∫ x in t..(t ^ 2), ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
          (-s * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [Φ']; ring
    rw [hcongr]
    dsimp [tailI4, tailI5]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hint_split]
  simp only [tailI1, tailI2, tailI3, Φ]
  push_cast
  ring

private noncomputable def logCpowAntideriv (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (1 - s) * ((Real.log x : ℂ) / (1 - s) - 1 / (1 - s) ^ 2)

private lemma hasDerivAt_logCpowAntideriv {s : ℂ} (hs1 : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logCpowAntideriv s) ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hd_pow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s)) ((x : ℂ) ^ (-s) * (1 - s)) x := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (1 - s)) ((x : ℂ) ^ (1 - s - 1) * (1 - s)) (x : ℂ) := by
      simpa [mul_comm] using
        HasDerivAt.cpow_const (c := 1 - s) (hasDerivAt_id (x : ℂ)) (Or.inl (by simp [hx]))
    have h2 : (1 : ℂ) - s - 1 = -s := by ring
    rw [h2] at h1
    simpa using h1.comp_ofReal
  have hd_log : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ) / (1 - s) - 1 / (1 - s) ^ 2)
      ((x : ℂ)⁻¹ / (1 - s)) x := by
    have h1 := ((Real.hasDerivAt_log hx.ne').ofReal_comp.div_const (1 - s)).sub_const
      (1 / (1 - s) ^ 2)
    refine h1.congr_deriv ?_
    simp [Complex.ofReal_inv]
  refine (hd_pow.mul hd_log).congr_deriv ?_
  have hpow_rel : (x : ℂ) ^ (1 - s) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-s) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hx0]; congr 1; ring
  calc (x : ℂ) ^ (-s) * (1 - s) * ((Real.log x : ℂ) / (1 - s) - 1 / (1 - s) ^ 2) +
          (x : ℂ) ^ (1 - s) * ((x : ℂ)⁻¹ / (1 - s))
      = (x : ℂ) ^ (-s) * ((Real.log x : ℂ) * ((1 - s) / (1 - s)) -
          (1 - s) / (1 - s) ^ 2) + ((x : ℂ) ^ (1 - s) * (x : ℂ)⁻¹) / (1 - s) := by ring
    _ = (x : ℂ) ^ (-s) * ((Real.log x : ℂ) * 1 - 1 / (1 - s)) + (x : ℂ) ^ (-s) / (1 - s) := by
          rw [hpow_rel, div_self h1s, sq, div_mul_eq_div_div, div_self h1s]
    _ = (Real.log x : ℂ) * (x : ℂ) ^ (-s) := by ring

private lemma tailI1_eq {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    tailI1 t = logCpowAntideriv s (t ^ 2) - logCpowAntideriv s t := by
  intro s
  have ht_gt2 : 2 < t := by linarith [Real.add_one_le_exp 2]
  have ht_pos : 0 < t := by linarith
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    linarith
  have hd : ∀ x ∈ uIcc t (t ^ 2),
      HasDerivAt (logCpowAntideriv s) ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
    intro x hx; rw [uIcc_of_le ht_le_t2] at hx
    exact hasDerivAt_logCpowAntideriv hs1 (ht_pos.trans_le hx.1)
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.log x : ℂ) * (x : ℂ) ^ (-s))
      (uIcc t (t ^ 2)) := by
    intro x hx; rw [uIcc_of_le ht_le_t2] at hx
    have hx_pos : 0 < x := ht_pos.trans_le hx.1
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log hx_pos.ne')).mul
        (Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr hx_pos.ne'))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

private lemma exp_two_gt_bound : (7.389056 : ℝ) < Real.exp 2 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]; nlinarith

private lemma log_div_sqrt_le_two_div_exp_one {t : ℝ} (ht_pos : 0 < t) :
    Real.log t / Real.sqrt t ≤ 2 / Real.exp 1 := by
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t / Real.exp 1 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr ht_pos) (Real.exp_pos 1))
    rw [Real.log_div (Real.sqrt_pos.mpr ht_pos).ne' (Real.exp_ne_zero 1), Real.log_exp] at hsub
    linarith
  have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
    calc Real.log t = Real.log (Real.sqrt t ^ 2) := by rw [Real.sq_sqrt ht_pos.le]
      _ = 2 * Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
  calc Real.log t / Real.sqrt t = 2 * Real.log (Real.sqrt t) / Real.sqrt t := by rw [hlog_sq]
    _ ≤ 2 * (Real.sqrt t / Real.exp 1) / Real.sqrt t := by gcongr
    _ = 2 / Real.exp 1 := by field_simp [(Real.sqrt_pos.mpr ht_pos).ne']

private lemma norm_one_sub_half_add_I_mul (t : ℝ) :
    ‖(1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = Real.sqrt (1 / 4 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat]
  norm_num
  ring_nf

private lemma norm_logCpowAntideriv_self_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖logCpowAntideriv s t‖ ≤ 0.786 := by
  intro s
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := exp_two_gt_bound
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht_pos : 0 < t := by linarith
  have hsqrt_gt : (2.7182 : ℝ) < Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.7182)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  have hlog_div_sqrt : Real.log t / Real.sqrt t ≤ 0.7358 := by
    calc Real.log t / Real.sqrt t ≤ 2 / Real.exp 1 := log_div_sqrt_le_two_div_exp_one ht_pos
      _ ≤ 2 / 2.7182818283 := div_le_div_of_nonneg_left zero_le_two (by norm_num) he1.le
      _ ≤ 0.7358 := by norm_num
  have h1s_norm : ‖(1 : ℂ) - s‖ = Real.sqrt (1 / 4 + t ^ 2) := norm_one_sub_half_add_I_mul t
  have hpow_norm : ‖(t : ℂ) ^ (1 - s)‖ = Real.sqrt t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Real.sqrt_eq_rpow]
    congr 1; simp [s]; norm_num
  have hsqrt_ge_t : t ≤ Real.sqrt (1 / 4 + t ^ 2) := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
      _ ≤ Real.sqrt (1 / 4 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  dsimp [logCpowAntideriv]
  rw [norm_mul, hpow_norm]
  have htri : ‖(Real.log t : ℂ) / (1 - s) - 1 / (1 - s) ^ 2‖ ≤
      Real.log t / Real.sqrt (1 / 4 + t ^ 2) + 1 / (1 / 4 + t ^ 2) := by
    calc ‖(Real.log t : ℂ) / (1 - s) - 1 / (1 - s) ^ 2‖
        ≤ ‖(Real.log t : ℂ) / (1 - s)‖ + ‖(1 : ℂ) / (1 - s) ^ 2‖ := norm_sub_le _ _
      _ = Real.log t / Real.sqrt (1 / 4 + t ^ 2) + 1 / (1 / 4 + t ^ 2) := by
          rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hlogt_nn, h1s_norm, Real.sq_sqrt (by positivity)]
  have hb1 : Real.sqrt t * (Real.log t / Real.sqrt (1 / 4 + t ^ 2)) ≤ 0.7358 := by
    calc Real.sqrt t * (Real.log t / Real.sqrt (1 / 4 + t ^ 2))
        ≤ Real.sqrt t * (Real.log t / t) := by
          gcongr
      _ = Real.log t / Real.sqrt t := by
          have hsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
          calc Real.sqrt t * (Real.log t / t)
              = Real.sqrt t * (Real.log t / (Real.sqrt t * Real.sqrt t)) := by
                conv_lhs => rhs; rhs; rw [hsq]
            _ = (Real.sqrt t / Real.sqrt t) * (Real.log t / Real.sqrt t) := by ring
            _ = Real.log t / Real.sqrt t := by
                rw [div_self (Real.sqrt_pos.mpr ht_pos).ne', one_mul]
      _ ≤ 0.7358 := hlog_div_sqrt
  have hb2 : Real.sqrt t * (1 / (1 / 4 + t ^ 2)) ≤ 0.05 := by
    calc Real.sqrt t * (1 / (1 / 4 + t ^ 2))
        ≤ Real.sqrt t * (1 / t ^ 2) := by gcongr; linarith
      _ = 1 / (t * Real.sqrt t) := by
          have : t ^ 2 = t * (Real.sqrt t * Real.sqrt t) := by
            rw [Real.mul_self_sqrt ht_pos.le]; ring
          rw [this]; field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
      _ ≤ 1 / (7.389056 * 2.7182) := by
          gcongr
      _ ≤ 0.05 := by norm_num
  nlinarith [Real.sqrt_nonneg t]

private lemma norm_tailI1_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖tailI1 t‖ ≤ 2 * Real.log t + 0.922 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := exp_two_gt_bound
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have h1s_norm : ‖(1 : ℂ) - s‖ = Real.sqrt (1 / 4 + t ^ 2) := norm_one_sub_half_add_I_mul t
  have hpow2_norm : ‖((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ = t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht2_pos]
    have hre : (1 - s).re = 1 / 2 := by simp [s]; norm_num
    rw [hre, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht_pos.le]
  have hsqrt_ge_t : t ≤ Real.sqrt (1 / 4 + t ^ 2) := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
      _ ≤ Real.sqrt (1 / 4 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have htop : ‖logCpowAntideriv s (t ^ 2)‖ ≤ 2 * Real.log t + 0.136 := by
    dsimp [logCpowAntideriv]
    rw [norm_mul, hpow2_norm]
    have htri : ‖(Real.log (t ^ 2) : ℂ) / (1 - s) - 1 / (1 - s) ^ 2‖ ≤
        2 * Real.log t / Real.sqrt (1 / 4 + t ^ 2) + 1 / (1 / 4 + t ^ 2) := by
      calc ‖(Real.log (t ^ 2) : ℂ) / (1 - s) - 1 / (1 - s) ^ 2‖
          ≤ ‖(Real.log (t ^ 2) : ℂ) / (1 - s)‖ + ‖(1 : ℂ) / (1 - s) ^ 2‖ := norm_sub_le _ _
        _ = 2 * Real.log t / Real.sqrt (1 / 4 + t ^ 2) + 1 / (1 / 4 + t ^ 2) := by
            rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              Real.log_pow, Nat.cast_ofNat, abs_of_nonneg (by positivity), h1s_norm,
              Real.sq_sqrt (by positivity)]
    have hb1 : t * (2 * Real.log t / Real.sqrt (1 / 4 + t ^ 2)) ≤ 2 * Real.log t := by
      calc t * (2 * Real.log t / Real.sqrt (1 / 4 + t ^ 2))
          ≤ t * (2 * Real.log t / t) := by gcongr
        _ = 2 * Real.log t := by field_simp [ht_pos.ne']
    have hb2 : t * (1 / (1 / 4 + t ^ 2)) ≤ 0.136 := by
      calc t * (1 / (1 / 4 + t ^ 2)) ≤ t * (1 / t ^ 2) := by gcongr; linarith
        _ = 1 / t := by field_simp [ht_pos.ne']
        _ ≤ 1 / 7.389056 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le
        _ ≤ 0.136 := by norm_num
    nlinarith
  have hbot : ‖logCpowAntideriv s t‖ ≤ 0.786 := norm_logCpowAntideriv_self_le ht
  rw [tailI1_eq ht]
  calc ‖logCpowAntideriv s (t ^ 2) - logCpowAntideriv s t‖
      ≤ ‖logCpowAntideriv s (t ^ 2)‖ + ‖logCpowAntideriv s t‖ := norm_sub_le _ _
    _ ≤ (2 * Real.log t + 0.136) + 0.786 := add_le_add htop hbot
    _ = 2 * Real.log t + 0.922 := by ring

/-- Cancellation bound `‖-tailI1 t + zetaTermD ⌊t^2⌋₊ s‖ ≤ 1.488` for `t ≥ exp 2`. -/
theorem norm_neg_tailI1_add_zetaTermD_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let N : ℕ := ⌊t ^ 2⌋₊
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖-tailI1 t + zetaTermD N s‖ ≤ 1.488 := by
  intro N s
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := exp_two_gt_bound
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht2_gt : (54.598 : ℝ) < t ^ 2 := by nlinarith
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht2_sub_pos : 0 < t ^ 2 - 1 := by linarith
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_gt : t ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor (t ^ 2)
  have hN_le : (N : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    linarith
  have h1s_norm : ‖(1 : ℂ) - s‖ = Real.sqrt (1 / 4 + t ^ 2) := norm_one_sub_half_add_I_mul t
  have hsqrt_ge_t : t ≤ Real.sqrt (1 / 4 + t ^ 2) := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
      _ ≤ Real.sqrt (1 / 4 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hD_rew : zetaTermD N s = (N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (1 - s) := by
    rw [zetaTermD_def]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hpow_rel : (N : ℂ) ^ (1 - s) * (N : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hN0, show 1 - s + (s - 1) = 0 by ring, Complex.cpow_zero]
    have hpow_ne : (N : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
    have hs_sub_ne : s - 1 ≠ 0 := by
      intro h; apply hs1; linear_combination -h
    rw [← neg_div, div_eq_div_iff (mul_ne_zero hs_sub_ne hpow_ne) hs1]
    calc -(Real.log N : ℂ) * (1 - s)
        = 1 * ((Real.log N : ℂ) * (s - 1)) := by ring
      _ = ((N : ℂ) ^ (1 - s) * (N : ℂ) ^ (s - 1)) * ((Real.log N : ℂ) * (s - 1)) := by
          rw [hpow_rel]
      _ = (N : ℂ) ^ (1 - s) * (Real.log N : ℂ) * ((s - 1) * (N : ℂ) ^ (s - 1)) := by ring
  have hdecomp : -tailI1 t + zetaTermD N s =
      ((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) - (Real.log (t ^ 2) : ℂ))) / (1 - s) +
      (((N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)) * (Real.log (t ^ 2) : ℂ)) / (1 - s) +
      ((t ^ 2 : ℝ) : ℂ) ^ (1 - s) / (1 - s) ^ 2 + logCpowAntideriv s t := by
    rw [tailI1_eq ht, hD_rew]
    dsimp [logCpowAntideriv]
    ring
  have hNpow_norm : ‖(N : ℂ) ^ (1 - s)‖ = Real.sqrt N := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Real.sqrt_eq_rpow]
    congr 1; simp [s]; norm_num
  have hsqrtN_le_t : Real.sqrt N ≤ t := by
    calc Real.sqrt N ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hN_le
      _ = t := Real.sqrt_sq ht_pos.le
  have hterm1 : ‖((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) - (Real.log (t ^ 2) : ℂ))) / (1 - s)‖ ≤
      0.019 := by
    have hlog_diff : |Real.log N - Real.log (t ^ 2)| ≤ 1 / (t ^ 2 - 1) := by
      have hnonpos : Real.log N - Real.log (t ^ 2) ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log hN_pos hN_le)
      rw [abs_of_nonpos hnonpos, neg_sub, ← Real.log_div ht2_pos.ne' hN_pos.ne']
      calc Real.log (t ^ 2 / N) ≤ t ^ 2 / N - 1 :=
            Real.log_le_sub_one_of_pos (div_pos ht2_pos hN_pos)
        _ = (t ^ 2 - N) / N := by field_simp [hN_pos.ne']
        _ ≤ 1 / (t ^ 2 - 1) :=
            div_le_div₀ zero_le_one (by linarith) ht2_sub_pos hN_gt.le
    rw [norm_div, norm_mul, hNpow_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, h1s_norm]
    calc Real.sqrt N * |Real.log N - Real.log (t ^ 2)| / Real.sqrt (1 / 4 + t ^ 2)
        ≤ t * (1 / (t ^ 2 - 1)) / t :=
          div_le_div₀ (by positivity)
            (mul_le_mul hsqrtN_le_t hlog_diff (abs_nonneg _) ht_pos.le) ht_pos hsqrt_ge_t
      _ = 1 / (t ^ 2 - 1) := by field_simp [ht_pos.ne']
      _ ≤ 1 / 53.598 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      _ ≤ 0.019 := by norm_num
  have hterm2 : ‖(((N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)) *
      (Real.log (t ^ 2) : ℂ)) / (1 - s)‖ ≤ 0.547 := by
    have hmv : ‖(N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ ≤
        Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1) := by
      have hd_mvt : ∀ x ∈ Icc (N : ℝ) (t ^ 2),
          HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s))
            ((1 - s) * (x : ℂ) ^ (-s)) (Icc (N : ℝ) (t ^ 2)) x := by
        intro x hx
        have hx_pos : 0 < x := hN_pos.trans_le hx.1
        have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (1 - s))
            ((x : ℂ) ^ (1 - s - 1) * (1 - s)) (x : ℂ) := by
          simpa [mul_comm] using
            HasDerivAt.cpow_const (c := 1 - s) (hasDerivAt_id (x : ℂ)) (Or.inl (by simp [hx_pos]))
        have h2 : (1 : ℂ) - s - 1 = -s := by ring
        rw [h2] at h1
        exact (h1.comp_ofReal.congr_deriv (by ring)).hasDerivWithinAt
      have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_mvt
        (C := Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1))
        (fun x hx ↦ by
          have hx_pos : 0 < x := hN_pos.trans_le hx.1
          rw [norm_mul, h1s_norm, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
          rw [hre, Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.sqrt_pos.mpr ht2_sub_pos) (Real.sqrt_le_sqrt (hN_gt.le.trans hx.1)))
            (Real.sqrt_nonneg _))
        (convex_Icc _ _) ⟨hN_le, le_rfl⟩ ⟨le_rfl, hN_le⟩
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hN_le), neg_sub] at hbound
      calc ‖(N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖
          ≤ Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1) * (t ^ 2 - N) := hbound
        _ ≤ Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1) := mul_one _
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.log_pow,
      Nat.cast_ofNat, abs_of_nonneg (by positivity), h1s_norm]
    have hdiv_le : ‖(N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ * (2 * Real.log t) /
        Real.sqrt (1 / 4 + t ^ 2) ≤ 2 * Real.log t / Real.sqrt (t ^ 2 - 1) := by
      calc ‖(N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ * (2 * Real.log t) /
            Real.sqrt (1 / 4 + t ^ 2)
          ≤ (Real.sqrt (1 / 4 + t ^ 2) / Real.sqrt (t ^ 2 - 1)) * (2 * Real.log t) /
              Real.sqrt (1 / 4 + t ^ 2) := by
            gcongr
        _ = 2 * Real.log t / Real.sqrt (t ^ 2 - 1) := by
            field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 / 4 + t ^ 2)).ne']
    have hsqrt_sub : (0.9907 : ℝ) * t ≤ Real.sqrt (t ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 0.9907 * t)]
      refine Real.sqrt_le_sqrt ?_
      norm_num at ht2_gt
      nlinarith
    have hlogt_div_t : Real.log t / t ≤ 2 / 7.389056 := by
      have h1 : Real.log (t / Real.exp 2) ≤ t / Real.exp 2 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ht_pos (Real.exp_pos 2))
      have h2 : Real.log t ≤ 2 + t / Real.exp 2 - 1 := by
        rw [Real.log_div ht_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
        linarith
      calc Real.log t / t ≤ (1 + t / Real.exp 2) / t := by gcongr; linarith
        _ = 1 / t + 1 / Real.exp 2 := by field_simp [ht_pos.ne']
        _ ≤ 1 / 7.389056 + 1 / 7.389056 := add_le_add
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le)
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) he2_gt.le)
        _ = 2 / 7.389056 := by ring
    calc ‖(N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ * (2 * Real.log t) /
          Real.sqrt (1 / 4 + t ^ 2)
        ≤ 2 * Real.log t / Real.sqrt (t ^ 2 - 1) := hdiv_le
      _ ≤ 2 * Real.log t / (0.9907 * t) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_sub
      _ = (2 / 0.9907) * (Real.log t / t) := by ring
      _ ≤ (2 / 0.9907) * (2 / 7.389056) := by gcongr
      _ ≤ 0.547 := by norm_num
  have hterm3 : ‖((t ^ 2 : ℝ) : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ ≤ 0.136 := by
    rw [norm_div, norm_pow, h1s_norm, Real.sq_sqrt (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos ht2_pos]
    have hre : (1 - s).re = 1 / 2 := by simp [s]; norm_num
    rw [hre, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht_pos.le]
    calc t / (1 / 4 + t ^ 2) ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_left ht_pos.le (sq_pos_of_pos ht_pos) (by linarith)
      _ = 1 / t := by field_simp [ht_pos.ne']
      _ ≤ 1 / 7.389056 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le
      _ ≤ 0.136 := by norm_num
  have hterm4 : ‖logCpowAntideriv s t‖ ≤ 0.786 := norm_logCpowAntideriv_self_le ht
  rw [hdecomp]
  have htri : ‖((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) - (Real.log (t ^ 2) : ℂ))) / (1 - s) +
      (((N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)) * (Real.log (t ^ 2) : ℂ)) / (1 - s) +
      ((t ^ 2 : ℝ) : ℂ) ^ (1 - s) / (1 - s) ^ 2 + logCpowAntideriv s t‖ ≤
      ‖((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) - (Real.log (t ^ 2) : ℂ))) / (1 - s)‖ +
      ‖(((N : ℂ) ^ (1 - s) - ((t ^ 2 : ℝ) : ℂ) ^ (1 - s)) * (Real.log (t ^ 2) : ℂ)) / (1 - s)‖ +
      ‖((t ^ 2 : ℝ) : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ + ‖logCpowAntideriv s t‖ :=
    (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

/-- Upper bound `‖tailI2 t + tailI3 t‖ ≤ 0.639` for `t ≥ exp 2`. -/
theorem norm_tailI2_add_tailI3_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖tailI2 t + tailI3 t‖ ≤ 0.639 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := exp_two_gt_bound
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hsaw : ∀ x : ℝ, |x - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 / 2 := fun x ↦ by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have hlog_div_sqrt : Real.log t / Real.sqrt t ≤ 0.7358 := by
    calc Real.log t / Real.sqrt t ≤ 2 / Real.exp 1 := log_div_sqrt_le_two_div_exp_one ht_pos
      _ ≤ 2 / 2.7182818283 := div_le_div_of_nonneg_left zero_le_two (by norm_num) he1.le
      _ ≤ 0.7358 := by norm_num
  have hlog_div_t : Real.log t / t ≤ 2 / 7.389056 := by
    have h1 : Real.log (t / Real.exp 2) ≤ t / Real.exp 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ht_pos (Real.exp_pos 2))
    have h2 : Real.log t ≤ 2 + t / Real.exp 2 - 1 := by
      rw [Real.log_div ht_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
      linarith
    calc Real.log t / t ≤ (1 + t / Real.exp 2) / t := by gcongr; linarith
      _ = 1 / t + 1 / Real.exp 2 := by field_simp [ht_pos.ne']
      _ ≤ 1 / 7.389056 + 1 / 7.389056 := add_le_add
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht_gt.le)
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) he2_gt.le)
      _ = 2 / 7.389056 := by ring
  have h2 : ‖tailI2 t‖ ≤ 1 / 2 * 0.7358 := by
    dsimp [tailI2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlogt_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
    calc |t - (⌊t⌋ : ℝ) - 1 / 2| * Real.log t * (Real.sqrt t)⁻¹
        ≤ (1 / 2) * Real.log t * (Real.sqrt t)⁻¹ := by
          gcongr; exact hsaw t
      _ = 1 / 2 * (Real.log t / Real.sqrt t) := by ring
      _ ≤ 1 / 2 * 0.7358 := by gcongr
  have h3 : ‖tailI3 t‖ ≤ 2 / 7.389056 := by
    dsimp [tailI3]
    rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, Real.log_pow, Nat.cast_ofNat, abs_of_nonneg (mul_nonneg zero_le_two hlogt_nn),
      Complex.norm_cpow_eq_rpow_re_of_pos ht2_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg ht2_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht_pos.le]
    calc |Int.fract (t ^ 2) - 1 / 2| * (2 * Real.log t) * t⁻¹
        ≤ (1 / 2) * (2 * Real.log t) * t⁻¹ := by
          gcongr
          rw [Int.fract]
          exact hsaw (t ^ 2)
      _ = Real.log t / t := by ring
      _ ≤ 2 / 7.389056 := hlog_div_t
  calc ‖tailI2 t + tailI3 t‖ ≤ ‖tailI2 t‖ + ‖tailI3 t‖ := norm_add_le _ _
    _ ≤ 1 / 2 * 0.7358 + 2 / 7.389056 := add_le_add h2 h3
    _ ≤ 0.639 := by norm_num

private lemma four_pi_sq_div_three_sub_one_le :
    4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1)) ≤ 0.342 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hden : 0 < 3 * (4 * Real.pi ^ 2 - 1) := by linarith
  rw [div_le_iff₀ hden]
  linarith

private lemma norm_ofReal_sub_I_mul_ofReal (a b : ℝ) :
    ‖(a : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
  ring_nf

/-- Upper bound `‖tailI4 t‖ ≤ 0.0242` for `t ≥ exp 2`. -/
theorem norm_tailI4_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖tailI4 t‖ ≤ 0.0242 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht_pos : 0 < t := by linarith
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have ha_t : t / (2 * Real.pi) < t :=
    div_lt_self ht_pos (by linarith [Real.pi_gt_three])
  have hsqrt_gt : (2.71828 : ℝ) < Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.71828)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  have hpow32 : (20.085 : ℝ) < t * Real.sqrt t := by nlinarith
  have hzeta2 : ∑' v : ℕ, 1 / ((v : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    have hz := hasSum_zeta_two.tsum_eq
    rw [Summable.tsum_eq_zero_add] at hz
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add] at hz
      simpa using hz
    · exact summable_one_div_nat_pow.mpr one_lt_two
  have hser_bound : ∀ isSin : Bool,
      |∫ x in t..(t ^ 2), (x - (⌊x⌋ : ℝ) - 1 / 2) *
        ((if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) /
          x ^ (1 + (1 / 2 : ℝ)))| ≤ 0.0171 := by
    intro isSin
    let g : ℝ → ℝ := fun x ↦
      (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) /
        x ^ (1 + (1 / 2 : ℝ))
    let g' : ℝ → ℝ := fun x ↦
      ((if isSin then Real.cos (t * Real.log x) else -Real.sin (t * Real.log x)) * (t / x) *
          x ^ (1 + (1 / 2 : ℝ)) -
        (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) *
          ((1 + (1 / 2 : ℝ)) * x ^ (1 + (1 / 2 : ℝ) - 1))) / (x ^ (1 + (1 / 2 : ℝ))) ^ 2
    have hg_deriv : ∀ x ∈ uIcc t (t ^ 2), HasDerivAt g (g' x) x := by
      intro x hx; rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u) (t / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx_pos.ne').const_mul t
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ)))
          ((1 + (1 / 2 : ℝ)) * x ^ (1 + (1 / 2 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      cases isSin
      · exact (((Real.hasDerivAt_cos (t * Real.log x)).comp x harg).div hpow
          (Real.rpow_pos_of_pos hx_pos _).ne')
      · exact (((Real.hasDerivAt_sin (t * Real.log x)).comp x harg).div hpow
          (Real.rpow_pos_of_pos hx_pos _).ne')
    have hg'_int : IntervalIntegrable g' volume t (t ^ 2) := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
      have hp1 : ContinuousAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ))) x :=
        continuousAt_id.rpow_const (Or.inl hx_pos.ne')
      have hp2 : ContinuousAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ) - 1)) x :=
        continuousAt_id.rpow_const (Or.inl hx_pos.ne')
      have hc1 : ContinuousAt (fun _ : ℝ ↦ (1 + (1 / 2 : ℝ))) x := continuousAt_const
      cases isSin
      · have hs : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u)) x :=
          Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hlog)
        have hc : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u)) x :=
          Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)
        exact (((((hs.neg.mul (continuousAt_const.div continuousAt_id hx_pos.ne')).mul hp1).sub
          (hc.mul (hc1.mul hp2))).div
            (hp1.pow 2) (pow_ne_zero 2 (Real.rpow_pos_of_pos hx_pos _).ne'))).continuousWithinAt
              (s := uIcc t (t ^ 2))
      · have hs : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u)) x :=
          Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hlog)
        have hc : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u)) x :=
          Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)
        exact (((((hc.mul (continuousAt_const.div continuousAt_id hx_pos.ne')).mul hp1).sub
          (hs.mul (hc1.mul hp2))).div
            (hp1.pow 2) (pow_ne_zero 2 (Real.rpow_pos_of_pos hx_pos _).ne'))).continuousWithinAt
              (s := uIcc t (t ^ 2))
    rw [sawtooth_fourier_integral_eq ht_le_t2 hg_deriv hg'_int]
    let majorant : ℕ → ℝ := fun v ↦
      (4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t))) *
        (6 / Real.pi ^ 2 * (1 / ((v : ℝ) + 1) ^ 2))
    have hmaj_sum : HasSum majorant
        (4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t))) := by
      have h1 : Summable (fun v : ℕ ↦ 1 / ((v : ℝ) + 1) ^ 2) := by
        simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr one_lt_two)
      have h2 := (h1.hasSum.mul_left (6 / Real.pi ^ 2)).mul_left
        (4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t)))
      convert h2 using 1
      rw [hzeta2]
      field_simp [Real.pi_ne_zero]
    have hterm_le : ∀ v : ℕ,
        ‖-(1 / (Real.pi * ((v : ℝ) + 1))) *
          ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x‖ ≤ majorant v := by
      intro v
      set m : ℝ := (v : ℝ) + 1
      have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
      have hm_pos : 0 < m := by linarith
      have hosc : |∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x| ≤
          8 * Real.pi * m * t /
            (t ^ (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2)) := by
        have hcongr : (∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x) =
            ∫ x in t..(t ^ 2),
              (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) *
                Real.sin (2 * Real.pi * (v + 1 : ℕ) * x) / x ^ (1 + (1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp [g, m]; push_cast; ring
        rw [hcongr]
        cases isSin
        · simpa [m] using oscillatory_integral_cos_sin_le (v := v + 1) ht_pos
            (by nlinarith) ht_pos ha_t (by omega) (by norm_num)
        · simpa [m] using oscillatory_integral_sin_sin_le (v := v + 1) ht_pos
            (by nlinarith) ht_pos ha_t (by omega) (by norm_num)
      have hden_ge : (4 * Real.pi ^ 2 - 1) * m ^ 2 ≤ 4 * Real.pi ^ 2 * m ^ 2 - 1 := by
        nlinarith [sq_nonneg m]
      have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / (Real.pi * m)) * |∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x|
          ≤ (1 / (Real.pi * m)) * (8 * Real.pi * m * t /
              (t ^ (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2))) := by
            gcongr
        _ = 8 / (t * Real.sqrt t * (4 * Real.pi ^ 2 * m ^ 2 - 1)) := by
            rw [← Real.sqrt_eq_rpow]
            have hfac : 4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2 =
                t ^ 2 * (4 * Real.pi ^ 2 * m ^ 2 - 1) := by ring
            rw [hfac]
            field_simp [Real.pi_ne_zero, hm_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
        _ ≤ 8 / (t * Real.sqrt t * ((4 * Real.pi ^ 2 - 1) * m ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos))
                (mul_pos (by linarith) (sq_pos_of_pos hm_pos)))
              (mul_le_mul_of_nonneg_left hden_ge (by positivity))
        _ = majorant v := by
            dsimp [majorant, m]
            field_simp [Real.pi_ne_zero, hm_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
            ring
    have habs_le : |∑' v : ℕ, -(1 / (Real.pi * ((v : ℝ) + 1))) *
        ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x| ≤
        ∑' v : ℕ, majorant v := by
      rw [← Real.norm_eq_abs]
      have hsum_norm : Summable (fun v : ℕ ↦ ‖-(1 / (Real.pi * ((v : ℝ) + 1))) *
          ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum.summable
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum hterm_le hmaj_sum.summable)
    rw [hmaj_sum.tsum_eq] at habs_le
    calc |∑' v : ℕ, -(1 / (Real.pi * ((v : ℝ) + 1))) *
            ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x|
        ≤ 4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t)) := habs_le
      _ = (4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1))) / (t * Real.sqrt t) := by
          simp only [div_div]
      _ ≤ 0.342 / 20.085 :=
          div_le_div₀ (by positivity) four_pi_sq_div_three_sub_one_le (by norm_num) hpow32.le
      _ ≤ 0.0171 := by norm_num
  let intCos : ℝ := ∫ x in t..(t ^ 2),
    (x - (⌊x⌋ : ℝ) - 1 / 2) * (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)))
  let intSin : ℝ := ∫ x in t..(t ^ 2),
    (x - (⌊x⌋ : ℝ) - 1 / 2) * (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)))
  have hsplit_int : tailI4 t = (intCos : ℂ) - Complex.I * (intSin : ℂ) := by
    have hcongr : tailI4 t = ∫ x in t..(t ^ 2),
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ) -
        Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hcpow : (x : ℂ) ^ (-(s + 1)) =
          ((x ^ (-(1 + (1 / 2 : ℝ))) : ℝ) : ℂ) *
            ((Real.cos (t * Real.log x) : ℂ) - Complex.I * (Real.sin (t * Real.log x) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx_pos.ne'),
          ← Complex.ofReal_log hx_pos.le]
        have hexp_arg : (↑(Real.log x) : ℂ) * (-(s + 1)) =
            ((-(1 + (1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) +
              ((-(t * Real.log x) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s] <;> ring
        rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.rpow_def_of_pos hx_pos, Complex.ofReal_exp]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_mul]
        ring
      dsimp [tailI4]
      rw [hcpow, Real.rpow_neg hx_pos.le]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hi_cos : IntervalIntegrable (fun x : ℝ ↦
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ)) volume t (t ^ 2) := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      rw [heq]
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_log hx_pos.ne'))).div
          (continuousAt_id.rpow_const (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
    have hi_sin : IntervalIntegrable (fun x : ℝ ↦
        Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ)) volume t (t ^ 2) := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ))) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      refine IntervalIntegrable.const_mul ?_ Complex.I
      rw [heq]
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_log hx_pos.ne'))).div
          (continuousAt_id.rpow_const (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub hi_cos hi_sin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hcos : |intCos| ≤ 0.0171 := by simpa [intCos] using hser_bound false
  have hsin : |intSin| ≤ 0.0171 := by simpa [intSin] using hser_bound true
  have hc2 : intCos ^ 2 ≤ 0.0171 ^ 2 := by nlinarith [abs_le.mp hcos]
  have hs2 : intSin ^ 2 ≤ 0.0171 ^ 2 := by nlinarith [abs_le.mp hsin]
  rw [hsplit_int, norm_ofReal_sub_I_mul_ofReal, Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith [show (0.0171 : ℝ) ^ 2 + 0.0171 ^ 2 ≤ 0.0242 ^ 2 by norm_num]⟩

/-- Upper bound `‖tailI5 t‖ ≤ 0.3568` for `t ≥ exp 2`. -/
theorem norm_tailI5_le {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖tailI5 t‖ ≤ 0.3568 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht_pos : 0 < t := by linarith
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have ha_t : t / (2 * Real.pi) < t :=
    div_lt_self ht_pos (by linarith [Real.pi_gt_three])
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog_div_sqrt : Real.log t / Real.sqrt t ≤ 0.73576 := by
    calc Real.log t / Real.sqrt t ≤ 2 / Real.exp 1 := log_div_sqrt_le_two_div_exp_one ht_pos
      _ ≤ 2 / 2.7182818283 := div_le_div_of_nonneg_left zero_le_two (by norm_num) he1.le
      _ ≤ 0.73576 := by norm_num
  have hzeta2 : ∑' v : ℕ, 1 / ((v : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    have hz := hasSum_zeta_two.tsum_eq
    rw [Summable.tsum_eq_zero_add] at hz
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add] at hz
      simpa using hz
    · exact summable_one_div_nat_pow.mpr one_lt_two
  have hs_norm : ‖s‖ = Real.sqrt (1 / 4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat, Complex.one_re,
      Complex.one_im]
    norm_num
    ring_nf
  have hser_bound : ∀ isSin : Bool,
      ‖s‖ * |∫ x in t..(t ^ 2), (x - (⌊x⌋ : ℝ) - 1 / 2) *
        ((if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) /
          x ^ (1 + (1 / 2 : ℝ)) * Real.log x)| ≤ 0.25225 := by
    intro isSin
    let g : ℝ → ℝ := fun x ↦
      (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) /
        x ^ (1 + (1 / 2 : ℝ)) * Real.log x
    let g' : ℝ → ℝ := fun x ↦
      (((if isSin then Real.cos (t * Real.log x) else -Real.sin (t * Real.log x)) * (t / x) *
          x ^ (1 + (1 / 2 : ℝ)) -
        (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) *
          ((1 + (1 / 2 : ℝ)) * x ^ (1 + (1 / 2 : ℝ) - 1))) / (x ^ (1 + (1 / 2 : ℝ))) ^ 2) *
        Real.log x +
      ((if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) /
        x ^ (1 + (1 / 2 : ℝ))) * (1 / x)
    have hg_deriv : ∀ x ∈ uIcc t (t ^ 2), HasDerivAt g (g' x) x := by
      intro x hx; rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u) (t / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx_pos.ne').const_mul t
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ)))
          ((1 + (1 / 2 : ℝ)) * x ^ (1 + (1 / 2 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have hlog : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx_pos.ne'
      cases isSin
      · exact (((Real.hasDerivAt_cos (t * Real.log x)).comp x harg).div hpow
          (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog
      · exact (((Real.hasDerivAt_sin (t * Real.log x)).comp x harg).div hpow
          (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog
    have hg'_int : IntervalIntegrable g' volume t (t ^ 2) := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
      have hp1 : ContinuousAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ))) x :=
        continuousAt_id.rpow_const (Or.inl hx_pos.ne')
      have hp2 : ContinuousAt (fun u : ℝ ↦ u ^ (1 + (1 / 2 : ℝ) - 1)) x :=
        continuousAt_id.rpow_const (Or.inl hx_pos.ne')
      have hinv : ContinuousAt (fun u : ℝ ↦ (1 : ℝ) / u) x :=
        continuousAt_const.div continuousAt_id hx_pos.ne'
      cases isSin
      · have hs : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u)) x :=
          Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hlog)
        have hc : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u)) x :=
          Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)
        exact ((((((hs.neg.mul (continuousAt_const.div continuousAt_id hx_pos.ne')).mul hp1).sub
          (hc.mul (hp2.const_mul (1 + (1 / 2 : ℝ))))).div
          (hp1.pow 2) (pow_ne_zero 2 (Real.rpow_pos_of_pos hx_pos _).ne')).mul hlog).add
            ((hc.div hp1 (Real.rpow_pos_of_pos hx_pos _).ne').mul hinv)).continuousWithinAt
              (s := uIcc t (t ^ 2))
      · have hs : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u)) x :=
          Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hlog)
        have hc : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u)) x :=
          Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)
        exact ((((((hc.mul (continuousAt_const.div continuousAt_id hx_pos.ne')).mul hp1).sub
          (hs.mul (hp2.const_mul (1 + (1 / 2 : ℝ))))).div
          (hp1.pow 2) (pow_ne_zero 2 (Real.rpow_pos_of_pos hx_pos _).ne')).mul hlog).add
            ((hs.div hp1 (Real.rpow_pos_of_pos hx_pos _).ne').mul hinv)).continuousWithinAt
              (s := uIcc t (t ^ 2))
    rw [sawtooth_fourier_integral_eq ht_le_t2 hg_deriv hg'_int]
    let majorant : ℕ → ℝ := fun v ↦
      (4 * Real.pi ^ 2 * Real.log t / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t))) *
        (6 / Real.pi ^ 2 * (1 / ((v : ℝ) + 1) ^ 2))
    have hmaj_sum : HasSum majorant
        (4 * Real.pi ^ 2 * Real.log t / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t))) := by
      have h1 : Summable (fun v : ℕ ↦ 1 / ((v : ℝ) + 1) ^ 2) := by
        simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr one_lt_two)
      have h2 := (h1.hasSum.mul_left (6 / Real.pi ^ 2)).mul_left
        (4 * Real.pi ^ 2 * Real.log t / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t)))
      convert h2 using 1
      rw [hzeta2]
      field_simp [Real.pi_ne_zero]
    have hterm_le : ∀ v : ℕ,
        ‖-(1 / (Real.pi * ((v : ℝ) + 1))) *
          ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x‖ ≤ majorant v := by
      intro v
      set m : ℝ := (v : ℝ) + 1
      have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
      have hm_pos : 0 < m := by linarith
      have hosc : |∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x| ≤
          8 * Real.pi * m * t * Real.log t /
            (t ^ (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2)) := by
        have hcongr : (∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x) =
            ∫ x in t..(t ^ 2),
              (if isSin then Real.sin (t * Real.log x) else Real.cos (t * Real.log x)) *
                Real.sin (2 * Real.pi * (v + 1 : ℕ) * x) / x ^ (1 + (1 / 2 : ℝ)) *
                Real.log x := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp [g, m]; push_cast; ring
        rw [hcongr]
        cases isSin
        · simpa [m] using lemma2_2d (v := v + 1) ht (by nlinarith) ht_pos ha_t (by omega)
            (by norm_num)
        · simpa [m] using lemma2_2c (v := v + 1) ht (by nlinarith) ht_pos ha_t (by omega)
            (by norm_num)
      have hden_ge : (4 * Real.pi ^ 2 - 1) * m ^ 2 ≤ 4 * Real.pi ^ 2 * m ^ 2 - 1 := by
        nlinarith [sq_nonneg m]
      have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / (Real.pi * m)) * |∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * m * x) * g x|
          ≤ (1 / (Real.pi * m)) * (8 * Real.pi * m * t * Real.log t /
              (t ^ (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2))) := by
            gcongr
        _ = 8 * Real.log t / (t * Real.sqrt t * (4 * Real.pi ^ 2 * m ^ 2 - 1)) := by
            rw [← Real.sqrt_eq_rpow]
            have hfac : 4 * Real.pi ^ 2 * m ^ 2 * t ^ 2 - t ^ 2 =
                t ^ 2 * (4 * Real.pi ^ 2 * m ^ 2 - 1) := by ring
            rw [hfac]
            field_simp [Real.pi_ne_zero, hm_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
        _ ≤ 8 * Real.log t / (t * Real.sqrt t * ((4 * Real.pi ^ 2 - 1) * m ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos))
                (mul_pos (by linarith) (sq_pos_of_pos hm_pos)))
              (mul_le_mul_of_nonneg_left hden_ge (by positivity))
        _ = majorant v := by
            dsimp [majorant, m]
            field_simp [Real.pi_ne_zero, hm_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']
            ring
    have habs_le : |∑' v : ℕ, -(1 / (Real.pi * ((v : ℝ) + 1))) *
        ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x| ≤
        ∑' v : ℕ, majorant v := by
      rw [← Real.norm_eq_abs]
      have hsum_norm : Summable (fun v : ℕ ↦ ‖-(1 / (Real.pi * ((v : ℝ) + 1))) *
          ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum.summable
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum hterm_le hmaj_sum.summable)
    rw [hmaj_sum.tsum_eq] at habs_le
    have hsqrt_ratio : Real.sqrt (1 / 4 + t ^ 2) / t ≤ 1.00229 := by
      have h1 : Real.sqrt (1 / 4 + t ^ 2) ≤ 1.00229 * t := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.00229 * t)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith
      exact (div_le_iff₀ ht_pos).mpr h1
    have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc ‖s‖ * |∑' v : ℕ, -(1 / (Real.pi * ((v : ℝ) + 1))) *
            ∫ x in t..(t ^ 2), Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x|
        ≤ Real.sqrt (1 / 4 + t ^ 2) *
            (4 * Real.pi ^ 2 * Real.log t / (3 * (4 * Real.pi ^ 2 - 1) * (t * Real.sqrt t))) := by
          rw [hs_norm]; exact mul_le_mul_of_nonneg_left habs_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt (1 / 4 + t ^ 2) / t) * (Real.log t / Real.sqrt t) *
            (4 * Real.pi ^ 2 / (3 * (4 * Real.pi ^ 2 - 1))) := by
          field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne',
            (show 3 * (4 * Real.pi ^ 2 - 1) ≠ 0 by linarith)]
      _ ≤ 1.00229 * 0.73576 * 0.342 :=
          mul_le_mul
            (mul_le_mul hsqrt_ratio hlog_div_sqrt (by positivity) (by norm_num))
            four_pi_sq_div_three_sub_one_le (div_nonneg (by positivity) (by linarith)) (by norm_num)
      _ ≤ 0.25225 := by norm_num
  let intCos : ℝ := ∫ x in t..(t ^ 2),
    (x - (⌊x⌋ : ℝ) - 1 / 2) * (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x)
  let intSin : ℝ := ∫ x in t..(t ^ 2),
    (x - (⌊x⌋ : ℝ) - 1 / 2) * (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x)
  have hsplit_int : tailI5 t = -s * ((intCos : ℂ) - Complex.I * (intSin : ℂ)) := by
    have hcongr : (∫ x in t..(t ^ 2),
        ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)) =
        ∫ x in t..(t ^ 2),
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ) -
        Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hcpow : (x : ℂ) ^ (-(s + 1)) =
          ((x ^ (-(1 + (1 / 2 : ℝ))) : ℝ) : ℂ) *
            ((Real.cos (t * Real.log x) : ℂ) - Complex.I * (Real.sin (t * Real.log x) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx_pos.ne'),
          ← Complex.ofReal_log hx_pos.le]
        have hexp_arg : (↑(Real.log x) : ℂ) * (-(s + 1)) =
            ((-(1 + (1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) +
              ((-(t * Real.log x) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s] <;> ring
        rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.rpow_def_of_pos hx_pos, Complex.ofReal_exp]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_mul]
        ring
      rw [hcpow, Real.rpow_neg hx_pos.le]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hi_cos : IntervalIntegrable (fun x : ℝ ↦
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ))
        volume t (t ^ 2) := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((Real.cos (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      rw [heq]
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hlog := Real.continuousAt_log hx_pos.ne'
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (((Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)).div
          (continuousAt_id.rpow_const (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog).continuousWithinAt
    have hi_sin : IntervalIntegrable (fun x : ℝ ↦
        Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ))
        volume t (t ^ 2) := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((Real.sin (t * Real.log x) / x ^ (1 + (1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      refine IntervalIntegrable.const_mul ?_ Complex.I
      rw [heq]
      refine integrableOn_sawtooth_mul_continuous ht_le_t2 fun x hx ↦ ?_
      rw [uIcc_of_le ht_le_t2] at hx
      have hx_pos : 0 < x := ht_pos.trans_le hx.1
      have hlog := Real.continuousAt_log hx_pos.ne'
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (((Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hlog)).div
          (continuousAt_id.rpow_const (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog).continuousWithinAt
    change (-s) * (∫ x in t..(t ^ 2),
        ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) * (Real.log x : ℂ)) =
      -s * ((intCos : ℂ) - Complex.I * (intSin : ℂ))
    rw [hcongr, intervalIntegral.integral_sub hi_cos hi_sin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hcos : ‖s‖ * |intCos| ≤ 0.25225 := by simpa [intCos] using hser_bound false
  have hsin : ‖s‖ * |intSin| ≤ 0.25225 := by simpa [intSin] using hser_bound true
  have hc2 : (‖s‖ * |intCos|) ^ 2 ≤ 0.25225 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcos 2
  have hs2 : (‖s‖ * |intSin|) ^ 2 ≤ 0.25225 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [hsplit_int, norm_mul, norm_neg, norm_ofReal_sub_I_mul_ofReal,
    ← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_mul (sq_nonneg ‖s‖), Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h1 : ‖s‖ ^ 2 * (intCos ^ 2 + intSin ^ 2) =
      (‖s‖ * |intCos|) ^ 2 + (‖s‖ * |intSin|) ^ 2 := by
    calc ‖s‖ ^ 2 * (intCos ^ 2 + intSin ^ 2)
        = ‖s‖ ^ 2 * intCos ^ 2 + ‖s‖ ^ 2 * intSin ^ 2 := by ring
      _ = ‖s‖ ^ 2 * |intCos| ^ 2 + ‖s‖ ^ 2 * |intSin| ^ 2 := by rw [sq_abs, sq_abs]
      _ = (‖s‖ * |intCos|) ^ 2 + (‖s‖ * |intSin|) ^ 2 := by ring
  rw [h1]
  linarith [show (0.25225 : ℝ) ^ 2 + 0.25225 ^ 2 ≤ 0.3568 ^ 2 by norm_num]

/-- **Lemma 2.4** (`\label{lemma2.4}`, Eq. `\label{7}`, lines 224–325): for `s = 1/2 + i t` with
`t ≥ exp 2`,
`‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t^2⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤ 2 * Real.log t + 1.944`. -/
theorem lemma2_4 {t : ℝ} (ht : Real.exp 2 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t ^ 2⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      2 * Real.log t + 1.944 := by
  intro s
  rw [sum_Ioc_log_cpow_eq_I1_add_I5 ht]
  have h1 := norm_tailI1_le ht
  have h23 := norm_tailI2_add_tailI3_le ht
  have h4 := norm_tailI4_le ht
  have h5 := norm_tailI5_le ht
  have htri : ‖tailI1 t + tailI2 t + tailI3 t + tailI4 t + tailI5 t‖ ≤
      ‖tailI1 t‖ + ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ := by
    calc ‖tailI1 t + tailI2 t + tailI3 t + tailI4 t + tailI5 t‖
        ≤ ‖tailI1 t + tailI2 t + tailI3 t + tailI4 t‖ + ‖tailI5 t‖ := norm_add_le _ _
      _ ≤ ‖tailI1 t + tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖tailI1 t + (tailI2 t + tailI3 t)‖ + ‖tailI4 t‖ + ‖tailI5 t‖ := by ring_nf
      _ ≤ ‖tailI1 t‖ + ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  linarith

end Papers.arxiv_2510_02041
