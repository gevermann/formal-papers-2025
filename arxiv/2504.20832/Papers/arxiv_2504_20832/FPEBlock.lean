module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.ExactQFT1D
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Single-Block Fourier Phase Estimation and Analytic Tail Bounds

This module proves the single-block nearest-neighbor 1D Fourier phase estimation construction
and phase-estimation tail bounds used to assemble the 2-round approximate FPE circuit in
`Papers.arxiv_2504_20832.FPE` (`arXiv:2504.20832`, Section 2.3, `lem_FPE`).

## Main definitions

* `Papers.arxiv_2504_20832.fpeBlockCircuit`: single nearest-neighbor 1D FPE block on
  `B_s, ..., B_{s+L-1}` writing `r ≤ L` estimated bits into adjacent `A_{n-1-s}, ..., A_{n-s-r}`
  in depth `≤ 24 * L + 1`.
* `Papers.arxiv_2504_20832.xorRange`: XOR of bits `ℓ ∈ [n - s - r, n - s)` with `j`.
* `Papers.arxiv_2504_20832.GoodGuard`: guard-buffer condition ensuring modular distance `≥ T`.

## Main results

* `Papers.arxiv_2504_20832.depth_fpeBlockCircuit_le`: `fpeBlockCircuit` has depth `≤ 24 * L + 1`.
* `Papers.arxiv_2504_20832.support_fpeBlockCircuit_bounds`: physical wire support lies in
  `[2 * s, 2 * (s + L))`.
* `Papers.arxiv_2504_20832.fpeBlockCircuit_exact`: exactness of the rightmost block (`s + L = n`).
* `Papers.arxiv_2504_20832.norm_fpeBlockCircuit_guarded_le`: L2 error `≤ 2 / √T` for guarded
  blocks satisfying `GoodGuard`.
-/

namespace Papers.arxiv_2504_20832

open scoped ComplexOrder Matrix
open Matrix Cslib.Quantum

public section

/-! ### Elementary Cyclic-Distance and Phase-Estimation Tail Bounds -/

/-- Cyclic modular distance between `a` and `b` modulo `M`. -/
private def circDist (M a b : ℕ) : ℕ :=
  min ((a + M - b) % M) ((b + M - a) % M)

private theorem circDist_le_half {M a b : ℕ} (ha : a < M) (hb : b < M) :
    2 * circDist M a b ≤ M := by
  unfold circDist
  by_cases h : a ≥ b
  · have h1 : (a + M - b) % M = a - b := by
      have : a + M - b = (a - b) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b + M - a) % M = if a = b then 0 else M - (a - b) := by
      split_ifs with heq
      · subst heq; simp
      · have heq' : b + M - a = M - (a - b) := by omega
        rw [heq', Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    split_ifs <;> omega
  · have h1 : (b + M - a) % M = b - a := by
      have : b + M - a = (b - a) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a + M - b) % M = M - (b - a) := by
      have heq' : a + M - b = M - (b - a) := by omega
      rw [heq', Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private theorem circDist_le_abs_sub_mul {M q Y : ℕ} (hq : q < M) (hY : Y < M) (m : ℤ) :
    (circDist M Y q : ℤ) ≤ |(q : ℤ) - (Y : ℤ) - m * (M : ℤ)| := by
  have h1 : (circDist M Y q : ℕ) ≤ (Y + M - q) % M := Nat.min_le_left _ _
  have h2 : (circDist M Y q : ℕ) ≤ (q + M - Y) % M := Nat.min_le_right _ _
  have hhalf : 2 * circDist M Y q ≤ M := circDist_le_half hY hq
  have hmod1 : (q + M - Y) % M = if Y ≤ q then q - Y else M + q - Y := by
    split_ifs with h
    · have : q + M - Y = (q - Y) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : q + M - Y = M + q - Y := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (Y + M - q) % M = if q ≤ Y then Y - q else M + Y - q := by
    split_ifs with h
    · have : Y + M - q = (Y - q) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : Y + M - q = M + Y - q := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [hmod2] at h1
  rw [hmod1] at h2
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm1 : m ≤ -1 := by omega
    have hge : (q : ℤ) - (Y : ℤ) - m * (M : ℤ) ≥ (q : ℤ) - (Y : ℤ) + (M : ℤ) := by nlinarith
    rw [abs_of_nonneg (by omega)]
    split_ifs at h2 <;> omega
  · simp only [zero_mul, sub_zero]
    by_cases hYq : Y ≤ q
    · rw [abs_of_nonneg (by omega)]
      rw [ite_eq_left hYq] at h2; omega
    · rw [abs_of_neg (by omega)]
      rw [ite_eq_left (by omega)] at h1; omega
  · have hm1 : 1 ≤ m := by omega
    have hle : (q : ℤ) - (Y : ℤ) - m * (M : ℤ) ≤ (q : ℤ) - (Y : ℤ) - (M : ℤ) := by nlinarith
    rw [abs_of_neg (by omega)]
    split_ifs at h1 <;> omega

private theorem circDist_ge_of_guard {L g T q Y : ℕ} (hg : g ≤ L) (hq : q < 2 ^ L)
    (hY : Y < 2 ^ L) (hlo : T ≤ q % 2 ^ g) (hhi : q % 2 ^ g + T < 2 ^ g)
    (hne : Y / 2 ^ g ≠ q / 2 ^ g) :
    T + 1 ≤ circDist (2 ^ L) Y q := by
  have hpow : 2 ^ L = 2 ^ (L - g) * 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  have h2g : 0 < 2 ^ g := by positivity
  have hq_div : q = (q / 2 ^ g) * 2 ^ g + q % 2 ^ g := by
    have := Nat.div_add_mod q (2 ^ g); linarith
  have hY_div : Y = (Y / 2 ^ g) * 2 ^ g + Y % 2 ^ g := by
    have := Nat.div_add_mod Y (2 ^ g); linarith
  have hq_hi_lt : q / 2 ^ g < 2 ^ (L - g) := by
    rw [Nat.div_lt_iff_lt_mul h2g, ← hpow]; exact hq
  have hY_mod_lt : Y % 2 ^ g < 2 ^ g := Nat.mod_lt Y h2g
  have hq_mod_lt : q % 2 ^ g < 2 ^ g := Nat.mod_lt q h2g
  have hq_ge : T ≤ q := by omega
  have hq_hi_bd : q + T < 2 ^ L := by
    have : (q / 2 ^ g + 1) * 2 ^ g ≤ 2 ^ (L - g) * 2 ^ g :=
      Nat.mul_le_mul_right _ hq_hi_lt
    rw [add_mul, one_mul] at this
    omega
  unfold circDist
  rw [le_min_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (Y / 2 ^ g) * 2 ^ g + 2 ^ g ≤ (q / 2 ^ g) * 2 ^ g := by
      have := Nat.mul_le_mul_right (2 ^ g) hlt
      rwa [Nat.succ_mul] at this
    have hYlt : Y < q := by omega
    have hdiff : T + 1 ≤ q - Y := by omega
    have h1 : (Y + 2 ^ L - q) % 2 ^ L = 2 ^ L - (q - Y) := by
      have heq : Y + 2 ^ L - q = 2 ^ L - (q - Y) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    have h2 : (q + 2 ^ L - Y) % 2 ^ L = q - Y := by
      have : q + 2 ^ L - Y = (q - Y) + 2 ^ L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; constructor <;> omega
  · have hstep : (q / 2 ^ g) * 2 ^ g + 2 ^ g ≤ (Y / 2 ^ g) * 2 ^ g := by
      have := Nat.mul_le_mul_right (2 ^ g) hgt
      rwa [Nat.succ_mul] at this
    have hqlt : q < Y := by omega
    have hdiff : T + 1 ≤ Y - q := by omega
    have h1 : (Y + 2 ^ L - q) % 2 ^ L = Y - q := by
      have : Y + 2 ^ L - q = (Y - q) + 2 ^ L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (q + 2 ^ L - Y) % 2 ^ L = 2 ^ L - (Y - q) := by
      have heq : q + 2 ^ L - Y = 2 ^ L - (Y - q) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; constructor <;> omega

private theorem card_circDist_eq_le_two (M q d : ℕ) (hq : q < M) :
    ((Finset.range M).filter fun Y => circDist M Y q = d).card ≤ 2 := by
  have hsub : ((Finset.range M).filter fun Y => circDist M Y q = d) ⊆
      ({(q + d) % M, (q + M - d % M) % M} : Finset ℕ) := by
    intro Y hY
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton] at hY ⊢
    obtain ⟨hYM, hd⟩ := hY
    unfold circDist at hd
    have hMpos : 0 < M := by omega
    have hcase : (Y + M - q) % M = d ∨ (q + M - Y) % M = d := by
      rcases min_cases ((Y + M - q) % M) ((q + M - Y) % M) with ⟨heq, _⟩ | ⟨heq, _⟩
      · left; omega
      · right; omega
    rcases hcase with h1 | h2
    · left
      have hadd : (q + (Y + M - q)) % M = Y := by
        have : q + (Y + M - q) = Y + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hYM]
      rw [← hadd, Nat.add_mod, h1, Nat.mod_eq_of_lt hq]
    · right
      have hdlt : d < M := by rw [← h2]; exact Nat.mod_lt _ hMpos
      rw [Nat.mod_eq_of_lt hdlt]
      by_cases hYq : Y ≤ q
      · have h2' : (q + M - Y) % M = q - Y := by
          have : q + M - Y = (q - Y) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2'] at h2
        have : q + M - d = Y + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hYM]
      · have h2' : (q + M - Y) % M = q + M - Y := Nat.mod_eq_of_lt (by omega)
        rw [h2'] at h2
        have : q + M - d = Y := by omega
        rw [this, Nat.mod_eq_of_lt hYM]
  calc ((Finset.range M).filter fun Y => circDist M Y q = d).card
      ≤ ({(q + d) % M, (q + M - d % M) % M} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private theorem norm_one_sub_exp_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 2 * |Real.sin θ| := by
  have h1 : (1 : ℂ) - Complex.exp (2 * Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) * (-2 * Complex.I * Complex.sin (θ : ℂ)) := by
    rw [Complex.sin]
    have hdiv : -2 * Complex.I *
        ((Complex.exp (-(↑θ) * Complex.I) - Complex.exp (↑θ * Complex.I)) * Complex.I / 2) =
        Complex.exp (-(Complex.I * (θ : ℂ))) - Complex.exp (Complex.I * (θ : ℂ)) := by
      have hmul : -(↑θ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
      have hmul2 : ↑θ * Complex.I = Complex.I * (θ : ℂ) := by ring
      rw [hmul, hmul2]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        (Complex.exp (-(Complex.I * ↑θ)) - Complex.exp (Complex.I * ↑θ)) * (-hI2)
    rw [hdiv, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * (θ : ℂ) + -(Complex.I * (θ : ℂ)) = 0 := by ring
    have hb : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 2 * Complex.I * (θ : ℂ) := by ring
    rw [ha, hb, Complex.exp_zero]
  rw [h1, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sin, norm_mul, norm_mul]
  simp only [norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private theorem norm_geom_sum_exp_le {N q Y : ℕ} (hq : q < N) (hY : Y < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hd : 2 ≤ circDist N Y q) :
    ‖((1 : ℂ) / (N : ℕ)) *
        ∑ K ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (((q : ℝ) + δ - Y : ℝ) : ℂ) /
            (N : ℕ))‖ ≤
      1 / (2 * ((circDist N Y q : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  let α : ℝ := ((q : ℝ) + δ - Y) / N
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  have hsum_eq : ∑ K ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (((q : ℝ) + δ - Y : ℝ) : ℂ) /
          (N : ℕ)) = ∑ K ∈ Finset.range N, z ^ K := by
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [α, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [hsum_eq]
  let m : ℤ := round α
  let w : ℝ := α - (m : ℝ)
  have hw_half : |w| ≤ 1 / 2 := abs_sub_round α
  have hw_lb : ((circDist N Y q : ℝ) - 1) / N ≤ |w| := by
    have hmul : (N : ℝ) * |w| = |(q : ℝ) + δ - Y - (m : ℝ) * N| := by
      have hNeq : (N : ℝ) * w = (q : ℝ) + δ - Y - (m : ℝ) * N := by
        simp only [w, α]; field_simp [ne_of_gt hNpos]
      conv_lhs => rw [← abs_of_pos hNpos, ← abs_mul, hNeq]
    have hint : (circDist N Y q : ℝ) ≤ |(q : ℝ) - Y - (m : ℝ) * N| := by
      have := circDist_le_abs_sub_mul hq hY m
      exact_mod_cast this
    have htri : |(q : ℝ) - Y - (m : ℝ) * N| - |δ| ≤ |(q : ℝ) + δ - Y - (m : ℝ) * N| := by
      have h3 := abs_sub_abs_le_abs_sub ((q : ℝ) - Y - (m : ℝ) * N) (-δ)
      have h4 : (q : ℝ) - Y - (m : ℝ) * N - -δ = (q : ℝ) + δ - Y - (m : ℝ) * N := by ring
      rw [h4, abs_neg] at h3
      linarith
    have hδabs : |δ| ≤ 1 := by rw [abs_of_nonneg hδ0]; linarith
    have hNw : (circDist N Y q : ℝ) - 1 ≤ (N : ℝ) * |w| := by linarith
    rw [div_le_iff₀ hNpos]; linarith
  have hsin_eq : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * |w|) := by
    have hα : Real.pi * α = Real.pi * w + (m : ℝ) * Real.pi := by simp only [w]; ring
    rw [hα, Real.sin_add_int_mul_pi, abs_mul]
    have hpm : |((-1 : ℝ) ^ m)| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, _root_.one_zpow]
    rw [hpm, one_mul]
    rcases le_or_gt 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at hw_half ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]))
    · rw [abs_of_neg hw0] at hw_half ⊢
      rw [mul_neg, Real.sin_neg]
      have hnonneg : 0 ≤ Real.sin (Real.pi * (-w)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hnonneg
      exact abs_of_nonpos (by linarith)
  have hsin_lb : 2 * ((circDist N Y q : ℝ) - 1) / N ≤ |Real.sin (Real.pi * α)| := by
    rw [hsin_eq]
    have hjor := Real.mul_le_sin (x := Real.pi * |w|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * |w|) = 2 * |w| := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hsimp] at hjor
    have : 2 * (((circDist N Y q : ℝ) - 1) / N) ≤ 2 * |w| := by linarith
    rw [← mul_div_assoc] at this; linarith
  have hd_pos : (0 : ℝ) < (circDist N Y q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ circDist N Y q := by exact_mod_cast hd
    linarith
  have hdenom_eq : ‖z - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
    rw [norm_sub_rev]
    have harg : (2 * Real.pi * Complex.I * (α : ℂ)) =
        2 * Complex.I * ((Real.pi * α : ℝ) : ℂ) := by push_cast; ring
    simp only [z, harg]
    exact norm_one_sub_exp_two_mul_I (Real.pi * α)
  have hdenom_pos : 0 < ‖z - 1‖ := by
    rw [hdenom_eq]
    have : 0 < 2 * ((circDist N Y q : ℝ) - 1) / N := by positivity
    linarith
  have hgeom := geom_sum_mul z N
  have hnorm_sum : ‖∑ K ∈ Finset.range N, z ^ K‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    have hz1 : ‖z ^ N‖ = 1 := by
      rw [norm_pow]
      have hz_norm : ‖z‖ = 1 := by
        have harg : 2 * Real.pi * Complex.I * (α : ℂ) =
            ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
        simp only [z, harg, Complex.norm_exp_ofReal_mul_I]
      rw [hz_norm, one_pow]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz1, norm_one]; norm_num
  have hsum_le : ‖∑ K ∈ Finset.range N, z ^ K‖ ≤ 2 / ‖z - 1‖ :=
    (le_div_iff₀ hdenom_pos).mpr hnorm_sum
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (N : ℝ)) * ‖∑ K ∈ Finset.range N, z ^ K‖
      ≤ (1 / (N : ℝ)) * (2 / ‖z - 1‖) := by gcongr
    _ = 1 / ((N : ℝ) * |Real.sin (Real.pi * α)|) := by
        rw [hdenom_eq]; field_simp [ne_of_gt hNpos]
    _ ≤ 1 / (2 * ((circDist N Y q : ℝ) - 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have := mul_le_mul_of_nonneg_left hsin_lb (le_of_lt hNpos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hNpos)] at this

private theorem sum_inv_sq_le {T : ℕ} (hT : 2 ≤ T) (U : ℕ) :
    ∑ r ∈ Finset.Ico T U, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / ((T : ℝ) - 1) := by
  have hTpos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  by_cases hTU : U ≤ T
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hle : ∀ n : ℕ, ∑ r ∈ Finset.Ico T (T + n), (1 : ℝ) / ((r : ℝ) ^ 2) ≤
        1 / ((T : ℝ) - 1) - 1 / ((T + n - 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
        have : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [this, sub_self]
      | succ k ih =>
        rw [show T + (k + 1) = (T + k) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega)]
        have hstep : (1 : ℝ) / (((T + k : ℕ) : ℝ) ^ 2) ≤
            1 / (((T + k - 1 : ℕ) : ℝ)) - 1 / (((T + k : ℕ) : ℝ)) := by
          have ha : (0 : ℝ) < ((T + k - 1 : ℕ) : ℝ) := by
            have : 0 < T + k - 1 := by omega
            exact_mod_cast this
          have hb : (0 : ℝ) < ((T + k : ℕ) : ℝ) := by
            have : 0 < T + k := by omega
            exact_mod_cast this
          have hsub : ((T + k : ℕ) : ℝ) - ((T + k - 1 : ℕ) : ℝ) = 1 := by
            have : T + k = (T + k - 1) + 1 := by omega
            have hcast : ((T + k : ℕ) : ℝ) = ((T + k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
          have hnum : 1 * ((T + k : ℕ) : ℝ) - ((T + k - 1 : ℕ) : ℝ) * 1 = 1 := by linarith
          rw [hnum]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        have heq : T + k + 1 - 1 = T + k := by omega
        rw [heq]
        linarith
    have h1 := hle (U - T)
    rw [Nat.add_sub_cancel' (by omega)] at h1
    have hnn : (0 : ℝ) ≤ 1 / ((U - 1 : ℕ) : ℝ) := by positivity
    linarith

private theorem fpe_tail_sum_le {L g T q : ℕ} (hg : g ≤ L) (hT : 2 ≤ T)
    (hq : q < 2 ^ L) (hlo : T ≤ q % 2 ^ g) (hhi : q % 2 ^ g + T < 2 ^ g)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ Y ∈ (Finset.range (2 ^ L)).filter (fun Y => Y / 2 ^ g ≠ q / 2 ^ g),
        ‖((1 : ℂ) / (2 ^ L : ℕ)) *
          ∑ K ∈ Finset.range (2 ^ L),
            Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (((q : ℝ) + δ - Y : ℝ) : ℂ) /
              (2 ^ L : ℕ))‖ ^ 2 ≤
      1 / (T : ℝ) := by
  let Sbad := (Finset.range (2 ^ L)).filter (fun Y => Y / 2 ^ g ≠ q / 2 ^ g)
  let f : ℕ → ℝ := fun Y =>
    ‖((1 : ℂ) / (2 ^ L : ℕ)) *
      ∑ K ∈ Finset.range (2 ^ L),
        Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (((q : ℝ) + δ - Y : ℝ) : ℂ) /
          (2 ^ L : ℕ))‖ ^ 2
  change ∑ Y ∈ Sbad, f Y ≤ 1 / (T : ℝ)
  have hmaps : ∀ Y ∈ Sbad, circDist (2 ^ L) Y q ∈ Finset.Ico (T + 1) (2 ^ L + 1) := by
    intro Y hY
    simp only [Sbad, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hY ⊢
    refine ⟨circDist_ge_of_guard hg hq hY.1 hlo hhi hY.2, ?_⟩
    have := circDist_le_half hY.1 hq
    omega
  calc ∑ Y ∈ Sbad, f Y
      = ∑ d ∈ Finset.Ico (T + 1) (2 ^ L + 1),
          ∑ Y ∈ Sbad.filter (fun Y => circDist (2 ^ L) Y q = d), f Y :=
        (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    _ ≤ ∑ d ∈ Finset.Ico (T + 1) (2 ^ L + 1),
          (2 : ℝ) * (1 / (4 * ((d : ℝ) - 1) ^ 2)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Ico] at hd
        have hdne : (d : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
          linarith
        have hterm : ∀ Y ∈ Sbad.filter (fun Y => circDist (2 ^ L) Y q = d),
            f Y ≤ 1 / (4 * ((d : ℝ) - 1) ^ 2) := by
          intro Y hY
          simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hY
          have hbd := norm_geom_sum_exp_le hq hY.1.1 hδ0 hδ1 (by omega)
          rw [hY.2] at hbd
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
          calc f Y ≤ (1 / (2 * ((d : ℝ) - 1))) ^ 2 := hsq
            _ = 1 / (4 * ((d : ℝ) - 1) ^ 2) := by field_simp [hdne]; ring
        calc ∑ Y ∈ Sbad.filter (fun Y => circDist (2 ^ L) Y q = d), f Y
            ≤ ∑ _Y ∈ Sbad.filter (fun Y => circDist (2 ^ L) Y q = d),
                (1 / (4 * ((d : ℝ) - 1) ^ 2)) := Finset.sum_le_sum hterm
          _ = ((Sbad.filter (fun Y => circDist (2 ^ L) Y q = d)).card : ℝ) *
                (1 / (4 * ((d : ℝ) - 1) ^ 2)) := by simp
          _ ≤ (2 : ℝ) * (1 / (4 * ((d : ℝ) - 1) ^ 2)) := by
              have hcard : (Sbad.filter (fun Y => circDist (2 ^ L) Y q = d)).card ≤ 2 := by
                refine le_trans (Finset.card_le_card ?_) (card_circDist_eq_le_two (2 ^ L) q d hq)
                intro Y hY
                simp only [Sbad, Finset.mem_filter] at hY ⊢
                exact ⟨hY.1.1, hY.2⟩
              have hcard' : ((Sbad.filter (fun Y => circDist (2 ^ L) Y q = d)).card : ℝ) ≤ 2 := by
                exact_mod_cast hcard
              gcongr
    _ = (1 / 2 : ℝ) * ∑ r ∈ Finset.Ico T (2 ^ L), (1 : ℝ) / ((r : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_Ico] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Ico] at hd₁ hd₂; omega
        · intro r hr; simp only [Finset.mem_Ico] at hr
          exact ⟨r + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro d hd
          simp only [Finset.mem_Ico] at hd
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hdne : (d : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
            linarith
          rw [hcast]; field_simp [hdne]; ring
    _ ≤ (1 / 2 : ℝ) * (1 / ((T : ℝ) - 1)) := by
        gcongr
        exact sum_inv_sq_le hT (2 ^ L)
    _ ≤ 1 / (T : ℝ) := by
        have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
        have hTpos : (0 : ℝ) < T := by linarith
        have hTm1 : (0 : ℝ) < (T : ℝ) - 1 := by linarith
        rw [one_div_mul_one_div, one_div_le_one_div (by positivity) hTpos]
        linarith

/-! ### Single FPE Block Circuit and Action on `|a⟩_A |φ(j)⟩_B` -/

/-- Recursive builder for the depth-1 parallel CNOT layer copying `B_{s+u}` into `A_{n-1-s-u}`
for `u < r`, together with its support bound `[2 * s, 2 * (s + r))`. -/
private noncomputable def cnotBlockLayerAux (n s : ℕ) :
    (r : ℕ) → (s + r ≤ n) →
    { L : LineLayer (2 * n) // ∀ q ∈ L.support, 2 * s ≤ q.val ∧ q.val < 2 * (s + r) }
  | 0, _ => ⟨LineLayer.empty (2 * n), fun q hq => by simp [LineLayer.support_empty] at hq⟩
  | r + 1, hsr =>
      let prev := cnotBlockLayerAux n s r (by omega)
      let g : LineGate (2 * n) :=
        LineGate.adj ⟨2 * (s + r), by omega⟩ (by dsimp only; omega) cnotRevGate
      have hdisj : Disjoint (LineLayer.singleton g).support prev.1.support := by
        rw [LineLayer.support_singleton, Finset.disjoint_left]
        intro q hq1 hq2
        have h2 := prev.2 q hq2
        simp only [g, LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hq1
        rcases hq1 with rfl | rfl <;> dsimp only at h2 <;> omega
      ⟨(LineLayer.singleton g).merge prev.1 hdisj, fun q hq => by
        rw [LineLayer.support_merge, Finset.mem_union, LineLayer.support_singleton] at hq
        rcases hq with h1 | h2
        · simp only [g, LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> dsimp only <;> omega
        · have := prev.2 q h2; omega⟩

/-- Depth-1 parallel CNOT layer copying bits `B_{s+u}` into adjacent `A_{n-1-s-u}` for `u < r`. -/
private noncomputable def cnotBlockLayer (n s r : ℕ) (hsr : s + r ≤ n) : LineLayer (2 * n) :=
  (cnotBlockLayerAux n s r hsr).1

private theorem cnotBlockLayer_support_bounds (n s r : ℕ) (hsr : s + r ≤ n)
    (q : Fin (2 * n)) (hq : q ∈ (cnotBlockLayer n s r hsr).support) :
    2 * s ≤ q.val ∧ q.val < 2 * (s + r) :=
  (cnotBlockLayerAux n s r hsr).2 q hq

private def cnotBlockPermFn (n s r : ℕ) (x : Fin (2 * n) → Bool) (q : Fin (2 * n)) : Bool :=
  if h : q.val % 2 = 0 ∧ 2 * s ≤ q.val ∧ q.val < 2 * (s + r) then
    x q ^^ x ⟨q.val + 1, by have := q.isLt; omega⟩
  else x q

private def cnotBlockPerm (n s r : ℕ) : Equiv.Perm (Fin (2 * n) → Bool) :=
  Function.Involutive.toPerm (cnotBlockPermFn n s r) fun x => by
    funext q
    unfold cnotBlockPermFn
    by_cases h : q.val % 2 = 0 ∧ 2 * s ≤ q.val ∧ q.val < 2 * (s + r)
    · rw [dite_eq_left h, dite_eq_left h]
      have hodd : ¬((⟨q.val + 1, by have := q.isLt; omega⟩ : Fin (2 * n)).val % 2 = 0 ∧
          2 * s ≤ (⟨q.val + 1, by have := q.isLt; omega⟩ : Fin (2 * n)).val ∧
          (⟨q.val + 1, by have := q.isLt; omega⟩ : Fin (2 * n)).val < 2 * (s + r)) := by
        dsimp only; omega
      rw [dite_eq_right hodd]
      cases x q <;> cases x ⟨q.val + 1, by have := q.isLt; omega⟩ <;> rfl
    · rw [dite_eq_right h, dite_eq_right h]

private theorem placed_cnotRev_matrix {W : ℕ} (p : Fin W) (hp : p.val + 1 < W) :
    (LineGate.adj p hp cnotRevGate).toPlacedGate.matrix =
      permUnitary
        (Function.Involutive.toPerm
          (fun x : Fin W → Bool => Function.update x p (x p ^^ x ⟨p.val + 1, hp⟩))
          fun x => by
            funext q
            by_cases hq : q = p
            · subst hq
              have hne : (⟨q.val + 1, hp⟩ : Fin W) ≠ q := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp only [Function.update_self, Function.update_of_ne hne]
              cases x q <;> cases x ⟨q.val + 1, hp⟩ <;> rfl
            · simp [Function.update_of_ne hq]) := by
  apply Subtype.ext
  ext y x
  change (place (LineGate.adjEmb p hp) cnotRevGate : Matrix _ _ ℂ) y x = _
  rw [place_apply, cnotRevGate_apply, permUnitary_apply]
  simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
  change _ = if y = Function.update x p (x p ^^ x ⟨p.val + 1, hp⟩) then 1 else 0
  have hiff : ((∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb p hp i = j) → y j = x j) ∧
        (y p = (x p ^^ x ⟨p.val + 1, hp⟩) ∧ y ⟨p.val + 1, hp⟩ = x ⟨p.val + 1, hp⟩)) ↔
      y = Function.update x p (x p ^^ x ⟨p.val + 1, hp⟩) := by
    constructor
    · rintro ⟨hoff, h0, h1⟩; funext j
      by_cases hjp : j = p
      · subst hjp; simp [h0]
      · simp only [Function.update_of_ne hjp]
        by_cases hj1 : j = ⟨p.val + 1, hp⟩
        · subst hj1; exact h1
        · apply hoff j; rintro ⟨i, hi⟩; fin_cases i
          · exact hjp (by simpa [LineGate.adjEmb_zero] using hi.symm)
          · exact hj1 (by simpa [LineGate.adjEmb_one] using hi.symm)
    · intro hy
      have hne1 : (⟨p.val + 1, hp⟩ : Fin W) ≠ p := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      refine ⟨fun j hj => ?_, by rw [hy, Function.update_self],
        by rw [hy, Function.update_of_ne hne1]⟩
      rw [hy, Function.update_of_ne (fun h => hj ⟨0, by rw [LineGate.adjEmb_zero, h]⟩)]
  by_cases h : y = Function.update x p (x p ^^ x ⟨p.val + 1, hp⟩)
  · obtain ⟨h1, h2⟩ := hiff.mpr h; rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb p hp i = j) → y j = x j
    · rw [ite_eq_left h1]; exact ite_eq_right fun h2 => h (hiff.mp ⟨h1, h2⟩)
    · rw [ite_eq_right h1]

private theorem permUnitary_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) : permUnitary σ * permUnitary τ = permUnitary (τ.trans σ) := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply, Finset.sum_eq_single (τ x)]
  · rw [permUnitary_apply, permUnitary_apply, ite_eq_left rfl, mul_one]; rfl
  · intro z _ hz; rw [permUnitary_apply, permUnitary_apply, ite_eq_right hz, mul_zero]
  · simp

private theorem cnotBlockLayer_matrix (n s : ℕ) :
    ∀ (r : ℕ) (hsr : s + r ≤ n),
      (cnotBlockLayer n s r hsr).matrix = permUnitary (cnotBlockPerm n s r)
  | 0, _ => by
      apply Subtype.ext; ext y x
      change (LineLayer.empty (2 * n)).matrix.val y x = _
      rw [LineLayer.matrix_empty, Submonoid.coe_one, Matrix.one_apply, permUnitary_apply]
      have hid : cnotBlockPerm n s 0 x = x := by
        funext q; change cnotBlockPermFn n s 0 x q = x q
        unfold cnotBlockPermFn; rw [dite_eq_right (by omega)]
      rw [hid]
  | r + 1, hsr => by
      have hstep : (cnotBlockLayer n s (r + 1) hsr).matrix =
          (cnotBlockLayer n s r (by omega)).matrix *
            (LineGate.adj (W := 2 * n) ⟨2 * (s + r), by omega⟩ (by dsimp only; omega)
              cnotRevGate).toPlacedGate.matrix := by
        simp only [cnotBlockLayer, cnotBlockLayerAux, LineLayer.matrix_merge,
          LineLayer.matrix_singleton]
      rw [hstep, cnotBlockLayer_matrix n s r (by omega), placed_cnotRev_matrix, permUnitary_comp_eq]
      congr 1
      ext x q
      simp only [Equiv.trans_apply]
      change cnotBlockPermFn n s r
        (Function.update x ⟨2 * (s + r), by omega⟩
          (x ⟨2 * (s + r), by omega⟩ ^^ x ⟨2 * (s + r) + 1, by omega⟩)) q =
        cnotBlockPermFn n s (r + 1) x q
      unfold cnotBlockPermFn
      by_cases hq : q = ⟨2 * (s + r), by omega⟩
      · subst hq
        rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
          Function.update_self]
      · have hqval : q.val ≠ 2 * (s + r) := fun h => hq (Fin.ext h)
        by_cases hcond : q.val % 2 = 0 ∧ 2 * s ≤ q.val ∧ q.val < 2 * (s + r)
        · have hcond' : q.val % 2 = 0 ∧ 2 * s ≤ q.val ∧ q.val < 2 * (s + (r + 1)) := by omega
          have hne1 : (⟨q.val + 1, by have := q.isLt; omega⟩ : Fin (2 * n)) ≠
              ⟨2 * (s + r), by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [dite_eq_left hcond, dite_eq_left hcond', Function.update_of_ne hq,
            Function.update_of_ne hne1]
        · have hcond' : ¬(q.val % 2 = 0 ∧ 2 * s ≤ q.val ∧ q.val < 2 * (s + (r + 1))) := by omega
          rw [dite_eq_right hcond, dite_eq_right hcond', Function.update_of_ne hq]

/-- Single FPE block circuit on `B_s, ..., B_{s+L-1}` writing `r ≤ L` estimated bits into
adjacent `A_{n-1-s}, ..., A_{n-s-r}` and uncomputing `B`. Depth `≤ 24 * L + 1`. -/
noncomputable def fpeBlockCircuit (n s L r : ℕ) (hrL : r ≤ L) (hsL : s + L ≤ n) :
    LineCircuit (2 * n) :=
  let hW : ∀ i : Fin L, (2 * s + 1) + 2 * i.val < 2 * n := fun i => by have := i.isLt; omega
  (exactQftReversedDaggerLineCircuit L).liftStride2 (2 * s + 1) hW ++
    [cnotBlockLayer n s r (by omega)] ++
    (exactQftReversedDaggerLineCircuit L).adjoint.liftStride2 (2 * s + 1) hW

theorem depth_fpeBlockCircuit_le (n s L r : ℕ) (hrL : r ≤ L) (hsL : s + L ≤ n) :
    (fpeBlockCircuit n s L r hrL hsL).depth ≤ 24 * L + 1 := by
  simp only [fpeBlockCircuit, LineCircuit.depth_append, LineCircuit.depth_cons,
    LineCircuit.depth_nil]
  have h1 := LineCircuit.depth_liftStride2_le (W := 2 * n) (2 * s + 1)
    (fun i : Fin L => by have := i.isLt; omega) (exactQftReversedDaggerLineCircuit L)
  have h2 := LineCircuit.depth_liftStride2_le (W := 2 * n) (2 * s + 1)
    (fun i : Fin L => by have := i.isLt; omega) (exactQftReversedDaggerLineCircuit L).adjoint
  have h3 := depth_exactQftReversedDaggerLineCircuit_le L
  rw [LineCircuit.depth_adjoint] at h2
  omega

theorem support_fpeBlockCircuit_bounds (n s L r : ℕ) (hL : 1 ≤ L) (hrL : r ≤ L) (hsL : s + L ≤ n)
    (q : Fin (2 * n)) (hq : q ∈ (fpeBlockCircuit n s L r hrL hsL).support) :
    2 * s ≤ q.val ∧ q.val < 2 * (s + L) := by
  simp only [fpeBlockCircuit, LineCircuit.support_append, LineCircuit.support_cons,
    LineCircuit.support_nil, Finset.union_empty, Finset.mem_union] at hq
  rcases hq with (h1 | h2) | h3
  · have hb := LineCircuit.support_liftStride2_bounds (W := 2 * n) (2 * s + 1)
      (fun i : Fin L => by have := i.isLt; omega) (exactQftReversedDaggerLineCircuit L) q h1
    omega
  · have hb := cnotBlockLayer_support_bounds n s r (by omega) q h2
    omega
  · have hb := LineCircuit.support_liftStride2_bounds (W := 2 * n) (2 * s + 1)
      (fun i : Fin L => by have := i.isLt; omega) (exactQftReversedDaggerLineCircuit L).adjoint q h3
    omega

private theorem liftStride2_adjoint_matrix {L W : ℕ} (o : ℕ)
    (hW : ∀ i : Fin L, o + 2 * i.val < W) (C : LineCircuit L) :
    (C.adjoint.liftStride2 o hW).matrix = star (C.liftStride2 o hW).matrix := by
  apply Subtype.ext
  ext y x
  rw [LineCircuit.matrix_liftStride2_apply, Unitary.coe_star, Matrix.star_apply,
    LineCircuit.matrix_liftStride2_apply, LineCircuit.matrix_adjoint, Unitary.coe_star,
    Matrix.star_apply]
  have hsymm : Cslib.Quantum.AgreeOff (stride2Emb o L W hW) y x ↔
      Cslib.Quantum.AgreeOff (stride2Emb o L W hW) x y :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : Cslib.Quantum.AgreeOff (stride2Emb o L W hW) y x
  · rw [ite_eq_left h, ite_eq_left (hsymm.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hsymm.mpr h')), star_zero]

/-- XOR bits `ℓ ∈ [n - s - r, n - s)` of `a` with the corresponding bits of `j`. -/
noncomputable def xorRange (n s r : ℕ) (j : ZMod (2 ^ n)) (a : Fin n → Bool) (ℓ : Fin n) : Bool :=
  if n - s - r ≤ ℓ.val ∧ ℓ.val < n - s then a ℓ ^^ (bitsEquivZMod n).symm j ℓ else a ℓ

theorem xorRange_apply (n s r : ℕ) (j : ZMod (2 ^ n)) (a : Fin n → Bool) (ℓ : Fin n) :
    xorRange n s r j a ℓ =
      if n - s - r ≤ ℓ.val ∧ ℓ.val < n - s then a ℓ ^^ (bitsEquivZMod n).symm j ℓ else a ℓ := by
  rfl

/-- Local `L`-qubit phase vector on wires `B_s, ..., B_{s+L-1}` inside `|φ(j)⟩_B`. -/
private noncomputable def blockPhaseVec (n s L : ℕ) (j : ZMod (2 ^ n)) : Qubits L :=
  WithLp.toLp 2 fun k : Fin L → Bool =>
    (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) * (j.val : ℂ) /
        (2 ^ (n - s) : ℕ))

/-- Transformed local `L`-qubit vector `(bitRev · QFT†) |blockPhaseVec⟩`. -/
private noncomputable def blockEstVec (n s L : ℕ) (j : ZMod (2 ^ n)) : Qubits L :=
  unitaryEquiv (bitRevUnitary L * star (qftOnQubits L)) (blockPhaseVec n s L j)

/-- Predicate that an `L`-qubit outcome `z` agrees with the `r` target bits of `j` on wires
`0 .. r - 1` (corresponding to `A_{n-1-s} .. A_{n-s-r}`). -/
private def blockGoodOut (n s L r : ℕ) (hrL : r ≤ L) (hsL : s + L ≤ n)
    (j : ZMod (2 ^ n)) (z : Fin L → Bool) : Prop :=
  ∀ u : Fin r, z ⟨u.val, by omega⟩ = (bitsEquivZMod n).symm j ⟨n - 1 - (s + u.val), by omega⟩

private theorem sum_pow_two_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem blockGoodOut_iff_div (n s L r : ℕ) (hrL : r ≤ L) (hsL : s + L ≤ n)
    (j : ZMod (2 ^ n)) (z : Fin L → Bool) :
    blockGoodOut n s L r hrL hsL j z ↔
      (bitsEquivZMod L (bitRev L z)).val / 2 ^ (L - r) =
        ((j.val / 2 ^ (n - s - L)) % 2 ^ L) / 2 ^ (L - r) := by
  have hbit : ∀ (m : ℕ) (x : Fin m → Bool) (i : Fin m),
      ((bitsEquivZMod m x).val / 2 ^ i.val) % 2 = (x i).toNat := by
    intro m x i
    rw [val_bitsEquivZMod_eq_sum]
    have hpart : (Finset.univ : Finset (Fin m)) =
        Finset.univ.filter (fun t : Fin m => t.val < i.val) ∪
        ({i} ∪ Finset.univ.filter (fun t : Fin m => i.val < t.val)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy t.val i.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun t : Fin m => t.val < i.val))
        ({i} ∪ Finset.univ.filter (fun t : Fin m => i.val < t.val)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at ht1 ht2
      rcases ht2 with rfl | ht2 <;> omega
    have hdisj2 : Disjoint ({i} : Finset (Fin m))
        (Finset.univ.filter (fun t : Fin m => i.val < t.val)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]; omega
    have hsplit : ∑ t : Fin m, (x t).toNat * 2 ^ t.val =
        (∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val), (x t).toNat * 2 ^ t.val) +
        (x i).toNat * 2 ^ i.val +
        (∑ t ∈ Finset.univ.filter (fun t : Fin m => i.val < t.val), (x t).toNat * 2 ^ t.val) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, add_assoc]
    have hlo_lt : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val),
          (x t).toNat * 2 ^ t.val < 2 ^ i.val := by
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val), (x t).toNat * 2 ^ t.val
          ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val), 2 ^ t.val := by
            refine Finset.sum_le_sum fun t _ => ?_
            cases x t <;> simp
        _ = ∑ k ∈ Finset.range i.val, 2 ^ k := by
            refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; exact ht.2
            · intro t₁ _ t₂ _ h; exact Fin.ext h
            · intro k hk; simp only [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
            · intro _ _; rfl
        _ < 2 ^ i.val := sum_pow_two_lt i.val
    have hhi_dvd : 2 ^ (i.val + 1) ∣
        ∑ t ∈ Finset.univ.filter (fun t : Fin m => i.val < t.val), (x t).toNat * 2 ^ t.val := by
      refine Finset.dvd_sum fun t ht => ?_
      simp only [Finset.mem_filter] at ht
      exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
    obtain ⟨Q, hQ⟩ := hhi_dvd
    rw [hsplit, hQ, pow_succ]
    have hdiv : ((∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val),
          (x t).toNat * 2 ^ t.val) + (x i).toNat * 2 ^ i.val + 2 ^ i.val * 2 * Q) / 2 ^ i.val =
        (x i).toNat + 2 * Q := by
      have hre : (∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val),
            (x t).toNat * 2 ^ t.val) + (x i).toNat * 2 ^ i.val + 2 ^ i.val * 2 * Q =
          (∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < i.val),
            (x t).toNat * 2 ^ t.val) + ((x i).toNat + 2 * Q) * 2 ^ i.val := by ring
      rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left]
    cases x i <;> simp
  have hinj : ∀ a b : ℕ, a < 2 ^ r → b < 2 ^ r →
      (∀ t : Fin r, (a / 2 ^ t.val) % 2 = (b / 2 ^ t.val) % 2) → a = b := by
    intro a b ha hb hall
    have hrec : ∀ c : ℕ, c < 2 ^ r →
        (bitsEquivZMod r (fun t => decide ((c / 2 ^ t.val) % 2 = 1))).val = c := by
      intro c hc
      have hnat : ((c : ZMod (2 ^ r)).val) = c := ZMod.val_natCast_of_lt hc
      have hfun : (bitsEquivZMod r).symm (c : ZMod (2 ^ r)) =
          fun t => decide ((c / 2 ^ t.val) % 2 = 1) := by
        funext t
        have hb1 := hbit r ((bitsEquivZMod r).symm (c : ZMod (2 ^ r))) t
        rw [Equiv.apply_symm_apply, hnat] at hb1
        cases hct : (bitsEquivZMod r).symm (c : ZMod (2 ^ r)) t <;> simp [hct] at hb1 ⊢ <;> omega
      rw [← hfun, Equiv.apply_symm_apply, hnat]
    rw [← hrec a ha, ← hrec b hb]
    congr 2; funext t; rw [hall t]
  have hLHS : (bitsEquivZMod L (bitRev L z)).val / 2 ^ (L - r) =
      ∑ t : Fin r, (z ⟨r - 1 - t.val, by omega⟩).toNat * 2 ^ t.val := by
    have hlt1 : (bitsEquivZMod L (bitRev L z)).val / 2 ^ (L - r) < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hrL]
      exact ZMod.val_lt _
    have hval2 : ∀ t : Fin r,
        ((bitsEquivZMod L (bitRev L z)).val / 2 ^ (L - r) / 2 ^ t.val) % 2 =
          (z ⟨r - 1 - t.val, by omega⟩).toNat := by
      intro t
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have := hbit L (bitRev L z) ⟨L - r + t.val, by omega⟩
      dsimp only at this
      rw [this, bitRev_apply]
      congr 2; apply Fin.ext; dsimp only [Fin.rev]; omega
    rw [← val_bitsEquivZMod_eq_sum r (fun t => z ⟨r - 1 - t.val, by omega⟩)]
    exact hinj _ _ hlt1 (ZMod.val_lt _) fun t => by rw [hval2 t, hbit]
  have hRHS : ((j.val / 2 ^ (n - s - L)) % 2 ^ L) / 2 ^ (L - r) =
      ∑ t : Fin r, ((bitsEquivZMod n).symm j ⟨n - s - r + t.val, by omega⟩).toNat * 2 ^ t.val := by
    have hlt1 : ((j.val / 2 ^ (n - s - L)) % 2 ^ L) / 2 ^ (L - r) < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hrL]
      exact Nat.mod_lt _ (by positivity)
    rw [← val_bitsEquivZMod_eq_sum r
      (fun t => (bitsEquivZMod n).symm j ⟨n - s - r + t.val, by omega⟩)]
    refine hinj _ _ hlt1 (ZMod.val_lt _) fun t => ?_
    rw [hbit, Nat.div_div_eq_div_mul, ← pow_add]
    have hpowL : 2 ^ L = 2 ^ (L - r + t.val) * 2 ^ (r - t.val) := by
      rw [← pow_add]; congr 1; omega
    have hdivmod : ∀ x : ℕ, ((x % 2 ^ L) / 2 ^ (L - r + t.val)) % 2 =
        (x / 2 ^ (L - r + t.val)) % 2 := by
      intro x
      have hx : 2 ^ L * (x / 2 ^ L) + x % 2 ^ L = x := Nat.div_add_mod x (2 ^ L)
      have hre : x = (x % 2 ^ L) + (2 ^ (r - t.val) * (x / 2 ^ L)) * 2 ^ (L - r + t.val) := by
        calc x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L := hx.symm
          _ = 2 ^ (L - r + t.val) * 2 ^ (r - t.val) * (x / 2 ^ L) + x % 2 ^ L := by rw [hpowL]
          _ = x % 2 ^ L + 2 ^ (r - t.val) * (x / 2 ^ L) * 2 ^ (L - r + t.val) := by ring
      conv_rhs => rw [hre, Nat.add_mul_div_right _ _ (by positivity)]
      have h2dvd : 2 ∣ 2 ^ (r - t.val) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := h2dvd
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    rw [hdivmod, Nat.div_div_eq_div_mul, ← pow_add]
    have hexp : n - s - L + (L - r + t.val) = n - s - r + t.val := by omega
    rw [hexp]
    have := hbit n ((bitsEquivZMod n).symm j) ⟨n - s - r + t.val, by omega⟩
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hLHS, hRHS]
  have heq_iff : (∑ t : Fin r, (z ⟨r - 1 - t.val, by omega⟩).toNat * 2 ^ t.val =
        ∑ t : Fin r, ((bitsEquivZMod n).symm j ⟨n - s - r + t.val, by omega⟩).toNat * 2 ^ t.val) ↔
      (∀ t : Fin r, z ⟨r - 1 - t.val, by omega⟩ =
        (bitsEquivZMod n).symm j ⟨n - s - r + t.val, by omega⟩) := by
    constructor
    · intro h t
      have h1 : (bitsEquivZMod r (fun u => z ⟨r - 1 - u.val, by omega⟩)).val =
          (bitsEquivZMod r (fun u =>
            (bitsEquivZMod n).symm j ⟨n - s - r + u.val, by omega⟩)).val := by
        rw [val_bitsEquivZMod_eq_sum, val_bitsEquivZMod_eq_sum]; exact h
      exact congrFun ((bitsEquivZMod r).injective (ZMod.val_injective _ h1)) t
    · intro h; refine Finset.sum_congr rfl fun t _ => by rw [h t]
  rw [heq_iff]
  constructor
  · intro h t
    have := h ⟨r - 1 - t.val, by omega⟩
    dsimp only at this
    convert this using 2
    apply Fin.ext; dsimp only; omega
  · intro h u
    have := h ⟨r - 1 - u.val, by omega⟩
    dsimp only at this
    have h1 : (⟨r - 1 - (r - 1 - u.val), by omega⟩ : Fin L) = ⟨u.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨n - s - r + (r - 1 - u.val), by omega⟩ : Fin n) =
        ⟨n - 1 - (s + u.val), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2] at this
    exact this

private theorem blockEstVec_apply_geom (n s L : ℕ) (hsL : s + L ≤ n)
    (j : ZMod (2 ^ n)) (z : Fin L → Bool) :
    (blockEstVec n s L j).ofLp z =
      ((1 : ℂ) / (2 ^ L : ℕ)) *
        ∑ K ∈ Finset.range (2 ^ L),
          Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) *
            ((((j.val / 2 ^ (n - s - L)) % 2 ^ L : ℕ) : ℝ) +
              ((j.val % 2 ^ (n - s - L) : ℕ) : ℝ) / (2 ^ (n - s - L) : ℕ) -
              ((bitsEquivZMod L (bitRev L z)).val : ℝ) : ℝ) / (2 ^ L : ℕ)) := by
  let y : Fin L → Bool := bitRev L z
  have h1 : (blockEstVec n s L j).ofLp z =
      (unitaryEquiv (star (qftOnQubits L)) (blockPhaseVec n s L j)).ofLp y := by
    rw [blockEstVec, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single y]
    · rw [bitRevUnitary_apply, bitRev_involutive, ite_eq_left rfl, one_mul]
    · intro w _ hw
      rw [bitRevUnitary_apply]
      have hne : z ≠ bitRev L w := fun h => hw (by
        have := congrArg (bitRev L) h; rw [bitRev_involutive] at this; exact this.symm)
      rw [ite_eq_right hne, zero_mul]
    · simp
  rw [h1, unitaryEquiv_apply, mulVec, dotProduct]
  have hqft_star : ∀ k : Fin L → Bool,
      (star (qftOnQubits L)).val y k =
        (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
            ((bitsEquivZMod L y).val : ℂ) / (2 ^ L : ℕ))) := by
    intro k
    rw [Unitary.coe_star, Matrix.star_apply]
    have hq := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ L) (bitsEquivZMod L k) (bitsEquivZMod L y)
    rw [qftOnQubits_apply, ← Cslib.Quantum.qft_apply, hq, div_eq_inv_mul, ← Complex.ofReal_inv,
      star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hsqrt : (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) =
      (1 : ℂ) / (2 ^ L : ℕ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hsum_term : ∀ k : Fin L → Bool,
      (star (qftOnQubits L)).val y k * (blockPhaseVec n s L j).ofLp k =
        ((1 : ℂ) / (2 ^ L : ℕ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
            ((((j.val / 2 ^ (n - s - L)) % 2 ^ L : ℕ) : ℝ) +
              ((j.val % 2 ^ (n - s - L) : ℕ) : ℝ) / (2 ^ (n - s - L) : ℕ) -
              ((bitsEquivZMod L y).val : ℝ) : ℝ) / (2 ^ L : ℕ)) := by
    intro k
    rw [hqft_star k]
    simp only [blockPhaseVec]
    have hre : (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
            ((bitsEquivZMod L y).val : ℂ) / (2 ^ L : ℕ))) *
          ((((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) * (j.val : ℂ) /
              (2 ^ (n - s) : ℕ))) =
        (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) * (j.val : ℂ) /
              (2 ^ (n - s) : ℕ) -
            2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
              ((bitsEquivZMod L y).val : ℂ) / (2 ^ L : ℕ)) := by
      rw [sub_eq_add_neg, Complex.exp_add]; ring
    rw [hre, hsqrt]
    congr 1
    let A : ℕ := j.val / 2 ^ (n - s)
    let Q : ℕ := (j.val / 2 ^ (n - s - L)) % 2 ^ L
    let R : ℕ := j.val % 2 ^ (n - s - L)
    have hj_decomp : j.val = A * 2 ^ (n - s) + Q * 2 ^ (n - s - L) + R := by
      have h1 := Nat.div_add_mod j.val (2 ^ (n - s - L))
      have h2 := Nat.div_add_mod (j.val / 2 ^ (n - s - L)) (2 ^ L)
      have hA : (j.val / 2 ^ (n - s - L)) / 2 ^ L = A := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; omega
      have hpow : 2 ^ (n - s) = 2 ^ (n - s - L) * 2 ^ L := by
        rw [← pow_add]; congr 1; omega
      rw [hA] at h2
      calc j.val = 2 ^ (n - s - L) * (j.val / 2 ^ (n - s - L)) + R := h1.symm
        _ = 2 ^ (n - s - L) * (2 ^ L * A + Q) + R := by rw [← h2]
        _ = A * (2 ^ (n - s - L) * 2 ^ L) + Q * 2 ^ (n - s - L) + R := by ring
        _ = A * 2 ^ (n - s) + Q * 2 ^ (n - s - L) + R := by rw [hpow]
    have hj_cast : (j.val : ℂ) =
        (A : ℂ) * (2 : ℂ) ^ (n - s) + (Q : ℂ) * (2 : ℂ) ^ (n - s - L) + (R : ℂ) := by
      exact_mod_cast hj_decomp
    have hpow_c : (2 : ℂ) ^ (n - s) = (2 : ℂ) ^ (n - s - L) * (2 : ℂ) ^ L := by
      rw [← pow_add]; congr 1; omega
    have h2nsL : (2 : ℂ) ^ (n - s - L) ≠ 0 := by positivity
    have h2L : (2 : ℂ) ^ L ≠ 0 := by positivity
    have harg_diff :
        2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) * (j.val : ℂ) / (2 ^ (n - s) : ℕ) -
          2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
            ((bitsEquivZMod L y).val : ℂ) / (2 ^ L : ℕ) =
        2 * Real.pi * Complex.I * ((bitsEquivZMod L k).val : ℂ) *
            (((Q : ℝ) + (R : ℝ) / (2 ^ (n - s - L) : ℕ) -
              ((bitsEquivZMod L y).val : ℝ) : ℝ) : ℂ) / (2 ^ L : ℕ) +
          (((bitsEquivZMod L k).val * A : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hj_cast]
      push_cast
      rw [hpow_c]
      field_simp [h2nsL, h2L]
      ring
    rw [harg_diff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  change ∑ k : Fin L → Bool, (star (qftOnQubits L)).val y k * (blockPhaseVec n s L j).ofLp k = _
  rw [Finset.sum_congr rfl fun k _ => hsum_term k, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ => (bitsEquivZMod L k).val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro k₁ _ k₂ _ h; exact (bitsEquivZMod L).injective (ZMod.val_injective _ h)
  · intro K hK
    have hKlt : K < 2 ^ L := Finset.mem_range.mp hK
    exact ⟨(bitsEquivZMod L).symm (K : ZMod (2 ^ L)), Finset.mem_univ _, by
      rw [Equiv.apply_symm_apply, ZMod.val_natCast_of_lt hKlt]⟩
  · intro _ _; rfl

/-- Core single-block L2 error bound:
`‖(fpeBlockCircuit n s L r).matrix |a, φ(j)⟩ - |xorRange a j s r, φ(j)⟩‖ ≤ 2√ε_blk`. -/
private theorem norm_fpeBlockCircuit_sub_le_two_sqrt (n s L r : ℕ) (hrL : r ≤ L) (hsL : s + L ≤ n)
    (a : Fin n → Bool) (j : ZMod (2 ^ n)) [DecidablePred (blockGoodOut n s L r hrL hsL j)] :
    ‖unitaryEquiv (fpeBlockCircuit n s L r hrL hsL).matrix
          (meshedProd n (ket a) (fourierState n j)) -
        meshedProd n (ket (xorRange n s r j a)) (fourierState n j)‖ ≤
      2 * Real.sqrt (∑ z ∈ Finset.univ.filter (fun z => ¬blockGoodOut n s L r hrL hsL j z),
        ‖(blockEstVec n s L j).ofLp z‖ ^ 2) := by
  let hW : ∀ i : Fin L, (2 * s + 1) + 2 * i.val < 2 * n := fun i => by have := i.isLt; omega
  let eB := stride2Emb (2 * s + 1) L (2 * n) hW
  let Q := ((exactQftReversedDaggerLineCircuit L).liftStride2 (2 * s + 1) hW).matrix
  let V := (cnotBlockLayer n s r (by omega)).matrix
  have hU : (fpeBlockCircuit n s L r hrL hsL).matrix = star Q * V * Q := by
    simp only [fpeBlockCircuit, LineCircuit.matrix_append, LineCircuit.matrix_cons,
      LineCircuit.matrix_nil, one_mul, liftStride2_adjoint_matrix, Q, V, mul_assoc]
  have hQ_starQ : star Q * Q = 1 := by
    apply Subtype.ext; exact Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hnorm_eq :
      ‖unitaryEquiv (fpeBlockCircuit n s L r hrL hsL).matrix
            (meshedProd n (ket a) (fourierState n j)) -
          meshedProd n (ket (xorRange n s r j a)) (fourierState n j)‖ =
        ‖unitaryEquiv V (unitaryEquiv Q (meshedProd n (ket a) (fourierState n j))) -
          unitaryEquiv Q (meshedProd n (ket (xorRange n s r j a)) (fourierState n j))‖ := by
    rw [hU]
    have hfactor : unitaryEquiv (star Q * V * Q) (meshedProd n (ket a) (fourierState n j)) -
          meshedProd n (ket (xorRange n s r j a)) (fourierState n j) =
        unitaryEquiv (star Q)
          (unitaryEquiv V (unitaryEquiv Q (meshedProd n (ket a) (fourierState n j))) -
            unitaryEquiv Q (meshedProd n (ket (xorRange n s r j a)) (fourierState n j))) := by
      rw [map_sub, ← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul, hQ_starQ,
        unitaryEquiv_one, mul_assoc]
    rw [hfactor, LinearIsometryEquiv.norm_map]
  rw [hnorm_eq]
  let bout : (Fin n → Bool) → ℂ := fun b =>
    (((Real.sqrt (2 ^ (n - L) : ℕ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
            (b m).toNat * 2 ^ m.val : ℕ) : ℂ) * (j.val : ℂ) / (2 ^ n : ℕ))
  have hfourier_split : ∀ b : Fin n → Bool,
      (fourierState n j).ofLp b =
        bout b * (blockPhaseVec n s L j).ofLp (fun u : Fin L => b ⟨s + u.val, by omega⟩) := by
    intro b
    rw [fourierState_apply_exp, div_eq_inv_mul, ← Complex.ofReal_inv]
    simp only [bout, blockPhaseVec]
    have hsqrt : (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (2 ^ (n - L) : ℕ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ L : ℕ))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2; push_cast; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hval_split : (bitsEquivZMod n b).val =
        (∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
            (b m).toNat * 2 ^ m.val) +
          2 ^ s * (bitsEquivZMod L (fun u : Fin L => b ⟨s + u.val, by omega⟩)).val := by
      rw [val_bitsEquivZMod_eq_sum, val_bitsEquivZMod_eq_sum, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin n => s ≤ m.val ∧ m.val < s + L), add_comm]
      congr 1
      refine Finset.sum_bij (fun m hm => ⟨m.val - s, by
        simp only [Finset.mem_filter] at hm; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter] at hm₁ hm₂
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro u _
        exact ⟨⟨s + u.val, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by dsimp only; omega)⟩
      · intro m hm
        simp only [Finset.mem_filter] at hm
        have hm' : (⟨s + (m.val - s), by omega⟩ : Fin n) = m := Fin.ext (by dsimp only; omega)
        rw [hm', ← mul_left_comm, ← pow_add, Nat.add_sub_cancel' hm.2.1]
    have h2n_eq : (2 : ℂ) ^ n = (2 : ℂ) ^ s * (2 : ℂ) ^ (n - s) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2s_ne : (2 : ℂ) ^ s ≠ 0 := by positivity
    have h2ns_ne : (2 : ℂ) ^ (n - s) ≠ 0 := by positivity
    have hexp_split :
        Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod n b).val : ℂ) * (j.val : ℂ) /
            (2 ^ n : ℕ)) =
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
                  (b m).toNat * 2 ^ m.val : ℕ) : ℂ) * (j.val : ℂ) / (2 ^ n : ℕ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((bitsEquivZMod L (fun u : Fin L => b ⟨s + u.val, by omega⟩)).val : ℂ) * (j.val : ℂ) /
              (2 ^ (n - s) : ℕ)) := by
      rw [← Complex.exp_add, hval_split]; congr 1
      push_cast; rw [h2n_eq]; field_simp [h2s_ne, h2ns_ne]
    rw [hsqrt, hexp_split]; ring
  have hQ_eval : ∀ (c : Fin n → Bool) (x : Fin (2 * n) → Bool),
      (unitaryEquiv Q (meshedProd n (ket c) (fourierState n j))).ofLp x =
        (if (meshedEquiv n x).1 = c then 1 else 0) *
          bout (meshedEquiv n x).2 * (blockEstVec n s L j).ofLp (x ∘ eB) := by
    intro c x
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    let patch : (Fin L → Bool) → (Fin (2 * n) → Bool) := fun k q =>
      if h : q.val % 2 = 1 ∧ 2 * s + 1 ≤ q.val ∧ q.val < 2 * (s + L) then
        k ⟨(q.val - (2 * s + 1)) / 2, by omega⟩
      else x q
    have hpatch_eB : ∀ k, patch k ∘ eB = k := by
      intro k; funext u
      simp only [Function.comp_apply, patch, eB]
      have hval : (stride2Emb (2 * s + 1) L (2 * n) hW u : ℕ) = 2 * s + 1 + 2 * u.val :=
        stride2Emb_val _ _ _ _ u
      rw [dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    have hpatch_agree : ∀ k, Cslib.Quantum.AgreeOff eB x (patch k) := by
      intro k q hq
      simp only [patch]
      have hnot : ¬(q.val % 2 = 1 ∧ 2 * s + 1 ≤ q.val ∧ q.val < 2 * (s + L)) := by
        intro h
        exact hq ⟨(q.val - (2 * s + 1)) / 2, by omega⟩ (Fin.ext (by
          rw [stride2Emb_val]; dsimp only; omega))
      rw [dite_eq_right hnot]
    have hpatch_A : ∀ k, (meshedEquiv n (patch k)).1 = (meshedEquiv n x).1 := by
      intro k; funext ℓ
      simp only [meshedEquiv_fst, patch]
      rw [dite_eq_right (by rw [aWire_val]; omega)]
    have hpatch_bout : ∀ k, bout (meshedEquiv n (patch k)).2 = bout (meshedEquiv n x).2 := by
      intro k
      have hsum_eq :
          (∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
              ((meshedEquiv n (patch k)).2 m).toNat * 2 ^ m.val) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
              ((meshedEquiv n x).2 m).toNat * 2 ^ m.val) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter] at hm
        simp only [meshedEquiv_snd, patch]
        rw [dite_eq_right (by rw [bWire_val]; omega)]
      simp only [bout, hsum_eq]
    have hpatch_in : ∀ k,
        (fun u : Fin L => (meshedEquiv n (patch k)).2 ⟨s + u.val, by omega⟩) = k := by
      intro k; funext u
      have hbw : bWire n ⟨s + u.val, by omega⟩ = eB u :=
        Fin.ext (by rw [bWire_val, stride2Emb_val]; dsimp only; omega)
      rw [meshedEquiv_snd, hbw]
      exact congrFun (hpatch_eB k) u
    have hsum_filter :
        ∑ y : Fin (2 * n) → Bool, (Q : Matrix _ _ ℂ) x y *
            (meshedProd n (ket c) (fourierState n j)).ofLp y =
          ∑ k : Fin L → Bool, (Q : Matrix _ _ ℂ) x (patch k) *
            (meshedProd n (ket c) (fourierState n j)).ofLp (patch k) := by
      rw [← Finset.sum_filter_of_ne (p := fun y => Cslib.Quantum.AgreeOff eB x y)]
      · refine Finset.sum_bij (fun y _ => y ∘ eB) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y₁ hy₁ y₂ hy₂ h
          simp only [Finset.mem_filter] at hy₁ hy₂
          funext q
          by_cases hq : ∃ u : Fin L, eB u = q
          · obtain ⟨u, rfl⟩ := hq; exact congrFun h u
          · have hnot : ∀ u : Fin L, eB u ≠ q := fun u hu => hq ⟨u, hu⟩
            rw [← hy₁.2 q hnot, hy₂.2 q hnot]
        · intro k _
          exact ⟨patch k, by simp [hpatch_agree k], hpatch_eB k⟩
        · intro y hy
          simp only [Finset.mem_filter] at hy
          have hyeq : patch (y ∘ eB) = y := by
            funext q
            by_cases hq : ∃ u : Fin L, eB u = q
            · obtain ⟨u, rfl⟩ := hq; exact congrFun (hpatch_eB (y ∘ eB)) u
            · have hnot : ∀ u : Fin L, eB u ≠ q := fun u hu => hq ⟨u, hu⟩
              rw [← hpatch_agree (y ∘ eB) q hnot, hy.2 q hnot]
          rw [hyeq]
      · intro y _ hne
        by_contra hnot
        apply hne
        have hQ0 : (Q : Matrix _ _ ℂ) x y = 0 := by
          simp only [Q, LineCircuit.matrix_liftStride2_apply]
          exact ite_eq_right hnot
        rw [hQ0, zero_mul]
    rw [hsum_filter]
    have hterm : ∀ k : Fin L → Bool,
        (Q : Matrix _ _ ℂ) x (patch k) *
            (meshedProd n (ket c) (fourierState n j)).ofLp (patch k) =
          (if (meshedEquiv n x).1 = c then 1 else 0) * bout (meshedEquiv n x).2 *
            (((bitRevUnitary L * star (qftOnQubits L) : unitaryGroup _ ℂ) : Matrix _ _ ℂ)
              (x ∘ eB) k * (blockPhaseVec n s L j).ofLp k) := by
      intro k
      have hQk : (Q : Matrix _ _ ℂ) x (patch k) =
          ((bitRevUnitary L * star (qftOnQubits L) : unitaryGroup _ ℂ) : Matrix _ _ ℂ)
            (x ∘ eB) k := by
        simp only [Q, LineCircuit.matrix_liftStride2_apply]
        rw [ite_eq_left (hpatch_agree k), exactQftReversedDaggerLineCircuit_matrix, hpatch_eB k]
      rw [hQk, meshedProd_apply, hpatch_A k, hfourier_split, hpatch_bout k, hpatch_in k, ket_apply]
      ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
    rfl
  let ξ₁ : Qubits (2 * n) := WithLp.toLp 2 fun x =>
    if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0
    else (unitaryEquiv Q (meshedProd n (ket a) (fourierState n j))).ofLp x
  let ξ₂ : Qubits (2 * n) := WithLp.toLp 2 fun x =>
    if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0
    else (unitaryEquiv Q (meshedProd n (ket (xorRange n s r j a)) (fourierState n j))).ofLp x
  have hdiff_eq :
      unitaryEquiv V (unitaryEquiv Q (meshedProd n (ket a) (fourierState n j))) -
          unitaryEquiv Q (meshedProd n (ket (xorRange n s r j a)) (fourierState n j)) =
        unitaryEquiv V ξ₁ - ξ₂ := by
    ext x
    have hV_apply : ∀ v : Qubits (2 * n),
        (unitaryEquiv V v).ofLp x = v.ofLp (cnotBlockPerm n s r x) := by
      intro v
      rw [unitaryEquiv_apply, mulVec, dotProduct]
      simp only [V, cnotBlockLayer_matrix]
      rw [Finset.sum_eq_single (cnotBlockPerm n s r x)]
      · have hinv : cnotBlockPerm n s r (cnotBlockPerm n s r x) = x :=
          (cnotBlockPerm n s r).symm_apply_apply x
        rw [permUnitary_apply, ite_eq_left hinv.symm, one_mul]
      · intro y _ hy
        rw [permUnitary_apply]
        have hne : x ≠ cnotBlockPerm n s r y := fun h => hy (by
          have := congrArg (cnotBlockPerm n s r) h
          have hinv : cnotBlockPerm n s r (cnotBlockPerm n s r y) = y :=
            (cnotBlockPerm n s r).symm_apply_apply y
          rw [hinv] at this; exact this.symm)
        rw [ite_eq_right hne, zero_mul]
      · simp
    have hB_same : (cnotBlockPerm n s r x) ∘ eB = x ∘ eB := by
      funext u
      change cnotBlockPermFn n s r x (eB u) = x (eB u)
      unfold cnotBlockPermFn
      rw [dite_eq_right (by simp only [eB, stride2Emb_val]; omega)]
    have hB_all : (meshedEquiv n (cnotBlockPerm n s r x)).2 = (meshedEquiv n x).2 := by
      funext m
      change cnotBlockPermFn n s r x (bWire n m) = x (bWire n m)
      unfold cnotBlockPermFn
      rw [dite_eq_right (by rw [bWire_val]; omega)]
    simp only [PiLp.sub_apply, hV_apply]
    by_cases hg : blockGoodOut n s L r hrL hsL j (x ∘ eB)
    · have hA_iff : (meshedEquiv n (cnotBlockPerm n s r x)).1 = a ↔
          (meshedEquiv n x).1 = xorRange n s r j a := by
        have hA_eq : ∀ ℓ : Fin n, (meshedEquiv n (cnotBlockPerm n s r x)).1 ℓ =
            if n - s - r ≤ ℓ.val ∧ ℓ.val < n - s then
              (meshedEquiv n x).1 ℓ ^^ (bitsEquivZMod n).symm j ℓ
            else (meshedEquiv n x).1 ℓ := by
          intro ℓ
          change cnotBlockPermFn n s r x (aWire n ℓ) = _
          unfold cnotBlockPermFn
          by_cases hℓ : n - s - r ≤ ℓ.val ∧ ℓ.val < n - s
          · have hc : (aWire n ℓ : ℕ) % 2 = 0 ∧ 2 * s ≤ (aWire n ℓ : ℕ) ∧
                (aWire n ℓ : ℕ) < 2 * (s + r) := by rw [aWire_val]; omega
            rw [dite_eq_left hc, ite_eq_left hℓ]
            congr 1
            let u : Fin r := ⟨n - 1 - ℓ.val - s, by omega⟩
            have heBu : eB ⟨u.val, by omega⟩ = ⟨(aWire n ℓ : ℕ) + 1, by omega⟩ :=
              Fin.ext (by
                dsimp only [eB]
                rw [stride2Emb_val]; dsimp only [u]; rw [aWire_val]; omega)
            have hgu := hg u
            rw [← heBu]
            change (x ∘ eB) ⟨u.val, by omega⟩ = _
            rw [hgu]
            exact congrArg ((bitsEquivZMod n).symm j) (Fin.ext (by dsimp only [u]; omega))
          · have hnc : ¬((aWire n ℓ : ℕ) % 2 = 0 ∧ 2 * s ≤ (aWire n ℓ : ℕ) ∧
                (aWire n ℓ : ℕ) < 2 * (s + r)) := by rw [aWire_val]; omega
            rw [dite_eq_right hnc, ite_eq_right hℓ]; rfl
        constructor
        · intro h; funext ℓ; rw [xorRange_apply]
          have h1 := congrFun h ℓ; rw [hA_eq ℓ] at h1
          by_cases hℓ : n - s - r ≤ ℓ.val ∧ ℓ.val < n - s
          · rw [ite_eq_left hℓ] at h1 ⊢
            rw [← h1]
            cases (meshedEquiv n x).1 ℓ <;> cases (bitsEquivZMod n).symm j ℓ <;> rfl
          · rw [ite_eq_right hℓ] at h1 ⊢; exact h1
        · intro h; funext ℓ; rw [hA_eq ℓ, h, xorRange_apply]
          by_cases hℓ : n - s - r ≤ ℓ.val ∧ ℓ.val < n - s
          · rw [ite_eq_left hℓ, ite_eq_left hℓ]
            cases a ℓ <;> cases (bitsEquivZMod n).symm j ℓ <;> rfl
          · rw [ite_eq_right hℓ, ite_eq_right hℓ]
      have hξ1 : ξ₁.ofLp (cnotBlockPerm n s r x) = 0 := by
        change (if blockGoodOut n s L r hrL hsL j ((cnotBlockPerm n s r x) ∘ eB) then 0 else _) = 0
        rw [hB_same, ite_eq_left hg]
      have hξ2 : ξ₂.ofLp x = 0 := by
        change (if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0 else _) = 0
        rw [ite_eq_left hg]
      rw [hξ1, hξ2, sub_self, hQ_eval a, hQ_eval (xorRange n s r j a), hB_same, hB_all,
        if_congr hA_iff rfl rfl, sub_self]
    · have hξ1 : ξ₁.ofLp (cnotBlockPerm n s r x) =
          (unitaryEquiv Q (meshedProd n (ket a) (fourierState n j))).ofLp
            (cnotBlockPerm n s r x) := by
        change (if blockGoodOut n s L r hrL hsL j ((cnotBlockPerm n s r x) ∘ eB) then 0 else _) = _
        rw [hB_same, ite_eq_right hg]
      have hξ2 : ξ₂.ofLp x =
          (unitaryEquiv Q (meshedProd n (ket (xorRange n s r j a)) (fourierState n j))).ofLp x := by
        change (if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0 else _) = _
        rw [ite_eq_right hg]
      rw [hξ1, hξ2]
  have hnorm_ξ : ∀ c : Fin n → Bool,
      ‖WithLp.toLp 2 (fun x : Fin (2 * n) → Bool =>
          if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0
          else (unitaryEquiv Q (meshedProd n (ket c) (fourierState n j))).ofLp x)‖ =
        Real.sqrt (∑ z ∈ Finset.univ.filter (fun z => ¬blockGoodOut n s L r hrL hsL j z),
          ‖(blockEstVec n s L j).ofLp z‖ ^ 2) := by
    intro c
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    have heq_sum :
        ∑ x : Fin (2 * n) → Bool,
            ‖(if blockGoodOut n s L r hrL hsL j (x ∘ eB) then 0
              else (unitaryEquiv Q (meshedProd n (ket c) (fourierState n j))).ofLp x)‖ ^ 2 =
          ∑ b : Fin n → Bool,
            if blockGoodOut n s L r hrL hsL j (fun u : Fin L => b ⟨s + u.val, by omega⟩) then 0
            else (1 / (2 ^ (n - L) : ℝ)) *
              ‖(blockEstVec n s L j).ofLp (fun u : Fin L => b ⟨s + u.val, by omega⟩)‖ ^ 2 := by
      rw [← Fintype.sum_equiv (meshedEquiv n).symm
        (fun p => ‖(if blockGoodOut n s L r hrL hsL j (((meshedEquiv n).symm p) ∘ eB) then 0
          else (unitaryEquiv Q (meshedProd n (ket c) (fourierState n j))).ofLp
            ((meshedEquiv n).symm p))‖ ^ 2) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hcomp : ((meshedEquiv n).symm (c, b)) ∘ eB =
            fun u : Fin L => b ⟨s + u.val, by omega⟩ := by
          funext u
          have hbw : eB u = bWire n ⟨s + u.val, by omega⟩ :=
            Fin.ext (by rw [stride2Emb_val, bWire_val]; dsimp only; omega)
          rw [Function.comp_apply, hbw, meshedEquiv_symm_bWire]
        rw [hcomp]
        by_cases hg : blockGoodOut n s L r hrL hsL j (fun u : Fin L => b ⟨s + u.val, by omega⟩)
        · simp [hg]
        · rw [ite_eq_right hg, ite_eq_right hg, hQ_eval c, hcomp]
          simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, norm_mul, mul_pow]
          congr 1
          simp only [bout, norm_mul, mul_pow]
          have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
              ((∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
                  (b m).toNat * 2 ^ m.val : ℕ) : ℂ) * (j.val : ℂ) / (2 ^ n : ℕ))‖ = 1 := by
            have hre : 2 * Real.pi * Complex.I *
                ((∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
                    (b m).toNat * 2 ^ m.val : ℕ) : ℂ) * (j.val : ℂ) / (2 ^ n : ℕ) =
                (((2 * Real.pi *
                  ((∑ m ∈ Finset.univ.filter (fun m : Fin n => ¬(s ≤ m.val ∧ m.val < s + L)),
                      (b m).toNat * 2 ^ m.val : ℕ) : ℝ) * (j.val : ℝ) / (2 ^ n : ℕ)) : ℝ) : ℂ) *
                  Complex.I := by push_cast; ring
            rw [hre, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity), one_div]
          push_cast; rfl
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs
        · simp
        · rw [hQ_eval c]; simp [ha']
      · simp
    rw [heq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun (b : Fin n → Bool) (u : Fin L) => b ⟨s + u.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z => blockGoodOut n s L r hrL hsL j z)]
    have hgood0 : ∑ z ∈ Finset.univ.filter (fun z => blockGoodOut n s L r hrL hsL j z),
        ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
            (fun u : Fin L => b ⟨s + u.val, by omega⟩) = z),
          (if blockGoodOut n s L r hrL hsL j (fun u : Fin L => b ⟨s + u.val, by omega⟩) then 0
            else (1 / (2 ^ (n - L) : ℝ)) *
              ‖(blockEstVec n s L j).ofLp (fun u : Fin L => b ⟨s + u.val, by omega⟩)‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun b hb => ?_
      simp only [Finset.mem_filter] at hz hb
      rw [hb.2, ite_eq_left hz.2]
    rw [hgood0, zero_add]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter] at hz
    have hcard_fiber :
        (Finset.univ.filter (fun b : Fin n → Bool =>
          (fun u : Fin L => b ⟨s + u.val, by omega⟩) = z)).card = 2 ^ (n - L) := by
      let Out := { m : Fin n // ¬(s ≤ m.val ∧ m.val < s + L) }
      have hcard_out : Fintype.card Out = n - L := by
        have hcomp :
            (Finset.univ.filter (fun m : Fin n => s ≤ m.val ∧ m.val < s + L)).card = L := by
          conv_rhs => rw [← Fintype.card_fin L, ← Finset.card_univ]
          symm
          refine Finset.card_bij (fun (u : Fin L) _ => (⟨s + u.val, by omega⟩ : Fin n)) ?_ ?_ ?_
          · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro u₁ _ u₂ _ h
            have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
          · intro m hm; simp only [Finset.mem_filter] at hm
            exact ⟨⟨m.val - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        rw [Fintype.card_subtype]
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun m : Fin n => s ≤ m.val ∧ m.val < s + L)
        rw [Finset.card_univ, Fintype.card_fin, hcomp] at this; omega
      calc (Finset.univ.filter (fun b : Fin n → Bool =>
              (fun u : Fin L => b ⟨s + u.val, by omega⟩) = z)).card
          = Fintype.card (Out → Bool) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun b _ m => b m.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro b₁ hb₁ b₂ hb₂ h; simp only [Finset.mem_filter] at hb₁ hb₂; funext m
              by_cases hm : s ≤ m.val ∧ m.val < s + L
              · have h1 := congrFun hb₁.2 ⟨m.val - s, by omega⟩
                have h2 := congrFun hb₂.2 ⟨m.val - s, by omega⟩
                have hmeq : (⟨s + (m.val - s), by omega⟩ : Fin n) = m :=
                  Fin.ext (by dsimp only; omega)
                rw [hmeq] at h1 h2; rw [h1, h2]
              · exact congrFun h ⟨m, hm⟩
            · intro f _
              refine ⟨fun m => if hm : s ≤ m.val ∧ m.val < s + L then
                  z ⟨m.val - s, by omega⟩ else f ⟨m, hm⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; funext u
                rw [dite_eq_left (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
              · funext ⟨m, hm⟩; dsimp only; rw [dite_eq_right hm]
        _ = 2 ^ (n - L) := by simp [hcard_out]
    have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin n → Bool =>
          (fun u : Fin L => b ⟨s + u.val, by omega⟩) = z),
        (if blockGoodOut n s L r hrL hsL j (fun u : Fin L => b ⟨s + u.val, by omega⟩) then 0
          else (1 / (2 ^ (n - L) : ℝ)) *
            ‖(blockEstVec n s L j).ofLp (fun u : Fin L => b ⟨s + u.val, by omega⟩)‖ ^ 2) =
          (1 / (2 ^ (n - L) : ℝ)) * ‖(blockEstVec n s L j).ofLp z‖ ^ 2 := by
      intro b hb
      simp only [Finset.mem_filter] at hb
      rw [hb.2, ite_eq_right hz.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_fiber, nsmul_eq_mul,
      ← mul_assoc]
    have h2pos : (2 ^ (n - L) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2pos]
  rw [hdiff_eq]
  calc ‖unitaryEquiv V ξ₁ - ξ₂‖
      ≤ ‖unitaryEquiv V ξ₁‖ + ‖ξ₂‖ := norm_sub_le _ _
    _ = ‖ξ₁‖ + ‖ξ₂‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = 2 * Real.sqrt (∑ z ∈ Finset.univ.filter (fun z => ¬blockGoodOut n s L r hrL hsL j z),
          ‖(blockEstVec n s L j).ofLp z‖ ^ 2) := by
        rw [hnorm_ξ a, hnorm_ξ (xorRange n s r j a)]; ring

/-- Exact rightmost block (`s + L = n`, `r = L`): error is identically zero. -/
theorem fpeBlockCircuit_exact (n s L : ℕ) (hsL : s + L = n)
    (a : Fin n → Bool) (j : ZMod (2 ^ n)) :
    unitaryEquiv (fpeBlockCircuit n s L L le_rfl (le_of_eq hsL)).matrix
        (meshedProd n (ket a) (fourierState n j)) =
      meshedProd n (ket (xorRange n s L j a)) (fourierState n j) := by
  classical
  have hle := norm_fpeBlockCircuit_sub_le_two_sqrt n s L L le_rfl (le_of_eq hsL) a j
  have hsum0 : ∑ z ∈ Finset.univ.filter (fun z => ¬blockGoodOut n s L L le_rfl (le_of_eq hsL) j z),
      ‖(blockEstVec n s L j).ofLp z‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [Finset.mem_filter] at hz
    have hne : (bitsEquivZMod L (bitRev L z)).val ≠ j.val % 2 ^ L := by
      have := (blockGoodOut_iff_div n s L L le_rfl (le_of_eq hsL) j z).not.mp hz.2
      have h0 : n - s - L = 0 := by omega
      have h1 : L - L = 0 := Nat.sub_self L
      simpa [h0, h1] using this
    have hzero : (blockEstVec n s L j).ofLp z = 0 := by
      rw [blockEstVec_apply_geom n s L (le_of_eq hsL) j z]
      have h0 : n - s - L = 0 := by omega
      simp only [h0, pow_zero, Nat.div_one, Nat.mod_one, Nat.cast_zero, zero_div, add_zero]
      let q : ℕ := j.val % 2 ^ L
      let Y : ℕ := (bitsEquivZMod L (bitRev L z)).val
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((q : ℝ) - Y : ℝ) : ℂ) / (2 ^ L : ℕ))
      have hgeom_eq : ∑ K ∈ Finset.range (2 ^ L),
            Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (((q : ℝ) - Y : ℝ) : ℂ) /
              (2 ^ L : ℕ)) = ∑ K ∈ Finset.range (2 ^ L), ζ ^ K := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hgeom_eq]
      have hζN : ζ ^ (2 ^ L) = 1 := by
        rw [← Complex.exp_nat_mul]
        have h2L : (2 : ℂ) ^ L ≠ 0 := by positivity
        have harg : ((2 ^ L : ℕ) : ℂ) *
              (2 * Real.pi * Complex.I * (((q : ℝ) - Y : ℝ) : ℂ) / (2 ^ L : ℕ)) =
            (((q : ℤ) - (Y : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [h2L]
        rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
      have hζne : ζ ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
        have h2L : (2 ^ L : ℝ) ≠ 0 := by positivity
        have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul : (((q : ℝ) - Y : ℝ) : ℂ) / (2 ^ L : ℕ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (((q : ℝ) - Y : ℝ) : ℂ) / (2 ^ L : ℕ) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * Complex.I * (((q : ℝ) - Y : ℝ) : ℂ) / (2 ^ L : ℕ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        have hdiv : ((q : ℝ) - (Y : ℝ)) / (2 ^ L : ℕ) = (m : ℝ) := by
          have hceq := mul_right_cancel₀ h2piI hmul; exact_mod_cast hceq
        have hint : (q : ℤ) - (Y : ℤ) = m * (2 ^ L : ℤ) := by
          have hr : (q : ℝ) - (Y : ℝ) = (m : ℝ) * (2 ^ L : ℝ) := by
            have := (div_eq_iff h2L).mp (by push_cast at hdiv; exact hdiv); linarith
          exact_mod_cast hr
        have hqlt : q < 2 ^ L := Nat.mod_lt _ (by positivity)
        have hYlt : Y < 2 ^ L := ZMod.val_lt _
        have hm0 : m = 0 := by nlinarith
        subst hm0; omega
      have hgs := geom_sum_mul ζ (2 ^ L); rw [hζN, sub_self] at hgs
      rw [(mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hζne), mul_zero]
    rw [hzero, norm_zero, zero_pow two_ne_zero]
  rw [hsum0, Real.sqrt_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Guard-buffer condition for a guarded block of length `L = r + k` starting at `s`:
the `k`-bit guard window `((j.val / 2^(n - s - (r + k))) % 2^k)` stays at least `T` away from
`0` and `2^k`. -/
def GoodGuard (n s r k T : ℕ) (j : ZMod (2 ^ n)) : Prop :=
  let qlo := (j.val / 2 ^ (n - s - (r + k))) % 2 ^ k
  T ≤ qlo ∧ qlo + T < 2 ^ k

theorem goodGuard_iff (n s r k T : ℕ) (j : ZMod (2 ^ n)) :
    GoodGuard n s r k T j ↔
      T ≤ (j.val / 2 ^ (n - s - (r + k))) % 2 ^ k ∧
      (j.val / 2 ^ (n - s - (r + k))) % 2 ^ k + T < 2 ^ k := by rfl

/-- Guarded FPE block error bound: when `GoodGuard n s r k T j` holds with `T ≥ 2`, the block
error is at most `2 / √T`. -/
theorem norm_fpeBlockCircuit_guarded_le (n s r k T : ℕ) (hsrk : s + (r + k) ≤ n)
    (hT : 2 ≤ T) (a : Fin n → Bool) (j : ZMod (2 ^ n)) (hgood : GoodGuard n s r k T j) :
    ‖unitaryEquiv (fpeBlockCircuit n s (r + k) r (by omega) hsrk).matrix
          (meshedProd n (ket a) (fourierState n j)) -
        meshedProd n (ket (xorRange n s r j a)) (fourierState n j)‖ ≤
      2 / Real.sqrt T := by
  classical
  refine le_trans (norm_fpeBlockCircuit_sub_le_two_sqrt n s (r + k) r (by omega) hsrk a j) ?_
  rw [div_eq_mul_inv, ← Real.sqrt_inv]; gcongr
  let q : ℕ := (j.val / 2 ^ (n - s - (r + k))) % 2 ^ (r + k)
  let δ : ℝ := ((j.val % 2 ^ (n - s - (r + k)) : ℕ) : ℝ) / (2 ^ (n - s - (r + k)) : ℕ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.mod_lt j.val (by positivity)
  have hqmod : q % 2 ^ k = (j.val / 2 ^ (n - s - (r + k))) % 2 ^ k :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have htail := fpe_tail_sum_le (L := r + k) (g := k) (T := T) (q := q)
    (by omega) hT (Nat.mod_lt _ (by positivity)) (by rw [hqmod]; exact hgood.1)
    (by rw [hqmod]; exact hgood.2) hδ0 hδ1
  conv_rhs at htail => rw [one_div]
  refine le_trans (le_of_eq ?_) htail
  have hk_sub : r + k - r = k := by omega
  refine Finset.sum_bij (fun z _ => (bitsEquivZMod (r + k) (bitRev (r + k) z)).val) ?_ ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨ZMod.val_lt _, by
      have := (blockGoodOut_iff_div n s (r + k) r (by omega) hsrk j z).not.mp hz
      rwa [hk_sub] at this⟩
  · intro z₁ _ z₂ _ h
    exact (bitRev (r + k)).injective ((bitsEquivZMod (r + k)).injective (ZMod.val_injective _ h))
  · intro Y hY; simp only [Finset.mem_filter, Finset.mem_range] at hY
    let z : Fin (r + k) → Bool :=
      bitRev (r + k) ((bitsEquivZMod (r + k)).symm (Y : ZMod (2 ^ (r + k))))
    have hzval : (bitsEquivZMod (r + k) (bitRev (r + k) z)).val = Y := by
      dsimp only [z]
      rw [bitRev_involutive, Equiv.apply_symm_apply, ZMod.val_natCast_of_lt hY.1]
    exact ⟨z, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [blockGoodOut_iff_div, hk_sub, hzval]; exact hY.2, hzval⟩
  · intro z _; rw [blockEstVec_apply_geom n s (r + k) hsrk j z]

end

end Papers.arxiv_2504_20832
