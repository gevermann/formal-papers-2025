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

public import Papers.arxiv_2510_02041.SawtoothOscillatoryBound
public import Papers.arxiv_2510_02041.SecondDerivBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2510_02041.SecondDerivArithmetic
import Papers.arxiv_2510_02041.TailSum

/-!
# Second-Derivative van der Corput Exponential Sum Bound (Lemma 4.1)

This module formalizes Lemma 4.1 (`riemann-zeta.tex` lines 399–408) of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.lemma4_1`: second-derivative van der Corput exponential sum bound
  `‖∑_{n=N+1}^{N+L} exp(2π i f(n))‖ ≤ (1/5) (L/V + 1) (8 W^{1/2} + 15)`.

## Source correspondence

- `riemann-zeta.tex` Section 4.1, Lemma `\label{lemma4.1}` (Eq. `\label{89}`, lines 399–408):
  `lemma4_1`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Lemma 4.1: Second-derivative van der Corput exponential sum bound -/

private lemma exp_two_pi_mul_I_sub_int_mul (y : ℝ) (k : ℤ) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((y - (k : ℝ) * (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) := by
  have h1 : 2 * Real.pi * Complex.I * ((y - (k : ℝ) * (n : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (y : ℂ) +
        ((-(k * (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma euler_shift_exp_bound {u v r : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hr : 0 < r)
    {f f' f'' : ℝ → ℝ} (k : ℤ)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc u v, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Icc u v))
    (hg'_bound : ∀ x ∈ Icc u v, |f' x - (k : ℝ)| ≤ 1 / 2)
    (hf''_ge : ∀ x ∈ Icc u v, r ≤ f'' x) :
    ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      ‖∫ x in u..v, Complex.exp (2 * Real.pi * Complex.I * ((f x - (k : ℝ) * x : ℝ) : ℂ))‖ +
        (1 + 4 / Real.pi) := by
  let g : ℝ → ℝ := fun x ↦ f x - (k : ℝ) * x
  let g' : ℝ → ℝ := fun x ↦ f' x - (k : ℝ)
  let Φ : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))
  let Φ' : ℝ → ℂ := fun x ↦
    (2 * Real.pi * Complex.I * (g' x : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))
  have hg_deriv : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * z) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    exact (hf x hx).sub hd
  have hg'_deriv : ∀ x ∈ Icc u v, HasDerivAt g' (f'' x) x := fun x hx ↦
    (hf' x hx).sub_const (k : ℝ)
  have hΦ_deriv : ∀ x ∈ uIcc u v, HasDerivAt Φ (Φ' x) x := by
    intro x hx
    rw [uIcc_of_le huv] at hx
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * Complex.I * (g z : ℂ))
        (2 * Real.pi * Complex.I * (g' x : ℂ)) x :=
      (hg_deriv x hx).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    simpa [Φ, Φ', mul_comm] using hd.cexp
  have hΦ'_cont : ContinuousOn Φ' (uIcc u v) := by
    rw [uIcc_of_le huv]
    intro x hx
    exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (hg'_deriv x hx).continuousAt)).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hg_deriv x hx).continuousAt)))).continuousWithinAt
  have hsum_congr : (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Φ (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [Φ, g]
    exact (exp_two_pi_mul_I_sub_int_mul (f (n : ℝ)) k n).symm
  rw [hsum_congr, euler_summation_Ioc hu huv hΦ_deriv hΦ'_cont]
  have hsaw_u : |u - (⌊u⌋ : ℝ) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  have hsaw_v : |v - (⌊v⌋ : ℝ) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le v, Int.lt_floor_add_one v]
  have hnorm_Φ : ∀ x : ℝ, ‖Φ x‖ = 1 := fun x ↦ by
    have ha : 2 * Real.pi * Complex.I * (g x : ℂ) =
        ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [Φ]
    rw [ha, Complex.norm_exp_ofReal_mul_I]
  have hb_u : ‖((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ u‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_Φ, mul_one]
    exact hsaw_u
  have hb_v : ‖((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ v‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_Φ, mul_one]
    exact hsaw_v
  have hsaw_int : ‖∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ ≤ 4 / Real.pi := by
    have hcongr_i : (∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
        ∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * (g' x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [Φ']
      ring
    rw [hcongr_i]
    exact norm_integral_sawtooth_mul_deriv_exp_le huv hg_deriv hg'_deriv hf''_cont
      (fun x hx ↦ by dsimp [g']; simpa only [neg_div] using abs_le.mp (hg'_bound x hx))
      (fun x hx ↦ hr.le.trans (hf''_ge x hx))
  calc ‖(∫ x in u..v, Φ x) + ((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ u -
          ((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ v +
          ∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖
      ≤ ‖(∫ x in u..v, Φ x) + ((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ u -
            ((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ v‖ +
          ‖∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ := norm_add_le _ _
    _ ≤ ‖(∫ x in u..v, Φ x) + ((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ u‖ +
          ‖((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ v‖ +
          ‖∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖∫ x in u..v, Φ x‖ + ‖((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ u‖ +
          ‖((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ v‖ +
          ‖∫ x in u..v, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ‖∫ x in u..v, Φ x‖ + (1 + 4 / Real.pi) := by linarith

private lemma sum_Ioc_partition_nat {n : ℕ → ℝ} (M : ℕ) (hmono : ∀ j ≤ M, n j ≤ n (j + 1))
    (ψ : ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc ⌊n 0⌋₊ ⌊n (M + 1)⌋₊, ψ k) =
      ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ioc ⌊n j⌋₊ ⌊n (j + 1)⌋₊, ψ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega))]
    have hfl1 : ⌊n 0⌋₊ ≤ ⌊n (M + 1)⌋₊ := by
      refine Nat.floor_le_floor ?_
      clear ih
      induction M with
      | zero => exact hmono 0 (by omega)
      | succ M ih2 => exact (ih2 (fun j hj ↦ hmono j (by omega))).trans (hmono (M + 1) (by omega))
    have hfl2 : ⌊n (M + 1)⌋₊ ≤ ⌊n (M + 2)⌋₊ := Nat.floor_le_floor (hmono (M + 1) (by omega))
    have hset : Finset.Ioc ⌊n 0⌋₊ ⌊n (M + 2)⌋₊ =
        Finset.Ioc ⌊n 0⌋₊ ⌊n (M + 1)⌋₊ ∪ Finset.Ioc ⌊n (M + 1)⌋₊ ⌊n (M + 2)⌋₊ := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc ⌊n 0⌋₊ ⌊n (M + 1)⌋₊)
        (Finset.Ioc ⌊n (M + 1)⌋₊ ⌊n (M + 2)⌋₊) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ioc] at hk1 hk2; omega
    rw [hset, Finset.sum_union hdisj]

private lemma lemma4_1_small_var_algebra {η W : ℝ} (hη12 : η ≤ 1 / 2)
    (hηW : (64 / 25 : ℝ) ≤ (8 / 5 : ℝ) * η * W ^ (1 / 2 : ℝ)) :
    (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 16 / 5 + (15 / 2 : ℝ) * η ≤
      (1 / 5 : ℝ) * (η + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  have h_exp : (1 / 5 : ℝ) * (η + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
      (8 / 5 : ℝ) * η * W ^ (1 / 2 : ℝ) + 3 * η +
        (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 3 := by ring
  linarith

private lemma one_div_rpow_neg_half {W : ℝ} (hW : 0 < W) :
    (1 / W) ^ (-(1 / 2 : ℝ)) = W ^ (1 / 2 : ℝ) := by
  rw [one_div, Real.inv_rpow hW.le, ← Real.rpow_neg hW.le, neg_neg]

private lemma nat_endpoints_props (N L : ℕ) (hL : 1 ≤ L) :
    (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧ (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
      ((N + 1 : ℕ) : ℝ) ≤ ((N + L : ℕ) : ℝ) := by
  have ha_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨ha_ge1, zero_le_one.trans ha_ge1, Nat.cast_le.mpr (by omega)⟩

private lemma lemma4_1_pos_small_var (N L : ℕ) (hL : 1 ≤ L) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf''_lower : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), 1 / W ≤ f'' x)
    (hsmall : (L : ℝ) / V ≤ 1 / 2)
    (hf'_smono : StrictMonoOn f' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf'_diff_lt : f' ((N + L : ℕ) : ℝ) - f' ((N + 1 : ℕ) : ℝ) < (L : ℝ) / V)
    (hsplit_first : (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hfirst_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ))‖ = 1) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  obtain ⟨ha_ge1, ha_nn, hab⟩ := nat_endpoints_props N L hL
  have hW_pos : 0 < W := hV.trans hVW
  have hr_pos : 0 < 1 / W := one_div_pos.mpr hW_pos
  have hr_rpow : (1 / W) ^ (-(1 / 2 : ℝ)) = W ^ (1 / 2 : ℝ) := one_div_rpow_neg_half hW_pos
  set η : ℝ := (L : ℝ) / V
  have hη0 : 0 ≤ η := by positivity
  let m₀ : ℝ := (f' a + f' b) / 2
  let k : ℤ := ⌊m₀ + 1 / 2⌋
  have hk_le : (k : ℝ) ≤ m₀ + 1 / 2 := Int.floor_le _
  have hk_gt : m₀ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_bound : ∀ x ∈ Icc a b, |f' x - (k : ℝ)| ≤ 1 / 2 + η / 2 := by
    intro x hx
    have h3 : f' a ≤ f' x := hf'_smono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1
    have h4 : f' x ≤ f' b := hf'_smono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2
    have hfb : f' b - f' a < η := hf'_diff_lt
    rw [abs_le]
    constructor
    · linarith [show m₀ = (f' a + f' b) / 2 from rfl]
    · linarith [show m₀ = (f' a + f' b) / 2 from rfl]
  let g : ℝ → ℝ := fun x ↦ f x - (k : ℝ) * x
  let g' : ℝ → ℝ := fun x ↦ f' x - (k : ℝ)
  let Φ : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))
  let Φ' : ℝ → ℂ := fun x ↦
    (2 * Real.pi * Complex.I * (g' x : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))
  have hg_deriv : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * z) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    exact (hf x hx).sub hd
  have hg'_deriv : ∀ x ∈ Icc a b, HasDerivAt g' (f'' x) x := fun x hx ↦
    (hf' x hx).sub_const (k : ℝ)
  have hΦ_deriv : ∀ x ∈ uIcc a b, HasDerivAt Φ (Φ' x) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * Complex.I * (g z : ℂ))
        (2 * Real.pi * Complex.I * (g' x : ℂ)) x :=
      (hg_deriv x hx).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    simpa [Φ, Φ', mul_comm] using hd.cexp
  have hΦ'_cont : ContinuousOn Φ' (uIcc a b) := by
    rw [uIcc_of_le hab]; intro x hx
    exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (hg'_deriv x hx).continuousAt)).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hg_deriv x hx).continuousAt)))).continuousWithinAt
  have hsum_congr : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Φ (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [Φ, g]
    exact (exp_two_pi_mul_I_sub_int_mul (f (n : ℝ)) k n).symm
  have hint := norm_integral_exp_two_pi_mul_I_le_of_second_deriv hab hr_pos
    hg_deriv hg'_deriv hf''_cont hf''_lower
  rw [hr_rpow] at hint
  have hsaw_int : ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ ≤
      11 / 5 + (15 / 2 : ℝ) * η := by
    have hcongr_i : (∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
        ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * (g' x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [Φ']
      ring
    rw [hcongr_i]
    exact norm_integral_sawtooth_mul_deriv_exp_le_eta hab hη0 hsmall hg_deriv hg'_deriv
      hf''_cont (fun x hx ↦ by dsimp [g']; exact abs_le.mp (hk_bound x hx))
      (fun x hx ↦ hr_pos.le.trans (hf''_lower x hx))
  have hΦa : Φ a = Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
    dsimp [Φ, g, a]
    exact exp_two_pi_mul_I_sub_int_mul (f ((N + 1 : ℕ) : ℝ)) k (N + 1)
  have ha_fl_int : (⌊a⌋ : ℝ) = a := by
    dsimp [a]
    exact_mod_cast Int.floor_natCast (N + 1)
  have hcancel_a : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
    rw [ha_fl_int, hΦa]
    push_cast
    ring
  have hb_a_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a‖ = 1 / 2 := by
    rw [hcancel_a, norm_mul, hfirst_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  have hb_b_norm : ‖((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b‖ ≤ 1 / 2 := by
    dsimp [Φ]
    have ha' : 2 * Real.pi * Complex.I * (g b : ℂ) =
        ((2 * Real.pi * g b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hfr0 : 0 ≤ Int.fract b := Int.fract_nonneg b
    have hfr1 : Int.fract b < 1 := Int.fract_lt_one b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha', Complex.norm_exp_ofReal_mul_I,
      mul_one, abs_le]
    constructor <;> linarith
  have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := by positivity
  by_cases hL_triv : (L : ℝ) ≤ (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 3
  · calc ‖∑ n ∈ Finset.Ioc N (N + L),
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc N (N + L),
            ‖Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ioc N (N + L), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have ha' : 2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ) =
              ((2 * Real.pi * f (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha', Complex.norm_exp_ofReal_mul_I]
      _ = (L : ℝ) := by simp
      _ ≤ (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 3 := hL_triv
      _ ≤ (1 / 5 : ℝ) * (η + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by nlinarith
  · push Not at hL_triv
    have hη_ge : ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) / W ≤ η := by
      calc ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) / W
          ≤ (L : ℝ) / W := div_le_div_of_nonneg_right (by linarith) hW_pos.le
        _ ≤ (L : ℝ) / V := div_le_div_of_nonneg_left (Nat.cast_nonneg L) hV hVW.le
    have hW_sq : W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) = W := by
      rw [← Real.rpow_add hW_pos]; norm_num
    have hηW : (64 / 25 : ℝ) ≤ (8 / 5 : ℝ) * η * W ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hη_ge
        (show 0 ≤ (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) by positivity)
      have h2 : ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) / W * ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) =
          64 / 25 := by
        calc ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) / W * ((8 / 5 : ℝ) * W ^ (1 / 2 : ℝ))
            = (64 / 25 : ℝ) * (W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ)) / W := by ring
          _ = (64 / 25 : ℝ) * W / W := by rw [hW_sq]
          _ = 64 / 25 := by field_simp [hW_pos.ne']
      linarith
    rw [hsplit_first, hsum_congr, euler_summation_Ioc ha_nn hab hΦ_deriv hΦ'_cont]
    have hrearr : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
        ((∫ x in a..b, Φ x) + ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a -
          ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b +
          ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x) =
        (∫ x in a..b, Φ x) +
        (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
          ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a) -
        ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b +
        ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x := by ring
    rw [hrearr]
    calc ‖(∫ x in a..b, Φ x) +
          (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a) -
          ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b +
          ∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖
        ≤ ‖(∫ x in a..b, Φ x) +
            (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
              ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a) -
            ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b‖ +
          ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ := norm_add_le _ _
      _ ≤ ‖(∫ x in a..b, Φ x) +
            (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
              ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a)‖ +
          ‖((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b‖ +
          ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖∫ x in a..b, Φ x‖ +
          ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ a‖ +
          ‖((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ b‖ +
          ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ' x‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + 16 / 5 + (15 / 2 : ℝ) * η := by linarith
      _ ≤ (1 / 5 : ℝ) * (η + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
            lemma4_1_small_var_algebra hsmall hηW

private lemma lemma4_1_pos_M1_small_x (N L : ℕ) (hL : 1 ≤ L) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf''_lower : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), 1 / W ≤ f'' x)
    (hx_lo : 1 / 2 < (L : ℝ) / V) (hx_hi : (L : ℝ) / V < 0.52)
    (hW_sqrt : (3.209 : ℝ) ≤ W ^ (1 / 2 : ℝ))
    (hf'_smono : StrictMonoOn f' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf'_diff_lt : f' ((N + L : ℕ) : ℝ) - f' ((N + 1 : ℕ) : ℝ) < (L : ℝ) / V)
    (hsplit_first : (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hfirst_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ))‖ = 1) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  obtain ⟨ha_ge1, ha_nn, hab⟩ := nat_endpoints_props N L hL
  have hW_pos : 0 < W := hV.trans hVW
  have hr_pos : 0 < 1 / W := one_div_pos.mpr hW_pos
  have hr_rpow : (1 / W) ^ (-(1 / 2 : ℝ)) = W ^ (1 / 2 : ℝ) := one_div_rpow_neg_half hW_pos
  let m₀ : ℝ := (f' a + f' b) / 2
  let k₀ : ℤ := ⌊m₀ + 1 / 2⌋
  have hk₀_le : (k₀ : ℝ) ≤ m₀ + 1 / 2 := Int.floor_le _
  have hk₀_gt : m₀ + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hfb_fa : f' b - f' a < 0.52 := hf'_diff_lt.trans hx_hi
  have hk₀_all : ∀ y ∈ Icc a b, -(0.76 : ℝ) ≤ f' y - (k₀ : ℝ) ∧ f' y - (k₀ : ℝ) ≤ 0.76 := by
    intro y hy
    have h1 : f' a ≤ f' y := hf'_smono.monotoneOn ⟨le_rfl, hab⟩ hy hy.1
    have h2 : f' y ≤ f' b := hf'_smono.monotoneOn hy ⟨hab, le_rfl⟩ hy.2
    dsimp [m₀] at hk₀_le hk₀_gt
    constructor <;> linarith only [h1, h2, hk₀_le, hk₀_gt, hfb_fa]
  let g₀ : ℝ → ℝ := fun y ↦ f y - (k₀ : ℝ) * y
  let g₀' : ℝ → ℝ := fun y ↦ f' y - (k₀ : ℝ)
  let Φ₀ : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (g₀ y : ℂ))
  let Φ₀' : ℝ → ℂ := fun y ↦
    (2 * Real.pi * Complex.I * (g₀' y : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (g₀ y : ℂ))
  have hg₀ : ∀ y ∈ Icc a b, HasDerivAt g₀ (g₀' y) y := fun y hy ↦
    (hf y hy).sub (by simpa using (hasDerivAt_id y).const_mul (k₀ : ℝ))
  have hg₀' : ∀ y ∈ Icc a b, HasDerivAt g₀' (f'' y) y := fun y hy ↦ (hf' y hy).sub_const _
  have hΦ₀ : ∀ y ∈ uIcc a b, HasDerivAt Φ₀ (Φ₀' y) y := by
    intro y hy; rw [uIcc_of_le hab] at hy
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * Complex.I * (g₀ z : ℂ))
        (2 * Real.pi * Complex.I * (g₀' y : ℂ)) y :=
      (hg₀ y hy).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    simpa [Φ₀, Φ₀', mul_comm] using hd.cexp
  have hΦ₀'_cont : ContinuousOn Φ₀' (uIcc a b) := by
    rw [uIcc_of_le hab]; intro y hy
    exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (hg₀' y hy).continuousAt)).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hg₀ y hy).continuousAt)))).continuousWithinAt
  have hsum_congr : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Φ₀ (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [Φ₀, g₀]
    exact (exp_two_pi_mul_I_sub_int_mul (f (n : ℝ)) k₀ n).symm
  have hint := norm_integral_exp_two_pi_mul_I_le_of_second_deriv hab hr_pos
    hg₀ hg₀' hf''_cont hf''_lower
  rw [hr_rpow] at hint
  have hsaw_int : ‖∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y‖ ≤ 6.01 := by
    have hcongr_i : (∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y) =
        ∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * (g₀' y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (g₀ y : ℂ)) :=
      intervalIntegral.integral_congr fun y _ ↦ by dsimp [Φ₀']; ring
    rw [hcongr_i]
    exact norm_integral_sawtooth_mul_deriv_exp_le_three_quarters hab hg₀ hg₀' hf''_cont
      (fun y hy ↦ by dsimp [g₀']; exact hk₀_all y hy)
      (fun y hy ↦ hr_pos.le.trans (hf''_lower y hy))
  have hΦ₀a : Φ₀ a = Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
    dsimp [Φ₀, g₀, a]
    exact exp_two_pi_mul_I_sub_int_mul (f ((N + 1 : ℕ) : ℝ)) k₀ (N + 1)
  have ha_fl_int : (⌊a⌋ : ℝ) = a := by
    dsimp [a]; exact_mod_cast Int.floor_natCast (N + 1)
  have hcancel_a : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
    rw [ha_fl_int, hΦ₀a]; push_cast; ring
  have hb_a_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a‖ = 1 / 2 := by
    rw [hcancel_a, norm_mul, hfirst_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  have hb_b_norm : ‖((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ b‖ ≤ 1 / 2 := by
    dsimp [Φ₀]
    have ha' : 2 * Real.pi * Complex.I * (g₀ b : ℂ) =
        ((2 * Real.pi * g₀ b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hfr0 : 0 ≤ Int.fract b := Int.fract_nonneg b
    have hfr1 : Int.fract b < 1 := Int.fract_lt_one b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha', Complex.norm_exp_ofReal_mul_I,
      mul_one, abs_le]
    constructor <;> linarith only [hfr0, hfr1]
  rw [hsplit_first, hsum_congr, euler_summation_Ioc ha_nn hab hΦ₀ hΦ₀'_cont]
  have hrearr : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ((∫ y in a..b, Φ₀ y) + ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a -
        ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ b +
        ∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y) =
      (∫ y in a..b, Φ₀ y) +
      (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
        ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a) -
      ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ b +
      ∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y := by ring
  rw [hrearr]
  have htri : ‖(∫ y in a..b, Φ₀ y) +
        (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
          ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a) -
        ((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ b +
        ∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y‖ ≤
      ‖∫ y in a..b, Φ₀ y‖ +
      ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
        ((a - (⌊a⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ a‖ +
      ‖((b - (⌊b⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀ b‖ +
      ‖∫ y in a..b, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ₀' y‖ :=
    (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  set x : ℝ := (L : ℝ) / V
  have h1 : ((8 / 5 : ℝ) * x) * (3.209 : ℝ) ≤ ((8 / 5 : ℝ) * x) * W ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hW_sqrt (by linarith only [hx_lo])
  have h_exp : (1 / 5 : ℝ) * (x + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
      (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) + (8 / 5 : ℝ) * x * W ^ (1 / 2 : ℝ) + 3 * x + 3 := by ring
  linarith only [htri, hint, hb_a_norm, hb_b_norm, hsaw_int, h1, h_exp, hx_lo]

private lemma lemma4_1_pos_M2_small_x (N L M : ℕ) (K₁ K₂ : ℤ) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' : ℝ → ℝ}
    (hf'_lip : ∀ u v : ℝ, u ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ) →
      v ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ) → u ≤ v → f' v - f' u ≤ 1 / V * (v - u))
    (hf'_diff_lt : f' ((N + L : ℕ) : ℝ) - f' ((N + 1 : ℕ) : ℝ) < (L : ℝ) / V)
    (hK₁_gt : f' ((N + 1 : ℕ) : ℝ) + 1 / 2 < (K₁ : ℝ) + 1)
    (hK₂_le : (K₂ : ℝ) ≤ f' ((N + L : ℕ) : ℝ) + 1 / 2)
    (hM_real : (M : ℝ) = (K₂ : ℝ) - (K₁ : ℝ))
    (hpi4_le : 1 + 4 / Real.pi ≤ 2.274)
    (hsplit_first : (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hfirst_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ))‖ = 1)
    (p : ℕ → ℝ) (hp0 : p 0 = ((N + 1 : ℕ) : ℝ)) (hpM1 : p (M + 1) = ((N + L : ℕ) : ℝ))
    (hp_mem : ∀ j ≤ M + 1, p j ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ))
    (hp_deriv : ∀ j < M, f' (p (j + 1)) = (K₁ : ℝ) + (j : ℝ) + 1 / 2)
    (hp_mono : ∀ j ≤ M, p j ≤ p (j + 1))
    (hpart : (∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        ∑ j ∈ Finset.range (M + 1), ∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hinterval_bound : ∀ j ∈ Finset.range (M + 1),
        ‖∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
          (if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
              (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
            ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi))
    (hhalf_eq_of_pos : 1 ≤ M → (∑ j ∈ Finset.range (M + 1),
        if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
           (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
        (if (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ) then (1 : ℝ) else 2) + 2 * ((M : ℝ) - 1) +
          (if f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ) then (1 : ℝ) else 2))
    (hmain_sum : ‖∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
        (∑ j ∈ Finset.range (M + 1),
          if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
             (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
          ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + ((M : ℝ) + 1) * (1 + 4 / Real.pi))
    (htriv_seg : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤ v - u + 1)
    (ha_nn : 0 ≤ ((N + 1 : ℕ) : ℝ))
    (hba_eq : ((N + L : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = (L : ℝ) - 1)
    (hM2 : M = 2) (hx1095 : (L : ℝ) / V < 1.095) (hW_sqrt13 : (3.605 : ℝ) ≤ W ^ (1 / 2 : ℝ)) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  let halfCount : ℝ := ∑ j ∈ Finset.range (M + 1),
    if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2
  change 1 ≤ M → halfCount = _ at hhalf_eq_of_pos
  change _ ≤ halfCount * _ + _ at hmain_sum
  have hMr : (M : ℝ) = 2 := by exact_mod_cast hM2
  have hx_gt1 : 1 < (L : ℝ) / V := by
    linarith only [hM_real, hMr, hK₁_gt, hK₂_le, hf'_diff_lt]
  set sW : ℝ := W ^ (1 / 2 : ℝ)
  have hsW_pos : 0 < sW := by linarith only [hW_sqrt13]
  have hsW_sq : sW * sW = W := by
    dsimp [sW]; rw [← Real.sqrt_eq_rpow]; exact Real.mul_self_sqrt (hV.trans hVW).le
  by_cases hx_sw : 1 + 1 / sW ≤ (L : ℝ) / V
  · have hboth : (K₁ : ℝ) ≤ f' a ∧ f' b ≤ (K₂ : ℝ) := by
      constructor
      · by_contra hna; push Not at hna
        linarith only [hM_real, hMr, hK₂_le, hf'_diff_lt, hx1095, hna]
      · by_contra hnb; push Not at hnb
        linarith only [hM_real, hMr, hK₁_gt, hf'_diff_lt, hx1095, hnb]
    have hhc4 : halfCount ≤ 4 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hboth with ⟨ha1, hb1⟩
      dsimp [a, b] at ha1 hb1
      split_ifs; norm_num
    rw [hMr] at hmain_sum
    have h1 : halfCount * ((4 / 5 : ℝ) * sW) ≤ 4 * ((4 / 5 : ℝ) * sW) :=
      mul_le_mul_of_nonneg_right hhc4 (mul_nonneg (by norm_num) hsW_pos.le)
    have h2s : (1.6 : ℝ) ≤ (2 / sW) * ((4 / 5 : ℝ) * sW) := by
      have heq : (2 / sW) * ((4 / 5 : ℝ) * sW) = 1.6 := by field_simp [hsW_pos.ne']; norm_num
      linarith only [heq]
    have h2div : 2 / sW = 2 * (1 / sW) := by ring
    have h2x : (2 / sW) * ((4 / 5 : ℝ) * sW) ≤ (2 * ((L : ℝ) / V) - 2) * ((4 / 5 : ℝ) * sW) :=
      mul_le_mul_of_nonneg_right (by linarith only [hx_sw, h2div])
        (mul_nonneg (by norm_num) hsW_pos.le)
    have h_lin : 4 * ((4 / 5 : ℝ) * sW) =
        2 * ((L : ℝ) / V + 1) * ((4 / 5 : ℝ) * sW) -
          (2 * ((L : ℝ) / V) - 2) * ((4 / 5 : ℝ) * sW) := by ring
    have h_exp : (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * sW + 15) =
        2 * ((L : ℝ) / V + 1) * ((4 / 5 : ℝ) * sW) + 3 * ((L : ℝ) / V + 1) := by ring
    linarith only [hmain_sum, hpi4_le, h1, h2s, h2x, h_lin, h_exp, hx_gt1]
  push Not at hx_sw
  have hL_lt : (L : ℝ) < V + sW := by
    have hmul : V * ((L : ℝ) / V) < V * (1 + 1 / sW) := mul_lt_mul_of_pos_left hx_sw hV
    have h1 : V * ((L : ℝ) / V) = (L : ℝ) := by field_simp [hV.ne']
    have hV_lt_sW2 : V < sW * sW := by rw [hsW_sq]; exact hVW
    have h2 : V * (1 + 1 / sW) ≤ V + sW := by
      have hlt : V * (1 / sW) < (sW * sW) * (1 / sW) :=
        mul_lt_mul_of_pos_right hV_lt_sW2 (by positivity)
      have heq : (sW * sW) * (1 / sW) = sW := by field_simp [hsW_pos.ne']
      linarith only [hlt, heq]
    linarith only [hmul, h1, h2]
  have hgap1 : V ≤ p 2 - p 1 := by
    have hlip := hf'_lip (p 1) (p 2) (hp_mem 1 (by omega)) (hp_mem 2 (by omega))
      (hp_mono 1 (by omega))
    have h1 : f' (p 2) - f' (p 1) = 1 := by
      rw [hp_deriv 1 (by omega), hp_deriv 0 (by omega)]; push_cast; ring
    rw [h1, one_div_mul_eq_div, le_div_iff₀ hV] at hlip; linarith only [hlip]
  have hp3_eq : p 3 = b := by dsimp [b]; rw [← hpM1, hM2]
  have hb0 := htriv_seg (p 0) (p 1) (ha_nn.trans (hp_mem 0 (by omega)).1) (hp_mono 0 (by omega))
  have hb2 := htriv_seg (p 2) (p 3) (ha_nn.trans (hp_mem 2 (by omega)).1)
    (by rw [show (3 : ℕ) = 2 + 1 from rfl]; exact hp_mono 2 (by omega))
  have hb1 : ‖∑ n ∈ Finset.Ioc ⌊p 1⌋₊ ⌊p 2⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      2 * ((4 / 5 : ℝ) * sW) + (1 + 4 / Real.pi) := by
    refine (hinterval_bound 1 (Finset.mem_range.mpr (by omega))).trans ?_
    split_ifs <;> linarith only [hsW_pos]
  have h3sum : (∑ j ∈ Finset.range (M + 1), ∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      (∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p 1⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊p 1⌋₊ ⌊p 2⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊p 2⌋₊ ⌊p 3⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) := by
    rw [hM2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have htri : ‖∑ n ∈ Finset.Ioc N (N + L),
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      1 + (p 1 - p 0 + 1) + (2 * ((4 / 5 : ℝ) * sW) + (1 + 4 / Real.pi)) +
        (p 3 - p 2 + 1) := by
    rw [hsplit_first, hpart, h3sum]
    refine ((norm_add_le _ _).trans
      (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))).trans ?_
    linarith only [hfirst_norm, hb0, hb1, hb2]
  have h_exp1 : (1 / 5 : ℝ) * (1 + 1) * (8 * sW + 15) ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * sW + 15) :=
    mul_le_mul_of_nonneg_right (by linarith only [hx_gt1]) (by positivity)
  linarith only [htri, hp0, hp3_eq, hba_eq, hgap1, hL_lt, hpi4_le, hW_sqrt13, h_exp1]

private lemma lemma4_1_pos_M3_small_x (N L M : ℕ) (K₁ K₂ : ℤ) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' : ℝ → ℝ}
    (hf'_lip : ∀ u v : ℝ, u ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ) →
      v ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ) → u ≤ v → f' v - f' u ≤ 1 / V * (v - u))
    (hf'_diff_lt : f' ((N + L : ℕ) : ℝ) - f' ((N + 1 : ℕ) : ℝ) < (L : ℝ) / V)
    (hK₁_gt : f' ((N + 1 : ℕ) : ℝ) + 1 / 2 < (K₁ : ℝ) + 1)
    (hK₂_le : (K₂ : ℝ) ≤ f' ((N + L : ℕ) : ℝ) + 1 / 2)
    (hM_real : (M : ℝ) = (K₂ : ℝ) - (K₁ : ℝ))
    (hpi4_le : 1 + 4 / Real.pi ≤ 2.274)
    (hsplit_first : (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hfirst_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f ((N + 1 : ℕ) : ℝ) : ℂ))‖ = 1)
    (p : ℕ → ℝ) (hp0 : p 0 = ((N + 1 : ℕ) : ℝ)) (hpM1 : p (M + 1) = ((N + L : ℕ) : ℝ))
    (hp_mem : ∀ j ≤ M + 1, p j ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ))
    (hp_deriv : ∀ j < M, f' (p (j + 1)) = (K₁ : ℝ) + (j : ℝ) + 1 / 2)
    (hp_mono : ∀ j ≤ M, p j ≤ p (j + 1))
    (hpart : (∑ n ∈ Finset.Ioc ⌊((N + 1 : ℕ) : ℝ)⌋₊ ⌊((N + L : ℕ) : ℝ)⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
        ∑ j ∈ Finset.range (M + 1), ∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))
    (hinterval_bound : ∀ j ∈ Finset.range (M + 1),
        ‖∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
          (if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
              (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
            ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi))
    (hhalf_eq_of_pos : 1 ≤ M → (∑ j ∈ Finset.range (M + 1),
        if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
           (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
        (if (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ) then (1 : ℝ) else 2) + 2 * ((M : ℝ) - 1) +
          (if f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ) then (1 : ℝ) else 2))
    (hmain_sum : ‖∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
        (∑ j ∈ Finset.range (M + 1),
          if (j = 0 ∧ (K₁ : ℝ) ≤ f' ((N + 1 : ℕ) : ℝ)) ∨
             (j = M ∧ f' ((N + L : ℕ) : ℝ) ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
          ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + ((M : ℝ) + 1) * (1 + 4 / Real.pi))
    (htriv_seg : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤ v - u + 1)
    (ha_nn : 0 ≤ ((N + 1 : ℕ) : ℝ))
    (hba_eq : ((N + L : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = (L : ℝ) - 1)
    (hM3 : M = 3) (hx205 : (L : ℝ) / V < 2.05) (hW_sqrt12 : (3.464 : ℝ) ≤ W ^ (1 / 2 : ℝ)) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  let halfCount : ℝ := ∑ j ∈ Finset.range (M + 1),
    if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2
  change 1 ≤ M → halfCount = _ at hhalf_eq_of_pos
  change _ ≤ halfCount * _ + _ at hmain_sum
  have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hV.trans hVW).le _
  have hMr : (M : ℝ) = 3 := by exact_mod_cast hM3
  have hx_gt2 : 2 < (L : ℝ) / V := by
    linarith only [hM_real, hMr, hK₁_gt, hK₂_le, hf'_diff_lt]
  set sV : ℝ := V ^ (1 / 2 : ℝ)
  have hsV_pos : 0 < sV := Real.rpow_pos_of_pos hV _
  have hsV_le_W : sV ≤ W ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hV.le hVW.le (by norm_num)
  have hsV_sq : sV * sV = V := by
    dsimp [sV]; rw [← Real.sqrt_eq_rpow]; exact Real.mul_self_sqrt hV.le
  by_cases hx_sv : 2 + 1 / sV ≤ (L : ℝ) / V
  · have hboth : (K₁ : ℝ) ≤ f' a ∧ f' b ≤ (K₂ : ℝ) := by
      constructor
      · by_contra hna; push Not at hna
        linarith only [hM_real, hMr, hK₂_le, hf'_diff_lt, hx205, hna]
      · by_contra hnb; push Not at hnb
        linarith only [hM_real, hMr, hK₁_gt, hf'_diff_lt, hx205, hnb]
    have hhc6 : halfCount ≤ 6 := by
      rw [hhalf_eq_of_pos (by omega), hMr]
      rcases hboth with ⟨ha1, hb1⟩
      dsimp [a, b] at ha1 hb1
      split_ifs; norm_num
    rw [hMr] at hmain_sum
    have h1 : halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤ 6 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hhc6 (mul_nonneg (by norm_num) hW_nn)
    have h2s : (1.6 : ℝ) ≤ (2 / sV) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) := by
      have hle : (2 / sV) * ((4 / 5 : ℝ) * sV) ≤ (2 / sV) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsV_le_W (by norm_num))
          (by positivity)
      have heq : (2 / sV) * ((4 / 5 : ℝ) * sV) = 1.6 := by field_simp [hsV_pos.ne']; norm_num
      linarith only [hle, heq]
    have h2div : 2 / sV = 2 * (1 / sV) := by ring
    have h2x : (2 / sV) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) ≤
        (2 * ((L : ℝ) / V) - 4) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hx_sv, h2div])
        (mul_nonneg (by norm_num) hW_nn)
    have h_lin : 6 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) =
        2 * ((L : ℝ) / V + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) -
          (2 * ((L : ℝ) / V) - 4) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) := by ring
    have h_exp : (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) =
        2 * ((L : ℝ) / V + 1) * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) +
          3 * ((L : ℝ) / V + 1) := by ring
    linarith only [hmain_sum, hpi4_le, h1, h2s, h2x, h_lin, h_exp, hx_gt2]
  push Not at hx_sv
  have hL_lt : (L : ℝ) < 2 * V + sV := by
    have hmul : V * ((L : ℝ) / V) < V * (2 + 1 / sV) := mul_lt_mul_of_pos_left hx_sv hV
    have h1 : V * ((L : ℝ) / V) = (L : ℝ) := by field_simp [hV.ne']
    have h2 : V * (2 + 1 / sV) = 2 * V + sV := by
      calc V * (2 + 1 / sV) = 2 * V + (sV * sV) * (1 / sV) := by rw [← hsV_sq]; ring
        _ = 2 * V + sV := by field_simp [hsV_pos.ne']
    linarith only [hmul, h1, h2]
  have hgap1 : V ≤ p 2 - p 1 := by
    have hlip := hf'_lip (p 1) (p 2) (hp_mem 1 (by omega)) (hp_mem 2 (by omega))
      (hp_mono 1 (by omega))
    have h1 : f' (p 2) - f' (p 1) = 1 := by
      rw [hp_deriv 1 (by omega), hp_deriv 0 (by omega)]; push_cast; ring
    rw [h1, one_div_mul_eq_div, le_div_iff₀ hV] at hlip; linarith only [hlip]
  have hgap2 : V ≤ p 3 - p 2 := by
    have hlip := hf'_lip (p 2) (p 3) (hp_mem 2 (by omega)) (hp_mem 3 (by omega))
      (hp_mono 2 (by omega))
    have h1 : f' (p 3) - f' (p 2) = 1 := by
      rw [hp_deriv 2 (by omega), hp_deriv 1 (by omega)]; push_cast; ring
    rw [h1, one_div_mul_eq_div, le_div_iff₀ hV] at hlip; linarith only [hlip]
  have hp4_eq : p 4 = b := by dsimp [b]; rw [← hpM1, hM3]
  have hb0 := htriv_seg (p 0) (p 1) (ha_nn.trans (hp_mem 0 (by omega)).1) (hp_mono 0 (by omega))
  have hb3 := htriv_seg (p 3) (p 4) (ha_nn.trans (hp_mem 3 (by omega)).1)
    (by rw [show (4 : ℕ) = 3 + 1 from rfl]; exact hp_mono 3 (by omega))
  have hb1 : ‖∑ n ∈ Finset.Ioc ⌊p 1⌋₊ ⌊p 2⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      2 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi) := by
    refine (hinterval_bound 1 (Finset.mem_range.mpr (by omega))).trans ?_
    split_ifs <;> linarith only [hW_nn]
  have hb2 : ‖∑ n ∈ Finset.Ioc ⌊p 2⌋₊ ⌊p 3⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      2 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi) := by
    refine (hinterval_bound 2 (Finset.mem_range.mpr (by omega))).trans ?_
    split_ifs <;> linarith only [hW_nn]
  have h4sum : (∑ j ∈ Finset.range (M + 1), ∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      (∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p 1⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊p 1⌋₊ ⌊p 2⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊p 2⌋₊ ⌊p 3⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
      (∑ n ∈ Finset.Ioc ⌊p 3⌋₊ ⌊p 4⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) := by
    rw [hM3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have htri : ‖∑ n ∈ Finset.Ioc N (N + L),
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      1 + (p 1 - p 0 + 1) + (2 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi)) +
        (2 * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi)) + (p 4 - p 3 + 1) := by
    rw [hsplit_first, hpart, h4sum]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)))).trans ?_
    linarith only [hfirst_norm, hb0, hb1, hb2, hb3]
  have h_exp2 : (1 / 5 : ℝ) * (2 + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
    mul_le_mul_of_nonneg_right (by linarith only [hx_gt2]) (by positivity)
  linarith only [htri, hp0, hp4_eq, hba_eq, hgap1, hgap2, hL_lt, hsV_le_W, hpi4_le,
    hW_sqrt12, h_exp2]

private lemma lemma4_1_pos (N L : ℕ) (hL : 1 ≤ L) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf''_lower : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), 1 / W ≤ f'' x)
    (hf''_upper : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), f'' x ≤ 1 / V) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  obtain ⟨ha_ge1, ha_nn, hab⟩ := nat_endpoints_props N L hL
  have hba_eq : b - a = (L : ℝ) - 1 := by dsimp [a, b]; push_cast; ring
  have hW_pos : 0 < W := hV.trans hVW
  have hr_pos : 0 < 1 / W := one_div_pos.mpr hW_pos
  have hr_rpow : (1 / W) ^ (-(1 / 2 : ℝ)) = W ^ (1 / 2 : ℝ) := one_div_rpow_neg_half hW_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_bound : 4 / Real.pi ≤ 4 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
  have hsplit_first : (∑ n ∈ Finset.Ioc N (N + L),
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)) := by
    have ha_fl : ⌊a⌋₊ = N + 1 := Nat.floor_natCast (N + 1)
    have hb_fl : ⌊b⌋₊ = N + L := Nat.floor_natCast (N + L)
    rw [ha_fl, hb_fl]
    have hIoc : Finset.Ioc N (N + L) = insert (N + 1) (Finset.Ioc (N + 1) (N + L)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp)]
  have hfirst_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ))‖ = 1 := by
    have ha' : 2 * Real.pi * Complex.I * (f a : ℂ) =
        ((2 * Real.pi * f a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha', Complex.norm_exp_ofReal_mul_I]
  have hf'_cont : ContinuousOn f' (Icc a b) := fun x hx ↦
    (hf' x hx).continuousAt.continuousWithinAt
  have hf'_smono : StrictMonoOn f' (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hf'_cont
      (fun x hx ↦ by
        rw [(hf' x (interior_subset hx)).deriv]
        exact hr_pos.trans_le (hf''_lower x (interior_subset hx)))
  have hf'_lip : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      f' v - f' u ≤ (1 / V) * (v - u) := by
    intro u v hu hv huv
    have hsub : Icc u v ⊆ Icc a b := fun z hz ↦ ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'')
      (C := 1 / V)
      (fun z hz ↦ (hf' z (hsub hz)).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hr_pos.le.trans (hf''_lower z (hsub hz)))]
        exact hf''_upper z (hsub hz))
      (convex_Icc u v) ⟨huv, le_rfl⟩ ⟨le_rfl, huv⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)] at hmvt
    rw [abs_sub_comm] at hmvt
    exact (le_abs_self _).trans hmvt
  have hf'_diff_lt : f' b - f' a < (L : ℝ) / V := by
    have h1 := hf'_lip a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    rw [hba_eq, one_div_mul_eq_div] at h1
    have h2 : ((L : ℝ) - 1) / V < (L : ℝ) / V :=
      div_lt_div_of_pos_right (sub_one_lt (L : ℝ)) hV
    linarith
  by_cases hsmall : (L : ℝ) / V ≤ 1 / 2
  · exact lemma4_1_pos_small_var N L hL hV hVW hf hf' hf''_cont hf''_lower
      hsmall hf'_smono hf'_diff_lt hsplit_first hfirst_norm
  push Not at hsmall
  set K₁ : ℤ := ⌊f' a + 1 / 2⌋
  set K₂ : ℤ := ⌊f' b + 1 / 2⌋
  have hK₁_le : (K₁ : ℝ) ≤ f' a + 1 / 2 := Int.floor_le _
  have hK₁_gt : f' a + 1 / 2 < (K₁ : ℝ) + 1 := Int.lt_floor_add_one _
  have hK₂_le : (K₂ : ℝ) ≤ f' b + 1 / 2 := Int.floor_le _
  have hK₂_gt : f' b + 1 / 2 < (K₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hfa_le_fb : f' a ≤ f' b := hf'_smono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hK₁_le_K₂ : K₁ ≤ K₂ := Int.floor_mono (by linarith only [hfa_le_fb])
  set M : ℕ := (K₂ - K₁).toNat
  have hM_cast : (M : ℤ) = K₂ - K₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hK₁_le_K₂)
  have hM_real : (M : ℝ) = (K₂ : ℝ) - (K₁ : ℝ) := by exact_mod_cast hM_cast
  have hcut_ex : ∀ j : ℕ, j < M → ∃ c ∈ Icc a b, f' c = (K₁ : ℝ) + (j : ℝ) + 1 / 2 := by
    intro j hj
    have hj_ge : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_le : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj
    refine intermediate_value_Icc hab hf'_cont ⟨?_, ?_⟩
    · linarith only [hK₁_gt, hj_ge]
    · linarith only [hj_le, hM_real, hK₂_le]
  choose cut hcut_mem hcut_eq using hcut_ex
  let p : ℕ → ℝ := fun j ↦
    if hj0 : j = 0 then a
    else if hj : j - 1 < M then cut (j - 1) hj
    else b
  have hp0 : p 0 = a := dite_eq_left (rfl : (0 : ℕ) = 0)
  have hpM1 : p (M + 1) = b := by
    have hne : M + 1 ≠ 0 := Nat.succ_ne_zero M
    have hlt : ¬ (M + 1 - 1 < M) := by omega
    exact (dite_eq_right hne).trans (dite_eq_right hlt)
  have hp_mem : ∀ j ≤ M + 1, p j ∈ Icc a b := by
    intro j _
    by_cases hj0 : j = 0
    · rw [show p j = a from dite_eq_left hj0]
      exact ⟨le_rfl, hab⟩
    · by_cases hj1 : j - 1 < M
      · have hpj : p j = cut (j - 1) hj1 :=
          (dite_eq_right hj0).trans (dite_eq_left hj1)
        rw [hpj]
        exact hcut_mem (j - 1) hj1
      · have hpj : p j = b :=
          (dite_eq_right hj0).trans (dite_eq_right hj1)
        rw [hpj]
        exact ⟨hab, le_rfl⟩
  have hp_deriv : ∀ j : ℕ, j < M → f' (p (j + 1)) = (K₁ : ℝ) + (j : ℝ) + 1 / 2 := by
    intro j hj
    have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
    have hlt : j + 1 - 1 < M := by omega
    have hpj1 : p (j + 1) = cut j hj := by
      have h1 : p (j + 1) = cut (j + 1 - 1) hlt :=
        (dite_eq_right hne).trans (dite_eq_left hlt)
      rw [h1]
      congr 1
    rw [hpj1]
    exact hcut_eq j hj
  have hp_mono : ∀ j ≤ M, p j ≤ p (j + 1) := by
    intro j hj
    by_cases hM0 : M = 0
    · have hj0 : j = 0 := by omega
      subst hj0
      have hp1 : p (0 + 1) = b := by simpa [hM0] using hpM1
      rw [hp0, hp1]
      exact hab
    by_cases hj0 : j = 0
    · subst hj0
      rw [← hf'_smono.le_iff_le (hp_mem 0 (by omega)) (hp_mem 1 (by omega)),
        hp0, hp_deriv 0 (by omega)]
      simp only [Nat.cast_zero, add_zero]
      linarith
    by_cases hjM : j = M
    · rw [hjM, ← hf'_smono.le_iff_le (hp_mem M (by omega)) (hp_mem (M + 1) (by omega)),
        hpM1, show M = (M - 1) + 1 by omega, hp_deriv (M - 1) (by omega)]
      have hm1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; ring
      rw [hm1]
      linarith
    have hj_lt : j < M := by omega
    rw [← hf'_smono.le_iff_le (hp_mem j (by omega)) (hp_mem (j + 1) (by omega)),
      show j = (j - 1) + 1 by omega, hp_deriv (j - 1) (by omega),
      show (j - 1) + 1 + 1 = j + 1 by omega, hp_deriv j hj_lt]
    have hm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
    rw [hm1]
    linarith
  let kval : ℕ → ℤ := fun j ↦ K₁ + (j : ℤ)
  have hsub_bound : ∀ j ∈ Finset.range (M + 1),
      |f' (p j) - (kval j : ℝ)| ≤ 1 / 2 ∧ |f' (p (j + 1)) - (kval j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp [kval]
    push_cast
    constructor
    · by_cases hj0 : j = 0
      · subst hj0; rw [hp0]; simp only [Nat.cast_zero, add_zero]
        rw [abs_le, ← neg_div]; constructor <;> linarith
      · have hj_eq : (j - 1) + 1 = j := by omega
        have hp_eq : p ((j - 1) + 1) = p j := by rw [hj_eq]
        rw [← hp_eq, hp_deriv (j - 1) (by omega)]
        have hm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
        rw [hm1, abs_le, ← neg_div]; constructor <;> linarith
    · by_cases hjM : j = M
      · rw [hjM, hpM1, abs_le, ← neg_div]; constructor <;> linarith
      · rw [hp_deriv j (by omega), abs_le, ← neg_div]; constructor <;> linarith
  have hinterval_bound : ∀ j ∈ Finset.range (M + 1),
      ‖∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
        (if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then 1 else 2) *
          ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hmem1 := hp_mem j (by omega)
    have hmem2 := hp_mem (j + 1) (by omega)
    have hpj_le := hp_mono j (by omega)
    have hsub_icc : Icc (p j) (p (j + 1)) ⊆ Icc a b := fun z hz ↦
      ⟨hmem1.1.trans hz.1, hz.2.trans hmem2.2⟩
    have hk_all : ∀ x ∈ Icc (p j) (p (j + 1)), |f' x - (kval j : ℝ)| ≤ 1 / 2 := by
      intro x hx
      have h1 : f' (p j) ≤ f' x := hf'_smono.monotoneOn hmem1 (hsub_icc hx) hx.1
      have h2 : f' x ≤ f' (p (j + 1)) := hf'_smono.monotoneOn (hsub_icc hx) hmem2 hx.2
      obtain ⟨hb1, hb2⟩ := hsub_bound j (Finset.mem_range.mpr hj)
      rw [abs_le, ← neg_div] at hb1 hb2 ⊢
      constructor <;> linarith
    have heul := euler_shift_exp_bound (ha_nn.trans hmem1.1) hpj_le hr_pos (kval j)
      (fun x hx ↦ hf x (hsub_icc hx)) (fun x hx ↦ hf' x (hsub_icc hx))
      (hf''_cont.mono hsub_icc) hk_all (fun x hx ↦ hf''_lower x (hsub_icc hx))
    have hint_two := norm_integral_exp_two_pi_mul_I_le_of_second_deriv hpj_le hr_pos
      (g := fun x ↦ f x - (kval j : ℝ) * x) (g' := fun x ↦ f' x - (kval j : ℝ)) (g'' := f'')
      (fun x hx ↦ (hf x (hsub_icc hx)).sub
        (by simpa using (hasDerivAt_id x).const_mul (kval j : ℝ)))
      (fun x hx ↦ (hf' x (hsub_icc hx)).sub_const (kval j : ℝ))
      (hf''_cont.mono hsub_icc) (fun x hx ↦ hf''_lower x (hsub_icc hx))
    rw [hr_rpow] at hint_two
    split_ifs with hsingle
    · suffices hint_one : ‖∫ x in p j..p (j + 1),
          Complex.exp (2 * Real.pi * Complex.I *
            ((f x - (kval j : ℝ) * x : ℝ) : ℂ))‖ ≤ (4 / 5 : ℝ) * W ^ (1 / 2 : ℝ) by
        linarith
      rcases hsingle with ⟨rfl, hK₁a⟩ | ⟨rfl, hK₂b⟩
      · have h1 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg hpj_le hr_pos
          (g := fun x ↦ f x - (kval 0 : ℝ) * x) (g' := fun x ↦ f' x - (kval 0 : ℝ)) (g'' := f'')
          (fun x hx ↦ (hf x (hsub_icc hx)).sub
            (by simpa using (hasDerivAt_id x).const_mul (kval 0 : ℝ)))
          (fun x hx ↦ (hf' x (hsub_icc hx)).sub_const (kval 0 : ℝ))
          (hf''_cont.mono hsub_icc)
          (by dsimp [kval]; rw [hp0]; simp; linarith)
          (fun x hx ↦ hf''_lower x (hsub_icc hx))
        rwa [hr_rpow] at h1
      · have hmap : ∀ x ∈ Icc (p M) (p (M + 1)), p M + p (M + 1) - x ∈ Icc (p M) (p (M + 1)) :=
          fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hd_rev : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ p M + p (M + 1) - z) (-1) x := fun x ↦
          ((hasDerivAt_const x _).sub (hasDerivAt_id x)).congr_deriv (by ring)
        let gM : ℝ → ℝ := fun x ↦ f x - (kval M : ℝ) * x
        let gM' : ℝ → ℝ := fun x ↦ f' x - (kval M : ℝ)
        have h1 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg hpj_le hr_pos
          (g := fun x ↦ gM (p M + p (M + 1) - x))
          (g' := fun x ↦ -gM' (p M + p (M + 1) - x))
          (g'' := fun x ↦ f'' (p M + p (M + 1) - x))
          (fun x hx ↦ (((hf _ (hsub_icc (hmap x hx))).sub
            (by simpa using (hasDerivAt_id _).const_mul (kval M : ℝ))).comp x
              (hd_rev x)).congr_deriv (by ring))
          (fun x hx ↦ ((((hf' _ (hsub_icc (hmap x hx))).sub_const (kval M : ℝ)).comp x
            (hd_rev x)).neg).congr_deriv (by ring))
          (fun x hx ↦ (hf''_cont.mono hsub_icc _ (hmap x hx)).comp
            (hd_rev x).continuousAt.continuousWithinAt (fun z hz ↦ hmap z hz))
          (by
            dsimp [gM', kval]
            rw [add_sub_cancel_left, hpM1]
            push_cast
            linarith)
          (fun x hx ↦ hf''_lower _ (hsub_icc (hmap x hx)))
        have hcomp : (∫ x in p M..p (M + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((gM (p M + p (M + 1) - x) : ℝ) : ℂ))) =
            ∫ x in p M..p (M + 1), Complex.exp (2 * Real.pi * Complex.I * ((gM x : ℝ) : ℂ)) := by
          simpa [sub_sub_cancel_left, add_sub_cancel_right] using
            (intervalIntegral.integral_comp_sub_left
              (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((gM z : ℝ) : ℂ)))
              (p M + p (M + 1)) (a := p M) (b := p (M + 1)))
        rw [hcomp, hr_rpow] at h1
        exact h1
    · dsimp [kval] at hint_two heul
      have h1 : ‖∫ x in p j..p (j + 1),
          Complex.exp (2 * Real.pi * Complex.I *
            ((f x - (K₁ + (j : ℤ) : ℝ) * x : ℝ) : ℂ))‖ ≤
          (8 / 5 : ℝ) * W ^ (1 / 2 : ℝ) := by
        simpa [kval] using hint_two
      have h2 : ‖∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
          ‖∫ x in p j..p (j + 1),
            Complex.exp (2 * Real.pi * Complex.I *
              ((f x - (K₁ + (j : ℤ) : ℝ) * x : ℝ) : ℂ))‖ + (1 + 4 / Real.pi) := by
        simpa [kval] using heul
      linarith
  have hpart : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      ∑ j ∈ Finset.range (M + 1), ∑ n ∈ Finset.Ioc ⌊p j⌋₊ ⌊p (j + 1)⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)) := by
    have h0' : ⌊a⌋₊ = ⌊p 0⌋₊ := by rw [hp0]
    have hM' : ⌊b⌋₊ = ⌊p (M + 1)⌋₊ := by rw [hpM1]
    rw [h0', hM']
    exact sum_Ioc_partition_nat M hp_mono _
  let halfCount : ℝ := ∑ j ∈ Finset.range (M + 1),
    (if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2)
  have hhalf_eq_of_pos : 1 ≤ M → halfCount =
      (if (K₁ : ℝ) ≤ f' a then (1 : ℝ) else 2) +
      2 * ((M : ℝ) - 1) +
      (if f' b ≤ (K₂ : ℝ) then (1 : ℝ) else 2) := by
    intro hM_pos
    have hsplit_sum : halfCount =
        (if (K₁ : ℝ) ≤ f' a then (1 : ℝ) else 2) +
        (∑ j ∈ Finset.Ico 1 M, (2 : ℝ)) +
        (if f' b ≤ (K₂ : ℝ) then (1 : ℝ) else 2) := by
      dsimp [halfCount]
      have hdecomp : Finset.range (M + 1) = insert 0 (insert M (Finset.Ico 1 M)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have h0_if : (if (0 = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (0 = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          if (K₁ : ℝ) ≤ f' a then 1 else 2 := by
        simp [Ne.symm (Nat.ne_of_gt hM_pos)]
      have hM_if : (if (M = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (M = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          if f' b ≤ (K₂ : ℝ) then 1 else 2 := by
        simp [Nat.ne_of_gt hM_pos]
      have hmid_if : (∑ j ∈ Finset.Ico 1 M,
          if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) =
          ∑ j ∈ Finset.Ico 1 M, (2 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        simp [show j ≠ 0 by omega, show j ≠ M by omega]
      rw [h0_if, hM_if, hmid_if]
      ring
    have hmid_val : (∑ _j ∈ Finset.Ico 1 M, (2 : ℝ)) = 2 * ((M : ℝ) - 1) := by
      simp [Finset.sum_const, Nat.card_Ico, Nat.cast_sub hM_pos]
      ring
    rw [hsplit_sum, hmid_val]
  have hhalf_le : halfCount ≤ 2 * ((L : ℝ) / V + 1) := by
    by_cases hM0 : M = 0
    · dsimp [halfCount]
      rw [hM0, Finset.sum_range_one]
      split_ifs <;> linarith
    rw [hhalf_eq_of_pos (by omega)]
    split_ifs with ha_cond hb_cond hb_cond <;> linarith
  have hpi4_le : 1 + 4 / Real.pi ≤ 2.274 := by
    have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hdiv : 4 / Real.pi ≤ 4 / 3.14159 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    linarith
  have hW_nn : 0 ≤ W ^ (1 / 2 : ℝ) := by positivity
  have hmain_sum : ‖∑ n ∈ Finset.Ioc N (N + L),
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) +
        ((M : ℝ) + 1) * (1 + 4 / Real.pi) := by
    have hj0_bound : ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p (0 + 1)⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
        (if (0 = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (0 = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
          ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi) := by
      have hp0_le := hp_mono 0 (Nat.zero_le M)
      have hmem1 := hp_mem 0 (Nat.zero_le (M + 1))
      have hmem2 := hp_mem 1 (Nat.succ_le_succ (Nat.zero_le M))
      have hsub0 : Icc (p 0) (p 1) ⊆ Icc a b := fun z hz ↦
        ⟨hmem1.1.trans hz.1, hz.2.trans hmem2.2⟩
      have hk0_all : ∀ y ∈ Icc (p 0) (p 1), |f' y - (kval 0 : ℝ)| ≤ 1 / 2 := by
        intro y hy
        have h1 : f' (p 0) ≤ f' y := hf'_smono.monotoneOn hmem1 (hsub0 hy) hy.1
        have h2 : f' y ≤ f' (p 1) := hf'_smono.monotoneOn (hsub0 hy) hmem2 hy.2
        obtain ⟨hb1, hb2⟩ := hsub_bound 0 (Finset.mem_range.mpr (Nat.zero_lt_succ M))
        rw [abs_le, ← neg_div] at hb1 hb2 ⊢
        constructor <;> linarith only [h1, h2, hb1.1, hb1.2, hb2.1, hb2.2]
      let g0 : ℝ → ℝ := fun y ↦ f y - (kval 0 : ℝ) * y
      let g0' : ℝ → ℝ := fun y ↦ f' y - (kval 0 : ℝ)
      let Φ0 : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (g0 y : ℂ))
      let Φ0' : ℝ → ℂ := fun y ↦
        (2 * Real.pi * Complex.I * (g0' y : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (g0 y : ℂ))
      have hg0 : ∀ y ∈ Icc (p 0) (p 1), HasDerivAt g0 (g0' y) y := fun y hy ↦
        (hf y (hsub0 hy)).sub (by simpa using (hasDerivAt_id y).const_mul (kval 0 : ℝ))
      have hg0' : ∀ y ∈ Icc (p 0) (p 1), HasDerivAt g0' (f'' y) y := fun y hy ↦
        (hf' y (hsub0 hy)).sub_const _
      have hΦ0 : ∀ y ∈ uIcc (p 0) (p 1), HasDerivAt Φ0 (Φ0' y) y := by
        intro y hy; rw [uIcc_of_le hp0_le] at hy
        have hd : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * Complex.I * (g0 z : ℂ))
            (2 * Real.pi * Complex.I * (g0' y : ℂ)) y :=
          (hg0 y hy).ofReal_comp.const_mul (2 * Real.pi * Complex.I)
        simpa [Φ0, Φ0', mul_comm] using hd.cexp
      have hΦ0'_cont : ContinuousOn Φ0' (uIcc (p 0) (p 1)) := by
        rw [uIcc_of_le hp0_le]; intro y hy
        exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (hg0' y hy).continuousAt)).mul
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp
              (hg0 y hy).continuousAt)))).continuousWithinAt
      have hsum0 : (∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p 1⌋₊,
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
          ∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p 1⌋₊, Φ0 (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [Φ0, g0]
        exact (exp_two_pi_mul_I_sub_int_mul (f (n : ℝ)) (kval 0) n).symm
      have hsaw0 : ‖∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y‖ ≤ 4 / Real.pi := by
        have hci : (∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y) =
            ∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
              (2 * Real.pi * Complex.I * (g0' y : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (g0 y : ℂ)) :=
          intervalIntegral.integral_congr fun y _ ↦ by dsimp [Φ0']; ring
        rw [hci]
        exact norm_integral_sawtooth_mul_deriv_exp_le hp0_le hg0 hg0'
          (hf''_cont.mono hsub0)
          (fun y hy ↦ by
            have habs := abs_le.mp (hk0_all y hy)
            dsimp [g0']; constructor <;> linarith only [habs.1, habs.2])
          (fun y hy ↦ hr_pos.le.trans (hf''_lower y (hsub0 hy)))
      have hΦ0a : Φ0 (p 0) = Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
        rw [hp0]; dsimp [Φ0, g0, a]
        exact exp_two_pi_mul_I_sub_int_mul (f ((N + 1 : ℕ) : ℝ)) (kval 0) (N + 1)
      have ha_fl : (⌊p 0⌋ : ℝ) = a := by
        rw [hp0]; dsimp [a]; exact_mod_cast Int.floor_natCast (N + 1)
      have hcan : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
          ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0) =
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) := by
        rw [ha_fl, hΦ0a, hp0]; push_cast; ring
      have hba0 : ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
          ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0)‖ = 1 / 2 := by
        rw [hcan, norm_mul, hfirst_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
      have hbb0 : ‖((p 1 - (⌊p 1⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 1)‖ ≤ 1 / 2 := by
        dsimp [Φ0]
        have ha' : 2 * Real.pi * Complex.I * (g0 (p 1) : ℂ) =
            ((2 * Real.pi * g0 (p 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hfr0 : 0 ≤ Int.fract (p 1) := Int.fract_nonneg _
        have hfr1 : Int.fract (p 1) < 1 := Int.fract_lt_one _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha', Complex.norm_exp_ofReal_mul_I,
          mul_one, abs_le]
        constructor <;> linarith only [hfr0, hfr1]
      have hint0 : ‖∫ y in p 0..p 1, Φ0 y‖ ≤
          (if (0 = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (0 = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
            ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) := by
        have hint_two := norm_integral_exp_two_pi_mul_I_le_of_second_deriv hp0_le hr_pos
          hg0 hg0' (hf''_cont.mono hsub0) (fun y hy ↦ hf''_lower y (hsub0 hy))
        rw [hr_rpow] at hint_two
        split_ifs with hs0
        · rcases hs0 with ⟨_, hK₁a⟩ | ⟨h0M, hK₂b⟩
          · have h1 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg hp0_le hr_pos
              hg0 hg0' (hf''_cont.mono hsub0)
              (by dsimp [g0', kval]; rw [hp0]; simp; linarith only [hK₁a])
              (fun y hy ↦ hf''_lower y (hsub0 hy))
            rw [one_mul]; rwa [hr_rpow] at h1
          · have hmap : ∀ y ∈ Icc (p 0) (p 1), p 0 + p 1 - y ∈ Icc (p 0) (p 1) :=
              fun y hy ↦ ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
            have hd_rev : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ p 0 + p 1 - z) (-1) y := fun y ↦
              ((hasDerivAt_const y _).sub (hasDerivAt_id y)).congr_deriv (by ring)
            have hp1b : p 1 = b := by rw [show (1 : ℕ) = 0 + 1 from rfl, h0M, hpM1]
            have hK12 : (K₁ : ℝ) = (K₂ : ℝ) := by
              have hM0 : (M : ℝ) = 0 := by exact_mod_cast h0M.symm
              linarith only [hM_real, hM0]
            have h1 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg (hp0_le : p 0 ≤ p 1)
              hr_pos
              (g := fun y ↦ g0 (p 0 + p 1 - y))
              (g' := fun y ↦ -g0' (p 0 + p 1 - y))
              (g'' := fun y ↦ f'' (p 0 + p 1 - y))
              (fun y hy ↦ ((hg0 _ (hmap y hy)).comp y (hd_rev y)).congr_deriv (by ring))
              (fun y hy ↦ (((hg0' _ (hmap y hy)).comp y (hd_rev y)).neg).congr_deriv (by ring))
              (fun y hy ↦ (hf''_cont.mono hsub0 _ (hmap y hy)).comp
                (hd_rev y).continuousAt.continuousWithinAt (fun z hz ↦ hmap z hz))
              (by
                dsimp [g0', kval]
                rw [add_sub_cancel_left, hp1b]
                push_cast; linarith only [hK₂b, hK12])
              (fun y hy ↦ hf''_lower _ (hsub0 (hmap y hy)))
            have hcomp : (∫ y in p 0..p 1,
                Complex.exp (2 * Real.pi * Complex.I * ((g0 (p 0 + p 1 - y) : ℝ) : ℂ))) =
                ∫ y in p 0..p 1, Φ0 y := by
              simpa [Φ0, sub_sub_cancel_left, add_sub_cancel_right] using
                (intervalIntegral.integral_comp_sub_left
                  (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((g0 z : ℝ) : ℂ)))
                  (p 0 + p 1) (a := p 0) (b := p 1))
            rw [one_mul]; rw [show (0 + 1 : ℕ) = 1 from rfl] at h1
            rwa [hcomp, hr_rpow] at h1
        · linarith only [hint_two]
      have hp0_nn : 0 ≤ p 0 := ha_nn.trans hmem1.1
      rw [show (0 + 1 : ℕ) = 1 from rfl, hsum0, euler_summation_Ioc hp0_nn hp0_le hΦ0 hΦ0'_cont]
      have hrearr0 : Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
          ((∫ y in p 0..p 1, Φ0 y) + ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0) -
            ((p 1 - (⌊p 1⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 1) +
            ∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y) =
          (∫ y in p 0..p 1, Φ0 y) +
          (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0)) -
          ((p 1 - (⌊p 1⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 1) +
          ∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y := by ring
      rw [hrearr0]
      have htri0 : ‖(∫ y in p 0..p 1, Φ0 y) +
            (Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
              ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0)) -
            ((p 1 - (⌊p 1⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 1) +
            ∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y‖ ≤
          ‖∫ y in p 0..p 1, Φ0 y‖ +
          ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ((p 0 - (⌊p 0⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 0)‖ +
          ‖((p 1 - (⌊p 1⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0 (p 1)‖ +
          ‖∫ y in p 0..p 1, ((y - (⌊y⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Φ0' y‖ :=
        (norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      linarith only [htri0, hint0, hba0, hbb0, hsaw0]
    have hsplit_c : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range (M + 1), g j =
        g 0 + ∑ j ∈ Finset.range M, g (j + 1) := by
      intro g; rw [Finset.sum_range_succ', add_comm]
    rw [hsplit_first, hpart, hsplit_c, ← add_assoc]
    calc ‖(Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p (0 + 1)⌋₊,
              Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) +
          ∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ioc ⌊p (j + 1)⌋₊ ⌊p (j + 1 + 1)⌋₊,
            Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (f a : ℂ)) +
            ∑ n ∈ Finset.Ioc ⌊p 0⌋₊ ⌊p (0 + 1)⌋₊,
              Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ +
          ∑ j ∈ Finset.range M, ‖∑ n ∈ Finset.Ioc ⌊p (j + 1)⌋₊ ⌊p (j + 1 + 1)⌋₊,
            Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ((if (0 = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (0 = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
            ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi)) +
          ∑ j ∈ Finset.range M,
            ((if (j + 1 = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j + 1 = M ∧ f' b ≤ (K₂ : ℝ))
              then (1 : ℝ) else 2) *
              ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi)) :=
          add_le_add hj0_bound (Finset.sum_le_sum fun j hj ↦
            hinterval_bound (j + 1)
              (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))))
      _ = ∑ j ∈ Finset.range (M + 1),
            ((if (j = 0 ∧ (K₁ : ℝ) ≤ f' a) ∨ (j = M ∧ f' b ≤ (K₂ : ℝ)) then (1 : ℝ) else 2) *
              ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) + (1 + 4 / Real.pi)) := by
          rw [Finset.sum_range_succ', add_comm]
      _ = halfCount * ((4 / 5 : ℝ) * W ^ (1 / 2 : ℝ)) +
            ((M : ℝ) + 1) * (1 + 4 / Real.pi) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
          dsimp [halfCount]
          ring
  have htriv_bound : ‖∑ n ∈ Finset.Ioc N (N + L),
      Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤ (L : ℝ) := by
    calc ‖∑ n ∈ Finset.Ioc N (N + L),
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc N (N + L),
            ‖Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ioc N (N + L), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have ha : 2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ) =
                ((2 * Real.pi * f (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [ha, Complex.norm_exp_ofReal_mul_I]
      _ = (L : ℝ) := by simp [Nat.card_Ioc]
  have htriv_seg : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
        v - u + 1 := by
    intro u v hu huv
    calc ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
            ‖Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have ha : 2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ) =
                ((2 * Real.pi * f (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [ha, Complex.norm_exp_ofReal_mul_I]
      _ = ((⌊v⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
      _ = (⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by rw [Nat.cast_sub (Nat.floor_mono huv)]
      _ ≤ v - u + 1 := by
            have hv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (hu.trans huv)
            have hu1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
            linarith only [hv, hu1]
  rcases lemma4_1_pos_of_main_sum L M K₁ K₂ hV hVW hsmall hK₁_gt hK₂_le
      hf'_diff_lt hM_real hpi4_le hmain_sum htriv_bound with
      hbound | ⟨hx052, hW_sqrt⟩ | ⟨hM2, hx1095, _, hW_sqrt13⟩ | ⟨hM3, hx205, _, hW_sqrt12⟩
  · exact hbound
  · exact lemma4_1_pos_M1_small_x N L hL hV hVW hf hf' hf''_cont hf''_lower
      hsmall hx052 hW_sqrt hf'_smono hf'_diff_lt hsplit_first hfirst_norm
  · exact lemma4_1_pos_M2_small_x N L M K₁ K₂ hV hVW hf'_lip hf'_diff_lt
      hK₁_gt hK₂_le hM_real hpi4_le hsplit_first hfirst_norm p hp0 hpM1 hp_mem hp_deriv
      hp_mono hpart hinterval_bound hhalf_eq_of_pos hmain_sum htriv_seg ha_nn hba_eq hM2
      hx1095 hW_sqrt13
  · exact lemma4_1_pos_M3_small_x N L M K₁ K₂ hV hVW hf'_lip hf'_diff_lt
      hK₁_gt hK₂_le hM_real hpi4_le hsplit_first hfirst_norm p hp0 hpM1 hp_mem hp_deriv
      hp_mono hpart hinterval_bound hhalf_eq_of_pos hmain_sum htriv_seg ha_nn hba_eq hM3
      hx205 hW_sqrt12

/-- **Lemma 4.1** (`\label{lemma4.1}`, `\cite[Lemma 4]{1}`, Eq. `\label{89}`, lines 399–408):
if `f` is `C²` on `[N + 1, N + L]` and `1 / W ≤ |f''(x)| ≤ 1 / V` with `0 < V < W`, then
`‖∑_{n=N+1}^{N+L} exp(2π i f(n))‖ ≤ (1 / 5) * (L / V + 1) * (8 * W^{1/2} + 15)`. -/
theorem lemma4_1 (N L : ℕ) {V W : ℝ} (hV : 0 < V) (hVW : V < W)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ)))
    (hf''_lower : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), 1 / W ≤ |f'' x|)
    (hf''_upper : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + L : ℕ) : ℝ), |f'' x| ≤ 1 / V) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ ≤
      (1 / 5 : ℝ) * ((L : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, norm_zero, Nat.cast_zero, zero_div,
      zero_add, mul_one]
    have hW_pos : 0 < W := hV.trans hVW
    positivity
  let a : ℝ := ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((N + L : ℕ) : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; exact Nat.cast_le.mpr (by omega)
  have hW_pos : 0 < W := hV.trans hVW
  have hr_pos : 0 < 1 / W := one_div_pos.mpr hW_pos
  have hsame_sign : (∀ x ∈ Icc a b, 0 < f'' x) ∨ (∀ x ∈ Icc a b, f'' x < 0) := by
    by_cases ha_pos : 0 < f'' a
    · left
      intro x hx
      by_contra hnp
      push Not at hnp
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hx.1
        (hf''_cont.mono (Icc_subset_Icc_right hx.2)) ⟨hnp, ha_pos.le⟩
      have hlo := hf''_lower z ⟨hz_mem.1, hz_mem.2.trans hx.2⟩
      rw [hz_eq, abs_zero] at hlo
      linarith
    · right
      push Not at ha_pos
      have ha_neg : f'' a < 0 := by
        have hlo := hf''_lower a ⟨le_rfl, hab⟩
        rw [abs_of_nonpos ha_pos] at hlo
        linarith
      intro x hx
      by_contra hnn
      push Not at hnn
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hx.1
        (hf''_cont.mono (Icc_subset_Icc_right hx.2)) ⟨ha_neg.le, hnn⟩
      have hlo := hf''_lower z ⟨hz_mem.1, hz_mem.2.trans hx.2⟩
      rw [hz_eq, abs_zero] at hlo
      linarith
  rcases hsame_sign with hpos | hneg
  · exact lemma4_1_pos N L hL hV hVW hf hf' hf''_cont
      (fun x hx ↦ by have h := hf''_lower x hx; rwa [abs_of_pos (hpos x hx)] at h)
      (fun x hx ↦ by have h := hf''_upper x hx; rwa [abs_of_pos (hpos x hx)] at h)
  · have hconj : ‖∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))‖ =
        ‖∑ n ∈ Finset.Ioc N (N + L),
          Complex.exp (2 * Real.pi * Complex.I * ((-f (n : ℝ) : ℝ) : ℂ))‖ := by
      have hsum_star : (∑ n ∈ Finset.Ioc N (N + L),
          Complex.exp (2 * Real.pi * Complex.I * ((-f (n : ℝ) : ℝ) : ℂ))) =
          star (∑ n ∈ Finset.Ioc N (N + L),
            Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have ha1 : 2 * Real.pi * Complex.I * ((-f (n : ℝ) : ℝ) : ℂ) =
            ((-(Real.pi * f (n : ℝ) * 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have ha2 : 2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ) =
            ((Real.pi * f (n : ℝ) * 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [ha1, ha2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.star_def,
          Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hsum_star, norm_star]
    rw [hconj]
    exact lemma4_1_pos N L hL hV hVW
      (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ (hf' x hx).neg) hf''_cont.neg
      (fun x hx ↦ by
        have h := hf''_lower x hx
        rw [abs_of_neg (hneg x hx)] at h
        exact h)
      (fun x hx ↦ by
        have h := hf''_upper x hx
        rw [abs_of_neg (hneg x hx)] at h
        exact h)

end Papers.arxiv_2510_02041
