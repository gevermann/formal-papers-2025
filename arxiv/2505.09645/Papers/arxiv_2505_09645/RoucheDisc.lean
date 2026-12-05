module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.SpectralBounds

import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Quantitative Rouché Zero Localization for `D_∞(z)`

This module establishes the quantitative Rouché disc localization for the principal upper-half-plane
zero `ρ₁ ≈ 1.34652 + 1.05516 i` of the paired alternating reciprocal series `D_∞(z)` from Section
3.6 of Benoit Cloitre's *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`), entirely
within `namespace Papers.arxiv_2505_09645` under standard Lean axioms:
1. Rational partial-sum and telescoping tail estimate `‖D_∞(c)‖ < 18 / 1000` at the disc center
   `c = 27 / 20 + (21 / 20) * I = 1.35 + 1.05 i`.
2. First-order Taylor linearization remainder bound
   `‖(D_∞(z) - D_∞(c)) - (-9 / 25 - (14 / 25) * I) * (z - c)‖ < 27 / 1000` on the circle
   `‖z - c‖ = 7 / 100`, combining quadratic finite-term bounds for `k = 0, 1, 2`, rational
   derivative approximation at `c`, and a `1 / m³` telescoping tail bound for `k ≥ 3`.
3. Strict Rouché boundary dominance on `∂B(c, 7 / 100)` against the linear model
   `f(z) = (-9 / 25 - (14 / 25) * I) * (z - c)`, yielding a genuine spectral zero
   `ρ ∈ orthorecursiveZeroSet` inside `B(c, 7 / 100)` with `128 / 100 < Re(ρ) < 143 / 100` and
   `98 / 100 < Im(ρ) < 112 / 100`.

## Main declarations

- `Papers.arxiv_2505_09645.norm_altDigammaSeries_roucheCenter_lt`: center value bound
  `‖D_∞(27 / 20 + (21 / 20) * I)‖ < 18 / 1000`.
- `Papers.arxiv_2505_09645.norm_altDigammaSeries_diff_sub_linear_lt`: linearization remainder
  bound `< 27 / 1000` on the circle `‖z - (27 / 20 + (21 / 20) * I)‖ = 7 / 100`.
- `Papers.arxiv_2505_09645.norm_roucheLinear_sub_altDigammaSeries_lt`: strict Rouché boundary
  dominance on `Metric.sphere (27 / 20 + (21 / 20) * I) (7 / 100)`.
- `Papers.arxiv_2505_09645.exists_zero_altDigammaSeries_roucheBall`: quantitative zero
  localization inside `Metric.ball (27 / 20 + (21 / 20) * I) (7 / 100)`.

## Source correspondence

- Section 3.6: `norm_altDigammaSeries_roucheCenter_lt`,
  `norm_altDigammaSeries_diff_sub_linear_lt`, `norm_roucheLinear_sub_altDigammaSeries_lt`,
  `exists_zero_altDigammaSeries_roucheBall`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Telescoping tail helper and rational center evaluation at `27 / 20 + (21 / 20) * I` -/

private lemma not_mem_natCast_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) : w ≠ (n : ℂ) :=
  fun h ↦ hw (by simpa using congrArg Complex.im h)

private lemma div_rat_add_mul_I {a b : ℚ} (c : ℂ) (hd : a ^ 2 + b ^ 2 ≠ 0) :
    c / ((a : ℂ) + (b : ℂ) * Complex.I) =
      c * (((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I) := by
  have hd_c : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  have hmul :
      ((a : ℂ) + (b : ℂ) * Complex.I) *
        (((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I) = 1 := by
    push_cast
    field_simp [hd_c]
    linear_combination -((b : ℂ) ^ 2) * Complex.I_sq
  have hne : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  rw [div_eq_iff hne, mul_assoc, mul_comm _ ((a : ℂ) + (b : ℂ) * Complex.I), hmul, mul_one]

private def altDigammaTermReRat (k : ℕ) : ℚ :=
  let q : ℚ := (k : ℚ)
  let a : ℚ := (27 / 20 - 2 * q) * (7 / 20 - 2 * q) - (21 / 20) ^ 2
  let b : ℚ := (21 / 20) * (34 / 20 - 4 * q)
  (-a) / (a ^ 2 + b ^ 2)

private def altDigammaTermImRat (k : ℕ) : ℚ :=
  let q : ℚ := (k : ℚ)
  let a : ℚ := (27 / 20 - 2 * q) * (7 / 20 - 2 * q) - (21 / 20) ^ 2
  let b : ℚ := (21 / 20) * (34 / 20 - 4 * q)
  b / (a ^ 2 + b ^ 2)

private def altDigammaSumReRat : ℕ → ℚ
  | 0 => 0
  | n + 1 => altDigammaSumReRat n + altDigammaTermReRat n

private def altDigammaSumImRat : ℕ → ℚ
  | 0 => 0
  | n + 1 => altDigammaSumImRat n + altDigammaTermImRat n

private theorem altDigammaTerm_eq_rat (n : ℕ) :
    -1 / (((27 / 20 + (21 / 20) * Complex.I) - 2 * (n : ℂ)) *
      ((27 / 20 + (21 / 20) * Complex.I) - 2 * (n : ℂ) - 1)) =
    (altDigammaTermReRat n : ℂ) + (altDigammaTermImRat n : ℂ) * Complex.I := by
  dsimp [altDigammaTermReRat, altDigammaTermImRat]
  let q : ℚ := (n : ℚ)
  let a : ℚ := (27 / 20 - 2 * q) * (7 / 20 - 2 * q) - (21 / 20) ^ 2
  let b : ℚ := (21 / 20) * (34 / 20 - 4 * q)
  have hb_ne : b ≠ 0 := by
    dsimp [b, q]; intro h
    have h1 : (34 : ℚ) = 80 * (n : ℚ) := by linarith
    have : (34 : ℤ) = 80 * (n : ℤ) := by exact_mod_cast h1
    omega
  have hd_pos : 0 < a ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb_ne)
  have hprod :
      ((27 / 20 + (21 / 20) * Complex.I) - 2 * (n : ℂ)) *
        ((27 / 20 + (21 / 20) * Complex.I) - 2 * (n : ℂ) - 1) =
      (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [a, b, q]; push_cast
    linear_combination ((21 / 20 : ℂ) ^ 2) * Complex.I_sq
  rw [hprod, div_rat_add_mul_I (-1) hd_pos.ne']
  have hre : -(((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ)) = (((-a) / (a ^ 2 + b ^ 2) : ℚ) : ℂ) := by
    push_cast; ring
  have him : -(-((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I) =
      ((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I := by ring
  calc (-1 : ℂ) * (((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ) -
        ((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I)
      = -(((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ)) + -(-((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I) := by
          ring
    _ = (((-a) / (a ^ 2 + b ^ 2) : ℚ) : ℂ) +
        ((b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I := by rw [hre, him]

private theorem altDigammaSum_eq_rat (N : ℕ) :
    (∑ k ∈ Finset.range N,
      -1 / (((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ)) *
        ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ) - 1))) =
    (altDigammaSumReRat N : ℂ) + (altDigammaSumImRat N : ℂ) * Complex.I := by
  induction N with
  | zero => simp [altDigammaSumReRat, altDigammaSumImRat]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, altDigammaTerm_eq_rat n]
    simp only [altDigammaSumReRat, altDigammaSumImRat, Rat.cast_add]
    ring

private theorem norm_tsum_le_of_telescoping {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : Summable f)
    (hfg : ∀ j : ℕ, ‖f j‖ ≤ g j - g (j + 1))
    (hg_lim : Tendsto g atTop (nhds 0)) :
    ‖∑' j : ℕ, f j‖ ≤ g 0 := by
  have hg_nonneg : ∀ j : ℕ, 0 ≤ g j - g (j + 1) := fun j ↦ (norm_nonneg (f j)).trans (hfg j)
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (g j - g (j + 1)) = g 0 - g N := by
    intro N; induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hlim :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (g j - g (j + 1))) atTop (nhds (g 0)) := by
    simpa [hpart] using tendsto_const_nhds.sub hg_lim
  have hhas : HasSum (fun j : ℕ ↦ g j - g (j + 1)) (g 0) :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _).mpr hlim
  calc ‖∑' j : ℕ, f j‖ ≤ ∑' j : ℕ, ‖f j‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' j : ℕ, (g j - g (j + 1)) := hf.norm.tsum_le_tsum hfg hhas.summable
    _ = g 0 := hhas.tsum_eq

private lemma roucheCenter_re : (27 / 20 + (21 / 20) * Complex.I).re = 27 / 20 := by
  have h : (27 / 20 + (21 / 20) * Complex.I : ℂ) =
      (((27 / 20 : ℝ) : ℂ) + ((21 / 20 : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [h]; simp

private lemma roucheCenter_im : (27 / 20 + (21 / 20) * Complex.I).im = 21 / 20 := by
  have h : (27 / 20 + (21 / 20) * Complex.I : ℂ) =
      (((27 / 20 : ℝ) : ℂ) + ((21 / 20 : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [h]; simp

/-- Upper bound `‖D_∞(27 / 20 + (21 / 20) * I)‖ < 18 / 1000` at the Rouché disc center, proved by
evaluating the first `28` paired rational summands exactly in `ℚ` and bounding the `k ≥ 28` tail by
a telescoping series. -/
theorem norm_altDigammaSeries_roucheCenter_lt :
    ‖altDigammaSeries (27 / 20 + (21 / 20) * Complex.I)‖ < 18 / 1000 := by
  let c : ℂ := 27 / 20 + (21 / 20) * Complex.I
  have hc_im : c.im = 21 / 20 := roucheCenter_im
  have hnat : ∀ n : ℕ, c ≠ (n : ℂ) :=
    not_mem_natCast_of_im_ne_zero (by rw [hc_im]; norm_num)
  rw [altDigammaSeries_eq_tsum_neg_div hnat,
    ← (summable_altDigammaNegDiv hnat).sum_add_tsum_nat_add 28]
  have hfin :
      ‖∑ k ∈ Finset.range 28, -1 / ((c - 2 * (k : ℂ)) * (c - 2 * (k : ℂ) - 1))‖ < 8 / 1000 := by
    rw [altDigammaSum_eq_rat 28]
    have hq :
        (altDigammaSumReRat 28) ^ 2 + (altDigammaSumImRat 28) ^ 2 < (8 / 1000 : ℚ) ^ 2 := by
      norm_num [altDigammaSumReRat, altDigammaSumImRat,
        altDigammaTermReRat, altDigammaTermImRat]
    have hq' := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at hq'
    have hsq :
        ‖(altDigammaSumReRat 28 : ℂ) + (altDigammaSumImRat 28 : ℂ) * Complex.I‖ ^ 2 <
          (8 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, ratCast_re, ratCast_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      rw [← sq, ← sq]
      exact hq'
    nlinarith [norm_nonneg ((altDigammaSumReRat 28 : ℂ) +
      (altDigammaSumImRat 28 : ℂ) * Complex.I)]
  have htail :
      ‖∑' j : ℕ, -1 / ((c - 2 * ((j + 28 : ℕ) : ℂ)) * (c - 2 * ((j + 28 : ℕ) : ℂ) - 1))‖ ≤
        (1 / 4 : ℝ) * (1 / ((0 : ℕ) + 26 : ℝ)) := by
    refine norm_tsum_le_of_telescoping
      (g := fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / ((j : ℝ) + 26)))
      ((summable_nat_add_iff 28).mpr (summable_altDigammaNegDiv hnat))
      (fun j ↦ ?_) ?_
    · rw [norm_div, norm_neg, norm_one, norm_mul]
      have hre_lb (d : ℂ) (hd : d.re ≤ -(2 * ((j : ℝ) + 27))) : 2 * ((j : ℝ) + 27) ≤ ‖d‖ :=
        le_trans (by rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])]; linarith)
          (Complex.abs_re_le_norm d)
      have hc_re : c.re = 27 / 20 := roucheCenter_re
      have hre_nat (m : ℕ) : (2 * (m : ℂ)).re = 2 * (m : ℝ) := by simp
      have h1 : 2 * ((j : ℝ) + 27) ≤ ‖c - 2 * ((j + 28 : ℕ) : ℂ)‖ := by
        apply hre_lb
        rw [sub_re, hc_re, hre_nat (j + 28), Nat.cast_add, Nat.cast_ofNat]
        linarith
      have h2 : 2 * ((j : ℝ) + 27) ≤ ‖c - 2 * ((j + 28 : ℕ) : ℂ) - 1‖ := by
        apply hre_lb
        rw [sub_re, sub_re, hc_re, hre_nat (j + 28), one_re, Nat.cast_add, Nat.cast_ofNat]
        linarith
      have hpos1 : 0 < (j : ℝ) + 26 := by positivity
      have hpos2 : 0 < (j : ℝ) + 27 := by positivity
      have hden : 4 * (((j : ℝ) + 26) * ((j : ℝ) + 27)) ≤
          ‖c - 2 * ((j + 28 : ℕ) : ℂ)‖ * ‖c - 2 * ((j + 28 : ℕ) : ℂ) - 1‖ := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc 1 / (‖c - 2 * ((j + 28 : ℕ) : ℂ)‖ * ‖c - 2 * ((j + 28 : ℕ) : ℂ) - 1‖)
          ≤ 1 / (4 * (((j : ℝ) + 26) * ((j : ℝ) + 27))) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / 4 : ℝ) * (1 / ((j : ℝ) + 26) - 1 / ((j + 1 : ℕ) + 26 : ℝ)) := by
            push_cast; field_simp [hpos1.ne', hpos2.ne']; ring
        _ = (1 / 4 : ℝ) * (1 / ((j : ℝ) + 26)) -
              (1 / 4 : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) + 26)) := by ring
    · simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (26 : ℝ) tendsto_natCast_atTop_atTop))
  have htail' :
      ‖∑' j : ℕ, -1 / ((c - 2 * ((j + 28 : ℕ) : ℂ)) * (c - 2 * ((j + 28 : ℕ) : ℂ) - 1))‖ ≤
        1 / 104 :=
    htail.trans_eq (by norm_num)
  exact (norm_add_le _ _).trans_lt (by linarith [add_lt_add_of_lt_of_le hfin htail'])

/-! ### 2. First-order Taylor linearization on the Rouché circle -/

private def derivTermRat (k : ℕ) : ℚ × ℚ :=
  let q : ℚ := (k : ℚ)
  let a₁ : ℚ := (27 / 20 - 2 * q) ^ 2 - (21 / 20) ^ 2
  let b₁ : ℚ := 2 * (27 / 20 - 2 * q) * (21 / 20)
  let a₂ : ℚ := (7 / 20 - 2 * q) ^ 2 - (21 / 20) ^ 2
  let b₂ : ℚ := 2 * (7 / 20 - 2 * q) * (21 / 20)
  ((-a₁) / (a₁ ^ 2 + b₁ ^ 2) + a₂ / (a₂ ^ 2 + b₂ ^ 2),
   b₁ / (a₁ ^ 2 + b₁ ^ 2) - b₂ / (a₂ ^ 2 + b₂ ^ 2))

private def derivSumRat3 : ℚ × ℚ :=
  let d0 := derivTermRat 0
  let d1 := derivTermRat 1
  let d2 := derivTermRat 2
  (d0.1 + d1.1 + d2.1, d0.2 + d1.2 + d2.2)

private theorem derivTerm_eq_rat (k : ℕ) :
    -1 / ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ)) ^ 2 +
      1 / ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ) - 1) ^ 2 =
    ((derivTermRat k).1 : ℂ) + ((derivTermRat k).2 : ℂ) * Complex.I := by
  dsimp [derivTermRat]
  let q : ℚ := (k : ℚ)
  let a₁ : ℚ := (27 / 20 - 2 * q) ^ 2 - (21 / 20) ^ 2
  let b₁ : ℚ := 2 * (27 / 20 - 2 * q) * (21 / 20)
  let a₂ : ℚ := (7 / 20 - 2 * q) ^ 2 - (21 / 20) ^ 2
  let b₂ : ℚ := 2 * (7 / 20 - 2 * q) * (21 / 20)
  have hb₁ : b₁ ≠ 0 := by
    dsimp [b₁, q]; intro h
    have h1 : (27 : ℚ) = 40 * (k : ℚ) := by linarith
    have : (27 : ℤ) = 40 * (k : ℤ) := by exact_mod_cast h1
    omega
  have hb₂ : b₂ ≠ 0 := by
    dsimp [b₂, q]; intro h
    have h1 : (7 : ℚ) = 40 * (k : ℚ) := by linarith
    have : (7 : ℤ) = 40 * (k : ℤ) := by exact_mod_cast h1
    omega
  have hd₁ : 0 < a₁ ^ 2 + b₁ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg a₁) (sq_pos_of_ne_zero hb₁)
  have hd₂ : 0 < a₂ ^ 2 + b₂ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg a₂) (sq_pos_of_ne_zero hb₂)
  have hsq₁ : ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ)) ^ 2 =
      (a₁ : ℂ) + (b₁ : ℂ) * Complex.I := by
    dsimp [a₁, b₁, q]; push_cast
    linear_combination ((21 / 20 : ℂ) ^ 2) * Complex.I_sq
  have hsq₂ : ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ) - 1) ^ 2 =
      (a₂ : ℂ) + (b₂ : ℂ) * Complex.I := by
    dsimp [a₂, b₂, q]; push_cast
    linear_combination ((21 / 20 : ℂ) ^ 2) * Complex.I_sq
  rw [hsq₁, hsq₂, div_rat_add_mul_I (-1) hd₁.ne', div_rat_add_mul_I 1 hd₂.ne']
  have hcast :
      (-1 : ℂ) * (((a₁ / (a₁ ^ 2 + b₁ ^ 2) : ℚ) : ℂ) -
        ((b₁ / (a₁ ^ 2 + b₁ ^ 2) : ℚ) : ℂ) * Complex.I) +
      (1 : ℂ) * (((a₂ / (a₂ ^ 2 + b₂ ^ 2) : ℚ) : ℂ) -
        ((b₂ / (a₂ ^ 2 + b₂ ^ 2) : ℚ) : ℂ) * Complex.I) =
      (((-a₁) / (a₁ ^ 2 + b₁ ^ 2) + a₂ / (a₂ ^ 2 + b₂ ^ 2) : ℚ) : ℂ) +
        ((b₁ / (a₁ ^ 2 + b₁ ^ 2) - b₂ / (a₂ ^ 2 + b₂ ^ 2) : ℚ) : ℂ) * Complex.I := by
    push_cast; ring
  exact hcast

private lemma norm_derivSum3_sub_lt :
    ‖(∑ k ∈ Finset.range 3,
      (-1 / ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ)) ^ 2 +
       1 / ((27 / 20 + (21 / 20) * Complex.I) - 2 * (k : ℂ) - 1) ^ 2)) -
      (-9 / 25 - (14 / 25) * Complex.I)‖ < 1 / 100 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    derivTerm_eq_rat 0, derivTerm_eq_rat 1, derivTerm_eq_rat 2]
  have heq :
      (((derivTermRat 0).1 : ℂ) + ((derivTermRat 0).2 : ℂ) * Complex.I) +
        (((derivTermRat 1).1 : ℂ) + ((derivTermRat 1).2 : ℂ) * Complex.I) +
        (((derivTermRat 2).1 : ℂ) + ((derivTermRat 2).2 : ℂ) * Complex.I) -
        (-9 / 25 - (14 / 25) * Complex.I) =
      ((derivSumRat3.1 - (-9 / 25) : ℚ) : ℂ) +
        ((derivSumRat3.2 - (-14 / 25) : ℚ) : ℂ) * Complex.I := by
    dsimp [derivSumRat3]; push_cast; ring
  rw [heq]
  have hq : (derivSumRat3.1 - (-9 / 25)) ^ 2 + (derivSumRat3.2 - (-14 / 25)) ^ 2 <
      (1 / 100 : ℚ) ^ 2 := by norm_num [derivSumRat3, derivTermRat]
  have hq' := (Rat.cast_lt (K := ℝ)).mpr hq
  rw [Rat.cast_add, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_sub, Rat.cast_sub] at hq'
  push_cast at hq'
  have hsq : ‖((derivSumRat3.1 - (-9 / 25) : ℚ) : ℂ) +
      ((derivSumRat3.2 - (-14 / 25) : ℚ) : ℂ) * Complex.I‖ ^ 2 < (1 / 100 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ratCast_re, ratCast_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast
    rw [← sq, ← sq]
    exact hq'
  nlinarith [norm_nonneg (((derivSumRat3.1 - (-9 / 25) : ℚ) : ℂ) +
    ((derivSumRat3.2 - (-14 / 25) : ℚ) : ℂ) * Complex.I)]

private lemma norm_tail_diff_le {z : ℂ}
    (hz : ‖z - (27 / 20 + (21 / 20) * Complex.I)‖ = 7 / 100)
    (hnat_z : ∀ n : ℕ, z ≠ (n : ℂ))
    (hnat_c : ∀ n : ℕ, (27 / 20 + (21 / 20) * Complex.I) ≠ (n : ℂ)) :
    ‖∑' j : ℕ,
      (-1 / ((z - 2 * ((j + 3 : ℕ) : ℂ)) * (z - 2 * ((j + 3 : ℕ) : ℂ) - 1)) -
        -1 / (((27 / 20 + (21 / 20) * Complex.I) - 2 * ((j + 3 : ℕ) : ℂ)) *
          ((27 / 20 + (21 / 20) * Complex.I) - 2 * ((j + 3 : ℕ) : ℂ) - 1)))‖ ≤
      (1 / 32 : ℝ) * (1 / (((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) + 2 : ℝ))) := by
  let c : ℂ := 27 / 20 + (21 / 20) * Complex.I
  have hc_re : c.re = 27 / 20 := roucheCenter_re
  have hc_im : c.im = 21 / 20 := roucheCenter_im
  have hzc_re : |(z - c).re| ≤ 7 / 100 := hz ▸ Complex.abs_re_le_norm (z - c)
  have hzc_im : |(z - c).im| ≤ 7 / 100 := hz ▸ Complex.abs_im_le_norm (z - c)
  rw [abs_le] at hzc_re hzc_im
  have hc_re_val : (z - c).re = z.re - 27 / 20 := by rw [sub_re, hc_re]
  have hc_im_val : (z - c).im = z.im - 21 / 20 := by rw [sub_im, hc_im]
  rw [hc_re_val] at hzc_re
  rw [hc_im_val] at hzc_im
  refine norm_tsum_le_of_telescoping
    (g := fun j : ℕ ↦ (1 / 32 : ℝ) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))))
    ((summable_nat_add_iff 3).mpr ((summable_altDigammaNegDiv hnat_z).sub
      (summable_altDigammaNegDiv hnat_c)))
    (fun j ↦ ?_) ?_
  · let k : ℕ := j + 3
    have hz0 : z - 2 * (k : ℂ) ≠ 0 := fun h ↦
      hnat_z (2 * k) (by push_cast; linear_combination h)
    have hz1 : z - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦
      hnat_z (2 * k + 1) (by push_cast; linear_combination h)
    have hc0 : c - 2 * (k : ℂ) ≠ 0 := fun h ↦
      hnat_c (2 * k) (by push_cast; linear_combination h)
    have hc1 : c - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦
      hnat_c (2 * k + 1) (by push_cast; linear_combination h)
    have hid : -1 / ((z - 2 * (k : ℂ)) * (z - 2 * (k : ℂ) - 1)) -
        -1 / ((c - 2 * (k : ℂ)) * (c - 2 * (k : ℂ) - 1)) =
        (z - c) * ((z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)) /
          ((z - 2 * (k : ℂ)) * (z - 2 * (k : ℂ) - 1) *
            (c - 2 * (k : ℂ)) * (c - 2 * (k : ℂ) - 1)) := by
      field_simp [hz0, hz1, hc0, hc1]; ring
    rw [hid, norm_div, norm_mul, hz, norm_mul, norm_mul, norm_mul]
    let m : ℝ := (j : ℝ) + 2
    have hm_ge2 : 2 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hre_nat (n : ℕ) : (2 * (n : ℂ)).re = 2 * (n : ℝ) := by simp
    have him_nat (n : ℕ) : (2 * (n : ℂ)).im = 0 := by simp
    have hnum : ‖(z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)‖ ≤ 9 * m := by
      calc ‖(z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)‖
          ≤ |(z - 2 * (k : ℂ)).re| + |(z - 2 * (k : ℂ)).im| +
              (|(c - 2 * (k : ℂ) - 1).re| + |(c - 2 * (k : ℂ) - 1).im|) :=
            (norm_add_le _ _).trans (add_le_add (Complex.norm_le_abs_re_add_abs_im _)
              (Complex.norm_le_abs_re_add_abs_im _))
        _ ≤ 9 * m := by
            have hz_re : (z - 2 * (k : ℂ)).re = z.re - 2 * ((j : ℝ) + 3) := by
              rw [sub_re, hre_nat k]; simp [k]
            have hz_im : (z - 2 * (k : ℂ)).im = z.im := by
              rw [sub_im, him_nat k, sub_zero]
            have hc_k_re : (c - 2 * (k : ℂ) - 1).re = 7 / 20 - 2 * ((j : ℝ) + 3) := by
              rw [sub_re, sub_re, hc_re, hre_nat k, one_re]; simp only [k, Nat.cast_add,
                Nat.cast_ofNat]; ring
            have hc_k_im : (c - 2 * (k : ℂ) - 1).im = 21 / 20 := by
              rw [sub_im, sub_im, hc_im, him_nat k, one_im, sub_zero, sub_zero]
            rw [hz_re, hz_im, hc_k_re, hc_k_im,
              abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
              abs_of_nonneg (by linarith),
              abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j]),
              abs_of_nonneg (by norm_num)]
            dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hre_lb (d : ℂ) (hd : d.re ≤ -(2 * m)) : 2 * m ≤ ‖d‖ :=
      le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) (Complex.abs_re_le_norm d)
    have hd1 : 2 * m ≤ ‖z - 2 * (k : ℂ)‖ := by
      apply hre_lb
      rw [sub_re, hre_nat k]; simp only [k, m, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hd2 : 2 * m ≤ ‖z - 2 * (k : ℂ) - 1‖ := by
      apply hre_lb
      rw [sub_re, sub_re, hre_nat k, one_re]
      simp only [k, m, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hd3 : 2 * m ≤ ‖c - 2 * (k : ℂ)‖ := by
      apply hre_lb
      rw [sub_re, hc_re, hre_nat k]
      simp only [k, m, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hd4 : 2 * m ≤ ‖c - 2 * (k : ℂ) - 1‖ := by
      apply hre_lb
      rw [sub_re, sub_re, hc_re, hre_nat k, one_re]
      simp only [k, m, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hden_ge : 16 * m ^ 4 ≤
        ‖z - 2 * (k : ℂ)‖ * ‖z - 2 * (k : ℂ) - 1‖ *
          ‖c - 2 * (k : ℂ)‖ * ‖c - 2 * (k : ℂ) - 1‖ := by
      have hp1 : 4 * m ^ 2 ≤ ‖z - 2 * (k : ℂ)‖ * ‖z - 2 * (k : ℂ) - 1‖ := by
        nlinarith only [hd1, hd2, hm_ge2]
      have hp2 : 4 * m ^ 2 ≤ ‖c - 2 * (k : ℂ)‖ * ‖c - 2 * (k : ℂ) - 1‖ := by
        nlinarith only [hd3, hd4, hm_ge2]
      nlinarith only [hp1, hp2, sq_nonneg m]
    have hquot1 : (7 / 100) * ‖(z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)‖ /
        (‖z - 2 * (k : ℂ)‖ * ‖z - 2 * (k : ℂ) - 1‖ *
          ‖c - 2 * (k : ℂ)‖ * ‖c - 2 * (k : ℂ) - 1‖) ≤
        (63 / 1600) / m ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm3 : 0 < m ^ 3 := pow_pos (by linarith : 0 < m) 3
      have h1 : (7 / 100) * ‖(z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)‖ * m ^ 3 ≤
          (7 / 100) * (9 * m) * m ^ 3 := by nlinarith only [hnum, hm3]
      have h2 : (7 / 100) * (9 * m) * m ^ 3 ≤ (63 / 1600) * (16 * m ^ 4) := by
        ring_nf; linarith [sq_nonneg (m ^ 2)]
      have h3 : (63 / 1600) * (16 * m ^ 4) ≤
          (63 / 1600) * (‖z - 2 * (k : ℂ)‖ * ‖z - 2 * (k : ℂ) - 1‖ * ‖c - 2 * (k : ℂ)‖ *
            ‖c - 2 * (k : ℂ) - 1‖) := by nlinarith only [hden_ge]
      linarith
    have hquot2 : (63 / 1600) / m ^ 3 ≤
        (1 / 32 : ℝ) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) -
          1 / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2))) := by
      have hj1 : 0 < (j : ℝ) + 1 := by positivity
      have hj2 : 0 < (j : ℝ) + 2 := by positivity
      have hj3 : 0 < (j : ℝ) + 3 := by positivity
      have hid2 : (1 / 32 : ℝ) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) -
          1 / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2))) =
          (1 / 16) / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
        push_cast; field_simp [hj1.ne', hj2.ne', hj3.ne']; ring
      rw [hid2, div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp [m]; nlinarith only [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
    calc (7 / 100) * ‖(z - 2 * (k : ℂ)) + (c - 2 * (k : ℂ) - 1)‖ /
        (‖z - 2 * (k : ℂ)‖ * ‖z - 2 * (k : ℂ) - 1‖ *
          ‖c - 2 * (k : ℂ)‖ * ‖c - 2 * (k : ℂ) - 1‖)
        ≤ (63 / 1600) / m ^ 3 := hquot1
      _ ≤ (1 / 32 : ℝ) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) -
            1 / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2))) := hquot2
      _ = (1 / 32 : ℝ) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) -
            (1 / 32 : ℝ) * (1 / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2))) := by ring
  · have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun j : ℕ ↦ (1 / 32 : ℝ) *
        (((1 : ℝ) / ((j : ℝ) + 1)) * ((1 : ℝ) / ((j : ℝ) + 2)))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 32 : ℝ))).mul (h1.mul h2)
    exact hmul.congr fun j ↦ by rw [one_div_mul_one_div]

/-- First-order linearization remainder bound for `D_∞(z)` on the circle of radius `7 / 100`
centered at `27 / 20 + (21 / 20) * I`, approximating `D_∞'(c)` by `-9 / 25 - (14 / 25) * I`. -/
theorem norm_altDigammaSeries_diff_sub_linear_lt {z : ℂ}
    (hz : ‖z - (27 / 20 + (21 / 20) * Complex.I)‖ = 7 / 100) :
    ‖(altDigammaSeries z - altDigammaSeries (27 / 20 + (21 / 20) * Complex.I)) -
      (-9 / 25 - (14 / 25) * Complex.I) *
        (z - (27 / 20 + (21 / 20) * Complex.I))‖ < 27 / 1000 := by
  let c : ℂ := 27 / 20 + (21 / 20) * Complex.I
  let L : ℂ := -9 / 25 - (14 / 25) * Complex.I
  have hc_re : c.re = 27 / 20 := roucheCenter_re
  have hc_im : c.im = 21 / 20 := roucheCenter_im
  have hzc_im : |(z - c).im| ≤ 7 / 100 := hz ▸ Complex.abs_im_le_norm (z - c)
  rw [abs_le] at hzc_im
  have hzim_pos : 0 < z.im := by
    have h1 : (z - c).im = z.im - 21 / 20 := by rw [sub_im, hc_im]
    linarith
  have hnat_z := not_mem_natCast_of_im_ne_zero hzim_pos.ne'
  have hnat_c := not_mem_natCast_of_im_ne_zero (w := c) (by rw [hc_im]; norm_num)
  let term : ℕ → ℂ → ℂ := fun k w ↦ -1 / ((w - 2 * (k : ℂ)) * (w - 2 * (k : ℂ) - 1))
  let derivTerm : ℕ → ℂ := fun k ↦ -1 / (c - 2 * (k : ℂ)) ^ 2 + 1 / (c - 2 * (k : ℂ) - 1) ^ 2
  have hdiff_tsum : altDigammaSeries z - altDigammaSeries c =
      (∑ k ∈ Finset.range 3, (term k z - term k c)) +
        ∑' j : ℕ, (term (j + 3) z - term (j + 3) c) := by
    rw [altDigammaSeries_eq_tsum_neg_div hnat_z, altDigammaSeries_eq_tsum_neg_div hnat_c,
      ← (summable_altDigammaNegDiv hnat_z).tsum_sub (summable_altDigammaNegDiv hnat_c),
      ← ((summable_altDigammaNegDiv hnat_z).sub
          (summable_altDigammaNegDiv hnat_c)).sum_add_tsum_nat_add 3]
  have hquad_id (k : ℕ) :
      (term k z - term k c) - derivTerm k * (z - c) =
        (z - c) ^ 2 * (1 / ((z - 2 * (k : ℂ)) * (c - 2 * (k : ℂ)) ^ 2) -
          1 / ((z - 2 * (k : ℂ) - 1) * (c - 2 * (k : ℂ) - 1) ^ 2)) := by
    dsimp [term, derivTerm]
    have hz0 : z - 2 * (k : ℂ) ≠ 0 := fun h ↦
      hnat_z (2 * k) (by push_cast; linear_combination h)
    have hz1 : z - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦
      hnat_z (2 * k + 1) (by push_cast; linear_combination h)
    have hc0 : c - 2 * (k : ℂ) ≠ 0 := fun h ↦
      hnat_c (2 * k) (by push_cast; linear_combination h)
    have hc1 : c - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦
      hnat_c (2 * k + 1) (by push_cast; linear_combination h)
    field_simp [hz0, hz1, hc0, hc1]; ring
  have h_inv_lt (m : ℕ) (csq r b : ℝ) (hcsq : ‖c - (m : ℂ)‖ ^ 2 = csq)
      (hr7 : 7 / 100 < r) (hr_sq : r ^ 2 < csq) (hb_pos : 0 < b)
      (hb : 1 < b * ((r - 7 / 100) * csq)) :
      ‖1 / ((z - (m : ℂ)) * (c - (m : ℂ)) ^ 2)‖ < b := by
    rw [norm_div, norm_one, norm_mul, norm_pow, hcsq]
    have hc_gt : r < ‖c - (m : ℂ)‖ := by nlinarith only [hr_sq, hcsq, norm_nonneg (c - (m : ℂ))]
    have htri := norm_add_le (z - (m : ℂ)) (c - z)
    have heq : (z - (m : ℂ)) + (c - z) = c - (m : ℂ) := by ring
    rw [heq, norm_sub_rev c z, hz] at htri
    have hz_gt : r - 7 / 100 < ‖z - (m : ℂ)‖ := by linarith
    have hcsq_pos : 0 < csq := lt_of_le_of_lt (sq_nonneg r) hr_sq
    rw [div_lt_iff₀ (mul_pos (by linarith) hcsq_pos)]
    have hmul_lt : (r - 7 / 100) * (b * csq) < ‖z - (m : ℂ)‖ * (b * csq) :=
      mul_lt_mul_of_pos_right hz_gt (mul_pos hb_pos hcsq_pos)
    linarith
  have hnormSq_c (m : ℕ) : ‖c - (m : ℂ)‖ ^ 2 = (27 / 20 - (m : ℝ)) ^ 2 + (21 / 20) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, natCast_re,
      natCast_im, sub_zero, hc_re, hc_im, ← sq, ← sq]
  have hk0 : ‖(term 0 z - term 0 c) - derivTerm 0 * (z - c)‖ < 55 / 10000 := by
    rw [hquad_id 0, norm_mul, norm_pow, hz]
    have hq0 : ‖1 / ((z - 2 * ((0 : ℕ) : ℂ)) * (c - 2 * ((0 : ℕ) : ℂ)) ^ 2)‖ < 1 / 4 := by
      convert h_inv_lt 0 (1170 / 400) (17 / 10) (1 / 4)
        (by rw [hnormSq_c 0]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; simp
    have hq1 :
        ‖1 / ((z - 2 * ((0 : ℕ) : ℂ) - 1) * (c - 2 * ((0 : ℕ) : ℂ) - 1) ^ 2)‖ < 4 / 5 := by
      convert h_inv_lt 1 (490 / 400) (11 / 10) (4 / 5)
        (by rw [hnormSq_c 1]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; simp
    linarith [norm_sub_le (1 / ((z - 2 * ((0 : ℕ) : ℂ)) * (c - 2 * ((0 : ℕ) : ℂ)) ^ 2))
      (1 / ((z - 2 * ((0 : ℕ) : ℂ) - 1) * (c - 2 * ((0 : ℕ) : ℂ) - 1) ^ 2))]
  have hk1 : ‖(term 1 z - term 1 c) - derivTerm 1 * (z - c)‖ < 40 / 10000 := by
    rw [hquad_id 1, norm_mul, norm_pow, hz]
    have hq0 : ‖1 / ((z - 2 * ((1 : ℕ) : ℂ)) * (c - 2 * ((1 : ℕ) : ℂ)) ^ 2)‖ < 3 / 5 := by
      convert h_inv_lt 2 (610 / 400) (123 / 100) (3 / 5)
        (by rw [hnormSq_c 2]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; push_cast; ring
    have hq1 :
        ‖1 / ((z - 2 * ((1 : ℕ) : ℂ) - 1) * (c - 2 * ((1 : ℕ) : ℂ) - 1) ^ 2)‖ < 1 / 6 := by
      convert h_inv_lt 3 (1530 / 400) (195 / 100) (1 / 6)
        (by rw [hnormSq_c 3]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; push_cast; ring
    linarith [norm_sub_le (1 / ((z - 2 * ((1 : ℕ) : ℂ)) * (c - 2 * ((1 : ℕ) : ℂ)) ^ 2))
      (1 / ((z - 2 * ((1 : ℕ) : ℂ) - 1) * (c - 2 * ((1 : ℕ) : ℂ) - 1) ^ 2))]
  have hk2 : ‖(term 2 z - term 2 c) - derivTerm 2 * (z - c)‖ < 5 / 10000 := by
    rw [hquad_id 2, norm_mul, norm_pow, hz]
    have hq0 : ‖1 / ((z - 2 * ((2 : ℕ) : ℂ)) * (c - 2 * ((2 : ℕ) : ℂ)) ^ 2)‖ < 1 / 20 := by
      convert h_inv_lt 4 (3250 / 400) (28 / 10) (1 / 20)
        (by rw [hnormSq_c 4]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; push_cast; ring
    have hq1 :
        ‖1 / ((z - 2 * ((2 : ℕ) : ℂ) - 1) * (c - 2 * ((2 : ℕ) : ℂ) - 1) ^ 2)‖ < 1 / 45 := by
      convert h_inv_lt 5 (5770 / 400) (37 / 10) (1 / 45)
        (by rw [hnormSq_c 5]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 3; push_cast; ring
    linarith [norm_sub_le (1 / ((z - 2 * ((2 : ℕ) : ℂ)) * (c - 2 * ((2 : ℕ) : ℂ)) ^ 2))
      (1 / ((z - 2 * ((2 : ℕ) : ℂ) - 1) * (c - 2 * ((2 : ℕ) : ℂ) - 1) ^ 2))]
  have hlin_mis : ‖((∑ k ∈ Finset.range 3, derivTerm k) - L) * (z - c)‖ < 7 / 10000 := by
    rw [norm_mul, hz]
    dsimp [derivTerm, L, c]
    linarith [norm_derivSum3_sub_lt]
  have htail :
      ‖∑' j : ℕ, (term (j + 3) z - term (j + 3) c)‖ ≤ 1 / 64 :=
    (norm_tail_diff_le hz hnat_z hnat_c).trans_eq (by norm_num)
  have hsplit :
      (altDigammaSeries z - altDigammaSeries c) - L * (z - c) =
        (((term 0 z - term 0 c) - derivTerm 0 * (z - c)) +
          ((term 1 z - term 1 c) - derivTerm 1 * (z - c)) +
          ((term 2 z - term 2 c) - derivTerm 2 * (z - c))) +
        ((∑ k ∈ Finset.range 3, derivTerm k) - L) * (z - c) +
        ∑' j : ℕ, (term (j + 3) z - term (j + 3) c) := by
    rw [hdiff_tsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  change ‖(altDigammaSeries z - altDigammaSeries c) - L * (z - c)‖ < 27 / 1000
  rw [hsplit]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hk0.le hk1.le))
      hk2.le)) hlin_mis.le)) htail)
  linarith

/-! ### 3. Rouché boundary dominance and quantitative zero localization -/

/-- Strict Rouché boundary inequality comparing `D_∞(z)` against the linear model
`(-9 / 25 - (14 / 25) * I) * (z - c)` on the circle of radius `7 / 100` centered at
`c = 27 / 20 + (21 / 20) * I`. -/
theorem norm_roucheLinear_sub_altDigammaSeries_lt {z : ℂ}
    (hz : z ∈ Metric.sphere (27 / 20 + (21 / 20) * Complex.I) (7 / 100)) :
    ‖(-9 / 25 - (14 / 25) * Complex.I) * (z - (27 / 20 + (21 / 20) * Complex.I)) -
        altDigammaSeries z‖ <
      ‖(-9 / 25 - (14 / 25) * Complex.I) * (z - (27 / 20 + (21 / 20) * Complex.I))‖ := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hL_eq : (-9 / 25 - (14 / 25) * Complex.I : ℂ) =
      (((-9 / 25 : ℝ) : ℂ) + ((-14 / 25 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hL_sq : ‖(-9 / 25 - (14 / 25) * Complex.I : ℂ)‖ ^ 2 = 277 / 625 := by
    rw [hL_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; norm_num
  have hL_gt : 66 / 100 < ‖(-9 / 25 - (14 / 25) * Complex.I : ℂ)‖ := by
    nlinarith [norm_nonneg (-9 / 25 - (14 / 25) * Complex.I : ℂ)]
  have hfz_gt : 462 / 10000 <
      ‖(-9 / 25 - (14 / 25) * Complex.I) * (z - (27 / 20 + (21 / 20) * Complex.I))‖ := by
    rw [norm_mul, hz]; nlinarith
  have heq :
      (-9 / 25 - (14 / 25) * Complex.I) * (z - (27 / 20 + (21 / 20) * Complex.I)) -
          altDigammaSeries z =
        -(altDigammaSeries (27 / 20 + (21 / 20) * Complex.I) +
          ((altDigammaSeries z - altDigammaSeries (27 / 20 + (21 / 20) * Complex.I)) -
            (-9 / 25 - (14 / 25) * Complex.I) *
              (z - (27 / 20 + (21 / 20) * Complex.I)))) := by ring
  rw [heq, norm_neg]
  linarith [norm_add_le (altDigammaSeries (27 / 20 + (21 / 20) * Complex.I))
      ((altDigammaSeries z - altDigammaSeries (27 / 20 + (21 / 20) * Complex.I)) -
        (-9 / 25 - (14 / 25) * Complex.I) * (z - (27 / 20 + (21 / 20) * Complex.I))),
    norm_altDigammaSeries_roucheCenter_lt, norm_altDigammaSeries_diff_sub_linear_lt hz]

/-- Quantitative Rouché localization of the principal upper-half-plane zero `ρ₁` of `D_∞(z)` and
`g^*(z)` inside the open disc `B(27 / 20 + (21 / 20) * I, 7 / 100)`, implying
`128 / 100 < Re(ρ₁) < 143 / 100` and `98 / 100 < Im(ρ₁) < 112 / 100`. -/
theorem exists_zero_altDigammaSeries_roucheBall :
    ∃ ρ ∈ Metric.ball (27 / 20 + (21 / 20) * Complex.I) (7 / 100),
      ρ ∈ orthorecursiveZeroSet ∧
        128 / 100 < ρ.re ∧ ρ.re < 143 / 100 ∧ 98 / 100 < ρ.im ∧ ρ.im < 112 / 100 := by
  let c : ℂ := 27 / 20 + (21 / 20) * Complex.I
  let f : ℂ → ℂ := fun z ↦ (-9 / 25 - (14 / 25) * Complex.I) * (z - c)
  have hc_im : c.im = 21 / 20 := roucheCenter_im
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall c (7 / 100)) :=
    fun _ _ ↦ analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hg_an : AnalyticOnNhd ℂ altDigammaSeries (Metric.closedBall c (7 / 100)) := by
    intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him_le := abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz)
    refine analyticAt_altDigammaSeries (not_mem_natCast_of_im_ne_zero fun him ↦ ?_)
    have h1 : (z - c).im = z.im - 21 / 20 := by rw [sub_im, hc_im]
    linarith
  have hrouche : ∀ z ∈ Metric.sphere c (7 / 100), ‖f z - altDigammaSeries z‖ < ‖f z‖ :=
    fun _ hz ↦ norm_roucheLinear_sub_altDigammaSeries_lt hz
  obtain ⟨ρ, hρ_ball, hρ_dz⟩ := (TauCeti.rouche_exists_eq_zero_iff hf_an hg_an hrouche).mp
    ⟨c, Metric.mem_ball_self (by norm_num), by simp [f]⟩
  refine ⟨ρ, hρ_ball, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hρ_ball
  have hre_lt := abs_lt.mp ((Complex.abs_re_le_norm (ρ - c)).trans_lt hρ_ball)
  have him_lt := abs_lt.mp ((Complex.abs_im_le_norm (ρ - c)).trans_lt hρ_ball)
  have hc_re : c.re = 27 / 20 := roucheCenter_re
  have hdiff_re : (ρ - c).re = ρ.re - 27 / 20 := by rw [sub_re, hc_re]
  have hdiff_im : (ρ - c).im = ρ.im - 21 / 20 := by rw [sub_im, hc_im]
  have hρ_im_pos : 0 < ρ.im := by linarith
  have hρ_mem : ρ ∈ orthorecursiveZeroSet := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
    ⟨not_mem_natCast_of_im_ne_zero hρ_im_pos.ne', hρ_dz⟩
  exact ⟨hρ_mem, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2505_09645
