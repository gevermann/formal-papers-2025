module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.SpecialFunctions.HankelRemainder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Certified Integer-Interval Evaluators for $J_0$ and $J_1$

This module provides computable integer-interval evaluators and soundness theorems for certifying
pointwise enclosures of $J_0(x)$ and $J_1(x)$ across all $x \ge 0$ under standard Lean axioms:

1. **Scaled integer interval arithmetic**: exact floor/ceil division `fdivZ`/`cdivZ`, interval
   multiplication `mulIvZ`, and squaring `sqIvZ`.
2. **Backward Horner alternating-series engine**: unified certified enclosures for `J_0`, `J_1` on
   `[0, 26]` (at internal scale `10 ^ 32`) and `cos`, `sin` on `[0, 2]` (at scale `10 ^ 24`).
3. **Large-argument Hankel `N = 12` evaluator**: certified enclosures for `J_0`, `J_1` on
   `(26, ∞)` via `Real.abs_besselJ_sub_hankelCosApprox_le` and `Real.pi_gt_d20` / `Real.pi_lt_d20`.

## Main declarations

- `Papers.arxiv_2510_20934.certScale`, `Papers.arxiv_2510_20934.hornerScale`,
  `Papers.arxiv_2510_20934.taylorScale`, `Papers.arxiv_2510_20934.piLoNat`,
  `Papers.arxiv_2510_20934.piHiNat`.
- `Papers.arxiv_2510_20934.besselTaylorIv`, `Papers.arxiv_2510_20934.besselHankelIv`,
  `Papers.arxiv_2510_20934.besselEvalIv`, `Papers.arxiv_2510_20934.besselEvalIv_sound`.

## Source correspondence

Supports the certified Grozev–Rahman quadrature evaluation for Lemma 7 and
Lemma 8 of `SFE.tex` (`arXiv:2510.20934v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20934

open Filter Set
open scoped Nat Topology Real

/-! ### 1. Scaled integer interval arithmetic -/

/-- Base coordinate scale `10 ^ 20` for certified zero and Bessel value enclosures. -/
def certScale : ℕ := 10 ^ 20

/-- Internal Hankel and trigonometric Horner scale `10 ^ 24`. -/
def hornerScale : ℕ := 10 ^ 24

/-- Internal Taylor Horner scale `10 ^ 32` on `[0, 26]`. -/
def taylorScale : ℕ := 10 ^ 32

/-- Certified lower integer bound on `10 ^ 20 * π` (`Real.pi_gt_d20`). -/
def piLoNat : ℕ := 314159265358979323846

/-- Certified upper integer bound on `10 ^ 20 * π` (`Real.pi_lt_d20`). -/
def piHiNat : ℕ := 314159265358979323847

/-- Floor division `⌊a / b⌋` on `ℤ` for `b : ℕ`. -/
def fdivZ (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

/-- Ceiling division `⌈a / b⌉` on `ℤ` for `b : ℕ`. -/
def cdivZ (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

/-- Interval multiplication on `ℤ × ℤ`. -/
def mulIvZ (u v : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := u.1 * v.1
  let p2 := u.1 * v.2
  let p3 := u.2 * v.1
  let p4 := u.2 * v.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- Squared interval `[lo, hi] ↦ [sqLo, sqHi]` on `ℤ × ℤ` with `ℕ × ℕ` output. -/
def sqIvZ (u : ℤ × ℤ) : ℕ × ℕ :=
  let hiZ := max (-u.1) (max u.1 (max (-u.2) u.2))
  let hi := hiZ.toNat
  if u.1 ≤ 0 ∧ 0 ≤ u.2 then (0, hi * hi)
  else
    let loZ := if 0 < u.1 then u.1 else -u.2
    let lo := loZ.toNat
    (lo * lo, hi * hi)

lemma fdivZ_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (fdivZ a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Int.ediv_mul_le a hbZ.ne'

lemma le_cdivZ (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivZ a b : ℝ) := by
  have h := fdivZ_le (-a) hb
  simp only [cdivZ, fdivZ, Int.cast_neg, neg_div] at h ⊢
  linarith

lemma mem_mulIvZ {x y : ℝ} {u v : ℤ × ℤ}
    (hu : (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ)) (hv : (v.1 : ℝ) ≤ y ∧ y ≤ (v.2 : ℝ)) :
    ((mulIvZ u v).1 : ℝ) ≤ x * y ∧ x * y ≤ ((mulIvZ u v).2 : ℝ) := by
  dsimp only [mulIvZ]
  push_cast
  have h1 : min ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2) ≤ (u.1 : ℝ) * y ∧
      (u.1 : ℝ) * y ≤ max ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2) := by
    rcases le_total 0 (u.1 : ℝ) with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 h),
        (mul_le_mul_of_nonneg_left hv.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 h),
        (mul_le_mul_of_nonpos_left hv.1 h).trans (le_max_left _ _)⟩
  have h2 : min ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2) ≤ (u.2 : ℝ) * y ∧
      (u.2 : ℝ) * y ≤ max ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2) := by
    rcases le_total 0 (u.2 : ℝ) with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 h),
        (mul_le_mul_of_nonneg_left hv.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 h),
        (mul_le_mul_of_nonpos_left hv.1 h).trans (le_max_left _ _)⟩
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (h1.1.trans (mul_le_mul_of_nonneg_right hu.1 hy)),
      (mul_le_mul_of_nonneg_right hu.2 hy).trans (h2.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (h2.1.trans (mul_le_mul_of_nonpos_right hu.2 hy)),
      (mul_le_mul_of_nonpos_right hu.1 hy).trans (h1.2.trans (le_max_left _ _))⟩

lemma mem_sqIvZ {x : ℝ} {u : ℤ × ℤ} (hu : (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ)) :
    ((sqIvZ u).1 : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ ((sqIvZ u).2 : ℝ) := by
  have hle_u : u.1 ≤ u.2 := by
    have : (u.1 : ℝ) ≤ (u.2 : ℝ) := hu.1.trans hu.2
    exact_mod_cast this
  dsimp only [sqIvZ]
  set hiZ : ℤ := max (-u.1) (max u.1 (max (-u.2) u.2))
  have hhiZ_nn : 0 ≤ hiZ := by
    have h1 : -u.1 ≤ hiZ := le_max_left _ _
    have h2 : u.1 ≤ hiZ := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hhi_cast : ((hiZ.toNat : ℕ) : ℝ) = (hiZ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hhiZ_nn
  have hhi_bd : -(hiZ : ℝ) ≤ x ∧ x ≤ (hiZ : ℝ) := by
    have h1 : (-u.1 : ℤ) ≤ hiZ := le_max_left _ _
    have h2 : u.2 ≤ hiZ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1R : -(u.1 : ℝ) ≤ (hiZ : ℝ) := by exact_mod_cast h1
    have h2R : (u.2 : ℝ) ≤ (hiZ : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hhi_sq : x ^ 2 ≤ ((hiZ.toNat * hiZ.toNat : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hhi_cast]
    nlinarith [hhi_bd.1, hhi_bd.2]
  by_cases hz : u.1 ≤ 0 ∧ 0 ≤ u.2
  · simp only [hz, and_self, ↓reduceIte, Nat.cast_zero]
    exact ⟨sq_nonneg x, hhi_sq⟩
  · simp only [hz, ↓reduceIte]
    refine ⟨?_, hhi_sq⟩
    by_cases hpos : 0 < u.1
    · simp only [hpos, ↓reduceIte]
      have hcast : ((u.1.toNat : ℕ) : ℝ) = (u.1 : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos.le
      rw [Nat.cast_mul, hcast]
      have hu1_nn : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hpos.le
      nlinarith [hu.1]
    · simp only [hpos, ↓reduceIte]
      have hu2_neg : u.2 < 0 := by omega
      have hcast : (((-u.2).toNat : ℕ) : ℝ) = -(u.2 : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -u.2), Int.cast_neg]
      rw [Nat.cast_mul, hcast]
      have hu2_lt : (u.2 : ℝ) < 0 := by exact_mod_cast hu2_neg
      nlinarith [hu.2]

lemma pi_bounds_nat :
    (piLoNat : ℝ) / (certScale : ℝ) < π ∧ π < (piHiNat : ℝ) / (certScale : ℝ) := by
  dsimp only [piLoNat, piHiNat, certScale]
  exact ⟨lt_of_le_of_lt (by norm_num) Real.pi_gt_d20,
    lt_of_lt_of_le Real.pi_lt_d20 (by norm_num)⟩

lemma certScale_pos : (0 : ℝ) < (certScale : ℝ) := by
  dsimp only [certScale]; positivity

lemma certScale_sq_eq : (certScale : ℝ) ^ 2 = (10 ^ 9 : ℝ) * (10 ^ 31 : ℝ) := by
  dsimp only [certScale]; norm_num

lemma le_ceilDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at h
  have hm := Nat.mod_lt (a + b - 1) hb
  omega

/-! ### 2. Unified alternating-series backward Horner engine -/

private lemma tsum_alternating_mem_Icc {t : ℕ → ℝ} (ht_sum : Summable t) {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (ht0 : t 0 = 1) (ht_rec : ∀ k, t (k + 1) = -c k * t k) :
    0 ≤ ∑' k : ℕ, t k ∧ (∑' k : ℕ, t k) ≤ 1 := by
  let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * t k
  have hu_pos : ∀ k, 0 ≤ u k ∧ t k = (-1 : ℝ) ^ k * u k := by
    intro k
    induction k with
    | zero => simp [u, ht0]
    | succ k ih =>
      have htk : t (k + 1) = (-1 : ℝ) ^ (k + 1) * (c k * u k) := by
        rw [ht_rec, ih.2, pow_succ]; ring
      have huk : u (k + 1) = c k * u k := by
        dsimp [u]; rw [htk, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k + 1, by omega⟩, one_mul]
      exact ⟨huk ▸ mul_nonneg (hc0 k) ih.1, huk ▸ htk⟩
  have hu_rec : ∀ k, u (k + 1) = c k * u k := fun k ↦ by
    have htk : t (k + 1) = (-1 : ℝ) ^ (k + 1) * (c k * u k) := by
      rw [ht_rec, (hu_pos k).2, pow_succ]; ring
    dsimp [u]
    rw [htk, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k + 1, by omega⟩, one_mul]
  have hse : Summable (fun m : ℕ ↦ t (2 * m)) := ht_sum.comp_injective fun _ _ h ↦ by omega
  have hso : Summable (fun m : ℕ ↦ t (2 * m + 1)) := ht_sum.comp_injective fun _ _ h ↦ by omega
  constructor
  · rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
    refine tsum_nonneg fun m ↦ ?_
    rw [(hu_pos (2 * m)).2, (hu_pos (2 * m + 1)).2, hu_rec (2 * m),
      Even.neg_one_pow ⟨m, by omega⟩, Odd.neg_one_pow ⟨m, rfl⟩]
    nlinarith [(hu_pos (2 * m)).1, hc1 (2 * m)]
  · have hshift := (Summable.sum_add_tsum_nat_add 1 ht_sum).symm
    rw [Finset.sum_range_one, ht0] at hshift
    rw [hshift]
    have hs1 : Summable (fun k : ℕ ↦ t (k + 1)) := (summable_nat_add_iff 1).mpr ht_sum
    have hse1 : Summable (fun m : ℕ ↦ t (2 * m + 1)) := hs1.comp_injective fun _ _ h ↦ by omega
    have hso1 : Summable (fun m : ℕ ↦ t (2 * m + 1 + 1)) := hs1.comp_injective fun _ _ h ↦ by omega
    have hneg : ∑' k : ℕ, t (k + 1) ≤ 0 := by
      rw [← tsum_even_add_odd hse1 hso1, ← hse1.tsum_add hso1]
      refine tsum_nonpos fun m ↦ ?_
      rw [show 2 * m + 1 + 1 = (2 * m + 1) + 1 by rfl, (hu_pos (2 * m + 1)).2,
        (hu_pos ((2 * m + 1) + 1)).2, hu_rec (2 * m + 1),
        Odd.neg_one_pow ⟨m, rfl⟩, Even.neg_one_pow ⟨m + 1, by ring⟩]
      nlinarith [(hu_pos (2 * m + 1)).1, hc1 (2 * m + 1)]
    linarith

/-- Backward Horner step `scale - (y * acc) / den` for alternating power series. -/
def altHornerStep (scale yNum yDen d : ℕ) (iv : ℤ × ℤ) : ℤ × ℤ :=
  let den := yDen * d
  ((scale : ℤ) - cdivZ ((yNum : ℤ) * iv.2) den,
   (scale : ℤ) - fdivZ ((yNum : ℤ) * iv.1) den)

/-- Generic `rem`-step backward Horner loop from index `rem` down to `0`. -/
def altHornerLoop (scale yNum yDen : ℕ) (dFn : ℕ → ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, iv => iv
  | j + 1, iv => altHornerLoop scale yNum yDen dFn j (altHornerStep scale yNum yDen (dFn j) iv)

private lemma altHornerStep_sound {scale : ℕ} (hScale : 0 < scale) {y : ℝ} {yNum yDen d : ℕ}
    (hyDen : 0 < yDen) (hd : 0 < d) (hy : y = (yNum : ℝ) / (yDen : ℝ)) {val : ℝ} {iv : ℤ × ℤ}
    (hiv : (iv.1 : ℝ) / (scale : ℝ) ≤ val ∧ val ≤ (iv.2 : ℝ) / (scale : ℝ)) :
    ((altHornerStep scale yNum yDen d iv).1 : ℝ) / (scale : ℝ) ≤ 1 - (y / (d : ℝ)) * val ∧
      1 - (y / (d : ℝ)) * val ≤ ((altHornerStep scale yNum yDen d iv).2 : ℝ) / (scale : ℝ) := by
  have hB : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hScale
  have hden : 0 < yDen * d := Nat.mul_pos hyDen hd
  have hdenR : (0 : ℝ) < ((yDen * d : ℕ) : ℝ) := by exact_mod_cast hden
  have hrew : (y / (d : ℝ)) * val =
      ((yNum : ℝ) * (val * (scale : ℝ)) / ((yDen * d : ℕ) : ℝ)) / (scale : ℝ) := by
    rw [hy, Nat.cast_mul]; field_simp [hB.ne']
  have hv1 : (iv.1 : ℝ) ≤ val * (scale : ℝ) := (div_le_iff₀ hB).mp hiv.1
  have hv2 : val * (scale : ℝ) ≤ (iv.2 : ℝ) := (le_div_iff₀ hB).mp hiv.2
  have hm1 : (((yNum : ℤ) * iv.1 : ℤ) : ℝ) ≤ (yNum : ℝ) * (val * (scale : ℝ)) := by
    push_cast; exact mul_le_mul_of_nonneg_left hv1 (Nat.cast_nonneg yNum)
  have hm2 : (yNum : ℝ) * (val * (scale : ℝ)) ≤ (((yNum : ℤ) * iv.2 : ℤ) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left hv2 (Nat.cast_nonneg yNum)
  have hlo : (yNum : ℝ) * (val * (scale : ℝ)) / ((yDen * d : ℕ) : ℝ) ≤
      (cdivZ ((yNum : ℤ) * iv.2) (yDen * d) : ℝ) :=
    (div_le_div_of_nonneg_right hm2 hdenR.le).trans (le_cdivZ _ hden)
  have hhi : (fdivZ ((yNum : ℤ) * iv.1) (yDen * d) : ℝ) ≤
      (yNum : ℝ) * (val * (scale : ℝ)) / ((yDen * d : ℕ) : ℝ) :=
    (fdivZ_le _ hden).trans (div_le_div_of_nonneg_right hm1 hdenR.le)
  dsimp only [altHornerStep]
  rw [hrew, Int.cast_sub, Int.cast_sub, Int.cast_natCast]
  constructor
  · rw [div_le_iff₀ hB, sub_mul, div_mul_cancel₀ _ hB.ne']; linarith
  · rw [le_div_iff₀ hB, sub_mul, div_mul_cancel₀ _ hB.ne']; linarith

private lemma altHornerLoop_sound {scale : ℕ} (hScale : 0 < scale) {t : ℕ → ℝ} (ht_sum : Summable t)
    {y : ℝ} (hy_pos : 0 < y) {yNum yDen : ℕ} (hyDen : 0 < yDen)
    (hy : y = (yNum : ℝ) / (yDen : ℝ)) {dFn : ℕ → ℕ} (hd_pos : ∀ j, 0 < dFn j)
    (ht_ne : ∀ j, t j ≠ 0) (ht0 : t 0 = 1)
    (ht_rec : ∀ j, t (j + 1) = -(y / (dFn j : ℝ)) * t j)
    (M : ℕ) (hM_le : ∀ k, y ≤ (dFn (k + M) : ℝ)) :
    ((altHornerLoop scale yNum yDen dFn M (0, (scale : ℤ))).1 : ℝ) / (scale : ℝ) ≤
        (∑' k : ℕ, t k) ∧
      (∑' k : ℕ, t k) ≤
        ((altHornerLoop scale yNum yDen dFn M (0, (scale : ℤ))).2 : ℝ) / (scale : ℝ) := by
  have hSR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hScale
  let F : ℕ → ℝ := fun j ↦ (t j)⁻¹ * ∑' k : ℕ, t (k + j)
  have hF_rec : ∀ j, F j = 1 - (y / (dFn j : ℝ)) * F (j + 1) := fun j ↦ by
    have hs : Summable (fun k : ℕ ↦ t (k + j)) := (summable_nat_add_iff j).mpr ht_sum
    have hsplit : (∑' k : ℕ, t (k + j)) = t j + ∑' k : ℕ, t (k + (j + 1)) := by
      have h1 := (Summable.sum_add_tsum_nat_add 1 hs).symm
      rw [Finset.sum_range_one, zero_add] at h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h1
    dsimp only [F]
    rw [hsplit, mul_add, inv_mul_cancel₀ (ht_ne j), ht_rec j]
    have hdR : (dFn j : ℝ) ≠ 0 := by exact_mod_cast (hd_pos j).ne'
    field_simp [ht_ne j, hdR, hy_pos.ne']
    ring
  have hFM : 0 ≤ F M ∧ F M ≤ 1 := by
    let g : ℕ → ℝ := fun k ↦ (t M)⁻¹ * t (k + M)
    have hg_sum : Summable g := ((summable_nat_add_iff M).mpr ht_sum).mul_left _
    have hFM_eq : F M = ∑' k : ℕ, g k := by dsimp [F, g]; rw [tsum_mul_left]
    rw [hFM_eq]
    refine tsum_alternating_mem_Icc hg_sum (c := fun k ↦ y / (dFn (k + M) : ℝ))
      (fun k ↦ by positivity)
      (fun k ↦ (div_le_one (by exact_mod_cast hd_pos (k + M))).mpr (hM_le k))
      (by dsimp [g]; rw [zero_add, inv_mul_cancel₀ (ht_ne M)])
      (fun k ↦ by
        dsimp only [g]
        rw [show k + 1 + M = (k + M) + 1 by omega, ht_rec (k + M)]
        ring)
  have hstep : ∀ (j : ℕ) (iv : ℤ × ℤ),
      (iv.1 : ℝ) / (scale : ℝ) ≤ F j ∧ F j ≤ (iv.2 : ℝ) / (scale : ℝ) →
      ((altHornerLoop scale yNum yDen dFn j iv).1 : ℝ) / (scale : ℝ) ≤ F 0 ∧
        F 0 ≤ ((altHornerLoop scale yNum yDen dFn j iv).2 : ℝ) / (scale : ℝ) := by
    intro j
    induction j with
    | zero => intro iv hiv; exact hiv
    | succ j ih =>
      intro iv hiv
      dsimp only [altHornerLoop]
      refine ih _ ?_
      rw [hF_rec j]
      exact altHornerStep_sound hScale hyDen (hd_pos j) hy hiv
  have hF0 : F 0 = ∑' k : ℕ, t k := by simp [F, ht0]
  rw [← hF0]
  exact hstep M (0, (scale : ℤ)) ⟨by simpa using hFM.1, by
    rw [Int.cast_natCast, div_self hSR.ne']; exact hFM.2⟩

/-! ### 3. Certified Taylor enclosures for `besselJ`, `cos`, and `sin` -/

/-- Taylor enclosure of `J_ν(x)` (`ν ∈ {0, 1}`) at `x = xNat / certScale ≤ 26` (`M = 104`),
returning bounds at `taylorScale = 10 ^ 32`. -/
def besselTaylorIv (nu : Bool) (xNat : ℕ) : ℤ × ℤ :=
  if xNat == 0 then
    if nu then (0, 0) else ((taylorScale : ℤ), (taylorScale : ℤ))
  else
    let yNum := xNat * xNat
    let yDen := 4 * certScale * certScale
    let p : ℕ := if nu then 1 else 0
    let iv := altHornerLoop taylorScale yNum yDen
      (fun j ↦ (j + 1) * (j + 1 + p)) 104 (0, (taylorScale : ℤ))
    if nu then
      (fdivZ ((xNat : ℤ) * iv.1) (2 * certScale), cdivZ ((xNat : ℤ) * iv.2) (2 * certScale))
    else iv

/-- Taylor enclosure of `cos φ` for `0 ≤ φLo / certScale ≤ φ ≤ φHi / certScale` (`φLo ≤ 2 * S`). -/
def cosIv (phiLo phiHi : ℕ) : ℤ × ℤ :=
  let iv : ℤ × ℤ :=
    if phiLo == 0 then ((hornerScale : ℤ), (hornerScale : ℤ))
    else altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
      (fun j ↦ (2 * j + 1) * (2 * j + 2)) 15 (0, (hornerScale : ℤ))
  let wid : ℤ := ((phiHi - phiLo : ℕ) : ℤ) * 10000
  (iv.1 - wid, iv.2 + wid)

/-- Taylor enclosure of `sin φ` for `0 ≤ φLo / certScale ≤ φ ≤ φHi / certScale` (`φLo ≤ 2 * S`). -/
def sinIv (phiLo phiHi : ℕ) : ℤ × ℤ :=
  let iv : ℤ × ℤ :=
    if phiLo == 0 then (0, 0)
    else
      let iv0 := altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
        (fun j ↦ (2 * j + 2) * (2 * j + 3)) 15 (0, (hornerScale : ℤ))
      (fdivZ ((phiLo : ℤ) * iv0.1) certScale, cdivZ ((phiLo : ℤ) * iv0.2) certScale)
  let wid : ℤ := ((phiHi - phiLo : ℕ) : ℤ) * 10000
  (iv.1 - wid, iv.2 + wid)

private lemma besselTaylorIv_sound (nu : Bool) {xNat : ℕ} (hx : xNat ≤ 26 * certScale) :
    ((besselTaylorIv nu xNat).1 : ℝ) / (taylorScale : ℝ) ≤
        Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ∧
      Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ≤
        ((besselTaylorIv nu xNat).2 : ℝ) / (taylorScale : ℝ) := by
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hTN : 0 < taylorScale := by dsimp [taylorScale]; positivity
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by exact_mod_cast hTN
  by_cases hx0 : xNat = 0
  · subst hx0
    cases nu
    · simp [besselTaylorIv, div_self hT.ne']
    · have hj10 : Real.besselJ 1 0 = 0 := by simp
      simp [besselTaylorIv, hj10]
  · have hxNat_pos : 0 < xNat := Nat.pos_of_ne_zero hx0
    set x : ℝ := (xNat : ℝ) / (certScale : ℝ)
    have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hxNat_pos) hS
    have hx_le : x ≤ 26 := (div_le_iff₀ hS).mpr (by exact_mod_cast hx)
    set y : ℝ := (x / 2) ^ 2
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hy_eq : y = ((xNat * xNat : ℕ) : ℝ) / ((4 * certScale * certScale : ℕ) : ℝ) := by
      dsimp [y, x]; push_cast; field_simp [hS.ne']; ring
    have hy_le : y ≤ 169 := by dsimp [y]; nlinarith
    let p : ℕ := if nu then 1 else 0
    let t : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * y ^ j * (p ! : ℝ) / ((j ! : ℝ) * ((j + p)! : ℝ))
    have ht_ne : ∀ j, t j ≠ 0 := fun j ↦ div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hy_pos.ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + p))))
    have ht0 : t 0 = 1 := by dsimp [t]; simp [Nat.factorial_ne_zero p]
    have ht_rec : ∀ j, t (j + 1) = -(y / (((j + 1) * (j + 1 + p) : ℕ) : ℝ)) * t j := fun j ↦ by
      dsimp only [t]
      rw [pow_succ (-1 : ℝ) j, pow_succ y j, Nat.factorial_succ j,
        show j + 1 + p = (j + p) + 1 by omega, Nat.factorial_succ (j + p)]
      push_cast
      have hf1 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hf2 : ((j + p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + p))
      field_simp [hf1, hf2]
    let c0 : ℝ := (x / 2) ^ p / (p ! : ℝ)
    have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
    have hsum_scaled : HasSum t (c0⁻¹ * Real.besselJ (p : ℝ) x) :=
      ((Real.hasSum_besselJ_natCast p x).mul_left c0⁻¹).congr_fun fun j ↦ by
        dsimp only [c0, t, y]
        rw [show 2 * j + p = p + 2 * j by omega, pow_add, pow_mul]
        have hxp : (x / 2) ^ p ≠ 0 := pow_ne_zero _ (half_pos hx_pos).ne'
        have hpf : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
        have hf1 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hf2 : ((j + p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + p))
        field_simp [hxp, hpf, hf1, hf2]
    set M0 : ℕ := 104
    have hloop := altHornerLoop_sound hTN hsum_scaled.summable hy_pos
      (by dsimp [certScale]; positivity : 0 < 4 * certScale * certScale) hy_eq
      (fun j ↦ Nat.mul_pos (Nat.succ_pos j) (by omega)) ht_ne ht0 ht_rec M0
      (fun k ↦ by
        have hge : (105 * 105 : ℝ) ≤ (((k + M0 + 1) * (k + M0 + 1 + p) : ℕ) : ℝ) := by
          dsimp [M0]; exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
        linarith)
    rw [hsum_scaled.tsum_eq] at hloop
    set iv := altHornerLoop taylorScale (xNat * xNat) (4 * certScale * certScale)
      (fun j ↦ (j + 1) * (j + 1 + p)) M0 (0, (taylorScale : ℤ))
    have hiv : (iv.1 : ℝ) / taylorScale ≤ c0⁻¹ * Real.besselJ (p : ℝ) x ∧
        c0⁻¹ * Real.besselJ (p : ℝ) x ≤ (iv.2 : ℝ) / taylorScale := hloop
    have hb_eq : besselTaylorIv nu xNat =
        (if nu then (fdivZ ((xNat : ℤ) * iv.1) (2 * certScale),
          cdivZ ((xNat : ℤ) * iv.2) (2 * certScale)) else iv) := by
      simp [besselTaylorIv, hx0, iv, p, M0]
    rw [hb_eq]
    cases nu with
    | false =>
      have hc0_one : c0 = 1 := by simp [c0, p]
      simpa [p, hc0_one] using hiv
    | true =>
      simp only [↓reduceIte]
      have hp1 : (p : ℝ) = 1 := by simp [p]
      have hc0_val : c0 = (xNat : ℝ) / ((2 * certScale : ℕ) : ℝ) := by
        dsimp [c0, p, x]; push_cast; ring
      have hm1 : c0 * ((iv.1 : ℝ) / taylorScale) ≤ Real.besselJ 1 x := by
        have h := mul_le_mul_of_nonneg_left hiv.1 hc0_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc0_pos.ne', one_mul, hp1] at h
      have hm2 : Real.besselJ 1 x ≤ c0 * ((iv.2 : ℝ) / taylorScale) := by
        have h := mul_le_mul_of_nonneg_left hiv.2 hc0_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc0_pos.ne', one_mul, hp1] at h
      have h2S : 0 < 2 * certScale := by dsimp [certScale]; positivity
      constructor
      · calc (fdivZ ((xNat : ℤ) * iv.1) (2 * certScale) : ℝ) / taylorScale
            ≤ (((xNat : ℤ) * iv.1 : ℤ) : ℝ) / ((2 * certScale : ℕ) : ℝ) / taylorScale :=
              div_le_div_of_nonneg_right (fdivZ_le _ h2S) hT.le
          _ = c0 * ((iv.1 : ℝ) / taylorScale) := by rw [hc0_val]; push_cast; ring
          _ ≤ Real.besselJ 1 x := hm1
      · calc Real.besselJ 1 x ≤ c0 * ((iv.2 : ℝ) / taylorScale) := hm2
          _ = (((xNat : ℤ) * iv.2 : ℤ) : ℝ) / ((2 * certScale : ℕ) : ℝ) / taylorScale := by
              rw [hc0_val]; push_cast; ring
          _ ≤ (cdivZ ((xNat : ℤ) * iv.2) (2 * certScale) : ℝ) / taylorScale :=
              div_le_div_of_nonneg_right (le_cdivZ _ h2S) hT.le

private lemma cosIv_sinIv_sound {phi : ℝ} {phiLo phiHi : ℕ}
    (hlo : (phiLo : ℝ) / (certScale : ℝ) ≤ phi)
    (hhi : phi ≤ (phiHi : ℝ) / (certScale : ℝ))
    (h2 : phiLo ≤ 2 * certScale) :
    ((cosIv phiLo phiHi).1 : ℝ) / (hornerScale : ℝ) ≤ Real.cos phi ∧
      Real.cos phi ≤ ((cosIv phiLo phiHi).2 : ℝ) / (hornerScale : ℝ) ∧
      ((sinIv phiLo phiHi).1 : ℝ) / (hornerScale : ℝ) ≤ Real.sin phi ∧
      Real.sin phi ≤ ((sinIv phiLo phiHi).2 : ℝ) / (hornerScale : ℝ) := by
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hBN : 0 < hornerScale := by dsimp [hornerScale]; positivity
  have hB : (0 : ℝ) < (hornerScale : ℝ) := by exact_mod_cast hBN
  have hle_nat : phiLo ≤ phiHi := by
    have := hlo.trans hhi; rw [div_le_div_iff_of_pos_right hS] at this; exact_mod_cast this
  set φ₀ : ℝ := (phiLo : ℝ) / (certScale : ℝ)
  have hφ₀_le : φ₀ ≤ 2 := (div_le_iff₀ hS).mpr (by exact_mod_cast h2)
  have hdiff : |phi - φ₀| ≤ ((phiHi - phiLo : ℕ) : ℝ) / (certScale : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), Nat.cast_sub hle_nat, sub_div]; linarith
  have hwid : (((phiHi - phiLo : ℕ) : ℝ) * 10000) / (hornerScale : ℝ) =
      ((phiHi - phiLo : ℕ) : ℝ) / (certScale : ℝ) := by
    dsimp [hornerScale, certScale]; ring
  set M15 : ℕ := 15
  set cIv0 : ℤ × ℤ :=
    if phiLo == 0 then ((hornerScale : ℤ), (hornerScale : ℤ))
    else altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
      (fun j ↦ (2 * j + 1) * (2 * j + 2)) M15 (0, (hornerScale : ℤ))
  set sIv0 : ℤ × ℤ :=
    if phiLo == 0 then (0, 0)
    else
      let iv0 := altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
        (fun j ↦ (2 * j + 2) * (2 * j + 3)) M15 (0, (hornerScale : ℤ))
      (fdivZ ((phiLo : ℤ) * iv0.1) certScale, cdivZ ((phiLo : ℤ) * iv0.2) certScale)
  have hcs0 : ((cIv0.1 : ℝ) / hornerScale ≤ Real.cos φ₀ ∧
      Real.cos φ₀ ≤ (cIv0.2 : ℝ) / hornerScale) ∧
      ((sIv0.1 : ℝ) / hornerScale ≤ Real.sin φ₀ ∧
      Real.sin φ₀ ≤ (sIv0.2 : ℝ) / hornerScale) := by
    by_cases hp0 : phiLo = 0
    · subst hp0
      simp [cIv0, sIv0, φ₀, div_self hB.ne']
    · have hp_pos : 0 < phiLo := Nat.pos_of_ne_zero hp0
      have hpos : 0 < φ₀ := div_pos (Nat.cast_pos.mpr hp_pos) hS
      set y : ℝ := φ₀ ^ 2
      have hy_pos : 0 < y := sq_pos_of_pos hpos
      have hy_eq : y = ((phiLo * phiLo : ℕ) : ℝ) / ((certScale * certScale : ℕ) : ℝ) := by
        dsimp [y, φ₀]; push_cast; ring
      have hy_le : y ≤ 4 := by dsimp [y]; nlinarith
      have hSS : 0 < certScale * certScale := by dsimp [certScale]; positivity
      let uc : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * φ₀ ^ (2 * j) / ((2 * j)! : ℝ)
      have huc_ne : ∀ j, uc j ≠ 0 := fun j ↦ div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hpos.ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have huc_rec : ∀ j, uc (j + 1) = -(y / (((2 * j + 1) * (2 * j + 2) : ℕ) : ℝ)) * uc j :=
        fun j ↦ by
          dsimp only [uc, y]
          rw [pow_succ (-1 : ℝ) j, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
            Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
            pow_succ φ₀ (2 * j + 1), pow_succ φ₀ (2 * j)]
          push_cast
          have hf : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hf]; ring
      have hlc := altHornerLoop_sound hBN (Real.hasSum_cos φ₀).summable hy_pos hSS hy_eq
        (fun j ↦ by positivity) huc_ne (by dsimp [uc]; simp) huc_rec M15 (fun k ↦ by
          have : (31 * 32 : ℝ) ≤ (((2 * (k + M15) + 1) * (2 * (k + M15) + 2) : ℕ) : ℝ) := by
            dsimp [M15]; exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
          linarith)
      rw [(Real.hasSum_cos φ₀).tsum_eq] at hlc
      let us : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * φ₀ ^ (2 * j) / ((2 * j + 1)! : ℝ)
      have hus_ne : ∀ j, us j ≠ 0 := fun j ↦ div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hpos.ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hus_rec : ∀ j, us (j + 1) = -(y / (((2 * j + 2) * (2 * j + 3) : ℕ) : ℝ)) * us j :=
        fun j ↦ by
          dsimp only [us, y]
          rw [pow_succ (-1 : ℝ) j, show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega,
            Nat.factorial_succ (2 * j + 2), show 2 * j + 2 = (2 * j + 1) + 1 by omega,
            Nat.factorial_succ (2 * j + 1), show 2 * (j + 1) = 2 * j + 2 by omega,
            pow_add φ₀ (2 * j) 2]
          push_cast
          have hf : ((2 * j + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hf]; ring
      have hss : HasSum us (φ₀⁻¹ * Real.sin φ₀) :=
        ((Real.hasSum_sin φ₀).mul_left φ₀⁻¹).congr_fun fun j ↦ by
          dsimp only [us]; rw [pow_succ φ₀ (2 * j)]; field_simp [hpos.ne']
      have hls := altHornerLoop_sound hBN hss.summable hy_pos hSS hy_eq
        (fun j ↦ by positivity) hus_ne (by dsimp [us]; simp) hus_rec M15 (fun k ↦ by
          have : (32 * 33 : ℝ) ≤ (((2 * (k + M15) + 2) * (2 * (k + M15) + 3) : ℕ) : ℝ) := by
            dsimp [M15]; exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
          linarith)
      rw [hss.tsum_eq] at hls
      set ivs := altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
        (fun j ↦ (2 * j + 2) * (2 * j + 3)) M15 (0, (hornerScale : ℤ))
      have hm1 : φ₀ * ((ivs.1 : ℝ) / hornerScale) ≤ Real.sin φ₀ := by
        have h := mul_le_mul_of_nonneg_left hls.1 hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
      have hm2 : Real.sin φ₀ ≤ φ₀ * ((ivs.2 : ℝ) / hornerScale) := by
        have h := mul_le_mul_of_nonneg_left hls.2 hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
      have hSc : 0 < certScale := by dsimp [certScale]; positivity
      have hc_eq : cIv0 = altHornerLoop hornerScale (phiLo * phiLo) (certScale * certScale)
          (fun j ↦ (2 * j + 1) * (2 * j + 2)) M15 (0, (hornerScale : ℤ)) := by
        simp [cIv0, hp0]
      have hs_eq : sIv0 = (fdivZ ((phiLo : ℤ) * ivs.1) certScale,
          cdivZ ((phiLo : ℤ) * ivs.2) certScale) := by
        simp [sIv0, hp0, ivs]
      rw [hc_eq, hs_eq]
      refine ⟨hlc, ?_, ?_⟩
      · calc (fdivZ ((phiLo : ℤ) * ivs.1) certScale : ℝ) / hornerScale
            ≤ (((phiLo : ℤ) * ivs.1 : ℤ) : ℝ) / certScale / hornerScale :=
              div_le_div_of_nonneg_right (fdivZ_le _ hSc) hB.le
          _ = φ₀ * ((ivs.1 : ℝ) / hornerScale) := by dsimp [φ₀]; push_cast; ring
          _ ≤ Real.sin φ₀ := hm1
      · calc Real.sin φ₀ ≤ φ₀ * ((ivs.2 : ℝ) / hornerScale) := hm2
          _ = (((phiLo : ℤ) * ivs.2 : ℤ) : ℝ) / certScale / hornerScale := by
              dsimp [φ₀]; push_cast; ring
          _ ≤ (cdivZ ((phiLo : ℤ) * ivs.2) certScale : ℝ) / hornerScale :=
              div_le_div_of_nonneg_right (le_cdivZ _ hSc) hB.le
  have hcos_lip := (Real.abs_cos_sub_cos_le phi φ₀).trans hdiff
  have hsin_lip := (Real.abs_sin_sub_sin_le phi φ₀).trans hdiff
  rw [abs_le] at hcos_lip hsin_lip
  have hcos_eq : cosIv phiLo phiHi =
      (cIv0.1 - ((phiHi - phiLo : ℕ) : ℤ) * 10000,
       cIv0.2 + ((phiHi - phiLo : ℕ) : ℤ) * 10000) := rfl
  have hsin_eq : sinIv phiLo phiHi =
      (sIv0.1 - ((phiHi - phiLo : ℕ) : ℤ) * 10000,
       sIv0.2 + ((phiHi - phiLo : ℕ) : ℤ) * 10000) := rfl
  rw [hcos_eq, hsin_eq]
  dsimp only
  rw [Int.cast_sub, sub_div, Int.cast_add, add_div,
    Int.cast_sub, sub_div, Int.cast_add, add_div]
  push_cast
  rw [hwid]
  exact ⟨by linarith [hcs0.1.1, hcos_lip.1], by linarith [hcs0.1.2, hcos_lip.2],
    by linarith [hcs0.2.1, hsin_lip.1], by linarith [hcs0.2.2, hsin_lip.2]⟩

/-! ### 4. Certified `N = 12` Hankel enclosure for `J_0` and `J_1` on `x > 26` -/

/-- Exact `10 ^ 24`-scaled integer enclosures for `(-1)^j * hankelCoeff ν (2 * j + odd)`
(`ν ∈ {0, 1}`, `0 ≤ j < 12`). -/
def hankelCoeffIv (nu isOdd : Bool) (j : ℕ) : ℤ × ℤ :=
  match nu, isOdd, j with
  | false, false, 0 => (1000000000000000000000000, 1000000000000000000000000)
  | false, false, 1 => (-70312500000000000000000, -70312500000000000000000)
  | false, false, 2 => (112152099609375000000000, 112152099609375000000000)
  | false, false, 3 => (-572501420974731445312500, -572501420974731445312500)
  | false, false, 4 => (6074042001273483037948608, 6074042001273483037948609)
  | false, false, 5 => (-110017140269246738171204925, -110017140269246738171204924)
  | false, false, 6 => (3038090510922384268610585422, 3038090510922384268610585423)
  | false, false, 7 => (-118838426256783253123772148286, -118838426256783253123772148285)
  | false, false, 8 => (6252951493434797002466521745854, 6252951493434797002466521745855)
  | false, false, 9 => (-425939216504766905188694938317689, -425939216504766905188694938317688)
  | false, false, 10 => (36468400807065558534632189416820238, 36468400807065558534632189416820239)
  | false, false, 11 =>
      (-3833534661393944467161431194111497016, -3833534661393944467161431194111497015)
  | false, true, 0 => (-125000000000000000000000, -125000000000000000000000)
  | false, true, 1 => (73242187500000000000000, 73242187500000000000000)
  | false, true, 2 => (-227108001708984375000000, -227108001708984375000000)
  | false, true, 3 => (1727727502584457397460937, 1727727502584457397460938)
  | false, true, 4 => (-24380529699556063860654831, -24380529699556063860654830)
  | false, true, 5 => (551335896122020585607970133, 551335896122020585607970134)
  | false, true, 6 => (-18257755474293174691169383551, -18257755474293174691169383550)
  | false, true, 7 => (832859304016289298975769805899, 832859304016289298975769805900)
  | false, true, 8 => (-50069589531988925997691486626733, -50069589531988925997691486626732)
  | false, true, 9 => (3836255180230433507916601122084969, 3836255180230433507916601122084970)
  | false, true, 10 =>
      (-364901081884983356528075657200445363, -364901081884983356528075657200445362)
  | false, true, 11 =>
      (42189715702840964923923359609107507919, 42189715702840964923923359609107507920)
  | true, false, 0 => (1000000000000000000000000, 1000000000000000000000000)
  | true, false, 1 => (117187500000000000000000, 117187500000000000000000)
  | true, false, 2 => (-144195556640625000000000, -144195556640625000000000)
  | true, false, 3 => (676592588424682617187500, 676592588424682617187500)
  | true, false, 4 => (-6883914268109947443008423, -6883914268109947443008422)
  | true, false, 5 => (121597891876535868505015969, 121597891876535868505015970)
  | true, false, 6 => (-3302272294480852465881071112, -3302272294480852465881071111)
  | true, false, 7 => (127641272646174605207014529639, 127641272646174605207014529640)
  | true, false, 8 => (-6656367718817687131657910245588, -6656367718817687131657910245587)
  | true, false, 9 => (450278600305039299770906077650127, 450278600305039299770906077650128)
  | true, false, 10 =>
      (-38338575207427894869741532463836661, -38338575207427894869741532463836660)
  | true, false, 11 =>
      (4011838599133197698192195435698078272, 4011838599133197698192195435698078273)
  | true, true, 0 => (375000000000000000000000, 375000000000000000000000)
  | true, true, 1 => (-102539062500000000000000, -102539062500000000000000)
  | true, true, 2 => (277576446533203125000000, 277576446533203125000000)
  | true, true, 3 => (-1993531733751296997070313, -1993531733751296997070312)
  | true, true, 4 => (27248827311268541961908340, 27248827311268541961908341)
  | true, true, 5 => (-603844076705070165189681575, -603844076705070165189681574)
  | true, true, 6 => (19718375912236628666462934234, 19718375912236628666462934235)
  | true, true, 7 => (-890297876707067871318926344238, -890297876707067871318926344237)
  | true, true, 8 => (53104110109685224543006122179867, 53104110109685224543006122179868)
  | true, true, 9 => (-4043620325107754238074255236792265, -4043620325107754238074255236792264)
  | true, true, 10 =>
      (382701134659860593431884225844369526, 382701134659860593431884225844369527)
  | true, true, 11 =>
      (-44064814178522785587208842258401174939, -44064814178522785587208842258401174938)
  | _, _, _ => (0, 0)

private lemma hankelCoeff_bounds (nu : Bool) :
    |Real.hankelCoeff (if nu then 1 else 0) 24| ≤ 51 * 10 ^ 13 ∧
    ∀ {j : ℕ}, j < 12 → ∀ isOdd : Bool,
      ((hankelCoeffIv nu isOdd j).1 : ℝ) / (hornerScale : ℝ) ≤
          (-1 : ℝ) ^ j * Real.hankelCoeff (if nu then 1 else 0) (2 * j + if isOdd then 1 else 0) ∧
        (-1 : ℝ) ^ j * Real.hankelCoeff (if nu then 1 else 0) (2 * j + if isOdd then 1 else 0) ≤
          ((hankelCoeffIv nu isOdd j).2 : ℝ) / (hornerScale : ℝ) := by
  cases nu with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : Real.hankelCoeff 0 0 = 1 := Real.hankelCoeff_zero 0
    have h1 : Real.hankelCoeff 0 1 = -1 / 8 :=
      (Real.hankelCoeff_succ 0 0).trans (by rw [h0]; norm_num)
    have h2 : Real.hankelCoeff 0 2 = 9 / 128 :=
      (Real.hankelCoeff_succ 0 1).trans (by rw [h1]; norm_num)
    have h3 : Real.hankelCoeff 0 3 = -75 / 1024 :=
      (Real.hankelCoeff_succ 0 2).trans (by rw [h2]; norm_num)
    have h4 : Real.hankelCoeff 0 4 = 3675 / 32768 :=
      (Real.hankelCoeff_succ 0 3).trans (by rw [h3]; norm_num)
    have h5 : Real.hankelCoeff 0 5 = -59535 / 262144 :=
      (Real.hankelCoeff_succ 0 4).trans (by rw [h4]; norm_num)
    have h6 : Real.hankelCoeff 0 6 = 2401245 / 4194304 :=
      (Real.hankelCoeff_succ 0 5).trans (by rw [h5]; norm_num)
    have h7 : Real.hankelCoeff 0 7 = -57972915 / 33554432 :=
      (Real.hankelCoeff_succ 0 6).trans (by rw [h6]; norm_num)
    have h8 : Real.hankelCoeff 0 8 = 13043905875 / 2147483648 :=
      (Real.hankelCoeff_succ 0 7).trans (by rw [h7]; norm_num)
    have h9 : Real.hankelCoeff 0 9 = -418854310875 / 17179869184 :=
      (Real.hankelCoeff_succ 0 8).trans (by rw [h8]; norm_num)
    have h10 : Real.hankelCoeff 0 10 = 30241281245175 / 274877906944 :=
      (Real.hankelCoeff_succ 0 9).trans (by rw [h9]; norm_num)
    have h11 : Real.hankelCoeff 0 11 = -1212400457192925 / 2199023255552 :=
      (Real.hankelCoeff_succ 0 10).trans (by rw [h10]; norm_num)
    have h12 : Real.hankelCoeff 0 12 = 213786613951685775 / 70368744177664 :=
      (Real.hankelCoeff_succ 0 11).trans (by rw [h11]; norm_num)
    have h13 : Real.hankelCoeff 0 13 = -10278202593831046875 / 562949953421312 :=
      (Real.hankelCoeff_succ 0 12).trans (by rw [h12]; norm_num)
    have h14 : Real.hankelCoeff 0 14 = 1070401384414690453125 / 9007199254740992 :=
      (Real.hankelCoeff_succ 0 13).trans (by rw [h13]; norm_num)
    have h15 : Real.hankelCoeff 0 15 = -60013837619516978071875 / 72057594037927936 :=
      (Real.hankelCoeff_succ 0 14).trans (by rw [h14]; norm_num)
    have h16 : Real.hankelCoeff 0 16 = 57673297952355815927071875 / 9223372036854775808 :=
      (Real.hankelCoeff_succ 0 15).trans (by rw [h15]; norm_num)
    have h17 : Real.hankelCoeff 0 17 = -3694483615889146090857721875 / 73786976294838206464 :=
      (Real.hankelCoeff_succ 0 16).trans (by rw [h16]; norm_num)
    have h18 : Real.hankelCoeff 0 18 = 502860269940467106811189921875 / 1180591620717411303424 :=
      (Real.hankelCoeff_succ 0 17).trans (by rw [h17]; norm_num)
    have h19 : Real.hankelCoeff 0 19 =
        -36232405765710498380237842265625 / 9444732965739290427392 :=
      (Real.hankelCoeff_succ 0 18).trans (by rw [h18]; norm_num)
    have h20 : Real.hankelCoeff 0 20 =
        11021897833929133607268351617203125 / 302231454903657293676544 :=
      (Real.hankelCoeff_succ 0 19).trans (by rw [h19]; norm_num)
    have h21 : Real.hankelCoeff 0 21 =
        -882276678992136837800861860405640625 / 2417851639229258349412352 :=
      (Real.hankelCoeff_succ 0 20).trans (by rw [h20]; norm_num)
    have h22 : Real.hankelCoeff 0 22 =
        148302689041496455735799416353639046875 / 38685626227668133590597632 :=
      (Real.hankelCoeff_succ 0 21).trans (by rw [h21]; norm_num)
    have h23 : Real.hankelCoeff 0 23 =
        -13057084578653492298477992092005176953125 / 309485009821345068724781056 :=
      (Real.hankelCoeff_succ 0 22).trans (by rw [h22]; norm_num)
    have h24 : Real.hankelCoeff 0 24 =
        9614366611415188162445961510413145296484375 / 19807040628566084398385987584 :=
      (Real.hankelCoeff_succ 0 23).trans (by rw [h23]; norm_num)
    refine ⟨by rw [h24]; norm_num, fun {j} hj isOdd ↦ ?_⟩
    interval_cases j <;> cases isOdd <;>
      simp only [hankelCoeffIv, hornerScale, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero,
        Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23] <;> norm_num
  | true =>
    simp only [↓reduceIte]
    have h0 : Real.hankelCoeff 1 0 = 1 := Real.hankelCoeff_zero 1
    have h1 : Real.hankelCoeff 1 1 = 3 / 8 :=
      (Real.hankelCoeff_succ 1 0).trans (by rw [h0]; norm_num)
    have h2 : Real.hankelCoeff 1 2 = -15 / 128 :=
      (Real.hankelCoeff_succ 1 1).trans (by rw [h1]; norm_num)
    have h3 : Real.hankelCoeff 1 3 = 105 / 1024 :=
      (Real.hankelCoeff_succ 1 2).trans (by rw [h2]; norm_num)
    have h4 : Real.hankelCoeff 1 4 = -4725 / 32768 :=
      (Real.hankelCoeff_succ 1 3).trans (by rw [h3]; norm_num)
    have h5 : Real.hankelCoeff 1 5 = 72765 / 262144 :=
      (Real.hankelCoeff_succ 1 4).trans (by rw [h4]; norm_num)
    have h6 : Real.hankelCoeff 1 6 = -2837835 / 4194304 :=
      (Real.hankelCoeff_succ 1 5).trans (by rw [h5]; norm_num)
    have h7 : Real.hankelCoeff 1 7 = 66891825 / 33554432 :=
      (Real.hankelCoeff_succ 1 6).trans (by rw [h6]; norm_num)
    have h8 : Real.hankelCoeff 1 8 = -14783093325 / 2147483648 :=
      (Real.hankelCoeff_succ 1 7).trans (by rw [h7]; norm_num)
    have h9 : Real.hankelCoeff 1 9 = 468131288625 / 17179869184 :=
      (Real.hankelCoeff_succ 1 8).trans (by rw [h8]; norm_num)
    have h10 : Real.hankelCoeff 1 10 = -33424574007825 / 274877906944 :=
      (Real.hankelCoeff_succ 1 9).trans (by rw [h9]; norm_num)
    have h11 : Real.hankelCoeff 1 11 = 1327867167401775 / 2199023255552 :=
      (Real.hankelCoeff_succ 1 10).trans (by rw [h10]; norm_num)
    have h12 : Real.hankelCoeff 1 12 = -232376754295310625 / 70368744177664 :=
      (Real.hankelCoeff_succ 1 11).trans (by rw [h11]; norm_num)
    have h13 : Real.hankelCoeff 1 13 = 11100458801337530625 / 562949953421312 :=
      (Real.hankelCoeff_succ 1 12).trans (by rw [h12]; norm_num)
    have h14 : Real.hankelCoeff 1 14 = -1149690375852815671875 / 9007199254740992 :=
      (Real.hankelCoeff_succ 1 13).trans (by rw [h13]; norm_num)
    have h15 : Real.hankelCoeff 1 15 = 64152722972587114490625 / 72057594037927936 :=
      (Real.hankelCoeff_succ 1 14).trans (by rw [h14]; norm_num)
    have h16 : Real.hankelCoeff 1 16 = -61394155884765868567528125 / 9223372036854775808 :=
      (Real.hankelCoeff_succ 1 15).trans (by rw [h15]; norm_num)
    have h17 : Real.hankelCoeff 1 17 = 3918391713821821611515765625 / 73786976294838206464 :=
      (Real.hankelCoeff_succ 1 16).trans (by rw [h16]; norm_num)
    have h18 : Real.hankelCoeff 1 18 =
        -531595142508493798628972203125 / 1180591620717411303424 :=
      (Real.hankelCoeff_succ 1 17).trans (by rw [h17]; norm_num)
    have h19 : Real.hankelCoeff 1 19 =
        38190914185478633427818266171875 / 9444732965739290427392 :=
      (Real.hankelCoeff_succ 1 18).trans (by rw [h18]; norm_num)
    have h20 : Real.hankelCoeff 1 20 =
        -11587123363874217382000061956546875 / 302231454903657293676544 :=
      (Real.hankelCoeff_succ 1 19).trans (by rw [h19]; norm_num)
    have h21 : Real.hankelCoeff 1 21 =
        925314565772241073791147804815671875 / 2417851639229258349412352 :=
      (Real.hankelCoeff_succ 1 20).trans (by rw [h20]; norm_num)
    have h22 : Real.hankelCoeff 1 22 =
        -155200488531798616467697063625901328125 / 38685626227668133590597632 :=
      (Real.hankelCoeff_succ 1 21).trans (by rw [h21]; norm_num)
    have h23 : Real.hankelCoeff 1 23 =
        13637399448815869733965902851649851484375 / 309485009821345068724781056 :=
      (Real.hankelCoeff_succ 1 22).trans (by rw [h22]; norm_num)
    have h24 : Real.hankelCoeff 1 24 =
        -10023488594879664254464938595962640841015625 / 19807040628566084398385987584 :=
      (Real.hankelCoeff_succ 1 23).trans (by rw [h23]; norm_num)
    refine ⟨by rw [h24]; norm_num, fun {j} hj isOdd ↦ ?_⟩
    interval_cases j <;> cases isOdd <;>
      simp only [hankelCoeffIv, hornerScale, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero,
        Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23] <;> norm_num

private lemma hankelCoeffIv_sound (nu isOdd : Bool) {j : ℕ} (hj : j < 12) :
    ((hankelCoeffIv nu isOdd j).1 : ℝ) / (hornerScale : ℝ) ≤
        (-1 : ℝ) ^ j * Real.hankelCoeff (if nu then 1 else 0) (2 * j + if isOdd then 1 else 0) ∧
      (-1 : ℝ) ^ j * Real.hankelCoeff (if nu then 1 else 0) (2 * j + if isOdd then 1 else 0) ≤
        ((hankelCoeffIv nu isOdd j).2 : ℝ) / (hornerScale : ℝ) :=
  (hankelCoeff_bounds nu).2 hj isOdd

/-- Backward Horner loop for `hankelEvenPoly` / `hankelOddPoly` (`N = 12`). -/
def hankelPolyLoop (nu isOdd : Bool) (xNat : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, iv => iv
  | j + 1, iv =>
    let c := hankelCoeffIv nu isOdd j
    let s2 : ℤ := (certScale * certScale : ℕ)
    let x2 : ℕ := xNat * xNat
    let iv' : ℤ × ℤ := (c.1 + fdivZ (s2 * iv.1) x2, c.2 + cdivZ (s2 * iv.2) x2)
    hankelPolyLoop nu isOdd xNat j iv'

/-- Certificate check for `sWit` enclosing `√(2 / (π * x)) * certScale` (`x = xNat / S`). -/
def checkSqrtWit (xNat sWit : ℕ) : Bool :=
  let s4 := 2 * certScale * certScale * certScale * certScale
  decide (sWit * sWit * piHiNat * xNat ≤ s4 ∧
    s4 ≤ (sWit + 12) * (sWit + 12) * piLoNat * xNat)

/-- Quadrant dispatch for `(cos(φ + q * π / 2), sin(φ + q * π / 2))`. -/
def quadDispatch (q : ℕ) (cPhi sPhi : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match q % 4 with
  | 0 => (cPhi, sPhi)
  | 1 => ((-sPhi.2, -sPhi.1), cPhi)
  | 2 => ((-cPhi.2, -cPhi.1), (-sPhi.2, -sPhi.1))
  | _ => (sPhi, (-cPhi.2, -cPhi.1))

/-- Phase-reduction guard for `besselHankelIv`. -/
def checkHankelPhase (nu : Bool) (xNat : ℕ) : Bool :=
  let shift : ℕ := if nu then 3 else 1
  let q : ℕ := (4 * xNat - shift * piHiNat) / (2 * piHiNat)
  let m : ℕ := 2 * q + shift
  let phiHi : ℕ := (4 * xNat - m * piLoNat + 3) / 4
  decide (m * piHiNat ≤ 4 * xNat ∧ phiHi ≤ 2 * certScale)

/-- Phase-reduced trigonometric enclosure for `(cos(hankelPhase ν x), sin(hankelPhase ν x))`. -/
def hankelPhaseTrig (nu : Bool) (xNat : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let shift : ℕ := if nu then 3 else 1
  let q : ℕ := (4 * xNat - shift * piHiNat) / (2 * piHiNat)
  let m : ℕ := 2 * q + shift
  let phiLo : ℕ := (4 * xNat - m * piHiNat) / 4
  let phiHi : ℕ := (4 * xNat - m * piLoNat + 3) / 4
  quadDispatch q (cosIv phiLo phiHi) (sinIv phiLo phiHi)

/-- Non-recursive interval combination step for `besselHankelIv`. -/
def besselHankelCombine (xNat sWit : ℕ) (cs : (ℤ × ℤ) × (ℤ × ℤ))
    (evIv odRaw : ℤ × ℤ) : ℤ × ℤ :=
  let odIv : ℤ × ℤ :=
    (fdivZ ((certScale : ℤ) * odRaw.1) xNat, cdivZ ((certScale : ℤ) * odRaw.2) xNat)
  let pEv := mulIvZ cs.1 evIv
  let pOd := mulIvZ cs.2 odIv
  let comb : ℤ × ℤ :=
    (fdivZ (pEv.1 - pOd.2) hornerScale, cdivZ (pEv.2 - pOd.1) hornerScale)
  let sIv : ℤ × ℤ := ((sWit : ℤ) * 10000, ((sWit + 12 : ℕ) : ℤ) * 10000)
  let prod := mulIvZ sIv comb
  let approx : ℤ × ℤ := (fdivZ prod.1 hornerScale, cdivZ prod.2 hornerScale)
  (approx.1 - 10000, approx.2 + 10000)

/-- Hankel `N = 12` enclosure of `J_ν(x)` (`ν ∈ {0, 1}`) at `x = xNat / certScale > 26`. -/
def besselHankelIv (nu : Bool) (xNat sWit : ℕ) : ℤ × ℤ :=
  if checkSqrtWit xNat sWit && checkHankelPhase nu xNat then
    besselHankelCombine xNat sWit (hankelPhaseTrig nu xNat)
      (hankelPolyLoop nu false xNat 12 (0, 0))
      (hankelPolyLoop nu true xNat 12 (0, 0))
  else
    (-2 * (hornerScale : ℤ), 2 * (hornerScale : ℤ))

private noncomputable def hankelTailAux (ν z : ℝ) (odd : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | rem + 1, j =>
    (-1 : ℝ) ^ j * Real.hankelCoeff ν (2 * j + odd) + z * hankelTailAux ν z odd rem (j + 1)

private lemma pow_mul_hankelTailAux (ν z : ℝ) (odd rem : ℕ) :
    ∀ j : ℕ, z ^ j * hankelTailAux ν z odd rem j =
      ∑ i ∈ Finset.range rem,
        (-1 : ℝ) ^ (j + i) * Real.hankelCoeff ν (2 * (j + i) + odd) * z ^ (j + i) := by
  induction rem with
  | zero => intro _; simp [hankelTailAux]
  | succ rem ih =>
    intro j
    have hsum' : (∑ i ∈ Finset.range (rem + 1),
        (-1 : ℝ) ^ (j + i) * Real.hankelCoeff ν (2 * (j + i) + odd) * z ^ (j + i)) =
        (-1 : ℝ) ^ j * Real.hankelCoeff ν (2 * j + odd) * z ^ j +
        ∑ i ∈ Finset.range rem,
          (-1 : ℝ) ^ (j + (i + 1)) * Real.hankelCoeff ν (2 * (j + (i + 1)) + odd) *
            z ^ (j + (i + 1)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [add_zero]
    rw [hankelTailAux, mul_add, show z ^ j * (z * hankelTailAux ν z odd rem (j + 1)) =
      z ^ (j + 1) * hankelTailAux ν z odd rem (j + 1) by rw [pow_succ']; ring,
      ih (j + 1), hsum']
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show j + 1 + i = j + (i + 1) by omega]

private lemma hankelPolyLoop_sound (nu isOdd : Bool) {xNat : ℕ} (hx : 0 < xNat) :
    let x : ℝ := (xNat : ℝ) / (certScale : ℝ)
    let ν : ℝ := if nu then 1 else 0
    let odd : ℕ := if isOdd then 1 else 0
    ((hankelPolyLoop nu isOdd xNat 12 (0, 0)).1 : ℝ) / (hornerScale : ℝ) ≤
        hankelTailAux ν ((x ^ 2)⁻¹) odd 12 0 ∧
      hankelTailAux ν ((x ^ 2)⁻¹) odd 12 0 ≤
        ((hankelPolyLoop nu isOdd xNat 12 (0, 0)).2 : ℝ) / (hornerScale : ℝ) := by
  intro x ν odd
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hB : (0 : ℝ) < (hornerScale : ℝ) := by dsimp [hornerScale]; positivity
  have hx2 : 0 < xNat * xNat := Nat.mul_pos hx hx
  have hx2R : (0 : ℝ) < ((xNat * xNat : ℕ) : ℝ) := by exact_mod_cast hx2
  have hz_eq : (x ^ 2)⁻¹ = ((certScale * certScale : ℕ) : ℝ) / ((xNat * xNat : ℕ) : ℝ) := by
    dsimp [x]; push_cast; field_simp [hS.ne', (show (xNat : ℝ) ≠ 0 by positivity)]
  have hstep : ∀ (k : ℕ), k ≤ 12 → ∀ (acc : ℤ × ℤ),
      (acc.1 : ℝ) / (hornerScale : ℝ) ≤ hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - k) k ∧
        hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - k) k ≤ (acc.2 : ℝ) / (hornerScale : ℝ) →
      ((hankelPolyLoop nu isOdd xNat k acc).1 : ℝ) / (hornerScale : ℝ) ≤
          hankelTailAux ν ((x ^ 2)⁻¹) odd 12 0 ∧
        hankelTailAux ν ((x ^ 2)⁻¹) odd 12 0 ≤
          ((hankelPolyLoop nu isOdd xNat k acc).2 : ℝ) / (hornerScale : ℝ) := by
    intro k
    induction k with
    | zero => intro _ acc hacc; exact hacc
    | succ j ih =>
      intro hj acc hacc
      have hj_lt : j < 12 := by omega
      dsimp only [hankelPolyLoop]
      refine ih (by omega) _ ?_
      have hsub : 12 - j = (12 - (j + 1)) + 1 := by omega
      rw [hsub, hankelTailAux]
      have hc := hankelCoeffIv_sound nu isOdd hj_lt
      have h1 : (acc.1 : ℝ) ≤ hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) *
          (hornerScale : ℝ) := (div_le_iff₀ hB).mp hacc.1
      have h2 : hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) * (hornerScale : ℝ) ≤
          (acc.2 : ℝ) := (le_div_iff₀ hB).mp hacc.2
      have hprod : (x ^ 2)⁻¹ * hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) =
          (((certScale * certScale : ℕ) : ℝ) *
            (hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) * (hornerScale : ℝ)) /
            ((xNat * xNat : ℕ) : ℝ)) / (hornerScale : ℝ) := by
        rw [hz_eq]; field_simp [hB.ne', hx2R.ne']
      rw [hprod]
      have hm1 : ((((certScale * certScale : ℕ) : ℤ) * acc.1 : ℤ) : ℝ) ≤
          ((certScale * certScale : ℕ) : ℝ) *
            (hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) * (hornerScale : ℝ)) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have hm2 : ((certScale * certScale : ℕ) : ℝ) *
            (hankelTailAux ν ((x ^ 2)⁻¹) odd (12 - (j + 1)) (j + 1) * (hornerScale : ℝ)) ≤
          ((((certScale * certScale : ℕ) : ℤ) * acc.2 : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      constructor
      · rw [Int.cast_add, add_div]
        exact add_le_add hc.1 (div_le_div_of_nonneg_right
          ((fdivZ_le _ hx2).trans (div_le_div_of_nonneg_right hm1 hx2R.le)) hB.le)
      · rw [Int.cast_add, add_div]
        exact add_le_add hc.2 (div_le_div_of_nonneg_right
          ((div_le_div_of_nonneg_right hm2 hx2R.le).trans (le_cdivZ _ hx2)) hB.le)
  exact hstep 12 le_rfl (0, 0) (by simp [hankelTailAux])

private lemma cos_sin_add_mul_pi_div_two (q : ℕ) (phi : ℝ) :
    (q % 4 = 0 → Real.cos (phi + (q : ℝ) * (π / 2)) = Real.cos phi ∧
        Real.sin (phi + (q : ℝ) * (π / 2)) = Real.sin phi) ∧
    (q % 4 = 1 → Real.cos (phi + (q : ℝ) * (π / 2)) = -Real.sin phi ∧
        Real.sin (phi + (q : ℝ) * (π / 2)) = Real.cos phi) ∧
    (q % 4 = 2 → Real.cos (phi + (q : ℝ) * (π / 2)) = -Real.cos phi ∧
        Real.sin (phi + (q : ℝ) * (π / 2)) = -Real.sin phi) ∧
    (q % 4 = 3 → Real.cos (phi + (q : ℝ) * (π / 2)) = Real.sin phi ∧
        Real.sin (phi + (q : ℝ) * (π / 2)) = -Real.cos phi) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have harg : phi + ((q + 1 : ℕ) : ℝ) * (π / 2) = (phi + (q : ℝ) * (π / 2)) + π / 2 := by
      push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    rcases ih with ⟨h0, h1, h2, h3⟩
    have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨hc, hs⟩ := h0 hm
      refine ⟨fun h ↦ by omega, fun _ ↦ ⟨by rw [hs], by rw [hc]⟩, fun h ↦ by omega,
        fun h ↦ by omega⟩
    · obtain ⟨hc, hs⟩ := h1 hm
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨by rw [hs], by rw [hc]⟩,
        fun h ↦ by omega⟩
    · obtain ⟨hc, hs⟩ := h2 hm
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun _ ↦ ⟨by rw [hs]; ring, by rw [hc]⟩⟩
    · obtain ⟨hc, hs⟩ := h3 hm
      refine ⟨fun _ ↦ ⟨by rw [hs]; ring, by rw [hc]⟩, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega⟩

private lemma checkSqrtWit_sound {xNat sWit : ℕ} (hxNat_pos : 0 < xNat)
    (hok : checkSqrtWit xNat sWit = true) :
    let x : ℝ := (xNat : ℝ) / (certScale : ℝ)
    ((sWit : ℝ) * 10000) / (hornerScale : ℝ) ≤ √(2 / (π * x)) ∧
      √(2 / (π * x)) ≤ (((sWit + 12 : ℕ) : ℝ) * 10000) / (hornerScale : ℝ) := by
  intro x
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hxNat_pos) hS
  have hx_mul : x * (certScale : ℝ) = (xNat : ℝ) := div_mul_cancel₀ _ hS.ne'
  rcases pi_bounds_nat with ⟨hpi_lo, hpi_hi⟩
  have hpi_hi' : π * (certScale : ℝ) ≤ (piHiNat : ℝ) := ((lt_div_iff₀ hS).mp hpi_hi).le
  have hpi_lo' : (piLoNat : ℝ) ≤ π * (certScale : ℝ) := ((div_lt_iff₀ hS).mp hpi_lo).le
  simp only [checkSqrtWit, decide_eq_true_eq] at hok
  have hs1 : ((sWit : ℝ) * 10000) / hornerScale = (sWit : ℝ) / certScale := by
    dsimp [hornerScale, certScale]; ring
  have hs2 : (((sWit + 12 : ℕ) : ℝ) * 10000) / hornerScale =
      ((sWit + 12 : ℕ) : ℝ) / certScale := by
    dsimp [hornerScale, certScale]; ring
  rw [hs1, hs2]
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ (sWit : ℝ) / certScale)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, le_div_iff₀ (mul_pos Real.pi_pos hx_pos), div_mul_eq_mul_div,
      div_le_iff₀ (sq_pos_of_pos hS)]
    have hnat : (sWit : ℝ) * sWit * piHiNat * xNat ≤
        2 * (certScale : ℝ) * certScale * certScale * certScale := by exact_mod_cast hok.1
    have hpx : (π * certScale) * (x * certScale) ≤ (piHiNat : ℝ) * xNat := by
      rw [hx_mul]; exact mul_le_mul_of_nonneg_right hpi_hi' (Nat.cast_nonneg xNat)
    have hm := mul_le_mul_of_nonneg_left hpx (sq_nonneg (sWit : ℝ))
    have hcomb : ((sWit : ℝ) ^ 2 * (π * x)) * (certScale : ℝ) ^ 2 ≤
        (2 * (certScale : ℝ) ^ 2) * (certScale : ℝ) ^ 2 := by
      calc ((sWit : ℝ) ^ 2 * (π * x)) * (certScale : ℝ) ^ 2
          = (sWit : ℝ) ^ 2 * ((π * certScale) * (x * certScale)) := by ring
        _ ≤ (sWit : ℝ) ^ 2 * ((piHiNat : ℝ) * xNat) := hm
        _ = (sWit : ℝ) * sWit * piHiNat * xNat := by ring
        _ ≤ 2 * (certScale : ℝ) * certScale * certScale * certScale := hnat
        _ = (2 * (certScale : ℝ) ^ 2) * (certScale : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos hS)
  · rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (sq_pos_of_pos hS),
      div_mul_eq_mul_div, div_le_iff₀ (mul_pos Real.pi_pos hx_pos)]
    have hnat : 2 * (certScale : ℝ) * certScale * certScale * certScale ≤
        ((sWit + 12 : ℕ) : ℝ) * ((sWit + 12 : ℕ) : ℝ) * piLoNat * xNat := by exact_mod_cast hok.2
    have hpx : (piLoNat : ℝ) * xNat ≤ (π * certScale) * (x * certScale) := by
      rw [hx_mul]; exact mul_le_mul_of_nonneg_right hpi_lo' (Nat.cast_nonneg xNat)
    have hm := mul_le_mul_of_nonneg_left hpx (sq_nonneg ((sWit + 12 : ℕ) : ℝ))
    have hcomb : (2 * (certScale : ℝ) ^ 2) * (certScale : ℝ) ^ 2 ≤
        (((sWit + 12 : ℕ) : ℝ) ^ 2 * (π * x)) * (certScale : ℝ) ^ 2 := by
      calc (2 * (certScale : ℝ) ^ 2) * (certScale : ℝ) ^ 2
          = 2 * (certScale : ℝ) * certScale * certScale * certScale := by ring
        _ ≤ ((sWit + 12 : ℕ) : ℝ) * ((sWit + 12 : ℕ) : ℝ) * piLoNat * xNat := hnat
        _ = ((sWit + 12 : ℕ) : ℝ) ^ 2 * ((piLoNat : ℝ) * xNat) := by ring
        _ ≤ ((sWit + 12 : ℕ) : ℝ) ^ 2 * ((π * certScale) * (x * certScale)) := hm
        _ = (((sWit + 12 : ℕ) : ℝ) ^ 2 * (π * x)) * (certScale : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos hS)

private lemma hankelPhaseTrig_sound (nu : Bool) {xNat : ℕ}
    (hok : checkHankelPhase nu xNat = true) :
    let x : ℝ := (xNat : ℝ) / (certScale : ℝ)
    let ν : ℝ := if nu then 1 else 0
    let cs := hankelPhaseTrig nu xNat
    (cs.1.1 : ℝ) / (hornerScale : ℝ) ≤ Real.cos (Real.hankelPhase ν x) ∧
      Real.cos (Real.hankelPhase ν x) ≤ (cs.1.2 : ℝ) / (hornerScale : ℝ) ∧
      (cs.2.1 : ℝ) / (hornerScale : ℝ) ≤ Real.sin (Real.hankelPhase ν x) ∧
      Real.sin (Real.hankelPhase ν x) ≤ (cs.2.2 : ℝ) / (hornerScale : ℝ) := by
  intro x ν cs
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  rcases pi_bounds_nat with ⟨hpi_lo, hpi_hi⟩
  have hpi_hi' : π * (certScale : ℝ) ≤ (piHiNat : ℝ) := ((lt_div_iff₀ hS).mp hpi_hi).le
  have hpi_lo' : (piLoNat : ℝ) ≤ π * (certScale : ℝ) := ((div_lt_iff₀ hS).mp hpi_lo).le
  unfold checkHankelPhase at hok
  simp only [decide_eq_true_eq] at hok
  set shift : ℕ := if nu then 3 else 1
  set q : ℕ := (4 * xNat - shift * piHiNat) / (2 * piHiNat)
  set m : ℕ := 2 * q + shift
  set phiLo : ℕ := (4 * xNat - m * piHiNat) / 4
  set phiHi : ℕ := (4 * xNat - m * piLoNat + 3) / 4
  have hph_ok : m * piHiNat ≤ 4 * xNat ∧ phiHi ≤ 2 * certScale := hok
  set phi : ℝ := x - (m : ℝ) * (π / 4)
  have hphase_eq : Real.hankelPhase ν x = phi + (q : ℝ) * (π / 2) := by
    dsimp [phi, m, shift, ν]; rw [Real.hankelPhase_def]
    cases nu <;> simp <;> ring
  have hm_lo : m * piLoNat ≤ m * piHiNat :=
    Nat.mul_le_mul_left m (by dsimp [piLoNat, piHiNat]; omega)
  have hphi_mul : phi * (certScale : ℝ) = (xNat : ℝ) - (m : ℝ) * (π * certScale) / 4 := by
    dsimp [phi, x]; field_simp [hS.ne']
  have hphi_lo : (phiLo : ℝ) / certScale ≤ phi := by
    have h1 : 4 * phiLo ≤ 4 * xNat - m * piHiNat := Nat.mul_div_le _ 4
    have h2 : 4 * (phiLo : ℝ) ≤ 4 * (xNat : ℝ) - (m : ℝ) * piHiNat := by
      have h1R : ((4 * phiLo : ℕ) : ℝ) ≤ ((4 * xNat - m * piHiNat : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hph_ok.1] at h1R; push_cast at h1R; exact h1R
    have h3 : (m : ℝ) * (π * certScale) ≤ (m : ℝ) * piHiNat :=
      mul_le_mul_of_nonneg_left hpi_hi' (Nat.cast_nonneg m)
    rw [div_le_iff₀ hS, hphi_mul]; linarith
  have hphi_hi : phi ≤ (phiHi : ℝ) / certScale := by
    have hsub_lo : m * piLoNat ≤ 4 * xNat := hm_lo.trans hph_ok.1
    have h1 : 4 * xNat - m * piLoNat ≤ 4 * phiHi := by dsimp [phiHi]; omega
    have h2 : 4 * (xNat : ℝ) - (m : ℝ) * piLoNat ≤ 4 * (phiHi : ℝ) := by
      have h1R : ((4 * xNat - m * piLoNat : ℕ) : ℝ) ≤ ((4 * phiHi : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hsub_lo] at h1R; push_cast at h1R; exact h1R
    have h3 : (m : ℝ) * piLoNat ≤ (m : ℝ) * (π * certScale) :=
      mul_le_mul_of_nonneg_left hpi_lo' (Nat.cast_nonneg m)
    rw [le_div_iff₀ hS, hphi_mul]; linarith
  have hphiLo_le2 : phiLo ≤ 2 * certScale := by
    have : phiLo ≤ phiHi := by
      have := hphi_lo.trans hphi_hi; rw [div_le_div_iff_of_pos_right hS] at this
      exact_mod_cast this
    exact this.trans hph_ok.2
  have hcs_phi := cosIv_sinIv_sound hphi_lo hphi_hi hphiLo_le2
  have hcs_eq : cs = quadDispatch q (cosIv phiLo phiHi) (sinIv phiLo phiHi) := rfl
  rw [hcs_eq, hphase_eq]
  rcases cos_sin_add_mul_pi_div_two q phi with ⟨hq0, hq1, hq2, hq3⟩
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨hc, hs⟩ := hq0 hm
    simpa only [quadDispatch, hm, hc, hs] using hcs_phi
  · obtain ⟨hc, hs⟩ := hq1 hm
    dsimp only [quadDispatch]; simp only [hm, hc, hs, Int.cast_neg, neg_div]
    exact ⟨neg_le_neg hcs_phi.2.2.2, neg_le_neg hcs_phi.2.2.1, hcs_phi.1, hcs_phi.2.1⟩
  · obtain ⟨hc, hs⟩ := hq2 hm
    dsimp only [quadDispatch]; simp only [hm, hc, hs, Int.cast_neg, neg_div]
    exact ⟨neg_le_neg hcs_phi.2.1, neg_le_neg hcs_phi.1,
      neg_le_neg hcs_phi.2.2.2, neg_le_neg hcs_phi.2.2.1⟩
  · obtain ⟨hc, hs⟩ := hq3 hm
    dsimp only [quadDispatch]; simp only [hm, hc, hs, Int.cast_neg, neg_div]
    exact ⟨hcs_phi.2.2.1, hcs_phi.2.2.2, neg_le_neg hcs_phi.2.1, neg_le_neg hcs_phi.1⟩

private lemma hankel_rem_bound (nu : Bool) {x : ℝ} (hx_gt : 26 < x) :
    let ν : ℝ := if nu then 1 else 0
    |Real.besselJ ν x - Real.hankelCosApprox ν 12 x| ≤ (10000 : ℝ) / (hornerScale : ℝ) := by
  intro ν
  have hx_pos : 0 < x := by linarith
  have hν_gt : -1 / 2 < ν := by cases nu <;> simp [ν] <;> norm_num
  have hN_ge : ν - 1 / 2 ≤ (2 * (12 : ℕ) : ℝ) := by cases nu <;> simp [ν] <;> norm_num
  have hw := Real.abs_besselJ_sub_hankelCosApprox_le hν_gt hN_ge hx_pos
  have hc24 : |Real.hankelCoeff ν (2 * 12)| ≤ 51 * 10 ^ 13 := (hankelCoeff_bounds nu).1
  have hsqrt_le : √(2 / (π * x)) ≤ 4 / 25 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have h80 : (80 : ℝ) ≤ π * x := by nlinarith [Real.pi_gt_d2, hx_gt]
    rw [div_le_iff₀ (mul_pos Real.pi_pos hx_pos)]
    linarith
  have hpow_le : x ^ (-((2 * 12 : ℕ) : ℝ)) ≤ (26 : ℝ)⁻¹ ^ 24 := by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hx_gt.le) 24
  have hm12 : √(2 / (π * x)) * |Real.hankelCoeff ν (2 * 12)| ≤
      (4 / 25 : ℝ) * (51 * 10 ^ 13) :=
    mul_le_mul hsqrt_le hc24 (abs_nonneg _) (by norm_num)
  have hm123 : (√(2 / (π * x)) * |Real.hankelCoeff ν (2 * 12)|) * x ^ (-((2 * 12 : ℕ) : ℝ)) ≤
      ((4 / 25 : ℝ) * (51 * 10 ^ 13)) * (26 : ℝ)⁻¹ ^ 24 :=
    mul_le_mul hm12 hpow_le (by positivity) (by norm_num)
  exact hw.trans (hm123.trans (by dsimp [hornerScale]; norm_num))

private lemma besselHankelCombine_sound {xNat sWit : ℕ} (hxNat_pos : 0 < xNat)
    {ν : ℝ} {cs : (ℤ × ℤ) × (ℤ × ℤ)} {evIv odRaw : ℤ × ℤ} {odTail : ℝ}
    (hs_enc : ((sWit : ℝ) * 10000) / hornerScale ≤ √(2 / (π * ((xNat : ℝ) / certScale))) ∧
      √(2 / (π * ((xNat : ℝ) / certScale))) ≤ (((sWit + 12 : ℕ) : ℝ) * 10000) / hornerScale)
    (hcs : (cs.1.1 : ℝ) / hornerScale ≤ Real.cos (Real.hankelPhase ν ((xNat : ℝ) / certScale)) ∧
      Real.cos (Real.hankelPhase ν ((xNat : ℝ) / certScale)) ≤ (cs.1.2 : ℝ) / hornerScale ∧
      (cs.2.1 : ℝ) / hornerScale ≤ Real.sin (Real.hankelPhase ν ((xNat : ℝ) / certScale)) ∧
      Real.sin (Real.hankelPhase ν ((xNat : ℝ) / certScale)) ≤ (cs.2.2 : ℝ) / hornerScale)
    (hev : (evIv.1 : ℝ) / hornerScale ≤ Real.hankelEvenPoly ν 12 ((xNat : ℝ) / certScale) ∧
      Real.hankelEvenPoly ν 12 ((xNat : ℝ) / certScale) ≤ (evIv.2 : ℝ) / hornerScale)
    (hod_raw : (odRaw.1 : ℝ) / hornerScale ≤ odTail ∧ odTail ≤ (odRaw.2 : ℝ) / hornerScale)
    (hod_eq : ((xNat : ℝ) / certScale)⁻¹ * odTail =
      Real.hankelOddPoly ν 12 ((xNat : ℝ) / certScale))
    (hrem : |Real.besselJ ν ((xNat : ℝ) / certScale) -
      Real.hankelCosApprox ν 12 ((xNat : ℝ) / certScale)| ≤ (10000 : ℝ) / hornerScale) :
    ((besselHankelCombine xNat sWit cs evIv odRaw).1 : ℝ) / (hornerScale : ℝ) ≤
        Real.besselJ ν ((xNat : ℝ) / (certScale : ℝ)) ∧
      Real.besselJ ν ((xNat : ℝ) / (certScale : ℝ)) ≤
        ((besselHankelCombine xNat sWit cs evIv odRaw).2 : ℝ) / (hornerScale : ℝ) := by
  set x : ℝ := (xNat : ℝ) / (certScale : ℝ)
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hBH : 0 < hornerScale := by dsimp [hornerScale]; positivity
  have hB : (0 : ℝ) < (hornerScale : ℝ) := by exact_mod_cast hBH
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hxNat_pos) hS
  set odIv : ℤ × ℤ :=
    (fdivZ ((certScale : ℤ) * odRaw.1) xNat, cdivZ ((certScale : ℤ) * odRaw.2) xNat)
  have hod : (odIv.1 : ℝ) / hornerScale ≤ Real.hankelOddPoly ν 12 x ∧
      Real.hankelOddPoly ν 12 x ≤ (odIv.2 : ℝ) / hornerScale := by
    rw [← hod_eq]
    have hxinv : x⁻¹ = (certScale : ℝ) / (xNat : ℝ) := by dsimp [x]; rw [inv_div]
    constructor
    · calc (odIv.1 : ℝ) / hornerScale
          ≤ (((certScale : ℤ) * odRaw.1 : ℤ) : ℝ) / xNat / hornerScale :=
            div_le_div_of_nonneg_right (fdivZ_le _ hxNat_pos) hB.le
        _ = x⁻¹ * ((odRaw.1 : ℝ) / hornerScale) := by rw [hxinv]; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hod_raw.1 (inv_nonneg.mpr hx_pos.le)
    · calc _ ≤ x⁻¹ * ((odRaw.2 : ℝ) / hornerScale) :=
            mul_le_mul_of_nonneg_left hod_raw.2 (inv_nonneg.mpr hx_pos.le)
        _ = (((certScale : ℤ) * odRaw.2 : ℤ) : ℝ) / xNat / hornerScale := by
            rw [hxinv]; push_cast; ring
        _ ≤ (odIv.2 : ℝ) / hornerScale :=
            div_le_div_of_nonneg_right (le_cdivZ _ hxNat_pos) hB.le
  set pEv := mulIvZ cs.1 evIv
  set pOd := mulIvZ cs.2 odIv
  have hpEv := mem_mulIvZ
    ⟨(div_le_iff₀ hB).mp hcs.1, (le_div_iff₀ hB).mp hcs.2.1⟩
    ⟨(div_le_iff₀ hB).mp hev.1, (le_div_iff₀ hB).mp hev.2⟩
  have hpOd := mem_mulIvZ
    ⟨(div_le_iff₀ hB).mp hcs.2.2.1, (le_div_iff₀ hB).mp hcs.2.2.2⟩
    ⟨(div_le_iff₀ hB).mp hod.1, (le_div_iff₀ hB).mp hod.2⟩
  set comb : ℤ × ℤ :=
    (fdivZ (pEv.1 - pOd.2) hornerScale, cdivZ (pEv.2 - pOd.1) hornerScale)
  have hcomb : (comb.1 : ℝ) ≤
      (Real.cos (Real.hankelPhase ν x) * Real.hankelEvenPoly ν 12 x -
        Real.sin (Real.hankelPhase ν x) * Real.hankelOddPoly ν 12 x) * hornerScale ∧
      (Real.cos (Real.hankelPhase ν x) * Real.hankelEvenPoly ν 12 x -
        Real.sin (Real.hankelPhase ν x) * Real.hankelOddPoly ν 12 x) * hornerScale ≤
      (comb.2 : ℝ) := by
    have hsub1 : ((pEv.1 - pOd.2 : ℤ) : ℝ) / hornerScale ≤
        (Real.cos (Real.hankelPhase ν x) * Real.hankelEvenPoly ν 12 x -
          Real.sin (Real.hankelPhase ν x) * Real.hankelOddPoly ν 12 x) * hornerScale := by
      rw [div_le_iff₀ hB]; push_cast; nlinarith [hpEv.1, hpOd.2]
    have hsub2 :
        (Real.cos (Real.hankelPhase ν x) * Real.hankelEvenPoly ν 12 x -
          Real.sin (Real.hankelPhase ν x) * Real.hankelOddPoly ν 12 x) * hornerScale ≤
        ((pEv.2 - pOd.1 : ℤ) : ℝ) / hornerScale := by
      rw [le_div_iff₀ hB]; push_cast; nlinarith [hpEv.2, hpOd.1]
    exact ⟨(fdivZ_le _ hBH).trans hsub1, hsub2.trans (le_cdivZ _ hBH)⟩
  set sIv : ℤ × ℤ := ((sWit : ℤ) * 10000, ((sWit + 12 : ℕ) : ℤ) * 10000)
  have hsIv : (sIv.1 : ℝ) ≤ √(2 / (π * x)) * hornerScale ∧
      √(2 / (π * x)) * hornerScale ≤ (sIv.2 : ℝ) :=
    ⟨(div_le_iff₀ hB).mp (by simpa [sIv] using hs_enc.1),
     (le_div_iff₀ hB).mp (by simpa [sIv] using hs_enc.2)⟩
  set prod := mulIvZ sIv comb
  have hprod := mem_mulIvZ hsIv hcomb
  have happrox_eq :
      (√(2 / (π * x)) * hornerScale) *
        ((Real.cos (Real.hankelPhase ν x) * Real.hankelEvenPoly ν 12 x -
          Real.sin (Real.hankelPhase ν x) * Real.hankelOddPoly ν 12 x) * hornerScale) =
      Real.hankelCosApprox ν 12 x * hornerScale * hornerScale := by
    rw [Real.hankelCosApprox_def]; ring
  rw [happrox_eq] at hprod
  set approx : ℤ × ℤ := (fdivZ prod.1 hornerScale, cdivZ prod.2 hornerScale)
  have happrox : (approx.1 : ℝ) / hornerScale ≤ Real.hankelCosApprox ν 12 x ∧
      Real.hankelCosApprox ν 12 x ≤ (approx.2 : ℝ) / hornerScale :=
    ⟨(div_le_iff₀ hB).mpr ((fdivZ_le _ hBH).trans ((div_le_iff₀ hB).mpr hprod.1)),
     (le_div_iff₀ hB).mpr (((le_div_iff₀ hB).mpr hprod.2).trans (le_cdivZ _ hBH))⟩
  rw [abs_le] at hrem
  have hcomb_eq : besselHankelCombine xNat sWit cs evIv odRaw =
      (approx.1 - 10000, approx.2 + 10000) := rfl
  rw [hcomb_eq]
  dsimp only
  rw [Int.cast_sub, sub_div, Int.cast_add, add_div]
  push_cast
  exact ⟨by linarith [happrox.1, hrem.1], by linarith [happrox.2, hrem.2]⟩

private lemma besselHankelIv_sound (nu : Bool) {xNat sWit : ℕ} (hx : 26 * certScale < xNat) :
    ((besselHankelIv nu xNat sWit).1 : ℝ) / (hornerScale : ℝ) ≤
        Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ∧
      Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ≤
        ((besselHankelIv nu xNat sWit).2 : ℝ) / (hornerScale : ℝ) := by
  set x : ℝ := (xNat : ℝ) / (certScale : ℝ)
  set ν : ℝ := if nu then 1 else 0
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  have hB : (0 : ℝ) < (hornerScale : ℝ) := by dsimp [hornerScale]; positivity
  have hx_gt : 26 < x := (lt_div_iff₀ hS).mpr (by exact_mod_cast hx)
  have hxNat_pos : 0 < xNat := lt_of_le_of_lt (Nat.zero_le _) hx
  by_cases hguard : (checkSqrtWit xNat sWit && checkHankelPhase nu xNat) = true
  · have hb_eq : besselHankelIv nu xNat sWit =
        besselHankelCombine xNat sWit (hankelPhaseTrig nu xNat)
          (hankelPolyLoop nu false xNat 12 (0, 0))
          (hankelPolyLoop nu true xNat 12 (0, 0)) := by
      unfold besselHankelIv; simp [hguard]
    rw [hb_eq]
    simp only [Bool.and_eq_true] at hguard
    rcases hguard with ⟨hs_ok, hph_ok⟩
    have hev_eq : hankelTailAux ν ((x ^ 2)⁻¹) 0 12 0 = Real.hankelEvenPoly ν 12 x := by
      have h := pow_mul_hankelTailAux ν ((x ^ 2)⁻¹) 0 12 0
      simp only [pow_zero, one_mul, zero_add, add_zero] at h
      rw [h, Real.hankelEvenPoly_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, ← pow_mul]
    have hod_eq : x⁻¹ * hankelTailAux ν ((x ^ 2)⁻¹) 1 12 0 = Real.hankelOddPoly ν 12 x := by
      have h := pow_mul_hankelTailAux ν ((x ^ 2)⁻¹) 1 12 0
      simp only [pow_zero, one_mul, zero_add] at h
      rw [h, Finset.mul_sum, Real.hankelOddPoly_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inv_pow, ← pow_mul, pow_succ x (2 * i), mul_inv]; ring
    have hev : ((hankelPolyLoop nu false xNat 12 (0, 0)).1 : ℝ) / hornerScale ≤
          Real.hankelEvenPoly ν 12 x ∧
        Real.hankelEvenPoly ν 12 x ≤
          ((hankelPolyLoop nu false xNat 12 (0, 0)).2 : ℝ) / hornerScale := by
      simpa only [x, ν, Bool.false_eq_true, ↓reduceIte, hev_eq] using
        hankelPolyLoop_sound nu false hxNat_pos
    have hod_raw : ((hankelPolyLoop nu true xNat 12 (0, 0)).1 : ℝ) / hornerScale ≤
          hankelTailAux ν ((x ^ 2)⁻¹) 1 12 0 ∧
        hankelTailAux ν ((x ^ 2)⁻¹) 1 12 0 ≤
          ((hankelPolyLoop nu true xNat 12 (0, 0)).2 : ℝ) / hornerScale := by
      simpa only [x, ν, ↓reduceIte] using hankelPolyLoop_sound nu true hxNat_pos
    exact besselHankelCombine_sound hxNat_pos (checkSqrtWit_sound hxNat_pos hs_ok)
      (hankelPhaseTrig_sound nu hph_ok) hev hod_raw hod_eq (hankel_rem_bound nu hx_gt)
  · have hb_eq : besselHankelIv nu xNat sWit = (-2 * (hornerScale : ℤ), 2 * (hornerScale : ℤ)) :=
      by unfold besselHankelIv; simp [hguard]
    rw [hb_eq]
    have h1 := Real.abs_besselJ_int_le_one (if nu then 1 else 0) x
    have hcast : ((if nu then (1 : ℤ) else 0 : ℤ) : ℝ) = ν := by cases nu <;> simp [ν]
    rw [hcast, abs_le] at h1
    dsimp only
    push_cast
    rw [mul_div_cancel_right₀ _ hB.ne', mul_div_cancel_right₀ _ hB.ne']
    exact ⟨by linarith, by linarith⟩

/-- Unified point evaluator for `J_0` (`nu = false`) and `J_1` (`nu = true`) at
`x = xNat / certScale`, returning bounds at `certScale = 10 ^ 20`. -/
def besselEvalIv (nu : Bool) (xNat sWit : ℕ) : ℤ × ℤ :=
  if xNat ≤ 26 * certScale then
    let iv := besselTaylorIv nu xNat
    (fdivZ iv.1 (10 ^ 12), cdivZ iv.2 (10 ^ 12))
  else
    let iv := besselHankelIv nu xNat sWit
    (fdivZ iv.1 10000, cdivZ iv.2 10000)

/-- Soundness of `besselEvalIv` at any `x = xNat / certScale`. -/
theorem besselEvalIv_sound (nu : Bool) (xNat sWit : ℕ) :
    ((besselEvalIv nu xNat sWit).1 : ℝ) / (certScale : ℝ) ≤
        Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ∧
      Real.besselJ (if nu then 1 else 0) ((xNat : ℝ) / (certScale : ℝ)) ≤
        ((besselEvalIv nu xNat sWit).2 : ℝ) / (certScale : ℝ) := by
  have hS : (0 : ℝ) < (certScale : ℝ) := by dsimp [certScale]; positivity
  by_cases h : xNat ≤ 26 * certScale
  · have heq : besselEvalIv nu xNat sWit =
        (fdivZ (besselTaylorIv nu xNat).1 (10 ^ 12),
         cdivZ (besselTaylorIv nu xNat).2 (10 ^ 12)) := by
      unfold besselEvalIv; simp [h]
    rw [heq]
    have ht := besselTaylorIv_sound nu h
    have h12 : (taylorScale : ℝ) = ((10 ^ 12 : ℕ) : ℝ) * certScale := by
      dsimp [taylorScale, certScale]; norm_num
    constructor
    · calc (fdivZ (besselTaylorIv nu xNat).1 (10 ^ 12) : ℝ) / certScale
          ≤ (((besselTaylorIv nu xNat).1 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) / certScale :=
            div_le_div_of_nonneg_right (fdivZ_le _ (by norm_num)) hS.le
        _ = ((besselTaylorIv nu xNat).1 : ℝ) / taylorScale := by rw [div_div, h12]
        _ ≤ _ := ht.1
    · calc _ ≤ ((besselTaylorIv nu xNat).2 : ℝ) / taylorScale := ht.2
        _ = (((besselTaylorIv nu xNat).2 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) / certScale := by
            rw [div_div, h12]
        _ ≤ (cdivZ (besselTaylorIv nu xNat).2 (10 ^ 12) : ℝ) / certScale :=
            div_le_div_of_nonneg_right (le_cdivZ _ (by norm_num)) hS.le
  · have heq : besselEvalIv nu xNat sWit =
        (fdivZ (besselHankelIv nu xNat sWit).1 10000,
         cdivZ (besselHankelIv nu xNat sWit).2 10000) := by
      unfold besselEvalIv; simp [h]
    rw [heq]
    have hh := besselHankelIv_sound nu (sWit := sWit) (Nat.lt_of_not_ge h)
    have h10k : (hornerScale : ℝ) = (10000 : ℝ) * certScale := by
      dsimp [hornerScale, certScale]; norm_num
    constructor
    · calc (fdivZ (besselHankelIv nu xNat sWit).1 10000 : ℝ) / certScale
          ≤ (((besselHankelIv nu xNat sWit).1 : ℝ) / 10000) / certScale :=
            div_le_div_of_nonneg_right (fdivZ_le _ (by norm_num)) hS.le
        _ = ((besselHankelIv nu xNat sWit).1 : ℝ) / hornerScale := by rw [div_div, h10k]
        _ ≤ _ := hh.1
    · calc _ ≤ ((besselHankelIv nu xNat sWit).2 : ℝ) / hornerScale := hh.2
        _ = (((besselHankelIv nu xNat sWit).2 : ℝ) / 10000) / certScale := by
            rw [div_div, h10k]
        _ ≤ (cdivZ (besselHankelIv nu xNat sWit).2 10000 : ℝ) / certScale :=
            div_le_div_of_nonneg_right (le_cdivZ _ (by norm_num)) hS.le

end Papers.arxiv_2510_20934
