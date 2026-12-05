module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivashankar C., HemanthKumar B., D. S.
   Gireesh, "On 2-color partitions where one of the color is multiples of $5^k$",
   arXiv:2503.10113, https://arxiv.org/abs/2503.10113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Papers.arxiv_2503_10113.HirschhornHuntBase
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hirschhorn--Hunt Matrix Huffing Identities (`\eqref{Hi}`, Lemma 2.1, Lemma 2.2)

Formalization of the Hirschhorn--Hunt huffing identities for the transition matrix $M = (m_{i,j})$
over arbitrary commutative rings and formal Laurent series.

## Main declarations

* `hh_huffing_pow`: the fundamental power-series huffing identity (`\eqref{Hi}`)
  $H(q^i f_{25}^i / f_1^i) = \sum_{j=1}^i m_{i,j} q^{5j} f_{25}^{6j} / f_5^{6j}$.
* `huffingFiveLaurent`, `hh_lemma_Gu`: Lemma 2.1 (`\eqref{Gu}`),
  $H(G^i) = \sum_{j=1}^i m_{i,j} u^{i-j}$ on Laurent series.
* `hh_lemma_H6i_add_one`, `hh_lemma_H6i_add_two`, `hh_lemma_H6i`: Lemma 2.2 (`\eqref{H6i+1}`,
  `\eqref{H6i+2}`, `\eqref{H6i}`).
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries

/-! ### Fundamental Power-Series Hirschhorn--Hunt Identity (`\eqref{Hi}`) -/

/-- Fundamental power-series Hirschhorn--Hunt huffing identity (`\eqref{Hi}`) over any commutative
ring $R$:
$$H\left(q^i \frac{f_{25}^i}{f_1^i}\right)
  = \sum_{j=1}^i m_{i, j} \, q^{5j} \frac{f_{25}^{6j}}{f_5^{6j}}.$$ -/
theorem hh_huffing_pow (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    huffingFive
        (((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R)) ^ i) =
      ∑ j ∈ Finset.Icc 1 i,
        (hhMatrix i j : R) •
          (((X : R⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 6 *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6) ^ j) := by
  have hexp_map0 : ∀ (k : ℕ) (hk : k ≠ 0) {A B : Type} [CommRing A] [CommRing B]
      (φ : A →+* B) (f : A⟦X⟧),
      map φ (expand k hk f) = expand k hk (map φ f) := by
    intro k hk A B _ _ φ f; ext d
    rw [coeff_map]
    by_cases hkd : k ∣ d
    · obtain ⟨m, rfl⟩ := hkd; simp [coeff_expand_mul]
    · simp [coeff_expand_of_not_dvd k hk _ hkd]
  have hexp_mapR : ∀ (k : ℕ) (hk : k ≠ 0) (φ : ℤ →+* R) (f : ℤ⟦X⟧),
      map φ (expand k hk f) = expand k hk (map φ f) := by
    intro k hk φ f; ext d
    rw [coeff_map]
    by_cases hkd : k ∣ d
    · obtain ⟨m, rfl⟩ := hkd; simp [coeff_expand_mul]
    · simp [coeff_expand_of_not_dvd k hk _ hkd]
  have hinv_map0 : ∀ {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : A⟦X⟧),
      IsUnit f → map φ (Ring.inverse f) = Ring.inverse (map φ f) := by
    intro A B _ _ φ f hf
    apply (hf.map (map φ)).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (hf.map (map φ)), ← map_mul, Ring.inverse_mul_cancel _ hf,
      map_one]
  have hinv_mapR : ∀ (φ : ℤ →+* R) (f : ℤ⟦X⟧),
      IsUnit f → map φ (Ring.inverse f) = Ring.inverse (map φ f) := by
    intro φ f hf
    apply (hf.map (map φ)).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (hf.map (map φ)), ← map_mul, Ring.inverse_mul_cancel _ hf,
      map_one]
  have hzeta := huffingFive_xiZeta_pow hi
  rw [xiZeta_zero] at hzeta
  have hz : huffingFive
      (((X : ℤ⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) *
        Ring.inverse (pentagonalSeries ℤ)) ^ i) =
      ∑ j ∈ Finset.Icc 1 i,
        (hhMatrix i j : ℤ) •
          (((X : ℤ⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) ^ 6 *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) ^ 6) ^ j) := by
    ext d
    apply Int.cast_injective (α := Zeta5)
    have hd := congr_arg (coeff d) hzeta
    have hmap_lhs : map (Int.castRingHom Zeta5)
        (huffingFive (((X : ℤ⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) *
          Ring.inverse (pentagonalSeries ℤ)) ^ i)) =
        huffingFive (((X : Zeta5⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) *
          Ring.inverse (pentagonalSeries Zeta5)) ^ i) := by
      ext m
      by_cases hm : 5 ∣ m
      · obtain ⟨k, rfl⟩ := hm
        rw [coeff_map, coeff_huffingFive_five_mul, coeff_huffingFive_five_mul,
          ← coeff_map (Int.castRingHom Zeta5), map_pow, map_mul, map_mul, map_X, hexp_map0,
          hinv_map0 _ _ (isUnit_pentagonalSeries ℤ), map_pentagonalSeries]
      · simp [coeff_map, coeff_huffingFive_of_not_dvd _ hm]
    have hmap_rhs : map (Int.castRingHom Zeta5)
        (∑ j ∈ Finset.Icc 1 i,
          (hhMatrix i j : ℤ) •
            (((X : ℤ⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) ^ 6 *
              Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) ^ 6) ^ j)) =
        ∑ j ∈ Finset.Icc 1 i, (hhMatrix i j : Zeta5) • vZeta ^ j := by
      simp [map_sum, hexp_map0, hinv_map0 _ _ (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5)),
        map_pentagonalSeries, vZeta_def, Algebra.smul_def]
    have hcast_eq : ∀ f : ℤ⟦X⟧,
        ((coeff d f : ℤ) : Zeta5) = coeff d (map (Int.castRingHom Zeta5) f) := fun f ↦
      (coeff_map (Int.castRingHom Zeta5) d f).symm
    rw [hcast_eq, hcast_eq, hmap_lhs, hmap_rhs]
    exact hd
  have hR := congr_arg (map (Int.castRingHom R)) hz
  have hmap_huff : map (Int.castRingHom R)
      (huffingFive (((X : ℤ⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) *
        Ring.inverse (pentagonalSeries ℤ)) ^ i)) =
      huffingFive (((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R)) ^ i) := by
    ext m
    by_cases hm : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      rw [coeff_map, coeff_huffingFive_five_mul, coeff_huffingFive_five_mul,
        ← coeff_map (Int.castRingHom R), map_pow, map_mul, map_mul, map_X, hexp_mapR,
        hinv_mapR _ _ (isUnit_pentagonalSeries ℤ), map_pentagonalSeries]
    · simp [coeff_map, coeff_huffingFive_of_not_dvd _ hm]
  rw [hmap_huff, map_sum] at hR
  refine hR.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [Algebra.smul_def, hexp_mapR,
    hinv_mapR _ _ (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5)), map_pentagonalSeries]

/-! ### Lemma 2.1 (`\eqref{Gu}`) on Laurent Series -/

/-- The modulo-5 huffing operator
$H(\sum_{n \in \mathbb{Z}} a_n q^n) = \sum_{n \in \mathbb{Z}} a_{5n} q^{5n}$
extended to formal Laurent series `LaurentSeries R`. -/
noncomputable def huffingFiveLaurent {R : Type*} [CommRing R] (f : LaurentSeries R) :
    LaurentSeries R where
  coeff n := if 5 ∣ n then f.coeff n else 0
  isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    exact hn.2

@[simp] theorem coeff_huffingFiveLaurent {R : Type*} [CommRing R] (f : LaurentSeries R) (n : ℤ) :
    (huffingFiveLaurent f).coeff n = if 5 ∣ n then f.coeff n else 0 := rfl

theorem huffingFiveLaurent_ofPowerSeries {R : Type*} [CommRing R] (f : R⟦X⟧) :
    huffingFiveLaurent (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (huffingFive f) := by
  ext n
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, coeff_huffingFiveLaurent, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff]
    by_cases hm : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      simp [coeff_huffingFive_five_mul]
    · have hnd : ¬ (5 : ℤ) ∣ (m : ℤ) := fun hd ↦ hm (Int.ofNat_dvd.mp hd)
      simp [hnd, coeff_huffingFive_of_not_dvd _ hm]
  | negSucc m =>
    have hneg : (HahnSeries.ofPowerSeries ℤ R f).coeff (Int.negSucc m) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨k, _, hk⟩; cases hk
    have hneg' : (HahnSeries.ofPowerSeries ℤ R (huffingFive f)).coeff (Int.negSucc m) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨k, _, hk⟩; cases hk
    rw [coeff_huffingFiveLaurent, hneg, hneg']
    split_ifs <;> rfl

theorem huffingFiveLaurent_single_five_mul {R : Type*} [CommRing R] (k : ℤ)
    (f : LaurentSeries R) :
    huffingFiveLaurent (HahnSeries.single (5 * k) 1 * f) =
      HahnSeries.single (5 * k) 1 * huffingFiveLaurent f := by
  ext n
  rw [coeff_huffingFiveLaurent, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    coeff_huffingFiveLaurent, one_mul, one_mul]
  by_cases hn : 5 ∣ n
  · have hsub : 5 ∣ n - 5 * k := by
      rcases hn with ⟨m, rfl⟩; exact ⟨m - k, by ring⟩
    simp [hn, hsub]
  · have hnsub : ¬ 5 ∣ n - 5 * k := by
      intro ⟨m, hm⟩; apply hn; exact ⟨m + k, by linarith⟩
    simp [hn, hnsub]

/-- Lemma 2.1 (`\eqref{Gu}`): with $G = \frac{f_5^6}{q^4 f_1 f_{25}^5}$ and
$u = \frac{f_5^6}{q^5 f_{25}^6}$ in `LaurentSeries R`, for every $i \ge 1$,
$$H(G^i) = \sum_{j=1}^i m_{i, j} u^{i - j}.$$ -/
theorem hh_lemma_Gu (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    let emb := HahnSeries.ofPowerSeries ℤ R
    let F5 := emb (expand 5 (NeZero.ne 5) (pentagonalSeries R))
    let G : LaurentSeries R :=
      F5 ^ 6 * HahnSeries.single (-4) 1 *
        emb (Ring.inverse (pentagonalSeries R) *
          Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ 5)
    let u : LaurentSeries R :=
      F5 ^ 6 * HahnSeries.single (-5) 1 *
        emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ 6)
    huffingFiveLaurent (G ^ i) = ∑ j ∈ Finset.Icc 1 i, (hhMatrix i j : R) • u ^ (i - j) := by
  intro emb F5 G u
  have h1 := congr_arg emb (hh_huffing_pow R hi)
  rw [← huffingFiveLaurent_ofPowerSeries] at h1
  set E0 : R⟦X⟧ := pentagonalSeries R ^ (6 * i) *
    Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ (6 * i)
  have hE_eq : emb (expand 5 (NeZero.ne 5) E0) =
      F5 ^ (6 * i) *
        emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i)) := by
    dsimp [E0, F5, emb]
    have hinv_exp :
        expand 5 (NeZero.ne 5) (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) =
          Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) := by
      apply (isUnit_expand_pentagonalSeries R (NeZero.ne 25)).mul_right_cancel
      rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
        ← expand_five_expand_five_hh, ← map_mul,
        Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)), map_one]
    rw [map_mul (expand 5 (NeZero.ne 5)), map_pow (expand 5 (NeZero.ne 5)),
      map_pow (expand 5 (NeZero.ne 5)), hinv_exp, map_mul, map_pow]
  have hE_mul : ∀ f : R⟦X⟧,
      huffingFiveLaurent (HahnSeries.single (5 * (-(i : ℤ))) 1 * emb (expand 5 (NeZero.ne 5) E0) *
        emb f) =
      HahnSeries.single (5 * (-(i : ℤ))) 1 * emb (expand 5 (NeZero.ne 5) E0) *
        huffingFiveLaurent (emb f) := by
    intro f
    rw [mul_assoc, ← map_mul emb, huffingFiveLaurent_single_five_mul,
      huffingFiveLaurent_ofPowerSeries, huffingFive_expand_five_mul, map_mul emb,
      ← huffingFiveLaurent_ofPowerSeries, ← mul_assoc]
  have hG_pow : HahnSeries.single (5 * (-(i : ℤ))) 1 * emb (expand 5 (NeZero.ne 5) E0) *
      emb (((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R)) ^ i) = G ^ i := by
    rw [hE_eq]
    have hX : emb (((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R)) ^ i) =
        HahnSeries.single (i : ℤ) 1 *
          emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ i *
          emb (Ring.inverse (pentagonalSeries R)) ^ i := by
      dsimp [emb]
      rw [map_pow, map_mul, map_mul, mul_pow, mul_pow, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [hX]
    have hs : HahnSeries.single (5 * (-(i : ℤ))) 1 * HahnSeries.single (i : ℤ) 1 =
        HahnSeries.single (-4) (1 : R) ^ i := by
      rw [HahnSeries.single_mul_single, HahnSeries.single_pow, one_mul, one_pow, nsmul_eq_mul]
      congr 2; ring
    have hF25_cancel :
        emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i)) *
          emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ i =
        emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) ^ (5 * i) := by
      dsimp [emb]
      rw [← map_pow (HahnSeries.ofPowerSeries ℤ R), ← map_mul,
        show 6 * i = 5 * i + i by omega, pow_add, mul_assoc,
        ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
        one_pow, mul_one, map_pow]
    dsimp [G, emb]
    rw [mul_pow, mul_pow, ← pow_mul, map_mul, mul_pow,
      map_pow (HahnSeries.ofPowerSeries ℤ R)
        (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) 5,
      ← pow_mul]
    calc HahnSeries.single (5 * (-(i : ℤ))) 1 *
          (F5 ^ (6 * i) *
            emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i))) *
          (HahnSeries.single (i : ℤ) 1 * emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ i *
            emb (Ring.inverse (pentagonalSeries R)) ^ i)
        = (HahnSeries.single (5 * (-(i : ℤ))) 1 * HahnSeries.single (i : ℤ) 1) * F5 ^ (6 * i) *
            (emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i)) *
              emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ i) *
            emb (Ring.inverse (pentagonalSeries R)) ^ i := by ring
      _ = _ := by rw [hs, hF25_cancel]; dsimp [F5, emb]; ring
  have hemb_smul : ∀ (c : R) (g : R⟦X⟧), emb (c • g) = c • emb g := by
    intro c g
    ext n
    cases n with
    | ofNat m =>
      simp [emb, HahnSeries.ofPowerSeries_apply_coeff]
    | negSucc m =>
      have h1 : (emb (c • g)).coeff (Int.negSucc m) = 0 := by
        dsimp [emb]
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨k, _, hk⟩; cases hk
      have h2 : (emb g).coeff (Int.negSucc m) = 0 := by
        dsimp [emb]
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨k, _, hk⟩; cases hk
      rw [h1, HahnSeries.coeff_smul, h2, smul_zero]
  have hsmul_single : ∀ (c : R) (y : LaurentSeries R), c • y = HahnSeries.single 0 c * y := by
    intro c y; ext n
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul]
  have hmul_smul : ∀ (c : R) (x y : LaurentSeries R), x * (c • y) = c • (x * y) := by
    intro c x y
    rw [hsmul_single c y, hsmul_single c (x * y), mul_left_comm]
  rw [← hG_pow, hE_mul, h1, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [hemb_smul, hmul_smul]
  congr 1
  rw [hE_eq]
  have hX5 : emb ((X : R⟦X⟧) ^ 5) = HahnSeries.single (5 : ℤ) 1 := by
    dsimp [emb]
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
  have hY : emb (((X : R⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 6 *
      Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6) ^ j) =
      HahnSeries.single ((5 * j : ℕ) : ℤ) 1 *
        emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * j) *
        emb (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) ^ (6 * j) := by
    dsimp [emb]
    rw [map_pow, map_mul, map_mul, mul_pow, mul_pow, hX5, HahnSeries.single_pow, one_pow,
      nsmul_eq_mul, mul_comm (j : ℤ) 5, map_pow, map_pow, ← pow_mul, ← pow_mul]
  rw [hY]
  have hs : HahnSeries.single (5 * (-(i : ℤ))) 1 * HahnSeries.single ((5 * j : ℕ) : ℤ) 1 =
      HahnSeries.single (-5) (1 : R) ^ (i - j) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_pow, one_mul, one_pow, nsmul_eq_mul]
    congr 2
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj.2]
    ring
  have hF5_cancel :
      F5 ^ (6 * i) * emb (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) ^ (6 * j) =
      F5 ^ (6 * (i - j)) := by
    dsimp [F5, emb]
    rw [← map_pow (HahnSeries.ofPowerSeries ℤ R), ← map_pow (HahnSeries.ofPowerSeries ℤ R),
      ← map_mul, show 6 * i = 6 * (i - j) + 6 * j by omega, pow_add, mul_assoc,
      ← mul_pow, Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
      one_pow, mul_one, map_pow]
  have hF25_cancel :
      emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i)) *
        emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * j) =
      emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) ^ (6 * (i - j)) := by
    dsimp [emb]
    rw [← map_pow (HahnSeries.ofPowerSeries ℤ R), ← map_mul,
      show 6 * i = 6 * (i - j) + 6 * j by omega, pow_add, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
      one_pow, mul_one, map_pow]
  dsimp [u, emb]
  rw [mul_pow, mul_pow, ← pow_mul,
    map_pow (HahnSeries.ofPowerSeries ℤ R)
      (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) 6,
    ← pow_mul]
  calc HahnSeries.single (5 * (-(i : ℤ))) 1 *
        (F5 ^ (6 * i) *
          emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i))) *
        (HahnSeries.single ((5 * j : ℕ) : ℤ) 1 *
          emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * j) *
          emb (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) ^ (6 * j))
      = (HahnSeries.single (5 * (-(i : ℤ))) 1 * HahnSeries.single ((5 * j : ℕ) : ℤ) 1) *
          (F5 ^ (6 * i) *
            emb (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) ^ (6 * j)) *
          (emb (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * i)) *
            emb (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ (6 * j)) := by ring
    _ = _ := by rw [hs, hF5_cancel, hF25_cancel]; dsimp [F5, emb]; ring

/-! ### Lemma 2.2 (`\eqref{H6i+1}`, `\eqref{H6i+2}`, `\eqref{H6i}`) -/

private lemma hh_huffing_six_shift (R : Type*) [CommRing R] {i a : ℕ} (hi : 1 ≤ i) :
    huffingFive
        (((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R)) ^ (6 * i + a)) =
      ∑ j ∈ Finset.Icc 1 (5 * i + a),
        (hhMatrix (6 * i + a) (i + j) : R) •
          (((X : R⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 6 *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6) ^ (i + j)) := by
  rw [hh_huffing_pow R (by omega : 1 ≤ 6 * i + a)]
  have hsplit : Finset.Icc 1 (6 * i + a) =
      Finset.Icc 1 i ∪ Finset.Icc (i + 1) (6 * i + a) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (6 * i + a)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.Icc 1 i,
      (hhMatrix (6 * i + a) j : R) •
        (((X : R⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6) ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hhMatrix_eq_zero_of_five_mul_lt (by omega : 5 * j < 6 * i + a), Nat.cast_zero, zero_smul]
  rw [hzero, zero_add]
  refine Finset.sum_nbij' (fun k ↦ k - i) (fun j ↦ i + j)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
    (fun j _ ↦ by omega)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [Nat.add_sub_of_le (by omega)])

private lemma expand_five_pentagonal_pow_inv (R : Type*) [CommRing R] (p q : ℕ) :
    expand 5 (NeZero.ne 5)
        (pentagonalSeries R ^ p * Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ q) =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ p *
        Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) ^ q := by
  rw [map_mul, map_pow, map_pow]
  congr 2
  apply (isUnit_expand_pentagonalSeries R (NeZero.ne 25)).mul_right_cancel
  rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
    ← expand_five_expand_five_hh, ← map_mul,
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)), map_one]

private lemma hh_lemma_H6i_gen (R : Type*) [CommRing R] {i a p u : ℕ} (hi : 1 ≤ i)
    (ha : a ≤ 2) (hp : p + u = 6 * i) :
    huffingFive
        ((X : R⟦X⟧) ^ (i + a) * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ p *
          Ring.inverse (pentagonalSeries R) ^ (6 * i + a)) =
      ∑ j ∈ Finset.Icc 1 (5 * i + a),
        (hhMatrix (6 * i + a) (i + j) : R) •
          ((X : R⟦X⟧) ^ (5 * j) *
            expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ (6 * j - a) *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ (u + 6 * j)) := by
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := hh_huffing_six_shift R (a := a) hi
  set M0 : R⟦X⟧ := expand 5 (NeZero.ne 5)
    (F1 ^ p * Ring.inverse (expand 5 (NeZero.ne 5) F1) ^ (6 * i + a))
  have hM0_eq : M0 = F5 ^ p * Ring.inverse F25 ^ (6 * i + a) :=
    expand_five_pentagonal_pow_inv R p (6 * i + a)
  have hmul := congr_arg (M0 * ·) h1
  rw [← huffingFive_expand_five_mul, Finset.mul_sum] at hmul
  have hlhs : M0 * ((X * F25 * Ring.inverse F1) ^ (6 * i + a)) =
      (X : R⟦X⟧) ^ (5 * i) * ((X : R⟦X⟧) ^ (i + a) * F5 ^ p * Ring.inverse F1 ^ (6 * i + a)) := by
    rw [hM0_eq]
    have hF25_c : Ring.inverse F25 ^ (6 * i + a) * F25 ^ (6 * i + a) = 1 := by
      rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
        one_pow]
    calc (F5 ^ p * Ring.inverse F25 ^ (6 * i + a)) *
          ((X * F25 * Ring.inverse F1) ^ (6 * i + a))
        = (X : R⟦X⟧) ^ (6 * i + a) * F5 ^ p * Ring.inverse F1 ^ (6 * i + a) *
            (Ring.inverse F25 ^ (6 * i + a) * F25 ^ (6 * i + a)) := by ring
      _ = (X : R⟦X⟧) ^ (5 * i + (i + a)) * F5 ^ p * Ring.inverse F1 ^ (6 * i + a) := by
            rw [hF25_c, mul_one]; congr 3; omega
      _ = _ := by rw [pow_add]; ring
  rw [hlhs, huffingFive_X_pow_five_mul] at hmul
  ext d
  have hd := congr_arg (coeff (d + 5 * i)) hmul
  rw [coeff_X_pow_mul] at hd
  rw [hd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [mul_smul_comm, coeff_smul, coeff_smul]
  congr 1
  rw [hM0_eq]
  have hF5_c : F5 ^ p * Ring.inverse F5 ^ (6 * (i + j)) = Ring.inverse F5 ^ (u + 6 * j) := by
    rw [show 6 * (i + j) = p + (u + 6 * j) by omega, pow_add, ← mul_assoc, ← mul_pow,
      Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
      one_pow, one_mul]
  have hF25_c : Ring.inverse F25 ^ (6 * i + a) * F25 ^ (6 * (i + j)) = F25 ^ (6 * j - a) := by
    rw [show 6 * (i + j) = (6 * i + a) + (6 * j - a) by omega,
      pow_add F25 (6 * i + a) (6 * j - a), ← mul_assoc, ← mul_pow,
      Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
      one_pow, one_mul]
  have hrhs : (F5 ^ p * Ring.inverse F25 ^ (6 * i + a)) *
      (((X : R⟦X⟧) ^ 5 * F25 ^ 6 * Ring.inverse F5 ^ 6) ^ (i + j)) =
      (X : R⟦X⟧) ^ (5 * i) *
        ((X : R⟦X⟧) ^ (5 * j) * F25 ^ (6 * j - a) * Ring.inverse F5 ^ (u + 6 * j)) := by
    calc (F5 ^ p * Ring.inverse F25 ^ (6 * i + a)) *
          (((X : R⟦X⟧) ^ 5 * F25 ^ 6 * Ring.inverse F5 ^ 6) ^ (i + j))
        = (X : R⟦X⟧) ^ (5 * i + 5 * j) *
            (Ring.inverse F25 ^ (6 * i + a) * F25 ^ (6 * (i + j))) *
            (F5 ^ p * Ring.inverse F5 ^ (6 * (i + j))) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show 5 * (i + j) = 5 * i + 5 * j by omega]
          ring
      _ = _ := by rw [hF25_c, hF5_c, pow_add]; ring
  rw [hrhs, coeff_X_pow_mul]

/-- Lemma 2.2, first identity (`\eqref{H6i+1}`): for all $i \ge 1$,
$$H\left(q^{i+1} \frac{f_5^{6i}}{f_1^{6i+1}}\right)
  = \sum_{j=1}^{5i+1} m_{6i+1, i+j} \, q^{5j} \frac{f_{25}^{6j-1}}{f_5^{6j}}.$$ -/
theorem hh_lemma_H6i_add_one (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    huffingFive
        ((X : R⟦X⟧) ^ (i + 1) * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i) *
          Ring.inverse (pentagonalSeries R) ^ (6 * i + 1)) =
      ∑ j ∈ Finset.Icc 1 (5 * i + 1),
        (hhMatrix (6 * i + 1) (i + j) : R) •
          ((X : R⟦X⟧) ^ (5 * j) * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ (6 * j - 1) *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ (6 * j)) := by
  simpa using hh_lemma_H6i_gen R (a := 1) (p := 6 * i) (u := 0) hi (by decide) (add_zero _)

/-- Lemma 2.2, second identity (`\eqref{H6i+2}`): for all $i \ge 1$,
$$H\left(q^{i+2} \frac{f_5^{6i}}{f_1^{6i+2}}\right)
  = \sum_{j=1}^{5i+2} m_{6i+2, i+j} \, q^{5j} \frac{f_{25}^{6j-2}}{f_5^{6j}}.$$ -/
theorem hh_lemma_H6i_add_two (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    huffingFive
        ((X : R⟦X⟧) ^ (i + 2) * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i) *
          Ring.inverse (pentagonalSeries R) ^ (6 * i + 2)) =
      ∑ j ∈ Finset.Icc 1 (5 * i + 2),
        (hhMatrix (6 * i + 2) (i + j) : R) •
          ((X : R⟦X⟧) ^ (5 * j) * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ (6 * j - 2) *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ (6 * j)) := by
  simpa using hh_lemma_H6i_gen R (a := 2) (p := 6 * i) (u := 0) hi (by decide) (add_zero _)

/-- Lemma 2.2, third identity (`\eqref{H6i}`): for all $i \ge 1$,
$$H\left(q^i \frac{f_5^{6i-1}}{f_1^{6i}}\right)
  = \sum_{j=1}^{5i} m_{6i, i+j} \, q^{5j} \frac{f_{25}^{6j}}{f_5^{6j+1}}.$$ -/
theorem hh_lemma_H6i (R : Type*) [CommRing R] {i : ℕ} (hi : 1 ≤ i) :
    huffingFive
        ((X : R⟦X⟧) ^ i * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 1) *
          Ring.inverse (pentagonalSeries R) ^ (6 * i)) =
      ∑ j ∈ Finset.Icc 1 (5 * i),
        (hhMatrix (6 * i) (i + j) : R) •
          ((X : R⟦X⟧) ^ (5 * j) * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ (6 * j + 1)) := by
  have h := hh_lemma_H6i_gen R (a := 0) (p := 6 * i - 1) (u := 1) hi (by decide) (by omega)
  simp only [add_zero, tsub_zero] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [add_comm 1 (6 * j)]

end Papers.arxiv_2503_10113
