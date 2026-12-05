module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.CodeDuality
public import Papers.arxiv_2511_21292.WeierstrassSemigroup

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Lemmas

/-!
# Affine `x`-Coordinates of Finite Rational Places and Code Parameter Helpers

Defines the affine `x`-coordinate map `placeX` on any enumeration `P : ι → Place k F` of finite
rational places of the Abdón–Torres function field, proves its fiber-size formula `2^(n - 1)`,
and establishes Riemann–Roch, order, shifted-coordinate evaluation, and parameter arithmetic helpers
used across the AG-code rigidity proofs (`CodeComparison`, `CodeRigidity`, `CodeAutomorphisms`).

## Main declarations

- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.placeX`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.placeX_spec`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.placeX_eq_iff`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.card_filter_placeX_eq`:
  extraction of the affine `x`-coordinate of each finite rational place and its `2^(n - 1)` fiber
  size.
- Order, Riemann–Roch membership, rational-place counting, and code-interval arithmetic lemmas in
  `Papers.arxiv_2511_21292` and `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5 (`L770–778`, `L806–872`, `L963–1074`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

/-! ### 1. Arithmetic Parameter Identities -/

theorem two_pow_ge_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ 2 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos r)

theorem two_le_two_pow_pred {n : ℕ} (hn : 2 ≤ n) : 2 ≤ 2 ^ (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)

theorem two_pow_eq_two_mul_pred {n : ℕ} (hn : 2 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r + 2 - 1 = r + 1 by omega, pow_succ, mul_comm]

theorem dualParam_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    dualParam n = 4 * (2 ^ (n - 1)) ^ 3 + 2 * (2 ^ (n - 1)) ^ 2 - 2 * 2 ^ (n - 1) - 2 := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred hn
  have hA_sq : 4 ≤ A ^ 2 := by nlinarith
  have h2n : 2 ^ n = 2 * A := two_pow_eq_two_mul_pred hn
  rw [dualParam_def, h2n, Nat.sub_sub, Nat.sub_sub]
  have hsub1 : 2 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by nlinarith
  have hsub2 : 2 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by nlinarith
  have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (2 * (2 * A) + 4) =
      2 * (4 * A ^ 3 + 2 * A ^ 2 - (2 * A + 2)) := by
    zify [hsub1, hsub2]; ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

theorem ub_div_two_eq {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2 = 4 * (2 ^ (n - 1)) ^ 3 - 3 * 2 ^ (n - 1) - 1 := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred hn
  have hA_sq : 4 ≤ A ^ 2 := by nlinarith
  have h2n : 2 ^ n = 2 * A := two_pow_eq_two_mul_pred hn
  rw [h2n, Nat.sub_sub, Nat.sub_sub]
  have hsub1 : 3 * (2 * A) + 2 ≤ (2 * A) ^ 3 := by nlinarith
  have hsub2 : 3 * A + 1 ≤ 4 * A ^ 3 := by nlinarith
  have hmul : (2 * A) ^ 3 - (3 * (2 * A) + 2) = 2 * (4 * A ^ 3 - (3 * A + 1)) := by
    zify [hsub1, hsub2]; ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

theorem mid_div_four_eq {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4 =
      2 * (2 ^ (n - 1)) ^ 3 + 2 * (2 ^ (n - 1)) ^ 2 - 2 * 2 ^ (n - 1) - 2 := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred hn
  have hA_sq : 4 ≤ A ^ 2 := by nlinarith
  have h2n : 2 ^ n = 2 * A := two_pow_eq_two_mul_pred hn
  rw [h2n, Nat.sub_sub, Nat.sub_sub]
  have hsub1 : 4 * (2 * A) + 6 ≤ (2 * A) ^ 3 + 2 * (2 * A) ^ 2 := by nlinarith
  have hsub2 : 2 * A + 2 ≤ 2 * A ^ 3 + 2 * A ^ 2 := by nlinarith
  have hmul : (2 * A) ^ 3 + 2 * (2 * A) ^ 2 - (4 * (2 * A) + 6) =
      2 + 4 * (2 * A ^ 3 + 2 * A ^ 2 - (2 * A + 2)) := by
    zify [hsub1, hsub2]; ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
  norm_num

theorem mid_div_four_le_half_cube {n : ℕ} (hn : 2 ≤ n) :
    ((2 ^ n) ^ 3 + 2 * (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 4 ≤ (2 ^ n) ^ 3 / 2 := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred hn
  have h2n : 2 ^ n = 2 * A := two_pow_eq_two_mul_pred hn
  have hcube : (2 ^ n) ^ 3 / 2 = 4 * A ^ 3 := by
    rw [h2n, show (2 * A) ^ 3 = 2 * (4 * A ^ 3) by ring, Nat.mul_div_right _ (by decide)]
  rw [mid_div_four_eq hn, hcube]
  change 2 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 ≤ 4 * A ^ 3
  have hA_sq4 : 4 ≤ A ^ 2 := by nlinarith
  have hsub2 : 2 * A + 2 ≤ 2 * A ^ 3 + 2 * A ^ 2 := by nlinarith
  have : 2 * A ^ 2 ≤ A ^ 3 := by nlinarith
  omega

theorem sum_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} (s : Finset ι)
    (g : ι → R) (m : ℕ) : (∑ i ∈ s, g i) ^ (2 ^ m) = ∑ i ∈ s, g i ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.two_pow_pos m).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_expChar_pow _ _ 2 m, ih]

theorem eq_of_shiftedY_fiber_pow {L : Type*} [Field L] [CharP L 2] {n : ℕ} {a₀ a β : L}
    (hβ : β ^ (2 ^ n) = a) (ha : a ^ (2 ^ n) = β)
    (hmem : a₀ ^ (2 ^ n + 1) + ((β * a₀) ^ (2 ^ n) + β * a₀) = β ^ (2 ^ n + 1)) :
    a₀ = a := by
  have hpow : (a₀ + a) ^ (2 ^ n + 1) = 0 := by
    rw [pow_succ (a₀ + a), add_pow_expChar_pow _ _ 2 n, ha]
    calc (a₀ ^ (2 ^ n) + β) * (a₀ + a)
        = a₀ ^ (2 ^ n + 1) + ((β * a₀) ^ (2 ^ n) + β * a₀) + β * a +
            (a * a₀ ^ (2 ^ n) + (β * a₀) ^ (2 ^ n)) := by
          rw [pow_succ a₀ (2 ^ n), mul_pow, hβ]
          have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
          linear_combination -(a * a₀ ^ (2 ^ n)) * h2
      _ = β ^ (2 ^ n + 1) + β * a + (a * a₀ ^ (2 ^ n) + a * a₀ ^ (2 ^ n)) := by
          rw [hmem, mul_pow, hβ]
      _ = 0 := by
          rw [pow_succ' β (2 ^ n), hβ, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
            add_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

/-! ### 2. Order, Riemann–Roch, and Product Helpers -/

theorem two_pow_eq_two_mul : 2 ^ n = 2 * 2 ^ (n - 1) :=
  two_pow_eq_two_mul_pred h.two_le

theorem ord_x_sub_C_pos_iff {a b c : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    0 < (h.affinePlace hb).ord (x - algebraMap k F c) ↔ a = c := by
  refine ⟨fun hpos ↦ ?_, fun hac ↦ by subst hac; rw [h.ord_affinePlace_x_sub_C hb]; decide⟩
  have hne : x - algebraMap k F c ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap c)
  have hvc : (h.affinePlace hb).valuation (x - algebraMap k F c) < 1 :=
    ((h.affinePlace hb).valuation_lt_one_iff_ord_pos hne).mpr hpos
  have hva := h.valuation_affinePlace_x_sub_C_lt_one hb
  by_contra hac
  have hsub : (h.affinePlace hb).valuation (algebraMap k F (c - a)) < 1 := by
    rw [map_sub, show algebraMap k F c - algebraMap k F a =
      (x - algebraMap k F a) - (x - algebraMap k F c) by ring]
    exact Valuation.map_sub_lt _ hva hvc
  rw [(h.affinePlace hb).valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hac)))] at hsub
  exact lt_irrefl _ hsub

theorem ord_y_sub_C_pos_iff {a b d : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    0 < (h.affinePlace hb).ord (y - algebraMap k F d) ↔ b = d := by
  refine ⟨fun hpos ↦ ?_, fun hbd ↦ by subst hbd; exact h.one_le_ord_affinePlace_y_sub_C hb⟩
  have hne : y - algebraMap k F d ≠ 0 := fun h0 ↦
    h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap d)
  have hvd : (h.affinePlace hb).valuation (y - algebraMap k F d) < 1 :=
    ((h.affinePlace hb).valuation_lt_one_iff_ord_pos hne).mpr hpos
  have hvb := h.valuation_affinePlace_y_sub_C_lt_one hb
  by_contra hbd
  have hsub : (h.affinePlace hb).valuation (algebraMap k F (d - b)) < 1 := by
    rw [map_sub, show algebraMap k F d - algebraMap k F b =
      (y - algebraMap k F b) - (y - algebraMap k F d) by ring]
    exact Valuation.map_sub_lt _ hvb hvd
  rw [(h.affinePlace hb).valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hbd)))] at hsub
  exact lt_irrefl _ hsub

theorem ord_shiftedY_sub_C_pos_of_mem {β γ a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1))
    (hpt : b + β ^ 2 * a ^ 2 + β * a = γ) :
    0 < (h.affinePlace hb).ord (h.shiftedY β - algebraMap k F γ) := by
  have := h.char_two; have := h.charP_top
  rw [h.shiftedY_def, ← hpt]
  have hdecomp : y + algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x -
      algebraMap k F (b + β ^ 2 * a ^ 2 + β * a) =
      (y - algebraMap k F b) +
        algebraMap k F (β ^ 2) * (x - algebraMap k F a) ^ 2 +
        algebraMap k F β * (x - algebraMap k F a) := by
    simp only [map_add, map_mul, map_pow, CharTwo.sub_eq_add, add_pow_expChar]
    ring
  rw [hdecomp]
  set P := h.affinePlace hb
  have hvx : P.valuation (x - algebraMap k F a) < 1 := h.valuation_affinePlace_x_sub_C_lt_one hb
  have hvy : P.valuation (y - algebraMap k F b) < 1 := h.valuation_affinePlace_y_sub_C_lt_one hb
  have hle_b : P.valuation (algebraMap k F β) ≤ 1 :=
    P.mem_integers_iff.mp (P.algebraMap_mem_integers β)
  have hle_b2 : P.valuation (algebraMap k F (β ^ 2)) ≤ 1 :=
    P.mem_integers_iff.mp (P.algebraMap_mem_integers (β ^ 2))
  have hv2 : P.valuation (algebraMap k F (β ^ 2) * (x - algebraMap k F a) ^ 2) < 1 := by
    rw [map_mul, map_pow P.valuation]
    exact (mul_le_mul_of_nonneg_right hle_b2 zero_le).trans_lt
      (by rw [one_mul]; exact pow_lt_one₀ zero_le hvx two_ne_zero)
  have hv3 : P.valuation (algebraMap k F β * (x - algebraMap k F a)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hle_b zero_le).trans_lt (by rwa [one_mul])
  have hne_sh : (y - algebraMap k F b) +
      algebraMap k F (β ^ 2) * (x - algebraMap k F a) ^ 2 +
      algebraMap k F β * (x - algebraMap k F a) ≠ 0 := by
    rw [← hdecomp, hpt, ← h.shiftedY_def]; exact h.shiftedY_sub_C_ne_zero β γ
  exact (P.valuation_lt_one_iff_ord_pos hne_sh).mp
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ hvy hv2) hv3)

theorem x_sub_C_mem_rr (a : k) :
    x - algebraMap k F a ∈
      riemannRochSpace (((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  have hne : x - algebraMap k F a ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff hne]
  refine ⟨?_, fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp
    (sub_mem (h.x_mem_integers_of_ne_inftyPlace hQ) (Q.algebraMap_mem_integers a))⟩
  have hinf : h.inftyPlace.ord x < 0 := by
    rw [h.ord_inftyPlace_x]; exact neg_neg_of_pos (by positivity)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [h.ord_inftyPlace_x]
  · have ha_ord : h.inftyPlace.ord (algebraMap k F a) = 0 :=
      h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap a)
    rw [sub_eq_add_neg, h.inftyPlace.ord_add_eq_min_of_ord_ne h.transcendental_x.ne_zero
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr ha0))
      (by rw [h.inftyPlace.ord_neg, ha_ord]; exact hinf.ne),
      h.inftyPlace.ord_neg, ha_ord, min_eq_left hinf.le, h.ord_inftyPlace_x]; push_cast; rfl

theorem y_sub_C_mem_rr (b : k) :
    y - algebraMap k F b ∈
      riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  have hne : y - algebraMap k F b ≠ 0 := fun h0 ↦
    h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff hne]
  refine ⟨?_, fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp
    (sub_mem (h.y_mem_integers_of_ne_inftyPlace hQ) (Q.algebraMap_mem_integers b))⟩
  have hinf : h.inftyPlace.ord y < 0 := by
    rw [h.ord_inftyPlace_y]; exact neg_neg_of_pos (by positivity)
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [h.ord_inftyPlace_y]
  · have hb_ord : h.inftyPlace.ord (algebraMap k F b) = 0 :=
      h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap b)
    rw [sub_eq_add_neg, h.inftyPlace.ord_add_eq_min_of_ord_ne h.transcendental_y.ne_zero
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hb0))
      (by rw [h.inftyPlace.ord_neg, hb_ord]; exact hinf.ne),
      h.inftyPlace.ord_neg, hb_ord, min_eq_left hinf.le, h.ord_inftyPlace_y]

theorem shiftedY_sub_C_mem_rr (β γ : k) :
    h.shiftedY β - algebraMap k F γ ∈
      riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  have := h.char_two; have := h.charP_top
  rw [h.shiftedY_def, show y + algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x -
      algebraMap k F γ =
      (algebraMap k F 1 * y + algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x +
        algebraMap k F γ) by rw [CharTwo.sub_eq_add, map_one, one_mul]]
  exact h.mem_riemannRochSpace_inftyPlace_succ_two_pow_iff.mpr ⟨1, β ^ 2, β, γ, rfl⟩

theorem shiftedY_sub_C_mem_integers {Q : Place k F} (hQ : Q ≠ h.inftyPlace) (β γ : k) :
    h.shiftedY β - algebraMap k F γ ∈ Q.integers := by
  rw [h.shiftedY_def]
  exact sub_mem (add_mem (add_mem (h.y_mem_integers_of_ne_inftyPlace hQ)
    (mul_mem (Q.algebraMap_mem_integers _) (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQ) 2)))
    (mul_mem (Q.algebraMap_mem_integers _) (h.x_mem_integers_of_ne_inftyPlace hQ)))
    (Q.algebraMap_mem_integers γ)

theorem riemannRochSpace_mul_mem {m₁ m₂ : ℕ} {f₁ f₂ : F}
    (hf₁ : f₁ ∈ riemannRochSpace ((m₁ : ℤ) • WeilDivisor.ofPoint h.inftyPlace))
    (hf₂ : f₂ ∈ riemannRochSpace ((m₂ : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    f₁ * f₂ ∈ riemannRochSpace (((m₁ + m₂ : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rcases eq_or_ne f₁ 0 with rfl | hf₁0; · simp
  rcases eq_or_ne f₂ 0 with rfl | hf₂0; · simp
  obtain ⟨h1_inf, h1_fin⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hf₁0).mp hf₁
  obtain ⟨h2_inf, h2_fin⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hf₂0).mp hf₂
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff (mul_ne_zero hf₁0 hf₂0)]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rw [h.inftyPlace.ord_mul hf₁0 hf₂0]; push_cast; linarith
  · rw [Q.ord_mul hf₁0 hf₂0]; exact add_nonneg (h1_fin Q hQ) (h2_fin Q hQ)

theorem riemannRochSpace_prod_mem {α : Type*} (s : Finset α) (d : ℕ) (f : α → F)
    (hf : ∀ a ∈ s, f a ∈ riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    (∏ a ∈ s, f a) ∈
      riemannRochSpace (((s.card * d : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.cast_zero, zero_smul]
      exact one_mem_riemannRochSpace_iff.mpr le_rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
      exact mul_comm (f a) _ ▸ h.riemannRochSpace_mul_mem
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (hf a (Finset.mem_insert_self a s))

theorem riemannRochSpace_zsmul_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    riemannRochSpace ((m₁ : ℤ) • WeilDivisor.ofPoint h.inftyPlace) ≤
      riemannRochSpace ((m₂ : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
  riemannRochSpace_mono <| WeilDivisor.le_iff.mpr fun Q ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q h.inftyPlace with rfl | hQ
    · rw [WeilDivisor.coeff_ofPoint_self, mul_one, mul_one]; exact_mod_cast hm
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, mul_zero]

omit h in
theorem ord_prod_pos_of_mem {α : Type*} (s : Finset α) (f : α → F) (Q : Place k F)
    (hnn : ∀ a ∈ s, 0 ≤ Q.ord (f a)) (hpos : ∃ a ∈ s, 0 < Q.ord (f a))
    (hne : ∀ a ∈ s, f a ≠ 0) : 0 < Q.ord (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨a, ha, _⟩ := hpos; simp at ha
  | insert a s ha ih =>
      rw [Finset.prod_insert ha,
        Q.ord_mul (hne a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun b hb ↦ hne b (Finset.mem_insert_of_mem hb))]
      rcases hpos with ⟨x, hx, hxpos⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · have hrest : 0 ≤ Q.ord (∏ b ∈ s, f b) :=
          Q.mem_integers_iff_ord_nonneg.mp (prod_mem fun b hb ↦
            Q.mem_integers_iff_ord_nonneg.mpr (hnn b (Finset.mem_insert_of_mem hb)))
        omega
      · have ha0 := hnn a (Finset.mem_insert_self a s)
        have hih := ih (fun b hb ↦ hnn b (Finset.mem_insert_of_mem hb)) ⟨x, hxs, hxpos⟩
          (fun b hb ↦ hne b (Finset.mem_insert_of_mem hb))
        omega

omit [Algebra k F] h in
theorem pow_card_sq_local [Finite k] {n : ℕ} (hk : Nat.card k = (2 ^ n) ^ 2) (a : k) :
    a ^ ((2 ^ n) ^ 2) = a := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [← hk, ← Fintype.card_eq_nat_card]; exact FiniteField.pow_card a

/-! ### 3. `placeX` Coordinate Extraction and Fiber Cardinalities -/

section PlaceXAPI

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

theorem card_enum_eq {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    Fintype.card ι = (2 ^ n) ^ 3 / 2 := by
  classical
  let _ : Fintype h.FiniteRationalIdx := Fintype.ofFinite _
  let φ : ι → h.FiniteRationalIdx := fun i ↦
    Classical.choose (h.canonicalPlaceEnum_surjective hk (hP i) (hPne i))
  have hφ : ∀ i, h.canonicalPlaceEnum (φ i) = P i := fun i ↦
    Classical.choose_spec (h.canonicalPlaceEnum_surjective hk (hP i) (hPne i))
  have hbij : Function.Bijective φ := ⟨fun i₁ i₂ heq ↦ hPinj (by rw [← hφ i₁, ← hφ i₂, heq]),
    fun p ↦ by
      obtain ⟨i, hi⟩ := hPsurj _ (h.degree_canonicalPlaceEnum hk p)
        (h.canonicalPlaceEnum_ne_inftyPlace p)
      exact ⟨i, h.canonicalPlaceEnum_injective ((hφ i).trans hi)⟩⟩
  rw [Fintype.card_congr (Equiv.ofBijective φ hbij), h.card_finiteRationalIdx hk]

theorem eval_shiftedY_sub_C_eq {β γ a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1))
    (hmem : h.shiftedY β - algebraMap k F γ ∈ (h.affinePlace hb).integers) :
    (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb)
        ⟨h.shiftedY β - algebraMap k F γ, hmem⟩ = b + β ^ 2 * a ^ 2 + β * a - γ := by
  set P := h.affinePlace hb
  have hxP := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  have hyP := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  rw [show (⟨h.shiftedY β - algebraMap k F γ, hmem⟩ : P.integers) =
      ⟨y, hyP⟩ + algebraMap k P.integers (β ^ 2) * ⟨x, hxP⟩ ^ 2 +
        algebraMap k P.integers β * ⟨x, hxP⟩ - algebraMap k P.integers γ from
      Subtype.ext (by dsimp only; rw [h.shiftedY_def]; simp),
    map_sub, map_add, map_add, map_mul, map_mul, Place.evalAtRational_algebraMap,
    Place.evalAtRational_algebraMap, Place.evalAtRational_algebraMap, map_pow,
    h.evalAtRational_affinePlace_x hk hb, h.evalAtRational_affinePlace_y hk hb]

/-- The affine `x`-coordinate of the finite rational place `P i` in an enumeration `P`. -/
noncomputable def placeX {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) (i : ι) : k :=
  Classical.choose ((h.eq_inftyPlace_or_exists_affinePlace hk (hP i)).resolve_left (hPne i))

/-- Each finite rational place `P i` equals `h.affinePlace hb` for some `b` in the fiber over
`h.placeX hk hP hPne i`. -/
theorem placeX_spec {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) (i : ι) :
    ∃ b : k, ∃ hb : (abdonTorresPoly k n).eval b = (h.placeX hk hP hPne i) ^ (2 ^ n + 1),
      P i = h.affinePlace hb :=
  Classical.choose_spec ((h.eq_inftyPlace_or_exists_affinePlace hk (hP i)).resolve_left (hPne i))

/-- Characterization of `h.placeX hk hP hPne i = a` in terms of `h.affinePlace`. -/
theorem placeX_eq_iff {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) (i : ι) (a : k) :
    h.placeX hk hP hPne i = a ↔
      ∃ b : k, ∃ hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1), P i = h.affinePlace hb := by
  constructor
  · rintro rfl; exact h.placeX_spec hk hP hPne i
  · rintro ⟨b', hb', hPi'⟩
    obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
    exact ((h.affinePlace_inj hb hb').mp (hPi.symm.trans hPi')).1

/-- Each `x`-fiber `{i | h.placeX hk hP hPne i = a}` in a bijection `P` with all finite rational
places has cardinality `2 ^ (n - 1)`. -/
theorem card_filter_placeX_eq {ι : Type*} [Fintype ι] [DecidableEq k] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (a : k) :
    (Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a).card = 2 ^ (n - 1) := by
  classical
  have := h.char_two
  set S := Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i = a
  set F_a := abdonTorresFiber k n (a ^ (2 ^ n + 1))
  have hbij : S.card = F_a.card := by
    refine Finset.card_bij
      (fun i hi ↦ Classical.choose ((h.placeX_eq_iff hk hP hPne i a).mp
        (Finset.mem_filter.mp hi).2))
      (fun i hi ↦ by
        obtain ⟨hb, _⟩ := Classical.choose_spec ((h.placeX_eq_iff hk hP hPne i a).mp
          (Finset.mem_filter.mp hi).2)
        exact mem_abdonTorresFiber.mpr hb)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        obtain ⟨hb₁, hPi₁⟩ := Classical.choose_spec ((h.placeX_eq_iff hk hP hPne i₁ a).mp
          (Finset.mem_filter.mp hi₁).2)
        obtain ⟨hb₂, hPi₂⟩ := Classical.choose_spec ((h.placeX_eq_iff hk hP hPne i₂ a).mp
          (Finset.mem_filter.mp hi₂).2)
        have hPeq : h.affinePlace hb₁ = h.affinePlace hb₂ :=
          (h.affinePlace_inj hb₁ hb₂).mpr ⟨rfl, heq⟩
        exact hPinj (hPi₁.trans (hPeq.trans hPi₂.symm)))
      (fun b hb ↦ by
        have hba := mem_abdonTorresFiber.mp hb
        obtain ⟨i, hi⟩ := hPsurj _ (h.degree_affinePlace hk hba) (h.affinePlace_ne_inftyPlace hba)
        have hix : h.placeX hk hP hPne i = a :=
          (h.placeX_eq_iff hk hP hPne i a).mpr ⟨b, hba, hi⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩, ?_⟩
        obtain ⟨hb', hPi'⟩ := Classical.choose_spec ((h.placeX_eq_iff hk hP hPne i a).mp hix)
        exact ((h.affinePlace_inj hb' hba).mp (hPi'.symm.trans hi)).2)
  rw [hbij, card_abdonTorresFiber_pow h.one_le hk a]

theorem card_pow_succ_eq_local [DecidableEq k] {u : k} (hu0 : u ≠ 0)
    (hu : u ^ (2 ^ n) = u) :
    let _ : Fintype k := Fintype.ofFinite k
    (Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = u).card = 2 ^ n + 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  dsimp only
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_g : orderOf g = (2 ^ n) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      Fintype.card_eq_nat_card, hk]
  have h1lt : 1 < 2 ^ n := by have := two_pow_ge_four h.two_le; omega
  have h1le : 1 ≤ 2 ^ n := by omega
  have h1le_sq : 1 ≤ (2 ^ n) ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 u hu0))
  have hpow : g ^ (m * (2 ^ n - 1 : ℤ)) = 1 := by
    rw [zpow_mul, hm]; apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_one, Units.val_mk0,
      show (2 ^ n - 1 : ℤ) = ((2 ^ n - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one], zpow_natCast]
    exact mul_right_cancel₀ hu0 (by rw [← pow_succ, Nat.sub_add_cancel h1le, hu, one_mul])
  have hdvd : ((2 ^ n) ^ 2 - 1 : ℤ) ∣ m * (2 ^ n - 1 : ℤ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hpow
    rwa [hord_g, Nat.cast_sub h1le_sq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      at h1
  obtain ⟨r, hr⟩ := hdvd
  rw [show ((2 ^ n) ^ 2 - 1 : ℤ) = (2 ^ n + 1 : ℤ) * (2 ^ n - 1 : ℤ) by ring] at hr
  have hne1 : (2 ^ n - 1 : ℤ) ≠ 0 := by
    have h2z : (1 : ℤ) < ((2 ^ n : ℕ) : ℤ) := Nat.one_lt_cast.mpr h1lt
    push_cast at h2z; omega
  have hmr : m = (2 ^ n + 1 : ℤ) * r := mul_right_cancel₀ hne1 (by linear_combination hr)
  set θ : k := ((g ^ r : kˣ) : k)
  have hθ : θ ^ (2 ^ n + 1) = u := by
    dsimp only [θ]; rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm,
      show ((2 ^ n + 1 : ℕ) : ℤ) * r = m by push_cast; exact hmr.symm, hm, Units.val_mk0]
  have hθ0 : θ ≠ 0 := fun h0 ↦ hu0 (by rw [← hθ, h0, zero_pow (by positivity)])
  set ζ : kˣ := g ^ (2 ^ n - 1)
  have hord_ζ : orderOf ζ = 2 ^ n + 1 := by
    rw [orderOf_pow, hord_g, show (2 ^ n) ^ 2 - 1 = (2 ^ n - 1) * (2 ^ n + 1) by
      zify [h1le, h1le_sq]; ring, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]
  set U := Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = u
  have hle : U.card ≤ 2 ^ n + 1 := by
    have hsub : U.val ≤ (X ^ (2 ^ n + 1) - C u : k[X]).roots :=
      (Multiset.le_iff_subset U.nodup).mpr fun a ha ↦
        (mem_roots (X_pow_sub_C_ne_zero (by positivity) u)).mpr <| by
          simp [(Finset.mem_filter.mp ha).2, IsRoot.def]
    have := (Multiset.card_le_card hsub).trans (card_roots' _)
    rwa [natDegree_X_pow_sub_C] at this
  let φ : Fin (2 ^ n + 1) → k := fun j ↦ ((ζ ^ (j : ℕ) : kˣ) : k) * θ
  have hζ_pow : ζ ^ (2 ^ n + 1) = 1 := hord_ζ ▸ pow_orderOf_eq_one ζ
  have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ Fin.ext <| by
    have hmod := pow_inj_mod.mp
      (Units.ext (mul_right_cancel₀ hθ0 heq) : ζ ^ (j₁ : ℕ) = ζ ^ (j₂ : ℕ))
    rwa [hord_ζ, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
  have hge : 2 ^ n + 1 ≤ U.card := by
    have := Finset.card_le_card (show Finset.univ.image φ ⊆ U from fun a ha ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [φ]; rw [mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (j : ℕ),
          pow_mul, hζ_pow, one_pow, Units.val_one, one_mul, hθ]⟩)
    rwa [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin] at this
  omega

theorem card_filter_y_eq {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {c : k} (hc0 : c ≠ 0) (hc_fix : c ^ (2 ^ n) = c) {b : k} (hb : b ∈ abdonTorresFiber k n c) :
    (Finset.univ.filter fun i : ι ↦ 0 < (P i).ord (y - algebraMap k F b)).card = 2 ^ n + 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set U := Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = c
  have hU : U.card = 2 ^ n + 1 := h.card_pow_succ_eq_local hk hc0 hc_fix
  rw [← hU]
  refine Finset.card_bij
    (fun i _ ↦ h.placeX hk hP hPne i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hpos := (Finset.mem_filter.mp hi).2
      obtain ⟨b', hb', hPi⟩ := h.placeX_spec hk hP hPne i
      rw [hPi] at hpos
      have hb_eq := (h.ord_y_sub_C_pos_iff hb').mp hpos
      rw [← hb', hb_eq, mem_abdonTorresFiber.mp hb]⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have hpos₁ := (Finset.mem_filter.mp hi₁).2
      have hpos₂ := (Finset.mem_filter.mp hi₂).2
      obtain ⟨b₁, hb₁, hPi₁⟩ := h.placeX_spec hk hP hPne i₁
      obtain ⟨b₂, hb₂, hPi₂⟩ := h.placeX_spec hk hP hPne i₂
      rw [hPi₁] at hpos₁; rw [hPi₂] at hpos₂
      have hb₁_eq := (h.ord_y_sub_C_pos_iff hb₁).mp hpos₁
      have hb₂_eq := (h.ord_y_sub_C_pos_iff hb₂).mp hpos₂
      have hPeq : h.affinePlace hb₁ = h.affinePlace hb₂ :=
        (h.affinePlace_inj hb₁ hb₂).mpr ⟨heq, hb₁_eq.trans hb₂_eq.symm⟩
      exact hPinj (hPi₁.trans (hPeq.trans hPi₂.symm)))
    (fun a ha ↦ by
      have hpow : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1) := by
        rw [mem_abdonTorresFiber.mp hb, (Finset.mem_filter.mp ha).2]
      obtain ⟨i, hi⟩ := hPsurj _ (h.degree_affinePlace hk hpow) (h.affinePlace_ne_inftyPlace hpow)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (h.placeX_eq_iff hk hP hPne i a).mpr ⟨b, hpow, hi⟩⟩
      rw [hi, h.ord_y_sub_C_pos_iff hpow])

end PlaceXAPI

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
