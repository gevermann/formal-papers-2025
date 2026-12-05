module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iwan Praton, Weiran Zeng, "Amicable
   Triangle and Rectangles on the Integer Lattice", arXiv:2503.20458,
   https://arxiv.org/abs/2503.20458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20458.AmicablePolygon

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Amicable Heronian and Lattice Triangles

This module proves, under standard Lean axioms, that up to rigid motion there is a unique pair
of amicable Heronian triangles—and hence a unique pair of amicable lattice triangles—namely the
companion triangles `amicableTriangleA` (with side lengths `(9, 12, 15)`, area `54`, perimeter
`36`) and `amicableTriangleB` (with side lengths `(3, 25, 26)`, area `36`, perimeter `54`).

## Main declarations

* `Papers.arxiv_2503_20458.triangleSideMultiset_amicableTriangleA`,
  `Papers.arxiv_2503_20458.triangleSideMultiset_amicableTriangleB`: side-length multisets of the
  two companion lattice triangles.
* `Papers.arxiv_2503_20458.not_areCongruentTriangles_amicableTriangleA_amicableTriangleB`:
  non-congruence of `amicableTriangleA` and `amicableTriangleB`.
* `Papers.arxiv_2503_20458.nat_amicable_heronian_sides_unique`: natural-number Praton–Shalqini
  classification of sorted side triples `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` of amicable Heronian
  triangles.
* `Papers.arxiv_2503_20458.amicable_heronian_triangles_unique`: uniqueness of amicable Heronian
  triangles up to rigid motion.
* `Papers.arxiv_2503_20458.amicable_lattice_triangles_unique`,
  `Papers.arxiv_2503_20458.amicable_lattice_triangles_iff`,
  `Papers.arxiv_2503_20458.exists_unique_pair_amicable_lattice_triangles`: uniqueness and
  characterization of amicable lattice triangles up to rigid motion.

## Source correspondence

* `main.tex` (`arXiv:2503.20458`, Section *Triangles*):
  - Witness side multisets and non-congruence:
    `triangleSideMultiset_amicableTriangleA`, `triangleSideMultiset_amicableTriangleB`,
    `not_areCongruentTriangles_amicableTriangleA_amicableTriangleB`.
  - Praton–Shalqini classification of amicable Heronian triangles:
    `nat_amicable_heronian_sides_unique`, `amicable_heronian_triangles_unique`.
  - Theorem 1 (uniqueness of amicable lattice triangles):
    `amicable_lattice_triangles_unique`, `amicable_lattice_triangles_iff`,
    `exists_unique_pair_amicable_lattice_triangles`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_20458

/-! ### Witness side multisets and non-congruence -/

section Witnesses

/-- The unordered side-length multiset of `amicableTriangleA` is `{9, 12, 15}`. -/
@[simp, grind =]
theorem triangleSideMultiset_amicableTriangleA :
    triangleSideMultiset amicableTriangleA = ↑[(9 : ℝ), 12, 15] := by
  rw [triangleSideMultiset_def, edgeLength_amicableTriangleA_zero,
    edgeLength_amicableTriangleA_one, edgeLength_amicableTriangleA_two]
  exact Multiset.coe_eq_coe.mpr ((List.Perm.swap (15 : ℝ) 12 []).cons 9).symm

/-- The unordered side-length multiset of `amicableTriangleB` is `{3, 25, 26}`. -/
@[simp, grind =]
theorem triangleSideMultiset_amicableTriangleB :
    triangleSideMultiset amicableTriangleB = ↑[(3 : ℝ), 25, 26] := by
  rw [triangleSideMultiset_def, edgeLength_amicableTriangleB_zero,
    edgeLength_amicableTriangleB_one, edgeLength_amicableTriangleB_two]
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap (25 : ℝ) 3 [26]).symm

/-- `amicableTriangleA` and `amicableTriangleB` are not congruent up to rigid motion. -/
theorem not_areCongruentTriangles_amicableTriangleA_amicableTriangleB :
    ¬ AreCongruentTriangles amicableTriangleA amicableTriangleB :=
  (areAmicableTriangles_iff amicableTriangleA amicableTriangleB).mp
    areAmicableTriangles_amicableTriangleA_amicableTriangleB |>.1

end Witnesses

/-! ### Elementary number-theoretic helpers for Heron equations -/

section NatHeronHelpers

private lemma add_le_mul_add_one {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x + y ≤ x * y + 1 := by
  have h : 0 ≤ (x - 1) * (y - 1) := Nat.zero_le _
  zify [hx, hy] at h ⊢
  nlinarith

private lemma two_mul_sub_three_gt {x : ℕ} (hx : 4 ≤ x) :
    2 * x ^ 2 < (2 * x) * (2 * x - 3) := by
  zify [hx, (by omega : 3 ≤ 2 * x)]
  nlinarith

private lemma three_mul_two_mul_sub_four_gt {x : ℕ} (hx : 4 ≤ x) :
    4 * x ^ 2 < 3 * (2 * x) * (2 * x - 4) := by
  zify [hx, (by omega : 4 ≤ 2 * x)]
  nlinarith

private lemma v_sub_four_mul_gt {v : ℕ} (hv : 9 ≤ v) :
    v * (v + 1) < (v - 4) * (2 * v + 1) := by
  zify [(by omega : 4 ≤ v)]
  nlinarith

private lemma not_sq_of_between {x D : ℕ} (m : ℕ) (h1 : m ^ 2 < D) (h2 : D < (m + 1) ^ 2) :
    x ^ 2 ≠ D := by
  rcases le_or_gt x m with h | h <;> nlinarith

private def not_sq_of_eq_between {α : Sort*} (x m D : ℕ) (h : x ^ 2 = D)
    (h1 : m ^ 2 < D) (h2 : D < (m + 1) ^ 2) : α :=
  False.elim (not_sq_of_between m h1 h2 h)

private lemma not_mul_sub_of_between {S c K : ℕ} (m : ℕ) (_hc : c ≤ m)
    (h1 : m * (m - c) < K) (h2 : K < (m + 1) * (m + 1 - c)) :
    S * (S - c) ≠ K := by
  intro h
  rcases le_or_gt S m with hle | hgt
  · have hsub : S - c ≤ m - c := Nat.sub_le_sub_right hle c
    have hmul : S * (S - c) ≤ m * (m - c) := Nat.mul_le_mul hle hsub
    omega
  · have hge1 : m + 1 ≤ S := hgt
    have hsub : m + 1 - c ≤ S - c := Nat.sub_le_sub_right hge1 c
    have hmul : (m + 1) * (m + 1 - c) ≤ S * (S - c) := Nat.mul_le_mul hge1 hsub
    omega

private lemma not_four_mul_sq_of_not_dvd {S₁ S₂ U₁ V₁ W₁ : ℕ}
    (heq : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁) (hndvd : ¬ S₁ ∣ 4 * S₂ ^ 2) : False :=
  hndvd ⟨U₁ * V₁ * W₁, by rw [heq]; ring⟩

private lemma eq_of_sq_eq_sq {x m : ℕ} (h : x ^ 2 = m ^ 2) : x = m := by
  rcases lt_trichotomy x m with hlt | rfl | hgt <;> nlinarith

private lemma coprime_mul_eq_sq :
    ∀ z x y : ℕ, Nat.Coprime x y → x * y = z ^ 2 →
      (∃ a : ℕ, x = a ^ 2) ∧ (∃ b : ℕ, y = b ^ 2) := by
  intro z
  refine Nat.strong_induction_on z fun z ih x y hcop hmul ↦ ?_
  rcases Nat.lt_trichotomy z 1 with hz0 | hz1 | hz1
  · have hz_zero : z = 0 := by omega
    rw [hz_zero, zero_pow two_ne_zero, mul_eq_zero] at hmul
    rcases hmul with rfl | rfl
    · rw [Nat.coprime_zero_left] at hcop
      subst hcop
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · rw [Nat.coprime_zero_right] at hcop
      subst hcop
      exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  · rw [hz1, one_pow, mul_eq_one] at hmul
    rcases hmul with ⟨rfl, rfl⟩
    exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  · set p := z.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨z', hz'⟩ := Nat.minFac_dvd z
    have hz'_pos : 0 < z' := by
      by_contra h0
      have hz0 : z' = 0 := by omega
      rw [hz', hz0, mul_zero] at hz1
      omega
    have hp_ge : 2 ≤ p := hp.two_le
    have hz'_lt : z' < z := by
      rw [hz']
      simpa using Nat.mul_lt_mul_of_pos_right hp_ge hz'_pos
    have hpdvd_xy : p ∣ x * y := by
      refine ⟨p * z' ^ 2, ?_⟩
      calc
        x * y = z ^ 2 := hmul
        _ = (p * z') ^ 2 := by rw [hz']
        _ = p * (p * z' ^ 2) := by ring
    rcases hp.dvd_mul.mp hpdvd_xy with hpx | hpy
    · have hnot_py : ¬ p ∣ y := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hpx)
      obtain ⟨x', rfl⟩ := hpx
      have hpx'_mul : p * z' ^ 2 = x' * y := by
        have h1 : p * (x' * y) = p * (p * z' ^ 2) := by
          calc
            p * (x' * y) = p * x' * y := by ring
            _ = z ^ 2 := hmul
            _ = (p * z') ^ 2 := by rw [hz']
            _ = p * (p * z' ^ 2) := by ring
        exact (Nat.mul_left_cancel hp.pos h1).symm
      have hpx' : p ∣ x' := (hp.dvd_mul.mp ⟨z' ^ 2, hpx'_mul.symm⟩).resolve_right hnot_py
      obtain ⟨x'', rfl⟩ := hpx'
      have hx''y : x'' * y = z' ^ 2 := by
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have h1 : p ^ 2 * (x'' * y) = p ^ 2 * z' ^ 2 := by
          calc
            p ^ 2 * (x'' * y) = p * (p * x'') * y := by ring
            _ = z ^ 2 := hmul
            _ = (p * z') ^ 2 := by rw [hz']
            _ = p ^ 2 * z' ^ 2 := by ring
        exact Nat.mul_left_cancel hp2_pos h1
      have hcop'' : Nat.Coprime x'' y :=
        hcop.coprime_dvd_left ⟨p ^ 2, by ring⟩
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := ih z' hz'_lt x'' y hcop'' hx''y
      exact ⟨⟨p * a, by ring⟩, ⟨b, rfl⟩⟩
    · have hnot_px : ¬ p ∣ x :=
        hp.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hpy)
      obtain ⟨y', rfl⟩ := hpy
      have hpy'_mul : p * z' ^ 2 = x * y' := by
        have h1 : p * (x * y') = p * (p * z' ^ 2) := by
          calc
            p * (x * y') = x * (p * y') := by ring
            _ = z ^ 2 := hmul
            _ = (p * z') ^ 2 := by rw [hz']
            _ = p * (p * z' ^ 2) := by ring
        exact (Nat.mul_left_cancel hp.pos h1).symm
      have hpy' : p ∣ y' := (hp.dvd_mul.mp ⟨z' ^ 2, hpy'_mul.symm⟩).resolve_left hnot_px
      obtain ⟨y'', rfl⟩ := hpy'
      have hxy'' : x * y'' = z' ^ 2 := by
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have h1 : p ^ 2 * (x * y'') = p ^ 2 * z' ^ 2 := by
          calc
            p ^ 2 * (x * y'') = x * (p * (p * y'')) := by ring
            _ = z ^ 2 := hmul
            _ = (p * z') ^ 2 := by rw [hz']
            _ = p ^ 2 * z' ^ 2 := by ring
        exact Nat.mul_left_cancel hp2_pos h1
      have hcop'' : Nat.Coprime x y'' :=
        hcop.coprime_dvd_right ⟨p ^ 2, by ring⟩
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := ih z' hz'_lt x y'' hcop'' hxy''
      exact ⟨⟨a, rfl⟩, ⟨p * b, by ring⟩⟩

private lemma coprime_mul_eq_prime_mul_sq {p x y z : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime x y) (hmul : x * y = p * z ^ 2) :
    (∃ a b : ℕ, x = p * a ^ 2 ∧ y = b ^ 2 ∧ z = a * b) ∨
      (∃ a b : ℕ, x = a ^ 2 ∧ y = p * b ^ 2 ∧ z = a * b) := by
  have hpdvd : p ∣ x * y := ⟨z ^ 2, hmul⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · have hx'y : x' * y = z ^ 2 := by
      have h1 : p * (x' * y) = p * z ^ 2 := by simpa [mul_assoc] using hmul
      exact Nat.mul_left_cancel hp.pos h1
    have hcop' : Nat.Coprime x' y := hcop.coprime_dvd_left ⟨p, by ring⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := coprime_mul_eq_sq z x' y hcop' hx'y
    refine Or.inl ⟨a, b, rfl, rfl, eq_of_sq_eq_sq ?_⟩
    rw [← hx'y]
    ring
  · have hxy' : x * y' = z ^ 2 := by
      have h1 : p * (x * y') = p * z ^ 2 := by
        calc
          p * (x * y') = x * (p * y') := by ring
          _ = p * z ^ 2 := hmul
      exact Nat.mul_left_cancel hp.pos h1
    have hcop' : Nat.Coprime x y' := hcop.coprime_dvd_right ⟨p, by ring⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := coprime_mul_eq_sq z x y' hcop' hxy'
    refine Or.inr ⟨a, b, rfl, rfl, eq_of_sq_eq_sq ?_⟩
    rw [← hxy']
    ring

private lemma coprime_self_sub_one {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime m (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp

private lemma coprime_odd_sub_two {m : ℕ} (hm : 2 ≤ m) (hodd : ¬ 2 ∣ m) :
    Nat.Coprime m (m - 2) := by
  refine Nat.coprime_of_dvd fun p hp hpm hpm2 ↦ ?_
  have hpdvd2 : p ∣ 2 := by
    have hsub : m - (m - 2) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hpm hpm2
  rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdvd2 with rfl
  exact hodd hpm

private lemma mod3_eq_zero_of_two_mul_sq {x y : ℕ} (hy3 : 3 ≤ y)
    (h : 2 * x ^ 2 = y * (y - 3)) : x % 3 = 0 ∧ y % 3 = 0 := by
  have h1 : (2 * x ^ 2) % 3 = (y * (y - 3)) % 3 := congrArg (· % 3) h
  rw [Nat.mul_mod, Nat.pow_mod, Nat.mul_mod y] at h1
  have hsub : (y - 3) % 3 = y % 3 := by omega
  rw [hsub] at h1
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    (rw [hx, hy] at h1 ⊢; first | exact ⟨rfl, rfl⟩ | norm_num at h1)

private lemma not_sq_add_one_eq_three_mul (a b : ℕ) : b ^ 2 + 1 ≠ 3 * a ^ 2 := by
  intro h
  have h1 : (b ^ 2 + 1) % 3 = (3 * a ^ 2) % 3 := congrArg (· % 3) h
  rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod] at h1
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hb with hb | hb | hb <;> rw [hb] at h1 <;> norm_num at h1

private lemma not_sq_eq_three_mul_add_two (a b : ℕ) : a ^ 2 ≠ 3 * b ^ 2 + 2 := by
  intro h
  have h1 : a ^ 2 % 3 = (3 * b ^ 2 + 2) % 3 := congrArg (· % 3) h
  rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod] at h1
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rw [ha] at h1 <;> norm_num at h1

private lemma solve_mul_sub_one_eq_two_sq {k m : ℕ} (hk2 : 2 ≤ k) (hk89 : k ≤ 89)
    (hm2 : 2 ≤ m) (hkm : m * (m - 1) = 2 * k ^ 2) :
    (k = 6 ∧ m = 9) ∨ (k = 35 ∧ m = 50) := by
  have hcop : Nat.Coprime m (m - 1) := coprime_self_sub_one (by omega)
  rcases coprime_mul_eq_prime_mul_sq Nat.prime_two hcop hkm with
    ⟨a, b, rfl, hm1, rfl⟩ | ⟨a, b, rfl, hm1, rfl⟩
  · have hb_sq : b ^ 2 = 2 * a ^ 2 - 1 := hm1.symm
    have ha_ge : 1 ≤ a := by nlinarith
    have hb_ge : 1 ≤ b := by nlinarith
    have ha_le_b : a ≤ b := by
      have h1 : a ^ 2 ≤ 2 * a ^ 2 - 1 := by omega
      nlinarith
    have ha_le : a ≤ 9 := by nlinarith
    interval_cases a
    · norm_num at hb_sq
      have hb1 : b = 1 := by nlinarith
      subst hb1
      omega
    · exact not_sq_of_eq_between b 2 7 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between b 4 17 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between b 5 31 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · have hb7 : b = 7 := eq_of_sq_eq_sq (by norm_num [hb_sq] : b ^ 2 = 7 ^ 2)
      subst hb7
      exact Or.inr ⟨rfl, rfl⟩
    · exact not_sq_of_eq_between b 8 71 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between b 9 97 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between b 11 127 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between b 12 161 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
  · have ha_sq : a ^ 2 = 2 * b ^ 2 + 1 := by omega
    have hb_ge : 1 ≤ b := by nlinarith
    have hb_lt_a : b < a := by nlinarith
    have hb_le : b ≤ 9 := by nlinarith
    interval_cases b
    · exact not_sq_of_eq_between a 1 3 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · have ha3 : a = 3 := eq_of_sq_eq_sq (by norm_num [ha_sq] : a ^ 2 = 3 ^ 2)
      subst ha3
      exact Or.inl ⟨rfl, rfl⟩
    · exact not_sq_of_eq_between a 4 19 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 5 33 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 7 51 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 8 73 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 9 99 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 11 129 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
    · exact not_sq_of_eq_between a 12 163 (by norm_num [ha_sq]) (by norm_num) (by norm_num)

private lemma solve_mul_sub_two_eq_three_sq {k m : ℕ} (hk2 : 2 ≤ k) (hk69 : k ≤ 69)
    (hm4 : 4 ≤ m) (hkm : m * (m - 2) = 3 * k ^ 2) :
    (k = 4 ∧ m = 8) ∨ (k = 15 ∧ m = 27) ∨ (k = 56 ∧ m = 98) := by
  by_cases h2m : 2 ∣ m
  · obtain ⟨n, rfl⟩ := h2m
    have hn_ge : 2 ≤ n := by omega
    have h2k : 2 ∣ k := by
      have h1 : 4 * (n * (n - 1)) = 3 * k ^ 2 := by
        have h2n2 : 2 ≤ 2 * n := by omega
        have hn1 : 1 ≤ n := by omega
        zify [hn_ge, h2n2, hn1] at hkm ⊢
        linear_combination hkm
      have h2dvd : 2 ∣ 3 * k ^ 2 := ⟨2 * (n * (n - 1)), by omega⟩
      have h2ksq : 2 ∣ k ^ 2 := (Nat.prime_two.dvd_mul.mp h2dvd).resolve_left (by decide)
      exact Nat.prime_two.dvd_of_dvd_pow h2ksq
    obtain ⟨r, rfl⟩ := h2k
    have hr_ge : 1 ≤ r := by omega
    have hr_le : r ≤ 34 := by omega
    have hnr : n * (n - 1) = 3 * r ^ 2 := by
      have h1 : 4 * (n * (n - 1)) = 4 * (3 * r ^ 2) := by
        have h2n2 : 2 ≤ 2 * n := by omega
        have hn1 : 1 ≤ n := by omega
        zify [hn_ge, h2n2, hn1] at hkm ⊢
        linear_combination hkm
      exact Nat.mul_left_cancel (by decide : 0 < 4) h1
    have hcop : Nat.Coprime n (n - 1) := coprime_self_sub_one (by omega)
    rcases coprime_mul_eq_prime_mul_sq Nat.prime_three hcop hnr with
      ⟨a, b, rfl, hn1, rfl⟩ | ⟨a, b, rfl, hn1, rfl⟩
    · exact False.elim (not_sq_add_one_eq_three_mul a b (by omega))
    · have ha_sq : a ^ 2 = 3 * b ^ 2 + 1 := by omega
      have hb_ge : 1 ≤ b := by nlinarith
      have hb_lt_a : b < a := by nlinarith
      have hb_le : b ≤ 5 := by nlinarith
      interval_cases b
      · have ha2 : a = 2 := eq_of_sq_eq_sq (by norm_num [ha_sq] : a ^ 2 = 2 ^ 2)
        subst ha2
        exact Or.inl ⟨rfl, rfl⟩
      · exact not_sq_of_eq_between a 3 13 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
      · exact not_sq_of_eq_between a 5 28 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
      · have ha7 : a = 7 := eq_of_sq_eq_sq (by norm_num [ha_sq] : a ^ 2 = 7 ^ 2)
        subst ha7
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact not_sq_of_eq_between a 8 76 (by norm_num [ha_sq]) (by norm_num) (by norm_num)
  · have hcop : Nat.Coprime m (m - 2) := coprime_odd_sub_two (by omega) h2m
    rcases coprime_mul_eq_prime_mul_sq Nat.prime_three hcop hkm with
      ⟨a, b, rfl, hm2, rfl⟩ | ⟨a, b, rfl, hm2, rfl⟩
    · have hb_sq : b ^ 2 = 3 * a ^ 2 - 2 := hm2.symm
      have ha_ge : 2 ≤ a := by nlinarith
      have ha_le_b : a ≤ b := by
        have h1 : a ^ 2 ≤ 3 * a ^ 2 - 2 := by omega
        nlinarith
      have ha_le : a ≤ 8 := by nlinarith
      interval_cases a
      · exact not_sq_of_eq_between b 3 10 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
      · have hb5 : b = 5 := eq_of_sq_eq_sq (by norm_num [hb_sq] : b ^ 2 = 5 ^ 2)
        subst hb5
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact not_sq_of_eq_between b 6 46 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
      · exact not_sq_of_eq_between b 8 73 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
      · exact not_sq_of_eq_between b 10 106 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
      · exact not_sq_of_eq_between b 12 145 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
      · exact not_sq_of_eq_between b 13 190 (by norm_num [hb_sq]) (by norm_num) (by norm_num)
    · exact False.elim (not_sq_eq_three_mul_add_two a b (by omega))

private lemma uvw_classify_of_prod_eq_four_mul {S U V W : ℕ}
    (hW : 1 ≤ W) (hWV : W ≤ V) (hVU : V ≤ U)
    (hsum : U + V + W = S) (hprod : U * V * W = 4 * S) :
    (S = 12 ∧ U = 6 ∧ V = 4 ∧ W = 2) ∨
      (S = 15 ∧ U = 10 ∧ V = 3 ∧ W = 2) ∨
      (S = 18 ∧ U = 9 ∧ V = 8 ∧ W = 1) ∨
      (S = 21 ∧ U = 14 ∧ V = 6 ∧ W = 1) ∨
      (S = 30 ∧ U = 24 ∧ V = 5 ∧ W = 1) := by
  have hVW_le : V * W ≤ 12 := by
    have h3U : S ≤ 3 * U := by omega
    have hUpos : 0 < U := by omega
    have hmul : U * (V * W) ≤ U * 12 := by
      calc
        U * (V * W) = U * V * W := by ring
        _ = 4 * S := hprod
        _ ≤ 4 * (3 * U) := by omega
        _ = U * 12 := by ring
    exact Nat.le_of_mul_le_mul_left hmul hUpos
  have hW_le : W ≤ 3 := by
    by_contra hgt
    have hW4 : 4 ≤ W := by omega
    nlinarith
  rcases (by omega : W = 1 ∨ W = 2 ∨ W = 3) with rfl | rfl | rfl
  · have hUV_sum : U + V = S - 1 := by omega
    have hUV_prod : U * V = 4 * S := by simpa using hprod
    have hV4 : 4 ≤ V := by
      by_contra hlt
      rcases (by omega : V = 1 ∨ V = 2 ∨ V = 3) with rfl | rfl | rfl <;> omega
    have hU4 : 4 ≤ U := le_trans hV4 hVU
    have hS1 : 1 ≤ S := by omega
    have hfac : (U - 4) * (V - 4) = 20 := by
      zify [hV4, hU4, hS1] at hUV_sum hUV_prod ⊢
      linear_combination hUV_prod - 4 * hUV_sum
    have hV_le : V ≤ 8 := by
      by_contra hgt
      have hV9 : 9 ≤ V := by omega
      have hU9 : 9 ≤ U := by omega
      nlinarith
    rcases (by omega : V = 4 ∨ V = 5 ∨ V = 6 ∨ V = 7 ∨ V = 8) with
      rfl | rfl | rfl | rfl | rfl
    · norm_num at hfac
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)))
    · norm_num at hfac
      omega
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  · have hUV_sum : U + V = S - 2 := by omega
    have hUV_prod : U * V = 2 * S := by omega
    have hU2 : 2 ≤ U := le_trans hWV hVU
    have hS2 : 2 ≤ S := by omega
    have hfac : (U - 2) * (V - 2) = 8 := by
      zify [hWV, hU2, hS2] at hUV_sum hUV_prod ⊢
      linear_combination hUV_prod - 2 * hUV_sum
    have hV_le : V ≤ 4 := by
      by_contra hgt
      have hV5 : 5 ≤ V := by omega
      have hU5 : 5 ≤ U := by omega
      nlinarith
    rcases (by omega : V = 2 ∨ V = 3 ∨ V = 4) with rfl | rfl | rfl
    · norm_num at hfac
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
    · exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  · have hUV_sum : U + V = S - 3 := by omega
    have hUV_prod : 3 * (U * V) = 4 * S := by linear_combination hprod
    have h3V4 : 4 ≤ 3 * V := by omega
    have h3U4 : 4 ≤ 3 * U := by omega
    have hS3 : 3 ≤ S := by omega
    have hfac : (3 * U - 4) * (3 * V - 4) = 52 := by
      zify [h3V4, h3U4, hS3] at hUV_sum hUV_prod ⊢
      linear_combination 3 * hUV_prod - 12 * hUV_sum
    have hV3 : V = 3 := by
      by_contra hne
      have hV4 : 4 ≤ V := by omega
      have hU4 : 4 ≤ U := by omega
      nlinarith
    subst hV3
    norm_num at hfac
    omega

private lemma uvw_eq_of_sum_eq_of_prod_eq_four_mul {S U₁ V₁ W₁ U₂ V₂ W₂ : ℕ}
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hsum₁ : U₁ + V₁ + W₁ = S) (hprod₁ : U₁ * V₁ * W₁ = 4 * S)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hsum₂ : U₂ + V₂ + W₂ = S) (hprod₂ : U₂ * V₂ * W₂ = 4 * S) :
    U₁ = U₂ ∧ V₁ = V₂ ∧ W₁ = W₂ := by
  rcases uvw_classify_of_prod_eq_four_mul hW₁ hWV₁ hVU₁ hsum₁ hprod₁ with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases uvw_classify_of_prod_eq_four_mul hW₂ hWV₂ hVU₂ hsum₂ hprod₂ with
    ⟨hS, rfl, rfl, rfl⟩ | ⟨hS, rfl, rfl, rfl⟩ | ⟨hS, rfl, rfl, rfl⟩ |
    ⟨hS, rfl, rfl, rfl⟩ | ⟨hS, rfl, rfl, rfl⟩ <;>
  omega

end NatHeronHelpers

/-! ### Case analysis for ordered reduced Heron triples -/

section OrderedUVWCases

private lemma ordered_heronian_uvw_q2_eq_1 {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂)
    (hq₂ : V₂ * W₂ = 1)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : False := by
  have hV₂1 : V₂ = 1 := by nlinarith
  have hW₂1 : W₂ = 1 := by nlinarith
  subst hV₂1 hW₂1
  have hS₁3 : 3 ≤ S₁ := by omega
  have hquad : 4 * S₁ ^ 2 = (U₂ + 2) * U₂ := by
    calc
      4 * S₁ ^ 2 = S₂ * U₂ * 1 * 1 := heq₂
      _ = (U₂ + 2) * U₂ := by rw [hS₂_def]; ring
  rcases le_or_gt (U₂ + 1) (2 * S₁) with hle | hgt
  · nlinarith
  · have hge : 2 * S₁ ≤ U₂ := by omega
    nlinarith

private lemma ordered_heronian_uvw_q2_eq_4 {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hq₂ : V₂ * W₂ = 4)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : False := by
  have hW₂_le : W₂ ≤ 2 := by
    by_contra hgt
    have hW₂3 : 3 ≤ W₂ := by omega
    nlinarith
  have hS₁3 : 3 ≤ S₁ := by omega
  rcases (by omega : W₂ = 1 ∨ W₂ = 2) with rfl | rfl
  · have hV₂4 : V₂ = 4 := by omega
    subst hV₂4
    have hquad : S₁ ^ 2 = (U₂ + 5) * U₂ := by
      have h1 : 4 * S₁ ^ 2 = 4 * ((U₂ + 5) * U₂) := by
        calc
          4 * S₁ ^ 2 = S₂ * U₂ * 4 * 1 := heq₂
          _ = 4 * ((U₂ + 5) * U₂) := by rw [hS₂_def]; ring
      omega
    rcases eq_or_ne U₂ 4 with rfl | hU₂_ne
    · have hS₂9 : S₂ = 9 := by omega
      have hS₁6 : S₁ = 6 := eq_of_sq_eq_sq (by omega : S₁ ^ 2 = 6 ^ 2)
      have hprod₁ : U₁ * V₁ * W₁ = 54 := by
        have h1 : 6 * (U₁ * V₁ * W₁) = 6 * 54 := by
          calc
            6 * (U₁ * V₁ * W₁) = S₁ * U₁ * V₁ * W₁ := by rw [hS₁6]; ring
            _ = 4 * S₂ ^ 2 := heq₁.symm
            _ = 6 * 54 := by rw [hS₂9]; norm_num
        omega
      have hW₁_le : W₁ ≤ 2 := by omega
      have hV₁_le : V₁ ≤ 2 := by omega
      have hU₁_le : U₁ ≤ 4 := by omega
      have hVW₁ : V₁ * W₁ ≤ 4 := by nlinarith
      nlinarith
    · have hU₂5 : 5 ≤ U₂ := by omega
      rcases le_or_gt S₁ (U₂ + 2) with hle | hgt
      · nlinarith
      · have hS₁_ge : U₂ + 3 ≤ S₁ := by omega
        nlinarith
  · have hV₂2 : V₂ = 2 := by omega
    subst hV₂2
    have hquad : S₁ ^ 2 = (U₂ + 4) * U₂ := by
      have h1 : 4 * S₁ ^ 2 = 4 * ((U₂ + 4) * U₂) := by
        calc
          4 * S₁ ^ 2 = S₂ * U₂ * 2 * 2 := heq₂
          _ = 4 * ((U₂ + 4) * U₂) := by rw [hS₂_def]; ring
      omega
    rcases le_or_gt (U₂ + 2) S₁ with hle | hgt
    · nlinarith
    · have hS₁_le : S₁ ≤ U₂ + 1 := by omega
      have hU₂_ge : 2 ≤ U₂ := hVU₂
      nlinarith

private lemma four_le_sum_of_five_le_mul {S₁ U₁ V₁ W₁ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hq₁_ge : 5 ≤ V₁ * W₁) : 4 ≤ S₁ := by
  by_contra hlt
  have hU₁1 : U₁ = 1 := by omega
  have hV₁1 : V₁ = 1 := by omega
  have hW₁1 : W₁ = 1 := by omega
  rw [hV₁1, hW₁1] at hq₁_ge
  omega

private lemma ordered_heronian_uvw_q2_eq_2_bound {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hV₂ : V₂ = 2) (hW₂ : W₂ = 1)
    (hq₁_ge : 5 ≤ V₁ * W₁)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : S₁ ≤ 269 := by
  subst hV₂ hW₂
  have hS₁_ge4 : 4 ≤ S₁ := four_le_sum_of_five_le_mul hS₁_def hW₁ hWV₁ hVU₁ hq₁_ge
  have hS₂_ge5 : 5 ≤ S₂ := by
    by_contra hlt
    have hS₂4 : S₂ ≤ 4 := by omega
    have h2S₁ : 2 * S₁ ^ 2 = S₂ * U₂ := by
      calc
        2 * S₁ ^ 2 = (4 * S₁ ^ 2) / 2 := by omega
        _ = (S₂ * U₂ * 2 * 1) / 2 := by rw [heq₂]
        _ = S₂ * U₂ := by omega
    have hmul : S₂ * U₂ ≤ 4 * U₂ := Nat.mul_le_mul_right U₂ hS₂4
    have hU₂_le : U₂ ≤ 1 := by omega
    have h4 : S₂ * U₂ ≤ 4 * 1 := Nat.mul_le_mul hS₂4 hU₂_le
    have h32 : 32 ≤ 2 * S₁ ^ 2 := by
      have h16 : 16 ≤ S₁ ^ 2 := by simpa [sq] using Nat.mul_le_mul hS₁_ge4 hS₁_ge4
      omega
    omega
  have hquad : 2 * S₁ ^ 2 = S₂ * (S₂ - 3) := by
    have hU₂ : U₂ = S₂ - 3 := by omega
    rw [hU₂] at heq₂
    omega
  have hS₂_lt : S₂ < 2 * S₁ := by
    by_contra hge
    have h1 : 2 * S₁ ≤ S₂ := by omega
    have h2 : 3 ≤ S₂ := by omega
    have h3 : (2 * S₁) * (2 * S₁ - 3) ≤ S₂ * (S₂ - 3) := Nat.mul_le_mul h1 (by omega)
    have h4 : 2 * S₁ ^ 2 < (2 * S₁) * (2 * S₁ - 3) := two_mul_sub_three_gt hS₁_ge4
    omega
  by_contra hS₁_gt
  have hS₁_ge270 : 270 ≤ S₁ := by omega
  set q₁ := V₁ * W₁
  have hS₂_sq : S₂ ^ 2 = 2 * S₁ ^ 2 + 3 * S₂ := by
    zify [(by omega : 3 ≤ S₂)] at hquad ⊢
    linear_combination -hquad
  have hprod_eq : S₁ * U₁ * q₁ = 8 * S₁ ^ 2 + 12 * S₂ := by
    calc
      S₁ * U₁ * q₁ = S₁ * U₁ * V₁ * W₁ := by dsimp [q₁]; ring
      _ = 4 * S₂ ^ 2 := heq₁.symm
      _ = 8 * S₁ ^ 2 + 12 * S₂ := by rw [hS₂_sq]; ring
  have hprod_lt : S₁ * U₁ * q₁ < 9 * S₁ ^ 2 := by
    have h12 : 12 * S₂ < 24 * S₁ := by omega
    have h24S : 24 ≤ S₁ := by omega
    have h24 : 24 * S₁ ≤ S₁ ^ 2 := by simpa [sq] using Nat.mul_le_mul_right S₁ h24S
    omega
  have hUq_lt : U₁ * q₁ < 9 * S₁ := by
    have h1 : S₁ * (U₁ * q₁) < S₁ * (9 * S₁) := by
      calc
        S₁ * (U₁ * q₁) = S₁ * U₁ * q₁ := by ring
        _ < 9 * S₁ ^ 2 := hprod_lt
        _ = S₁ * (9 * S₁) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hq₁_le : q₁ ≤ 26 := by
    have h3U : S₁ ≤ 3 * U₁ := by omega
    have hmul : U₁ * q₁ < U₁ * 27 := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
  have hq₁_ge9 : 9 ≤ q₁ := by
    have hU_lt : U₁ < S₁ := by omega
    have hq_pos : 0 < q₁ := by omega
    have hSU : S₁ * U₁ < S₁ * S₁ := Nat.mul_lt_mul_of_pos_left hU_lt (by omega)
    have hSUq : (S₁ * U₁) * q₁ < (S₁ * S₁) * q₁ := Nat.mul_lt_mul_of_pos_right hSU hq_pos
    have h1 : 8 * S₁ ^ 2 < S₁ ^ 2 * q₁ := by
      calc
        8 * S₁ ^ 2 < 8 * S₁ ^ 2 + 12 * S₂ := by omega
        _ = S₁ * U₁ * q₁ := hprod_eq.symm
        _ = (S₁ * U₁) * q₁ := by ring
        _ < (S₁ * S₁) * q₁ := hSUq
        _ = S₁ ^ 2 * q₁ := by ring
    have h2 : S₁ ^ 2 * 8 < S₁ ^ 2 * q₁ := by
      rw [mul_comm 8] at h1
      exact h1
    exact Nat.lt_of_mul_lt_mul_left h2
  have hVW_le : V₁ + W₁ ≤ 27 := by
    have h1 := add_le_mul_add_one (le_trans hW₁ hWV₁) hW₁
    omega
  have hU₁_ge : S₁ - 27 ≤ U₁ := by omega
  rcases eq_or_ne q₁ 9 with hq9 | hq_ne9
  · have h9U : 9 * U₁ < 8 * S₁ + 24 := by
      have h1 : S₁ * (9 * U₁) < S₁ * (8 * S₁ + 24) := by
        calc
          S₁ * (9 * U₁) = S₁ * U₁ * q₁ := by rw [hq9]; ring
          _ = 8 * S₁ ^ 2 + 12 * S₂ := hprod_eq
          _ < 8 * S₁ ^ 2 + 24 * S₁ := by omega
          _ = S₁ * (8 * S₁ + 24) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    omega
  · have hq10 : 10 ≤ q₁ := by omega
    have h10U : 10 * (S₁ - 27) ≤ U₁ * q₁ := by
      calc
        10 * (S₁ - 27) ≤ 10 * U₁ := by omega
        _ ≤ q₁ * U₁ := Nat.mul_le_mul_right U₁ hq10
        _ = U₁ * q₁ := by ring
    omega

private lemma ordered_heronian_uvw_q2_eq_2 {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hq₁_ge : 5 ≤ V₁ * W₁) (hq₂ : V₂ * W₂ = 2)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) :
    U₁ = 9 ∧ V₁ = 6 ∧ W₁ = 3 ∧ U₂ = 24 ∧ V₂ = 2 ∧ W₂ = 1 := by
  have hW₂1 : W₂ = 1 := by
    by_contra hgt
    have hW₂2 : 2 ≤ W₂ := by omega
    nlinarith
  have hV₂2 : V₂ = 2 := by nlinarith
  subst hW₂1 hV₂2
  have hS₁_le : S₁ ≤ 269 :=
    ordered_heronian_uvw_q2_eq_2_bound hS₁_def hS₂_def hW₁ hWV₁ hVU₁ rfl rfl hq₁_ge heq₁ heq₂
  have hquad : 2 * S₁ ^ 2 = S₂ * (S₂ - 3) := by
    have hU₂ : U₂ = S₂ - 3 := by omega
    rw [hU₂] at heq₂
    omega
  have hmod3 : S₁ % 3 = 0 ∧ S₂ % 3 = 0 := mod3_eq_zero_of_two_mul_sq (by omega) hquad
  obtain ⟨k, hk⟩ : 3 ∣ S₁ := Nat.dvd_of_mod_eq_zero hmod3.1
  obtain ⟨m, hm⟩ : 3 ∣ S₂ := Nat.dvd_of_mod_eq_zero hmod3.2
  have hk_ge : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hS₁3 : S₁ ≤ 3 := by omega
    have hU₁1 : U₁ = 1 := by omega
    have hV₁1 : V₁ = 1 := by omega
    have hW₁1 : W₁ = 1 := by omega
    rw [hV₁1, hW₁1] at hq₁_ge
    omega
  have hk_le : k ≤ 89 := by omega
  have hm_ge : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have hS₂3 : S₂ ≤ 3 := by omega
    omega
  have hkm : m * (m - 1) = 2 * k ^ 2 := by
    have h1 : 9 * (m * (m - 1)) = 9 * (2 * k ^ 2) := by
      have hm1 : 1 ≤ m := by omega
      have h3m : 3 ≤ 3 * m := by omega
      rw [hk, hm] at hquad
      zify [h3m, hm1] at hquad ⊢
      linear_combination -hquad
    exact Nat.mul_left_cancel (by decide : 0 < 9) h1
  have hS_pair : S₁ = 18 ∧ S₂ = 27 := by
    rcases solve_mul_sub_one_eq_two_sq hk_ge hk_le hm_ge hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega⟩
    · have hS₁105 : S₁ = 105 := by omega
      have hS₂150 : S₂ = 150 := by omega
      rw [hS₁105, hS₂150] at heq₁
      exact False.elim (not_four_mul_sq_of_not_dvd heq₁ (by norm_num))
  rcases hS_pair with ⟨hS₁18, hS₂27⟩
  have hU₂24 : U₂ = 24 := by omega
  have hprod₁ : U₁ * V₁ * W₁ = 162 := by
    have h1 : 18 * (U₁ * V₁ * W₁) = 18 * 162 := by
      calc
        18 * (U₁ * V₁ * W₁) = S₁ * U₁ * V₁ * W₁ := by rw [hS₁18]; ring
        _ = 4 * S₂ ^ 2 := heq₁.symm
        _ = 18 * 162 := by rw [hS₂27]; norm_num
    exact Nat.mul_left_cancel (by decide : 0 < 18) h1
  have hW₁_le : W₁ ≤ 5 := by
    by_contra hgt
    have hW₁6 : 6 ≤ W₁ := by omega
    have hV₁6 : 6 ≤ V₁ := by omega
    have hVW : 36 ≤ V₁ * W₁ := Nat.mul_le_mul hV₁6 hW₁6
    have hUVW : 6 * 36 ≤ U₁ * (V₁ * W₁) := Nat.mul_le_mul (by omega) hVW
    rw [← mul_assoc] at hUVW
    omega
  rcases (by omega : W₁ = 1 ∨ W₁ = 2 ∨ W₁ = 3 ∨ W₁ = 4 ∨ W₁ = 5) with
    rfl | rfl | rfl | rfl | rfl
  · have hUV : U₁ * V₁ = 162 := by simpa using hprod₁
    zify at hS₁_def hS₁18 hUV
    nlinarith [sq_nonneg ((U₁ : ℤ) - V₁)]
  · have hUV : U₁ * V₁ = 81 := by omega
    zify at hS₁_def hS₁18 hUV
    nlinarith [sq_nonneg ((U₁ : ℤ) - V₁)]
  · have hUV : U₁ * V₁ = 54 := by omega
    rcases (by omega : V₁ = 3 ∨ V₁ = 4 ∨ V₁ = 5 ∨ V₁ = 6 ∨ V₁ = 7) with
      rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega, rfl, rfl, hU₂24, rfl, rfl⟩
    · omega
  · omega
  · omega

private lemma ordered_heronian_uvw_q2_eq_3_bound {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hV₂ : V₂ = 3) (hW₂ : W₂ = 1)
    (hq₁_ge : 5 ≤ V₁ * W₁)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : S₁ ≤ 209 := by
  subst hV₂ hW₂
  have hS₁_ge4 : 4 ≤ S₁ := four_le_sum_of_five_le_mul hS₁_def hW₁ hWV₁ hVU₁ hq₁_ge
  have hS₂_ge7 : 7 ≤ S₂ := by
    by_contra hlt
    have hS₂6 : S₂ ≤ 6 := by omega
    have h4S₁ : 4 * S₁ ^ 2 = 3 * (S₂ * U₂) := by
      calc
        4 * S₁ ^ 2 = S₂ * U₂ * 3 * 1 := heq₂
        _ = 3 * (S₂ * U₂) := by ring
    have hmul : S₂ * U₂ ≤ 6 * U₂ := Nat.mul_le_mul_right U₂ hS₂6
    have hU₂_le : U₂ ≤ 2 := by omega
    have h12 : S₂ * U₂ ≤ 6 * 2 := Nat.mul_le_mul hS₂6 hU₂_le
    have h64 : 64 ≤ 4 * S₁ ^ 2 := by
      have h16 : 16 ≤ S₁ ^ 2 := by simpa [sq] using Nat.mul_le_mul hS₁_ge4 hS₁_ge4
      omega
    omega
  have hquad : 4 * S₁ ^ 2 = 3 * S₂ * (S₂ - 4) := by
    have hU₂ : U₂ = S₂ - 4 := by omega
    rw [hU₂] at heq₂
    rw [heq₂]
    ring
  have hS₂_lt : S₂ < 2 * S₁ := by
    by_contra hge
    have h1 : 2 * S₁ ≤ S₂ := by omega
    have h2 : 4 ≤ S₂ := by omega
    have h3 : 3 * (2 * S₁) * (2 * S₁ - 4) ≤ 3 * S₂ * (S₂ - 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) (by omega)
    have h4 : 4 * S₁ ^ 2 < 3 * (2 * S₁) * (2 * S₁ - 4) := three_mul_two_mul_sub_four_gt hS₁_ge4
    omega
  by_contra hS₁_gt
  have hS₁_ge210 : 210 ≤ S₁ := by omega
  set q₁ := V₁ * W₁
  have hS₂_sq : 3 * S₂ ^ 2 = 4 * S₁ ^ 2 + 12 * S₂ := by
    zify [(by omega : 4 ≤ S₂)] at hquad ⊢
    linear_combination -hquad
  have hprod_eq : 3 * (S₁ * U₁ * q₁) = 16 * S₁ ^ 2 + 48 * S₂ := by
    calc
      3 * (S₁ * U₁ * q₁) = 3 * (S₁ * U₁ * V₁ * W₁) := by dsimp [q₁]; ring
      _ = 3 * (4 * S₂ ^ 2) := by rw [heq₁]
      _ = 4 * (3 * S₂ ^ 2) := by ring
      _ = 16 * S₁ ^ 2 + 48 * S₂ := by rw [hS₂_sq]; ring
  have hprod_lt : 3 * (S₁ * U₁ * q₁) < 18 * S₁ ^ 2 := by
    have h48 : 48 * S₂ < 96 * S₁ := by omega
    have h48S : 48 ≤ S₁ := by omega
    have h96 : 96 * S₁ ≤ 2 * S₁ ^ 2 := by
      have h1 : 48 * S₁ ≤ S₁ ^ 2 := by simpa [sq] using Nat.mul_le_mul_right S₁ h48S
      omega
    omega
  have hUq_lt : U₁ * q₁ < 6 * S₁ := by
    have h1 : 3 * S₁ * (U₁ * q₁) < 3 * S₁ * (6 * S₁) := by
      calc
        3 * S₁ * (U₁ * q₁) = 3 * (S₁ * U₁ * q₁) := by ring
        _ < 18 * S₁ ^ 2 := hprod_lt
        _ = 3 * S₁ * (6 * S₁) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hq₁_le : q₁ ≤ 17 := by
    have h3U : S₁ ≤ 3 * U₁ := by omega
    have hmul : U₁ * q₁ < U₁ * 18 := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
  have hq₁_ge6 : 6 ≤ q₁ := by
    have hU_lt : U₁ < S₁ := by omega
    have hq_pos : 0 < q₁ := by omega
    have hSU : S₁ * U₁ < S₁ * S₁ := Nat.mul_lt_mul_of_pos_left hU_lt (by omega)
    have h3SUq : 3 * ((S₁ * U₁) * q₁) < 3 * ((S₁ * S₁) * q₁) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hSU hq_pos) (by decide)
    have h1 : 16 * S₁ ^ 2 < 3 * S₁ ^ 2 * q₁ := by
      calc
        16 * S₁ ^ 2 < 16 * S₁ ^ 2 + 48 * S₂ := by omega
        _ = 3 * (S₁ * U₁ * q₁) := hprod_eq.symm
        _ = 3 * ((S₁ * U₁) * q₁) := by ring
        _ < 3 * ((S₁ * S₁) * q₁) := h3SUq
        _ = 3 * S₁ ^ 2 * q₁ := by ring
    have h2 : S₁ ^ 2 * 16 < S₁ ^ 2 * (3 * q₁) := by
      calc
        S₁ ^ 2 * 16 = 16 * S₁ ^ 2 := by ring
        _ < 3 * S₁ ^ 2 * q₁ := h1
        _ = S₁ ^ 2 * (3 * q₁) := by ring
    have h3 : 16 < 3 * q₁ := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hVW_le : V₁ + W₁ ≤ 18 := by
    have h1 := add_le_mul_add_one (le_trans hW₁ hWV₁) hW₁
    omega
  have hU₁_ge : S₁ - 18 ≤ U₁ := by omega
  have h18_lt : S₁ * (18 * (S₁ - 18)) < S₁ * (16 * S₁ + 96) := by
    have h1 : 18 * S₁ * (S₁ - 18) ≤ 3 * (S₁ * U₁ * q₁) := by
      have h6q : 6 * (S₁ - 18) ≤ q₁ * U₁ := Nat.mul_le_mul hq₁_ge6 hU₁_ge
      calc
        18 * S₁ * (S₁ - 18) = 3 * S₁ * (6 * (S₁ - 18)) := by ring
        _ ≤ 3 * S₁ * (q₁ * U₁) := Nat.mul_le_mul_left (3 * S₁) h6q
        _ = 3 * (S₁ * U₁ * q₁) := by ring
    calc
      S₁ * (18 * (S₁ - 18)) = 18 * S₁ * (S₁ - 18) := by ring
      _ ≤ 3 * (S₁ * U₁ * q₁) := h1
      _ = 16 * S₁ ^ 2 + 48 * S₂ := hprod_eq
      _ < 16 * S₁ ^ 2 + 96 * S₁ := by omega
      _ = S₁ * (16 * S₁ + 96) := by ring
  have hlin : 18 * (S₁ - 18) < 16 * S₁ + 96 := Nat.lt_of_mul_lt_mul_left h18_lt
  omega

private lemma ordered_heronian_uvw_q2_eq_3 {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hq₁_ge : 5 ≤ V₁ * W₁) (hq₂ : V₂ * W₂ = 3)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : False := by
  have hW₂1 : W₂ = 1 := by
    by_contra hgt
    have hW₂2 : 2 ≤ W₂ := by omega
    nlinarith
  have hV₂3 : V₂ = 3 := by nlinarith
  subst hW₂1 hV₂3
  have hS₁_le : S₁ ≤ 209 :=
    ordered_heronian_uvw_q2_eq_3_bound hS₁_def hS₂_def hW₁ hWV₁ hVU₁ rfl rfl hq₁_ge heq₁ heq₂
  have hS₁_ge4 : 4 ≤ S₁ := four_le_sum_of_five_le_mul hS₁_def hW₁ hWV₁ hVU₁ hq₁_ge
  have hS₂_ge7 : 7 ≤ S₂ := by omega
  have hquad : 4 * S₁ ^ 2 = 3 * S₂ * (S₂ - 4) := by
    have hU₂ : U₂ = S₂ - 4 := by omega
    rw [hU₂] at heq₂
    rw [heq₂]
    ring
  have h3S₁ : 3 ∣ S₁ := by
    have h3dvd : 3 ∣ 4 * S₁ ^ 2 := ⟨S₂ * (S₂ - 4), by rw [hquad]; ring⟩
    have h3S₁sq : 3 ∣ S₁ ^ 2 := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (by decide)
    exact Nat.prime_three.dvd_of_dvd_pow h3S₁sq
  obtain ⟨k, rfl⟩ := h3S₁
  have hk_ge : 2 ≤ k := by omega
  have hk_le : k ≤ 69 := by omega
  have h12k : 12 * k ^ 2 = S₂ * (S₂ - 4) := by
    have h1 : 3 * (12 * k ^ 2) = 3 * (S₂ * (S₂ - 4)) := by
      calc
        3 * (12 * k ^ 2) = 4 * (3 * k) ^ 2 := by ring
        _ = 3 * S₂ * (S₂ - 4) := hquad
        _ = 3 * (S₂ * (S₂ - 4)) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 3) h1
  have h2S₂ : 2 ∣ S₂ := by
    by_contra hodd
    have hmod1 : S₂ % 2 = 1 := by omega
    have hsub_mod : (S₂ - 4) % 2 = 1 := by omega
    have hmul_mod : (S₂ * (S₂ - 4)) % 2 = 1 := by
      rw [Nat.mul_mod, hmod1, hsub_mod]
    omega
  obtain ⟨m, rfl⟩ := h2S₂
  have hm_ge : 4 ≤ m := by omega
  have hmk : m * (m - 2) = 3 * k ^ 2 := by
    have h1 : 4 * (m * (m - 2)) = 4 * (3 * k ^ 2) := by
      have hm2 : 2 ≤ m := by omega
      have h2m4 : 4 ≤ 2 * m := by omega
      zify [hm2, h2m4] at h12k ⊢
      linear_combination -h12k
    exact Nat.mul_left_cancel (by decide : 0 < 4) h1
  rcases solve_mul_sub_two_eq_three_sq hk_ge hk_le hm_ge hmk with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show 3 * 4 = 12 by norm_num, show 2 * 8 = 16 by norm_num] at heq₁
    exact not_four_mul_sq_of_not_dvd heq₁ (by norm_num)
  · rw [show 3 * 15 = 45 by norm_num, show 2 * 27 = 54 by norm_num] at heq₁
    exact not_four_mul_sq_of_not_dvd heq₁ (by norm_num)
  · rw [show 3 * 56 = 168 by norm_num, show 2 * 98 = 196 by norm_num] at heq₁
    exact not_four_mul_sq_of_not_dvd heq₁ (by norm_num)

private lemma ordered_heronian_uvw_q2_ge_5 {U₁ V₁ W₁ U₂ V₂ W₂ S₁ S₂ : ℕ}
    (hS₁_def : S₁ = U₁ + V₁ + W₁) (hS₂_def : S₂ = U₂ + V₂ + W₂)
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hS₁_lt : S₁ < S₂)
    (hq₂_ge : 5 ≤ V₂ * W₂) (hq₂_le : V₂ * W₂ ≤ 12)
    (heq₁ : 4 * S₂ ^ 2 = S₁ * U₁ * V₁ * W₁)
    (heq₂ : 4 * S₁ ^ 2 = S₂ * U₂ * V₂ * W₂) : False := by
  have hS₂_pos : 0 < S₂ := by omega
  have hW₂_le : W₂ ≤ 3 := by
    by_contra hgt
    have hW₂4 : 4 ≤ W₂ := by omega
    have h16 : 4 * 4 ≤ V₂ * W₂ := Nat.mul_le_mul (by omega) hW₂4
    omega
  have hS₂_bound : (V₂ * W₂ - 4) * S₂ ≤ V₂ * W₂ * (V₂ + W₂) := by
    have hSsq : S₁ ^ 2 ≤ S₂ ^ 2 := Nat.pow_le_pow_left hS₁_lt.le 2
    have h1 : V₂ * W₂ * S₂ * (S₂ - V₂ - W₂) ≤ 4 * S₂ ^ 2 := by
      calc
        V₂ * W₂ * S₂ * (S₂ - V₂ - W₂) = S₂ * U₂ * V₂ * W₂ := by
          have hU₂ : U₂ = S₂ - V₂ - W₂ := by omega
          rw [hU₂]
          ring
        _ = 4 * S₁ ^ 2 := heq₂.symm
        _ ≤ 4 * S₂ ^ 2 := by omega
    have h2 : S₂ * (V₂ * W₂ * (S₂ - V₂ - W₂)) ≤ S₂ * (4 * S₂) := by
      calc
        S₂ * (V₂ * W₂ * (S₂ - V₂ - W₂)) = V₂ * W₂ * S₂ * (S₂ - V₂ - W₂) := by ring
        _ ≤ 4 * S₂ ^ 2 := h1
        _ = S₂ * (4 * S₂) := by ring
    have h3 : V₂ * W₂ * (S₂ - V₂ - W₂) ≤ 4 * S₂ := Nat.le_of_mul_le_mul_left h2 hS₂_pos
    rw [Nat.sub_sub] at h3
    have hq₂_ge4 : 4 ≤ V₂ * W₂ := by omega
    have hsub : V₂ + W₂ ≤ S₂ := by omega
    zify [hq₂_ge4, hsub] at h3 ⊢
    linear_combination h3
  rcases (by omega : W₂ = 1 ∨ W₂ = 2 ∨ W₂ = 3) with rfl | rfl | rfl
  · simp only [mul_one] at hq₂_ge hq₂_le hS₂_bound
    have hV₂_le8 : V₂ ≤ 8 := by
      by_contra hgt
      have hV₂9 : 9 ≤ V₂ := by omega
      have hS₂_ge : 2 * V₂ + 1 ≤ S₂ := by omega
      have h1 : (V₂ - 4) * (2 * V₂ + 1) ≤ (V₂ - 4) * S₂ :=
        Nat.mul_le_mul_left (V₂ - 4) hS₂_ge
      have h2 := v_sub_four_mul_gt hV₂9
      omega
    rcases (by omega : V₂ = 5 ∨ V₂ = 6 ∨ V₂ = 7 ∨ V₂ = 8) with rfl | rfl | rfl | rfl
    · norm_num at hS₂_bound
      have hS₂_ge : 11 ≤ S₂ := by omega
      have hquad : 4 * S₁ ^ 2 = 5 * S₂ * (S₂ - 6) := by
        have hU₂ : U₂ = S₂ - 6 := by omega
        rw [hU₂] at heq₂
        rw [heq₂]
        ring
      have h5S₁ : 5 ∣ S₁ := by
        have h5dvd : 5 ∣ 4 * S₁ ^ 2 := ⟨S₂ * (S₂ - 6), by rw [hquad]; ring⟩
        have h5S₁sq : 5 ∣ S₁ ^ 2 :=
          ((by decide : Nat.Prime 5).dvd_mul.mp h5dvd).resolve_left (by decide)
        exact (by decide : Nat.Prime 5).dvd_of_dvd_pow h5S₁sq
      obtain ⟨t, rfl⟩ := h5S₁
      have hts : S₂ * (S₂ - 6) = 20 * t ^ 2 :=
        Nat.mul_left_cancel (by decide : 0 < 5) (by nlinarith [hquad])
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
        rfl | rfl | rfl | rfl | rfl
      · have h55 : 11 * 5 ≤ S₂ * (S₂ - 6) := Nat.mul_le_mul hS₂_ge (by omega)
        omega
      · exact absurd hts (not_mul_sub_of_between 12 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 16 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 21 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 25 (by omega) (by norm_num) (by norm_num))
    · norm_num at hS₂_bound
      have hS₂_ge : 13 ≤ S₂ := by omega
      have hquad : 2 * S₁ ^ 2 = 3 * S₂ * (S₂ - 7) := by
        have hU₂ : U₂ = S₂ - 7 := by omega
        rw [hU₂] at heq₂
        exact Nat.mul_left_cancel (by decide : 0 < 2) (by nlinarith [heq₂])
      have h3S₁ : 3 ∣ S₁ := by
        have h3dvd : 3 ∣ 2 * S₁ ^ 2 := ⟨S₂ * (S₂ - 7), by rw [hquad]; ring⟩
        have h3S₁sq : 3 ∣ S₁ ^ 2 := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (by decide)
        exact Nat.prime_three.dvd_of_dvd_pow h3S₁sq
      obtain ⟨t, rfl⟩ := h3S₁
      have hts : S₂ * (S₂ - 7) = 6 * t ^ 2 :=
        Nat.mul_left_cancel (by decide : 0 < 3) (by nlinarith [hquad])
      rcases (by omega : t ≤ 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with
        ht3 | rfl | rfl | rfl
      · have h78 : 13 * 6 ≤ S₂ * (S₂ - 7) := Nat.mul_le_mul hS₂_ge (by omega)
        nlinarith
      · exact absurd hts (not_mul_sub_of_between 13 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 16 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 18 (by omega) (by norm_num) (by norm_num))
    · norm_num at hS₂_bound
      have hS₂_ge : 15 ≤ S₂ := by omega
      have hquad : 4 * S₁ ^ 2 = 7 * S₂ * (S₂ - 8) := by
        have hU₂ : U₂ = S₂ - 8 := by omega
        rw [hU₂] at heq₂
        rw [heq₂]
        ring
      have h7S₁ : 7 ∣ S₁ := by
        have h7dvd : 7 ∣ 4 * S₁ ^ 2 := ⟨S₂ * (S₂ - 8), by rw [hquad]; ring⟩
        have h7S₁sq : 7 ∣ S₁ ^ 2 :=
          ((by decide : Nat.Prime 7).dvd_mul.mp h7dvd).resolve_left (by decide)
        exact (by decide : Nat.Prime 7).dvd_of_dvd_pow h7S₁sq
      obtain ⟨t, rfl⟩ := h7S₁
      have hts : S₂ * (S₂ - 8) = 28 * t ^ 2 :=
        Nat.mul_left_cancel (by decide : 0 < 7) (by nlinarith [hquad])
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · have h105 : 15 * 7 ≤ S₂ * (S₂ - 8) := Nat.mul_le_mul hS₂_ge (by omega)
        omega
      · exact absurd hts (not_mul_sub_of_between 15 (by omega) (by norm_num) (by norm_num))
    · norm_num at hS₂_bound
      rcases (by omega : S₂ = 17 ∨ S₂ = 18) with rfl | rfl
      · have hS₁sq : S₁ ^ 2 = 272 := by
          have hU₂ : U₂ = 8 := by omega
          rw [hU₂] at heq₂
          omega
        exact absurd hS₁sq (not_sq_of_between 16 (by norm_num) (by norm_num))
      · have hS₁sq : S₁ ^ 2 = 324 := by
          have hU₂ : U₂ = 9 := by omega
          rw [hU₂] at heq₂
          omega
        have hS₁18 : S₁ = 18 := eq_of_sq_eq_sq (by omega : S₁ ^ 2 = 18 ^ 2)
        omega
  · have hV₂_le4 : V₂ ≤ 4 := by
      by_contra hgt
      rcases (by omega : V₂ = 5 ∨ V₂ = 6) with rfl | rfl <;> omega
    rcases (by omega : V₂ = 3 ∨ V₂ = 4) with rfl | rfl
    · norm_num at hS₂_bound
      have hS₂_ge : 8 ≤ S₂ := by omega
      have hquad : 2 * S₁ ^ 2 = 3 * S₂ * (S₂ - 5) := by
        have hU₂ : U₂ = S₂ - 5 := by omega
        rw [hU₂] at heq₂
        exact Nat.mul_left_cancel (by decide : 0 < 2) (by nlinarith [heq₂])
      have h3S₁ : 3 ∣ S₁ := by
        have h3dvd : 3 ∣ 2 * S₁ ^ 2 := ⟨S₂ * (S₂ - 5), by rw [hquad]; ring⟩
        have h3S₁sq : 3 ∣ S₁ ^ 2 := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (by decide)
        exact Nat.prime_three.dvd_of_dvd_pow h3S₁sq
      obtain ⟨t, rfl⟩ := h3S₁
      have hts : S₂ * (S₂ - 5) = 6 * t ^ 2 :=
        Nat.mul_left_cancel (by decide : 0 < 3) (by nlinarith [hquad])
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl
      · have h24 : 8 * 3 ≤ S₂ * (S₂ - 5) := Nat.mul_le_mul hS₂_ge (by omega)
        omega
      · have hS₂8 : S₂ = 8 := by
          rcases lt_trichotomy S₂ 8 with hlt | rfl | hgt
          · omega
          · rfl
          · have hS₂9 : 9 ≤ S₂ := by omega
            have h36 : 9 * 4 ≤ S₂ * (S₂ - 5) := Nat.mul_le_mul hS₂9 (by omega)
            omega
        subst hS₂8
        rw [show 3 * 2 = 6 by norm_num] at heq₁
        exact not_four_mul_sq_of_not_dvd heq₁ (by norm_num)
      · exact absurd hts (not_mul_sub_of_between 10 (by omega) (by norm_num) (by norm_num))
      · exact absurd hts (not_mul_sub_of_between 12 (by omega) (by norm_num) (by norm_num))
    · norm_num at hS₂_bound
      rcases (by omega : S₂ = 10 ∨ S₂ = 11 ∨ S₂ = 12) with rfl | rfl | rfl
      · have hS₁sq : S₁ ^ 2 = 80 := by
          have hU₂ : U₂ = 4 := by omega
          rw [hU₂] at heq₂
          omega
        exact absurd hS₁sq (not_sq_of_between 8 (by norm_num) (by norm_num))
      · have hS₁sq : S₁ ^ 2 = 110 := by
          have hU₂ : U₂ = 5 := by omega
          rw [hU₂] at heq₂
          omega
        exact absurd hS₁sq (not_sq_of_between 10 (by norm_num) (by norm_num))
      · have hS₁sq : S₁ ^ 2 = 144 := by
          have hU₂ : U₂ = 6 := by omega
          rw [hU₂] at heq₂
          omega
        have hS₁12 : S₁ = 12 := eq_of_sq_eq_sq (by omega : S₁ ^ 2 = 12 ^ 2)
        omega
  · have hV₂3 : V₂ = 3 := by
      by_contra hne
      have hV₂4 : 4 ≤ V₂ := by omega
      have hS₂_ge : 2 * V₂ + 3 ≤ S₂ := by omega
      have h1 : (V₂ * 3 - 4) * (2 * V₂ + 3) ≤ (V₂ * 3 - 4) * S₂ :=
        Nat.mul_le_mul_left (V₂ * 3 - 4) hS₂_ge
      have h4 : 4 ≤ V₂ * 3 := by omega
      zify [h4] at h1 hS₂_bound
      nlinarith
    subst hV₂3
    norm_num at hS₂_bound
    rcases (by omega : S₂ = 9 ∨ S₂ = 10) with rfl | rfl
    · have hU₂3 : U₂ = 3 := by omega
      rw [hU₂3] at heq₂
      omega
    · have hS₁sq : S₁ ^ 2 = 90 := by
        have hU₂4 : U₂ = 4 := by omega
        rw [hU₂4] at heq₂
        omega
      exact absurd hS₁sq (not_sq_of_between 9 (by norm_num) (by norm_num))

private lemma ordered_heronian_uvw {U₁ V₁ W₁ U₂ V₂ W₂ : ℕ}
    (hW₁ : 1 ≤ W₁) (hWV₁ : W₁ ≤ V₁) (hVU₁ : V₁ ≤ U₁)
    (hW₂ : 1 ≤ W₂) (hWV₂ : W₂ ≤ V₂) (hVU₂ : V₂ ≤ U₂)
    (hS₁₂ : U₁ + V₁ + W₁ ≤ U₂ + V₂ + W₂)
    (heq₁ : 4 * (U₂ + V₂ + W₂) ^ 2 = (U₁ + V₁ + W₁) * U₁ * V₁ * W₁)
    (heq₂ : 4 * (U₁ + V₁ + W₁) ^ 2 = (U₂ + V₂ + W₂) * U₂ * V₂ * W₂)
    (hne : ¬ (U₁ = U₂ ∧ V₁ = V₂ ∧ W₁ = W₂)) :
    U₁ = 9 ∧ V₁ = 6 ∧ W₁ = 3 ∧ U₂ = 24 ∧ V₂ = 2 ∧ W₂ = 1 := by
  set S₁ := U₁ + V₁ + W₁
  set S₂ := U₂ + V₂ + W₂
  have hS₁_pos : 0 < S₁ := by omega
  have hS₂_pos : 0 < S₂ := by omega
  have hS₁_lt : S₁ < S₂ := by
    by_contra hge
    have hS_eq : S₁ = S₂ := by omega
    have hprod₁ : U₁ * V₁ * W₁ = 4 * S₁ := by
      have h1 : S₁ * (U₁ * V₁ * W₁) = S₁ * (4 * S₁) := by
        calc
          S₁ * (U₁ * V₁ * W₁) = S₁ * U₁ * V₁ * W₁ := by ring
          _ = 4 * S₂ ^ 2 := heq₁.symm
          _ = S₁ * (4 * S₁) := by rw [hS_eq]; ring
      exact Nat.mul_left_cancel hS₁_pos h1
    have hprod₂ : U₂ * V₂ * W₂ = 4 * S₁ := by
      have h1 : S₂ * (U₂ * V₂ * W₂) = S₂ * (4 * S₁) := by
        calc
          S₂ * (U₂ * V₂ * W₂) = S₂ * U₂ * V₂ * W₂ := by ring
          _ = 4 * S₁ ^ 2 := heq₂.symm
          _ = S₂ * (4 * S₁) := by rw [hS_eq]; ring
      exact Nat.mul_left_cancel hS₂_pos h1
    exact hne (uvw_eq_of_sum_eq_of_prod_eq_four_mul
      hW₁ hWV₁ hVU₁ rfl hprod₁ hW₂ hWV₂ hVU₂ hS_eq.symm hprod₂)
  have hq₁_ge : 5 ≤ V₁ * W₁ := by
    by_contra hlt
    have hq₁_le : V₁ * W₁ ≤ 4 := by omega
    have hU₁_lt : U₁ < S₁ := by omega
    have hU₁_pos : 0 < U₁ := by omega
    have h1 : S₁ * U₁ < S₂ * S₂ := Nat.mul_lt_mul_of_lt_of_le' hS₁_lt (by omega) hU₁_pos
    have h2 : 4 * S₂ ^ 2 < 4 * S₂ ^ 2 := by
      calc
        4 * S₂ ^ 2 = (S₁ * U₁) * (V₁ * W₁) := by linear_combination heq₁
        _ ≤ (S₁ * U₁) * 4 := Nat.mul_le_mul_left (S₁ * U₁) hq₁_le
        _ < (S₂ * S₂) * 4 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
        _ = 4 * S₂ ^ 2 := by ring
    omega
  have hq₂_ge : 1 ≤ V₂ * W₂ := Nat.mul_le_mul (le_trans hW₂ hWV₂) hW₂
  have hq₂_le : V₂ * W₂ ≤ 12 := by
    have h3U₂ : S₂ ≤ 3 * U₂ := by omega
    have hS₁sq_pos : 0 < S₁ ^ 2 := sq_pos_of_pos hS₁_pos
    have hSsq_le : S₁ ^ 2 ≤ S₂ ^ 2 := Nat.pow_le_pow_left hS₁_lt.le 2
    have hS_3U : S₂ * S₂ ≤ S₂ * (3 * U₂) := Nat.mul_le_mul_left S₂ h3U₂
    have h1 : S₁ ^ 2 * (V₂ * W₂) ≤ S₁ ^ 2 * 12 := by
      calc
        S₁ ^ 2 * (V₂ * W₂) ≤ S₂ ^ 2 * (V₂ * W₂) := Nat.mul_le_mul_right (V₂ * W₂) hSsq_le
        _ = (S₂ * S₂) * (V₂ * W₂) := by ring
        _ ≤ (S₂ * (3 * U₂)) * (V₂ * W₂) := Nat.mul_le_mul_right (V₂ * W₂) hS_3U
        _ = 3 * (S₂ * U₂ * V₂ * W₂) := by ring
        _ = 3 * (4 * S₁ ^ 2) := by rw [heq₂]
        _ = S₁ ^ 2 * 12 := by ring
    exact Nat.le_of_mul_le_mul_left h1 hS₁sq_pos
  rcases lt_or_ge (V₂ * W₂) 5 with hlt | hge
  · rcases (by omega : V₂ * W₂ = 1 ∨ V₂ * W₂ = 2 ∨ V₂ * W₂ = 3 ∨ V₂ * W₂ = 4) with
      hq₂ | hq₂ | hq₂ | hq₂
    · exact False.elim
        (ordered_heronian_uvw_q2_eq_1 rfl rfl hW₁ hWV₁ hVU₁ hW₂ hWV₂ hq₂ heq₂)
    · exact ordered_heronian_uvw_q2_eq_2 rfl rfl hW₁ hWV₁ hVU₁ hW₂ hWV₂ hVU₂ hq₁_ge hq₂ heq₁ heq₂
    · exact False.elim
        (ordered_heronian_uvw_q2_eq_3 rfl rfl hW₁ hWV₁ hVU₁ hW₂ hWV₂ hVU₂ hq₁_ge hq₂ heq₁ heq₂)
    · exact False.elim
        (ordered_heronian_uvw_q2_eq_4 rfl rfl hW₁ hWV₁ hVU₁ hW₂ hWV₂ hVU₂ hq₂ heq₁ heq₂)
  · exact False.elim
      (ordered_heronian_uvw_q2_ge_5 rfl rfl hW₁ hWV₁ hVU₁ hW₂ hWV₂ hVU₂ hS₁_lt hge hq₂_le heq₁ heq₂)

end OrderedUVWCases

/-! ### Natural-number Praton–Shalqini classification -/

section NatClassification

private lemma heron_nat_to_uvw {a b c A : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c < a + b)
    (hher : 16 * A ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)) :
    ∃ U V W : ℕ,
      1 ≤ W ∧ W ≤ V ∧ V ≤ U ∧
      a = V + W ∧ b = U + W ∧ c = U + V ∧
      a + b + c = 2 * (U + V + W) ∧
      A ^ 2 = (U + V + W) * U * V * W := by
  have heven_sum : 2 ∣ (a + b + c) := by
    by_contra hodd
    have hs : (a + b + c) % 2 = 1 := by omega
    have h1 : (b + c - a) % 2 = 1 := by omega
    have h2 : (a + c - b) % 2 = 1 := by omega
    have h3 : (a + b - c) % 2 = 1 := by omega
    have hprod_mod :
        ((a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod ((a + b + c) * (b + c - a)), Nat.mul_mod (a + b + c),
        hs, h1, h2, h3]
    omega
  obtain ⟨S, hS⟩ := heven_sum
  have heven_U : 2 ∣ (b + c - a) := ⟨S - a, by omega⟩
  have heven_V : 2 ∣ (a + c - b) := ⟨S - b, by omega⟩
  have heven_W : 2 ∣ (a + b - c) := ⟨S - c, by omega⟩
  obtain ⟨U, hU⟩ := heven_U
  obtain ⟨V, hV⟩ := heven_V
  obtain ⟨W, hW⟩ := heven_W
  have hW_pos : 1 ≤ W := by omega
  have hWV : W ≤ V := by omega
  have hVU : V ≤ U := by omega
  have ha : a = V + W := by omega
  have hb : b = U + W := by omega
  have hc_eq : c = U + V := by omega
  have hS_eq : S = U + V + W := by omega
  have hher_uvw : A ^ 2 = (U + V + W) * U * V * W := by
    have h1 : 16 * A ^ 2 = 16 * ((U + V + W) * U * V * W) := by
      calc
        16 * A ^ 2 = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := hher
        _ = (2 * S) * (2 * U) * (2 * V) * (2 * W) := by rw [hS, hU, hV, hW]
        _ = 16 * ((U + V + W) * U * V * W) := by rw [hS_eq]; ring
    omega
  exact ⟨U, V, W, hW_pos, hWV, hVU, ha, hb, hc_eq, by omega, hher_uvw⟩

/-- Natural-number Praton–Shalqini classification: if two non-congruent Heronian triangles have
sorted integer side lengths `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` and integer areas `A₁` and `A₂`
equal to each other's perimeters, then `{ (a₁, b₁, c₁), (a₂, b₂, c₂) }` equals
`{ (9, 12, 15), (3, 25, 26) }`. -/
theorem nat_amicable_heronian_sides_unique
    {a₁ b₁ c₁ A₁ a₂ b₂ c₂ A₂ : ℕ}
    (hab₁ : a₁ ≤ b₁) (hbc₁ : b₁ ≤ c₁) (hc₁ : c₁ < a₁ + b₁)
    (hher₁ :
      16 * A₁ ^ 2 = (a₁ + b₁ + c₁) * (b₁ + c₁ - a₁) * (a₁ + c₁ - b₁) * (a₁ + b₁ - c₁))
    (hab₂ : a₂ ≤ b₂) (hbc₂ : b₂ ≤ c₂) (hc₂ : c₂ < a₂ + b₂)
    (hher₂ :
      16 * A₂ ^ 2 = (a₂ + b₂ + c₂) * (b₂ + c₂ - a₂) * (a₂ + c₂ - b₂) * (a₂ + b₂ - c₂))
    (hA₁_eq : A₁ = a₂ + b₂ + c₂) (hA₂_eq : A₂ = a₁ + b₁ + c₁)
    (hne : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)) :
    ((a₁, b₁, c₁) = (9, 12, 15) ∧ (a₂, b₂, c₂) = (3, 25, 26)) ∨
      ((a₁, b₁, c₁) = (3, 25, 26) ∧ (a₂, b₂, c₂) = (9, 12, 15)) := by
  obtain ⟨U₁, V₁, W₁, hW₁, hWV₁, hVU₁, ha₁_eq, hb₁_eq, hc₁_eq, hsum₁, hA₁_sq⟩ :=
    heron_nat_to_uvw hab₁ hbc₁ hc₁ hher₁
  obtain ⟨U₂, V₂, W₂, hW₂, hWV₂, hVU₂, ha₂_eq, hb₂_eq, hc₂_eq, hsum₂, hA₂_sq⟩ :=
    heron_nat_to_uvw hab₂ hbc₂ hc₂ hher₂
  have heq₁ : 4 * (U₂ + V₂ + W₂) ^ 2 = (U₁ + V₁ + W₁) * U₁ * V₁ * W₁ := by
    have hA₁_2S₂ : A₁ = 2 * (U₂ + V₂ + W₂) := hA₁_eq.trans hsum₂
    calc
      4 * (U₂ + V₂ + W₂) ^ 2 = (2 * (U₂ + V₂ + W₂)) ^ 2 := by ring
      _ = A₁ ^ 2 := by rw [hA₁_2S₂]
      _ = (U₁ + V₁ + W₁) * U₁ * V₁ * W₁ := hA₁_sq
  have heq₂ : 4 * (U₁ + V₁ + W₁) ^ 2 = (U₂ + V₂ + W₂) * U₂ * V₂ * W₂ := by
    have hA₂_2S₁ : A₂ = 2 * (U₁ + V₁ + W₁) := hA₂_eq.trans hsum₁
    calc
      4 * (U₁ + V₁ + W₁) ^ 2 = (2 * (U₁ + V₁ + W₁)) ^ 2 := by ring
      _ = A₂ ^ 2 := by rw [hA₂_2S₁]
      _ = (U₂ + V₂ + W₂) * U₂ * V₂ * W₂ := hA₂_sq
  have hne_uvw : ¬ (U₁ = U₂ ∧ V₁ = V₂ ∧ W₁ = W₂) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hne ⟨ha₁_eq.trans ha₂_eq.symm, hb₁_eq.trans hb₂_eq.symm, hc₁_eq.trans hc₂_eq.symm⟩
  rcases le_total (U₁ + V₁ + W₁) (U₂ + V₂ + W₂) with hS₁₂ | hS₂₁
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      ordered_heronian_uvw hW₁ hWV₁ hVU₁ hW₂ hWV₂ hVU₂ hS₁₂ heq₁ heq₂ hne_uvw
    exact Or.inl ⟨by rw [ha₁_eq, hb₁_eq, hc₁_eq], by rw [ha₂_eq, hb₂_eq, hc₂_eq]⟩
  · have hne_uvw' : ¬ (U₂ = U₁ ∧ V₂ = V₁ ∧ W₂ = W₁) :=
      fun ⟨h1, h2, h3⟩ ↦ hne_uvw ⟨h1.symm, h2.symm, h3.symm⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      ordered_heronian_uvw hW₂ hWV₂ hVU₂ hW₁ hWV₁ hVU₁ hS₂₁ heq₂ heq₁ hne_uvw'
    exact Or.inr ⟨by rw [ha₁_eq, hb₁_eq, hc₁_eq], by rw [ha₂_eq, hb₂_eq, hc₂_eq]⟩

end NatClassification

/-! ### Uniqueness of amicable Heronian and lattice triangles -/

section TriangleClassification

private lemma triangle_perimeter_eq_sideMultiset_sum
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.toPolygon.perimeter = (triangleSideMultiset T).sum := by
  rw [Polygon.perimeter_def, Fin.sum_univ_three, triangleSideMultiset_def]
  simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma triangle_volume_eq_of_areCongruentTriangles
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hcong : AreCongruentTriangles T₁ T₂) :
    T₁.volume = T₂.volume ∧ T₁.toPolygon.perimeter = T₂.toPolygon.perimeter := by
  have hmult : triangleSideMultiset T₁ = triangleSideMultiset T₂ :=
    (areCongruentTriangles_iff_side_multiset T₁ T₂).mp hcong
  have hperim : T₁.toPolygon.perimeter = T₂.toPolygon.perimeter := by
    rw [triangle_perimeter_eq_sideMultiset_sum, triangle_perimeter_eq_sideMultiset_sum, hmult]
  have hsemi : T₁.toPolygon.semiperimeter = T₂.toPolygon.semiperimeter := by
    rw [Polygon.semiperimeter_def, Polygon.semiperimeter_def, hperim]
  set s := T₁.toPolygon.semiperimeter
  have hprod_eq : ∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∏ i : Fin 3, (s - T.toPolygon.edgeLength i)) =
        ((triangleSideMultiset T).map (fun x : ℝ ↦ s - x)).prod := by
    intro T
    rw [Fin.prod_univ_three, triangleSideMultiset_def]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv1 : T₁.volume ^ 2 = s * ((triangleSideMultiset T₁).map (fun x : ℝ ↦ s - x)).prod := by
    rw [T₁.volume_sq_eq_heron]
    dsimp [s]
    rw [hprod_eq T₁]
  have hv2 : T₂.volume ^ 2 = s * ((triangleSideMultiset T₂).map (fun x : ℝ ↦ s - x)).prod := by
    rw [T₂.volume_sq_eq_heron, ← hsemi]
    dsimp [s]
    rw [hprod_eq T₂]
  have hvol_nonneg : ∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), 0 ≤ T.volume := by
    intro T
    rw [← polygonArea_triangle_eq_volume, polygonArea_def]
    exact MeasureTheory.measureReal_nonneg
  have hvol : T₁.volume = T₂.volume := by
    refine (sq_eq_sq₀ (hvol_nonneg T₁) (hvol_nonneg T₂)).mp ?_
    rw [hv1, hv2, hmult]
  exact ⟨hvol, hperim⟩

/-- Any pair of amicable Heronian triangles in $\mathbb{R}^2$ is congruent (up to order) to
`(amicableTriangleA, amicableTriangleB)`. -/
theorem amicable_heronian_triangles_unique
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH₁ : IsHeronianTriangle T₁) (hH₂ : IsHeronianTriangle T₂)
    (ham : AreAmicableTriangles T₁ T₂) :
    (AreCongruentTriangles T₁ amicableTriangleA ∧
      AreCongruentTriangles T₂ amicableTriangleB) ∨
    (AreCongruentTriangles T₁ amicableTriangleB ∧
      AreCongruentTriangles T₂ amicableTriangleA) := by
  obtain ⟨a₁, b₁, c₁, A₁, _, _, _, _, hab₁, hbc₁, hc₁, hmult₁, hvol₁, hher₁⟩ :=
    heronian_triangle_heron_nat hH₁
  obtain ⟨a₂, b₂, c₂, A₂, _, _, _, _, hab₂, hbc₂, hc₂, hmult₂, hvol₂, hher₂⟩ :=
    heronian_triangle_heron_nat hH₂
  obtain ⟨hnot_cong, hv₁p₂, hv₂p₁⟩ := (areAmicableTriangles_iff T₁ T₂).mp ham
  have hp₁ : T₁.toPolygon.perimeter = ((a₁ + b₁ + c₁ : ℕ) : ℝ) := by
    rw [triangle_perimeter_eq_sideMultiset_sum, hmult₁]
    simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
    ring
  have hp₂ : T₂.toPolygon.perimeter = ((a₂ + b₂ + c₂ : ℕ) : ℝ) := by
    rw [triangle_perimeter_eq_sideMultiset_sum, hmult₂]
    simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
    ring
  have hA₁_eq : A₁ = a₂ + b₂ + c₂ := by
    exact_mod_cast (hvol₁.symm.trans (hv₁p₂.trans hp₂))
  have hA₂_eq : A₂ = a₁ + b₁ + c₁ := by
    exact_mod_cast (hvol₂.symm.trans (hv₂p₁.trans hp₁))
  have hne : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hnot_cong
      ((areCongruentTriangles_iff_side_multiset T₁ T₂).mpr (hmult₁.trans hmult₂.symm))
  rcases nat_amicable_heronian_sides_unique
      hab₁ hbc₁ hc₁ hher₁ hab₂ hbc₂ hc₂ hher₂ hA₁_eq hA₂_eq hne with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h2
    refine Or.inl ⟨?_, ?_⟩
    · refine (areCongruentTriangles_iff_side_multiset T₁ amicableTriangleA).mpr ?_
      rw [hmult₁, triangleSideMultiset_amicableTriangleA]
      norm_num
    · refine (areCongruentTriangles_iff_side_multiset T₂ amicableTriangleB).mpr ?_
      rw [hmult₂, triangleSideMultiset_amicableTriangleB]
      norm_num
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h2
    refine Or.inr ⟨?_, ?_⟩
    · refine (areCongruentTriangles_iff_side_multiset T₁ amicableTriangleB).mpr ?_
      rw [hmult₁, triangleSideMultiset_amicableTriangleB]
      norm_num
    · refine (areCongruentTriangles_iff_side_multiset T₂ amicableTriangleA).mpr ?_
      rw [hmult₂, triangleSideMultiset_amicableTriangleA]
      norm_num

/-- Any pair of amicable lattice triangles in $\mathbb{R}^2$ is congruent (up to order) to
`(amicableTriangleA, amicableTriangleB)`. -/
theorem amicable_lattice_triangles_unique
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsLatticeTriangle T₁) (hL₂ : IsLatticeTriangle T₂)
    (ham : AreAmicableTriangles T₁ T₂) :
    (AreCongruentTriangles T₁ amicableTriangleA ∧
      AreCongruentTriangles T₂ amicableTriangleB) ∨
    (AreCongruentTriangles T₁ amicableTriangleB ∧
      AreCongruentTriangles T₂ amicableTriangleA) := by
  obtain ⟨hH₁, hH₂⟩ := isHeronianTriangle_of_amicable_lattice_triangles hL₁ hL₂ ham
  exact amicable_heronian_triangles_unique hH₁ hH₂ ham

private lemma areAmicableTriangles_of_congruent_AB
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h₁ : AreCongruentTriangles T₁ amicableTriangleA)
    (h₂ : AreCongruentTriangles T₂ amicableTriangleB) :
    AreAmicableTriangles T₁ T₂ := by
  obtain ⟨hv₁, hp₁⟩ := triangle_volume_eq_of_areCongruentTriangles h₁
  obtain ⟨hv₂, hp₂⟩ := triangle_volume_eq_of_areCongruentTriangles h₂
  obtain ⟨hnot_AB, hvApB, hvBpA⟩ :=
    (areAmicableTriangles_iff amicableTriangleA amicableTriangleB).mp
      areAmicableTriangles_amicableTriangleA_amicableTriangleB
  rw [areAmicableTriangles_iff]
  refine ⟨fun h12 ↦ hnot_AB ((h₁.symm.trans h12).trans h₂), ?_, ?_⟩
  · rw [hv₁, hp₂, hvApB]
  · rw [hv₂, hp₁, hvBpA]

/-- Two lattice triangles in $\mathbb{R}^2$ are amicable if and only if they are congruent (up to
order) to `amicableTriangleA` and `amicableTriangleB`. -/
theorem amicable_lattice_triangles_iff
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsLatticeTriangle T₁) (hL₂ : IsLatticeTriangle T₂) :
    AreAmicableTriangles T₁ T₂ ↔
      (AreCongruentTriangles T₁ amicableTriangleA ∧
        AreCongruentTriangles T₂ amicableTriangleB) ∨
      (AreCongruentTriangles T₁ amicableTriangleB ∧
        AreCongruentTriangles T₂ amicableTriangleA) := by
  constructor
  · exact amicable_lattice_triangles_unique hL₁ hL₂
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact areAmicableTriangles_of_congruent_AB h1 h2
    · exact (areAmicableTriangles_of_congruent_AB h2 h1).symm

/-- Up to rigid motion, there exists a unique pair of amicable lattice triangles in
$\mathbb{R}^2$. -/
theorem exists_unique_pair_amicable_lattice_triangles :
    ∃ T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T₁ ∧ IsLatticeTriangle T₂ ∧ AreAmicableTriangles T₁ T₂ ∧
      ∀ T₁' T₂' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        IsLatticeTriangle T₁' → IsLatticeTriangle T₂' → AreAmicableTriangles T₁' T₂' →
        (AreCongruentTriangles T₁' T₁ ∧ AreCongruentTriangles T₂' T₂) ∨
        (AreCongruentTriangles T₁' T₂ ∧ AreCongruentTriangles T₂' T₁) :=
  ⟨amicableTriangleA, amicableTriangleB,
    isLatticeTriangle_amicableTriangleA,
    isLatticeTriangle_amicableTriangleB,
    areAmicableTriangles_amicableTriangleA_amicableTriangleB,
    fun _ _ hL₁' hL₂' ham' ↦ amicable_lattice_triangles_unique hL₁' hL₂' ham'⟩

end TriangleClassification

end Papers.arxiv_2503_20458
