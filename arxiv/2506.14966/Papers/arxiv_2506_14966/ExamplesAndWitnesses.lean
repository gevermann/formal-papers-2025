module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brooks, Mary Jenkins, Samuel
   Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson,
   "Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions",
   arXiv:2506.14966 (v1), https://arxiv.org/abs/2506.14966. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14966.MainTheorems

/-!
# Worked Zero-Counting Examples and Six-Regime Witnesses

Worked numerical examples from Section 1 of Brooks et al., *Using Real-Variable Techniques to Study
Zeros of Complex-Valued Harmonic Functions* (`arXiv:2506.14966v1`), formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with concrete non-degenerate
parameter witnesses for all six residue-parity branches modulo `4` of Theorems 1 and 2.

## Source correspondence

* Section 1, first example (`m = 5`, `k = 4`): `polyZeroSet_five_four_counts`.
* Section 1, second example (`m = 5`, `k = -4`): `laurentZeroSet_five_neg_four_counts`.
* Section 1 (`\label{theorem1}` and `\label{theorem2}`), non-vacuity witnesses across all six
  regimes: `harmonicPoly_six_regime_witnesses`, `harmonicFamily_six_regime_witnesses`.
-/

public section

namespace Papers.arxiv_2506_14966

/-! ### Worked examples (`m = 5, k = 4` and `m = 5, k = -4`) -/

private noncomputable def rayCos (m : ℕ) (k : ℤ) (j : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))

private lemma sqrt_five_bounds :
    (223 / 100 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (224 / 100 : ℝ) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, by nlinarith⟩

private lemma cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * hsq

private lemma cos_four_pi_div_five :
    Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h4 : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h4, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

private lemma cos_six_pi_div_five :
    Real.cos (6 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h6 : 6 * Real.pi / 5 = Real.pi / 5 + Real.pi := by ring
  rw [h6, Real.cos_add_pi, Real.cos_pi_div_five]
  ring

private lemma cos_eight_pi_div_five :
    Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h8 : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h8, Real.cos_two_pi_sub, cos_two_pi_div_five]

private lemma fifth_pow_two_mul_cos_two_pi_div_five :
    (2 * ((Real.sqrt 5 - 1) / 4)) ^ 5 = (5 * Real.sqrt 5 - 11) / 2 := by
  set s := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination ((s ^ 3 - 5 * s ^ 2 + 15 * s - 35) / 32) * hs2

private lemma rayCos_five_four_values :
    rayCos 5 4 0 = 1 ∧
    rayCos 5 4 1 = -(1 + Real.sqrt 5) / 4 ∧
    rayCos 5 4 2 = (Real.sqrt 5 - 1) / 4 ∧
    rayCos 5 4 3 = (Real.sqrt 5 - 1) / 4 ∧
    rayCos 5 4 4 = -(1 + Real.sqrt 5) / 4 ∧
    rayCos 5 4 5 = 1 ∧
    rayCos 5 4 6 = -(1 + Real.sqrt 5) / 4 ∧
    rayCos 5 4 7 = (Real.sqrt 5 - 1) / 4 ∧
    rayCos 5 4 8 = (Real.sqrt 5 - 1) / 4 ∧
    rayCos 5 4 9 = -(1 + Real.sqrt 5) / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rayCos]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 1 * Real.pi / 5 = 4 * Real.pi / 5 := by ring
    rw [h, cos_four_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 2 * Real.pi / 5 = 8 * Real.pi / 5 := by ring
    rw [h, cos_eight_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 3 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, cos_two_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 4 * Real.pi / 5 = 6 * Real.pi / 5 + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, cos_six_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 5 * Real.pi / 5 = 0 + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 6 * Real.pi / 5 =
        4 * Real.pi / 5 + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi, cos_four_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 7 * Real.pi / 5 =
        8 * Real.pi / 5 + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi, cos_eight_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 8 * Real.pi / 5 =
        2 * Real.pi / 5 + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi, cos_two_pi_div_five]
  · dsimp [rayCos]; push_cast
    have h : (4 : ℝ) * 9 * Real.pi / 5 =
        6 * Real.pi / 5 + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi, cos_six_pi_div_five]

private lemma rayCos_five_neg_four_eq (j : ℕ) :
    rayCos 5 (-4) j = rayCos 5 4 j := by
  dsimp [rayCos]
  have h : ((-4 : ℤ) : ℝ) * (j : ℝ) * Real.pi / (5 : ℝ) =
      -(((4 : ℤ) : ℝ) * (j : ℝ) * Real.pi / (5 : ℝ)) := by push_cast; ring
  rw [h, Real.cos_neg]

private lemma sum_range_ten (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  repeat rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, zero_add]

private lemma ncard_polyZeroSet_five_four_expand {c : ℝ} (hc : 0 < c) :
    (polyZeroSet 5 4 c).ncard =
      5 + (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 3 c ((Real.sqrt 5 - 1) / 4)).ncard +
        (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 5 c 1).ncard +
        (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 7 c ((Real.sqrt 5 - 1) / 4)).ncard := by
  have hk : 0 < 4 := by decide
  have hkm : 4 < 5 := by decide
  have hcos := rayCos_five_four_values
  have hneg : -(1 + Real.sqrt 5) / 4 ≤ 0 := by linarith [sqrt_five_bounds.1]
  rw [(finite_and_ncard_polyZeroSet hk hkm hc).2]
  change ∑ j ∈ Finset.range 10, (rayPosZeroSet 5 ((4 : ℕ) : ℤ) j c).ncard = _
  rw [sum_range_ten]
  have hev : ∀ j, Even j → (rayPosZeroSet 5 ((4 : ℕ) : ℤ) j c).ncard = 1 := fun j hj ↦ by
    rw [rayPosZeroSet_def]
    exact ncard_radialPosZeroSet_natCast_of_even hk hkm hj hc _
  have hj1 : (rayPosZeroSet 5 ((4 : ℕ) : ℤ) 1 c).ncard = 0 := by
    rw [rayPosZeroSet_def]
    change (radialPosZeroSet 5 4 1 c (rayCos 5 4 1)).ncard = 0
    rw [hcos.2.1]
    exact ncard_radialPosZeroSet_natCast_of_odd_of_nonpos (k := 4) hk (by decide) hc hneg
  have hj9 : (rayPosZeroSet 5 ((4 : ℕ) : ℤ) 9 c).ncard = 0 := by
    rw [rayPosZeroSet_def]
    change (radialPosZeroSet 5 4 9 c (rayCos 5 4 9)).ncard = 0
    rw [hcos.2.2.2.2.2.2.2.2.2]
    exact ncard_radialPosZeroSet_natCast_of_odd_of_nonpos (k := 4) hk (by decide) hc hneg
  have hj3 : (rayPosZeroSet 5 ((4 : ℕ) : ℤ) 3 c).ncard =
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 3 c ((Real.sqrt 5 - 1) / 4)).ncard := by
    rw [rayPosZeroSet_def]; change (radialPosZeroSet 5 4 3 c (rayCos 5 4 3)).ncard = _
    rw [hcos.2.2.2.1]; rfl
  have hj5 : (rayPosZeroSet 5 ((4 : ℕ) : ℤ) 5 c).ncard =
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 5 c 1).ncard := by
    rw [rayPosZeroSet_def]; change (radialPosZeroSet 5 4 5 c (rayCos 5 4 5)).ncard = _
    rw [hcos.2.2.2.2.2.1]; rfl
  have hj7 : (rayPosZeroSet 5 ((4 : ℕ) : ℤ) 7 c).ncard =
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 7 c ((Real.sqrt 5 - 1) / 4)).ncard := by
    rw [rayPosZeroSet_def]; change (radialPosZeroSet 5 4 7 c (rayCos 5 4 7)).ncard = _
    rw [hcos.2.2.2.2.2.2.2.1]; rfl
  rw [hev 0 (by decide), hj1, hev 2 (by decide), hj3, hev 4 (by decide), hj5,
    hev 6 (by decide), hj7, hev 8 (by decide), hj9]
  omega

/-- For the harmonic polynomial `p(z) = z ^ 5 + c * (z ^ 4 + conj z ^ 4) - 1` (`m = 5`, `k = 4`),
the number of complex zeros equals `5` at `c = 1 / 10`, `7` at `c = 1`, and `11` at `c = 3`. -/
theorem polyZeroSet_five_four_counts :
    (polyZeroSet 5 4 (1 / 10 : ℝ)).ncard = 5 ∧
    (polyZeroSet 5 4 1).ncard = 7 ∧
    (polyZeroSet 5 4 3).ncard = 11 := by
  have hk : 0 < 4 := by decide
  have hkm : 4 < 5 := by decide
  have hs := sqrt_five_bounds
  let α : ℝ := (Real.sqrt 5 - 1) / 4
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_pow : ∀ c : ℝ, (2 * c * α) ^ 5 = c ^ 5 * ((5 * Real.sqrt 5 - 11) / 2) := fun c ↦ by
    have hsplit : 2 * c * α = c * (2 * α) := by ring
    rw [hsplit, mul_pow, fifth_pow_two_mul_cos_two_pi_div_five]
  refine ⟨?_, ?_, ?_⟩
  · have hc : (0 : ℝ) < 1 / 10 := by norm_num
    have hlt_α : (1 / 10 : ℝ) < posCritParam 5 4 α := by
      rw [lt_posCritParam_iff hk hkm hα_pos hc, hα_pow]
      nlinarith
    have hlt_1 : (1 / 10 : ℝ) < posCritParam 5 4 1 := by
      rw [lt_posCritParam_iff hk hkm zero_lt_one hc]
      norm_num
    rw [ncard_polyZeroSet_five_four_expand hc]
    change 5 + (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 3 (1 / 10) α).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 5 (1 / 10) 1).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 7 (1 / 10) α).ncard = 5
    rw [ncard_radialPosZeroSet_natCast_eq_zero_of_lt (j := 3) hk hkm (by decide) hα_pos hc hlt_α,
      ncard_radialPosZeroSet_natCast_eq_zero_of_lt (j := 5) hk hkm (by decide) zero_lt_one hc hlt_1,
      ncard_radialPosZeroSet_natCast_eq_zero_of_lt (j := 7) hk hkm (by decide) hα_pos hc hlt_α]
  · have hc : (0 : ℝ) < 1 := zero_lt_one
    have hlt_α : (1 : ℝ) < posCritParam 5 4 α := by
      rw [lt_posCritParam_iff hk hkm hα_pos hc, hα_pow]
      nlinarith
    have hgt_1 : posCritParam 5 4 1 < (1 : ℝ) := by
      rw [posCritParam_lt_iff hk hkm zero_lt_one hc]
      norm_num
    rw [ncard_polyZeroSet_five_four_expand hc]
    change 5 + (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 3 1 α).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 5 1 1).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 7 1 α).ncard = 7
    rw [ncard_radialPosZeroSet_natCast_eq_zero_of_lt (j := 3) hk hkm (by decide) hα_pos hc hlt_α,
      ncard_radialPosZeroSet_natCast_eq_two_of_gt (j := 5) hk hkm (by decide) zero_lt_one hgt_1,
      ncard_radialPosZeroSet_natCast_eq_zero_of_lt (j := 7) hk hkm (by decide) hα_pos hc hlt_α]
  · have hc : (0 : ℝ) < 3 := by norm_num
    have hgt_α : posCritParam 5 4 α < (3 : ℝ) := by
      rw [posCritParam_lt_iff hk hkm hα_pos hc, hα_pow]
      nlinarith
    have hgt_1 : posCritParam 5 4 1 < (3 : ℝ) := by
      rw [posCritParam_lt_iff hk hkm zero_lt_one hc]
      norm_num
    rw [ncard_polyZeroSet_five_four_expand hc]
    change 5 + (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 3 3 α).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 5 3 1).ncard +
      (radialPosZeroSet 5 ((4 : ℕ) : ℤ) 7 3 α).ncard = 11
    rw [ncard_radialPosZeroSet_natCast_eq_two_of_gt (j := 3) hk hkm (by decide) hα_pos hgt_α,
      ncard_radialPosZeroSet_natCast_eq_two_of_gt (j := 5) hk hkm (by decide) zero_lt_one hgt_1,
      ncard_radialPosZeroSet_natCast_eq_two_of_gt (j := 7) hk hkm (by decide) hα_pos hgt_α]

private lemma ncard_laurentZeroSet_five_neg_four_expand {c : ℝ} (hc : 0 < c) :
    (laurentZeroSet 5 (-4) c).ncard =
      5 + (radialPosZeroSet 5 (-4) 0 c 1).ncard +
        (radialPosZeroSet 5 (-4) 2 c ((Real.sqrt 5 - 1) / 4)).ncard +
        (radialPosZeroSet 5 (-4) 8 c ((Real.sqrt 5 - 1) / 4)).ncard := by
  have hm : 0 < 5 := by decide
  have hk : (-4 : ℤ) < 0 := by decide
  have hkm : |(-4 : ℤ)| < (5 : ℤ) := by decide
  have hcos := rayCos_five_four_values
  have hneg : -(1 + Real.sqrt 5) / 4 ≤ 0 := by linarith [sqrt_five_bounds.1]
  have hpos_α : 0 < (Real.sqrt 5 - 1) / 4 := by linarith [sqrt_five_bounds.1]
  rw [(finite_and_ncard_laurentZeroSet hm hk.ne hkm hc).2]
  change ∑ j ∈ Finset.range 10, (rayPosZeroSet 5 (-4) j c).ncard = _
  rw [sum_range_ten]
  have hrc : ∀ j, (rayPosZeroSet 5 (-4) j c).ncard =
      (radialPosZeroSet 5 (-4) j c (rayCos 5 4 j)).ncard := fun j ↦ by
    rw [rayPosZeroSet_def]
    change (radialPosZeroSet 5 (-4) j c (rayCos 5 (-4) j)).ncard = _
    rw [rayCos_five_neg_four_eq]
  simp only [hrc, hcos.1, hcos.2.1, hcos.2.2.1, hcos.2.2.2.1, hcos.2.2.2.2.1,
    hcos.2.2.2.2.2.1, hcos.2.2.2.2.2.2.1, hcos.2.2.2.2.2.2.2.1, hcos.2.2.2.2.2.2.2.2.1,
    hcos.2.2.2.2.2.2.2.2.2]
  rw [ncard_radialPosZeroSet_neg_of_odd_of_nonpos (j := 1) hk (by decide) hc hneg,
    ncard_radialPosZeroSet_neg_of_odd_of_pos (j := 3) hm hk (by decide) hc hpos_α,
    ncard_radialPosZeroSet_neg_of_even_of_nonpos (j := 4) hm hk (by decide) hc hneg,
    ncard_radialPosZeroSet_neg_of_odd_of_pos (j := 5) hm hk (by decide) hc zero_lt_one,
    ncard_radialPosZeroSet_neg_of_even_of_nonpos (j := 6) hm hk (by decide) hc hneg,
    ncard_radialPosZeroSet_neg_of_odd_of_pos (j := 7) hm hk (by decide) hc hpos_α,
    ncard_radialPosZeroSet_neg_of_odd_of_nonpos (j := 9) hk (by decide) hc hneg]
  omega

/-- For the Laurent-type harmonic function `p(z) = z ^ 5 + c * (z ^ (-4) + conj z ^ (-4)) - 1`
(`m = 5`, `k = -4`), the number of complex zeros on `ℂ \ {0}` equals `11` at `c = 1 / 10`, `9` at
`c = 1 / 5`, and `5` at `c = 1`. -/
theorem laurentZeroSet_five_neg_four_counts :
    (laurentZeroSet 5 (-4) (1 / 10 : ℝ)).ncard = 11 ∧
    (laurentZeroSet 5 (-4) (1 / 5 : ℝ)).ncard = 9 ∧
    (laurentZeroSet 5 (-4) 1).ncard = 5 := by
  have hm : 0 < 5 := by decide
  have hn : 0 < 4 := by decide
  have hk : (-4 : ℤ) < 0 := by decide
  have htoNat : (-(-4 : ℤ)).toNat = 4 := rfl
  have hs := sqrt_five_bounds
  let α : ℝ := (Real.sqrt 5 - 1) / 4
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_pow : ∀ c : ℝ, (2 * c * α) ^ 5 = c ^ 5 * ((5 * Real.sqrt 5 - 11) / 2) := fun c ↦ by
    have hsplit : 2 * c * α = c * (2 * α) := by ring
    rw [hsplit, mul_pow, fifth_pow_two_mul_cos_two_pi_div_five]
  refine ⟨?_, ?_, ?_⟩
  · have hc : (0 : ℝ) < 1 / 10 := by norm_num
    have hlt_1 : (1 / 10 : ℝ) < negCritParam 5 (-(-4 : ℤ)).toNat 1 := by
      rw [htoNat, lt_negCritParam_iff hm hn zero_lt_one hc]
      norm_num
    have hlt_α : (1 / 10 : ℝ) < negCritParam 5 (-(-4 : ℤ)).toNat α := by
      rw [htoNat, lt_negCritParam_iff hm hn hα_pos hc, hα_pow]
      nlinarith
    rw [ncard_laurentZeroSet_five_neg_four_expand hc,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk (by decide) zero_lt_one hc hlt_1,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk (by decide) hα_pos hc hlt_α,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk (by decide) hα_pos hc hlt_α]
  · have hc : (0 : ℝ) < 1 / 5 := by norm_num
    have hgt_1 : negCritParam 5 (-(-4 : ℤ)).toNat 1 < (1 / 5 : ℝ) := by
      rw [htoNat, negCritParam_lt_iff hm hn zero_lt_one hc]
      norm_num
    have hlt_α : (1 / 5 : ℝ) < negCritParam 5 (-(-4 : ℤ)).toNat α := by
      rw [htoNat, lt_negCritParam_iff hm hn hα_pos hc, hα_pow]
      nlinarith
    rw [ncard_laurentZeroSet_five_neg_four_expand hc,
      ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk (by decide) zero_lt_one hgt_1,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk (by decide) hα_pos hc hlt_α,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk (by decide) hα_pos hc hlt_α]
  · have hc : (0 : ℝ) < 1 := zero_lt_one
    have hgt_1 : negCritParam 5 (-(-4 : ℤ)).toNat 1 < (1 : ℝ) := by
      rw [htoNat, negCritParam_lt_iff hm hn zero_lt_one hc]
      norm_num
    have hgt_α : negCritParam 5 (-(-4 : ℤ)).toNat α < (1 : ℝ) := by
      rw [htoNat, negCritParam_lt_iff hm hn hα_pos hc, hα_pow]
      nlinarith
    rw [ncard_laurentZeroSet_five_neg_four_expand hc,
      ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk (by decide) zero_lt_one hgt_1,
      ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk (by decide) hα_pos hgt_α,
      ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk (by decide) hα_pos hgt_α]

/-! ### Concrete witnesses across all six residue-parity regimes -/

private lemma poly_witness_helper {m k maxZ : ℕ}
    (hk : 0 < k) (hkm : k < m) (hcop : m.Coprime k)
    (hmax_eq : m + polyExtraZeros m k = maxZ) :
    MonotoneOn (fun c : ℝ ↦ (polyZeroSet m k c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) m ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet m k c).ncard) '' Set.Ioi 0) maxZ :=
  ⟨(harmonicPoly_zero_count_monotone hk hkm hcop).2.1,
    isLeast_ncard_polyZeroSet hk hkm hcop,
    hmax_eq ▸ isGreatest_ncard_polyZeroSet hk hkm hcop⟩

/-- Concrete non-degenerate harmonic polynomial witnesses instantiating all six residue-parity
regimes `(4, 1)`, `(5, 3)`, `(5, 4)`, `(6, 1)`, `(7, 3)`, and `(7, 2)` with explicit numerical
extremal zero counts. -/
theorem harmonicPoly_six_regime_witnesses :
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 4 1 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 4 1 c).ncard) '' Set.Ioi 0) 4 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 4 1 c).ncard) '' Set.Ioi 0) 8) ∧
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 5 3 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 5 3 c).ncard) '' Set.Ioi 0) 5 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 5 3 c).ncard) '' Set.Ioi 0) 9) ∧
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 5 4 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 5 4 c).ncard) '' Set.Ioi 0) 5 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 5 4 c).ncard) '' Set.Ioi 0) 11) ∧
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 6 1 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 6 1 c).ncard) '' Set.Ioi 0) 6 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 6 1 c).ncard) '' Set.Ioi 0) 10) ∧
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 7 3 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 7 3 c).ncard) '' Set.Ioi 0) 7 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 7 3 c).ncard) '' Set.Ioi 0) 15) ∧
    (MonotoneOn (fun c : ℝ ↦ (polyZeroSet 7 2 c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (polyZeroSet 7 2 c).ncard) '' Set.Ioi 0) 7 ∧
      IsGreatest ((fun c : ℝ ↦ (polyZeroSet 7 2 c).ncard) '' Set.Ioi 0) 13) :=
  ⟨poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide),
   poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide),
   poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide),
   poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide),
   poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide),
   poly_witness_helper (by decide) (by decide) (by decide) (by rw [polyExtraZeros_def]; decide)⟩

private lemma laurent_witness_helper {m minZ maxZ : ℕ} {k : ℤ}
    (hk : k < 0) (hkm : |k| < (m : ℤ)) (hcop : IsCoprime (m : ℤ) k)
    (hmin_eq : laurentMinZeros m k = minZ)
    (hmax_eq : laurentMinZeros m k + laurentExtraZeros m = maxZ) :
    AntitoneOn (fun c : ℝ ↦ (laurentZeroSet m k c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) minZ ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet m k c).ncard) '' Set.Ioi 0) maxZ :=
  ⟨(harmonicFamily_zero_count_antitone hk hkm hcop).2.1,
    hmin_eq ▸ isLeast_ncard_laurentZeroSet hk hkm hcop,
    hmax_eq ▸ isGreatest_ncard_laurentZeroSet hk hkm hcop⟩

/-- Concrete non-degenerate Laurent-type harmonic witnesses instantiating all six residue-parity
regimes `(4, -1)`, `(5, -3)`, `(5, -4)`, `(6, -1)`, `(7, -3)`, and `(7, -2)` with explicit
numerical extremal zero counts. -/
theorem harmonicFamily_six_regime_witnesses :
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 4 (-1) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 4 (-1) c).ncard) '' Set.Ioi 0) 5 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 4 (-1) c).ncard) '' Set.Ioi 0) 7) ∧
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 5 (-3) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 5 (-3) c).ncard) '' Set.Ioi 0) 4 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 5 (-3) c).ncard) '' Set.Ioi 0) 10) ∧
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 5 (-4) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 5 (-4) c).ncard) '' Set.Ioi 0) 5 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 5 (-4) c).ncard) '' Set.Ioi 0) 11) ∧
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 6 (-1) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 6 (-1) c).ncard) '' Set.Ioi 0) 5 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 6 (-1) c).ncard) '' Set.Ioi 0) 11) ∧
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 7 (-3) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 7 (-3) c).ncard) '' Set.Ioi 0) 8 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 7 (-3) c).ncard) '' Set.Ioi 0) 14) ∧
    (AntitoneOn (fun c : ℝ ↦ (laurentZeroSet 7 (-2) c).ncard) (Set.Ioi 0) ∧
      IsLeast ((fun c : ℝ ↦ (laurentZeroSet 7 (-2) c).ncard) '' Set.Ioi 0) 7 ∧
      IsGreatest ((fun c : ℝ ↦ (laurentZeroSet 7 (-2) c).ncard) '' Set.Ioi 0) 13) :=
  ⟨laurent_witness_helper (by decide) (by decide) ⟨1, 3, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_zero (by decide)])
    (by rw [laurentMinZeros_of_mod_four_eq_zero (by decide),
      laurentExtraZeros_of_mod_four_eq_zero (by decide)]),
   laurent_witness_helper (by decide) (by decide) ⟨2, 3, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_one_of_odd (by decide) ⟨-2, by norm_num⟩])
    (by rw [laurentMinZeros_of_mod_four_eq_one_of_odd (by decide) ⟨-2, by norm_num⟩,
      laurentExtraZeros_of_mod_four_eq_one (by decide)]),
   laurent_witness_helper (by decide) (by decide) ⟨1, 1, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_one_of_even (by decide) ⟨-2, by norm_num⟩])
    (by rw [laurentMinZeros_of_mod_four_eq_one_of_even (by decide) ⟨-2, by norm_num⟩,
      laurentExtraZeros_of_mod_four_eq_one (by decide)]),
   laurent_witness_helper (by decide) (by decide) ⟨1, 5, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_two (by decide)])
    (by rw [laurentMinZeros_of_mod_four_eq_two (by decide),
      laurentExtraZeros_of_mod_four_eq_two (by decide)]),
   laurent_witness_helper (by decide) (by decide) ⟨1, 2, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_three_of_odd (by decide) ⟨-2, by norm_num⟩])
    (by rw [laurentMinZeros_of_mod_four_eq_three_of_odd (by decide) ⟨-2, by norm_num⟩,
      laurentExtraZeros_of_mod_four_eq_three (by decide)]),
   laurent_witness_helper (by decide) (by decide) ⟨1, 3, by norm_num⟩
    (by rw [laurentMinZeros_of_mod_four_eq_three_of_even (by decide) ⟨-1, by norm_num⟩])
    (by rw [laurentMinZeros_of_mod_four_eq_three_of_even (by decide) ⟨-1, by norm_num⟩,
      laurentExtraZeros_of_mod_four_eq_three (by decide)])⟩

end Papers.arxiv_2506_14966
