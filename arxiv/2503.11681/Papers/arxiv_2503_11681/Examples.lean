module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Zizler, "Convolution and Combination
   Matrices in Non-stationary Filtering", arXiv:2503.11681 (v1),
   https://arxiv.org/abs/2503.11681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11681.FrequencyFiltering

/-!
# Concrete Examples and Erratum Counterexample (Section 4)

Formalizes the concrete numerical examples in Section 4 of Peter Zizler,
*"Convolution and Combination Matrices in Non-stationary Filtering"* (`arXiv:2503.11681v1`):
- **Example 4.3** (`N = 4`): explicit `4 × 4` frequency-response matrix `F`, mask matrix `C`,
  `conv(C)`, frequency-band slices `F_0, F_1, F_2`, combination matrices `comb(F_0), comb(F_1),
  comb(F_2)`, band masks `C_0, C_1, C_2`, and band convolutions `conv(C_0), conv(C_1), conv(C_2)`,
  together with the exact counterexample and repair for the printed typo in `comb(F_0)`.
- **Example 4.4** (`N = 6`): explicit `6 × 6` band mask `C_1`, `conv(C_1)`, `F_1`, `comb(F_1)`.
- **Example 4.6** (`N = 8`): explicit `8 × 8` frequency-response matrix `F`, `comb(F)`, and the
  frequency-band decomposition of `conv(C) x` for `x = (1, -2, 3, 1, 1, 0, -2, 1)^T`.
-/

public section

namespace Papers.arxiv_2503_11681

open Complex Matrix
open scoped BigOperators

section RootOfUnityHelpers

private lemma sum_zmod4 (f : ZMod 4 → ℂ) :
    ∑ x : ZMod 4, f x = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc]

private lemma sum_zmod6 (f : ZMod 6 → ℂ) :
    ∑ x : ZMod 6, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]

private lemma stdAddChar4_zero : ZMod.stdAddChar (0 : ZMod 4) = 1 :=
  AddChar.map_zero_eq_one _

private lemma stdAddChar4_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  simp only [Int.cast_one, Nat.cast_ofNat] at h
  rw [h]
  have harg : (2 : ℂ) * Real.pi * Complex.I * 1 / 4 = Real.pi / 2 * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma stdAddChar4_two : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  have h : (2 : ZMod 4) = 1 + 1 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar4_one, Complex.I_mul_I]

private lemma stdAddChar4_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  have h : (3 : ZMod 4) = 2 + 1 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar4_two, stdAddChar4_one]
  ring

private lemma stdAddChar6_one :
    ZMod.stdAddChar (1 : ZMod 6) = 1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 6) 1
  simp only [Int.cast_one, Nat.cast_ofNat] at h
  rw [h]
  have harg : (2 : ℂ) * Real.pi * Complex.I * 1 / 6 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma stdAddChar6_zero : ZMod.stdAddChar (0 : ZMod 6) = 1 :=
  AddChar.map_zero_eq_one _

private lemma stdAddChar6_two :
    ZMod.stdAddChar (2 : ZMod 6) = -(1 / 2) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hsq : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h : (2 : ZMod 6) = 1 + 1 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar6_one]
  calc
    (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I) * (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I)
      = 1 / 4 + ((Real.sqrt 3 : ℂ) * Real.sqrt 3) / 4 * (Complex.I * Complex.I) +
          (Real.sqrt 3 / 2 : ℂ) * Complex.I := by ring
    _ = -(1 / 2) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
          rw [hsq, Complex.I_mul_I]; ring

private lemma stdAddChar6_three : ZMod.stdAddChar (3 : ZMod 6) = -1 := by
  have hsq : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h : (3 : ZMod 6) = 2 + 1 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar6_two, stdAddChar6_one]
  calc
    (-(1 / 2) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) *
        (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I)
      = -(1 / 4) + ((Real.sqrt 3 : ℂ) * Real.sqrt 3) / 4 * (Complex.I * Complex.I) := by ring
    _ = -1 := by rw [hsq, Complex.I_mul_I]; ring

private lemma stdAddChar6_four :
    ZMod.stdAddChar (4 : ZMod 6) = -(1 / 2) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have h : (4 : ZMod 6) = 3 + 1 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar6_three, stdAddChar6_one]; ring

private lemma stdAddChar6_five :
    ZMod.stdAddChar (5 : ZMod 6) = 1 / 2 - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have h : (5 : ZMod 6) = 3 + 2 := rfl
  rw [h, AddChar.map_add_eq_mul, stdAddChar6_three, stdAddChar6_two]; ring

private lemma stdAddChar6_eval (x : ZMod 6) :
    ZMod.stdAddChar x =
      if x = 0 then 1
      else if x = 1 then 1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I
      else if x = 2 then -(1 / 2) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
      else if x = 3 then -1
      else if x = 4 then -(1 / 2) - (Real.sqrt 3 / 2 : ℂ) * Complex.I
      else 1 / 2 - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  fin_cases x
  · exact stdAddChar6_zero
  · exact stdAddChar6_one
  · exact stdAddChar6_two
  · exact stdAddChar6_three
  · exact stdAddChar6_four
  · exact stdAddChar6_five

end RootOfUnityHelpers

section Example43

private def row4 (a0 a1 a2 a3 : ℂ) : ZMod 4 → ℂ :=
  fun c ↦ match c.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def ofRows4 (r0 r1 r2 r3 : ZMod 4 → ℂ) : Matrix (ZMod 4) (ZMod 4) ℂ :=
  fun r c ↦ match r.val with
    | 0 => r0 c | 1 => r1 c | 2 => r2 c | _ => r3 c

/-- The `4 × 4` frequency-response matrix `F` in Example 4.3 (`N = 4`). -/
noncomputable def ex43F : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 (2 - I) 1 (2 + I))
    (row4 (-1 + 2 * I) (1 - 4 * I) (-1) (3 + I))
    (row4 3 (1 - I) 2 (1 + I))
    (row4 (-1 - 2 * I) (3 - I) (-1) (1 + 4 * I))

/-- The `4 × 4` mask matrix `C` in Example 4.3 (`N = 4`). -/
noncomputable def ex43C : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (17 / 4) (1 / 4) (9 / 4) (-(3 / 4)))
    (row4 (15 / 4) (-(1 / 4)) (-(5 / 4)) (-(1 / 4)))
    (row4 (-(11 / 4)) (-(15 / 4)) (13 / 4) (5 / 4))
    (row4 (-(13 / 4)) (-(9 / 4)) (7 / 4) (7 / 4))

/-- The `4 × 4` convolution matrix `conv(C)` in Example 4.3 (`N = 4`). -/
noncomputable def ex43ConvC : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (17 / 4) (-(9 / 4)) (13 / 4) (-(1 / 4)))
    (row4 (15 / 4) (1 / 4) (7 / 4) (5 / 4))
    (row4 (-(11 / 4)) (-(1 / 4)) (9 / 4) (7 / 4))
    (row4 (-(13 / 4)) (-(15 / 4)) (-(5 / 4)) (-(3 / 4)))

/-- Frequency-band slice `F_0` in Example 4.3. -/
noncomputable def ex43F0 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 (2 - I) 1 (2 + I))
    (row4 0 0 0 0)
    (row4 0 0 0 0)
    (row4 0 0 0 0)

/-- Frequency-band slice `F_1` in Example 4.3. -/
noncomputable def ex43F1 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 0 0 0 0)
    (row4 (-1 + 2 * I) (1 - 4 * I) (-1) (3 + I))
    (row4 0 0 0 0)
    (row4 (-1 - 2 * I) (3 - I) (-1) (1 + 4 * I))

/-- Frequency-band slice `F_2` in Example 4.3. -/
noncomputable def ex43F2 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 0 0 0 0)
    (row4 0 0 0 0)
    (row4 3 (1 - I) 2 (1 + I))
    (row4 0 0 0 0)

/-- Exact combination matrix `comb(F_0)` in Example 4.3. -/
noncomputable def ex43CombF0 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 0 0 0)
    (row4 0 (2 - I) 0 0)
    (row4 0 0 1 0)
    (row4 0 0 0 (2 + I))

/-- The matrix erroneously printed for `comb(F_0)` in Example 4.3 (`arXiv:2503.11681v1`,
lines 590–595), which repeats row 0 of `F_0` and writes `2 - i` in position `(3, 3)`. -/
noncomputable def ex43CombF0Printed : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 (2 - I) 1 (2 + I))
    (row4 0 (2 - I) 0 0)
    (row4 0 0 1 0)
    (row4 0 0 0 (2 - I))

/-- Exact combination matrix `comb(F_1)` in Example 4.3. -/
noncomputable def ex43CombF1 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 0 (-1 - 2 * I) 0 (-1 + 2 * I))
    (row4 (1 - 4 * I) 0 (3 - I) 0)
    (row4 0 (-1) 0 (-1))
    (row4 (1 + 4 * I) 0 (3 + I) 0)

/-- Exact combination matrix `comb(F_2)` in Example 4.3. -/
noncomputable def ex43CombF2 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 0 0 3 0)
    (row4 0 0 0 (1 - I))
    (row4 2 0 0 0)
    (row4 0 (1 + I) 0 0)

/-- Frequency-band mask `C_0` in Example 4.3. -/
noncomputable def ex43C0 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (3 / 2) (3 / 2) (3 / 2) (3 / 2))
    (row4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
    (row4 (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)))
    (row4 (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)))

/-- Frequency-band convolution `conv(C_0)` in Example 4.3. -/
noncomputable def ex43ConvC0 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (3 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2))
    (row4 (1 / 2) (3 / 2) (-(1 / 2)) (-(1 / 2)))
    (row4 (-(1 / 2)) (1 / 2) (3 / 2) (-(1 / 2)))
    (row4 (-(1 / 2)) (-(1 / 2)) (1 / 2) (3 / 2))

/-- Frequency-band mask `C_1` in Example 4.3. -/
noncomputable def ex43C1 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 (1 / 2) (-1) (-(1 / 2)))
    (row4 (5 / 2) 0 (-(5 / 2)) 0)
    (row4 (-3) (-(5 / 2)) 3 (5 / 2))
    (row4 (-(5 / 2)) (-2) (5 / 2) 2)

/-- Frequency-band convolution `conv(C_1)` in Example 4.3. -/
noncomputable def ex43ConvC1 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 1 (-2) 3 0)
    (row4 (5 / 2) (1 / 2) (5 / 2) (5 / 2))
    (row4 (-3) 0 (-1) 2)
    (row4 (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(1 / 2)))

/-- Frequency-band mask `C_2` in Example 4.3. -/
noncomputable def ex43C2 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (7 / 4) (-(7 / 4)) (7 / 4) (-(7 / 4)))
    (row4 (3 / 4) (-(3 / 4)) (3 / 4) (-(3 / 4)))
    (row4 (3 / 4) (-(3 / 4)) (3 / 4) (-(3 / 4)))
    (row4 (-(1 / 4)) (1 / 4) (-(1 / 4)) (1 / 4))

/-- Frequency-band convolution `conv(C_2)` in Example 4.3. -/
noncomputable def ex43ConvC2 : Matrix (ZMod 4) (ZMod 4) ℂ :=
  ofRows4
    (row4 (7 / 4) (1 / 4) (3 / 4) (-(3 / 4)))
    (row4 (3 / 4) (-(7 / 4)) (-(1 / 4)) (-(3 / 4)))
    (row4 (3 / 4) (-(3 / 4)) (7 / 4) (1 / 4))
    (row4 (-(1 / 4)) (-(3 / 4)) (3 / 4) (-(7 / 4)))

private lemma zmod4_val_eq (k : ZMod 4) :
    k.val = match k with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 := by
  fin_cases k <;> rfl

private lemma ex43_entry_symm (i j i' j' : ZMod 4) (hi : -i = i') (hj : -j = j')
    (h : ex43F i j = star (ex43F i' j')) : ex43F i j = star (ex43F (-i) (-j)) := by
  rw [hi, hj, h]

/-- `ex43F` satisfies Fourier conjugate symmetry `F(i, j) = conj(F(-i, -j))`. -/
theorem ex43_hasFourierConjSymm : HasFourierConjSymm ex43F := by
  rw [hasFourierConjSymm_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ex43_entry_symm 0 0 0 0 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 0 1 0 3 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 0 2 0 2 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 0 3 0 1 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 1 0 3 0 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 1 1 3 3 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 1 2 3 2 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 1 3 3 1 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 2 0 2 0 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 2 1 2 3 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 2 2 2 2 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 2 3 2 1 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 3 0 1 0 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 3 1 1 3 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])
  · exact ex43_entry_symm 3 2 1 2 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq])
  · exact ex43_entry_symm 3 3 1 1 rfl rfl
      (by dsimp only [ex43F, ofRows4, row4]; simp [zmod4_val_eq, sub_eq_add_neg])

private lemma ex43_freq_eval (M : Matrix (ZMod 4) (ZMod 4) ℂ) (j k : ZMod 4) :
    freqResponseMat M j k =
      ∑ r : ZMod 4, ∑ s : ZMod 4,
        (1 / 4 : ℂ) * M s r * ZMod.stdAddChar (-(j * r)) * ZMod.stdAddChar (-(k * s)) := by
  rw [freqResponseMat_apply]
  simp only [Nat.cast_ofNat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma ex43_freq_formula (M : Matrix (ZMod 4) (ZMod 4) ℂ) (j k : ZMod 4) :
    freqResponseMat M j k =
      (1 / 4 : ℂ) *
        (ZMod.stdAddChar (-(j * 0)) *
          (M 0 0 * ZMod.stdAddChar (-(k * 0)) + M 1 0 * ZMod.stdAddChar (-(k * 1)) +
           M 2 0 * ZMod.stdAddChar (-(k * 2)) + M 3 0 * ZMod.stdAddChar (-(k * 3))) +
         ZMod.stdAddChar (-(j * 1)) *
          (M 0 1 * ZMod.stdAddChar (-(k * 0)) + M 1 1 * ZMod.stdAddChar (-(k * 1)) +
           M 2 1 * ZMod.stdAddChar (-(k * 2)) + M 3 1 * ZMod.stdAddChar (-(k * 3))) +
         ZMod.stdAddChar (-(j * 2)) *
          (M 0 2 * ZMod.stdAddChar (-(k * 0)) + M 1 2 * ZMod.stdAddChar (-(k * 1)) +
           M 2 2 * ZMod.stdAddChar (-(k * 2)) + M 3 2 * ZMod.stdAddChar (-(k * 3))) +
         ZMod.stdAddChar (-(j * 3)) *
          (M 0 3 * ZMod.stdAddChar (-(k * 0)) + M 1 3 * ZMod.stdAddChar (-(k * 1)) +
           M 2 3 * ZMod.stdAddChar (-(k * 2)) + M 3 3 * ZMod.stdAddChar (-(k * 3)))) := by
  rw [ex43_freq_eval, sum_zmod4]
  simp_rw [sum_zmod4]
  ring

private lemma ex43_freq_eval_concrete (M : Matrix (ZMod 4) (ZMod 4) ℂ) (j k : ZMod 4) :
    freqResponseMat M j k =
      (1 / 4 : ℂ) *
        ((1 : ℂ) *
          (M 0 0 * 1 +
           M 1 0 * (match k.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I) +
           M 2 0 * (match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) +
           M 3 0 * (match k.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I)) +
         (match j.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I) *
          (M 0 1 * 1 +
           M 1 1 * (match k.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I) +
           M 2 1 * (match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) +
           M 3 1 * (match k.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I)) +
         (match j.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) *
          (M 0 2 * 1 +
           M 1 2 * (match k.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I) +
           M 2 2 * (match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) +
           M 3 2 * (match k.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I)) +
         (match j.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I) *
          (M 0 3 * 1 +
           M 1 3 * (match k.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I) +
           M 2 3 * (match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1) +
           M 3 3 * (match k.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I))) := by
  rw [ex43_freq_formula]
  have hjr0 : ZMod.stdAddChar (-(j * 0)) = 1 := by fin_cases j <;> exact stdAddChar4_zero
  have hjr1 : ZMod.stdAddChar (-(j * 1)) =
      match j.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I := by
    fin_cases j
    · exact stdAddChar4_zero
    · exact stdAddChar4_three
    · exact stdAddChar4_two
    · exact stdAddChar4_one
  have hjr2 : ZMod.stdAddChar (-(j * 2)) =
      match j.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1 := by
    fin_cases j
    · exact stdAddChar4_zero
    · exact stdAddChar4_two
    · exact stdAddChar4_zero
    · exact stdAddChar4_two
  have hjr3 : ZMod.stdAddChar (-(j * 3)) =
      match j.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I := by
    fin_cases j
    · exact stdAddChar4_zero
    · exact stdAddChar4_one
    · exact stdAddChar4_two
    · exact stdAddChar4_three
  have hks0 : ZMod.stdAddChar (-(k * 0)) = 1 := by fin_cases k <;> exact stdAddChar4_zero
  have hks1 : ZMod.stdAddChar (-(k * 1)) =
      match k.val with | 0 => 1 | 1 => -Complex.I | 2 => -1 | _ => Complex.I := by
    fin_cases k
    · exact stdAddChar4_zero
    · exact stdAddChar4_three
    · exact stdAddChar4_two
    · exact stdAddChar4_one
  have hks2 : ZMod.stdAddChar (-(k * 2)) =
      match k.val with | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1 := by
    fin_cases k
    · exact stdAddChar4_zero
    · exact stdAddChar4_two
    · exact stdAddChar4_zero
    · exact stdAddChar4_two
  have hks3 : ZMod.stdAddChar (-(k * 3)) =
      match k.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I := by
    fin_cases k
    · exact stdAddChar4_zero
    · exact stdAddChar4_one
    · exact stdAddChar4_two
    · exact stdAddChar4_three
  rw [hjr0, hjr1, hjr2, hjr3, hks0, hks1, hks2, hks3]

private lemma zmod4_vals :
    (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧
    (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma ex43_freqResponseMat_row (j k : ZMod 4) :
    freqResponseMat ex43C j k = ex43F j k := by
  have h : ∀ a b : ZMod 4,
      freqResponseMat ex43C a b = ex43F a b → freqResponseMat ex43C a b = ex43F a b :=
    fun _ _ hx ↦ hx
  fin_cases j <;> fin_cases k
  · exact h 0 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 1 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 2 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 3 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C, ex43F, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)

/-- **Example 4.3**: `freqResponseMat ex43C = ex43F` and `ex43C = (IDFT2(4 • ex43F))ᵀ`. -/
theorem ex43_freqResponseMat :
    freqResponseMat ex43C = ex43F ∧ ex43C = (idft2 ((4 : ℂ) • ex43F))ᵀ := by
  have hfreq : freqResponseMat ex43C = ex43F := Matrix.ext ex43_freqResponseMat_row
  refine ⟨hfreq, ?_⟩
  have h := transpose_idft2_nsmul_freqResponseMat ex43C
  rw [hfreq] at h
  exact h.symm

/-- **Example 4.3**: `conv(C)` equals `ex43ConvC`. -/
theorem ex43_convMat : convMat ex43C = ex43ConvC := by
  ext i j
  rw [convMat_apply]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [ex43C, ex43ConvC, ofRows4, row4]; simp; rfl)

private lemma zmod4_forall (P : ZMod 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ x : ZMod 4, P x := by
  intro x
  fin_cases x <;> assumption

/-- **Example 4.3**: frequency-band slices `F_0, F_1, F_2` of `ex43F`. -/
theorem ex43_freqBandMat :
    freqBandMat ex43F 0 = ex43F0 ∧
    freqBandMat ex43F 1 = ex43F1 ∧
    freqBandMat ex43F 2 = ex43F2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    refine zmod4_forall (fun r ↦ freqBandMat ex43F 0 r c = ex43F0 r c) ?_ ?_ ?_ ?_ r <;>
      refine zmod4_forall (fun c ↦ freqBandMat ex43F 0 _ c = ex43F0 _ c) ?_ ?_ ?_ ?_ c <;>
      (rw [freqBandMat_apply]; dsimp only [ex43F, ex43F0, ofRows4, row4];
       first | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; rfl)
             | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl))
  · ext r c
    refine zmod4_forall (fun r ↦ freqBandMat ex43F 1 r c = ex43F1 r c) ?_ ?_ ?_ ?_ r <;>
      refine zmod4_forall (fun c ↦ freqBandMat ex43F 1 _ c = ex43F1 _ c) ?_ ?_ ?_ ?_ c <;>
      (rw [freqBandMat_apply]; dsimp only [ex43F, ex43F1, ofRows4, row4];
       first | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; rfl)
             | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl))
  · ext r c
    refine zmod4_forall (fun r ↦ freqBandMat ex43F 2 r c = ex43F2 r c) ?_ ?_ ?_ ?_ r <;>
      refine zmod4_forall (fun c ↦ freqBandMat ex43F 2 _ c = ex43F2 _ c) ?_ ?_ ?_ ?_ c <;>
      (rw [freqBandMat_apply]; dsimp only [ex43F, ex43F2, ofRows4, row4];
       first | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; rfl)
             | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; rfl))

/-- **Example 4.3**: exact combination matrices `comb(F_0)`, `comb(F_1)`, `comb(F_2)`. -/
theorem ex43_combMat_bands :
    combMat ex43F0 = ex43CombF0 ∧
    combMat ex43F1 = ex43CombF1 ∧
    combMat ex43F2 = ex43CombF2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    rw [combMat_apply]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [ex43F0, ex43F1, ex43F2, ex43CombF0, ex43CombF1, ex43CombF2, ofRows4, row4];
       simp; rfl)

/-- **Erratum counterexample for Example 4.3** (`arXiv:2503.11681v1`, lines 590–595):
under the standing hypotheses `HasFourierConjSymm ex43F` and `ex43F0 = freqBandMat ex43F 0`,
the paper's printed matrix `ex43CombF0Printed` does not equal `comb(F_0)` (differing in entries
`(0, 1)`, `(0, 2)`, `(0, 3)`, and `(3, 3)`). -/
theorem ex43_combMat_F0_erratum :
    HasFourierConjSymm ex43F ∧
    freqBandMat ex43F 0 = ex43F0 ∧
    combMat ex43F0 ≠ ex43CombF0Printed ∧
    combMat ex43F0 0 1 ≠ ex43CombF0Printed 0 1 ∧
    combMat ex43F0 3 3 ≠ ex43CombF0Printed 3 3 := by
  have h01 : combMat ex43F0 0 1 ≠ ex43CombF0Printed 0 1 := by
    rw [combMat_apply]
    have h1 : ex43F0 (0 - 1) 0 = 0 := rfl
    have h2 : ex43CombF0Printed 0 1 = 2 - I := rfl
    rw [h1, h2]
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have h33 : combMat ex43F0 3 3 ≠ ex43CombF0Printed 3 3 := by
    rw [combMat_apply]
    have h1 : ex43F0 (3 - 3) 3 = 2 + I := rfl
    have h2 : ex43CombF0Printed 3 3 = 2 - I := rfl
    rw [h1, h2]
    intro h
    have him := congr_arg Complex.im h
    simp at him
    linarith
  refine ⟨ex43_hasFourierConjSymm, ex43_freqBandMat.1, ?_, h01, h33⟩
  intro heq
  exact h01 (congr_fun (congr_fun heq 0) 1)

private lemma ex43_freqResponseMat_C0 (j k : ZMod 4) :
    freqResponseMat ex43C0 j k = ex43F0 j k := by
  have h : ∀ a b : ZMod 4,
      freqResponseMat ex43C0 a b = ex43F0 a b → freqResponseMat ex43C0 a b = ex43F0 a b :=
    fun _ _ hx ↦ hx
  fin_cases j <;> fin_cases k
  · exact h 0 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C0, ex43F0, ofRows4, row4]
      simp only [zmod4_vals]; ring)

private lemma ex43_freqResponseMat_C1 (j k : ZMod 4) :
    freqResponseMat ex43C1 j k = ex43F1 j k := by
  have h : ∀ a b : ZMod 4,
      freqResponseMat ex43C1 a b = ex43F1 a b → freqResponseMat ex43C1 a b = ex43F1 a b :=
    fun _ _ hx ↦ hx
  fin_cases j <;> fin_cases k
  · exact h 0 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 1 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 2 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)
  · exact h 3 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C1, ex43F1, ofRows4, row4]
      simp only [zmod4_vals]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma ex43_freqResponseMat_C2 (j k : ZMod 4) :
    freqResponseMat ex43C2 j k = ex43F2 j k := by
  have h : ∀ a b : ZMod 4,
      freqResponseMat ex43C2 a b = ex43F2 a b → freqResponseMat ex43C2 a b = ex43F2 a b :=
    fun _ _ hx ↦ hx
  fin_cases j <;> fin_cases k
  · exact h 0 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 0 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 1 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 2 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 0 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 1 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 2 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)
  · exact h 3 3 (by
      rw [ex43_freq_eval_concrete]; dsimp only [ex43C2, ex43F2, ofRows4, row4]
      simp only [zmod4_vals]; ring)

/-- **Example 4.3**: band masks `C_0, C_1, C_2` and band convolutions `conv(C_0), conv(C_1),
conv(C_2)`, and their additive decompositions `C = C_0 + C_1 + C_2` and
`conv(C) = conv(C_0) + conv(C_1) + conv(C_2)`. -/
theorem ex43_band_masks_and_decomp :
    (idft2 ((4 : ℂ) • ex43F0))ᵀ = ex43C0 ∧
    (idft2 ((4 : ℂ) • ex43F1))ᵀ = ex43C1 ∧
    (idft2 ((4 : ℂ) • ex43F2))ᵀ = ex43C2 ∧
    convMat ex43C0 = ex43ConvC0 ∧
    convMat ex43C1 = ex43ConvC1 ∧
    convMat ex43C2 = ex43ConvC2 ∧
    ex43C0 + ex43C1 + ex43C2 = ex43C ∧
    ex43ConvC0 + ex43ConvC1 + ex43ConvC2 = ex43ConvC := by
  have hfreq0 : freqResponseMat ex43C0 = ex43F0 := Matrix.ext ex43_freqResponseMat_C0
  have hfreq1 : freqResponseMat ex43C1 = ex43F1 := Matrix.ext ex43_freqResponseMat_C1
  have hfreq2 : freqResponseMat ex43C2 = ex43F2 := Matrix.ext ex43_freqResponseMat_C2
  have hC0 := transpose_idft2_nsmul_freqResponseMat ex43C0
  have hC1 := transpose_idft2_nsmul_freqResponseMat ex43C1
  have hC2 := transpose_idft2_nsmul_freqResponseMat ex43C2
  rw [hfreq0] at hC0
  rw [hfreq1] at hC1
  rw [hfreq2] at hC2
  refine ⟨hC0, hC1, hC2, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [convMat_apply]; fin_cases i <;> fin_cases j <;>
      (dsimp only [ex43C0, ex43ConvC0, ofRows4, row4]; simp; rfl)
  · ext i j; rw [convMat_apply]; fin_cases i <;> fin_cases j <;>
      (dsimp only [ex43C1, ex43ConvC1, ofRows4, row4]; simp; rfl)
  · ext i j; rw [convMat_apply]; fin_cases i <;> fin_cases j <;>
      (dsimp only [ex43C2, ex43ConvC2, ofRows4, row4]; simp; rfl)
  · ext i j
    have h : ∀ a b : ZMod 4,
        ex43C0 a b + ex43C1 a b + ex43C2 a b = ex43C a b →
        ex43C0 a b + ex43C1 a b + ex43C2 a b = ex43C a b := fun _ _ hx ↦ hx
    fin_cases i <;> fin_cases j
    · exact h 0 0 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 0 1 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 0 2 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 0 3 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 1 0 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 1 1 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 1 2 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 1 3 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 2 0 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 2 1 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 2 2 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 2 3 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 3 0 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 3 1 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 3 2 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
    · exact h 3 3 (by
        dsimp only [ex43C0, ex43C1, ex43C2, ex43C, ofRows4, row4]; simp only [zmod4_vals]; norm_num)
  · ext i j
    have h : ∀ a b : ZMod 4,
        ex43ConvC0 a b + ex43ConvC1 a b + ex43ConvC2 a b = ex43ConvC a b →
        ex43ConvC0 a b + ex43ConvC1 a b + ex43ConvC2 a b = ex43ConvC a b := fun _ _ hx ↦ hx
    fin_cases i <;> fin_cases j
    · exact h 0 0 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 0 1 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 0 2 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 0 3 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 1 0 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 1 1 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 1 2 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 1 3 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 2 0 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 2 1 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 2 2 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 2 3 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 3 0 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 3 1 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 3 2 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)
    · exact h 3 3 (by
        dsimp only [ex43ConvC0, ex43ConvC1, ex43ConvC2, ex43ConvC, ofRows4, row4]
        simp only [zmod4_vals]; norm_num)

end Example43

section Example44

private def row6 (a0 a1 a2 a3 a4 a5 : ℂ) : ZMod 6 → ℂ :=
  fun c ↦ match c.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def ofRows6 (r0 r1 r2 r3 r4 r5 : ZMod 6 → ℂ) : Matrix (ZMod 6) (ZMod 6) ℂ :=
  fun r c ↦ match r.val with
    | 0 => r0 c | 1 => r1 c | 2 => r2 c | 3 => r3 c | 4 => r4 c | _ => r5 c

/-- The Fourier exponential vector `exp_1` for `N = 6` in Example 4.4. -/
noncomputable def ex44Exp1 : ZMod 6 → ℂ :=
  row6 1 (1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I)
    (-(1 / 2) + (Real.sqrt 3 / 2 : ℂ) * Complex.I) (-1)
    (-(1 / 2) - (Real.sqrt 3 / 2 : ℂ) * Complex.I)
    (1 / 2 - (Real.sqrt 3 / 2 : ℂ) * Complex.I)

/-- The `6 × 6` band mask `C_1` in Example 4.4 (`N = 6`). -/
noncomputable def ex44C1 : Matrix (ZMod 6) (ZMod 6) ℂ :=
  ofRows6
    (row6 2 1 (-1) (-2) (-1) 1)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)

/-- The `6 × 6` diagonal convolution matrix `conv(C_1)` in Example 4.4. -/
noncomputable def ex44ConvC1 : Matrix (ZMod 6) (ZMod 6) ℂ :=
  Matrix.diagonal (row6 2 1 (-1) (-2) (-1) 1)

/-- The `6 × 6` frequency-band matrix `F_1` in Example 4.4. -/
noncomputable def ex44F1 : Matrix (ZMod 6) (ZMod 6) ℂ :=
  ofRows6
    (row6 0 0 0 0 0 0)
    (row6 1 1 1 1 1 1)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)
    (row6 0 0 0 0 0 0)
    (row6 1 1 1 1 1 1)

/-- The `6 × 6` combination matrix `comb(F_1)` in Example 4.4. -/
noncomputable def ex44CombF1 : Matrix (ZMod 6) (ZMod 6) ℂ :=
  ofRows6
    (row6 0 1 0 0 0 1)
    (row6 1 0 1 0 0 0)
    (row6 0 1 0 1 0 0)
    (row6 0 0 1 0 1 0)
    (row6 0 0 0 1 0 1)
    (row6 1 0 0 0 1 0)

/-- **Example 4.4**: `fourierExp (1 : ZMod 6) = ex44Exp1`. -/
theorem ex44_fourierExp_one : fourierExp (1 : ZMod 6) = ex44Exp1 := by
  ext k
  rw [fourierExp_apply, stdAddChar6_eval]
  fin_cases k <;> (dsimp only [ex44Exp1, row6]; simp; rfl)

private lemma ex44F1_apply (i j : ZMod 6) :
    ex44F1 i j = if i = 1 ∨ i = 5 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> (dsimp only [ex44F1, ofRows6, row6]; simp; rfl)

/-- **Example 4.4**: `ex44F1` has Fourier conjugate symmetry and `freqBandMat ex44F1 1 = ex44F1`. -/
theorem ex44_hasFourierConjSymm :
    HasFourierConjSymm ex44F1 ∧ freqBandMat ex44F1 1 = ex44F1 := by
  refine ⟨?_, ?_⟩
  · rw [hasFourierConjSymm_iff]
    intro i j
    rw [ex44F1_apply i j, ex44F1_apply (-i) (-j)]
    have hiff : (i = 1 ∨ i = 5) ↔ (-i = 1 ∨ -i = 5) := by
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (h | h)
        · right; exact neg_eq_iff_eq_neg.mp h
        · left; exact neg_eq_iff_eq_neg.mp h
    by_cases h : i = 1 ∨ i = 5
    · have h' : -i = 1 ∨ -i = 5 := hiff.mp h
      simp [h, h']
    · have h' : ¬(-i = 1 ∨ -i = 5) := fun hc ↦ h (hiff.mpr hc)
      simp [h, h']
  · ext r c
    rw [freqBandMat_apply, ex44F1_apply]
    change (if r = 1 ∨ r = 5 then (if r = 1 ∨ r = 5 then 1 else 0) else 0) =
      if r = 1 ∨ r = 5 then 1 else 0
    split_ifs <;> rfl

private lemma ex44_convMat_C1 : convMat ex44C1 = ex44ConvC1 := by
  ext i j
  rw [convMat_apply]
  fin_cases i <;> fin_cases j <;> (dsimp only [ex44C1, ex44ConvC1, ofRows6, row6]; simp; rfl)

private lemma ex44_combMat_F1 : combMat ex44F1 = ex44CombF1 := by
  ext i j
  rw [combMat_apply]
  fin_cases i <;> fin_cases j <;> (dsimp only [ex44F1, ex44CombF1, ofRows6, row6]; simp; rfl)

private lemma idft_ones_zmod6_0 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 0 = 1 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  simp only [mul_zero, stdAddChar6_zero]
  norm_num

private lemma idft_ones_zmod6_1 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 1 = 0 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  have hm : (0 : ZMod 6) * 1 = 0 ∧ (1 : ZMod 6) * 1 = 1 ∧ (2 : ZMod 6) * 1 = 2 ∧
      (3 : ZMod 6) * 1 = 3 ∧ (4 : ZMod 6) * 1 = 4 ∧ (5 : ZMod 6) * 1 = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hm, stdAddChar6_zero, stdAddChar6_one, stdAddChar6_two,
    stdAddChar6_three, stdAddChar6_four, stdAddChar6_five]
  ring

private lemma idft_ones_zmod6_2 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 2 = 0 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  have hm : (0 : ZMod 6) * 2 = 0 ∧ (1 : ZMod 6) * 2 = 2 ∧ (2 : ZMod 6) * 2 = 4 ∧
      (3 : ZMod 6) * 2 = 0 ∧ (4 : ZMod 6) * 2 = 2 ∧ (5 : ZMod 6) * 2 = 4 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hm, stdAddChar6_zero, stdAddChar6_two, stdAddChar6_four]
  ring

private lemma idft_ones_zmod6_3 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 3 = 0 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  have hm : (0 : ZMod 6) * 3 = 0 ∧ (1 : ZMod 6) * 3 = 3 ∧ (2 : ZMod 6) * 3 = 0 ∧
      (3 : ZMod 6) * 3 = 3 ∧ (4 : ZMod 6) * 3 = 0 ∧ (5 : ZMod 6) * 3 = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hm, stdAddChar6_zero, stdAddChar6_three]
  ring

private lemma idft_ones_zmod6_4 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 4 = 0 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  have hm : (0 : ZMod 6) * 4 = 0 ∧ (1 : ZMod 6) * 4 = 4 ∧ (2 : ZMod 6) * 4 = 2 ∧
      (3 : ZMod 6) * 4 = 0 ∧ (4 : ZMod 6) * 4 = 4 ∧ (5 : ZMod 6) * 4 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hm, stdAddChar6_zero, stdAddChar6_two, stdAddChar6_four]
  ring

private lemma idft_ones_zmod6_5 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) 5 = 0 := by
  rw [ZMod.invDFT_apply, sum_zmod6]
  have hm : (0 : ZMod 6) * 5 = 0 ∧ (1 : ZMod 6) * 5 = 5 ∧ (2 : ZMod 6) * 5 = 4 ∧
      (3 : ZMod 6) * 5 = 3 ∧ (4 : ZMod 6) * 5 = 2 ∧ (5 : ZMod 6) * 5 = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hm, stdAddChar6_zero, stdAddChar6_one, stdAddChar6_two,
    stdAddChar6_three, stdAddChar6_four, stdAddChar6_five]
  ring

/-- **Example 4.4**: `C_1 = 2 * Re(IDFT((1, 1, 1, 1, 1, 1)^T) * exp_1^T) = (IDFT2(6 • F_1))ᵀ`,
`conv(C_1) = diag(2, 1, -1, -2, -1, 1)`, and `comb(F_1) = ex44CombF1`. -/
theorem ex44_identities :
    (∀ r s : ZMod 6,
      ex44C1 r s =
        (2 : ℂ) * ((ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) r * ex44Exp1 s).re : ℂ)) ∧
    (idft2 ((6 : ℂ) • ex44F1))ᵀ = ex44C1 ∧
    convMat ex44C1 = ex44ConvC1 ∧
    combMat ex44F1 = ex44CombF1 := by
  have hC1_formula : ∀ r s : ZMod 6,
      ex44C1 r s =
        (2 : ℂ) * ((ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) r * ex44Exp1 s).re : ℂ) := by
    intro r s
    fin_cases r
    · have h0 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨0, by decide⟩ = 1 := idft_ones_zmod6_0
      rw [h0]
      fin_cases s <;>
        (dsimp only [ex44C1, ex44Exp1, ofRows6, row6, ZMod.val]; simp)
    · have h1 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨1, by decide⟩ = 0 := idft_ones_zmod6_1
      rw [h1]
      fin_cases s <;> (dsimp only [ex44C1, ofRows6, row6]; simp; rfl)
    · have h2 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨2, by decide⟩ = 0 := idft_ones_zmod6_2
      rw [h2]
      fin_cases s <;> (dsimp only [ex44C1, ofRows6, row6]; simp; rfl)
    · have h3 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨3, by decide⟩ = 0 := idft_ones_zmod6_3
      rw [h3]
      fin_cases s <;> (dsimp only [ex44C1, ofRows6, row6]; simp; rfl)
    · have h4 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨4, by decide⟩ = 0 := idft_ones_zmod6_4
      rw [h4]
      fin_cases s <;> (dsimp only [ex44C1, ofRows6, row6]; simp; rfl)
    · have h5 : ZMod.dft.symm (fun _ : ZMod 6 ↦ (1 : ℂ)) ⟨5, by decide⟩ = 0 := idft_ones_zmod6_5
      rw [h5]
      fin_cases s <;> (dsimp only [ex44C1, ofRows6, row6]; simp; rfl)
  have hC1_idft2 : (idft2 ((6 : ℂ) • ex44F1))ᵀ = ex44C1 := by
    have hk : (-(1 : ZMod 6)) ≠ 1 := by decide
    have hlem := (freqBandMask_general ex44F1 ex44_hasFourierConjSymm.1 hk).1
    rw [ex44_hasFourierConjSymm.2] at hlem
    have hf1 : ex44F1 1 = fun _ : ZMod 6 ↦ (1 : ℂ) := by
      ext j; fin_cases j <;> rfl
    have h6 : ((6 : ℂ) • ex44F1) = (((6 : ℕ) : ℂ) • ex44F1) := by norm_num
    rw [h6]
    ext r s
    rw [hlem r s, hf1, ex44_fourierExp_one, ← hC1_formula r s]
  exact ⟨hC1_formula, hC1_idft2, ex44_convMat_C1, ex44_combMat_F1⟩

end Example44

section Example46

private def row8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℂ) : ZMod 8 → ℂ :=
  fun c ↦ match c.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

private def ofRows8 (r0 r1 r2 r3 r4 r5 r6 r7 : ZMod 8 → ℂ) : Matrix (ZMod 8) (ZMod 8) ℂ :=
  fun r c ↦ match r.val with
    | 0 => r0 c | 1 => r1 c | 2 => r2 c | 3 => r3 c
    | 4 => r4 c | 5 => r5 c | 6 => r6 c | _ => r7 c

/-- Frequency-band row `f_0` in Example 4.6 (`N = 8`). -/
noncomputable def ex46f0 : ZMod 8 → ℂ :=
  row8 1 (2 + I) (3 - I) I 2 (-I) (3 + I) (2 - I)

/-- Frequency-band row `f_1` in Example 4.6 (`N = 8`). -/
noncomputable def ex46f1 : ZMod 8 → ℂ :=
  row8 (2 + 3 * I) 1 2 (-I) I 3 (-1 - I) (-1)

/-- Frequency-band row `f_2` in Example 4.6 (`N = 8`). -/
noncomputable def ex46f2 : ZMod 8 → ℂ :=
  row8 (-I) I 1 4 (-I) (2 + I) (2 + I) (-1)

/-- The `8 × 8` frequency-response matrix `F` in Example 4.6 (`N = 8`), with nonzero rows
`0, 1, 2, 6, 7` determined by `f_0, f_1, f_2` and Fourier conjugate symmetry. -/
noncomputable def ex46F : Matrix (ZMod 8) (ZMod 8) ℂ :=
  ofRows8
    (row8 1 (2 + I) (3 - I) I 2 (-I) (3 + I) (2 - I))
    (row8 (2 + 3 * I) 1 2 (-I) I 3 (-1 - I) (-1))
    (row8 (-I) I 1 4 (-I) (2 + I) (2 + I) (-1))
    (row8 0 0 0 0 0 0 0 0)
    (row8 0 0 0 0 0 0 0 0)
    (row8 0 0 0 0 0 0 0 0)
    (row8 I (-1) (2 - I) (2 - I) I 4 1 (-I))
    (row8 (2 - 3 * I) (-1) (-1 + I) 3 (-I) I 2 1)

/-- The `8 × 8` combination matrix `comb(F)` in Example 4.6 (`N = 8`). -/
noncomputable def ex46CombF : Matrix (ZMod 8) (ZMod 8) ℂ :=
  ofRows8
    (row8 1 (2 - 3 * I) I 0 0 0 (-I) (2 + 3 * I))
    (row8 1 (2 + I) (-1) (-1) 0 0 0 I)
    (row8 1 2 (3 - I) (-1 + I) (2 - I) 0 0 0)
    (row8 0 4 (-I) I 3 (2 - I) 0 0)
    (row8 0 0 (-I) I 2 (-I) I 0)
    (row8 0 0 0 (2 + I) 3 (-I) I 4)
    (row8 1 0 0 0 (2 + I) (-1 - I) (3 + I) 2)
    (row8 1 (-I) 0 0 0 (-1) (-1) (2 - I))

/-- The input signal `x = (1, -2, 3, 1, 1, 0, -2, 1)^T` in Example 4.6 (`N = 8`). -/
def ex46x : ZMod 8 → ℝ :=
  fun c ↦ match c.val with
    | 0 => 1 | 1 => -2 | 2 => 3 | 3 => 1
    | 4 => 1 | 5 => 0 | 6 => -2 | _ => 1

private lemma zmod8_val_eq (k : ZMod 8) :
    k.val = match k with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
      | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 5 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 7 := by
  fin_cases k <;> rfl

private lemma ex46_val_eq (i j : ZMod 8) :
    ex46F i j = match i.val with
      | 0 => row8 1 (2 + I) (3 - I) I 2 (-I) (3 + I) (2 - I) j
      | 1 => row8 (2 + 3 * I) 1 2 (-I) I 3 (-1 - I) (-1) j
      | 2 => row8 (-I) I 1 4 (-I) (2 + I) (2 + I) (-1) j
      | 3 => row8 0 0 0 0 0 0 0 0 j
      | 4 => row8 0 0 0 0 0 0 0 0 j
      | 5 => row8 0 0 0 0 0 0 0 0 j
      | 6 => row8 I (-1) (2 - I) (2 - I) I 4 1 (-I) j
      | _ => row8 (2 - 3 * I) (-1) (-1 + I) 3 (-I) I 2 1 j := by
  fin_cases i <;> rfl

private lemma ex46_row_symm_num (i i' : ZMod 8) (hi : -i = i')
    (h0 : ex46F i 0 = star (ex46F i' 0))
    (h1 : ex46F i 1 = star (ex46F i' 7))
    (h2 : ex46F i 2 = star (ex46F i' 6))
    (h3 : ex46F i 3 = star (ex46F i' 5))
    (h4 : ex46F i 4 = star (ex46F i' 4))
    (h5 : ex46F i 5 = star (ex46F i' 3))
    (h6 : ex46F i 6 = star (ex46F i' 2))
    (h7 : ex46F i 7 = star (ex46F i' 1))
    (j : ZMod 8) : ex46F i j = star (ex46F (-i) (-j)) := by
  rw [hi]
  fin_cases j <;> assumption

private lemma ex46_symm_r0 (j : ZMod 8) : ex46F 0 j = star (ex46F 0 (-j)) := by
  apply ex46_row_symm_num 0 0 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq, sub_eq_add_neg]

private lemma ex46_symm_r1 (j : ZMod 8) : ex46F 1 j = star (ex46F 7 (-j)) := by
  apply ex46_row_symm_num 1 7 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq, sub_eq_add_neg]

private lemma ex46_symm_r2 (j : ZMod 8) : ex46F 2 j = star (ex46F 6 (-j)) := by
  apply ex46_row_symm_num 2 6 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq, sub_eq_add_neg]

private lemma ex46_symm_r3 (j : ZMod 8) : ex46F 3 j = star (ex46F 5 (-j)) := by
  apply ex46_row_symm_num 3 5 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq]

private lemma ex46_symm_r4 (j : ZMod 8) : ex46F 4 j = star (ex46F 4 (-j)) := by
  apply ex46_row_symm_num 4 4 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq]

private lemma ex46_symm_r5 (j : ZMod 8) : ex46F 5 j = star (ex46F 3 (-j)) := by
  apply ex46_row_symm_num 5 3 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq]

private lemma ex46_symm_r6 (j : ZMod 8) : ex46F 6 j = star (ex46F 2 (-j)) := by
  apply ex46_row_symm_num 6 2 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq, sub_eq_add_neg]

private lemma ex46_symm_r7 (j : ZMod 8) : ex46F 7 j = star (ex46F 1 (-j)) := by
  apply ex46_row_symm_num 7 1 rfl <;> simp [ex46_val_eq, row8, zmod8_val_eq, sub_eq_add_neg]

/-- `ex46F` satisfies Fourier conjugate symmetry `F(i, j) = conj(F(-i, -j))`. -/
theorem ex46_hasFourierConjSymm : HasFourierConjSymm ex46F := by
  rw [hasFourierConjSymm_iff]
  intro i j
  fin_cases i
  · exact ex46_symm_r0 j
  · exact ex46_symm_r1 j
  · exact ex46_symm_r2 j
  · exact ex46_symm_r3 j
  · exact ex46_symm_r4 j
  · exact ex46_symm_r5 j
  · exact ex46_symm_r6 j
  · exact ex46_symm_r7 j

/-- **Example 4.6**: `comb(F) = ex46CombF`. -/
theorem ex46_combMat_F : combMat ex46F = ex46CombF := by
  ext i j
  rw [combMat_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- **Example 4.6**: exact frequency-band decomposition of `conv(C) x` into the `k = 0, 1, 2`
band responses (`N = 8`). -/
theorem ex46_convMat_decomp :
    convMat (idft2 (((8 : ℕ) : ℂ) • ex46F))ᵀ *ᵥ (fun i ↦ (ex46x i : ℂ)) =
      ZMod.dft.symm (ZMod.dft (fun i ↦ (ex46x i : ℂ)) * ex46f0) +
      (fun t ↦ (2 : ℂ) *
        ((ZMod.dft.symm (freqShift 1 (ZMod.dft fun i ↦ (ex46x i : ℂ)) * ex46f1) t).re : ℂ)) +
      (fun t ↦ (2 : ℂ) *
        ((ZMod.dft.symm (freqShift 2 (ZMod.dft fun i ↦ (ex46x i : ℂ)) * ex46f2) t).re : ℂ)) := by
  have hdecomp := convMat_mulVec_freqBand_decomp ex46F (fun i ↦ (ex46x i : ℂ))
  have hIcc : Finset.Icc 0 (8 / 2) = {0, 1, 2, 3, 4} := by decide
  rw [hIcc] at hdecomp
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton] at hdecomp
  have hF3 : freqBandMat ex46F (3 : ZMod 8) = 0 := by
    ext r c; rw [freqBandMat_apply]; fin_cases r <;> fin_cases c <;> rfl
  have hF4 : freqBandMat ex46F (4 : ZMod 8) = 0 := by
    ext r c; rw [freqBandMat_apply]; fin_cases r <;> fin_cases c <;> rfl
  have hidft0 : idft2 (0 : Matrix (ZMod 8) (ZMod 8) ℂ) = 0 := by
    ext r s; simp [idft2_apply]
  have h0 : convMat (idft2 (((8 : ℕ) : ℂ) • freqBandMat ex46F 0))ᵀ *ᵥ (fun i ↦ (ex46x i : ℂ)) =
      ZMod.dft.symm (ZMod.dft (fun i ↦ (ex46x i : ℂ)) * ex46f0) := by
    rw [convMat_freqBandMask_zero_mulVec]
    have hf0 : ex46F 0 = ex46f0 := by ext j; fin_cases j <;> rfl
    rw [hf0]
  have h1 : convMat (idft2 (((8 : ℕ) : ℂ) • freqBandMat ex46F 1))ᵀ *ᵥ (fun i ↦ (ex46x i : ℂ)) =
      fun t ↦ (2 : ℂ) *
        ((ZMod.dft.symm (freqShift 1 (ZMod.dft fun i ↦ (ex46x i : ℂ)) * ex46f1) t).re : ℂ) := by
    ext t
    rw [convMat_freqBandMask_general_mulVec ex46F ex46_hasFourierConjSymm
      (by decide : -(1 : ZMod 8) ≠ 1)]
    have hf1 : ex46F 1 = ex46f1 := by ext j; fin_cases j <;> rfl
    rw [hf1]
  have h2 : convMat (idft2 (((8 : ℕ) : ℂ) • freqBandMat ex46F 2))ᵀ *ᵥ (fun i ↦ (ex46x i : ℂ)) =
      fun t ↦ (2 : ℂ) *
        ((ZMod.dft.symm (freqShift 2 (ZMod.dft fun i ↦ (ex46x i : ℂ)) * ex46f2) t).re : ℂ) := by
    ext t
    rw [convMat_freqBandMask_general_mulVec ex46F ex46_hasFourierConjSymm
      (by decide : -(2 : ZMod 8) ≠ 2)]
    have hf2 : ex46F 2 = ex46f2 := by ext j; fin_cases j <;> rfl
    rw [hf2]
  have h3 : convMat (idft2 (((8 : ℕ) : ℂ) • freqBandMat ex46F (3 : ZMod 8)))ᵀ *ᵥ
      (fun i ↦ (ex46x i : ℂ)) = 0 := by
    rw [hF3, smul_zero, hidft0, transpose_zero, convMat_zero, zero_mulVec]
  have h4 : convMat (idft2 (((8 : ℕ) : ℂ) • freqBandMat ex46F (4 : ZMod 8)))ᵀ *ᵥ
      (fun i ↦ (ex46x i : ℂ)) = 0 := by
    rw [hF4, smul_zero, hidft0, transpose_zero, convMat_zero, zero_mulVec]
  have hc2 : ((2 : ℕ) : ZMod 8) = 2 := rfl
  have hc3 : ((3 : ℕ) : ZMod 8) = 3 := rfl
  have hc4 : ((4 : ℕ) : ZMod 8) = 4 := rfl
  rw [hdecomp, Nat.cast_zero, Nat.cast_one, hc2, hc3, hc4,
    h0, h1, h2, h3, h4, add_zero, add_zero, add_assoc]

end Example46

end Papers.arxiv_2503_11681
