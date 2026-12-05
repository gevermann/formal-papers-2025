module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.Rings
public import Papers.arxiv_2508_14674.DeterminantsCatalytic

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Arithmetic of `ℤ[ζ_8]` and `ℛ_8`, Residue Parities, and Smallest Denominator Exponents

This module develops the arithmetic of `ℤ[ζ_8]` and `ℛ_8 = ℤ[1/2, ζ_8]` needed to prove
Giles–Selinger's exact synthesis theorem (`thm:gsone` in Section 6) under standard Lean axioms:

* Explicit `ℤ`-basis `mkZ8 a b c d = a + b ζ_8 + c ζ_8^2 + d ζ_8^3` for `cycloInt 8`.
* The prime element `√2 = ζ_8 - ζ_8^3 ∈ ℤ[ζ_8]` (`sqrtTwoElem`) and its divisibility criterion
  `√2 ∣ mkZ8 a b c d ↔ 2 ∣ (a + c) ∧ 2 ∣ (b + d)`.
* The residue map `res8 : cycloInt 8 → Bool × Bool`, norm identity in `ℤ[√2]`, and parity laws.
* Smallest `√2`-denominator exponent `sdeVec8` for vectors in `ℛ_8^d`, unit-vector base case
  (`sdeVec8 = 0`), and parity invariants for `sdeVec8 ≥ 1`.

## Main definitions

* `Papers.arxiv_2508_14674.mkZ8`: element `a + b ζ_8 + c ζ_8^2 + d ζ_8^3` of `cycloInt 8`.
* `Papers.arxiv_2508_14674.zeta8Elem`, `Papers.arxiv_2508_14674.sqrtTwoElem`: `ζ_8` and `√2`
  in `cycloInt 8`.
* `Papers.arxiv_2508_14674.res8`: `Bool × Bool` residue modulo `√2` on `cycloInt 8`.
* `Papers.arxiv_2508_14674.sdeVec8`: smallest `√2`-denominator exponent of a vector in `ℛ_8^d`.

## Main results

* `sqrtTwoElem_dvd_mkZ8_iff`: `√2 ∣ mkZ8 a b c d ↔ 2 ∣ (a + c) ∧ 2 ∣ (b + d)`.
* `norm8_eq`: explicit norm formula in `ℤ[√2]` for elements of `ℤ[ζ_8]`.
* `sdeVec8_eq_zero_unit_vec`: unit vectors in `ℤ[ζ_8]^d` are `ζ_8^r e_j` (`0 ≤ r < 8`).
* `sdeVec8_pos_parity`: parity invariants of `res8` for unit vectors in `ℛ_8^d` with `sde ≥ 1`.
-/

public section

namespace Papers.arxiv_2508_14674

/-! ### `ℤ`-basis of `ℤ[ζ_8]` and `√2` -/

/-- `star (zeta 8) = -zeta 8 ^ 3`. -/
theorem star_zeta_eight : star (zeta 8) = -zeta 8 ^ 3 := by
  rw [conj_zeta_eq_inv (by norm_num)]
  symm
  apply eq_inv_of_mul_eq_one_left
  calc -zeta 8 ^ 3 * zeta 8 = -(zeta 8 ^ 4) := by ring
    _ = 1 := by rw [zeta_eight_pow_four]; ring

/-- `ζ_8 - ζ_8^3 = √2`. -/
theorem zeta_eight_sub_cube : zeta 8 - zeta 8 ^ 3 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h1 : zeta 8 = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hexp : zeta 8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
      rw [← pow_one (zeta 8), zeta_pow_eq_exp]
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    field_simp [hne]
    linear_combination (1 + Complex.I) * hsq
  have h2 : -zeta 8 ^ 3 = (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← star_zeta_eight, h1, star_div₀, star_add, star_one, RCLike.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  calc zeta 8 - zeta 8 ^ 3 = zeta 8 + (-zeta 8 ^ 3) := by ring
    _ = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) +
        (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by rw [h2, h1]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) := by field_simp [hne]; linear_combination -hsq

/-- Element `a + b ζ_8 + c ζ_8^2 + d ζ_8^3` of `ℤ[ζ_8]`. -/
noncomputable def mkZ8 (a b c d : ℤ) : cycloInt 8 :=
  ⟨(a : ℂ) + (b : ℂ) * zeta 8 + (c : ℂ) * zeta 8 ^ 2 + (d : ℂ) * zeta 8 ^ 3,
    add_mem (add_mem (add_mem (intCast_mem _ a)
      (mul_mem (intCast_mem _ b) (zeta_mem_cycloInt 8)))
      (mul_mem (intCast_mem _ c) (pow_mem (zeta_mem_cycloInt 8) 2)))
      (mul_mem (intCast_mem _ d) (pow_mem (zeta_mem_cycloInt 8) 3))⟩

/-- Underlying complex value of `mkZ8 a b c d`. -/
theorem mkZ8_coe (a b c d : ℤ) :
    (mkZ8 a b c d : ℂ) =
      (a : ℂ) + (b : ℂ) * zeta 8 + (c : ℂ) * zeta 8 ^ 2 + (d : ℂ) * zeta 8 ^ 3 := by
  rfl

/-- `ζ_8` as an element of `ℤ[ζ_8]`. -/
noncomputable def zeta8Elem : cycloInt 8 := mkZ8 0 1 0 0

/-- Underlying complex value of `zeta8Elem`. -/
theorem zeta8Elem_coe : (zeta8Elem : ℂ) = zeta 8 := by
  simp [zeta8Elem, mkZ8_coe]

/-- `√2 = ζ_8 - ζ_8^3` as an element of `ℤ[ζ_8]`. -/
noncomputable def sqrtTwoElem : cycloInt 8 := mkZ8 0 1 0 (-1)

/-- Underlying complex value of `sqrtTwoElem` is `√2`. -/
theorem sqrtTwoElem_coe : (sqrtTwoElem : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [sqrtTwoElem, mkZ8_coe]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg]
  calc (0 : ℂ) + (1 : ℂ) * zeta 8 + (0 : ℂ) * zeta 8 ^ 2 + (-1 : ℂ) * zeta 8 ^ 3
      = zeta 8 - zeta 8 ^ 3 := by ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) := zeta_eight_sub_cube

/-- `sqrtTwoElem ^ 2 = 2`. -/
theorem sqrtTwoElem_sq : sqrtTwoElem ^ 2 = 2 := by
  apply Subtype.ext
  push_cast
  rw [sqrtTwoElem_coe, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_cast

/-- `mkZ8 0 0 0 0 = 0`. -/
theorem mkZ8_zero : mkZ8 0 0 0 0 = 0 := by
  apply Subtype.ext; simp [mkZ8_coe]

/-- `mkZ8 1 0 0 0 = 1`. -/
theorem mkZ8_one : mkZ8 1 0 0 0 = 1 := by
  apply Subtype.ext; simp [mkZ8_coe]

/-- Addition in the `mkZ8` basis. -/
theorem mkZ8_add (a b c d a' b' c' d' : ℤ) :
    mkZ8 a b c d + mkZ8 a' b' c' d' = mkZ8 (a + a') (b + b') (c + c') (d + d') := by
  apply Subtype.ext; push_cast [mkZ8_coe]; ring

/-- Subtraction in the `mkZ8` basis. -/
theorem mkZ8_sub (a b c d a' b' c' d' : ℤ) :
    mkZ8 a b c d - mkZ8 a' b' c' d' = mkZ8 (a - a') (b - b') (c - c') (d - d') := by
  apply Subtype.ext; push_cast [mkZ8_coe]; ring

/-- Negation in the `mkZ8` basis. -/
theorem mkZ8_neg (a b c d : ℤ) :
    -mkZ8 a b c d = mkZ8 (-a) (-b) (-c) (-d) := by
  apply Subtype.ext; push_cast [mkZ8_coe]; ring

/-- Multiplication by `ζ_8` in the `mkZ8` basis. -/
theorem zeta8Elem_mul_mkZ8 (a b c d : ℤ) :
    zeta8Elem * mkZ8 a b c d = mkZ8 (-d) a b c := by
  apply Subtype.ext
  have h4 := zeta_eight_pow_four
  push_cast [zeta8Elem_coe, mkZ8_coe]
  linear_combination (d : ℂ) * h4

/-- Multiplication by `√2` in the `mkZ8` basis. -/
theorem sqrtTwoElem_mul_mkZ8 (a b c d : ℤ) :
    sqrtTwoElem * mkZ8 a b c d = mkZ8 (b - d) (a + c) (b + d) (c - a) := by
  apply Subtype.ext
  have h4 := zeta_eight_pow_four
  push_cast [sqrtTwoElem, mkZ8_coe]
  linear_combination ((d : ℂ) - (b : ℂ) - (c : ℂ) * zeta 8 - (d : ℂ) * zeta 8 ^ 2) * h4

/-- Complex conjugation in the `mkZ8` basis. -/
theorem star_mkZ8_coe (a b c d : ℤ) :
    star (mkZ8 a b c d : ℂ) = (mkZ8 a (-d) (-c) (-b) : ℂ) := by
  have h1 : star (zeta 8) = -zeta 8 ^ 3 := star_zeta_eight
  have h2 : star (zeta 8 ^ 2) = -zeta 8 ^ 2 := by
    rw [zeta_eight_sq, RCLike.star_def, Complex.conj_I]
  have h3 : star (zeta 8 ^ 3) = -zeta 8 := by
    rw [show zeta 8 ^ 3 = zeta 8 * zeta 8 ^ 2 by ring, star_mul, h1, h2]
    have h4 := zeta_eight_pow_four
    linear_combination zeta 8 * h4
  have hint : ∀ x : ℤ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [RCLike.star_def, map_intCast]
  rw [mkZ8_coe, mkZ8_coe]
  simp only [star_add, star_mul, hint, h1, h2, h3]
  push_cast
  ring

/-- Every `u ∈ cycloInt 8` has a unique representation `u = mkZ8 a b c d`. -/
theorem cycloInt8_existsUnique (u : cycloInt 8) :
    ∃! t : ℤ × ℤ × ℤ × ℤ, u = mkZ8 t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have htot : Nat.totient 8 = 4 := by decide
  obtain ⟨c, hc, huniq⟩ := cycloInt_basis_existsUnique (n := 8) (by norm_num) u.2
  let c4 : Fin 4 → ℤ := fun j => c (finCongr htot.symm j)
  have hsum : (u : ℂ) = (c4 0 : ℂ) + (c4 1 : ℂ) * zeta 8 +
      (c4 2 : ℂ) * zeta 8 ^ 2 + (c4 3 : ℂ) * zeta 8 ^ 3 := by
    rw [hc]
    have heq := Fintype.sum_equiv (finCongr htot)
      (fun j : Fin (Nat.totient 8) => (c j : ℂ) * zeta 8 ^ j.val)
      (fun j : Fin 4 => (c4 j : ℂ) * zeta 8 ^ j.val)
      (fun j => by simp [c4])
    rw [heq, Fin.sum_univ_four]
    simp [pow_zero, pow_one]
  refine ⟨(c4 0, c4 1, c4 2, c4 3), Subtype.ext hsum, ?_⟩
  rintro ⟨a, b, c', d⟩ h
  let f4 : Fin 4 → ℤ := ![a, b, c', d]
  let f : Fin (Nat.totient 8) → ℤ := fun j => f4 (finCongr htot j)
  have hf : (u : ℂ) = ∑ j : Fin (Nat.totient 8), (f j : ℂ) * zeta 8 ^ j.val := by
    rw [congrArg Subtype.val h, mkZ8_coe]
    have heq := Fintype.sum_equiv (finCongr htot)
      (fun j : Fin (Nat.totient 8) => (f j : ℂ) * zeta 8 ^ j.val)
      (fun j : Fin 4 => (f4 j : ℂ) * zeta 8 ^ j.val)
      (fun j => by simp [f])
    rw [heq, Fin.sum_univ_four]
    simp [f4, pow_zero, pow_one]
  have hfc : f = c := huniq f hf
  have h0 : a = c4 0 := by simpa [f, f4, c4] using congrFun hfc (finCongr htot.symm 0)
  have h1 : b = c4 1 := by simpa [f, f4, c4] using congrFun hfc (finCongr htot.symm 1)
  have h2 : c' = c4 2 := by simpa [f, f4, c4] using congrFun hfc (finCongr htot.symm 2)
  have h3 : d = c4 3 := by simpa [f, f4, c4] using congrFun hfc (finCongr htot.symm 3)
  simp [h0, h1, h2, h3]

/-- Uniqueness of coordinates in `mkZ8`. -/
theorem mkZ8_eq_iff {a b c d a' b' c' d' : ℤ} :
    mkZ8 a b c d = mkZ8 a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    have hu := (cycloInt8_existsUnique (mkZ8 a b c d)).unique
      (y₁ := (a, b, c, d)) (y₂ := (a', b', c', d')) rfl h
    simpa [Prod.mk.injEq] using hu
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Divisibility by `√2` in `ℤ[ζ_8]`: `√2 ∣ mkZ8 a b c d ↔ 2 ∣ (a + c) ∧ 2 ∣ (b + d)`. -/
theorem sqrtTwoElem_dvd_mkZ8_iff (a b c d : ℤ) :
    sqrtTwoElem ∣ mkZ8 a b c d ↔ 2 ∣ (a + c) ∧ 2 ∣ (b + d) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique w
    rcases t with ⟨p, q, r, s⟩
    dsimp only at hw
    rw [sqrtTwoElem_mul_mkZ8, mkZ8_eq_iff] at hw
    rcases hw with ⟨ha, hb, hc, hd⟩
    exact ⟨⟨q, by omega⟩, ⟨r, by omega⟩⟩
  · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    refine ⟨mkZ8 (b - r) q r (c - q), ?_⟩
    rw [sqrtTwoElem_mul_mkZ8, mkZ8_eq_iff]
    omega

/-! ### Norm in `ℤ[√2]` and residue map `res8` -/

/-- `√2` is irrational, so `p + q √2 = p' + q' √2` in `ℂ` implies `p = p'` and `q = q'`. -/
theorem quadSqrtTwo_repr_unique {p q p' q' : ℤ}
    (h : (p : ℂ) + (q : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) =
         (p' : ℂ) + (q' : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) :
    p = p' ∧ q = q' := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hq : q = q' := by
    by_contra hne
    have hsub : ((q : ℝ) - (q' : ℝ)) ≠ 0 := by
      have : ((q - q' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      simpa using this
    have hrat : Real.sqrt 2 = (((p' - p : ℤ) / (q - q' : ℤ) : ℚ) : ℝ) := by
      push_cast
      field_simp [hsub]
      linarith
    exact irrational_sqrt_two ⟨(p' - p : ℤ) / (q - q' : ℤ), hrat.symm⟩
  subst hq
  have hp : (p : ℝ) = (p' : ℝ) := by linarith
  exact ⟨by exact_mod_cast hp, rfl⟩

/-- Explicit norm of `mkZ8 a b c d`:
`star u * u = (a^2 + b^2 + c^2 + d^2) + (a b + b c + c d - d a) √2`. -/
theorem norm8_eq (a b c d : ℤ) :
    star (mkZ8 a b c d : ℂ) * (mkZ8 a b c d : ℂ) =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℂ) +
      ((a * b + b * c + c * d - d * a : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [star_mkZ8_coe, mkZ8_coe, mkZ8_coe, ← zeta_eight_sub_cube]
  have h4 := zeta_eight_pow_four
  push_cast
  linear_combination
    -(((d : ℂ) ^ 2 + (c : ℂ) ^ 2 + (b : ℂ) ^ 2) +
      ((b : ℂ) * c + c * d) * zeta 8 +
      ((b : ℂ) * d) * zeta 8 ^ 2) * h4

/-- `Bool × Bool` residue map on `ℤ[ζ_8]` capturing parity of `(a + c, b + d)`. -/
noncomputable def res8 (u : cycloInt 8) : Bool × Bool :=
  let t := (cycloInt8_existsUnique u).exists.choose
  (decide ((t.1 + t.2.2.1) % 2 ≠ 0), decide ((t.2.1 + t.2.2.2) % 2 ≠ 0))

/-- Evaluation of `res8` on `mkZ8 a b c d`. -/
theorem res8_mkZ8 (a b c d : ℤ) :
    res8 (mkZ8 a b c d) = (decide ((a + c) % 2 ≠ 0), decide ((b + d) % 2 ≠ 0)) := by
  unfold res8
  set t := (cycloInt8_existsUnique (mkZ8 a b c d)).exists.choose
  have ht : mkZ8 a b c d = mkZ8 t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    (cycloInt8_existsUnique (mkZ8 a b c d)).exists.choose_spec
  rcases mkZ8_eq_iff.mp ht with ⟨h1, h2, h3, h4⟩
  simp [h1, h2, h3, h4]

/-- `res8 u = (false, false)` iff `√2 ∣ u`. -/
theorem res8_eq_ff_iff (u : cycloInt 8) :
    res8 u = (false, false) ↔ sqrtTwoElem ∣ u := by
  obtain ⟨⟨a, b, c, d⟩, rfl, _⟩ := cycloInt8_existsUnique u
  rw [res8_mkZ8, sqrtTwoElem_dvd_mkZ8_iff, Prod.mk.injEq]
  simp only [decide_eq_false_iff_not, not_not]
  exact and_congr Int.dvd_iff_emod_eq_zero.symm Int.dvd_iff_emod_eq_zero.symm

/-- `res8 (-u) = res8 u`. -/
theorem res8_neg (u : cycloInt 8) : res8 (-u) = res8 u := by
  obtain ⟨⟨a, b, c, d⟩, rfl, _⟩ := cycloInt8_existsUnique u
  rw [mkZ8_neg, res8_mkZ8, res8_mkZ8]
  congr 1 <;> apply decide_eq_decide.mpr <;> omega

/-- Equal residues imply both `u + v` and `u - v` are divisible by `√2`. -/
theorem sqrtTwoElem_dvd_add_sub_of_res8_eq {u v : cycloInt 8} (h : res8 u = res8 v) :
    sqrtTwoElem ∣ (u + v) ∧ sqrtTwoElem ∣ (u - v) := by
  obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique u
  rcases t with ⟨a, b, c, d⟩
  obtain ⟨t', rfl, _⟩ := cycloInt8_existsUnique v
  rcases t' with ⟨a', b', c', d'⟩
  dsimp only at h ⊢
  rw [res8_mkZ8, res8_mkZ8, Prod.mk.injEq] at h
  have h1 : ((a + c) % 2 ≠ 0) ↔ ((a' + c') % 2 ≠ 0) := decide_eq_decide.mp h.1
  have h2 : ((b + d) % 2 ≠ 0) ↔ ((b' + d') % 2 ≠ 0) := decide_eq_decide.mp h.2
  rw [mkZ8_add, mkZ8_sub, sqrtTwoElem_dvd_mkZ8_iff, sqrtTwoElem_dvd_mkZ8_iff]
  have he1 : (a + c) % 2 = (a' + c') % 2 := by
    have := Int.emod_two_eq_zero_or_one (a + c)
    have := Int.emod_two_eq_zero_or_one (a' + c')
    omega
  have he2 : (b + d) % 2 = (b' + d') % 2 := by
    have := Int.emod_two_eq_zero_or_one (b + d)
    have := Int.emod_two_eq_zero_or_one (b' + d')
    omega
  refine ⟨⟨Int.dvd_iff_emod_eq_zero.mpr (by omega), Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩,
    ⟨Int.dvd_iff_emod_eq_zero.mpr (by omega), Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩⟩

/-- Multiplication by `ζ_8` swaps the two bits of `res8`. -/
theorem res8_zeta8Elem_mul (u : cycloInt 8) :
    res8 (zeta8Elem * u) = ((res8 u).2, (res8 u).1) := by
  obtain ⟨⟨a, b, c, d⟩, rfl, _⟩ := cycloInt8_existsUnique u
  rw [zeta8Elem_mul_mkZ8, res8_mkZ8, res8_mkZ8]
  simp only [Prod.mk.injEq, and_true]
  apply decide_eq_decide.mpr
  omega

/-- Multiplication by `ζ_8⁻¹ = -ζ_8^3` also swaps the two bits of `res8`. -/
theorem res8_star_zeta8Elem_mul (u : cycloInt 8) :
    res8 ((-zeta8Elem ^ 3) * u) = ((res8 u).2, (res8 u).1) := by
  have hmul : (-zeta8Elem ^ 3) * u = -(zeta8Elem * (zeta8Elem * (zeta8Elem * u))) := by ring
  rw [hmul, res8_neg, res8_zeta8Elem_mul, res8_zeta8Elem_mul, res8_zeta8Elem_mul]

/-- Parity of the integer part `a^2 + b^2 + c^2 + d^2` of the norm of `mkZ8 a b c d`. -/
theorem norm8_re_emod_two (a b c d : ℤ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 =
      if (res8 (mkZ8 a b c d)).1 != (res8 (mkZ8 a b c d)).2 then 1 else 0 := by
  rw [res8_mkZ8]
  have hsq : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    have h01 : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
    rcases h01 with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
  have ha := hsq a; have hb := hsq b; have hc := hsq c; have hd := hsq d
  by_cases h1 : (a + c) % 2 = 0 <;> by_cases h2 : (b + d) % 2 = 0 <;> simp [h1, h2] <;> omega

/-- Parity of the `√2`-part `a b + b c + c d - d a` of the norm of `mkZ8 a b c d`. -/
theorem norm8_im_emod_two (a b c d : ℤ) :
    (a * b + b * c + c * d - d * a) % 2 =
      if (res8 (mkZ8 a b c d)).1 && (res8 (mkZ8 a b c d)).2 then 1 else 0 := by
  rw [res8_mkZ8]
  have hid : a * b + b * c + c * d - d * a = (a + c) * (b + d) - 2 * (a * d) := by ring
  rw [hid, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, Int.mul_emod]
  have h01 : (a + c) % 2 = 0 ∨ (a + c) % 2 = 1 := Int.emod_two_eq_zero_or_one _
  have h02 : (b + d) % 2 = 0 ∨ (b + d) % 2 = 1 := Int.emod_two_eq_zero_or_one _
  rcases h01 with h1 | h1 <;> rcases h02 with h2 | h2 <;> simp [h1, h2]

/-! ### Mod-2 coordinate vector `mod2Vec8` and cyclic `ζ_8`-orbit matching -/

/-- The 4-bit mod-2 parity vector `(a % 2, b % 2, c % 2, d % 2)` of `u = mkZ8 a b c d`. -/
noncomputable def mod2Vec8 (u : cycloInt 8) : Bool × Bool × Bool × Bool :=
  let t := (cycloInt8_existsUnique u).exists.choose
  (decide (t.1 % 2 ≠ 0), decide (t.2.1 % 2 ≠ 0),
   decide (t.2.2.1 % 2 ≠ 0), decide (t.2.2.2 % 2 ≠ 0))

/-- Evaluation of `mod2Vec8` on `mkZ8 a b c d`. -/
theorem mod2Vec8_mkZ8 (a b c d : ℤ) :
    mod2Vec8 (mkZ8 a b c d) =
      (decide (a % 2 ≠ 0), decide (b % 2 ≠ 0), decide (c % 2 ≠ 0), decide (d % 2 ≠ 0)) := by
  unfold mod2Vec8
  set t := (cycloInt8_existsUnique (mkZ8 a b c d)).exists.choose
  have ht : mkZ8 a b c d = mkZ8 t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    (cycloInt8_existsUnique (mkZ8 a b c d)).exists.choose_spec
  rcases mkZ8_eq_iff.mp ht with ⟨h1, h2, h3, h4⟩
  simp [h1, h2, h3, h4]

/-- `res8 u` determined by `mod2Vec8 u`: `res8 u = (b₀ ^^ b₂, b₁ ^^ b₃)`. -/
theorem res8_of_mod2Vec8 (u : cycloInt 8) :
    res8 u = (xor (mod2Vec8 u).1 (mod2Vec8 u).2.2.1,
              xor (mod2Vec8 u).2.1 (mod2Vec8 u).2.2.2) := by
  obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique u
  rcases t with ⟨a, b, c, d⟩
  dsimp only
  rw [res8_mkZ8, mod2Vec8_mkZ8]
  have hac : (a + c) % 2 = (a % 2 + c % 2) % 2 := Int.add_emod a c 2
  have hbd : (b + d) % 2 = (b % 2 + d % 2) % 2 := Int.add_emod b d 2
  rw [hac, hbd]
  have ha := Int.emod_two_eq_zero_or_one a
  have hb := Int.emod_two_eq_zero_or_one b
  have hc := Int.emod_two_eq_zero_or_one c
  have hd := Int.emod_two_eq_zero_or_one d
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    rw [ha, hb, hc, hd] <;> decide

/-- Cyclic shift of `mod2Vec8` under multiplication by `ζ_8`. -/
theorem mod2Vec8_zeta8Elem_mul (u : cycloInt 8) :
    mod2Vec8 (zeta8Elem * u) =
      ((mod2Vec8 u).2.2.2, (mod2Vec8 u).1, (mod2Vec8 u).2.1, (mod2Vec8 u).2.2.1) := by
  obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique u
  rcases t with ⟨a, b, c, d⟩
  dsimp only
  rw [zeta8Elem_mul_mkZ8, mod2Vec8_mkZ8, mod2Vec8_mkZ8]
  simp only [Prod.mk.injEq, and_true]
  apply decide_eq_decide.mpr
  omega

/-- Equal `mod2Vec8` implies `2 ∣ (u + v)` and `2 ∣ (u - v)` in `ℤ[ζ_8]`, so `(u ± v) / √2` is
divisible by `√2` (has `res8 = (false, false)`). -/
theorem res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq {u v w₁ w₂ : cycloInt 8}
    (h : mod2Vec8 u = mod2Vec8 v) (h1 : sqrtTwoElem * w₁ = u + v)
    (h2 : sqrtTwoElem * w₂ = u - v) :
    res8 w₁ = (false, false) ∧ res8 w₂ = (false, false) := by
  obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique u
  rcases t with ⟨a, b, c, d⟩
  obtain ⟨t', rfl, _⟩ := cycloInt8_existsUnique v
  rcases t' with ⟨a', b', c', d'⟩
  dsimp only at h h1 h2 ⊢
  rw [mod2Vec8_mkZ8, mod2Vec8_mkZ8, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  have ha : (a % 2 ≠ 0) ↔ (a' % 2 ≠ 0) := decide_eq_decide.mp h.1
  have hb : (b % 2 ≠ 0) ↔ (b' % 2 ≠ 0) := decide_eq_decide.mp h.2.1
  have hc : (c % 2 ≠ 0) ↔ (c' % 2 ≠ 0) := decide_eq_decide.mp h.2.2.1
  have hd : (d % 2 ≠ 0) ↔ (d' % 2 ≠ 0) := decide_eq_decide.mp h.2.2.2
  have h2dvd : ∀ (p q r s : ℤ) (w : cycloInt 8),
      sqrtTwoElem * w = mkZ8 p q r s → 2 ∣ p → 2 ∣ q → 2 ∣ r → 2 ∣ s →
      res8 w = (false, false) := by
    intro p q r s w hw hp hq hr hs
    rw [res8_eq_ff_iff]
    rcases hp with ⟨p', rfl⟩; rcases hq with ⟨q', rfl⟩
    rcases hr with ⟨r', rfl⟩; rcases hs with ⟨s', rfl⟩
    have hmul : sqrtTwoElem * w = sqrtTwoElem * (sqrtTwoElem * mkZ8 p' q' r' s') := by
      rw [← mul_assoc, ← sq, sqrtTwoElem_sq, hw]
      apply Subtype.ext
      change (mkZ8 (2 * p') (2 * q') (2 * r') (2 * s') : ℂ) =
        ((2 : cycloInt 8) : ℂ) * (mkZ8 p' q' r' s' : ℂ)
      have h2 : ((2 : cycloInt 8) : ℂ) = (2 : ℂ) := rfl
      rw [h2, mkZ8_coe, mkZ8_coe]
      simp only [Int.cast_mul, Int.cast_ofNat]
      ring
    have hne : sqrtTwoElem ≠ 0 := fun h0 => by
      have := congrArg Subtype.val h0
      rw [sqrtTwoElem_coe] at this
      exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)) (Complex.ofReal_eq_zero.mp this)
    exact ⟨mkZ8 p' q' r' s', mul_left_cancel₀ hne hmul⟩
  rw [mkZ8_add] at h1
  rw [mkZ8_sub] at h2
  have heq : ∀ x y : ℤ, ((x % 2 ≠ 0) ↔ (y % 2 ≠ 0)) → (2 ∣ x + y ∧ 2 ∣ x - y) := fun x y hxy => by
    have := Int.emod_two_eq_zero_or_one x
    have := Int.emod_two_eq_zero_or_one y
    exact ⟨Int.dvd_iff_emod_eq_zero.mpr (by omega), Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩
  exact ⟨h2dvd _ _ _ _ w₁ h1 (heq a a' ha).1 (heq b b' hb).1 (heq c c' hc).1 (heq d d' hd).1,
    h2dvd _ _ _ _ w₂ h2 (heq a a' ha).2 (heq b b' hb).2 (heq c c' hc).2 (heq d d' hd).2⟩

/-- Complementary `mod2Vec8` (`u + v ≡ (1,1,1,1) mod 2`) implies `(u ± v) / √2` both have
`res8 = (true, true)`. -/
theorem res8_div_sqrtTwo_eq_tt_of_mod2Vec8_compl {u v w₁ w₂ : cycloInt 8}
    (h : mod2Vec8 v = (!(mod2Vec8 u).1, !(mod2Vec8 u).2.1,
                       !(mod2Vec8 u).2.2.1, !(mod2Vec8 u).2.2.2))
    (h1 : sqrtTwoElem * w₁ = u + v) (h2 : sqrtTwoElem * w₂ = u - v) :
    res8 w₁ = (true, true) ∧ res8 w₂ = (true, true) := by
  obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique u
  rcases t with ⟨a, b, c, d⟩
  obtain ⟨t', rfl, _⟩ := cycloInt8_existsUnique v
  rcases t' with ⟨a', b', c', d'⟩
  dsimp only at h h1 h2 ⊢
  rw [mod2Vec8_mkZ8, mod2Vec8_mkZ8, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  have hodd : ∀ (x y : ℤ), decide (y % 2 ≠ 0) = !decide (x % 2 ≠ 0) →
      (x + y) % 2 = 1 ∧ (x - y) % 2 = 1 := fun x y hxy => by
    have hx := Int.emod_two_eq_zero_or_one x
    have hy := Int.emod_two_eq_zero_or_one y
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] at hxy <;> omega
  have ha := hodd a a' h.1
  have hb := hodd b b' h.2.1
  have hc := hodd c c' h.2.2.1
  have hd := hodd d d' h.2.2.2
  have hstep : ∀ (p q r s : ℤ) (w : cycloInt 8), sqrtTwoElem * w = mkZ8 p q r s →
      p % 2 = 1 → q % 2 = 1 → r % 2 = 1 → s % 2 = 1 → res8 w = (true, true) := by
    intro p q r s w hw hp hq hr hs
    obtain ⟨t, rfl, _⟩ := cycloInt8_existsUnique w
    rcases t with ⟨p', q', r', s'⟩
    dsimp only at hw ⊢
    rw [sqrtTwoElem_mul_mkZ8, mkZ8_eq_iff] at hw
    rcases hw with ⟨h1', h2', h3', h4'⟩
    rw [res8_mkZ8, Prod.mk.injEq]
    constructor <;> apply decide_eq_true <;> omega
  rw [mkZ8_add] at h1
  rw [mkZ8_sub] at h2
  exact ⟨hstep _ _ _ _ w₁ h1 ha.1 hb.1 hc.1 hd.1, hstep _ _ _ _ w₂ h2 ha.2 hb.2 hc.2 hd.2⟩

/-- Any two elements with `res8 = (true, true)` lie in the same `ζ_8`-orbit mod 2. -/
theorem exists_zeta8_pow_mod2Vec8_eq_of_tt {u v : cycloInt 8}
    (hu : res8 u = (true, true)) (hv : res8 v = (true, true)) :
    ∃ ℓ : ℕ, ℓ < 4 ∧ mod2Vec8 (zeta8Elem ^ ℓ * v) = mod2Vec8 u := by
  have hu' := res8_of_mod2Vec8 u
  have hv' := res8_of_mod2Vec8 v
  rw [hu] at hu'; rw [hv] at hv'
  have hs0 : mod2Vec8 (zeta8Elem ^ 0 * v) = mod2Vec8 v := by simp
  have hs1 : mod2Vec8 (zeta8Elem ^ 1 * v) =
      ((mod2Vec8 v).2.2.2, (mod2Vec8 v).1, (mod2Vec8 v).2.1, (mod2Vec8 v).2.2.1) := by
    simpa using mod2Vec8_zeta8Elem_mul v
  have hs2 : mod2Vec8 (zeta8Elem ^ 2 * v) =
      ((mod2Vec8 v).2.2.1, (mod2Vec8 v).2.2.2, (mod2Vec8 v).1, (mod2Vec8 v).2.1) := by
    rw [pow_two, mul_assoc, mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul]
  have hs3 : mod2Vec8 (zeta8Elem ^ 3 * v) =
      ((mod2Vec8 v).2.1, (mod2Vec8 v).2.2.1, (mod2Vec8 v).2.2.2, (mod2Vec8 v).1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, mul_assoc, mul_assoc,
      mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul]
  rcases hmu : mod2Vec8 u with ⟨a, b, c, d⟩
  rcases hmv : mod2Vec8 v with ⟨a', b', c', d'⟩
  rw [hmu] at hu'; rw [hmv] at hv'
  rw [hmv] at hs0 hs1 hs2 hs3
  cases a <;> cases b <;> cases c <;> cases d <;> simp at hu'
  all_goals
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> simp at hv'
  all_goals
    first
    | (refine ⟨0, by norm_num, Eq.trans hs0 ?_⟩; decide)
    | (refine ⟨1, by norm_num, Eq.trans hs1 ?_⟩; decide)
    | (refine ⟨2, by norm_num, Eq.trans hs2 ?_⟩; decide)
    | (refine ⟨3, by norm_num, Eq.trans hs3 ?_⟩; decide)

/-- Any two elements with `res8 ∈ {(true, false), (false, true)}` can be aligned by some `ζ_8^ℓ`
(`ℓ < 4`) so that `mod2Vec8 (ζ_8^ℓ * v)` equals either `mod2Vec8 u` or its bitwise complement. -/
theorem exists_zeta8_pow_mod2Vec8_of_tf_ft {u v : cycloInt 8}
    (hu : res8 u = (true, false) ∨ res8 u = (false, true))
    (hv : res8 v = (true, false) ∨ res8 v = (false, true)) :
    ∃ ℓ : ℕ, ℓ < 4 ∧
      (mod2Vec8 (zeta8Elem ^ ℓ * v) = mod2Vec8 u ∨
       mod2Vec8 (zeta8Elem ^ ℓ * v) =
         (!(mod2Vec8 u).1, !(mod2Vec8 u).2.1, !(mod2Vec8 u).2.2.1, !(mod2Vec8 u).2.2.2)) := by
  have hu' := res8_of_mod2Vec8 u
  have hv' := res8_of_mod2Vec8 v
  have hs0 : mod2Vec8 (zeta8Elem ^ 0 * v) = mod2Vec8 v := by simp
  have hs1 : mod2Vec8 (zeta8Elem ^ 1 * v) =
      ((mod2Vec8 v).2.2.2, (mod2Vec8 v).1, (mod2Vec8 v).2.1, (mod2Vec8 v).2.2.1) := by
    simpa using mod2Vec8_zeta8Elem_mul v
  have hs2 : mod2Vec8 (zeta8Elem ^ 2 * v) =
      ((mod2Vec8 v).2.2.1, (mod2Vec8 v).2.2.2, (mod2Vec8 v).1, (mod2Vec8 v).2.1) := by
    rw [pow_two, mul_assoc, mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul]
  have hs3 : mod2Vec8 (zeta8Elem ^ 3 * v) =
      ((mod2Vec8 v).2.1, (mod2Vec8 v).2.2.1, (mod2Vec8 v).2.2.2, (mod2Vec8 v).1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, mul_assoc, mul_assoc,
      mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul, mod2Vec8_zeta8Elem_mul]
  rcases hmu : mod2Vec8 u with ⟨a, b, c, d⟩
  rcases hmv : mod2Vec8 v with ⟨a', b', c', d'⟩
  rw [hmu] at hu'; rw [hmv] at hv'
  rw [hmv] at hs0 hs1 hs2 hs3
  rw [hu'] at hu; rw [hv'] at hv
  cases a <;> cases b <;> cases c <;> cases d <;> simp at hu
  all_goals
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> simp at hv
  all_goals
    first
    | (refine ⟨0, by norm_num, Or.inl (Eq.trans hs0 ?_)⟩; decide)
    | (refine ⟨1, by norm_num, Or.inl (Eq.trans hs1 ?_)⟩; decide)
    | (refine ⟨2, by norm_num, Or.inl (Eq.trans hs2 ?_)⟩; decide)
    | (refine ⟨3, by norm_num, Or.inl (Eq.trans hs3 ?_)⟩; decide)
    | (refine ⟨0, by norm_num, Or.inr (Eq.trans hs0 ?_)⟩; decide)
    | (refine ⟨1, by norm_num, Or.inr (Eq.trans hs1 ?_)⟩; decide)
    | (refine ⟨2, by norm_num, Or.inr (Eq.trans hs2 ?_)⟩; decide)
    | (refine ⟨3, by norm_num, Or.inr (Eq.trans hs3 ?_)⟩; decide)

/-! ### Smallest `√2`-denominator exponent `sdeVec8` -/

/-- Every `u ∈ ℛ_8` is cleared into `ℤ[ζ_8]` by some power of `√2`. -/
theorem exists_sqrtTwo_pow_mul_mem_cycloInt8 {u : ℂ} (hu : u ∈ ringR 8) :
    ∃ k : ℕ, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * u ∈ cycloInt 8 := by
  rcases (mem_ringR_iff_div_two_pow u).mp hu with ⟨v, hv, l, rfl⟩
  refine ⟨2 * l, ?_⟩
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ (2 * l) = (2 : ℂ) ^ l := by
    rw [pow_mul, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  rw [hsq, mul_div_cancel₀ _ hne]
  exact hv

/-- Every vector `v ∈ ℛ_8^d` has a common `√2`-power denominator clearing all entries into
`ℤ[ζ_8]`. -/
theorem exists_sqrtTwo_pow_vec_mem_cycloInt8 {d : ℕ} {v : Fin d → ℂ}
    (hv : ∀ i, v i ∈ ringR 8) :
    ∃ k : ℕ, ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8 := by
  have hex : ∀ i : Fin d, ∃ k : ℕ, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8 :=
    fun i => exists_sqrtTwo_pow_mul_mem_cycloInt8 (hv i)
  choose f hf using hex
  let K := Finset.univ.sup f
  refine ⟨K, fun i => ?_⟩
  have hle : f i ≤ K := Finset.le_sup (Finset.mem_univ i)
  have hpow : ((Real.sqrt 2 : ℝ) : ℂ) ^ K * v i =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ (K - f i) * (((Real.sqrt 2 : ℝ) : ℂ) ^ (f i) * v i) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have hmem : ((Real.sqrt 2 : ℝ) : ℂ) ^ (K - f i) ∈ cycloInt 8 := by
    rw [← sqrtTwoElem_coe]; exact pow_mem sqrtTwoElem.2 _
  rw [hpow]
  exact mul_mem hmem (hf i)

/-- Smallest `√2`-denominator exponent `sdeVec8 v hv` of a vector `v ∈ ℛ_8^d`. -/
noncomputable def sdeVec8 {d : ℕ} (v : Fin d → ℂ) (hv : ∀ i, v i ∈ ringR 8) : ℕ := by
  classical exact Nat.find (exists_sqrtTwo_pow_vec_mem_cycloInt8 hv)

/-- `(√2)^(sdeVec8 v hv) * v i ∈ ℤ[ζ_8]` for all `i`. -/
theorem sdeVec8_spec {d : ℕ} (v : Fin d → ℂ) (hv : ∀ i, v i ∈ ringR 8) (i : Fin d) :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ sdeVec8 v hv * v i ∈ cycloInt 8 := by
  classical exact Nat.find_spec (exists_sqrtTwo_pow_vec_mem_cycloInt8 hv) i

/-- `sdeVec8 v hv ≤ k` whenever `(√2)^k * v i ∈ ℤ[ζ_8]` for all `i`. -/
theorem sdeVec8_le {d : ℕ} (v : Fin d → ℂ) (hv : ∀ i, v i ∈ ringR 8) {k : ℕ}
    (hk : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8) :
    sdeVec8 v hv ≤ k := by
  classical exact Nat.find_min' (exists_sqrtTwo_pow_vec_mem_cycloInt8 hv) hk

/-- If `(√2)^k * v` is divisible entrywise by `√2` in `ℤ[ζ_8]` with `k ≥ 1`, then
`sdeVec8 v hv ≤ k - 1`. -/
theorem sdeVec8_le_pred_of_dvd {d : ℕ} (v : Fin d → ℂ) (hv : ∀ i, v i ∈ ringR 8)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8)
    (hdvd : ∀ i, sqrtTwoElem ∣ (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i, hk i⟩ : cycloInt 8)) :
    sdeVec8 v hv ≤ k - 1 := by
  apply sdeVec8_le
  intro i
  rcases hdvd i with ⟨w, hw⟩
  have hval := congrArg Subtype.val hw
  push_cast [sqrtTwoElem_coe] at hval
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) ^ (k - 1) * v i) =
      ((Real.sqrt 2 : ℝ) : ℂ) * (w : ℂ) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
    exact hval
  have heq : ((Real.sqrt 2 : ℝ) : ℂ) ^ (k - 1) * v i = (w : ℂ) :=
    mul_left_cancel₀ hne hmul
  rw [heq]
  exact w.2

/-- Helper: if `∑ j : Fin d, (a j)^2 + (b j)^2 + (c j)^2 + (d' j)^2 = 1`, then exactly one index
and one of the 4 coordinates is `±1` while all others are `0`. -/
private theorem sum_four_sq_eq_one {d : ℕ} {a b c e : Fin d → ℤ}
    (h : ∑ j : Fin d, (a j ^ 2 + b j ^ 2 + c j ^ 2 + e j ^ 2) = 1) :
    ∃ j₀ : Fin d,
      ((a j₀ ^ 2 + b j₀ ^ 2 + c j₀ ^ 2 + e j₀ ^ 2 = 1) ∧
        ∀ j, j ≠ j₀ → a j = 0 ∧ b j = 0 ∧ c j = 0 ∧ e j = 0) := by
  have hnn : ∀ j : Fin d, 0 ≤ a j ^ 2 + b j ^ 2 + c j ^ 2 + e j ^ 2 := fun j => by positivity
  have hex : ∃ j₀ : Fin d, a j₀ ^ 2 + b j₀ ^ 2 + c j₀ ^ 2 + e j₀ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at h
  rcases hex with ⟨j₀, hj₀⟩
  have hle1 : a j₀ ^ 2 + b j₀ ^ 2 + c j₀ ^ 2 + e j₀ ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀)
  have hge1 : 1 ≤ a j₀ ^ 2 + b j₀ ^ 2 + c j₀ ^ 2 + e j₀ ^ 2 := by
    have := hnn j₀; omega
  have heq1 : a j₀ ^ 2 + b j₀ ^ 2 + c j₀ ^ 2 + e j₀ ^ 2 = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase j₀, (a j ^ 2 + b j ^ 2 + c j ^ 2 + e j ^ 2) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j => a j ^ 2 + b j ^ 2 + c j ^ 2 + e j ^ 2) (Finset.mem_univ j₀)
    omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hrest
  refine ⟨j₀, heq1, fun j hne => ?_⟩
  have hj0 := hzero j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  have h1 := sq_nonneg (a j); have h2 := sq_nonneg (b j)
  have h3 := sq_nonneg (c j); have h4 := sq_nonneg (e j)
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Base case (`sde = 0`): a unit vector `v ∈ ℤ[ζ_8]^d` has the form `ζ_8^r • e_{j₀}` for some
`j₀ : Fin d` and `r < 8`. -/
theorem sdeVec8_eq_zero_unit_vec {d : ℕ} {v : Fin d → ℂ} (hunit : IsUnitVec v)
    (hv : ∀ i, v i ∈ ringR 8) (hsde : sdeVec8 v hv = 0) :
    ∃ (j₀ : Fin d) (r : ℕ), r < 8 ∧ ∀ i, v i = if i = j₀ then zeta 8 ^ r else 0 := by
  have hv_int : ∀ i, v i ∈ cycloInt 8 := fun i => by
    have h := sdeVec8_spec v hv i
    rw [hsde, pow_zero, one_mul] at h
    exact h
  have hcoords : ∀ i, ∃ t : ℤ × ℤ × ℤ × ℤ, (⟨v i, hv_int i⟩ : cycloInt 8) =
      mkZ8 t.1 t.2.1 t.2.2.1 t.2.2.2 := fun i => (cycloInt8_existsUnique _).exists
  choose t ht using hcoords
  let a (i : Fin d) : ℤ := (t i).1
  let b (i : Fin d) : ℤ := (t i).2.1
  let c (i : Fin d) : ℤ := (t i).2.2.1
  let e (i : Fin d) : ℤ := (t i).2.2.2
  have hv_eq : ∀ i, v i = (mkZ8 (a i) (b i) (c i) (e i) : ℂ) := fun i =>
    congrArg Subtype.val (ht i)
  have hsum_norm : (((∑ i : Fin d, (a i ^ 2 + b i ^ 2 + c i ^ 2 + e i ^ 2)) : ℤ) : ℂ) +
      (((∑ i : Fin d, (a i * b i + b i * c i + c i * e i - e i * a i)) : ℤ) : ℂ) *
        ((Real.sqrt 2 : ℝ) : ℂ) = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hu := isUnitVec_iff.mp hunit
    simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Int.cast_one, Int.cast_zero,
      zero_mul, add_zero]
    rw [← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv_eq i, norm8_eq]
  have hsum_sq : ∑ i : Fin d, (a i ^ 2 + b i ^ 2 + c i ^ 2 + e i ^ 2) = 1 :=
    (quadSqrtTwo_repr_unique hsum_norm).1
  obtain ⟨j₀, hj₀, hother⟩ := sum_four_sq_eq_one hsum_sq
  have h4 := zeta_eight_pow_four
  have hsingle : ∃ r : ℕ, r < 8 ∧ (mkZ8 (a j₀) (b j₀) (c j₀) (e j₀) : ℂ) = zeta 8 ^ r := by
    have hsq_cases : ∀ x : ℤ, x ^ 2 ≤ 1 → x = -1 ∨ x = 0 ∨ x = 1 := fun x hx => by
      have hle : x ≤ 1 := by nlinarith
      have hge : -1 ≤ x := by nlinarith
      omega
    have h1 := sq_nonneg (a j₀); have h2 := sq_nonneg (b j₀)
    have h3 := sq_nonneg (c j₀); have h5 := sq_nonneg (e j₀)
    have ha := hsq_cases (a j₀) (by linarith)
    have hb := hsq_cases (b j₀) (by linarith)
    have hc := hsq_cases (c j₀) (by linarith)
    have he := hsq_cases (e j₀) (by linarith)
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      rcases hc with hc | hc | hc <;> rcases he with he | he | he <;>
      simp only [ha, hb, hc, he] at hj₀ <;> norm_num at hj₀
    all_goals
      first
      | (refine ⟨0, by norm_num, ?_⟩; rw [mkZ8_coe, ha, hb, hc, he]; simp; done)
      | (refine ⟨1, by norm_num, ?_⟩; rw [mkZ8_coe, ha, hb, hc, he]; simp; done)
      | (refine ⟨2, by norm_num, ?_⟩; rw [mkZ8_coe, ha, hb, hc, he]; simp; done)
      | (refine ⟨3, by norm_num, ?_⟩; rw [mkZ8_coe, ha, hb, hc, he]; simp; done)
      | (refine ⟨4, by norm_num, ?_⟩; rw [mkZ8_coe, ha, hb, hc, he, h4]; simp; done)
      | (refine ⟨5, by norm_num, ?_⟩
         rw [mkZ8_coe, ha, hb, hc, he, show zeta 8 ^ 5 = zeta 8 ^ 4 * zeta 8 by ring, h4]
         simp; done)
      | (refine ⟨6, by norm_num, ?_⟩
         rw [mkZ8_coe, ha, hb, hc, he, show zeta 8 ^ 6 = zeta 8 ^ 4 * zeta 8 ^ 2 by ring, h4]
         simp; done)
      | (refine ⟨7, by norm_num, ?_⟩
         rw [mkZ8_coe, ha, hb, hc, he, show zeta 8 ^ 7 = zeta 8 ^ 4 * zeta 8 ^ 3 by ring, h4]
         simp)
  rcases hsingle with ⟨r, hr, hr_eq⟩
  refine ⟨j₀, r, hr, fun i => ?_⟩
  by_cases hi : i = j₀
  · subst hi; simp [hv_eq i, hr_eq]
  · obtain ⟨ha0, hb0, hc0, he0⟩ := hother i hi
    simp [hi, hv_eq i, ha0, hb0, hc0, he0, mkZ8_coe]

/-- Parity invariants of `res8` on the cleared vector `w = (√2)^k • v` for any unit vector
`v ∈ ℛ_8^d` with `k ≥ 1`:
1. The number of coordinates with `res8 (w i) = (true, true)` is even.
2. The number of coordinates with `res8 (w i) ∈ {(true, false), (false, true)}` is even. -/
theorem res8_parity_of_unit_vec {d : ℕ} {v : Fin d → ℂ} (hunit : IsUnitVec v)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8) :
    let w : Fin d → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i, hk i⟩
    Even (Finset.univ.filter fun i : Fin d => res8 (w i) = (true, true)).card ∧
    Even (Finset.univ.filter fun i : Fin d =>
      res8 (w i) = (true, false) ∨ res8 (w i) = (false, true)).card := by
  intro w
  have hcoords : ∀ i, ∃ t : ℤ × ℤ × ℤ × ℤ, w i = mkZ8 t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    fun i => (cycloInt8_existsUnique (w i)).exists
  choose t ht using hcoords
  let a (i : Fin d) : ℤ := (t i).1
  let b (i : Fin d) : ℤ := (t i).2.1
  let c (i : Fin d) : ℤ := (t i).2.2.1
  let e (i : Fin d) : ℤ := (t i).2.2.2
  have hw_eq : ∀ i, w i = mkZ8 (a i) (b i) (c i) (e i) := ht
  have hnorm_sum : ∑ i : Fin d, star (w i : ℂ) * (w i : ℂ) = ((2 ^ k : ℤ) : ℂ) := by
    have hu := isUnitVec_iff.mp hunit
    have hpow : star (((Real.sqrt 2 : ℝ) : ℂ) ^ k) * ((Real.sqrt 2 : ℝ) : ℂ) ^ k =
        ((2 ^ k : ℤ) : ℂ) := by
      rw [star_pow, RCLike.star_def, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_cast
    calc ∑ i : Fin d, star (w i : ℂ) * (w i : ℂ)
        = ∑ i : Fin d, (star (((Real.sqrt 2 : ℝ) : ℂ) ^ k) * ((Real.sqrt 2 : ℝ) : ℂ) ^ k) *
            (star (v i) * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change star (((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i) * (((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i) = _
          rw [star_mul]; ring
      _ = ((2 ^ k : ℤ) : ℂ) * ∑ i : Fin d, star (v i) * v i := by rw [hpow, ← Finset.mul_sum]
      _ = ((2 ^ k : ℤ) : ℂ) := by rw [hu, mul_one]
  have hpair : (((∑ i : Fin d, (a i ^ 2 + b i ^ 2 + c i ^ 2 + e i ^ 2)) : ℤ) : ℂ) +
      (((∑ i : Fin d, (a i * b i + b i * c i + c i * e i - e i * a i)) : ℤ) : ℂ) *
        ((Real.sqrt 2 : ℝ) : ℂ) = ((2 ^ k : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Int.cast_zero, zero_mul,
      add_zero]
    rw [← hnorm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw_eq i, norm8_eq]
  obtain ⟨hre_sum, him_sum⟩ := quadSqrtTwo_repr_unique hpair
  have hsum_mod : ∀ (f : Fin d → ℤ) (P : Fin d → Prop) [DecidablePred P],
      (∀ i, f i % 2 = if P i then 1 else 0) →
      (∑ i : Fin d, f i) % 2 = ((Finset.univ.filter P).card : ℤ) % 2 := by
    intro f P _ hf
    have h1 : (∑ i : Fin d, f i) % 2 = (∑ i : Fin d, f i % 2) % 2 := by
      rw [Finset.sum_int_mod]
    rw [h1]
    simp_rw [hf]
    rw [Finset.sum_boole]
  constructor
  · have hmod := hsum_mod (fun i => a i * b i + b i * c i + c i * e i - e i * a i)
      (fun i => res8 (w i) = (true, true)) (fun i => by
        rw [norm8_im_emod_two, ← hw_eq i]
        cases h : res8 (w i) with
        | mk x y => cases x <;> cases y <;> simp)
    rw [him_sum] at hmod
    have hcard_mod : (Finset.univ.filter fun i : Fin d => res8 (w i) = (true, true)).card % 2 = 0 :=
      by omega
    exact Nat.even_iff.mpr hcard_mod
  · have hmod := hsum_mod (fun i => a i ^ 2 + b i ^ 2 + c i ^ 2 + e i ^ 2)
      (fun i => res8 (w i) = (true, false) ∨ res8 (w i) = (false, true)) (fun i => by
        rw [norm8_re_emod_two, ← hw_eq i]
        cases h : res8 (w i) with
        | mk x y => cases x <;> cases y <;> simp)
    rw [hre_sum] at hmod
    have h2k_even : ((2 : ℤ) ^ k) % 2 = 0 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]
      omega
    have hcard_mod : (Finset.univ.filter fun i : Fin d =>
        res8 (w i) = (true, false) ∨ res8 (w i) = (false, true)).card % 2 = 0 := by omega
    exact Nat.even_iff.mpr hcard_mod

end Papers.arxiv_2508_14674

end
