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
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The Ring `ℤ[ζ_{12}]`, Quotients, and Norm Residues

This module formalizes Section 2.2 (`ssec:ztwelve`) of Linh Dinh & Neil J. Ross,
*Contributions to the Theory of Clifford-Cyclotomic Circuits* (`arXiv:2508.14674`).

## Main definitions

* `Papers.arxiv_2508_14674.delta12`: the prime cyclotomic integer `δ = 1 + ζ_{12}^3 = 1 + i`.
* `Papers.arxiv_2508_14674.delta12Elem`: `δ` as an element of `cycloInt 12`.
* `Papers.arxiv_2508_14674.lde`, `ldeVec`, `ldeMat`: least denominator exponents with respect
  to `δ` for elements, vectors, and matrices over `ℛ_{12}`.
* `Papers.arxiv_2508_14674.CongrMod`: congruence modulo an element of `ℤ[ζ_{12}]`.

## Main results

* `two_eq_delta12_sq_mul_neg_I`: prime factorization `2 = δ^2 (-i)` (`eq:factortwo`).
* `prime_delta12`: `δ` is prime in `ℤ[ζ_{12}]`.
* `prop_12thquotient_mod_two`, `prop_12thquotient_mod_delta`: Proposition `prop:12thquotient`.
* `norm12_eq`: norm formula `eq:norm12` in `ℤ[√3]`.
* `lem_res_part1`, `lem_res_part2`, `lem_res_part3`, `lem_res_part3_of_not_dvd_delta`,
  `lem_res_part3_counterexample`: Lemma `lem:res` (including counterexample at `u = δ, v = 0`
  and the exact sharp repair `2 ∣ u ↔ 2 ∣ v`).
-/

public section

namespace Papers.arxiv_2508_14674

/-! ### Basis representation of `ℤ[ζ_{12}]` and the prime element `δ = 1 + ζ_{12}^3` -/

/-- The cyclotomic integer `δ = 1 + ζ_{12}^3 = 1 + i ∈ ℂ` (Section 2.2, line 315). -/
noncomputable def delta12 : ℂ := 1 + zeta 12 ^ 3

/-- `delta12 = 1 + Complex.I`. -/
theorem delta12_eq_one_add_I : delta12 = 1 + Complex.I := by
  rw [delta12, zeta_twelve_pow_three]

/-- `delta12 ∈ cycloInt 12`. -/
theorem delta12_mem_cycloInt : delta12 ∈ cycloInt 12 :=
  add_mem (one_mem _) (pow_mem (zeta_mem_cycloInt 12) 3)

/-- `δ` as an element of the ring `ℤ[ζ_{12}]`. -/
@[expose] noncomputable def delta12Elem : cycloInt 12 := ⟨delta12, delta12_mem_cycloInt⟩

/-- Coercion of `delta12Elem` to `ℂ`. -/
theorem delta12Elem_coe : (delta12Elem : ℂ) = delta12 := rfl

/-- `ζ_{12}` as an element of `ℤ[ζ_{12}]`. -/
@[expose] noncomputable def zeta12Elem : cycloInt 12 := ⟨zeta 12, zeta_mem_cycloInt 12⟩

/-- Coercion of `zeta12Elem` to `ℂ`. -/
theorem zeta12Elem_coe : (zeta12Elem : ℂ) = zeta 12 := rfl

/-- `√3` as an element of `ℤ[ζ_{12}]`. -/
noncomputable def sqrtThreeElem : cycloInt 12 :=
  ⟨((Real.sqrt 3 : ℝ) : ℂ), quadSqrtThree_le_cycloInt_twelve sqrt_three_mem_quadSqrtThree⟩

/-- `delta12 ≠ 0`. -/
theorem delta12_ne_zero : delta12 ≠ 0 := by
  rw [delta12_eq_one_add_I]
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `2 = δ^2 * (-i)` in `ℂ` (`eq:factortwo`). -/
theorem two_eq_delta12_sq_mul_neg_I : (2 : ℂ) = delta12 ^ 2 * (-Complex.I) := by
  rw [delta12_eq_one_add_I]
  have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_sq]
      _ = 2 * Complex.I := by ring
  rw [hsq]
  calc (2 : ℂ) = -2 * (-1) := by ring
    _ = -2 * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]
    _ = 2 * Complex.I * -Complex.I := by ring

/-- `star δ * δ = 2`. -/
theorem star_delta12_mul_delta12 : star delta12 * delta12 = 2 := by
  rw [delta12_eq_one_add_I, RCLike.star_def, map_add, map_one, Complex.conj_I]
  calc (1 + -Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
    _ = 1 - (-1) := by rw [Complex.I_sq]
    _ = 2 := by norm_num

/-- `delta12Elem ∣ 2` in `ℤ[ζ_{12}]`. -/
theorem delta12Elem_dvd_two : delta12Elem ∣ (2 : cycloInt 12) := by
  refine ⟨delta12Elem * (-zeta12Elem ^ 3), ?_⟩
  apply Subtype.ext
  change (2 : ℂ) = delta12 * (delta12 * -(zeta 12 ^ 3))
  rw [zeta_twelve_pow_three]
  calc (2 : ℂ) = delta12 ^ 2 * (-Complex.I) := two_eq_delta12_sq_mul_neg_I
    _ = delta12 * (delta12 * -Complex.I) := by ring

/-- Unique `ℤ`-basis representation of `ℤ[ζ_{12}]`: every `u ∈ ℤ[ζ_{12}]` is uniquely
`a + b ζ_{12} + c ζ_{12}^2 + d ζ_{12}^3` with `a, b, c, d ∈ ℤ`. -/
theorem cycloInt12_basis_existsUnique {u : ℂ} (hu : u ∈ cycloInt 12) :
    ∃! t : ℤ × ℤ × ℤ × ℤ,
      u = (t.1 : ℂ) + (t.2.1 : ℂ) * zeta 12 +
          (t.2.2.1 : ℂ) * zeta 12 ^ 2 + (t.2.2.2 : ℂ) * zeta 12 ^ 3 := by
  have h12 : (12 : ℕ) ≠ 0 := by norm_num
  have htot : Nat.totient 12 = 4 := by decide
  let e : Fin 4 ≃ Fin (Nat.totient 12) := (finCongr htot).symm
  rcases cycloInt_basis_existsUnique h12 hu with ⟨c, hc, huniq⟩
  let toTuple (f : Fin (Nat.totient 12) → ℤ) : ℤ × ℤ × ℤ × ℤ :=
    (f (e 0), f (e 1), f (e 2), f (e 3))
  have hsum_eq : ∀ f : Fin (Nat.totient 12) → ℤ,
      ∑ j : Fin (Nat.totient 12), (f j : ℂ) * zeta 12 ^ j.val =
      (f (e 0) : ℂ) + (f (e 1) : ℂ) * zeta 12 +
      (f (e 2) : ℂ) * zeta 12 ^ 2 + (f (e 3) : ℂ) * zeta 12 ^ 3 := by
    intro f
    have h1 : ∑ j : Fin (Nat.totient 12), (f j : ℂ) * zeta 12 ^ j.val =
        ∑ i : Fin 4, (f (e i) : ℂ) * zeta 12 ^ i.val := by
      symm
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [e]
    rw [h1, Fin.sum_univ_four]
    simp [pow_zero, pow_one]
  refine ⟨toTuple c, by simpa [toTuple] using hc.trans (hsum_eq c), ?_⟩
  rintro ⟨a, b, c', d⟩ h
  let f : Fin (Nat.totient 12) → ℤ := fun j =>
    match e.symm j with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c'
    | ⟨3, _⟩ => d
  have hf : u = ∑ j : Fin (Nat.totient 12), (f j : ℂ) * zeta 12 ^ j.val := by
    rw [hsum_eq f]
    simpa [f] using h
  have hfc := huniq f hf
  have h0 := congrFun hfc (e 0)
  have h1 := congrFun hfc (e 1)
  have h2 := congrFun hfc (e 2)
  have h3 := congrFun hfc (e 3)
  simp only [f, Equiv.symm_apply_apply] at h0 h1 h2 h3
  ext <;> simpa [toTuple] using (by assumption)

/-- Uniqueness of coordinates `(a, b, c, d) ∈ ℤ^4` for `a + b ζ_{12} + c ζ_{12}^2 + d ζ_{12}^3`. -/
theorem cycloInt12_coords_unique {a b c d a' b' c' d' : ℤ}
    (h : (a : ℂ) + (b : ℂ) * zeta 12 + (c : ℂ) * zeta 12 ^ 2 + (d : ℂ) * zeta 12 ^ 3 =
         (a' : ℂ) + (b' : ℂ) * zeta 12 + (c' : ℂ) * zeta 12 ^ 2 + (d' : ℂ) * zeta 12 ^ 3) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hu : (a : ℂ) + (b : ℂ) * zeta 12 + (c : ℂ) * zeta 12 ^ 2 + (d : ℂ) * zeta 12 ^ 3 ∈
      cycloInt 12 :=
    add_mem (add_mem (add_mem (intCast_mem _ a)
      (mul_mem (intCast_mem _ b) (zeta_mem_cycloInt 12)))
      (mul_mem (intCast_mem _ c) (pow_mem (zeta_mem_cycloInt 12) 2)))
      (mul_mem (intCast_mem _ d) (pow_mem (zeta_mem_cycloInt 12) 3))
  have heq : ((a, b, c, d) : ℤ × ℤ × ℤ × ℤ) = (a', b', c', d') :=
    (cycloInt12_basis_existsUnique hu).unique rfl h
  exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq,
    congrArg (fun p => p.2.2.1) heq, congrArg (fun p => p.2.2.2) heq⟩

/-- Convenience constructor `a + b ζ_{12} + c ζ_{12}^2 + d ζ_{12}^3` in `ℤ[ζ_{12}]`. -/
noncomputable def mkZ12 (a b c d : ℤ) : cycloInt 12 :=
  (a : cycloInt 12) + (b : cycloInt 12) * zeta12Elem +
    (c : cycloInt 12) * zeta12Elem ^ 2 + (d : cycloInt 12) * zeta12Elem ^ 3

/-- Value of `mkZ12 a b c d` in `ℂ`. -/
@[simp]
theorem mkZ12_coe (a b c d : ℤ) :
    (mkZ12 a b c d : ℂ) =
      (a : ℂ) + (b : ℂ) * zeta 12 + (c : ℂ) * zeta 12 ^ 2 + (d : ℂ) * zeta 12 ^ 3 := by
  simp [mkZ12, zeta12Elem]

/-- Subtraction of `mkZ12` elements is coordinatewise. -/
theorem mkZ12_sub (a b c d a' b' c' d' : ℤ) :
    mkZ12 a b c d - mkZ12 a' b' c' d' = mkZ12 (a - a') (b - b') (c - c') (d - d') := by
  apply Subtype.ext
  change (mkZ12 a b c d : ℂ) - (mkZ12 a' b' c' d' : ℂ) = _
  simp only [mkZ12_coe, Int.cast_sub]
  ring

/-- `mkZ12` is surjective onto `cycloInt 12`. -/
theorem exists_mkZ12 (u : cycloInt 12) : ∃ a b c d : ℤ, u = mkZ12 a b c d := by
  rcases (cycloInt12_basis_existsUnique u.2).exists with ⟨⟨a, b, c, d⟩, h⟩
  exact ⟨a, b, c, d, Subtype.ext (by simpa using h)⟩

/-- Product of two elements `mkZ12` in `ℤ[ζ_{12}]`. -/
theorem mkZ12_mul (a b c d a' b' c' d' : ℤ) :
    mkZ12 a b c d * mkZ12 a' b' c' d' =
      mkZ12 (a * a' - b * d' - c * c' - d * b' - d * d')
            (a * b' + b * a' - c * d' - d * c')
            (a * c' + b * b' + c * a' + b * d' + c * c' + d * b')
            (a * d' + b * c' + c * b' + d * a' + c * d' + d * c') := by
  apply Subtype.ext
  simp only [Subring.coe_mul, mkZ12_coe, Int.cast_add, Int.cast_sub, Int.cast_mul]
  have h4 := zeta_twelve_cyclotomic
  have h4' : zeta 12 ^ 4 = zeta 12 ^ 2 - 1 := by linear_combination h4
  have h5 : zeta 12 ^ 5 = zeta 12 ^ 3 - zeta 12 := by
    calc zeta 12 ^ 5 = zeta 12 * zeta 12 ^ 4 := by ring
      _ = zeta 12 * (zeta 12 ^ 2 - 1) := by rw [h4']
      _ = zeta 12 ^ 3 - zeta 12 := by ring
  have h6 := zeta_twelve_pow_six
  calc ((a : ℂ) + b * zeta 12 + c * zeta 12 ^ 2 + d * zeta 12 ^ 3) *
        ((a' : ℂ) + b' * zeta 12 + c' * zeta 12 ^ 2 + d' * zeta 12 ^ 3)
      = (a * a' : ℂ) + (a * b' + b * a') * zeta 12 +
        (a * c' + b * b' + c * a') * zeta 12 ^ 2 +
        (a * d' + b * c' + c * b' + d * a') * zeta 12 ^ 3 +
        (b * d' + c * c' + d * b') * zeta 12 ^ 4 +
        (c * d' + d * c') * zeta 12 ^ 5 +
        (d * d') * zeta 12 ^ 6 := by ring
    _ = _ := by rw [h4', h5, h6]; ring

/-- Divisibility by `2` in `ℤ[ζ_{12}]` is equivalent to all 4 integer coordinates being even. -/
theorem two_dvd_mkZ12_iff (a b c d : ℤ) :
    (2 : cycloInt 12) ∣ mkZ12 a b c d ↔ 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  have h2coe : ((2 : cycloInt 12) : ℂ) = 2 := rfl
  constructor
  · rintro ⟨q, hq⟩
    rcases exists_mkZ12 q with ⟨a', b', c', d', rfl⟩
    have hval := congrArg Subtype.val hq
    simp only [Subring.coe_mul, h2coe, mkZ12_coe] at hval
    have hval' : (a : ℂ) + b * zeta 12 + c * zeta 12 ^ 2 + d * zeta 12 ^ 3 =
        ((2 * a' : ℤ) : ℂ) + ((2 * b' : ℤ) : ℂ) * zeta 12 +
        ((2 * c' : ℤ) : ℂ) * zeta 12 ^ 2 + ((2 * d' : ℤ) : ℂ) * zeta 12 ^ 3 := by
      push_cast; linear_combination hval
    rcases cycloInt12_coords_unique hval' with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨dvd_mul_right 2 _, dvd_mul_right 2 _, dvd_mul_right 2 _, dvd_mul_right 2 _⟩
  · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩
    refine ⟨mkZ12 a' b' c' d', ?_⟩
    apply Subtype.ext
    simp only [Subring.coe_mul, h2coe, mkZ12_coe, Int.cast_mul, Int.cast_ofNat]
    ring

/-- Divisibility by `δ` in `ℤ[ζ_{12}]` is equivalent to `2 ∣ a + c + d ∧ 2 ∣ b + c`. -/
theorem delta12Elem_dvd_mkZ12_iff (a b c d : ℤ) :
    delta12Elem ∣ mkZ12 a b c d ↔ 2 ∣ (a + c + d) ∧ 2 ∣ (b + c) := by
  have hδ : delta12Elem = mkZ12 1 0 0 1 := by
    apply Subtype.ext; simp [delta12Elem, delta12]
  constructor
  · rintro ⟨q, hq⟩
    rcases exists_mkZ12 q with ⟨x, y, z, w, rfl⟩
    rw [hδ, mkZ12_mul] at hq
    have hval := congrArg Subtype.val hq
    simp only [mkZ12_coe] at hval
    rcases cycloInt12_coords_unique hval with ⟨ha, hb, hc, hd⟩
    refine ⟨⟨x + z, by omega⟩, ⟨y, by omega⟩⟩
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    let y : ℤ := k₂
    let z : ℤ := c - k₂
    let x : ℤ := k₁ - z
    let w : ℤ := d - k₁
    refine ⟨mkZ12 x y z w, ?_⟩
    rw [hδ, mkZ12_mul]
    congr 1 <;> omega

/-- `δ` is a prime element in `ℤ[ζ_{12}]` (Section 2.2, line 316). -/
theorem prime_delta12 : Prime delta12Elem := by
  have hne : delta12Elem ≠ 0 := fun h => delta12_ne_zero (congrArg Subtype.val h)
  have hnu : ¬ IsUnit delta12Elem := by
    intro hu
    have h1 : delta12Elem ∣ mkZ12 1 0 0 0 := by
      have : mkZ12 1 0 0 0 = 1 := by apply Subtype.ext; simp
      rw [this]; exact hu.dvd
    have := (delta12Elem_dvd_mkZ12_iff 1 0 0 0).mp h1
    omega
  refine ⟨hne, hnu, ?_⟩
  intro u v huv
  rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
  rcases exists_mkZ12 v with ⟨a', b', c', d', rfl⟩
  rw [mkZ12_mul, delta12Elem_dvd_mkZ12_iff] at huv
  rw [delta12Elem_dvd_mkZ12_iff, delta12Elem_dvd_mkZ12_iff]
  rcases huv with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hprod1 : 2 ∣ ((a + c + d) * (a' + c' + d') + (b + c) * (b' + c')) := by
    refine ⟨k₁ + c * c' + d * d', ?_⟩
    linarith
  have hprod2 : 2 ∣ ((a + c + d) * (b' + c') + (b + c) * (a' + c' + d') + (b + c) * (b' + c')) := by
    refine ⟨k₂ + b * c' + c * b' + c * c' + c * d' + d * c', ?_⟩
    linarith
  set x₁ := (a + c + d) % 2
  set y₁ := (b + c) % 2
  set x₂ := (a' + c' + d') % 2
  set y₂ := (b' + c') % 2
  have hx₁ : x₁ = 0 ∨ x₁ = 1 := by omega
  have hy₁ : y₁ = 0 ∨ y₁ = 1 := by omega
  have hx₂ : x₂ = 0 ∨ x₂ = 1 := by omega
  have hy₂ : y₂ = 0 ∨ y₂ = 1 := by omega
  have hm1 : (x₁ * x₂ + y₁ * y₂) % 2 = 0 := by
    have h0 := Int.emod_eq_zero_of_dvd hprod1
    have hmod : ((a + c + d) * (a' + c' + d') + (b + c) * (b' + c')) % 2 =
        (x₁ * x₂ + y₁ * y₂) % 2 := by
      simp only [x₁, y₁, x₂, y₂, Int.add_emod, Int.mul_emod, Int.emod_emod]
    omega
  have hm2 : (x₁ * y₂ + y₁ * x₂ + y₁ * y₂) % 2 = 0 := by
    have h0 := Int.emod_eq_zero_of_dvd hprod2
    have hmod : ((a + c + d) * (b' + c') + (b + c) * (a' + c' + d') + (b + c) * (b' + c')) % 2 =
        (x₁ * y₂ + y₁ * x₂ + y₁ * y₂) % 2 := by
      simp only [x₁, y₁, x₂, y₂, Int.add_emod, Int.mul_emod, Int.emod_emod]
    omega
  rcases hx₁ with h | h <;> rcases hy₁ with h' | h'
  · left; exact ⟨Int.dvd_of_emod_eq_zero h, Int.dvd_of_emod_eq_zero h'⟩
  · right
    rcases hx₂ with h2 | h2 <;> rcases hy₂ with h2' | h2'
    · exact ⟨Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h2'⟩
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
    · rw [h, h', h2, h2'] at hm2; norm_num at hm2
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
  · right
    rcases hx₂ with h2 | h2 <;> rcases hy₂ with h2' | h2'
    · exact ⟨Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h2'⟩
    · rw [h, h', h2, h2'] at hm2; norm_num at hm2
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
  · right
    rcases hx₂ with h2 | h2 <;> rcases hy₂ with h2' | h2'
    · exact ⟨Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h2'⟩
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
    · rw [h, h', h2, h2'] at hm1; norm_num at hm1
    · rw [h, h', h2, h2'] at hm2; norm_num at hm2

/-! ### Least denominator exponent (`lde`) over `ℛ_{12}` -/

/-- Every `u ∈ ℛ_{12}` admits `ℓ ∈ ℕ` such that `δ^ℓ * u ∈ ℤ[ζ_{12}]`. -/
theorem exists_delta12_pow_mul_mem {u : ℂ} (hu : u ∈ ringR 12) :
    ∃ l : ℕ, delta12 ^ l * u ∈ cycloInt 12 := by
  rcases (mem_ringR_iff_div_two_pow u).mp hu with ⟨v, hv, k, rfl⟩
  refine ⟨2 * k, ?_⟩
  have h2 : delta12 ^ (2 * k) * (v / (2 : ℂ) ^ k) = v * Complex.I ^ k := by
    have hsq : delta12 ^ 2 = 2 * Complex.I := by
      rw [delta12_eq_one_add_I]
      calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
        _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_sq]
        _ = 2 * Complex.I := by ring
    rw [pow_mul, hsq, mul_pow]
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h2k]
  rw [h2]
  have hI_mem : Complex.I ∈ cycloInt 12 := by
    rw [← zeta_twelve_pow_three]; exact pow_mem (zeta_mem_cycloInt 12) 3
  exact mul_mem hv (pow_mem hI_mem k)

/-- Every finite family of elements in `ℛ_{12}` admits a common `ℓ ∈ ℕ` clearing denominators. -/
theorem exists_delta12_pow_mul_mem_vec {ι : Type*} [Finite ι] {v : ι → ℂ}
    (hv : ∀ j, v j ∈ ringR 12) :
    ∃ l : ℕ, ∀ j, delta12 ^ l * v j ∈ cycloInt 12 := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  choose f hf using fun j => exists_delta12_pow_mul_mem (hv j)
  refine ⟨Finset.univ.sup f, fun j => ?_⟩
  have hle : f j ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ j)
  have hpow : delta12 ^ (Finset.univ.sup f) * v j =
      delta12 ^ (Finset.univ.sup f - f j) * (delta12 ^ (f j) * v j) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact mul_mem (pow_mem delta12_mem_cycloInt _) (hf j)

/-- Least denominator exponent `lde(u)` of `u ∈ ℛ_{12}` with respect to `δ` (Section 2.2). -/
noncomputable def lde (u : ℂ) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, delta12 ^ l * u ∈ cycloInt 12 then Nat.find h else 0

/-- Least denominator exponent `lde(v)` of a vector `v : Fin m → ℂ` over `ℛ_{12}`. -/
noncomputable def ldeVec {m : ℕ} (v : Fin m → ℂ) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, ∀ j, delta12 ^ l * v j ∈ cycloInt 12 then Nat.find h else 0

/-- Least denominator exponent `lde(M)` of a matrix `M : Matrix (Fin m) (Fin n) ℂ` over `ℛ_{12}`. -/
noncomputable def ldeMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, ∀ i j, delta12 ^ l * M i j ∈ cycloInt 12 then Nat.find h else 0

/-- `δ^(lde u) * u ∈ ℤ[ζ_{12}]` whenever `u ∈ ℛ_{12}`. -/
theorem delta12_pow_lde_mul_mem {u : ℂ} (hu : u ∈ ringR 12) :
    delta12 ^ lde u * u ∈ cycloInt 12 := by
  classical
  have hex := exists_delta12_pow_mul_mem hu
  simp only [lde, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- `lde u ≤ k` whenever `δ^k * u ∈ ℤ[ζ_{12}]`. -/
theorem lde_le_of_mem {u : ℂ} {k : ℕ} (hk : delta12 ^ k * u ∈ cycloInt 12) :
    lde u ≤ k := by
  classical
  have hex : ∃ l : ℕ, delta12 ^ l * u ∈ cycloInt 12 := ⟨k, hk⟩
  simp only [lde, hex, ↓reduceDIte]
  exact Nat.find_min' hex hk

/-- `δ^(ldeVec v) * v j ∈ ℤ[ζ_{12}]` for every coordinate `j`. -/
theorem delta12_pow_ldeVec_mul_mem {m : ℕ} {v : Fin m → ℂ} (hv : ∀ j, v j ∈ ringR 12) (j : Fin m) :
    delta12 ^ ldeVec v * v j ∈ cycloInt 12 := by
  classical
  have hex := exists_delta12_pow_mul_mem_vec hv
  simp only [ldeVec, hex, ↓reduceDIte]
  exact Nat.find_spec hex j

/-- `ldeVec v ≤ k` whenever `∀ j, δ^k * v j ∈ ℤ[ζ_{12}]`. -/
theorem ldeVec_le_of_mem {m : ℕ} {v : Fin m → ℂ} {k : ℕ}
    (hk : ∀ j, delta12 ^ k * v j ∈ cycloInt 12) :
    ldeVec v ≤ k := by
  classical
  have hex : ∃ l : ℕ, ∀ j, delta12 ^ l * v j ∈ cycloInt 12 := ⟨k, hk⟩
  simp only [ldeVec, hex, ↓reduceDIte]
  exact Nat.find_min' hex hk

/-- `ldeVec v = 0` iff every coordinate of `v` lies in `ℤ[ζ_{12}]` (for `v` over `ℛ_{12}`). -/
theorem ldeVec_eq_zero_iff {m : ℕ} {v : Fin m → ℂ} (hv : ∀ j, v j ∈ ringR 12) :
    ldeVec v = 0 ↔ ∀ j, v j ∈ cycloInt 12 := by
  constructor
  · intro h0 j
    have hm := delta12_pow_ldeVec_mul_mem hv j
    rw [h0, pow_zero, one_mul] at hm
    exact hm
  · intro hint
    have hle : ldeVec v ≤ 0 := ldeVec_le_of_mem fun j => by simpa using hint j
    omega

/-! ### Proposition `prop:12thquotient`: Quotients `ℤ[ζ_{12}]/(2)` and `ℤ[ζ_{12}]/(δ)` -/

/-- Congruence modulo `d` in `ℤ[ζ_{12}]`: `u ≡_d v` iff `d ∣ (u - v)`. -/
@[expose] def CongrMod (d u v : cycloInt 12) : Prop := d ∣ (u - v)

/-- Characterization of `CongrMod d u v` via divisibility of `u - v`. -/
theorem congrMod_iff {d u v : cycloInt 12} : CongrMod d u v ↔ d ∣ (u - v) := Iff.rfl

/-- Characterization of `CongrMod d u 0` via divisibility of `u`. -/
theorem congrMod_zero_iff {d u : cycloInt 12} : CongrMod d u 0 ↔ d ∣ u := by
  rw [congrMod_iff, sub_zero]

/-- `CongrMod d` is reflexive. -/
theorem congrMod_refl (d u : cycloInt 12) : CongrMod d u u := by
  simp [CongrMod]

/-- `CongrMod d` is symmetric. -/
theorem congrMod_symm {d u v : cycloInt 12} (h : CongrMod d u v) : CongrMod d v u := by
  rw [CongrMod, ← neg_sub]
  exact dvd_neg.mpr h

/-- `CongrMod d` is transitive. -/
theorem congrMod_trans {d u v w : cycloInt 12} (h₁ : CongrMod d u v) (h₂ : CongrMod d v w) :
    CongrMod d u w := by
  have : u - w = (u - v) + (v - w) := by ring
  rw [CongrMod, this]
  exact dvd_add h₁ h₂

/-- Section 2.2, Proposition `prop:12thquotient` (part 1): the quotient `ℤ[ζ_{12}]/(2)` consists
precisely of the 16 distinct residue classes of `a_0 + a_1 ζ_{12} + a_2 ζ_{12}^2 + a_3 ζ_{12}^3`
with `a_0, a_1, a_2, a_3 ∈ {0, 1}`. -/
theorem prop_12thquotient_mod_two :
    let π := Ideal.Quotient.mk (Ideal.span ({(2 : cycloInt 12)} : Set (cycloInt 12)))
    (∀ q : cycloInt 12 ⧸ Ideal.span ({(2 : cycloInt 12)} : Set (cycloInt 12)),
      ∃! t : Bool × Bool × Bool × Bool,
        q = π (mkZ12 (if t.1 then 1 else 0) (if t.2.1 then 1 else 0)
                     (if t.2.2.1 then 1 else 0) (if t.2.2.2 then 1 else 0))) := by
  intro π q
  rcases Ideal.Quotient.mk_surjective q with ⟨u, rfl⟩
  rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
  let b₀ : Bool := decide (a % 2 = 1)
  let b₁ : Bool := decide (b % 2 = 1)
  let b₂ : Bool := decide (c % 2 = 1)
  let b₃ : Bool := decide (d % 2 = 1)
  have hmod_sub : ∀ x : ℤ, 2 ∣ (x - if decide (x % 2 = 1) then 1 else 0) := by
    intro x
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with h | h <;> simp [h] <;> omega
  have hpi_eq : π (mkZ12 a b c d) =
      π (mkZ12 (if b₀ then 1 else 0) (if b₁ then 1 else 0)
               (if b₂ then 1 else 0) (if b₃ then 1 else 0)) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, mkZ12_sub, two_dvd_mkZ12_iff]
    exact ⟨hmod_sub a, hmod_sub b, hmod_sub c, hmod_sub d⟩
  refine ⟨(b₀, b₁, b₂, b₃), hpi_eq, ?_⟩
  rintro ⟨c₀, c₁, c₂, c₃⟩ hc
  have heq : π (mkZ12 (if c₀ then 1 else 0) (if c₁ then 1 else 0)
      (if c₂ then 1 else 0) (if c₃ then 1 else 0)) =
      π (mkZ12 (if b₀ then 1 else 0) (if b₁ then 1 else 0)
      (if b₂ then 1 else 0) (if b₃ then 1 else 0)) := hc.symm.trans hpi_eq
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, mkZ12_sub, two_dvd_mkZ12_iff] at heq
  rcases heq with ⟨h0, h1, h2, h3⟩
  have hbool : ∀ x y : Bool, (2 : ℤ) ∣ ((if x then 1 else 0) - if y then 1 else 0) → x = y := by
    intro x y hxy; cases x <;> cases y <;> simp at hxy ⊢
  exact Prod.ext (hbool c₀ b₀ h0)
    (Prod.ext (hbool c₁ b₁ h1) (Prod.ext (hbool c₂ b₂ h2) (hbool c₃ b₃ h3)))

/-- Section 2.2, Proposition `prop:12thquotient` (part 2): the quotient `ℤ[ζ_{12}]/(δ)` consists
precisely of the 4 distinct residue classes `{0, 1, ζ_{12}, ζ_{12}^2}`. -/
theorem prop_12thquotient_mod_delta :
    let π := Ideal.Quotient.mk (Ideal.span ({delta12Elem} : Set (cycloInt 12)))
    (∀ q : cycloInt 12 ⧸ Ideal.span ({delta12Elem} : Set (cycloInt 12)),
      q = π 0 ∨ q = π 1 ∨ q = π zeta12Elem ∨ q = π (zeta12Elem ^ 2)) ∧
    Pairwise (fun x y : Fin 4 =>
      π (![0, 1, zeta12Elem, zeta12Elem ^ 2] x) ≠ π (![0, 1, zeta12Elem, zeta12Elem ^ 2] y)) := by
  intro π
  have hmk0 : (0 : cycloInt 12) = mkZ12 0 0 0 0 := Subtype.ext (by simp)
  have hmk1 : (1 : cycloInt 12) = mkZ12 1 0 0 0 := Subtype.ext (by simp)
  have hmkz : zeta12Elem = mkZ12 0 1 0 0 := Subtype.ext (by simp [zeta12Elem])
  have hmkz2 : zeta12Elem ^ 2 = mkZ12 0 0 1 0 := Subtype.ext (by simp [zeta12Elem])
  constructor
  · intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨u, rfl⟩
    rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
    have h1 : (a + c + d) % 2 = 0 ∨ (a + c + d) % 2 = 1 := by omega
    have h2 : (b + c) % 2 = 0 ∨ (b + c) % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hmk0, mkZ12_sub, delta12Elem_dvd_mkZ12_iff]
      omega
    · right; right; left
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hmkz, mkZ12_sub, delta12Elem_dvd_mkZ12_iff]
      omega
    · right; left
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hmk1, mkZ12_sub, delta12Elem_dvd_mkZ12_iff]
      omega
    · right; right; right
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hmkz2, mkZ12_sub, delta12Elem_dvd_mkZ12_iff]
      omega
  · intro i j hij heq
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    have hnot : ∀ a b c d : ℤ, ¬ (2 ∣ a + c + d ∧ 2 ∣ b + c) → ¬ delta12Elem ∣ mkZ12 a b c d :=
      fun a b c d h h' => h ((delta12Elem_dvd_mkZ12_iff a b c d).mp h')
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk, ne_eq,
      not_true_eq_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, zero_sub, dvd_neg] at hij heq
    · exact hnot 1 0 0 0 (by omega) (hmk1 ▸ heq)
    · exact hnot 0 1 0 0 (by omega) (hmkz ▸ heq)
    · exact hnot 0 0 1 0 (by omega) (hmkz2 ▸ heq)
    · exact hnot 1 0 0 0 (by omega) (hmk1 ▸ heq)
    · exact hnot 1 (-1) 0 0 (by omega) (by rw [hmk1, hmkz, mkZ12_sub] at heq; exact heq)
    · exact hnot 1 0 (-1) 0 (by omega) (by rw [hmk1, hmkz2, mkZ12_sub] at heq; exact heq)
    · exact hnot 0 1 0 0 (by omega) (hmkz ▸ heq)
    · exact hnot (-1) 1 0 0 (by omega) (by rw [hmkz, hmk1, mkZ12_sub] at heq; exact heq)
    · exact hnot 0 1 (-1) 0 (by omega) (by rw [hmkz2, hmkz, mkZ12_sub] at heq; exact heq)
    · exact hnot 0 0 1 0 (by omega) (hmkz2 ▸ heq)
    · exact hnot (-1) 0 1 0 (by omega) (by rw [hmkz2, hmk1, mkZ12_sub] at heq; exact heq)
    · exact hnot 0 (-1) 1 0 (by omega) (by rw [hmkz2, hmkz, mkZ12_sub] at heq; exact heq)

/-! ### Euclidean norm formula (`eq:norm12`) and Lemma `lem:res` -/

/-- Section 2.2, Equation `eq:norm12`: for `u = a + b ζ_{12} + c ζ_{12}^2 + d ζ_{12}^3`,
`u† u = ((a^2 + c^2 + ac) + (b^2 + d^2 + bd)) + (ab + bc + cd) √3`. -/
theorem norm12_eq (a b c d : ℤ) :
    star (mkZ12 a b c d : ℂ) * (mkZ12 a b c d : ℂ) =
      (((a ^ 2 + c ^ 2 + a * c) + (b ^ 2 + d ^ 2 + b * d) : ℤ) : ℂ) +
      ((a * b + b * c + c * d : ℤ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hstar_int : ∀ m : ℤ, star (m : ℂ) = (m : ℂ) := fun m => by simp
  have hconj1 : star (zeta 12) = zeta 12 - zeta 12 ^ 3 := conj_zeta_twelve
  have h4 := zeta_twelve_cyclotomic
  have h4' : zeta 12 ^ 4 = zeta 12 ^ 2 - 1 := by linear_combination h4
  have h6 := zeta_twelve_pow_six
  have hconj2 : star (zeta 12 ^ 2) = 1 - zeta 12 ^ 2 := by
    rw [star_pow, hconj1]
    calc (zeta 12 - zeta 12 ^ 3) ^ 2
        = zeta 12 ^ 2 - 2 * zeta 12 ^ 4 + zeta 12 ^ 6 := by ring
      _ = zeta 12 ^ 2 - 2 * (zeta 12 ^ 2 - 1) + (-1) := by rw [h4', h6]
      _ = 1 - zeta 12 ^ 2 := by ring
  have hconj3 : star (zeta 12 ^ 3) = -zeta 12 ^ 3 := by
    rw [zeta_twelve_pow_three, RCLike.star_def, Complex.conj_I]
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) = 2 * zeta 12 - zeta 12 ^ 3 := by
    rw [← zeta_twelve_add_conj, hconj1]; ring
  simp only [mkZ12_coe, star_add, star_mul, hstar_int, hconj1, hconj2, hconj3, hsqrt3]
  push_cast
  have hpoly : ∀ X : ℂ,
      ((a : ℂ) + (X - X ^ 3) * b + (1 - X ^ 2) * c + -(X ^ 3) * d) *
        ((a : ℂ) + b * X + c * X ^ 2 + d * X ^ 3) -
      ((((a : ℂ) ^ 2 + c ^ 2 + a * c) + (b ^ 2 + d ^ 2 + b * d)) +
        (a * b + b * c + c * d) * (2 * X - X ^ 3)) =
      (X ^ 4 - X ^ 2 + 1) *
        (-(b ^ 2 + c ^ 2 + b * d + d ^ 2 : ℂ) - (b * c + 2 * c * d) * X -
          (b * d + d ^ 2) * X ^ 2) :=
    fun X => by ring
  have h0 := hpoly (zeta 12)
  rw [h4, zero_mul] at h0
  exact sub_eq_zero.mp h0

/-- The Euclidean norm `u† u` of `u ∈ ℤ[ζ_{12}]` lies in `ℤ[√3]` (and hence in `ℤ[ζ_{12}]`). -/
theorem norm12_mem_quadSqrtThree {u : ℂ} (hu : u ∈ cycloInt 12) :
    star u * u ∈ quadSqrtThree := by
  rcases exists_mkZ12 ⟨u, hu⟩ with ⟨a, b, c, d, h⟩
  have hu_eq : u = (mkZ12 a b c d : ℂ) := congrArg Subtype.val h
  rw [hu_eq, norm12_eq]
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) sqrt_three_mem_quadSqrtThree)

/-- The element `u† u` inside `ℤ[ζ_{12}]`. -/
@[expose] noncomputable def norm12Elem (u : cycloInt 12) : cycloInt 12 :=
  ⟨star (u : ℂ) * (u : ℂ), mul_mem (star_mem_cycloInt (by norm_num) u.2) u.2⟩

/-- Coercion of `norm12Elem u` to `ℂ`. -/
theorem norm12Elem_coe (u : cycloInt 12) : (norm12Elem u : ℂ) = star (u : ℂ) * (u : ℂ) := rfl

/-- Explicit `mkZ12` expression for `norm12Elem (mkZ12 a b c d)`. -/
theorem norm12Elem_mkZ12 (a b c d : ℤ) :
    norm12Elem (mkZ12 a b c d) =
      mkZ12 ((a ^ 2 + c ^ 2 + a * c) + (b ^ 2 + d ^ 2 + b * d))
            (2 * (a * b + b * c + c * d))
            0
            (-(a * b + b * c + c * d)) := by
  apply Subtype.ext
  change star (mkZ12 a b c d : ℂ) * (mkZ12 a b c d : ℂ) = _
  rw [norm12_eq, mkZ12_coe]
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) = 2 * zeta 12 - zeta 12 ^ 3 := by
    rw [← zeta_twelve_add_conj, conj_zeta_twelve]; ring
  rw [hsqrt3]
  push_cast
  ring

/-- Helper: `sqrtThreeElem = mkZ12 0 2 0 (-1)`. -/
theorem sqrtThreeElem_eq_mkZ12 : sqrtThreeElem = mkZ12 0 2 0 (-1) := by
  apply Subtype.ext
  change ((Real.sqrt 3 : ℝ) : ℂ) = _
  rw [← zeta_twelve_add_conj, conj_zeta_twelve, mkZ12_coe]
  push_cast
  ring

/-- Section 2.2, Lemma `lem:res` (part 1): if `u ∈ ℤ[ζ_{12}]` and `u ≡_δ 0`, then `u† u ≡_2 0`. -/
theorem lem_res_part1 (u : cycloInt 12) (h : CongrMod delta12Elem u 0) :
    CongrMod 2 (norm12Elem u) 0 := by
  rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
  rw [CongrMod, sub_zero, delta12Elem_dvd_mkZ12_iff] at h
  rw [CongrMod, sub_zero, norm12Elem_mkZ12, two_dvd_mkZ12_iff]
  rcases h with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  refine ⟨?_, dvd_mul_right 2 _, dvd_zero 2, dvd_neg.mpr ?_⟩
  · apply Int.dvd_of_emod_eq_zero
    have hmod : ((a ^ 2 + c ^ 2 + a * c) + (b ^ 2 + d ^ 2 + b * d)) % 2 =
        (((a % 2) ^ 2 + (c % 2) ^ 2 + (a % 2) * (c % 2)) +
         ((b % 2) ^ 2 + (d % 2) ^ 2 + (b % 2) * (d % 2))) % 2 := by
      simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hmod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hc with hc | hc <;> rcases hd with hd | hd <;>
      simp only [ha, hb, hc, hd] <;> omega
  · apply Int.dvd_of_emod_eq_zero
    have hmod : (a * b + b * c + c * d) % 2 =
        ((a % 2) * (b % 2) + (b % 2) * (c % 2) + (c % 2) * (d % 2)) % 2 := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hmod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hc with hc | hc <;> rcases hd with hd | hd <;>
      simp only [ha, hb, hc, hd] <;> omega

/-- Section 2.2, Lemma `lem:res` (part 2): if `u ∈ ℤ[ζ_{12}]` and `u ≢_δ 0`, then
`u† u ≡_2 1` or `u† u ≡_2 √3`. -/
theorem lem_res_part2 (u : cycloInt 12) (h : ¬ CongrMod delta12Elem u 0) :
    CongrMod 2 (norm12Elem u) 1 ∨ CongrMod 2 (norm12Elem u) sqrtThreeElem := by
  rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
  rw [CongrMod, sub_zero, delta12Elem_dvd_mkZ12_iff] at h
  have h1eq : (1 : cycloInt 12) = mkZ12 1 0 0 0 := Subtype.ext (by simp)
  rw [CongrMod, CongrMod, norm12Elem_mkZ12, h1eq, sqrtThreeElem_eq_mkZ12, mkZ12_sub, mkZ12_sub,
    two_dvd_mkZ12_iff, two_dvd_mkZ12_iff]
  have hA : (a ^ 2 + c ^ 2 + a * c + (b ^ 2 + d ^ 2 + b * d)) % 2 =
      ((a % 2) ^ 2 + (c % 2) ^ 2 + (a % 2) * (c % 2) +
       ((b % 2) ^ 2 + (d % 2) ^ 2 + (b % 2) * (d % 2))) % 2 := by
    simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hB : (a * b + b * c + c * d) % 2 =
      ((a % 2) * (b % 2) + (b % 2) * (c % 2) + (c % 2) * (d % 2)) % 2 := by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals
    simp only [ha, hb, hc, hd] at hA hB
    norm_num at hA hB
  all_goals
    first
    | exact absurd ⟨by omega, by omega⟩ h
    | (left; refine ⟨by omega, by omega, by omega, by omega⟩)
    | (right; refine ⟨by omega, by omega, by omega, by omega⟩)

/-- Finite boolean check for Table 1 (`tab:residues`) using `Bool` quadruples. -/
private def z12Mod2MulZeta (v : Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool :=
  (v.2.2.2, v.1, xor v.2.1 v.2.2.2, v.2.2.1)

private def z12Mod2Norm (v : Bool × Bool × Bool × Bool) : Bool × Bool :=
  (xor (xor (xor v.1 v.2.2.1) (v.1 && v.2.2.1))
       (xor (xor v.2.1 v.2.2.2) (v.2.1 && v.2.2.2)),
   xor (xor (v.1 && v.2.1) (v.2.1 && v.2.2.1)) (v.2.2.1 && v.2.2.2))

private def z12Mod2OrbitCheckBool : Bool :=
  let bs : List Bool := [false, true]
  bs.all fun a => bs.all fun b => bs.all fun c => bs.all fun d =>
    bs.all fun a' => bs.all fun b' => bs.all fun c' => bs.all fun d' =>
      let u := (a, b, c, d)
      let v := (a', b', c', d')
      let v1 := z12Mod2MulZeta v
      let v2 := z12Mod2MulZeta v1
      let v3 := z12Mod2MulZeta v2
      let v4 := z12Mod2MulZeta v3
      let v5 := z12Mod2MulZeta v4
      if z12Mod2Norm u == z12Mod2Norm v &&
          ((u == (false, false, false, false)) == (v == (false, false, false, false))) then
        u == v || u == v1 || u == v2 || u == v3 || u == v4 || u == v5
      else true

private theorem z12Mod2OrbitCheckBool_eq_true : z12Mod2OrbitCheckBool = true := by
  decide

private theorem z12Mod2_orbit_check :
    ∀ (a b c d a' b' c' d' : Bool),
      let u := (a, b, c, d)
      let v := (a', b', c', d')
      z12Mod2Norm u = z12Mod2Norm v →
      (u = (false, false, false, false) ↔ v = (false, false, false, false)) →
      u = v ∨ u = z12Mod2MulZeta v ∨ u = z12Mod2MulZeta^[2] v ∨
      u = z12Mod2MulZeta^[3] v ∨ u = z12Mod2MulZeta^[4] v ∨
      u = z12Mod2MulZeta^[5] v := by
  intro a b c d a' b' c' d'
  dsimp only
  intro hnorm hzero
  have hall := z12Mod2OrbitCheckBool_eq_true
  simp only [z12Mod2OrbitCheckBool, List.all_eq_true] at hall
  have hmem : ∀ x : Bool, x ∈ ([false, true] : List Bool) := by decide
  have h := hall a (hmem a) b (hmem b) c (hmem c) d (hmem d)
    a' (hmem a') b' (hmem b') c' (hmem c') d' (hmem d')
  have hzero_beq : ((a, b, c, d) == (false, false, false, false)) =
      ((a', b', c', d') == (false, false, false, false)) := by
    cases hb : ((a', b', c', d') == (false, false, false, false))
    · simp only [beq_eq_false_iff_ne] at hb ⊢
      exact fun heq => hb (hzero.mp heq)
    · simp only [beq_iff_eq] at hb ⊢
      exact hzero.mpr hb
  have hcond : ((z12Mod2Norm (a, b, c, d) == z12Mod2Norm (a', b', c', d')) &&
      (((a, b, c, d) == (false, false, false, false)) ==
        ((a', b', c', d') == (false, false, false, false)))) = true := by
    simp [hnorm, hzero_beq]
  rw [hcond] at h
  simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h

/-- Action of multiplying `mkZ12` by `zeta12Elem` in `ℤ[ζ_{12}]`. -/
private theorem zeta12Elem_mul_mkZ12 (a b c d : ℤ) :
    zeta12Elem * mkZ12 a b c d = mkZ12 (-d) a (b + d) c := by
  have hz : zeta12Elem = mkZ12 0 1 0 0 := Subtype.ext (by simp [zeta12Elem])
  rw [hz, mkZ12_mul]
  congr 1 <;> ring

/-- Section 2.2, Lemma `lem:res` (part 3, repaired with exact necessary-and-sufficient condition
`u ≡_2 0 ↔ v ≡_2 0`): if `u, v ∈ ℤ[ζ_{12}]` satisfy `u† u ≡_2 v† v` and `(u ≡_2 0 ↔ v ≡_2 0)`,
then `u ≡_2 ζ_{12}^m v` for some `m : ℕ` with `m < 6`. -/
theorem lem_res_part3 (u v : cycloInt 12)
    (hnorm : CongrMod 2 (norm12Elem u) (norm12Elem v))
    (hzero : CongrMod 2 u 0 ↔ CongrMod 2 v 0) :
    ∃ m : ℕ, m < 6 ∧ CongrMod 2 u (zeta12Elem ^ m * v) := by
  rcases exists_mkZ12 u with ⟨a, b, c, d, rfl⟩
  rcases exists_mkZ12 v with ⟨a', b', c', d', rfl⟩
  let oddB (x : ℤ) : Bool := decide (x % 2 = 1)
  have hoddB_eq : ∀ x y : ℤ, (2 : ℤ) ∣ (x - y) ↔ oddB x = oddB y := fun x y => by
    simp only [oddB]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] <;> omega
  have hoddB_add : ∀ x y : ℤ, oddB (x + y) = xor (oddB x) (oddB y) := fun x y => by
    simp only [oddB]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hxy : (x + y) % 2 = (x % 2 + y % 2) % 2 := Int.add_emod x y 2
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, hxy]
  have hoddB_mul : ∀ x y : ℤ, oddB (x * y) = (oddB x && oddB y) := fun x y => by
    simp only [oddB]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hxy : (x * y) % 2 = (x % 2 * (y % 2)) % 2 := Int.mul_emod x y 2
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, hxy]
  have hoddB_sq : ∀ x : ℤ, oddB (x ^ 2) = oddB x := fun x => by
    rw [sq, hoddB_mul, Bool.and_self]
  have hoddB_neg : ∀ x : ℤ, oddB (-x) = oddB x := fun x => by
    simp only [oddB]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with hx | hx <;> simp [hx]
  let red (x y z w : ℤ) : Bool × Bool × Bool × Bool :=
    (oddB x, oddB y, oddB z, oddB w)
  have hcongr_iff : ∀ x y z w x' y' z' w' : ℤ,
      CongrMod 2 (mkZ12 x y z w) (mkZ12 x' y' z' w') ↔ red x y z w = red x' y' z' w' := by
    intro x y z w x' y' z' w'
    rw [CongrMod, mkZ12_sub, two_dvd_mkZ12_iff]
    simp only [red, Prod.mk.injEq, hoddB_eq]
  have hnorm_eq : z12Mod2Norm (red a b c d) = z12Mod2Norm (red a' b' c' d') := by
    rw [CongrMod, norm12Elem_mkZ12, norm12Elem_mkZ12, mkZ12_sub, two_dvd_mkZ12_iff] at hnorm
    rcases hnorm with ⟨hA, _, _, hB⟩
    have hA' := (hoddB_eq _ _).mp hA
    have hB' := (hoddB_eq _ _).mp hB
    simp only [hoddB_add, hoddB_mul, hoddB_sq, hoddB_neg] at hA' hB'
    exact Prod.ext hA' hB'
  have hzero_eq : red a b c d = (false, false, false, false) ↔
      red a' b' c' d' = (false, false, false, false) := by
    have h0 : (0 : cycloInt 12) = mkZ12 0 0 0 0 := Subtype.ext (by simp)
    rw [h0, hcongr_iff, hcongr_iff] at hzero
    simpa [red, oddB] using hzero
  have hstep : ∀ x y z w : ℤ,
      red (-w) x (y + w) z = z12Mod2MulZeta (red x y z w) := fun x y z w => by
    simp [red, z12Mod2MulZeta, hoddB_neg, hoddB_add]
  have hpow_red : ∀ m : ℕ, ∃ x y z w : ℤ,
      zeta12Elem ^ m * mkZ12 a' b' c' d' = mkZ12 x y z w ∧
      red x y z w = z12Mod2MulZeta^[m] (red a' b' c' d') := by
    intro m
    induction m with
    | zero => exact ⟨a', b', c', d', by simp, rfl⟩
    | succ m ih =>
      rcases ih with ⟨x, y, z, w, hmul, hred⟩
      refine ⟨-w, x, y + w, z, ?_, ?_⟩
      · rw [pow_succ', mul_assoc, hmul, zeta12Elem_mul_mkZ12]
      · rw [hstep, hred, Function.iterate_succ_apply']
  have horb := z12Mod2_orbit_check (oddB a) (oddB b) (oddB c) (oddB d)
    (oddB a') (oddB b') (oddB c') (oddB d') hnorm_eq hzero_eq
  rcases horb with h0 | h1 | h2 | h3 | h4 | h5
  · refine ⟨0, by norm_num, ?_⟩
    rw [pow_zero, one_mul, hcongr_iff]; exact h0
  · rcases hpow_red 1 with ⟨x, y, z, w, hm, hr⟩
    refine ⟨1, by norm_num, ?_⟩
    rw [hm, hcongr_iff, hr]; exact h1
  · rcases hpow_red 2 with ⟨x, y, z, w, hm, hr⟩
    refine ⟨2, by norm_num, ?_⟩
    rw [hm, hcongr_iff, hr]; exact h2
  · rcases hpow_red 3 with ⟨x, y, z, w, hm, hr⟩
    refine ⟨3, by norm_num, ?_⟩
    rw [hm, hcongr_iff, hr]; exact h3
  · rcases hpow_red 4 with ⟨x, y, z, w, hm, hr⟩
    refine ⟨4, by norm_num, ?_⟩
    rw [hm, hcongr_iff, hr]; exact h4
  · rcases hpow_red 5 with ⟨x, y, z, w, hm, hr⟩
    refine ⟨5, by norm_num, ?_⟩
    rw [hm, hcongr_iff, hr]; exact h5

/-- Corollary of Lemma `lem:res` (part 3) in the regime used by `lem:12thstep`: if
`u, v ∈ ℤ[ζ_{12}]` satisfy `u† u ≡_2 v† v` and `u ≢_δ 0`, then `u ≡_2 ζ_{12}^m v` for some
`m < 6`. -/
theorem lem_res_part3_of_not_dvd_delta (u v : cycloInt 12)
    (hnorm : CongrMod 2 (norm12Elem u) (norm12Elem v))
    (hu : ¬ CongrMod delta12Elem u 0) :
    ∃ m : ℕ, m < 6 ∧ CongrMod 2 u (zeta12Elem ^ m * v) := by
  have hu2 : ¬ CongrMod 2 u 0 := fun h2 => hu (dvd_trans delta12Elem_dvd_two h2)
  have hv2 : ¬ CongrMod 2 v 0 := by
    intro h2
    have hvδ : CongrMod delta12Elem v 0 := dvd_trans delta12Elem_dvd_two h2
    have hnv : CongrMod 2 (norm12Elem v) 0 := lem_res_part1 v hvδ
    have hnu : CongrMod 2 (norm12Elem u) 0 := congrMod_trans hnorm hnv
    rcases lem_res_part2 u hu with h1 | hs
    · have h10 : CongrMod 2 1 0 := congrMod_trans (congrMod_symm h1) hnu
      rw [CongrMod, sub_zero, show (1 : cycloInt 12) = mkZ12 1 0 0 0 from Subtype.ext (by simp),
        two_dvd_mkZ12_iff] at h10
      omega
    · have hs0 : CongrMod 2 sqrtThreeElem 0 := congrMod_trans (congrMod_symm hs) hnu
      rw [CongrMod, sub_zero, sqrtThreeElem_eq_mkZ12, two_dvd_mkZ12_iff] at hs0
      omega
  exact lem_res_part3 u v hnorm (iff_of_false hu2 hv2)

/-- Counterexample showing the literal third bullet of Lemma `lem:res` fails without excluding
the `u ≡_2 0` / `v ≡_2 0` mismatch: for `u = δ = 1 + ζ_{12}^3` and `v = 0`, we have
`u† u = 2 ≡_2 0 = v† v`, yet `u ≢_2 ζ_{12}^m * v = 0` for every integer `m`. -/
theorem lem_res_part3_counterexample :
    CongrMod 2 (norm12Elem delta12Elem) (norm12Elem 0) ∧
    ∀ m : ℕ, ¬ CongrMod 2 delta12Elem (zeta12Elem ^ m * 0) := by
  constructor
  · have h1 : CongrMod 2 (norm12Elem delta12Elem) 0 :=
      lem_res_part1 delta12Elem (by simp [CongrMod])
    have h0 : norm12Elem 0 = 0 := Subtype.ext (by simp [norm12Elem])
    rwa [h0]
  · intro m hm
    rw [mul_zero, CongrMod, sub_zero] at hm
    have hδ : delta12Elem = mkZ12 1 0 0 1 := Subtype.ext (by simp [delta12Elem, delta12])
    rw [hδ, two_dvd_mkZ12_iff] at hm
    omega

end Papers.arxiv_2508_14674

end
