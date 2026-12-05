module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Perrine Jouteur, "Symmetries of the q-deformed real projective line", arXiv:2503.02122 (v2),
https://arxiv.org/abs/2503.02122. Original paper copyright (c) 2026 Perrine Jouteur, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2503_02122/README.md. -/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Algebraic Equations of Degrees 4 and 6 Over $\mathbb{Q}$ and $\mathbb{R}$

Develops the classical root-count and irreducibility criteria for the two families of reciprocal
polynomial equations studied in Section 5 of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`):

1. **Degree 4 family**: $P_4(b, x) = x^4 - b x^2 + 1$ ($b \in \mathbb{Z}$).
   - Has 4 distinct real roots iff $b > 2$ (`deg4_four_distinct_real_roots_iff`).
   - Irreducible over $\mathbb{Q}$ iff $b \notin \{n^2 + 2, n^2 - 2\}$ for all $n \in \mathbb{N}$
     (`deg4_irreducible_iff`).
2. **Degree 6 family**: $P_6(b, x) = x^6 - 3x^5 - b x^4 + (2b + 5) x^3 - b x^2 - 3x + 1$
   ($b \in \mathbb{Z}$).
   - Has 6 distinct real roots iff $b \ge 1$ (`deg6_six_distinct_real_roots_iff`).
   - For $b \ge 1$, irreducible over $\mathbb{Q}$ iff $b \ne 2$ and
     $\neg \exists k \in \mathbb{N},\; b = k^2 + k + 1$ (`deg6_irreducible_iff`).
   - Explicit factorizations when $b = 2$ and when $b = k^2 + k + 1$.

## Main declarations

* `poly4`, `deg4_four_distinct_real_roots_iff`, `deg4_irreducible_iff`.
* `poly6`, `deg6_six_distinct_real_roots_iff`, `deg6_irreducible_iff`,
  `poly6_factor_two`, `poly6_factor_cubic`.

## Source correspondence

* Section 5.1 (Lemma lines 1410–1413, eq. `\eqref{eq4}`) and Section 5.2 (Lemma lines 1548–1549,
  eq. `\eqref{eq6}`) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Polynomial

/-! ### 1. The Degree-4 Reciprocal Family $x^4 - b x^2 + 1$ -/

/-- The degree-4 reciprocal polynomial `X^4 - C b * X^2 + 1 : ℚ[X]`. -/
noncomputable def poly4 (b : ℤ) : ℚ[X] := X ^ 4 - C (b : ℚ) * X ^ 2 + 1

theorem poly4_def (b : ℤ) : poly4 b = X ^ 4 - C (b : ℚ) * X ^ 2 + 1 := by rfl

@[simp, grind =]
theorem poly4_eval_rat (b : ℤ) (x : ℚ) : (poly4 b).eval x = x ^ 4 - (b : ℚ) * x ^ 2 + 1 := by
  simp [poly4]

theorem poly4_eval_real (b : ℤ) (x : ℝ) :
    ((poly4 b).map (algebraMap ℚ ℝ)).eval x = x ^ 4 - (b : ℝ) * x ^ 2 + 1 := by
  simp [poly4]

theorem poly4_monic (b : ℤ) : (poly4 b).Monic := by
  rw [poly4_def]
  monicity!

theorem poly4_natDegree (b : ℤ) : (poly4 b).natDegree = 4 := by
  rw [poly4_def]
  compute_degree!

theorem poly4_ne_zero (b : ℤ) : poly4 b ≠ 0 := (poly4_monic b).ne_zero

/-- Integer version `X^4 - C b * X^2 + 1 : ℤ[X]`. -/
noncomputable def poly4Int (b : ℤ) : ℤ[X] := X ^ 4 - C b * X ^ 2 + 1

@[simp, grind =]
theorem poly4Int_map_rat (b : ℤ) : (poly4Int b).map (Int.castRingHom ℚ) = poly4 b := by
  simp [poly4Int, poly4]

theorem poly4Int_monic (b : ℤ) : (poly4Int b).Monic := by
  rw [poly4Int]
  monicity!

/-- `poly4 b` has 4 distinct real roots iff `b > 2`. -/
theorem deg4_four_distinct_real_roots_iff (b : ℤ) :
    (∃ x₁ x₂ x₃ x₄ : ℝ,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
      ((poly4 b).map (algebraMap ℚ ℝ)).eval x₁ = 0 ∧
      ((poly4 b).map (algebraMap ℚ ℝ)).eval x₂ = 0 ∧
      ((poly4 b).map (algebraMap ℚ ℝ)).eval x₃ = 0 ∧
      ((poly4 b).map (algebraMap ℚ ℝ)).eval x₄ = 0) ↔ 2 < b := by
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, hr1, hr2, hr3, hr4⟩
    rw [poly4_eval_real] at hr1 hr2 hr3 hr4
    have hge : ∀ x : ℝ, x ^ 4 - (b : ℝ) * x ^ 2 + 1 = 0 → (b : ℝ) ≥ 2 := by
      intro x hx
      have hx0 : x ^ 2 ≠ 0 := fun hz ↦ by
        have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
        rw [h4, hz] at hx
        norm_num at hx
      have hpos : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) hx0.symm
      nlinarith [sq_nonneg (x ^ 2 - 1)]
    have hb_ge : 2 ≤ b := by exact_mod_cast hge x₁ hr1
    rcases eq_or_lt_of_le hb_ge with rfl | hgt
    · have hsq : ∀ x : ℝ, x ^ 4 - (2 : ℝ) * x ^ 2 + 1 = 0 → x = 1 ∨ x = -1 := fun x hx ↦ by
        have hsq' : (x ^ 2 - 1) ^ 2 = 0 := by linarith
        have h1 : x ^ 2 = 1 := by nlinarith [sq_eq_zero_iff.mp hsq']
        exact sq_eq_one_iff.mp h1
      rcases hsq x₁ (by simpa using hr1) with rfl | rfl <;>
        rcases hsq x₂ (by simpa using hr2) with h2 | h2 <;>
        rcases hsq x₃ (by simpa using hr3) with h3 | h3 <;>
        rcases hsq x₄ (by simpa using hr4) with h4 | h4 <;>
        simp_all
    · exact hgt
  · intro hb
    have hbR : (2 : ℝ) < b := by exact_mod_cast hb
    set D : ℝ := (b : ℝ) ^ 2 - 4
    have hDpos : 0 < D := by nlinarith
    set u₁ : ℝ := ((b : ℝ) + Real.sqrt D) / 2
    set u₂ : ℝ := ((b : ℝ) - Real.sqrt D) / 2
    have hsqrt_lt : Real.sqrt D < (b : ℝ) := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hu1_pos : 0 < u₁ := by dsimp [u₁]; linarith [Real.sqrt_nonneg D]
    have hu2_pos : 0 < u₂ := by dsimp [u₂]; linarith
    have hu1_ne_u2 : u₂ < u₁ := by
      have hsqp : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
      dsimp [u₁, u₂]; linarith
    set x₁ : ℝ := Real.sqrt u₁
    set x₂ : ℝ := Real.sqrt u₂
    set x₃ : ℝ := -Real.sqrt u₂
    set x₄ : ℝ := -Real.sqrt u₁
    have hx2_lt_x1 : x₂ < x₁ := Real.sqrt_lt_sqrt hu2_pos.le hu1_ne_u2
    have hx2_pos : 0 < x₂ := Real.sqrt_pos.mpr hu2_pos
    have hroot_u : ∀ u : ℝ, u = u₁ ∨ u = u₂ → u ^ 2 - (b : ℝ) * u + 1 = 0 := fun u hu ↦ by
      rcases hu with rfl | rfl
      · have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
        dsimp [u₁]; rw [div_pow]; linear_combination (1 / 4 : ℝ) * hs
      · have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
        dsimp [u₂]; rw [div_pow]; linear_combination (1 / 4 : ℝ) * hs
    refine ⟨x₁, x₂, x₃, x₄, hx2_lt_x1.ne', by linarith, by linarith, by linarith, by linarith,
      by linarith, ?_, ?_, ?_, ?_⟩
    · rw [poly4_eval_real, show x₁ ^ 4 = (x₁ ^ 2) ^ 2 by ring, Real.sq_sqrt hu1_pos.le]
      exact hroot_u u₁ (Or.inl rfl)
    · rw [poly4_eval_real, show x₂ ^ 4 = (x₂ ^ 2) ^ 2 by ring, Real.sq_sqrt hu2_pos.le]
      exact hroot_u u₂ (Or.inr rfl)
    · rw [poly4_eval_real, show x₃ ^ 4 = (x₃ ^ 2) ^ 2 by ring, neg_sq, Real.sq_sqrt hu2_pos.le]
      exact hroot_u u₂ (Or.inr rfl)
    · rw [poly4_eval_real, show x₄ ^ 4 = (x₄ ^ 2) ^ 2 by ring, neg_sq, Real.sq_sqrt hu1_pos.le]
      exact hroot_u u₁ (Or.inl rfl)

private lemma quad_int_factor_poly4 {b : ℤ} {c₁ c₀ d₁ d₀ : ℤ}
    (hf : poly4Int b = (X ^ 2 + C c₁ * X + C c₀) * (X ^ 2 + C d₁ * X + C d₀)) :
    ∃ n : ℕ, b = (n : ℤ) ^ 2 + 2 ∨ b = (n : ℤ) ^ 2 - 2 := by
  have hexp :
      (X ^ 2 + C c₁ * X + C c₀) * (X ^ 2 + C d₁ * X + C d₀) =
        X ^ 4 + C (c₁ + d₁) * X ^ 3 + C (c₀ + c₁ * d₁ + d₀) * X ^ 2 +
          C (c₁ * d₀ + c₀ * d₁) * X + C (c₀ * d₀) := by
    simp only [map_add, map_mul]
    ring
  have hc (k : ℕ) := congrArg (fun p : ℤ[X] ↦ p.coeff k) (hf.trans hexp)
  have hc0 := hc 0
  have hc2 := hc 2
  have hc3 := hc 3
  simp only [poly4Int, coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X, coeff_C,
    coeff_C_mul] at hc0 hc2 hc3
  norm_num at hc0 hc2 hc3
  have hc3' : c₁ + d₁ = 0 := by linarith
  have hc0' : c₀ * d₀ = 1 := by linarith
  have hc2' : -b = c₀ + c₁ * d₁ + d₀ := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc0' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨c₁.natAbs, Or.inr ?_⟩
    have : d₁ = -c₁ := by omega
    rw [this] at hc2'
    have hsq : c₁ ^ 2 = (c₁.natAbs : ℤ) ^ 2 := (Int.natAbs_sq c₁).symm
    linarith
  · refine ⟨c₁.natAbs, Or.inl ?_⟩
    have : d₁ = -c₁ := by omega
    rw [this] at hc2'
    have hsq : c₁ ^ 2 = (c₁.natAbs : ℤ) ^ 2 := (Int.natAbs_sq c₁).symm
    linarith

private lemma linear_root_poly4 {b : ℤ} {r : ℤ} (hr : (poly4Int b).eval r = 0) :
    ∃ n : ℕ, b = (n : ℤ) ^ 2 + 2 ∨ b = (n : ℤ) ^ 2 - 2 := by
  simp only [poly4Int, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hr
  have hr' : r ^ 2 * (b - r ^ 2) = 1 := by linarith
  have hu : r ^ 2 ∣ 1 := ⟨b - r ^ 2, hr'.symm⟩
  have hd : r.natAbs ^ 2 ∣ 1 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hu
  have hr2 : r ^ 2 = 1 := by
    have hnat : r.natAbs ^ 2 = 1 := Nat.eq_one_of_dvd_one hd
    have hsq : (r : ℤ) ^ 2 = (r.natAbs : ℤ) ^ 2 := (Int.natAbs_sq r).symm
    rw [hsq]
    exact_mod_cast hnat
  rw [hr2, one_mul] at hr'
  exact ⟨0, Or.inl (by omega)⟩

private lemma monic_eq_deg2 {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext k
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases lt_trichotomy k 2 with hk | rfl | hk
  · interval_cases k <;> norm_num
  · simpa [hd] using hp.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
    simp [show k ≠ 2 by omega, show 1 ≠ k by omega, show k ≠ 0 by omega]

private lemma monic_eq_deg3 {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = 3) :
    p = X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext k
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases lt_trichotomy k 3 with hk | rfl | hk
  · interval_cases k <;> norm_num
  · simpa [hd] using hp.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
    simp [show k ≠ 3 by omega, show k ≠ 2 by omega, show 1 ≠ k by omega, show k ≠ 0 by omega]

private lemma monic_eq_deg4 {p : ℤ[X]} (hp : p.Monic) (hd : p.natDegree = 4) :
    p = X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X +
      C (p.coeff 0) := by
  ext k
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases lt_trichotomy k 4 with hk | rfl | hk
  · interval_cases k <;> norm_num
  · simpa [hd] using hp.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
    simp [show k ≠ 4 by omega, show k ≠ 3 by omega, show k ≠ 2 by omega,
      show 1 ≠ k by omega, show k ≠ 0 by omega]

/-- `x^4 - b x^2 + 1` is irreducible over `ℚ` iff `b` is not of the form `n^2 + 2` or `n^2 - 2`
for `n : ℕ`. -/
theorem deg4_irreducible_iff (b : ℤ) :
    Irreducible (poly4 b) ↔ ¬ ∃ n : ℕ, b = (n : ℤ) ^ 2 + 2 ∨ b = (n : ℤ) ^ 2 - 2 := by
  constructor
  · rintro hirr ⟨n, rfl | rfl⟩
    · have hfac : poly4 ((n : ℤ) ^ 2 + 2) =
          (X ^ 2 - C (n : ℚ) * X - 1) * (X ^ 2 + C (n : ℚ) * X - 1) := by
        simp only [poly4, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
        simp only [map_add, map_pow, map_natCast, map_ofNat]
        ring
      have h1 : ¬IsUnit (X ^ 2 - C (n : ℚ) * X - 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 2 - C (n : ℚ) * X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have h2 : ¬IsUnit (X ^ 2 + C (n : ℚ) * X - 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 2 + C (n : ℚ) * X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;> contradiction
    · have hfac : poly4 ((n : ℤ) ^ 2 - 2) =
          (X ^ 2 - C (n : ℚ) * X + 1) * (X ^ 2 + C (n : ℚ) * X + 1) := by
        simp only [poly4, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
        simp only [map_sub, map_pow, map_natCast, map_ofNat]
        ring
      have h1 : ¬IsUnit (X ^ 2 - C (n : ℚ) * X + 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 2 - C (n : ℚ) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have h2 : ¬IsUnit (X ^ 2 + C (n : ℚ) * X + 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 2 + C (n : ℚ) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;> contradiction
  · intro hnot
    have hmap : (poly4Int b).map (algebraMap ℤ ℚ) = poly4 b := poly4Int_map_rat b
    rw [← hmap,
      ← (poly4Int_monic b).isPrimitive.irreducible_iff_irreducible_map_fraction_map,
      irreducible_iff]
    refine ⟨fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h4 : (poly4Int b).natDegree = 4 := by rw [poly4Int]; compute_degree!
      omega, fun p q hpq ↦ ?_⟩
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hpq
      exact (poly4Int_monic b).ne_zero hpq
    have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hpq
      exact (poly4Int_monic b).ne_zero hpq
    have hdeg_sum : p.natDegree + q.natDegree = 4 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, poly4Int]
      compute_degree!
    have hmonic_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hpq]
      exact (poly4Int_monic b).leadingCoeff
    have hmonic_step : ∀ u v : ℤ[X], u.Monic → v.Monic → poly4Int b = u * v →
        u.natDegree + v.natDegree = 4 → IsUnit u ∨ IsUnit v := by
      intro u v hum hvm huv hdeg
      by_cases hud : u.natDegree = 0
      · left; rw [Polynomial.eq_one_of_monic_natDegree_zero hum hud]; exact isUnit_one
      · by_cases hvd : v.natDegree = 0
        · right; rw [Polynomial.eq_one_of_monic_natDegree_zero hvm hvd]; exact isUnit_one
        · have hcases : (u.natDegree = 1 ∧ v.natDegree = 3) ∨
              (u.natDegree = 2 ∧ v.natDegree = 2) ∨
              (u.natDegree = 3 ∧ v.natDegree = 1) := by omega
          rcases hcases with ⟨hu1, _⟩ | ⟨hu2, hv2⟩ | ⟨_, hv1⟩
          · rw [hum.eq_X_add_C hu1] at huv
            have hr : (poly4Int b).eval (-(u.coeff 0)) = 0 := by
              rw [huv, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
            exact absurd (linear_root_poly4 hr) hnot
          · rw [monic_eq_deg2 hum hu2, monic_eq_deg2 hvm hv2] at huv
            exact absurd (quad_int_factor_poly4 huv) hnot
          · rw [hvm.eq_X_add_C hv1] at huv
            have hr : (poly4Int b).eval (-(v.coeff 0)) = 0 := by
              rw [huv, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, mul_zero]
            exact absurd (linear_root_poly4 hr) hnot
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmonic_mul with ⟨hlp, hlq⟩ | ⟨hlp, hlq⟩
    · exact hmonic_step p q hlp hlq hpq hdeg_sum
    · have hp' : (-p).Monic := by simp [Polynomial.Monic, hlp]
      have hq' : (-q).Monic := by simp [Polynomial.Monic, hlq]
      have hsum' : (-p).natDegree + (-q).natDegree = 4 := by
        simpa [natDegree_neg] using hdeg_sum
      rcases hmonic_step (-p) (-q) hp' hq' (by rw [neg_mul_neg]; exact hpq) hsum' with hu | hu
      · exact Or.inl (by simpa using hu.neg)
      · exact Or.inr (by simpa using hu.neg)

/-! ### 2. The Degree-6 Family $x^6 - 3x^5 - bx^4 + (2b + 5)x^3 - bx^2 - 3x + 1$ -/

/-- The degree-6 polynomial `x^6 - 3x^5 - b x^4 + (2b+5)x^3 - b x^2 - 3x + 1` over `ℚ`. -/
noncomputable def poly6 (b : ℤ) : ℚ[X] :=
  X ^ 6 - 3 * X ^ 5 - C (b : ℚ) * X ^ 4 + C ((2 * b + 5 : ℤ) : ℚ) * X ^ 3 -
    C (b : ℚ) * X ^ 2 - 3 * X + 1

/-- Integer version `poly6Int b : ℤ[X]`. -/
noncomputable def poly6Int (b : ℤ) : ℤ[X] :=
  X ^ 6 - 3 * X ^ 5 - C b * X ^ 4 + C (2 * b + 5) * X ^ 3 - C b * X ^ 2 - 3 * X + 1

theorem poly6_def (b : ℤ) :
    poly6 b = X ^ 6 - 3 * X ^ 5 - C (b : ℚ) * X ^ 4 + C ((2 * b + 5 : ℤ) : ℚ) * X ^ 3 -
      C (b : ℚ) * X ^ 2 - 3 * X + 1 := by rfl

@[simp, grind =]
theorem poly6Int_map_rat (b : ℤ) : (poly6Int b).map (Int.castRingHom ℚ) = poly6 b := by
  simp only [poly6Int, poly6, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    Polynomial.map_ofNat, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat]

theorem poly6Int_monic (b : ℤ) : (poly6Int b).Monic := by
  rw [poly6Int]
  monicity!

theorem poly6_monic (b : ℤ) : (poly6 b).Monic := by
  rw [poly6_def]
  monicity!

theorem poly6_natDegree (b : ℤ) : (poly6 b).natDegree = 6 := by
  rw [poly6_def]
  compute_degree!

theorem poly6Int_natDegree (b : ℤ) : (poly6Int b).natDegree = 6 := by
  rw [poly6Int]
  compute_degree!

@[simp, grind =]
theorem poly6_eval_rat (b : ℤ) (x : ℚ) :
    (poly6 b).eval x =
      x ^ 6 - 3 * x ^ 5 - (b : ℚ) * x ^ 4 + (2 * b + 5 : ℚ) * x ^ 3 - (b : ℚ) * x ^ 2 - 3 * x +
        1 := by
  simp [poly6]

theorem poly6_eval_real (b : ℤ) (x : ℝ) :
    ((poly6 b).map (algebraMap ℚ ℝ)).eval x =
      x ^ 6 - 3 * x ^ 5 - (b : ℝ) * x ^ 4 + ((2 * b + 5 : ℤ) : ℝ) * x ^ 3 - (b : ℝ) * x ^ 2 -
        3 * x + 1 := by
  simp [poly6]

private lemma poly6_identity (b : ℤ) (x : ℝ) :
    ((poly6 b).map (algebraMap ℚ ℝ)).eval x =
      (x ^ 3 - x ^ 2 - 2 * x + 1) ^ 2 -
        (x ^ 3 - x ^ 2 - 2 * x + 1) * (x * (x - 1)) -
        ((b : ℝ) - 1) * (x * (x - 1)) ^ 2 := by
  rw [poly6_eval_real]
  push_cast
  ring

/-- `poly6 2` factors as `(x^2 - 3x + 1)(x^2 - x - 1)(x^2 + x - 1)`. -/
theorem poly6_factor_two :
    poly6 2 = (X ^ 2 - 3 * X + 1) * (X ^ 2 - X - 1) * (X ^ 2 + X - 1) := by
  rw [poly6_def]
  simp only [Int.cast_ofNat]
  norm_num
  simp only [map_ofNat]
  ring

/-- When `b = k^2 + k + 1`, `poly6 b` factors into two cubics over `ℚ`. -/
theorem poly6_factor_cubic (k : ℤ) :
    poly6 (k ^ 2 + k + 1) =
      (X ^ 3 - C ((k + 2 : ℤ) : ℚ) * X ^ 2 + C ((k - 1 : ℤ) : ℚ) * X + 1) *
        (X ^ 3 + C ((k - 1 : ℤ) : ℚ) * X ^ 2 - C ((k + 2 : ℤ) : ℚ) * X + 1) := by
  rw [poly6_def]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- `poly6 b` has 6 distinct real roots iff `b ≥ 1`. -/
theorem deg6_six_distinct_real_roots_iff (b : ℤ) :
    (∃ r : Fin 6 → ℝ, Function.Injective r ∧
      ∀ i, ((poly6 b).map (algebraMap ℚ ℝ)).eval (r i) = 0) ↔ 1 ≤ b := by
  constructor
  · rintro ⟨r, -, hr⟩
    by_contra hlt
    have hb0 : (b : ℝ) ≤ 0 := by
      have : b ≤ 0 := by omega
      exact_mod_cast this
    have h0 := hr 0
    rw [poly6_identity] at h0
    set Q : ℝ := r 0 ^ 3 - r 0 ^ 2 - 2 * r 0 + 1
    set R : ℝ := r 0 * (r 0 - 1)
    have hquad : (2 * Q - R) ^ 2 + (3 - 4 * (b : ℝ)) * R ^ 2 = 0 := by linarith
    have h1 : 0 ≤ (2 * Q - R) ^ 2 := sq_nonneg _
    have h2 : 0 < 3 - 4 * (b : ℝ) := by linarith
    have h3 : 0 ≤ (3 - 4 * (b : ℝ)) * R ^ 2 := mul_nonneg h2.le (sq_nonneg R)
    have hR2 : (3 - 4 * (b : ℝ)) * R ^ 2 = 0 := by linarith
    have hR0 : R = 0 := by
      rcases mul_eq_zero.mp hR2 with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    have hQ0 : Q = 0 := by
      have : (2 * Q - R) ^ 2 = 0 := by linarith
      have := sq_eq_zero_iff.mp this
      linarith
    rcases mul_eq_zero.mp hR0 with hr0 | hr1
    · simp only [Q, hr0] at hQ0; norm_num at hQ0
    · have : r 0 = 1 := sub_eq_zero.mp hr1
      simp only [Q, this] at hQ0; norm_num at hQ0
  · intro hb
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    set D : ℝ := 4 * (b : ℝ) - 3
    have hD : 1 ≤ D := by linarith
    set s : ℝ := Real.sqrt D
    have hs_pos : 1 ≤ s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hD
    have hs_sq : s ^ 2 = D := Real.sq_sqrt (by linarith)
    set u₁ : ℝ := (1 + s) / 2
    set u₂ : ℝ := (1 - s) / 2
    have hu_ne : u₁ ≠ u₂ := by dsimp [u₁, u₂]; linarith
    have hu_eq : ∀ u : ℝ, u = u₁ ∨ u = u₂ → u ^ 2 - u - ((b : ℝ) - 1) = 0 := fun u hu ↦ by
      rcases hu with rfl | rfl
      · dsimp [u₁]; rw [div_pow]; linear_combination (1 / 4 : ℝ) * hs_sq
      · dsimp [u₂]; rw [div_pow]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hcubic : ∀ u : ℝ,
        (∃ a < (0 : ℝ), a ^ 3 - (u + 1) * a ^ 2 + (u - 2) * a + 1 = 0) ∧
        (∃ c ∈ Set.Ioo (0 : ℝ) 1, c ^ 3 - (u + 1) * c ^ 2 + (u - 2) * c + 1 = 0) ∧
        (∃ d > (1 : ℝ), d ^ 3 - (u + 1) * d ^ 2 + (u - 2) * d + 1 = 0) := by
      intro u
      let g : ℝ → ℝ := fun x ↦ x ^ 3 - (u + 1) * x ^ 2 + (u - 2) * x + 1
      have hg_cont : Continuous g := by fun_prop
      have hg0 : g 0 = 1 := by simp [g]
      have hg1 : g 1 = -1 := by simp [g]; ring
      refine ⟨?_, ?_, ?_⟩
      · set M : ℝ := -(2 + |u + 1| + |u - 2| + 1)
        have hM_lt : M < 0 := by
          have := abs_nonneg (u + 1); have := abs_nonneg (u - 2); dsimp [M]; linarith
        have hM_le : g M ≤ 0 := by
          have hM1 : M ≤ -2 := by
            have := abs_nonneg (u + 1); have := abs_nonneg (u - 2); dsimp [M]; linarith
          have ha1 : (u + 1) * M ^ 2 ≤ |u + 1| * M ^ 2 := by
            gcongr; exact le_abs_self _
          have ha2 : (u - 2) * M ≤ |u - 2| * (-M) := by
            calc
              (u - 2) * M = (-(u - 2)) * (-M) := by ring
              _ ≤ |-(u - 2)| * (-M) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
              _ = |u - 2| * (-M) := by rw [abs_neg]
          have hM_le1 : M ^ 3 ≤ -(2 + |u + 1| + |u - 2| + 1) * M ^ 2 := by
            have hM_eq : M = -(2 + |u + 1| + |u - 2| + 1) := rfl
            calc M ^ 3 = M * M ^ 2 := by ring
              _ ≤ -(2 + |u + 1| + |u - 2| + 1) * M ^ 2 := by rw [← hM_eq]
          have h1 : |u - 2| * (-M) ≤ |u - 2| * M ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg M]) (abs_nonneg _)
          dsimp [g]
          nlinarith [sq_nonneg M, abs_nonneg (u + 1), abs_nonneg (u - 2)]
        obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hM_lt.le hg_cont.continuousOn
          ⟨hM_le, by linarith [hg0]⟩
        refine ⟨a, lt_of_le_of_ne ha_mem.2 fun ha0 ↦ by rw [ha0, hg0] at ha_eq; norm_num at ha_eq,
          ha_eq⟩
      · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
          hg_cont.continuousOn
          (⟨by linarith [hg1], by linarith [hg0]⟩ : (0 : ℝ) ∈ Set.Icc (g 1) (g 0))
        have hc0 : c ≠ 0 := fun h ↦ by rw [h, hg0] at hc_eq; norm_num at hc_eq
        have hc1 : c ≠ 1 := fun h ↦ by rw [h, hg1] at hc_eq; norm_num at hc_eq
        exact ⟨c, ⟨lt_of_le_of_ne hc_mem.1 hc0.symm, lt_of_le_of_ne hc_mem.2 hc1⟩, hc_eq⟩
      · set N : ℝ := 2 + |u + 1| + |u - 2| + 1
        have hN_gt : 1 < N := by
          have := abs_nonneg (u + 1); have := abs_nonneg (u - 2); dsimp [N]; linarith
        have hN_ge : 0 ≤ g N := by
          have hN2 : 2 ≤ N := by
            have := abs_nonneg (u + 1); have := abs_nonneg (u - 2); dsimp [N]; linarith
          have ha1 : -(|u + 1| * N ^ 2) ≤ -(u + 1) * N ^ 2 := by
            have : u + 1 ≤ |u + 1| := le_abs_self _
            nlinarith [sq_nonneg N]
          have ha2 : -(|u - 2| * N) ≤ (u - 2) * N := by
            have : -|u - 2| ≤ u - 2 := neg_abs_le _
            nlinarith
          have hN_ge1 : (2 + |u + 1| + |u - 2| + 1) * N ^ 2 ≤ N ^ 3 := by
            have hN_eq : N = 2 + |u + 1| + |u - 2| + 1 := rfl
            calc (2 + |u + 1| + |u - 2| + 1) * N ^ 2 = N * N ^ 2 := by rw [← hN_eq]
              _ ≤ N ^ 3 := by nlinarith [sq_nonneg N]
          have h1 : |u - 2| * N ≤ |u - 2| * N ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg N]) (abs_nonneg _)
          dsimp [g]
          nlinarith [sq_nonneg N, abs_nonneg (u + 1), abs_nonneg (u - 2)]
        obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc hN_gt.le hg_cont.continuousOn
          ⟨by linarith [hg1], hN_ge⟩
        exact ⟨d, lt_of_le_of_ne hd_mem.1 fun hd1 ↦ by rw [← hd1, hg1] at hd_eq; norm_num at hd_eq,
          hd_eq⟩
    obtain ⟨⟨a₁, ha1_lt, ha1_eq⟩, ⟨c₁, hc1_mem, hc1_eq⟩, ⟨d₁, hd1_gt, hd1_eq⟩⟩ := hcubic u₁
    obtain ⟨⟨a₂, ha2_lt, ha2_eq⟩, ⟨c₂, hc2_mem, hc2_eq⟩, ⟨d₂, hd2_gt, hd2_eq⟩⟩ := hcubic u₂
    have hfactor : ∀ u x : ℝ,
        u ^ 2 - u - ((b : ℝ) - 1) = 0 →
        x ^ 3 - (u + 1) * x ^ 2 + (u - 2) * x + 1 = 0 →
        ((poly6 b).map (algebraMap ℚ ℝ)).eval x = 0 := fun u x hu hx ↦ by
      rw [poly6_identity]
      have hQ : x ^ 3 - x ^ 2 - 2 * x + 1 = u * (x * (x - 1)) := by linarith
      rw [hQ]
      linear_combination (x * (x - 1)) ^ 2 * hu
    have h_u_eq : ∀ x₁ x₂ : ℝ,
        x₁ ^ 3 - (u₁ + 1) * x₁ ^ 2 + (u₁ - 2) * x₁ + 1 = 0 →
        x₂ ^ 3 - (u₂ + 1) * x₂ ^ 2 + (u₂ - 2) * x₂ + 1 = 0 →
        x₁ ≠ x₂ := fun x₁ x₂ hx₁ hx₂ heq ↦ by
      subst heq
      have hR : x₁ * (x₁ - 1) = 0 := by
        have hdiff : (u₁ - u₂) * (x₁ * (x₁ - 1)) = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hu_ne)
      rcases mul_eq_zero.mp hR with h0 | h1
      · simp [h0] at hx₁
      · have : x₁ = 1 := sub_eq_zero.mp h1
        rw [this] at hx₁; ring_nf at hx₁; norm_num at hx₁
    let r : Fin 6 → ℝ := ![a₁, c₁, d₁, a₂, c₂, d₂]
    refine ⟨r, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [r] at hij ⊢
      all_goals first
        | linarith [hc1_mem.1, hc1_mem.2, hc2_mem.1, hc2_mem.2]
        | exact absurd hij (h_u_eq _ _ ha1_eq ha2_eq)
        | exact absurd hij (h_u_eq _ _ hc1_eq hc2_eq)
        | exact absurd hij (h_u_eq _ _ hd1_eq hd2_eq)
        | exact absurd hij.symm (h_u_eq _ _ ha1_eq ha2_eq)
        | exact absurd hij.symm (h_u_eq _ _ hc1_eq hc2_eq)
        | exact absurd hij.symm (h_u_eq _ _ hd1_eq hd2_eq)
    · intro i
      fin_cases i
      · exact hfactor u₁ a₁ (hu_eq u₁ (Or.inl rfl)) ha1_eq
      · exact hfactor u₁ c₁ (hu_eq u₁ (Or.inl rfl)) hc1_eq
      · exact hfactor u₁ d₁ (hu_eq u₁ (Or.inl rfl)) hd1_eq
      · exact hfactor u₂ a₂ (hu_eq u₂ (Or.inr rfl)) ha2_eq
      · exact hfactor u₂ c₂ (hu_eq u₂ (Or.inr rfl)) hc2_eq
      · exact hfactor u₂ d₂ (hu_eq u₂ (Or.inr rfl)) hd2_eq

private lemma linear_root_poly6 {b : ℤ} {r : ℤ} (hr : (poly6Int b).eval r = 0) :
    False := by
  simp only [poly6Int, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one,
    eval_ofNat] at hr
  have hdvd : r ∣ 1 := ⟨-(r ^ 5 - 3 * r ^ 4 - b * r ^ 3 + (2 * b + 5) * r ^ 2 - b * r - 3), by
    linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> omega

private lemma quad_int_factor_poly6 {b : ℤ} (hb : 1 ≤ b) {u c q₃ q₂ q₁ d : ℤ}
    (hf : poly6Int b = (X ^ 2 + C u * X + C c) * (X ^ 4 + C q₃ * X ^ 3 + C q₂ * X ^ 2 +
      C q₁ * X + C d)) :
    b = 2 := by
  have hexp :
      (X ^ 2 + C u * X + C c) * (X ^ 4 + C q₃ * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C d) =
        X ^ 6 + C (u + q₃) * X ^ 5 + C (c + u * q₃ + q₂) * X ^ 4 +
          C (c * q₃ + u * q₂ + q₁) * X ^ 3 + C (c * q₂ + u * q₁ + d) * X ^ 2 +
          C (u * d + c * q₁) * X + C (c * d) := by
    simp only [map_add, map_mul]
    ring
  have hc (k : ℕ) := congrArg (fun p : ℤ[X] ↦ p.coeff k) (hf.trans hexp)
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  have hc5 := hc 5
  simp only [poly6Int, coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X, coeff_C,
    coeff_C_mul, coeff_ofNat_mul] at hc0 hc1 hc2 hc3 hc4 hc5
  norm_num at hc0 hc1 hc2 hc3 hc4 hc5
  have hcd : c * d = 1 := by linarith
  have h5 : u + q₃ = -3 := by linarith
  have h1 : u * d + c * q₁ = -3 := by linarith
  have h4 : c + u * q₃ + q₂ = -b := by linarith
  have h2 : c * q₂ + u * q₁ + d = -b := by linarith
  have h3 : c * q₃ + u * q₂ + q₁ = 2 * b + 5 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hq₃ : q₃ = -3 - u := by omega
    have hq₁ : q₁ = -3 - u := by omega
    have hq₂ : q₂ = u ^ 2 + 3 * u - b - 1 := by
      rw [hq₃] at h4
      nlinarith
    rw [hq₃, hq₁, hq₂] at h3
    have hrel : (u + 2) * (u ^ 2 + u - 5 - b) = 1 := by nlinarith
    have hdvd : u + 2 ∣ 1 := ⟨u ^ 2 + u - 5 - b, hrel.symm⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hu | hu
    · have hu' : u = -1 := by omega
      rw [hu'] at hrel
      norm_num at hrel
      omega
    · have hu' : u = -3 := by omega
      rw [hu'] at hrel
      norm_num at hrel
      omega
  · have hq₃ : q₃ = -3 - u := by omega
    have hq₁ : q₁ = 3 - u := by omega
    have hq₂₁ : q₂ = u ^ 2 + 3 * u + 1 - b := by
      rw [hq₃] at h4
      ring_nf at h4
      linarith
    have hq₂₂ : -q₂ = u ^ 2 - 3 * u + 1 - b := by
      rw [hq₁] at h2
      linear_combination h2
    have hq₂ : q₂ = 3 * u := by linarith
    have hb_eq : b = u ^ 2 + 1 := by linarith
    rw [hq₃, hq₁, hq₂, hb_eq] at h3
    have hu2 : u ^ 2 = 1 := by nlinarith
    linarith

private lemma cubic_int_factor_poly6 {b : ℤ} {a₁ a₀ b₂ b₁ b₀ a₂ : ℤ}
    (hf : poly6Int b = (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) *
      (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀)) :
    ∃ k : ℕ, b = (k : ℤ) ^ 2 + k + 1 := by
  have hexp :
      (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) * (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) =
        X ^ 6 + C (a₂ + b₂) * X ^ 5 + C (a₁ + b₁ + a₂ * b₂) * X ^ 4 +
          C (a₀ + b₀ + a₂ * b₁ + a₁ * b₂) * X ^ 3 + C (a₂ * b₀ + a₀ * b₂ + a₁ * b₁) * X ^ 2 +
          C (a₁ * b₀ + a₀ * b₁) * X + C (a₀ * b₀) := by
    simp only [map_add, map_mul]
    ring
  have hc (k : ℕ) := congrArg (fun p : ℤ[X] ↦ p.coeff k) (hf.trans hexp)
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  have hc5 := hc 5
  simp only [poly6Int, coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X, coeff_C,
    coeff_C_mul, coeff_ofNat_mul] at hc0 hc1 hc2 hc3 hc4 hc5
  norm_num at hc0 hc1 hc2 hc3 hc4 hc5
  have h0 : a₀ * b₀ = 1 := by linarith
  have h5 : a₂ + b₂ = -3 := by linarith
  have h1 : a₁ * b₀ + a₀ * b₁ = -3 := by linarith
  have h4 : a₁ + b₁ + a₂ * b₂ = -b := by linarith
  have h2 : a₂ * b₀ + a₀ * b₂ + a₁ * b₁ = -b := by linarith
  have h3 : a₀ + b₀ + a₂ * b₁ + a₁ * b₂ = 2 * b + 5 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he1 : a₁ + b₁ = -3 := by linarith
    have hap : a₂ * b₂ = 3 - b := by linarith
    have heq : a₁ * b₁ = 3 - b := by linarith
    have hsame : (a₁ - a₂) * (a₁ - b₂) = 0 := by
      have hb1 : b₁ = -3 - a₁ := by omega
      have hquad : a₁ ^ 2 + 3 * a₁ + (3 - b) = 0 := by
        rw [hb1] at heq
        nlinarith
      linear_combination hquad - a₁ * h5 + hap
    rcases mul_eq_zero.mp hsame with h12 | h12'
    · have ha1 : a₁ = a₂ := sub_eq_zero.mp h12
      have hb1 : b₁ = b₂ := by omega
      rw [ha1, hb1] at h3
      have hbad : 2 + 2 * (a₂ * b₂) = 2 * b + 5 := by linarith
      omega
    · have ha1 : a₁ = b₂ := sub_eq_zero.mp h12'
      have hb_eq : b = a₂ ^ 2 + 3 * a₂ + 3 := by
        have : b₂ = -3 - a₂ := by omega
        rw [this] at hap
        nlinarith
      by_cases ha : -1 ≤ a₂
      · refine ⟨(a₂ + 1).toNat, ?_⟩
        have hk : ((a₂ + 1).toNat : ℤ) = a₂ + 1 := Int.toNat_of_nonneg (by omega)
        rw [hk]
        nlinarith
      · refine ⟨(-a₂ - 2).toNat, ?_⟩
        have hk : ((-a₂ - 2).toNat : ℤ) = -a₂ - 2 := Int.toNat_of_nonneg (by omega)
        rw [hk]
        nlinarith
  · have he1 : a₁ + b₁ = 3 := by linarith
    have hap : a₂ * b₂ = -b - 3 := by linarith
    have heq : a₁ * b₁ = -b - 3 := by linarith
    have hsame : (a₁ + a₂) * (a₁ + b₂) = 0 := by
      have hb1 : b₁ = 3 - a₁ := by omega
      have hquad : a₁ ^ 2 - 3 * a₁ + (-b - 3) = 0 := by
        rw [hb1] at heq
        nlinarith
      linear_combination hquad + a₁ * h5 + hap
    rcases mul_eq_zero.mp hsame with h12 | h12'
    · have ha1 : a₁ = -a₂ := eq_neg_of_add_eq_zero_left h12
      have hb1 : b₁ = -b₂ := by omega
      rw [ha1, hb1] at h3
      have hbad : -2 - 2 * (a₂ * b₂) = 2 * b + 5 := by linarith
      omega
    · have ha1 : a₁ = -b₂ := eq_neg_of_add_eq_zero_left h12'
      have hb1 : b₁ = -a₂ := by omega
      rw [ha1, hb1] at h3
      have hbad : -2 - (a₂ ^ 2 + b₂ ^ 2) = 2 * b + 5 := by linarith
      have hsq : a₂ ^ 2 + b₂ ^ 2 = (a₂ + b₂) ^ 2 - 2 * (a₂ * b₂) := by ring
      rw [hsq, h5, hap] at hbad
      omega

/-- For `b ≥ 1`, `poly6 b` is irreducible over `ℚ` iff `b ≠ 2` and `b` is not of the form
`k^2 + k + 1` for `k : ℕ`. -/
theorem deg6_irreducible_iff {b : ℤ} (hb : 1 ≤ b) :
    Irreducible (poly6 b) ↔ b ≠ 2 ∧ ¬ ∃ k : ℕ, b = (k : ℤ) ^ 2 + k + 1 := by
  constructor
  · intro hirr
    refine ⟨?_, ?_⟩
    · rintro rfl
      have hfac := poly6_factor_two
      have h1 : ¬IsUnit ((X ^ 2 - 3 * X + 1) * (X ^ 2 - X - 1) : ℚ[X]) := fun hu ↦ by
        have hd : ((X ^ 2 - 3 * X + 1) * (X ^ 2 - X - 1) : ℚ[X]).natDegree = 4 := by
          compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have h2 : ¬IsUnit (X ^ 2 + X - 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 2 + X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;> contradiction
    · rintro ⟨k, rfl⟩
      have hfac := poly6_factor_cubic k
      have h1 : ¬IsUnit (X ^ 3 - C (((k : ℤ) + 2 : ℤ) : ℚ) * X ^ 2 +
          C (((k : ℤ) - 1 : ℤ) : ℚ) * X + 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 3 - C (((k : ℤ) + 2 : ℤ) : ℚ) * X ^ 2 +
            C (((k : ℤ) - 1 : ℤ) : ℚ) * X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have h2 : ¬IsUnit (X ^ 3 + C (((k : ℤ) - 1 : ℤ) : ℚ) * X ^ 2 -
          C (((k : ℤ) + 2 : ℤ) : ℚ) * X + 1 : ℚ[X]) := fun hu ↦ by
        have hd : (X ^ 3 + C (((k : ℤ) - 1 : ℤ) : ℚ) * X ^ 2 -
            C (((k : ℤ) + 2 : ℤ) : ℚ) * X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;> contradiction
  · rintro ⟨hb2, hnotk⟩
    have hmap : (poly6Int b).map (algebraMap ℤ ℚ) = poly6 b := poly6Int_map_rat b
    rw [← hmap,
      ← (poly6Int_monic b).isPrimitive.irreducible_iff_irreducible_map_fraction_map,
      irreducible_iff]
    refine ⟨fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [poly6Int_natDegree] at hdeg
      omega, fun p q hpq ↦ ?_⟩
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hpq
      exact (poly6Int_monic b).ne_zero hpq
    have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hpq
      exact (poly6Int_monic b).ne_zero hpq
    have hdeg_sum : p.natDegree + q.natDegree = 6 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, poly6Int_natDegree]
    have hmonic_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hpq]
      exact (poly6Int_monic b).leadingCoeff
    have hmonic_step : ∀ u v : ℤ[X], u.Monic → v.Monic → poly6Int b = u * v →
        u.natDegree + v.natDegree = 6 → IsUnit u ∨ IsUnit v := by
      intro u v hum hvm huv hdeg
      by_cases hud : u.natDegree = 0
      · left; rw [Polynomial.eq_one_of_monic_natDegree_zero hum hud]; exact isUnit_one
      · by_cases hvd : v.natDegree = 0
        · right; rw [Polynomial.eq_one_of_monic_natDegree_zero hvm hvd]; exact isUnit_one
        · have hcases : (u.natDegree = 1 ∧ v.natDegree = 5) ∨
              (u.natDegree = 5 ∧ v.natDegree = 1) ∨
              (u.natDegree = 2 ∧ v.natDegree = 4) ∨
              (u.natDegree = 4 ∧ v.natDegree = 2) ∨
              (u.natDegree = 3 ∧ v.natDegree = 3) := by omega
          rcases hcases with ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu2, hv4⟩ | ⟨hu4, hv2⟩ | ⟨hu3, hv3⟩
          · rw [hum.eq_X_add_C hu1] at huv
            have hr : (poly6Int b).eval (-(u.coeff 0)) = 0 := by
              rw [huv, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
            exact absurd hr linear_root_poly6
          · rw [hvm.eq_X_add_C hv1] at huv
            have hr : (poly6Int b).eval (-(v.coeff 0)) = 0 := by
              rw [huv, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, mul_zero]
            exact absurd hr linear_root_poly6
          · rw [monic_eq_deg2 hum hu2, monic_eq_deg4 hvm hv4] at huv
            exact absurd (quad_int_factor_poly6 hb huv) hb2
          · rw [monic_eq_deg4 hum hu4, monic_eq_deg2 hvm hv2, mul_comm] at huv
            exact absurd (quad_int_factor_poly6 hb huv) hb2
          · rw [monic_eq_deg3 hum hu3, monic_eq_deg3 hvm hv3] at huv
            exact absurd (cubic_int_factor_poly6 huv) hnotk
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmonic_mul with ⟨hlp, hlq⟩ | ⟨hlp, hlq⟩
    · exact hmonic_step p q hlp hlq hpq hdeg_sum
    · have hp' : (-p).Monic := by simp [Polynomial.Monic, hlp]
      have hq' : (-q).Monic := by simp [Polynomial.Monic, hlq]
      have hsum' : (-p).natDegree + (-q).natDegree = 6 := by
        simpa [natDegree_neg] using hdeg_sum
      rcases hmonic_step (-p) (-q) hp' hq' (by rw [neg_mul_neg]; exact hpq) hsum' with hu | hu
      · exact Or.inl (by simpa using hu.neg)
      · exact Or.inr (by simpa using hu.neg)

end Papers.arxiv_2503_02122
