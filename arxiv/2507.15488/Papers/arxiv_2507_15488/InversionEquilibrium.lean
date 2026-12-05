module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.Basic

/-!
# Inversion of Electrostatic Equilibrium Configurations (`z ↦ 1 / conj(z)`)

Formalizes Lemma 3.1 (`\label{EqGen}`) of *Optimal polynomial approximants and orthogonal
polynomials on the unit circle. An electrostatic approach* (`arXiv:2507.15488`), Section 3,
together with the root-inversion formula for `Polynomial.circleStar`:

* Under the circle reflection `starPoint z = (starRingEnd ℂ z)⁻¹`, an electrostatic equilibrium
  configuration `{z_1, ..., z_n} ⊂ ℂ \ {0}` in the external field of charges `λ_l ∈ ℝ` at `a_l`
  transforms into an electrostatic equilibrium configuration `{z_1^*, ..., z_n^*}` under the
  reflected charges `λ_l` at `a_l^*` (for `a_l ≠ 0`) plus an additional charge
  `-n + 1 - ∑_{l=1}^N λ_l` located at the origin `0` (`eqGen_of_ne_zero`, `eqGen_of_zero_at`).
* For any split polynomial `P = C c * ∏ j, (X - C (z j))` with `c ≠ 0` and nonzero roots `z_j`,
  its reversed polynomial `Polynomial.circleStar n P` splits over the reflected roots
  `starPoint (z j)` (`circleStar_split_poly`).

## Main declarations

* `Papers.«arxiv-2507.15488».starPoint`: circle reflection `z ↦ (starRingEnd ℂ z)⁻¹`.
* `Papers.«arxiv-2507.15488».eqGen_of_ne_zero`: Lemma 3.1 part (1), when all `a_l ≠ 0`.
* `Papers.«arxiv-2507.15488».eqGen_of_zero_at`: Lemma 3.1 part (2), when `a_{l₀} = 0`.
* `Papers.«arxiv-2507.15488».circleStar_split_poly`: factorization of `Polynomial.circleStar n P`
  over `starPoint (z j)`.

## Source correspondence

`Labuena.tex` (`arXiv:2507.15488`):
* Section 3, Lemma 3.1 (`\label{EqGen}`, parts (1) and (2)): `starPoint`, `eqGen_master_identity`,
  `eqGen_of_ne_zero`, `eqGen_of_zero_at`.
* Section 1 & Section 3 (`\eqref{reversed}`): `circleStar_split_poly`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate

namespace Papers.arxiv_2507_15488

/-! ### Circle Reflection `z ↦ 1 / conj(z)` -/

/-- Circle reflection `z^* = 1 / conj(z) = (starRingEnd ℂ z)⁻¹` (with `starPoint 0 = 0`). -/
def starPoint (z : ℂ) : ℂ :=
  (starRingEnd ℂ z)⁻¹

/-- Definitional unfolding of `starPoint`. -/
theorem starPoint_def (z : ℂ) :
    starPoint z = (starRingEnd ℂ z)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem starPoint_zero : starPoint 0 = 0 := by
  simp [starPoint_def]

@[simp, grind =]
theorem starPoint_one : starPoint 1 = 1 := by
  simp [starPoint_def]

@[simp, grind =]
theorem starPoint_neg_one : starPoint (-1) = -1 := by
  simp [starPoint_def]

@[simp, grind =]
theorem starPoint_invol (z : ℂ) : starPoint (starPoint z) = z := by
  simp [starPoint_def]

theorem starPoint_ne_zero {z : ℂ} (hz : z ≠ 0) : starPoint z ≠ 0 := by
  simp [starPoint_def, hz]

theorem starPoint_injective : Function.Injective starPoint :=
  Function.Involutive.injective starPoint_invol

theorem starPoint_eq_iff {z w : ℂ} : starPoint z = w ↔ z = starPoint w := by
  constructor
  · rintro rfl; exact (starPoint_invol z).symm
  · rintro rfl; exact starPoint_invol w

/-- Algebraic fractional-decomposition identity for `starPoint`: for `z ≠ 0`, `w ≠ 0`, `z ≠ w`,
`conj((z - w)⁻¹) = -(starPoint z) ^ 2 * (-(starPoint z)⁻¹ + (starPoint z - starPoint w)⁻¹)`. -/
theorem inv_sub_eq_neg_sq_mul_starPoint {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) :
    starRingEnd ℂ (z - w)⁻¹ =
      -(starPoint z) ^ 2 * (-(starPoint z)⁻¹ + (starPoint z - starPoint w)⁻¹) := by
  have hzs : starPoint z ≠ 0 := starPoint_ne_zero hz
  have hws : starPoint w ≠ 0 := starPoint_ne_zero hw
  have hdiff : starPoint z - starPoint w ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hzw (starPoint_injective h)
  have hdiff' : starPoint w - starPoint z ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hzw (starPoint_injective h.symm)
  have hz_eq : starRingEnd ℂ z = (starPoint z)⁻¹ := by
    simp [starPoint_def]
  have hw_eq : starRingEnd ℂ w = (starPoint w)⁻¹ := by
    simp [starPoint_def]
  rw [map_inv₀, map_sub, hz_eq, hw_eq]
  field_simp [hzs, hws, hdiff, hdiff']
  ring

/-- Master transformation identity for Lemma 3.1 (`\label{EqGen}`): for distinct nonzero points
`z_1, ..., z_n` and arbitrary external points `a_1, ..., a_N` with `z_k ≠ a_l`,
`conj(∑_{j ≠ k} (z_k - z_j)⁻¹ + ∑_l λ_l / (z_k - a_l))` equals `-(starPoint z_k)^2` times the
reflected force sum with external charges `λ_l` at `starPoint a_l` (for `a_l ≠ 0`) and
`-n + 1 - ∑_l λ_l` at `0`. -/
theorem eqGen_master_identity {n N : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ k : Fin n, z k ≠ 0) {a : Fin N → ℂ} (hza : ∀ (k : Fin n) (l : Fin N), z k ≠ a l)
    (charge : Fin N → ℝ) (k : Fin n) :
    starRingEnd ℂ ((∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) +
        ∑ l : Fin N, (charge l : ℂ) / (z k - a l)) =
      -(starPoint (z k)) ^ 2 *
        ((∑ j ∈ Finset.univ.erase k, (starPoint (z k) - starPoint (z j))⁻¹) +
          ((-(n : ℂ) + 1 - ∑ l : Fin N, (charge l : ℂ)) / starPoint (z k)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0),
            (charge l : ℂ) / (starPoint (z k) - starPoint (a l))) := by
  have hzk0 : z k ≠ 0 := hz0 k
  have hzks0 : starPoint (z k) ≠ 0 := starPoint_ne_zero hzk0
  have hterm1 : starRingEnd ℂ (∑ j ∈ Finset.univ.erase k, (z k - z j)⁻¹) =
      -(starPoint (z k)) ^ 2 *
        (-(((n : ℂ) - 1) / starPoint (z k)) +
          ∑ j ∈ Finset.univ.erase k, (starPoint (z k) - starPoint (z j))⁻¹) := by
    have h1 : ∀ j ∈ Finset.univ.erase k,
        starRingEnd ℂ (z k - z j)⁻¹ = -(starPoint (z k)) ^ 2 *
          (-(starPoint (z k))⁻¹ + (starPoint (z k) - starPoint (z j))⁻¹) := by
      intro j hj
      have hjk : z k ≠ z j := fun h ↦ (Finset.mem_erase.mp hj).1 (hz h).symm
      exact inv_sub_eq_neg_sq_mul_starPoint hzk0 (hz0 j) hjk
    rw [map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      have hpos : 1 ≤ n := Fin.pos k
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [nsmul_eq_mul, hn1]
    congr 1
    ring
  have hterm2 : starRingEnd ℂ (∑ l : Fin N, (charge l : ℂ) / (z k - a l)) =
      -(starPoint (z k)) ^ 2 *
        ((-(∑ l : Fin N, (charge l : ℂ)) / starPoint (z k)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0),
            (charge l : ℂ) / (starPoint (z k) - starPoint (a l))) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N ↦ a l ≠ 0)
      (fun l : Fin N ↦ (charge l : ℂ) / (z k - a l))
    rw [← hsplit, map_add]
    have hne0 : starRingEnd ℂ (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0),
        (charge l : ℂ) / (z k - a l)) =
        -(starPoint (z k)) ^ 2 *
          ((-(∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0), (charge l : ℂ)) /
              starPoint (z k)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0),
              (charge l : ℂ) / (starPoint (z k) - starPoint (a l))) := by
      have h2 : ∀ l ∈ Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0),
          starRingEnd ℂ ((charge l : ℂ) / (z k - a l)) =
            -(starPoint (z k)) ^ 2 *
              (-(charge l : ℂ) / starPoint (z k) +
                (charge l : ℂ) / (starPoint (z k) - starPoint (a l))) := by
        intro l hl
        have hal0 : a l ≠ 0 := (Finset.mem_filter.mp hl).2
        rw [map_div₀, Complex.conj_ofReal, div_eq_mul_inv, ← map_inv₀,
          inv_sub_eq_neg_sq_mul_starPoint hzk0 hal0 (hza k l)]
        ring
      rw [map_sum, Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.sum_neg_distrib]
    have heq0 : starRingEnd ℂ (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ ¬ a l ≠ 0),
        (charge l : ℂ) / (z k - a l)) =
        -(starPoint (z k)) ^ 2 *
          (-(∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ ¬ a l ≠ 0), (charge l : ℂ)) /
            starPoint (z k)) := by
      have h3 : ∀ l ∈ Finset.univ.filter (fun l : Fin N ↦ ¬ a l ≠ 0),
          starRingEnd ℂ ((charge l : ℂ) / (z k - a l)) =
            -(starPoint (z k)) ^ 2 * (-(charge l : ℂ) / starPoint (z k)) := by
        intro l hl
        have hal0 : a l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
        rw [hal0, sub_zero, map_div₀, Complex.conj_ofReal]
        have hzk_eq : starRingEnd ℂ (z k) = (starPoint (z k))⁻¹ := by
          simp [starPoint_def]
        rw [hzk_eq]
        field_simp [hzks0]
      rw [map_sum, Finset.sum_congr rfl h3, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_neg_distrib]
    rw [hne0, heq0, ← mul_add]
    congr 1
    have hsum_c := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N ↦ a l ≠ 0)
      (fun l : Fin N ↦ (charge l : ℂ))
    rw [← hsum_c]
    ring
  rw [map_add, hterm1, hterm2, ← mul_add]
  congr 1
  ring

/-- Lemma 3.1 (`\label{EqGen}`), part (1): if `{z_1, ..., z_n} ⊂ ℂ \ {0}` is in electrostatic
equilibrium under charges `λ_1, ..., λ_N` at nonzero points `a_1, ..., a_N`, then
`{z_1^*, ..., z_n^*}` is in electrostatic equilibrium under charges `λ_l` at `a_l^*` plus an
extra charge `-n + 1 - ∑_{l=1}^N λ_l` located at `0`. -/
theorem eqGen_of_ne_zero {n N : ℕ} {z : Fin n → ℂ} (hz0 : ∀ k : Fin n, z k ≠ 0)
    {a : Fin N → ℂ} (ha0 : ∀ l : Fin N, a l ≠ 0) (charge : Fin N → ℝ)
    (heq : IsElectrostaticEquilibrium z a charge) :
    IsElectrostaticEquilibrium
      (fun k : Fin n ↦ starPoint (z k))
      (Fin.cons (0 : ℂ) (fun l : Fin N ↦ starPoint (a l)))
      (Fin.cons (-(n : ℝ) + 1 - ∑ l : Fin N, charge l) charge) := by
  rw [isElectrostaticEquilibrium_def] at heq ⊢
  rcases heq with ⟨hz_inj, hza, hbal⟩
  refine ⟨starPoint_injective.comp hz_inj, fun k i ↦ ?_, fun k ↦ ?_⟩
  · refine Fin.cases ?_ ?_ i
    · exact starPoint_ne_zero (hz0 k)
    · intro l h
      exact hza k l (starPoint_injective h)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hm := eqGen_master_identity hz_inj hz0 hza charge k
    rw [hbal k, map_zero] at hm
    have hfilt : Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun l _ ↦ ha0 l
    rw [hfilt] at hm
    have hsq_ne : -(starPoint (z k)) ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (starPoint_ne_zero (hz0 k)))
    have hzero := (mul_eq_zero.mp hm.symm).resolve_left hsq_ne
    have hcast : (((-(n : ℝ) + 1 - ∑ l : Fin N, charge l : ℝ) : ℂ)) =
        -(n : ℂ) + 1 - ∑ l : Fin N, (charge l : ℂ) := by
      push_cast; ring
    rw [hcast]
    linear_combination hzero

/-- Lemma 3.1 (`\label{EqGen}`), part (2): if `{z_1, ..., z_n} ⊂ ℂ \ {0}` is in electrostatic
equilibrium under charges `λ_1, ..., λ_N` at `a_1, ..., a_N` with `a_{l₀} = 0` (and `a_l ≠ 0` for
`l ≠ l₀`), then `{z_1^*, ..., z_n^*}` is in electrostatic equilibrium under charges `λ_l` at
`a_l^*` for `l ≠ l₀` and charge `-n + 1 - ∑_{l=1}^N λ_l` at `0`. -/
theorem eqGen_of_zero_at {n N : ℕ} {z : Fin n → ℂ} (hz0 : ∀ k : Fin n, z k ≠ 0)
    {a : Fin N → ℂ} (l₀ : Fin N) (hal0 : a l₀ = 0) (ha_ne : ∀ l : Fin N, l ≠ l₀ → a l ≠ 0)
    (charge : Fin N → ℝ) (heq : IsElectrostaticEquilibrium z a charge) :
    IsElectrostaticEquilibrium
      (fun k : Fin n ↦ starPoint (z k))
      (fun l : Fin N ↦ if l = l₀ then 0 else starPoint (a l))
      (fun l : Fin N ↦ if l = l₀ then (-(n : ℝ) + 1 - ∑ m : Fin N, charge m) else charge l) := by
  rw [isElectrostaticEquilibrium_def] at heq ⊢
  rcases heq with ⟨hz_inj, hza, hbal⟩
  refine ⟨starPoint_injective.comp hz_inj, fun k l ↦ ?_, fun k ↦ ?_⟩
  · split_ifs with hl
    · exact starPoint_ne_zero (hz0 k)
    · exact fun h ↦ hza k l (starPoint_injective h)
  · have hm := eqGen_master_identity hz_inj hz0 hza charge k
    rw [hbal k, map_zero] at hm
    have hsq_ne : -(starPoint (z k)) ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (starPoint_ne_zero (hz0 k)))
    have hfilt : Finset.univ.filter (fun l : Fin N ↦ a l ≠ 0) = Finset.univ.erase l₀ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun h hl ↦ h (hl ▸ hal0), fun h ↦ ha_ne l h⟩
    rw [hfilt] at hm
    have hzero' := (mul_eq_zero.mp hm.symm).resolve_left hsq_ne
    have hsplit : (∑ l : Fin N,
        ((if l = l₀ then (-(n : ℝ) + 1 - ∑ m : Fin N, charge m) else charge l : ℝ) : ℂ) /
          (starPoint (z k) - if l = l₀ then 0 else starPoint (a l))) =
        ((-(n : ℂ) + 1 - ∑ m : Fin N, (charge m : ℂ)) / starPoint (z k)) +
          ∑ l ∈ Finset.univ.erase l₀, (charge l : ℂ) / (starPoint (z k) - starPoint (a l)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
      simp only [↓reduceIte, sub_zero]
      have hcast : (((-(n : ℝ) + 1 - ∑ m : Fin N, charge m : ℝ) : ℂ)) =
          -(n : ℂ) + 1 - ∑ m : Fin N, (charge m : ℂ) := by
        push_cast; ring
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : l ≠ l₀ := (Finset.mem_erase.mp hl).1
      simp [hne]
    rw [hsplit]
    linear_combination hzero'

/-! ### Factorization of `Polynomial.circleStar` over Reflected Roots -/

/-- Reversal of a linear factor `X - C w` (`w ≠ 0`) under `Polynomial.circleStar 1`:
`circleStar 1 (X - C w) = C (-starRingEnd ℂ w) * (X - C (starPoint w))`. -/
theorem circleStar_one_X_sub_C {w : ℂ} (hw : w ≠ 0) :
    circleStar 1 (X - C w) = C (-starRingEnd ℂ w) * (X - C (starPoint w)) := by
  have hws : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw
  ext k
  rw [coeff_circleStar, coeff_C_mul]
  rcases k with _ | _ | k
  · simp [starPoint_def, mul_inv_cancel₀ hws]
  · simp
  · simp [coeff_X]

/-- Multiplicativity of `Polynomial.circleStar` when degrees match the reversal indices:
if `p.degree ≤ m` and `q.degree ≤ n`, then
`circleStar (m + n) (p * q) = circleStar m p * circleStar n q`. -/
theorem circleStar_add_mul {m n : ℕ} {p q : ℂ[X]}
    (hp : p.degree ≤ (m : WithBot ℕ)) (hq : q.degree ≤ (n : WithBot ℕ)) :
    circleStar (m + n) (p * q) = circleStar m p * circleStar n q := by
  have hpq : (p * q).degree ≤ ((m + n : ℕ) : WithBot ℕ) := by
    calc (p * q).degree ≤ p.degree + q.degree := degree_mul_le p q
      _ ≤ (m : WithBot ℕ) + (n : WithBot ℕ) := add_le_add hp hq
      _ = ((m + n : ℕ) : WithBot ℕ) := by norm_cast
  refine Polynomial.funext fun w ↦ ?_
  by_cases hw : w = 0
  · subst hw
    rw [eval_mul, eval_circleStar_zero, eval_circleStar_zero, eval_circleStar_zero,
      coeff_mul, map_sum, Finset.sum_eq_single (m, n)]
    · rw [map_mul]
    · intro ab hab hne
      have hab_eq : ab.1 + ab.2 = m + n := Finset.mem_antidiagonal.mp hab
      have hgt : m < ab.1 ∨ n < ab.2 := by
        by_contra hle
        push Not at hle
        exact hne (Prod.ext (by omega) (by omega))
      rcases hgt with hm | hn
      · rw [coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hm)),
          zero_mul, map_zero]
      · rw [coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hq (WithBot.coe_lt_coe.mpr hn)),
          mul_zero, map_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
  · rw [eval_mul, eval_circleStar_eq_pow_mul_conj_eval (m + n) hpq hw,
      eval_circleStar_eq_pow_mul_conj_eval m hp hw,
      eval_circleStar_eq_pow_mul_conj_eval n hq hw, eval_mul, map_mul, pow_add]
    ring

/-- For any split polynomial `P = C c * ∏ j : Fin n, (X - C (z j))` (`c ≠ 0`) with nonzero roots
`z_j`, `Polynomial.circleStar n P` splits over the reflected roots `starPoint (z j)`:
`circleStar n P = C (conj c * ∏ j, (-conj (z j))) * ∏ j, (X - C (starPoint (z j)))`. -/
theorem circleStar_split_poly {n : ℕ} {c : ℂ} {z : Fin n → ℂ} (hz0 : ∀ j : Fin n, z j ≠ 0)
    {P : ℂ[X]} (hP : P = C c * ∏ j : Fin n, (X - C (z j))) :
    circleStar n P =
      C (starRingEnd ℂ c * ∏ j : Fin n, (-starRingEnd ℂ (z j))) *
        ∏ j : Fin n, (X - C (starPoint (z j))) := by
  have hprod : ∀ (s : Finset (Fin n)),
      circleStar s.card (∏ j ∈ s, (X - C (z j))) =
        C (∏ j ∈ s, (-starRingEnd ℂ (z j))) * ∏ j ∈ s, (X - C (starPoint (z j))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [circleStar_def]
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.prod_insert ha, add_comm s.card 1]
      rw [circleStar_add_mul (m := 1) (n := s.card) (degree_X_sub_C (z a)).le (by
          refine (degree_prod_le _ _).trans ?_
          have h1 : ∑ j ∈ s, (X - C (z j)).degree = (s.card : WithBot ℕ) := by
            simp [degree_X_sub_C]
          rw [h1]),
        circleStar_one_X_sub_C (hz0 a), ih, map_mul]
      ring
  rw [hP]
  conv_lhs => arg 1; rw [← zero_add n]
  rw [circleStar_add_mul (m := 0) (n := n) degree_C_le (by
    refine (degree_prod_le _ _).trans ?_
    have h1 : ∑ j : Fin n, (X - C (z j)).degree = (n : WithBot ℕ) := by
      simp [degree_X_sub_C]
    rw [h1])]
  have hc0 : circleStar 0 (C c) = C (starRingEnd ℂ c) := by simp [circleStar_def]
  have hprod_univ := hprod Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hprod_univ
  rw [hc0, hprod_univ, map_mul, mul_assoc]

end Papers.arxiv_2507_15488
