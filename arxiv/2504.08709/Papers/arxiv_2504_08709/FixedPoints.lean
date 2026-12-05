module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HurwitzPrimeShell

/-!
# Fixed Points of the Metacommutation Map

This module formalizes Section 3 of Leite and Machiavelo (`arXiv:2504.08709v1`) on fixed points of
the metacommutation permutation `τ_{ξ,p}` on `HurwitzPrimeClass p` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.leftFactorsOfNorm`,
  `Papers.arxiv_2504_08709.rightFactorsOfNorm`: sets `L_m(α)` and `R_m(α)` of left and right
  Hurwitz divisors of `α` of reduced norm `m`.
* `Papers.arxiv_2504_08709.mem_left_inter_right_factors_iff`,
  `Papers.arxiv_2504_08709.nonempty_left_inter_right_factors_iff`: characterization of common
  left and right norm-`m` factors of a Hurwitz quaternion `α` via cross-congruences on scaled
  coordinates `scaledCoord` for odd `m ∣ α.normSq` (generalizing the primitive-quaternion
  hypothesis in `\label{CommF}`).
* `Papers.arxiv_2504_08709.metacommutationPerm_fixed_iff_scaledCoord_dvd`,
  `Papers.arxiv_2504_08709.metacommutationPerm_fixed_iff_scaledCoord_dvd_of_factorization`:
  congruence criterion modulo an odd prime `p` for `⟦π⟧` to be fixed by `τ_{ξ,p}`.
* `Papers.arxiv_2504_08709.fixedTestQuat`,
  `Papers.arxiv_2504_08709.metacommutationPerm_fixed_iff_re_mul_dvd`,
  `Papers.arxiv_2504_08709.metacommutationPerm_fixed_iff_two_mul_re_dvd`: three-equation fixed-
  point criterion for Lipschitz representatives `π₀ : ℍ[ℤ]` (`p ∣ Re(δ_r π ξ)` for type `(I)` `ξ`
  and `p ∣ tr (δ_r π ξ) = 2 Re(δ_r π ξ)` in general, including `π₀.re = 0`).

## Source correspondence

* Section 3 (`MetaCycleStructure_08042025.tex`, lines 479–504): left and right norm-`m` factor
  sets `L_m(α)` and `R_m(α)` (`leftFactorsOfNorm`, `rightFactorsOfNorm`).
* Section 3 (`MetaCycleStructure_08042025.tex`, lines 519–532):
  `mem_left_inter_right_factors_iff`, `mem_left_inter_right_factors_iff'`,
  `nonempty_left_inter_right_factors_iff`.
* Section 3 (`MetaCycleStructure_08042025.tex`, lines 548–560):
  `metacommutationPerm_fixed_iff_scaledCoord_dvd`,
  `metacommutationPerm_fixed_iff_scaledCoord_dvd_of_factorization`,
  `exists_lipschitz_rep_with_re_ne_zero`.
* Section 3 (`MetaCycleStructure_08042025.tex`, lines 619–628):
  `fixedTestQuat`, `metacommutationPerm_fixed_iff_re_mul_dvd`,
  `metacommutationPerm_fixed_iff_two_mul_re_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2504_08709

/-! ### Part 1: Left and right norm-`m` factor sets -/

/-- The set `L_m(α)` of left Hurwitz divisors `β` of `α` having reduced norm `m`. -/
def leftFactorsOfNorm (m : ℕ) (α : HurwitzQuaternion) : Set HurwitzQuaternion :=
  {β | β.normSq = (m : ℤ) ∧ ∃ γ : HurwitzQuaternion, α = β * γ}

/-- Defining formula for `leftFactorsOfNorm`. -/
theorem leftFactorsOfNorm_def (m : ℕ) (α : HurwitzQuaternion) :
    leftFactorsOfNorm m α = {β | β.normSq = (m : ℤ) ∧ ∃ γ : HurwitzQuaternion, α = β * γ} := rfl

/-- Membership characterization for `leftFactorsOfNorm`. -/
@[simp, grind =] theorem mem_leftFactorsOfNorm_iff {m : ℕ} {α β : HurwitzQuaternion} :
    β ∈ leftFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧ ∃ γ : HurwitzQuaternion, α = β * γ := Iff.rfl

/-- The set `R_m(α)` of right Hurwitz divisors `β` of `α` having reduced norm `m`. -/
def rightFactorsOfNorm (m : ℕ) (α : HurwitzQuaternion) : Set HurwitzQuaternion :=
  {β | β.normSq = (m : ℤ) ∧ ∃ γ' : HurwitzQuaternion, α = γ' * β}

/-- Defining formula for `rightFactorsOfNorm`. -/
theorem rightFactorsOfNorm_def (m : ℕ) (α : HurwitzQuaternion) :
    rightFactorsOfNorm m α = {β | β.normSq = (m : ℤ) ∧ ∃ γ' : HurwitzQuaternion, α = γ' * β} := rfl

/-- Membership characterization for `rightFactorsOfNorm`. -/
@[simp, grind =] theorem mem_rightFactorsOfNorm_iff {m : ℕ} {α β : HurwitzQuaternion} :
    β ∈ rightFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧ ∃ γ' : HurwitzQuaternion, α = γ' * β := Iff.rfl

private lemma intCast_nat_ne_zero {m : ℕ} (hm : m ≠ 0) :
    ((m : ℤ) : HurwitzQuaternion) ≠ 0 := by
  intro h0
  have ha := congrArg HurwitzQuaternion.a h0
  rw [HurwitzQuaternion.a_intCast, HurwitzQuaternion.a_zero] at ha
  exact hm (Int.ofNat.inj ha)

/-- For nonzero `m`, a quaternion `β` of norm `m` lies in `L_m(α)` if and only if `m` divides
`star β * α` in `HurwitzQuaternion`. -/
theorem mem_leftFactorsOfNorm_iff_dvd {m : ℕ} (hm : m ≠ 0) {α β : HurwitzQuaternion} :
    β ∈ leftFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧ ((m : ℤ) : HurwitzQuaternion) ∣ star β * α := by
  rw [mem_leftFactorsOfNorm_iff]
  constructor
  · rintro ⟨hβ, γ, rfl⟩
    refine ⟨hβ, ⟨γ, ?_⟩⟩
    rw [← mul_assoc, HurwitzQuaternion.star_mul_self, hβ]
  · rintro ⟨hβ, γ, hγ⟩
    refine ⟨hβ, ⟨γ, ?_⟩⟩
    apply TauCeti.GaussThreeSquares.mul_left_cancel_hurwitz (intCast_nat_ne_zero hm)
    calc ((m : ℤ) : HurwitzQuaternion) * α
        = (β * star β) * α := by rw [HurwitzQuaternion.mul_star_self, hβ]
      _ = β * (star β * α) := mul_assoc _ _ _
      _ = β * (((m : ℤ) : HurwitzQuaternion) * γ) := by rw [hγ]
      _ = (β * ((m : ℤ) : HurwitzQuaternion)) * γ := (mul_assoc _ _ _).symm
      _ = (((m : ℤ) : HurwitzQuaternion) * β) * γ := by rw [intCast_mul_comm]
      _ = ((m : ℤ) : HurwitzQuaternion) * (β * γ) := mul_assoc _ _ _

/-- For nonzero `m`, a quaternion `β` of norm `m` lies in `R_m(α)` if and only if `m` divides
`α * star β` in `HurwitzQuaternion`. -/
theorem mem_rightFactorsOfNorm_iff_dvd {m : ℕ} (hm : m ≠ 0) {α β : HurwitzQuaternion} :
    β ∈ rightFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧ ((m : ℤ) : HurwitzQuaternion) ∣ α * star β := by
  rw [mem_rightFactorsOfNorm_iff]
  constructor
  · rintro ⟨hβ, γ', rfl⟩
    refine ⟨hβ, ⟨γ', ?_⟩⟩
    rw [mul_assoc, HurwitzQuaternion.mul_star_self, hβ, intCast_mul_comm]
  · rintro ⟨hβ, γ', hγ'⟩
    refine ⟨hβ, ⟨γ', ?_⟩⟩
    apply mul_right_cancel_hurwitz (intCast_nat_ne_zero hm)
    calc α * ((m : ℤ) : HurwitzQuaternion)
        = α * (star β * β) := by rw [HurwitzQuaternion.star_mul_self, hβ]
      _ = (α * star β) * β := (mul_assoc _ _ _).symm
      _ = (((m : ℤ) : HurwitzQuaternion) * γ') * β := by rw [hγ']
      _ = (γ' * ((m : ℤ) : HurwitzQuaternion)) * β := by rw [intCast_mul_comm]
      _ = (γ' * β) * ((m : ℤ) : HurwitzQuaternion) := by
            rw [mul_assoc, intCast_mul_comm (m : ℤ) β, ← mul_assoc]

/-- For nonzero `m`, a quaternion `β` lies in `L_m(α) ∩ R_m(α)` if and only if `β.normSq = m` and
`m` divides both `star β * α` and `α * star β` in `HurwitzQuaternion`. -/
theorem mem_left_inter_right_factors_iff_dvd {m : ℕ} (hm : m ≠ 0) {α β : HurwitzQuaternion} :
    β ∈ leftFactorsOfNorm m α ∩ rightFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧
        ((m : ℤ) : HurwitzQuaternion) ∣ star β * α ∧
        ((m : ℤ) : HurwitzQuaternion) ∣ α * star β := by
  rw [Set.mem_inter_iff, mem_leftFactorsOfNorm_iff_dvd hm, mem_rightFactorsOfNorm_iff_dvd hm]
  tauto

/-! ### Part 2: Common norm-`m` factors and cross-congruences -/

private lemma odd_dvd_two_mul_iff {m : ℕ} (hm : Odd m) {z : ℤ} :
    (m : ℤ) ∣ 2 * z ↔ (m : ℤ) ∣ z := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨k, hk⟩ := hm
    have hm_eq : (m : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    refine ⟨z - (k : ℤ) * q, ?_⟩
    calc z = (2 * (k : ℤ) + 1) * z - (k : ℤ) * (2 * z) := by ring
      _ = (m : ℤ) * z - (k : ℤ) * ((m : ℤ) * q) := by rw [← hm_eq, hq]
      _ = (m : ℤ) * (z - (k : ℤ) * q) := by ring
  · rintro ⟨q, rfl⟩
    exact ⟨2 * q, by ring⟩

private lemma dvd_of_intCast_iff_forall_twoCoord {m : ℕ} (hm : Odd m) (x : HurwitzQuaternion) :
    ((m : ℤ) : HurwitzQuaternion) ∣ x ↔ ∀ i : Fin 4, (m : ℤ) ∣ twoCoord x i := by
  rw [dvd_of_intCast_iff_coord]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩ i
    fin_cases i
    · simpa [twoCoord_zero, tr_def] using dvd_add (dvd_mul_of_dvd_right ha 2) hd
    · simpa [twoCoord_one] using dvd_add (dvd_mul_of_dvd_right hb 2) hd
    · simpa [twoCoord_two] using dvd_add (dvd_mul_of_dvd_right hc 2) hd
    · simpa [twoCoord_three] using hd
  · intro h
    have h0 : (m : ℤ) ∣ 2 * x.a + x.d := by simpa [twoCoord_zero, tr_def] using h 0
    have h1 : (m : ℤ) ∣ 2 * x.b + x.d := by simpa [twoCoord_one] using h 1
    have h2 : (m : ℤ) ∣ 2 * x.c + x.d := by simpa [twoCoord_two] using h 2
    have hd : (m : ℤ) ∣ x.d := by simpa [twoCoord_three] using h 3
    have ha2 : (m : ℤ) ∣ 2 * x.a := by simpa using dvd_sub h0 hd
    have hb2 : (m : ℤ) ∣ 2 * x.b := by simpa using dvd_sub h1 hd
    have hc2 : (m : ℤ) ∣ 2 * x.c := by simpa using dvd_sub h2 hd
    exact ⟨(odd_dvd_two_mul_iff hm).mp ha2, (odd_dvd_two_mul_iff hm).mp hb2,
      (odd_dvd_two_mul_iff hm).mp hc2, hd⟩

private lemma odd_dvd_twoCoord_cross_iff_scaledCoord {m : ℕ} (hm : Odd m)
    (α β : HurwitzQuaternion) (i j : Fin 4) :
    (m : ℤ) ∣ twoCoord α i * twoCoord β j - twoCoord α j * twoCoord β i ↔
      (m : ℤ) ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i := by
  rw [twoCoord_eq_mul_scaledCoord α i, twoCoord_eq_mul_scaledCoord α j,
    twoCoord_eq_mul_scaledCoord β i, twoCoord_eq_mul_scaledCoord β j]
  have hmul :
      (if IsLipschitz α then (2 : ℤ) else 1) * scaledCoord α i *
          ((if IsLipschitz β then (2 : ℤ) else 1) * scaledCoord β j) -
        (if IsLipschitz α then (2 : ℤ) else 1) * scaledCoord α j *
          ((if IsLipschitz β then (2 : ℤ) else 1) * scaledCoord β i) =
      (if IsLipschitz α then (2 : ℤ) else 1) *
        ((if IsLipschitz β then (2 : ℤ) else 1) *
          (scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i)) := by
    ring
  rw [hmul]
  have hdvd_mul : ∀ (x : HurwitzQuaternion) (z : ℤ),
      ((m : ℤ) ∣ (if IsLipschitz x then (2 : ℤ) else 1) * z) ↔ (m : ℤ) ∣ z := by
    intro x z
    split_ifs
    · exact odd_dvd_two_mul_iff hm
    · simp
  rw [hdvd_mul α, hdvd_mul β]

private lemma sq_dvd_sq_iff_dvd {a b : ℤ} : a ^ 2 ∣ b ^ 2 ↔ a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)

private lemma twoCoord_star_mul_zero (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 0 = twoCoord (α * star β) 0 := by
  simp only [twoCoord_zero]
  exact tr_mul_comm (star β) α

private lemma twoCoord_star_mul_add_one (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 1 + twoCoord (α * star β) 1 =
      twoCoord α 1 * twoCoord β 0 - twoCoord α 0 * twoCoord β 1 := by
  simp only [twoCoord_zero, twoCoord_one, tr_def, HurwitzQuaternion.b_mul,
    HurwitzQuaternion.d_mul, HurwitzQuaternion.a_star, HurwitzQuaternion.b_star,
    HurwitzQuaternion.c_star, HurwitzQuaternion.d_star]
  ring

private lemma twoCoord_star_mul_sub_one (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 1 - twoCoord (α * star β) 1 =
      twoCoord α 2 * twoCoord β 3 - twoCoord α 3 * twoCoord β 2 := by
  simp only [twoCoord_one, twoCoord_two, twoCoord_three, HurwitzQuaternion.b_mul,
    HurwitzQuaternion.d_mul, HurwitzQuaternion.a_star, HurwitzQuaternion.b_star,
    HurwitzQuaternion.c_star, HurwitzQuaternion.d_star]
  ring

private lemma twoCoord_star_mul_add_two (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 2 + twoCoord (α * star β) 2 =
      twoCoord α 2 * twoCoord β 0 - twoCoord α 0 * twoCoord β 2 := by
  simp only [twoCoord_zero, twoCoord_two, tr_def, HurwitzQuaternion.c_mul,
    HurwitzQuaternion.d_mul, HurwitzQuaternion.a_star, HurwitzQuaternion.b_star,
    HurwitzQuaternion.c_star, HurwitzQuaternion.d_star]
  ring

private lemma twoCoord_star_mul_sub_two (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 2 - twoCoord (α * star β) 2 =
      twoCoord α 3 * twoCoord β 1 - twoCoord α 1 * twoCoord β 3 := by
  simp only [twoCoord_one, twoCoord_two, twoCoord_three, HurwitzQuaternion.c_mul,
    HurwitzQuaternion.d_mul, HurwitzQuaternion.a_star, HurwitzQuaternion.b_star,
    HurwitzQuaternion.c_star, HurwitzQuaternion.d_star]
  ring

private lemma twoCoord_star_mul_add_three (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 3 + twoCoord (α * star β) 3 =
      twoCoord α 3 * twoCoord β 0 - twoCoord α 0 * twoCoord β 3 := by
  simp only [twoCoord_zero, twoCoord_three, tr_def, HurwitzQuaternion.d_mul,
    HurwitzQuaternion.a_star, HurwitzQuaternion.b_star, HurwitzQuaternion.c_star,
    HurwitzQuaternion.d_star]
  ring

private lemma twoCoord_star_mul_sub_three (α β : HurwitzQuaternion) :
    twoCoord (star β * α) 3 - twoCoord (α * star β) 3 =
      twoCoord α 1 * twoCoord β 2 - twoCoord α 2 * twoCoord β 1 := by
  simp only [twoCoord_one, twoCoord_two, twoCoord_three, HurwitzQuaternion.d_mul,
    HurwitzQuaternion.a_star, HurwitzQuaternion.b_star, HurwitzQuaternion.c_star,
    HurwitzQuaternion.d_star]
  ring

/-- Equivalence between cross-divisibility over distinct indices `i ≠ j` and over all index pairs
`i, j : Fin 4` for `scaledCoord`. -/
theorem forall_ne_scaledCoord_cross_dvd_iff (α β : HurwitzQuaternion) (m : ℤ) :
    (∀ i j : Fin 4, i ≠ j →
        m ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i) ↔
      ∀ i j : Fin 4,
        m ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i := by
  refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  by_cases hij : i = j
  · subst hij; simp
  · exact h i j hij

/-- Characterization of common left and right norm-`m` Hurwitz divisors: for odd `m` dividing
`α.normSq`, `β ∈ L_m(α) ∩ R_m(α)` if and only if `β.normSq = m` and
`m ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i` for all `i ≠ j`. -/
theorem mem_left_inter_right_factors_iff (α β : HurwitzQuaternion) {m : ℕ}
    (hm : Odd m) (hdvd : (m : ℤ) ∣ α.normSq) :
    β ∈ leftFactorsOfNorm m α ∩ rightFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧
        ∀ i j : Fin 4, i ≠ j →
          (m : ℤ) ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i := by
  have hm_ne : m ≠ 0 := hm.pos.ne'
  rw [mem_left_inter_right_factors_iff_dvd hm_ne]
  constructor
  · rintro ⟨hβ, hL, hR⟩
    refine ⟨hβ, fun i j hij ↦ (odd_dvd_twoCoord_cross_iff_scaledCoord hm α β i j).mp ?_⟩
    have hL' := (dvd_of_intCast_iff_forall_twoCoord hm (star β * α)).mp hL
    have hR' := (dvd_of_intCast_iff_forall_twoCoord hm (α * star β)).mp hR
    have hadd1 : (m : ℤ) ∣ twoCoord α 1 * twoCoord β 0 - twoCoord α 0 * twoCoord β 1 := by
      rw [← twoCoord_star_mul_add_one]; exact dvd_add (hL' 1) (hR' 1)
    have hsub1 : (m : ℤ) ∣ twoCoord α 2 * twoCoord β 3 - twoCoord α 3 * twoCoord β 2 := by
      rw [← twoCoord_star_mul_sub_one]; exact dvd_sub (hL' 1) (hR' 1)
    have hadd2 : (m : ℤ) ∣ twoCoord α 2 * twoCoord β 0 - twoCoord α 0 * twoCoord β 2 := by
      rw [← twoCoord_star_mul_add_two]; exact dvd_add (hL' 2) (hR' 2)
    have hsub2 : (m : ℤ) ∣ twoCoord α 3 * twoCoord β 1 - twoCoord α 1 * twoCoord β 3 := by
      rw [← twoCoord_star_mul_sub_two]; exact dvd_sub (hL' 2) (hR' 2)
    have hadd3 : (m : ℤ) ∣ twoCoord α 3 * twoCoord β 0 - twoCoord α 0 * twoCoord β 3 := by
      rw [← twoCoord_star_mul_add_three]; exact dvd_add (hL' 3) (hR' 3)
    have hsub3 : (m : ℤ) ∣ twoCoord α 1 * twoCoord β 2 - twoCoord α 2 * twoCoord β 1 := by
      rw [← twoCoord_star_mul_sub_three]; exact dvd_sub (hL' 3) (hR' 3)
    have hneg : ∀ x y : ℤ, (m : ℤ) ∣ x - y → (m : ℤ) ∣ y - x := fun x y h ↦ by
      simpa using dvd_neg.mpr h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hneg _ _ hadd1
    · exact hneg _ _ hadd2
    · exact hneg _ _ hadd3
    · exact hadd1
    · exact absurd rfl hij
    · exact hsub3
    · exact hneg _ _ hsub2
    · exact hadd2
    · exact hneg _ _ hsub3
    · exact absurd rfl hij
    · exact hsub1
    · exact hadd3
    · exact hsub2
    · exact hneg _ _ hsub1
    · exact absurd rfl hij
  · rintro ⟨hβ, hcross⟩
    have hcross_two : ∀ i j : Fin 4,
        (m : ℤ) ∣ twoCoord α i * twoCoord β j - twoCoord α j * twoCoord β i := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · exact (odd_dvd_twoCoord_cross_iff_scaledCoord hm α β i j).mpr (hcross i j hij)
    have hL1 : (m : ℤ) ∣ twoCoord (star β * α) 1 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (star β * α) 1 =
          (twoCoord (star β * α) 1 + twoCoord (α * star β) 1) +
            (twoCoord (star β * α) 1 - twoCoord (α * star β) 1) := by ring
      rw [heq, twoCoord_star_mul_add_one, twoCoord_star_mul_sub_one]
      exact dvd_add (hcross_two 1 0) (hcross_two 2 3)
    have hR1 : (m : ℤ) ∣ twoCoord (α * star β) 1 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (α * star β) 1 =
          (twoCoord (star β * α) 1 + twoCoord (α * star β) 1) -
            (twoCoord (star β * α) 1 - twoCoord (α * star β) 1) := by ring
      rw [heq, twoCoord_star_mul_add_one, twoCoord_star_mul_sub_one]
      exact dvd_sub (hcross_two 1 0) (hcross_two 2 3)
    have hL2 : (m : ℤ) ∣ twoCoord (star β * α) 2 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (star β * α) 2 =
          (twoCoord (star β * α) 2 + twoCoord (α * star β) 2) +
            (twoCoord (star β * α) 2 - twoCoord (α * star β) 2) := by ring
      rw [heq, twoCoord_star_mul_add_two, twoCoord_star_mul_sub_two]
      exact dvd_add (hcross_two 2 0) (hcross_two 3 1)
    have hR2 : (m : ℤ) ∣ twoCoord (α * star β) 2 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (α * star β) 2 =
          (twoCoord (star β * α) 2 + twoCoord (α * star β) 2) -
            (twoCoord (star β * α) 2 - twoCoord (α * star β) 2) := by ring
      rw [heq, twoCoord_star_mul_add_two, twoCoord_star_mul_sub_two]
      exact dvd_sub (hcross_two 2 0) (hcross_two 3 1)
    have hL3 : (m : ℤ) ∣ twoCoord (star β * α) 3 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (star β * α) 3 =
          (twoCoord (star β * α) 3 + twoCoord (α * star β) 3) +
            (twoCoord (star β * α) 3 - twoCoord (α * star β) 3) := by ring
      rw [heq, twoCoord_star_mul_add_three, twoCoord_star_mul_sub_three]
      exact dvd_add (hcross_two 3 0) (hcross_two 1 2)
    have hR3 : (m : ℤ) ∣ twoCoord (α * star β) 3 := by
      rw [← odd_dvd_two_mul_iff hm]
      have heq : 2 * twoCoord (α * star β) 3 =
          (twoCoord (star β * α) 3 + twoCoord (α * star β) 3) -
            (twoCoord (star β * α) 3 - twoCoord (α * star β) 3) := by ring
      rw [heq, twoCoord_star_mul_add_three, twoCoord_star_mul_sub_three]
      exact dvd_sub (hcross_two 3 0) (hcross_two 1 2)
    have hnorm_sq : (m : ℤ) ^ 2 ∣ 4 * (star β * α).normSq := by
      rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_star, hβ]
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨4 * t, ?_⟩
      rw [ht]
      ring
    rw [four_mul_normSq_eq_sum_twoCoord_sq, Fin.sum_univ_four] at hnorm_sq
    have hL0_sq : (m : ℤ) ^ 2 ∣ (twoCoord (star β * α) 0) ^ 2 := by
      have h1 : (m : ℤ) ^ 2 ∣ (twoCoord (star β * α) 1) ^ 2 := pow_dvd_pow_of_dvd hL1 2
      have h2 : (m : ℤ) ^ 2 ∣ (twoCoord (star β * α) 2) ^ 2 := pow_dvd_pow_of_dvd hL2 2
      have h3 : (m : ℤ) ^ 2 ∣ (twoCoord (star β * α) 3) ^ 2 := pow_dvd_pow_of_dvd hL3 2
      have hsum123 : (m : ℤ) ^ 2 ∣
          (twoCoord (star β * α) 1) ^ 2 + (twoCoord (star β * α) 2) ^ 2 +
            (twoCoord (star β * α) 3) ^ 2 := dvd_add (dvd_add h1 h2) h3
      have hdiff := dvd_sub hnorm_sq hsum123
      simpa [add_assoc] using hdiff
    have hL0 : (m : ℤ) ∣ twoCoord (star β * α) 0 := sq_dvd_sq_iff_dvd.mp hL0_sq
    have hR0 : (m : ℤ) ∣ twoCoord (α * star β) 0 := by
      rw [← twoCoord_star_mul_zero]; exact hL0
    refine ⟨hβ, (dvd_of_intCast_iff_forall_twoCoord hm (star β * α)).mpr ?_,
      (dvd_of_intCast_iff_forall_twoCoord hm (α * star β)).mpr ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption

/-- Variant of `mem_left_inter_right_factors_iff` quantifying over all pairs `i, j : Fin 4`. -/
theorem mem_left_inter_right_factors_iff' (α β : HurwitzQuaternion) {m : ℕ}
    (hm : Odd m) (hdvd : (m : ℤ) ∣ α.normSq) :
    β ∈ leftFactorsOfNorm m α ∩ rightFactorsOfNorm m α ↔
      β.normSq = (m : ℤ) ∧
        ∀ i j : Fin 4,
          (m : ℤ) ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i := by
  rw [mem_left_inter_right_factors_iff α β hm hdvd, forall_ne_scaledCoord_cross_dvd_iff]

/-- Existence criterion for common left and right norm-`m` Hurwitz divisors: for odd `m` dividing
`α.normSq`, `L_m(α) ∩ R_m(α)` is nonempty if and only if there exists `β` of norm `m` satisfying
the scaled-coordinate cross-congruences modulo `m`. -/
theorem nonempty_left_inter_right_factors_iff (α : HurwitzQuaternion) {m : ℕ}
    (hm : Odd m) (hdvd : (m : ℤ) ∣ α.normSq) :
    (leftFactorsOfNorm m α ∩ rightFactorsOfNorm m α).Nonempty ↔
      ∃ β : HurwitzQuaternion, β.normSq = (m : ℤ) ∧
        ∀ i j : Fin 4, i ≠ j →
          (m : ℤ) ∣ scaledCoord α i * scaledCoord β j - scaledCoord α j * scaledCoord β i :=
  exists_congr fun β ↦ mem_left_inter_right_factors_iff α β hm hdvd

/-! ### Part 3: Cross-congruence fixed-point criterion and Lipschitz representatives -/

/-- Auxiliary norm deduction: if `α = π * ξ` with `α.normSq = p * q`, `p` prime, and
`π : HurwitzPrimeAbove p`, then `ξ.normSq = q`. -/
theorem normSq_right_of_mul_eq {p q : ℕ} (hp : p.Prime) {α : HurwitzQuaternion}
    (hα : α.normSq = (p : ℤ) * (q : ℤ)) (π : HurwitzPrimeAbove p) {ξ : HurwitzQuaternion}
    (hfact : α = (π : HurwitzQuaternion) * ξ) :
    ξ.normSq = (q : ℤ) := by
  have hn := congrArg HurwitzQuaternion.normSq hfact
  rw [hα, HurwitzQuaternion.normSq_mul, HurwitzPrimeAbove.normSq_coe] at hn
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  nlinarith

/-- Cross-congruence characterization of fixed points of `τ_{ξ,p}`: for distinct primes `p ≠ q`
with `p ≠ 2`, `ξ.normSq = q`, and `π : HurwitzPrimeAbove p`, `⟦π⟧` is fixed by `τ_{ξ,p}` if and
only if `(p : ℤ)` divides `scaledCoord (π * ξ) i * scaledCoord π j - scaledCoord (π * ξ) j *
scaledCoord π i` for all `i ≠ j`. -/
theorem metacommutationPerm_fixed_iff_scaledCoord_dvd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (π : HurwitzPrimeAbove p) :
    metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π⟧ ↔
      ∀ i j : Fin 4, i ≠ j →
        (p : ℤ) ∣ scaledCoord ((π : HurwitzQuaternion) * ξ) i *
            scaledCoord (π : HurwitzQuaternion) j -
          scaledCoord ((π : HurwitzQuaternion) * ξ) j *
            scaledCoord (π : HurwitzQuaternion) i := by
  rw [metacommutationPerm_mk_eq_self_iff]
  set α : HurwitzQuaternion := (π : HurwitzQuaternion) * ξ
  have hmem :
      (π : HurwitzQuaternion) ∈ leftFactorsOfNorm p α ∩ rightFactorsOfNorm p α ↔
        ∃ ξ' : HurwitzQuaternion, α = ξ' * (π : HurwitzQuaternion) := by
    simp only [Set.mem_inter_iff, mem_leftFactorsOfNorm_iff, mem_rightFactorsOfNorm_iff,
      HurwitzPrimeAbove.normSq_coe, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨ξ, rfl⟩, h⟩⟩
  rw [← hmem]
  have hdvd : (p : ℤ) ∣ α.normSq := ⟨(q : ℤ), by simp [α, HurwitzQuaternion.normSq_mul, hξ]⟩
  rw [mem_left_inter_right_factors_iff α (π : HurwitzQuaternion) (hp.odd_of_ne_two hp2) hdvd]
  simp [HurwitzPrimeAbove.normSq_coe, α]

/-- Variant of `metacommutationPerm_fixed_iff_scaledCoord_dvd` starting from a quaternion `α`
of norm `p * q` factored as `α = π * ξ`. -/
theorem metacommutationPerm_fixed_iff_scaledCoord_dvd_of_factorization {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    {α : HurwitzQuaternion} (hα : α.normSq = (p : ℤ) * (q : ℤ))
    (π : HurwitzPrimeAbove p) {ξ : HurwitzQuaternion}
    (hfact : α = (π : HurwitzQuaternion) * ξ) :
    metacommutationPerm hp hq hpq ξ (normSq_right_of_mul_eq hp hα π hfact) ⟦π⟧ = ⟦π⟧ ↔
      ∀ i j : Fin 4, i ≠ j →
        (p : ℤ) ∣ scaledCoord α i * scaledCoord (π : HurwitzQuaternion) j -
          scaledCoord α j * scaledCoord (π : HurwitzQuaternion) i := by
  subst hfact
  exact metacommutationPerm_fixed_iff_scaledCoord_dvd hp hp2 hq hpq ξ _ π

/-- For nonzero `p`, every left-associate class `c : HurwitzPrimeClass p` admits a Lipschitz
representative `π₀ : ℍ[ℤ]` with `π₀.normSq = p` and nonzero real coordinate `π₀.re ≠ 0`. -/
theorem exists_lipschitz_rep_with_re_ne_zero {p : ℕ} (hp : p ≠ 0) (c : HurwitzPrimeClass p) :
    ∃ (π₀ : ℍ[ℤ]) (hπ₀ : π₀.normSq = (p : ℤ)), π₀.re ≠ 0 ∧
      (⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩⟧ :
        HurwitzPrimeClass p) = c := by
  obtain ⟨π, hπ_eq, hlip⟩ := exists_lipschitz_rep_hurwitzPrimeClass c
  obtain ⟨q, hq⟩ := isLipschitz_iff_exists_lipschitzToHurwitz.mp hlip
  have hq_norm : q.normSq = (p : ℤ) := by
    rw [← normSq_lipschitzToHurwitz, hq, HurwitzPrimeAbove.normSq_coe]
  have hunit_cast : ∀ u : ℍ[ℤ], u.normSq = 1 → IsUnit (lipschitzToHurwitz u) := by
    intro u hu
    rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one, normSq_lipschitzToHurwitz, hu]
  have hmk : ∀ (u : ℍ[ℤ]) (hu : u.normSq = 1),
      (⟦(⟨lipschitzToHurwitz (u * q),
          (normSq_lipschitzToHurwitz (u * q)).trans (by rw [map_mul, hu, one_mul, hq_norm])⟩ :
          HurwitzPrimeAbove p)⟧ :
        HurwitzPrimeClass p) = c := by
    intro u hu
    rw [← hπ_eq]
    apply Quotient.sound
    refine ⟨star (lipschitzToHurwitz u), ?_, ?_⟩
    · rw [HurwitzQuaternion.isUnit_iff_normSq_eq_one, HurwitzQuaternion.normSq_star,
        normSq_lipschitzToHurwitz, hu]
    · simp only [map_mul, ← hq]
      rw [← mul_assoc, HurwitzQuaternion.star_mul_self, normSq_lipschitzToHurwitz, hu,
        Int.cast_one, one_mul]
  have hne : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
    by_contra hall
    push Not at hall
    have hq0 : q.normSq = 0 := by
      rw [Quaternion.normSq_def', hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      norm_num
    omega
  rcases hne with h0 | h1 | h2 | h3
  · refine ⟨q, hq_norm, h0, ?_⟩
    have h1 := hmk 1 (by simp)
    simpa using h1
  · refine ⟨⟨0, -1, 0, 0⟩ * q, by rw [map_mul, hq_norm]; simp [Quaternion.normSq_def'],
      by simp [h1], hmk ⟨0, -1, 0, 0⟩ (by simp [Quaternion.normSq_def'])⟩
  · refine ⟨⟨0, 0, -1, 0⟩ * q, by rw [map_mul, hq_norm]; simp [Quaternion.normSq_def'],
      by simp [h2], hmk ⟨0, 0, -1, 0⟩ (by simp [Quaternion.normSq_def'])⟩
  · refine ⟨⟨0, 0, 0, -1⟩ * q, by rw [map_mul, hq_norm]; simp [Quaternion.normSq_def'],
      by simp [h3], hmk ⟨0, 0, 0, -1⟩ (by simp [Quaternion.normSq_def'])⟩

/-! ### Part 4: Three-equation fixed-point criterion -/

/-- The three Lipschitz test quaternions `δ₀ = b₁ + b₀ i`, `δ₁ = b₂ + b₀ j`, `δ₂ = b₃ + b₀ k`
associated to `b = b₀ + b₁ i + b₂ j + b₃ k : ℍ[ℤ]`. -/
def fixedTestQuat (b : ℍ[ℤ]) (r : Fin 3) : HurwitzQuaternion :=
  match r with
  | 0 => lipschitzToHurwitz ⟨b.imI, b.re, 0, 0⟩
  | 1 => lipschitzToHurwitz ⟨b.imJ, 0, b.re, 0⟩
  | 2 => lipschitzToHurwitz ⟨b.imK, 0, 0, b.re⟩

/-- Defining formula for `fixedTestQuat`. -/
theorem fixedTestQuat_def (b : ℍ[ℤ]) (r : Fin 3) :
    fixedTestQuat b r =
      match r with
      | 0 => lipschitzToHurwitz ⟨b.imI, b.re, 0, 0⟩
      | 1 => lipschitzToHurwitz ⟨b.imJ, 0, b.re, 0⟩
      | 2 => lipschitzToHurwitz ⟨b.imK, 0, 0, b.re⟩ := rfl

/-- Evaluation of `fixedTestQuat b` at index `0` (`b₁ + b₀ i`). -/
@[simp, grind =] theorem fixedTestQuat_zero (b : ℍ[ℤ]) :
    fixedTestQuat b 0 = lipschitzToHurwitz ⟨b.imI, b.re, 0, 0⟩ := rfl

/-- Evaluation of `fixedTestQuat b` at index `1` (`b₂ + b₀ j`). -/
@[simp, grind =] theorem fixedTestQuat_one (b : ℍ[ℤ]) :
    fixedTestQuat b 1 = lipschitzToHurwitz ⟨b.imJ, 0, b.re, 0⟩ := rfl

/-- Evaluation of `fixedTestQuat b` at index `2` (`b₃ + b₀ k`). -/
@[simp, grind =] theorem fixedTestQuat_two (b : ℍ[ℤ]) :
    fixedTestQuat b 2 = lipschitzToHurwitz ⟨b.imK, 0, 0, b.re⟩ := rfl

/-- Every `fixedTestQuat b r` lies in the Lipschitz suborder. -/
@[simp] theorem isLipschitz_fixedTestQuat (b : ℍ[ℤ]) (r : Fin 3) :
    IsLipschitz (fixedTestQuat b r) := by
  fin_cases r <;> simp [isLipschitz_lipschitzToHurwitz]

/-- For a Lipschitz Hurwitz quaternion `x`, `scaledCoord x 0` equals the rational real part
`(HurwitzQuaternion.toRatQuaternion x).re`. -/
theorem ratCast_scaledCoord_zero_of_isLipschitz {x : HurwitzQuaternion} (hx : IsLipschitz x) :
    ((scaledCoord x 0 : ℤ) : ℚ) = (HurwitzQuaternion.toRatQuaternion x).re := by
  have h := mul_equivTuple_toRatQuaternion_eq_scaledCoord x 0
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd hx h', one_mul] at h
  simpa using h.symm

/-- For a Lipschitz Hurwitz quaternion `x`, `tr x = 2 * scaledCoord x 0`. -/
theorem tr_eq_two_mul_scaledCoord_zero_of_isLipschitz {x : HurwitzQuaternion}
    (hx : IsLipschitz x) :
    tr x = 2 * scaledCoord x 0 := by
  rw [← twoCoord_zero, twoCoord_eq_mul_scaledCoord, ite_eq_left_iff.mpr fun h' ↦ absurd hx h']

private lemma tr_fixedTestQuat_mul_zero (b : ℍ[ℤ]) (α : HurwitzQuaternion) :
    tr (fixedTestQuat b 0 * α) = b.imI * twoCoord α 0 - b.re * twoCoord α 1 := by
  simp only [tr_def, fixedTestQuat_zero, twoCoord_zero, twoCoord_one,
    HurwitzQuaternion.a_mul, HurwitzQuaternion.d_mul, a_lipschitzToHurwitz,
    b_lipschitzToHurwitz, c_lipschitzToHurwitz, d_lipschitzToHurwitz]
  ring

private lemma tr_fixedTestQuat_mul_one (b : ℍ[ℤ]) (α : HurwitzQuaternion) :
    tr (fixedTestQuat b 1 * α) = b.imJ * twoCoord α 0 - b.re * twoCoord α 2 := by
  simp only [tr_def, fixedTestQuat_one, twoCoord_zero, twoCoord_two,
    HurwitzQuaternion.a_mul, HurwitzQuaternion.d_mul, a_lipschitzToHurwitz,
    b_lipschitzToHurwitz, c_lipschitzToHurwitz, d_lipschitzToHurwitz]
  ring

private lemma tr_fixedTestQuat_mul_two (b : ℍ[ℤ]) (α : HurwitzQuaternion) :
    tr (fixedTestQuat b 2 * α) = b.imK * twoCoord α 0 - b.re * twoCoord α 3 := by
  simp only [tr_def, fixedTestQuat_two, twoCoord_zero, twoCoord_three,
    HurwitzQuaternion.a_mul, HurwitzQuaternion.d_mul, a_lipschitzToHurwitz,
    b_lipschitzToHurwitz, c_lipschitzToHurwitz, d_lipschitzToHurwitz]
  ring

/-- Three-equation fixed-point criterion for general `ξ` (type `(I)` or type `(II)`): given a
Lipschitz Hurwitz prime `π₀ : ℍ[ℤ]` of odd prime norm `p` and `ξ` of prime norm `q ≠ p`, `⟦π₀⟧`
is fixed by `τ_{ξ,p}` if and only if `p` divides `tr (fixedTestQuat π₀ r * π₀ * ξ) =
2 * Re(δ_r π₀ ξ)` for each `r : Fin 3`. Holds unconditionally, including when `π₀.re = 0`. -/
theorem metacommutationPerm_fixed_iff_two_mul_re_dvd {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    (π₀ : ℍ[ℤ]) (hπ₀ : π₀.normSq = (p : ℤ))
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    metacommutationPerm hp hq hpq ξ hξ
        ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩⟧ =
      ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩⟧ ↔
      ∀ r : Fin 3, (p : ℤ) ∣ tr (fixedTestQuat π₀ r * lipschitzToHurwitz π₀ * ξ) := by
  let π : HurwitzPrimeAbove p :=
    ⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩
  let α : HurwitzQuaternion := (π : HurwitzQuaternion) * ξ
  have hm_odd : Odd p := hp.odd_of_ne_two hp2
  have htr_iff :
      (∀ r : Fin 3, (p : ℤ) ∣ tr (fixedTestQuat π₀ r * (π : HurwitzQuaternion) * ξ)) ↔
        ((p : ℤ) ∣ π₀.imI * twoCoord α 0 - π₀.re * twoCoord α 1) ∧
        ((p : ℤ) ∣ π₀.imJ * twoCoord α 0 - π₀.re * twoCoord α 2) ∧
        ((p : ℤ) ∣ π₀.imK * twoCoord α 0 - π₀.re * twoCoord α 3) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa only [mul_assoc, tr_fixedTestQuat_mul_zero] using h 0
      · simpa only [mul_assoc, tr_fixedTestQuat_mul_one] using h 1
      · simpa only [mul_assoc, tr_fixedTestQuat_mul_two] using h 2
    · rintro ⟨h0, h1, h2⟩ r
      fin_cases r
      · change (p : ℤ) ∣ tr (fixedTestQuat π₀ 0 * (π : HurwitzQuaternion) * ξ)
        simpa only [mul_assoc, tr_fixedTestQuat_mul_zero] using h0
      · change (p : ℤ) ∣ tr (fixedTestQuat π₀ 1 * (π : HurwitzQuaternion) * ξ)
        simpa only [mul_assoc, tr_fixedTestQuat_mul_one] using h1
      · change (p : ℤ) ∣ tr (fixedTestQuat π₀ 2 * (π : HurwitzQuaternion) * ξ)
        simpa only [mul_assoc, tr_fixedTestQuat_mul_two] using h2
  change metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π⟧ ↔ _
  rw [htr_iff]
  have hscaled_pi : scaledCoord (π : HurwitzQuaternion) = ![π₀.re, π₀.imI, π₀.imJ, π₀.imK] :=
    scaledCoord_lipschitzToHurwitz π₀
  have hscale_α : ∀ k : Fin 4, ∀ b : ℤ,
      ((p : ℤ) ∣ b * twoCoord α 0 - π₀.re * twoCoord α k) ↔
        (p : ℤ) ∣ scaledCoord α 0 * b - scaledCoord α k * π₀.re := by
    intro k b
    rw [twoCoord_eq_mul_scaledCoord α 0, twoCoord_eq_mul_scaledCoord α k]
    have heq : b * ((if IsLipschitz α then (2 : ℤ) else 1) * scaledCoord α 0) -
          π₀.re * ((if IsLipschitz α then (2 : ℤ) else 1) * scaledCoord α k) =
        (if IsLipschitz α then (2 : ℤ) else 1) *
          (scaledCoord α 0 * b - scaledCoord α k * π₀.re) := by
      ring
    rw [heq]
    split_ifs
    · exact odd_dvd_two_mul_iff hm_odd
    · simp
  constructor
  · intro hfix
    have hcross := (metacommutationPerm_fixed_iff_scaledCoord_dvd hp hp2 hq hpq ξ hξ π).mp hfix
    refine ⟨(hscale_α 1 π₀.imI).mpr ?_, (hscale_α 2 π₀.imJ).mpr ?_,
      (hscale_α 3 π₀.imK).mpr ?_⟩
    · simpa [hscaled_pi, α] using hcross 0 1 (by decide)
    · simpa [hscaled_pi, α] using hcross 0 2 (by decide)
    · simpa [hscaled_pi, α] using hcross 0 3 (by decide)
  · rintro ⟨h0, h1, h2⟩
    have hp_dvd_mul : ∀ {x y : ℤ}, (p : ℤ) ∣ x * y → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
      intro x y hxy
      simpa only [Int.natCast_dvd] using
        hp.dvd_mul.mp (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hxy)
    by_cases hre : π₀.re = 0
    · have hp_ge2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
      have hnorm : π₀.imI ^ 2 + π₀.imJ ^ 2 + π₀.imK ^ 2 = (p : ℤ) := by
        have hn := hπ₀
        rw [Quaternion.normSq_def', hre] at hn
        simpa using hn
      have hnotall : ¬ ((p : ℤ) ∣ π₀.imI) ∨ ¬ ((p : ℤ) ∣ π₀.imJ) ∨ ¬ ((p : ℤ) ∣ π₀.imK) := by
        by_contra hall
        push Not at hall
        have hsq : (p : ℤ) ^ 2 ∣ π₀.imI ^ 2 + π₀.imJ ^ 2 + π₀.imK ^ 2 :=
          dvd_add (dvd_add (pow_dvd_pow_of_dvd hall.1 2) (pow_dvd_pow_of_dvd hall.2.1 2))
            (pow_dvd_pow_of_dvd hall.2.2 2)
        rw [hnorm] at hsq
        obtain ⟨t, ht⟩ := hsq
        have ht_pos : 0 < t := by nlinarith
        nlinarith
      rw [hre, zero_mul, sub_zero] at h0 h1 h2
      have htr_dvd : (p : ℤ) ∣ tr α := by
        rw [← twoCoord_zero]
        rcases hnotall with hi | hj | hk
        · exact (hp_dvd_mul h0).resolve_left hi
        · exact (hp_dvd_mul h1).resolve_left hj
        · exact (hp_dvd_mul h2).resolve_left hk
      obtain ⟨k, hk⟩ := htr_dvd
      have hstar_pi : star (π : HurwitzQuaternion) = -(π : HurwitzQuaternion) := by
        change star (lipschitzToHurwitz π₀) = -lipschitzToHurwitz π₀
        rw [← lipschitzToHurwitz_star, ← map_neg]
        congr 1
        ext <;> simp [hre]
      have hstar_mul : star (π : HurwitzQuaternion) * α = ((p : ℤ) : HurwitzQuaternion) * ξ := by
        rw [show α = (π : HurwitzQuaternion) * ξ from rfl, ← mul_assoc,
          HurwitzQuaternion.star_mul_self, HurwitzPrimeAbove.normSq_coe]
      have hstar_alpha_star_pi :
          star α * star (π : HurwitzQuaternion) = -(((p : ℤ) : HurwitzQuaternion) * star ξ) := by
        calc star α * star (π : HurwitzQuaternion)
            = star α * -(π : HurwitzQuaternion) := by rw [hstar_pi]
          _ = -(star α * (π : HurwitzQuaternion)) := mul_neg _ _
          _ = -star (star (π : HurwitzQuaternion) * α) := by simp
          _ = -star (((p : ℤ) : HurwitzQuaternion) * ξ) := by rw [hstar_mul]
          _ = -(star ξ * star ((p : ℤ) : HurwitzQuaternion)) := by rw [star_mul]
          _ = -(((p : ℤ) : HurwitzQuaternion) * star ξ) := by
                rw [show star ((p : ℤ) : HurwitzQuaternion) = ((p : ℤ) : HurwitzQuaternion) by
                      ext <;> simp,
                  intCast_mul_comm]
      have hadd := congrArg (· * star (π : HurwitzQuaternion)) (add_star_self α)
      rw [add_mul, hstar_alpha_star_pi, hk, Int.cast_mul, ← intCast_mul_comm] at hadd
      have hmul : α * star (π : HurwitzQuaternion) =
          ((p : ℤ) : HurwitzQuaternion) *
            (star ξ + (k : HurwitzQuaternion) * star (π : HurwitzQuaternion)) := by
        calc α * star (π : HurwitzQuaternion)
            = (α * star (π : HurwitzQuaternion) + -(((p : ℤ) : HurwitzQuaternion) * star ξ)) +
                ((p : ℤ) : HurwitzQuaternion) * star ξ := by rw [neg_add_cancel_right]
          _ = (k : HurwitzQuaternion) * ((p : ℤ) : HurwitzQuaternion) *
                  star (π : HurwitzQuaternion) +
                ((p : ℤ) : HurwitzQuaternion) * star ξ := by rw [hadd]
          _ = ((p : ℤ) : HurwitzQuaternion) *
                (star ξ + (k : HurwitzQuaternion) * star (π : HurwitzQuaternion)) := by
                rw [intCast_mul_comm k (p : ℤ), mul_assoc ((p : ℤ) : HurwitzQuaternion),
                  add_comm, ← mul_add]
      have hR : (π : HurwitzQuaternion) ∈ rightFactorsOfNorm p α :=
        (mem_rightFactorsOfNorm_iff_dvd hp.ne_zero).mpr
          ⟨HurwitzPrimeAbove.normSq_coe π, ⟨_, hmul⟩⟩
      obtain ⟨_, γ', hγ'⟩ := (mem_rightFactorsOfNorm_iff.mp hR)
      exact (metacommutationPerm_mk_eq_self_iff hp hq hpq ξ hξ π).mpr ⟨γ', hγ'⟩
    · have hp_ndvd_re : ¬ ((p : ℤ) ∣ π₀.re) := by
        intro hdvd_re
        have hp_ge2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
        have hre_sq : π₀.re ^ 2 ≤ (p : ℤ) := by
          have hn := hπ₀
          rw [Quaternion.normSq_def'] at hn
          nlinarith [sq_nonneg π₀.imI, sq_nonneg π₀.imJ, sq_nonneg π₀.imK]
        have hp_sq : (p : ℤ) ^ 2 ≤ π₀.re ^ 2 := by
          obtain ⟨q₀, hq₀⟩ := hdvd_re
          have hq0_ne : q₀ ≠ 0 := fun hq00 ↦ hre (by simp [hq₀, hq00])
          have hq_sq : 1 ≤ q₀ ^ 2 := by rcases lt_or_gt_of_ne hq0_ne with hlt | hgt <;> nlinarith
          rw [hq₀, mul_pow]
          nlinarith
        nlinarith
      have h0' := (hscale_α 1 π₀.imI).mp h0
      have h1' := (hscale_α 2 π₀.imJ).mp h1
      have h2' := (hscale_α 3 π₀.imK).mp h2
      rw [metacommutationPerm_fixed_iff_scaledCoord_dvd hp hp2 hq hpq ξ hξ π]
      have hcross_im : ∀ b₁ b₂ a₁ a₂ : ℤ,
          (p : ℤ) ∣ scaledCoord α 0 * b₁ - a₁ * π₀.re →
          (p : ℤ) ∣ scaledCoord α 0 * b₂ - a₂ * π₀.re →
          (p : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
        intro b₁ b₂ a₁ a₂ hfa hfb
        have hcomb : (p : ℤ) ∣ π₀.re * (a₁ * b₂ - a₂ * b₁) := by
          have hid : π₀.re * (a₁ * b₂ - a₂ * b₁) =
              (scaledCoord α 0 * b₂ - a₂ * π₀.re) * b₁ -
                (scaledCoord α 0 * b₁ - a₁ * π₀.re) * b₂ := by ring
          rw [hid]
          exact dvd_sub (dvd_mul_of_dvd_left hfb b₁) (dvd_mul_of_dvd_left hfa b₂)
        exact (hp_dvd_mul hcomb).resolve_left hp_ndvd_re
      have hneg : ∀ x y : ℤ, (p : ℤ) ∣ x - y → (p : ℤ) ∣ y - x := fun x y h ↦ by
        simpa using dvd_neg.mpr h
      intro i j hij
      change (p : ℤ) ∣ scaledCoord α i * scaledCoord (π : HurwitzQuaternion) j -
        scaledCoord α j * scaledCoord (π : HurwitzQuaternion) i
      rw [hscaled_pi]
      fin_cases i <;> fin_cases j <;> dsimp
      · exact absurd rfl hij
      · exact h0'
      · exact h1'
      · exact h2'
      · exact hneg _ _ h0'
      · exact absurd rfl hij
      · exact hcross_im π₀.imI π₀.imJ (scaledCoord α 1) (scaledCoord α 2) h0' h1'
      · exact hcross_im π₀.imI π₀.imK (scaledCoord α 1) (scaledCoord α 3) h0' h2'
      · exact hneg _ _ h1'
      · exact hcross_im π₀.imJ π₀.imI (scaledCoord α 2) (scaledCoord α 1) h1' h0'
      · exact absurd rfl hij
      · exact hcross_im π₀.imJ π₀.imK (scaledCoord α 2) (scaledCoord α 3) h1' h2'
      · exact hneg _ _ h2'
      · exact hcross_im π₀.imK π₀.imI (scaledCoord α 3) (scaledCoord α 1) h2' h0'
      · exact hcross_im π₀.imK π₀.imJ (scaledCoord α 3) (scaledCoord α 2) h2' h1'
      · exact absurd rfl hij

/-- Three-equation fixed-point criterion for Lipschitz primes `π₀, ξ₀ : ℍ[ℤ]`: `⟦π₀⟧` is fixed by
`τ_{ξ₀,p}` if and only if `p` divides `Re(δ_r π₀ ξ₀) = scaledCoord (fixedTestQuat π₀ r * π₀ * ξ₀) 0`
for each `r : Fin 3`. Holds unconditionally, including when `π₀.re = 0`. -/
theorem metacommutationPerm_fixed_iff_re_mul_dvd {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    (π₀ : ℍ[ℤ]) (hπ₀ : π₀.normSq = (p : ℤ))
    (ξ₀ : ℍ[ℤ]) (hξ₀ : ξ₀.normSq = (q : ℤ)) :
    metacommutationPerm hp hq hpq (lipschitzToHurwitz ξ₀)
        ((normSq_lipschitzToHurwitz ξ₀).trans hξ₀)
        ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩⟧ =
      ⟦⟨lipschitzToHurwitz π₀, (normSq_lipschitzToHurwitz π₀).trans hπ₀⟩⟧ ↔
      ∀ r : Fin 3,
        (p : ℤ) ∣ scaledCoord
          (fixedTestQuat π₀ r * lipschitzToHurwitz π₀ * lipschitzToHurwitz ξ₀) 0 := by
  rw [metacommutationPerm_fixed_iff_two_mul_re_dvd hp hp2 hq hpq π₀ hπ₀ (lipschitzToHurwitz ξ₀)
    ((normSq_lipschitzToHurwitz ξ₀).trans hξ₀)]
  refine forall_congr' fun r ↦ ?_
  have hlip : IsLipschitz
      (fixedTestQuat π₀ r * lipschitzToHurwitz π₀ * lipschitzToHurwitz ξ₀) :=
    isLipschitz_mul (isLipschitz_mul (isLipschitz_fixedTestQuat π₀ r)
      (isLipschitz_lipschitzToHurwitz π₀)) (isLipschitz_lipschitzToHurwitz ξ₀)
  rw [tr_eq_two_mul_scaledCoord_zero_of_isLipschitz hlip]
  exact odd_dvd_two_mul_iff (hp.odd_of_ne_two hp2)

/-! ### Part 5: Intended-domain non-vacuity examples -/

/-- Non-vacuity check for `metacommutationPerm_fixed_iff_re_mul_dvd` with `π₀.re = 0`:
at `p = 5`, `q = 7`, `π₀ = i + 2 j` is fixed by `ξ₀ = 1 + 2 i - j + k`. -/
theorem fixedPoint_example_lipschitz_re_zero :
    metacommutationPerm (p := 5) (q := 7) (by decide) (by decide) (by decide)
        (lipschitzToHurwitz ⟨1, 2, -1, 1⟩) (by decide)
        ⟦⟨lipschitzToHurwitz ⟨0, 1, 2, 0⟩, by decide⟩⟧ =
      ⟦⟨lipschitzToHurwitz ⟨0, 1, 2, 0⟩, by decide⟩⟧ := by
  rw [metacommutationPerm_fixed_iff_re_mul_dvd (by decide) (by decide) (by decide) (by decide)
    ⟨0, 1, 2, 0⟩ (by decide) ⟨1, 2, -1, 1⟩ (by decide)]
  intro r
  fin_cases r <;> decide

/-- Non-vacuity check for `metacommutationPerm_fixed_iff_two_mul_re_dvd` with `π₀.re = 0` and
non-Lipschitz `ξ`: at `p = 5`, `q = 3`, `π₀ = i + 2 j` is fixed by `ξ = (1 - i + 3 j + k) / 2`. -/
theorem fixedPoint_example_nonLipschitz_re_zero :
    ¬ IsLipschitz (⟨0, -1, 1, 1⟩ : HurwitzQuaternion) ∧
      metacommutationPerm (p := 5) (q := 3) (by decide) (by decide) (by decide)
          ⟨0, -1, 1, 1⟩ (by decide)
          ⟦⟨lipschitzToHurwitz ⟨0, 1, 2, 0⟩, by decide⟩⟧ =
        ⟦⟨lipschitzToHurwitz ⟨0, 1, 2, 0⟩, by decide⟩⟧ := by
  refine ⟨by decide, ?_⟩
  rw [metacommutationPerm_fixed_iff_two_mul_re_dvd (by decide) (by decide) (by decide) (by decide)
    ⟨0, 1, 2, 0⟩ (by decide) ⟨0, -1, 1, 1⟩ (by decide)]
  intro r
  fin_cases r <;> decide

end Papers.arxiv_2504_08709
