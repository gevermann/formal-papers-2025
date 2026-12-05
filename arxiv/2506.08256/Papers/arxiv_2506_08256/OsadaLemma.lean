module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading-Coefficient Ordering Helpers and Lemma 5.1 (Osada's Irreducibility Criterion)

This module provides two polynomial building blocks used by the countermodels `𝒞(ℚ_ℤ[X])` and
`𝒞(ℤ[X])` in Sections 5 and 6 of `arXiv:2506.08256`:

* Basic closure and comparison lemmas for the leading-coefficient order on `R[X]` over any
  strictly ordered commutative ring `R`.
* **Lemma 5.1 (`lemma_5_1`)**: Osada-type irreducibility criterion in `ℤ[X]`: if `f ∈ ℤ[X]` has
  constant term `±p` for a prime `p > ∑_{i=1}^n |a_i|`, then `f` is irreducible in `ℤ[X]`.

## Main results

* `Papers.arxiv_2506_08256.lemma_5_1`: Osada-type irreducibility criterion in `ℤ[X]`.
-/

public section

namespace Papers.arxiv_2506_08256

open Polynomial

section PolyOrderHelpers

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum of two polynomials with positive leading coefficients has positive leading coefficient. -/
theorem polyPos_add {f g : R[X]} (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff) :
    0 < (f + g).leadingCoeff := by
  rcases lt_trichotomy f.degree g.degree with hlt | heq | hgt
  · rwa [leadingCoeff_add_of_degree_lt hlt]
  · have hne : f.leadingCoeff + g.leadingCoeff ≠ 0 := ne_of_gt (add_pos hf hg)
    rw [leadingCoeff_add_of_degree_eq heq hne]
    exact add_pos hf hg
  · rwa [leadingCoeff_add_of_degree_lt' hgt]

/-- Product of two polynomials with positive leading coefficients has positive leading coeff. -/
theorem polyPos_mul {f g : R[X]} (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff) :
    0 < (f * g).leadingCoeff := by
  rw [leadingCoeff_mul]
  exact mul_pos hf hg

/-- A nonzero polynomial with leading coefficient `< 0` has `(-f).leadingCoeff > 0`. -/
theorem polyPos_neg_of_neg {f : R[X]} (hf : f.leadingCoeff < 0) : 0 < (-f).leadingCoeff := by
  rw [leadingCoeff_neg]
  exact neg_pos.2 hf

omit [IsStrictOrderedRing R] in
/-- If `f` has strictly smaller `natDegree` than `g` and `g` has positive leading coefficient,
then `g - f` has positive leading coefficient. -/
theorem polyPos_sub_of_natDegree_lt {f g : R[X]} (hd : f.natDegree < g.natDegree)
    (hg : 0 < g.leadingCoeff) : 0 < (g - f).leadingCoeff := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hdeg : (-f).degree < g.degree := by
    rw [degree_neg]
    by_cases hf0 : f = 0
    · rw [hf0, degree_zero, degree_eq_natDegree hg0]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hf0, degree_eq_natDegree hg0]
      exact WithBot.coe_lt_coe.2 hd
  rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt hdeg]
  exact hg

/-- If `f` and `g` have the same `natDegree` and `f.leadingCoeff < g.leadingCoeff`,
then `g - f` has positive leading coefficient. -/
theorem polyPos_sub_of_natDegree_eq {f g : R[X]} (hd : f.natDegree = g.natDegree)
    (hlc : f.leadingCoeff < g.leadingCoeff) : 0 < (g - f).leadingCoeff := by
  by_cases hg0 : g = 0
  · rw [hg0, leadingCoeff_zero] at hlc
    rw [hg0, zero_sub]
    exact polyPos_neg_of_neg hlc
  · by_cases hf0 : f = 0
    · rw [hf0, sub_zero]
      rwa [hf0, leadingCoeff_zero] at hlc
    · have hdeg : (-f).degree = g.degree := by
        rw [degree_neg, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hd]
      have hne : (-f).leadingCoeff + g.leadingCoeff ≠ 0 := by
        rw [leadingCoeff_neg]
        linarith
      rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_eq hdeg hne, leadingCoeff_neg]
      linarith

end PolyOrderHelpers

section Lemma51

/-- If a multiset of reals has product `≤ 1` and is nonempty, some element is `≤ 1`. -/
private theorem exists_le_one_of_multiset_prod_le_one {s : Multiset ℝ} (hs : s ≠ 0)
    (hprod : s.prod ≤ 1) : ∃ x ∈ s, x ≤ 1 := by
  by_contra h
  push Not at h
  have hgt : ∀ t : Multiset ℝ, t ≠ 0 → (∀ x ∈ t, 1 < x) → 1 < t.prod := by
    intro t
    induction t using Multiset.induction with
    | empty => intro ht; exact False.elim (ht rfl)
    | cons a u ih =>
      intro _ hall
      rw [Multiset.prod_cons]
      have ha : 1 < a := hall a (Multiset.mem_cons_self a u)
      by_cases hu : u = 0
      · rw [hu, Multiset.prod_zero, mul_one]; exact ha
      · have hugt : 1 < u.prod := ih hu fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx)
        nlinarith
  linarith [hgt s hs h]

/-- Norm of a multiset product in `ℂ` equals the product of the norms. -/
private theorem complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun a : ℂ ↦ ‖a‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => simp [ih]

/-- Any non-constant `g ∈ ℤ[X]` with constant term `±1` has a complex root `α` with `‖α‖ ≤ 1`. -/
private theorem exists_complex_root_norm_le_one {g : ℤ[X]} (hdeg : 1 ≤ g.natDegree)
    (hc0 : g.coeff 0 = 1 ∨ g.coeff 0 = -1) :
    ∃ α : ℂ, g.eval₂ (Int.castRingHom ℂ) α = 0 ∧ ‖α‖ ≤ 1 := by
  let gC : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hg_ne0 : g ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hdegC : gC.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective g
  have hcard : gC.roots.card = gC.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroots_ne0 : gC.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero, hdegC] at hcard
    omega
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have heval0 : gC.leadingCoeff * (gC.roots.map fun a : ℂ ↦ -a).prod = gC.eval 0 := by
    have h := congrArg (Polynomial.eval 0) hsplit
    simpa only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_X, zero_sub] using h
  have hnorm0 : ‖gC.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, eq_intCast]
    rcases hc0 with h | h <;> simp [h]
  have hnorm_lc : (1 : ℝ) ≤ ‖gC.leadingCoeff‖ := by
    have hlc_eq : gC.leadingCoeff = (g.leadingCoeff : ℂ) := by
      rw [leadingCoeff, hdegC, coeff_map, eq_intCast, leadingCoeff]
    rw [hlc_eq, Complex.norm_intCast]
    have hne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg_ne0
    have h1 : (1 : ℤ) ≤ |g.leadingCoeff| := Int.one_le_abs hne
    exact_mod_cast h1
  have hprod_eq : ‖gC.leadingCoeff‖ * (gC.roots.map fun a : ℂ ↦ ‖a‖).prod = 1 := by
    have h := congrArg norm heval0
    rw [hnorm0, norm_mul, complex_norm_multiset_prod, Multiset.map_map] at h
    simpa only [Function.comp_def, norm_neg] using h
  have hprod_nn : 0 ≤ (gC.roots.map fun a : ℂ ↦ ‖a‖).prod :=
    Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hx
      exact norm_nonneg a
  have hprod_le : (gC.roots.map fun a : ℂ ↦ ‖a‖).prod ≤ 1 := by nlinarith
  have hmap_ne0 : gC.roots.map (fun a : ℂ ↦ ‖a‖) ≠ 0 := by
    simpa only [ne_eq, Multiset.map_eq_zero] using hroots_ne0
  obtain ⟨r, hr_mem, hr_le⟩ := exists_le_one_of_multiset_prod_le_one hmap_ne0 hprod_le
  obtain ⟨α, hα_mem, rfl⟩ := Multiset.mem_map.1 hr_mem
  have hgC_ne0 : gC ≠ 0 := fun h0 ↦ hg_ne0 (Polynomial.map_injective _ Int.cast_injective
    (by simpa [gC] using h0))
  have hroot : gC.IsRoot α := (mem_roots hgC_ne0).1 hα_mem
  refine ⟨α, ?_, hr_le⟩
  simpa only [gC, eval_map, IsRoot.def] using hroot

/-- **Lemma 5.1 (Section 5; Osada [5, Lemma 9])**: A polynomial
`f(X) = a_n X^n + ⋯ + a_1 X ± p ∈ ℤ[X]` with `p` prime and `∑_{i=1}^n |a_i| < p` is irreducible
in `ℤ[X]`. -/
theorem lemma_5_1 {f : ℤ[X]} {p : ℕ} (hp : Nat.Prime p)
    (hc0 : f.coeff 0 = (p : ℤ) ∨ f.coeff 0 = -(p : ℤ))
    (hsum : (∑ i ∈ Finset.Icc 1 f.natDegree, |f.coeff i|) < (p : ℤ)) :
    Irreducible f := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hf_ne0 : f ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hc0
    rcases hc0 with h | h <;> omega
  -- Case 1: deg f = 0, so f = C (±p), which is irreducible in ℤ[X].
  by_cases hdeg0 : f.natDegree = 0
  · have hfeq : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    rw [hfeq]
    have hirr_c : Irreducible (f.coeff 0) := by
      rcases hc0 with h1 | hm1
      · rw [h1]; exact hpZ.irreducible
      · rw [hm1]
        exact (Associated.irreducible ⟨-1, by simp⟩ hpZ.irreducible)
    refine ⟨fun hu ↦ hirr_c.not_isUnit (isUnit_C.1 hu), fun g h hgh ↦ ?_⟩
    have hg0 : g ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hfeq, hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hfeq, hgh, h0, mul_zero])
    have hdeg_sum : g.natDegree + h.natDegree = 0 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, natDegree_C]
    have hgeq : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hheq : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc_eq : f.coeff 0 = g.coeff 0 * h.coeff 0 := by
      have h0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) hgh
      simpa only [coeff_C_zero, mul_coeff_zero] using h0
    rcases hirr_c.isUnit_or_isUnit hc_eq with hug | huh
    · exact Or.inl (by rw [hgeq]; exact isUnit_C.2 hug)
    · exact Or.inr (by rw [hheq]; exact isUnit_C.2 huh)
  -- Case 2: deg f ≥ 1.
  · have hdeg1 : 1 ≤ f.natDegree := by omega
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
    have hg0 : g ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, mul_zero])
    -- Helper: a degree-0 factor of f must be a unit (since p cannot divide f.leadingCoeff).
    have hdeg0_unit : ∀ {a b : ℤ[X]}, f = a * b → a.natDegree = 0 → IsUnit a := by
      intro a b hab ha0
      have haeq : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha0
      have hdvd_c0 : ∃ t : ℤ, (p : ℤ) = a.coeff 0 * t := by
        have h0 : f.coeff 0 = a.coeff 0 * b.coeff 0 := by rw [hab, mul_coeff_zero]
        rcases hc0 with h1 | hm1
        · exact ⟨b.coeff 0, by linarith⟩
        · exact ⟨-b.coeff 0, by linarith⟩
      obtain ⟨t, ht⟩ := hdvd_c0
      rcases hpZ.irreducible.isUnit_or_isUnit ht with hu | hut
      · rw [haeq]; exact isUnit_C.2 hu
      · exfalso
        have hp_dvd_a : (p : ℤ) ∣ a.coeff 0 := by
          rcases Int.isUnit_iff.1 hut with rfl | rfl
          · exact ⟨1, by linarith⟩
          · exact ⟨-1, by linarith⟩
        have hlc_eq : f.leadingCoeff = a.coeff 0 * b.coeff f.natDegree := by
          rw [leadingCoeff]
          conv_lhs => rw [hab, haeq]
          rw [coeff_C_mul, ← haeq, ← hab]
        have hp_dvd_lc : (p : ℤ) ∣ f.leadingCoeff := dvd_trans hp_dvd_a ⟨_, hlc_eq⟩
        have hlc_ne0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf_ne0
        have hp_le_lc : (p : ℤ) ≤ |f.leadingCoeff| :=
          Int.le_of_dvd (abs_pos.2 hlc_ne0) ((dvd_abs _ _).2 hp_dvd_lc)
        have hlc_le_sum : |f.leadingCoeff| ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, |f.coeff i| :=
          Finset.single_le_sum (f := fun i ↦ |f.coeff i|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_Icc.2 ⟨hdeg1, le_rfl⟩)
        linarith
    by_cases hgd0 : g.natDegree = 0
    · exact Or.inl (hdeg0_unit hgh hgd0)
    · by_cases hhd0 : h.natDegree = 0
      · exact Or.inr (hdeg0_unit (by rw [mul_comm]; exact hgh) hhd0)
      · -- Both g and h have degree ≥ 1, and one has constant term ±1.
        exfalso
        have hprod0 : g.coeff 0 * h.coeff 0 = f.coeff 0 := by rw [← mul_coeff_zero, ← hgh]
        have hp_dvd_prod : (p : ℤ) ∣ g.coeff 0 * h.coeff 0 := by
          rw [hprod0]
          rcases hc0 with h1 | hm1
          · exact ⟨1, by linarith⟩
          · exact ⟨-1, by linarith⟩
        have hex_root : ∃ α : ℂ, f.eval₂ (Int.castRingHom ℂ) α = 0 ∧ ‖α‖ ≤ 1 := by
          rcases hpZ.dvd_or_dvd hp_dvd_prod with ⟨k, hgk⟩ | ⟨k, hhk⟩
          · have hhk_unit : h.coeff 0 = 1 ∨ h.coeff 0 = -1 := by
              have hk : (p : ℤ) * (k * h.coeff 0) = f.coeff 0 := by
                rw [← mul_assoc, ← hgk, hprod0]
              rcases hc0 with h1 | hm1
              · have h1' : k * h.coeff 0 = 1 := mul_left_cancel₀ hp_pos.ne' (by linarith)
                exact Int.eq_one_or_neg_one_of_mul_eq_one' h1' |>.elim (fun x ↦ Or.inl x.2)
                  (fun x ↦ Or.inr x.2)
              · have h1' : (-k) * h.coeff 0 = 1 := mul_left_cancel₀ hp_pos.ne' (by linarith)
                exact Int.eq_one_or_neg_one_of_mul_eq_one' h1' |>.elim (fun x ↦ Or.inl x.2)
                  (fun x ↦ Or.inr x.2)
            obtain ⟨α, hα, hnorm⟩ := exists_complex_root_norm_le_one (by omega) hhk_unit
            exact ⟨α, by rw [hgh, eval₂_mul, hα, mul_zero], hnorm⟩
          · have hgk_unit : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := by
              have hk : (p : ℤ) * (g.coeff 0 * k) = f.coeff 0 := by
                rw [← hprod0, hhk]; ring
              rcases hc0 with h1 | hm1
              · have h1' : g.coeff 0 * k = 1 := mul_left_cancel₀ hp_pos.ne' (by linarith)
                exact Int.eq_one_or_neg_one_of_mul_eq_one' h1' |>.elim (fun x ↦ Or.inl x.1)
                  (fun x ↦ Or.inr x.1)
              · have h1' : g.coeff 0 * (-k) = 1 := mul_left_cancel₀ hp_pos.ne' (by linarith)
                exact Int.eq_one_or_neg_one_of_mul_eq_one' h1' |>.elim (fun x ↦ Or.inl x.1)
                  (fun x ↦ Or.inr x.1)
            obtain ⟨α, hα, hnorm⟩ := exists_complex_root_norm_le_one (by omega) hgk_unit
            exact ⟨α, by rw [hgh, eval₂_mul, hα, zero_mul], hnorm⟩
        obtain ⟨α, hα_root, hα_norm⟩ := hex_root
        -- Split f(α) = f(0) + ∑_{i=1}^n a_i α^i = 0 and apply the triangle inequality.
        have hsplit_sum : f.eval₂ (Int.castRingHom ℂ) α =
            (f.coeff 0 : ℂ) + ∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * α ^ i := by
          rw [eval₂_eq_sum_range, Finset.sum_range_succ']
          simp only [pow_zero, mul_one, add_comm]
          congr 1
          refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hj; omega),
              by rw [Finset.mem_Icc] at hj; omega⟩)
            (fun _ _ ↦ rfl)
          rw [Finset.mem_range] at hi
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hneg_eq : (f.coeff 0 : ℂ) =
            -(∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * α ^ i) := by
          rw [hsplit_sum] at hα_root
          exact eq_neg_of_add_eq_zero_left hα_root
        have hnorm_c0 : ‖(f.coeff 0 : ℂ)‖ = (p : ℝ) := by
          rcases hc0 with h | h <;> simp [h]
        have htri : (p : ℝ) ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)| := by
          calc
            (p : ℝ) = ‖(f.coeff 0 : ℂ)‖ := hnorm_c0.symm
            _ = ‖∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * α ^ i‖ := by
                rw [hneg_eq, norm_neg]
            _ ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, ‖(f.coeff i : ℂ) * α ^ i‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)| := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_mul, Complex.norm_intCast, norm_pow]
                have hpow : ‖α‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg α) hα_norm
                nlinarith [abs_nonneg (f.coeff i : ℝ)]
        have hsum_real : (∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)|) < (p : ℝ) := by
          have h := (Int.cast_lt (R := ℝ)).2 hsum
          push_cast at h
          simpa only [Int.cast_abs] using h
        linarith

end Lemma51

end Papers.arxiv_2506_08256
