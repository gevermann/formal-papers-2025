module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2506_11349.CodewordCompleteWeight
public import Papers.arxiv_2506_11349.ExampleOne

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Concrete Fields, Fundamental Weight Vectors, and Quadratic Extension Witnesses

Concrete finite-field constructions, index sets, weight vectors $W$, $W_0$, $W_1$, shift indices
$s$, quadratic extensions $\mathbb{F}_{q^2} / \mathbb{F}_q$ with primitive elements $\gamma$,
and explicit codeword complete-weight verifications from Vega and Hernández:

1. $\mathbb{F}_{16} = \mathbb{F}_2(\alpha_{16})$ (`f16Poly`, `F16`, `α16`,
   `isPrimitiveRoot_alpha16`, `evenRedSet_F16`, `evenIrredSet_F16`, `weightVecEven_F16`).
2. Explicit $W$, $s$, $W_0$, $W_1$ for $q \in \{8, 9, 11\}$ (`weightVecEven_F8`,
   `twoTraceShiftIdx_F9`, `weightVecOddZero_F9`, `weightVecOddOne_F9`, `twoTraceShiftIdx_F11`,
   `weightVecOddZero_F11`, `weightVecOddOne_F11`).
3. Concrete quadratic extensions `(E8/F8, γ8)`, `(E9/F9, γ9)`, `(E11/ZMod 11, γ11)`, and
   `(E16/F16, γ16)` satisfying $|E| = q^2$, `IsPrimitiveRoot γ (q^2 - 1)`, and
   `algebraMap F E α = γ ^ (q + 1)`.
4. Example 2 codeword weights (`example2A_codeword_weight`,
   `example2B_codeword_weight`, `example2C_codeword_weight`) and Example 3(A)
   shift-folding (`example3A_F16_shift_fold`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_11349

open Polynomial

public section

/-! ### Private reusable helpers for primitive roots and quadratic extensions -/

private noncomputable def adjoinRootEquivFun {F : Type*} [Field F] (P : F[X]) (hP : P ≠ 0)
    {d : ℕ} (hdeg : P.natDegree = d) : AdjoinRoot P ≃ (Fin d → F) :=
  (AdjoinRoot.powerBasis hP).basis.equivFun.toEquiv.trans
    (Equiv.piCongrLeft' (fun _ ↦ F)
      (finCongr ((AdjoinRoot.powerBasis_dim hP).trans hdeg)))

private lemma eq_of_prime_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  (Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one

private lemma isPrimitiveRoot_of_pow_div_prime_ne_one {M : Type*} [CommMonoid M]
    {z : M} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → z ^ (n / p) ≠ 1) : IsPrimitiveRoot z n := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hz, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hgcd_dvd : Nat.gcd l n ∣ n := Nat.gcd_dvd_right l n
  have hgcd_lt : Nat.gcd l n < n :=
    lt_of_le_of_ne (Nat.le_of_dvd hn hgcd_dvd) fun heq ↦ hndvd (heq ▸ Nat.gcd_dvd_left l n)
  obtain ⟨k, hk⟩ := hgcd_dvd
  have hk_gt : 1 < k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk_gt.ne'
  have hpn : p ∣ n := hk ▸ dvd_mul_of_dvd_right hpk _
  obtain ⟨m, hm⟩ := hpk
  have hdiv : Nat.gcd l n ∣ n / p := ⟨m, by
    nth_rw 1 [hk]
    rw [hm, show Nat.gcd l n * (p * m) = (Nat.gcd l n * m) * p by ring,
      Nat.mul_div_cancel _ hp.pos]⟩
  obtain ⟨r, hr⟩ := hdiv
  exact hprime p hp hpn (by rw [hr, pow_mul, pow_gcd_eq_one.mpr ⟨hl, hz⟩, one_pow])

private lemma degree_C_mul_X_add_C_lt_two {F : Type*} [Field F] (b c : F) :
    (C b * X + C c : F[X]).degree < 2 :=
  (degree_add_le _ _).trans_lt (max_lt
    (lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)) (by decide))
    (lt_of_le_of_lt degree_C_le (by decide)))

private lemma quad_monic (F : Type*) [Field F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).Monic := by
  rw [show (X ^ 2 + C b * X + C c : F[X]) = X ^ 2 + (C b * X + C c) by ring]
  exact (monic_X_pow 2).add_of_left
    ((degree_X_pow (R := F) 2).symm ▸ degree_C_mul_X_add_C_lt_two b c)

private lemma quad_natDegree (F : Type*) [Field F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).natDegree = 2 := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [show (X ^ 2 + C b * X + C c : F[X]) = X ^ 2 + (C b * X + C c) by ring,
    degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 2
  · rw [degree_X_pow 2]; exact degree_C_mul_X_add_C_lt_two b c

private lemma not_exists_root_of_irreducible_quad {F : Type*} [Field F] {b c : F}
    (hirr : Irreducible (X ^ 2 + C b * X + C c : F[X])) :
    ¬ ∃ t : F, t ^ 2 + b * t + c = 0 := by
  rintro ⟨t, ht⟩
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := X ^ 2 + C b * X + C c)).mpr (by simpa using ht)
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
  · have hdeg := congrArg natDegree hq
    rw [quad_natDegree F b c, natDegree_mul (X_sub_C_ne_zero t) hu.ne_zero,
      natDegree_X_sub_C, natDegree_eq_zero_of_isUnit hu] at hdeg
    omega

private lemma quad_root_props {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {b c : F} (hirr : Irreducible (X ^ 2 + C b * X + C c : F[X])) {γ : E}
    (hγ : γ ^ 2 + algebraMap F E b * γ + algebraMap F E c = 0) :
    γ ∉ Set.range (algebraMap F E) ∧ algebraMap F E c = γ ^ (Fintype.card F + 1) := by
  have hno := not_exists_root_of_irreducible_quad hirr
  refine ⟨fun ⟨t, ht⟩ ↦ hno ⟨t, (algebraMap F E).injective (by simpa [← ht] using hγ)⟩, ?_⟩
  have hγq := TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hγ
  calc algebraMap F E c = -(γ ^ 2 + algebraMap F E b * γ) := by linear_combination hγ
    _ = γ * (-algebraMap F E b - γ) := by ring
    _ = γ ^ (Fintype.card F + 1) := by rw [← hγq]; ring

private lemma adjoinRoot_quad_props {F : Type*} [Field F] [Fintype F] {b c : F} (P : F[X])
    [Fact (Irreducible P)] (hP : P = X ^ 2 + C b * X + C c) {q : ℕ} (hq : Fintype.card F = q) :
    let γ : AdjoinRoot P := AdjoinRoot.root P
    (γ ^ 2 + algebraMap F (AdjoinRoot P) b * γ + algebraMap F (AdjoinRoot P) c = 0) ∧
      γ ∉ Set.range (algebraMap F (AdjoinRoot P)) ∧
      algebraMap F (AdjoinRoot P) c = γ ^ (q + 1) := by
  have hγ : (AdjoinRoot.root P) ^ 2 + algebraMap F (AdjoinRoot P) b * AdjoinRoot.root P +
      algebraMap F (AdjoinRoot P) c = 0 := by
    have h0 : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [hP] using h0
  rcases quad_root_props (hP ▸ Fact.out) hγ with ⟨hnot, heq⟩
  exact ⟨hγ, hnot, hq ▸ heq⟩

private lemma linear_combo_not_mem_range_ne_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {γ : E} (hnot : γ ∉ Set.range (algebraMap F E)) {a b : F} (ha : a ≠ 0) :
    algebraMap F E a * γ + algebraMap F E b ≠ 1 := by
  intro h; apply hnot; refine ⟨-((b - 1) / a), ?_⟩
  have ha' : algebraMap F E a ≠ 0 := (map_ne_zero (algebraMap F E)).mpr ha
  apply mul_left_cancel₀ ha'
  rw [map_neg, map_div₀, mul_neg, mul_div_cancel₀ _ ha', map_sub, map_one]
  linear_combination -h

private lemma traceCodeword_eq_comp_finCongr {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E) {N N' n n' : ℕ} (hN : N = N') (hn : n = n') (a : E) :
    traceCodeword F γ N n a = traceCodeword F γ N' n' a ∘ finCongr hn := by
  subst hN; ext k; simp [traceCodeword_apply]

/-! ### Part 1: Construction of `𝔽_{16} = 𝔽_2(α_{16})` with `α_{16}^4 + α_{16} + 1 = 0` -/

/-- The defining irreducible polynomial `X^4 + X + 1` over `𝔽_2` for `𝔽_{16}`. -/
@[expose] noncomputable def f16Poly : (ZMod 2)[X] :=
  X ^ 4 + X + 1

private lemma f16Poly_deg_lt : (X + 1 : (ZMod 2)[X]).degree < (X ^ 4 : (ZMod 2)[X]).degree := by
  rw [degree_X_pow 4]
  exact (degree_add_le X 1).trans_lt
    (max_lt (degree_X_le.trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))

private lemma f16Poly_natDegree : f16Poly.natDegree = 4 := by
  rw [f16Poly, add_assoc]
  exact (natDegree_add_eq_left_of_degree_lt f16Poly_deg_lt).trans (natDegree_X_pow 4)

private lemma f16Poly_ne_zero : f16Poly ≠ 0 := by
  have hm : f16Poly.Monic := by
    rw [f16Poly, add_assoc]; exact (monic_X_pow 4).add_of_left f16Poly_deg_lt
  exact hm.ne_zero

private lemma zmod_two_nonunit_le_two_eq {p : (ZMod 2)[X]} (hp_pos : 0 < p.natDegree)
    (hp_le : p.natDegree ≤ 2) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    p = X ^ 2 + X + 1 := by
  have hp_form : p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    conv_lhs => rw [p.as_sum_range' 3 (by omega)]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]; ring
  have hev0 : p.eval 0 = p.coeff 0 := by conv_lhs => rw [hp_form]; simp
  have hev1 : p.eval 1 = p.coeff 2 + p.coeff 1 + p.coeff 0 := by
    conv_lhs => rw [hp_form]; simp
  rw [hev0] at h0; rw [hev1] at h1
  have h2z : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2z (p.coeff 0) with hc0 | hc0 <;> rcases h2z (p.coeff 1) with hc1 | hc1 <;>
    rcases h2z (p.coeff 2) with hc2 | hc2 <;>
    simp only [hc0, hc1, hc2, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
      at hp_form h0 h1 <;>
    first | exact absurd rfl h0 | exact absurd (by decide) h1 |
      (rw [hp_form, natDegree_one] at hp_pos; omega) | exact hp_form

/-- `X^4 + X + 1` is irreducible over `𝔽_2`. -/
theorem irreducible_f16Poly : Irreducible f16Poly := by
  have hno_root : ∀ r : ZMod 2, f16Poly.eval r ≠ 0 := fun r ↦ by
    rw [f16Poly, eval_add, eval_add, eval_pow, eval_X, eval_one]; fin_cases r <;> decide
  refine ⟨fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; rw [f16Poly_natDegree] at this; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [f16Poly_ne_zero] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [f16Poly_ne_zero] at hab
  have hdeg : a.natDegree + b.natDegree = 4 := by
    rw [← natDegree_mul ha0 hb0, ← hab, f16Poly_natDegree]
  by_contra hnot; rw [not_or] at hnot
  have hpos : ∀ {p : (ZMod 2)[X]}, p ≠ 0 → ¬ IsUnit p → 0 < p.natDegree := by
    intro p hp0 hnu; by_contra hle
    have hpc := eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
    exact hnu (hpc ▸ isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hp0 (by rw [hpc, hc0, map_zero])))
  have ha_pos := hpos ha0 hnot.1; have hb_pos := hpos hb0 hnot.2
  have ha_ev : ∀ r : ZMod 2, a.eval r ≠ 0 := fun r hr ↦
    hno_root r (by rw [hab, eval_mul, hr, zero_mul])
  have hb_ev : ∀ r : ZMod 2, b.eval r ≠ 0 := fun r hr ↦
    hno_root r (by rw [hab, eval_mul, hr, mul_zero])
  have ha_eq : a = X ^ 2 + X + 1 := by
    by_cases ha2 : a.natDegree ≤ 2
    · exact zmod_two_nonunit_le_two_eq ha_pos ha2 (ha_ev 0) (ha_ev 1)
    · have hb_eq := zmod_two_nonunit_le_two_eq hb_pos (by omega) (hb_ev 0) (hb_ev 1)
      have hbd : b.natDegree = 2 := by rw [hb_eq]; compute_degree!
      exact zmod_two_nonunit_le_two_eq ha_pos (by omega) (ha_ev 0) (ha_ev 1)
  have had : a.natDegree = 2 := by rw [ha_eq]; compute_degree!
  have hb_eq : b = X ^ 2 + X + 1 :=
    zmod_two_nonunit_le_two_eq hb_pos (by omega) (hb_ev 0) (hb_ev 1)
  rw [ha_eq, hb_eq] at hab
  have hcoeff1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hab
  have hlhs : f16Poly.coeff 1 = 1 := by simp [f16Poly, coeff_X_pow, coeff_one]
  have hrhs : ((X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)).coeff 1 = 0 := by
    have hsq : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) =
        X ^ 4 + C (2 : ZMod 2) * X ^ 3 + C (3 : ZMod 2) * X ^ 2 + C (2 : ZMod 2) * X + 1 := by
      simp only [map_ofNat]; ring
    rw [hsq, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul, add_zero]
    simp [coeff_X_pow, coeff_one]
  rw [hlhs, hrhs] at hcoeff1; revert hcoeff1; decide

/-- The finite field `𝔽_{16} = 𝔽_2[X] / (X^4 + X + 1)`. -/
@[expose] def F16 : Type := AdjoinRoot f16Poly

instance : Fact (Irreducible f16Poly) := ⟨irreducible_f16Poly⟩
noncomputable instance : Field F16 := inferInstanceAs (Field (AdjoinRoot f16Poly))
noncomputable instance : Algebra (ZMod 2) F16 :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot f16Poly))
noncomputable instance : DecidableEq F16 := Classical.decEq F16

/-- Coordinate equivalence `𝔽_{16} ≃ (Fin 4 → 𝔽_2)` induced by the power basis of `α_{16}`. -/
noncomputable def equivF16 : F16 ≃ (Fin 4 → ZMod 2) :=
  adjoinRootEquivFun f16Poly f16Poly_ne_zero f16Poly_natDegree

noncomputable instance : Fintype F16 := by
  classical exact Fintype.ofEquiv (Fin 4 → ZMod 2) equivF16.symm

/-- `|𝔽_{16}| = 16`. -/
theorem card_F16 : Fintype.card F16 = 16 := by
  rw [Fintype.card_congr equivF16, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- The primitive root `α_{16} ∈ 𝔽_{16}` satisfying `α_{16}^4 + α_{16} + 1 = 0`. -/
@[expose] noncomputable def α16 : F16 := AdjoinRoot.root f16Poly

/-- `α_{16}^4 + α_{16} + 1 = 0` in `𝔽_{16}`. -/
theorem alpha16_pow_four_add_alpha16_add_one : α16 ^ 4 + α16 + 1 = 0 := by
  have h0 : aeval (AdjoinRoot.root f16Poly) f16Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval α16 f16Poly = 0 at h0
  simpa [f16Poly] using h0

private lemma two_eq_zero_F16 : (2 : F16) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) F16) 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma alpha16_pows :
    α16 ^ 4 = α16 + 1 ∧ α16 ^ 5 = α16 ^ 2 + α16 ∧ α16 ^ 6 = α16 ^ 3 + α16 ^ 2 ∧
    α16 ^ 7 = α16 ^ 3 + α16 + 1 ∧ α16 ^ 8 = α16 ^ 2 + 1 ∧ α16 ^ 9 = α16 ^ 3 + α16 ∧
    α16 ^ 10 = α16 ^ 2 + α16 + 1 ∧ α16 ^ 11 = α16 ^ 3 + α16 ^ 2 + α16 ∧
    α16 ^ 12 = α16 ^ 3 + α16 ^ 2 + α16 + 1 ∧ α16 ^ 13 = α16 ^ 3 + α16 ^ 2 + 1 ∧
    α16 ^ 14 = α16 ^ 3 + 1 ∧ α16 ^ 15 = 1 := by
  have h4 : α16 ^ 4 = α16 + 1 := by
    linear_combination alpha16_pow_four_add_alpha16_add_one - two_eq_zero_F16 * (α16 + 1)
  have h5 : α16 ^ 5 = α16 ^ 2 + α16 := by linear_combination α16 * h4
  have h6 : α16 ^ 6 = α16 ^ 3 + α16 ^ 2 := by linear_combination α16 * h5
  have h7 : α16 ^ 7 = α16 ^ 3 + α16 + 1 := by linear_combination α16 * h6 + h4
  have h8 : α16 ^ 8 = α16 ^ 2 + 1 := by
    linear_combination (α16 ^ 4 + α16 + 1) * h4 + two_eq_zero_F16 * α16
  have h9 : α16 ^ 9 = α16 ^ 3 + α16 := by linear_combination α16 * h8
  have h10 : α16 ^ 10 = α16 ^ 2 + α16 + 1 := by linear_combination α16 * h9 + h4
  have h11 : α16 ^ 11 = α16 ^ 3 + α16 ^ 2 + α16 := by linear_combination α16 * h10
  have h12 : α16 ^ 12 = α16 ^ 3 + α16 ^ 2 + α16 + 1 := by linear_combination α16 * h11 + h4
  have h13 : α16 ^ 13 = α16 ^ 3 + α16 ^ 2 + 1 := by
    linear_combination α16 * h12 + h4 + two_eq_zero_F16 * α16
  have h14 : α16 ^ 14 = α16 ^ 3 + 1 := by
    linear_combination α16 * h13 + h4 + two_eq_zero_F16 * α16
  have h15 : α16 ^ 15 = 1 := by linear_combination α16 * h14 + h4 + two_eq_zero_F16 * α16
  exact ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private lemma alpha16_cube_ne_one : α16 ^ 3 ≠ 1 := fun h3 ↦ one_ne_zero
  (by linear_combination alpha16_pow_four_add_alpha16_add_one - α16 * h3 - two_eq_zero_F16 * α16 :
    (1 : F16) = 0)

private lemma alpha16_pow_five_ne_one : α16 ^ 5 ≠ 1 := fun h5 ↦ alpha16_cube_ne_one
  (by linear_combination (α16 + 1) * (h5 - alpha16_pows.2.1) - two_eq_zero_F16 * α16 ^ 2)

/-- `α_{16}` is a primitive `15`-th root of unity in `𝔽_{16}`, so `⟨α_{16}⟩ = 𝔽_{16}^*`. -/
theorem isPrimitiveRoot_alpha16 : IsPrimitiveRoot α16 15 := by
  refine isPrimitiveRoot_of_pow_div_prime_ne_one (by decide) alpha16_pows.2.2.2.2.2.2.2.2.2.2.2
    fun p hp hpn ↦ ?_
  rw [show (15 : ℕ) = 3 * 5 by rfl, hp.dvd_mul] at hpn
  rcases hpn with h3 | h5
  · rw [eq_of_prime_dvd hp (by decide) h3]; exact alpha16_pow_five_ne_one
  · rw [eq_of_prime_dvd hp (by decide) h5]; exact alpha16_cube_ne_one

private lemma alpha16_pow_mod (n : ℕ) : α16 ^ (n % 15) = α16 ^ n := by
  conv_rhs =>
    rw [← Nat.div_add_mod n 15, pow_add, pow_mul, alpha16_pows.2.2.2.2.2.2.2.2.2.2.2,
      one_pow, one_mul]

private lemma alpha16_pow_eq_iff_mod (a b : ℕ) : α16 ^ a = α16 ^ b ↔ a % 15 = b % 15 := by
  rw [← alpha16_pow_mod a, ← alpha16_pow_mod b]
  exact ⟨fun h ↦ isPrimitiveRoot_alpha16.pow_inj (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) h, fun h ↦ by rw [h]⟩

/-- For `𝔽_{16} = 𝔽_2(α_{16})` with `α_{16}^4 + α_{16} + 1 = 0`,
`R = {4, 13, 8, 6, 3, 7, 0}`. -/
theorem evenRedSet_F16 : evenRedSet α16 16 = {4, 13, 8, 6, 3, 7, 0} := by
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := alpha16_pows
  have hk0 : α16 ^ (0 + 1) + α16 ^ (16 - 1 - 0) = α16 ^ 4 := by
    rw [zero_add, pow_one, show 16 - 1 - 0 = 15 by rfl, h15, h4]
  have hk1 : α16 ^ (1 + 1) + α16 ^ (16 - 1 - 1) = α16 ^ 13 := by
    rw [show 16 - 1 - 1 = 14 by rfl, h14, h13]; ring
  have hk2 : α16 ^ (2 + 1) + α16 ^ (16 - 1 - 2) = α16 ^ 8 := by
    rw [show 16 - 1 - 2 = 13 by rfl, h13, h8]; linear_combination two_eq_zero_F16 * α16 ^ 3
  have hk3 : α16 ^ (3 + 1) + α16 ^ (16 - 1 - 3) = α16 ^ 6 := by
    rw [show 16 - 1 - 3 = 12 by rfl, h4, h12, h6]; linear_combination two_eq_zero_F16 * (α16 + 1)
  have hk4 : α16 ^ (4 + 1) + α16 ^ (16 - 1 - 4) = α16 ^ 3 := by
    rw [show 16 - 1 - 4 = 11 by rfl, h5, h11]
    linear_combination two_eq_zero_F16 * (α16 ^ 2 + α16)
  have hk5 : α16 ^ (5 + 1) + α16 ^ (16 - 1 - 5) = α16 ^ 7 := by
    rw [show 16 - 1 - 5 = 10 by rfl, h6, h10, h7]; linear_combination two_eq_zero_F16 * α16 ^ 2
  have hk6 : α16 ^ (6 + 1) + α16 ^ (16 - 1 - 6) = α16 ^ 0 := by
    rw [show 16 - 1 - 6 = 9 by rfl, h7, h9, pow_zero]
    linear_combination two_eq_zero_F16 * (α16 ^ 3 + α16)
  ext i
  simp only [mem_evenRedSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, k, hk, hik⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6, alpha16_pow_eq_iff_mod] at hik <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 0, by decide, hk0.symm⟩
    · exact ⟨by decide, 1, by decide, hk1.symm⟩
    · exact ⟨by decide, 2, by decide, hk2.symm⟩
    · exact ⟨by decide, 3, by decide, hk3.symm⟩
    · exact ⟨by decide, 4, by decide, hk4.symm⟩
    · exact ⟨by decide, 5, by decide, hk5.symm⟩
    · exact ⟨by decide, 6, by decide, hk6.symm⟩

/-- For `𝔽_{16} = 𝔽_2(α_{16})` with `α_{16}^4 + α_{16} + 1 = 0`,
`I = {1, 2, 5, 9, 10, 11, 12, 14}`. -/
theorem evenIrredSet_F16 : evenIrredSet α16 16 = {1, 2, 5, 9, 10, 11, 12, 14} := by
  rw [evenIrredSet_def, evenRedSet_F16]; decide

/-- Weight vector `W` for `𝔽_{16}`:
`W = (0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2)`. -/
theorem weightVecEven_F16 :
    weightVecEven α16 ∘ Fin.cast (by rw [card_F16]) =
      ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] := by
  ext i
  simp only [Function.comp_apply, weightVecEven_apply, Fin.val_cast, card_F16, evenIrredSet_F16]
  fin_cases i <;> decide

/-! ### Part 2: Weight vectors `W`, `W₀`, `W₁` and shift indices `s` for `q = 8, 9, 11` -/

/-- Weight vector `W` for `𝔽_8` (Example 2(A)): `W = (0, 2, 0, 0, 2, 2, 2)`. -/
theorem weightVecEven_F8 :
    weightVecEven α8 ∘ Fin.cast (by rw [card_F8]) = ![0, 2, 0, 0, 2, 2, 2] := by
  ext i
  simp only [Function.comp_apply, weightVecEven_apply, Fin.val_cast, card_F8, evenIrredSet_F8]
  fin_cases i <;> decide

/-- Two-trace shift index `s = 0` for `𝔽_9` since `-2 = 1 = α9^0` (Example 2(B)). -/
theorem twoTraceShiftIdx_F9 : twoTraceShiftIdx α9 = 0 := by
  have hthree : (3 : F9) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) F9) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  exact twoTraceShiftIdx_eq_of_pow_eq_neg_two (by rw [card_F9]; decide)
    (by rw [card_F9]; exact isPrimitiveRoot_alpha9) (s := 0) (by rw [card_F9]; decide)
    (by rw [pow_zero]; linear_combination hthree)

/-- Weight vector `W₀` for `𝔽_9` (Example 2(B)): `W₀ = (1, 2, 0, 2)`. -/
theorem weightVecOddZero_F9 :
    weightVecOddZero α9 ∘ Fin.cast (by rw [card_F9]) = ![1, 2, 0, 2] := by
  ext i; simp only [Function.comp_apply, weightVecOddZero_apply, Fin.val_cast, card_F9,
    oddIrredSetZero_F9, twoTraceShiftIdx_F9]; fin_cases i <;> decide

/-- Weight vector `W₁` for `𝔽_9` (Example 2(B)): `W₁ = (0, 2, 2, 0)`. -/
theorem weightVecOddOne_F9 :
    weightVecOddOne α9 ∘ Fin.cast (by rw [card_F9]) = ![0, 2, 2, 0] := by
  ext i; simp only [Function.comp_apply, weightVecOddOne_apply, Fin.val_cast, card_F9,
    oddIrredSetOne_F9]; fin_cases i <;> decide

section F11WeightVectors

local instance instFactPrime11_vec : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Two-trace shift index `s = 1` for `𝔽_{11}` since `2 = 2^1` (Example 2(C)). -/
theorem twoTraceShiftIdx_F11 : twoTraceShiftIdx (2 : ZMod 11) = 1 :=
  twoTraceShiftIdx_eq_of_pow_eq_two (by rw [ZMod.card]; decide)
    (by rw [ZMod.card]; exact isPrimitiveRoot_two_F11) (s := 1)
    (by rw [ZMod.card]; decide) (by decide)

/-- Weight vector `W₀` for `𝔽_{11}` (Example 2(C)): `W₀ = (2, 1, 0, 0, 2)`. -/
theorem weightVecOddZero_F11 : weightVecOddZero (2 : ZMod 11) = ![2, 1, 0, 0, 2] := by
  ext i; simp only [weightVecOddZero_apply, ZMod.card, oddIrredSetZero_F11,
    twoTraceShiftIdx_F11]; fin_cases i <;> decide

/-- Weight vector `W₁` for `𝔽_{11}` (Example 2(C)): `W₁ = (0, 2, 2, 0, 2)`. -/
theorem weightVecOddOne_F11 : weightVecOddOne (2 : ZMod 11) = ![0, 2, 2, 0, 2] := by
  ext i; simp only [weightVecOddOne_apply, ZMod.card, oddIrredSetOne_F11]; fin_cases i <;> decide

end F11WeightVectors

/-! ### Part 3: Concrete quadratic extensions `(E8/F8, γ8)`, `(E9/F9, γ9)`, `(E11/𝔽_{11}, γ11)`,
    and `(E16/F16, γ16)` -/

section ConcreteQuadraticExtensions

/-! #### `E8 / F8` (`q = 8`, `q^2 - 1 = 63`) -/

/-- Irreducible quadratic polynomial `X^2 + α8 X + α8` over `𝔽_8` defining `E8 = 𝔽_{64}`. -/
@[expose] noncomputable def P8 : F8[X] := X ^ 2 + C α8 * X + C α8

/-- `P8 = X^2 + α8 X + α8` is irreducible over `𝔽_8`. -/
theorem irreducible_P8 : Irreducible P8 := by
  simpa [P8] using (example1A_factors_irreducible 0).2 1 (by decide)

/-- Concrete quadratic extension `E8 = 𝔽_8[X] / (X^2 + α8 X + α8) ≅ 𝔽_{64}`. -/
@[expose] def E8 : Type := AdjoinRoot P8

instance : Fact (Irreducible P8) := ⟨irreducible_P8⟩
noncomputable instance : Field E8 := inferInstanceAs (Field (AdjoinRoot P8))
noncomputable instance : Algebra F8 E8 := inferInstanceAs (Algebra F8 (AdjoinRoot P8))
noncomputable instance : DecidableEq E8 := Classical.decEq E8

/-- Coordinate equivalence `E8 ≃ (Fin 2 → 𝔽_8)` induced by `AdjoinRoot.powerBasis`. -/
noncomputable def equivE8 : E8 ≃ (Fin 2 → F8) :=
  adjoinRootEquivFun P8 (quad_monic F8 α8 α8).ne_zero (quad_natDegree F8 α8 α8)

noncomputable instance : Fintype E8 := by classical exact Fintype.ofEquiv _ equivE8.symm

/-- `|E8| = 64`. -/
theorem card_E8 : Fintype.card E8 = 64 := by
  rw [Fintype.card_congr equivE8, Fintype.card_fun, card_F8, Fintype.card_fin]; decide

/-- Primitive element `γ8 ∈ E8` given by `AdjoinRoot.root P8`. -/
@[expose] noncomputable def γ8 : E8 := AdjoinRoot.root P8

private lemma gamma8_props :
    (γ8 ^ 2 + algebraMap F8 E8 α8 * γ8 + algebraMap F8 E8 α8 = 0) ∧
      γ8 ∉ Set.range (algebraMap F8 E8) ∧ algebraMap F8 E8 α8 = γ8 ^ 9 :=
  adjoinRoot_quad_props P8 rfl card_F8

/-- `algebraMap F8 E8 α8 = γ8 ^ 9`. -/
theorem algebraMap_alpha8 : algebraMap F8 E8 α8 = γ8 ^ 9 := gamma8_props.2.2

/-- `γ8` is a primitive `63`-rd root of unity in `E8`. -/
theorem isPrimitiveRoot_gamma8 : IsPrimitiveRoot γ8 63 := by
  have h63 : γ8 ^ 63 = 1 := by
    rw [show γ8 ^ 63 = (γ8 ^ 9) ^ 7 by ring, ← algebraMap_alpha8, ← map_pow,
      isPrimitiveRoot_alpha8.pow_eq_one, map_one]
  refine isPrimitiveRoot_of_pow_div_prime_ne_one (by decide) h63 fun p hp hpn ↦ ?_
  have hdiv : p = 3 ∨ p = 7 := by
    rw [show (63 : ℕ) = 3 * (3 * 7) by rfl, hp.dvd_mul, hp.dvd_mul] at hpn
    rcases hpn with h | h | h <;>
      first | exact Or.inl (eq_of_prime_dvd (q := 3) hp (by decide) h) |
              exact Or.inr (eq_of_prime_dvd (q := 7) hp (by decide) h)
  rcases hdiv with rfl | rfl
  · have h2f : (2 : F8) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) F8) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    have h2z : (2 : E8) = 0 := by rw [← map_ofNat (algebraMap F8 E8) 2, h2f, map_zero]
    have hsq : γ8 ^ 2 = algebraMap F8 E8 α8 * γ8 + algebraMap F8 E8 α8 := by
      linear_combination gamma8_props.1 - h2z * (algebraMap F8 E8 α8 * γ8 + algebraMap F8 E8 α8)
    have hcube : γ8 ^ 3 = algebraMap F8 E8 (α8 ^ 2 + α8) * γ8 + algebraMap F8 E8 (α8 ^ 2) := by
      simp only [map_add, map_pow]; linear_combination (γ8 + algebraMap F8 E8 α8) * hsq
    have h21 : γ8 ^ 21 =
        algebraMap F8 E8 (α8 ^ 2 * (α8 ^ 2 + α8)) * γ8 + algebraMap F8 E8 (α8 ^ 4) := by
      rw [show γ8 ^ 21 = (γ8 ^ 9) ^ 2 * γ8 ^ 3 by ring, ← algebraMap_alpha8, ← map_pow, hcube]
      simp only [map_mul, map_add, map_pow]; ring
    have hα0 : α8 ≠ 0 := isPrimitiveRoot_alpha8.ne_zero (by decide)
    have hα1 : α8 ^ 2 + α8 ≠ 0 := fun hz ↦ by
      rcases mul_eq_zero.mp (by linear_combination hz - h2f * α8 : α8 * (α8 - 1) = 0) with h | h
      · exact hα0 h
      · exact isPrimitiveRoot_alpha8.ne_one (by decide) (sub_eq_zero.mp h)
    rw [show 63 / 3 = 21 by decide, h21]
    exact linear_combo_not_mem_range_ne_one gamma8_props.2.1 (mul_ne_zero (pow_ne_zero 2 hα0) hα1)
  · rw [show 63 / 7 = 9 by decide, ← algebraMap_alpha8]
    exact fun h1 ↦ isPrimitiveRoot_alpha8.ne_one (by decide)
      ((algebraMap F8 E8).injective (h1.trans (map_one _).symm))

/-! #### `E9 / F9` (`q = 9`, `q^2 - 1 = 80`) -/

/-- Irreducible quadratic polynomial `X^2 + α9 X + α9` over `𝔽_9` defining `E9 = 𝔽_{81}`. -/
@[expose] noncomputable def P9 : F9[X] := X ^ 2 + C α9 * X + C α9

/-- `P9 = X^2 + α9 X + α9` is irreducible over `𝔽_9`. -/
theorem irreducible_P9 : Irreducible P9 := by
  simpa [P9] using ((example1B_factors_irreducible 0).2.2 1 (by decide)).1

/-- Concrete quadratic extension `E9 = 𝔽_9[X] / (X^2 + α9 X + α9) ≅ 𝔽_{81}`. -/
@[expose] def E9 : Type := AdjoinRoot P9

instance : Fact (Irreducible P9) := ⟨irreducible_P9⟩
noncomputable instance : Field E9 := inferInstanceAs (Field (AdjoinRoot P9))
noncomputable instance : Algebra F9 E9 := inferInstanceAs (Algebra F9 (AdjoinRoot P9))
noncomputable instance : DecidableEq E9 := Classical.decEq E9

/-- Coordinate equivalence `E9 ≃ (Fin 2 → 𝔽_9)` induced by `AdjoinRoot.powerBasis`. -/
noncomputable def equivE9 : E9 ≃ (Fin 2 → F9) :=
  adjoinRootEquivFun P9 (quad_monic F9 α9 α9).ne_zero (quad_natDegree F9 α9 α9)

noncomputable instance : Fintype E9 := by classical exact Fintype.ofEquiv _ equivE9.symm

/-- `|E9| = 81`. -/
theorem card_E9 : Fintype.card E9 = 81 := by
  rw [Fintype.card_congr equivE9, Fintype.card_fun, card_F9, Fintype.card_fin]; decide

/-- Primitive element `γ9 ∈ E9` given by `AdjoinRoot.root P9`. -/
@[expose] noncomputable def γ9 : E9 := AdjoinRoot.root P9

private lemma gamma9_props :
    (γ9 ^ 2 + algebraMap F9 E9 α9 * γ9 + algebraMap F9 E9 α9 = 0) ∧
      γ9 ∉ Set.range (algebraMap F9 E9) ∧ algebraMap F9 E9 α9 = γ9 ^ 10 :=
  adjoinRoot_quad_props P9 rfl card_F9

/-- `algebraMap F9 E9 α9 = γ9 ^ 10`. -/
theorem algebraMap_alpha9 : algebraMap F9 E9 α9 = γ9 ^ 10 := gamma9_props.2.2

/-- `γ9` is a primitive `80`-th root of unity in `E9`. -/
theorem isPrimitiveRoot_gamma9 : IsPrimitiveRoot γ9 80 := by
  have h80 : γ9 ^ 80 = 1 := by
    rw [show γ9 ^ 80 = (γ9 ^ 10) ^ 8 by ring, ← algebraMap_alpha9, ← map_pow,
      isPrimitiveRoot_alpha9.pow_eq_one, map_one]
  refine isPrimitiveRoot_of_pow_div_prime_ne_one (by decide) h80 fun p hp hpn ↦ ?_
  have h3f : (3 : F9) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) F9) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have h3e : (3 : E9) = 0 := by rw [← map_ofNat (algebraMap F9 E9) 3, h3f, map_zero]
  have hdiv : p = 2 ∨ p = 5 := by
    rw [show (80 : ℕ) = 2 * (2 * (2 * (2 * 5))) by rfl, hp.dvd_mul, hp.dvd_mul,
      hp.dvd_mul, hp.dvd_mul] at hpn
    rcases hpn with h | h | h | h | h <;>
      first | exact Or.inl (eq_of_prime_dvd (q := 2) hp (by decide) h) |
              exact Or.inr (eq_of_prime_dvd (q := 5) hp (by decide) h)
  rcases hdiv with rfl | rfl
  · rw [show 80 / 2 = 40 by decide, show γ9 ^ 40 = (γ9 ^ 10) ^ 4 by ring, ← algebraMap_alpha9,
      ← map_pow, ← neg_one_eq_alpha9_pow_four, map_neg, map_one]
    exact fun hm1 ↦ one_ne_zero (by linear_combination h3e + hm1 : (1 : E9) = 0)
  · have hsq : γ9 ^ 2 = -algebraMap F9 E9 α9 * γ9 - algebraMap F9 E9 α9 := by
      linear_combination gamma9_props.1
    have hα2 : α9 ^ 2 = 2 * α9 + 1 := by
      linear_combination alpha9_sq_add_alpha9_add_two - h3f * (α9 + 1)
    have hα3 : α9 ^ 3 = 2 * α9 + 2 := by linear_combination (α9 + 2) * hα2 + h3f * α9
    have hcube : γ9 ^ 3 = algebraMap F9 E9 (α9 + 1) * γ9 + algebraMap F9 E9 (2 * α9 + 1) := by
      have ha : α9 ^ 2 - α9 = α9 + 1 := by linear_combination hα2
      rw [← ha, ← hα2]; simp only [map_sub, map_pow]
      linear_combination (γ9 - algebraMap F9 E9 α9) * hsq
    have hl : -(α9 + 1) ^ 2 * α9 + 2 * (α9 + 1) * (2 * α9 + 1) = α9 + 2 := by
      linear_combination -hα3 + 2 * hα2 + 2 * h3f * α9
    have hc0 : -((α9 + 1) ^ 2 * α9) + (2 * α9 + 1) ^ 2 = 2 * α9 + 1 := by
      linear_combination -hα3 + 2 * hα2 + h3f * α9
    have hsix : γ9 ^ 6 = algebraMap F9 E9 (α9 + 2) * γ9 + algebraMap F9 E9 (2 * α9 + 1) := by
      have hh : algebraMap F9 E9 ((α9 + 1) ^ 2) * (-algebraMap F9 E9 α9 * γ9 -
            algebraMap F9 E9 α9) + algebraMap F9 E9 (2 * (α9 + 1) * (2 * α9 + 1)) * γ9 +
          algebraMap F9 E9 ((2 * α9 + 1) ^ 2) =
          algebraMap F9 E9 (α9 + 2) * γ9 + algebraMap F9 E9 (2 * α9 + 1) := by
        rw [show algebraMap F9 E9 ((α9 + 1) ^ 2) * (-algebraMap F9 E9 α9 * γ9 -
              algebraMap F9 E9 α9) + algebraMap F9 E9 (2 * (α9 + 1) * (2 * α9 + 1)) * γ9 +
            algebraMap F9 E9 ((2 * α9 + 1) ^ 2) =
            algebraMap F9 E9 (-(α9 + 1) ^ 2 * α9 + 2 * (α9 + 1) * (2 * α9 + 1)) * γ9 +
            algebraMap F9 E9 (-((α9 + 1) ^ 2 * α9) + (2 * α9 + 1) ^ 2) by
          simp only [map_add, map_neg, map_mul]; ring, hl, hc0]
      calc γ9 ^ 6 = (γ9 ^ 3) ^ 2 := by ring
        _ = algebraMap F9 E9 ((α9 + 1) ^ 2) * γ9 ^ 2 + algebraMap F9 E9
              (2 * (α9 + 1) * (2 * α9 + 1)) * γ9 + algebraMap F9 E9 ((2 * α9 + 1) ^ 2) := by
            rw [hcube]; simp only [map_pow, map_mul, map_ofNat]; ring
        _ = algebraMap F9 E9 (α9 + 2) * γ9 + algebraMap F9 E9 (2 * α9 + 1) := by rw [hsq, hh]
    have h16 : γ9 ^ 16 =
        algebraMap F9 E9 (α9 * (α9 + 2)) * γ9 + algebraMap F9 E9 (α9 * (2 * α9 + 1)) := by
      rw [show γ9 ^ 16 = γ9 ^ 10 * γ9 ^ 6 by ring, ← algebraMap_alpha9, hsix]
      simp only [map_mul]; ring
    have hα0 : α9 ≠ 0 := isPrimitiveRoot_alpha9.ne_zero (by decide)
    have hα2_ne : α9 + 2 ≠ 0 := fun hz ↦
      isPrimitiveRoot_alpha9.ne_one (by decide) (by linear_combination hz - h3f : α9 = 1)
    rw [show 80 / 5 = 16 by decide, h16]
    exact linear_combo_not_mem_range_ne_one gamma9_props.2.1 (mul_ne_zero hα0 hα2_ne)

/-! #### `E11 / 𝔽_{11}` (`q = 11`, `q^2 - 1 = 120`) -/

section F11Extension

local instance instFactPrime11_ext : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Irreducible quadratic polynomial `X^2 + 4 X + 2` over `𝔽_{11}` defining `E11 = 𝔽_{121}`. -/
@[expose] noncomputable def P11 : (ZMod 11)[X] := X ^ 2 + C (4 : ZMod 11) * X + C (2 : ZMod 11)

/-- `P11 = X^2 + 4 X + 2` is irreducible over `𝔽_{11}`. -/
theorem irreducible_P11 : Irreducible P11 := by
  have hirr := ((example1C_factors_irreducible 0).2 2 (by decide)).1
  simpa [P11, show ((2 : ZMod 11) ^ 2) = 4 by decide] using hirr

/-- Concrete quadratic extension `E11 = 𝔽_{11}[X] / (X^2 + 4 X + 2) ≅ 𝔽_{121}`. -/
@[expose] def E11 : Type := AdjoinRoot P11

instance : Fact (Irreducible P11) := ⟨irreducible_P11⟩
noncomputable instance : Field E11 := inferInstanceAs (Field (AdjoinRoot P11))
noncomputable instance : Algebra (ZMod 11) E11 :=
  inferInstanceAs (Algebra (ZMod 11) (AdjoinRoot P11))
noncomputable instance : DecidableEq E11 := Classical.decEq E11

/-- Coordinate equivalence `E11 ≃ (Fin 2 → 𝔽_{11})` induced by `AdjoinRoot.powerBasis`. -/
noncomputable def equivE11 : E11 ≃ (Fin 2 → ZMod 11) :=
  adjoinRootEquivFun P11 (quad_monic (ZMod 11) 4 2).ne_zero (quad_natDegree (ZMod 11) 4 2)

noncomputable instance : Fintype E11 := by classical exact Fintype.ofEquiv _ equivE11.symm

/-- `|E11| = 121`. -/
theorem card_E11 : Fintype.card E11 = 121 := by
  rw [Fintype.card_congr equivE11, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- Primitive element `γ11 ∈ E11` given by `AdjoinRoot.root P11`. -/
@[expose] noncomputable def γ11 : E11 := AdjoinRoot.root P11

private lemma gamma11_props :
    (γ11 ^ 2 + algebraMap (ZMod 11) E11 4 * γ11 + algebraMap (ZMod 11) E11 2 = 0) ∧
      γ11 ∉ Set.range (algebraMap (ZMod 11) E11) ∧ algebraMap (ZMod 11) E11 2 = γ11 ^ 12 :=
  adjoinRoot_quad_props P11 rfl (ZMod.card 11)

/-- `algebraMap (ZMod 11) E11 2 = γ11 ^ 12`. -/
theorem algebraMap_two_F11 : algebraMap (ZMod 11) E11 2 = γ11 ^ 12 := gamma11_props.2.2

/-- `γ11` is a primitive `120`-th root of unity in `E11`. -/
theorem isPrimitiveRoot_gamma11 : IsPrimitiveRoot γ11 120 := by
  have h120 : γ11 ^ 120 = 1 := by
    rw [show γ11 ^ 120 = (γ11 ^ 12) ^ 10 by ring, ← algebraMap_two_F11, ← map_pow,
      isPrimitiveRoot_two_F11.pow_eq_one, map_one]
  refine isPrimitiveRoot_of_pow_div_prime_ne_one (by decide) h120 fun p hp hpn ↦ ?_
  have h11e : (11 : E11) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 11) E11) 11, show (11 : ZMod 11) = 0 by decide, map_zero]
  have hdiv : p = 2 ∨ p = 3 ∨ p = 5 := by
    rw [show (120 : ℕ) = 2 * (2 * (2 * (3 * 5))) by rfl, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
      hp.dvd_mul] at hpn
    rcases hpn with h | h | h | h | h <;>
      first | exact Or.inl (eq_of_prime_dvd (q := 2) hp (by decide) h) |
              exact Or.inr (Or.inl (eq_of_prime_dvd (q := 3) hp (by decide) h)) |
              exact Or.inr (Or.inr (eq_of_prime_dvd (q := 5) hp (by decide) h))
  rcases hdiv with rfl | rfl | rfl
  · rw [show 120 / 2 = 60 by decide, show γ11 ^ 60 = (γ11 ^ 12) ^ 5 by ring,
      ← algebraMap_two_F11, ← map_pow, show (2 : ZMod 11) ^ 5 = 10 by decide]
    intro h1
    have h10' : (10 : ZMod 11) = 1 :=
      (algebraMap (ZMod 11) E11).injective (h1.trans (map_one _).symm)
    revert h10'; decide
  · have hsq : γ11 ^ 2 = 7 * γ11 + 9 := by
      have h0 : γ11 ^ 2 + 4 * γ11 + 2 = 0 := by simpa [map_ofNat] using gamma11_props.1
      linear_combination h0 - h11e * (γ11 + 1)
    have hcube : γ11 ^ 3 = 3 * γ11 + 8 := by
      linear_combination (γ11 + 7) * hsq + h11e * (5 * γ11 + 5)
    have hfour : γ11 ^ 4 = 7 * γ11 + 5 := by
      linear_combination γ11 * hcube + 3 * hsq + h11e * (2 * γ11 + 2)
    have h40 : γ11 ^ 40 = γ11 + 7 := by
      have h12 : (γ11 ^ 12 : E11) = 2 := by rw [← algebraMap_two_F11, map_ofNat]
      rw [show γ11 ^ 40 = (γ11 ^ 12) ^ 3 * γ11 ^ 4 by ring, h12, hfour]
      linear_combination h11e * (5 * γ11 + 3)
    rw [show 120 / 3 = 40 by decide, h40]
    exact fun h1 ↦ gamma11_props.2.1 ⟨5, by rw [map_ofNat]; linear_combination h11e - h1⟩
  · rw [show 120 / 5 = 24 by decide, show γ11 ^ 24 = (γ11 ^ 12) ^ 2 by ring,
      ← algebraMap_two_F11, ← map_pow, show (2 : ZMod 11) ^ 2 = 4 by decide]
    intro h1
    have h4' : (4 : ZMod 11) = 1 :=
      (algebraMap (ZMod 11) E11).injective (h1.trans (map_one _).symm)
    revert h4'; decide

end F11Extension

/-! #### `E16 / F16` (`q = 16`, `q^2 - 1 = 255`) -/

/-- Irreducible quadratic polynomial `X^2 + α16 X + α16` over `𝔽_{16}` defining
`E16 = 𝔽_{256}`. -/
@[expose] noncomputable def P16 : F16[X] := X ^ 2 + C α16 * X + C α16

/-- `P16 = X^2 + α16 X + α16` is irreducible over `𝔽_{16}`. -/
theorem irreducible_P16 : Irreducible P16 := by
  have hirr := (irreducible_quad_even_iff (F := F16) (hq := by rw [card_F16]; decide)
    (hα := by rw [card_F16]; exact isPrimitiveRoot_alpha16) (i := 1)
    (by rw [card_F16]; decide)).mpr (by rw [card_F16, evenIrredSet_F16]; decide)
  simpa [P16] using hirr

/-- Concrete quadratic extension `E16 = 𝔽_{16}[X] / (X^2 + α16 X + α16) ≅ 𝔽_{256}`. -/
@[expose] def E16 : Type := AdjoinRoot P16

instance : Fact (Irreducible P16) := ⟨irreducible_P16⟩
noncomputable instance : Field E16 := inferInstanceAs (Field (AdjoinRoot P16))
noncomputable instance : Algebra F16 E16 := inferInstanceAs (Algebra F16 (AdjoinRoot P16))
noncomputable instance : DecidableEq E16 := Classical.decEq E16

/-- Coordinate equivalence `E16 ≃ (Fin 2 → 𝔽_{16})` induced by `AdjoinRoot.powerBasis`. -/
noncomputable def equivE16 : E16 ≃ (Fin 2 → F16) :=
  adjoinRootEquivFun P16 (quad_monic F16 α16 α16).ne_zero (quad_natDegree F16 α16 α16)

noncomputable instance : Fintype E16 := by classical exact Fintype.ofEquiv _ equivE16.symm

/-- `|E16| = 256`. -/
theorem card_E16 : Fintype.card E16 = 256 := by
  rw [Fintype.card_congr equivE16, Fintype.card_fun, card_F16, Fintype.card_fin]; decide

/-- Primitive element `γ16 ∈ E16` given by `AdjoinRoot.root P16`. -/
@[expose] noncomputable def γ16 : E16 := AdjoinRoot.root P16

private lemma gamma16_props :
    (γ16 ^ 2 + algebraMap F16 E16 α16 * γ16 + algebraMap F16 E16 α16 = 0) ∧
      γ16 ∉ Set.range (algebraMap F16 E16) ∧ algebraMap F16 E16 α16 = γ16 ^ 17 :=
  adjoinRoot_quad_props P16 rfl card_F16

/-- `algebraMap F16 E16 α16 = γ16 ^ 17`. -/
theorem algebraMap_alpha16 : algebraMap F16 E16 α16 = γ16 ^ 17 := gamma16_props.2.2

/-- `γ16` is a primitive `255`-th root of unity in `E16`. -/
theorem isPrimitiveRoot_gamma16 : IsPrimitiveRoot γ16 255 := by
  have h255 : γ16 ^ 255 = 1 := by
    rw [show γ16 ^ 255 = (γ16 ^ 17) ^ 15 by ring, ← algebraMap_alpha16, ← map_pow,
      isPrimitiveRoot_alpha16.pow_eq_one, map_one]
  refine isPrimitiveRoot_of_pow_div_prime_ne_one (by decide) h255 fun p hp hpn ↦ ?_
  rw [show (255 : ℕ) = 3 * (5 * 17) by rfl, hp.dvd_mul, hp.dvd_mul] at hpn
  rcases hpn with h3 | h5 | h17
  · rw [eq_of_prime_dvd hp (by decide) h3, show 255 / 3 = 85 by decide,
      show γ16 ^ 85 = (γ16 ^ 17) ^ 5 by ring, ← algebraMap_alpha16, ← map_pow]
    exact fun h1 ↦ alpha16_pow_five_ne_one
      ((algebraMap F16 E16).injective (h1.trans (map_one _).symm))
  · rw [eq_of_prime_dvd hp (by decide) h5, show 255 / 5 = 51 by decide,
      show γ16 ^ 51 = (γ16 ^ 17) ^ 3 by ring, ← algebraMap_alpha16, ← map_pow]
    exact fun h1 ↦ alpha16_cube_ne_one
      ((algebraMap F16 E16).injective (h1.trans (map_one _).symm))
  · rw [eq_of_prime_dvd hp (by decide) h17, show 255 / 17 = 15 by decide]
    intro h15
    have h16 : γ16 ^ Fintype.card F16 = γ16 := by
      rw [card_F16, show γ16 ^ 16 = γ16 * γ16 ^ 15 by ring, h15, mul_one]
    exact gamma16_props.2.1
      ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap γ16).mp h16)

end ConcreteQuadraticExtensions

/-! ### Part 4: Example 2 codeword complete weights and Example 3(A) shift-folding -/

/-- Example 2(A): for `q = 8`, `cyclotomicClass γ8 7 1` is nonempty (witnessed
by `γ8`) and every `a ∈ cyclotomicClass γ8 7 1` has complete weight `(0, 2, 0, 0, 2, 2, 2)`. -/
theorem example2A_codeword_weight :
    γ8 ∈ cyclotomicClass γ8 7 1 ∧
      ∀ a ∈ cyclotomicClass γ8 7 1,
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α8) (traceCodeword F8 γ8 7 9 a) ∘
          Fin.cast (by rw [card_F8]) = ![0, 2, 0, 0, 2, 2, 2] := by
  refine ⟨⟨0, by simp⟩, fun a ha ↦ ?_⟩
  have hcw := indexedCompleteWeight_traceCodeword_one_even (F := F8) (E := E8) (γ := γ8)
    (α := α8) (by rw [card_E8, card_F8]; decide) (by rw [card_F8]; exact isPrimitiveRoot_gamma8)
    (by rw [card_F8]; exact algebraMap_alpha8) (by rw [card_F8]; decide)
    (by rw [card_F8]; exact ha)
  rw [traceCodeword_eq_comp_finCongr (N' := Fintype.card F8 - 1) (n' := Fintype.card F8 + 1)
      γ8 (by rw [card_F8]) (by rw [card_F8]),
    CodingTheory.indexedCompleteWeight_comp_equiv, hcw]
  exact weightVecEven_F8

/-- Example 2(B): for `q = 9`, `cyclotomicClass γ9 8 0` and
`cyclotomicClass γ9 8 1` are nonempty (witnessed by `1` and `γ9`), codewords for `a ∈ C_0` have
complete weight `(1, 2, 0, 2, 1, 2, 0, 2)`, and codewords for `a ∈ C_1` have complete weight
`(0, 2, 2, 0, 0, 2, 2, 0)`. -/
theorem example2B_codeword_weight :
    (1 : E9) ∈ cyclotomicClass γ9 8 0 ∧
      γ9 ∈ cyclotomicClass γ9 8 1 ∧
      (∀ a ∈ cyclotomicClass γ9 8 0,
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α9) (traceCodeword F9 γ9 8 10 a) ∘
          Fin.cast (by rw [card_F9]) = ![1, 2, 0, 2, 1, 2, 0, 2]) ∧
      (∀ a ∈ cyclotomicClass γ9 8 1,
        CodingTheory.indexedCompleteWeight (alphaOrderIdx α9) (traceCodeword F9 γ9 8 10 a) ∘
          Fin.cast (by rw [card_F9]) = ![0, 2, 2, 0, 0, 2, 2, 0]) := by
  have hq2 : Fintype.card E9 = Fintype.card F9 ^ 2 := by rw [card_E9, card_F9]; decide
  have hγ : IsPrimitiveRoot γ9 (Fintype.card F9 ^ 2 - 1) := by
    rw [card_F9]; exact isPrimitiveRoot_gamma9
  have hα : algebraMap F9 E9 α9 = γ9 ^ (Fintype.card F9 + 1) := by
    rw [card_F9]; exact algebraMap_alpha9
  have hq_odd : Odd (Fintype.card F9) := by rw [card_F9]; decide
  have hhalf : Fintype.card F9 - 1 = 2 * ((Fintype.card F9 - 1) / 2) := by rw [card_F9]
  have hidx : ∀ i : Fin 8,
      (⟨(i : ℕ) % ((Fintype.card F9 - 1) / 2), Nat.mod_lt _ (by rw [card_F9]; decide)⟩ :
          Fin ((Fintype.card F9 - 1) / 2)) =
        Fin.cast (by rw [card_F9]) ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ :=
    fun i ↦ Fin.ext (by simp [card_F9])
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hcw := indexedCompleteWeight_traceCodeword_zero_odd (F := F9) (E := E9) (γ := γ9)
      (α := α9) hq2 hγ hα hq_odd hhalf (by rw [card_F9]; exact ha)
    rw [traceCodeword_eq_comp_finCongr (N' := Fintype.card F9 - 1) (n' := Fintype.card F9 + 1)
        γ9 (by rw [card_F9]) (by rw [card_F9]),
      CodingTheory.indexedCompleteWeight_comp_equiv, hcw]
    ext i; simp only [Function.comp_apply, vecSelfConcat_apply, Fin.val_cast]
    rw [hidx i, ← Function.comp_apply (f := weightVecOddZero α9), weightVecOddZero_F9]
    fin_cases i <;> decide
  · have hcw := indexedCompleteWeight_traceCodeword_one_odd (F := F9) (E := E9) (γ := γ9)
      (α := α9) hq2 hγ hα hq_odd hhalf (by rw [card_F9]; exact ha)
    rw [traceCodeword_eq_comp_finCongr (N' := Fintype.card F9 - 1) (n' := Fintype.card F9 + 1)
        γ9 (by rw [card_F9]) (by rw [card_F9]),
      CodingTheory.indexedCompleteWeight_comp_equiv, hcw]
    ext i; simp only [Function.comp_apply, vecSelfConcat_apply, Fin.val_cast]
    rw [hidx i, ← Function.comp_apply (f := weightVecOddOne α9), weightVecOddOne_F9]
    fin_cases i <;> decide

section F11Example2C

local instance instFactPrime11_ex2 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Example 2(C): for `q = 11`, `cyclotomicClass γ11 10 0` and
`cyclotomicClass γ11 10 1` are nonempty (witnessed by `1` and `γ11`), codewords for `a ∈ C_0`
have complete weight `(2, 1, 0, 0, 2, 2, 1, 0, 0, 2)`, and codewords for `a ∈ C_1` have complete
weight `(0, 2, 2, 0, 2, 0, 2, 2, 0, 2)`. -/
theorem example2C_codeword_weight :
    (1 : E11) ∈ cyclotomicClass γ11 10 0 ∧
      γ11 ∈ cyclotomicClass γ11 10 1 ∧
      (∀ a ∈ cyclotomicClass γ11 10 0,
        CodingTheory.indexedCompleteWeight (alphaOrderIdx (2 : ZMod 11))
          (traceCodeword (ZMod 11) γ11 10 12 a) = ![2, 1, 0, 0, 2, 2, 1, 0, 0, 2]) ∧
      (∀ a ∈ cyclotomicClass γ11 10 1,
        CodingTheory.indexedCompleteWeight (alphaOrderIdx (2 : ZMod 11))
          (traceCodeword (ZMod 11) γ11 10 12 a) = ![0, 2, 2, 0, 2, 0, 2, 2, 0, 2]) := by
  have hq2 : Fintype.card E11 = Fintype.card (ZMod 11) ^ 2 := by rw [card_E11, ZMod.card]; decide
  have hγ : IsPrimitiveRoot γ11 (Fintype.card (ZMod 11) ^ 2 - 1) := by
    rw [ZMod.card]; exact isPrimitiveRoot_gamma11
  have hα : algebraMap (ZMod 11) E11 (2 : ZMod 11) = γ11 ^ (Fintype.card (ZMod 11) + 1) := by
    rw [ZMod.card]; exact algebraMap_two_F11
  have hq_odd : Odd (Fintype.card (ZMod 11)) := by rw [ZMod.card]; decide
  have hhalf : Fintype.card (ZMod 11) - 1 = 2 * ((Fintype.card (ZMod 11) - 1) / 2) := by
    rw [ZMod.card]
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hcw := indexedCompleteWeight_traceCodeword_zero_odd (F := ZMod 11) (E := E11) (γ := γ11)
      (α := (2 : ZMod 11)) hq2 hγ hα hq_odd hhalf (by rw [ZMod.card]; exact ha)
    change CodingTheory.indexedCompleteWeight (alphaOrderIdx (2 : ZMod 11))
        (traceCodeword (ZMod 11) γ11 (Fintype.card (ZMod 11) - 1)
          (Fintype.card (ZMod 11) + 1) a) = _
    rw [hcw]; ext i; simp only [vecSelfConcat_apply]
    change weightVecOddZero (2 : ZMod 11) ⟨(i : ℕ) % 5, Nat.mod_lt _ (by decide)⟩ = _
    rw [weightVecOddZero_F11]; fin_cases i <;> decide
  · have hcw := indexedCompleteWeight_traceCodeword_one_odd (F := ZMod 11) (E := E11) (γ := γ11)
      (α := (2 : ZMod 11)) hq2 hγ hα hq_odd hhalf (by rw [ZMod.card]; exact ha)
    change CodingTheory.indexedCompleteWeight (alphaOrderIdx (2 : ZMod 11))
        (traceCodeword (ZMod 11) γ11 (Fintype.card (ZMod 11) - 1)
          (Fintype.card (ZMod 11) + 1) a) = _
    rw [hcw]; ext i; simp only [vecSelfConcat_apply]
    change weightVecOddOne (2 : ZMod 11) ⟨(i : ℕ) % 5, Nat.mod_lt _ (by decide)⟩ = _
    rw [weightVecOddOne_F11]; fin_cases i <;> decide

end F11Example2C

/-- Example 3(A): connecting the constructed field `𝔽_{16}` and its weight
vector `weightVecEven α16` directly with the shift-folding identity `shift_fold_example_q16` for
`(N, j) = (5, 2)`. -/
theorem example3A_F16_shift_fold :
    let W : Fin 15 → ℤ := fun i ↦ (weightVecEven α16 (Fin.cast (by rw [card_F16]) i) : ℤ)
    W = ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] ∧
      (TauCeti.cyclicShiftEquiv ℤ 15 ^ 2) W = ![0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2] ∧
      (TauCeti.cyclicShiftEquiv ℤ 15 ^ 7) W = ![0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0] ∧
      (TauCeti.cyclicShiftEquiv ℤ 15 ^ 12) W = ![0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2] ∧
      vecFold W 5 = ![4, 4, 4, 0, 4] ∧
      (TauCeti.cyclicShiftEquiv ℤ 5 ^ 2) (vecFold W 5) = ![0, 4, 4, 4, 4] ∧
      (∑ r ∈ Finset.range 3, (TauCeti.cyclicShiftEquiv ℤ 15 ^ (2 + 5 * r)) W) =
        ![0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4] ∧
      vecRepeat 15 (by decide) ((TauCeti.cyclicShiftEquiv ℤ 5 ^ 2) (vecFold W 5)) =
        ![0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4] := by
  dsimp only
  have hW : (fun i : Fin 15 ↦ (weightVecEven α16 (Fin.cast (by rw [card_F16]) i) : ℤ)) =
      ![0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2] := by
    ext i
    have hi := congr_fun weightVecEven_F16 i
    simp only [Function.comp_apply] at hi
    rw [hi]; fin_cases i <;> decide
  rw [hW]
  exact ⟨rfl, shift_fold_example_q16⟩

end

end Papers.arxiv_2506_11349
