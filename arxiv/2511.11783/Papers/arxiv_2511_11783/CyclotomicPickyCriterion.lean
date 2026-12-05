module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa Cortadellas Benitez, Carlos
   D'Andrea, Ana Belen de Felipe, Joel Hurtado Moreno, M. Eulalia Montoro, "On the effective
   Pourchet's Theorem", arXiv:2511.11783, https://arxiv.org/abs/2511.11783. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11783.HankelDiscriminant
public import Papers.arxiv_2511_11783.PadicPolynomials
public import Papers.arxiv_2511_11783.PourchetCriterion

import Papers.arxiv_2511_11783.EffectiveDecompositions
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Hensel Dichotomy for Degree $2(2k+1)$ and Koprowski's Example

This module formalizes the Hensel dichotomy for degree $d = 2(2k+1)$, Koprowski's polynomial
example, and the sharpness remark from Sections 1 and 3 (`\label{2}`) of *On the effective
Pourchet's Theorem* (`arXiv:2511.11783`), proved under standard Lean axioms:

1. **Hensel Dichotomy for Degree $2(2k+1)$ (`Theorem \ref{picky}`, `theorem_picky_pos`,
   `theorem_picky_neg`, `theorem_picky`)**: if $f \in \mathbb{Z}[x]$ is square-free of degree
   $d = 2(2k+1)$ and $f(t) > 0$ for all $t \in \mathbb{R}$, then for all sufficiently large
   $\ell \in \mathbb{N}$,
   $f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k} x^2 \in \Sigma_4(\mathbb{Q}[x])$ if and only if
   $f(0)$ is not of the form $2^{2a}(8b+1)$ with $a, b \in \mathbb{N}$.
2. **Koprowski's Example `\eqref{exx}` (`koprowskiPoly`, `not_isSquare_koprowskiPoly`,
   `isSquare_koprowskiPoly_eval_padicTwo`)**:
   $4x^6 + 4x^3 + 9 = (1 + 2x^3)^2 + 8$ is not a square in $\mathbb{Q}[x]$ yet evaluates to a
   square in $\mathbb{Q}_2$ at every $\alpha \in \mathbb{Q}$.
3. **Sharpness Remark (`sharpness_remark_X_sq_add_one`)**: for $f(x) = x^2 + 1$,
   $x^2 + 1 - 2^{-2\ell} x^2 \notin \Sigma_4(\mathbb{Q}[x])$ for every $\ell > 1$.

## Source correspondence

- `Theorem \ref{picky}`: `theorem_picky_pos`, `theorem_picky_neg`, `theorem_picky`.
- Equation `\eqref{exx}`: `koprowskiPoly`, `koprowskiPoly_def`, `koprowskiPoly_eq`,
  `not_isSquare_koprowskiPoly`, `isSquare_koprowskiPoly_eval_padicTwo`.
- Remark on line 618: `sharpness_remark_X_sq_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2511_11783

open IsDiscreteValuationRing Polynomial

/-! ### Internal $2$-adic Valuation and Multiplicity Helpers -/

section Helpers

private lemma exists_pow_valuation_mul_unit_padicInt {α : ℤ_[2]} (hα : α ≠ 0) :
    ∃ (a : ℕ) (w : ℤ_[2]ˣ), α = (2 : ℤ_[2]) ^ a * (w : ℤ_[2]) := by
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (PadicInt.span_singleton_eq_span_pow_valuation hα)
  have hw' : α * (w : ℤ_[2]) = (2 : ℤ_[2]) ^ α.valuation := by simpa using hw
  refine ⟨α.valuation, w⁻¹, ?_⟩
  rw [← hw', mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

private lemma norm_two_pow_padicInt (n : ℕ) : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  have hnorm_p : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def]; exact_mod_cast Padic.norm_p (p := 2)
  rw [norm_pow, hnorm_p, inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma norm_two_pow_mul_unit_padicInt (n : ℕ) (u : ℤ_[2]ˣ) :
    ‖(2 : ℤ_[2]) ^ n * (u : ℤ_[2])‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_mul, norm_two_pow_padicInt, PadicInt.norm_units, mul_one]

private lemma norm_two_pow_mul_le_padicInt (n : ℕ) (x : ℤ_[2]) :
    ‖(2 : ℤ_[2]) ^ n * x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_mul, norm_two_pow_padicInt]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one x)

private lemma odd_multiplicity_X_sub_C_of_derivative_ne_zero {K : Type*} [Field K] {G : K[X]}
    (hG0 : G ≠ 0) {α : K} (hroot : G.eval α = 0) (hderiv : G.derivative.eval α ≠ 0) :
    Odd (multiplicity (X - C α) G) := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ_eval : Q.eval α ≠ 0 := by
    have hd := congrArg (fun p : K[X] ↦ p.eval α) (congrArg Polynomial.derivative hQ)
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd ▸ hderiv
  have hndvd_Q : ¬ (X - C α) ∣ Q := fun hdvd ↦ hQ_eval (dvd_iff_isRoot.mp hdvd)
  have hirr : Irreducible (X - C α) := irreducible_X_sub_C α
  have hfin : FiniteMultiplicity (X - C α) G :=
    (hirr.prime.finiteMultiplicity_iff_ne_zero).mpr hG0
  set m := multiplicity (X - C α) G
  have hle : m ≤ 1 := by
    by_contra hgt
    obtain ⟨R, hR⟩ := dvd_trans (pow_dvd_pow (X - C α) (by omega : 2 ≤ m))
      (pow_multiplicity_dvd (X - C α) G)
    have hmul : (X - C α) * Q = (X - C α) * ((X - C α) * R) := by
      rw [← hQ, hR, sq, mul_assoc]
    exact hndvd_Q ⟨R, mul_left_cancel₀ hirr.ne_zero hmul⟩
  have hge : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hlt
    exact hfin.not_pow_dvd_of_multiplicity_lt (by change m < 1; omega)
      (by simpa using dvd_iff_isRoot.mpr hroot)
  have hm1 : m = 1 := le_antisymm hle hge
  rw [hm1]; exact odd_one

end Helpers

/-! ### 1. Hensel Dichotomy for Degree $2(2k+1)$ (`Theorem \ref{picky}`) -/

section TheoremPicky

private lemma exists_unit_mul_cyclotomic_X_sq_sub {f : ℤ[X]} {k l : ℕ}
    (hdeg : f.natDegree = 2 * (2 * k + 1)) (hl : 1 ≤ l) :
    ∃ (u : ℤ_[2]ˣ) (H_mon : ℤ_[2][X]),
      H_mon.Monic ∧
      H_mon.natDegree = 4 * k + 2 ∧
      H_mon.map (algebraMap ℤ_[2] ℚ_[2]) =
        C ((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * l)) *
          ((f.map (algebraMap ℤ ℚ) -
            C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2).map
              (algebraMap ℚ ℚ_[2])) ∧
      H_mon.map (PadicInt.toZMod (p := 2)) =
        (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) * (X : (ZMod 2)[X]) ^ 2 ∧
      ∀ α : ℤ_[2], H_mon.eval α = 0 ↔
        (2 : ℤ_[2]) ^ (2 * l) * (f.map (algebraMap ℤ ℤ_[2])).eval α =
          (α ^ 2 + α + 1) ^ (2 * k) * α ^ 2 := by
  let H_l : ℤ_[2][X] := C ((2 : ℤ_[2]) ^ (2 * l)) * f.map (algebraMap ℤ ℤ_[2]) -
    (X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k) * X ^ 2
  have hcyc_ne_z2 : (X ^ 2 + X + 1 : ℤ_[2][X]) ≠ 0 := by
    intro h0; have := congrArg (fun p : ℤ_[2][X] ↦ p.coeff 0) h0; simp at this
  have hcyc_deg : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k) * X ^ 2).natDegree = 4 * k + 2 := by
    have hquad : (X ^ 2 + X + 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    rw [natDegree_mul (pow_ne_zero _ hcyc_ne_z2) (pow_ne_zero 2 X_ne_zero),
      natDegree_pow, hquad, natDegree_X_pow]
    ring
  have hcyc_monic : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k) * X ^ 2).Monic := by
    refine Monic.mul (Monic.pow ?_ (2 * k)) (monic_X_pow 2)
    have hquad : (X ^ 2 + X + 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    rw [Monic, leadingCoeff, hquad]; compute_degree!
  have hu_lead : IsUnit (H_l.coeff (4 * k + 2)) := by
    have hlc1 : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k) * X ^ 2).coeff (4 * k + 2) = 1 := by
      rw [← hcyc_deg]; exact hcyc_monic.leadingCoeff
    dsimp only [H_l]; rw [coeff_sub, coeff_C_mul, coeff_map, eq_intCast, hlc1]
    exact padicInt_two_pow_sub_one_isUnit (by omega) _
  have hHl_deg : H_l.natDegree = 4 * k + 2 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hu_lead.ne_zero)
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    dsimp only [H_l]
    rw [coeff_sub, coeff_C_mul, coeff_map,
      coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [hcyc_deg]; exact hj)]
    simp
  let u : ℤ_[2]ˣ := hu_lead.unit
  let H_mon : ℤ_[2][X] := C ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * H_l
  have hH_mon_monic : H_mon.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hHl_deg]; exact Units.inv_mul u
  have hH_mon_deg : H_mon.natDegree = 4 * k + 2 := by
    rw [natDegree_C_mul (Units.ne_zero _), hHl_deg]
  let π := PadicInt.toZMod (p := 2)
  refine ⟨u, H_mon, hH_mon_monic, hH_mon_deg, ?_, ?_, ?_⟩
  · dsimp only [H_mon, H_l]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_map]
    rw [RingHom.ext_int ((algebraMap ℤ_[2] ℚ_[2]).comp (algebraMap ℤ ℤ_[2]))
      ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ))]
    have h2l : (2 : ℚ_[2]) ^ (2 * l) * (algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)) = 1 := by
      simp only [map_div₀, map_one, map_pow, map_ofNat]
      exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)
    have h2l_coe : (algebraMap ℤ_[2] ℚ_[2]) ((2 : ℤ_[2]) ^ (2 * l)) = (2 : ℚ_[2]) ^ (2 * l) := by
      norm_cast
    have hu_coe : (algebraMap ℤ_[2] ℚ_[2]) ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) =
        (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := rfl
    rw [h2l_coe, hu_coe]
    calc C (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
          (C ((2 : ℚ_[2]) ^ (2 * l)) *
            f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
          (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2)
      _ = C (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
            (C ((2 : ℚ_[2]) ^ (2 * l)) *
              f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
            (C ((2 : ℚ_[2]) ^ (2 * l)) * C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)))) *
              (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2) := by
          rw [← C_mul, h2l, map_one, one_mul]
      _ = C ((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * l)) *
            (f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
              C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l))) *
                (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2) := by
          rw [C_mul]; ring
  · have h2l_mod : π ((2 : ℤ_[2]) ^ (2 * l)) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (dvd_pow_self _ (by omega))
    have hHl_mod : H_l.map π =
        (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) * (X : (ZMod 2)[X]) ^ 2 := by
      dsimp only [H_l]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h2l_mod, map_zero,
        zero_mul, zero_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one]
      exact neg_zmod_two_poly_eq_self _
    have hu_mod : π (u : ℤ_[2]) = 1 := by
      have hcu : (u : ℤ_[2]) = H_l.coeff (4 * k + 2) := IsUnit.unit_spec hu_lead
      rw [hcu, ← coeff_map, hHl_mod]
      have hmon_z : ((X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) * (X : (ZMod 2)[X]) ^ 2).Monic := by
        refine Monic.mul (Monic.pow ?_ (2 * k)) (monic_X_pow 2)
        have hquad : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        rw [Monic, leadingCoeff, hquad]; compute_degree!
      have hcyc_ne_f2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
        intro h0; have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h0; simp at this
      have hdeg_z : ((X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) * (X : (ZMod 2)[X]) ^ 2).natDegree =
          4 * k + 2 := by
        have hquad : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        rw [natDegree_mul (pow_ne_zero _ hcyc_ne_f2) (pow_ne_zero 2 X_ne_zero),
          natDegree_pow, hquad, natDegree_X_pow]
        ring
      rw [← hdeg_z, ← leadingCoeff]; exact hmon_z.leadingCoeff
    have hu_inv_mod : π ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
      have h1 : π ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * π (u : ℤ_[2]) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rwa [hu_mod, mul_one] at h1
    dsimp only [H_mon]
    rw [Polynomial.map_mul, Polynomial.map_C, hu_inv_mod, map_one, one_mul, hHl_mod]
  · intro α
    dsimp only [H_mon, H_l]
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one,
      mul_eq_zero, Units.ne_zero, false_or, sub_eq_zero]

private lemma padicTwo_square_form_of_root {f : ℤ[X]} {k l : ℕ}
    (hdeg : f.natDegree = 2 * (2 * k + 1))
    (hc0_pos : 0 < f.coeff 0)
    (hl : padicValInt 2 (f.coeff 0) + padicValInt 2 (f.coeff 1) + 6 ≤ l)
    {α : ℤ_[2]}
    (hmain : (2 : ℤ_[2]) ^ (2 * l) * (f.map (algebraMap ℤ ℤ_[2])).eval α =
      (α ^ 2 + α + 1) ^ (2 * k) * α ^ 2) :
    ∃ a b : ℕ, f.coeff 0 = (2 : ℤ) ^ (2 * a) * (8 * b + 1) := by
  have hc0_ne : f.coeff 0 ≠ 0 := hc0_pos.ne'
  set k₀ := padicValInt 2 (f.coeff 0)
  set k₁ := padicValInt 2 (f.coeff 1)
  change k₀ + k₁ + 6 ≤ l at hl
  have hl_ge_k0 : k₀ ≤ l := by dsimp only [k₀, k₁] at hl; omega
  obtain ⟨c₀_tilde, hc₀_fac⟩ := padicValInt_dvd (p := 2) (f.coeff 0)
  obtain ⟨c₁_tilde, hc₁_fac⟩ := padicValInt_dvd (p := 2) (f.coeff 1)
  have hc₀_odd : ¬ (2 : ℤ) ∣ c₀_tilde := by
    rintro ⟨r, rfl⟩
    have hpow : ((2 : ℕ) ^ (k₀ + 1) : ℤ) ∣ f.coeff 0 :=
      ⟨r, by push_cast; rw [hc₀_fac, pow_succ]; ring⟩
    have hm : (2 : ℕ) ^ (k₀ + 1) ∣ (f.coeff 0).natAbs := Int.natCast_dvd.mp hpow
    have hle : k₀ + 1 ≤ padicValInt 2 (f.coeff 0) := by
      simpa [k₀, padicValInt] using (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hc0_ne)).mp hm
    omega
  have hc₁_odd : f.coeff 1 ≠ 0 → ¬ (2 : ℤ) ∣ c₁_tilde := by
    rintro hc₁0 ⟨r, rfl⟩
    have hpow : ((2 : ℕ) ^ (k₁ + 1) : ℤ) ∣ f.coeff 1 :=
      ⟨r, by push_cast; rw [hc₁_fac, pow_succ]; ring⟩
    have hm : (2 : ℕ) ^ (k₁ + 1) ∣ (f.coeff 1).natAbs := Int.natCast_dvd.mp hpow
    have hle : k₁ + 1 ≤ padicValInt 2 (f.coeff 1) := by
      simpa [k₁, padicValInt] using (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hc₁0)).mp hm
    omega
  have hα_ne : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, ← coeff_zero_eq_eval_zero, coeff_map,
      eq_intCast] at hmain
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (Int.cast_ne_zero.mpr hc0_ne) hmain
  obtain ⟨a_l, w, hα_fac⟩ := exists_pow_valuation_mul_unit_padicInt hα_ne
  let U_rhs : ℤ_[2]ˣ := (isUnit_sq_add_add_one_padicInt α).unit ^ k * w
  have hrhs_eq : (α ^ 2 + α + 1) ^ (2 * k) * α ^ 2 =
      (2 : ℤ_[2]) ^ (2 * a_l) * (U_rhs : ℤ_[2]) ^ 2 := by
    conv_rhs =>
      dsimp only [U_rhs]
      rw [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, mul_pow, ← pow_mul,
        mul_comm k 2]
    rw [hα_fac]; ring
  let d := f.natDegree
  have hd_ge2 : 2 ≤ d + 1 := by dsimp only [d]; omega
  let S_tail : ℤ_[2] := ∑ j ∈ Finset.Ico 2 (d + 1),
    (f.coeff j : ℤ_[2]) * (w : ℤ_[2]) ^ j * (2 : ℤ_[2]) ^ (2 * l + a_l * (j - 2))
  have hlhs_eq : (2 : ℤ_[2]) ^ (2 * l) * (f.map (algebraMap ℤ ℤ_[2])).eval α =
      (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) +
        (2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
        (2 : ℤ_[2]) ^ (2 * a_l) * S_tail := by
    dsimp only [d] at hd_ge2 ⊢
    rw [eval_eq_sum_range,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℤ_[2]),
      ← Finset.sum_range_add_sum_Ico _ hd_ge2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coeff_map, eq_intCast, pow_zero, mul_one, pow_one]
    have h0 : (2 : ℤ_[2]) ^ (2 * l) * (f.coeff 0 : ℤ_[2]) =
        (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) := by
      rw [hc₀_fac]; simp only [Int.cast_mul, Int.cast_pow, pow_add]; ring
    have h1 : (2 : ℤ_[2]) ^ (2 * l) * ((f.coeff 1 : ℤ_[2]) * α) =
        (2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) := by
      rw [hc₁_fac, hα_fac]; simp only [Int.cast_mul, Int.cast_pow, pow_add]; ring
    have h2 : (2 : ℤ_[2]) ^ (2 * l) *
        ∑ j ∈ Finset.Ico 2 (f.natDegree + 1), (f.coeff j : ℤ_[2]) * α ^ j =
        (2 : ℤ_[2]) ^ (2 * a_l) * S_tail := by
      dsimp only [S_tail, d]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [hα_fac, mul_pow, ← pow_mul]
      have hexp : 2 * l + a_l * j = 2 * a_l + (2 * l + a_l * (j - 2)) := by
        have hmul_j : 2 * a_l ≤ a_l * j := by nlinarith
        have hsub_j : a_l * j = a_l * 2 + a_l * (j - 2) := by
          rw [← mul_add, Nat.add_sub_of_le hj2]
        omega
      calc (2 : ℤ_[2]) ^ (2 * l) *
            ((f.coeff j : ℤ_[2]) * ((2 : ℤ_[2]) ^ (a_l * j) * (w : ℤ_[2]) ^ j))
          = (f.coeff j : ℤ_[2]) * (w : ℤ_[2]) ^ j * (2 : ℤ_[2]) ^ (2 * l + a_l * j) := by
              rw [pow_add]; ring
        _ = (2 : ℤ_[2]) ^ (2 * a_l) * ((f.coeff j : ℤ_[2]) * (w : ℤ_[2]) ^ j *
              (2 : ℤ_[2]) ^ (2 * l + a_l * (j - 2))) := by rw [hexp, pow_add]; ring
    rw [mul_add, mul_add, h0, h1, h2]
  have hrel : (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) +
      (2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
      (2 : ℤ_[2]) ^ (2 * a_l) * S_tail =
      (2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) := by
    rw [Units.val_pow_eq_pow_val, ← hlhs_eq, ← hrhs_eq, hmain]
  have hc₀_unit : IsUnit (c₀_tilde : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr hc₀_odd
  have hnorm_rhs : ‖(2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2])‖ =
      (2 : ℝ) ^ (-(2 * a_l : ℤ)) :=
    norm_two_pow_mul_unit_padicInt (2 * a_l) (U_rhs ^ 2)
  have h2_dvd_Stail : (2 : ℤ_[2]) ∣ S_tail := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hnorm_tail_lt : ‖(2 : ℤ_[2]) ^ (2 * a_l) * S_tail‖ < (2 : ℝ) ^ (-(2 * a_l : ℤ)) := by
    obtain ⟨R_t, hR_t⟩ := h2_dvd_Stail
    rw [hR_t, ← mul_assoc, mul_comm ((2 : ℤ_[2]) ^ (2 * a_l)) 2, ← pow_succ']
    exact lt_of_le_of_lt (norm_two_pow_mul_le_padicInt _ R_t)
      (zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega))
  have hnorm_t0 : ‖(2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2])‖ =
      (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) :=
    norm_two_pow_mul_unit_padicInt (2 * l + k₀) hc₀_unit.unit
  have hnot_case1 : ¬ (2 * l + k₁ + a_l ≤ 2 * a_l) := by
    intro hle1
    have hlt_0_al : 2 * l + k₀ < 2 * a_l := by dsimp only [k₀, k₁] at hl ⊢; omega
    have hlt_0_1 : 2 * l + k₀ < 2 * l + k₁ + a_l := by dsimp only [k₀, k₁] at hl ⊢; omega
    have ht0_eq : (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) =
        (2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) +
          -((2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
            (2 : ℤ_[2]) ^ (2 * a_l) * S_tail) := by linear_combination hrel
    have hrhs_lt : ‖(2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2])‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) := by
      rw [hnorm_rhs]; exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
    have ht1_lt : ‖(2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) *
        ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2]))‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) :=
      lt_of_le_of_lt (norm_two_pow_mul_le_padicInt _ _)
        (zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega))
    have htail_lt2 : ‖(2 : ℤ_[2]) ^ (2 * a_l) * S_tail‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) :=
      lt_trans hnorm_tail_lt
        (zpow_lt_zpow_right₀ (by norm_num) (n := -((2 * l + k₀ : ℕ) : ℤ)) (by push_cast; omega))
    have hdiff_lt : ‖(2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) +
        -((2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
          (2 : ℤ_[2]) ^ (2 * a_l) * S_tail)‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) := by
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hrhs_lt ?_)
      rw [norm_neg]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ht1_lt htail_lt2)
    rw [← ht0_eq, hnorm_t0] at hdiff_lt; exact lt_irrefl _ hdiff_lt
  have hgt_case1 : 2 * a_l < 2 * l + k₁ + a_l := by omega
  have hnorm_t1_lt : ‖(2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) *
      ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2]))‖ < (2 : ℝ) ^ (-(2 * a_l : ℤ)) :=
    lt_of_le_of_lt (norm_two_pow_mul_le_padicInt _ _)
      (zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega))
  have hnot_lt0 : ¬ (2 * a_l < 2 * l + k₀) := by
    intro hlt0
    have ht0_lt : ‖(2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2])‖ <
        (2 : ℝ) ^ (-(2 * a_l : ℤ)) := by
      rw [hnorm_t0]; exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hlhs_lt := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max
      ((2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) +
        (2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])))
      ((2 : ℤ_[2]) ^ (2 * a_l) * S_tail))
      (max_lt (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt ht0_lt hnorm_t1_lt)) hnorm_tail_lt)
    rw [hrel, hnorm_rhs] at hlhs_lt; exact lt_irrefl _ hlhs_lt
  have hnot_gt0 : ¬ (2 * l + k₀ < 2 * a_l) := by
    intro hgt0
    have ht0_eq : (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) =
        (2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) +
          -((2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
            (2 : ℤ_[2]) ^ (2 * a_l) * S_tail) := by linear_combination hrel
    have hrhs_lt : ‖(2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2])‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) := by
      rw [hnorm_rhs]; exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
    have ht1_lt := lt_trans hnorm_t1_lt
      (zpow_lt_zpow_right₀ (by norm_num) (n := -((2 * l + k₀ : ℕ) : ℤ)) (by push_cast; omega))
    have htail_lt2 := lt_trans hnorm_tail_lt
      (zpow_lt_zpow_right₀ (by norm_num) (n := -((2 * l + k₀ : ℕ) : ℤ)) (by push_cast; omega))
    have hdiff_lt : ‖(2 : ℤ_[2]) ^ (2 * a_l) * ((U_rhs ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) +
        -((2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
          (2 : ℤ_[2]) ^ (2 * a_l) * S_tail)‖ <
        (2 : ℝ) ^ (-((2 * l + k₀ : ℕ) : ℤ)) := by
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hrhs_lt ?_)
      rw [norm_neg]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ht1_lt htail_lt2)
    rw [← ht0_eq, hnorm_t0] at hdiff_lt; exact lt_irrefl _ hdiff_lt
  have hexp_eq : 2 * l + k₀ = 2 * a_l := by omega
  let a := k₀ / 2
  have hk₀_even : k₀ = 2 * a := by omega
  have hal_eq : a_l = l + a := by omega
  have hfactor_eq : (2 : ℤ_[2]) ^ (2 * a_l) *
      ((c₀_tilde : ℤ_[2]) +
        (2 : ℤ_[2]) ^ (k₁ + l - a) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) + S_tail) =
      (2 : ℤ_[2]) ^ (2 * a_l) * (U_rhs : ℤ_[2]) ^ 2 := by
    have h1 : 2 * l + k₁ + a_l = 2 * a_l + (k₁ + l - a) := by omega
    calc (2 : ℤ_[2]) ^ (2 * a_l) *
          ((c₀_tilde : ℤ_[2]) +
            (2 : ℤ_[2]) ^ (k₁ + l - a) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) + S_tail)
        = (2 : ℤ_[2]) ^ (2 * a_l) * (c₀_tilde : ℤ_[2]) +
            ((2 : ℤ_[2]) ^ (2 * a_l) * (2 : ℤ_[2]) ^ (k₁ + l - a)) *
              ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
            (2 : ℤ_[2]) ^ (2 * a_l) * S_tail := by ring
      _ = (2 : ℤ_[2]) ^ (2 * l + k₀) * (c₀_tilde : ℤ_[2]) +
            (2 : ℤ_[2]) ^ (2 * l + k₁ + a_l) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) +
            (2 : ℤ_[2]) ^ (2 * a_l) * S_tail := by
          conv_lhs => rw [← pow_add, ← h1]
          rw [← hexp_eq]
      _ = (2 : ℤ_[2]) ^ (2 * a_l) * (U_rhs : ℤ_[2]) ^ 2 := by
          rw [← Units.val_pow_eq_pow_val]; exact hrel
  have hcancelled : (c₀_tilde : ℤ_[2]) +
      (2 : ℤ_[2]) ^ (k₁ + l - a) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) + S_tail =
      (U_rhs : ℤ_[2]) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hfactor_eq
  have h8_mid : (8 : ℤ_[2]) ∣
      (2 : ℤ_[2]) ^ (k₁ + l - a) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) := by
    refine dvd_mul_of_dvd_left ?_ _
    simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using
      (pow_dvd_pow (2 : ℤ_[2]) (by omega : 3 ≤ k₁ + l - a))
  have h8_tail : (8 : ℤ_[2]) ∣ S_tail := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    refine dvd_mul_of_dvd_right ?_ _
    simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using
      (pow_dvd_pow (2 : ℤ_[2]) (by omega : 3 ≤ 2 * l + a_l * (j - 2)))
  have h8_c0 : (8 : ℤ_[2]) ∣ (c₀_tilde : ℤ_[2]) - 1 := by
    have hsub : (c₀_tilde : ℤ_[2]) - 1 = ((U_rhs : ℤ_[2]) ^ 2 - 1) -
        ((2 : ℤ_[2]) ^ (k₁ + l - a) * ((c₁_tilde : ℤ_[2]) * (w : ℤ_[2])) + S_tail) := by
      linear_combination hcancelled
    rw [hsub]
    exact dvd_sub (PadicInt.eight_dvd_sq_sub_one_of_isUnit U_rhs.isUnit) (dvd_add h8_mid h8_tail)
  have h8_int : (8 : ℤ) ∣ c₀_tilde - 1 := by
    have h8' : (2 : ℤ_[2]) ^ 3 ∣ ((c₀_tilde - 1 : ℤ) : ℤ_[2]) := by
      simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using h8_c0
    have h8'' := (PadicInt.pow_p_dvd_int_iff (p := 2) 3 (c₀_tilde - 1)).mp h8'
    norm_num at h8''
    exact h8''
  obtain ⟨b_int, hb_int⟩ := h8_int
  have hc₀_fac' : f.coeff 0 = (2 : ℤ) ^ k₀ * c₀_tilde := hc₀_fac
  have hc0_tilde_pos : 0 < c₀_tilde := by
    by_contra hle; push Not at hle
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ k₀ := by positivity
    nlinarith
  have hb_nonneg : 0 ≤ b_int := by omega
  refine ⟨a, b_int.toNat, ?_⟩
  have hb_eq : (b_int.toNat : ℤ) = b_int := Int.toNat_of_nonneg hb_nonneg
  rw [hc₀_fac', hk₀_even, hb_eq, show c₀_tilde = 8 * b_int + 1 by omega]

/-- **Theorem `\ref{picky}` (positive case)**: if $f \in \mathbb{Z}[x]$ is square-free of degree
$d = 2(2k+1)$ ($k \in \mathbb{N}$) with $f(t) > 0$ for all $t \in \mathbb{R}$, and $f(0)$ is not of
the form $2^{2a}(8b+1)$ with $a, b \in \mathbb{N}$, then there exists $\ell_0 \in \mathbb{N}$ such
that $f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k} x^2 \in \Sigma_4(\mathbb{Q}[x])$ for all
$\ell \ge \ell_0$. -/
theorem theorem_picky_pos {f : ℤ[X]} (hsf : Squarefree (f.map (algebraMap ℤ ℚ)))
    {k : ℕ} (hdeg : f.natDegree = 2 * (2 * k + 1))
    (hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℤ ℝ)).eval t)
    (hnot_sq : ¬ ∃ a b : ℕ, f.coeff 0 = (2 : ℤ) ^ (2 * a) * (8 * b + 1)) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀,
      f.map (algebraMap ℤ ℚ) -
          C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 ∈
        Ring.sumSqBounded ℚ[X] 4 := by
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  let gQ : ℚ[X] := (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2
  have hfQ_deg : fQ.natDegree = 4 * k + 2 := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hdeg]; ring
  have hgQ_deg : gQ.natDegree = 4 * k + 2 := by
    have hquad : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hcyc_ne : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0; simp at this
    dsimp only [gQ]
    rw [natDegree_mul (pow_ne_zero _ hcyc_ne) (pow_ne_zero 2 X_ne_zero),
      natDegree_pow, hquad, natDegree_X_pow]
    ring
  have hfQ_pos : ∀ t : ℝ, 0 < (fQ.map (algebraMap ℚ ℝ)).eval t := by
    intro t
    have hcomp : fQ.map (algebraMap ℚ ℝ) = f.map (algebraMap ℤ ℝ) := by
      dsimp only [fQ]
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ)) _]
    rw [hcomp]; exact hpos t
  obtain ⟨l', hl'⟩ :=
    exists_dyadic_bound_pos_sub hsf hfQ_pos (by omega : gQ.natDegree ≤ fQ.natDegree)
  have hc0_pos : 0 < f.coeff 0 := by
    have h0 := hpos 0
    simp only [eval_map, eval₂_at_zero, eq_intCast, Int.cast_pos] at h0
    exact h0
  set k₀ := padicValInt 2 (f.coeff 0)
  set k₁ := padicValInt 2 (f.coeff 1)
  refine ⟨max (max l' 3) (k₀ + k₁ + 6), fun l hl ↦ ?_⟩
  have hl_ge_l' : l' ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have hl_ge3 : 3 ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have hl_ge_k : k₀ + k₁ + 6 ≤ l := (le_max_right _ _).trans hl
  let G : ℚ[X] := fQ - C (1 / (2 : ℚ) ^ (2 * l)) * gQ
  have hG_eq : f.map (algebraMap ℤ ℚ) -
      C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 = G := by
    dsimp only [G, fQ, gQ]; ring
  rw [hG_eq]
  obtain ⟨u, H_mon, hH_mon_monic, hH_mon_deg, hmap_H, hH_mod, heval_H⟩ :=
    exists_unit_mul_cyclotomic_X_sq_sub (k := k) (l := l) hdeg (by omega)
  let π := PadicInt.toZMod (p := 2)
  let g₁ : ℤ_[2][X] := (X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k)
  let h₁ : ℤ_[2][X] := X ^ 2
  have hg₁_mon : g₁.Monic := by
    refine Monic.pow ?_ (2 * k)
    have hquad : (X ^ 2 + X + 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    rw [Monic, leadingCoeff, hquad]; compute_degree!
  obtain ⟨g_hen, h_hen, hg_hen_mon, hg_hen_mod, _, hH_fac⟩ :=
    padic_hensel_factorization 2 H_mon g₁ h₁ hg₁_mon
      (by simpa [g₁, h₁] using isCoprime_X_sq_add_X_add_one_pow_X_sq_zmod_two (2 * k))
      (by simpa [g₁, h₁] using hH_mod)
  have hg_hen_deg : g_hen.natDegree = 4 * k := by
    rw [← hg_hen_mon.natDegree_map π, hg_hen_mod]
    have hquad : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    dsimp only [g₁]
    rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, natDegree_pow, hquad]
    ring
  have hh_hen_mon : h_hen.Monic := hg_hen_mon.of_mul_monic_left (hH_fac ▸ hH_mon_monic)
  have hh_hen_deg : h_hen.natDegree = 2 := by
    have hmul_deg := congrArg Polynomial.natDegree hH_fac
    rw [natDegree_mul hg_hen_mon.ne_zero hh_hen_mon.ne_zero, hH_mon_deg, hg_hen_deg] at hmul_deg
    omega
  refine mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo
    (fun t ↦ (hl' l hl_ge_l' t).le) fun q hq_irr hq_dvd ↦ ?_
  have hmap_H' : H_mon.map (algebraMap ℤ_[2] ℚ_[2]) =
      C ((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * l)) *
        G.map (algebraMap ℚ ℚ_[2]) := by
    have hG_def : f.map (algebraMap ℤ ℚ) -
        C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 = G := by
      dsimp only [G, fQ, gQ]; ring
    rw [← hG_def]
    exact hmap_H
  refine even_natDegree_of_monic_lift_dvd hH_mon_monic hmap_H'
    (fun p₀ hp₀_mon hp₀_irr hp₀_dvd ↦ ?_) hq_irr hq_dvd
  have hp₀_map_dvd : p₀.map (algebraMap ℤ_[2] ℚ_[2]) ∣
      g_hen.map (algebraMap ℤ_[2] ℚ_[2]) * h_hen.map (algebraMap ℤ_[2] ℚ_[2]) := by
    rw [← Polynomial.map_mul, ← hH_fac]
    exact map_dvd (algebraMap ℤ_[2] ℚ_[2]) hp₀_dvd
  rcases hp₀_irr.prime.dvd_or_dvd hp₀_map_dvd with hpg | hph
  · obtain ⟨r, hr⟩ := hpg
    have hr_mon : r.Monic :=
      (hp₀_mon.map (algebraMap ℤ_[2] ℚ_[2])).of_mul_monic_left
        (hr ▸ hg_hen_mon.map (algebraMap ℤ_[2] ℚ_[2]))
    obtain ⟨p₁, r₁, _, _, hp₁_map, hr₁_map⟩ :=
      monic_factors_mem_padicInt 2 hg_hen_mon (hp₀_mon.map (algebraMap ℤ_[2] ℚ_[2])) hr_mon hr
    have hp₁_eq : p₁ = p₀ :=
      Polynomial.map_injective (algebraMap ℤ_[2] ℚ_[2])
        (IsFractionRing.injective ℤ_[2] ℚ_[2]) hp₁_map
    have hp₀_dvd_g : p₀ ∣ g_hen := by
      refine ⟨r₁, ?_⟩
      apply Polynomial.map_injective (algebraMap ℤ_[2] ℚ_[2])
        (IsFractionRing.injective ℤ_[2] ℚ_[2])
      rw [Polynomial.map_mul, ← hp₁_eq, hp₁_map, hr₁_map, hr]
    exact even_natDegree_of_dvd_hensel_cyclotomic hg_hen_mon (by simpa [g₁] using hg_hen_mod)
      hp₀_irr hp₀_mon hp₀_dvd_g
  · have hp₀_deg_le : p₀.natDegree ≤ 2 := by
      have hle := natDegree_le_of_dvd hph (hh_hen_mon.map (algebraMap ℤ_[2] ℚ_[2])).ne_zero
      rwa [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[2] ℚ_[2]),
        natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[2] ℚ_[2]), hh_hen_deg] at hle
    have hp₀_deg_pos : 0 < p₀.natDegree := by
      have hpos_m := hp₀_irr.natDegree_pos
      rwa [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])] at hpos_m
    rcases (by omega : p₀.natDegree = 2 ∨ p₀.natDegree = 1) with hdeg2 | hdeg1
    · rw [hdeg2]; exact even_two_mul 1
    · exfalso
      let α : ℤ_[2] := -p₀.coeff 0
      have hp₀_eq : p₀ = X - C α := by
        have hlin := eq_X_add_C_of_natDegree_le_one (by omega : p₀.natDegree ≤ 1)
        have hlc1 : p₀.coeff 1 = 1 := by
          have := hp₀_mon.leadingCoeff; rwa [leadingCoeff, hdeg1] at this
        rw [hlc1, map_one, one_mul] at hlin
        rw [hlin]; dsimp only [α]; rw [C_neg, sub_neg_eq_add]
      have hα_root : H_mon.eval α = 0 := by
        have h1 : (p₀.map (algebraMap ℤ_[2] ℚ_[2])).eval (algebraMap ℤ_[2] ℚ_[2] α) = 0 := by
          rw [hp₀_eq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            eval_sub, eval_X, eval_C, sub_self]
        obtain ⟨q_r, hq_r⟩ := hph
        have h2 : (H_mon.map (algebraMap ℤ_[2] ℚ_[2])).eval (algebraMap ℤ_[2] ℚ_[2] α) = 0 := by
          rw [hH_fac, Polynomial.map_mul, eval_mul, hq_r, eval_mul, h1, zero_mul, mul_zero]
        have heval_coe :
            (H_mon.map (algebraMap ℤ_[2] ℚ_[2])).eval (algebraMap ℤ_[2] ℚ_[2] α) =
              algebraMap ℤ_[2] ℚ_[2] (H_mon.eval α) := by
          rw [Polynomial.eval_map]
          exact (Polynomial.hom_eval₂ H_mon (RingHom.id ℤ_[2]) (algebraMap ℤ_[2] ℚ_[2]) α).symm
        rw [heval_coe] at h2
        exact (map_eq_zero_iff (algebraMap ℤ_[2] ℚ_[2])
          (IsFractionRing.injective ℤ_[2] ℚ_[2])).mp h2
      exact hnot_sq (padicTwo_square_form_of_root hdeg hc0_pos hl_ge_k ((heval_H α).mp hα_root))

/-- **Theorem `\ref{picky}` (negative case)**: if $f \in \mathbb{Z}[x]$ is square-free of degree
$d = 2(2k+1)$ ($k \in \mathbb{N}$) with $f(t) > 0$ for all $t \in \mathbb{R}$, and
$f(0) = 2^{2a}(8b+1)$ with $a, b \in \mathbb{N}$, then there exists $\ell_0 \in \mathbb{N}$ such
that $f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k} x^2 \notin \Sigma_4(\mathbb{Q}[x])$ for all
$\ell \ge \ell_0$. -/
theorem theorem_picky_neg {f : ℤ[X]} (_hsf : Squarefree (f.map (algebraMap ℤ ℚ)))
    {k : ℕ} (_hdeg : f.natDegree = 2 * (2 * k + 1))
    (_hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℤ ℝ)).eval t)
    (hsq : ∃ a b : ℕ, f.coeff 0 = (2 : ℤ) ^ (2 * a) * (8 * b + 1)) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀,
      f.map (algebraMap ℤ ℚ) -
          C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 ∉
        Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨a, b, hc0⟩ := hsq
  refine ⟨a + 3, fun l hl ↦ ?_⟩
  let G : ℚ[X] := f.map (algebraMap ℤ ℚ) -
    C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2
  let H_l : ℤ_[2][X] := C ((2 : ℤ_[2]) ^ (2 * l)) * f.map (algebraMap ℤ ℤ_[2]) -
    (X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k) * X ^ 2
  let γ : ℤ_[2] := (2 : ℤ_[2]) ^ (l + a)
  let δ : ℕ := l + a + 1
  have h8_γ : (8 : ℤ_[2]) ∣ γ := by
    simpa [γ, show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using
      (pow_dvd_pow (2 : ℤ_[2]) (by omega : 3 ≤ l + a))
  have h8_cyc : (8 : ℤ_[2]) ∣ (γ ^ 2 + γ + 1) ^ (2 * k) - 1 := by
    have hsq_u := PadicInt.eight_dvd_sq_sub_one_of_isUnit (isUnit_sq_add_add_one_padicInt γ)
    have hpow_eq : (γ ^ 2 + γ + 1) ^ (2 * k) = ((γ ^ 2 + γ + 1) ^ 2) ^ k := by
      rw [pow_mul (γ ^ 2 + γ + 1) 2 k]
    rw [hpow_eq]
    nth_rw 2 [← one_pow k]
    exact dvd_trans hsq_u (sub_dvd_pow_sub_pow ((γ ^ 2 + γ + 1) ^ 2) 1 k)
  have hg_newton : (2 : ℤ_[2]) ^ (2 * δ + 1) ∣ H_l.eval γ := by
    have hd_pos : 1 ≤ f.natDegree + 1 := Nat.le_add_left 1 f.natDegree
    have heval : H_l.eval γ =
        (2 : ℤ_[2]) ^ (2 * l + 2 * a) * ((8 * (b : ℤ_[2]) + 1) - (γ ^ 2 + γ + 1) ^ (2 * k)) +
          ∑ j ∈ Finset.Ico 1 (f.natDegree + 1),
            (f.coeff j : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 * l + (l + a) * j) := by
      dsimp only [H_l]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
      rw [eval_eq_sum_range,
        natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℤ_[2]),
        ← Finset.sum_range_add_sum_Ico _ hd_pos]
      simp only [Finset.sum_range_one, coeff_map, eq_intCast, pow_zero, mul_one, hc0]
      push_cast
      have hterm0 : (2 : ℤ_[2]) ^ (2 * l) * ((2 : ℤ_[2]) ^ (2 * a) * (8 * (b : ℤ_[2]) + 1)) -
          (γ ^ 2 + γ + 1) ^ (2 * k) * γ ^ 2 =
          (2 : ℤ_[2]) ^ (2 * l + 2 * a) * ((8 * (b : ℤ_[2]) + 1) - (γ ^ 2 + γ + 1) ^ (2 * k)) := by
        dsimp only [γ]
        rw [← pow_mul, show (l + a) * 2 = 2 * l + 2 * a by ring, pow_add]; ring
      have hsum_tail : (2 : ℤ_[2]) ^ (2 * l) *
          ∑ j ∈ Finset.Ico 1 (f.natDegree + 1), (f.coeff j : ℤ_[2]) * γ ^ j =
          ∑ j ∈ Finset.Ico 1 (f.natDegree + 1),
            (f.coeff j : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 * l + (l + a) * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [γ]; rw [← pow_mul, pow_add]; ring
      rw [mul_add, add_sub_right_comm, hterm0, hsum_tail]
    rw [heval]
    refine dvd_add ?_ ?_
    · obtain ⟨q, hq⟩ := h8_cyc
      have hsub : (8 * (b : ℤ_[2]) + 1) - (γ ^ 2 + γ + 1) ^ (2 * k) =
          (2 : ℤ_[2]) ^ 3 * ((b : ℤ_[2]) - q) := by
        have h8 : (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 := by norm_num
        rw [← h8]; linear_combination -hq
      rw [hsub, ← mul_assoc, ← pow_add, show 2 * δ + 1 = 2 * l + 2 * a + 3 by dsimp only [δ]; omega]
      exact dvd_mul_right _ _
    · refine Finset.dvd_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hmul : (l + a) * 1 ≤ (l + a) * j := Nat.mul_le_mul_left (l + a) hj1
      exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by dsimp only [δ]; omega)) _
  let W_unit : ℤ_[2] := -(γ ^ 2 + γ + 1) ^ (2 * k) +
    ((2 : ℤ_[2]) ^ (l - a - 1) * (f.map (algebraMap ℤ ℤ_[2])).derivative.eval γ -
      (k : ℤ_[2]) * (γ ^ 2 + γ + 1) ^ (2 * k - 1) * (2 * γ + 1) * (2 : ℤ_[2]) ^ (l + a))
  have hderiv_eq : H_l.derivative.eval γ = (2 : ℤ_[2]) ^ (l + a + 1) * W_unit := by
    have hl_ge : a + 3 ≤ l := hl
    dsimp only [H_l, W_unit]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_add, derivative_X, derivative_one, Nat.cast_mul, Nat.cast_ofNat, mul_one,
      add_zero, eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
    have h2l_split : (2 : ℤ_[2]) ^ (2 * l) =
        (2 : ℤ_[2]) ^ (l + a + 1) * (2 : ℤ_[2]) ^ (l - a - 1) := by
      rw [← pow_add]; congr 1; omega
    have hγ_split : (2 : ℤ_[2]) * γ = (2 : ℤ_[2]) ^ (l + a + 1) := by
      dsimp only [γ]; rw [← pow_succ']
    have hpow21 : (2 : ℕ) - 1 = 1 := rfl
    rw [hpow21, pow_one]
    set B_cyc : ℤ_[2] := (γ ^ 2 + γ + 1) ^ (2 * k - 1)
    have halg : (2 : ℤ_[2]) ^ (2 * l) * (f.map (algebraMap ℤ ℤ_[2])).derivative.eval γ -
          ((2 : ℤ_[2]) * (k : ℤ_[2]) * B_cyc * (2 * γ + 1) * γ ^ 2 +
            (γ ^ 2 + γ + 1) ^ (2 * k) * ((2 : ℤ_[2]) * γ)) =
        (2 : ℤ_[2]) ^ (2 * l) * (f.map (algebraMap ℤ ℤ_[2])).derivative.eval γ -
          (k : ℤ_[2]) * B_cyc * (2 * γ + 1) * ((2 : ℤ_[2]) * γ) * γ -
          (γ ^ 2 + γ + 1) ^ (2 * k) * ((2 : ℤ_[2]) * γ) := by ring
    rw [halg, h2l_split, hγ_split]
    dsimp only [γ]
    ring
  have hW_isUnit : IsUnit W_unit := by
    have hu1 : IsUnit (-(γ ^ 2 + γ + 1) ^ (2 * k)) :=
      ((isUnit_sq_add_add_one_padicInt γ).pow (2 * k)).neg
    have h2_dvd : (2 : ℤ_[2]) ∣ W_unit - (-(γ ^ 2 + γ + 1) ^ (2 * k)) := by
      have hl_ge : a + 3 ≤ l := hl
      have h1 : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (l - a - 1) := dvd_pow_self _ (by omega)
      have h2 : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (l + a) := dvd_pow_self _ (by omega)
      have hsub_eq : W_unit - (-(γ ^ 2 + γ + 1) ^ (2 * k)) =
          (2 : ℤ_[2]) ^ (l - a - 1) * (f.map (algebraMap ℤ ℤ_[2])).derivative.eval γ -
          (k : ℤ_[2]) * (γ ^ 2 + γ + 1) ^ (2 * k - 1) * (2 * γ + 1) * (2 : ℤ_[2]) ^ (l + a) := by
        dsimp only [W_unit]; ring
      rw [hsub_eq]
      exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    by_contra hnu
    have h2_u1 : (2 : ℤ_[2]) ∣ -(γ ^ 2 + γ + 1) ^ (2 * k) := by
      have := dvd_sub (PadicInt.not_isUnit_iff_dvd.mp hnu) h2_dvd
      rwa [sub_sub_cancel] at this
    exact PadicInt.not_isUnit_iff_dvd.mpr h2_u1 hu1
  have hd1_newton : (2 : ℤ_[2]) ^ δ ∣ H_l.derivative.eval γ := ⟨W_unit, hderiv_eq⟩
  have hd2_newton : ¬ (2 : ℤ_[2]) ^ (δ + 1) ∣ H_l.derivative.eval γ := by
    rintro ⟨q, hq⟩
    have hq' : (2 : ℤ_[2]) ^ δ * W_unit = (2 : ℤ_[2]) ^ δ * ((2 : ℤ_[2]) * q) := by
      rw [← hderiv_eq, hq, pow_succ]; ring
    exact PadicInt.not_isUnit_iff_dvd.mpr
      ⟨q, mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hq'⟩ hW_isUnit
  obtain ⟨γ', hroot', _, hderiv', -⟩ :=
    padic_newton_simple_root 2 H_l γ δ hg_newton hd1_newton hd2_newton
  let H_Q2 : ℚ_[2][X] := H_l.map (algebraMap ℤ_[2] ℚ_[2])
  have hHQ2_root : H_Q2.eval (algebraMap ℤ_[2] ℚ_[2] γ') = 0 := by
    have heval_coe :
        (H_l.map (algebraMap ℤ_[2] ℚ_[2])).eval (algebraMap ℤ_[2] ℚ_[2] γ') =
          algebraMap ℤ_[2] ℚ_[2] (H_l.eval γ') := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ H_l (RingHom.id ℤ_[2]) (algebraMap ℤ_[2] ℚ_[2]) γ').symm
    dsimp only [H_Q2]
    rw [heval_coe, hroot', map_zero]
  have hHQ2_deriv : H_Q2.derivative.eval (algebraMap ℤ_[2] ℚ_[2] γ') ≠ 0 := by
    have heval_coe :
        (H_l.derivative.map (algebraMap ℤ_[2] ℚ_[2])).eval (algebraMap ℤ_[2] ℚ_[2] γ') =
          algebraMap ℤ_[2] ℚ_[2] (H_l.derivative.eval γ') := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ H_l.derivative (RingHom.id ℤ_[2])
        (algebraMap ℤ_[2] ℚ_[2]) γ').symm
    dsimp only [H_Q2]
    rw [Polynomial.derivative_map, heval_coe]
    exact (map_ne_zero_iff (algebraMap ℤ_[2] ℚ_[2])
      (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr hderiv'
  have hHQ2_eq : H_Q2 = C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2]) := by
    dsimp only [H_Q2, H_l, G]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_map]
    rw [RingHom.ext_int ((algebraMap ℤ_[2] ℚ_[2]).comp (algebraMap ℤ ℤ_[2]))
      ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ))]
    have h2l : (2 : ℚ_[2]) ^ (2 * l) * (algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)) = 1 := by
      simp only [map_div₀, map_one, map_pow, map_ofNat]
      exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)
    have h2l_coe : (algebraMap ℤ_[2] ℚ_[2]) ((2 : ℤ_[2]) ^ (2 * l)) = (2 : ℚ_[2]) ^ (2 * l) := by
      norm_cast
    rw [h2l_coe]
    calc C ((2 : ℚ_[2]) ^ (2 * l)) * f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
          (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2
        = C ((2 : ℚ_[2]) ^ (2 * l)) * f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
            (C ((2 : ℚ_[2]) ^ (2 * l)) * C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)))) *
              (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 := by
          rw [← C_mul, h2l, map_one, one_mul]
      _ = C ((2 : ℚ_[2]) ^ (2 * l)) *
            (f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
              C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l))) *
                (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2) := by
          ring
  have hG_ne : G ≠ 0 := by
    intro h0
    have hlc_ne : G.coeff (4 * k + 2) ≠ 0 := by
      dsimp only [G]
      rw [coeff_sub, coeff_map, eq_intCast, mul_assoc, coeff_C_mul]
      have hcyc_ne : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
        intro h1; have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h1; simp at this
      have hcyc_lc : ((X ^ 2 + X + 1 : ℚ[X]) ^ (2 * k) * X ^ 2).coeff (4 * k + 2) = 1 := by
        have hquad : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have hmon : ((X ^ 2 + X + 1 : ℚ[X]) ^ (2 * k) * X ^ 2).Monic := by
          refine Monic.mul (Monic.pow ?_ (2 * k)) (monic_X_pow 2)
          rw [Monic, leadingCoeff, hquad]; compute_degree!
        have hdeg_c : ((X ^ 2 + X + 1 : ℚ[X]) ^ (2 * k) * X ^ 2).natDegree = 4 * k + 2 := by
          rw [natDegree_mul (pow_ne_zero _ hcyc_ne) (pow_ne_zero 2 X_ne_zero),
            natDegree_pow, hquad, natDegree_X_pow]
          ring
        rw [← hdeg_c]; exact hmon.leadingCoeff
      rw [hcyc_lc, mul_one]
      intro hdiff0
      have hmul2 : (f.coeff (4 * k + 2) : ℚ) * (2 : ℚ) ^ (2 * l) = 1 := by
        rw [sub_eq_zero.mp hdiff0, one_div_mul_cancel (pow_ne_zero _ two_ne_zero)]
      have hmul2_int : f.coeff (4 * k + 2) * (2 : ℤ) ^ (2 * l) = 1 := by exact_mod_cast hmul2
      have hl1 : 1 ≤ l := by omega
      have h2_dvd_1 : (2 : ℤ) ∣ 1 := ⟨f.coeff (4 * k + 2) * (2 : ℤ) ^ (2 * l - 1), by
        have h2l_eq : 2 * l = (2 * l - 1) + 1 := by omega
        conv_lhs at hmul2_int => rw [h2l_eq, pow_succ']
        linarith⟩
      omega
    rw [h0, coeff_zero] at hlc_ne; exact hlc_ne rfl
  have hG2_ne : G.map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
    rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hG_ne
  have hHQ2_ne : H_Q2 ≠ 0 := by
    rw [hHQ2_eq]; exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) hG2_ne
  let α : ℚ_[2] := algebraMap ℤ_[2] ℚ_[2] γ'
  have hmult_HQ2 : Odd (multiplicity (X - C α) H_Q2) :=
    odd_multiplicity_X_sub_C_of_derivative_ne_zero hHQ2_ne hHQ2_root hHQ2_deriv
  have hirr_lin : Irreducible (X - C α) := irreducible_X_sub_C α
  have hunit_2l : IsUnit (C ((2 : ℚ_[2]) ^ (2 * l))) :=
    isUnit_C.mpr (pow_ne_zero _ two_ne_zero).isUnit
  have hfin_HQ2 : FiniteMultiplicity (X - C α) H_Q2 :=
    (hirr_lin.prime.finiteMultiplicity_iff_ne_zero).mpr hHQ2_ne
  have hmult_G : multiplicity (X - C α) (G.map (algebraMap ℚ ℚ_[2])) =
      multiplicity (X - C α) H_Q2 := by
    rw [hHQ2_eq] at hfin_HQ2 ⊢
    rw [multiplicity_mul hirr_lin.prime hfin_HQ2,
      multiplicity_eq_zero_of_not_dvd fun hd ↦ hirr_lin.not_isUnit (isUnit_of_dvd_unit hd hunit_2l),
      zero_add]
  exact notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo hG_ne hirr_lin
    (by rw [natDegree_X_sub_C]; exact odd_one) (hmult_G ▸ hmult_HQ2)

/-- **Theorem `\ref{picky}`**: if $f \in \mathbb{Z}[x]$ is square-free of degree $d = 2(2k+1)$
($k \in \mathbb{N}$) with $f(t) > 0$ for all $t \in \mathbb{R}$, then there exists
$\ell_0 \in \mathbb{N}$ such that for all $\ell \ge \ell_0$,
$f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k} x^2$ is a sum of four squares in $\mathbb{Q}[x]$ if
and only if $f(0)$ is not of the form $2^{2a}(8b+1)$ with $a, b \in \mathbb{N}$. -/
theorem theorem_picky {f : ℤ[X]} (hsf : Squarefree (f.map (algebraMap ℤ ℚ)))
    {k : ℕ} (hdeg : f.natDegree = 2 * (2 * k + 1))
    (hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℤ ℝ)).eval t) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀,
      (f.map (algebraMap ℤ ℚ) -
          C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) * X ^ 2 ∈
        Ring.sumSqBounded ℚ[X] 4 ↔
          ¬ ∃ a b : ℕ, f.coeff 0 = (2 : ℤ) ^ (2 * a) * (8 * b + 1)) := by
  by_cases hsq : ∃ a b : ℕ, f.coeff 0 = (2 : ℤ) ^ (2 * a) * (8 * b + 1)
  · obtain ⟨l₀, hl₀⟩ := theorem_picky_neg hsf hdeg hpos hsq
    exact ⟨l₀, fun l hl ↦ ⟨fun hmem ↦ (hl₀ l hl hmem).elim, fun hnot ↦ (hnot hsq).elim⟩⟩
  · obtain ⟨l₀, hl₀⟩ := theorem_picky_pos hsf hdeg hpos hsq
    exact ⟨l₀, fun l hl ↦ ⟨fun _ ↦ hsq, fun _ ↦ hl₀ l hl⟩⟩

end TheoremPicky

/-! ### 2. Koprowski's Example `\eqref{exx}` and Sharpness Remark -/

section KoprowskiAndSharpness

/-- Przemysław Koprowski's polynomial $4x^6 + 4x^3 + 9 \in \mathbb{Q}[x]$ (`\eqref{exx}`,
line 287). -/
noncomputable def koprowskiPoly : ℚ[X] :=
  4 * X ^ 6 + 4 * X ^ 3 + 9

/-- Definitional unfolding of `koprowskiPoly`. -/
theorem koprowskiPoly_def : koprowskiPoly = 4 * X ^ 6 + 4 * X ^ 3 + 9 := rfl

/-- Equation `\eqref{exx}`: $4x^6 + 4x^3 + 9 = (1 + 2x^3)^2 + 8$. -/
theorem koprowskiPoly_eq : koprowskiPoly = (1 + 2 * X ^ 3) ^ 2 + 8 := by
  dsimp only [koprowskiPoly]; ring

/-- Koprowski's polynomial $4x^6 + 4x^3 + 9$ is not the square of any polynomial in
$\mathbb{Q}[x]$. -/
theorem not_isSquare_koprowskiPoly : ¬ IsSquare koprowskiPoly := by
  rintro ⟨P, hP⟩
  have hdiff : (P - (1 + 2 * X ^ 3)) * (P + (1 + 2 * X ^ 3)) = C 8 := by
    have h1 : P ^ 2 - (1 + 2 * X ^ 3) ^ 2 = C 8 := by
      rw [sq, ← hP, koprowskiPoly_eq, add_sub_cancel_left]; rfl
    linear_combination h1
  have hne8 : (C (8 : ℚ) : ℚ[X]) ≠ 0 := by simp
  have hAB_ne : (P - (1 + 2 * X ^ 3)) * (P + (1 + 2 * X ^ 3)) ≠ 0 := hdiff.symm ▸ hne8
  have hdeg_sum := congrArg Polynomial.natDegree hdiff
  rw [natDegree_mul (left_ne_zero_of_mul hAB_ne) (right_ne_zero_of_mul hAB_ne),
    natDegree_C] at hdeg_sum
  have hA_deg : (P - (1 + 2 * X ^ 3)).natDegree = 0 := by omega
  have hB_deg : (P + (1 + 2 * X ^ 3)).natDegree = 0 := by omega
  have hsub_deg : ((P + (1 + 2 * X ^ 3)) - (P - (1 + 2 * X ^ 3))).natDegree ≤ 0 :=
    (natDegree_sub_le _ _).trans (max_le hB_deg.le hA_deg.le)
  have hlin : (P + (1 + 2 * X ^ 3)) - (P - (1 + 2 * X ^ 3)) = 4 * X ^ 3 + 2 := by ring
  rw [hlin] at hsub_deg
  have hcoeff3 : (4 * X ^ 3 + 2 : ℚ[X]).coeff 3 ≠ 0 := by norm_num
  exact hcoeff3 (coeff_eq_zero_of_natDegree_lt (by omega))

/-- For every rational number $\alpha \in \mathbb{Q}$, $4\alpha^6 + 4\alpha^3 + 9$ is a square
in $\mathbb{Q}_2$. -/
theorem isSquare_koprowskiPoly_eval_padicTwo (α : ℚ) :
    IsSquare ((koprowskiPoly.eval α : ℚ) : ℚ_[2]) := by
  have heval : ((koprowskiPoly.eval α : ℚ) : ℚ_[2]) =
      (1 + 2 * (α : ℚ_[2]) ^ 3) ^ 2 + 8 := by
    rw [koprowskiPoly_eq]
    simp only [eval_add, eval_pow, eval_one, eval_mul, eval_ofNat, eval_X]
    push_cast; rfl
  rw [heval]
  rcases eq_or_ne (α : ℚ_[2]) 0 with h0 | hne
  · rw [h0]; exact ⟨3, by norm_num⟩
  · obtain ⟨w, hw⟩ := Padic.exists_eq_zpow_valuation_mul hne
    rcases le_or_gt 0 (α : ℚ_[2]).valuation with hval_nonneg | hval_neg
    · let n : ℕ := (α : ℚ_[2]).valuation.toNat
      have hval_eq : (α : ℚ_[2]).valuation = (n : ℤ) := (Int.toNat_of_nonneg hval_nonneg).symm
      let y : ℤ_[2] := (2 : ℤ_[2]) ^ n * (w : ℤ_[2])
      have hy_coe : (y : ℚ_[2]) = (α : ℚ_[2]) := by
        rw [hw, hval_eq, zpow_natCast]; dsimp only [y]; push_cast; rfl
      rw [← hy_coe]
      let z : ℤ_[2] := 1 + 2 * y ^ 3
      have hz_unit : IsUnit z := PadicInt.isUnit_one_add_of_dvd ⟨y ^ 3, rfl⟩
      have h8_u : (8 : ℤ_[2]) ∣ (z ^ 2 + 8) - 1 := by
        obtain ⟨q, hq⟩ := PadicInt.eight_dvd_sq_sub_one_of_isUnit hz_unit
        exact ⟨q + 1, by linear_combination hq⟩
      exact_mod_cast padicTwo_isSquare_of_eight_dvd_sub h8_u
    · let m : ℕ := (-(α : ℚ_[2]).valuation).toNat
      have hm_pos : 1 ≤ m := by dsimp only [m]; omega
      have hval_eq : (α : ℚ_[2]).valuation = -(m : ℤ) := by dsimp only [m]; omega
      let z : ℤ_[2] := (2 : ℤ_[2]) ^ (3 * m - 1) + (w : ℤ_[2]) ^ 3
      have hz_unit : IsUnit z := by
        have hu := PadicInt.isUnit_one_add_of_dvd
          (dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ_[2]) (by omega : 3 * m - 1 ≠ 0))
            ((w⁻¹ : ℤ_[2]ˣ) ^ 3 : ℤ_[2]))
        have hmul := hu.mul ((w.isUnit).pow 3)
        have heq : (1 + (2 : ℤ_[2]) ^ (3 * m - 1) * ((w⁻¹ : ℤ_[2]ˣ) ^ 3 : ℤ_[2])) *
            (w : ℤ_[2]) ^ 3 = z := by
          dsimp only [z]; rw [add_mul, one_mul, mul_assoc]
          have hinv : ((w⁻¹ : ℤ_[2]ˣ) ^ 3 : ℤ_[2]) * (w : ℤ_[2]) ^ 3 = 1 := by norm_cast; simp
          rw [hinv, mul_one, add_comm]
        rwa [heq] at hmul
      let v : ℤ_[2] := z ^ 2 + (2 : ℤ_[2]) ^ (6 * m + 1)
      have h8_v : (8 : ℤ_[2]) ∣ v - 1 := by
        obtain ⟨q, hq⟩ := PadicInt.eight_dvd_sq_sub_one_of_isUnit hz_unit
        have h8_pow : (8 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (6 * m + 1) := by
          simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using
            (pow_dvd_pow (2 : ℤ_[2]) (by omega : 3 ≤ 6 * m + 1))
        obtain ⟨r, hr⟩ := h8_pow
        refine ⟨q + r, ?_⟩
        dsimp only [v]; linear_combination hq + hr
      have hv_sq : IsSquare (v : ℚ_[2]) := padicTwo_isSquare_of_eight_dvd_sub h8_v
      have h3m_eq : 3 * m = (3 * m - 1) + 1 := by omega
      have h6m_eq : 6 * m + 3 = 2 + (6 * m + 1) := by omega
      have hid : (1 + 2 * (α : ℚ_[2]) ^ 3) ^ 2 + 8 =
          ((2 : ℚ_[2]) / (2 : ℚ_[2]) ^ (3 * m)) ^ 2 * (v : ℚ_[2]) := by
        have hw' : (α : ℚ_[2]) = (w : ℚ_[2]) / (2 : ℚ_[2]) ^ m := by
          have hw_norm : (α : ℚ_[2]) = (2 : ℚ_[2]) ^ (-(m : ℤ)) * (w : ℚ_[2]) := by
            rw [hw, hval_eq]; norm_cast
          rw [hw_norm, zpow_neg, zpow_natCast, inv_mul_eq_div]
        have hv_coe : (v : ℚ_[2]) =
            ((2 : ℚ_[2]) ^ (3 * m - 1) + (w : ℚ_[2]) ^ 3) ^ 2 + (2 : ℚ_[2]) ^ (6 * m + 1) := by
          dsimp only [v, z]; push_cast; rfl
        have h1 : (2 : ℚ_[2]) ^ (3 * m) = 2 * (2 : ℚ_[2]) ^ (3 * m - 1) := by
          conv_lhs => rw [h3m_eq, pow_succ']
        have h2 : (2 : ℚ_[2]) ^ (6 * m) * 8 = (2 : ℚ_[2]) ^ 2 * (2 : ℚ_[2]) ^ (6 * m + 1) := by
          rw [mul_comm, ← pow_add, ← h6m_eq, pow_add]; norm_num; ring
        have h2m3_ne : (2 : ℚ_[2]) ^ (3 * m) ≠ 0 := pow_ne_zero (3 * m) two_ne_zero
        have h2m6_ne : (2 : ℚ_[2]) ^ (6 * m) ≠ 0 := pow_ne_zero (6 * m) two_ne_zero
        have hsq6' : ((2 : ℚ_[2]) ^ (3 * m)) ^ 2 = (2 : ℚ_[2]) ^ (6 * m) := by
          rw [← pow_mul, show 3 * m * 2 = 6 * m by ring]
        rw [hw', hv_coe, div_pow, ← pow_mul, mul_comm m 3]
        field_simp [h2m3_ne, h2m6_ne]
        rw [hsq6', h1, h2]; ring
      rw [hid]
      exact IsSquare.mul ⟨(2 : ℚ_[2]) / (2 : ℚ_[2]) ^ (3 * m), sq _⟩ hv_sq

/-- **Sharpness Remark (line 618)**: the condition on `f(0)` in `Theorem \ref{picky}` is
necessary; for $f(x) = x^2 + 1$ and every $\ell > 1$, $x^2 + 1 - 2^{-2\ell} x^2$ is not a sum
of four squares in $\mathbb{Q}[x]$. -/
theorem sharpness_remark_X_sq_add_one {l : ℕ} (hl : 1 < l) :
    ((X ^ 2 + 1 : ℚ[X]) - C (1 / (2 : ℚ) ^ (2 * l)) * X ^ 2) ∉ Ring.sumSqBounded ℚ[X] 4 := by
  let G : ℚ[X] := (X ^ 2 + 1 : ℚ[X]) - C (1 / (2 : ℚ) ^ (2 * l)) * X ^ 2
  have hG_ne : G ≠ 0 := by
    intro h0; have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0; simp [G] at hc
  let u : ℤ_[2] := 1 - (2 : ℤ_[2]) ^ (2 * l)
  have h8_u : (8 : ℤ_[2]) ∣ u - 1 := by
    have h8_pow : (8 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (2 * l) := by
      simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using
        (pow_dvd_pow (2 : ℤ_[2]) (by omega : 3 ≤ 2 * l))
    obtain ⟨r, hr⟩ := h8_pow
    refine ⟨-r, ?_⟩
    dsimp only [u]; linear_combination -hr
  obtain ⟨α, hα⟩ := padicTwo_isSquare_of_eight_dvd_sub h8_u
  have hα_sq : α ^ 2 = 1 - (2 : ℚ_[2]) ^ (2 * l) := by
    have h1 : ((u : ℤ_[2]) : ℚ_[2]) = α ^ 2 := by rw [sq]; exact hα
    have h2 : ((u : ℤ_[2]) : ℚ_[2]) = 1 - (2 : ℚ_[2]) ^ (2 * l) := by
      dsimp only [u]; simp only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_pow]; norm_cast
    exact h1.symm.trans h2
  have hα_ne : α ≠ 0 := by
    intro hα0; rw [hα0, zero_pow (by decide : 2 ≠ 0)] at hα_sq
    have h2l_eq1 : (2 : ℚ_[2]) ^ (2 * l) = 1 := by linear_combination hα_sq
    have hnorm := congrArg Norm.norm h2l_eq1
    rw [norm_pow, norm_one] at hnorm
    have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by exact_mod_cast Padic.norm_p (p := 2)
    rw [hnorm2] at hnorm
    have hlt : ((2 : ℝ)⁻¹) ^ (2 * l) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  let r₀ : ℚ_[2] := (2 : ℚ_[2]) ^ l / α
  let q : ℚ_[2][X] := X - C r₀
  have hq_irr : Irreducible q := irreducible_X_sub_C r₀
  have hq_odd : Odd q.natDegree := by rw [natDegree_X_sub_C]; exact odd_one
  have hG_map : C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2]) =
      C (-α ^ 2) * (q * (X + C r₀)) := by
    have hLHS : C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2]) =
        C ((2 : ℚ_[2]) ^ (2 * l) - 1) * X ^ 2 + C ((2 : ℚ_[2]) ^ (2 * l)) := by
      dsimp only [G]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C]
      have h2l : (2 : ℚ_[2]) ^ (2 * l) * (algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)) = 1 := by
        simp only [map_div₀, map_one, map_pow, map_ofNat]
        exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)
      rw [mul_sub, mul_add, ← mul_assoc, ← map_mul, h2l, map_one, one_mul, mul_one, C_sub, map_one]
      ring
    have hRHS : C (-α ^ 2) * (q * (X + C r₀)) =
        C (-α ^ 2) * X ^ 2 + C (α ^ 2 * r₀ ^ 2) := by
      dsimp only [q]
      have hdiff : (X - C r₀) * (X + C r₀) = X ^ 2 - C (r₀ ^ 2) := by rw [sq, map_pow]; ring
      rw [hdiff, mul_sub, ← map_mul]
      ext n; simp [sub_eq_add_neg]
    rw [hLHS, hRHS]
    have hc2 : -α ^ 2 = (2 : ℚ_[2]) ^ (2 * l) - 1 := by linear_combination -hα_sq
    have hc0 : α ^ 2 * r₀ ^ 2 = (2 : ℚ_[2]) ^ (2 * l) := by
      dsimp only [r₀]; rw [div_pow, ← pow_mul, mul_comm l 2]; field_simp [hα_ne]
    rw [hc2, hc0]
  have hG2_ne : G.map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
    rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]; exact hG_ne
  have hq_mult : Odd (multiplicity q (G.map (algebraMap ℚ ℚ_[2]))) := by
    have hprod_ne : C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) hG2_ne
    have hfin : FiniteMultiplicity q (C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2])) :=
      (hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hprod_ne
    have hunit_2l : IsUnit (C ((2 : ℚ_[2]) ^ (2 * l))) :=
      isUnit_C.mpr (pow_ne_zero _ two_ne_zero).isUnit
    have hunit_a : IsUnit (C (-α ^ 2)) :=
      isUnit_C.mpr (neg_ne_zero.mpr (pow_ne_zero 2 hα_ne)).isUnit
    have hcop : IsCoprime q (X + C r₀) := by
      have hr₀_ne : r₀ ≠ 0 := div_ne_zero (pow_ne_zero l two_ne_zero) hα_ne
      have h2r_ne : (2 : ℚ_[2]) * r₀ ≠ 0 := mul_ne_zero two_ne_zero hr₀_ne
      refine ⟨-C ((2 * r₀)⁻¹), C ((2 * r₀)⁻¹), ?_⟩
      dsimp only [q]
      have hlin : (X + C r₀) - (X - C r₀) = C (2 * r₀) := by rw [map_mul, map_ofNat]; ring
      calc -C ((2 * r₀)⁻¹) * (X - C r₀) + C ((2 * r₀)⁻¹) * (X + C r₀)
          = C ((2 * r₀)⁻¹) * ((X + C r₀) - (X - C r₀)) := by ring
        _ = C ((2 * r₀)⁻¹) * C (2 * r₀) := by rw [hlin]
        _ = C ((2 * r₀)⁻¹ * (2 * r₀)) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ h2r_ne, map_one]
    have hndvd : ¬ q ∣ (X + C r₀) := fun hdvd ↦
      hq_irr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdvd)
    have hfin_rhs : FiniteMultiplicity q (C (-α ^ 2) * (q * (X + C r₀))) := hG_map ▸ hfin
    have hmult_lhs : multiplicity q (C ((2 : ℚ_[2]) ^ (2 * l)) * G.map (algebraMap ℚ ℚ_[2])) =
        multiplicity q (G.map (algebraMap ℚ ℚ_[2])) := by
      rw [multiplicity_mul hq_irr.prime hfin,
        multiplicity_eq_zero_of_not_dvd fun hd ↦ hq_irr.not_isUnit (isUnit_of_dvd_unit hd hunit_2l),
        zero_add]
    have hmult_rhs : multiplicity q (C (-α ^ 2) * (q * (X + C r₀))) = 1 := by
      rw [multiplicity_mul hq_irr.prime hfin_rhs,
        multiplicity_eq_zero_of_not_dvd fun hd ↦ hq_irr.not_isUnit (isUnit_of_dvd_unit hd hunit_a),
        zero_add,
        multiplicity_mul hq_irr.prime ((hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr
          (right_ne_zero_of_mul (hG_map ▸ hprod_ne))),
        multiplicity_self ((hq_irr.prime.finiteMultiplicity_iff_ne_zero).mpr hq_irr.ne_zero),
        multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
    rw [← hmult_lhs, hG_map, hmult_rhs]
    exact odd_one
  exact notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo hG_ne hq_irr hq_odd hq_mult

end KoprowskiAndSharpness

end Papers.arxiv_2511_11783
