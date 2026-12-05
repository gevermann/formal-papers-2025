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

public import PaperLib.NumberTheory.NewtonPolygon.ResidualPolynomial
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.SerreSigns

/-!
# $p$-adic Polynomial Criteria, Newton's Method, Hensel's Lemma, and Squares in $\mathbb{Q}_2$

This module formalizes the local $p$-adic foundations from Section 2 (`\label{back}`) of
*On the effective Pourchet's Theorem* (`arXiv:2511.11783`):

1. **Squares in $\mathbb{Q}_2$** (`padicTwo_isSquare_unit_iff`, `padicTwo_isSquare_int_iff`): a unit
   $u \in \mathbb{Z}_2^\times$ is a square in $\mathbb{Q}_2$ iff $u \equiv 1 \pmod{8\mathbb{Z}_2}$,
   and a positive integer $n$ is a square iff $n = 2^{2a}(8b+1)$ for $a,b \in \mathbb{N}$.
2. **Gauss's Lemma over $\mathbb{Z}_p$** (`gauss_lemma_padicInt`, `monic_factors_mem_padicInt`,
   `isInt_of_monic_root`): integral factorization and integrality of roots of monic polynomials.
3. **$p$-adic Newton's Method** (`padic_newton_root`, `padic_newton_simple_root`): lifting an
   approximate root $\gamma \in \mathbb{Z}_p$ with $p^{2\delta+1} \mid g(\gamma)$ and
   $p^\delta \parallel g'(\gamma)$ to an exact simple root $\overline{\gamma} \equiv \gamma
   \pmod{p^{\delta+1}\mathbb{Z}_p}$.
4. **Hensel's Factorization Lemma** (`padic_hensel_factorization`): lifting a coprime modulo-$p$
   factorization $[f] = [g_1][h_1]$ in $\mathbb{F}_p[x]$ with $g_1$ monic to $f = g h$ in
   $\mathbb{Z}_p[x]$ with $g$ monic.
5. **Pure Newton Diagrams and Generalized Eisenstein Criterion** (`IsPureNewton`,
   `generalized_eisenstein_irreducible`, `even_natDegree_dvd_of_pure_even_den`).
6. **Cyclotomic $x^2 + x + 1$ over $\mathbb{F}_2$ and $\mathbb{Z}_2$**
   (`irreducible_X_sq_add_X_add_one_zmod_two`, `even_natDegree_of_dvd_hensel_cyclotomic`).

## Source correspondence

- `Proposition \ref{sqr}`: `padicTwo_isSquare_unit_iff`, `padicTwo_isSquare_of_eight_dvd_sub`,
  `padicTwo_isSquare_int_iff`.
- `Proposition \ref{fact}`: `gauss_lemma_padicInt`, `monic_factors_mem_padicInt`.
- `Corollary \ref{cori}`: `isInt_of_monic_root`.
- `Theorem \ref{newton}`: `padic_newton_root`, `padic_newton_simple_root`.
- `Theorem \ref{hensel}`: `padic_hensel_factorization`.
- `Proposition \ref{GEC}`: `IsPureNewton`, `generalized_eisenstein_irreducible`.
-/

public section

namespace Papers.arxiv_2511_11783

open IsDiscreteValuationRing Polynomial TauCeti

/-! ### 1. Squares in $\mathbb{Q}_2$ (`Proposition \ref{sqr}`) -/

section PadicTwoSquares

/-- A unit `u : ℤ_[2]ˣ` is a square in `ℚ_[2]` if and only if `u ≡ 1 (mod 8ℤ_[2])`. -/
theorem padicTwo_isSquare_unit_iff (u : ℤ_[2]ˣ) :
    IsSquare ((u : ℤ_[2]) : ℚ_[2]) ↔ (8 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := by
  rw [TauCeti.isSquare_coe_iff_mem_unitsPrincipal_three, TauCeti.mem_unitsPrincipal_iff_toZModPow,
    PadicInt.eight_dvd_sub_iff_toZModPow_three_eq, map_one, eq_comm]

/-- Any `u : ℤ_[2]` with `8 ∣ u - 1` is a unit whose image in `ℚ_[2]` is a square. -/
theorem padicTwo_isSquare_of_eight_dvd_sub {u : ℤ_[2]} (hu : (8 : ℤ_[2]) ∣ u - 1) :
    IsSquare (u : ℚ_[2]) := by
  have h2 : (2 : ℤ_[2]) ∣ u - 1 := dvd_trans ⟨4, by norm_num⟩ hu
  have hunit : IsUnit u := by
    have h1 := PadicInt.isUnit_one_add_of_dvd h2
    rwa [add_sub_cancel] at h1
  obtain ⟨v, rfl⟩ := hunit
  exact (padicTwo_isSquare_unit_iff v).mpr hu

/-- A positive integer `n` is a square in `ℚ_[2]` if and only if `n = 2 ^ (2 * a) * (8 * b + 1)`
for some `a, b : ℕ`. -/
theorem padicTwo_isSquare_int_iff {n : ℤ} (hn : 0 < n) :
    IsSquare (n : ℚ_[2]) ↔ ∃ a b : ℕ, n = (2 : ℤ) ^ (2 * a) * (8 * b + 1) := by
  have hn0 : n ≠ 0 := hn.ne'
  set k := padicValInt 2 n
  have hk_dvd : (2 : ℤ) ^ k ∣ n := padicValInt_dvd n
  obtain ⟨m, hm⟩ := hk_dvd
  have hm_odd : ¬ (2 : ℤ) ∣ m := by
    intro h2m
    have hpow : (2 : ℤ) ^ (k + 1) ∣ n := by
      obtain ⟨r, rfl⟩ := h2m
      exact ⟨r, by rw [hm, pow_succ]; ring⟩
    have hle : k + 1 ≤ padicValInt 2 n := by
      have hm_nat : (2 : ℕ) ^ (k + 1) ∣ n.natAbs := by
        rw [← Int.natCast_dvd]
        exact_mod_cast hpow
      have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
      simpa [k, padicValInt] using
        (multiplicity_dvd_iff_le hna).mp hm_nat
    omega
  have hm_pos : 0 < m := by
    by_contra hle
    push Not at hle
    have hpow_pos : (0 : ℤ) < 2 ^ k := by positivity
    nlinarith
  have hm_unit : IsUnit (m : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr hm_odd
  refine ⟨fun hsq ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · have hval_even : Even (n : ℚ_[2]).valuation := by
      obtain ⟨y, hy⟩ := hsq
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp only [mul_zero, Int.cast_eq_zero] at hy
        exact hn0 hy
      rw [hy, Padic.valuation_mul hy0 hy0, ← two_mul]
      exact even_two_mul _
    have hn_val : (n : ℚ_[2]).valuation = (k : ℤ) := by
      have hm_cast : (n : ℚ_[2]) = ((2 : ℚ_[2]) ^ (k : ℤ)) * (m : ℚ_[2]) := by
        rw [zpow_natCast]
        exact_mod_cast hm
      rw [hm_cast]
      have hval := Padic.valuation_p_zpow_mul (p := 2) (k : ℤ) (Int.cast_ne_zero.mpr hm_pos.ne')
      rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hm_odd,
        Nat.cast_zero, add_zero] at hval
      exact hval
    rw [hn_val] at hval_even
    have hk_even : Even k := by
      obtain ⟨a, ha⟩ := hval_even
      exact ⟨a.toNat, by omega⟩
    obtain ⟨a, ha⟩ := hk_even
    have hk_eq : k = 2 * a := by omega
    have hm_sq : IsSquare ((hm_unit.unit : ℤ_[2]) : ℚ_[2]) := by
      obtain ⟨y, hy⟩ := hsq
      refine ⟨y / (2 : ℚ_[2]) ^ a, ?_⟩
      rw [div_mul_div_comm, ← pow_add, ← two_mul, ← hk_eq, eq_div_iff (pow_ne_zero k two_ne_zero)]
      have hm_cast : (n : ℚ_[2]) = (2 : ℚ_[2]) ^ k * (m : ℚ_[2]) := by exact_mod_cast hm
      have hunit_coe : ((hm_unit.unit : ℤ_[2]) : ℚ_[2]) = (m : ℚ_[2]) := by
        rw [IsUnit.unit_spec]
        rfl
      rw [hunit_coe, mul_comm, ← hm_cast, hy]
    have h8 : (8 : ℤ_[2]) ∣ (m : ℤ_[2]) - 1 := by
      have h1 := (padicTwo_isSquare_unit_iff hm_unit.unit).mp hm_sq
      simpa [IsUnit.unit_spec] using h1
    have h8_int : (8 : ℤ) ∣ m - 1 := by
      have h8' : (2 : ℤ_[2]) ^ 3 ∣ ((m - 1 : ℤ) : ℤ_[2]) := by
        simpa [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num] using h8
      have h8'' := (PadicInt.pow_p_dvd_int_iff (p := 2) 3 (m - 1)).mp h8'
      norm_num at h8''
      exact h8''
    obtain ⟨b_int, hb_int⟩ := h8_int
    have hb_nonneg : 0 ≤ b_int := by omega
    refine ⟨a, b_int.toNat, ?_⟩
    have hb_eq : (b_int.toNat : ℤ) = b_int := Int.toNat_of_nonneg hb_nonneg
    rw [hm, hk_eq, hb_eq]
    rw [show m = 8 * b_int + 1 by omega]
  · rw [hab]
    push_cast
    refine IsSquare.mul ⟨(2 : ℚ_[2]) ^ a, by rw [← pow_add, two_mul]⟩ ?_
    have h8 : (8 : ℤ_[2]) ∣ (((8 * b + 1 : ℤ) : ℤ_[2]) - 1) := by
      refine ⟨(b : ℤ_[2]), ?_⟩
      push_cast
      ring
    exact_mod_cast padicTwo_isSquare_of_eight_dvd_sub h8

end PadicTwoSquares

/-! ### 2. Gauss's Lemma and Integrality over $\mathbb{Z}_p$ (`Proposition \ref{fact}`) -/

section GaussLemmaPadic

variable (p : ℕ) [Fact p.Prime]

/-- **Gauss's Lemma for $\mathbb{Z}_p[x]$** (`Proposition \ref{fact}`): if $f \in \mathbb{Z}_p[x]$
factors nontrivially in $\mathbb{Q}_p[x]$, then it factors nontrivially in $\mathbb{Z}_p[x]$. -/
theorem gauss_lemma_padicInt {f : ℤ_[p][X]} {g h : ℚ_[p][X]}
    (hgh : f.map (algebraMap ℤ_[p] ℚ_[p]) = g * h)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
    ∃ g₀ h₀ : ℤ_[p][X], 0 < g₀.natDegree ∧ 0 < h₀.natDegree ∧ f = g₀ * h₀ := by
  have hg_ne : g ≠ 0 := ne_zero_of_natDegree_gt hg
  have hh_ne : h ≠ 0 := ne_zero_of_natDegree_gt hh
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hmul : g * h = 0 := by rw [← hgh, hf0, Polynomial.map_zero]
    exact (mul_ne_zero hg_ne hh_ne) hmul
  let g_int := IsLocalization.integerNormalization (nonZeroDivisors ℤ_[p]) g
  have hg_int_ne : g_int ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ_[p]) (K := ℚ_[p])).not.mpr hg_ne
  -- Factor out a generator `d ≠ 0` of the principal ideal generated by coefficients of `g_int`.
  have hg_int_supp : (g_int.support).Nonempty := support_nonempty.mpr hg_int_ne
  obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image g_int.support (fun i ↦ ‖g_int.coeff i‖)
    hg_int_supp
  set d : ℤ_[p] := g_int.coeff i₀
  have hd_ne : d ≠ 0 := mem_support_iff.mp hi₀
  have hd_dvd : ∀ i, d ∣ g_int.coeff i := fun i ↦ by
    apply PadicInt.dvd_of_norm_le
    by_cases hi : i ∈ g_int.support
    · exact hi₀_max i hi
    · rw [notMem_support_iff.mp hi, norm_zero]
      exact norm_nonneg _
  choose g₀_coeff hg₀_coeff using hd_dvd
  let g₀ : ℤ_[p][X] := ∑ i ∈ Finset.range (g_int.natDegree + 1), monomial i (g₀_coeff i)
  have hg₀_coeff_eq (i : ℕ) :
      g₀.coeff i = if i ≤ g_int.natDegree then g₀_coeff i else 0 := by
    simp only [g₀, finsetSum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
        fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
    · exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; simp [coeff_monomial, show k ≠ i by omega]
  have hsplit : g_int = C d * g₀ := by
    ext i : 2
    rw [coeff_C_mul, hg₀_coeff_eq i]
    split_ifs with hi
    · exact hg₀_coeff i
    · have h0 : g_int.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := hg₀_coeff i
      rw [h0] at h1
      have hzero : g₀_coeff i = 0 := (mul_eq_zero.mp h1.symm).resolve_left hd_ne
      rw [mul_zero, h0]
  have hg₀_i₀ : g₀.coeff i₀ = 1 := by
    have hi₀_le : i₀ ≤ g_int.natDegree := le_natDegree_of_ne_zero hd_ne
    have h1 := hg₀_coeff i₀
    rw [← mul_one d] at h1
    have h2 : g₀_coeff i₀ = 1 := mul_left_cancel₀ hd_ne (by simpa [d] using h1.symm)
    rw [hg₀_coeff_eq i₀, ite_eq_left_iff.mpr fun h ↦ (h hi₀_le).elim, h2]
  have hg₀_prim : g₀.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have h1 : r * q.coeff i₀ = 1 := by
      have hq' := congrArg (fun p : ℤ_[p][X] ↦ p.coeff i₀) hq
      rw [coeff_C_mul, hg₀_i₀] at hq'
      exact hq'.symm
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff i₀, h1⟩
  obtain ⟨c, hc0, hc_spec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ_[p]) g
  have hc_ne : (algebraMap ℤ_[p] ℚ_[p] c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr (nonZeroDivisors.ne_zero hc0)
  have hg₀_dvd_map : g₀.map (algebraMap ℤ_[p] ℚ_[p]) ∣ f.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have hg_eq : g = C ((algebraMap ℤ_[p] ℚ_[p] c)⁻¹ * algebraMap ℤ_[p] ℚ_[p] d) *
        g₀.map (algebraMap ℤ_[p] ℚ_[p]) := by
      have h1 : C (algebraMap ℤ_[p] ℚ_[p] c) * g = g_int.map (algebraMap ℤ_[p] ℚ_[p]) := by
        simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hc_spec.symm
      rw [hsplit, Polynomial.map_mul, map_C] at h1
      calc g = C (algebraMap ℤ_[p] ℚ_[p] c)⁻¹ * (C (algebraMap ℤ_[p] ℚ_[p] c) * g) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        _ = C (algebraMap ℤ_[p] ℚ_[p] c)⁻¹ *
              (C (algebraMap ℤ_[p] ℚ_[p] d) * g₀.map (algebraMap ℤ_[p] ℚ_[p])) := by
            rw [h1]
        _ = _ := by rw [← mul_assoc, map_mul]
    refine ⟨h * C ((algebraMap ℤ_[p] ℚ_[p] c)⁻¹ * algebraMap ℤ_[p] ℚ_[p] d), ?_⟩
    rw [hgh, hg_eq]
    ring
  obtain ⟨h₀, hh₀⟩ := hg₀_prim.dvd_of_fraction_map_dvd_fraction_map hg₀_dvd_map
  have hg₀_deg : g₀.natDegree = g.natDegree := by
    have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
    have hdeg1 : g_int.natDegree = g.natDegree := by
      have hc1 : C (algebraMap ℤ_[p] ℚ_[p] c) * g = g_int.map (algebraMap ℤ_[p] ℚ_[p]) := by
        simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hc_spec.symm
      have hdeg_map := congrArg Polynomial.natDegree hc1
      rw [natDegree_C_mul hc_ne, natDegree_map_eq_of_injective hinj] at hdeg_map
      exact hdeg_map.symm
    have hdeg2 : g_int.natDegree = g₀.natDegree := by
      conv_lhs => rw [hsplit]
      exact natDegree_C_mul hd_ne
    exact hdeg2.symm.trans hdeg1
  have hh₀_ne : h₀ ≠ 0 := by
    rintro rfl
    exact hf_ne (by simp [hh₀])
  have hf_deg : f.natDegree = g.natDegree + h.natDegree := by
    have h1 := congrArg Polynomial.natDegree hgh
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]),
      natDegree_mul hg_ne hh_ne] at h1
    exact h1
  have hh₀_deg : h₀.natDegree = h.natDegree := by
    have h1 := congrArg Polynomial.natDegree hh₀
    rw [natDegree_mul hg₀_prim.ne_zero hh₀_ne, hg₀_deg] at h1
    omega
  exact ⟨g₀, h₀, hg₀_deg ▸ hg, hh₀_deg ▸ hh, hh₀⟩

/-- **Monic Gauss's Lemma** (`Proposition \ref{fact}`): if $f \in \mathbb{Z}_p[x]$ and
$g, h \in \mathbb{Q}_p[x]$ are monic with $f = gh$ in $\mathbb{Q}_p[x]$, then
$g, h \in \mathbb{Z}_p[x]$. -/
theorem monic_factors_mem_padicInt {f : ℤ_[p][X]} (hf : f.Monic) {g h : ℚ_[p][X]}
    (hg : g.Monic) (hh : h.Monic) (hgh : f.map (algebraMap ℤ_[p] ℚ_[p]) = g * h) :
    ∃ g₀ h₀ : ℤ_[p][X], g₀.Monic ∧ h₀.Monic ∧
      g₀.map (algebraMap ℤ_[p] ℚ_[p]) = g ∧ h₀.map (algebraMap ℤ_[p] ℚ_[p]) = h := by
  obtain ⟨g₀, hg₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[p] hf ⟨h, hgh⟩
  obtain ⟨h₀, hh₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[p] hf ⟨g, hgh.trans (mul_comm g h)⟩
  rw [hg.leadingCoeff, map_one, mul_one] at hg₀
  rw [hh.leadingCoeff, map_one, mul_one] at hh₀
  have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hg₀_monic : g₀.Monic := by
    rw [Monic, ← hinj.eq_iff, ← leadingCoeff_map_of_injective hinj, hg₀, hg.leadingCoeff, map_one]
  have hh₀_monic : h₀.Monic := by
    rw [Monic, ← hinj.eq_iff, ← leadingCoeff_map_of_injective hinj, hh₀, hh.leadingCoeff, map_one]
  exact ⟨g₀, h₀, hg₀_monic, hh₀_monic, hg₀, hh₀⟩

/-- **Integrality of roots of monic polynomials** (`Corollary \ref{cori}`): every root in
$\mathbb{Q}_p$ of a monic polynomial in $\mathbb{Z}_p[x]$ lies in $\mathbb{Z}_p$. -/
theorem isInt_of_monic_root {f : ℤ_[p][X]} (hf : f.Monic) {x₀ : ℚ_[p]}
    (hx₀ : (f.map (algebraMap ℤ_[p] ℚ_[p])).eval x₀ = 0) :
    ∃ y : ℤ_[p], (y : ℚ_[p]) = x₀ := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx₀
  obtain ⟨g₀, _, _, _, hg₀, _⟩ :=
    monic_factors_mem_padicInt p hf (monic_X_sub_C x₀)
      ((monic_X_sub_C x₀).of_mul_monic_left (hq ▸ hf.map (algebraMap ℤ_[p] ℚ_[p]))) hq
  refine ⟨-g₀.coeff 0, ?_⟩
  have hc := congrArg (fun r : ℚ_[p][X] ↦ r.coeff 0) hg₀
  simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc
  change -((algebraMap ℤ_[p] ℚ_[p]) (g₀.coeff 0)) = x₀
  rw [hc, neg_neg]

end GaussLemmaPadic

/-! ### 3. $p$-adic Newton's Method (`Theorem \ref{newton}`) -/

section PadicNewton

variable (p : ℕ) [Fact p.Prime]

/-- **$p$-adic Newton's Method** (`Theorem \ref{newton}`): if $g \in \mathbb{Z}_p[x]$,
$\gamma \in \mathbb{Z}_p$, and $\delta \in \mathbb{N}$ satisfy $p^{2\delta + 1} \mid g(\gamma)$,
$p^\delta \mid g'(\gamma)$, and $p^{\delta + 1} \nmid g'(\gamma)$, then there exists a simple root
$\overline{\gamma} \in \mathbb{Z}_p$ of $g$ with $\overline{\gamma} \equiv \gamma
\pmod{p^{\delta + 1}\mathbb{Z}_p}$. -/
theorem padic_newton_simple_root (g : ℤ_[p][X]) (γ : ℤ_[p]) (δ : ℕ)
    (hg : (p : ℤ_[p]) ^ (2 * δ + 1) ∣ g.eval γ)
    (hd1 : (p : ℤ_[p]) ^ δ ∣ g.derivative.eval γ)
    (hd2 : ¬ (p : ℤ_[p]) ^ (δ + 1) ∣ g.derivative.eval γ) :
    ∃ γ' : ℤ_[p], g.eval γ' = 0 ∧ (p : ℤ_[p]) ^ (δ + 1) ∣ (γ' - γ) ∧
      g.derivative.eval γ' ≠ 0 ∧ ¬ (p : ℤ_[p]) ^ (δ + 1) ∣ g.derivative.eval γ' := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm_p : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [PadicInt.norm_def]
    exact_mod_cast Padic.norm_p
  have hnorm_g : ‖g.eval γ‖ ≤ (p : ℝ) ^ (-(2 * δ + 1 : ℤ)) := by
    obtain ⟨q, hq⟩ := hg
    rw [hq, norm_mul, norm_pow, hnorm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
  have hnorm_d_le : ‖g.derivative.eval γ‖ ≤ (p : ℝ) ^ (-(δ : ℤ)) := by
    obtain ⟨q, hq⟩ := hd1
    rw [hq, norm_mul, norm_pow, hnorm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
  have hnorm_d_eq : ‖g.derivative.eval γ‖ = (p : ℝ) ^ (-(δ : ℤ)) := by
    have hd_ne : g.derivative.eval γ ≠ 0 := fun h0 ↦ hd2 (h0 ▸ dvd_zero _)
    have hval := PadicInt.norm_eq_zpow_neg_valuation hd_ne
    have hv_le : (g.derivative.eval γ).valuation ≤ δ := by
      by_contra hgt
      push Not at hgt
      have hle_pow : ‖g.derivative.eval γ‖ ≤ (p : ℝ) ^ (-(δ + 1 : ℤ)) := by
        rw [hval]
        exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
      have hdvd : (p : ℤ_[p]) ^ (δ + 1) ∣ g.derivative.eval γ := by
        apply PadicInt.dvd_of_norm_le
        rw [norm_pow, hnorm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
        simpa [Nat.cast_add] using hle_pow
      exact hd2 hdvd
    have hv_ge : δ ≤ (g.derivative.eval γ).valuation := by
      rw [hval] at hnorm_d_le
      have := (zpow_le_zpow_iff_right₀ hp_gt1).mp hnorm_d_le
      omega
    have hv_eq : (g.derivative.eval γ).valuation = δ := le_antisymm hv_le hv_ge
    rw [hval, hv_eq]
  have hhensel_hyp : ‖g.aeval γ‖ < ‖g.derivative.aeval γ‖ ^ 2 := by
    change ‖g.eval γ‖ < ‖g.derivative.eval γ‖ ^ 2
    rw [hnorm_d_eq, ← zpow_natCast, ← zpow_mul]
    calc ‖g.eval γ‖ ≤ (p : ℝ) ^ (-(2 * δ + 1 : ℤ)) := hnorm_g
      _ < (p : ℝ) ^ (-(δ : ℤ) * (2 : ℕ)) :=
        zpow_lt_zpow_right₀ hp_gt1 (by push_cast; omega)
  obtain ⟨γ', hroot, hdist, hderiv_norm, -⟩ := hensels_lemma hhensel_hyp
  change g.eval γ' = 0 at hroot
  change ‖γ' - γ‖ < ‖g.derivative.eval γ‖ at hdist
  change ‖g.derivative.eval γ'‖ = ‖g.derivative.eval γ‖ at hderiv_norm
  have hsub_dvd : (p : ℤ_[p]) ^ (δ + 1) ∣ (γ' - γ) := by
    apply PadicInt.dvd_of_norm_le
    rw [norm_pow, hnorm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    rcases eq_or_ne (γ' - γ) 0 with h0 | hne
    · rw [h0, norm_zero]
      positivity
    · rw [PadicInt.norm_eq_zpow_neg_valuation hne] at hdist ⊢
      rw [hnorm_d_eq, zpow_lt_zpow_iff_right₀ hp_gt1] at hdist
      exact zpow_le_zpow_right₀ hp_gt1.le (by push_cast; omega)
  have hd_dvd_diff : (p : ℤ_[p]) ^ (δ + 1) ∣ g.derivative.eval γ' - g.derivative.eval γ := by
    obtain ⟨q, hq⟩ := g.derivative.evalSubFactor γ' γ
    rw [hq]
    exact dvd_mul_of_dvd_right hsub_dvd q
  refine ⟨γ', hroot, hsub_dvd, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero, hnorm_d_eq] at hderiv_norm
    exact (zpow_pos hp_pos _).ne' hderiv_norm.symm
  · intro hdvd'
    exact hd2 (by simpa using dvd_sub hdvd' hd_dvd_diff)

/-- **$p$-adic Newton's Method** (`Theorem \ref{newton}`): root existence and congruence
$\overline{\gamma} \equiv \gamma \pmod{p^{\delta + 1}\mathbb{Z}_p}$. -/
theorem padic_newton_root (g : ℤ_[p][X]) (γ : ℤ_[p]) (δ : ℕ)
    (hg : (p : ℤ_[p]) ^ (2 * δ + 1) ∣ g.eval γ)
    (hd1 : (p : ℤ_[p]) ^ δ ∣ g.derivative.eval γ)
    (hd2 : ¬ (p : ℤ_[p]) ^ (δ + 1) ∣ g.derivative.eval γ) :
    ∃ γ' : ℤ_[p], g.eval γ' = 0 ∧ (p : ℤ_[p]) ^ (δ + 1) ∣ (γ' - γ) := by
  obtain ⟨γ', hroot, hsub, -, -⟩ := padic_newton_simple_root p g γ δ hg hd1 hd2
  exact ⟨γ', hroot, hsub⟩

end PadicNewton

/-! ### 4. Hensel's Factorization Lemma (`Theorem \ref{hensel}`) -/

section HenselFactorization

private lemma coeff_map_toZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X]) :
    f.map (PadicInt.toZMod (p := p)) = 0 ↔ ∀ i, (p : ℤ_[p]) ∣ f.coeff i := by
  constructor
  · intro hf i
    simpa [PadicInt.toZMod_eq_zero_iff_dvd] using congrArg (fun q ↦ q.coeff i) hf
  · intro hf
    ext i
    simpa [PadicInt.toZMod_eq_zero_iff_dvd] using hf i

private lemma exists_poly_mul_p_eq_of_map_eq_zero {p : ℕ} [Fact p.Prime] (f : ℤ_[p][X])
    (hf : f.map (PadicInt.toZMod (p := p)) = 0) :
    ∃ q : ℤ_[p][X], q.natDegree ≤ f.natDegree ∧ C (p : ℤ_[p]) * q = f := by
  have hdvd := (coeff_map_toZMod_eq_zero_iff f).mp hf
  choose c hc using hdvd
  let q : ℤ_[p][X] := ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (c i)
  have hq_coeff (i : ℕ) : q.coeff i = if i ≤ f.natDegree then c i else 0 := by
    simp only [q, finsetSum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
        fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
    · exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        simp [coeff_monomial, show k ≠ i by omega]
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨q, ?_, ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [hq_coeff i]
    exact ite_eq_right_iff.mpr fun h ↦ (by omega : ¬ i ≤ f.natDegree) h |>.elim
  · ext i : 2
    rw [coeff_C_mul, hq_coeff i]
    split_ifs with hi
    · exact (hc i).symm
    · have hf0 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hc0 : c i = 0 := by
        have h1 := hc i
        rw [hf0] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hp_ne
      rw [mul_zero, hf0]

private lemma exists_lift_zmod_poly_le {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) :
    ∃ Q : ℤ_[p][X], Q.natDegree ≤ P.natDegree ∧ Q.map (PadicInt.toZMod (p := p)) = P := by
  have hsurj : Function.Surjective (PadicInt.toZMod (p := p)) := ZMod.ringHom_surjective _
  choose lift hlift using fun a : ZMod p ↦ hsurj a
  let Q : ℤ_[p][X] := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (lift (P.coeff i))
  have hQ_coeff (i : ℕ) :
      Q.coeff i = if i ≤ P.natDegree then lift (P.coeff i) else 0 := by
    simp only [Q, finsetSum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
        fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
    · exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        simp [coeff_monomial, show k ≠ i by omega]
  refine ⟨Q, ?_, ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [hQ_coeff i]
    exact ite_eq_right_iff.mpr fun h ↦ (by omega : ¬ i ≤ P.natDegree) h |>.elim
  · ext i
    rw [coeff_map, hQ_coeff i]
    split_ifs with hi
    · exact hlift (P.coeff i)
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Hensel's Lemma for Polynomials** (`Theorem \ref{hensel}`): if $f, g_1, h_1 \in
\mathbb{Z}_p[x]$ satisfy $g_1$ monic, $\gcd([g_1], [h_1]) = 1$ in $\mathbb{F}_p[x]$, and
$[f] = [g_1][h_1]$, then there exist $g, h \in \mathbb{Z}_p[x]$ with $g$ monic, $[g] = [g_1]$,
$[h] = [h_1]$, and $f = gh$. -/
theorem padic_hensel_factorization (p : ℕ) [Fact p.Prime] (f g₁ h₁ : ℤ_[p][X])
    (hg₁ : g₁.Monic)
    (hcop : IsCoprime (g₁.map (PadicInt.toZMod (p := p))) (h₁.map (PadicInt.toZMod (p := p))))
    (hf : f.map (PadicInt.toZMod (p := p)) =
      g₁.map (PadicInt.toZMod (p := p)) * h₁.map (PadicInt.toZMod (p := p))) :
    ∃ g h : ℤ_[p][X], g.Monic ∧
      g.map (PadicInt.toZMod (p := p)) = g₁.map (PadicInt.toZMod (p := p)) ∧
      h.map (PadicInt.toZMod (p := p)) = h₁.map (PadicInt.toZMod (p := p)) ∧
      f = g * h := by
  let π := PadicInt.toZMod (p := p)
  let r := g₁.natDegree
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hg₁_one : g₁ = 1 := eq_one_of_monic_natDegree_zero hg₁ hr0
    refine ⟨1, f, monic_one, ?_, ?_, (one_mul f).symm⟩
    · rw [hg₁_one]
    · rw [hf, hg₁_one, Polynomial.map_one, one_mul]
  · obtain ⟨A₀, B₀, hBezout⟩ := hcop
    obtain ⟨A, -, hA⟩ := exists_lift_zmod_poly_le A₀
    obtain ⟨B, -, hB⟩ := exists_lift_zmod_poly_le B₀
    have hAB_mod : (A * g₁ + B * h₁ - 1).map π = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_one, hA, hB, hBezout, sub_self]
    obtain ⟨W, -, hW⟩ := exists_poly_mul_p_eq_of_map_eq_zero _ hAB_mod
    have hAB_eq : A * g₁ + B * h₁ = 1 + C (p : ℤ_[p]) * W := by
      have hW' : A * g₁ + B * h₁ - 1 = C (p : ℤ_[p]) * W := hW.symm
      calc A * g₁ + B * h₁ = (A * g₁ + B * h₁ - 1) + 1 := (sub_add_cancel _ 1).symm
        _ = 1 + C (p : ℤ_[p]) * W := by rw [hW', add_comm]
    let M := max f.natDegree (r + h₁.natDegree)
    have hinit_mod : (f - g₁ * h₁).map π = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hf, sub_self]
    obtain ⟨Δ₀, hΔ₀_deg_raw, hΔ₀_eq⟩ := exists_poly_mul_p_eq_of_map_eq_zero _ hinit_mod
    have hΔ₀_deg : Δ₀.natDegree ≤ M :=
      hΔ₀_deg_raw.trans ((natDegree_sub_le _ _).trans <|
        max_le (le_max_left _ _) (natDegree_mul_le.trans (le_max_right _ _)))
    have hstep : ∀ (n : ℕ) (g h Δ : ℤ_[p][X]),
        g.Monic → g.natDegree = r → h.natDegree ≤ M - r → Δ.natDegree ≤ M →
        (∃ dg, g = g₁ + C (p : ℤ_[p]) * dg) → (∃ dh, h = h₁ + C (p : ℤ_[p]) * dh) →
        f - g * h = C ((p : ℤ_[p]) ^ (n + 1)) * Δ →
        ∃ (u v Δ' : ℤ_[p][X]), u.natDegree < r ∧ v.natDegree ≤ M - r ∧ Δ'.natDegree ≤ M ∧
          f - (g + C ((p : ℤ_[p]) ^ (n + 1)) * u) * (h + C ((p : ℤ_[p]) ^ (n + 1)) * v) =
            C ((p : ℤ_[p]) ^ (n + 2)) * Δ' := by
      intro n g h Δ hg_mon hg_deg hh_deg hΔ_deg ⟨dg, hdg⟩ ⟨dh, hdh⟩ hfgΔ
      let u := (B * Δ) %ₘ g₁
      let q := (B * Δ) /ₘ g₁
      have hg₁_ne_one : g₁ ≠ 1 := fun h1 ↦ by
        have h0 : g₁.natDegree = 0 := by rw [h1, natDegree_one]
        exact hr_pos.ne' h0
      have hu_deg : u.natDegree < r :=
        natDegree_modByMonic_lt (B * Δ) hg₁ hg₁_ne_one
      have hdiv : u + g₁ * q = B * Δ := modByMonic_add_div (B * Δ) g₁
      have hrem_mod : (Δ - h₁ * u).map π = (g₁.map π) * ((A * Δ + h₁ * q).map π) := by
        have hid : Δ - h₁ * u = g₁ * (A * Δ + h₁ * q) - C (p : ℤ_[p]) * (W * Δ) := by
          calc Δ - h₁ * u = (A * g₁ + B * h₁ - C (p : ℤ_[p]) * W) * Δ - h₁ * u := by
                rw [hAB_eq]; ring
            _ = A * g₁ * Δ + h₁ * (u + g₁ * q) - h₁ * u - C (p : ℤ_[p]) * (W * Δ) := by
                rw [hdiv]; ring
            _ = _ := by ring
        rw [hid, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C]
        have hp0 : π (p : ℤ_[p]) = 0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
        rw [hp0, map_zero, zero_mul, sub_zero]
      let v₀ := ((Δ - h₁ * u).map π) /ₘ (g₁.map π)
      have hv₀_eq : (g₁.map π) * v₀ = (Δ - h₁ * u).map π := by
        dsimp only [v₀]
        rw [hrem_mod, mul_divByMonic_cancel_left _ (hg₁.map π)]
      have hh₁_le : h₁.natDegree ≤ M - r := by
        have := le_max_right f.natDegree (r + h₁.natDegree)
        omega
      have hv₀_deg : v₀.natDegree ≤ M - r := by
        have hdeg_lhs : ((Δ - h₁ * u).map π).natDegree ≤ M :=
          natDegree_map_le.trans ((natDegree_sub_le _ _).trans <|
            max_le hΔ_deg (natDegree_mul_le.trans (by omega)))
        by_cases hv₀0 : v₀ = 0
        · simp [hv₀0]
        · have hmul_deg := congrArg Polynomial.natDegree hv₀_eq
          rw [natDegree_mul (hg₁.map π).ne_zero hv₀0, hg₁.natDegree_map π] at hmul_deg
          omega
      obtain ⟨v, hv_deg_raw, hv_map⟩ := exists_lift_zmod_poly_le v₀
      have hv_deg : v.natDegree ≤ M - r := hv_deg_raw.trans hv₀_deg
      have hbez_step_mod : (Δ - g₁ * v - h₁ * u).map π = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
          hv_map, hv₀_eq]
        simp [Polynomial.map_sub, Polynomial.map_mul]
      obtain ⟨R, _, hR_eq⟩ := exists_poly_mul_p_eq_of_map_eq_zero _ hbez_step_mod
      let Δ' := R - (dg * v + dh * u + C ((p : ℤ_[p]) ^ n) * (u * v))
      have hΔ'_eq : f - (g + C ((p : ℤ_[p]) ^ (n + 1)) * u) * (h + C ((p : ℤ_[p]) ^ (n + 1)) * v) =
          C ((p : ℤ_[p]) ^ (n + 2)) * Δ' := by
        have hp_pow : C ((p : ℤ_[p]) ^ (n + 2)) = C ((p : ℤ_[p]) ^ (n + 1)) * C (p : ℤ_[p]) := by
          rw [← map_mul, pow_succ]
        have hp_pow2 : C ((p : ℤ_[p]) ^ (n + 1)) * C ((p : ℤ_[p]) ^ (n + 1)) =
            C ((p : ℤ_[p]) ^ (n + 2)) * C ((p : ℤ_[p]) ^ n) := by
          rw [← map_mul, ← map_mul, ← pow_add, ← pow_add]
          congr 2; omega
        calc f - (g + C ((p : ℤ_[p]) ^ (n + 1)) * u) * (h + C ((p : ℤ_[p]) ^ (n + 1)) * v)
            = (f - g * h) - C ((p : ℤ_[p]) ^ (n + 1)) * (g * v + h * u) -
                (C ((p : ℤ_[p]) ^ (n + 1)) * C ((p : ℤ_[p]) ^ (n + 1))) * (u * v) := by ring
          _ = C ((p : ℤ_[p]) ^ (n + 1)) * (Δ - g₁ * v - h₁ * u -
                C (p : ℤ_[p]) * (dg * v + dh * u)) -
                C ((p : ℤ_[p]) ^ (n + 2)) * (C ((p : ℤ_[p]) ^ n) * (u * v)) := by
              rw [hfgΔ, hdg, hdh, hp_pow2]; ring
          _ = C ((p : ℤ_[p]) ^ (n + 1)) * (C (p : ℤ_[p]) * R -
                C (p : ℤ_[p]) * (dg * v + dh * u)) -
                C ((p : ℤ_[p]) ^ (n + 2)) * (C ((p : ℤ_[p]) ^ n) * (u * v)) := by
              rw [hR_eq]
          _ = C ((p : ℤ_[p]) ^ (n + 2)) * Δ' := by
              rw [hp_pow]; dsimp only [Δ']; ring
      have hΔ'_deg : Δ'.natDegree ≤ M := by
        have hp_ne : (p : ℤ_[p]) ^ (n + 2) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        have h1 := congrArg Polynomial.natDegree hΔ'_eq
        rw [natDegree_C_mul hp_ne] at h1
        rw [← h1]
        refine (natDegree_sub_le _ _).trans (max_le (le_max_left _ _) ?_)
        refine natDegree_mul_le.trans ?_
        have hg_u : (g + C ((p : ℤ_[p]) ^ (n + 1)) * u).natDegree ≤ r :=
          (natDegree_add_le _ _).trans (max_le hg_deg.le ((natDegree_C_mul_le _ _).trans hu_deg.le))
        have hh_v : (h + C ((p : ℤ_[p]) ^ (n + 1)) * v).natDegree ≤ M - r :=
          (natDegree_add_le _ _).trans (max_le hh_deg ((natDegree_C_mul_le _ _).trans hv_deg))
        omega
      exact ⟨u, v, Δ', hu_deg, hv_deg, hΔ'_deg, hΔ'_eq⟩
    let hh₁_le : h₁.natDegree ≤ M - r := by
      have := le_max_right f.natDegree (r + h₁.natDegree)
      omega
    let recSeq : ∀ n : ℕ, { s : ℤ_[p][X] × ℤ_[p][X] × ℤ_[p][X] × ℤ_[p][X] × ℤ_[p][X] //
        s.1.Monic ∧ s.1.natDegree = r ∧ s.2.1.natDegree ≤ M - r ∧ s.2.2.1.natDegree ≤ M ∧
        (∃ dg, s.1 = g₁ + C (p : ℤ_[p]) * dg) ∧
        (∃ dh, s.2.1 = h₁ + C (p : ℤ_[p]) * dh) ∧
        f - s.1 * s.2.1 = C ((p : ℤ_[p]) ^ (n + 1)) * s.2.2.1 } :=
      Nat.rec
        ⟨(g₁, h₁, Δ₀, 0, 0), hg₁, rfl, hh₁_le, hΔ₀_deg,
          ⟨0, by simp⟩, ⟨0, by simp⟩, by simpa using hΔ₀_eq.symm⟩
        fun n prev ↦
          let g := prev.1.1
          let h := prev.1.2.1
          let Δ := prev.1.2.2.1
          let ex := hstep n g h Δ prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2.1
            prev.2.2.2.2.2.1 prev.2.2.2.2.2.2.1 prev.2.2.2.2.2.2.2
          let u := Classical.choose ex
          let ex1 := Classical.choose_spec ex
          let v := Classical.choose ex1
          let ex2 := Classical.choose_spec ex1
          let Δ' := Classical.choose ex2
          let hspec := Classical.choose_spec ex2
          have hg'_deg_le : (g + C ((p : ℤ_[p]) ^ (n + 1)) * u).natDegree ≤ r :=
            (natDegree_add_le _ _).trans
              (max_le prev.2.2.1.le ((natDegree_C_mul_le _ _).trans hspec.1.le))
          have hg'_coeff_r : (g + C ((p : ℤ_[p]) ^ (n + 1)) * u).coeff r = 1 := by
            rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hspec.1, mul_zero, add_zero]
            have hdeg : prev.1.1.natDegree = r := prev.2.2.1
            have hmon : prev.1.1.Monic := prev.2.1
            have hc : prev.1.1.coeff prev.1.1.natDegree = 1 := hmon.leadingCoeff
            rwa [hdeg] at hc
          have hg'_deg : (g + C ((p : ℤ_[p]) ^ (n + 1)) * u).natDegree = r :=
            le_antisymm hg'_deg_le
              (le_natDegree_of_ne_zero (by rw [hg'_coeff_r]; exact one_ne_zero))
          have hg'_mon : (g + C ((p : ℤ_[p]) ^ (n + 1)) * u).Monic := by
            rw [Monic, leadingCoeff, hg'_deg, hg'_coeff_r]
          have hh'_deg : (h + C ((p : ℤ_[p]) ^ (n + 1)) * v).natDegree ≤ M - r :=
            (natDegree_add_le _ _).trans
              (max_le prev.2.2.2.1 ((natDegree_C_mul_le _ _).trans hspec.2.1))
          have hdg' : ∃ dg, g + C ((p : ℤ_[p]) ^ (n + 1)) * u = g₁ + C (p : ℤ_[p]) * dg := by
            obtain ⟨dg, hdg⟩ := prev.2.2.2.2.2.1
            refine ⟨dg + C ((p : ℤ_[p]) ^ n) * u, ?_⟩
            have hdg_eq : g = g₁ + C (p : ℤ_[p]) * dg := hdg
            rw [hdg_eq, pow_succ', map_mul]; ring
          have hdh' : ∃ dh, h + C ((p : ℤ_[p]) ^ (n + 1)) * v = h₁ + C (p : ℤ_[p]) * dh := by
            obtain ⟨dh, hdh⟩ := prev.2.2.2.2.2.2.1
            refine ⟨dh + C ((p : ℤ_[p]) ^ n) * v, ?_⟩
            have hdh_eq : h = h₁ + C (p : ℤ_[p]) * dh := hdh
            rw [hdh_eq, pow_succ', map_mul]; ring
          ⟨(g + C ((p : ℤ_[p]) ^ (n + 1)) * u, h + C ((p : ℤ_[p]) ^ (n + 1)) * v, Δ', u, v),
            hg'_mon, hg'_deg, hh'_deg, hspec.2.2.1, hdg', hdh', hspec.2.2.2⟩
    let g_seq (n : ℕ) : ℤ_[p][X] := (recSeq n).1.1
    let h_seq (n : ℕ) : ℤ_[p][X] := (recSeq n).1.2.1
    let u_seq (n : ℕ) : ℤ_[p][X] := (recSeq (n + 1)).1.2.2.2.1
    let v_seq (n : ℕ) : ℤ_[p][X] := (recSeq (n + 1)).1.2.2.2.2
    have hg_step (n : ℕ) : g_seq (n + 1) = g_seq n + C ((p : ℤ_[p]) ^ (n + 1)) * u_seq n := rfl
    have hh_step (n : ℕ) : h_seq (n + 1) = h_seq n + C ((p : ℤ_[p]) ^ (n + 1)) * v_seq n := rfl
    have hg_partial (n : ℕ) (i : ℕ) :
        (g_seq n).coeff i = g₁.coeff i +
          ∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ (k + 1) * (u_seq k).coeff i := by
      induction n with
      | zero => simp [g_seq, recSeq]
      | succ n ih =>
        rw [hg_step, coeff_add, coeff_C_mul, ih, Finset.sum_range_succ, add_assoc]
    have hh_partial (n : ℕ) (i : ℕ) :
        (h_seq n).coeff i = h₁.coeff i +
          ∑ k ∈ Finset.range n, (p : ℤ_[p]) ^ (k + 1) * (v_seq k).coeff i := by
      induction n with
      | zero => simp [h_seq, recSeq]
      | succ n ih =>
        rw [hh_step, coeff_add, coeff_C_mul, ih, Finset.sum_range_succ, add_assoc]
    have hsum_u (i : ℕ) : Summable fun k : ℕ ↦ (p : ℤ_[p]) ^ (k + 1) * (u_seq k).coeff i := by
      simpa [pow_succ', mul_assoc] using
        (PadicInt.summable_pow_mul fun k ↦ (u_seq k).coeff i).mul_left (p : ℤ_[p])
    have hsum_v (i : ℕ) : Summable fun k : ℕ ↦ (p : ℤ_[p]) ^ (k + 1) * (v_seq k).coeff i := by
      simpa [pow_succ', mul_assoc] using
        (PadicInt.summable_pow_mul fun k ↦ (v_seq k).coeff i).mul_left (p : ℤ_[p])
    let g : ℤ_[p][X] := ∑ i ∈ Finset.range (r + 1),
      monomial i (g₁.coeff i + ∑' k : ℕ, (p : ℤ_[p]) ^ (k + 1) * (u_seq k).coeff i)
    let h : ℤ_[p][X] := ∑ i ∈ Finset.range (M - r + 1),
      monomial i (h₁.coeff i + ∑' k : ℕ, (p : ℤ_[p]) ^ (k + 1) * (v_seq k).coeff i)
    have hg_coeff (i : ℕ) : g.coeff i =
        if i ≤ r then g₁.coeff i + ∑' k : ℕ, (p : ℤ_[p]) ^ (k + 1) * (u_seq k).coeff i else 0 := by
      simp only [g, finsetSum_coeff]
      split_ifs with hi
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
          fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
      · exact Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; simp [coeff_monomial, show k ≠ i by omega]
    have hh_coeff (i : ℕ) : h.coeff i =
        if i ≤ M - r then h₁.coeff i + ∑' k : ℕ, (p : ℤ_[p]) ^ (k + 1) * (v_seq k).coeff i
        else 0 := by
      simp only [h, finsetSum_coeff]
      split_ifs with hi
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [coeff_monomial, hki])
          fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim, coeff_monomial_same]
      · exact Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; simp [coeff_monomial, show k ≠ i by omega]
    have hg_tendsto (i : ℕ) :
        Filter.Tendsto (fun n ↦ (g_seq n).coeff i) Filter.atTop (nhds (g.coeff i)) := by
      rw [hg_coeff i]
      split_ifs with hi
      · simp_rw [hg_partial]
        exact tendsto_const_nhds.add (hsum_u i).hasSum.tendsto_sum_nat
      · have h0 : ∀ n, (g_seq n).coeff i = 0 := fun n ↦
          coeff_eq_zero_of_natDegree_lt (by rw [(recSeq n).2.2.1]; omega)
        simp_rw [h0]
        exact tendsto_const_nhds
    have hh_tendsto (i : ℕ) :
        Filter.Tendsto (fun n ↦ (h_seq n).coeff i) Filter.atTop (nhds (h.coeff i)) := by
      rw [hh_coeff i]
      split_ifs with hi
      · simp_rw [hh_partial]
        exact tendsto_const_nhds.add (hsum_v i).hasSum.tendsto_sum_nat
      · have h0 : ∀ n, (h_seq n).coeff i = 0 := fun n ↦
          coeff_eq_zero_of_natDegree_lt ((recSeq n).2.2.2.1.trans_lt (by omega))
        simp_rw [h0]
        exact tendsto_const_nhds
    have hg_deg_le : g.natDegree ≤ r := natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [hg_coeff i]
      exact ite_eq_right_iff.mpr fun h ↦ (by omega : ¬ i ≤ r) h |>.elim
    have hg_coeff_r : g.coeff r = 1 := by
      have hconst : ∀ n, (g_seq n).coeff r = 1 := fun n ↦ by
        have hmon : (g_seq n).Monic := (recSeq n).2.1
        have hdeg : (g_seq n).natDegree = r := (recSeq n).2.2.1
        rw [← hdeg]
        exact hmon.leadingCoeff
      have ht := hg_tendsto r
      simp_rw [hconst] at ht
      exact (tendsto_const_nhds_iff.mp ht).symm
    have hg_deg : g.natDegree = r :=
      le_antisymm hg_deg_le (le_natDegree_of_ne_zero (by rw [hg_coeff_r]; exact one_ne_zero))
    have hg_monic : g.Monic := by rw [Monic, leadingCoeff, hg_deg, hg_coeff_r]
    have htsum_p_dvd (u : ℕ → ℤ_[p]) : (p : ℤ_[p]) ∣ ∑' k : ℕ, (p : ℤ_[p]) ^ (k + 1) * u k := by
      refine ⟨∑' k : ℕ, (p : ℤ_[p]) ^ k * u k, ?_⟩
      have hsumm : Summable fun k : ℕ ↦ (p : ℤ_[p]) ^ k * u k := PadicInt.summable_pow_mul u
      rw [← hsumm.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ', mul_assoc]
    have hg_mod : g.map π = g₁.map π := by
      ext i
      rw [coeff_map, coeff_map, hg_coeff i]
      split_ifs with hi
      · rw [map_add, (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (htsum_p_dvd _), add_zero]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : g₁.natDegree < i)]
    have hh_mod : h.map π = h₁.map π := by
      ext i
      rw [coeff_map, coeff_map, hh_coeff i]
      split_ifs with hi
      · rw [map_add, (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (htsum_p_dvd _), add_zero]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : h₁.natDegree < i)]
    have hf_eq : f = g * h := by
      ext i : 2
      have hmul_tendsto :
          Filter.Tendsto (fun n ↦ (g_seq n * h_seq n).coeff i) Filter.atTop
            (nhds ((g * h).coeff i)) := by
        simp_rw [coeff_mul]
        classical
        refine Finset.induction_on (Finset.antidiagonal i) ?_ ?_
        · simp only [Finset.sum_empty]
          exact tendsto_const_nhds
        · intro ab s hab ih
          simp_rw [Finset.sum_insert hab]
          exact ((hg_tendsto ab.1).mul (hh_tendsto ab.2)).add ih
      have hdiff_tendsto :
          Filter.Tendsto (fun n ↦ f.coeff i - (g_seq n * h_seq n).coeff i)
            Filter.atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hbd (n : ℕ) :
            ‖f.coeff i - (g_seq n * h_seq n).coeff i‖ ≤ ‖(p : ℤ_[p])‖ ^ (n + 1) := by
          have hrel := congrArg (fun q : ℤ_[p][X] ↦ q.coeff i) (recSeq n).2.2.2.2.2.2.2
          rw [coeff_sub, coeff_C_mul] at hrel
          rw [hrel, norm_mul, norm_pow]
          exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) PadicInt.norm_p_lt_one).comp
            (Filter.tendsto_add_atTop_nat 1)) (fun _ ↦ norm_nonneg _) hbd
      have hlim : Filter.Tendsto (fun n ↦ f.coeff i - (g_seq n * h_seq n).coeff i) Filter.atTop
          (nhds (f.coeff i - (g * h).coeff i)) :=
        tendsto_const_nhds.sub hmul_tendsto
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim hdiff_tendsto)
    exact ⟨g, h, hg_monic, hg_mod, hh_mod, hf_eq⟩

end HenselFactorization

/-! ### 5. Pure Newton Diagrams and Generalized Eisenstein Criterion (`Proposition \ref{GEC}`) -/

section GeneralizedEisenstein

variable {p : ℕ} [Fact p.Prime]

/-- A polynomial `f : ℚ_[p][X]` is *pure* of slope `q : ℚ` when `f.coeff 0 ≠ 0`, `0 < f.natDegree`,
and every finite slope of `f.newtonPolygon (realAddVal ℤ_[p] ℚ_[p])` equals `q`. -/
def IsPureNewton (f : ℚ_[p][X]) (q : ℚ) : Prop :=
  f.coeff 0 ≠ 0 ∧ 0 < f.natDegree ∧
    ∀ s ∈ f.newtonSlopes (realAddVal ℤ_[p] ℚ_[p]), s = (q : ℝ)

/-- Purity criterion from endpoint valuations and lower bounds on intermediate coefficients. -/
theorem isPureNewton_of_endpoints {f : ℚ_[p][X]} (hdeg : 0 < f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    {k : ℤ}
    (hlead : realAddVal ℤ_[p] ℚ_[p] f.leadingCoeff =
      realAddVal ℤ_[p] ℚ_[p] (f.coeff 0) + (k : ℝ))
    (hinter : ∀ n : ℕ,
      (((realAddVal ℤ_[p] ℚ_[p] (f.coeff 0)).untop₀ +
        ((k : ℚ) / (f.natDegree : ℚ) : ℝ) * (n : ℝ) : ℝ) : WithTop ℝ) ≤
        realAddVal ℤ_[p] ℚ_[p] (f.coeff n)) :
    IsPureNewton f ((k : ℚ) / (f.natDegree : ℚ)) := by
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0
  have htr : realAddVal ℤ_[p] ℚ_[p] f.trailingCoeff ≠ ⊤ := by
    rw [trailingCoeff, htrail, ne_eq, realAddVal_eq_top_iff]
    exact hf0
  have hld : realAddVal ℤ_[p] ℚ_[p] f.leadingCoeff ≠ ⊤ := by
    rw [ne_eq, realAddVal_eq_top_iff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg)
  obtain ⟨c₀, hc₀⟩ := IsDiscreteValuationRing.exists_int_realAddVal (O := ℤ_[p]) (f.coeff 0) hf0
  refine ⟨hf0, hdeg, (forall_mem_newtonSlopes_eq_iff htr hld).mpr ⟨?_, ?_⟩⟩
  · rw [trailingCoeff, htrail, Nat.cast_zero, sub_zero, hlead, hc₀,
      ← WithTop.coe_add, WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hdeg_ne : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
    push_cast
    field_simp [hdeg_ne]
  · simpa [trailingCoeff, htrail] using hinter

/-- **Generalized Eisenstein Criterion** (`Proposition \ref{GEC}`): if `f : ℚ_[p][X]` is pure of
slope `k / f.natDegree` with `gcd(|k|, f.natDegree) = 1`, then `f` is irreducible in `ℚ_[p][X]`. -/
theorem generalized_eisenstein_irreducible {f : ℚ_[p][X]} {k : ℤ}
    (hpure : IsPureNewton f ((k : ℚ) / (f.natDegree : ℚ)))
    (hcop : k.natAbs.Coprime f.natDegree) :
    Irreducible f := by
  refine irreducible_of_forall_mem_newtonSlopes_eq_div
    (v := realAddVal ℤ_[p] ℚ_[p])
    (fun x hx ↦ IsDiscreteValuationRing.exists_int_realAddVal (O := ℤ_[p]) x hx)
    hpure.1 hpure.2.1 hcop ?_
  intro m hm
  rw [hpure.2.2 m hm]
  push_cast
  rfl

/-- Every divisor of a pure polynomial whose slope has even denominator has even degree. -/
theorem even_natDegree_dvd_of_pure_even_den {f g : ℚ_[p][X]} {q : ℚ}
    (hpure : IsPureNewton f q) (hq_even : Even q.den) (hgf : g ∣ f) : Even g.natDegree := by
  have hdvd := den_dvd_natDegree_of_dvd
    (fun x hx ↦ IsDiscreteValuationRing.exists_int_realAddVal (O := ℤ_[p]) x hx)
    hpure.1 hpure.2.2 hgf
  obtain ⟨r, hr⟩ := hq_even
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨r * m, by rw [hm, hr]; ring⟩

end GeneralizedEisenstein

/-! ### 6. Cyclotomic $x^2 + x + 1$ over $\mathbb{F}_2$ and $\mathbb{Z}_2$ -/

section CyclotomicTwo

/-- `X ^ 2 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_X_sq_add_X_add_one_zmod_two : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set g : (ZMod 2)[X] := X ^ 2 + X + 1
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hg_monic : g.Monic := by
    rw [Monic, leadingCoeff, hg_deg]
    simp [g, coeff_X_pow, coeff_X, coeff_one]
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hg_monic
    (by omega) (by omega)).mpr ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have hroot : g.eval a = 0 := isRoot_of_mem_roots ha
  dsimp only [g] at hroot
  simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
  fin_cases a <;> revert hroot <;> decide

/-- `(X ^ 2 + X + 1) ^ m` and `X ^ 2` are coprime in `(ZMod 2)[X]`. -/
theorem isCoprime_X_sq_add_X_add_one_pow_X_sq_zmod_two (m : ℕ) :
    IsCoprime ((X ^ 2 + X + 1 : (ZMod 2)[X]) ^ m) ((X : (ZMod 2)[X]) ^ 2) := by
  have h1 : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) X := by
    refine ⟨1, -(X + 1), ?_⟩
    ring
  exact (h1.pow_left (m := m)).pow_right

/-- For every `α : ℤ_[2]`, `α ^ 2 + α + 1` is a unit in `ℤ_[2]` (hence nonzero). -/
theorem isUnit_sq_add_add_one_padicInt (α : ℤ_[2]) : IsUnit (α ^ 2 + α + 1) := by
  by_contra hnu
  have h2 : (2 : ℤ_[2]) ∣ α ^ 2 + α + 1 := PadicInt.not_isUnit_iff_dvd.mp hnu
  have h0 : PadicInt.toZMod (p := 2) (α ^ 2 + α + 1) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr h2
  rw [map_add, map_add, map_pow, map_one] at h0
  generalize PadicInt.toZMod (p := 2) α = a at h0
  fin_cases a <;> revert h0 <;> decide

/-- If `g : ℤ_[2][X]` is monic and reduces modulo `2` to `(X ^ 2 + X + 1) ^ (2 * k)`, then every
irreducible factor of `g.map (algebraMap ℤ_[2] ℚ_[2])` in `ℚ_[2][X]` has even degree. -/
theorem even_natDegree_of_dvd_hensel_cyclotomic {g p : ℤ_[2][X]} {k : ℕ}
    (_hg_mon : g.Monic)
    (hg_mod : g.map (PadicInt.toZMod (p := 2)) = (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k))
    (_hp_irr : Irreducible (p.map (algebraMap ℤ_[2] ℚ_[2]))) (hp_mon : p.Monic) (hp_dvd : p ∣ g) :
    Even p.natDegree := by
  let π := PadicInt.toZMod (p := 2)
  have hmod_dvd : p.map π ∣ (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) := by
    rw [← hg_mod]
    exact map_dvd π hp_dvd
  obtain ⟨i, -, u, hu⟩ :=
    (dvd_prime_pow irreducible_X_sq_add_X_add_one_zmod_two.prime (2 * k)).mp hmod_dvd
  obtain ⟨c, hc0, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hdeg_mod : (p.map π).natDegree = 2 * i := by
    have hmul : p.map π * C c = (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ i := by
      simpa [hc] using hu
    have hmul_deg := congrArg Polynomial.natDegree hmul
    rw [natDegree_mul_C hc0.ne_zero, natDegree_pow] at hmul_deg
    have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    rw [hmul_deg, hdeg2, mul_comm]
  rw [← hp_mon.natDegree_map π, hdeg_mod]
  exact even_two_mul i

end CyclotomicTwo

end Papers.arxiv_2511_11783

