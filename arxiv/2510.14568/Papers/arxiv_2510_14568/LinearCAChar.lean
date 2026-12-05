module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2510_14568.LinearCA
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Characteristic-Polynomial Characterization of Positive Expansivity and Expansivity on `(ℤ/pℤ)^n`

Proves that a linear cellular automaton `evalMatrix M` over `(ℤ/pℤ)^n` is positively expansive if
and only if the constant term of its characteristic polynomial `M.charpoly` has strictly minimal
`X`-order and strictly maximal `X`-degree (`HasStrictMinOrder M ∧ HasStrictMaxDeg M`), and combines
this with Theorem 1 (`su_p`) to obtain an algebraic characterization of expansivity for injective
linear GCAs on `(ℤ/pℤ)^n`.

## Main results

- `rightFrontMoves_evalMatrix_iff`: right fronts move left under `evalMatrix M` if and only if
  `HasStrictMinOrder M`.
- `isPositivelyExpansive_evalMatrix_iff`: `evalMatrix M` is positively expansive if and only if
  `HasStrictMinOrder M ∧ HasStrictMaxDeg M`.
- `isExpansive_evalMatrix_iff`: for injective `evalMatrix M`, expansivity is equivalent to
  `HasStrictMinOrder` and `HasStrictMaxDeg` for `M - M⁻¹`.
-/

public section

namespace Papers.arxiv_2510_14568

open LaurentPolynomial Matrix

private theorem poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-! ### Elementary Weierstrass/Hensel factorization over `PowerSeries K` -/

/-- If `P ∈ K⟦X⟧[t]` has degree `≤ n` and its reduction `P₀ = P mod X ∈ K[t]` has `natDegree d ≥ 1`,
then `P` factors as `g * h` in `K⟦X⟧[t]` with `g` monic of `natDegree d`. -/
private theorem exists_monic_factor_powerSeries {K : Type*} [Field K] {n : ℕ}
    (P : Polynomial (PowerSeries K)) (hPdeg : ∀ j : ℕ, n < j → P.coeff j = 0)
    (hd_pos : 0 < (P.map PowerSeries.constantCoeff).natDegree) :
    ∃ (g h : Polynomial (PowerSeries K)),
      g.Monic ∧ 0 < g.natDegree ∧ g * h = P := by
  classical
  let P₀ : Polynomial K := P.map PowerSeries.constantCoeff
  let d : ℕ := P₀.natDegree
  have hd_pos' : 0 < d := hd_pos
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have : d = 0 := by dsimp only [d]; rw [h0, Polynomial.natDegree_zero]
    omega
  have hd_le_n : d ≤ n := by
    by_contra hgt
    have hcoeff : P₀.coeff d = 0 := by
      simp only [P₀, Polynomial.coeff_map, hPdeg d (not_le.mp hgt), map_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne hcoeff
  let c₀ : K := P₀.leadingCoeff
  have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  let g₀ : Polynomial K := Polynomial.C c₀⁻¹ * P₀
  have hg₀_monic : g₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hc₀_ne]
  have hg₀_deg : g₀.natDegree = d := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₀_ne)]
  have hg₀_ne_one : g₀ ≠ 1 := by
    intro h1
    have := congrArg Polynomial.natDegree h1
    rw [hg₀_deg, Polynomial.natDegree_one] at this
    omega
  -- `Pk k` is the `X^k`-slice of `P` as a polynomial in `K[t]` of degree `≤ n`.
  let Pk : ℕ → Polynomial K := fun k ↦
    ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (PowerSeries.coeff k (P.coeff j))
  have hPk_coeff : ∀ k j : ℕ, (Pk k).coeff j = PowerSeries.coeff k (P.coeff j) := by
    intro k j
    dsimp only [Pk]
    rw [poly_finset_sum_coeff]
    by_cases hjn : j ≤ n
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro r _ hrj; simp [Polynomial.coeff_monomial, hrj]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) h
    · rw [hPdeg j (not_le.mp hjn), map_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
      simp [Polynomial.coeff_monomial, hrj]
  have hPk_zero : Pk 0 = P₀ := by
    ext j
    rw [hPk_coeff, Polynomial.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  have hPk_deg : ∀ k j : ℕ, n < j → (Pk k).coeff j = 0 := fun k j hj ↦ by
    rw [hPk_coeff, hPdeg j hj, map_zero]
  -- Define `(g_k, h_k)` recursively via Euclidean division by monic `g₀`.
  let gh : ℕ → Polynomial K × Polynomial K :=
    Nat.strongRec fun k rec ↦
      if hk : k = 0 then (g₀, Polynomial.C c₀)
      else
        let Rk : Polynomial K :=
          Pk k - ∑ a ∈ (Finset.Ico 1 k).attach,
            (rec a.1 (Finset.mem_Ico.mp a.2).2).1 *
            (rec (k - a.1) (by have := Finset.mem_Ico.mp a.2; omega)).2
        (Polynomial.C c₀⁻¹ * (Rk %ₘ g₀), Rk /ₘ g₀)
  have hgh0 : gh 0 = (g₀, Polynomial.C c₀) := by
    dsimp only [gh]
    rw [Nat.strongRec]
    simp
  have hgh_pos : ∀ k : ℕ, k ≠ 0 →
      let Rk : Polynomial K := Pk k - ∑ a ∈ Finset.Ico 1 k, (gh a).1 * (gh (k - a)).2
      gh k = (Polynomial.C c₀⁻¹ * (Rk %ₘ g₀), Rk /ₘ g₀) := by
    intro k hk
    dsimp only
    conv_lhs => dsimp only [gh]; rw [Nat.strongRec]
    simp only [hk, ↓reduceDIte]
    have hsum :
        (∑ a ∈ (Finset.Ico 1 k).attach, (gh a.1).1 * (gh (k - a.1)).2) =
        ∑ a ∈ Finset.Ico 1 k, (gh a).1 * (gh (k - a)).2 :=
      Finset.sum_attach (Finset.Ico 1 k) fun a ↦ (gh a).1 * (gh (k - a)).2
    rw [hsum]
  -- Verify degree bounds and Cauchy product identity by strong induction on `k`.
  have hgh_props : ∀ k : ℕ,
      (k ≠ 0 → ∀ j : ℕ, d ≤ j → (gh k).1.coeff j = 0) ∧
      (∀ j : ℕ, n - d < j → (gh k).2.coeff j = 0) ∧
      (∑ a ∈ Finset.range (k + 1), (gh a).1 * (gh (k - a)).2 = Pk k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k = 0
      · subst hk
        rw [hgh0]
        refine ⟨fun h ↦ absurd rfl h, fun j hj ↦ ?_, ?_⟩
        · have hj0 : j ≠ 0 := by omega
          simp [Polynomial.coeff_C, hj0]
        · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hgh0,
            hPk_zero]
          dsimp only [g₀]
          rw [mul_assoc, mul_comm P₀, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀_ne,
            map_one, one_mul]
      · have hstep := hgh_pos k hk
        dsimp only at hstep
        let Rk : Polynomial K := Pk k - ∑ a ∈ Finset.Ico 1 k, (gh a).1 * (gh (k - a)).2
        have hgh_k : gh k = (Polynomial.C c₀⁻¹ * (Rk %ₘ g₀), Rk /ₘ g₀) := hstep
        have hg_deg : ∀ j : ℕ, d ≤ j → (gh k).1.coeff j = 0 := by
          intro j hj
          rw [hgh_k]
          dsimp only
          rw [Polynomial.coeff_C_mul]
          have hlt : (Rk %ₘ g₀).natDegree < d := by
            rw [← hg₀_deg]
            exact Polynomial.natDegree_modByMonic_lt Rk hg₀_monic hg₀_ne_one
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hj), mul_zero]
        have hRk_deg : ∀ j : ℕ, n < j → Rk.coeff j = 0 := by
          intro j hj
          dsimp only [Rk]
          rw [Polynomial.coeff_sub, hPk_deg k j hj, zero_sub, neg_eq_zero, poly_finset_sum_coeff]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have ha_bd := Finset.mem_Ico.mp ha
          have ha_lt : a < k := ha_bd.2
          have hka_lt : k - a < k := by omega
          have ha_ne0 : a ≠ 0 := by omega
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun p q ↦ (gh a).1.coeff p * (gh (k - a)).2.coeff q) j]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases h1 : d ≤ p
          · rw [(ih a ha_lt).1 ha_ne0 p h1, zero_mul]
          · have h2 : n - d < j - p := by omega
            rw [(ih (k - a) hka_lt).2.1 (j - p) h2, mul_zero]
        have hh_deg : ∀ j : ℕ, n - d < j → (gh k).2.coeff j = 0 := by
          intro j hj
          rw [hgh_k]
          dsimp only
          by_cases hq0 : Rk /ₘ g₀ = 0
          · rw [hq0, Polynomial.coeff_zero]
          · have hnat_Rk : Rk.natDegree ≤ n := by
              by_contra hgt
              have hne : Rk ≠ 0 := by
                intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
              exact Polynomial.leadingCoeff_ne_zero.mpr hne (hRk_deg Rk.natDegree (not_le.mp hgt))
            have hmul_deg : (g₀ * (Rk /ₘ g₀)).natDegree = d + (Rk /ₘ g₀).natDegree := by
              rw [Polynomial.natDegree_mul hg₀_monic.ne_zero hq0, hg₀_deg]
            have hmod_lt : (Rk %ₘ g₀).natDegree < (g₀ * (Rk /ₘ g₀)).natDegree := by
              have hlt : (Rk %ₘ g₀).natDegree < d := by
                rw [← hg₀_deg]
                exact Polynomial.natDegree_modByMonic_lt Rk hg₀_monic hg₀_ne_one
              omega
            have hsum_deg : Rk.natDegree = d + (Rk /ₘ g₀).natDegree := by
              conv_lhs => rw [← Polynomial.modByMonic_add_div Rk g₀]
              rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hmod_lt, hmul_deg]
            have hq_le : (Rk /ₘ g₀).natDegree ≤ n - d := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_le hj)
        have hconv : ∑ a ∈ Finset.range (k + 1), (gh a).1 * (gh (k - a)).2 = Pk k := by
          rw [Finset.sum_range_succ, Nat.sub_self]
          have hpos : 0 < k := Nat.pos_of_ne_zero hk
          have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
            ext a
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero, hgh0, hgh_k]
          dsimp only
          have heq_rem :
              g₀ * (Rk /ₘ g₀) + Polynomial.C c₀⁻¹ * (Rk %ₘ g₀) * Polynomial.C c₀ = Rk := by
            have hcancel : Polynomial.C c₀⁻¹ * (Rk %ₘ g₀) * Polynomial.C c₀ = Rk %ₘ g₀ := by
              rw [mul_right_comm, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀_ne, map_one, one_mul]
            rw [hcancel, add_comm, Polynomial.modByMonic_add_div]
          have hrearr :
              (g₀ * (Rk /ₘ g₀) + ∑ a ∈ Finset.Ico 1 k, (gh a).1 * (gh (k - a)).2) +
                Polynomial.C c₀⁻¹ * (Rk %ₘ g₀) * Polynomial.C c₀ =
              (g₀ * (Rk /ₘ g₀) + Polynomial.C c₀⁻¹ * (Rk %ₘ g₀) * Polynomial.C c₀) +
                ∑ a ∈ Finset.Ico 1 k, (gh a).1 * (gh (k - a)).2 := by ring
          rw [hrearr, heq_rem]
          dsimp only [Rk]
          ring
        exact ⟨fun _ ↦ hg_deg, hh_deg, hconv⟩
  -- Assemble `g` and `h` in `Polynomial (PowerSeries K)`.
  let g : Polynomial (PowerSeries K) :=
    ∑ j ∈ Finset.range (d + 1),
      Polynomial.monomial j (PowerSeries.mk fun k ↦ (gh k).1.coeff j)
  let h : Polynomial (PowerSeries K) :=
    ∑ j ∈ Finset.range (n - d + 1),
      Polynomial.monomial j (PowerSeries.mk fun k ↦ (gh k).2.coeff j)
  have hg_coeff : ∀ j : ℕ, g.coeff j = PowerSeries.mk fun k ↦ (gh k).1.coeff j := by
    intro j
    dsimp only [g]
    rw [poly_finset_sum_coeff]
    by_cases hjd : j ≤ d
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro r _ hrj; simp [Polynomial.coeff_monomial, hrj]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) hm
    · have hzero : (PowerSeries.mk fun k ↦ (gh k).1.coeff j) = 0 := by
        ext k
        rw [PowerSeries.coeff_mk, map_zero]
        by_cases hk : k = 0
        · subst hk; rw [hgh0]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg₀_deg]; omega)
        · exact (hgh_props k).1 hk j (by omega)
      rw [hzero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
      simp [Polynomial.coeff_monomial, hrj]
  have hh_coeff : ∀ j : ℕ, h.coeff j = PowerSeries.mk fun k ↦ (gh k).2.coeff j := by
    intro j
    dsimp only [h]
    rw [poly_finset_sum_coeff]
    by_cases hjnd : j ≤ n - d
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro r _ hrj; simp [Polynomial.coeff_monomial, hrj]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjnd)) hm
    · have hzero : (PowerSeries.mk fun k ↦ (gh k).2.coeff j) = 0 := by
        ext k
        rw [PowerSeries.coeff_mk, map_zero]
        exact (hgh_props k).2.1 j (not_le.mp hjnd)
      rw [hzero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
      simp [Polynomial.coeff_monomial, hrj]
  have hg_d : g.coeff d = 1 := by
    rw [hg_coeff]
    ext k
    rw [PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk
      rw [hgh0, PowerSeries.coeff_one]
      simp only [↓reduceIte]
      have : g₀.coeff d = g₀.leadingCoeff := by rw [← hg₀_deg]; rfl
      rw [this, hg₀_monic.leadingCoeff]
    · rw [PowerSeries.coeff_one]
      simp only [hk, ↓reduceIte]
      exact (hgh_props k).1 hk d (le_refl d)
  have hg_gt : ∀ j : ℕ, d < j → g.coeff j = 0 := fun j hj ↦ by
    rw [hg_coeff]
    ext k
    rw [PowerSeries.coeff_mk, map_zero]
    by_cases hk : k = 0
    · subst hk; rw [hgh0]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg₀_deg]; omega)
    · exact (hgh_props k).1 hk j (le_of_lt hj)
  have hg_natDeg : g.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hg_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hg_d]; exact one_ne_zero)
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_natDeg, hg_d]
  refine ⟨g, h, hg_monic, by rwa [hg_natDeg], ?_⟩
  ext j k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ g.coeff a * h.coeff b) j, map_sum]
  have hsum_k :
      (∑ p ∈ Finset.range (j + 1), PowerSeries.coeff k (g.coeff p * h.coeff (j - p))) =
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (k + 1),
        (gh q).1.coeff p * (gh (k - q)).2.coeff (j - p) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (g.coeff p) * PowerSeries.coeff b (h.coeff (j - p))) k]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hg_coeff, hh_coeff, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [hsum_k, Finset.sum_comm]
  have hinner :
      (∑ q ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (j + 1),
        (gh q).1.coeff p * (gh (k - q)).2.coeff (j - p)) =
      (∑ q ∈ Finset.range (k + 1), (gh q).1 * (gh (k - q)).2).coeff j := by
    rw [poly_finset_sum_coeff]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (gh q).1.coeff a * (gh (k - q)).2.coeff b) j]
  rw [hinner, (hgh_props k).2.2, hPk_coeff]

/-! ### Matrix eigenvalue criterion over a field via `AdjoinRoot` -/

private theorem aeval_map_eq_map_aeval {L E : Type*} [CommRing L] [CommRing E] {n : ℕ}
    (i : L →+* E) (M : Matrix (Fin n) (Fin n) L) (p : Polynomial L) :
    Polynomial.aeval (M.map i) (p.map i) = (Polynomial.aeval M p).map i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.map_add, map_add, map_add, ihp, ihq]
    ext r s; simp
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    ext r s
    simp only [Matrix.map_apply, Matrix.algebraMap_eq_diagonal, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      map_mul]
    congr 1
    clear a
    induction k generalizing r s with
    | zero =>
      simp only [pow_zero]
      by_cases hrs : r = s
      · subst hrs; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hrs]
    | succ k ihk =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_mul, ihk r t, Matrix.map_apply]

private theorem aeval_mulVec_of_eigenvec {E : Type*} [CommRing E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (α : E) (w : Fin n → E) (hw : M *ᵥ w = α • w)
    (p : Polynomial E) :
    (Polynomial.aeval M p) *ᵥ w = (p.eval α) • w := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Matrix.add_mulVec, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hpow : ∀ m : ℕ, (M ^ m) *ᵥ w = (α ^ m) • w := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hw, smul_smul,
          mul_comm, pow_succ']
    rw [Matrix.algebraMap_eq_diagonal, ← Matrix.mulVec_mulVec, hpow k]
    ext r
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- Over any field `L`, if `g ∣ M.charpoly` and `0 < g.natDegree`, then `det (aeval M g) = 0`. -/
private theorem det_aeval_eq_zero_of_dvd_charpoly {L : Type*} [Field L] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) L) {g : Polynomial L} (hg_pos : 0 < g.natDegree)
    (hdvd : g ∣ M.charpoly) :
    (Polynomial.aeval M g).det = 0 := by
  have hdeg_pos : 0 < g.degree := by
    have hne : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hg_pos; omega
    rw [Polynomial.degree_eq_natDegree hne]
    exact_mod_cast hg_pos
  obtain ⟨r, hirr, hrg⟩ := Polynomial.exists_irreducible_of_degree_pos hdeg_pos
  have hrχ : r ∣ M.charpoly := dvd_trans hrg hdvd
  let E := AdjoinRoot r
  let _ : Field E := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  let i : L →+* E := AdjoinRoot.of r
  let α : E := AdjoinRoot.root r
  have hrα : (r.map i).eval α = 0 := by
    rw [Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root r
  have hχα : ((M.map i).charpoly).eval α = 0 := by
    rcases hrχ with ⟨q, hq⟩
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.eval_mul, hrα, zero_mul]
  rw [Matrix.eval_charpoly] at hχα
  obtain ⟨w, hw0, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hχα
  have heigen : (M.map i) *ᵥ w = α • w := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hw_eq
    have hsc : Matrix.scalar (Fin n) α *ᵥ w = α • w := by
      ext j; simp [Matrix.scalar_apply]
    rw [hsc] at hw_eq
    exact hw_eq.symm
  have hrM_w : ((Polynomial.aeval M r).map i) *ᵥ w = 0 := by
    rw [← aeval_map_eq_map_aeval, aeval_mulVec_of_eigenvec _ α w heigen, hrα, zero_smul]
  have hdetE : ((Polynomial.aeval M r).map i).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hrM_w⟩
  have hdetL : (Polynomial.aeval M r).det = 0 := by
    apply i.injective
    rw [RingHom.map_det, map_zero]
    exact hdetE
  rcases hrg with ⟨s, rfl⟩
  rw [map_mul, Matrix.det_mul, hdetL, zero_mul]

/-! ### Laurent series bridge and right-front characterization -/

/-- Convert a vector of formal Laurent series over `ZMod p` to a left-zero configuration. -/
noncomputable def seriesToConfig {p : ℕ} {n : ℕ}
    (v : Fin n → LaurentSeries (ZMod p)) : ℤ → Fin n → Multiplicative (ZMod p) :=
  fun z i ↦ Multiplicative.ofAdd ((v i).coeff z)

theorem seriesToConfig_apply {p : ℕ} {n : ℕ}
    (v : Fin n → LaurentSeries (ZMod p)) (z : ℤ) (i : Fin n) :
    seriesToConfig v z i = Multiplicative.ofAdd ((v i).coeff z) := by rfl

theorem isLeftZero_seriesToConfig {p : ℕ} {n : ℕ}
    (v : Fin n → LaurentSeries (ZMod p)) : IsLeftZero (seriesToConfig v) := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine isLeftZero_iff.mpr ⟨0, fun z _ ↦ ?_⟩
    ext i; exact Fin.elim0 i
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hbdd : ∀ i : Fin n, ∃ M : ℤ, ∀ z : ℤ, z < M → (v i).coeff z = 0 := fun i ↦ by
      by_cases hv : v i = 0
      · exact ⟨0, fun z _ ↦ by rw [hv]; rfl⟩
      · exact ⟨(v i).order, fun z hz ↦ HahnSeries.coeff_eq_zero_of_lt_order hz⟩
    choose M hM using hbdd
    refine isLeftZero_iff.mpr ⟨Finset.univ.inf' hne M, fun z hz ↦ ?_⟩
    ext i
    change ((v i).coeff z) = 0
    exact hM i z (lt_of_lt_of_le hz (Finset.inf'_le M (Finset.mem_univ i)))

private theorem coeff_toLaurentSeries_mul {K : Type*} [CommRing K]
    (a : LaurentPolynomial K) (s : LaurentSeries K) (z : ℤ) :
    (LaurentPolynomial.toLaurentSeries a * s).coeff z =
      ∑ k ∈ a.coeff.support, a.coeff k * s.coeff (z - k) := by
  classical
  have ha : a = ∑ k ∈ a.coeff.support, AddMonoidAlgebra.single k (a.coeff k) := by
    ext m
    rw [coeff_sum_laurent]
    by_cases hm : m ∈ a.coeff.support
    · rw [Finset.sum_eq_single m]
      · change a.coeff m = (Finsupp.single m (a.coeff m)) m
        simp
      · intro k _ hkm
        change (Finsupp.single k (a.coeff k)) m = 0
        simp [hkm]
      · intro h; exact absurd hm h
    · have h0 : a.coeff m = 0 := by simpa [Finsupp.mem_support_iff] using hm
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      change (Finsupp.single k (a.coeff k)) m = 0
      simp [hkm]
  conv_lhs => rw [ha, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LaurentPolynomial.toLaurentSeries_single, HahnSeries.coeff_single_mul]

theorem evalMatrix_seriesToConfig {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (v : Fin n → LaurentSeries (ZMod p)) :
    evalMatrix M (seriesToConfig v) =
      seriesToConfig ((M.map LaurentPolynomial.toLaurentSeries) *ᵥ v) := by
  ext z i
  rw [evalMatrix_apply, toAdd_ofAdd]
  change applyMatrix M (fun w j ↦ (v j).coeff w) z i =
    (((M.map LaurentPolynomial.toLaurentSeries) *ᵥ v) i).coeff z
  rw [applyMatrix_eq, Matrix.mulVec, dotProduct, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, coeff_toLaurentSeries_mul]

theorem evalMatrix_iterate_seriesToConfig {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) (m : ℕ)
    (v : Fin n → LaurentSeries (ZMod p)) :
    (evalMatrix M)^[m] (seriesToConfig v) =
      seriesToConfig (((M.map LaurentPolynomial.toLaurentSeries) ^ m) *ᵥ v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, evalMatrix_seriesToConfig, pow_succ',
      Matrix.mulVec_mulVec]

private theorem isPWO_Ici_int (B : ℤ) : (Set.Ici B).IsPWO := by
  refine Set.IsWF.isPWO ?_
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf_anti hf_mem
  have hnat : ∀ k : ℕ, f k ≤ f 0 - (k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : f (k + 1) < f k := hf_anti (Nat.lt_succ_self k)
      push_cast; omega
  have hbad := hnat ((f 0 - B).toNat + 1)
  have hge : B ≤ f ((f 0 - B).toNat + 1) := hf_mem _
  have h0 : B ≤ f 0 := hf_mem 0
  push_cast at hbad
  omega

/-- Convert a left-zero configuration `c` into a vector of formal Laurent series. -/
private noncomputable def configToSeries {p : ℕ} {n : ℕ}
    (c : ℤ → Fin n → Multiplicative (ZMod p)) (hlz : IsLeftZero c) :
    Fin n → LaurentSeries (ZMod p) := fun i ↦
  { coeff := fun z ↦ (c z i).toAdd
    isPWO_support' := by
      obtain ⟨B, hB⟩ := isLeftZero_iff.mp hlz
      have hsub : Function.support (fun z : ℤ ↦ (c z i).toAdd) ⊆ Set.Ici B := by
        intro z hz
        change (c z i).toAdd ≠ 0 at hz
        by_contra hlt
        have h1 := congrFun (hB z (not_le.mp hlt)) i
        exact hz (by rw [h1]; rfl)
      exact (isPWO_Ici_int B).mono hsub }

private theorem seriesToConfig_configToSeries {p : ℕ} {n : ℕ}
    (c : ℤ → Fin n → Multiplicative (ZMod p)) (hlz : IsLeftZero c) :
    seriesToConfig (configToSeries c hlz) = c := by rfl

/-- Right-front characterization of positive expansivity on `(ℤ/pℤ)^n`:
every right front in `R(0)` eventually moves strictly left of `0` under `evalMatrix M`
if and only if `HasStrictMinOrder M`. -/
theorem rightFrontMoves_evalMatrix_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    (∀ c ∈ RightFront (Fin n → Multiplicative (ZMod p)) 0,
      ∃ m : ℕ, rightPos ((evalMatrix M)^[m] c) < ((0 : ℤ) : WithTop ℤ)) ↔
    HasStrictMinOrder M := by
  classical
  let K := ZMod p
  let M_LS : Matrix (Fin n) (Fin n) (LaurentSeries K) :=
    M.map LaurentPolynomial.toLaurentSeries
  constructor
  · -- `¬ HasStrictMinOrder M → ¬ RightFrontMoves M`
    intro hR
    by_contra hnot
    rw [hasStrictMinOrder_iff] at hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by have := j₀.isLt; omega)
    let χ : Polynomial (LaurentPolynomial K) := M.charpoly
    have hχ_deg : χ.natDegree = n := by
      have h := Matrix.charpoly_natDegree_eq_dim M
      rwa [Fintype.card_fin] at h
    have hχ_monic : χ.Monic := Matrix.charpoly_monic M
    have hχ_n : χ.coeff n = 1 := by
      have := hχ_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hχ_deg] at this
    -- Pick the minimum `m : ℤ` of `ordX (χ.coeff j)` over `j ∈ Fin (n + 1)`.
    let minOrd : WithTop ℤ :=
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ ordX (χ.coeff j.1))
    have hmin_le_0 : minOrd ≤ (0 : ℤ) := by
      have hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
      have h1 := Finset.inf'_le (f := fun j : Fin (n + 1) ↦ ordX (χ.coeff j.1)) hmem
      have hord1 : ordX (χ.coeff n) = (0 : ℤ) := by rw [hχ_n, ordX_one]
      exact le_trans h1 (le_of_eq hord1)
    have hmin_ne_top : minOrd ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hmin_le_0
    let m : ℤ := minOrd.untop hmin_ne_top
    have hm_eq : (m : WithTop ℤ) = minOrd := WithTop.coe_untop minOrd hmin_ne_top
    have hm_le : ∀ j : Fin (n + 1), (m : WithTop ℤ) ≤ ordX (χ.coeff j.1) := fun j ↦ by
      rw [hm_eq]; exact Finset.inf'_le _ (Finset.mem_univ j)
    -- Show there exists `j₁ : Fin n` (index `j₁.1 + 1 ≥ 1`) attaining `ordX = m`.
    obtain ⟨j_min, _, hj_min⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ ordX (χ.coeff j.1))
    have hmin_eq_jmin : minOrd = ordX (χ.coeff j_min.1) := hj_min
    have hex_j1 : ∃ j₁ : Fin n, (χ.coeff (j₁.1 + 1)).coeff m ≠ 0 := by
      by_cases hj0_zero : j_min.1 = 0
      · have h0_eq : ordX (χ.coeff 0) = (m : WithTop ℤ) := by
          rw [hm_eq, hmin_eq_jmin, hj0_zero]
        have hj₀_eq : ordX (χ.coeff (j₀.1 + 1)) = (m : WithTop ℤ) := by
          apply le_antisymm
          · exact le_trans hj₀ (le_of_eq h0_eq)
          · exact hm_le ⟨j₀.1 + 1, by omega⟩
        exact ⟨j₀, (ordX_eq_coe_iff.mp hj₀_eq).1⟩
      · let j₁ : Fin n := ⟨j_min.1 - 1, by omega⟩
        have hj₁_eq : j₁.1 + 1 = j_min.1 := by dsimp only [j₁]; omega
        have hord_eq : ordX (χ.coeff (j₁.1 + 1)) = (m : WithTop ℤ) := by
          rw [hj₁_eq, hm_eq, hmin_eq_jmin]
        exact ⟨j₁, (ordX_eq_coe_iff.mp hord_eq).1⟩
    obtain ⟨j₁, hj₁_ne⟩ := hex_j1
    -- Define `P : Polynomial (PowerSeries K)` representing `X^(-m) * χ`.
    let shiftPS : LaurentPolynomial K → PowerSeries K :=
      fun f ↦ PowerSeries.mk fun k : ℕ ↦ f.coeff (m + (k : ℤ))
    let P : Polynomial (PowerSeries K) :=
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (shiftPS (χ.coeff j))
    have hP_coeff : ∀ j : ℕ, j ≤ n → P.coeff j = shiftPS (χ.coeff j) := by
      intro j hjn
      dsimp only [P]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro r _ hrj; simp [Polynomial.coeff_monomial, hrj]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) h
    have hP_deg : ∀ j : ℕ, n < j → P.coeff j = 0 := by
      intro j hj
      dsimp only [P]
      rw [poly_finset_sum_coeff]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := by have := Finset.mem_range.mp hr; omega
      simp [Polynomial.coeff_monomial, hrj]
    have hP₀_deg_pos : 0 < (P.map PowerSeries.constantCoeff).natDegree := by
      have hcoeff_j1 : (P.map PowerSeries.constantCoeff).coeff (j₁.1 + 1) ≠ 0 := by
        rw [Polynomial.coeff_map, hP_coeff (j₁.1 + 1) (by omega),
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
        simpa using hj₁_ne
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff_j1
      omega
    -- Apply Hensel/Weierstrass factorization to obtain `g * h = P` with `g` monic,
    -- `natDegree g ≥ 1`.
    obtain ⟨g, h, hg_monic, hg_pos, hgh⟩ := exists_monic_factor_powerSeries P hP_deg hP₀_deg_pos
    let ofPS : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
    let g_L : Polynomial (LaurentSeries K) := g.map ofPS
    let h_L : Polynomial (LaurentSeries K) := h.map ofPS
    -- Show `P.map ofPS = C (single (-m) 1) * M_LS.charpoly`.
    have hP_map : P.map ofPS = Polynomial.C (HahnSeries.single (-m) (1 : K)) * M_LS.charpoly := by
      rw [Matrix.charpoly_map]
      ext j z
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      by_cases hjn : j ≤ n
      · rw [hP_coeff j hjn]
        have hzero : ∀ k : ℤ, k < m → (χ.coeff j).coeff k = 0 :=
          le_ordX_iff.mp (hm_le ⟨j, Nat.lt_succ_of_le hjn⟩)
        have hrhs :
            (HahnSeries.single (-m) (1 : K) *
              LaurentPolynomial.toLaurentSeries (χ.coeff j)).coeff z =
            (χ.coeff j).coeff (m + z) := by
          rw [HahnSeries.coeff_single_mul, one_mul, LaurentPolynomial.coeff_toLaurentSeries]
          congr 1; omega
        rw [hrhs]
        cases z with
        | ofNat k =>
          change (HahnSeries.ofPowerSeries ℤ K (shiftPS (χ.coeff j))).coeff (k : ℕ) = _
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
          rfl
        | negSucc k =>
          have hneg : (Int.negSucc k : ℤ) < 0 := Int.negSucc_lt_zero k
          have hlhs0 : (HahnSeries.ofPowerSeries ℤ K (shiftPS (χ.coeff j))).coeff
              (Int.negSucc k) = 0 := by
            have hmem : HahnSeries.ofPowerSeries ℤ K (shiftPS (χ.coeff j)) ∈
                Set.range (HahnSeries.ofPowerSeries ℤ K) := ⟨_, rfl⟩
            exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp hmem) _ hneg
          rw [hlhs0, hzero (m + Int.negSucc k) (by omega)]
      · rw [hP_deg j (not_le.mp hjn), map_zero]
        have hχ0 : χ.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hχ0, map_zero, mul_zero]
    have hgL_dvd : g_L ∣ M_LS.charpoly := by
      refine ⟨Polynomial.C (HahnSeries.single m (1 : K)) * h_L, ?_⟩
      have h1 : g_L * h_L = Polynomial.C (HahnSeries.single (-m) (1 : K)) * M_LS.charpoly := by
        rw [← Polynomial.map_mul, hgh, hP_map]
      calc
        M_LS.charpoly
            = Polynomial.C (HahnSeries.single m (1 : K)) *
                (Polynomial.C (HahnSeries.single (-m) (1 : K)) * M_LS.charpoly) := by
              rw [← mul_assoc, ← Polynomial.C_mul, HahnSeries.single_mul_single, add_neg_cancel,
                mul_one, ← HahnSeries.C_apply, map_one, map_one, one_mul]
        _ = Polynomial.C (HahnSeries.single m (1 : K)) * (g_L * h_L) := by rw [h1]
        _ = g_L * (Polynomial.C (HahnSeries.single m (1 : K)) * h_L) := by ring
    have hgL_deg : g_L.natDegree = g.natDegree := hg_monic.natDegree_map ofPS
    have hdet0 : (Polynomial.aeval M_LS g_L).det = 0 :=
      det_aeval_eq_zero_of_dvd_charpoly M_LS (by rwa [hgL_deg]) hgL_dvd
    obtain ⟨v, hv0, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    -- Show the `X`-orders of `(M_LS ^ t) *ᵥ v` are uniformly bounded below for all `t : ℕ`.
    let d : ℕ := g.natDegree
    have hbdd_init : ∀ t : Fin d, ∃ B : ℤ, ∀ i : Fin n, ∀ z : ℤ, z < B →
        (((M_LS ^ t.1) *ᵥ v) i).coeff z = 0 := fun t ↦ by
      have hEach : ∀ i : Fin n, ∃ B : ℤ, ∀ z : ℤ, z < B → (((M_LS ^ t.1) *ᵥ v) i).coeff z = 0 :=
        fun i ↦ by
          by_cases h0 : ((M_LS ^ t.1) *ᵥ v) i = 0
          · exact ⟨0, fun z _ ↦ by rw [h0]; rfl⟩
          · exact ⟨(((M_LS ^ t.1) *ᵥ v) i).order,
              fun z hz ↦ HahnSeries.coeff_eq_zero_of_lt_order hz⟩
      choose Bi hBi using hEach
      have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne_n Bi, fun i z hz ↦
        hBi i z (lt_of_lt_of_le hz (Finset.inf'_le Bi (Finset.mem_univ i)))⟩
    choose Bt hBt using hbdd_init
    have hd_nonempty : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hg_pos⟩, Finset.mem_univ _⟩
    let vMin : ℤ := Finset.univ.inf' hd_nonempty Bt
    have le_orderTop_of : ∀ (x : LaurentSeries K) (b : ℤ), (∀ w < b, x.coeff w = 0) →
        (b : WithTop ℤ) ≤ x.orderTop := fun x b hb ↦ by
      by_cases hx : x = 0
      · subst hx; simp
      · rw [HahnSeries.orderTop_of_ne_zero hx, WithTop.coe_le_coe]
        by_contra hlt
        have hmem : x.isWF_support.min (HahnSeries.support_nonempty_iff.mpr hx) ∈ x.support :=
          x.isWF_support.min_mem _
        exact hmem (hb _ (not_le.mp hlt))
    have hPS_mul_zero : ∀ (a : PowerSeries K) (s : LaurentSeries K),
        (∀ z : ℤ, z < vMin → s.coeff z = 0) →
        ∀ z : ℤ, z < vMin → (ofPS a * s).coeff z = 0 := by
      intro a s hs z hz
      have hord_a : (0 : WithTop ℤ) ≤ (ofPS a).orderTop := le_orderTop_of (ofPS a) 0 fun w hw ↦
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨a, rfl⟩) w hw
      have hord_s : (vMin : WithTop ℤ) ≤ s.orderTop := le_orderTop_of s vMin hs
      have hord_mul : (vMin : WithTop ℤ) ≤ (ofPS a * s).orderTop := by
        calc
          (vMin : WithTop ℤ) = (0 : WithTop ℤ) + (vMin : WithTop ℤ) := by simp
          _ ≤ (ofPS a).orderTop + s.orderTop := add_le_add hord_a hord_s
          _ ≤ (ofPS a * s).orderTop := HahnSeries.orderTop_add_le_mul
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hz) hord_mul)
    have hbdd_all : ∀ t : ℕ, ∀ i : Fin n, ∀ z : ℤ, z < vMin →
        (((M_LS ^ t) *ᵥ v) i).coeff z = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        by_cases htd : t < d
        · intro i z hz
          exact hBt ⟨t, htd⟩ i z (lt_of_lt_of_le hz (Finset.inf'_le Bt (Finset.mem_univ ⟨t, htd⟩)))
        · intro i z hz
          have hge : d ≤ t := not_lt.mp htd
          have hzero_vec : ((M_LS ^ (t - d)) * (Polynomial.aeval M_LS g_L)) *ᵥ v = 0 := by
            rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_zero]
          have hsum_g :
              Polynomial.aeval M_LS g_L =
              M_LS ^ d + ∑ r ∈ Finset.range d, ofPS (g.coeff r) • (M_LS ^ r) := by
            rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by rw [hgL_deg]; omega),
              Finset.sum_range_succ]
            have hlead : g_L.coeff d = 1 := by
              rw [Polynomial.coeff_map, show g.coeff d = g.leadingCoeff from rfl,
                hg_monic.leadingCoeff, map_one]
            rw [hlead, one_smul, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Polynomial.coeff_map]
          rw [hsum_g, Matrix.mul_add, Matrix.mul_sum, ← pow_add, Nat.sub_add_cancel hge,
            Matrix.add_mulVec, Matrix.sum_mulVec] at hzero_vec
          have hvec_i := congrFun hzero_vec i
          rw [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, add_eq_zero_iff_eq_neg] at hvec_i
          rw [hvec_i, HahnSeries.coeff_neg, HahnSeries.coeff_sum, neg_eq_zero]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_lt : r < d := Finset.mem_range.mp hr
          rw [Matrix.mul_smul, ← pow_add, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          exact hPS_mul_zero (g.coeff r) (((M_LS ^ (t - d + r)) *ᵥ v) i)
            (iht (t - d + r) (by omega) i) z hz
    -- Find the minimum integer `z₀` occurring in the support of any `(M_LS ^ t) *ᵥ v`.
    have hex_nz :
        ∃ s : ℕ, ∃ t : ℕ, ∃ i : Fin n, (((M_LS ^ t) *ᵥ v) i).coeff (vMin + (s : ℤ)) ≠ 0 := by
      have hex_i : ∃ i : Fin n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hex_z : ∃ z : ℤ, (v i₀).coeff z ≠ 0 := by
        by_contra hall; push Not at hall
        exact hi₀ (HahnSeries.ext (funext hall))
      obtain ⟨z, hz⟩ := hex_z
      have hz_ge : vMin ≤ z := by
        by_contra hlt
        exact hz (by simpa using hbdd_all 0 i₀ z (not_le.mp hlt))
      refine ⟨(z - vMin).toNat, 0, i₀, ?_⟩
      have harg : vMin + ((z - vMin).toNat : ℤ) = z := by omega
      rw [harg, pow_zero, Matrix.one_mulVec]
      exact hz
    let s₀ : ℕ := Nat.find hex_nz
    obtain ⟨t₀, i₀, ht₀⟩ := Nat.find_spec hex_nz
    let z₀ : ℤ := vMin + (s₀ : ℤ)
    have hmin_z₀ : ∀ t : ℕ, ∀ i : Fin n, ∀ z : ℤ, z < z₀ →
        (((M_LS ^ t) *ᵥ v) i).coeff z = 0 := by
      intro t i z hz
      by_cases hlt : z < vMin
      · exact hbdd_all t i z hlt
      · have hs_lt : (z - vMin).toNat < s₀ := by dsimp only [z₀] at hz; omega
        have hmin := Nat.find_min hex_nz hs_lt
        push Not at hmin
        have harg : vMin + ((z - vMin).toNat : ℤ) = z := by omega
        have := hmin t i
        rwa [harg] at this
    -- Shift `(M_LS ^ t₀) *ᵥ v` by `X^(-z₀)` to get a right front in `R(0)` staying `≥ 0`!
    let w : Fin n → LaurentSeries K := (HahnSeries.single (-z₀) (1 : K)) • ((M_LS ^ t₀) *ᵥ v)
    have hw_coeff : ∀ t : ℕ, ∀ i : Fin n, ∀ z : ℤ,
        (((M_LS ^ t) *ᵥ w) i).coeff z = (((M_LS ^ (t + t₀)) *ᵥ v) i).coeff (z₀ + z) := by
      intro t i z
      dsimp only [w]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add, Pi.smul_apply, smul_eq_mul,
        HahnSeries.coeff_single_mul, one_mul]
      congr 1; omega
    have hw_front : seriesToConfig w ∈ RightFront (Fin n → Multiplicative K) 0 := by
      rw [mem_rightFront_iff]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · intro h1
        have hi := congrArg Multiplicative.toAdd (congrFun h1 i₀)
        have h0 := hw_coeff 0 i₀ 0
        simp only [pow_zero, Matrix.one_mulVec, zero_add, add_zero] at h0
        change (w i₀).coeff 0 = 0 at hi
        rw [h0] at hi
        exact ht₀ hi
      · ext i
        change (w i).coeff z = 0
        have h0 := hw_coeff 0 i z
        simp only [pow_zero, Matrix.one_mulVec, zero_add] at h0
        rw [h0]
        exact hmin_z₀ t₀ i (z₀ + z) (by omega)
    obtain ⟨m_step, hm_step⟩ := hR (seriesToConfig w) hw_front
    rw [evalMatrix_iterate_seriesToConfig,
      rightPos_lt_iff_of_isLeftZero (isLeftZero_seriesToConfig _)] at hm_step
    obtain ⟨z, hz0, hzne⟩ := hm_step
    apply hzne
    ext i
    change (((M_LS ^ m_step) *ᵥ w) i).coeff z = 0
    rw [hw_coeff m_step i z]
    exact hmin_z₀ (m_step + t₀) i (z₀ + z) (by omega)
  · -- `HasStrictMinOrder M → RightFrontMoves M`
    intro hord c hc
    rw [hasStrictMinOrder_iff] at hord
    have hlz : IsLeftZero c := isLeftZero_iff.mpr ⟨0, (mem_rightFront_iff.mp hc).2⟩
    let v : Fin n → LaurentSeries K := configToSeries c hlz
    have hv_eq : seriesToConfig v = c := seriesToConfig_configToSeries c hlz
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      apply (mem_rightFront_iff.mp hc).1
      ext i; exact Fin.elim0 i
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let χ : Polynomial (LaurentPolynomial K) := M.charpoly
      have hχ_deg : χ.natDegree = n := by
        have h := Matrix.charpoly_natDegree_eq_dim M
        rwa [Fintype.card_fin] at h
      have hχ_monic : χ.Monic := Matrix.charpoly_monic M
      have hχ_n : χ.coeff n = 1 := by
        have := hχ_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hχ_deg] at this
      have hord0_lt : ordX (χ.coeff 0) < (0 : ℤ) := by
        have hlast := hord ⟨n - 1, by omega⟩
        have hidx : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
        rw [hidx, hχ_n, ordX_one] at hlast
        exact hlast
      have hord0_ne_top : ordX (χ.coeff 0) ≠ ⊤ := ne_top_of_lt hord0_lt
      let m₀ : ℤ := (ordX (χ.coeff 0)).untop hord0_ne_top
      have hm₀_eq : ordX (χ.coeff 0) = (m₀ : WithTop ℤ) :=
        (WithTop.coe_untop _ hord0_ne_top).symm
      have hm₀_spec := ordX_eq_coe_iff.mp hm₀_eq
      by_contra hno
      push Not at hno
      have hall_nonneg : ∀ m : ℕ, ∀ i : Fin n, ∀ z : ℤ, z < 0 →
          (((M_LS ^ m) *ᵥ v) i).coeff z = 0 := by
        intro m i z hz
        have hge := hno m
        rw [← hv_eq, evalMatrix_iterate_seriesToConfig,
          rightPos_ge_iff_of_isLeftZero (isLeftZero_seriesToConfig _)] at hge
        have h1 := congrArg Multiplicative.toAdd (congrFun (hge z hz) i)
        simpa [seriesToConfig] using h1
      have hCH : Polynomial.aeval M_LS (χ.map LaurentPolynomial.toLaurentSeries) = 0 := by
        rw [← Matrix.charpoly_map]
        exact Matrix.aeval_self_charpoly M_LS
      have hCH_v : (Polynomial.aeval M_LS (χ.map LaurentPolynomial.toLaurentSeries)) *ᵥ v = 0 := by
        rw [hCH, Matrix.zero_mulVec]
      rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (by
        rw [hχ_monic.natDegree_map, hχ_deg]; omega),
        Finset.sum_range_succ', Matrix.add_mulVec, Matrix.sum_mulVec] at hCH_v
      have hzero_v0 : ∀ i : Fin n, (v i).coeff 0 = 0 := by
        intro i
        have hi := congrFun hCH_v i
        rw [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at hi
        have hcoeff := congrArg (fun s : LaurentSeries K ↦ s.coeff m₀) hi
        rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
        have hsum_zero :
            ∑ j ∈ Finset.range n,
              ((((χ.map LaurentPolynomial.toLaurentSeries).coeff (j + 1) •
                M_LS ^ (j + 1)) *ᵥ v) i).coeff m₀ = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          rw [Polynomial.coeff_map, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            coeff_toLaurentSeries_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hord_gt : (m₀ : WithTop ℤ) < ordX (χ.coeff (j + 1)) := by
            rw [← hm₀_eq]; exact hord ⟨j, hj_lt⟩
          have hk_gt : m₀ < k := by
            have hge : ((m₀ + 1 : ℤ) : WithTop ℤ) ≤ ordX (χ.coeff (j + 1)) := by
              cases h : ordX (χ.coeff (j + 1)) with
              | top => exact le_top
              | coe a =>
                rw [h, WithTop.coe_lt_coe] at hord_gt
                exact WithTop.coe_le_coe.mpr (by omega)
            by_contra hle
            exact Finsupp.mem_support_iff.mp hk (le_ordX_iff.mp hge k (by omega))
          rw [hall_nonneg (j + 1) i (m₀ - k) (by omega), mul_zero]
        have hlead_term :
            ((((χ.map LaurentPolynomial.toLaurentSeries).coeff 0 • M_LS ^ 0) *ᵥ v) i).coeff m₀ =
            (χ.coeff 0).coeff m₀ * (v i).coeff 0 := by
          rw [Polynomial.coeff_map, pow_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul, coeff_toLaurentSeries_mul, Finset.sum_eq_single m₀]
          · simp
          · intro k hk hne
            have hk_ge : m₀ ≤ k := by
              by_contra hlt
              exact Finsupp.mem_support_iff.mp hk (hm₀_spec.2 k (not_le.mp hlt))
            have h0 := hall_nonneg 0 i (m₀ - k) (by omega)
            simp only [pow_zero, Matrix.one_mulVec] at h0
            rw [h0, mul_zero]
          · intro habs; exact absurd (Finsupp.mem_support_iff.mpr hm₀_spec.1) habs
        rw [hsum_zero, zero_add, hlead_term] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_left hm₀_spec.1
      apply (mem_rightFront_iff.mp hc).1
      ext i
      exact hzero_v0 i

/-- **Algebraic Characterization of Positive Expansivity on `(ℤ/pℤ)^n`**:
`evalMatrix M` is positively expansive if and only if the characteristic polynomial `χ_M` has
strictly minimal `X`-order and strictly maximal `X`-degree at its constant term `χ_M.coeff 0`. -/
theorem isPositivelyExpansive_evalMatrix_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) :
    (evalMatrix M).IsPositivelyExpansive ↔ HasStrictMinOrder M ∧ HasStrictMaxDeg M := by
  rw [(evalMatrix M).isPositivelyExpansive_iff_front 0]
  have hL :
      (∀ c ∈ LeftFront (Fin n → Multiplicative (ZMod p)) 0,
        ∃ m : ℕ, ((0 : ℤ) : WithBot ℤ) < leftPos ((evalMatrix M)^[m] c)) ↔
      HasStrictMaxDeg M := by
    rw [← hasStrictMinOrder_reflect_iff M, ← rightFrontMoves_evalMatrix_iff (M.map reflectPoly),
      ← evalMatrix_reflect M]
    constructor
    · intro h c hc
      have hrc : reflectConfig c ∈ LeftFront _ 0 := by
        simpa using reflectConfig_mem_leftFront_iff.mpr hc
      obtain ⟨m, hm⟩ := h (reflectConfig c) hrc
      have hrc_m : IsRightZero ((evalMatrix M)^[m] (reflectConfig c)) :=
        (evalMatrix M).isRightZero_iterate m (isRightZero_iff.mpr ⟨0, (mem_leftFront_iff.mp hrc).2⟩)
      have hlc_rev : IsLeftZero (reflectConfig ((evalMatrix M)^[m] (reflectConfig c))) := by
        obtain ⟨B, hB⟩ := isRightZero_iff.mp hrc_m
        exact isLeftZero_iff.mpr ⟨-B, fun j hj ↦ hB (-j) (by omega)⟩
      rw [leftPos_gt_iff_of_isRightZero hrc_m 0] at hm
      obtain ⟨j, hj0, hjne⟩ := hm
      refine ⟨m, ?_⟩
      rw [GCA.reflect_iterate, rightPos_lt_iff_of_isLeftZero hlc_rev 0]
      exact ⟨-j, by omega, by simpa [reflectConfig_apply] using hjne⟩
    · intro h c hc
      have hrc : reflectConfig c ∈ RightFront _ 0 := by
        simpa using reflectConfig_mem_leftFront_iff.mp (by simpa using hc)
      obtain ⟨m, hm⟩ := h (reflectConfig c) hrc
      rw [GCA.reflect_iterate, reflectConfig_involutive] at hm
      have hrc_m : IsRightZero ((evalMatrix M)^[m] c) :=
        (evalMatrix M).isRightZero_iterate m (isRightZero_iff.mpr ⟨0, (mem_leftFront_iff.mp hc).2⟩)
      have hlc_rev : IsLeftZero (reflectConfig ((evalMatrix M)^[m] c)) := by
        obtain ⟨B, hB⟩ := isRightZero_iff.mp hrc_m
        exact isLeftZero_iff.mpr ⟨-B, fun j hj ↦ hB (-j) (by omega)⟩
      rw [rightPos_lt_iff_of_isLeftZero hlc_rev 0] at hm
      obtain ⟨j, hj0, hjne⟩ := hm
      refine ⟨m, ?_⟩
      rw [leftPos_gt_iff_of_isRightZero hrc_m 0]
      exact ⟨-j, by omega, by simpa [reflectConfig_apply] using hjne⟩
  rw [hL, rightFrontMoves_evalMatrix_iff M, and_comm]

/-- **Algebraic Characterization of Expansivity on `(ℤ/pℤ)^n`** (combining Theorem 1 `su_p`
with `isPositivelyExpansive_evalMatrix_iff`): for an injective linear GCA `evalMatrix M`
(`hu : IsUnit M.det`), `evalMatrix M` is expansive iff `M - M⁻¹` satisfies both
`HasStrictMinOrder` and `HasStrictMaxDeg`. -/
theorem isExpansive_evalMatrix_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) (hu : IsUnit M.det) :
    (evalMatrix M).IsExpansive ↔
      HasStrictMinOrder
        (M - ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :
          LaurentPolynomial (ZMod p)) • M.adjugate) ∧
      HasStrictMaxDeg
        (M - ((hu.unit⁻¹ : (LaurentPolynomial (ZMod p))ˣ) :
          LaurentPolynomial (ZMod p)) • M.adjugate) := by
  have hinj : Function.Injective (evalMatrix M) := (injective_evalMatrix_iff M).mpr hu
  rw [GCA.isExpansive_iff_subInv_isPositivelyExpansive_zmod_pi (evalMatrix M) hinj,
    subInv_evalMatrix M hinj, isPositivelyExpansive_evalMatrix_iff]

end Papers.arxiv_2510_14568
