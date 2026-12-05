module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2511_08333.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Root Power Sums, Newton's Identities, and Guarded $2$-Adic Valuations

Root-based elementary symmetric and power-sum functions $\mathsf{e}_k(p)$ and $\mathsf{p}_k(p)$,
Newton's identities, additivity on polynomial products, matrix trace identities, and guarded
$2$-adic valuations $\nu_2$ and $\nu_{\min}(p)$ on $\mathbb{Q}$ for `arXiv:2511.08333v1` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».polyEsymm`, `Papers.«arxiv-2511.08333».polyPowerSum`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum`: root-based elementary symmetric and power-sum
  functions $\mathsf{e}_k(p)$ and $\mathsf{p}_k(p)$ together with Vieta's relation, Newton's
  identity (`polyPowerSum_newton`, `intPolyPowerSum_monic_newton`), product additivity
  (`polyPowerSum_mul`, `intPolyPowerSum_monic_mul`), and trace identity
  (`intPolyPowerSum_charpoly_eq_trace_pow`).
- `Papers.«arxiv-2511.08333».twoAdicValRat`, `Papers.«arxiv-2511.08333».RatModTwoPow`,
  `Papers.«arxiv-2511.08333».polyMinTwoVal`: $2$-adic valuation $\nu_2$ on $\mathbb{Q}$ (mapping
  $0 \mapsto \top$), modular congruence on $\mathbb{Q}$, and minimum coefficient valuation
  $\nu_{\min}(p)$.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 2 (`paper.tex:199-222`, `\label{eqn:power_sum_elementary_symmetric_sum_relation}`,
    `\label{eqn:powerProdSum}`): $\mathsf{e}_k(p)$, $\mathsf{p}_k(p)$, Newton's identity,
    product additivity, and $\nu_2$.
  - Section 6 (`paper.tex:1429-1432`): $\nu_{\min}(p)$.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Root-based elementary symmetric and power-sum functions -/

private noncomputable def polyRootsComplex (p : ℚ[X]) : Multiset ℂ :=
  (p.map (algebraMap ℚ ℂ)).roots

private theorem splits_map_complex (p : ℚ[X]) : (p.map (algebraMap ℚ ℂ)).Splits :=
  IsAlgClosed.splits _

private theorem natDegree_map_complex (p : ℚ[X]) :
    (p.map (algebraMap ℚ ℂ)).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p

private theorem card_polyRootsComplex (p : ℚ[X]) :
    Multiset.card (polyRootsComplex p) = p.natDegree := by
  rw [polyRootsComplex, (splits_map_complex p).natDegree_eq_card_roots.symm,
    natDegree_map_complex]

private theorem esymm_polyRootsComplex_eq {p : ℚ[X]} (hp : p ≠ 0) (k : ℕ) :
    (polyRootsComplex p).esymm k =
      algebraMap ℚ ℂ ((-1) ^ k * polyTopCoeff p k / polyTopCoeff p 0) := by
  have hc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hc0C : (algebraMap ℚ ℂ) p.leadingCoeff ≠ 0 :=
    (map_ne_zero (algebraMap ℚ ℂ)).mpr hc0
  by_cases hk : k ≤ p.natDegree
  · have hk' : p.natDegree - k ≤ (p.map (algebraMap ℚ ℂ)).natDegree := by
      rw [natDegree_map_complex]; omega
    have hv := Polynomial.coeff_eq_esymm_roots_of_splits (splits_map_complex p) hk'
    have hsub : (p.map (algebraMap ℚ ℂ)).natDegree - (p.natDegree - k) = k := by
      rw [natDegree_map_complex]; omega
    rw [hsub, coeff_map, leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective] at hv
    rw [polyTopCoeff_of_le hk, polyTopCoeff_zero_right, map_div₀, map_mul, map_pow, map_neg,
      map_one, eq_div_iff hc0C]
    calc
      (polyRootsComplex p).esymm k * (algebraMap ℚ ℂ) p.leadingCoeff
          = (-1 : ℂ) ^ k * ((algebraMap ℚ ℂ) p.leadingCoeff * (-1) ^ k *
              (polyRootsComplex p).esymm k) := by
            have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            linear_combination
              -(algebraMap ℚ ℂ) p.leadingCoeff * (polyRootsComplex p).esymm k * hsq
      _ = (-1 : ℂ) ^ k * (algebraMap ℚ ℂ) (p.coeff (p.natDegree - k)) := by
            rw [polyRootsComplex, ← hv]
  · have hgt : Multiset.card (polyRootsComplex p) < k := by
      rw [card_polyRootsComplex p]; omega
    rw [Multiset.esymm_of_card_lt hgt, polyTopCoeff_of_gt (Nat.lt_of_not_ge hk), mul_zero,
      zero_div, map_zero]

private theorem complex_newton_powerSum {p : ℚ[X]} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ((polyRootsComplex p).map (· ^ k)).sum =
      -(1 / algebraMap ℚ ℂ (polyTopCoeff p 0)) *
        ((∑ i ∈ Icc 1 (k - 1),
            algebraMap ℚ ℂ (polyTopCoeff p i) *
              ((polyRootsComplex p).map (· ^ (k - i))).sum) +
          (k : ℂ) * algebraMap ℚ ℂ (polyTopCoeff p k)) := by
  have hc0 : polyTopCoeff p 0 ≠ 0 := by
    rw [polyTopCoeff_zero_right]; exact leadingCoeff_ne_zero.mpr hp
  have hc0C : algebraMap ℚ ℂ (polyTopCoeff p 0) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ ℂ)).mpr hc0
  have hmul := Multiset.mul_esymm_eq_sum (polyRootsComplex p) k
  have hanti :
      ∑ a ∈ (antidiagonal k).filter (fun a ↦ a.1 < k),
        (-1 : ℂ) ^ a.1 * (polyRootsComplex p).esymm a.1 *
          ((polyRootsComplex p).map (· ^ a.2)).sum =
      ((polyRootsComplex p).map (· ^ k)).sum +
        ∑ i ∈ Icc 1 (k - 1),
          (-1 : ℂ) ^ i * (polyRootsComplex p).esymm i *
            ((polyRootsComplex p).map (· ^ (k - i))).sum := by
    have hbij :
        ∑ a ∈ (antidiagonal k).filter (fun a ↦ a.1 < k),
          (-1 : ℂ) ^ a.1 * (polyRootsComplex p).esymm a.1 *
            ((polyRootsComplex p).map (· ^ a.2)).sum =
        ∑ i ∈ range k,
          (-1 : ℂ) ^ i * (polyRootsComplex p).esymm i *
            ((polyRootsComplex p).map (· ^ (k - i))).sum := by
      refine sum_bij (fun a _ ↦ a.1) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_antidiagonal] at ha
        exact mem_range.mpr ha.2
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [mem_filter, mem_antidiagonal] at ha₁ ha₂
        ext <;> omega
      · intro i hi
        rw [mem_range] at hi
        refine ⟨(i, k - i), ?_, rfl⟩
        simp only [mem_filter, mem_antidiagonal]
        omega
      · intro a ha
        simp only [mem_filter, mem_antidiagonal] at ha
        have hb : a.2 = k - a.1 := by omega
        rw [hb]
    have hrange : range k = insert 0 (Icc 1 (k - 1)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hbij, hrange, sum_insert (by simp)]
    simp [Multiset.esymm_zero]
  rw [hanti] at hmul
  have hmul2 :
      (-1 : ℂ) ^ (k + 1) * ((k : ℂ) * (polyRootsComplex p).esymm k) *
          algebraMap ℚ ℂ (polyTopCoeff p 0) =
        (((polyRootsComplex p).map (· ^ k)).sum +
          ∑ i ∈ Icc 1 (k - 1),
            (-1 : ℂ) ^ i * (polyRootsComplex p).esymm i *
              ((polyRootsComplex p).map (· ^ (k - i))).sum) *
          algebraMap ℚ ℂ (polyTopCoeff p 0) := by
    rw [hmul, ← mul_assoc ((-1 : ℂ) ^ (k + 1)), ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have lhs_eq :
      (-1 : ℂ) ^ (k + 1) * ((k : ℂ) * (polyRootsComplex p).esymm k) *
          algebraMap ℚ ℂ (polyTopCoeff p 0) =
        -(k : ℂ) * algebraMap ℚ ℂ (polyTopCoeff p k) := by
    rw [esymm_polyRootsComplex_eq hp k, map_div₀, map_mul, map_pow, map_neg, map_one]
    field_simp [hc0C]
    rw [pow_succ, mul_assoc ((-1 : ℂ) ^ k)]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination -(k : ℂ) * (algebraMap ℚ ℂ) (polyTopCoeff p k) * hsq
  have sum_eq :
      (∑ i ∈ Icc 1 (k - 1),
          (-1 : ℂ) ^ i * (polyRootsComplex p).esymm i *
            ((polyRootsComplex p).map (· ^ (k - i))).sum) *
          algebraMap ℚ ℂ (polyTopCoeff p 0) =
        ∑ i ∈ Icc 1 (k - 1),
          algebraMap ℚ ℂ (polyTopCoeff p i) *
            ((polyRootsComplex p).map (· ^ (k - i))).sum := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [esymm_polyRootsComplex_eq hp i, map_div₀, map_mul, map_pow, map_neg, map_one]
    have hsq : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    field_simp [hc0C]
    linear_combination
      (algebraMap ℚ ℂ) (polyTopCoeff p i) * ((polyRootsComplex p).map (· ^ (k - i))).sum * hsq
  rw [lhs_eq, add_mul, sum_eq] at hmul2
  field_simp [hc0C]
  linear_combination -hmul2

private theorem exists_rat_esymmComplex {p : ℚ[X]} (hp : p ≠ 0) (k : ℕ) :
    ∃ q : ℚ, algebraMap ℚ ℂ q = (polyRootsComplex p).esymm k :=
  ⟨(-1) ^ k * polyTopCoeff p k / polyTopCoeff p 0, (esymm_polyRootsComplex_eq hp k).symm⟩

private theorem exists_rat_powerSumComplex {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ k : ℕ, ∃ q : ℚ, algebraMap ℚ ℂ q = ((polyRootsComplex p).map (· ^ k)).sum := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨(p.natDegree : ℚ), ?_⟩
      simp [card_polyRootsComplex p]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      choose f hf using fun (i : ℕ) (hi : i < k) ↦ ih i hi
      refine ⟨-(1 / polyTopCoeff p 0) *
        ((∑ i ∈ Icc 1 (k - 1),
            polyTopCoeff p i *
              if hlt : k - i < k then f (k - i) hlt else 0) +
          (k : ℚ) * polyTopCoeff p k), ?_⟩
      have hsum :
          algebraMap ℚ ℂ (∑ i ∈ Icc 1 (k - 1),
              polyTopCoeff p i * if hlt : k - i < k then f (k - i) hlt else 0) =
            ∑ i ∈ Icc 1 (k - 1),
              algebraMap ℚ ℂ (polyTopCoeff p i) *
                ((polyRootsComplex p).map (· ^ (k - i))).sum := by
        rw [map_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_Icc] at hi
        have hlt : k - i < k := by omega
        simp only [hlt, ↓reduceDIte, map_mul, hf (k - i) hlt]
      rw [complex_newton_powerSum hp hk1, map_mul, map_neg, map_div₀, map_one, map_add, hsum,
        map_mul, map_natCast]

/-- Elementary symmetric polynomial $\mathsf{e}_k(p)$ in the zeros of $p \in \mathbb{Q}[X]$
(`0` when $p = 0`). -/
noncomputable def polyEsymm (p : ℚ[X]) (k : ℕ) : ℚ :=
  if hp : p = 0 then 0 else (exists_rat_esymmComplex hp k).choose

/-- Power-sum polynomial $\mathsf{p}_k(p) = \sum_{i=1}^{\deg p} \theta_i^k$ in the zeros of
$p \in \mathbb{Q}[X]$ (`0` when $p = 0`). -/
noncomputable def polyPowerSum (p : ℚ[X]) (k : ℕ) : ℚ :=
  if hp : p = 0 then 0 else (exists_rat_powerSumComplex hp k).choose

@[simp]
theorem polyPowerSum_zero_poly (k : ℕ) : polyPowerSum 0 k = 0 := by
  simp [polyPowerSum]

private theorem algebraMap_polyEsymm_eq {p : ℚ[X]} (hp : p ≠ 0) (k : ℕ) :
    algebraMap ℚ ℂ (polyEsymm p k) = (polyRootsComplex p).esymm k := by
  simpa [polyEsymm, hp] using (exists_rat_esymmComplex hp k).choose_spec

private theorem algebraMap_polyPowerSum_eq {p : ℚ[X]} (hp : p ≠ 0) (k : ℕ) :
    algebraMap ℚ ℂ (polyPowerSum p k) = ((polyRootsComplex p).map (· ^ k)).sum := by
  simpa [polyPowerSum, hp] using (exists_rat_powerSumComplex hp k).choose_spec

/-- Vieta relation $\mathsf{e}_k(p) = (-1)^k \mathsf{c}_k(p) / \mathsf{c}_0(p)$ for $p \neq 0$. -/
theorem polyEsymm_eq_div {p : ℚ[X]} (hp : p ≠ 0) (k : ℕ) :
    polyEsymm p k = (-1) ^ k * polyTopCoeff p k / polyTopCoeff p 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [algebraMap_polyEsymm_eq hp k, esymm_polyRootsComplex_eq hp k]

@[simp]
theorem polyPowerSum_zero_right {p : ℚ[X]} (hp : p ≠ 0) :
    polyPowerSum p 0 = p.natDegree := by
  apply (algebraMap ℚ ℂ).injective
  rw [algebraMap_polyPowerSum_eq hp 0]
  simp [card_polyRootsComplex p]

/-- Newton's identity relating power sums $\mathsf{p}_k(p)$ and descending coefficients
$\mathsf{c}_i(p)$ (`\label{eqn:power_sum_elementary_symmetric_sum_relation}`). -/
theorem polyPowerSum_newton {p : ℚ[X]} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    polyPowerSum p k =
      -(1 / polyTopCoeff p 0) *
        ((∑ i ∈ Icc 1 (k - 1), polyTopCoeff p i * polyPowerSum p (k - i)) +
          (k : ℚ) * polyTopCoeff p k) := by
  apply (algebraMap ℚ ℂ).injective
  have hsum :
      algebraMap ℚ ℂ (∑ i ∈ Icc 1 (k - 1), polyTopCoeff p i * polyPowerSum p (k - i)) =
        ∑ i ∈ Icc 1 (k - 1),
          algebraMap ℚ ℂ (polyTopCoeff p i) *
            ((polyRootsComplex p).map (· ^ (k - i))).sum := by
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, algebraMap_polyPowerSum_eq hp (k - i)]
  rw [algebraMap_polyPowerSum_eq hp k, complex_newton_powerSum hp hk, map_mul, map_neg, map_div₀,
    map_one, map_add, hsum, map_mul, map_natCast]

/-- Additivity of root power sums $\mathsf{p}_k(p \cdot q) = \mathsf{p}_k(p) + \mathsf{p}_k(q)$ on
products of nonzero polynomials (`\label{eqn:powerProdSum}`). -/
theorem polyPowerSum_mul {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    polyPowerSum (p * q) k = polyPowerSum p k + polyPowerSum q k := by
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hpC : p.map (algebraMap ℚ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective |>.mpr hp
  have hqC : q.map (algebraMap ℚ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective |>.mpr hq
  apply (algebraMap ℚ ℂ).injective
  rw [map_add, algebraMap_polyPowerSum_eq hpq k, algebraMap_polyPowerSum_eq hp k,
    algebraMap_polyPowerSum_eq hq k, polyRootsComplex, Polynomial.map_mul,
    Polynomial.roots_mul (mul_ne_zero hpC hqC), Multiset.map_add, Multiset.sum_add]
  rfl

/-- Integer power sum $\mathsf{p}_k(p) \in \mathbb{Z}$ of an integer polynomial
$p \in \mathbb{Z}[X]$ whose rational power sum has denominator $1$ (`num` of `polyPowerSum`).
For monic $p \in \mathbb{Z}[X]$,
`(intPolyPowerSum p k : ℚ) = polyPowerSum (p.map (algebraMap ℤ ℚ)) k`. -/
noncomputable def intPolyPowerSum (p : ℤ[X]) (k : ℕ) : ℤ :=
  (polyPowerSum (p.map (algebraMap ℤ ℚ)) k).num

lemma intPolyPowerSum_def (p : ℤ[X]) (k : ℕ) :
    intPolyPowerSum p k = (polyPowerSum (p.map (algebraMap ℤ ℚ)) k).num := by
  rfl

theorem cast_intPolyPowerSum_monic {p : ℤ[X]} (hp : p.Monic) (k : ℕ) :
    (intPolyPowerSum p k : ℚ) = polyPowerSum (p.map (algebraMap ℤ ℚ)) k := by
  have hpQ : (p.map (algebraMap ℤ ℚ)).Monic := hp.map (algebraMap ℤ ℚ)
  have hp0 : p.map (algebraMap ℤ ℚ) ≠ 0 := hpQ.ne_zero
  suffices h : ∃ z : ℤ, polyPowerSum (p.map (algebraMap ℤ ℚ)) k = (z : ℚ) by
    rcases h with ⟨z, hz⟩
    rw [intPolyPowerSum_def, hz, Rat.num_intCast]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨(p.natDegree : ℤ), ?_⟩
      rw [polyPowerSum_zero_right hp0, hp.natDegree_map (algebraMap ℤ ℚ)]
      norm_cast
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      choose g hg using fun (i : ℕ) (hi : i < k) ↦ ih i hi
      refine ⟨-((∑ i ∈ Icc 1 (k - 1),
          polyTopCoeff p i * if hlt : k - i < k then g (k - i) hlt else 0) +
        (k : ℤ) * polyTopCoeff p k), ?_⟩
      rw [polyPowerSum_newton hp0 hk1, polyTopCoeff_monic_zero hpQ]
      have hdeg : (p.map (algebraMap ℤ ℚ)).natDegree = p.natDegree :=
        hp.natDegree_map (algebraMap ℤ ℚ)
      have hsum :
          (((∑ i ∈ Icc 1 (k - 1),
              polyTopCoeff p i * if hlt : k - i < k then g (k - i) hlt else 0) : ℤ) : ℚ) =
            ∑ i ∈ Icc 1 (k - 1),
              polyTopCoeff (p.map (algebraMap ℤ ℚ)) i *
                polyPowerSum (p.map (algebraMap ℤ ℚ)) (k - i) := by
        rw [Int.cast_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_Icc] at hi
        have hlt : k - i < k := by omega
        simp only [hlt, ↓reduceDIte, Int.cast_mul, ← hg (k - i) hlt,
          polyTopCoeff_map_of_natDegree_eq (algebraMap ℤ ℚ) p hdeg i]
        rfl
      rw [Int.cast_neg, Int.cast_add, hsum, Int.cast_mul, Int.cast_natCast,
        polyTopCoeff_map_of_natDegree_eq (algebraMap ℤ ℚ) p hdeg k]
      simp

/-- Newton's identity for monic integer polynomials $p \in \mathbb{Z}[X]$. -/
theorem intPolyPowerSum_monic_newton {p : ℤ[X]} (hp : p.Monic) {k : ℕ} (hk : 1 ≤ k) :
    intPolyPowerSum p k =
      -((∑ i ∈ Icc 1 (k - 1), polyTopCoeff p i * intPolyPowerSum p (k - i)) +
        (k : ℤ) * polyTopCoeff p k) := by
  have hpQ : (p.map (algebraMap ℤ ℚ)).Monic := hp.map (algebraMap ℤ ℚ)
  have hdeg : (p.map (algebraMap ℤ ℚ)).natDegree = p.natDegree :=
    hp.natDegree_map (algebraMap ℤ ℚ)
  apply Int.cast_injective (α := ℚ)
  have hsum :
      (((∑ i ∈ Icc 1 (k - 1), polyTopCoeff p i * intPolyPowerSum p (k - i)) : ℤ) : ℚ) =
        ∑ i ∈ Icc 1 (k - 1),
          polyTopCoeff (p.map (algebraMap ℤ ℚ)) i *
            polyPowerSum (p.map (algebraMap ℤ ℚ)) (k - i) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_mul, cast_intPolyPowerSum_monic hp (k - i),
      polyTopCoeff_map_of_natDegree_eq (algebraMap ℤ ℚ) p hdeg i]
    rfl
  rw [cast_intPolyPowerSum_monic hp k, polyPowerSum_newton hpQ.ne_zero hk,
    polyTopCoeff_monic_zero hpQ, Int.cast_neg, Int.cast_add, hsum, Int.cast_mul, Int.cast_natCast,
    polyTopCoeff_map_of_natDegree_eq (algebraMap ℤ ℚ) p hdeg k]
  simp

/-- Additivity of integer power sums on products of monic integer polynomials. -/
theorem intPolyPowerSum_monic_mul {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (k : ℕ) :
    intPolyPowerSum (p * q) k = intPolyPowerSum p k + intPolyPowerSum q k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, cast_intPolyPowerSum_monic (hp.mul hq), cast_intPolyPowerSum_monic hp,
    cast_intPolyPowerSum_monic hq, Polynomial.map_mul,
    polyPowerSum_mul (hp.map _).ne_zero (hq.map _).ne_zero]

/-- Trace of $A^k$ equals $\mathsf{p}_k(\mathrm{Char}_A)$ for all $k \in \mathbb{N}$. -/
theorem intPolyPowerSum_charpoly_eq_trace_pow {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (k : ℕ) :
    intPolyPowerSum A.charpoly k = (A ^ k).trace := by
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  apply Int.cast_injective (α := ℚ)
  apply (algebraMap ℚ ℂ).injective
  rw [cast_intPolyPowerSum_monic hmon k,
    algebraMap_polyPowerSum_eq (hmon.map (algebraMap ℤ ℚ)).ne_zero k]
  have hmap : (A.charpoly.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) =
      (A.map (algebraMap ℤ ℂ)).charpoly := by
    rw [Polynomial.map_map, ← Matrix.charpoly_map]
    rfl
  rw [polyRootsComplex, hmap]
  have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (A := A.map (algebraMap ℤ ℂ))
    (IsAlgClosed.splits _) (X ^ k : ℂ[X])
  have heval : (aeval (A.map (algebraMap ℤ ℂ)) (X ^ k : ℂ[X])).trace =
      algebraMap ℚ ℂ (((A ^ k).trace : ℤ) : ℚ) := by
    rw [map_pow, aeval_X, ← RingHom.mapMatrix_apply, ← map_pow]
    simp [Matrix.trace]
  rw [← heval, htr]
  simp

/-! ### Guarded $2$-adic valuation on $\mathbb{Q}$ and $\nu_{\min}(p)$ -/

/-- Guarded $2$-adic valuation $\nu_2(q) \in \mathbb{Z} \cup \{\infty\}$ on $\mathbb{Q}$, sending
$0 \mapsto \top$. -/
noncomputable def twoAdicValRat (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat 2 q : WithTop ℤ)

lemma twoAdicValRat_def (q : ℚ) :
    twoAdicValRat q = if q = 0 then ⊤ else (padicValRat 2 q : WithTop ℤ) := by
  rfl

@[simp]
theorem twoAdicValRat_zero : twoAdicValRat 0 = ⊤ := by
  rfl

theorem twoAdicValRat_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    twoAdicValRat q = (padicValRat 2 q : WithTop ℤ) := by
  simp [twoAdicValRat_def, hq]

@[simp]
theorem twoAdicValRat_neg (q : ℚ) : twoAdicValRat (-q) = twoAdicValRat q := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [twoAdicValRat_of_ne_zero (neg_ne_zero.mpr hq), twoAdicValRat_of_ne_zero hq,
      padicValRat.neg]

theorem twoAdicValRat_mul (q₁ q₂ : ℚ) :
    twoAdicValRat (q₁ * q₂) = twoAdicValRat q₁ + twoAdicValRat q₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h1 : q₁ = 0
  · subst h1; simp
  · by_cases h2 : q₂ = 0
    · subst h2; simp
    · rw [twoAdicValRat_of_ne_zero (mul_ne_zero h1 h2), twoAdicValRat_of_ne_zero h1,
        twoAdicValRat_of_ne_zero h2, padicValRat.mul h1 h2, WithTop.coe_add]

theorem min_le_twoAdicValRat_add (q₁ q₂ : ℚ) :
    min (twoAdicValRat q₁) (twoAdicValRat q₂) ≤ twoAdicValRat (q₁ + q₂) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h1 : q₁ = 0
  · subst h1; simp
  · by_cases h2 : q₂ = 0
    · subst h2; simp
    · by_cases h12 : q₁ + q₂ = 0
      · rw [h12, twoAdicValRat_zero]; exact le_top
      · rw [twoAdicValRat_of_ne_zero h1, twoAdicValRat_of_ne_zero h2,
          twoAdicValRat_of_ne_zero h12, ← WithTop.coe_min, WithTop.coe_le_coe]
        exact padicValRat.min_le_padicValRat_add h12

/-- Congruence $q_1 \equiv q_2 \pmod{2^m}$ on $\mathbb{Q}$ for $m \in \mathbb{Z}$, meaning
$\nu_2(q_1 - q_2) \ge m$. -/
def RatModTwoPow (q₁ q₂ : ℚ) (m : ℤ) : Prop :=
  (m : WithTop ℤ) ≤ twoAdicValRat (q₁ - q₂)

lemma ratModTwoPow_def (q₁ q₂ : ℚ) (m : ℤ) :
    RatModTwoPow q₁ q₂ m = ((m : WithTop ℤ) ≤ twoAdicValRat (q₁ - q₂)) := by
  rfl

@[simp]
theorem ratModTwoPow_refl (q : ℚ) (m : ℤ) : RatModTwoPow q q m := by
  simp [ratModTwoPow_def]

/-- Minimum $2$-adic valuation $\nu_{\min}(p) = \min_{0 \le i \le \deg p} \nu_2(\mathsf{c}_i(p))$
of the coefficients of $p \in \mathbb{Q}[X]$. -/
noncomputable def polyMinTwoVal (p : ℚ[X]) : WithTop ℤ :=
  (range (p.natDegree + 1)).inf fun i ↦ twoAdicValRat (polyTopCoeff p i)

lemma polyMinTwoVal_def (p : ℚ[X]) :
    polyMinTwoVal p =
      (range (p.natDegree + 1)).inf fun i ↦ twoAdicValRat (polyTopCoeff p i) := by
  rfl

theorem polyMinTwoVal_le_coeff (p : ℚ[X]) (i : ℕ) :
    polyMinTwoVal p ≤ twoAdicValRat (p.coeff i) := by
  by_cases hi : i ≤ p.natDegree
  · have hmem : p.natDegree - i ∈ range (p.natDegree + 1) := by
      rw [mem_range]; omega
    have hle := Finset.inf_le (f := fun j ↦ twoAdicValRat (polyTopCoeff p j)) hmem
    have hsub : p.natDegree - (p.natDegree - i) = i := by omega
    rwa [polyTopCoeff_of_le (by omega), hsub] at hle
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), twoAdicValRat_zero]
    exact le_top

end Papers.arxiv_2511_08333
