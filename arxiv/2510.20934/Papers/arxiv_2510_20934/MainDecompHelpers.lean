module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircleExtension.Expansion
public import Papers.arxiv_2510_20934.ExceptionStructure
public import Papers.arxiv_2510_20934.QuadratureTail

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Tactic.Push

/-!
# Combinatorial, Bessel, and Fiber Helpers for Section 3 Decomposition

This module provides reusable helper lemmas for the Section 3 sextic Fourier extension proof:
lacunary index exclusions (`(a, b) ≠ (1, 2)`, `(a, b, c) ≠ (3, 2, 0)`), multiset invariance of
sextic Bessel integrals, symmetry-based reductions for `sexticF`, triple-fiber definitions,
Cauchy–Schwarz amplitude bounds, and permutation cardinality upper bounds, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_20934.pair_ne_one_two_of_mem_range_lacunary`,
  `Papers.arxiv_2510_20934.triple_ne_three_two_zero_of_mem_range_lacunary`,
  `Papers.arxiv_2510_20934.mem_of_mem_add3_of_mem_lacunarySpec`,
  `Papers.arxiv_2510_20934.add3_not_mem_lacunarySpec_of_no_cancel`.
- `Papers.arxiv_2510_20934.triple_prod_eq_of_multiset_eq`,
  `Papers.arxiv_2510_20934.besselSexticDiag_eq_of_multiset_eq`,
  `Papers.arxiv_2510_20934.abs_besselSexticIntegral_eq_diag_of_triv`,
  `Papers.arxiv_2510_20934.lt_sexticF_of_distinct`,
  `Papers.arxiv_2510_20934.mul_besselSexticDiag_le_zero_of_le_sexticF`.
- `Papers.arxiv_2510_20934.tripleFiber`, `Papers.arxiv_2510_20934.tripleDistinctSet`,
  `Papers.arxiv_2510_20934.l6Term`, `Papers.arxiv_2510_20934.diagTerm`,
  `Papers.arxiv_2510_20934.sqProd`, `Papers.arxiv_2510_20934.ampVal`,
  `Papers.arxiv_2510_20934.l6Term_le_ampVal_mul`,
  `Papers.arxiv_2510_20934.card_filter_multiset_eq_aaa_le`,
  `Papers.arxiv_2510_20934.card_filter_multiset_eq_aab_le`,
  `Papers.arxiv_2510_20934.card_filter_multiset_eq_abc_le`.

## Source correspondence

Supports `SFE.tex` (`arXiv:2510.20934v1`), Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open MeasureTheory
open scoped ComplexConjugate Pointwise

/-! ### Lacunary index exclusions and `lacunarySpec` membership lemmas -/

/-- Under `IsLacunaryThree lam`, no two elements in `Set.range lam` form `(1, 2)`. -/
theorem pair_ne_one_two_of_mem_range_lacunary {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {a b : ℕ} (ha : a ∈ Set.range lam) (hb : b ∈ Set.range lam) : (a, b) ≠ (1, 2) := by
  intro h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rcases ha with ⟨i, hi⟩
  rcases hb with ⟨j, hj⟩
  have hlam0 := (isLacunaryThree_iff.mp hlam).1
  have hi0 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this; omega
  have hij : i < j := (strictMono_of_isLacunaryThree hlam).lt_iff_lt.mp (by omega)
  have h3 := three_mul_lt_of_lt hlam hij
  omega

/-- Under `IsLacunaryThree lam`, no three elements in `Set.range lam` form `(3, 2, 0)`. -/
theorem triple_ne_three_two_zero_of_mem_range_lacunary {lam : ℕ → ℕ}
    (hlam : IsLacunaryThree lam) {a b c : ℕ} (ha : a ∈ Set.range lam)
    (hb : b ∈ Set.range lam) (_hc : c ∈ Set.range lam) : (a, b, c) ≠ (3, 2, 0) := by
  intro h
  rcases Prod.mk.inj h with ⟨rfl, hbc⟩
  obtain ⟨rfl, _⟩ := Prod.mk.inj hbc
  rcases ha with ⟨j, hj⟩
  rcases hb with ⟨i, hi⟩
  have hlam0 := (isLacunaryThree_iff.mp hlam).1
  have hi0 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this; omega
  have hij : i < j := (strictMono_of_isLacunaryThree hlam).lt_iff_lt.mp (by omega)
  have h3 := three_mul_lt_of_lt hlam hij
  omega

/-- If `S ⊆ lacunarySpec lam` and `D ∈ S + S + S` also lies in `lacunarySpec lam`, then
`D ∈ S`. -/
theorem mem_of_mem_add3_of_mem_lacunarySpec {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S : Finset ℤ} (hS : (S : Set ℤ) ⊆ lacunarySpec lam) {D : ℤ}
    (hD3 : D ∈ S + S + S) (hDA : D ∈ lacunarySpec lam) : D ∈ S := by
  rcases Finset.mem_add.mp hD3 with ⟨d₁₂, hd₁₂, t₃, ht₃, hsum3⟩
  rcases Finset.mem_add.mp hd₁₂ with ⟨t₁, ht₁, t₂, ht₂, hsum12⟩
  have hm : ({t₁, t₂, t₃} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D :=
    triple_mem_rep3_iff.mpr ⟨hS ht₁, hS ht₂, hS ht₃, by omega⟩
  rcases (isTrivialP3Point_iff.mp (isTrivialP3Point_of_mem_lacunarySpec hlam hDA)).2.2 _ hm
    with htriv
  rcases isTrivialRep3_iff.mp htriv with ⟨a, _, _, heq⟩
  have hmem : D ∈ ({t₁, t₂, t₃} : Multiset ℤ) := heq ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> assumption

/-- If `a, b, c ∈ lacunarySpec lam` have no canceling pair, their sum does not lie in
`lacunarySpec lam`. -/
theorem add3_not_mem_lacunarySpec_of_no_cancel {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {a b c : ℤ} (ha : a ∈ lacunarySpec lam) (hb : b ∈ lacunarySpec lam)
    (hc : c ∈ lacunarySpec lam) (hab : a + b ≠ 0) (hac : a + c ≠ 0) (hbc : b + c ≠ 0) :
    a + b + c ∉ lacunarySpec lam := by
  intro hmem
  have hm : ({a, b, c} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) (a + b + c) :=
    triple_mem_rep3_iff.mpr ⟨ha, hb, hc, rfl⟩
  rcases (isTrivialP3Point_iff.mp (isTrivialP3Point_of_mem_lacunarySpec hlam hmem)).2.2 _ hm
    with htriv
  rcases isTrivialRep3_iff.mp htriv with ⟨x, _, _, heq⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hcnt := congrArg (Multiset.count (0 : ℤ)) heq
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hcnt
    split_ifs at hcnt <;> omega
  · have hx : x ∈ ({a, b, c} : Multiset ℤ) := heq ▸ by simp [Multiset.insert_eq_cons]
    have hnx : -x ∈ ({a, b, c} : Multiset ℤ) := heq ▸ by simp [Multiset.insert_eq_cons]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hnx
    rcases hx with rfl | rfl | rfl <;> rcases hnx with h | h | h <;>
      exact absurd (by omega : x = 0) hx0

/-! ### Multiset invariance, Bessel integral, and `sexticF` helpers -/

/-- Multiset equality of unordered triples preserves three-factor products in a `CommMonoid`. -/
theorem triple_prod_eq_of_multiset_eq {α M : Type*} [CommMonoid M] (f : α → M)
    {t : α × α × α} {a b c : α} (ht : ({t.1, t.2.1, t.2.2} : Multiset α) = {a, b, c}) :
    f t.1 * f t.2.1 * f t.2.2 = f a * f b * f c := by
  have h := congrArg (fun m : Multiset α ↦ (m.map f).prod) ht
  simpa [Multiset.insert_eq_cons, mul_assoc] using h

/-- Multiset equality of unordered triples preserves `Real.besselSexticDiag`. -/
theorem besselSexticDiag_eq_of_multiset_eq {t : ℤ × ℤ × ℤ} {a b c : ℤ}
    (ht : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, b, c}) :
    Real.besselSexticDiag t.1 t.2.1 t.2.2 = Real.besselSexticDiag a b c := by
  simp only [Real.besselSexticDiag_def]
  congr 1
  ext r
  have h := triple_prod_eq_of_multiset_eq (fun k : ℤ ↦ Real.besselJ (k : ℝ) r ^ 2) ht
  rw [h]

/-- For two trivial representations `t ~ {D, a, -a}` and `u ~ {D, b, -b}`, the absolute value of
`Real.besselSexticIntegral` equals `Real.besselSexticDiag D a b` via `Real.besselJ_neg_int`. -/
theorem abs_besselSexticIntegral_eq_diag_of_triv {D a b : ℤ} {t u : ℤ × ℤ × ℤ}
    (ht : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {D, a, -a})
    (hu : ({u.1, u.2.1, u.2.2} : Multiset ℤ) = {D, b, -b}) :
    |Real.besselSexticIntegral t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2| =
      Real.besselSexticDiag D a b := by
  have hint : Real.besselSexticIntegral t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2 =
      ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * Real.besselSexticDiag D a b := by
    rw [Real.besselSexticIntegral_def, Real.besselSexticDiag_def, ← integral_const_mul]
    congr 1
    ext r
    have ht' := triple_prod_eq_of_multiset_eq (fun k : ℤ ↦ Real.besselJ (k : ℝ) r) ht
    have hu' := triple_prod_eq_of_multiset_eq (fun k : ℤ ↦ Real.besselJ (k : ℝ) r) hu
    have hmul : Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
          Real.besselJ (t.2.2 : ℝ) r * Real.besselJ (u.1 : ℝ) r *
          Real.besselJ (u.2.1 : ℝ) r * Real.besselJ (u.2.2 : ℝ) r * r =
        (Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r * Real.besselJ (t.2.2 : ℝ) r) *
          (Real.besselJ (u.1 : ℝ) r * Real.besselJ (u.2.1 : ℝ) r *
            Real.besselJ (u.2.2 : ℝ) r) * r := by
      ring
    rw [hmul, ht', hu', Real.besselJ_neg_int a r, Real.besselJ_neg_int b r]
    ring
  have hpow : ∀ z : ℤ, |(-1 : ℝ) ^ z| = 1 := fun z ↦ by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [hint, abs_mul, abs_mul, hpow a, hpow b, one_mul, one_mul,
    abs_of_nonneg (Real.besselSexticDiag_nonneg D a b)]

/-- Lower bound on `sexticF a b c` from an ordered bound when `a, b, c ∈ lacunarySpec lam` have
pairwise distinct absolute values. -/
theorem lt_sexticF_of_distinct {lam : ℕ → ℕ} {C : ℝ}
    (hbound : ∀ n m k : ℕ, k < m → m < n → n ∈ Set.range lam → m ∈ Set.range lam →
      k ∈ Set.range lam → C < sexticF n m k)
    {a b c : ℤ} (ha : a ∈ lacunarySpec lam) (hb : b ∈ lacunarySpec lam)
    (hc : c ∈ lacunarySpec lam) (hab : a.natAbs ≠ b.natAbs) (hac : a.natAbs ≠ c.natAbs)
    (hbc : b.natAbs ≠ c.natAbs) : C < sexticF a b c := by
  have hna := natAbs_mem_range_of_mem_lacunarySpec ha
  have hnb := natAbs_mem_range_of_mem_lacunarySpec hb
  have hnc := natAbs_mem_range_of_mem_lacunarySpec hc
  rw [← sexticF_natAbs a b c]
  rcases lt_or_gt_of_ne hab with h12 | h21 <;>
    rcases lt_or_gt_of_ne hac with h13 | h31 <;>
    rcases lt_or_gt_of_ne hbc with h23 | h32
  · rw [sexticF_comm_left_right]
    exact hbound _ _ _ h12 h23 hnc hnb hna
  · rw [sexticF_comm_left_mid, sexticF_comm_mid_right]
    exact hbound _ _ _ h13 h32 hnb hnc hna
  · omega
  · rw [sexticF_comm_left_mid]
    exact hbound _ _ _ h31 h12 hnb hna hnc
  · rw [sexticF_comm_left_right, sexticF_comm_mid_right]
    exact hbound _ _ _ h21 h13 hnc hna hnb
  · omega
  · rw [sexticF_comm_mid_right]
    exact hbound _ _ _ h23 h31 hna hnc hnb
  · exact hbound _ _ _ h32 h21 hna hnb hnc

/-- Converting a `sexticF` lower bound `C ≤ sexticF a b c` into
`C * Real.besselSexticDiag a b c ≤ Real.besselSexticDiag 0 0 0`. -/
theorem mul_besselSexticDiag_le_zero_of_le_sexticF {C : ℝ} {a b c : ℤ}
    (h : C ≤ sexticF a b c) :
    C * Real.besselSexticDiag a b c ≤ Real.besselSexticDiag 0 0 0 :=
  (mul_le_mul_of_nonneg_right h (Real.besselSexticDiag_nonneg a b c)).trans_eq
    (sexticF_mul_besselSexticDiag a b c)

/-! ### Triple fibers, sum terms, and cardinality counts -/

/-- The finite set of ordered triples `(t₁, t₂, t₃) ∈ S³` summing to `D`. -/
def tripleFiber (S : Finset ℤ) (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D)

/-- Unfolding formula for `tripleFiber`. -/
theorem tripleFiber_def (S : Finset ℤ) (D : ℤ) :
    tripleFiber S D = (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D) := by rfl

/-- Membership characterization for `tripleFiber`. -/
@[simp] theorem mem_tripleFiber {S : Finset ℤ} {D : ℤ} {t : ℤ × ℤ × ℤ} :
    t ∈ tripleFiber S D ↔ t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 + t.2.1 + t.2.2 = D := by
  simp [tripleFiber_def, Finset.mem_product, and_assoc]

/-- The finite set of ordered triples in `S³` with pairwise distinct absolute values. -/
def tripleDistinctSet (S : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t ↦
    t.1.natAbs ≠ t.2.1.natAbs ∧ t.1.natAbs ≠ t.2.2.natAbs ∧ t.2.1.natAbs ≠ t.2.2.natAbs)

/-- Unfolding formula for `tripleDistinctSet`. -/
theorem tripleDistinctSet_def (S : Finset ℤ) :
    tripleDistinctSet S = (S ×ˢ S ×ˢ S).filter (fun t ↦
      t.1.natAbs ≠ t.2.1.natAbs ∧ t.1.natAbs ≠ t.2.2.natAbs ∧ t.2.1.natAbs ≠ t.2.2.natAbs) := by
  rfl

/-- Membership characterization for `tripleDistinctSet`. -/
@[simp] theorem mem_tripleDistinctSet {S : Finset ℤ} {t : ℤ × ℤ × ℤ} :
    t ∈ tripleDistinctSet S ↔
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
        t.1.natAbs ≠ t.2.1.natAbs ∧ t.1.natAbs ≠ t.2.2.natAbs ∧ t.2.1.natAbs ≠ t.2.2.natAbs := by
  simp [tripleDistinctSet_def, Finset.mem_product, and_assoc]

/-- Pairwise sixfold sextic Bessel summation term `Re(c_t c_u^*) I(t, u)`. -/
noncomputable def l6Term (c : ℤ → ℂ) (t u : ℤ × ℤ × ℤ) : ℝ :=
  (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)).re *
    Real.besselSexticIntegral t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2

/-- Unfolding formula for `l6Term`. -/
theorem l6Term_def (c : ℤ → ℂ) :
    l6Term c = fun t u ↦
      (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)).re *
        Real.besselSexticIntegral t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2 := by rfl

/-- Application formula for `l6Term`. -/
@[simp] theorem l6Term_apply (c : ℤ → ℂ) (t u : ℤ × ℤ × ℤ) :
    l6Term c t u =
      (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)).re *
        Real.besselSexticIntegral t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2 := by rfl

/-- Diagonal sextic term `‖c t.1‖² ‖c t.2.1‖² ‖c t.2.2‖² I(t.1, t.2.1, t.2.2)`. -/
noncomputable def diagTerm (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ℝ :=
  ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 * Real.besselSexticDiag t.1 t.2.1 t.2.2

/-- Unfolding formula for `diagTerm`. -/
theorem diagTerm_def (c : ℤ → ℂ) :
    diagTerm c = fun t ↦
      ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 * Real.besselSexticDiag t.1 t.2.1 t.2.2 := by
  rfl

/-- Application formula for `diagTerm`. -/
@[simp] theorem diagTerm_apply (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    diagTerm c t =
      ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 * Real.besselSexticDiag t.1 t.2.1 t.2.2 := by
  rfl

/-- Squared coefficient triple product `‖c t.1‖² ‖c t.2.1‖² ‖c t.2.2‖²`. -/
noncomputable def sqProd (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ℝ :=
  ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2

/-- Unfolding formula for `sqProd`. -/
theorem sqProd_def (c : ℤ → ℂ) :
    sqProd c = fun t ↦ ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 := by rfl

/-- Application formula for `sqProd`. -/
@[simp] theorem sqProd_apply (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    sqProd c t = ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 := by rfl

/-- Nonnegative amplitude `‖c t.1‖ ‖c t.2.1‖ ‖c t.2.2‖ √(I(t))` used for Cauchy–Schwarz. -/
noncomputable def ampVal (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ℝ :=
  ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ * √(Real.besselSexticDiag t.1 t.2.1 t.2.2)

/-- Unfolding formula for `ampVal`. -/
theorem ampVal_def (c : ℤ → ℂ) :
    ampVal c = fun t ↦
      ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ * √(Real.besselSexticDiag t.1 t.2.1 t.2.2) := by rfl

/-- Application formula for `ampVal`. -/
@[simp] theorem ampVal_apply (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    ampVal c t =
      ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ * √(Real.besselSexticDiag t.1 t.2.1 t.2.2) := by rfl

/-- Nonnegativity of `diagTerm`. -/
theorem diagTerm_nonneg (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : 0 ≤ diagTerm c t := by
  rw [diagTerm_apply]
  exact mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _)

/-- Nonnegativity of `ampVal`. -/
theorem ampVal_nonneg (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : 0 ≤ ampVal c t := by
  rw [ampVal_apply]
  positivity

/-- Squaring `ampVal c t` recovers `diagTerm c t`. -/
theorem ampVal_sq (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ampVal c t ^ 2 = diagTerm c t := by
  rw [ampVal_apply, diagTerm_apply, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (Real.besselSexticDiag_nonneg _ _ _)]

/-- Multiset invariance of `ampVal`. -/
theorem ampVal_eq_of_multiset_eq (c : ℤ → ℂ) {t u : ℤ × ℤ × ℤ}
    (ht : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {u.1, u.2.1, u.2.2}) :
    ampVal c t = ampVal c u := by
  rw [ampVal_apply, ampVal_apply,
    triple_prod_eq_of_multiset_eq (fun k : ℤ ↦ ‖c k‖) ht,
    besselSexticDiag_eq_of_multiset_eq ht]

/-- Multiset invariance of `diagTerm`. -/
theorem diagTerm_eq_of_multiset_eq (c : ℤ → ℂ) {t u : ℤ × ℤ × ℤ}
    (ht : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {u.1, u.2.1, u.2.2}) :
    diagTerm c t = diagTerm c u := by
  rw [← ampVal_sq, ← ampVal_sq, ampVal_eq_of_multiset_eq c ht]

/-- Pointwise Cauchy–Schwarz upper bound `l6Term c t u ≤ ampVal c t * ampVal c u`. -/
theorem l6Term_le_ampVal_mul (c : ℤ → ℂ) (t u : ℤ × ℤ × ℤ) :
    l6Term c t u ≤ ampVal c t * ampVal c u := by
  rw [l6Term_apply, ampVal_apply, ampVal_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hre : |(c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)).re| ≤
      ‖c t.1‖ * ‖c t.2.1‖ * ‖c t.2.2‖ * (‖c u.1‖ * ‖c u.2.1‖ * ‖c u.2.2‖) := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj]
    ring
  have hmul := mul_le_mul hre (Real.abs_besselSexticIntegral_le t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2)
    (abs_nonneg _) (by positivity)
  exact hmul.trans_eq (by ring)

private lemma pair_multiset_eq_iff {x y u v : ℤ} :
    ({x, y} : Multiset ℤ) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have hx : x ∈ ({u, v} : Multiset ℤ) := h ▸ by simp
    have hsum := congrArg Multiset.sum h
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm x y

private lemma triple_multiset_eq_cases {x y z a b c : ℤ}
    (h : ({x, y, z} : Multiset ℤ) = {a, b, c}) :
    (x = a ∧ ((y = b ∧ z = c) ∨ (y = c ∧ z = b))) ∨
    (x = b ∧ ((y = a ∧ z = c) ∨ (y = c ∧ z = a))) ∨
    (x = c ∧ ((y = a ∧ z = b) ∨ (y = b ∧ z = a))) := by
  have hx : x ∈ ({a, b, c} : Multiset ℤ) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  have h2 : ∀ {u v : ℤ}, ({x, y, z} : Multiset ℤ) = x ::ₘ ({u, v} : Multiset ℤ) →
      (y = u ∧ z = v) ∨ (y = v ∧ z = u) := fun {u v} huv ↦
    pair_multiset_eq_iff.mp ((Multiset.cons_inj_right x).mp
      (by simpa [Multiset.insert_eq_cons] using huv))
  rcases hx with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, h2 h⟩
  · refine Or.inr (Or.inl ⟨rfl, h2 (h.trans ?_)⟩)
    ext w; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · refine Or.inr (Or.inr ⟨rfl, h2 (h.trans ?_)⟩)
    ext w; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega

/-- Exact enumeration of `tripleFiber` for a pure triple `{a, a, a}` (`card ≤ 1`). -/
theorem filter_multiset_eq_aaa_subset (T : Finset (ℤ × ℤ × ℤ)) (a : ℤ) :
    T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, a}) ⊆ {(a, a, a)} := by
  intro t ht
  have heq := (Finset.mem_filter.mp ht).2
  rcases triple_multiset_eq_cases heq with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ |
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    simp [Prod.ext_iff, h1, h2, h3]

/-- Exact enumeration of `tripleFiber` for a two-plus-one multiset `{a, a, b}` (`card ≤ 3`). -/
theorem filter_multiset_eq_aab_subset (T : Finset (ℤ × ℤ × ℤ)) (a b : ℤ) :
    T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b}) ⊆
      {(a, a, b), (a, b, a), (b, a, a)} := by
  intro t ht
  have heq := (Finset.mem_filter.mp ht).2
  rcases triple_multiset_eq_cases heq with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ |
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    simp [Prod.ext_iff, h1, h2, h3]

/-- Exact enumeration of `tripleFiber` for a distinct-element multiset `{a, b, c}` (`card ≤ 6`). -/
theorem filter_multiset_eq_abc_subset (T : Finset (ℤ × ℤ × ℤ)) (a b c : ℤ) :
    T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, b, c}) ⊆
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
  intro t ht
  have heq := (Finset.mem_filter.mp ht).2
  rcases triple_multiset_eq_cases heq with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ |
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    simp [Prod.ext_iff, h1, h2, h3]

/-- Cardinality upper bound `≤ 1` on `{a, a, a}` filters. -/
theorem card_filter_multiset_eq_aaa_le (T : Finset (ℤ × ℤ × ℤ)) (a : ℤ) :
    (T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, a})).card ≤ 1 :=
  (Finset.card_le_card (filter_multiset_eq_aaa_subset T a)).trans (by simp)

/-- Cardinality upper bound `≤ 3` on `{a, a, b}` filters. -/
theorem card_filter_multiset_eq_aab_le (T : Finset (ℤ × ℤ × ℤ)) (a b : ℤ) :
    (T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b})).card ≤ 3 :=
  (Finset.card_le_card (filter_multiset_eq_aab_subset T a b)).trans Finset.card_le_three

/-- Cardinality upper bound `≤ 6` on `{a, b, c}` filters. -/
theorem card_filter_multiset_eq_abc_le (T : Finset (ℤ × ℤ × ℤ)) (a b c : ℤ) :
    (T.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, b, c})).card ≤ 6 :=
  (Finset.card_le_card (filter_multiset_eq_abc_subset T a b c)).trans <| by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ Finset.card_le_three

end Papers.arxiv_2510_20934
