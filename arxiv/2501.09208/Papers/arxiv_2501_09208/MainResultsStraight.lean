module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.AdmissibleGeneratingFunctions
public import Papers.arxiv_2501_09208.CoeffStraight
public import Papers.arxiv_2501_09208.MainResultsSkewCumul
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Straight-Shape Enumeration Theorems (Sections 1 & 10: Theorem 1, Corollaries 2–3)

This file formalizes the refined and row-summed straight-shape enumeration results in Sections 1
and 10 of Christian Krattenthaler's *Refined enumeration of two-rowed set-valued standard tableaux
via two-coloured Motzkin paths* (`arXiv:2501.09208v2`, lines 2042–2119 and 5231–5324), combining
Lemma 8 (`TableauxMotzkin`), Proposition 9 (`AdmissibleGeneratingFunctions`), and Lemmas 12–14
(`CoeffStraight`), all under standard Lean axioms. Corollary 4 and Theorem 5 are formalized in
`Papers.arxiv_2501_09208.MainResultsStraightSpec`.

## Main declarations

* `Papers.arxiv_2501_09208.theorem1_straight_tableaux`,
  `Papers.arxiv_2501_09208.theorem1_printed_counterexample`: refined straight-shape tableau
  enumeration (repaired Theorem 1, Eq. `(1.1)`) and genuine-carrier counterexample to printed
  `(1.1)` at `(n, t, c, d, e) = (2, 1, 0, 1, 0)`.
* `Papers.arxiv_2501_09208.corollary2_straight_tableaux_shape`: enumeration by fixed straight
  shape `(e + t, e)` and total entries `n` (Corollary 2, Eq. `(1.2)`).
* `Papers.arxiv_2501_09208.sum_card_straightTableaux_row0_range_eq`,
  `Papers.arxiv_2501_09208.corollary3_straight_tableaux_row0`,
  `Papers.arxiv_2501_09208.corollary3_straight_tableaux_row0_ge_two`: cumulative enumeration
  with fixed first-row entry count `m` (Corollary 3, Eq. `(1.3)`).

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Theorem 1 (`\TA`, Eq. `(1.1)`, lines 2042–2060, 5231–5234): `theorem1_straight_tableaux`,
  `theorem1_printed_counterexample`.
* Corollary 2 (`\TB`, Eq. `(1.2)`, lines 2071–2100, 5236–5254):
  `corollary2_straight_tableaux_shape`.
* Corollary 3 (`\TC`, Eq. `(1.3)`, lines 2106–2119, 5256–5324):
  `sum_card_straightTableaux_row0_range_eq`, `corollary3_straight_tableaux_row0`,
  `corollary3_straight_tableaux_row0_ge_two`.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Private combinatorial and algebraic helpers -/

/-- Equation `(10.1)`: alternating prefix sum of binomial coefficients. -/
private theorem alt_sum_zchoose (M : ℤ) (K : ℕ) :
    ∑ L ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K - L) * zchoose M L =
      zchoose (M - 1) (K : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hneg :
        ∑ L ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K + 1 - L) * zchoose M L =
          -(∑ L ∈ Finset.range (K + 1), (-1 : ℤ) ^ (K - L) * zchoose M L) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      simp only [Finset.mem_range] at hL
      rw [show K + 1 - L = (K - L) + 1 by omega, pow_succ]
      ring
    rw [hneg, ih]
    have hp := zchoose_succ_succ (M - 1) (K : ℤ)
    rw [show M - 1 + 1 = M by omega, show (K : ℤ) + 1 = ((K + 1 : ℕ) : ℤ) by push_cast; rfl] at hp
    linarith

/-- Parity invariance of `(-1 : ℚ) ^ k` when two integer exponents differ by an even integer. -/
private theorem neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + 2 * k := by omega
  rw [ha, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul,
    show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

/-- Integer-exponent version of Chu–Vandermonde derived from `Nat.add_choose_eq`. -/
private theorem sum_range_natChoose_mul_natChoose (A B K : ℕ) :
    ∑ L ∈ Finset.range (K + 1), Nat.choose A L * Nat.choose B (K - L) =
      Nat.choose (A + B) K := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Nat.choose A i * Nat.choose B j) K]

/-- For a straight-shape tableau of shape `(e + t, e)`, row `0` has at least `e + t` entries and
row `1` has at least `e` entries. -/
private theorem straightTableau_row_bounds {e t n : ℕ}
    (T : SetValuedStandardTableau (twoRowShape e t) n) :
    e + t ≤ T.rowEntryCount 0 ∧ e ≤ T.rowEntryCount 1 ∧
      T.rowEntryCount 0 + T.rowEntryCount 1 = n := by
  have hrew : ∀ {ν₁ ν₂ : YoungDiagram} (hν : ν₁ = ν₂)
      (S : SkewSetValuedStandardTableau ν₁ (twoRowShape e t) n) (r : ℕ),
      (hν ▸ S : SkewSetValuedStandardTableau ν₂ (twoRowShape e t) n).rowEntryCount r =
        S.rowEntryCount r := by
    rintro _ _ rfl _ _; rfl
  let hcast : SkewSetValuedStandardTableau (firstRowShape 0) (twoRowShape e t) n :=
    firstRowShape_zero.symm ▸ T
  have h0 := tableauToMotzkin_umberCount hcast
  have h1 := tableauToMotzkin_denimCount hcast
  have hsum := rowEntryCount_zero_add_one_of_le_twoRowShape T
  have heq0 : hcast.rowEntryCount 0 = T.rowEntryCount 0 := hrew firstRowShape_zero.symm T 0
  have heq1 : hcast.rowEntryCount 1 = T.rowEntryCount 1 := hrew firstRowShape_zero.symm T 1
  rw [heq0] at h0
  rw [heq1] at h1
  exact ⟨by omega, by omega, hsum⟩

/-- A straight-shape tableau of shape `(t, 0)` has `0` entries in row `1`. -/
private theorem straightTableau_row1_zero_of_e_zero {t n : ℕ}
    (T : SetValuedStandardTableau (twoRowShape 0 t) n) :
    T.rowEntryCount 1 = 0 := by
  rw [SkewSetValuedStandardTableau.rowEntryCount_eq_sum_card]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have hmem := (Finset.mem_sdiff.mp c.2).1
  rw [YoungDiagram.mem_cells, mem_twoRowShape_iff] at hmem
  omega

/-- Monomial exponent `c * e₀ + d * e₁ + e * e₂` in `Fin 3 →₀ ℕ`. -/
private noncomputable def mon3 (c d e : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 c + Finsupp.single 1 d + Finsupp.single 2 e

private theorem mon3_inj {a₁ b₁ g₁ a₂ b₂ g₂ : ℕ} :
    mon3 a₁ b₁ g₁ = mon3 a₂ b₂ g₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ g₁ = g₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
    simp only [mon3, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem mvPoly_X_prod_eq_monomial (a b g : ℕ) :
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ a *
        MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ g =
      MvPolynomial.monomial (mon3 a b g) (1 : ℚ) := by
  simp only [mon3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]

private theorem coeff_mon3_mul_C (a b g c d e : ℕ) (q : ℚ) :
    (MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ g *
        MvPolynomial.C q : MvPolynomial (Fin 3) ℚ).coeff (mon3 c d e) =
      if a = c ∧ b = d ∧ g = e then q else 0 := by
  rw [mvPoly_X_prod_eq_monomial, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  simp only [mon3_inj]
  split_ifs <;> simp

/-! ### Multivariate coefficient extraction and Theorem 1 (Eq. `(1.1)`) -/

/-- Multivariate extraction of `[x^c y^d α^e z^n]` from Proposition 9 and Lemmas 12–14. -/
private theorem card_admissibleMotzkinPath_zero_eq {n t c d e : ℕ} (hn : 1 ≤ n)
    (hsum : c + d + 2 * e + t = n) :
    (Fintype.card {P : AdmissibleMotzkinPath 0 t n //
        P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} : ℚ) =
      (if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
        ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) *
          invFact ((n : ℤ) - c - d - e - 1) -
        (∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e + 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) +
        (t : ℚ) * ((n - 1).factorial : ℚ) /
          (((d : ℚ) + e) * ((n : ℚ) - c - e)) *
          invFact ((n : ℤ) - c - d - e - 1) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) := by
  classical
  let P3 := MvPolynomial (Fin 3) ℚ
  let K := FractionRing P3
  let φ : P3 →+* K := algebraMap P3 K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective P3 K
  let vx : K := φ (MvPolynomial.X 0)
  let vy : K := φ (MvPolynomial.X 1)
  let vα : K := φ (MvPolynomial.X 2)
  have hvα : vα ≠ 0 := by
    intro h0
    have hX : (MvPolynomial.X (2 : Fin 3) : P3) = 0 := hφ_inj (by simpa [vα] using h0)
    have hc := congrArg (fun p : P3 ↦ p.coeff (Finsupp.single 2 1)) hX
    simp at hc
  have hrat' : ∀ q : ℚ, (q : K) = φ (MvPolynomial.C q) := fun q ↦ by
    have h := map_ratCast (φ.comp (MvPolynomial.C : ℚ →+* P3)) q
    rw [Rat.cast_id] at h
    exact h.symm
  let A2 : ℕ × ℕ × ℕ → ℚ := fun cde ↦
    ((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2) *
      invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) *
      invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) -
    ∑ b ∈ Finset.Icc (n - cde.1 - cde.2.2 + 1) (n - cde.2.2 + 1),
      (-1 : ℚ) ^ ((n : ℤ) - b - cde.1 - cde.2.2 + 1) *
        (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
          invFact cde.2.1 * invFact ((b : ℤ) - 1 - cde.2.1) *
          invFact ((cde.2.2 : ℤ) - 1) *
          invFact ((n : ℤ) - b - cde.2.2 + 1))
  let A3 : ℕ × ℕ × ℕ → ℚ := fun cde ↦
    (t : ℚ) * ((n - 1).factorial : ℚ) /
      (((cde.2.1 : ℚ) + cde.2.2) * ((n : ℚ) - cde.1 - cde.2.2)) *
      invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) *
      invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1)
  have hlhs_K : ((admissibleMotzkinGF 0 t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (∑ P : AdmissibleMotzkinPath 0 t n,
        MvPolynomial.X 0 ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount) := by
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath]
    simp only [map_sum, map_mul, map_pow, vx, vy, vα]
  have hrhs_K : ((admissibleMotzkinGF 0 t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (MvPolynomial.X 0 ^ (n - t) * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 *
          MvPolynomial.C (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) +
        ∑ cde ∈ straightTriples n t,
          MvPolynomial.X 0 ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 * MvPolynomial.X 2 ^ cde.2.2 *
            MvPolynomial.C (A2 cde) +
        ∑ cde ∈ straightTriples n t,
          MvPolynomial.X 0 ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 * MvPolynomial.X 2 ^ cde.2.2 *
            MvPolynomial.C (A3 cde)) := by
    rw [admissibleMotzkinGF_zero_eq (Or.inr hvα) t, HahnSeries.coeff_add, HahnSeries.coeff_add]
    have h1 := coeff_U0_pow (K := K) hn t vx
    have h2 :
        (HahnSeries.C vα * (single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ (t + 2) /
          ((1 + HahnSeries.C vy * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) *
            (1 + HahnSeries.C vx * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)))).coeff (n : ℤ) =
        ∑ cde ∈ straightTriples n t,
          vx ^ cde.1 * vy ^ cde.2.1 * vα ^ cde.2.2 * (A2 cde : K) := by
      rw [mul_comm (1 + HahnSeries.C vy * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩))]
      exact coeff_straight_term2 hn t vx vy vα
    have h3 :
        (HahnSeries.C vα * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩) *
          ((single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - HahnSeries.C vx * single 1 1)) ^ t) /
          ((HahnSeries.C vy + HahnSeries.C vα * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) *
            (1 + HahnSeries.C vy * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)))).coeff (n : ℤ) =
        ∑ cde ∈ straightTriples n t,
          vx ^ cde.1 * vy ^ cde.2.1 * vα ^ cde.2.2 * (A3 cde : K) :=
      coeff_straight_term3 hn t vx vy vα (Or.inr hvα)
    rw [h1, h2, h3]
    simp only [map_add, map_sum, map_mul, map_pow, pow_zero, mul_one, ← hrat',
      Rat.cast_intCast, vx, vy, vα]
    congr 2
    ring
  have hpoly :
      (∑ P : AdmissibleMotzkinPath 0 t n,
        MvPolynomial.X 0 ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount : P3) =
      MvPolynomial.X 0 ^ (n - t) * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 *
        MvPolynomial.C (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) +
      ∑ cde ∈ straightTriples n t,
        MvPolynomial.X 0 ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 * MvPolynomial.X 2 ^ cde.2.2 *
          MvPolynomial.C (A2 cde) +
      ∑ cde ∈ straightTriples n t,
        MvPolynomial.X 0 ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 * MvPolynomial.X 2 ^ cde.2.2 *
          MvPolynomial.C (A3 cde) :=
    hφ_inj (hlhs_K.symm.trans hrhs_K)
  have hcoeff :
      (∑ P : AdmissibleMotzkinPath 0 t n,
        (MvPolynomial.X (0 : Fin 3) ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount : P3).coeff (mon3 c d e)) =
      (MvPolynomial.X (0 : Fin 3) ^ (n - t) * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 *
          MvPolynomial.C (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) : P3).coeff (mon3 c d e) +
        (∑ cde ∈ straightTriples n t,
          (MvPolynomial.X (0 : Fin 3) ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 *
            MvPolynomial.X 2 ^ cde.2.2 * MvPolynomial.C (A2 cde) : P3).coeff (mon3 c d e)) +
        (∑ cde ∈ straightTriples n t,
          (MvPolynomial.X (0 : Fin 3) ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 *
            MvPolynomial.X 2 ^ cde.2.2 * MvPolynomial.C (A3 cde) : P3).coeff (mon3 c d e)) := by
    have hc := congrArg (MvPolynomial.coeffAddMonoidHom (mon3 c d e)) hpoly
    simp only [map_add, map_sum] at hc
    exact hc
  have hlhs_c :
      (∑ P : AdmissibleMotzkinPath 0 t n,
        (MvPolynomial.X (0 : Fin 3) ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount : P3).coeff (mon3 c d e)) =
      (Fintype.card {P : AdmissibleMotzkinPath 0 t n //
        P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} : ℚ) := by
    have hterm : ∀ P : AdmissibleMotzkinPath 0 t n,
        (MvPolynomial.X (0 : Fin 3) ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount : P3).coeff (mon3 c d e) =
          if P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d then (1 : ℚ) else 0 := by
      intro P
      have h1 := coeff_mon3_mul_C P.1.umberCount P.1.denimCount P.1.downCount c d e 1
      simp only [map_one, mul_one] at h1
      rw [h1]
      exact if_congr (by tauto) rfl rfl
    simp_rw [hterm, Finset.sum_boole, Fintype.card_subtype]
  have ht1_c :
      (MvPolynomial.X (0 : Fin 3) ^ (n - t) * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 *
        MvPolynomial.C (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) : P3).coeff (mon3 c d e) =
      if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0 := by
    rw [coeff_mon3_mul_C]
    exact if_congr (by omega) rfl rfl
  have hmem : (c, d, e) ∈ straightTriples n t := mem_straightTriples.mpr hsum
  have hsum_c : ∀ f : ℕ × ℕ × ℕ → ℚ,
      (∑ cde ∈ straightTriples n t,
        (MvPolynomial.X (0 : Fin 3) ^ cde.1 * MvPolynomial.X 1 ^ cde.2.1 *
          MvPolynomial.X 2 ^ cde.2.2 * MvPolynomial.C (f cde) : P3).coeff (mon3 c d e)) =
        f (c, d, e) := fun f ↦ by
    rw [Finset.sum_eq_single (c, d, e)]
    · rw [coeff_mon3_mul_C]; simp
    · intro p _ hp
      rw [coeff_mon3_mul_C, ite_eq_right_iff]
      intro h; exact absurd (by rcases p with ⟨a, b, g⟩; simp_all) hp
    · intro hnot; exact absurd hmem hnot
  rw [hlhs_c, ht1_c, hsum_c A2, hsum_c A3] at hcoeff
  rw [hcoeff]
  dsimp only [A2, A3]
  ring

/-- **Theorem 1 (`\TA`, repaired Eq. `(1.1)`)**: number of straight-shape set-valued standard
tableaux of shape `(e + t, e)` with `c + e + t` entries in row `0` and `d + e` entries in row `1`
(where `c + d + 2 * e + t = n` and `1 ≤ n`). The leading indicator is `d = 0 ∧ e = 0` rather than
printed `e = 0`. -/
theorem theorem1_straight_tableaux {n t c d e : ℕ} (hn : 1 ≤ n)
    (hsum : c + d + 2 * e + t = n) :
    (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
        T.rowEntryCount 0 = c + e + t ∧ T.rowEntryCount 1 = d + e} : ℚ) =
      (if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
        ((n - 1).factorial : ℚ) / ((d : ℚ) + e) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) -
        ∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e - 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by
  have hcard :
      Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = c + e + t ∧ T.rowEntryCount 1 = d + e} =
        Fintype.card {P : AdmissibleMotzkinPath 0 t n //
          P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} := by
    have h8 := card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath 0 t e c d n
      (by omega)
    have hrew : ∀ {ν₁ ν₂ : YoungDiagram} (_ : ν₁ = ν₂),
        Fintype.card {T : SkewSetValuedStandardTableau ν₁ (twoRowShape e t) n //
          T.rowEntryCount 0 = c + e + t ∧ T.rowEntryCount 1 = d + e} =
        Fintype.card {T : SkewSetValuedStandardTableau ν₂ (twoRowShape e t) n //
          T.rowEntryCount 0 = c + e + t ∧ T.rowEntryCount 1 = d + e} := by
      rintro _ _ rfl; exact Fintype.card_congr (Equiv.refl _)
    rw [← hrew firstRowShape_zero]
    simpa only [add_zero] using h8
  rw [hcard, card_admissibleMotzkinPath_zero_eq hn hsum]
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · have hde_pos : (0 : ℚ) < (d : ℚ) + e := by positivity
    have hde_ne : (d : ℚ) + e ≠ 0 := ne_of_gt hde_pos
    have hnce_eq : (n : ℚ) - c - e = (d : ℚ) + e + t := by
      have hq : (c : ℚ) + d + 2 * e + t = n := by exact_mod_cast hsum
      linarith
    have hnce_ne : (n : ℚ) - c - e ≠ 0 := by rw [hnce_eq]; positivity
    have hidx : (n : ℤ) - c - d - e - 1 = (e : ℤ) + t - 1 := by omega
    have hsign :
        ∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e + 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) =
        ∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e - 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [neg_one_zpow_eq_of_even_sub (b := (n : ℤ) - b - c - e - 1)
        ⟨1, by omega⟩]
    rw [hsign, hidx]
    have hrat_comb :
        ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e) +
          (t : ℚ) * ((n - 1).factorial : ℚ) / (((d : ℚ) + e) * ((n : ℚ) - c - e)) =
        ((n - 1).factorial : ℚ) / ((d : ℚ) + e) := by
      field_simp [hde_ne, hnce_ne]
      rw [hnce_eq]
    calc
      (if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
          ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e) *
            invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) -
          (∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
            (-1 : ℚ) ^ ((n : ℤ) - b - c - e - 1) *
              (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                invFact d * invFact ((b : ℤ) - 1 - d) *
                invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) +
          (t : ℚ) * ((n - 1).factorial : ℚ) / (((d : ℚ) + e) * ((n : ℚ) - c - e)) *
            invFact ((e : ℤ) + t - 1) * invFact c * invFact d * invFact ((e : ℤ) - 1)
        = (if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
            (((n - 1).factorial : ℚ) / ((n : ℚ) - c - e) +
              (t : ℚ) * ((n - 1).factorial : ℚ) / (((d : ℚ) + e) * ((n : ℚ) - c - e))) *
              invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) -
            ∑ b ∈ Finset.Icc (n - c - e + 1) (n - e + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - c - e - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by ring
      _ = _ := by rw [hrat_comb]

/-- Genuine-carrier counterexample to printed Theorem 1 `(1.1)` at `n = 2, t = 1, c = 0, d = 1,
e = 0` (standing assumptions `1 ≤ 2` and `0 + 1 + 2 * 0 + 1 = 2`): the actual count of tableaux
with `1` entry in row `1` of shape `(1, 0)` is `0`, while printed `(1.1)` with `\chi(e = 0)` gives
`1 ≠ 0`. -/
theorem theorem1_printed_counterexample :
    (Fintype.card {T : SetValuedStandardTableau (twoRowShape 0 1) 2 //
        T.rowEntryCount 0 = 0 + 0 + 1 ∧ T.rowEntryCount 1 = 1 + 0} : ℚ) = 0 ∧
    ((if (0 : ℕ) = 0 then (zchoose ((2 : ℤ) - 1) ((1 : ℤ) - 1) : ℚ) else 0) +
      ((2 - 1).factorial : ℚ) / ((1 : ℚ) + 0) *
        invFact (0 : ℕ) * invFact (1 : ℕ) * invFact (((0 : ℕ) : ℤ) - 1) *
        invFact (((0 : ℕ) : ℤ) + (1 : ℕ) - 1) -
      ∑ b ∈ Finset.Icc (2 - 0 - 0 + 1) (2 - 0 + 1),
        (-1 : ℚ) ^ ((2 : ℤ) - b - 0 - 0 - 1) *
          (((2 : ℚ) - b) * ((2 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (1 : ℕ) * invFact ((b : ℤ) - 1 - 1) *
            invFact (((0 : ℕ) : ℤ) - 1) * invFact ((2 : ℤ) - b - 0 + 1))) = 1 ∧
    (Fintype.card {T : SetValuedStandardTableau (twoRowShape 0 1) 2 //
        T.rowEntryCount 0 = 0 + 0 + 1 ∧ T.rowEntryCount 1 = 1 + 0} : ℚ) ≠
    ((if (0 : ℕ) = 0 then (zchoose ((2 : ℤ) - 1) ((1 : ℤ) - 1) : ℚ) else 0) +
      ((2 - 1).factorial : ℚ) / ((1 : ℚ) + 0) *
        invFact (0 : ℕ) * invFact (1 : ℕ) * invFact (((0 : ℕ) : ℤ) - 1) *
        invFact (((0 : ℕ) : ℤ) + (1 : ℕ) - 1) -
      ∑ b ∈ Finset.Icc (2 - 0 - 0 + 1) (2 - 0 + 1),
        (-1 : ℚ) ^ ((2 : ℤ) - b - 0 - 0 - 1) *
          (((2 : ℚ) - b) * ((2 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (1 : ℕ) * invFact ((b : ℤ) - 1 - 1) *
            invFact (((0 : ℕ) : ℤ) - 1) * invFact ((2 : ℤ) - b - 0 + 1))) := by
  have hactual :
      (Fintype.card {T : SetValuedStandardTableau (twoRowShape 0 1) 2 //
          T.rowEntryCount 0 = 0 + 0 + 1 ∧ T.rowEntryCount 1 = 1 + 0} : ℚ) = 0 := by
    rw [theorem1_straight_tableaux (n := 2) (t := 1) (c := 0) (d := 1) (e := 0)
      (by omega) (by omega)]
    simp
  have hprinted :
      ((if (0 : ℕ) = 0 then (zchoose ((2 : ℤ) - 1) ((1 : ℤ) - 1) : ℚ) else 0) +
        ((2 - 1).factorial : ℚ) / ((1 : ℚ) + 0) *
          invFact (0 : ℕ) * invFact (1 : ℕ) * invFact (((0 : ℕ) : ℤ) - 1) *
          invFact (((0 : ℕ) : ℤ) + (1 : ℕ) - 1) -
        ∑ b ∈ Finset.Icc (2 - 0 - 0 + 1) (2 - 0 + 1),
          (-1 : ℚ) ^ ((2 : ℤ) - b - 0 - 0 - 1) *
            (((2 : ℚ) - b) * ((2 - 1).factorial : ℚ) / (b : ℚ) *
              invFact (1 : ℕ) * invFact ((b : ℤ) - 1 - 1) *
              invFact (((0 : ℕ) : ℤ) - 1) * invFact ((2 : ℤ) - b - 0 + 1))) = 1 := by
    simp
  exact ⟨hactual, hprinted, by rw [hactual, hprinted]; norm_num⟩

/-! ### Corollary 2 (Eq. `(1.2)`) -/

/-- Partition of `SetValuedStandardTableau (twoRowShape e t) n` by second-row excess `d`. -/
private theorem card_straightTableaux_eq_sum_d {n t e : ℕ} (hle : 2 * e + t ≤ n) :
    Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) =
      ∑ d ∈ Finset.range (n - 2 * e - t + 1),
        Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = (n - 2 * e - t - d) + e + t ∧ T.rowEntryCount 1 = d + e} := by
  classical
  let φ : SetValuedStandardTableau (twoRowShape e t) n ≃
      Σ d : Fin (n - 2 * e - t + 1),
        {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = (n - 2 * e - t - d.1) + e + t ∧ T.rowEntryCount 1 = d.1 + e} :=
    { toFun := fun T ↦
        have hb := straightTableau_row_bounds T
        ⟨⟨T.rowEntryCount 1 - e, by omega⟩, ⟨T, by dsimp only; omega, by dsimp only; omega⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨d, hd⟩, ⟨T, h0, h1⟩⟩ ↦ by
        have hdeq : d = T.rowEntryCount 1 - e := by dsimp only at h1; omega
        subst hdeq
        rfl }
  rw [Fintype.card_congr φ, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]

/-- **Corollary 2 (`\TB`, Eq. `(1.2)`)**: number of straight-shape set-valued standard tableaux of
shape `(e + t, e)` with `n` entries (`1 ≤ n`). -/
theorem corollary2_straight_tableaux_shape {n t e : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℚ) =
      (if e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
        ∑ d ∈ Finset.range (n - 2 * e - t + 1),
          ((n - 1).factorial : ℚ) *
            invFact ((n : ℤ) - d - 2 * e - t) * invFact d *
            invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) *
            (1 / ((d : ℚ) + e) -
              ((n : ℚ) - d - e - t - 1) / (((d : ℚ) + e + t + 1) * ((d : ℚ) + e + t))) := by
  by_cases hle : 2 * e + t ≤ n
  · rw [card_straightTableaux_eq_sum_d hle, Nat.cast_sum]
    have hstep :
        ∑ d ∈ Finset.range (n - 2 * e - t + 1),
          (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
            T.rowEntryCount 0 = (n - 2 * e - t - d) + e + t ∧
            T.rowEntryCount 1 = d + e} : ℚ) =
        ∑ d ∈ Finset.range (n - 2 * e - t + 1),
          ((if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
            ((n - 1).factorial : ℚ) / ((d : ℚ) + e) *
              invFact ((n - 2 * e - t - d : ℕ) : ℤ) * invFact d *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) -
            ∑ b ∈ Finset.Icc (n - (n - 2 * e - t - d) - e + 1) (n - e + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - (n - 2 * e - t - d : ℕ) - e - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp only [Finset.mem_range] at hd
      exact theorem1_straight_tableaux hn (by omega)
    rw [hstep]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hchi :
        (∑ d ∈ Finset.range (n - 2 * e - t + 1),
          if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) =
        if e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro d _ hd0; simp [hd0]
      · simp
    rw [hchi]
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · have hpart1 :
          (∑ d ∈ Finset.range (n - 2 * e - t + 1),
            ((n - 1).factorial : ℚ) / ((d : ℚ) + e) *
              invFact ((n - 2 * e - t - d : ℕ) : ℤ) * invFact d *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1)) =
          ∑ d ∈ Finset.range (n - 2 * e - t + 1),
            ((n - 1).factorial : ℚ) *
              invFact ((n : ℤ) - d - 2 * e - t) * invFact d *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) * (1 / ((d : ℚ) + e)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_range] at hd
        rw [show ((n - 2 * e - t - d : ℕ) : ℤ) = (n : ℤ) - d - 2 * e - t by omega]
        ring
      have hswap :
          (∑ d ∈ Finset.range (n - 2 * e - t + 1),
            ∑ b ∈ Finset.Icc (n - (n - 2 * e - t - d) - e + 1) (n - e + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - (n - 2 * e - t - d : ℕ) - e - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
          ∑ b ∈ Finset.Icc (e + t + 1) (n - e + 1),
            ∑ d ∈ Finset.range (b - e - t),
              (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by
        let F : ℕ → ℕ → ℚ := fun d b ↦
          (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))
        have h1 :
            (∑ d ∈ Finset.range (n - 2 * e - t + 1),
              ∑ b ∈ Finset.Icc (n - (n - 2 * e - t - d) - e + 1) (n - e + 1),
                (-1 : ℚ) ^ ((n : ℤ) - b - (n - 2 * e - t - d : ℕ) - e - 1) *
                  (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                    invFact d * invFact ((b : ℤ) - 1 - d) *
                    invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
            ∑ d ∈ Finset.range (n - 2 * e - t + 1),
              ∑ b ∈ Finset.Icc (e + t + 1) (n - e + 1),
                if d + e + t + 1 ≤ b then F d b else 0 := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          simp only [Finset.mem_range] at hd
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun b hb ↦ ?_
          · ext b; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          · simp only [Finset.mem_filter, Finset.mem_Icc] at hb
            dsimp only [F]
            rw [← zpow_natCast]
            congr 1
            exact neg_one_zpow_eq_of_even_sub
              ⟨(d : ℤ) + e + t - b, by omega⟩
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp only [Finset.mem_Icc] at hb
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun d _ ↦ rfl
        ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hpart2 :
          (∑ b ∈ Finset.Icc (e + t + 1) (n - e + 1),
            ∑ d ∈ Finset.range (b - e - t),
              (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
          ∑ d ∈ Finset.range (n - 2 * e - t + 1),
            ((n - 1).factorial : ℚ) *
              invFact ((n : ℤ) - d - 2 * e - t) * invFact d *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) *
              (((n : ℚ) - d - e - t - 1) / (((d : ℚ) + e + t + 1) * ((d : ℚ) + e + t))) := by
        have hinner : ∀ b ∈ Finset.Icc (e + t + 1) (n - e + 1),
            (∑ d ∈ Finset.range (b - e - t),
              (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact d * invFact ((b : ℤ) - 1 - d) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
            ((n - 1).factorial : ℚ) *
              invFact ((n : ℤ) - b - e + 1) * invFact ((b - e - t - 1 : ℕ) : ℤ) *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) *
              (((n : ℚ) - b) / ((b : ℚ) * ((b : ℚ) - 1))) := by
          intro b hb
          simp only [Finset.mem_Icc] at hb
          have hb2 : 2 ≤ b := by omega
          have hbf1 : ((b - 1).factorial : ℚ) ≠ 0 := by positivity
          have hbf2 : ((b - 2).factorial : ℚ) ≠ 0 := by positivity
          have hb1_ne : (b : ℚ) - 1 ≠ 0 := by
            have : (2 : ℚ) ≤ b := by exact_mod_cast hb2
            linarith
          have hb_ne : (b : ℚ) ≠ 0 := by positivity
          have hfac_rel : ((b - 1).factorial : ℚ) = ((b : ℚ) - 1) * ((b - 2).factorial : ℚ) := by
            have hnat : (b - 1).factorial = (b - 1) * (b - 2).factorial := by
              rw [show b - 1 = (b - 2) + 1 by omega, Nat.factorial_succ]
            have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            rw [hnat, Nat.cast_mul, hcast]
          have hpull :
              (∑ d ∈ Finset.range (b - e - t),
                (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) *
                  (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                    invFact d * invFact ((b : ℤ) - 1 - d) *
                    invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
              (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1) /
                ((b - 1).factorial : ℚ)) *
              (∑ d ∈ Finset.range ((b - e - t - 1) + 1),
                (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) * (zchoose ((b : ℤ) - 1) d : ℚ)) := by
            rw [show (b - e - t - 1) + 1 = b - e - t by omega, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have hzc := zchoose_eq_factorial_mul_invFact (a := (b : ℤ) - 1) (by omega) d
            rw [show ((b : ℤ) - 1).toNat = b - 1 by omega] at hzc
            rw [hzc]
            field_simp [hbf1]
          rw [hpull]
          have halt :
              (∑ d ∈ Finset.range ((b - e - t - 1) + 1),
                (-1 : ℚ) ^ (((b - e - t - 1) - d : ℕ)) * (zchoose ((b : ℤ) - 1) d : ℚ)) =
              (zchoose ((b : ℤ) - 2) ((b - e - t - 1 : ℕ) : ℤ) : ℚ) := by
            have h := congrArg (Int.cast (R := ℚ)) (alt_sum_zchoose ((b : ℤ) - 1) (b - e - t - 1))
            rw [show ((b : ℤ) - 1) - 1 = (b : ℤ) - 2 by omega] at h
            push_cast at h
            exact h
          rw [halt]
          have hzc2 := zchoose_eq_factorial_mul_invFact (a := (b : ℤ) - 2) (by omega)
            ((b - e - t - 1 : ℕ) : ℤ)
          rw [show ((b : ℤ) - 2).toNat = b - 2 by omega,
            show (b : ℤ) - 2 - ((b - e - t - 1 : ℕ) : ℤ) = (e : ℤ) + t - 1 by omega] at hzc2
          rw [hzc2, hfac_rel]
          field_simp [hb_ne, hb1_ne, hbf2]
        rw [Finset.sum_congr rfl hinner]
        refine Finset.sum_bij (fun b _ ↦ b - e - t - 1) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
        · intro b₁ hb₁ b₂ hb₂ h
          simp only [Finset.mem_Icc] at hb₁ hb₂; omega
        · intro d hd
          simp only [Finset.mem_range] at hd
          exact ⟨d + e + t + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          have hsub1 : (n : ℤ) - ((b - e - t - 1 : ℕ) : ℤ) - 2 * e - t =
              (n : ℤ) - b - e + 1 := by omega
          have hsub2 : ((b - e - t - 1 : ℕ) : ℚ) = (b : ℚ) - e - t - 1 := by
            have : (b - e - t - 1 : ℕ) + e + t + 1 = b := by omega
            have hq : ((b - e - t - 1 : ℕ) : ℚ) + e + t + 1 = b := by exact_mod_cast this
            linarith
          rw [hsub1, hsub2]
          ring
      rw [hpart1, hswap, hpart2, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
  · have hempty : IsEmpty (SetValuedStandardTableau (twoRowShape e t) n) :=
      ⟨fun T ↦ by have hb := straightTableau_row_bounds T; omega⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    have hsum0 :
        (∑ d ∈ Finset.range (n - 2 * e - t + 1),
          ((n - 1).factorial : ℚ) *
            invFact ((n : ℤ) - d - 2 * e - t) * invFact d *
            invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1) *
            (1 / ((d : ℚ) + e) -
              ((n : ℚ) - d - e - t - 1) / (((d : ℚ) + e + t + 1) * ((d : ℚ) + e + t)))) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [invFact_of_neg (by omega : (n : ℤ) - d - 2 * e - t < 0)]
      ring
    rw [hsum0, add_zero]
    split_ifs with he0
    · subst he0
      have htn : n < t := by omega
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega,
        zchoose_natCast_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rfl

/-! ### Corollary 3 (Eq. `(1.3)`) -/

/-- Summing straight-shape tableaux with `m` entries in row `0` over `e ∈ Finset.range (N + 1)` for
any `N ≥ n` agrees with the sum over `e ∈ Finset.range (n + 1)`. -/
theorem sum_card_straightTableaux_row0_range_eq {t n m N : ℕ} (hN : n ≤ N) :
    ∑ e ∈ Finset.range (N + 1),
        Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = m} =
      ∑ e ∈ Finset.range (n + 1),
        Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = m} := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun e he hnot ↦ ?_
  simp only [Finset.mem_range] at he hnot
  have hempty : IsEmpty (SetValuedStandardTableau (twoRowShape e t) n) := by
    have h := isEmpty_skewSetValuedStandardTableau_of_lt (f := 0) (t := t) (by omega : n < e)
    rwa [firstRowShape_zero] at h
  have : IsEmpty {T : SetValuedStandardTableau (twoRowShape e t) n // T.rowEntryCount 0 = m} :=
    ⟨fun T ↦ hempty.false T.1⟩
  exact Fintype.card_eq_zero

/-- Algebraic binomial identity at the end of Section 10's proof of Corollary 3. -/
private theorem corollary3_binom_alg {n m t : ℕ} (hmn : m < n) (hm : 1 ≤ m) :
    (zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) : ℚ) * (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 1) : ℚ) -
      (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 2) : ℚ) * (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ) =
    (t : ℚ) / ((n : ℚ) - 1) * (zchoose n m : ℚ) *
        (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) +
      (1 : ℚ) / ((n : ℚ) - 1) * (zchoose ((n : ℤ) - 1) m : ℚ) *
        (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) := by
  have hn2 : 2 ≤ n := by omega
  have hn1_ne : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    linarith
  have hZ1 : ((n : ℤ) - 1) * zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 2) =
      ((m : ℤ) - t - 1) * zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) := by
    have h := mul_zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1)
    rw [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega,
      show (m : ℤ) - t - 1 - 1 = (m : ℤ) - t - 2 by omega] at h
    exact h.symm
  have hZ2 : ((n : ℤ) - 1) * zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 1) =
      ((n : ℤ) - m + t) * zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) := by
    rw [zchoose_symm_of_nonneg (n := (n : ℤ) - 2) (by omega),
      show (n : ℤ) - 2 - ((m : ℤ) - t - 1) = (n : ℤ) - m + t - 1 by omega]
    have h := mul_zchoose ((n : ℤ) - 1) ((n : ℤ) - m + t)
    rw [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega] at h
    rw [← h, zchoose_symm_of_nonneg (n := (n : ℤ) - 1) (by omega),
      show (n : ℤ) - 1 - ((n : ℤ) - m + t) = (m : ℤ) - t - 1 by omega]
  have hZ3 : (m : ℤ) * zchoose ((n : ℤ) - 1) (m : ℤ) =
      ((n : ℤ) - m) * zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) := by
    have ha := mul_zchoose ((n : ℤ) - 1) (m : ℤ)
    have hb := mul_zchoose ((n : ℤ) - 1) ((n : ℤ) - m)
    rw [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega] at ha hb
    rw [ha, zchoose_symm_of_nonneg (n := (n : ℤ) - 1) (k := (m : ℤ) - 1) (by omega),
      show (n : ℤ) - 1 - ((m : ℤ) - 1) = (n : ℤ) - m by omega, hb,
      zchoose_symm_of_nonneg (n := (n : ℤ) - 2) (k := (n : ℤ) - m - 1) (by omega),
      show (n : ℤ) - 2 - ((n : ℤ) - m - 1) = (m : ℤ) - 1 by omega]
  have hZ4 : zchoose (n : ℤ) (m : ℤ) =
      zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) + zchoose ((n : ℤ) - 1) (m : ℤ) := by
    simpa [show (n : ℤ) - 1 + 1 = n by omega, show (m : ℤ) - 1 + 1 = m by omega] using
      zchoose_succ_succ ((n : ℤ) - 1) ((m : ℤ) - 1)
  have hQ1 := congrArg (Int.cast (R := ℚ)) hZ1
  have hQ2 := congrArg (Int.cast (R := ℚ)) hZ2
  have hQ3 := congrArg (Int.cast (R := ℚ)) hZ3
  have hQ4 := congrArg (Int.cast (R := ℚ)) hZ4
  push_cast at hQ1 hQ2 hQ3 hQ4
  apply mul_left_cancel₀ hn1_ne
  have hL :
      ((n : ℚ) - 1) *
        ((zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) : ℚ) *
          (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 1) : ℚ) -
        (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 2) : ℚ) *
          (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ)) =
      (((n : ℚ) - m + t) * (zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) : ℚ) -
        ((m : ℚ) - t - 1) * (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ)) *
        (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) := by
    linear_combination (zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) : ℚ) * hQ2 -
      (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ) * hQ1
  have hR :
      ((n : ℚ) - 1) *
        ((t : ℚ) / ((n : ℚ) - 1) * (zchoose n m : ℚ) *
          (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) +
        (1 : ℚ) / ((n : ℚ) - 1) * (zchoose ((n : ℤ) - 1) m : ℚ) *
          (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ)) =
      ((t : ℚ) * (zchoose n m : ℚ) + (zchoose ((n : ℤ) - 1) m : ℚ)) *
        (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) := by
    field_simp [hn1_ne]
  rw [hL, hR]
  congr 1
  linear_combination -hQ3 - (t : ℚ) * hQ4

/-- **Corollary 3 (`\TC`, Eq. `(1.3)`, all `n ≥ 1`, zero division by zero)**: total number of
straight-shape set-valued standard tableaux with `n` entries, row-length difference `t`, and `m`
entries in row `0`. -/
theorem corollary3_straight_tableaux_row0 {n m t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = m} : ℚ) =
      (if m = n then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
        if m < n then
          ((t : ℚ) / ((n : ℚ) - 1) * (zchoose n m : ℚ) *
              (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) +
            (1 : ℚ) / ((n : ℚ) - 1) * (zchoose ((n : ℤ) - 1) m : ℚ) *
              (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ))
        else 0 := by
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · -- Case `1 ≤ m < n` (hence `2 ≤ n`).
    simp only [ne_of_lt hmn, ↓reduceIte, hmn, zero_add]
    by_cases hmt : m ≤ t
    · have hzero :
          (∑ e ∈ Finset.range (n + 1),
            (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
              T.rowEntryCount 0 = m} : ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hempty : IsEmpty {T : SetValuedStandardTableau (twoRowShape e t) n //
            T.rowEntryCount 0 = m} := ⟨fun ⟨T, hTm⟩ ↦ by
          have hb := straightTableau_row_bounds T
          rcases eq_or_ne e 0 with rfl | he0
          · have h1 := straightTableau_row1_zero_of_e_zero T; omega
          · omega⟩
        simp [Fintype.card_eq_zero]
      rw [hzero, zchoose_of_neg (by omega : (m : ℤ) - t - 1 < 0)]
      ring
    · push Not at hmt
      -- Nonempty fibers occur only for `1 ≤ e ≤ min (m - t) (n - m)`.
      have hrestrict :
          (∑ e ∈ Finset.range (n + 1),
            (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
              T.rowEntryCount 0 = m} : ℚ)) =
          ∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
              T.rowEntryCount 0 = (m - e - t) + e + t ∧
              T.rowEntryCount 1 = (n - m - e) + e} : ℚ) := by
        have hsub : Finset.Icc 1 (min (m - t) (n - m)) ⊆ Finset.range (n + 1) := by
          intro e he; simp only [Finset.mem_Icc] at he; simp only [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun e he ↦ ?_
          simp only [Finset.mem_Icc] at he
          congr 1
          refine Fintype.card_congr
            { toFun := fun ⟨T, hTm⟩ ↦
                ⟨T, by omega, by have := (straightTableau_row_bounds T).2.2; omega⟩
              invFun := fun ⟨T, hT0, _⟩ ↦ ⟨T, by omega⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        · intro e he hnot
          simp only [Finset.mem_Icc] at hnot
          have hempty : IsEmpty {T : SetValuedStandardTableau (twoRowShape e t) n //
              T.rowEntryCount 0 = m} := ⟨fun ⟨T, hTm⟩ ↦ by
            have hb := straightTableau_row_bounds T
            rcases eq_or_ne e 0 with rfl | he0
            · have h1 := straightTableau_row1_zero_of_e_zero T; omega
            · omega⟩
          simp [Fintype.card_eq_zero]
      rw [hrestrict]
      have hT1 :
          ∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            (Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
              T.rowEntryCount 0 = (m - e - t) + e + t ∧
              T.rowEntryCount 1 = (n - m - e) + e} : ℚ) =
          (∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            ((n - 1).factorial : ℚ) / ((n : ℚ) - m) *
              invFact (m - e - t : ℕ) * invFact (n - m - e : ℕ) *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1)) -
          ∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            ∑ b ∈ Finset.Icc (n - m + t + 1) (n - 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - m + t - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact (n - m - e : ℕ) * invFact ((b : ℤ) - 1 - (n - m - e : ℕ)) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        simp only [Finset.mem_Icc] at he
        rw [theorem1_straight_tableaux hn (by omega)]
        have he0 : ¬((n - m - e = 0) ∧ e = 0) := by omega
        simp only [he0, ↓reduceIte, zero_add]
        have hde : ((n - m - e : ℕ) : ℚ) + e = (n : ℚ) - m := by
          have : (n - m - e : ℕ) + e + m = n := by omega
          have hq : ((n - m - e : ℕ) : ℚ) + e + m = n := by exact_mod_cast this
          linarith
        have hlo : n - (m - e - t) - e + 1 = n - m + t + 1 := by omega
        rw [hde, hlo]
        congr 1
        have hsub_b : Finset.Icc (n - m + t + 1) (n - e + 1) ⊆
            Finset.Icc (n - m + t + 1) n := Finset.Icc_subset_Icc_right (by omega)
        have hsub_b2 : Finset.Icc (n - m + t + 1) (n - 1) ⊆
            Finset.Icc (n - m + t + 1) n := Finset.Icc_subset_Icc_right (by omega)
        have hex1 :
            (∑ b ∈ Finset.Icc (n - m + t + 1) (n - e + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - (m - e - t : ℕ) - e - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact (n - m - e : ℕ) * invFact ((b : ℤ) - 1 - (n - m - e : ℕ)) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
            ∑ b ∈ Finset.Icc (n - m + t + 1) n,
              (-1 : ℚ) ^ ((n : ℤ) - b - m + t - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact (n - m - e : ℕ) * invFact ((b : ℤ) - 1 - (n - m - e : ℕ)) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1)) := by
          rw [← Finset.sum_subset hsub_b]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [show (n : ℤ) - b - (m - e - t : ℕ) - e - 1 = (n : ℤ) - b - m + t - 1 by omega]
          · intro b hb hnot
            simp only [Finset.mem_Icc] at hb hnot
            rw [invFact_of_neg (by omega : (n : ℤ) - b - e + 1 < 0)]
            ring
        rw [hex1, ← Finset.sum_subset hsub_b2]
        intro b hb hnot
        simp only [Finset.mem_Icc] at hb hnot
        have hbn : b = n := by omega
        subst hbn; simp
      rw [hT1]
      -- Evaluate the first sum `S₁` by Chu–Vandermonde.
      have hS1 :
          (∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            ((n - 1).factorial : ℚ) / ((n : ℚ) - m) *
              invFact (m - e - t : ℕ) * invFact (n - m - e : ℕ) *
              invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1)) =
          (zchoose ((n : ℤ) - 1) ((m : ℤ) - 1) : ℚ) *
            (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 1) : ℚ) := by
        have hnm_ne : (n : ℚ) - m ≠ 0 := by
          have : (m : ℚ) < n := by exact_mod_cast hmn
          linarith
        have hf_nm : ((n - m - 1).factorial : ℚ) ≠ 0 := by positivity
        have hf_m : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
        have hpref :
            ((n - 1).factorial : ℚ) /
              (((n : ℚ) - m) * ((n - m - 1).factorial : ℚ) * ((m - 1).factorial : ℚ)) =
            (Nat.choose (n - 1) (m - 1) : ℚ) := by
          have hfac : ((n - m).factorial : ℚ) = ((n : ℚ) - m) * ((n - m - 1).factorial : ℚ) := by
            have h1 : (n - m).factorial = (n - m) * (n - m - 1).factorial :=
              (Nat.mul_factorial_pred (by omega)).symm
            have h2 : ((n - m : ℕ) : ℚ) = (n : ℚ) - m := by
              rw [Nat.cast_sub (by omega)]
            rw [h1, Nat.cast_mul, h2]
          have hch := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ n - 1 by omega)
          rw [show n - 1 - (m - 1) = n - m by omega] at hch
          have hchq : (Nat.choose (n - 1) (m - 1) : ℚ) * ((m - 1).factorial : ℚ) *
              ((n - m).factorial : ℚ) = ((n - 1).factorial : ℚ) := by exact_mod_cast hch
          rw [hfac] at hchq
          field_simp [hnm_ne, hf_nm, hf_m]
          linarith
        have hrew :
            (∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
              ((n - 1).factorial : ℚ) / ((n : ℚ) - m) *
                invFact (m - e - t : ℕ) * invFact (n - m - e : ℕ) *
                invFact ((e : ℤ) - 1) * invFact ((e : ℤ) + t - 1)) =
            (Nat.choose (n - 1) (m - 1) : ℚ) *
              ∑ L ∈ Finset.range (m - t),
                (Nat.choose (n - m - 1) L : ℚ) * (Nat.choose (m - 1) (m - t - 1 - L) : ℚ) := by
          rw [Finset.mul_sum]
          have hsub_L : Finset.range (min (m - t) (n - m)) ⊆ Finset.range (m - t) :=
            Finset.range_mono (min_le_left _ _)
          rw [← Finset.sum_subset hsub_L]
          · refine Finset.sum_bij (fun e _ ↦ e - 1) ?_ ?_ ?_ ?_
            · intro e he; simp only [Finset.mem_Icc] at he; simp only [Finset.mem_range]; omega
            · intro e₁ he₁ e₂ he₂ h; simp only [Finset.mem_Icc] at he₁ he₂; omega
            · intro L hL
              simp only [Finset.mem_range] at hL
              exact ⟨L + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
            · intro e he
              simp only [Finset.mem_Icc] at he
              have hzc1 := zchoose_eq_factorial_mul_invFact
                (a := ((n - m - 1 : ℕ) : ℤ)) (by omega) ((e - 1 : ℕ) : ℤ)
              have hzc2 := zchoose_eq_factorial_mul_invFact
                (a := ((m - 1 : ℕ) : ℤ)) (by omega) ((m - t - 1 - (e - 1) : ℕ) : ℤ)
              simp only [zchoose_natCast_natCast, Int.toNat_natCast, Int.cast_natCast] at hzc1 hzc2
              rw [show ((n - m - 1 : ℕ) : ℤ) - ((e - 1 : ℕ) : ℤ) = ((n - m - e : ℕ) : ℤ) by
                omega] at hzc1
              rw [show ((m - 1 : ℕ) : ℤ) - ((m - t - 1 - (e - 1) : ℕ) : ℤ) =
                (e : ℤ) + t - 1 by omega] at hzc2
              rw [show ((m - t - 1 - (e - 1) : ℕ) : ℤ) = ((m - e - t : ℕ) : ℤ) by omega] at hzc2
              rw [show (e : ℤ) - 1 = ((e - 1 : ℕ) : ℤ) by omega, ← hpref, hzc1, hzc2]
              field_simp [hnm_ne, hf_nm, hf_m]
          · intro L hL hnot
            simp only [Finset.mem_range] at hL hnot
            rw [Nat.choose_eq_zero_of_lt (n := n - m - 1) (k := L) (by omega)]; simp
        rw [hrew]
        have hcv :
            (∑ L ∈ Finset.range (m - t),
              (Nat.choose (n - m - 1) L : ℚ) * (Nat.choose (m - 1) (m - t - 1 - L) : ℚ)) =
            (Nat.choose (n - 2) (m - t - 1) : ℚ) := by
          rw [show m - t = (m - t - 1) + 1 by omega]
          have h := congrArg (Nat.cast (R := ℚ))
            (sum_range_natChoose_mul_natChoose (n - m - 1) (m - 1) (m - t - 1))
          rw [show (n - m - 1) + (m - 1) = n - 2 by omega] at h
          push_cast at h
          exact h
        rw [hcv,
          show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
          show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
          show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
          show (m : ℤ) - t - 1 = ((m - t - 1 : ℕ) : ℤ) by omega,
          zchoose_natCast_natCast, zchoose_natCast_natCast]
        push_cast; rfl
      -- Evaluate the second sum `S₂` by Chu–Vandermonde and Eq. `(10.1)`.
      have hS2 :
          (∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
            ∑ b ∈ Finset.Icc (n - m + t + 1) (n - 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - m + t - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact (n - m - e : ℕ) * invFact ((b : ℤ) - 1 - (n - m - e : ℕ)) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
          (zchoose ((n : ℤ) - 2) ((m : ℤ) - t - 2) : ℚ) *
            (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ) := by
        rw [Finset.sum_comm]
        have hinner_b : ∀ b ∈ Finset.Icc (n - m + t + 1) (n - 1),
            (∑ e ∈ Finset.Icc 1 (min (m - t) (n - m)),
              (-1 : ℚ) ^ ((n : ℤ) - b - m + t - 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact (n - m - e : ℕ) * invFact ((b : ℤ) - 1 - (n - m - e : ℕ)) *
                  invFact ((e : ℤ) - 1) * invFact ((n : ℤ) - b - e + 1))) =
            (-1 : ℚ) ^ ((n : ℤ) - b - m + t - 1) *
              (Nat.choose (n - 1) b : ℚ) * (Nat.choose (n - 1) (n - m - 1) : ℚ) := by
          intro b hb
          simp only [Finset.mem_Icc] at hb
          have hb_pos : 1 ≤ b := by omega
          have hb_ne : (b : ℚ) ≠ 0 := by positivity
          have hfb1 : ((b - 1).factorial : ℚ) ≠ 0 := by positivity
          have hfnb : ((n - b).factorial : ℚ) ≠ 0 := by positivity
          have hpref_b :
              ((n : ℚ) - b) * ((n - 1).factorial : ℚ) /
                ((b : ℚ) * ((b - 1).factorial : ℚ) * ((n - b).factorial : ℚ)) =
              (Nat.choose (n - 1) b : ℚ) := by
            have hfb : (b.factorial : ℚ) = (b : ℚ) * ((b - 1).factorial : ℚ) := by
              have h1 : b.factorial = b * (b - 1).factorial :=
                (Nat.mul_factorial_pred (by omega)).symm
              exact_mod_cast h1
            have hfnb' : ((n - b).factorial : ℚ) =
                ((n : ℚ) - b) * ((n - 1 - b).factorial : ℚ) := by
              have h1 : (n - b).factorial = (n - b) * (n - 1 - b).factorial := by
                rw [show n - 1 - b = n - b - 1 by omega]
                exact (Nat.mul_factorial_pred (by omega)).symm
              have h2 : ((n - b : ℕ) : ℚ) = (n : ℚ) - b := by
                rw [Nat.cast_sub (by omega)]
              rw [h1, Nat.cast_mul, h2]
            have hnb_ne : (n : ℚ) - b ≠ 0 := by
              have : (b : ℚ) < n := by exact_mod_cast (show b < n by omega)
              linarith
            have hch := Nat.choose_mul_factorial_mul_factorial (show b ≤ n - 1 by omega)
            have hchq : (Nat.choose (n - 1) b : ℚ) * (b.factorial : ℚ) *
                ((n - 1 - b).factorial : ℚ) = ((n - 1).factorial : ℚ) := by exact_mod_cast hch
            rw [hfb] at hchq
            rw [hfnb']
            field_simp [hb_ne, hfb1, hnb_ne,
              show ((n - 1 - b).factorial : ℚ) ≠ 0 by positivity]
            linarith
          have hcv_b :
              (∑ L ∈ Finset.range (n - m),
                (Nat.choose (n - b) L : ℚ) * (Nat.choose (b - 1) (n - m - 1 - L) : ℚ)) =
              (Nat.choose (n - 1) (n - m - 1) : ℚ) := by
            rw [show n - m = (n - m - 1) + 1 by omega]
            have h := congrArg (Nat.cast (R := ℚ))
              (sum_range_natChoose_mul_natChoose (n - b) (b - 1) (n - m - 1))
            rw [show (n - b) + (b - 1) = n - 1 by omega] at h
            push_cast at h
            exact h
          rw [← hcv_b, Finset.mul_sum]
          have hsub_L : Finset.range (min (m - t) (n - m)) ⊆ Finset.range (n - m) :=
            Finset.range_mono (min_le_right _ _)
          rw [← Finset.sum_subset hsub_L]
          · refine Finset.sum_bij (fun e _ ↦ e - 1) ?_ ?_ ?_ ?_
            · intro e he; simp only [Finset.mem_Icc] at he; simp only [Finset.mem_range]; omega
            · intro e₁ he₁ e₂ he₂ h; simp only [Finset.mem_Icc] at he₁ he₂; omega
            · intro L hL
              simp only [Finset.mem_range] at hL
              exact ⟨L + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
            · intro e he
              simp only [Finset.mem_Icc] at he
              have hzc1 := zchoose_eq_factorial_mul_invFact
                (a := ((n - b : ℕ) : ℤ)) (by omega) ((e - 1 : ℕ) : ℤ)
              have hzc2 := zchoose_eq_factorial_mul_invFact
                (a := ((b - 1 : ℕ) : ℤ)) (by omega) ((n - m - 1 - (e - 1) : ℕ) : ℤ)
              simp only [zchoose_natCast_natCast, Int.toNat_natCast, Int.cast_natCast] at hzc1 hzc2
              rw [show ((n - b : ℕ) : ℤ) - ((e - 1 : ℕ) : ℤ) = (n : ℤ) - b - e + 1 by omega]
                at hzc1
              rw [show ((n - m - 1 - (e - 1) : ℕ) : ℤ) = ((n - m - e : ℕ) : ℤ) by omega,
                show ((b - 1 : ℕ) : ℤ) - ((n - m - e : ℕ) : ℤ) =
                  (b : ℤ) - 1 - ((n - m - e : ℕ) : ℤ) by omega] at hzc2
              rw [show (e : ℤ) - 1 = ((e - 1 : ℕ) : ℤ) by omega, ← hpref_b, hzc1, hzc2]
              field_simp [hb_ne, hfb1, hfnb]
          · intro L hL hnot
            simp only [Finset.mem_range] at hL hnot
            rw [Nat.choose_eq_zero_of_lt (n := n - b) (k := L) (by omega)]; simp
        rw [Finset.sum_congr rfl hinner_b, ← Finset.sum_mul]
        have hch_symm : (Nat.choose (n - 1) (n - m - 1) : ℚ) =
            (zchoose ((n : ℤ) - 1) (m : ℤ) : ℚ) := by
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
            Int.cast_natCast, show n - m - 1 = (n - 1) - m by omega,
            Nat.choose_symm (by omega)]
        rw [hch_symm]
        congr 1
        by_cases hm2 : m ≤ t + 1
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
            zchoose_of_neg (by omega : (m : ℤ) - t - 2 < 0), Int.cast_zero]
        · push Not at hm2
          have halt := congrArg (Int.cast (R := ℚ))
            (alt_sum_zchoose ((n : ℤ) - 1) (m - t - 2))
          rw [show ((n : ℤ) - 1) - 1 = (n : ℤ) - 2 by omega,
            show ((m - t - 2 : ℕ) : ℤ) = (m : ℤ) - t - 2 by omega] at halt
          push_cast at halt
          rw [← halt]
          refine Finset.sum_bij (fun b _ ↦ n - 1 - b) ?_ ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
          · intro b₁ hb₁ b₂ hb₂ h; simp only [Finset.mem_Icc] at hb₁ hb₂; omega
          · intro L hL
            simp only [Finset.mem_range] at hL
            exact ⟨n - 1 - L, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro b hb
            simp only [Finset.mem_Icc] at hb
            rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
              Int.cast_natCast, Nat.choose_symm (by omega : b ≤ n - 1), ← zpow_natCast]
            congr 1
            exact neg_one_zpow_eq_of_even_sub ⟨(n : ℤ) - b - m + t, by omega⟩
      rw [hS1, hS2]
      exact corollary3_binom_alg hmn hm
  · -- Case `m = n`.
    subst m
    simp only [↓reduceIte, lt_irrefl, add_zero]
    rw [Finset.sum_eq_single 0]
    · by_cases htn : t ≤ n
      · have hcard :
            Fintype.card {T : SetValuedStandardTableau (twoRowShape 0 t) n //
              T.rowEntryCount 0 = n} =
            Fintype.card {T : SetValuedStandardTableau (twoRowShape 0 t) n //
              T.rowEntryCount 0 = (n - t) + 0 + t ∧ T.rowEntryCount 1 = 0 + 0} :=
          Fintype.card_congr
            { toFun := fun ⟨T, h0⟩ ↦
                ⟨T, by omega, by simpa using straightTableau_row1_zero_of_e_zero T⟩
              invFun := fun ⟨T, h0, _⟩ ↦ ⟨T, by omega⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcard, theorem1_straight_tableaux (c := n - t) (d := 0) (e := 0) hn (by omega)]
        simp
      · have hempty : IsEmpty {T : SetValuedStandardTableau (twoRowShape 0 t) n //
            T.rowEntryCount 0 = n} := ⟨fun ⟨T, _⟩ ↦ by
          have hb := straightTableau_row_bounds T; omega⟩
        rw [Fintype.card_eq_zero, Nat.cast_zero,
          show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
          show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega,
          zchoose_natCast_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · intro e _ he0
      have hempty : IsEmpty {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = n} := ⟨fun ⟨T, h0⟩ ↦ by
        have hb := straightTableau_row_bounds T; omega⟩
      simp [Fintype.card_eq_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  · -- Case `n < m`.
    simp only [ne_of_gt hnm, not_lt.mpr (le_of_lt hnm), ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hempty : IsEmpty {T : SetValuedStandardTableau (twoRowShape e t) n //
        T.rowEntryCount 0 = m} := ⟨fun ⟨T, h0⟩ ↦ by
      have hb := straightTableau_row_bounds T; omega⟩
    simp [Fintype.card_eq_zero]

/-- **Corollary 3 (`\TC`, literal printed Eq. `(1.3)`, `2 ≤ n`)**: for `2 ≤ n`, the final term
vanishes automatically when `m ≥ n`, matching the printed formula verbatim without division by
zero. -/
theorem corollary3_straight_tableaux_row0_ge_two {n m t : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card {T : SetValuedStandardTableau (twoRowShape e t) n //
          T.rowEntryCount 0 = m} : ℚ) =
      (if m = n then (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) else 0) +
        (if m < n then
          (t : ℚ) / ((n : ℚ) - 1) * (zchoose n m : ℚ) *
            (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ)
         else 0) +
        (1 : ℚ) / ((n : ℚ) - 1) * (zchoose ((n : ℤ) - 1) m : ℚ) *
          (zchoose ((n : ℤ) - 1) ((m : ℤ) - t - 1) : ℚ) := by
  rw [corollary3_straight_tableaux_row0 (by omega) hm]
  by_cases hmn : m < n
  · simp only [hmn, ↓reduceIte]; ring
  · simp only [hmn, ↓reduceIte]
    have hz : zchoose ((n : ℤ) - 1) (m : ℤ) = 0 := by
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [hz]; ring

end Papers.arxiv_2501_09208
