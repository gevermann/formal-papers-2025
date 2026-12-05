module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.Defs
public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.TypeDBijection
public import Papers.arxiv_2509_02043.TypeBBasic
public import Papers.arxiv_2509_02043.TypeBFlat
public import Papers.arxiv_2509_02043.TypeBDiff
public import Papers.arxiv_2509_02043.TypeBDiffOne
public import Papers.arxiv_2509_02043.TypeBSumZero
public import Papers.arxiv_2509_02043.TypeBSumOne

import Mathlib.Tactic.Ring

/-!
# Characteristic Quasi-Polynomials of Type D Shi Arrangement and Its Restrictions

Formalizes the characteristic quasi-polynomial of the type `D` Shi arrangement `D_m`
(Theorem 1.2(2) / `eq:typeD_Shi` and Theorem 3.1), mod-`q` disjointness of parallel hyperplanes
in `D_m`, and the characteristic quasi-polynomials of all four single-hyperplane restrictions and
deletions of `D_m` (Theorems 1.7, 3.2, 3.3, 3.4, and 3.6) from Akihiro Higashitani, Masato
Konoike, Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of
Shi arrangements of type C and type D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.disjoint_modHyperplaneSet_of_isParallel_shiTypeD`: mod-`q`
  disjointness of parallel hyperplanes in `D_m` for `q ≥ 2`.
- `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD_of_pos`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD`: characteristic quasi-polynomial of `D_m`
  (Theorem 3.1 and Theorem 1.2(2)).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeD_sumHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD_erase_sumHyp_zero`: restriction and deletion
  on `{x_i + x_j = 0}` (Theorem 3.2).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeD_diffHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD_erase_diffHyp_one`: restriction and deletion
  on `{x_i - x_j = 1}` (Theorem 3.3).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeD_diffHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD_erase_diffHyp_zero`: restriction and deletion
  on `{x_i - x_j = 0}` (Theorem 3.4).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeD_sumHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeD_erase_sumHyp_one`: restriction and deletion
  on `{x_i + x_j = 1}` (Theorem 3.6).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeD_main`: combined Theorem 1.7 summary for
  all four restriction types of `D_m`.

## Source correspondence

- `main.tex` lines 133–141: `charQuasiPoly_shiTypeD`.
- `main.tex` lines 241–266:
  `resCharQuasiPoly_shiTypeD_main`.
- `main.tex` lines 1048–1054:
  `charQuasiPoly_shiTypeD_of_pos`.
- `main.tex` lines 1157–1167:
  `resCharQuasiPoly_shiTypeD_sumHyp_zero`, `charQuasiPoly_shiTypeD_erase_sumHyp_zero`.
- `main.tex` lines 1253–1259:
  `resCharQuasiPoly_shiTypeD_diffHyp_one`, `charQuasiPoly_shiTypeD_erase_diffHyp_one`.
- `main.tex` lines 1289–1301:
  `resCharQuasiPoly_shiTypeD_diffHyp_zero`, `charQuasiPoly_shiTypeD_erase_diffHyp_zero`.
- `main.tex` lines 1472–1485:
  `resCharQuasiPoly_shiTypeD_sumHyp_one`, `charQuasiPoly_shiTypeD_erase_sumHyp_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

/-! ### 1. Parallel pairs and characteristic quasi-polynomial of `D_m` -/

private lemma odd_add_two_iff (q : ℕ) : Odd (q + 2) ↔ Odd q := by
  simp [Nat.odd_iff]

/-- Parallel hyperplanes in `shiTypeD m` have disjoint mod-`q` loci for every `q ≥ 2`. -/
theorem disjoint_modHyperplaneSet_of_isParallel_shiTypeD {m q : ℕ}
    {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hpar : H.IsParallel H') (hq : 2 ≤ q) :
    Disjoint (modHyperplaneSet H q) (modHyperplaneSet H' q) :=
  disjoint_modHyperplaneSet_of_isParallel_shiTypeC
    (shiTypeD_subset_shiTypeC m hH) (shiTypeD_subset_shiTypeC m hH') hpar hq

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement `D_m` for `m ≥ 1` and
`q ≥ 2 m - 1` (Theorem 3.1): `|M((D_m)_q)| = (q + 2 - 2 m)^m`. -/
theorem charQuasiPoly_shiTypeD_of_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 2 * m - 1 ≤ q) :
    charQuasiPoly (shiTypeD m) q = (q + 2 - 2 * m) ^ m := by
  have hq0 : 0 < q := by omega
  have hqb : 2 * m + 1 ≤ q + 2 := by omega
  rw [charQuasiPoly_shiTypeD_eq_shiTypeB_add_two m hq0, charQuasiPoly_shiTypeB hqb]

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement `D_m` for all `m : ℕ`,
`q ≥ 2 m`, and `q > 0` (Theorem 1.2(2), `eq:typeD_Shi`): `|M((D_m)_q)| = (q - 2 m + 2)^m`. -/
theorem charQuasiPoly_shiTypeD {m q : ℕ} (hq : 2 * m ≤ q) (hq0 : 0 < q) :
    charQuasiPoly (shiTypeD m) q = (q - 2 * m + 2) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [charQuasiPoly_shiTypeD_eq_shiTypeB_add_two 0 hq0,
      charQuasiPoly_shiTypeB (m := 0) (q := q + 2) (by omega), pow_zero, pow_zero]
  · rw [charQuasiPoly_shiTypeD_of_pos hm (by omega), show q + 2 - 2 * m = q - 2 * m + 2 by omega]

/-! ### 2. Restriction and deletion on `{x_i + x_j = 0}` (Theorem 3.2) -/

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement restricted to
`{x_i + x_j = 0}` for `i < j` and `q ≥ 2 m` (Theorem 3.2). -/
theorem resCharQuasiPoly_shiTypeD_sumHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m ≤ q) :
    resCharQuasiPoly (shiTypeD m) (sumHyp i j 0) q =
      if Odd q then
        if i.1 = 0 then
          (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - 1)
        else
          (q - 2 * m + 2) ^ (m - (j.1 + 1)) * (q - 2 * m + 3) ^ (j.1 - i.1) *
            ((q - 2 * m + 4) ^ i.1 - (q - 2 * m + 3) ^ (i.1 - 1))
      else
        (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 4) ^ i.1 := by
  have hq0 : 0 < q := by have := j.2; omega
  rw [resCharQuasiPoly_shiTypeD_sumHyp_zero_eq hij hq0,
    resCharQuasiPoly_shiTypeB_sumHyp_zero i j hij (by omega)]
  simp only [odd_add_two_iff, show q + 2 - 2 * m = q - 2 * m + 2 by omega,
    show q - 2 * m + 2 + 1 = q - 2 * m + 3 by omega,
    show q - 2 * m + 2 + 2 = q - 2 * m + 4 by omega]

/-- Characteristic quasi-polynomial of the deletion `D_m \ {x_i + x_j = 0}` for `i < j` and
`q ≥ 2 m` (Theorem 3.2 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeD_erase_sumHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m ≤ q) :
    charQuasiPoly ((shiTypeD m).erase (sumHyp i j 0)) q =
      (q - 2 * m + 2) ^ m +
        if Odd q then
          if i.1 = 0 then
            (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - 1)
          else
            (q - 2 * m + 2) ^ (m - (j.1 + 1)) * (q - 2 * m + 3) ^ (j.1 - i.1) *
              ((q - 2 * m + 4) ^ i.1 - (q - 2 * m + 3) ^ (i.1 - 1))
        else
          (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 4) ^ i.1 := by
  have hmem : sumHyp i j 0 ∈ shiTypeD m :=
    mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hmem hH' hne) hq0,
    charQuasiPoly_shiTypeD hq hq0, resCharQuasiPoly_shiTypeD_sumHyp_zero i j hij hq]

/-! ### 3. Restriction and deletion on `{x_i - x_j = 1}` (Theorem 3.3) -/

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement restricted to
`{x_i - x_j = 1}` for `i < j` and `q ≥ 2 m` (Theorem 3.3). -/
theorem resCharQuasiPoly_shiTypeD_diffHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m ≤ q) :
    resCharQuasiPoly (shiTypeD m) (diffHyp i j 1) q =
      (q - 2 * m + 2) ^ (m + i.1 - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) := by
  have hq0 : 0 < q := by have := j.2; omega
  rw [resCharQuasiPoly_shiTypeD_diffHyp_one_eq hij hq0,
    resCharQuasiPoly_shiTypeB_diffHyp_one i j hij (by omega),
    show q + 2 - 2 * m = q - 2 * m + 2 by omega,
    show q - 2 * m + 2 + 1 = q - 2 * m + 3 by omega]

/-- Characteristic quasi-polynomial of the deletion `D_m \ {x_i - x_j = 1}` for `i < j` and
`q ≥ 2 m` (Theorem 3.3 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeD_erase_diffHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m ≤ q) :
    charQuasiPoly ((shiTypeD m).erase (diffHyp i j 1)) q =
      (q - 2 * m + 2) ^ m +
        (q - 2 * m + 2) ^ (m + i.1 - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) := by
  have hmem : diffHyp i j 1 ∈ shiTypeD m :=
    mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hmem hH' hne) hq0,
    charQuasiPoly_shiTypeD hq hq0, resCharQuasiPoly_shiTypeD_diffHyp_one i j hij hq]

/-! ### 4. Restriction and deletion on `{x_i - x_j = 0}` (Theorem 3.4) -/

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement restricted to
`{x_i - x_j = 0}` for `i < j` and `q ≥ 2 m` (Theorem 3.4). -/
theorem resCharQuasiPoly_shiTypeD_diffHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m ≤ q) :
    resCharQuasiPoly (shiTypeD m) (diffHyp i j 0) q =
      if Odd q then
        (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ (m - (j.1 + 1)) *
            ((q - 2 * m + 4) ^ (i.1 + 1) - (q - 2 * m + 3) ^ i.1) -
          (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1
      else
        (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ i.1 *
            ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
          (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1 := by
  have hq0 : 0 < q := by have := j.2; omega
  have hadd := resCharQuasiPoly_shiTypeD_diffHyp_zero_add_flatRes hij hq0
  rw [resCharQuasiPoly_shiTypeB_diffHyp_zero i j hij (by omega),
    flatResCharQuasiPoly_shiDiffZeroNegOneFlat i j hij (by omega)] at hadd
  simp only [odd_add_two_iff, show q + 2 - 2 * m = q - 2 * m + 2 by omega,
    show q - 2 * m + 2 + 1 = q - 2 * m + 3 by omega,
    show q - 2 * m + 2 + 2 = q - 2 * m + 4 by omega] at hadd
  have hsub := Nat.eq_sub_of_add_eq hadd
  by_cases ho : Odd q
  · simp only [ho, ↓reduceIte] at hsub ⊢
    exact hsub
  · simp only [ho, ↓reduceIte] at hsub ⊢
    exact hsub

/-- Characteristic quasi-polynomial of the deletion `D_m \ {x_i - x_j = 0}` for `i < j` and
`q ≥ 2 m` (Theorem 3.4 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeD_erase_diffHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m ≤ q) :
    charQuasiPoly ((shiTypeD m).erase (diffHyp i j 0)) q =
      (q - 2 * m + 2) ^ m +
        if Odd q then
          (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ (m - (j.1 + 1)) *
              ((q - 2 * m + 4) ^ (i.1 + 1) - (q - 2 * m + 3) ^ i.1) -
            (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1
        else
          (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ i.1 *
              ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
            (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1 := by
  have hmem : diffHyp i j 0 ∈ shiTypeD m := mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hmem hH' hne) hq0,
    charQuasiPoly_shiTypeD hq hq0, resCharQuasiPoly_shiTypeD_diffHyp_zero i j hij hq]

/-! ### 5. Restriction and deletion on `{x_i + x_j = 1}` (Theorem 3.6) -/

/-- Characteristic quasi-polynomial of the type `D` Shi arrangement restricted to
`{x_i + x_j = 1}` for `i < j` and `q ≥ 2 m` (Theorem 3.6). -/
theorem resCharQuasiPoly_shiTypeD_sumHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m ≤ q) :
    resCharQuasiPoly (shiTypeD m) (sumHyp i j 1) q =
      if Odd q then
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1) *
            (q - 2 * m + 4) ^ (m - (j.1 + 1)) -
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2))
      else
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
            ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2)) := by
  have hq0 : 0 < q := by have := j.2; omega
  have hadd := resCharQuasiPoly_shiTypeD_sumHyp_one_add_flatRes hij hq0
  rw [resCharQuasiPoly_shiTypeB_sumHyp_one i j hij (by omega),
    flatResCharQuasiPoly_shiSumOneNegOneFlat i j hij (by omega)] at hadd
  simp only [odd_add_two_iff, show q + 2 - 2 * m = q - 2 * m + 2 by omega,
    show q - 2 * m + 2 + 1 = q - 2 * m + 3 by omega,
    show q - 2 * m + 2 + 2 = q - 2 * m + 4 by omega] at hadd
  have hsub := Nat.eq_sub_of_add_eq hadd
  by_cases ho : Odd q
  · simp only [ho, ↓reduceIte] at hsub ⊢
    exact hsub
  · simp only [ho, ↓reduceIte] at hsub ⊢
    exact hsub

/-- Characteristic quasi-polynomial of the deletion `D_m \ {x_i + x_j = 1}` for `i < j` and
`q ≥ 2 m` (Theorem 3.6 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeD_erase_sumHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m ≤ q) :
    charQuasiPoly ((shiTypeD m).erase (sumHyp i j 1)) q =
      (q - 2 * m + 2) ^ m +
        if Odd q then
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1) *
              (q - 2 * m + 4) ^ (m - (j.1 + 1)) -
            (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2))
        else
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
              ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
            (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2)) := by
  have hmem : sumHyp i j 1 ∈ shiTypeD m :=
    mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hmem hH' hne) hq0,
    charQuasiPoly_shiTypeD hq hq0, resCharQuasiPoly_shiTypeD_sumHyp_one i j hij hq]

/-! ### 6. Combined main restriction theorem for type D (Theorem 1.7) -/

/-- All four hyperplane-restriction characteristic quasi-polynomials of the type `D` Shi
arrangement `D_m` for `i < j` and `q ≥ 2 m` (Theorem 1.7). -/
theorem resCharQuasiPoly_shiTypeD_main {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m ≤ q) :
    resCharQuasiPoly (shiTypeD m) (diffHyp i j 0) q =
        (if Odd q then
          (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ (m - (j.1 + 1)) *
              ((q - 2 * m + 4) ^ (i.1 + 1) - (q - 2 * m + 3) ^ i.1) -
            (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1
        else
          (q - 2 * m + 3) ^ (j.1 - i.1 - 1) * (q - 2 * m + 4) ^ i.1 *
              ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
            (q - 2 * m + 3) ^ (m - (i.1 + 2)) * (q - 2 * m + 4) ^ i.1) ∧
    resCharQuasiPoly (shiTypeD m) (diffHyp i j 1) q =
        (q - 2 * m + 2) ^ (m + i.1 - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) ∧
    resCharQuasiPoly (shiTypeD m) (sumHyp i j 0) q =
        (if Odd q then
          if i.1 = 0 then
            (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - 1)
          else
            (q - 2 * m + 2) ^ (m - (j.1 + 1)) * (q - 2 * m + 3) ^ (j.1 - i.1) *
              ((q - 2 * m + 4) ^ i.1 - (q - 2 * m + 3) ^ (i.1 - 1))
        else
          (q - 2 * m + 2) ^ (m - j.1) * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 4) ^ i.1) ∧
    resCharQuasiPoly (shiTypeD m) (sumHyp i j 1) q =
        (if Odd q then
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1) *
              (q - 2 * m + 4) ^ (m - (j.1 + 1)) -
            (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2))
        else
          (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (j.1 - i.1 - 1) *
              ((q - 2 * m + 4) ^ (m - j.1) - (q - 2 * m + 3) ^ (m - (j.1 + 1))) -
            (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 3) ^ (m - (i.1 + 2))) :=
  ⟨resCharQuasiPoly_shiTypeD_diffHyp_zero i j hij hq,
   resCharQuasiPoly_shiTypeD_diffHyp_one i j hij hq,
   resCharQuasiPoly_shiTypeD_sumHyp_zero i j hij hq,
   resCharQuasiPoly_shiTypeD_sumHyp_one i j hij hq⟩

end Papers.arxiv_2509_02043
