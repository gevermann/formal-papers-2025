module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Igor Pontes Duff, Pawan
   Goyal, Peter Benner, "On the representation of energy-preserving quadratic operators with
   application to Operator Inference", arXiv:2503.10824, https://arxiv.org/abs/2503.10824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_10824.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Block Representation of Energy-Preserving Quadratic Operators

This module formalizes Theorem 1, constructive Algorithm 1,
the alternative row-wise skew-symmetric representation (`\eqref{fact2}`), and the concrete
three-dimensional example (`\label{fig:sub1}`–`\label{fig:subfinal}`) from Gkimisis et al.
(`arXiv:2503.10824`, Sections 2–3), proved under standard Lean axioms.

## Main declarations

- `skewReprOfFree`: constructive Algorithm 1 mapping a quadratic operator
  `H : Matrix (Fin n) (Fin n × Fin n) R` and free parameters `c : FreeTriple n → R` to an
  equivalent operator `H'` with skew-symmetric sub-matrices.
- `skewReprOfFree_hasSkewSymmetricBlocks`: proof that `skewReprOfFree H c` has skew-symmetric
  sub-matrices (`\eqref{skew1}`).
- `skewReprOfFree_isQuadEquiv`: proof that `IsQuadEquiv H (skewReprOfFree H c)` whenever
  `IsCyclicSumZero H` over a commutative domain with `6 ≠ 0`.
- `skewReprOfFree_leftInverse` and `skewReprOfFree_bijective`: exact bijection between
  `FreeTriple n → R` and `{H' // HasSkewSymmetricBlocks H' ∧ IsQuadEquiv H H'}`, showing that
  `Nat.choose n 3 = n³/6 - n²/2 + n/3` entries are freely selectable and that the representation
  is unique for `n ≤ 2` (`unique_skewSymmetricBlocks_representation_of_le_two`).
- `exists_skewSymmetricBlocks_representation`: Theorem 1, establishing that
  every energy-preserving quadratic operator admits a quadratically equivalent representation
  with skew-symmetric sub-matrices.
- `rowSkewReprOfFree` and `exists_rowSkewSymmetricBlocks_representation`: parameterized family
  and existence of the alternative row-wise skew-symmetric representation (`\eqref{fact2}`).
- `fig1SampleH`: concrete `n = 3` non-skew-symmetric energy-preserving witness illustrating
  Algorithm 1 with free entry `3.1` at `\tilde{h}_{2_{3,1}}` (`H' 2 (1, 0)`).

## Source correspondence

- `example.tex` (`arXiv:2503.10824`), Section 2,
  Theorem 1 (`\label{theor1}`, lines 150–212), row-wise skew-symmetry (`\eqref{fact2}`, lines
  215–222), Section 3, Algorithm 1 (`\label{alg:cap}`, lines 230–244), and
  Figure 1 (`\label{fig:sub1}`–`\label{fig:subfinal}`, lines 248–289).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_10824

section Algorithm1

variable {n : ℕ} {R : Type*}

/-- Constructive Algorithm 1: given `H : Matrix (Fin n) (Fin n × Fin n) R`
and free parameters `c : FreeTriple n → R`, constructs `H' : Matrix (Fin n) (Fin n × Fin n) R`
with skew-symmetric sub-matrices (`H'ᵢᵀ = -H'ᵢ`) that is quadratically equivalent to `H`
whenever `IsCyclicSumZero H`. -/
@[expose] def skewReprOfFree [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) : Matrix (Fin n) (Fin n × Fin n) R :=
  Matrix.of fun k p ↦
    if p.2 = k then 0
    else if p.1 = p.2 then H k (p.1, p.1)
    else if p.1 = k then -H p.2 (k, k)
    else if h1 : p.2 < p.1 ∧ p.1 < k then
      c ⟨(p.2, p.1, k), h1.1, h1.2⟩
    else if h2 : k < p.1 ∧ p.1 < p.2 then
      -c ⟨(k, p.1, p.2), h2.1, h2.2⟩
    else if h3 : p.1 < p.2 ∧ p.2 < k then
      H k (p.1, p.2) + H k (p.2, p.1) - c ⟨(p.1, p.2, k), h3.1, h3.2⟩
    else if h4 : p.1 < k ∧ k < p.2 then
      -(H p.2 (p.1, k) + H p.2 (k, p.1)) + c ⟨(p.1, k, p.2), h4.1, h4.2⟩
    else if h5 : k < p.2 ∧ p.2 < p.1 then
      H k (p.1, p.2) + H k (p.2, p.1) + c ⟨(k, p.2, p.1), h5.1, h5.2⟩
    else if h6 : p.2 < k ∧ k < p.1 then
      -(H p.2 (p.1, k) + H p.2 (k, p.1)) - c ⟨(p.2, k, p.1), h6.1, h6.2⟩
    else 0

/-- Definitional unfolding of `skewReprOfFree`. -/
theorem skewReprOfFree_def [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) :
    skewReprOfFree H c = Matrix.of fun k p ↦
      if p.2 = k then 0
      else if p.1 = p.2 then H k (p.1, p.1)
      else if p.1 = k then -H p.2 (k, k)
      else if h1 : p.2 < p.1 ∧ p.1 < k then
        c ⟨(p.2, p.1, k), h1.1, h1.2⟩
      else if h2 : k < p.1 ∧ p.1 < p.2 then
        -c ⟨(k, p.1, p.2), h2.1, h2.2⟩
      else if h3 : p.1 < p.2 ∧ p.2 < k then
        H k (p.1, p.2) + H k (p.2, p.1) - c ⟨(p.1, p.2, k), h3.1, h3.2⟩
      else if h4 : p.1 < k ∧ k < p.2 then
        -(H p.2 (p.1, k) + H p.2 (k, p.1)) + c ⟨(p.1, k, p.2), h4.1, h4.2⟩
      else if h5 : k < p.2 ∧ p.2 < p.1 then
        H k (p.1, p.2) + H k (p.2, p.1) + c ⟨(k, p.2, p.1), h5.1, h5.2⟩
      else if h6 : p.2 < k ∧ k < p.1 then
        -(H p.2 (p.1, k) + H p.2 (k, p.1)) - c ⟨(p.2, k, p.1), h6.1, h6.2⟩
      else 0 :=
  rfl

/-- Step 1 of Algorithm 1: diagonal entries of each sub-matrix `H'ᵢ` are zero. -/
@[simp]
theorem skewReprOfFree_apply_diag [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) (i k : Fin n) :
    skewReprOfFree H c k (i, k) = 0 := by
  simp [skewReprOfFree]

/-- Step 2a / `\eqref{dualp1}`: off-diagonal entries `H' k (j, j)` with `j ≠ k` equal
`H k (j, j)`. -/
theorem skewReprOfFree_apply_eq_left [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {j k : Fin n} (hjk : j ≠ k) :
    skewReprOfFree H c k (j, j) = H k (j, j) := by
  simp [skewReprOfFree, hjk]

/-- Step 2b / `\eqref{dualp2}`: off-diagonal entries `H' k (k, j)` with `j ≠ k` equal
`-H j (k, k)`. -/
theorem skewReprOfFree_apply_eq_right [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {j k : Fin n} (hjk : j ≠ k) :
    skewReprOfFree H c k (k, j) = -H j (k, k) := by
  simp [skewReprOfFree, hjk, Ne.symm hjk]

/-- Step 4 of Algorithm 1: for `t = (a, b, c)` with `a < b < c`, the freely chosen entry
`H' c (b, a)` equals `c t`. -/
@[simp]
theorem skewReprOfFree_apply_freeTriple [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) (t : FreeTriple n) :
    skewReprOfFree H c t.1.2.2 (t.1.2.1, t.1.1) = c t := by
  rcases t with ⟨⟨a, b, d⟩, hab, hbd⟩
  have hab' : a < b := hab
  have hbd' : b < d := hbd
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Skew-symmetric counterpart of Step 4: for `k < i < j`, `H' k (i, j) = -c ⟨(k, i, j), ...⟩`. -/
theorem skewReprOfFree_apply_kij [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {i j k : Fin n} (hki : k < i) (hij : i < j) :
    skewReprOfFree H c k (i, j) = -c ⟨(k, i, j), hki, hij⟩ := by
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Step 5 (`\eqref{dualp4}`) for `i < j < k`:
`H' k (i, j) = H k (i, j) + H k (j, i) - c ⟨(i, j, k), ...⟩`. -/
theorem skewReprOfFree_apply_ijk [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    skewReprOfFree H c k (i, j) =
      H k (i, j) + H k (j, i) - c ⟨(i, j, k), hij, hjk⟩ := by
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Step 5 (`\eqref{skew1}` on `\eqref{dualp4}`) for `i < k < j`:
`H' k (i, j) = -(H j (i, k) + H j (k, i)) + c ⟨(i, k, j), ...⟩`. -/
theorem skewReprOfFree_apply_ikj [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {i j k : Fin n} (hik : i < k) (hkj : k < j) :
    skewReprOfFree H c k (i, j) =
      -(H j (i, k) + H j (k, i)) + c ⟨(i, k, j), hik, hkj⟩ := by
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Step 5 (`\eqref{dualp4}`) for `k < j < i`:
`H' k (i, j) = H k (i, j) + H k (j, i) + c ⟨(k, j, i), ...⟩`. -/
theorem skewReprOfFree_apply_kji [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {i j k : Fin n} (hkj : k < j) (hji : j < i) :
    skewReprOfFree H c k (i, j) =
      H k (i, j) + H k (j, i) + c ⟨(k, j, i), hkj, hji⟩ := by
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Step 5 (`\eqref{skew1}` on `\eqref{dualp4}`) for `j < k < i`:
`H' k (i, j) = -(H j (i, k) + H j (k, i)) - c ⟨(j, k, i), ...⟩`. -/
theorem skewReprOfFree_apply_jki [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) {i j k : Fin n} (hjk : j < k) (hki : k < i) :
    skewReprOfFree H c k (i, j) =
      -(H j (i, k) + H j (k, i)) - c ⟨(j, k, i), hjk, hki⟩ := by
  unfold skewReprOfFree
  simp only [Matrix.of_apply]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

end Algorithm1

section Theorem1

variable {n : ℕ} {R : Type*}

private lemma two_ne_zero_of_six [Semiring R] [NeZero (6 : R)] : (2 : R) ≠ 0 := by
  intro h2
  apply NeZero.ne (6 : R)
  calc (6 : R) = 2 * 3 := by norm_num
    _ = 0 * 3 := by rw [h2]
    _ = 0 := zero_mul 3

/-- Every output `skewReprOfFree H c` of Algorithm 1 has skew-symmetric sub-matrices
(`\eqref{skew1}`). -/
theorem skewReprOfFree_hasSkewSymmetricBlocks [CommRing R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (c : FreeTriple n → R) :
    HasSkewSymmetricBlocks (skewReprOfFree H c) := by
  rw [hasSkewSymmetricBlocks_iff]
  intro i j k
  by_cases hjk : j = k
  · subst hjk
    simp
  by_cases hij : i = j
  · subst hij
    rw [skewReprOfFree_apply_eq_left H c hjk, skewReprOfFree_apply_eq_right H c (Ne.symm hjk)]
    ring
  by_cases hik : i = k
  · subst hik
    rw [skewReprOfFree_apply_eq_right H c hjk, skewReprOfFree_apply_eq_left H c (Ne.symm hjk)]
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · rw [skewReprOfFree_apply_ijk H c hij_lt hjk_lt,
          skewReprOfFree_apply_ikj H c hij_lt hjk_lt]
      ring
    · exact absurd rfl hjk
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · rw [skewReprOfFree_apply_ikj H c hik_lt hkj_lt,
            skewReprOfFree_apply_ijk H c hik_lt hkj_lt]
        ring
      · exact absurd rfl hik
      · have hft : skewReprOfFree H c j (i, k) = c ⟨(k, i, j), hki_lt, hij_lt⟩ :=
          skewReprOfFree_apply_freeTriple H c ⟨(k, i, j), hki_lt, hij_lt⟩
        rw [skewReprOfFree_apply_kij H c hki_lt hij_lt, hft]
  · exact absurd rfl hij
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · have hft : skewReprOfFree H c k (i, j) = c ⟨(j, i, k), hji_lt, hik_lt⟩ :=
          skewReprOfFree_apply_freeTriple H c ⟨(j, i, k), hji_lt, hik_lt⟩
        rw [hft, skewReprOfFree_apply_kij H c hji_lt hik_lt]
        ring
      · exact absurd rfl hik
      · rw [skewReprOfFree_apply_jki H c hjk_lt hki_lt,
            skewReprOfFree_apply_kji H c hjk_lt hki_lt]
        ring
    · exact absurd rfl hjk
    · rw [skewReprOfFree_apply_kji H c hkj_lt hji_lt,
          skewReprOfFree_apply_jki H c hkj_lt hji_lt]
      ring

/-- Assuming `IsCyclicSumZero H`, `skewReprOfFree H c` is quadratically equivalent to `H`
(`IsQuadEquiv H (skewReprOfFree H c)`) for every choice of free parameters `c`. -/
theorem skewReprOfFree_isQuadEquiv [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H)
    (c : FreeTriple n → R) :
    IsQuadEquiv H (skewReprOfFree H c) := by
  have h2 : NeZero (2 : R) := ⟨two_ne_zero_of_six⟩
  rw [isCyclicSumZero_def] at hH
  rw [isQuadEquiv_iff_dualPerm]
  intro i j k
  by_cases hjk : j = k
  · subst hjk
    by_cases hij : i = j
    · subst hij
      simp only [skewReprOfFree_apply_diag, add_zero]
      have hcyc := hH i i i
      have h6 : (6 : R) * H i (i, i) = 0 := by
        calc (6 : R) * H i (i, i)
            = H i (i, i) + H i (i, i) + H i (i, i) + H i (i, i) + H i (i, i) + H i (i, i) := by
              ring
          _ = 0 := hcyc
      have h0 : H i (i, i) = 0 := (mul_eq_zero.mp h6).resolve_left (NeZero.ne 6)
      simp [h0]
    · rw [skewReprOfFree_apply_diag, skewReprOfFree_apply_eq_right H c hij, zero_add]
      have hcyc := hH i j j
      have h2eq : (2 : R) * (H j (i, j) + H j (j, i) + H i (j, j)) = 0 := by
        calc (2 : R) * (H j (i, j) + H j (j, i) + H i (j, j))
            = H j (i, j) + H j (i, j) + H i (j, j) + H j (j, i) + H i (j, j) + H j (j, i) := by
              ring
          _ = 0 := hcyc
      have hsum : H j (i, j) + H j (j, i) + H i (j, j) = 0 :=
        (mul_eq_zero.mp h2eq).resolve_left (NeZero.ne 2)
      linear_combination -hsum
  by_cases hik : i = k
  · subst hik
    rw [skewReprOfFree_apply_eq_right H c hjk, skewReprOfFree_apply_diag, add_zero]
    have hcyc := hH i j i
    have h2eq : (2 : R) * (H i (i, j) + H i (j, i) + H j (i, i)) = 0 := by
      calc (2 : R) * (H i (i, j) + H i (j, i) + H j (i, i))
          = H j (i, i) + H i (i, j) + H i (j, i) + H i (j, i) + H i (i, j) + H j (i, i) := by
            ring
        _ = 0 := hcyc
    have hsum : H i (i, j) + H i (j, i) + H j (i, i) = 0 :=
      (mul_eq_zero.mp h2eq).resolve_left (NeZero.ne 2)
    linear_combination -hsum
  by_cases hij : i = j
  · subst hij
    rw [skewReprOfFree_apply_eq_left H c hjk]
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · have hft : skewReprOfFree H c k (j, i) = c ⟨(i, j, k), hij_lt, hjk_lt⟩ :=
        skewReprOfFree_apply_freeTriple H c ⟨(i, j, k), hij_lt, hjk_lt⟩
      rw [skewReprOfFree_apply_ijk H c hij_lt hjk_lt, hft]
      ring
    · exact absurd rfl hjk
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · rw [skewReprOfFree_apply_ikj H c hik_lt hkj_lt,
            skewReprOfFree_apply_jki H c hik_lt hkj_lt]
        have hcyc := hH i k j
        linear_combination -hcyc
      · exact absurd rfl hik
      · rw [skewReprOfFree_apply_kij H c hki_lt hij_lt,
            skewReprOfFree_apply_kji H c hki_lt hij_lt]
        ring
  · exact absurd rfl hij
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · have hft : skewReprOfFree H c k (i, j) = c ⟨(j, i, k), hji_lt, hik_lt⟩ :=
          skewReprOfFree_apply_freeTriple H c ⟨(j, i, k), hji_lt, hik_lt⟩
        rw [hft, skewReprOfFree_apply_ijk H c hji_lt hik_lt]
        ring
      · exact absurd rfl hik
      · rw [skewReprOfFree_apply_jki H c hjk_lt hki_lt,
            skewReprOfFree_apply_ikj H c hjk_lt hki_lt]
        have hcyc := hH j k i
        linear_combination -hcyc
    · exact absurd rfl hjk
    · rw [skewReprOfFree_apply_kji H c hkj_lt hji_lt,
          skewReprOfFree_apply_kij H c hkj_lt hji_lt]
      ring

/-- Different choices of free entries `c : FreeTriple n → R` produce distinct skew-symmetric
representations `skewReprOfFree H c`. -/
theorem skewReprOfFree_injective [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R) :
    Function.Injective (skewReprOfFree H) := by
  intro c₁ c₂ h
  funext t
  have ht := congr_fun (congr_fun h t.1.2.2) (t.1.2.1, t.1.1)
  simpa only [skewReprOfFree_apply_freeTriple] using ht

/-- Every quadratically equivalent representation `H'` with skew-symmetric sub-matrices is
recovered identically by `skewReprOfFree H` applied to its free entries on `FreeTriple n`. -/
theorem skewReprOfFree_leftInverse [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H H' : Matrix (Fin n) (Fin n × Fin n) R}
    (hskew : HasSkewSymmetricBlocks H') (heq : IsQuadEquiv H H') :
    skewReprOfFree H (fun t ↦ H' t.1.2.2 (t.1.2.1, t.1.1)) = H' := by
  have h2 : NeZero (2 : R) := ⟨two_ne_zero_of_six⟩
  rw [hasSkewSymmetricBlocks_iff] at hskew
  rw [isQuadEquiv_iff_dualPerm] at heq
  ext k ⟨i, j⟩
  by_cases hjk : j = k
  · subst hjk
    rw [skewReprOfFree_apply_diag]
    have hdiag : (2 : R) * H' j (i, j) = 0 := by
      calc (2 : R) * H' j (i, j) = H' j (i, j) + H' j (i, j) := by ring
        _ = H' j (i, j) + -H' j (i, j) := by congr 1; exact hskew i j j
        _ = 0 := add_neg_cancel _
    exact ((mul_eq_zero.mp hdiag).resolve_left (NeZero.ne 2)).symm
  by_cases hij : i = j
  · subst hij
    rw [skewReprOfFree_apply_eq_left H _ hjk]
    have hdp := heq i i k
    have h2eq : (2 : R) * H' k (i, i) = (2 : R) * H k (i, i) := by
      calc (2 : R) * H' k (i, i) = H' k (i, i) + H' k (i, i) := by ring
        _ = H k (i, i) + H k (i, i) := hdp
        _ = (2 : R) * H k (i, i) := by ring
    exact (mul_left_cancel₀ (NeZero.ne 2) h2eq).symm
  by_cases hik : i = k
  · subst hik
    rw [skewReprOfFree_apply_eq_right H _ hjk]
    have hdp := heq i i j
    have h2eq : (2 : R) * H' j (i, i) = (2 : R) * H j (i, i) := by
      calc (2 : R) * H' j (i, i) = H' j (i, i) + H' j (i, i) := by ring
        _ = H j (i, i) + H j (i, i) := hdp
        _ = (2 : R) * H j (i, i) := by ring
    have hjj : H' j (i, i) = H j (i, i) := mul_left_cancel₀ (NeZero.ne 2) h2eq
    rw [hskew i j i, hjj]
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · rw [skewReprOfFree_apply_ijk H _ hij_lt hjk_lt]
      have hdp := heq i j k
      have hft : H' (⟨(i, j, k), hij_lt, hjk_lt⟩ : FreeTriple n).1.2.2
          ((⟨(i, j, k), hij_lt, hjk_lt⟩ : FreeTriple n).1.2.1,
           (⟨(i, j, k), hij_lt, hjk_lt⟩ : FreeTriple n).1.1) = H' k (j, i) := rfl
      rw [hft]
      linear_combination -hdp
    · exact absurd rfl hjk
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · rw [skewReprOfFree_apply_ikj H _ hik_lt hkj_lt]
        have hdp := heq i k j
        have hft : H' (⟨(i, k, j), hik_lt, hkj_lt⟩ : FreeTriple n).1.2.2
            ((⟨(i, k, j), hik_lt, hkj_lt⟩ : FreeTriple n).1.2.1,
             (⟨(i, k, j), hik_lt, hkj_lt⟩ : FreeTriple n).1.1) = H' j (k, i) := rfl
        rw [hft]
        rw [hskew i k j] at hdp
        linear_combination hdp
      · exact absurd rfl hik
      · have hft : H' (⟨(k, i, j), hki_lt, hij_lt⟩ : FreeTriple n).1.2.2
            ((⟨(k, i, j), hki_lt, hij_lt⟩ : FreeTriple n).1.2.1,
             (⟨(k, i, j), hki_lt, hij_lt⟩ : FreeTriple n).1.1) = H' j (i, k) := rfl
        rw [skewReprOfFree_apply_kij H _ hki_lt hij_lt, hft, hskew i j k]
  · exact absurd rfl hij
  · rcases lt_trichotomy j k with hjk_lt | rfl | hkj_lt
    · rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
      · have hft : skewReprOfFree H (fun t ↦ H' t.1.2.2 (t.1.2.1, t.1.1)) k (i, j) =
            H' k (i, j) :=
          skewReprOfFree_apply_freeTriple H _ ⟨(j, i, k), hji_lt, hik_lt⟩
        exact hft
      · exact absurd rfl hik
      · rw [skewReprOfFree_apply_jki H _ hjk_lt hki_lt]
        have hdp := heq i k j
        have hft : H' (⟨(j, k, i), hjk_lt, hki_lt⟩ : FreeTriple n).1.2.2
            ((⟨(j, k, i), hjk_lt, hki_lt⟩ : FreeTriple n).1.2.1,
             (⟨(j, k, i), hjk_lt, hki_lt⟩ : FreeTriple n).1.1) = H' i (k, j) := rfl
        rw [hft, hskew i j k, hskew k j i]
        linear_combination hdp
    · exact absurd rfl hjk
    · rw [skewReprOfFree_apply_kji H _ hkj_lt hji_lt]
      have hdp := heq i j k
      have hft : H' (⟨(k, j, i), hkj_lt, hji_lt⟩ : FreeTriple n).1.2.2
          ((⟨(k, j, i), hkj_lt, hji_lt⟩ : FreeTriple n).1.2.1,
           (⟨(k, j, i), hkj_lt, hji_lt⟩ : FreeTriple n).1.1) = H' i (j, k) := rfl
      rw [hft]
      rw [hskew j i k] at hdp
      linear_combination -hdp

/-- Exact affine bijection between `FreeTriple n → R` (of cardinality
`Nat.choose n 3 = n³/6 - n²/2 + n/3`) and the subtype of quadratically equivalent
representations of `H` with skew-symmetric sub-matrices. -/
theorem skewReprOfFree_bijective [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H) :
    Function.Bijective
      (fun c : FreeTriple n → R ↦
        (⟨skewReprOfFree H c,
          ⟨skewReprOfFree_hasSkewSymmetricBlocks H c,
           skewReprOfFree_isQuadEquiv hH c⟩⟩ :
          {H' // HasSkewSymmetricBlocks H' ∧ IsQuadEquiv H H'})) := by
  refine ⟨fun c₁ c₂ h ↦ skewReprOfFree_injective H (congr_arg Subtype.val h), ?_⟩
  rintro ⟨H', hskew, heq⟩
  refine ⟨fun t ↦ H' t.1.2.2 (t.1.2.1, t.1.1), Subtype.ext ?_⟩
  exact skewReprOfFree_leftInverse hskew heq

/-- Theorem 1: every energy-preserving quadratic operator `H` admits a
quadratically equivalent operator `H'` with skew-symmetric sub-matrices (`H'ᵢᵀ = -H'ᵢ`). -/
theorem exists_skewSymmetricBlocks_representation [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsEnergyPreserving H) :
    ∃ H' : Matrix (Fin n) (Fin n × Fin n) R,
      HasSkewSymmetricBlocks H' ∧ IsQuadEquiv H H' :=
  ⟨skewReprOfFree H 0,
   skewReprOfFree_hasSkewSymmetricBlocks H 0,
   skewReprOfFree_isQuadEquiv hH.isCyclicSumZero 0⟩

/-- Uniqueness for `n ≤ 2` (`Nat.choose n 3 = 0`): when `n ≤ 2`, any two quadratically
equivalent representations of `H` with skew-symmetric sub-matrices coincide. -/
theorem unique_skewSymmetricBlocks_representation_of_le_two [CommRing R] [IsDomain R]
    [NeZero (6 : R)] (hn : n ≤ 2)
    {H H₁' H₂' : Matrix (Fin n) (Fin n × Fin n) R}
    (hskew₁ : HasSkewSymmetricBlocks H₁') (heq₁ : IsQuadEquiv H H₁')
    (hskew₂ : HasSkewSymmetricBlocks H₂') (heq₂ : IsQuadEquiv H H₂') :
    H₁' = H₂' := by
  have hemp : IsEmpty (FreeTriple n) :=
    ⟨fun ⟨⟨i, j, k⟩, hij, hjk⟩ ↦ by omega⟩
  have hc : (fun t : FreeTriple n ↦ H₁' t.1.2.2 (t.1.2.1, t.1.1)) =
      (fun t : FreeTriple n ↦ H₂' t.1.2.2 (t.1.2.1, t.1.1)) :=
    funext fun t ↦ hemp.elim t
  rw [← skewReprOfFree_leftInverse hskew₁ heq₁, ← skewReprOfFree_leftInverse hskew₂ heq₂, hc]

end Theorem1

section RowSkewSymmetricRepresentation

variable {n : ℕ} {R : Type*}

/-- Index involution swapping the column index pair `(i, j) ↦ (j, i)` in `M k (i, j)` (i.e.
mapping `h_{i_{k,j}}` to `h_{j_{k,i}}`), which exchanges block skew-symmetry (`\eqref{skew1}`)
and row-wise skew-symmetry (`\eqref{fact2}`). -/
@[expose] def swapColumnPair (M : Matrix (Fin n) (Fin n × Fin n) R) :
    Matrix (Fin n) (Fin n × Fin n) R :=
  Matrix.of fun k p ↦ M k (p.2, p.1)

/-- Definitional unfolding of `swapColumnPair`. -/
theorem swapColumnPair_def (M : Matrix (Fin n) (Fin n × Fin n) R) :
    swapColumnPair M = Matrix.of fun k p ↦ M k (p.2, p.1) :=
  rfl

/-- Entrywise evaluation of `swapColumnPair`. -/
@[simp]
theorem swapColumnPair_apply (M : Matrix (Fin n) (Fin n × Fin n) R) (k i j : Fin n) :
    swapColumnPair M k (i, j) = M k (j, i) :=
  rfl

/-- `swapColumnPair` is an involution. -/
@[simp]
theorem swapColumnPair_involutive (M : Matrix (Fin n) (Fin n × Fin n) R) :
    swapColumnPair (swapColumnPair M) = M := by
  ext k ⟨i, j⟩
  rfl

/-- `swapColumnPair M` has row-wise skew-symmetric blocks (`\eqref{fact2}`) if and only if `M`
has skew-symmetric blocks (`\eqref{skew1}`). -/
@[simp]
theorem hasRowSkewSymmetricBlocks_swapColumnPair_iff [Neg R]
    (M : Matrix (Fin n) (Fin n × Fin n) R) :
    HasRowSkewSymmetricBlocks (swapColumnPair M) ↔ HasSkewSymmetricBlocks M := by
  rw [hasRowSkewSymmetricBlocks_def, hasSkewSymmetricBlocks_iff]
  constructor
  · intro h i j k
    exact h j i k
  · intro h i j k
    exact h j i k

/-- Quadratic equivalence between `swapColumnPair H` and `M` is equivalent to quadratic
equivalence between `H` and `swapColumnPair M`. -/
@[simp]
theorem isQuadEquiv_swapColumnPair_iff [CommSemiring R]
    (H M : Matrix (Fin n) (Fin n × Fin n) R) :
    IsQuadEquiv (swapColumnPair H) M ↔ IsQuadEquiv H (swapColumnPair M) := by
  rw [isQuadEquiv_def, isQuadEquiv_def]
  constructor
  · intro heq x
    funext k
    have hk := congr_fun (heq x) k
    simp only [quadApply_apply, swapColumnPair_apply] at hk ⊢
    rw [Finset.sum_comm] at hk
    conv_rhs => rw [Finset.sum_comm]
    simp only [mul_comm] at hk ⊢
    exact hk
  · intro heq x
    funext k
    have hk := congr_fun (heq x) k
    simp only [quadApply_apply, swapColumnPair_apply] at hk ⊢
    rw [Finset.sum_comm] at hk
    conv_rhs => rw [Finset.sum_comm]
    simp only [mul_comm] at hk ⊢
    exact hk

/-- `swapColumnPair` preserves `IsCyclicSumZero`. -/
@[simp]
theorem isCyclicSumZero_swapColumnPair_iff [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) :
    IsCyclicSumZero (swapColumnPair H) ↔ IsCyclicSumZero H := by
  simp only [isCyclicSumZero_def, swapColumnPair_apply]
  constructor
  · intro h i j k
    have h' := h j i k
    abel_nf at h' ⊢
    exact h'
  · intro h i j k
    have h' := h j i k
    abel_nf at h' ⊢
    exact h'

/-- Parameterized family of alternative row-wise skew-symmetric representations
(`\eqref{fact2}`) indexed by `c : FreeTriple n → R`. -/
@[expose] def rowSkewReprOfFree [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) : Matrix (Fin n) (Fin n × Fin n) R :=
  swapColumnPair (skewReprOfFree (swapColumnPair H) c)

/-- Definitional unfolding of `rowSkewReprOfFree`. -/
theorem rowSkewReprOfFree_def [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) :
    rowSkewReprOfFree H c = swapColumnPair (skewReprOfFree (swapColumnPair H) c) :=
  rfl

/-- Entrywise evaluation of `rowSkewReprOfFree`. -/
@[simp]
theorem rowSkewReprOfFree_apply [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (c : FreeTriple n → R) (k i j : Fin n) :
    rowSkewReprOfFree H c k (i, j) = skewReprOfFree (swapColumnPair H) c k (j, i) :=
  rfl

/-- Every `rowSkewReprOfFree H c` satisfies row-wise skew-symmetry (`\eqref{fact2}`). -/
theorem rowSkewReprOfFree_hasRowSkewSymmetricBlocks [CommRing R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (c : FreeTriple n → R) :
    HasRowSkewSymmetricBlocks (rowSkewReprOfFree H c) := by
  rw [rowSkewReprOfFree_def, hasRowSkewSymmetricBlocks_swapColumnPair_iff]
  exact skewReprOfFree_hasSkewSymmetricBlocks (swapColumnPair H) c

/-- Assuming `IsCyclicSumZero H`, `rowSkewReprOfFree H c` is quadratically equivalent to `H`. -/
theorem rowSkewReprOfFree_isQuadEquiv [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H)
    (c : FreeTriple n → R) :
    IsQuadEquiv H (rowSkewReprOfFree H c) := by
  rw [rowSkewReprOfFree_def, ← isQuadEquiv_swapColumnPair_iff]
  exact skewReprOfFree_isQuadEquiv ((isCyclicSumZero_swapColumnPair_iff H).mpr hH) c

/-- Exact bijection between `FreeTriple n → R` and the subtype of quadratically equivalent
representations of `H` satisfying row-wise skew-symmetry (`\eqref{fact2}`). -/
theorem rowSkewReprOfFree_bijective [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H) :
    Function.Bijective
      (fun c : FreeTriple n → R ↦
        (⟨rowSkewReprOfFree H c,
          ⟨rowSkewReprOfFree_hasRowSkewSymmetricBlocks H c,
           rowSkewReprOfFree_isQuadEquiv hH c⟩⟩ :
          {H' // HasRowSkewSymmetricBlocks H' ∧ IsQuadEquiv H H'})) := by
  have hbij := skewReprOfFree_bijective ((isCyclicSumZero_swapColumnPair_iff H).mpr hH)
  constructor
  · intro c₁ c₂ h
    apply hbij.1
    ext k ⟨i, j⟩
    have h' := congr_fun (congr_fun (congr_arg Subtype.val h) k) (j, i)
    simpa only [rowSkewReprOfFree_apply] using h'
  · rintro ⟨H', hrow, heq⟩
    have hrow' : HasRowSkewSymmetricBlocks (swapColumnPair (swapColumnPair H')) := by
      simpa only [swapColumnPair_involutive] using hrow
    have hskew : HasSkewSymmetricBlocks (swapColumnPair H') :=
      (hasRowSkewSymmetricBlocks_swapColumnPair_iff (swapColumnPair H')).mp hrow'
    have heq' : IsQuadEquiv H (swapColumnPair (swapColumnPair H')) := by
      simpa only [swapColumnPair_involutive] using heq
    have heq'' : IsQuadEquiv (swapColumnPair H) (swapColumnPair H') :=
      (isQuadEquiv_swapColumnPair_iff H (swapColumnPair H')).mpr heq'
    rcases hbij.2 ⟨swapColumnPair H', hskew, heq''⟩ with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    dsimp only
    have hval : skewReprOfFree (swapColumnPair H) c = swapColumnPair H' := congr_arg Subtype.val hc
    rw [rowSkewReprOfFree_def, hval, swapColumnPair_involutive]

/-- Existence of the alternative row-wise skew-symmetric representation (`\eqref{fact2}`,
lines 215–222) for every energy-preserving quadratic operator `H`. -/
theorem exists_rowSkewSymmetricBlocks_representation [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsEnergyPreserving H) :
    ∃ H' : Matrix (Fin n) (Fin n × Fin n) R,
      HasRowSkewSymmetricBlocks H' ∧ IsQuadEquiv H H' :=
  ⟨rowSkewReprOfFree H 0,
   rowSkewReprOfFree_hasRowSkewSymmetricBlocks H 0,
   rowSkewReprOfFree_isQuadEquiv hH.isCyclicSumZero 0⟩

end RowSkewSymmetricRepresentation

section ConcreteThreeDimWitness

/-- Explicit non-zero, non-block-skew-symmetric, energy-preserving quadratic operator
`H₀ : Matrix (Fin 3) (Fin 3 × Fin 3) ℝ` witnessing Algorithm 1 in `n = 3` (Figure 1,
`\label{fig:sub1}`–`\label{fig:subfinal}`). -/
@[expose] def fig1SampleH : Matrix (Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun k p ↦
    match k, p.1, p.2 with
    | 1, 0, 0 => 2
    | 0, 0, 1 => -1
    | 0, 1, 0 => -1
    | 2, 0, 1 => 1
    | 2, 1, 0 => 3
    | 0, 1, 2 => -4
    | _, _, _ => 0

/-- Definitional unfolding of `fig1SampleH`. -/
theorem fig1SampleH_def :
    fig1SampleH = Matrix.of fun k p ↦
      match k, p.1, p.2 with
      | 1, 0, 0 => 2
      | 0, 0, 1 => -1
      | 0, 1, 0 => -1
      | 2, 0, 1 => 1
      | 2, 1, 0 => 3
      | 0, 1, 2 => -4
      | _, _, _ => 0 :=
  rfl

/-- Entrywise evaluation of `fig1SampleH`. -/
@[simp]
theorem fig1SampleH_apply (k i j : Fin 3) :
    fig1SampleH k (i, j) =
      match k, i, j with
      | 1, 0, 0 => 2
      | 0, 0, 1 => -1
      | 0, 1, 0 => -1
      | 2, 0, 1 => 1
      | 2, 1, 0 => 3
      | 0, 1, 2 => -4
      | _, _, _ => 0 :=
  rfl

/-- `fig1SampleH` is non-zero (`H₀ 1 (0, 0) = 2`). -/
theorem fig1SampleH_ne_zero : fig1SampleH ≠ 0 := by
  intro h
  have h0 : fig1SampleH 1 (0, 0) = (0 : Matrix (Fin 3) (Fin 3 × Fin 3) ℝ) 1 (0, 0) :=
    congr_fun (congr_fun h 1) (0, 0)
  simp at h0

/-- `fig1SampleH` does not already have skew-symmetric sub-matrices
(`H₀ 0 (0, 1) ≠ -H₀ 1 (0, 0)`). -/
theorem fig1SampleH_not_hasSkewSymmetricBlocks : ¬ HasSkewSymmetricBlocks fig1SampleH := by
  rw [hasSkewSymmetricBlocks_iff]
  intro h
  have h01 := h 0 1 0
  simp at h01

/-- `fig1SampleH` satisfies six-term cyclic symmetry and hence preserves kinetic energy. -/
theorem fig1SampleH_isEnergyPreserving : IsEnergyPreserving fig1SampleH := by
  have h6 : NeZero (6 : ℝ) := ⟨by norm_num⟩
  refine @IsCyclicSumZero.isEnergyPreserving 3 ℝ _ _ h6 fig1SampleH ?_
  rw [isCyclicSumZero_def]
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> norm_num

/-- Applying Algorithm 1 to `fig1SampleH` with free entry `3.1` yields skew-symmetric
sub-matrices. -/
theorem fig1SampleH_skewRepr_hasSkewSymmetricBlocks :
    HasSkewSymmetricBlocks (skewReprOfFree fig1SampleH (fun _ ↦ (3.1 : ℝ))) :=
  skewReprOfFree_hasSkewSymmetricBlocks fig1SampleH (fun _ ↦ (3.1 : ℝ))

/-- Applying Algorithm 1 to `fig1SampleH` with free entry `3.1` preserves quadratic action
`H₀ (x ⊗ x) = H' (x ⊗ x)`. -/
theorem fig1SampleH_skewRepr_isQuadEquiv :
    IsQuadEquiv fig1SampleH (skewReprOfFree fig1SampleH (fun _ ↦ (3.1 : ℝ))) := by
  have h6 : NeZero (6 : ℝ) := ⟨by norm_num⟩
  exact @skewReprOfFree_isQuadEquiv 3 ℝ _ _ h6 fig1SampleH
    fig1SampleH_isEnergyPreserving.isCyclicSumZero (fun _ ↦ (3.1 : ℝ))

/-- Setting the single free entry (`n = 3`, `Nat.choose 3 3 = 1`) to `3.1` sets
`\tilde{h}_{2_{3,1}} = 3.1` (`H' 2 (1, 0) = 3.1`, Figure 1(c) `\label{fig:sub3}`). -/
theorem fig1SampleH_skewRepr_free_entry :
    (skewReprOfFree fig1SampleH (fun _ ↦ (3.1 : ℝ))) 2 (1, 0) = 3.1 := by
  let t₀ : FreeTriple 3 := ⟨(0, 1, 2), by decide, by decide⟩
  exact skewReprOfFree_apply_freeTriple fig1SampleH (fun _ ↦ (3.1 : ℝ)) t₀

end ConcreteThreeDimWitness

end Papers.arxiv_2503_10824
