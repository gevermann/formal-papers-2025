module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333,
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Defs

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.SymmetricLowerBounds
import Papers.arxiv_2511_08333.SymmetricUpperBound

/-!
# Symmetric $\{\pm 1\}$-Matrices (`S_n`): Main Theorems (`thm:m2odd`, `thm:m2even`, `thm:m2`)

Exact asymptotic cardinalities of $\mathcal{C}_e(\mathsf{S}_n)$ for odd and even $n$ and for
congruence classes of $\det(xI - S) \bmod 2^e$, plus the exact set description for large even $n$
and the $e \le 2$ singleton observation (`arXiv:2511.08333v1`, Section 1 and Section 5) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».card_charpolyModSet_symm_of_le_two`: for $e \le 2$,
  $|\mathcal{C}_e(\mathsf{S}_n)| = 1$ for all $n \in \mathbb{N}$ (`paper.tex:104`, footnote 1).
- `Papers.«arxiv-2511.08333».card_charpolyModSet_symm_odd_eq`: Theorem 5.4 (`\label{thm:m2odd}`,
  `paper.tex:980-984`).
- `Papers.«arxiv-2511.08333».card_charpolyModSet_symm_even_eq`: Theorem 5.7 (`\label{thm:m2even}`,
  `paper.tex:1089-1094`).
- `Papers.«arxiv-2511.08333».charpolyModSet_symm_card_eq`,
  `Papers.«arxiv-2511.08333».charpoly_zmod_symm_card_eq`: Theorem 1.3 (`\label{thm:m2}`,
  `paper.tex:138-149`) for both $\mathcal{C}_e(\mathsf{S}_n)$ and congruence classes of
  $\det(xI - S) \bmod 2^e$.
- `Papers.«arxiv-2511.08333».charpolyModSet_symm_even_eq`: exact characterization of
  $\mathcal{C}_e(\mathsf{S}_n)$ for large even $n$ (`paper.tex:1112-1115`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 1 (`paper.tex:104`, footnote 1): `card_charpolyModSet_symm_of_le_two`.
  - Section 1 (`paper.tex:138-149`, `\label{thm:m2}`): `charpolyModSet_symm_card_eq`,
    `charpoly_zmod_symm_card_eq`.
  - Section 5 (`paper.tex:980-998`, `\label{thm:m2odd}`): `card_charpolyModSet_symm_odd_eq`.
  - Section 5 (`paper.tex:1089-1110`, `\label{thm:m2even}`): `card_charpolyModSet_symm_even_eq`.
  - Section 5 (`paper.tex:1112-1115`): `charpolyModSet_symm_even_eq`.

## Formalization notes

None in this module (note `thm:m2even` proof prose at `paper.tex:1105` writes `(e-f-1) n_f` for
`n_f` as in Lemma `lem:2em3belowEven`; the statement and proof hold directly via
`SymmetricLowerBounds`).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Degenerate case $e \le 2$ -/

/-- For $e \le 2$ and any $n \in \mathbb{N}$, $|\mathcal{C}_e(\mathsf{S}_n)| = 1$
(`paper.tex:104`, footnote 1). -/
theorem card_charpolyModSet_symm_of_le_two {e : ℕ} (he : e ≤ 2) (n : ℕ) :
    (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard = 1 := by
  have hJ : allOnesMatrix (Fin n) ∈ symmUnitDiagPmOneMatrices n := by
    rw [mem_symmUnitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff]
    exact ⟨⟨fun _ ↦ by simp, fun _ _ ↦ Or.inl (by simp)⟩, transpose_allOnesMatrix _⟩
  have hsub : charpolyModSet e (symmUnitDiagPmOneMatrices n) =
      {charpolyResidueTuple e (allOnesMatrix (Fin n))} := by
    ext t
    rw [mem_charpolyModSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨M, hM, rfl⟩
      ext i
      have hi := mem_Icc.mp i.2
      have hi2 : (i : ℕ) = 2 := by omega
      simp only [charpolyResidueTuple_apply, hi2]
      rw [polyTopCoeff_charpoly_symm_two hM, polyTopCoeff_charpoly_symm_two hJ]
    · rintro rfl
      exact ⟨allOnesMatrix (Fin n), hJ, rfl⟩
  rw [hsub, Set.ncard_singleton]

/-! ### Exact cardinalities for odd and even orders (`\label{thm:m2odd}`, `\label{thm:m2even}`) -/

/-- Theorem 5.4 (`\label{thm:m2odd}`, `paper.tex:980-984`): for each $e \ge 3$, there exists
$N_e$ such that $|\mathcal{C}_e(\mathsf{S}_n)| = 2^{\binom{e-2}{2} + 1}$ for all odd
$n \ge N_e$. -/
theorem card_charpolyModSet_symm_odd_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Odd n →
      (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard =
        2 ^ ((e - 2).choose 2 + 1) := by
  obtain ⟨N_e, hN⟩ := card_charpolyModSet_symm_odd_ge e he
  refine ⟨N_e, fun n hn hodd ↦ le_antisymm ?_ (hN n hn hodd)⟩
  have hub := card_charpolyModSet_symm_le he n
  simpa only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte] using hub

/-- Theorem 5.7 (`\label{thm:m2even}`, `paper.tex:1089-1094`): for each $e \ge 3$, there exists
$N_e$ such that $|\mathcal{C}_e(\mathsf{S}_n)| = 2^{\binom{e-2}{2}}$ for all even
$n \ge N_e$. -/
theorem card_charpolyModSet_symm_even_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Even n →
      (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard = 2 ^ (e - 2).choose 2 := by
  obtain ⟨N_e, hN⟩ := card_charpolyModSet_symm_even_ge e he
  refine ⟨N_e, fun n hn heven ↦ le_antisymm ?_ (hN n hn heven)⟩
  have hub := card_charpolyModSet_symm_le he n
  simpa only [heven, ↓reduceIte] using hub

/-! ### Theorem 1.3 (`\label{thm:m2}`): Combined cardinality for $\mathsf{S}_n$ -/

/-- Theorem 1.3 (`\label{thm:m2}`, `paper.tex:138-149`): for each $e \ge 3$, there exists
$N \in \mathbb{N}$ such that for all $n > N$,
$|\mathcal{C}_e(\mathsf{S}_n)| = 2^{\binom{e-2}{2}}$ when $n$ is even and
$2^{\binom{e-2}{2} + 1}$ when $n$ is odd. -/
theorem charpolyModSet_symm_card_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (charpolyModSet e (symmUnitDiagPmOneMatrices n)).ncard =
        if Even n then 2 ^ (e - 2).choose 2 else 2 ^ ((e - 2).choose 2 + 1) := by
  obtain ⟨N_even, hN_even⟩ := card_charpolyModSet_symm_even_eq he
  obtain ⟨N_odd, hN_odd⟩ := card_charpolyModSet_symm_odd_eq he
  refine ⟨max N_even N_odd, fun n hn ↦ ?_⟩
  by_cases heven : Even n
  · simp only [heven, ↓reduceIte]
    exact hN_even n (le_of_lt ((le_max_left N_even N_odd).trans_lt hn)) heven
  · simp only [heven, ↓reduceIte]
    exact hN_odd n (le_of_lt ((le_max_right N_even N_odd).trans_lt hn))
      (Nat.not_even_iff_odd.mp heven)

/-- Characteristic-polynomial congruence-class version of Theorem 1.3 (`\label{thm:m2}`): for
each $e \ge 3$, there exists $N \in \mathbb{N}$ such that for all $n > N$, the number of distinct
residues $\det(xI - S) \bmod 2^e$ for $S \in \mathsf{S}_n$ equals $2^{\binom{e-2}{2}}$ when $n$
is even and $2^{\binom{e-2}{2} + 1}$ when $n$ is odd. -/
theorem charpoly_zmod_symm_card_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦
          M.charpoly.map (Int.castRingHom (ZMod (2 ^ e)))) ''
        symmUnitDiagPmOneMatrices n).ncard =
        if Even n then 2 ^ (e - 2).choose 2 else 2 ^ ((e - 2).choose 2 + 1) := by
  obtain ⟨N, hN⟩ := charpolyModSet_symm_card_eq he
  refine ⟨N, fun n hn ↦ le_antisymm (card_charpoly_zmod_symm_le he n) ?_⟩
  rw [← hN n hn]
  have : Fact (1 < 2 ^ e) := ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) he)⟩
  let φ : ℤ →+* ZMod (2 ^ e) := Int.castRingHom (ZMod (2 ^ e))
  let ψ : (ZMod (2 ^ e))[X] → (Icc 2 e → ZMod (2 ^ e)) :=
    fun p i ↦ polyTopCoeff p (i : ℕ)
  have hsurj : charpolyModSet e (symmUnitDiagPmOneMatrices n) ⊆
      ψ '' ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) ''
        symmUnitDiagPmOneMatrices n) := by
    intro t ht
    rw [mem_charpolyModSet] at ht
    rcases ht with ⟨M, hM, rfl⟩
    refine ⟨M.charpoly.map φ, ⟨M, hM, rfl⟩, ?_⟩
    ext i
    dsimp [ψ]
    rw [polyTopCoeff_map_of_natDegree_eq φ M.charpoly ((Matrix.charpoly_monic M).natDegree_map φ),
      charpolyResidueTuple_apply]
    rfl
  have hfin : ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) ''
      symmUnitDiagPmOneMatrices n).Finite := by
    rw [← coe_symmUnitDiagPmOneFinset]
    exact Set.Finite.image _ (Finset.finite_toSet _)
  exact (Set.ncard_le_ncard hsurj (hfin.image ψ)).trans (Set.ncard_image_le hfin)

/-! ### Exact set description of $\mathcal{C}_e(\mathsf{S}_n)$ for large even $n$ -/

private lemma prod_Icc_two_pow_even_local {e : ℕ} (he : 3 ≤ e) :
    (∏ i : Icc 3 (e - 1), 2 ^ (e - (i : ℕ))) = 2 ^ (e - 2).choose 2 := by
  rw [Finset.prod_coe_sort (Icc 3 (e - 1)) (fun i ↦ 2 ^ (e - i)), Finset.prod_pow_eq_pow_sum]
  congr 1
  have hbij : ∑ i ∈ Icc 3 (e - 1), (e - i) = ∑ j ∈ range (e - 2), j := by
    rw [show range (e - 2) = insert 0 (Icc 1 (e - 3)) by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp), zero_add]
    exact sum_bij (fun i _ ↦ e - i)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by
        rw [mem_Icc] at hj; exact ⟨e - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_range_id, Nat.choose_two_right]

/-- Exact characterization of $\mathcal{C}_e(\mathsf{S}_n)$ for all sufficiently large even
$n$ (`paper.tex:1112-1115`): the set of tuples $(0, \overline{a_3}^{(e)}, \dots,
\overline{a_{e-1}}^{(e)}, 0)$ with $2^i \mid a_i$ for each $i \in \{3, \dots, e - 1\}$. -/
theorem charpolyModSet_symm_even_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Even n →
      charpolyModSet e (symmUnitDiagPmOneMatrices n) =
        {t : Icc 2 e → ZMod (2 ^ e) |
          t ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ = 0 ∧
          t ⟨e, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ = 0 ∧
          ∀ i : Icc 2 e, 3 ≤ (i : ℕ) → (i : ℕ) ≤ e - 1 →
            ∃ a : ℤ, (2 : ℤ) ^ (i : ℕ) ∣ a ∧ (a : ZMod (2 ^ e)) = t i} := by
  classical
  obtain ⟨N_e, hN⟩ := card_charpolyModSet_symm_even_eq he
  refine ⟨N_e, fun n hn heven ↦ ?_⟩
  let S : Set (Icc 2 e → ZMod (2 ^ e)) :=
    {t : Icc 2 e → ZMod (2 ^ e) |
      t ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ = 0 ∧
      t ⟨e, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ = 0 ∧
      ∀ i : Icc 2 e, 3 ≤ (i : ℕ) → (i : ℕ) ≤ e - 1 →
        ∃ a : ℤ, (2 : ℤ) ^ (i : ℕ) ∣ a ∧ (a : ZMod (2 ^ e)) = t i}
  have hsub : charpolyModSet e (symmUnitDiagPmOneMatrices n) ⊆ S := by
    intro t ht
    rw [mem_charpolyModSet] at ht
    rcases ht with ⟨M, hM, rfl⟩
    rcases exists_graph_of_mem_symmUnitDiagPmOneMatrices hM with ⟨G, rfl⟩
    refine ⟨?_, ?_, fun i hi3 hie ↦ ?_⟩
    · simp [charpolyResidueTuple_apply, polyTopCoeff_charpoly_symm_two hM]
    · simp only [charpolyResidueTuple_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order heven G (by omega : 1 ≤ e))
    · exact ⟨polyTopCoeff (pmOneMatrixOfGraph G).charpoly (i : ℕ),
        two_pow_dvd_polyTopCoeff_charpoly_symm_of_even_order heven G (by omega),
        (charpolyResidueTuple_apply e (pmOneMatrixOfGraph G) i).symm⟩
  let T : Finset (Icc 3 (e - 1) → ℕ) :=
    Fintype.piFinset fun i : Icc 3 (e - 1) ↦ Finset.range (2 ^ (e - (i : ℕ)))
  let g : (Icc 3 (e - 1) → ℕ) → (Icc 2 e → ZMod (2 ^ e)) := fun x i ↦
    if h3 : 3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ e - 1 then
      (((2 : ℤ) ^ (i : ℕ) * (x ⟨(i : ℕ), mem_Icc.mpr h3⟩ : ℤ) : ℤ) : ZMod (2 ^ e))
    else 0
  have hsurj : S ⊆ g '' (T : Set (Icc 3 (e - 1) → ℕ)) := by
    intro t ht
    rcases ht with ⟨ht2, hte, hti⟩
    have hex : ∀ i : Icc 3 (e - 1), ∃ q : ℕ, q < 2 ^ (e - (i : ℕ)) ∧
        (((2 : ℤ) ^ (i : ℕ) * (q : ℤ) : ℤ) : ZMod (2 ^ e)) =
          t ⟨(i : ℕ), mem_Icc.mpr ⟨by have := (mem_Icc.mp i.2).1; omega,
            by have := (mem_Icc.mp i.2).2; omega⟩⟩ := by
      intro i
      have hi := mem_Icc.mp i.2
      rcases hti ⟨(i : ℕ), mem_Icc.mpr ⟨by omega, by omega⟩⟩ hi.1 hi.2 with ⟨a, ⟨r, rfl⟩, ha⟩
      have hpos : (0 : ℤ) < 2 ^ (e - (i : ℕ)) := by positivity
      let q : ℕ := Int.toNat (r % (2 ^ (e - (i : ℕ)) : ℤ))
      have hq_eq : (q : ℤ) = r % (2 : ℤ) ^ (e - (i : ℕ)) :=
        Int.toNat_of_nonneg (Int.emod_nonneg r hpos.ne')
      refine ⟨q, by exact_mod_cast hq_eq.symm ▸ Int.emod_lt_of_pos r hpos, ?_⟩
      rw [← ha, ZMod.intCast_eq_intCast_iff_dvd_sub]
      rcases Int.ModEq.dvd (by rw [hq_eq]; exact Int.mod_modEq r _ :
          (q : ℤ) ≡ r [ZMOD (2 : ℤ) ^ (e - (i : ℕ))]).symm with ⟨s, hs⟩
      have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ (i : ℕ) * (2 : ℤ) ^ (e - (i : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      exact ⟨-s, by
        dsimp only
        calc (2 : ℤ) ^ (i : ℕ) * r - (2 : ℤ) ^ (i : ℕ) * (q : ℤ)
            = -((2 : ℤ) ^ (i : ℕ) * ((q : ℤ) - r)) := by ring
          _ = ((2 : ℤ) ^ (i : ℕ) * (2 : ℤ) ^ (e - (i : ℕ))) * (-s) := by rw [hs]; ring
          _ = (2 : ℤ) ^ e * (-s) := by rw [← hpow]⟩
    choose x hx_lt hx_eq using hex
    refine ⟨x, ?_, ?_⟩
    · rw [mem_coe, Fintype.mem_piFinset]
      intro i; exact mem_range.mpr (hx_lt i)
    · ext i
      have hi := mem_Icc.mp i.2
      dsimp [g]
      split_ifs with h3
      · convert hx_eq ⟨(i : ℕ), mem_Icc.mpr h3⟩
      · rcases eq_or_lt_of_le hi.1 with hi2 | hi3
        · have heq : i = ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ := Subtype.ext (by simp; omega)
          rw [heq, ht2]
        · have heq : i = ⟨e, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ := Subtype.ext (by simp; omega)
          rw [heq, hte]
  have hS_fin : S.Finite := (Finset.finite_toSet T |>.image g).subset hsurj
  have hS_le : S.ncard ≤ 2 ^ (e - 2).choose 2 := by
    refine (Set.ncard_le_ncard hsurj ((Finset.finite_toSet T).image g)).trans ?_
    refine (Set.ncard_image_le (Finset.finite_toSet T)).trans ?_
    rw [Set.ncard_coe_finset]
    dsimp [T]
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ ↦ Finset.card_range _,
      prod_Icc_two_pow_even_local he]
  exact Set.eq_of_subset_of_ncard_le hsub (hS_le.trans (hN n hn heven).symm.le) hS_fin

end Papers.arxiv_2511_08333
