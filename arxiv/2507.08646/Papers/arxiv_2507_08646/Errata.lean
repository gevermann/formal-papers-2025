module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral differences", arXiv:2507.08646,
https://arxiv.org/abs/2507.08646. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_08646/README.md. -/

public import Papers.arxiv_2507_08646.SumsetSizes
public import Papers.arxiv_2507_08646.TetrahedralFamily

/-!
# Source Statement Discrepancies and Repaired Formulations

This module formalizes concrete counterexamples on integer finsets and sharp repaired statements
corresponding to minor statement and proof-step discrepancies in the compiled LaTeX source
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`):

1. **Lower-endpoint characterization at `h = 1` (Section 1, line 214)**:
   Following `\eqref{h-adic:basicIneq}`, the source text states without restriction on `h` or `k`
   that `|hA| = h(k - 1) + 1` holds if and only if `A` is an arithmetic progression of length `k`.
   At `h = 1`, every `k`-element integer finset satisfies `#(1 • A) = k = 1 * (k - 1) + 1`, so any
   non-progression of size `k ≥ 3` (such as `{0, 1, 3}`) is a counterexample. The equivalence holds
   under the sharp hypothesis `2 ≤ h ∨ #A ≤ 2`.
2. **Parameter `i₀` in the `h = 1` base case (Section 2, line 364)**:
   In the proof of `\label{h-adic:theorem:main}`, under the standing hypothesis `i₀ ∈ [0, h - 1]`,
   the `h = 1` paragraph writes `i₀ = 1` and `A = {0, 1, 2, 4}`. For `h = 1`, the bound `i₀ < 1`
   forces `i₀ = 0`: substituting `i₀ = 1` into the family yields `hadicTopElem 1 1 = 2` and the
   `3`-element set `hadicFourSet 1 1 = {0, 1, 2}`, whereas `i₀ = 0` yields
   `hadicShiftParam 1 0 = -1`, `hadicTopElem 1 0 = 4`, and `hadicFourSet 1 0 = {0, 1, 2, 4}` with
   sumset size `4`.
3. **`B_4`-set versus `B_h`-set at `i₀ = 0` (Section 2, line 374)**:
   In the `h ≥ 2, i₀ = 0` case of `\label{h-adic:theorem:main}`, the text writes that
   `A = {0, 1, h + 1, (h + 1)^2}` is a "`B_4`-set" and concludes `|hA| = (h + 3).choose 3`. At
   `h = 2, i₀ = 0`, `hadicFourSet 2 0 = {0, 1, 3, 9}` is a `B_2`-set but not a `B_4`-set (since
   `0 + 1 + 1 + 1 = 0 + 0 + 0 + 3`), while for `h > 4`, being a `4`-element `B_4`-set does not
   imply attaining `(h + 3).choose 3` (`hadicFourSet 4 0 = {0, 1, 5, 25}` is a `B_4`-set, yet is
   not a `B_5`-set and satisfies `#(5 • {0, 1, 5, 25}) = 54 ≠ (5 + 3).choose 3`). The intended
   property is that `hadicFourSet h 0` is an additive `B_h`-set for every `1 ≤ h`.
4. **Slice-intersection index range at `i = 0` (Section 2, lines 471 and 514)**:
   Line 471 introduces the intersection computation of `L_i ∩ L_{i + t}` for `i ∈ [1, h - 1]`,
   before line 514 applies the resulting formula on `i ∈ [0, i₀]`. The interval-union and
   consecutive-intersection formulas hold at the boundary `i = 0` as well.

## Main declarations

* `Papers.arxiv_2507_08646.counterexample_lower_endpoint_h_one`,
  `Papers.arxiv_2507_08646.exists_counterexample_lower_endpoint_h_one`,
  `Papers.arxiv_2507_08646.repaired_lower_endpoint_iff`: concrete `3`-element witness `{0, 1, 3}`,
  counterexample family for every `3 ≤ k` at `h = 1`, and sharp repaired arithmetic-progression
  equivalence.
* `Papers.arxiv_2507_08646.i0_eq_zero_of_lt_one`,
  `Papers.arxiv_2507_08646.counterexample_h_one_i0_one`,
  `Papers.arxiv_2507_08646.repaired_h_one_i0_zero`: forced value `i₀ = 0` when `i₀ < 1`,
  collapse of the `h`-adic construction at `(h, i₀) = (1, 1)`, and repaired evaluation at
  `(h, i₀) = (1, 0)`.
* `Papers.arxiv_2507_08646.counterexample_h_two_not_B4`,
  `Papers.arxiv_2507_08646.counterexample_B4_not_Bh`,
  `Papers.arxiv_2507_08646.repaired_i0_zero_Bh`: witness `hadicFourSet 2 0 = {0, 1, 3, 9}`
  refuting the literal `B_4`-set claim at `h = 2, i₀ = 0`, witness
  `hadicFourSet 4 0 = {0, 1, 5, 25}` showing a `4`-element `B_4`-set need not be a `B_5`-set or
  attain `(5 + 3).choose 3`, and the repaired `B_h`-set statement for all `1 ≤ h`.
* `Papers.arxiv_2507_08646.repaired_slice_inter_at_zero`,
  `Papers.arxiv_2507_08646.repaired_slice_inter_succ_at_zero`: boundary specializations of
  `\eqref{h-adic:Lt-intersect}` and `\eqref{h-adic:L1-intersect}` at `i = 0` for `i₀ < h`.

## Source correspondence

Corresponds to formalization notes on Section 1 (`\eqref{h-adic:basicIneq}`, line 214) and the
proof of the main theorem in Section 2 (`\label{h-adic:theorem:main}`, lines 364, 374, 471, 514,
`\eqref{h-adic:Lt-intersect}`, `\eqref{h-adic:L1-intersect}`) of
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`).

## Formalization Notes

Documents and repairs the four compiled-source discrepancies listed above.
-/

@[expose] public section

namespace Papers.arxiv_2507_08646

open Finset
open PaperLib.Finset
open scoped Pointwise

/-! ### 1. Arithmetic-Progression Lower-Endpoint Characterization (`h = 1`) -/

section LowerEndpoint

private lemma card_and_not_isIntArithProg_insert_Icc {k : ℕ} (hk : 3 ≤ k) :
    #(insert (k : ℤ) (Icc 0 ((k : ℤ) - 2))) = k ∧
      ¬ IsIntArithProg (insert (k : ℤ) (Icc 0 ((k : ℤ) - 2))) := by
  have hnotMem : (k : ℤ) ∉ Icc 0 ((k : ℤ) - 2) := by
    rw [mem_Icc]
    omega
  have hcard : #(insert (k : ℤ) (Icc 0 ((k : ℤ) - 2))) = k := by
    rw [card_insert_of_notMem hnotMem, Int.card_Icc]
    omega
  refine ⟨hcard, fun hAp ↦ ?_⟩
  have hpos : 1 ≤ #(insert (k : ℤ) (Icc 0 ((k : ℤ) - 2))) := by omega
  have hAff := (isIntArithProg_iff_isAffineEquiv_Icc hpos).mp hAp
  rw [hcard] at hAff
  exact Icc_not_isAffineEquiv_Icc_union_succ hk hAff.symm

/-- Discrepancy witness for Section 1 (line 214): at `h = 1`, the `3`-element integer finset
`{0, 1, 3}` attains the lower bound `#(1 • {0, 1, 3}) = 1 * (#{0, 1, 3} - 1) + 1` yet is not an
integer arithmetic progression. -/
theorem counterexample_lower_endpoint_h_one :
    #({0, 1, 3} : Finset ℤ) = 3 ∧
      #(1 • ({0, 1, 3} : Finset ℤ)) = 1 * (#({0, 1, 3} : Finset ℤ) - 1) + 1 ∧
      ¬ IsIntArithProg ({0, 1, 3} : Finset ℤ) := by
  have heq : ({0, 1, 3} : Finset ℤ) = insert (3 : ℤ) (Icc 0 ((3 : ℤ) - 2)) := by decide
  have hnotAp := (card_and_not_isIntArithProg_insert_Icc (by decide : 3 ≤ 3)).2
  refine ⟨by decide, by decide, ?_⟩
  rwa [heq]

/-- For every `3 ≤ k`, there exists a `k`-element integer finset `A` attaining the `h = 1` lower
endpoint `#(1 • A) = 1 * (k - 1) + 1` that is not an integer arithmetic progression. -/
theorem exists_counterexample_lower_endpoint_h_one {k : ℕ} (hk : 3 ≤ k) :
    ∃ A : Finset ℤ, #A = k ∧ #(1 • A) = 1 * (k - 1) + 1 ∧ ¬ IsIntArithProg A := by
  obtain ⟨hcard, hnotAp⟩ := card_and_not_isIntArithProg_insert_Icc hk
  refine ⟨insert (k : ℤ) (Icc 0 ((k : ℤ) - 2)), hcard, ?_, hnotAp⟩
  rw [one_nsmul, hcard]
  omega

/-- Sharp repaired lower-endpoint characterization for Section 1 (line 214): when `1 ≤ h`,
`1 ≤ #A`, and `2 ≤ h ∨ #A ≤ 2`, the sumset `h • A` has cardinality `h * (#A - 1) + 1` if and only
if `A` is an integer arithmetic progression. -/
theorem repaired_lower_endpoint_iff {A : Finset ℤ} {h : ℕ}
    (hh : 1 ≤ h) (hA : 1 ≤ #A) (hor : 2 ≤ h ∨ #A ≤ 2) :
    #(h • A) = h * (#A - 1) + 1 ↔ IsIntArithProg A :=
  card_nsmul_eq_iff_isIntArithProg hh hA hor

end LowerEndpoint

/-! ### 2. Base Case `h = 1` Parameter `i₀` (Section 2, line 364) -/

section BaseCaseHOne

/-- Under the standing bound `i₀ < 1` (i.e., `i₀ ∈ [0, h - 1]` at `h = 1`), `i₀` equals `0`. -/
theorem i0_eq_zero_of_lt_one {i₀ : ℕ} (hi₀ : i₀ < 1) : i₀ = 0 :=
  Nat.lt_one_iff.mp hi₀

/-- Discrepancy witness for Section 2 (line 364): evaluating the `h`-adic construction at
`h = 1, i₀ = 1` gives `hadicTopElem 1 1 = 2` and collapses `hadicFourSet 1 1` to the `3`-element
set `{0, 1, 2}` (`#(hadicFourSet 1 1) = 3 ≠ 4`, `#(1 • hadicFourSet 1 1) = 3 ≠ 4`), whereas
`{0, 1, 2, 4}` has `#(1 • {0, 1, 2, 4}) = 4 ≠ (1 + 3).choose 3 - (1 + 2).choose 3`. -/
theorem counterexample_h_one_i0_one :
    hadicTopElem 1 1 = 2 ∧
      hadicFourSet 1 1 = {0, 1, 2} ∧
      #(hadicFourSet 1 1) = 3 ∧
      #(hadicFourSet 1 1) ≠ 4 ∧
      #(1 • hadicFourSet 1 1) = 3 ∧
      #(1 • ({0, 1, 2, 4} : Finset ℤ)) ≠ (1 + 3).choose 3 - (1 + 2).choose 3 := by
  have htop : hadicTopElem 1 1 = 2 := by
    rw [hadicTopElem_eq_mul]
    decide
  have hset : hadicFourSet 1 1 = {0, 1, 2} := by
    rw [hadicFourSet_def, htop]
    decide
  refine ⟨htop, hset, ?_, ?_, ?_, by decide⟩
  · rw [hset]
    decide
  · rw [hset]
    decide
  · rw [hset]
    decide

/-- Repaired `h = 1` evaluation for Section 2 (line 364): at the unique valid index `i₀ = 0`,
`hadicShiftParam 1 0 = -1`, `hadicTopElem 1 0 = 4`, `hadicFourSet 1 0 = {0, 1, 2, 4}`,
`#(hadicFourSet 1 0) = 4`, and `#(1 • hadicFourSet 1 0) = 4 = (1 + 3).choose 3 - (0 + 2).choose 3`.
-/
theorem repaired_h_one_i0_zero :
    hadicShiftParam 1 0 = -1 ∧
      hadicTopElem 1 0 = 4 ∧
      hadicFourSet 1 0 = {0, 1, 2, 4} ∧
      #(hadicFourSet 1 0) = 4 ∧
      #(1 • hadicFourSet 1 0) = 4 ∧
      #(1 • hadicFourSet 1 0) = (1 + 3).choose 3 - (0 + 2).choose 3 := by
  have hshift : hadicShiftParam 1 0 = -1 := by
    rw [hadicShiftParam_def]
    decide
  have htop : hadicTopElem 1 0 = 4 := by
    rw [hadicTopElem_eq_mul]
    decide
  have hset : hadicFourSet 1 0 = {0, 1, 2, 4} := by
    rw [hadicFourSet_def, htop]
    decide
  refine ⟨hshift, htop, hset, ?_, ?_, ?_⟩
  · rw [hset]
    decide
  · rw [hset]
    decide
  · rw [hset]
    decide

end BaseCaseHOne

/-! ### 3. `B_4`-Set Versus `B_h`-Set at `i₀ = 0` (Section 2, line 374) -/

section SidonOrderAtZero

private lemma bounds_nsmul_hadicBaseTriple_four :
    ∀ (m : ℕ) {x : ℤ}, x ∈ m • hadicBaseTriple 4 → 0 ≤ x ∧ x ≤ 5 * (m : ℤ)
  | 0, x, hx => by
    rw [zero_nsmul, mem_zero] at hx
    omega
  | m + 1, x, hx => by
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have hu_bnd := bounds_nsmul_hadicBaseTriple_four m hu
    rw [hadicBaseTriple_def] at hv
    simp only [mem_insert, mem_singleton] at hv
    push_cast
    omega

private lemma zero_mem_nsmul_hadicBaseTriple_four :
    ∀ m : ℕ, (0 : ℤ) ∈ m • hadicBaseTriple 4
  | 0 => by
    rw [zero_nsmul]
    exact mem_zero.mpr rfl
  | m + 1 => by
    rw [succ_nsmul]
    have h0 : (0 : ℤ) ∈ hadicBaseTriple 4 := by
      rw [hadicBaseTriple_def]
      simp
    simpa using add_mem_add (zero_mem_nsmul_hadicBaseTriple_four m) h0

private lemma five_nsmul_hadicBaseTriple_four_eq :
    5 • hadicBaseTriple 4 =
      Icc 0 9 ∪ (Icc 10 13 ∪ (Icc 15 17 ∪ (Icc 20 21 ∪ {25}))) := by
  have hsplit : hadicBaseTriple 4 = ({5} : Finset ℤ) ∪ Icc 0 1 := by
    rw [hadicBaseTriple_def]
    ext z
    simp only [mem_insert, mem_singleton, mem_union, mem_Icc]
    omega
  have hterm : ∀ k : ℕ, (5 - k) • ({5} : Finset ℤ) + k • Icc (0 : ℤ) 1 =
      Icc (((5 - k : ℕ) : ℤ) * 5) (((5 - k : ℕ) : ℤ) * 5 + k) := by
    intro k
    rw [nsmul_singleton, nsmul_eq_mul, nsmul_Icc_int (by omega : (0 : ℤ) ≤ 1) k,
      mul_zero, mul_one]
    ext z
    simp only [mem_add, mem_singleton, mem_Icc]
    constructor
    · rintro ⟨u, rfl, v, hv, rfl⟩
      omega
    · intro hz
      exact ⟨((5 - k : ℕ) : ℤ) * 5, rfl, z - ((5 - k : ℕ) : ℤ) * 5, ⟨by omega, by omega⟩, by omega⟩
  rw [hsplit, nsmul_union_eq_biUnion]
  ext z
  simp only [hterm, mem_biUnion, mem_range, mem_union, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨k, hk, hz⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (hz | hz | hz | hz | rfl)
    · by_cases hz5 : z ≤ 5
      · exact ⟨5, by omega, by omega⟩
      · exact ⟨4, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩

private lemma card_five_nsmul_hadicBaseTriple_four : #(5 • hadicBaseTriple 4) = 20 := by
  rw [five_nsmul_hadicBaseTriple_four_eq]
  have hd1 : Disjoint (Icc (0 : ℤ) 9) (Icc 10 13 ∪ (Icc 15 17 ∪ (Icc 20 21 ∪ {25}))) :=
    disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [mem_union, mem_Icc, mem_singleton] at h1 h2; omega
  have hd2 : Disjoint (Icc (10 : ℤ) 13) (Icc 15 17 ∪ (Icc 20 21 ∪ {25})) :=
    disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [mem_union, mem_Icc, mem_singleton] at h1 h2; omega
  have hd3 : Disjoint (Icc (15 : ℤ) 17) (Icc 20 21 ∪ {25}) :=
    disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [mem_union, mem_Icc, mem_singleton] at h1 h2; omega
  have hd4 : Disjoint (Icc (20 : ℤ) 21) ({25} : Finset ℤ) :=
    disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [mem_Icc, mem_singleton] at h1 h2; omega
  rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_union_of_disjoint hd3,
    card_union_of_disjoint hd4, Int.card_Icc, Int.card_Icc, Int.card_Icc, Int.card_Icc,
    card_singleton]
  decide

private lemma card_five_nsmul_hadicFourSet_four_zero : #(5 • hadicFourSet 4 0) = 54 := by
  have hins : hadicFourSet 4 0 = insert (25 : ℤ) (hadicBaseTriple 4) := by
    rw [hadicFourSet_def, hadicBaseTriple_def, hadicTopElem_eq_mul]
    ext z
    simp only [mem_insert, mem_singleton]
    omega
  let S : ℕ → Finset ℤ := fun i ↦ (5 - i) • hadicBaseTriple 4 + {i • (25 : ℤ)}
  let T : Finset ℤ := (Icc 1 5).biUnion S
  have hrange : range 6 = insert 0 (Icc 1 5) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hS0 : (5 - 0) • hadicBaseTriple 4 + {0 • (25 : ℤ)} = 5 • hadicBaseTriple 4 := by
    ext z
    simp [mem_add]
  have hunion : 5 • hadicFourSet 4 0 = 5 • hadicBaseTriple 4 ∪ T := by
    rw [hins, nsmul_insert_singleton_eq_biUnion, hrange, biUnion_insert, hS0]
  have hdisjT : (Icc 1 5 : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hij
    rw [mem_coe, mem_Icc] at hi hj
    refine disjoint_left.mpr fun z hzi hzj ↦ ?_
    simp only [S, mem_add, mem_singleton, nsmul_eq_mul] at hzi hzj
    obtain ⟨u, hu, _, rfl, rfl⟩ := hzi
    obtain ⟨v, hv, _, rfl, heq⟩ := hzj
    have hu_bnd := bounds_nsmul_hadicBaseTriple_four (5 - i) hu
    have hv_bnd := bounds_nsmul_hadicBaseTriple_four (5 - j) hv
    omega
  have hcardT : #T = 35 := by
    rw [card_biUnion hdisjT]
    have hsum : ∑ i ∈ Icc 1 5, #(S i) = ∑ i ∈ Icc 1 5, (5 - i + 2).choose 2 := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_Icc] at hi
      dsimp only [S]
      rw [add_singleton, card_vadd_finset]
      have hBcard : #(hadicBaseTriple 4) = 3 := card_hadicBaseTriple (by decide)
      have hsidon : Set.IsAddSidonOfOrder (hadicBaseTriple 4 : Set ℤ) (5 - i) 1 :=
        isAddSidonOfOrder_hadicBaseTriple (by decide) (by omega)
      have hc := card_nsmul_eq_choose_of_isAddSidonOfOrder (by omega : 1 ≤ #(hadicBaseTriple 4))
        hsidon
      rw [hBcard] at hc
      simpa using hc
    rw [hsum]
    decide
  have hinter : 5 • hadicBaseTriple 4 ∩ T = {25} := by
    ext z
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hzB, hzT⟩
      have hz_le : z ≤ 25 := by
        rw [five_nsmul_hadicBaseTriple_four_eq] at hzB
        simp only [mem_union, mem_Icc, mem_singleton] at hzB
        omega
      rw [mem_biUnion] at hzT
      obtain ⟨i, hi, hzi⟩ := hzT
      rw [mem_Icc] at hi
      simp only [S, mem_add, mem_singleton, nsmul_eq_mul] at hzi
      obtain ⟨u, hu, _, rfl, rfl⟩ := hzi
      have hu_bnd := bounds_nsmul_hadicBaseTriple_four (5 - i) hu
      omega
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [five_nsmul_hadicBaseTriple_four_eq]
        simp
      · refine mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩, ?_⟩
        simpa [S] using add_mem_add (zero_mem_nsmul_hadicBaseTriple_four 4) (mem_singleton_self _)
  have hci := card_union_add_card_inter (5 • hadicBaseTriple 4) T
  rw [← hunion, hinter, card_singleton, card_five_nsmul_hadicBaseTriple_four, hcardT] at hci
  omega

/-- Direct discrepancy witness for Section 2 (line 374) at `h = 2, i₀ = 0`:
`hadicFourSet 2 0 = {0, 1, 3, 9}` satisfies the local hypotheses `h ≥ 2, i₀ = 0`, has
cardinality `4`, and is an additive `B_2[1]` set with `#(2 • hadicFourSet 2 0) = 10`, yet is
not an additive `B_4[1]` set (since `0 + 1 + 1 + 1 = 0 + 0 + 0 + 3`). -/
theorem counterexample_h_two_not_B4 :
    hadicFourSet 2 0 = {0, 1, 3, 9} ∧
      #(hadicFourSet 2 0) = 4 ∧
      Set.IsAddSidonOfOrder (hadicFourSet 2 0 : Set ℤ) 2 1 ∧
      ¬ Set.IsAddSidonOfOrder (hadicFourSet 2 0 : Set ℤ) 4 1 ∧
      #(2 • hadicFourSet 2 0) = (2 + 3).choose 3 := by
  have hset : hadicFourSet 2 0 = {0, 1, 3, 9} := by
    rw [hadicFourSet_def, hadicTopElem_eq_mul]
    decide
  have hcard : #(hadicFourSet 2 0) = 4 := card_hadicFourSet (by decide) (by decide)
  have hB2 : Set.IsAddSidonOfOrder (hadicFourSet 2 0 : Set ℤ) 2 1 :=
    isAddSidonOfOrder_hadicFourSet_zero (by decide)
  have hnotB4 : ¬ Set.IsAddSidonOfOrder (hadicFourSet 2 0 : Set ℤ) 4 1 := by
    rw [Set.isAddSidonOfOrder_iff]
    intro hB4
    let m₁ : Sym ℤ 4 := ⟨{0, 1, 1, 1}, rfl⟩
    let m₂ : Sym ℤ 4 := ⟨{0, 0, 0, 3}, rfl⟩
    have hmne : m₁ ≠ m₂ := by
      intro heq
      have hval : (m₁ : Multiset ℤ) = (m₂ : Multiset ℤ) := congrArg Subtype.val heq
      exact absurd hval (by decide)
    have hF : ∀ m ∈ ({m₁, m₂} : Finset (Sym ℤ 4)),
        (∀ a ∈ (m : Multiset ℤ), a ∈ (hadicFourSet 2 0 : Set ℤ)) ∧ (m : Multiset ℤ).sum = 3 := by
      intro m hm
      rw [hset]
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩
    have hle := hB4 3 {m₁, m₂} hF
    rw [card_pair hmne] at hle
    omega
  have h2card : #(2 • hadicFourSet 2 0) = (2 + 3).choose 3 := by
    have hc := card_nsmul_eq_choose_of_isAddSidonOfOrder (by omega : 1 ≤ #(hadicFourSet 2 0)) hB2
    rw [hcard] at hc
    exact hc
  exact ⟨hset, hcard, hB2, hnotB4, h2card⟩

/-- Discrepancy witness for Section 2 (line 374): `hadicFourSet 4 0 = {0, 1, 5, 25}` has
cardinality `4` and is an additive `B_4[1]` set, yet is not an additive `B_5[1]` set and satisfies
`#(5 • hadicFourSet 4 0) = 54 ≠ (5 + 3).choose 3` (since `5 • 1 = 0 + 0 + 0 + 0 + 5` and
`5 • 5 = 0 + 0 + 0 + 0 + 25`), showing that the `B_4`-set property alone does not imply
`#(h • A) = (h + 3).choose 3` for general `h ≥ 2`. -/
theorem counterexample_B4_not_Bh :
    hadicFourSet 4 0 = {0, 1, 5, 25} ∧
      #(hadicFourSet 4 0) = 4 ∧
      Set.IsAddSidonOfOrder (hadicFourSet 4 0 : Set ℤ) 4 1 ∧
      ¬ Set.IsAddSidonOfOrder (hadicFourSet 4 0 : Set ℤ) 5 1 ∧
      #(5 • hadicFourSet 4 0) = 54 ∧
      #(5 • hadicFourSet 4 0) ≠ (5 + 3).choose 3 := by
  have hset : hadicFourSet 4 0 = {0, 1, 5, 25} := by
    rw [hadicFourSet_def, hadicTopElem_eq_mul]
    decide
  have hcard : #(hadicFourSet 4 0) = 4 := card_hadicFourSet (by decide) (by decide)
  have hB4 : Set.IsAddSidonOfOrder (hadicFourSet 4 0 : Set ℤ) 4 1 :=
    isAddSidonOfOrder_hadicFourSet_zero (by decide)
  have h5card : #(5 • hadicFourSet 4 0) = 54 := card_five_nsmul_hadicFourSet_four_zero
  have hnotB5 : ¬ Set.IsAddSidonOfOrder (hadicFourSet 4 0 : Set ℤ) 5 1 := by
    intro hB5
    have heq := card_nsmul_eq_choose_of_isAddSidonOfOrder (by omega : 1 ≤ #(hadicFourSet 4 0)) hB5
    rw [hcard, h5card] at heq
    exact absurd heq (by decide)
  refine ⟨hset, hcard, hB4, hnotB5, h5card, ?_⟩
  rw [h5card]
  decide

/-- Repaired `i₀ = 0` statement for Section 2 (line 374): for every `1 ≤ h`, `hadicFourSet h 0` is
an additive `B_h[1]` set and `#(h • hadicFourSet h 0) = (h + 3).choose 3 - (0 + 2).choose 3`. -/
theorem repaired_i0_zero_Bh {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder (hadicFourSet h 0 : Set ℤ) h 1 ∧
      #(h • hadicFourSet h 0) = (h + 3).choose 3 - (0 + 2).choose 3 :=
  ⟨isAddSidonOfOrder_hadicFourSet_zero hh, (card_nsmul_hadicFourSet hh hh).2⟩

end SidonOrderAtZero

/-! ### 4. Boundary `i = 0` in Slice Intersections (Section 2, lines 471 and 514) -/

section SliceInterAtZero

/-- Boundary specialization of `\eqref{h-adic:Lt-intersect}` at `i = 0` (Section 2, lines 471 and
514): for `i₀ < h` and `t ≤ h`, `hadicSlice h i₀ 0 ∩ hadicSlice h i₀ t` equals the interval union
`(Finset.range (h + 1 - (t + (h - i₀) * t))).biUnion (hadicInterval h i₀ 0)`. -/
theorem repaired_slice_inter_at_zero {h i₀ t : ℕ} (hi₀ : i₀ < h) (ht : t ≤ h) :
    hadicSlice h i₀ 0 ∩ hadicSlice h i₀ t =
      (Finset.range (h + 1 - (t + (h - i₀) * t))).biUnion (hadicInterval h i₀ 0) := by
  simpa only [Nat.zero_add] using
    hadicSlice_inter_eq hi₀ (by simpa only [Nat.zero_add] using ht : 0 + t ≤ h)

/-- Boundary specialization of `\eqref{h-adic:L1-intersect}` at `i = 0` (Section 2, lines 471 and
514): for `i₀ < h`, `#(hadicSlice h i₀ 0 ∩ hadicSlice h i₀ 1) = (i₀ + 1).choose 2`. -/
theorem repaired_slice_inter_succ_at_zero {h i₀ : ℕ} (hi₀ : i₀ < h) :
    #(hadicSlice h i₀ 0 ∩ hadicSlice h i₀ 1) = (i₀ + 1).choose 2 := by
  simpa only [Nat.zero_add, Nat.sub_zero] using
    card_hadicSlice_inter_succ hi₀ (Nat.zero_le i₀)

end SliceInterAtZero

end Papers.arxiv_2507_08646

end
