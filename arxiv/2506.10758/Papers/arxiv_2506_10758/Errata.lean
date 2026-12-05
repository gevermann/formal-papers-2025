module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.CirculantPaths
public import Papers.arxiv_2506_10758.Defs
public import Papers.arxiv_2506_10758.EncodingSequences
public import Papers.arxiv_2506_10758.SmallAndStructuredPolytopes

import Papers.arxiv_2506_10758.PowerOfTwoLowerBound
import Papers.arxiv_2506_10758.SmallPolytopes6To10
import Papers.arxiv_2506_10758.SmallPolytopesCycleTools
import Papers.arxiv_2506_10758.SmallPolytopesFacetCount
import Papers.arxiv_2506_10758.SmallPolytopesViolators

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2506.10758v1`)

This module formalizes genuine-carrier counterexamples and sharp repaired theorems for each
mathematically false compiled claim in Samuel C. Gutekunst, *"Circulant TSP: Vertices of the
Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`), proved under
standard Lean axioms:

1. `erratum_intro_four_one_short_three_long` (Section 1, `main.tex` line 251): the `n = 4` path
   vector `![1, 3]` ("one short edge and three long edges") is not realizable; the third valid
   path in Figure 1 realizes `![1, 2]`.
2. `erratum_prop3_1_prime_facets_and_set` (Section 3.1 Proposition 3.1, `main.tex` lines 536–538):
   the prime-vertex/facet/simplex claims fail at `p = 2` (empty polytope), fail for facets at
   `p = 3` (`0` facets vs. `3 / 2 = 1`), and place the printed simplex in `ℝ^p` (unbounded for
   `p = 3`) rather than `ℝ^(p / 2)`; sharp statements hold for `3 ≤ p` (vertices and scaled
   simplex) and `5 ≤ p` (facets).
3. `erratum_defn4_4_gcd_typo` (Section 4 Definition 4.4, `main.tex` line 657): the printed
   condition `gcd(n, d) = 1` produces the empty set for all `k ≥ 2`, whereas `gcd(n, j) = 1` gives
   `2 ^ (k - 2)` last-slice elements and the stated encoding-sequence count.
4. `erratum_table2_rows5_6_non_hamiltonian` (Section 4 Table 2, `main.tex` lines 665, 673–674):
   rows 5–6 list `(4, 0, 0, 4)` and `(0, 0, 4, 4)` as Hamiltonian cycle extensions, yet neither
   belongs to `elCycleGenerators 8` or `edgeLengthPolytope 8`.
5. `erratum_prop_hp_proof_sketch_and_fig6_prose` (Section 5, `main.tex` lines 770 and 890):
   Figure 6 prose omits `[32] \ [24]` and writes `φ(2) = 6` for `φ(2) = 10`, while the proof
   sketch of Proposition 2.4 writes `g_{j-1}` for `g_j` and `t ≤ q - 1` (producing the invalid edge
   `{30, 8}` into an interior vertex of the `t = 0` path at `q = 4`) instead of `t ≤ q - 2`.
-/

public section

open Finset SimpleGraph Convexity
open scoped Pointwise

namespace Papers.arxiv_2506_10758

section Errata

/-- **Erratum 1 (Introduction `n = 4` path example, `main.tex` line 251)**:
The source prose claims a Hamiltonian path on `n = 4` vertices can use "one short edge and three
long edges", i.e. `![1, 3]`, which has `4` edges instead of `3` (and violates `q = 2` divisibility).
The third valid path in Figure 1 uses one short edge and two long edges (`![1, 2]`). -/
theorem erratum_intro_four_one_short_three_long :
    ¬ SimpleGraph.IsRealizablePathEdgeLengths 4 ![1, 3] ∧
      SimpleGraph.IsRealizablePathEdgeLengths 4 ![1, 2] ∧
      SimpleGraph.numRealizablePathEdgeLengths 4 = 3 := by
  refine ⟨fun h ↦ ?_, ?_, SimpleGraph.numRealizablePathEdgeLengths_four⟩
  · have hsum :=
      (SimpleGraph.isBurattiHorakRosaAdmissible_iff.mp h.isBurattiHorakRosaAdmissible).1
    have h4 : (∑ i : Fin (4 / 2), (![1, 3] : Fin (4 / 2) → ℕ) i) = 4 := by decide
    omega
  · let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
      Walk.cons (by decide : (0 : Fin 4) ≠ 2)
        (Walk.cons (by decide : (2 : Fin 4) ≠ 1)
          (Walk.cons (by decide : (1 : Fin 4) ≠ 3) Walk.nil))
    refine (SimpleGraph.isRealizablePathEdgeLengths_iff 4 ![1, 2]).mpr
      ⟨0, 3, p, fun a ↦ by fin_cases a <;> decide, ?_⟩
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Nat.reduceDiv, Fin.zero_eta, Fin.mk_one, Walk.edgeLengthVec_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, zero_add, Nat.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Walk.edgeLengthCount_cons, Walk.edgeLengthCount_nil, cycleDist_def, p] <;>
      decide

/-- **Erratum 2 (Proposition 3.1, `main.tex` lines 536–538)**:
Proposition 3.1 states that for every prime `n`, `EL(n)` has `d = ⌊n / 2⌋` vertices and `d` facets
and equals `{x ∈ ℝ^n : x_1 + ... + x_n = n, x_i ≥ 0 for i = 1, ..., d}`. In fact:
1. At prime `p = 2`, `EL(2) = ∅` has `0 ≠ 2 / 2` vertices and `0 ≠ 2 / 2` facets.
2. At prime `p = 3`, `EL(3) = {![3]}` is a point (`0`-simplex), hence has `0 ≠ 3 / 2` facets.
3. For `p = 3`, the printed set in `ℝ^p` (`ℝ^3`) is unbounded (containing `![3, t, -t]` for every
   `t : ℝ`), whereas `EL(p)` lives in `ℝ^(p / 2)`.
4. Sharp repair: `3 ≤ p` for vertex count and scaled simplex in `ℝ^(p / 2)`, `5 ≤ p` for facet
   count `p / 2`. -/
theorem erratum_prop3_1_prime_facets_and_set :
    (Nat.Prime 2 ∧ edgeLengthPolytope 2 = ∅ ∧
      ((edgeLengthPolytope 2).extremePoints ℝ).ncard = 0 ∧
      {F : Set (Fin (2 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 2) F}.ncard = 0) ∧
    (Nat.Prime 3 ∧
      {F : Set (Fin (3 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 3) F}.ncard = 0) ∧
    (∀ t : ℝ, (![3, t, -t] : Fin 3 → ℝ) ∈
      {x : Fin 3 → ℝ | ∑ i : Fin 3, x i = 3 ∧
        ∀ i : Fin (3 / 2), 0 ≤ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self 3 2)⟩}) ∧
    (∀ p : ℕ, Nat.Prime p →
      (3 ≤ p → ((edgeLengthPolytope p).extremePoints ℝ).ncard = p / 2 ∧
        edgeLengthPolytope p =
          (p : ℝ) • Set.range fun t : StdSimplex ℝ (Fin (p / 2)) ↦ ⇑t.weights) ∧
      (5 ≤ p →
        {F : Set (Fin (p / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope p) F}.ncard = p / 2)) := by
  have hempty2 : {F : Set (Fin (2 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 2) F} = ∅ := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hF
    rw [edgeLengthPolytope_two_eq_empty] at hF
    exact hF.nonempty.ne_empty (Set.subset_empty_iff.mp hF.isFace.subset)
  refine ⟨⟨Nat.prime_two, edgeLengthPolytope_two_eq_empty, ?_, ?_⟩,
      ⟨Nat.prime_three, ncard_facets_edgeLengthPolytope_three⟩, fun t ↦ ⟨?_, ?_⟩,
      fun p hp ↦ ⟨fun hp3 ↦ ⟨ncard_extremePoints_edgeLengthPolytope_of_prime hp hp3,
        edgeLengthPolytope_eq_smul_stdSimplex_of_prime hp hp3⟩,
        fun hp5 ↦ ncard_facets_edgeLengthPolytope_of_prime hp hp5⟩⟩
  · simp [edgeLengthPolytope_two_eq_empty]
  · rw [hempty2, Set.ncard_empty]
  · simp [Fin.sum_univ_three]
  · intro i
    have hi0 : i = (0 : Fin (3 / 2)) := Fin.ext (by omega)
    subst hi0
    norm_num

/-- **Erratum 3 (Definition 4.4 `gcd(n, d) = 1` typo, `main.tex` line 657)**:
Definition 4.4 writes `s_k ∈ {1 ≤ j ≤ d : gcd(n, d) = 1}` (`d = 2 ^ k / 2`) in place of
`gcd(n, j) = 1`. For every `k ≥ 2`, `gcd(2 ^ k, 2 ^ k / 2) = 2 ^ (k - 1) ≠ 1`, making the printed
filter empty, whereas `gcd(2 ^ k, j) = 1` yields `2 ^ (k - 2)` last-slice elements and the stated
`2 ^ k * ∏_{i=1}^{k-3} (2^i + 1)` encoding sequences. -/
theorem erratum_defn4_4_gcd_typo :
    (∀ k : ℕ, 2 ≤ k →
      (Finset.univ.filter fun _ : Fin (2 ^ k / 2) ↦ Nat.gcd (2 ^ k) (2 ^ k / 2) = 1) = ∅) ∧
    (∀ (k : ℕ) (_ : 2 ≤ k), (sliceSet k ⟨k - 1, by omega⟩).card = 2 ^ (k - 2)) ∧
    (∀ k : ℕ, 4 ≤ k →
      Fintype.card (EncodingSeq k) = 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ card_sliceSet_last hk, card_encodingSeq⟩
  have hhalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    simp
  have hgcd : Nat.gcd (2 ^ k) (2 ^ k / 2) = 2 ^ (k - 1) := by
    rw [hhalf]
    exact Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega))
  have hge2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine Finset.filter_eq_empty_iff.mpr fun _ _ ↦ ?_
  rw [hgcd]
  omega

private lemma not_mem_edgeLengthPolytope_8_4004 :
    (![4, 0, 0, 4] : Fin (8 / 2) → ℝ) ∉ edgeLengthPolytope 8 := by
  have hineq : ∀ x ∈ edgeLengthPolytope 8,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([1, 2, 3, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
    refine forall_sum_mul_ge_of_forbidden (n := 8) (by decide) [2, 4] [1, 2, 3, 0] 6
      (by decide) (by decide) (by decide) ?_
    have hcol : collectViolators 8 [2, 4] [1, 2, 3, 0] 6 = [[4, 0, 0, 4]] := by decide
    have hno : hasHamCycleShifted 8 [4, 0, 0, 4] = false := by decide
    rw [hcol]
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false (by decide) _ (by decide) hno
  intro hx
  have hle := hineq _ hx
  have hsum : (∑ i : Fin (8 / 2),
      (([1, 2, 3, 0] : List ℕ).getD i.val 0 : ℝ) * (![4, 0, 0, 4] : Fin (8 / 2) → ℝ) i) = 4 := by
    simp [Fin.sum_univ_four]
  linarith

private lemma not_mem_edgeLengthPolytope_8_0044 :
    (![0, 0, 4, 4] : Fin (8 / 2) → ℝ) ∉ edgeLengthPolytope 8 := by
  have hineq : ∀ x ∈ edgeLengthPolytope 8,
      ((6 : ℕ) : ℝ) ≤ ∑ i : Fin (8 / 2), (([3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * x i := by
    refine forall_sum_mul_ge_of_forbidden (n := 8) (by decide) [2, 4] [3, 2, 1, 0] 6
      (by decide) (by decide) (by decide) ?_
    have hcol : collectViolators 8 [2, 4] [3, 2, 1, 0] 6 = [[0, 0, 4, 4]] := by decide
    have hno : hasHamCycleShifted 8 [0, 0, 4, 4] = false := by decide
    rw [hcol]
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact not_mem_elCycleGenerators_of_hasHamCycleShifted_false (by decide) _ (by decide) hno
  intro hx
  have hle := hineq _ hx
  have hsum : (∑ i : Fin (8 / 2),
      (([3, 2, 1, 0] : List ℕ).getD i.val 0 : ℝ) * (![0, 0, 4, 4] : Fin (8 / 2) → ℝ) i) = 4 := by
    simp [Fin.sum_univ_four]
  linarith

/-- **Erratum 4 (Table 2 caption and rows 5–6, `main.tex` lines 665, 673–674)**:
Rows 5 and 6 of Table 2 (`(4, x, 1)` and `(4, x, 3)`) list extended vectors `(4, 0, 0, 4)` and
`(0, 0, 4, 4)` under the caption "Extended edge-length vectors correspond to Hamiltonian cycles."
Neither vector is a Hamiltonian cycle edge-length vector (`∉ elCycleGenerators 8`), nor does
either even lie in `edgeLengthPolytope 8`. The BLG cycle-extension construction
(`exists_blg_extended_cycle`) applies when `s_{k-1} ≠ none` (the `6` valid rows in
`table2_blg8_examples`), while the actual vertices of `EL(8)` with `t_4 = 4` and `t_2 = 0` are
`(1, 0, 3, 4)` and `(3, 0, 1, 4)`. -/
theorem erratum_table2_rows5_6_non_hamiltonian :
    ((![4, 0, 0, 4] : Fin (8 / 2) → ℝ) ∉ elCycleGenerators 8 ∧
      (![4, 0, 0, 4] : Fin (8 / 2) → ℝ) ∉ edgeLengthPolytope 8) ∧
    ((![0, 0, 4, 4] : Fin (8 / 2) → ℝ) ∉ elCycleGenerators 8 ∧
      (![0, 0, 4, 4] : Fin (8 / 2) → ℝ) ∉ edgeLengthPolytope 8) ∧
    ((![1, 0, 3, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
      (![1, 0, 3, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
    ((![3, 0, 1, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
      (![3, 0, 1, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) := by
  have hsub := elCycleGenerators_subset_edgeLengthPolytope 8
  have hext8 := appendixA_vertices_8
  have hmem_ext : ∀ l : List ℕ, l ∈ [[8, 0, 0, 0], [0, 0, 8, 0], [6, 0, 0, 2],
      [2, 6, 0, 0], [0, 6, 2, 0], [0, 0, 6, 2], [1, 0, 3, 4], [3, 0, 1, 4],
      [2, 2, 0, 4], [0, 2, 2, 4]] →
      natListToRealVec 4 l ∈ (edgeLengthPolytope 8).extremePoints ℝ := fun l hl ↦ by
    rw [hext8]
    exact ⟨l, hl, rfl⟩
  have h1034_eq : natListToRealVec 4 [1, 0, 3, 4] = ![1, 0, 3, 4] := by
    ext i; fin_cases i <;> simp [natListToRealVec_apply]
  have h3014_eq : natListToRealVec 4 [3, 0, 1, 4] = ![3, 0, 1, 4] := by
    ext i; fin_cases i <;> simp [natListToRealVec_apply]
  have h1034_ext : (![1, 0, 3, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ := by
    rw [← h1034_eq]
    exact hmem_ext [1, 0, 3, 4] (by simp)
  have h3014_ext : (![3, 0, 1, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ := by
    rw [← h3014_eq]
    exact hmem_ext [3, 0, 1, 4] (by simp)
  have h1034_gen : (![1, 0, 3, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 := by
    rw [← h1034_eq]
    exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 1, 5, 2, 6, 3, 7, 4] _ (by decide)
  have h3014_gen : (![3, 0, 1, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 := by
    rw [← h3014_eq]
    exact mem_elCycleGenerators_of_checkTourList (by decide) [0, 3, 7, 6, 2, 1, 5, 4] _ (by decide)
  exact ⟨⟨fun h ↦ not_mem_edgeLengthPolytope_8_4004 (hsub h), not_mem_edgeLengthPolytope_8_4004⟩,
    ⟨fun h ↦ not_mem_edgeLengthPolytope_8_0044 (hsub h), not_mem_edgeLengthPolytope_8_0044⟩,
    ⟨h1034_gen, h1034_ext⟩, ⟨h3014_gen, h3014_ext⟩⟩

/-- **Erratum 5 (Section 5 Figure 6 prose & Proof Sketch of Proposition 2.4, `main.tex` lines 770,
890)**:
On the Figure 6 instance (`n = 32`, `φ(1) = 8`, `φ(2) = 10`, `φ(3) = 7`, `g_1 = 8`, `g_2 = 2`,
`q = g_1 / g_2 = 4`):
1. Line 770 prints `{v ∈ [24] : v ≡_{g_2} 1} = {1, 3, ..., 31}` (`25, 27, 29, 31 ∉ [24]`, and the
   even-residue coset has `16` vertices vs. `12` in `[24]`) and prints `φ(2) = 6` (`cycleDist` `6`
   rather than `φ(2) = 10`).
2. Line 890 states the merged path visits `{v ∈ [n] : v ≡_{g_{j-1}} 1}` (`4` vertices vs. `16`) and
   allows `1 ≤ t ≤ g_{j-1} / g_j - 1` (`t ≡_2 1`); at `t = q - 1 = 3` (`q = 4`), the connecting edge
   `{0 + 3 * 10, 0 + 4 * 10} = {30, 8}` hits interior vertex `8 = 0 + 1 * 8` of the `t = 0` stage-1
   path (`0 → 8 → 16 → 24`), creating a cycle and degree `3` rather than a path.
3. Sharp repair (`blgCosetWalk_spec` / `snakeWalk`): using `0 ≤ t ≤ q - 2` in both parity branches
   produces a simple path visiting all `16` vertices of `{v : Fin 32 | v.val % 2 = 0}`. -/
theorem erratum_prop_hp_proof_sketch_and_fig6_prose (φ : Equiv.Perm (Fin (32 / 2)))
    (h1 : φ ⟨0, by decide⟩ = ⟨7, by decide⟩) (h2 : φ ⟨1, by decide⟩ = ⟨9, by decide⟩)
    (h3 : φ ⟨2, by decide⟩ = ⟨6, by decide⟩) :
    ((Finset.Icc 1 32).filter (fun v ↦ v % 2 = 1)).card = 16 ∧
      25 ∉ Finset.Icc 1 24 ∧ 25 ∈ (Finset.Icc 1 32).filter (fun v ↦ v % 2 = 1) ∧
      ((φ ⟨1, by decide⟩).val + 1 = 10 ∧ (10 : ℕ) ≠ 6) ∧
      (gSeq 32 φ 1 = 8 ∧ gSeq 32 φ 2 = 2 ∧ gSeq 32 φ 1 / gSeq 32 φ 2 = 4) ∧
      ((3 : ℕ) ≤ 4 - 1 ∧ 3 % 2 = 1 ∧
        (0 + 3 • (10 : Fin 32) = (30 : Fin 32) ∧ 0 + 4 • (10 : Fin 32) = (8 : Fin 32)) ∧
        ((8 : Fin 32) ∈ (blgCosetWalk 32 (by decide) φ 1).support ∧
          (8 : Fin 32) ≠ (0 : Fin 32) ∧ (8 : Fin 32) ≠ blgCosetEnd 32 (by decide) φ 1)) ∧
      ((blgCosetWalk 32 (by decide) φ 2).support.length = 16 ∧
        (blgCosetWalk 32 (by decide) φ 1).support.length = 4 ∧
        (blgCosetWalk 32 (by decide) φ 2).IsPath ∧
        ∀ v : Fin 32, v ∈ (blgCosetWalk 32 (by decide) φ 2).support ↔ v.val % 2 = 0) := by
  obtain ⟨_, _, hg2, _, _, _, _, _⟩ := figure6_blg_32_example φ h1 h2 h3
  have hg1 : gSeq 32 φ 1 = 8 := (figure6_blg_32_example φ h1 h2 h3).2.1
  obtain ⟨hmem1, _, _⟩ := blgCosetWalk_spec (n := 32) (by decide) φ 1
  obtain ⟨hmem2, hpath2, _⟩ := blgCosetWalk_spec (n := 32) (by decide) φ 2
  have hlen1 : (blgCosetWalk 32 (by decide) φ 1).support.length = 4 := by
    rw [Walk.length_support, blgCosetWalk_length (n := 32) (by decide) φ 1, hg1]
  have hlen2 : (blgCosetWalk 32 (by decide) φ 2).support.length = 16 := by
    rw [Walk.length_support, blgCosetWalk_length (n := 32) (by decide) φ 2, hg2]
  have hδ : (⟨(φ ⟨0, Nat.div_pos (by decide : 2 ≤ 32) two_pos⟩).val + 1, by
      have := (φ ⟨0, Nat.div_pos (by decide : 2 ≤ 32) two_pos⟩).isLt; omega⟩ : Fin 32) = 8 :=
    Fin.ext (by simp only [Fin.val_mk, h1]; rfl)
  have hend1 : blgCosetEnd 32 (by decide) φ 1 = 24 := by
    rw [blgCosetEnd_one (by decide) φ, hg1, hδ]
    decide
  refine ⟨by decide, by decide, by decide, ⟨by rw [h2], by decide⟩,
    ⟨hg1, hg2, by rw [hg1, hg2]⟩, ⟨by decide, by decide, ⟨by decide, by decide⟩, ?_⟩,
    ⟨hlen2, hlen1, hpath2, fun v ↦ by rw [hmem2 v, hg2]⟩⟩
  refine ⟨(hmem1 (8 : Fin 32)).mpr (by rw [hg1]; decide), by decide, ?_⟩
  rw [hend1]; decide

end Errata

end Papers.arxiv_2506_10758
