module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import Papers.arxiv_2510_26410.Defs
public import Papers.arxiv_2510_26410.InverseCliqueBounds
public import Papers.arxiv_2510_26410.MultipartiteDefs

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
import Papers.arxiv_2510_26410.ClassicalCorollaries
import Papers.arxiv_2510_26410.LocalTuranDegree
import Papers.arxiv_2510_26410.LocalizedWilfAndAC
import Papers.arxiv_2510_26410.MainSpectralTuran
import Papers.arxiv_2510_26410.WeightedMotzkinStraus
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Example, Joint Non-Vacuity Witnesses, and Errata Disproofs (`arXiv:2510.26410`)

Formalizes:
1. **Example 1.1 (`example`, `fig:example-graph`)**: the 5-vertex non-regular weighted complete
   3-partite graph attaining equality in `thm:main` with `weightedSpectralRadius = 2 * √3`.
2. **Joint non-vacuity and sharpness checks**: concrete intended-domain witnesses satisfying both
   hypotheses and conclusions of `thm_main_eq_iff`, `coro_weighted_edwards_elphick`,
   `coro_weighted_cvetkovic`, `coro_hong`, `thm_local_turan_degree_eq_iff`,
   `thm_spectral_localized_turan_vertex_eq_iff`, `thm_ac_eq_iff`, `coro_liu_ning_26_eq_iff`,
   `coro_spectral_vertex_degree_localized_eq_iff`, `lem_property_p` (`C₄` vs `K₃`), and
   `thm_lowerbound_ce_components` (`2 K₂`).
3. **Formal errata disproofs**: counterexamples establishing the missing hypotheses and false
   equality/monotonicity claims in the paper's `lem:generalized-MS-inequality`,
   `coro:weighted-MS-inequality` (both equality and proof step), `thm:main` (zero-weight edges
   and empty edge set), `coro:Liu-Ning-26` (empty edge set), and
   `coro:spectral-vertex-degree-localized` (empty edge set).

## Main declarations

- **Section 1**: `exampleGraph`, `exampleWeight`, `exampleWeight_symm`,
  `exampleWeight_ne_zero`, `exampleExtremalVec`, `exampleGraph_isCompleteMultipartiteOn`,
  `exampleGraph_not_regular`, `exampleWeight_extremal`, `example_spectralRadius_eq`.
- **Section 2**: `joint_witness_thm_main_eq_iff`,
  `joint_witness_coro_weighted_edwards_elphick`, `joint_witness_coro_weighted_cvetkovic`,
  `joint_witness_unweighted_equipartite`, `not_hasExternalCliqueNeighbor_top_fin_three`,
  `hasExternalCliqueNeighbor_cycleGraph_four`, `joint_witness_lem_property_p`,
  `twoMatchingsGraph`, `hasNoIsolatedVertices_twoMatchingsGraph`,
  `sum_inv_edgeCliqueNum_twoMatchingsGraph`, `sharpness_thm_lowerbound_ce_components`.
- **Section 3**: `k3UnionK2`, `erratum_generalized_ms_eq_counterexample`,
  `erratum_weighted_ms_eq_counterexample`, `erratum_weighted_ms_proof_step_counterexample`,
  `erratum_thm_main_zero_weight_counterexample`, `erratum_empty_edge_set_counterexample`,
  `erratum_empty_vertex_set_chromatic_counterexample`.

## Source correspondence

Corresponds to Example 1.1 (`example`, `fig:example-graph`), Theorem 1.1 (`thm:main`),
Corollary 1.1 (`coro:Liu-Ning-26`), Theorem 1.2 (`thm:lowerbound-c(e)`), Lemma 3.2
(`lem:generalized-MS-inequality`), Corollary 3.1 (`coro:weighted-MS-inequality`), Lemma 5.1
(`Lem:Property-P`), and Section 2 corollaries of `arXiv:2510.26410`.

## Formalization Notes

Provides the compiling counterexamples documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 1. Example 1.1 (`example`, `fig:example-graph`) -/

section ExampleOneOne

/-- The complete 3-partite graph on `Fin 5` with parts `{0}`, `{1, 2}`, and `{3, 4}`
(`fig:example-graph`). -/
@[expose, nolint defsWithUnderscore]
def exampleGraph : SimpleGraph (Fin 5) where
  Adj u v := (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) u ≠ ![0, 1, 1, 2, 2] v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Decidable adjacency for `exampleGraph`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj := fun u v ↦ by
  dsimp [exampleGraph]; infer_instance

theorem exampleGraph_def :
    exampleGraph = SimpleGraph.mk
      (fun u v : Fin 5 ↦ (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) u ≠ ![0, 1, 1, 2, 2] v) :=
  rfl

@[simp]
theorem exampleGraph_adj (u v : Fin 5) :
    exampleGraph.Adj u v ↔ (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) u ≠ ![0, 1, 1, 2, 2] v :=
  Iff.rfl

/-- Symmetric edge weights from the weighted complete 3-partite example (`fig:example-graph`) of
`arXiv:2510.26410`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exampleWeight (u v : Fin 5) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Real.sqrt 2
  else if (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 0) then Real.sqrt 6 / 2
  else if (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 1) then Real.sqrt 2 / 2
  else if (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 2) then 1
  else 0

theorem exampleWeight_def :
    exampleWeight = fun u v : Fin 5 ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
      else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Real.sqrt 2
      else if (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 0) then Real.sqrt 6 / 2
      else if (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 1) then Real.sqrt 2 / 2
      else if (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 2) then 1
      else 0 :=
  rfl

@[simp]
theorem exampleWeight_apply (u v : Fin 5) :
    exampleWeight u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
      else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Real.sqrt 2
      else if (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 0) then Real.sqrt 6 / 2
      else if (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 1) then Real.sqrt 2 / 2
      else if (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ ((u = 3 ∨ u = 4) ∧ v = 2) then 1
      else 0 :=
  rfl

/-- Symmetry of `exampleWeight`. -/
theorem exampleWeight_symm (u v : Fin 5) : exampleWeight u v = exampleWeight v u := by
  fin_cases u <;> fin_cases v <;> simp

/-- Every edge of `exampleGraph` carries a nonzero weight under `exampleWeight`. -/
theorem exampleWeight_ne_zero (u v : Fin 5) (h : exampleGraph.Adj u v) :
    exampleWeight u v ≠ 0 := by
  fin_cases u <;> fin_cases v <;> simp_all

/-- Extremal vector `w = 3^(1/4) (1, √3/3, √6/3, √2/2, √2/2)^T` for `exampleGraph`
(`fig:example-graph`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exampleExtremalVec : Fin 5 → ℝ :=
  Real.sqrt (Real.sqrt 3) •
    ![1, Real.sqrt 3 / 3, Real.sqrt 6 / 3, Real.sqrt 2 / 2, Real.sqrt 2 / 2]

theorem exampleExtremalVec_def :
    exampleExtremalVec =
      Real.sqrt (Real.sqrt 3) •
        ![1, Real.sqrt 3 / 3, Real.sqrt 6 / 3, Real.sqrt 2 / 2, Real.sqrt 2 / 2] :=
  rfl

@[simp]
theorem exampleExtremalVec_apply (v : Fin 5) :
    exampleExtremalVec v =
      Real.sqrt (Real.sqrt 3) *
        (![1, Real.sqrt 3 / 3, Real.sqrt 6 / 3, Real.sqrt 2 / 2, Real.sqrt 2 / 2] : Fin 5 → ℝ)
          v :=
  rfl

private lemma exampleGraph_support_eq_univ : exampleGraph.support = Set.univ := by
  ext v
  simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]
  exact ⟨![1, 0, 0, 0, 0] v, by fin_cases v <;> decide⟩

/-- `exampleGraph` is complete 3-partite on its full support with parts `{0}`, `{1, 2}`, `{3, 4}`.
-/
theorem exampleGraph_isCompleteMultipartiteOn :
    IsCompleteMultipartiteOn exampleGraph exampleGraph.support ![{0}, {1, 2}, {3, 4}] := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i u hu v hv huv hadj ↦ ?_,
    fun i j hij u hu v hv ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | contradiction | decide
  · rw [exampleGraph_support_eq_univ]
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨![0, 1, 1, 2, 2] v, by fin_cases v <;> decide⟩
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all
  · fin_cases i <;> fin_cases j <;> try contradiction
    all_goals fin_cases u <;> fin_cases v <;> simp_all

/-- `exampleGraph` is non-regular: vertex `0` has degree `4` while vertex `1` has degree `3`. -/
theorem exampleGraph_not_regular : exampleGraph.degree 0 = 4 ∧ exampleGraph.degree 1 = 3 := by
  constructor <;> decide

private lemma frobeniusNorm_sq_exampleWeight :
    ‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ ^ 2 = 18 := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_five, SimpleGraph.edgeWeightedAdjMatrix_apply]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  norm_num [exampleGraph_adj, exampleWeight_apply, div_pow, hsq2, hsq6]

private lemma frobeniusNorm_exampleWeight :
    ‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ = 3 * Real.sqrt 2 := by
  have hsq : ‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ ^ 2 = (3 * Real.sqrt 2) ^ 2 := by
    rw [frobeniusNorm_sq_exampleWeight]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hnn1 : 0 ≤ ‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ := norm_nonneg _
  have hnn2 : 0 ≤ 3 * Real.sqrt 2 := by positivity
  nlinarith

/-- The weighted graph `(exampleGraph, exampleWeight)` satisfies `IsWeightedTuranExtremal`. -/
theorem exampleWeight_extremal : IsWeightedTuranExtremal exampleGraph exampleWeight := by
  let P : Fin 3 → Finset (Fin 5) := ![{0}, {1, 2}, {3, 4}]
  have hrt6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h4 : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (Real.sqrt_nonneg 3)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨3, P, exampleExtremalVec, 1, by omega, exampleGraph_isCompleteMultipartiteOn,
    Or.inl rfl, ?_, ?_⟩
  · have hex : ∀ a b : Fin 5,
        (∃ i : Fin 3, a ∈ (![{0}, {1, 2}, {3, 4}] : Fin 3 → Finset (Fin 5)) i ∧
          b ∉ (![{0}, {1, 2}, {3, 4}] : Fin 3 → Finset (Fin 5)) i) ↔ exampleGraph.Adj a b := by
      intro a b
      rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
      fin_cases a <;> fin_cases b <;> decide
    ext a b
    rw [SimpleGraph.edgeWeightedAdjMatrix_apply, Matrix.smul_apply, one_smul,
      sum_vecMulVec_partVec_complPartVec_apply exampleGraph_isCompleteMultipartiteOn.2.1]
    simp_rw [hex]
    fin_cases a <;> fin_cases b <;>
      simp [exampleGraph_adj, exampleWeight_apply, exampleExtremalVec_apply, hrt6] <;>
      ring_nf <;> simp only [h4] <;> ring_nf <;> norm_num [h3, h2] <;> ring
  · have hu_dot : exampleExtremalVec ⬝ᵥ exampleExtremalVec = 3 * Real.sqrt 3 := by
      simp only [dotProduct, Fin.sum_univ_five, exampleExtremalVec_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← sq, mul_pow, div_pow, h4,
        hrt6, h3, h2]
      ring
    have hrhs :
        exampleExtremalVec ⬝ᵥ exampleExtremalVec -
            Real.sqrt (1 - 1 / ((3 : ℕ) : ℝ)) *
              ‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ =
          Real.sqrt 3 := by
      rw [hu_dot, frobeniusNorm_exampleWeight, Nat.cast_ofNat,
        show (1 - 1 / (3 : ℝ)) = 2 / 3 by norm_num, Real.sqrt_div (by norm_num)]
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h3ne]
      nlinarith [h3, h2]
    have hpart0 : partVec (P 0) exampleExtremalVec ⬝ᵥ partVec (P 0) exampleExtremalVec =
        Real.sqrt 3 := by
      simp [P, dotProduct, partVec_apply, exampleExtremalVec_apply]
    have hpart1 : partVec (P 1) exampleExtremalVec ⬝ᵥ partVec (P 1) exampleExtremalVec =
        Real.sqrt 3 := by
      simp [P, dotProduct, Fin.sum_univ_five, partVec_apply, exampleExtremalVec_apply, hrt6,
        ← sq, mul_pow, div_pow, h4, h3, h2]
      ring
    have hpart2 : partVec (P 2) exampleExtremalVec ⬝ᵥ partVec (P 2) exampleExtremalVec =
        Real.sqrt 3 := by
      simp [P, dotProduct, Fin.sum_univ_five, partVec_apply, exampleExtremalVec_apply,
        ← sq, mul_pow, div_pow, h4, h2]
      ring
    intro i; rw [hrhs]
    fin_cases i <;> [exact hpart0; exact hpart1; exact hpart2]

/-- The spectral radius of `(exampleGraph, exampleWeight)` is `2 * √3`. -/
theorem example_spectralRadius_eq :
    weightedSpectralRadius exampleGraph exampleWeight = 2 * Real.sqrt 3 := by
  rw [thm_main_eq_of_extremal exampleGraph exampleWeight_symm exampleWeight_extremal,
    weightedTuranBound_def]
  have hcl := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support (by omega : 2 ≤ 3)
    exampleGraph_isCompleteMultipartiteOn).2
  have hcongr :
      ∑ e ∈ exampleGraph.edgeFinset,
          edgeCliqueFactor exampleGraph e *
            (Sym2.lift ⟨exampleWeight, exampleWeight_symm⟩ e) ^ 2 =
        (2 / 3 : ℝ) *
          ∑ e ∈ exampleGraph.edgeFinset,
            (Sym2.lift ⟨exampleWeight, exampleWeight_symm⟩ e) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v => rw [edgeCliqueFactor_def, hcl u v (exampleGraph.mem_edgeFinset.mp he)]; norm_num
  rw [hcongr,
    show 2 * ((2 / 3 : ℝ) * ∑ e ∈ exampleGraph.edgeFinset,
        (Sym2.lift ⟨exampleWeight, exampleWeight_symm⟩ e) ^ 2) =
      (2 / 3 : ℝ) * (2 * ∑ e ∈ exampleGraph.edgeFinset,
        (Sym2.lift ⟨exampleWeight, exampleWeight_symm⟩ e) ^ 2) by ring,
    ← frobeniusNorm_sq_edgeWeightedAdjMatrix exampleGraph exampleWeight exampleWeight_symm,
    frobeniusNorm_sq_exampleWeight, show (2 / 3 : ℝ) * 18 = 2 ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end ExampleOneOne

/-! ### 2. Joint Non-Vacuity Checks for Main Theorems -/

section JointNonVacuity

/-- Joint non-vacuity check for `thm_main_eq_iff` on `(exampleGraph, exampleWeight)`. -/
theorem joint_witness_thm_main_eq_iff :
    exampleGraph.edgeFinset.Nonempty ∧
      (∀ u v, exampleGraph.Adj u v → exampleWeight u v ≠ 0) ∧
      IsWeightedTuranExtremal exampleGraph exampleWeight ∧
      weightedSpectralRadius exampleGraph exampleWeight =
        weightedTuranBound exampleGraph exampleWeight exampleWeight_symm := by
  have hE : exampleGraph.edgeFinset.Nonempty :=
    ⟨s(0, 1), exampleGraph.mem_edgeFinset.mpr (by decide)⟩
  exact ⟨hE, exampleWeight_ne_zero, exampleWeight_extremal,
    (thm_main_eq_iff exampleGraph exampleWeight_symm hE exampleWeight_ne_zero).mpr
      exampleWeight_extremal⟩

/-- Joint non-vacuity check for `coro_weighted_edwards_elphick` on
`(exampleGraph, exampleWeight)`. -/
theorem joint_witness_coro_weighted_edwards_elphick :
    exampleGraph.edgeWeightedAdjMatrix exampleWeight ≠ 0 ∧
      exampleGraph.chromaticNumber.toNat = 3 ∧
      3 ≤ (exampleGraph.chromaticNumber.toNat : ℝ) ∧
      1 + weightedSpectralRadius exampleGraph exampleWeight ^ 2 /
          (‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ ^ 2 -
            weightedSpectralRadius exampleGraph exampleWeight ^ 2) ≤
        (exampleGraph.chromaticNumber.toNat : ℝ) ∧
      1 + weightedSpectralRadius exampleGraph exampleWeight ^ 2 /
          (‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ ^ 2 -
            weightedSpectralRadius exampleGraph exampleWeight ^ 2) =
        (exampleGraph.chromaticNumber.toNat : ℝ) := by
  have hne : exampleGraph.edgeWeightedAdjMatrix exampleWeight ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [SimpleGraph.edgeWeightedAdjMatrix_apply, exampleGraph_adj, exampleWeight_apply] at h01
  have hcol : exampleGraph.Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) fun {u v} h ↦ by
      simpa [exampleGraph_adj] using h⟩
  have hω : exampleGraph.cliqueNum = 3 :=
    cliqueNum_eq_of_isCompleteMultipartiteOn_support (by omega : 2 ≤ 3)
      exampleGraph_isCompleteMultipartiteOn
  have h3_le : (3 : ℕ∞) ≤ exampleGraph.chromaticNumber := by
    have h := exampleGraph.cliqueNum_le_chromaticNumber; rwa [hω] at h
  have hχ_eq : exampleGraph.chromaticNumber = 3 := le_antisymm hcol.chromaticNumber_le h3_le
  have hχ_toNat : exampleGraph.chromaticNumber.toNat = 3 := by rw [hχ_eq]; rfl
  have heq :
      1 + weightedSpectralRadius exampleGraph exampleWeight ^ 2 /
          (‖exampleGraph.edgeWeightedAdjMatrix exampleWeight‖ ^ 2 -
            weightedSpectralRadius exampleGraph exampleWeight ^ 2) =
        (exampleGraph.chromaticNumber.toNat : ℝ) := by
    rw [example_spectralRadius_eq, frobeniusNorm_sq_exampleWeight, hχ_toNat, mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hne, hχ_toNat, by rw [hχ_toNat]; norm_num,
    coro_weighted_edwards_elphick exampleGraph exampleWeight_symm, heq⟩

/-- Joint non-vacuity check for `coro_weighted_cvetkovic` on a genuine non-uniform weighted `K_3`
with edge weights `w(0,1) = 1`, `w(0,2) = 1`, `w(1,2) = 1 / 2`. -/
theorem joint_witness_coro_weighted_cvetkovic :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Fin 3 → Fin 3 → ℝ :=
      fun u v ↦ if u = v then 0 else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1 / 2 else 1
    ∃ hw : ∀ u v, w u v = w v u,
      G.edgeWeightedAdjMatrix w ≠ 0 ∧
        w 0 1 = 1 ∧ w 0 2 = 1 ∧ w 1 2 = 1 / 2 ∧
        ‖G.edgeWeightedAdjMatrix w‖ ^ 2 ≤ 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e ∧
        1 + weightedSpectralRadius G w /
            ((Fintype.card (Fin 3) : ℝ) - weightedSpectralRadius G w) ≤
          (G.chromaticNumber.toNat : ℝ) := by
  intro G w
  have hw : ∀ u v, w u v = w v u := fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [w]
  have hne : G.edgeWeightedAdjMatrix w ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [G, w, SimpleGraph.edgeWeightedAdjMatrix_apply] at h01
  have hE : G.edgeFinset = ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
  have hsum_w : 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e = 5 := by
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk]; norm_num [w]
  have hnorm_sq : ‖G.edgeWeightedAdjMatrix w‖ ^ 2 = 9 / 2 := by
    rw [frobeniusNorm_sq_edgeWeightedAdjMatrix G w hw, hE,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk]; norm_num [w]
  have hcond :
      ‖G.edgeWeightedAdjMatrix w‖ ^ 2 ≤ 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
    linarith
  exact ⟨hw, hne, by norm_num [w], by norm_num [w], by norm_num [w], hcond,
    coro_weighted_cvetkovic G hw hcond⟩

/-- Joint non-vacuity check for `coro_hong`, `thm_local_turan_degree_eq_iff`,
`thm_spectral_localized_turan_vertex_eq_iff`, `thm_ac_eq_iff`, `coro_liu_ning_26_eq_iff`, and
`coro_spectral_vertex_degree_localized_eq_iff` on `SimpleGraph.completeEquipartiteGraph 3 2`. -/
theorem joint_witness_unweighted_equipartite :
    let G := SimpleGraph.completeEquipartiteGraph 3 2
    (∀ v, 1 ≤ G.degree v) ∧ G.edgeFinset.Nonempty ∧ G ≠ ⊥ ∧ 3 ≤ G.cliqueNum ∧
      IsRegularCompleteMultipartite G ∧ IsRegularCompleteMultipartite (G.induce G.support) ∧
      G.adjSpectralRadius ≤
        Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 3 × Fin 2) : ℝ) + 1) ∧
      ∑ v, (G.degree v : ℝ) * vertexCliqueFactor G v = (∑ v, vertexCliqueFactor G v) ^ 2 ∧
      G.adjSpectralRadius = ∑ v, vertexCliqueFactor G v ∧
      (#G.edgeFinset : ℝ) =
        ((Fintype.card (Fin 3 × Fin 2) : ℝ) / 2) * ∑ v, vertexCliqueFactor G v ∧
      G.adjSpectralRadius = Real.sqrt (2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e) ∧
      G.adjSpectralRadius =
        Real.sqrt (∑ v, (G.degree v : ℝ) * vertexCliqueFactor G v) := by
  intro G
  have hdeg : ∀ v, 1 ≤ G.degree v := fun v ↦ by
    rw [SimpleGraph.degree_completeEquipartiteGraph]; norm_num
  have hadj01 : G.Adj (0, 0) (1, 0) := by simp [G]
  have hE : G.edgeFinset.Nonempty := ⟨s((0, 0), (1, 0)), G.mem_edgeFinset.mpr hadj01⟩
  have hbot : G ≠ ⊥ := fun h ↦ by rw [h] at hadj01; exact hadj01
  have hω3 : 3 ≤ G.cliqueNum := by
    let K : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
    have hK_cliq : G.IsClique (K : Set (Fin 3 × Fin 2)) := by
      intro u hu v hv huv
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | simp [G]
    simpa [show #K = 3 by decide] using hK_cliq.card_le_cliqueNum
  have hreg : IsRegularCompleteMultipartite G :=
    ⟨3, 2, by omega, by omega, ⟨SimpleGraph.Iso.refl⟩⟩
  have hsupp_all : ∀ v : Fin 3 × Fin 2, v ∈ G.support := fun v ↦ by
    rw [SimpleGraph.mem_support, ← G.degree_pos_iff_exists_adj v]; exact hdeg v
  let iso_ind : G.induce G.support ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hsupp_all v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hreg_ind : IsRegularCompleteMultipartite (G.induce G.support) :=
    ⟨3, 2, by omega, by omega, ⟨iso_ind⟩⟩
  exact ⟨hdeg, hE, hbot, hω3, hreg, hreg_ind, coro_hong G hdeg,
    (thm_local_turan_degree_eq_iff G).mpr (Or.inr hreg_ind),
    (thm_spectral_localized_turan_vertex_eq_iff G).mpr (Or.inr hreg_ind),
    (thm_ac_eq_iff G).mpr (Or.inr hreg),
    (coro_liu_ning_26_eq_iff G hE).mpr (Or.inr ⟨hω3, hreg_ind⟩),
    (coro_spectral_vertex_degree_localized_eq_iff G hE).mpr (Or.inr ⟨hω3, hreg_ind⟩)⟩

/-- `K₃` does not satisfy Property P (`HasExternalCliqueNeighbor`), whereas `C₄` does. -/
theorem not_hasExternalCliqueNeighbor_top_fin_three :
    ¬ HasExternalCliqueNeighbor (⊤ : SimpleGraph (Fin 3)) := by
  intro hP
  rw [hasExternalCliqueNeighbor_iff] at hP
  have hmax : Maximal (⊤ : SimpleGraph (Fin 3)).IsClique (Set.univ : Set (Fin 3)) :=
    ⟨SimpleGraph.IsClique.top _, fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  obtain ⟨w, hw, _⟩ := hP Set.univ hmax 0 (Set.mem_univ _)
  exact hw (Set.mem_univ w)

/-- `C₄` satisfies Property P (`HasExternalCliqueNeighbor`), providing an isolated-vertex-free
graph satisfying Property P. -/
theorem hasExternalCliqueNeighbor_cycleGraph_four :
    HasExternalCliqueNeighbor (SimpleGraph.cycleGraph 4) := by
  rw [hasExternalCliqueNeighbor_iff]
  intro s ⟨hscliq, _⟩ v hv
  fin_cases v
  · by_cases h1 : (1 : Fin 4) ∈ s
    · exact ⟨3, fun h3 ↦ absurd (hscliq h1 h3 (by decide)) (by decide), by decide⟩
    · exact ⟨1, h1, by decide⟩
  · by_cases h2 : (2 : Fin 4) ∈ s
    · exact ⟨0, fun h0 ↦ absurd (hscliq h2 h0 (by decide)) (by decide), by decide⟩
    · exact ⟨2, h2, by decide⟩
  · by_cases h3 : (3 : Fin 4) ∈ s
    · exact ⟨1, fun h1 ↦ absurd (hscliq h3 h1 (by decide)) (by decide), by decide⟩
    · exact ⟨3, h3, by decide⟩
  · by_cases h0 : (0 : Fin 4) ∈ s
    · exact ⟨2, fun h2 ↦ absurd (hscliq h0 h2 (by decide)) (by decide), by decide⟩
    · exact ⟨0, h0, by decide⟩

/-- Joint non-vacuity check for `lem_property_p` on `C₄`. -/
theorem joint_witness_lem_property_p :
    (SimpleGraph.cycleGraph 4).HasNoIsolatedVertices ∧
      HasExternalCliqueNeighbor (SimpleGraph.cycleGraph 4) ∧
      (Fintype.card (Fin 4) : ℝ) / 2 ≤
        ∑ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset,
          1 / ((SimpleGraph.cycleGraph 4).edgeCliqueNum e : ℝ) := by
  have hnoiso : (SimpleGraph.cycleGraph 4).HasNoIsolatedVertices := fun v ↦ by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
  exact ⟨hnoiso, hasExternalCliqueNeighbor_cycleGraph_four,
    lem_property_p (SimpleGraph.cycleGraph 4) hnoiso hasExternalCliqueNeighbor_cycleGraph_four⟩

/-- Two disjoint edges (`2 K₂`) on `Fin 4`, testing tightness of the component-count
correction in `thm_lowerbound_ce_components`. -/
@[expose, nolint defsWithUnderscore]
def twoMatchingsGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ hab ↦ by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ ha ↦ by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Decidable adjacency for `twoMatchingsGraph`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelTwoMatchingsGraphAdj :
    DecidableRel twoMatchingsGraph.Adj := fun a b ↦ by
  dsimp [twoMatchingsGraph]; infer_instance

/-- `twoMatchingsGraph` (`2 K₂`) has no isolated vertices. -/
theorem hasNoIsolatedVertices_twoMatchingsGraph : twoMatchingsGraph.HasNoIsolatedVertices := by
  intro v; fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩

/-- On `twoMatchingsGraph` (`2 K₂`), `∑ e ∈ E, 1 / cl(e) = 1`. -/
theorem sum_inv_edgeCliqueNum_twoMatchingsGraph :
    ∑ e ∈ twoMatchingsGraph.edgeFinset, 1 / (twoMatchingsGraph.edgeCliqueNum e : ℝ) = 1 := by
  have heq : twoMatchingsGraph.edgeFinset = {s(0, 1), s(2, 3)} := by decide
  have hcl01 : twoMatchingsGraph.edgeCliqueNum s(0, 1) = 2 := by
    refine le_antisymm ?_
      (twoMatchingsGraph.two_le_edgeCliqueNum_of_adj (u := (0 : Fin 4)) (v := 1) (by decide))
    obtain ⟨K, hK, h0K, _⟩ := twoMatchingsGraph.exists_isNClique_edgeCliqueNum
      (u := (0 : Fin 4)) (v := 1) (by decide)
    have hsub : K ⊆ ({0, 1} : Finset (Fin 4)) := fun z hz ↦ by
      fin_cases z <;> try decide
      · exact absurd (hK.isClique h0K hz (by decide)) (by decide)
      · exact absurd (hK.isClique h0K hz (by decide)) (by decide)
    exact hK.card_eq ▸ Finset.card_le_card hsub
  have hcl23 : twoMatchingsGraph.edgeCliqueNum s(2, 3) = 2 := by
    refine le_antisymm ?_
      (twoMatchingsGraph.two_le_edgeCliqueNum_of_adj (u := (2 : Fin 4)) (v := 3) (by decide))
    obtain ⟨K, hK, h2K, _⟩ := twoMatchingsGraph.exists_isNClique_edgeCliqueNum
      (u := (2 : Fin 4)) (v := 3) (by decide)
    have hsub : K ⊆ ({2, 3} : Finset (Fin 4)) := fun z hz ↦ by
      fin_cases z <;> try decide
      · exact absurd (hK.isClique h2K hz (by decide)) (by decide)
      · exact absurd (hK.isClique h2K hz (by decide)) (by decide)
    exact hK.card_eq ▸ Finset.card_le_card hsub
  rw [heq, Finset.sum_pair (by decide), hcl01, hcl23]
  norm_num

/-- Sharpness check for `thm_lowerbound_ce_components` on `2 K₂`:
`c(2 K₂) = 2` and `(|V| - c(2 K₂)) / 2 = 1 = ∑ e ∈ E(2 K₂), 1 / cl(e)`. -/
theorem sharpness_thm_lowerbound_ce_components :
    Nat.card twoMatchingsGraph.ConnectedComponent = 2 ∧
      ((Fintype.card (Fin 4) : ℝ) - (Nat.card twoMatchingsGraph.ConnectedComponent : ℝ)) / 2 =
        ∑ e ∈ twoMatchingsGraph.edgeFinset, 1 / (twoMatchingsGraph.edgeCliqueNum e : ℝ) := by
  have hcard_c : Nat.card twoMatchingsGraph.ConnectedComponent = 2 := by
    classical
    have : Fintype twoMatchingsGraph.ConnectedComponent := Fintype.ofFinite _
    let c0 := twoMatchingsGraph.connectedComponentMk 0
    let c2 := twoMatchingsGraph.connectedComponentMk 2
    have hc_ne : c0 ≠ c2 := fun h ↦ by
      have hreach : twoMatchingsGraph.Reachable 0 2 := SimpleGraph.ConnectedComponent.exact h
      obtain ⟨p⟩ := hreach
      have hsub : ∀ {a b : Fin 4}, twoMatchingsGraph.Walk a b →
          (a.1 < 2 → b.1 < 2) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx
          have hy : y.1 < 2 := by fin_cases x <;> fin_cases y <;> simp_all [twoMatchingsGraph]
          exact ih hy
      exact absurd (hsub p (by decide)) (by decide)
    have huniv : (Finset.univ : Finset twoMatchingsGraph.ConnectedComponent) = {c0, c2} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
      fin_cases v
      · exact Or.inl rfl
      · left
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by decide))
      · exact Or.inr rfl
      · right
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by decide))
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hc_ne]
  refine ⟨hcard_c, ?_⟩
  rw [sum_inv_edgeCliqueNum_twoMatchingsGraph, hcard_c]
  norm_num

end JointNonVacuity

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section SourceErrata

/-- Disjoint union `K_3 ⊔ K_2` on `Fin 5` (`{0, 1, 2}` induces `K_3`, `{3, 4}` induces `K_2`). -/
@[expose, nolint defsWithUnderscore]
def k3UnionK2 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b⟩ ↦ ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `k3UnionK2`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelK3UnionK2Adj : DecidableRel k3UnionK2.Adj := fun u v ↦ by
  dsimp [k3UnionK2]; infer_instance

theorem k3UnionK2_def :
    k3UnionK2 = SimpleGraph.mk
      (fun u v : Fin 5 ↦ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))) :=
  rfl

@[simp]
theorem k3UnionK2_adj (u v : Fin 5) :
    k3UnionK2.Adj u v ↔ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1)) :=
  Iff.rfl

private lemma not_exists_isCompleteMultipartiteOn_card_lt {V : Type*} {G : SimpleGraph V}
    {r : ℕ} {S : Finset V} (hlt : #S < r)
    (h : ∃ P : Fin r → Finset V, IsCompleteMultipartiteOn G (S : Set V) P) : False := by
  rcases h with ⟨P, hP⟩
  let f : Fin r → S := fun i ↦
    ⟨(hP.1 i).choose, by
      have hmem : (hP.1 i).choose ∈ ⋃ j : Fin r, (P j : Set V) :=
        Set.mem_iUnion.mpr ⟨i, (hP.1 i).choose_spec⟩
      exact Finset.mem_coe.mp ((Set.ext_iff.mp hP.2.2.1 _).mp hmem)⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hval : (hP.1 i).choose = (hP.1 j).choose := congrArg Subtype.val hij
    exact Finset.disjoint_left.mp (hP.2.1 hne) (hP.1 i).choose_spec
      (hval ▸ (hP.1 j).choose_spec)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- **Erratum 1 (`lem:generalized-MS-inequality`)**: `K_3 ⊔ K_2` has no isolated
vertices and `ω = 3`, yet `x = (0, 0, 0, 1/2, 1/2)` attains `xᵀ (W(G) ⊙ A(G)) x = 1` while its
support `{3, 4}` has only 2 vertices and cannot be complete `3`-partite. -/
theorem erratum_generalized_ms_eq_counterexample :
    let x : Fin 5 → ℝ := ![0, 0, 0, 1 / 2, 1 / 2]
    k3UnionK2.HasNoIsolatedVertices ∧ k3UnionK2.cliqueNum = 3 ∧ IsSimplexVec x ∧
      x ⬝ᵥ ((vertexCliqueWeightMatrix k3UnionK2 ⊙ k3UnionK2.adjMatrix ℝ) *ᵥ x) = 1 ∧
      ¬ ∃ P : Fin k3UnionK2.cliqueNum → Finset (Fin 5),
        IsCompleteMultipartiteOn k3UnionK2 {v | 0 < x v} P := by
  intro x
  have hnoiso : k3UnionK2.HasNoIsolatedVertices := fun v ↦
    ⟨![1, 0, 0, 4, 3] v, by fin_cases v <;> decide⟩
  have hω : k3UnionK2.cliqueNum = 3 := by
    have h3 : 3 ≤ k3UnionK2.cliqueNum :=
      (by decide : #({0, 1, 2} : Finset (Fin 5)) = 3) ▸
        SimpleGraph.IsClique.card_le_cliqueNum (G := k3UnionK2) (by decide)
    refine le_antisymm ?_ h3
    obtain ⟨K, hK⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := k3UnionK2)
    rw [← hK.card_eq]
    by_cases h0 : ∃ u ∈ K, u.1 < 3
    · obtain ⟨u, huK, hu3⟩ := h0
      have hsub : K ⊆ ({0, 1, 2} : Finset (Fin 5)) := fun z hz ↦ by
        have hz3 : z.1 < 3 := by
          by_contra! hge
          have hadj := hK.isClique huK hz (Fin.ne_of_val_ne (by omega))
          rw [k3UnionK2_adj] at hadj
          omega
        fin_cases z <;> first | decide | exact absurd hz3 (by decide)
      exact (Finset.card_le_card hsub).trans (by decide)
    · push Not at h0
      have hsub : K ⊆ ({3, 4} : Finset (Fin 5)) := fun z hz ↦ by
        have := h0 z hz; fin_cases z <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
  have hx_simp : IsSimplexVec x := by
    refine ⟨fun v ↦ by fin_cases v <;> norm_num [x], ?_⟩
    simp only [Fin.sum_univ_five, x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hcl_34 : ∀ v ∈ ({3, 4} : Finset (Fin 5)), k3UnionK2.vertexCliqueNum v = 2 := by
    intro v hv
    have h2 : 2 ≤ k3UnionK2.vertexCliqueNum v := by
      rcases Finset.mem_insert.mp hv with rfl | hv4
      · exact SimpleGraph.two_le_vertexCliqueNum_of_adj (u := (3 : Fin 5)) (v := 4) (by decide)
      · rw [Finset.mem_singleton.mp hv4]
        exact SimpleGraph.two_le_vertexCliqueNum_of_adj (u := (4 : Fin 5)) (v := 3) (by decide)
    refine le_antisymm ?_ h2
    obtain ⟨K, hK, hvK⟩ := k3UnionK2.exists_isNClique_vertexCliqueNum v
    have hsub : K ⊆ ({3, 4} : Finset (Fin 5)) := fun z hz ↦ by
      fin_cases z <;> try decide
      all_goals
        rcases Finset.mem_insert.mp hv with rfl | hv4
        · exact absurd (hK.isClique hvK hz (by decide)) (by decide)
        · rw [Finset.mem_singleton.mp hv4] at hvK
          exact absurd (hK.isClique hvK hz (by decide)) (by decide)
    exact hK.card_eq ▸ (Finset.card_le_card hsub).trans (by decide)
  have hquad : x ⬝ᵥ ((vertexCliqueWeightMatrix k3UnionK2 ⊙ k3UnionK2.adjMatrix ℝ) *ᵥ x) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply,
      vertexCliqueWeightMatrix_apply, Fin.sum_univ_five, x]
    norm_num [k3UnionK2_adj, hcl_34 3 (by decide), hcl_34 4 (by decide)]
  have hnot :
      ¬ ∃ P : Fin k3UnionK2.cliqueNum → Finset (Fin 5),
        IsCompleteMultipartiteOn k3UnionK2 {v | 0 < x v} P := by
    have hsupp : {v : Fin 5 | 0 < x v} = (({3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      ext v; fin_cases v <;> simp [x]
    rw [hsupp]
    exact fun h ↦ not_exists_isCompleteMultipartiteOn_card_lt (by rw [hω]; decide) h
  exact ⟨hnoiso, hω, hx_simp, hquad, hnot⟩

/-- **Erratum 2a (`coro:weighted-MS-inequality`)**: on `SimpleGraph.trianglePendantGraph`
(`K_3` on `{0, 1, 2}` with pendant edge `{2, 3}`, connected, `ω = 3`), `x = (0, 0, 1/2, 1/2)`
attains `xᵀ (W_E(G) ⊙ A(G)) x = 1`, yet `{2, 3}` cannot be complete `3`-partite. -/
theorem erratum_weighted_ms_eq_counterexample :
    let G := SimpleGraph.trianglePendantGraph
    let x : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]
    G.Connected ∧ G.HasNoIsolatedVertices ∧ G.cliqueNum = 3 ∧ IsSimplexVec x ∧
      x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1 ∧
      ¬ ∃ P : Fin G.cliqueNum → Finset (Fin 4), IsCompleteMultipartiteOn G {v | 0 < x v} P := by
  intro G x
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h2 : ∀ z : Fin 4, G.Reachable 2 z := fun z ↦ by
      fin_cases z <;> [exact SimpleGraph.Adj.reachable (by decide);
        exact SimpleGraph.Adj.reachable (by decide); exact SimpleGraph.Reachable.refl 2;
        exact SimpleGraph.Adj.reachable (by decide)]
    exact (h2 u).symm.trans (h2 v)⟩
  have hnoiso : G.HasNoIsolatedVertices := fun v ↦
    ⟨![1, 0, 0, 2] v, by fin_cases v <;> decide⟩
  have hω : G.cliqueNum = 3 := by
    have h3 : 3 ≤ G.cliqueNum :=
      (by decide : #({0, 1, 2} : Finset (Fin 4)) = 3) ▸
        SimpleGraph.IsClique.card_le_cliqueNum (G := G) (by decide)
    refine le_antisymm ?_ h3
    obtain ⟨K, hK⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
    by_contra! hgt
    have hK4 : K = Finset.univ := Finset.eq_univ_of_card K (by
      have := hK.card_eq; have hle := Finset.card_le_univ K
      simp only [Fintype.card_fin] at hle ⊢; omega)
    exact absurd (hK.isClique (hK4 ▸ Finset.mem_univ 0) (hK4 ▸ Finset.mem_univ 3) (by decide))
      (by decide)
  have hx_simp : IsSimplexVec x := by
    refine ⟨fun v ↦ by fin_cases v <;> norm_num [x], ?_⟩
    simp only [Fin.sum_univ_four, x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hquad : x ⬝ᵥ ((edgeCliqueWeightMatrix G ⊙ G.adjMatrix ℝ) *ᵥ x) = 1 := by
    have h23 := SimpleGraph.edgeCliqueNum_trianglePendantGraph_two_three
    have h32 : G.edgeCliqueNum s(3, 2) = 2 := by rw [Sym2.eq_swap]; exact h23
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply,
      edgeCliqueWeightMatrix_apply, Fin.sum_univ_four, x]
    norm_num [G, show G.Adj 2 3 by decide, show G.Adj 3 2 by decide, G.loopless.irrefl,
      h23, h32]
  have hnot :
      ¬ ∃ P : Fin G.cliqueNum → Finset (Fin 4), IsCompleteMultipartiteOn G {v | 0 < x v} P := by
    have hsupp : {v : Fin 4 | 0 < x v} = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext v; fin_cases v <;> simp [x]
    rw [hsupp]
    exact fun h ↦ not_exists_isCompleteMultipartiteOn_card_lt (by rw [hω]; decide) h
  exact ⟨hconn, hnoiso, hω, hx_simp, hquad, hnot⟩

/-- **Erratum 2b (`coro:weighted-MS-inequality` proof step)**: on `s(2, 3)` of
`SimpleGraph.trianglePendantGraph`, `W(G)_{2,3} = 7 / 4 < 2 = cl(2,3) / (cl(2,3) - 1)`. -/
theorem erratum_weighted_ms_proof_step_counterexample :
    vertexCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 = 7 / 4 ∧
      edgeCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 = 2 ∧
      vertexCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 <
        edgeCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 := by
  have hW : vertexCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 = 7 / 4 := by
    rw [vertexCliqueWeightMatrix_apply, SimpleGraph.vertexCliqueNum_trianglePendantGraph_two,
      SimpleGraph.vertexCliqueNum_trianglePendantGraph_three]
    norm_num
  have hE : edgeCliqueWeightMatrix SimpleGraph.trianglePendantGraph 2 3 = 2 := by
    rw [edgeCliqueWeightMatrix_apply, SimpleGraph.edgeCliqueNum_trianglePendantGraph_two_three]
    norm_num
  exact ⟨hW, hE, by linarith⟩

/-- **Erratum 3 (`thm:main` zero-weight edges)**: on `SimpleGraph.pathGraph 4`
with `w(0, 1) = w(1, 0) = 1` and `0` elsewhere, `λ(G) = 1` equals `weightedTuranBound`, yet
`G` is not complete multipartite. -/
theorem erratum_thm_main_zero_weight_counterexample :
    let G := SimpleGraph.pathGraph 4
    let w : Fin 4 → Fin 4 → ℝ := fun u v ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0
    G.HasNoIsolatedVertices ∧ G.Connected ∧ G.edgeFinset.Nonempty ∧
      (∃ hw : ∀ u v, w u v = w v u,
        weightedSpectralRadius G w = weightedTuranBound G w hw) ∧
      ¬ IsWeightedTuranExtremal G w := by
  intro G w
  have hw : ∀ u v, w u v = w v u := fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [w]
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hnoiso : G.HasNoIsolatedVertices := fun v ↦
    ⟨![1, 0, 1, 2] v, by fin_cases v <;> simp [G, SimpleGraph.pathGraph_adj]⟩
  have hE : G.edgeFinset.Nonempty :=
    ⟨s(0, 1), G.mem_edgeFinset.mpr (by simp [G, SimpleGraph.pathGraph_adj])⟩
  have hrad_eq : weightedSpectralRadius G w = weightedTuranBound G w hw := by
    have hle := thm_main_le G hw
    let x : Fin 4 → ℝ := ![1, 1, 0, 0]
    have hx0 : x ≠ 0 := fun h ↦ by have := congrFun h 0; simp [x] at this
    have heig : G.edgeWeightedAdjMatrix w *ᵥ x = (1 : ℝ) • x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.edgeWeightedAdjMatrix_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, Fin.sum_univ_four]
      fin_cases i <;> simp [G, w, x, SimpleGraph.pathGraph_adj]
    have hlb : (1 : ℝ) ≤ weightedSpectralRadius G w := by
      simpa using abs_le_weightedSpectralRadius_of_mulVec_eq_smul G w hx0 heig
    have hG_edges : G.edgeFinset = ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      decide
    have hcl01 : G.edgeCliqueNum s(0, 1) = 2 := by
      refine le_antisymm ?_
        (G.two_le_edgeCliqueNum_of_adj (u := (0 : Fin 4)) (v := 1)
          (by simp [G, SimpleGraph.pathGraph_adj]))
      obtain ⟨K, hK, _, _⟩ := G.exists_isNClique_edgeCliqueNum
        (u := (0 : Fin 4)) (v := 1) (by simp [G, SimpleGraph.pathGraph_adj])
      have hcf : G.CliqueFree 3 := (SimpleGraph.IsBipartite.pathGraph 4).cliqueFree (by omega)
      by_contra! hgt
      have h3K : 3 ≤ #K := by rw [hK.card_eq]; omega
      obtain ⟨T, hTK, hTcard⟩ := Finset.exists_subset_card_eq h3K
      exact hcf T ⟨hK.isClique.subset (Finset.coe_subset.mpr hTK), hTcard⟩
    have hbd : weightedTuranBound G w hw = 1 := by
      rw [weightedTuranBound_def, hG_edges,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Sym2.lift_mk, edgeCliqueFactor_def, hcl01]
      norm_num [w]
    linarith
  have hnot_ext : ¬ IsWeightedTuranExtremal G w := by
    rintro ⟨r, P, _, _, _, hP, _, _, _⟩
    have hsupp : G.support = Set.univ := by
      ext v; simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]; exact hnoiso v
    let iso_univ : G ≃g G.induce G.support :=
      { toFun := fun v ↦ ⟨v, hsupp ▸ Set.mem_univ v⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact SimpleGraph.not_isCompleteMultipartite_pathGraph_four
      ((SimpleGraph.Iso.isCompleteMultipartite_iff iso_univ).mpr
        (isCompleteMultipartiteOn_induce hP).1)
  exact ⟨hnoiso, hconn, hE, ⟨hw, hrad_eq⟩, hnot_ext⟩

/-- **Erratum 4 (`thm:main` / `coro:Liu-Ning-26` empty edge set `E(G) = ∅`)**:
on `(⊥ : SimpleGraph (Fin 2))` with `w ≡ 1`, all three spectral inequalities hold with equality
`0 = 0`, yet `¬ IsWeightedTuranExtremal (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1)` and
`cliqueNum = 1`. -/
theorem erratum_empty_edge_set_counterexample :
    weightedSpectralRadius (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) =
        weightedTuranBound (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (fun _ _ ↦ rfl) ∧
      (⊥ : SimpleGraph (Fin 2)).adjSpectralRadius =
        Real.sqrt (2 * ∑ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset,
          edgeCliqueFactor (⊥ : SimpleGraph (Fin 2)) e) ∧
      (⊥ : SimpleGraph (Fin 2)).adjSpectralRadius =
        Real.sqrt (∑ v : Fin 2, ((⊥ : SimpleGraph (Fin 2)).degree v : ℝ) *
          vertexCliqueFactor (⊥ : SimpleGraph (Fin 2)) v) ∧
      ¬ IsWeightedTuranExtremal (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) ∧
      (⊥ : SimpleGraph (Fin 2)).cliqueNum = 1 := by
  have h1 :
      weightedSpectralRadius (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) =
        weightedTuranBound (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (fun _ _ ↦ rfl) := by
    have hempty : ∀ inst : Fintype ↑(⊥ : SimpleGraph (Fin 2)).edgeSet,
        @SimpleGraph.edgeFinset _ (⊥ : SimpleGraph (Fin 2)) inst = ∅ := fun inst ↦ by
      rw [Subsingleton.elim inst SimpleGraph.fintypeEdgeSetBot]; simp
    rw [weightedSpectralRadius_bot, weightedTuranBound_def, hempty, Finset.sum_empty,
      mul_zero, Real.sqrt_zero]
  have h2 :
      (⊥ : SimpleGraph (Fin 2)).adjSpectralRadius =
        Real.sqrt (2 * ∑ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset,
          edgeCliqueFactor (⊥ : SimpleGraph (Fin 2)) e) := by
    simp [SimpleGraph.adjSpectralRadius_bot]
  have h3 :
      (⊥ : SimpleGraph (Fin 2)).adjSpectralRadius =
        Real.sqrt (∑ v : Fin 2, ((⊥ : SimpleGraph (Fin 2)).degree v : ℝ) *
          vertexCliqueFactor (⊥ : SimpleGraph (Fin 2)) v) := by
    simp [SimpleGraph.adjSpectralRadius_bot]
  have h4 : ¬ IsWeightedTuranExtremal (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) := by
    rintro ⟨r, P, _, _, hr2, hP, _, _, _⟩
    have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨u, hu⟩ := hP.1 ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := hP.1 ⟨1, by omega⟩
    exact absurd (hP.2.2.2.2 h01 hu hv) (by simp)
  exact ⟨h1, h2, h3, h4, SimpleGraph.cliqueNum_bot (Fin 2)⟩

/-- **Empty vertex set counterexample (`coro:weighted-Edwards-Elphick`,
`coro:weighted-Cvetkovic`)**: on `Empty`, `χ(⊥) = 0` while the totalized left-hand sides both
evaluate to `1 + 0 / 0 = 1`, showing `[Nonempty V]` is strictly necessary. -/
theorem erratum_empty_vertex_set_chromatic_counterexample :
    let G : SimpleGraph Empty := ⊥
    let w : Empty → Empty → ℝ := fun _ _ ↦ 0
    ‖G.edgeWeightedAdjMatrix w‖ ^ 2 ≤
        2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, fun _ _ ↦ rfl⟩ e ∧
      ¬ (1 + weightedSpectralRadius G w ^ 2 /
          (‖G.edgeWeightedAdjMatrix w‖ ^ 2 - weightedSpectralRadius G w ^ 2) ≤
        (G.chromaticNumber.toNat : ℝ)) ∧
      ¬ (1 + weightedSpectralRadius G w /
          ((Fintype.card Empty : ℝ) - weightedSpectralRadius G w) ≤
        (G.chromaticNumber.toNat : ℝ)) := by
  intro G w
  have hA0 : G.edgeWeightedAdjMatrix w = 0 := by ext a; exact Empty.elim a
  have hrad0 : weightedSpectralRadius G w = 0 := by
    rw [weightedSpectralRadius_def, hA0, Matrix.realSpectralRadius_zero]
  have hempty : G.edgeFinset = ∅ := by
    ext e; induction e using Sym2.ind with | _ a _ => exact Empty.elim a
  refine ⟨?_, ?_, ?_⟩
  · simp [hA0, hempty]
  · simp [hA0, hrad0]
  · simp [hrad0]

end SourceErrata

end Papers.arxiv_2510_26410
