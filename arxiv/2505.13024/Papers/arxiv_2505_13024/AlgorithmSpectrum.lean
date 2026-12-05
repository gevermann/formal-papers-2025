module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Carlos Hoppen, João
   Lazzarin, Lucas Siviero Sibemberg, Fernando Colman Tura, "The minimum number of distinct
   eigenvalues of a threshold graph is at most $4$", arXiv:2505.13024,
   https://arxiv.org/abs/2505.13024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13024.SpectralReduction

import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Explicit Weight Algorithm, Exact Multiplicity Lists, and the Four-Eigenvalue Bound

This module formalizes Section 6 (Algorithm 1 and exact multiplicity lists across congruence
classes modulo `4`), Examples 4.2 and 4.5 (`6`-bag specialization), Section 1 (Theorem 1.1, the
common-spectrum disjoint-union equality, and Corollary 1.2), and Section 7 (Property C on
connected components) of Allem, Hoppen, Lazzarin, Sibemberg, and Tura, *The minimum number of
distinct eigenvalues of a threshold graph is at most 4* (`arXiv:2505.13024`), together with
intended-domain joint non-vacuity benchmarks.

## Main declarations

* `SimpleGraph.algUnitInterWeight`, `SimpleGraph.algInterWeight`, `SimpleGraph.algThresholdMatrix`,
  `SimpleGraph.reducedInterWeight_algInterWeight`,
  `SimpleGraph.algUnitThresholdMatrix_mem_symmPattern`,
  `SimpleGraph.algThresholdMatrix_mem_symmPattern`, `SimpleGraph.spectrum_algThresholdMatrix_subset`
* `SimpleGraph.algNegLamMult`, `SimpleGraph.algZeroMult`, `SimpleGraph.algPosLamMult`,
  `SimpleGraph.algTwoLamMult`, `SimpleGraph.roots_charpoly_algUnitThresholdMatrix`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix_mul_four`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix_mul_four_add_one`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix_mul_four_add_two`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix_mul_four_add_three`,
  `SimpleGraph.count_neg_lam_roots_charpoly_algThresholdMatrix`,
  `SimpleGraph.count_zero_roots_charpoly_algThresholdMatrix`,
  `SimpleGraph.count_lam_roots_charpoly_algThresholdMatrix`,
  `SimpleGraph.count_two_lam_roots_charpoly_algThresholdMatrix`,
  `SimpleGraph.spectrum_algThresholdMatrix_eq`,
  `SimpleGraph.ncard_spectrum_algThresholdMatrix_eq_four`
* `SimpleGraph.algUnitInterWeight_six_edges`,
  `SimpleGraph.roots_charpoly_algUnitThresholdMatrix_six`,
  `SimpleGraph.roots_charpoly_algThresholdMatrix_six`
* `SimpleGraph.IsThresholdGraph.exists_mem_symmPattern_spectrum_subset`,
  `SimpleGraph.IsThresholdGraph.exists_mem_symmPattern_matrix_spectrum_subset`,
  `SimpleGraph.IsThresholdGraph.minDistinctEigenvalues_le_four`
* `SimpleGraph.exists_mem_symmPattern_sigmaGraph_spectrum_eq`,
  `SimpleGraph.minDistinctEigenvalues_sigmaGraph_eq_sup`,
  `SimpleGraph.minDistinctEigenvalues_sigmaGraph_le_four`,
  `SimpleGraph.IsThresholdGraph.minDistinctEigenvalues_sum_le_four`,
  `SimpleGraph.minDistinctEigenvalues_le_four_of_component_isThresholdGraph`
* `SimpleGraph.sup_minDistinctEigenvalues_le_sigmaGraph`,
  `SimpleGraph.sup_minDistinctEigenvalues_component_le`,
  `SimpleGraph.minDistinctEigenvalues_sigmaGraph_eq_four_of_sup_eq_four`,
  `SimpleGraph.minDistinctEigenvalues_sigmaGraph_eq_sup_of_eq_one`,
  `SimpleGraph.minDistinctEigenvalues_component_eq_one_of_sigmaGraph_eq_one`,
  `SimpleGraph.minDistinctEigenvalues_eq_sup_component_of_isEmpty_twoK2Graph`,
  `SimpleGraph.IsThresholdGraph.minDistinctEigenvalues_eq_sup_component`,
  `SimpleGraph.IsThresholdGraph.exists_component_minDistinctEigenvalues_eq_four`,
  `SimpleGraph.IsThresholdGraph.forall_component_minDistinctEigenvalues_eq_one`
* `SimpleGraph.algThresholdMatrix_sixBag_two_benchmark`,
  `SimpleGraph.sum_diamondGraph_minDistinctEigenvalues_le_four_benchmark`

## Source correspondence

`main.tex`:
* Section 6 Algorithm 1 (`\label{algT1}`, `\label{Alg_generating}`): `algUnitInterWeight`,
  `algUnitInterWeight_of_one_le_mod_one`, `algUnitInterWeight_of_one_le_mod_three`,
  `algUnitInterWeight_eq_of_val_zero_one`, `algUnitInterWeight_zero_one`,
  `algUnitInterWeight_eq_of_val_zero_eq_one`, `algUnitInterWeight_zero_eq_one`, `algInterWeight`,
  `reducedInterWeight_algInterWeight`, `algThresholdMatrix`,
  `algUnitThresholdMatrix_mem_symmPattern`, `algThresholdMatrix_mem_symmPattern`,
  `spectrum_algThresholdMatrix_subset`.
* Section 6 Multiplicity List (`lines 1855–1861`, cases `(a)`–`(d)`): `algNegLamMult`,
  `algZeroMult`, `algPosLamMult`, `algTwoLamMult`, `roots_charpoly_algUnitThresholdMatrix`,
  `roots_charpoly_algThresholdMatrix`, `roots_charpoly_algThresholdMatrix_mul_four`,
  `roots_charpoly_algThresholdMatrix_mul_four_add_one`,
  `roots_charpoly_algThresholdMatrix_mul_four_add_two`,
  `roots_charpoly_algThresholdMatrix_mul_four_add_three`,
  `count_neg_lam_roots_charpoly_algThresholdMatrix`,
  `count_zero_roots_charpoly_algThresholdMatrix`, `count_lam_roots_charpoly_algThresholdMatrix`,
  `count_two_lam_roots_charpoly_algThresholdMatrix`, `spectrum_algThresholdMatrix_eq`,
  `ncard_spectrum_algThresholdMatrix_eq_four`.
* Examples 4.2 and 4.5 (`\label{example_reduction}`, `\label{example_smalltree}`):
  `algUnitInterWeight_six_edges`, `roots_charpoly_algUnitThresholdMatrix_six`,
  `roots_charpoly_algThresholdMatrix_six`.
* Section 1 Theorem 1.1 (`\label{main_theorem}`):
  `IsThresholdGraph.exists_mem_symmPattern_spectrum_subset`,
  `IsThresholdGraph.exists_mem_symmPattern_matrix_spectrum_subset`,
  `IsThresholdGraph.minDistinctEigenvalues_le_four`.
* Section 1 Common-Spectrum Equality & Corollary 1.2 (`\label{union}`):
  `exists_mem_symmPattern_sigmaGraph_spectrum_eq`, `minDistinctEigenvalues_sigmaGraph_eq_sup`,
  `minDistinctEigenvalues_sigmaGraph_le_four`,
  `IsThresholdGraph.minDistinctEigenvalues_sum_le_four`,
  `minDistinctEigenvalues_le_four_of_component_isThresholdGraph`.
* Section 7 Final Remarks — Property C (`\label{sec:concl}`):
  `sup_minDistinctEigenvalues_le_sigmaGraph`, `sup_minDistinctEigenvalues_component_le`,
  `minDistinctEigenvalues_sigmaGraph_eq_four_of_sup_eq_four`,
  `minDistinctEigenvalues_sigmaGraph_eq_sup_of_eq_one`,
  `minDistinctEigenvalues_component_eq_one_of_sigmaGraph_eq_one`,
  `minDistinctEigenvalues_eq_sup_component_of_isEmpty_twoK2Graph`,
  `IsThresholdGraph.minDistinctEigenvalues_eq_sup_component`,
  `IsThresholdGraph.exists_component_minDistinctEigenvalues_eq_four`,
  `IsThresholdGraph.forall_component_minDistinctEigenvalues_eq_one`.
-/

@[expose] public section

open Polynomial SimpleGraph

namespace Papers.arxiv_2505_13024

private lemma val_one_fin_add_two (m : ℕ) : (1 : Fin (m + 2)).val = 1 := by
  change ((0 : Fin (m + 1)).succ).val = 1; simp

/-! ### 1. Explicit Weight Assignment on Bag Threshold Graphs -/

section AlgorithmWeights
variable {r : ℕ}

/-- Explicit inter-bag edge weights on the `r`-vertex unit-bag threshold graph: for `i < j` with
bag `j` of join type (`thresholdBagType false j.val = true`), assigns
`(if j.val % 4 = 1 then lam else -lam) / √2 ^ (j.val - max i.val 1)`, and `0` otherwise. -/
noncomputable def algUnitInterWeight (lam : ℝ) (i j : Fin r) : ℝ :=
  if i < j ∧ thresholdBagType false j.val = true then
    (if j.val % 4 = 1 then lam else -lam) / Real.sqrt 2 ^ (j.val - max i.val 1)
  else 0
theorem algUnitInterWeight_def (lam : ℝ) (i j : Fin r) :
    algUnitInterWeight lam i j = if i < j ∧ thresholdBagType false j.val = true then
      (if j.val % 4 = 1 then lam else -lam) / Real.sqrt 2 ^ (j.val - max i.val 1) else 0 := rfl
@[simp, grind =] theorem algUnitInterWeight_of_not_lt (lam : ℝ) {i j : Fin r} (h : ¬ i < j) :
    algUnitInterWeight lam i j = 0 := by simp [algUnitInterWeight_def, h]
@[simp, grind =] theorem algUnitInterWeight_of_bagType_false (lam : ℝ) {i j : Fin r}
    (h : thresholdBagType false j.val = false) :
    algUnitInterWeight lam i j = 0 := by simp [algUnitInterWeight_def, h]

/-- For `1 ≤ i.val`, `i < j`, and `j.val % 4 = 1`, `algUnitInterWeight lam i j` equals
`lam / √2 ^ (j.val - i.val)`. -/
@[grind =] theorem algUnitInterWeight_of_one_le_mod_one (lam : ℝ) {i j : Fin r}
    (hi : 1 ≤ i.val) (hij : i < j) (hj : j.val % 4 = 1) :
    algUnitInterWeight lam i j = lam / Real.sqrt 2 ^ (j.val - i.val) := by
  have hbag : thresholdBagType false j.val = true := by
    rw [thresholdBagType_false_eq_true_iff]; omega
  rw [algUnitInterWeight_def, max_eq_left hi]; simp [hij, hbag, hj]

/-- For `1 ≤ i.val`, `i < j`, and `j.val % 4 = 3`, `algUnitInterWeight lam i j` equals
`-lam / √2 ^ (j.val - i.val)`. -/
@[grind =] theorem algUnitInterWeight_of_one_le_mod_three (lam : ℝ) {i j : Fin r}
    (hi : 1 ≤ i.val) (hij : i < j) (hj : j.val % 4 = 3) :
    algUnitInterWeight lam i j = -lam / Real.sqrt 2 ^ (j.val - i.val) := by
  have hbag : thresholdBagType false j.val = true := by
    rw [thresholdBagType_false_eq_true_iff]; omega
  have hj1 : j.val % 4 ≠ 1 := by omega
  rw [algUnitInterWeight_def, max_eq_left hi]; simp [hij, hbag, hj1]

/-- Between bags with indices `0` and `1`, `algUnitInterWeight lam i j = lam`. -/
@[grind =] theorem algUnitInterWeight_eq_of_val_zero_one (lam : ℝ) {i j : Fin r}
    (hi : i.val = 0) (hj : j.val = 1) : algUnitInterWeight lam i j = lam := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  rw [algUnitInterWeight_def, hi, hj]; simp [hij]
/-- On `Fin (m + 2)`, `algUnitInterWeight lam 0 1` equals `lam`. -/
@[simp, grind =] theorem algUnitInterWeight_zero_one {m : ℕ} (lam : ℝ) :
    algUnitInterWeight (r := m + 2) lam 0 1 = lam :=
  algUnitInterWeight_eq_of_val_zero_one lam rfl (val_one_fin_add_two m)

/-- For any bag `j` with `3 ≤ j.val`, bags with values `0` and `1` have equal `algUnitInterWeight`
toward `j`. -/
theorem algUnitInterWeight_eq_of_val_zero_eq_one (lam : ℝ) {i₀ i₁ j : Fin r}
    (hi₀ : i₀.val = 0) (hi₁ : i₁.val = 1) (hj : 3 ≤ j.val) :
    algUnitInterWeight lam i₀ j = algUnitInterWeight lam i₁ j := by
  have h0j : i₀ < j := Fin.lt_def.mpr (by omega)
  have h1j : i₁ < j := Fin.lt_def.mpr (by omega)
  simp [algUnitInterWeight_def, h0j, h1j, hi₀, hi₁]
/-- On `Fin (m + 2)`, bags `0` and `1` have equal `algUnitInterWeight` toward every bag `j` with
`3 ≤ j.val`. -/
@[grind =] theorem algUnitInterWeight_zero_eq_one {m : ℕ} (lam : ℝ) {j : Fin (m + 2)}
    (hj : 3 ≤ j.val) : algUnitInterWeight lam 0 j = algUnitInterWeight lam 1 j :=
  algUnitInterWeight_eq_of_val_zero_eq_one lam rfl (val_one_fin_add_two m) hj

/-- When `lam ≠ 0`, `algUnitInterWeight lam i j` is nonzero whenever `i < j` and bag `j` has `⊗`
type. -/
theorem algUnitInterWeight_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {i j : Fin r}
    (hij : i < j) (hbag : thresholdBagType false j.val = true) :
    algUnitInterWeight lam i j ≠ 0 := by
  have hs2 : Real.sqrt 2 ^ (j.val - max i.val 1) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [algUnitInterWeight_def, hij, hbag, and_self, ↓reduceIte]
  by_cases hj : j.val % 4 = 1 <;> simp [hj, hlam, hs2]

/-- Inter-bag edge weights `ε_{i, j} = ε^{(1)}_{i, j} / √(a_i · a_j)` for a bag threshold graph
with bag sizes `a : Fin r → ℕ`. -/
noncomputable def algInterWeight (a : Fin r → ℕ) (lam : ℝ) (i j : Fin r) : ℝ :=
  algUnitInterWeight lam i j / Real.sqrt ((a i : ℝ) * (a j : ℝ))
theorem algInterWeight_def (a : Fin r → ℕ) (lam : ℝ) (i j : Fin r) :
    algInterWeight a lam i j =
      algUnitInterWeight lam i j / Real.sqrt ((a i : ℝ) * (a j : ℝ)) := rfl
/-- Under `∀ i, 1 ≤ a i`, applying `reducedInterWeight a` to `algInterWeight a lam` recovers
`algUnitInterWeight lam`. -/
@[simp, grind =] theorem reducedInterWeight_algInterWeight {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    reducedInterWeight a (algInterWeight a lam) = algUnitInterWeight lam := by
  ext i j; rw [reducedInterWeight_apply, algInterWeight_def]
  exact mul_div_cancel₀ _
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (ha j)))).ne'

/-- Explicit uniform symmetric matrix on `Σ i : Fin r, Fin (a i)` associated with bag sizes `a` and
eigenvalue scale `lam : ℝ`. -/
noncomputable def algThresholdMatrix (a : Fin r → ℕ) (lam : ℝ) :
    Matrix (Σ i : Fin r, Fin (a i)) (Σ i : Fin r, Fin (a i)) ℝ :=
  uniformThresholdMatrix false a (fourEigenVertexWeight a lam)
    (fourEigenIntraWeight a lam) (algInterWeight a lam)
theorem algThresholdMatrix_def (a : Fin r → ℕ) (lam : ℝ) :
    algThresholdMatrix a lam = uniformThresholdMatrix false a (fourEigenVertexWeight a lam)
      (fourEigenIntraWeight a lam) (algInterWeight a lam) := rfl
/-- `algThresholdMatrix a lam` is symmetric for all `a` and `lam`. -/
theorem isSymm_algThresholdMatrix (a : Fin r → ℕ) (lam : ℝ) :
    (algThresholdMatrix a lam).IsSymm := by
  rw [algThresholdMatrix_def]; exact isSymm_uniformThresholdMatrix _ _ _ _ _
/-- For `lam ≠ 0`, the unit-bag matrix with weights `fourEigenUnitWeight lam` and
`algUnitInterWeight lam` belongs to the symmetric pattern of the alternating unit threshold graph.
-/
theorem algUnitThresholdMatrix_mem_symmPattern {lam : ℝ} (hlam : lam ≠ 0) :
    unitThresholdMatrix false (fourEigenUnitWeight (r := r) lam) (algUnitInterWeight lam) ∈
      (thresholdSeqGraph (fun i : Fin r ↦ thresholdBagType false i.val)).symmPattern ℝ :=
  unitThresholdMatrix_mem_symmPattern_iff.mpr fun _ _ hij hbag ↦
    algUnitInterWeight_ne_zero hlam hij hbag
/-- For `∀ i, 1 ≤ a i` and `lam ≠ 0`, `algThresholdMatrix a lam` belongs to
`(thresholdBagGraph false a).symmPattern ℝ`. -/
theorem algThresholdMatrix_mem_symmPattern {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    {lam : ℝ} (hlam : lam ≠ 0) :
    algThresholdMatrix a lam ∈ (thresholdBagGraph false a).symmPattern ℝ := by
  rw [algThresholdMatrix_def, fourEigenUniformThresholdMatrix_mem_symmPattern_iff ha hlam]
  intro i j hij hbag; rw [algInterWeight_def]
  exact div_ne_zero (algUnitInterWeight_ne_zero hlam hij hbag)
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (ha j)))).ne'

end AlgorithmWeights

/-! ### 2. Four-Phase Step Induction and Exact Multiplicity Lists -/

section ExactMultiplicityList

private def pPhase {m : ℕ} (phase : ℕ) (lam : ℝ) (u : Fin m) : ℝ :=
  if u.val = 0 then if phase % 4 = 1 ∨ phase % 4 = 2 then lam else 0
  else if (phase + u.val) % 4 = 2 ∨ (phase + u.val) % 4 = 3 then lam else 0
private noncomputable def wPhase {m : ℕ} (phase : ℕ) (lam : ℝ) (u v : Fin m) : ℝ :=
  if u < v ∧ thresholdBagType false (phase + v.val) = true then
    (if (phase + v.val) % 4 = 1 then lam else -lam) / Real.sqrt 2 ^ (v.val - max u.val 1)
  else 0
private lemma thresholdBagType_phase_add (phase k : ℕ) :
    thresholdBagType (thresholdBagType false phase) k = thresholdBagType false (phase + k) := by
  rcases Nat.mod_two_eq_zero_or_one phase with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hpk : (phase + k) % 2 = 0 := by omega
    simp [thresholdBagType_def, hp, hk, hpk]
  · have hpk : (phase + k) % 2 = 1 := by omega
    simp [thresholdBagType_def, hp, hk, hpk]
  · have hpk : (phase + k) % 2 = 1 := by omega
    simp [thresholdBagType_def, hp, hk, hpk]
  · have hpk : (phase + k) % 2 = 0 := by omega
    simp [thresholdBagType_def, hp, hk, hpk]
private lemma pPhase_zero_eq_fourEigenUnitWeight {r : ℕ} (lam : ℝ) :
    pPhase (m := r) 0 lam = fourEigenUnitWeight lam := by
  ext u; rw [fourEigenUnitWeight_def]; dsimp [pPhase]
  by_cases hu : u.val = 0
  · simp [hu]
  · have hiff : (u.val % 4 = 2 ∨ u.val % 4 = 3) ↔ ¬ (u.val % 4 = 0 ∨ u.val % 4 = 1) := by omega
    simp only [hu, ↓reduceIte, zero_add]
    by_cases h01 : u.val % 4 = 0 ∨ u.val % 4 = 1
    · simp [h01, hiff.not.mpr (not_not.mpr h01)]
    · simp [h01, hiff.mpr h01]
private lemma wPhase_zero_eq_algUnitInterWeight {r : ℕ} (lam : ℝ) :
    wPhase (m := r) 0 lam = algUnitInterWeight lam := by
  ext u v; simp [wPhase, algUnitInterWeight_def]
private lemma pPhase_add_four {m : ℕ} (phase : ℕ) (lam : ℝ) :
    pPhase (m := m) (phase + 4) lam = pPhase phase lam := by
  ext u; dsimp [pPhase]
  have h1 : (phase + 4) % 4 = phase % 4 := by omega
  have h2 : (phase + 4 + u.val) % 4 = (phase + u.val) % 4 := by omega
  rw [h1, h2]
private lemma wPhase_add_four {m : ℕ} (phase : ℕ) (lam : ℝ) :
    wPhase (m := m) (phase + 4) lam = wPhase phase lam := by
  ext u v; dsimp [wPhase]
  have hm : (phase + 4 + v.val) % 2 = (phase + v.val) % 2 := by omega
  have hbag : thresholdBagType false (phase + 4 + v.val) =
      thresholdBagType false (phase + v.val) := by simp [thresholdBagType_def, hm]
  have hmod : (phase + 4 + v.val) % 4 = (phase + v.val) % 4 := by omega
  rw [hbag, hmod]
private lemma pPhase_zero_eq_one {m : ℕ} (phase : ℕ) (lam : ℝ) :
    pPhase (m := m + 2) phase lam 0 = pPhase (m := m + 2) phase lam 1 := by
  simp only [pPhase, Fin.val_zero, val_one_fin_add_two, ↓reduceIte, Nat.one_ne_zero]
  have hiff : (phase % 4 = 1 ∨ phase % 4 = 2) ↔
      ((phase + 1) % 4 = 2 ∨ (phase + 1) % 4 = 3) := by omega
  by_cases hp : phase % 4 = 1 ∨ phase % 4 = 2
  · simp [hp, hiff.mp hp]
  · simp [hp, mt hiff.mpr hp]
private lemma wPhase_zero_eq_one {m : ℕ} (phase : ℕ) (lam : ℝ) (j : Fin (m + 2))
    (hj : 1 < j.val) : wPhase phase lam 0 j = wPhase phase lam 1 j := by
  have h0j : (0 : Fin (m + 2)) < j := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
  have h1j : (1 : Fin (m + 2)) < j := Fin.lt_def.mpr (by rw [val_one_fin_add_two]; exact hj)
  simp only [wPhase, h0j, h1j, val_one_fin_add_two, Fin.val_zero]; rfl
private lemma effectiveFirstEdgeWeight_wPhase {m : ℕ} (phase : ℕ) (lam : ℝ) :
    effectiveFirstEdgeWeight (thresholdBagType false phase) (wPhase (m := m + 2) phase lam) =
      if phase % 4 = 0 then lam else if phase % 4 = 2 then -lam else 0 := by
  rw [effectiveFirstEdgeWeight_def, thresholdBagType_phase_add]
  have h01 : (0 : Fin (m + 2)) < 1 :=
    Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_fin_add_two]; omega)
  simp only [wPhase, val_one_fin_add_two, Fin.val_zero, h01, true_and, Nat.zero_max, tsub_self,
    pow_zero, div_one]
  rcases (by omega : phase % 4 = 0 ∨ phase % 4 = 1 ∨ phase % 4 = 2 ∨ phase % 4 = 3) with
      h0 | h1 | h2 | h3
  · have hb : thresholdBagType false (phase + 1) = true := by
      rw [thresholdBagType_false_eq_true_iff]; omega
    have hm : (phase + 1) % 4 = 1 := by omega
    simp [h0, hb, hm]
  · have hb : thresholdBagType false (phase + 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, thresholdBagType_false_eq_true_iff]; omega
    simp [h1, hb]
  · have hb : thresholdBagType false (phase + 1) = true := by
      rw [thresholdBagType_false_eq_true_iff]; omega
    have hm : (phase + 1) % 4 ≠ 1 := by omega
    simp [h2, hb, hm]
  · have hb : thresholdBagType false (phase + 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, thresholdBagType_false_eq_true_iff]; omega
    simp [h3, hb]
private lemma stepUnitVertexWeight_pPhase {m : ℕ} (phase : ℕ) (lam : ℝ) :
    stepUnitVertexWeight (thresholdBagType false phase)
        (pPhase (m := m + 2) phase lam) (wPhase phase lam) =
      pPhase (m := m + 1) (phase + 1) lam := by
  ext u; refine Fin.cases ?_ (fun s ↦ ?_) u
  · rw [stepUnitVertexWeight_zero, effectiveFirstEdgeWeight_wPhase]
    simp only [pPhase, Fin.val_zero, ↓reduceIte]
    rcases (by omega : phase % 4 = 0 ∨ phase % 4 = 1 ∨ phase % 4 = 2 ∨ phase % 4 = 3) with
        h0 | h1 | h2 | h3
    · have hm : (phase + 1) % 4 = 1 := by omega
      simp [h0, hm]
    · have hm : (phase + 1) % 4 = 2 := by omega
      simp [h1, hm]
    · have hm1 : (phase + 1) % 4 ≠ 1 := by omega
      have hm2 : (phase + 1) % 4 ≠ 2 := by omega
      simp [h2, hm1, hm2]
    · have hm1 : (phase + 1) % 4 ≠ 1 := by omega
      have hm2 : (phase + 1) % 4 ≠ 2 := by omega
      simp [h3, hm1, hm2]
  · rw [stepUnitVertexWeight_succ]
    have hs1 : s.succ.val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero s)
    have hs2 : s.succ.succ.val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero s.succ)
    have hadd : phase + s.succ.succ.val = phase + 1 + s.succ.val := by simp; omega
    simp only [pPhase, hs1, hs2, ↓reduceIte, hadd]
private lemma stepUnitInterWeight_wPhase {m : ℕ} (phase : ℕ) (lam : ℝ) :
    stepUnitInterWeight (wPhase (m := m + 2) phase lam) =
      wPhase (m := m + 1) (phase + 1) lam := by
  ext u v; refine Fin.cases ?_ (fun t ↦ ?_) v
  · rw [stepUnitInterWeight_zero_right]; simp [wPhase]
  · refine Fin.cases ?_ (fun s ↦ ?_) u
    · rw [stepUnitInterWeight_zero_succ]
      have h0t : (0 : Fin (m + 1)) < t.succ := Fin.succ_pos t
      have h1t : (1 : Fin (m + 2)) < t.succ.succ :=
        Fin.lt_def.mpr (by rw [val_one_fin_add_two]; simp)
      have hadd : phase + t.succ.succ.val = phase + 1 + t.succ.val := by simp; omega
      have hsub2 : t.succ.succ.val - 1 = t.val + 1 := by simp
      have hsub1 : t.succ.val - 1 = t.val := by simp
      simp only [wPhase, h1t, h0t, true_and, val_one_fin_add_two, Fin.val_zero, hadd, Nat.max_self,
        Nat.zero_max]
      cases hb : thresholdBagType false (phase + 1 + t.succ.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      · simp only [↓reduceIte, hsub2, hsub1, pow_succ]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        set c : ℝ := if (phase + 1 + t.succ.val) % 4 = 1 then lam else -lam
        field_simp [hs2]
    · rw [stepUnitInterWeight_succ_succ]
      have hadd : phase + t.succ.succ.val = phase + 1 + t.succ.val := by simp; omega
      by_cases hst : s < t
      · have hlt2 : s.succ.succ < t.succ.succ :=
          Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hst)
        have hlt1 : s.succ < t.succ := Fin.succ_lt_succ_iff.mpr hst
        have hexp : t.succ.succ.val - max s.succ.succ.val 1 =
            t.succ.val - max s.succ.val 1 := by simp
        simp only [wPhase, hlt2, hlt1, true_and, hadd, hexp]
      · have hnlt2 : ¬ s.succ.succ < t.succ.succ :=
          mt (fun h ↦ Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp h)) hst
        have hnlt1 : ¬ s.succ < t.succ := mt Fin.succ_lt_succ_iff.mp hst
        simp [wPhase, hnlt2, hnlt1]
private def peeledPhaseEigenvalue (phase : ℕ) (lam : ℝ) : ℝ :=
  if phase % 4 = 0 then -lam else if phase % 4 = 1 then lam
  else if phase % 4 = 2 then 2 * lam else 0
private lemma pPhase_sub_effectiveFirstEdgeWeight {m : ℕ} (phase : ℕ) (lam : ℝ) :
    pPhase (m := m + 2) phase lam 0 -
        effectiveFirstEdgeWeight (thresholdBagType false phase) (wPhase (m := m + 2) phase lam) =
      peeledPhaseEigenvalue phase lam := by
  rw [effectiveFirstEdgeWeight_wPhase]
  simp only [pPhase, peeledPhaseEigenvalue, Fin.val_zero, ↓reduceIte]
  rcases (by omega : phase % 4 = 0 ∨ phase % 4 = 1 ∨ phase % 4 = 2 ∨ phase % 4 = 3) with
      h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · simp [h2]; ring
  · simp [h3]
private lemma roots_charpoly_phase_step {m : ℕ} (phase : ℕ) (lam : ℝ) :
    (unitThresholdMatrix (thresholdBagType false phase)
        (pPhase (m := m + 2) phase lam) (wPhase phase lam)).charpoly.roots =
      (unitThresholdMatrix (thresholdBagType false (phase + 1))
          (pPhase (m := m + 1) (phase + 1) lam) (wPhase (phase + 1) lam)).charpoly.roots +
        {peeledPhaseEigenvalue phase lam} := by
  rw [roots_charpoly_unitThresholdMatrix_step (thresholdBagType false phase)
      (pPhase_zero_eq_one phase lam) (fun j hj _ ↦ wPhase_zero_eq_one phase lam j hj),
    ← thresholdBagType_succ, stepUnitVertexWeight_pPhase, stepUnitInterWeight_wPhase,
    pPhase_sub_effectiveFirstEdgeWeight]
private lemma roots_charpoly_phase_one (phase : ℕ) (lam : ℝ) :
    (unitThresholdMatrix (thresholdBagType false phase)
        (pPhase (m := 1) phase lam) (wPhase phase lam)).charpoly.roots =
      {if phase % 4 = 1 ∨ phase % 4 = 2 then lam else 0} := by
  have hdiag : unitThresholdMatrix (thresholdBagType false phase)
      (pPhase (m := 1) phase lam) (wPhase phase lam) =
      Matrix.diagonal (fun _ : Fin 1 ↦ if phase % 4 = 1 ∨ phase % 4 = 2 then lam else 0) := by
    ext i j; fin_cases i; fin_cases j; simp [pPhase]
  rw [hdiag, Matrix.charpoly_diagonal]; simp
private lemma roots_charpoly_phase_zero_add_four (m : ℕ) (lam : ℝ) :
    (unitThresholdMatrix (thresholdBagType false 0)
        (pPhase (m := m + 5) 0 lam) (wPhase 0 lam)).charpoly.roots =
      (unitThresholdMatrix (thresholdBagType false 0)
          (pPhase (m := m + 1) 0 lam) (wPhase 0 lam)).charpoly.roots +
        ({-lam} + {0} + {lam} + {2 * lam}) := by
  rw [roots_charpoly_phase_step (m := m + 3) 0 lam, roots_charpoly_phase_step (m := m + 2) 1 lam,
    roots_charpoly_phase_step (m := m + 1) 2 lam, roots_charpoly_phase_step (m := m) 3 lam]
  have htb : thresholdBagType false 4 = thresholdBagType false 0 := rfl
  have hp0 : peeledPhaseEigenvalue 0 lam = -lam := rfl
  have hp1 : peeledPhaseEigenvalue 1 lam = lam := rfl
  have hp2 : peeledPhaseEigenvalue 2 lam = 2 * lam := rfl
  have hp3 : peeledPhaseEigenvalue 3 lam = 0 := rfl
  rw [htb, pPhase_add_four (phase := 0), wPhase_add_four (phase := 0), hp0, hp1, hp2, hp3]; ac_rfl

/-- Algebraic multiplicity of `-lam` in `(algThresholdMatrix a lam).charpoly.roots`. -/
def algNegLamMult (r : ℕ) : ℕ := r / 4 + if 2 ≤ r % 4 then 1 else 0
theorem algNegLamMult_def (r : ℕ) : algNegLamMult r = r / 4 + if 2 ≤ r % 4 then 1 else 0 := rfl
/-- Algebraic multiplicity of `2 * lam` in `(algThresholdMatrix a lam).charpoly.roots`. -/
def algTwoLamMult (r : ℕ) : ℕ := r / 4
theorem algTwoLamMult_def (r : ℕ) : algTwoLamMult r = r / 4 := rfl
/-- Algebraic multiplicity of `0` in `(algThresholdMatrix a lam).charpoly.roots`. -/
def algZeroMult {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  fourEigenZeroIsoCount a + r / 4 + if r % 4 = 1 then 1 else 0
theorem algZeroMult_def {r : ℕ} (a : Fin r → ℕ) :
    algZeroMult a = fourEigenZeroIsoCount a + r / 4 + if r % 4 = 1 then 1 else 0 := rfl
/-- Algebraic multiplicity of `lam` in `(algThresholdMatrix a lam).charpoly.roots`. -/
def algPosLamMult {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  fourEigenLambdaIsoCount a + r / 4 + if r % 4 = 2 then 1 else if r % 4 = 3 then 2 else 0
theorem algPosLamMult_def {r : ℕ} (a : Fin r → ℕ) :
    algPosLamMult a =
      fourEigenLambdaIsoCount a + r / 4 + if r % 4 = 2 then 1 else if r % 4 = 3 then 2 else 0 := rfl

private lemma roots_charpoly_phase_zero :
    ∀ r : ℕ, ∀ lam : ℝ,
      (unitThresholdMatrix (thresholdBagType false 0)
          (pPhase (m := r) 0 lam) (wPhase 0 lam)).charpoly.roots =
        Multiset.replicate (algNegLamMult r) (-lam) +
          Multiset.replicate (r / 4 + if r % 4 = 1 then 1 else 0) 0 +
          Multiset.replicate (r / 4 + if r % 4 = 2 then 1 else if r % 4 = 3 then 2 else 0) lam +
          Multiset.replicate (algTwoLamMult r) (2 * lam)
  | 0, lam => by simp [algNegLamMult_def, algTwoLamMult_def]
  | 1, lam => by rw [roots_charpoly_phase_one]; simp [algNegLamMult_def, algTwoLamMult_def]
  | 2, lam => by
    rw [roots_charpoly_phase_step (m := 0) 0 lam, roots_charpoly_phase_one]
    change {lam} + {-lam} = Multiset.replicate 1 (-lam) + Multiset.replicate 0 0 +
      Multiset.replicate 1 lam + Multiset.replicate 0 (2 * lam)
    simp only [Multiset.replicate_one, Multiset.replicate_zero, add_zero]; ac_rfl
  | 3, lam => by
    rw [roots_charpoly_phase_step (m := 1) 0 lam,
      roots_charpoly_phase_step (m := 0) 1 lam, roots_charpoly_phase_one]
    change {lam} + {lam} + {-lam} = Multiset.replicate 1 (-lam) + Multiset.replicate 0 0 +
      Multiset.replicate 2 lam + Multiset.replicate 0 (2 * lam)
    have h2 : Multiset.replicate 2 lam = {lam} + {lam} := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Multiset.replicate_add, Multiset.replicate_one]
    simp only [h2, Multiset.replicate_one, Multiset.replicate_zero, add_zero]; ac_rfl
  | 4, lam => by
    rw [roots_charpoly_phase_step (m := 2) 0 lam, roots_charpoly_phase_step (m := 1) 1 lam,
      roots_charpoly_phase_step (m := 0) 2 lam, roots_charpoly_phase_one]
    change {(0 : ℝ)} + {2 * lam} + {lam} + {-lam} = Multiset.replicate 1 (-lam) +
      Multiset.replicate 1 0 + Multiset.replicate 1 lam + Multiset.replicate 1 (2 * lam)
    simp only [Multiset.replicate_one]; ac_rfl
  | m + 5, lam => by
    rw [roots_charpoly_phase_zero_add_four m lam, roots_charpoly_phase_zero (m + 1) lam]
    have hd : (m + 5) / 4 = (m + 1) / 4 + 1 := by omega
    have hm : (m + 5) % 4 = (m + 1) % 4 := by omega
    have hn : algNegLamMult (m + 5) = algNegLamMult (m + 1) + 1 := by
      simp only [algNegLamMult_def, hd, hm]; omega
    have hz : (m + 5) / 4 + (if (m + 5) % 4 = 1 then 1 else 0) =
        ((m + 1) / 4 + if (m + 1) % 4 = 1 then 1 else 0) + 1 := by rw [hd, hm]; omega
    have hp : (m + 5) / 4 + (if (m + 5) % 4 = 2 then 1 else if (m + 5) % 4 = 3 then 2 else 0) =
        ((m + 1) / 4 + (if (m + 1) % 4 = 2 then 1 else if (m + 1) % 4 = 3 then 2 else 0)) + 1 := by
      rw [hd, hm]; omega
    have ht : algTwoLamMult (m + 5) = algTwoLamMult (m + 1) + 1 := by simp [algTwoLamMult_def, hd]
    rw [hn, hz, hp, ht]; simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl

/-- Exact characteristic root multiset of the `r × r` unit-bag weighted threshold matrix with
weights `fourEigenUnitWeight lam` and `algUnitInterWeight lam`. -/
theorem roots_charpoly_algUnitThresholdMatrix (r : ℕ) (lam : ℝ) :
    (unitThresholdMatrix false (fourEigenUnitWeight (r := r) lam)
        (algUnitInterWeight lam)).charpoly.roots =
      Multiset.replicate (algNegLamMult r) (-lam) +
        Multiset.replicate (r / 4 + if r % 4 = 1 then 1 else 0) 0 +
        Multiset.replicate (r / 4 + if r % 4 = 2 then 1 else if r % 4 = 3 then 2 else 0) lam +
        Multiset.replicate (algTwoLamMult r) (2 * lam) := by
  rw [← pPhase_zero_eq_fourEigenUnitWeight, ← wPhase_zero_eq_algUnitInterWeight]
  exact roots_charpoly_phase_zero r lam

/-- **Unified exact multiplicity list**: for positive bag sizes `∀ i, 1 ≤ a i` and any `lam : ℝ`,
the characteristic roots of `algThresholdMatrix a lam` consist of `algNegLamMult r` copies of
`-lam`, `algZeroMult a` copies of `0`, `algPosLamMult a` copies of `lam`, and `algTwoLamMult r`
copies of `2 * lam`. -/
theorem roots_charpoly_algThresholdMatrix {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate (algNegLamMult r) (-lam) + Multiset.replicate (algZeroMult a) 0 +
        Multiset.replicate (algPosLamMult a) lam +
        Multiset.replicate (algTwoLamMult r) (2 * lam) := by
  rw [algThresholdMatrix_def, roots_charpoly_fourEigenUniformThresholdMatrix ha lam,
    reducedInterWeight_algInterWeight ha lam, roots_charpoly_algUnitThresholdMatrix,
    algZeroMult_def, algPosLamMult_def]
  simp only [Multiset.replicate_add]; ac_rfl

/-- **Exact multiplicity list, case `r = 4 * k`**: `(algThresholdMatrix a lam).charpoly.roots`
has multiplicities `(k, fourEigenZeroIsoCount a + k, fourEigenLambdaIsoCount a + k, k)` on
`(-lam, 0, lam, 2 * lam)`. -/
theorem roots_charpoly_algThresholdMatrix_mul_four {r k : ℕ} {a : Fin r → ℕ}
    (hr : r = 4 * k) (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate k (-lam) + Multiset.replicate (fourEigenZeroIsoCount a + k) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a + k) lam +
        Multiset.replicate k (2 * lam) := by
  rw [roots_charpoly_algThresholdMatrix ha lam]; subst hr
  have hd : 4 * k / 4 = k := by omega
  have hm : 4 * k % 4 = 0 := by omega
  simp [algNegLamMult_def, algZeroMult_def, algPosLamMult_def, algTwoLamMult_def, hd, hm]
/-- **Exact multiplicity list, case `r = 4 * k + 1`**: `(algThresholdMatrix a lam).charpoly.roots`
has multiplicities `(k, fourEigenZeroIsoCount a + k + 1, fourEigenLambdaIsoCount a + k, k)` on
`(-lam, 0, lam, 2 * lam)`. -/
theorem roots_charpoly_algThresholdMatrix_mul_four_add_one {r k : ℕ} {a : Fin r → ℕ}
    (hr : r = 4 * k + 1) (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate k (-lam) + Multiset.replicate (fourEigenZeroIsoCount a + k + 1) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a + k) lam +
        Multiset.replicate k (2 * lam) := by
  rw [roots_charpoly_algThresholdMatrix ha lam]; subst hr
  have hd : (4 * k + 1) / 4 = k := by omega
  have hm : (4 * k + 1) % 4 = 1 := by omega
  simp [algNegLamMult_def, algZeroMult_def, algPosLamMult_def, algTwoLamMult_def, hd, hm]
/-- **Exact multiplicity list, case `r = 4 * k + 2`**: `(algThresholdMatrix a lam).charpoly.roots`
has multiplicities `(k + 1, fourEigenZeroIsoCount a + k, fourEigenLambdaIsoCount a + k + 1, k)` on
`(-lam, 0, lam, 2 * lam)`. -/
theorem roots_charpoly_algThresholdMatrix_mul_four_add_two {r k : ℕ} {a : Fin r → ℕ}
    (hr : r = 4 * k + 2) (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate (k + 1) (-lam) + Multiset.replicate (fourEigenZeroIsoCount a + k) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a + k + 1) lam +
        Multiset.replicate k (2 * lam) := by
  rw [roots_charpoly_algThresholdMatrix ha lam]; subst hr
  have hd : (4 * k + 2) / 4 = k := by omega
  have hm : (4 * k + 2) % 4 = 2 := by omega
  simp [algNegLamMult_def, algZeroMult_def, algPosLamMult_def, algTwoLamMult_def, hd, hm]
/-- **Exact multiplicity list, case `r = 4 * k + 3`**: `(algThresholdMatrix a lam).charpoly.roots`
has multiplicities `(k + 1, fourEigenZeroIsoCount a + k, fourEigenLambdaIsoCount a + k + 2, k)` on
`(-lam, 0, lam, 2 * lam)`. -/
theorem roots_charpoly_algThresholdMatrix_mul_four_add_three {r k : ℕ} {a : Fin r → ℕ}
    (hr : r = 4 * k + 3) (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate (k + 1) (-lam) + Multiset.replicate (fourEigenZeroIsoCount a + k) 0 +
        Multiset.replicate (fourEigenLambdaIsoCount a + k + 2) lam +
        Multiset.replicate k (2 * lam) := by
  rw [roots_charpoly_algThresholdMatrix ha lam]; subst hr
  have hd : (4 * k + 3) / 4 = k := by omega
  have hm : (4 * k + 3) % 4 = 3 := by omega
  simp [algNegLamMult_def, algZeroMult_def, algPosLamMult_def, algTwoLamMult_def, hd, hm]

/-- When `lam ≠ 0`, `-lam` has exact algebraic multiplicity `algNegLamMult r` in
`algThresholdMatrix a lam`. -/
theorem count_neg_lam_roots_charpoly_algThresholdMatrix {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) :
    Multiset.count (-lam) (algThresholdMatrix a lam).charpoly.roots = algNegLamMult r := by
  classical
  have h1 : (0 : ℝ) ≠ -lam := fun h ↦ hlam (by linarith)
  have h2 : lam ≠ -lam := fun h ↦ hlam (by linarith)
  have h3 : 2 * lam ≠ -lam := fun h ↦ hlam (by linarith)
  rw [roots_charpoly_algThresholdMatrix ha lam]; simp [Multiset.count_replicate, h1, h2, h3]
/-- When `lam ≠ 0`, `0` has exact algebraic multiplicity `algZeroMult a` in
`algThresholdMatrix a lam`. -/
theorem count_zero_roots_charpoly_algThresholdMatrix {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) :
    Multiset.count 0 (algThresholdMatrix a lam).charpoly.roots = algZeroMult a := by
  classical
  rw [roots_charpoly_algThresholdMatrix ha lam]
  simp [Multiset.count_replicate, neg_ne_zero.mpr hlam, hlam, mul_ne_zero two_ne_zero hlam]
/-- When `lam ≠ 0`, `lam` has exact algebraic multiplicity `algPosLamMult a` in
`algThresholdMatrix a lam`. -/
theorem count_lam_roots_charpoly_algThresholdMatrix {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) :
    Multiset.count lam (algThresholdMatrix a lam).charpoly.roots = algPosLamMult a := by
  classical
  have h1 : -lam ≠ lam := fun h ↦ hlam (by linarith)
  have h3 : 2 * lam ≠ lam := fun h ↦ hlam (by linarith)
  rw [roots_charpoly_algThresholdMatrix ha lam]; simp [Multiset.count_replicate, h1, hlam.symm, h3]
/-- When `lam ≠ 0`, `2 * lam` has exact algebraic multiplicity `algTwoLamMult r` in
`algThresholdMatrix a lam`. -/
theorem count_two_lam_roots_charpoly_algThresholdMatrix {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) :
    Multiset.count (2 * lam) (algThresholdMatrix a lam).charpoly.roots = algTwoLamMult r := by
  classical
  have h1 : -lam ≠ 2 * lam := fun h ↦ hlam (by linarith)
  have h3 : lam ≠ 2 * lam := fun h ↦ hlam (by linarith)
  rw [roots_charpoly_algThresholdMatrix ha lam]
  simp [Multiset.count_replicate, h1, (mul_ne_zero two_ne_zero hlam).symm, h3]

/-- For positive bag sizes `∀ i, 1 ≤ a i` and any `lam : ℝ`, every real eigenvalue of
`algThresholdMatrix a lam` belongs to `{-lam, 0, lam, 2 * lam}`. -/
theorem spectrum_algThresholdMatrix_subset {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    spectrum ℝ (algThresholdMatrix a lam).mulVecLin ⊆ ({-lam, 0, lam, 2 * lam} : Set ℝ) := by
  intro μ hμ
  rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_algThresholdMatrix ha lam] at hμ
  simp only [Multiset.mem_add] at hμ
  rcases hμ with ((h1 | h2) | h3) | h4 <;> simp [(Multiset.mem_replicate.mp ‹_›).2]
/-- When `4 ≤ r` and `∀ i, 1 ≤ a i`, all four scalars `-lam, 0, lam, 2 * lam` occur in the real
operator spectrum of `algThresholdMatrix a lam`. -/
theorem spectrum_algThresholdMatrix_eq {r : ℕ} {a : Fin r → ℕ}
    (hr : 4 ≤ r) (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    spectrum ℝ (algThresholdMatrix a lam).mulVecLin = ({-lam, 0, lam, 2 * lam} : Set ℝ) := by
  refine Set.Subset.antisymm (spectrum_algThresholdMatrix_subset ha lam) fun μ hμ ↦ ?_
  rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_algThresholdMatrix ha lam]
  have hn : algNegLamMult r ≠ 0 := by simp [algNegLamMult_def]; omega
  have hz : algZeroMult a ≠ 0 := by simp [algZeroMult_def]; omega
  have hp : algPosLamMult a ≠ 0 := by simp [algPosLamMult_def]; omega
  have ht : algTwoLamMult r ≠ 0 := by simp [algTwoLamMult_def]; omega
  rcases hμ with rfl | rfl | rfl | rfl <;> simp [Multiset.mem_replicate, hn, hz, hp, ht]
/-- When `4 ≤ r`, `∀ i, 1 ≤ a i`, and `lam ≠ 0`, `algThresholdMatrix a lam` has exactly `4`
distinct real eigenvalues. -/
theorem ncard_spectrum_algThresholdMatrix_eq_four {r : ℕ} {a : Fin r → ℕ}
    (hr : 4 ≤ r) (ha : ∀ i, 1 ≤ a i) {lam : ℝ} (hlam : lam ≠ 0) :
    (spectrum ℝ (algThresholdMatrix a lam).mulVecLin).ncard = 4 := by
  rw [spectrum_algThresholdMatrix_eq hr ha lam]
  have h1 : -lam ∉ ({0, lam, 2 * lam} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨neg_ne_zero.mpr hlam, fun h ↦ hlam (by linarith), fun h ↦ hlam (by linarith)⟩
  have h2 : (0 : ℝ) ∉ ({lam, 2 * lam} : Set ℝ) := by
    simp [hlam.symm, (mul_ne_zero two_ne_zero hlam).symm]
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_pair (fun h : lam = 2 * lam ↦ hlam (by linarith))]

end ExactMultiplicityList

/-! ### 3. Six-Bag Specialization (`0^{a₁} 1^{a₂} 0^{a₃} 1^{a₄} 0^{a₅} 1^{a₆}`) -/

section SixBagExamples

/-- Explicit evaluation of all nine nonzero reduced inter-bag edge weights of `algUnitInterWeight`
on `Fin 6`. -/
theorem algUnitInterWeight_six_edges (lam : ℝ) :
    algUnitInterWeight (r := 6) lam 0 1 = lam ∧
    algUnitInterWeight (r := 6) lam 0 3 = -lam / 2 ∧
    algUnitInterWeight (r := 6) lam 1 3 = -lam / 2 ∧
    algUnitInterWeight (r := 6) lam 2 3 = -lam * Real.sqrt 2 / 2 ∧
    algUnitInterWeight (r := 6) lam 0 5 = lam / 4 ∧
    algUnitInterWeight (r := 6) lam 1 5 = lam / 4 ∧
    algUnitInterWeight (r := 6) lam 2 5 = lam * Real.sqrt 2 / 4 ∧
    algUnitInterWeight (r := 6) lam 3 5 = lam / 2 ∧
    algUnitInterWeight (r := 6) lam 4 5 = lam * Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
  have hpow4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  refine ⟨algUnitInterWeight_zero_one lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [algUnitInterWeight_zero_eq_one lam (by decide : 3 ≤ (3 : Fin 6).val),
      algUnitInterWeight_of_one_le_mod_three lam (by decide) (by decide) (by decide)]
    change -lam / Real.sqrt 2 ^ 2 = -lam / 2; rw [hsq]
  · rw [algUnitInterWeight_of_one_le_mod_three lam (by decide) (by decide) (by decide)]
    change -lam / Real.sqrt 2 ^ 2 = -lam / 2; rw [hsq]
  · rw [algUnitInterWeight_of_one_le_mod_three lam (by decide) (by decide) (by decide)]
    change -lam / Real.sqrt 2 ^ 1 = -lam * Real.sqrt 2 / 2
    rw [pow_one, div_eq_div_iff hs2 two_ne_zero, mul_assoc, hmul]
  · rw [algUnitInterWeight_zero_eq_one lam (by decide : 3 ≤ (5 : Fin 6).val),
      algUnitInterWeight_of_one_le_mod_one lam (by decide) (by decide) (by decide)]
    change lam / Real.sqrt 2 ^ 4 = lam / 4; rw [hpow4]
  · rw [algUnitInterWeight_of_one_le_mod_one lam (by decide) (by decide) (by decide)]
    change lam / Real.sqrt 2 ^ 4 = lam / 4; rw [hpow4]
  · rw [algUnitInterWeight_of_one_le_mod_one lam (by decide) (by decide) (by decide)]
    change lam / Real.sqrt 2 ^ 3 = lam * Real.sqrt 2 / 4
    rw [hpow3, div_eq_div_iff (mul_ne_zero two_ne_zero hs2) (by norm_num)]
    calc lam * 4 = lam * (2 * 2) := by ring
      _ = lam * (2 * (Real.sqrt 2 * Real.sqrt 2)) := by rw [hmul]
      _ = lam * Real.sqrt 2 * (2 * Real.sqrt 2) := by ring
  · rw [algUnitInterWeight_of_one_le_mod_one lam (by decide) (by decide) (by decide)]
    change lam / Real.sqrt 2 ^ 2 = lam / 2; rw [hsq]
  · rw [algUnitInterWeight_of_one_le_mod_one lam (by decide) (by decide) (by decide)]
    change lam / Real.sqrt 2 ^ 1 = lam * Real.sqrt 2 / 2
    rw [pow_one, div_eq_div_iff hs2 two_ne_zero, mul_assoc, hmul]

/-- Exact characteristic root multiset `{(-lam)², 0, lam², 2 * lam}` of the `6`-vertex unit-bag
reduced matrix `T₁`. -/
theorem roots_charpoly_algUnitThresholdMatrix_six (lam : ℝ) :
    (unitThresholdMatrix false (fourEigenUnitWeight (r := 6) lam)
        (algUnitInterWeight lam)).charpoly.roots =
      Multiset.replicate 2 (-lam) + {0} + Multiset.replicate 2 lam + {2 * lam} := by
  rw [roots_charpoly_algUnitThresholdMatrix 6 lam]; simp [algNegLamMult_def, algTwoLamMult_def]
/-- Exact characteristic root multiset of the `6`-bag uniform weighted threshold matrix
`algThresholdMatrix a lam` under `∀ i, 1 ≤ a i`. -/
theorem roots_charpoly_algThresholdMatrix_six {a : Fin 6 → ℕ} (ha : ∀ i, 1 ≤ a i) (lam : ℝ) :
    (algThresholdMatrix a lam).charpoly.roots =
      Multiset.replicate (a 0 + a 3 + a 4 - 2) 0 + Multiset.replicate (a 1 + a 2 + a 5 - 1) lam +
        Multiset.replicate 2 (-lam) + {2 * lam} := by
  rw [roots_charpoly_algThresholdMatrix_mul_four_add_two (k := 1) rfl ha lam]
  have hA : fourEigenZeroIsoCount a = (a 0 - 1) + (a 3 - 1) + (a 4 - 1) := by
    rw [fourEigenZeroIsoCount_def]
    have hf : Finset.univ.filter (fun i : Fin 6 ↦ i.val % 4 = 0 ∨ i.val % 4 = 3) = {0, 3, 4} := by
      decide
    rw [hf]; simp [add_assoc]
  have hB : fourEigenLambdaIsoCount a = (a 1 - 1) + (a 2 - 1) + (a 5 - 1) := by
    rw [fourEigenLambdaIsoCount_def]
    have hf : Finset.univ.filter (fun i : Fin 6 ↦ i.val % 4 = 1 ∨ i.val % 4 = 2) = {1, 2, 5} := by
      decide
    rw [hf]; simp [add_assoc]
  have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4; have := ha 5
  have hz : fourEigenZeroIsoCount a + 1 = a 0 + a 3 + a 4 - 2 := by omega
  have hl : fourEigenLambdaIsoCount a + 1 + 1 = a 1 + a 2 + a 5 - 1 := by omega
  rw [hz, hl, Multiset.replicate_one]; ac_rfl

end SixBagExamples

/-! ### 4. Main Four-Eigenvalue Theorem for Finite Threshold Graphs -/

section MainTheorem

/-- **Four-eigenvalue realization for threshold graphs (operator spectrum)**: for every finite
threshold graph `G` and every nonzero real scalar `lam ≠ 0`, there exists a symmetric matrix
`M ∈ G.symmPattern ℝ` whose operator spectrum is contained in `{-lam, 0, lam, 2 * lam}`. -/
theorem IsThresholdGraph.exists_mem_symmPattern_spectrum_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ M ∈ G.symmPattern ℝ, spectrum ℝ M.mulVecLin ⊆ ({-lam, 0, lam, 2 * lam} : Set ℝ) := by
  obtain ⟨r, a, ha, ⟨e⟩⟩ := hG.exists_iso_thresholdBagGraph
  refine ⟨(algThresholdMatrix a lam).reindex e.symm.toEquiv e.symm.toEquiv,
    (reindex_mem_symmPattern_iff ℝ e.symm).mpr (algThresholdMatrix_mem_symmPattern ha hlam), ?_⟩
  rw [Matrix.spectrum_mulVecLin_reindex]; exact spectrum_algThresholdMatrix_subset ha lam
/-- **Four-eigenvalue realization for threshold graphs (matrix spectrum)**: for every finite
threshold graph `G` on a vertex type with `[DecidableEq V]` and every `lam ≠ 0`, there exists
`M ∈ G.symmPattern ℝ` with `spectrum ℝ M ⊆ {-lam, 0, lam, 2 * lam}`. -/
theorem IsThresholdGraph.exists_mem_symmPattern_matrix_spectrum_subset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ M ∈ G.symmPattern ℝ, spectrum ℝ M ⊆ ({-lam, 0, lam, 2 * lam} : Set ℝ) := by
  simpa only [Matrix.spectrum_real_mulVecLin_eq] using
    IsThresholdGraph.exists_mem_symmPattern_spectrum_subset hG hlam
private lemma card_fourEigenFinset_le : by classical exact ({-1, 0, 1, 2} : Finset ℝ).card ≤ 4 := by
  classical
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_le_two)))
/-- **Main bound on minimum distinct eigenvalues of threshold graphs**: every finite threshold
graph `G` satisfies `G.minDistinctEigenvalues ≤ 4`. -/
theorem IsThresholdGraph.minDistinctEigenvalues_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) : G.minDistinctEigenvalues ≤ 4 := by
  classical
  obtain ⟨M, hM, hsub⟩ := IsThresholdGraph.exists_mem_symmPattern_spectrum_subset hG one_ne_zero
  exact (minDistinctEigenvalues_le_of_spectrum_mulVecLin_subset (S := {-1, 0, 1, 2}) hM
    (by simpa using hsub)).trans card_fourEigenFinset_le

end MainTheorem

/-! ### 5. Common-Spectrum Disjoint-Union Equality and Unions of Threshold Graphs -/

section DisjointUnions

/-- **Common-spectrum block-diagonal equality**: if a finite set `S : Finset ℝ` has cardinality
`Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues)` and each component `G i` admits a
symmetric realization with operator spectrum contained in `S`, then `sigmaGraph G` admits a
block-diagonal symmetric realization whose operator spectrum equals `S`. -/
theorem exists_mem_symmPattern_sigmaGraph_spectrum_eq {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)} {S : Finset ℝ}
    (hcard : S.card = Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues))
    (hM : ∀ i, ∃ M ∈ (G i).symmPattern ℝ, spectrum ℝ M.mulVecLin ⊆ (S : Set ℝ)) :
    ∃ M ∈ (sigmaGraph G).symmPattern ℝ, spectrum ℝ M.mulVecLin = (S : Set ℝ) := by
  classical
  choose M hM_mem hM_sub using hM
  let B : Matrix (Σ i, W i) (Σ i, W i) ℝ := Matrix.blockDiagonal' M
  have hB : B ∈ (sigmaGraph G).symmPattern ℝ :=
    blockDiagonal'_mem_symmPattern_sigmaGraph_iff.mpr hM_mem
  have hsub : spectrum ℝ B.mulVecLin ⊆ (S : Set ℝ) := by
    rw [Matrix.spectrum_mulVecLin_blockDiagonal']; exact Set.iUnion_subset hM_sub
  refine ⟨B, hB, Set.eq_of_subset_of_ncard_le hsub ?_ S.finite_toSet⟩
  rw [Set.ncard_coe_finset, hcard]
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i ↦ (G i).minDistinctEigenvalues)
    exact hi₀ ▸ (minDistinctEigenvalues_le_sigmaGraph G i₀).trans
      (minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hB)
/-- **Common-spectrum disjoint-union formula**: if a finite set `S : Finset ℝ` of cardinality
`Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues)` contains the operator spectrum of a
realization of every component `G i`, then `(sigmaGraph G).minDistinctEigenvalues` equals the
component supremum. -/
theorem minDistinctEigenvalues_sigmaGraph_eq_sup {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)} {S : Finset ℝ}
    (hcard : S.card = Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues))
    (hM : ∀ i, ∃ M ∈ (G i).symmPattern ℝ, spectrum ℝ M.mulVecLin ⊆ (S : Set ℝ)) :
    (sigmaGraph G).minDistinctEigenvalues =
      Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues) :=
  le_antisymm
    ((minDistinctEigenvalues_sigmaGraph_le_of_exists_spectrum_mulVecLin_subset hM).trans_eq hcard)
    (Finset.sup_le fun i _ ↦ minDistinctEigenvalues_le_sigmaGraph G i)
/-- **Disjoint union of threshold graphs (indexed form)**: if every component `G i` of a finite
indexed disjoint union `sigmaGraph G` is a threshold graph, then
`(sigmaGraph G).minDistinctEigenvalues ≤ 4`. -/
theorem minDistinctEigenvalues_sigmaGraph_le_four {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)}
    (hG : ∀ i, (G i).IsThresholdGraph) : (sigmaGraph G).minDistinctEigenvalues ≤ 4 := by
  classical
  have hM : ∀ i, ∃ M ∈ (G i).symmPattern ℝ,
      spectrum ℝ M.mulVecLin ⊆ (({-1, 0, 1, 2} : Finset ℝ) : Set ℝ) := fun i ↦ by
    obtain ⟨M, hMm, hMs⟩ :=
      IsThresholdGraph.exists_mem_symmPattern_spectrum_subset (hG i) one_ne_zero
    exact ⟨M, hMm, by simpa using hMs⟩
  exact (minDistinctEigenvalues_sigmaGraph_le_of_exists_spectrum_mulVecLin_subset hM).trans
    card_fourEigenFinset_le
/-- **Disjoint sum of two threshold graphs**: if `G` and `H` are finite threshold graphs, then
`(G ⊕g H).minDistinctEigenvalues ≤ 4`. -/
theorem IsThresholdGraph.minDistinctEigenvalues_sum_le_four {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsThresholdGraph) (hH : H.IsThresholdGraph) : (G ⊕g H).minDistinctEigenvalues ≤ 4 := by
  classical
  obtain ⟨A, hA, hAs⟩ := IsThresholdGraph.exists_mem_symmPattern_spectrum_subset hG one_ne_zero
  obtain ⟨B, hB, hBs⟩ := IsThresholdGraph.exists_mem_symmPattern_spectrum_subset hH one_ne_zero
  exact (minDistinctEigenvalues_sum_le_of_spectrum_mulVecLin_subset (S := {-1, 0, 1, 2}) hA hB
    (by simpa using hAs) (by simpa using hBs)).trans card_fourEigenFinset_le
/-- **Disjoint union of threshold graphs (connected-component form)**: if every connected component
of a finite simple graph `G` induces a threshold graph, then `G.minDistinctEigenvalues ≤ 4`. -/
theorem minDistinctEigenvalues_le_four_of_component_isThresholdGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hG : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsThresholdGraph) :
    G.minDistinctEigenvalues ≤ 4 := by
  classical
  rw [G.connectedComponentSigmaIso.minDistinctEigenvalues_eq]
  exact minDistinctEigenvalues_sigmaGraph_le_four hG

end DisjointUnions

/-! ### 6. Property C on Disjoint Unions and Connected Components -/

section PropertyC

/-- For any finite indexed family `G` of finite simple graphs, the supremum of component
`minDistinctEigenvalues` never exceeds `(sigmaGraph G).minDistinctEigenvalues`. -/
theorem sup_minDistinctEigenvalues_le_sigmaGraph {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] (G : ∀ i : ι, SimpleGraph (W i)) :
    Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues) ≤
      (sigmaGraph G).minDistinctEigenvalues :=
  Finset.sup_le fun i _ ↦ minDistinctEigenvalues_le_sigmaGraph G i
/-- For any finite simple graph `G`, the supremum of `(G.induce c.supp).minDistinctEigenvalues`
over connected components `c` never exceeds `G.minDistinctEigenvalues`. -/
theorem sup_minDistinctEigenvalues_component_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    Finset.univ.sup (fun c : G.ConnectedComponent ↦ (G.induce c.supp).minDistinctEigenvalues) ≤
      G.minDistinctEigenvalues := by
  rw [G.connectedComponentSigmaIso.minDistinctEigenvalues_eq]
  exact sup_minDistinctEigenvalues_le_sigmaGraph (fun c : G.ConnectedComponent ↦ c.toSimpleGraph)
/-- **Property C for disjoint unions of threshold graphs at value `4`**: if every component `G i`
is a threshold graph and the component supremum of `minDistinctEigenvalues` equals `4`, then
`(sigmaGraph G).minDistinctEigenvalues = 4`. -/
theorem minDistinctEigenvalues_sigmaGraph_eq_four_of_sup_eq_four {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)}
    (hG : ∀ i, (G i).IsThresholdGraph)
    (hsup : Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues) = 4) :
    (sigmaGraph G).minDistinctEigenvalues = 4 :=
  le_antisymm (minDistinctEigenvalues_sigmaGraph_le_four hG)
    (hsup ▸ sup_minDistinctEigenvalues_le_sigmaGraph G)
/-- **Property C for disjoint unions at value `1`**: whenever
`(sigmaGraph G).minDistinctEigenvalues = 1`, it equals the component supremum
`Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues)`. -/
theorem minDistinctEigenvalues_sigmaGraph_eq_sup_of_eq_one {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)}
    (h1 : (sigmaGraph G).minDistinctEigenvalues = 1) :
    (sigmaGraph G).minDistinctEigenvalues =
      Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues) := by
  have hne : ¬ IsEmpty (Σ i, W i) := by
    rw [← minDistinctEigenvalues_eq_zero_iff (sigmaGraph G), h1]; exact one_ne_zero
  obtain ⟨⟨i₀, w₀⟩⟩ := not_isEmpty_iff.mp hne
  have _ : Nonempty (W i₀) := ⟨w₀⟩
  have hge : 1 ≤ Finset.univ.sup (fun i ↦ (G i).minDistinctEigenvalues) :=
    (one_le_minDistinctEigenvalues (G i₀)).trans
      (Finset.le_sup (f := fun i ↦ (G i).minDistinctEigenvalues) (Finset.mem_univ i₀))
  have hle := (sup_minDistinctEigenvalues_le_sigmaGraph G).trans_eq h1
  omega
/-- If `(sigmaGraph G).minDistinctEigenvalues = 1` and every component vertex type `W i` is
nonempty, then every component satisfies `(G i).minDistinctEigenvalues = 1`. -/
theorem minDistinctEigenvalues_component_eq_one_of_sigmaGraph_eq_one {ι : Type*} {W : ι → Type*}
    [Fintype ι] [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {G : ∀ i, SimpleGraph (W i)}
    (h1 : (sigmaGraph G).minDistinctEigenvalues = 1) (i : ι) :
    (G i).minDistinctEigenvalues = 1 :=
  le_antisymm ((minDistinctEigenvalues_le_sigmaGraph G i).trans_eq h1)
    (one_le_minDistinctEigenvalues (G i))
private lemma spectrum_diagonal_const_subset {U : Type*} [Fintype U] [DecidableEq U] (μ₀ : ℝ) :
    spectrum ℝ (Matrix.diagonal (fun _ : U ↦ μ₀)).mulVecLin ⊆ ({μ₀} : Set ℝ) := by
  intro μ hμ
  rw [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly, Matrix.charpoly_diagonal,
    Polynomial.IsRoot.def, Finset.prod_const, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hμ
  rcases eq_zero_or_pos (Finset.univ : Finset U).card with h0 | hpos
  · rw [h0, pow_zero] at hμ; exact absurd hμ one_ne_zero
  · rw [pow_eq_zero_iff hpos.ne', sub_eq_zero] at hμ; exact Set.mem_singleton_of_eq hμ

/-- **Unconditional Property C for `2K₂`-free graphs**: for every finite simple graph `G` with no
induced copy of `twoK2Graph`, `G.minDistinctEigenvalues` equals the supremum of
`(G.induce c.supp).minDistinctEigenvalues` over its connected components `c`. -/
theorem minDistinctEigenvalues_eq_sup_component_of_isEmpty_twoK2Graph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    G.minDistinctEigenvalues =
      Finset.univ.sup
        (fun c : G.ConnectedComponent ↦ (G.induce c.supp).minDistinctEigenvalues) := by
  refine le_antisymm ?_ (sup_minDistinctEigenvalues_component_le G)
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · have ⟨v₀⟩ := hNE
    classical
    by_cases hbot : G = ⊥
    · subst hbot; rw [minDistinctEigenvalues_bot]
      let c₀ : (⊥ : SimpleGraph V).ConnectedComponent := (⊥ : SimpleGraph V).connectedComponentMk v₀
      have _ : Nonempty c₀.supp := ⟨⟨v₀, (c₀.mem_supp_iff v₀).mpr rfl⟩⟩
      exact (one_le_minDistinctEigenvalues ((⊥ : SimpleGraph V).induce c₀.supp)).trans
        (Finset.le_sup (f := fun c : (⊥ : SimpleGraph V).ConnectedComponent ↦
          ((⊥ : SimpleGraph V).induce c.supp).minDistinctEigenvalues) (Finset.mem_univ c₀))
    · have hex : ∃ u v : V, G.Adj u v := by
        by_contra hall; push Not at hall
        exact hbot (SimpleGraph.ext (funext₂ fun u v ↦ propext (iff_of_false (hall u v) id)))
      obtain ⟨u₀, w₀, hadj₀⟩ := hex
      let c₀ : G.ConnectedComponent := G.connectedComponentMk u₀
      have hu₀ : u₀ ∈ c₀.supp := (c₀.mem_supp_iff u₀).mpr rfl
      have hcw₀ : G.connectedComponentMk w₀ = c₀ :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj hadj₀).symm
      have hc_bot : ∀ c : G.ConnectedComponent, c ≠ c₀ → G.induce c.supp = ⊥ := by
        intro c hc; ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
        intro hadj_xy
        have hcx : G.connectedComponentMk x = c := (c.mem_supp_iff x).mp hx
        have hcy : G.connectedComponentMk y = c := (c.mem_supp_iff y).mp hy
        have hn1 : ¬ G.Adj u₀ x := fun h ↦
          hc (hcx.symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm)
        have hn2 : ¬ G.Adj u₀ y := fun h ↦
          hc (hcy.symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm)
        have hn3 : ¬ G.Adj w₀ x := fun h ↦ hc <|
          hcx.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hcw₀)
        have hn4 : ¬ G.Adj w₀ y := fun h ↦ hc <|
          hcy.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hcw₀)
        exact h2K2.false (twoK2GraphEmbedding hadj₀ hadj_xy hn1 hn2 hn3 hn4)
      obtain ⟨A₀, hA₀, hncard₀⟩ :=
        (G.induce c₀.supp).exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq
      let S : Finset ℝ := (Matrix.finite_spectrum_mulVecLin A₀).toFinset
      have hScard : S.card = (G.induce c₀.supp).minDistinctEigenvalues := by
        rw [← Set.ncard_coe_finset S]; simpa [S] using hncard₀
      have _ : Nonempty c₀.supp := ⟨⟨u₀, hu₀⟩⟩
      have hSpos : 0 < S.card := hScard.symm ▸ one_le_minDistinctEigenvalues (G.induce c₀.supp)
      obtain ⟨μ₀, hμ₀⟩ := Finset.card_pos.mp hSpos
      have hM : ∀ c : G.ConnectedComponent,
          ∃ M ∈ c.toSimpleGraph.symmPattern ℝ, spectrum ℝ M.mulVecLin ⊆ (S : Set ℝ) := fun c ↦ by
        by_cases hcc : c = c₀
        · subst hcc; exact ⟨A₀, hA₀, fun μ hμ ↦ by simpa [S] using hμ⟩
        · refine ⟨Matrix.diagonal (fun _ : c ↦ μ₀), ?_, ?_⟩
          · change Matrix.diagonal (fun _ : c.supp ↦ μ₀) ∈ (G.induce c.supp).symmPattern ℝ
            rw [hc_bot c hcc, mem_symmPattern_bot_iff]
            exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
          · exact (spectrum_diagonal_const_subset μ₀).trans
              (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hμ₀))
      rw [G.connectedComponentSigmaIso.minDistinctEigenvalues_eq]
      exact (minDistinctEigenvalues_sigmaGraph_le_of_exists_spectrum_mulVecLin_subset hM).trans
        (hScard.trans_le (Finset.le_sup
          (f := fun c : G.ConnectedComponent ↦ (G.induce c.supp).minDistinctEigenvalues)
          (Finset.mem_univ c₀)))

/-- **Unconditional Property C for threshold graphs**: for every finite threshold graph `G`,
`G.minDistinctEigenvalues` equals the maximum of `(G.induce c.supp).minDistinctEigenvalues` across
its connected components `c`. -/
theorem IsThresholdGraph.minDistinctEigenvalues_eq_sup_component {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] (hG : G.IsThresholdGraph) :
    G.minDistinctEigenvalues =
      Finset.univ.sup (fun c : G.ConnectedComponent ↦ (G.induce c.supp).minDistinctEigenvalues) :=
  minDistinctEigenvalues_eq_sup_component_of_isEmpty_twoK2Graph hG.isEmpty_twoK2Graph_embedding
/-- If a finite threshold graph `G` satisfies `G.minDistinctEigenvalues = 4`, then some connected
component `c` of `G` satisfies `(G.induce c.supp).minDistinctEigenvalues = 4`. -/
theorem IsThresholdGraph.exists_component_minDistinctEigenvalues_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) (h4 : G.minDistinctEigenvalues = 4) :
    ∃ c : G.ConnectedComponent,
      have : Fintype c.supp := Fintype.ofFinite c.supp
      (G.induce c.supp).minDistinctEigenvalues = 4 := by
  classical
  have hsup := (IsThresholdGraph.minDistinctEigenvalues_eq_sup_component hG).symm.trans h4
  have hne : ¬ IsEmpty G.ConnectedComponent := fun hE ↦ by simp at hsup
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hne))
    (fun c : G.ConnectedComponent ↦ (G.induce c.supp).minDistinctEigenvalues)
  exact ⟨c, by convert hc.symm.trans hsup⟩
/-- If a finite threshold graph `G` satisfies `G.minDistinctEigenvalues = 1`, then every connected
component `c` of `G` satisfies `(G.induce c.supp).minDistinctEigenvalues = 1`. -/
theorem IsThresholdGraph.forall_component_minDistinctEigenvalues_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) (h1 : G.minDistinctEigenvalues = 1)
    (c : G.ConnectedComponent) [Fintype c.supp] :
    (G.induce c.supp).minDistinctEigenvalues = 1 := by
  classical
  have hsup := (IsThresholdGraph.minDistinctEigenvalues_eq_sup_component hG).symm.trans h1
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have _ : Nonempty c.supp := ⟨⟨v, hv⟩⟩
  have hge := one_le_minDistinctEigenvalues (G.induce c.supp)
  have hle : (G.induce c.supp).minDistinctEigenvalues ≤ 1 := by
    have hle' := Finset.le_sup
      (f := fun d : G.ConnectedComponent ↦ (G.induce d.supp).minDistinctEigenvalues)
      (Finset.mem_univ c)
    convert hle'.trans_eq hsup
  omega

end PropertyC

/-! ### 7. Intended-Domain Joint Non-Vacuity Benchmarks -/

section Benchmarks

/-- **Benchmark 1 (`12`-vertex, `6`-bag connected threshold graph)**: `thresholdBagGraph false`
with bag sizes `![2, 2, 2, 2, 2, 2]` and `lam = 2` is a connected threshold graph whose explicit
matrix `algThresholdMatrix ![2, 2, 2, 2, 2, 2] 2` lies in its symmetric pattern, has exact
`12`-root multiset `{-2, -2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 4}`, and has operator spectrum
`{-2, 0, 2, 4}`. -/
theorem algThresholdMatrix_sixBag_two_benchmark :
    let bags : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 2]
    (thresholdBagGraph false bags).IsThresholdGraph ∧
      (thresholdBagGraph false bags).Connected ∧
      algThresholdMatrix bags 2 ∈ (thresholdBagGraph false bags).symmPattern ℝ ∧
      (algThresholdMatrix bags 2).charpoly.roots =
        {-2, -2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 4} ∧
      spectrum ℝ (algThresholdMatrix bags 2).mulVecLin = {-2, 0, 2, 4} := by
  intro bags
  have ha : ∀ i : Fin 6, 1 ≤ bags i := fun i ↦ by fin_cases i <;> decide
  have hconn : (thresholdBagGraph false bags).Connected :=
    (connected_thresholdBagGraph_false_iff (by omega) ha).mpr (.inl ⟨3, rfl⟩)
  have hpat : algThresholdMatrix bags 2 ∈ (thresholdBagGraph false bags).symmPattern ℝ :=
    algThresholdMatrix_mem_symmPattern ha two_ne_zero
  have hroots : (algThresholdMatrix bags 2).charpoly.roots =
      {-2, -2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 4} := by
    rw [roots_charpoly_algThresholdMatrix_six ha 2]
    have h0 : bags 0 + bags 3 + bags 4 - 2 = 4 := by decide
    have h1 : bags 1 + bags 2 + bags 5 - 1 = 5 := by decide
    have hm : -(2 : ℝ) = -2 := rfl
    have ht : 2 * (2 : ℝ) = 4 := by norm_num
    rw [h0, h1, hm, ht]
    simp only [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.replicate_zero,
      ← Multiset.singleton_add, add_zero]
    ac_rfl
  have hspec : spectrum ℝ (algThresholdMatrix bags 2).mulVecLin = {-2, 0, 2, 4} := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
      spectrum_algThresholdMatrix_eq (by omega : 4 ≤ 6) ha 2
  exact ⟨isThresholdGraph_thresholdBagGraph false bags, hconn, hpat, hroots, hspec⟩

/-- **Benchmark 2 (`8`-vertex disconnected non-threshold union of threshold graphs)**: both
summands of `diamondGraph ⊕g diamondGraph` are threshold graphs, while their disjoint sum is
disconnected and fails `IsThresholdGraph` (containing an induced `twoK2Graph`), yet still satisfies
`(diamondGraph ⊕g diamondGraph).minDistinctEigenvalues ≤ 4`. -/
theorem sum_diamondGraph_minDistinctEigenvalues_le_four_benchmark :
    diamondGraph.IsThresholdGraph ∧
      ¬ (diamondGraph ⊕g diamondGraph).Connected ∧
      ¬ (diamondGraph ⊕g diamondGraph).IsThresholdGraph ∧
      (diamondGraph ⊕g diamondGraph).minDistinctEigenvalues ≤ 4 := by
  have hadjL : (diamondGraph ⊕g diamondGraph).Adj (.inl 0) (.inl 1) :=
    sum_adj_inl.mpr (by decide : diamondGraph.Adj 0 1)
  have hadjR : (diamondGraph ⊕g diamondGraph).Adj (.inr 0) (.inr 1) :=
    sum_adj_inr.mpr (by decide : diamondGraph.Adj 0 1)
  have hnotT : ¬ (diamondGraph ⊕g diamondGraph).IsThresholdGraph := fun hT ↦
    hT.isEmpty_twoK2Graph_embedding.false
      (twoK2GraphEmbedding hadjL hadjR
        (not_adj_sum_inl_inr _ _) (not_adj_sum_inl_inr _ _)
        (not_adj_sum_inl_inr _ _) (not_adj_sum_inl_inr _ _))
  exact ⟨isThresholdGraph_diamondGraph, not_connected_sum, hnotT,
    IsThresholdGraph.minDistinctEigenvalues_sum_le_four
      isThresholdGraph_diamondGraph isThresholdGraph_diamondGraph⟩

end Benchmarks

end Papers.arxiv_2505_13024
