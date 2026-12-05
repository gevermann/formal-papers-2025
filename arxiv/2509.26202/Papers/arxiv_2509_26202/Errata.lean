module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Yue Chu, Qingying Zhang,
   Jiang Zhou, "Perron-Frobenius theorem for dual tensors and its applications",
   arXiv:2509.26202, https://arxiv.org/abs/2509.26202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26202.HypergraphCentrality

import PaperLib.Combinatorics.Hypergraph.SpectralDigraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples (Standard Lean Axioms)

This module proves explicit, standard-Lean-axioms counterexamples to the four minor misstatements
identified in `arXiv:2509.26202` (`0928.tex`), each verifying all standing and local hypotheses
jointly on concrete objects:

1. **Theorem 3.2(2) unit-norm left nullvector (`0928.tex:187`)**:
   - `thm3_2_unit_norm_erratum` (`m = 2`, `Fin 2`, non-unit symmetric `x_s = ![2, 2]`):
     `(x_sᵀ x_s)⁻¹ x_s` satisfies `(x_sᵀ x_s)⁻¹ x_sᵀ M = 0` yet has squared Euclidean norm
     `1/8 ≠ 1`.
   - `thm3_2_unit_norm_erratum_normalized_m3` (`m = 3`, `Fin 3`, normalized `‖x_s‖_3 = 1`):
     even under the Section 4 `‖x_s‖_m = 1` convention, `(x_sᵀ x_s)⁻¹ x_s` fails unit 2-norm.
2. **Theorem 3.2(4) group-inverse formula without symmetry (`0928.tex:193`)**:
   - `thm3_2_drazin_unsymmetric_erratum` (`m = 2`, `Fin 2`, `A_s = ![![0, 1], ![4, 0]]`,
     `A_d = ![![1, 0], ![0, 0]]`): all hypotheses hold with `x_s ⬝ᵥ x_d = 0`, yet
     `x_d = ![1/5, -1/10] ≠ ![1/8, -1/4] = M^\# (A_d - λ_d I) x_s`.
3. **Hypergraph dual matrix off-diagonal sign omission (`0928.tex:258`)**:
   - `hypergraphDualMatrixLiteral_sign_erratum` (`m = 2` on `K₂`) and
     `hypergraphDualMatrixLiteral_sign_erratum_m3` (`m = 3` on a single 3-edge on `Fin 3`): the
     unsigned expression `hypergraphDualMatrixLiteral` fails `IsZMatrix`, `IsSingularMMatrix`, and
     `M_lit *ᵥ x_s = 0`.
4. **Overgeneralized hyperedge perturbation ranking (`0928.tex:380`)**:
   - `hypergraph_perturbed_ranking_erratum` (`m = 2`, connected `3`-regular cubic graph on
     `Fin 12`): perturbing edge `{2, 3}` gives `(x_s)_3 = (x_s)_5` with `3 ∈ {2, 3}`, `5 ∉ {2, 3}`,
     yet `dualPartVec x 3 < dualPartVec x 5`.
-/

public section

namespace Papers.arxiv_2509_26202

open DualNumber TrivSqZeroExt Matrix
open scoped Finset Hypergraph

/-! ### 1. Theorem 3.2(2): `(x_sᵀ x_s)⁻¹ x_s` is not unit norm when `‖x_s‖₂ ≠ 1` -/

section UnitNormErratum

/-- Refutation of the symmetric unit-norm claim in `0928.tex:187` (`(x_sᵀ x_s)⁻¹ x_s` has norm
`1` only when `‖x_s‖₂ = 1`): on `allDistinctTensor 2` (`Fin 2`) with positive eigenvector
`x_s = ![2, 2]`, `y = (x_sᵀ x_s)⁻¹ • x_s` satisfies `y ᵥ* M = 0` and `0 < y i` yet
`∑ i, y i ^ 2 = 1 / 8 ≠ 1`. -/
theorem thm3_2_unit_norm_erratum :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ[ε]) (lam : ℝ[ε]) (x : Fin 2 → ℝ[ε]),
      (stdPartTensor A).IsNonneg ∧ (stdPartTensor A).IsWeaklyIrreducible ∧
      (stdPartTensor A).IsSymmetric ∧
      IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      let xs := stdPartVec x
      let M := dualLinearization (by omega : 2 ≤ 2) (stdPartTensor A) lam.fst xs
      let y := (xs ⬝ᵥ xs)⁻¹ • xs
      (∀ i : Fin 2, 0 < y i) ∧ y ᵥ* M = 0 ∧ ∑ i : Fin 2, y i ^ 2 ≠ 1 := by
  let As : Hypermatrix 2 (Fin 2) ℝ := Hypermatrix.allDistinctTensor 2
  let A : Hypermatrix 2 (Fin 2) ℝ[ε] := mkDualTensor As 0
  let xs : Fin 2 → ℝ := ![2, 2]
  let x : Fin 2 → ℝ[ε] := mkDualVec xs 0
  let lam : ℝ[ε] := 1
  have hNonneg : (stdPartTensor A).IsNonneg := by
    rw [stdPartTensor_mkDualTensor]
    exact Hypermatrix.isNonneg_allDistinctTensor 2
  have hSym : (stdPartTensor A).IsSymmetric := by
    rw [stdPartTensor_mkDualTensor]
    exact Hypermatrix.isSymmetric_allDistinctTensor 2
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [stdPartTensor_mkDualTensor]
    exact Hypermatrix.isWeaklyIrreducible_allDistinctTensor (R := ℝ) (by omega : 1 ≤ 2)
  have hlam : IsPosDualNumber lam := by simp [lam]
  have hx : IsPosDualVec x := by
    rw [isPosDualVec_mkDualVec]
    intro i; fin_cases i <;> norm_num [xs]
  have heig_std : Hypermatrix.contract As xs = (1 : ℝ) • Hypermatrix.powVec 1 xs := by
    ext i
    rw [Hypermatrix.contract_allDistinctTensor_apply (by omega : 1 ≤ 2) xs i]
    have hxs2 : ∀ j : Fin 2, xs j = 2 := fun j ↦ by fin_cases j <;> simp [xs]
    have hcard : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_congr rfl fun j _ ↦ hxs2 j, Finset.prod_const, hcard]
    simp [hxs2 i]
  have heig : IsDualEigenvector A lam x := by
    refine ⟨stdPartVec_ne_zero_of_isPosDualVec hx, ?_⟩
    rw [thm3_1 (by omega : 2 ≤ 2) A lam x]
    simp only [A, x, lam, stdPartTensor_mkDualTensor, dualPartTensor_mkDualTensor,
      stdPartVec_mkDualVec, dualPartVec_mkDualVec, fst_one, snd_one, show 2 - 1 = 1 by omega]
    refine ⟨heig_std, ?_⟩
    ext i
    simp [mulVec_zero, Hypermatrix.contract_zero, zero_smul]
  refine ⟨A, lam, x, hNonneg, hIrr, hSym, hlam, hx, heig, ?_⟩
  dsimp only
  simp only [x, stdPartVec_mkDualVec, A, stdPartTensor_mkDualTensor, lam, fst_one]
  let y : Fin 2 → ℝ := (xs ⬝ᵥ xs)⁻¹ • xs
  have hxx : xs ⬝ᵥ xs = 8 := by simp [xs, dotProduct, Fin.sum_univ_two]; norm_num
  have hy_pos : ∀ i : Fin 2, 0 < y i := fun i ↦ by
    fin_cases i <;> simp [y, hxx, xs]
  have hy_vec : y ᵥ* dualLinearization (by omega : 2 ≤ 2) As 1 xs = 0 := by
    have hSymAs : As.IsSymmetric := Hypermatrix.isSymmetric_allDistinctTensor 2
    have hMsym := isSymm_dualLinearization (by omega : 2 ≤ 2) hSymAs 1 xs
    rw [show y = (xs ⬝ᵥ xs)⁻¹ • xs from rfl, smul_vecMul, ← mulVec_transpose, hMsym.eq,
      dualLinearization_mulVec_eq_zero (by omega) heig_std, smul_zero]
  have hy_norm : ∑ i : Fin 2, y i ^ 2 ≠ 1 := by
    simp [y, hxx, xs, Fin.sum_univ_two]
    norm_num
  exact ⟨hy_pos, hy_vec, hy_norm⟩

/-- Even when `x_s` is normalized by `‖x_s‖_m = 1` (as in Section 4) for `m = 3` on `Fin 3`,
`(x_sᵀ x_s)⁻¹ x_s` is not Euclidean unit norm (`‖(x_sᵀ x_s)⁻¹ x_s‖₂² = 3^(1/3) ≠ 1`). -/
theorem thm3_2_unit_norm_erratum_normalized_m3 :
    ∃ (A : Hypermatrix 3 (Fin 3) ℝ[ε]) (lam : ℝ[ε]) (x : Fin 3 → ℝ[ε]),
      (stdPartTensor A).IsNonneg ∧ (stdPartTensor A).IsWeaklyIrreducible ∧
      (stdPartTensor A).IsSymmetric ∧
      IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      ∑ i : Fin 3, stdPartVec x i ^ 3 = 1 ∧
      let xs := stdPartVec x
      let y := (xs ⬝ᵥ xs)⁻¹ • xs
      ∑ i : Fin 3, y i ^ 2 ≠ 1 := by
  let H3 : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {({0, 1, 2} : Set (Fin 3))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hV : V(H3) = Set.univ := rfl
  have hU : H3.IsUniform 3 := by
    rintro _ rfl
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hConn : H3.IsConnected := by
    rw [Hypergraph.isConnected_def, hV]
    refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
    exact Hypergraph.VertReachable.of_mem_edgeSet (u := u) (v := v) (e := {0, 1, 2}) rfl
      (by fin_cases u <;> simp) (by fin_cases v <;> simp)
  let A : Hypermatrix 3 (Fin 3) ℝ[ε] := mkDualTensor (H3.adjTensor 3) 0
  let s3 : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))
  let xs : Fin 3 → ℝ := fun _ ↦ s3
  let x : Fin 3 → ℝ[ε] := mkDualVec xs 0
  let lam : ℝ[ε] := 1
  have hIrr : (H3.adjTensor 3).IsWeaklyIrreducible :=
    (H3.isWeaklyIrreducible_adjTensor_iff (by omega : 2 ≤ 3) hV hU).mpr hConn
  have hxs_eq : xs = Hypermatrix.uniformVec 3 (Fin 3) := by
    ext i; simp [xs, Hypermatrix.uniformVec_apply, s3]; norm_num
  have hnorm : ∑ i : Fin 3, xs i ^ 3 = 1 := by
    rw [hxs_eq]
    exact (Hypermatrix.mem_unitSphereNonneg.mp
      (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).2
  have heig_std : Hypermatrix.contract (H3.adjTensor 3) xs = (1 : ℝ) • Hypermatrix.powVec 2 xs := by
    have hreg : H3.IsRegularOfDegree 1 := by
      rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ hV]
      intro v
      rw [Hypergraph.degree_def]
      have hinc : H3.incEdges v = {({0, 1, 2} : Set (Fin 3))} := by
        ext e
        simp only [Hypergraph.mem_incEdges_iff, H3, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by fin_cases v <;> simp⟩⟩
      rw [hinc, Set.ncard_singleton]
    have hc : xs = s3 • (1 : Fin 3 → ℝ) := funext fun _ ↦ (mul_one s3).symm
    rw [hc, Hypermatrix.contract_smul_right (by omega : 1 ≤ 3)]
    ext i
    rw [Pi.smul_apply, smul_eq_mul, H3.contract_adjTensor_one (by omega) hU i,
      (H3.isRegularOfDegree_iff_of_vertexSet_eq_univ hV 1).mp hreg i]
    simp [Hypermatrix.powVec_apply]
  have hx : IsPosDualVec x := by
    rw [isPosDualVec_mkDualVec]
    intro _
    exact Real.rpow_pos_of_pos (by norm_num) _
  have heig : IsDualEigenvector A lam x := by
    refine ⟨stdPartVec_ne_zero_of_isPosDualVec hx, ?_⟩
    rw [thm3_1 (by omega : 2 ≤ 3) A lam x]
    simp only [A, x, lam, stdPartTensor_mkDualTensor, dualPartTensor_mkDualTensor,
      stdPartVec_mkDualVec, dualPartVec_mkDualVec, fst_one, snd_one, show 3 - 1 = 2 by omega]
    refine ⟨heig_std, ?_⟩
    ext i
    simp [mulVec_zero, Hypermatrix.contract_zero, zero_smul]
  refine ⟨A, lam, x, ?_, ?_, ?_, by simp [lam], hx, heig, by simpa [x] using hnorm, ?_⟩
  · rw [stdPartTensor_mkDualTensor]; exact H3.isNonneg_adjTensor 3
  · rw [stdPartTensor_mkDualTensor]; exact hIrr
  · rw [stdPartTensor_mkDualTensor]; exact H3.isSymmetric_adjTensor 3
  · simp only [x, stdPartVec_mkDualVec]
    intro hunit
    have hs3_pos : 0 < s3 := Real.rpow_pos_of_pos (by norm_num) _
    have hpos_xx : 0 < xs ⬝ᵥ xs := by
      simp only [dotProduct, xs, Fin.sum_univ_three]
      linarith [mul_pos hs3_pos hs3_pos]
    have hsum_y : ∑ i : Fin 3, (((xs ⬝ᵥ xs)⁻¹ • xs) i) ^ 2 = (xs ⬝ᵥ xs)⁻¹ := by
      calc
        ∑ i : Fin 3, ((xs ⬝ᵥ xs)⁻¹ * xs i) ^ 2 =
            ∑ i : Fin 3, ((xs ⬝ᵥ xs)⁻¹) ^ 2 * xs i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((xs ⬝ᵥ xs)⁻¹) ^ 2 * (xs ⬝ᵥ xs) := by
          rw [← Finset.mul_sum]
          simp [dotProduct, sq]
        _ = (xs ⬝ᵥ xs)⁻¹ := by
          rw [sq, mul_assoc, inv_mul_cancel₀ hpos_xx.ne', mul_one]
    rw [hsum_y, inv_eq_one] at hunit
    have hs3_3 : s3 ^ 3 = 1 / 3 := by
      have h3 : (∑ i : Fin 3, xs i ^ 3) = 3 * s3 ^ 3 := by
        simp [xs]
      linarith
    have hxx3 : xs ⬝ᵥ xs = 3 * s3 ^ 2 := by
      simp only [dotProduct, xs, Fin.sum_univ_three]; ring
    rw [hxx3] at hunit
    have hs3_val : s3 ^ 2 = 1 / 3 := by linarith
    have hs3_eq1 : s3 = 1 := by
      have : s3 * (1 / 3) = 1 / 3 := by
        calc s3 * (1 / 3) = s3 * s3 ^ 2 := by rw [hs3_val]
          _ = s3 ^ 3 := by ring
          _ = 1 / 3 := hs3_3
      linarith
    rw [hs3_eq1, one_pow] at hs3_3
    norm_num at hs3_3

end UnitNormErratum

/-! ### 2. Theorem 3.2(4): Failure of `x_d = M^\# b` under `x_sᵀ x_d = 0` when `A_s` is asymmetric
-/

section DrazinUnsymmetricErratum

private def asymAs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![4, 0]]
private def asymAd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

private def matToTensor {V R : Type*} (M : Matrix V V R) : Hypermatrix 2 V R :=
  fun idx ↦ M (idx 0) (idx 1)

private lemma contract_matToTensor {V R : Type*} [Fintype V] [CommSemiring R]
    (M : Matrix V V R) (x : V → R) :
    Hypermatrix.contract (matToTensor M) x = M *ᵥ x := by
  ext i
  rw [Hypermatrix.contract_apply_succ, mulVec, dotProduct]
  simp only [matToTensor, Fin.cons_zero]
  refine Finset.sum_bij (fun t _ ↦ t 0)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ _ t₂ _ h ↦ by ext k; fin_cases k; exact h)
    (fun j _ ↦ ⟨fun _ ↦ j, Finset.mem_univ _, rfl⟩)
    (fun t _ ↦ by simp)

private lemma dualLinearization_matToTensor (As_mat : Matrix (Fin 2) (Fin 2) ℝ) (lam_s : ℝ)
    (xs : Fin 2 → ℝ) :
    dualLinearization (by omega : 2 ≤ 2) (matToTensor As_mat) lam_s xs =
      lam_s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - As_mat := by
  ext i j
  rw [dualLinearization_apply]
  have hsum : (∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 2),
      modeSliceMatrix (by omega) (matToTensor As_mat) xs k i j) = As_mat i j := by
    have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 2) = {⟨1, by omega⟩} := by decide
    rw [herase, Finset.sum_singleton, modeSliceMatrix_apply]
    rw [Finset.sum_eq_single ![i, j]]
    · rw [show (Finset.univ.erase (⟨0, by omega⟩ : Fin 2)).erase ⟨1, by omega⟩ = ∅ by decide]
      simp [matToTensor]
    · intro idx _ hne
      split_ifs with h
      · exact (hne (by funext k; fin_cases k <;> [exact h.1; exact h.2])).elim
      · rfl
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Counterexample refuting the unqualified claim in Theorem 3.2(4) (`0928.tex:193`): for the
asymmetric irreducible nonnegative matrix `A_s = ![![0, 1], ![4, 0]]` with
`A_d = ![![1, 0], ![0, 0]]`, `λ = 2 + (1/2)ε`, `x_s = ![1, 2]`, and `x_d = ![1/5, -1/10]`, all
hypotheses hold (`x_sᵀ x_d = 0`), yet `x_d ≠ M^\# (A_d - λ_d I) x_s` (while
`M^\# (A_d - λ_d I) x_s = ![1/8, -1/4]`). -/
theorem thm3_2_drazin_unsymmetric_erratum :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ[ε]) (lam : ℝ[ε]) (x : Fin 2 → ℝ[ε]),
      (stdPartTensor A).IsNonneg ∧ (stdPartTensor A).IsWeaklyIrreducible ∧
      IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      stdPartVec x ⬝ᵥ dualPartVec x = 0 ∧
      let M := dualLinearization (by omega : 2 ≤ 2) (stdPartTensor A) lam.fst (stdPartVec x)
      let b := Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
        lam.snd • Hypermatrix.powVec 1 (stdPartVec x)
      dualPartVec x ≠ drazinInverse M *ᵥ b := by
  let As : Hypermatrix 2 (Fin 2) ℝ := matToTensor asymAs
  let Ad : Hypermatrix 2 (Fin 2) ℝ := matToTensor asymAd
  let A : Hypermatrix 2 (Fin 2) ℝ[ε] := mkDualTensor As Ad
  let xs : Fin 2 → ℝ := ![1, 2]
  let xd : Fin 2 → ℝ := ![1 / 5, -1 / 10]
  let x : Fin 2 → ℝ[ε] := mkDualVec xs xd
  let lam : ℝ[ε] := inl 2 + inr (1 / 2)
  have hNonneg : (stdPartTensor A).IsNonneg := by
    rw [stdPartTensor_mkDualTensor]
    have hnn : ∀ a b : Fin 2, 0 ≤ asymAs a b := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [asymAs]
    intro idx
    exact hnn (idx 0) (idx 1)
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [stdPartTensor_mkDualTensor,
      ← Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible (by omega : 2 ≤ 2)
        (by simpa [A, stdPartTensor_mkDualTensor] using hNonneg)]
    have h01 : As.digraph.Adj 0 1 := by
      refine ⟨![0, 1], ?_, ⟨by omega, rfl⟩, ⟨1, by simp, rfl⟩⟩
      norm_num [As, matToTensor, asymAs]
    have h10 : As.digraph.Adj 1 0 := by
      refine ⟨![1, 0], ?_, ⟨by omega, rfl⟩, ⟨1, by simp, rfl⟩⟩
      norm_num [As, matToTensor, asymAs]
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
  have hlam : IsPosDualNumber lam := by simp [lam]
  have hx : IsPosDualVec x := by
    rw [isPosDualVec_mkDualVec]
    intro i; fin_cases i <;> norm_num [xs]
  have heig_std : Hypermatrix.contract As xs = (2 : ℝ) • Hypermatrix.powVec 1 xs := by
    rw [show As = matToTensor asymAs from rfl, contract_matToTensor]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, asymAs, xs]; norm_num
  have hMeq : dualLinearization (by omega : 2 ≤ 2) As 2 xs =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - asymAs :=
    dualLinearization_matToTensor asymAs 2 xs
  have hMxd : dualLinearization (by omega : 2 ≤ 2) As 2 xs *ᵥ xd =
      Hypermatrix.contract Ad xs - (1 / 2 : ℝ) • Hypermatrix.powVec 1 xs := by
    rw [hMeq, show Ad = matToTensor asymAd from rfl, contract_matToTensor]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, asymAs, asymAd, xs, xd] <;>
      norm_num
  have heig : IsDualEigenvector A lam x := by
    refine ⟨stdPartVec_ne_zero_of_isPosDualVec hx, ?_⟩
    rw [thm3_1 (by omega : 2 ≤ 2) A lam x]
    simp only [A, x, lam, stdPartTensor_mkDualTensor, dualPartTensor_mkDualTensor,
      stdPartVec_mkDualVec, dualPartVec_mkDualVec, fst_add, fst_inl, fst_inr, add_zero,
      snd_add, snd_inl, snd_inr, zero_add, show 2 - 1 = 1 by omega]
    exact ⟨heig_std, hMxd⟩
  have horth : stdPartVec x ⬝ᵥ dualPartVec x = 0 := by
    simp only [x, stdPartVec_mkDualVec, dualPartVec_mkDualVec, dotProduct, Fin.sum_univ_two, xs, xd]
    norm_num
  refine ⟨A, lam, x, hNonneg, hIrr, hlam, hx, heig, horth, ?_⟩
  dsimp only
  simp only [A, x, lam, stdPartTensor_mkDualTensor, dualPartTensor_mkDualTensor,
    stdPartVec_mkDualVec, dualPartVec_mkDualVec, fst_add, fst_inl, fst_inr, add_zero,
    snd_add, snd_inl, snd_inr, zero_add]
  rw [hMeq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - asymAs
  let X : Matrix (Fin 2) (Fin 2) ℝ := (1 / 16 : ℝ) • M
  have hMsq : M * M = (4 : ℝ) • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, asymAs] <;>
      norm_num
  have hIsGrp : IsDrazinInverseOf M X 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, ?_⟩
    · calc
        M * X * M = (1 / 16 : ℝ) • (M * (M * M)) := by
          simp [X, Matrix.mul_assoc]
        _ = (1 / 16 : ℝ) • ((4 : ℝ) • ((4 : ℝ) • M)) := by
          rw [hMsq, Matrix.mul_smul, hMsq]
        _ = M := by
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring
    · calc
        X * M * X = (1 / 256 : ℝ) • (M * (M * M)) := by
          simp only [X, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          norm_num
        _ = (1 / 256 : ℝ) • ((4 : ℝ) • ((4 : ℝ) • M)) := by
          rw [hMsq, Matrix.mul_smul, hMsq]
        _ = X := by
          ext a b
          simp only [X, Matrix.smul_apply, smul_eq_mul]
          ring
    · simp [X]
  have hDr : drazinInverse M = X := hIsGrp.eq_drazinInverse.symm
  rw [hDr]
  intro hEq
  have h0 := congrFun hEq 0
  have hb0 : ((X *ᵥ (Hypermatrix.contract Ad xs - (1 / 2 : ℝ) • Hypermatrix.powVec 1 xs)) 0) =
      1 / 8 := by
    rw [show Ad = matToTensor asymAd from rfl, contract_matToTensor]
    simp [X, M, mulVec, dotProduct, Fin.sum_univ_two, asymAs, asymAd, xs]
    norm_num
  rw [hb0] at h0
  norm_num [xd] at h0

end DrazinUnsymmetricErratum

/-! ### 3. Off-diagonal sign omission in `M(H, x_s)` (`0928.tex:258`) -/

section HypergraphMatrixSignErratum

/-- Refutation of the unsigned off-diagonal formula in `0928.tex:258`: on `K₂` (`m = 2`,
`V = Fin 2`) with `λ_s = 1` and `x_s = ![1, 1]`, the literal unsigned expression
`hypergraphDualMatrixLiteral` is neither a Z-matrix nor a singular M-matrix, and fails `M x_s = 0`
(whereas the repaired `hypergraphDualMatrix` satisfies all three). -/
theorem hypergraphDualMatrixLiteral_sign_erratum :
    let H : Hypergraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toHypergraph
    let xs : Fin 2 → ℝ := ![1, 1]
    let Mlit := hypergraphDualMatrixLiteral 2 H 1 xs
    let Mrep := hypergraphDualMatrix 2 H 1 xs
    H.IsUniform 2 ∧ H.IsConnected ∧ (H.adjTensor 2).IsEigenvector 1 xs ∧
      ¬ Mlit.IsZMatrix ∧ ¬ Mlit.IsSingularMMatrix ∧ Mlit *ᵥ xs ≠ 0 ∧
      Mrep.IsBlockIrreducible ∧ Mrep.IsSingularMMatrix ∧ Mrep *ᵥ xs = 0 := by
  let H : Hypergraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toHypergraph
  let xs : Fin 2 → ℝ := ![1, 1]
  have hU : H.IsUniform 2 := SimpleGraph.toHypergraph_isUniform (⊤ : SimpleGraph (Fin 2))
  have hConn : H.IsConnected := by
    refine (isConnected_toHypergraph_iff (⊤ : SimpleGraph (Fin 2))).mpr ?_
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
  have heig : (H.adjTensor 2).IsEigenvector 1 xs := by
    refine ⟨fun h0 ↦ by have := congrFun h0 0; norm_num [xs] at this, ?_⟩
    rw [contract_adjTensor_toHypergraph]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, xs]
  have hMrep : hypergraphDualMatrix 2 H 1 xs = Matrix.of ![![1, -1], ![-1, 1]] := by
    rw [hypergraphDualMatrix_toHypergraph]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMlit : hypergraphDualMatrixLiteral 2 H 1 xs = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j
    rw [hypergraphDualMatrixLiteral_apply]
    have hfilter : H.edgeFinset.filter (fun e ↦ (0 : Fin 2) ∈ e ∧ (1 : Fin 2) ∈ e) = {{0, 1}} := by
      ext e
      simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, H,
        SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b, hab, heq⟩, h0, h1⟩
        have hset : (e : Set (Fin 2)) = {(0 : Fin 2), 1} := by
          ext w
          fin_cases w <;> simp [Finset.mem_coe.mpr h0, Finset.mem_coe.mpr h1]
        exact Finset.coe_injective (by simpa using hset)
      · rintro rfl
        exact ⟨⟨0, 1, by decide, by simp⟩, by simp, by simp⟩
    have hfilter' : H.edgeFinset.filter (fun e ↦ (1 : Fin 2) ∈ e ∧ (0 : Fin 2) ∈ e) = {{0, 1}} := by
      rw [Finset.filter_congr fun _ _ ↦ and_comm]
      exact hfilter
    fin_cases i <;> fin_cases j
    · simp
    · simp [hfilter]
    · simp [hfilter', show ({0, 1} : Finset (Fin 2)) \ {1, 0} = ∅ by decide]
    · simp
  have hnotZ : ¬ (hypergraphDualMatrixLiteral 2 H 1 xs).IsZMatrix := by
    rw [hMlit, Matrix.isZMatrix_iff]
    intro hZ
    have h01 := hZ (i := 0) (j := 1) (by decide)
    simp at h01
    norm_num at h01
  have hnotSing : ¬ (hypergraphDualMatrixLiteral 2 H 1 xs).IsSingularMMatrix := fun hS ↦
    hnotZ hS.isZMatrix
  have hne0 : hypergraphDualMatrixLiteral 2 H 1 xs *ᵥ xs ≠ 0 := by
    rw [hMlit]
    intro h0
    have := congrFun h0 0
    simp [mulVec, dotProduct, Fin.sum_univ_two, xs] at this
  have hrepSing := isSingularMMatrix_dualLinearization (by omega : 2 ≤ 2) (H.isNonneg_adjTensor 2)
    ((H.isWeaklyIrreducible_adjTensor_iff (by omega)
      (SimpleGraph.toHypergraph_vertexSet _) hU).mpr hConn)
    (fun i ↦ by fin_cases i <;> norm_num [xs]) heig
  rw [← hypergraphDualMatrix_eq_dualLinearization (by omega : 2 ≤ 2) hU] at hrepSing
  have hrep0 : hypergraphDualMatrix 2 H 1 xs *ᵥ xs = 0 := by
    rw [hMrep]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, xs]
  exact ⟨hU, hConn, heig, hnotZ, hnotSing, hne0, hrepSing.1, hrepSing.2, hrep0⟩

/-- Order-`3` confirmation of the off-diagonal sign omission in `0928.tex:258`: on the single
`3`-edge hypergraph on `Fin 3` (`λ_s = 1`, `x_s = ![1, 1, 1]`), `hypergraphDualMatrixLiteral` also
fails `IsZMatrix`, `IsSingularMMatrix`, and `M_lit *ᵥ x_s = 0`. -/
theorem hypergraphDualMatrixLiteral_sign_erratum_m3 :
    let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ
        edgeSet := {({0, 1, 2} : Set (Fin 3))}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    let xs : Fin 3 → ℝ := ![1, 1, 1]
    let Mlit := hypergraphDualMatrixLiteral 3 H 1 xs
    H.IsUniform 3 ∧ H.IsConnected ∧ (H.adjTensor 3).IsEigenvector 1 xs ∧
      ¬ Mlit.IsZMatrix ∧ ¬ Mlit.IsSingularMMatrix ∧ Mlit *ᵥ xs ≠ 0 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {({0, 1, 2} : Set (Fin 3))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let xs : Fin 3 → ℝ := ![1, 1, 1]
  have hU : H.IsUniform 3 := by
    rintro _ rfl
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hConn : H.IsConnected := by
    rw [Hypergraph.isConnected_def]
    exact ⟨Set.univ_nonempty, fun u _ v _ ↦
      Hypergraph.VertReachable.of_mem_edgeSet (u := u) (v := v) (e := {0, 1, 2}) rfl
        (by fin_cases u <;> simp) (by fin_cases v <;> simp)⟩
  have heig : (H.adjTensor 3).IsEigenvector 1 xs := by
    have hxs1 : xs = (1 : Fin 3 → ℝ) := by
      ext i
      fin_cases i <;> rfl
    have hreg : H.IsRegularOfDegree 1 := by
      rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ rfl]
      intro v
      rw [Hypergraph.degree_def]
      have hinc : H.incEdges v = {({0, 1, 2} : Set (Fin 3))} := by
        ext e
        simp only [Hypergraph.mem_incEdges_iff, H, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by fin_cases v <;> simp⟩⟩
      rw [hinc, Set.ncard_singleton]
    refine ⟨fun h0 ↦ by have := congrFun h0 0; norm_num [xs] at this, ?_⟩
    ext i
    rw [hxs1, H.contract_adjTensor_one (by omega : 1 ≤ 3) hU i,
      (H.isRegularOfDegree_iff_of_vertexSet_eq_univ rfl 1).mp hreg i]
    simp [Hypermatrix.powVec_apply]
  have hfilter01 :
      H.edgeFinset.filter (fun e ↦ (0 : Fin 3) ∈ e ∧ (1 : Fin 3) ∈ e) = {{0, 1, 2}} := by
    ext e
    simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, H, Set.mem_singleton_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨he, -⟩; exact Finset.coe_injective (by simpa using he)
    · rintro rfl; exact ⟨by simp, by simp, by simp⟩
  have h01 : hypergraphDualMatrixLiteral 3 H 1 xs 0 1 = 1 := by
    have hdiff : ({0, 1, 2} : Finset (Fin 3)) \ {0, 1} = {2} := by decide
    rw [hypergraphDualMatrixLiteral_apply, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      hfilter01, Finset.sum_singleton, hdiff, Finset.prod_singleton]
    simp [xs]
  have hnotZ : ¬ (hypergraphDualMatrixLiteral 3 H 1 xs).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro hZ
    have := hZ (i := 0) (j := 1) (by decide)
    linarith
  have hnotSing : ¬ (hypergraphDualMatrixLiteral 3 H 1 xs).IsSingularMMatrix := fun hS ↦
    hnotZ hS.isZMatrix
  have hne0 : hypergraphDualMatrixLiteral 3 H 1 xs *ᵥ xs ≠ 0 := by
    intro h0
    have hrow := congrFun h0 0
    simp only [Pi.zero_apply] at hrow
    have hpos : ∀ j : Fin 3, 0 ≤ hypergraphDualMatrixLiteral 3 H 1 xs 0 j := fun j ↦ by
      rw [hypergraphDualMatrixLiteral_apply]
      split_ifs with h
      · norm_num [xs]
      · refine Finset.sum_nonneg fun e _ ↦ Finset.prod_nonneg fun w _ ↦ ?_
        fin_cases w <;> norm_num [xs]
    have hmul : (hypergraphDualMatrixLiteral 3 H 1 xs *ᵥ xs) 0 =
        ∑ j : Fin 3, hypergraphDualMatrixLiteral 3 H 1 xs 0 j := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      fin_cases j <;> simp [xs]
    rw [hmul] at hrow
    have hge : 1 ≤ ∑ j : Fin 3, hypergraphDualMatrixLiteral 3 H 1 xs 0 j := by
      have hs := Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ (1 : Fin 3))
      linarith
    linarith
  exact ⟨hU, hConn, heig, hnotZ, hnotSing, hne0⟩

end HypergraphMatrixSignErratum

/-! ### 4. Section 5 ranking generalization (`0928.tex:380`) -/

section RankingRemarkErratum

/-- Edge list of the `3`-regular connected graph on `Fin 12` in
`hypergraph_perturbed_ranking_erratum`. -/
@[expose] def errataEdgeList : List (Fin 12 × Fin 12) :=
  [(0, 4), (0, 9), (0, 10), (1, 7), (1, 10), (1, 11), (2, 3), (2, 5), (2, 8),
   (3, 6), (3, 11), (4, 9), (4, 11), (5, 6), (5, 8), (6, 8), (7, 9), (7, 10)]

/-- Boolean adjacency predicate for `errataGraph`. -/
@[expose] def errataAdjBool (u v : Fin 12) : Bool :=
  decide ((u, v) ∈ errataEdgeList) || decide ((v, u) ∈ errataEdgeList)

/-- A connected `3`-regular cubic graph on `Fin 12` refuting the overgeneralized ranking
conclusion in `0928.tex:380`. -/
@[expose] def errataGraph : SimpleGraph (Fin 12) where
  Adj u v := errataAdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa [errataAdjBool, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

instance instDecidableRelErrataGraphAdj : DecidableRel errataGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (errataAdjBool u v = true))

/-- Boolean adjacency predicate for `errataPerturbEdge`. -/
@[expose] def errataPerturbBool (u v : Fin 12) : Bool :=
  (u == 2 && v == 3) || (u == 3 && v == 2)

private def errataPerturbEdge : SimpleGraph (Fin 12) where
  Adj u v := errataPerturbBool u v = true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

private instance instDecidableRelErrataPerturbAdj : DecidableRel errataPerturbEdge.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (errataPerturbBool u v = true))

private lemma errataGraph_isRegular : errataGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

private lemma errataGraph_connected : errataGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  have h10 : errataGraph.Reachable 0 10 := SimpleGraph.Adj.reachable (by decide)
  have h1 : errataGraph.Reachable 0 1 := h10.trans (SimpleGraph.Adj.reachable (by decide))
  have h11 : errataGraph.Reachable 0 11 := h1.trans (SimpleGraph.Adj.reachable (by decide))
  have h3 : errataGraph.Reachable 0 3 := h11.trans (SimpleGraph.Adj.reachable (by decide))
  have h2 : errataGraph.Reachable 0 2 := h3.trans (SimpleGraph.Adj.reachable (by decide))
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h1
  · exact h2
  · exact h3
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact h2.trans (SimpleGraph.Adj.reachable (by decide))
  · exact h3.trans (SimpleGraph.Adj.reachable (by decide))
  · exact h1.trans (SimpleGraph.Adj.reachable (by decide))
  · exact h2.trans (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact h10
  · exact h11

private def errataXdInt : Fin 12 → ℤ :=
  ![-32, -26, 46, 34, -26, 37, 34, -32, 37, -32, -32, -8]

private noncomputable def errataXdRat : Fin 12 → ℝ :=
  fun i ↦ (errataXdInt i : ℝ) / 36

private lemma errata_lin_eq :
    ((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) - errataGraph.adjMatrix ℝ) *ᵥ errataXdRat =
      fun w ↦ (if w = 2 ∨ w = 3 then (1 : ℝ) else 0) - 1 / 6 := by
  have hq : ∀ w : Fin 12,
      3 * errataXdInt w - (∑ v : Fin 12, if errataAdjBool w v then errataXdInt v else 0) =
        if w == 2 || w == 3 then (30 : ℤ) else -6 := by
    decide
  ext w
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_mulVec_apply]
  have hsum_adj : ∑ v ∈ errataGraph.neighborFinset w, errataXdRat v =
      (∑ v : Fin 12, if errataAdjBool w v then (errataXdInt v : ℝ) else 0) / 36 := by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    have hcongr : (∑ v : Fin 12, if errataGraph.Adj w v then errataXdRat v else 0) =
        ∑ v : Fin 12, if errataAdjBool w v then (errataXdInt v : ℝ) / 36 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : errataAdjBool w v = true
      · have ha : errataGraph.Adj w v := h
        simp [ha, h, errataXdRat]
      · have ha : ¬ errataGraph.Adj w v := h
        simp [ha, h]
    rw [hcongr, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_adj]
  have hcast := congrArg (fun z : ℤ ↦ (z : ℝ) / 36) (hq w)
  push_cast at hcast
  simp only [errataXdRat]
  have hw_iff : (w == 2 || w == 3) = true ↔ (w = 2 ∨ w = 3) := by
    simp [Bool.or_eq_true, beq_iff_eq]
  rw [show ((3 : ℝ) * ((errataXdInt w : ℝ) / 36) -
      (∑ v : Fin 12, if errataAdjBool w v = true then (errataXdInt v : ℝ) else 0) / 36) =
      (3 * (errataXdInt w : ℝ) -
        ∑ v : Fin 12, if errataAdjBool w v = true then (errataXdInt v : ℝ) else 0) / 36 by ring]
  rw [hcast]
  by_cases hw : w = 2 ∨ w = 3
  · have hb : (w == 2 || w == 3) = true := hw_iff.mpr hw
    simp [hw, hb]
    norm_num
  · have hb : (w == 2 || w == 3) = false := Bool.eq_false_iff.mpr fun h ↦ hw (hw_iff.mp h)
    simp [hw, hb]
    norm_num

/-- Counterexample refuting `0928.tex:380`: for the connected `3`-regular graph `errataGraph`
(`2`-uniform connected hypergraph `H`), perturbing edge `{2, 3}` gives `(x_s)_3 = (x_s)_5` with
`3 ∈ {2, 3}` and `5 ∉ {2, 3}`, yet `(x_d)_3 < (x_d)_5` (`17/18 < 37/36` times `12^(-1/2)`). -/
theorem hypergraph_perturbed_ranking_erratum :
    ∃ (H : Hypergraph (Fin 12)) (hV : V(H) = Set.univ) (hU : H.IsUniform 2)
      (hConn : H.IsConnected) (A : Hypermatrix 2 (Fin 12) ℝ[ε])
      (hStd : stdPartTensor A = H.adjTensor 2) (e₁ : Set (Fin 12)),
      e₁ = ({2, 3} : Set (Fin 12)) ∧ e₁ ∈ E(H) ∧ (3 : Fin 12) ∈ e₁ ∧ (5 : Fin 12) ∉ e₁ ∧
      (∀ i j : Fin 12,
        stdPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) i =
          stdPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) j) ∧
      (∀ idx : Fin 2 → Fin 12,
        dualPartTensor A idx = if Set.range idx = e₁ then 1 else 0) ∧
      dualPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) 3 <
        dualPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) 5 := by
  let H : Hypergraph (Fin 12) := errataGraph.toHypergraph
  have hV : V(H) = Set.univ := SimpleGraph.toHypergraph_vertexSet errataGraph
  have hU : H.IsUniform 2 := SimpleGraph.toHypergraph_isUniform errataGraph
  have hConn : H.IsConnected := (isConnected_toHypergraph_iff errataGraph).mpr errataGraph_connected
  let Ad : Hypermatrix 2 (Fin 12) ℝ := errataPerturbEdge.toHypergraph.adjTensor 2
  let A : Hypermatrix 2 (Fin 12) ℝ[ε] := mkDualTensor (H.adjTensor 2) Ad
  have hStd : stdPartTensor A = H.adjTensor 2 := stdPartTensor_mkDualTensor _ _
  have he₁ : ({2, 3} : Set (Fin 12)) ∈ E(H) :=
    SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)
  have hAd_spec : ∀ idx : Fin 2 → Fin 12,
      dualPartTensor A idx = if Set.range idx = ({2, 3} : Set (Fin 12)) then 1 else 0 := by
    intro idx
    rw [dualPartTensor_mkDualTensor]
    change errataPerturbEdge.toHypergraph.adjTensor 2 idx = _
    rw [Hypergraph.adjTensor_apply, SimpleGraph.toHypergraph_edgeSet]
    simp only [Set.mem_ofPred_eq]
    have hiff : (∃ u v : Fin 12, errataPerturbEdge.Adj u v ∧ Set.range idx = {u, v}) ↔
        Set.range idx = ({2, 3} : Set (Fin 12)) := by
      constructor
      · rintro ⟨u, v, huv, heq⟩
        have hp : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
          simpa [errataPerturbEdge, errataPerturbBool] using huv
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq
        · simpa [Set.pair_comm] using heq
      · intro heq
        exact ⟨2, 3, by decide, heq⟩
    by_cases h₁ : ∃ u v : Fin 12, errataPerturbEdge.Adj u v ∧ Set.range idx = {u, v}
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h₁))]
      norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h₁ (hiff.mpr h)))]
  let s12 : ℝ := (12 : ℝ) ^ (-(1 / 2 : ℝ))
  let xs : Fin 12 → ℝ := Hypermatrix.uniformVec 2 (Fin 12)
  let xd : Fin 12 → ℝ := s12 • errataXdRat
  have hs12_pos : 0 < s12 := Real.rpow_pos_of_pos (by norm_num) _
  have hxs_eq : xs = s12 • (1 : Fin 12 → ℝ) := by
    ext i; simp [xs, Hypermatrix.uniformVec_apply, s12]; norm_num
  have hxs_pos : ∀ i : Fin 12, 0 < xs i :=
    Hypermatrix.mem_posOrthant.mp Hypermatrix.uniformVec_mem_posOrthant
  have hxs_ne : xs ≠ 0 := fun h0 ↦ by have hp := hxs_pos 0; simp [h0] at hp
  have heig_s : (H.adjTensor 2).IsEigenvector 3 xs := by
    refine ⟨hxs_ne, ?_⟩
    rw [hxs_eq]
    change Hypermatrix.contract (errataGraph.toHypergraph.adjTensor 2) (s12 • (1 : Fin 12 → ℝ)) =
      (3 : ℝ) • Hypermatrix.powVec 1 (s12 • (1 : Fin 12 → ℝ))
    rw [contract_adjTensor_toHypergraph, mulVec_smul]
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
    change s12 * (errataGraph.adjMatrix ℝ *ᵥ Function.const _ (1 : ℝ)) i =
      ((3 : ℝ) • Hypermatrix.powVec 1 (s12 • (1 : Fin 12 → ℝ))) i
    rw [SimpleGraph.adjMatrix_mulVec_const_apply_of_regular errataGraph_isRegular, mul_one,
      Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
    norm_num
    ring
  have hnorm : ∑ i : Fin 12, xs i ^ 2 = 1 :=
    (Hypermatrix.mem_unitSphereNonneg.mp (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).2
  have hlin : hypergraphDualMatrix 2 H 3 xs *ᵥ xd =
      Hypermatrix.contract (dualPartTensor A) xs -
        (1 / 6 : ℝ) • Hypermatrix.powVec (2 - 1) xs := by
    rw [dualPartTensor_mkDualTensor, hypergraphDualMatrix_toHypergraph, mulVec_smul]
    change s12 • (((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) - errataGraph.adjMatrix ℝ) *ᵥ
        errataXdRat) =
      Hypermatrix.contract (errataPerturbEdge.toHypergraph.adjTensor 2) xs -
        (1 / 6 : ℝ) • Hypermatrix.powVec 1 xs
    rw [errata_lin_eq, contract_adjTensor_toHypergraph, hxs_eq, mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Hypermatrix.powVec_apply, pow_one,
      Pi.one_apply, mul_one, SimpleGraph.adjMatrix_mulVec_apply]
    have hpert : (∑ j ∈ errataPerturbEdge.neighborFinset i, (1 : ℝ)) =
        if i = 2 ∨ i = 3 then 1 else 0 := by
      have hc : (errataPerturbEdge.neighborFinset i).card = if i = 2 ∨ i = 3 then 1 else 0 := by
        rw [SimpleGraph.neighborFinset_eq_filter]
        revert i
        decide
      simp [hc]
    rw [hpert]
    ring
  have horth : xs ⬝ᵥ xd = 0 := by
    rw [hxs_eq]
    simp only [xd, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    have hq : ∑ i : Fin 12, errataXdInt i = 0 := by decide
    have hcast : ∑ i : Fin 12, (errataXdInt i : ℝ) = 0 := by exact_mod_cast hq
    have hsum_rat : ∑ i : Fin 12, errataXdRat i = 0 := by
      simp only [errataXdRat, ← Finset.sum_div, hcast, zero_div]
    have : ∑ i : Fin 12, s12 * (s12 * errataXdRat i) =
        s12 * s12 * ∑ i : Fin 12, errataXdRat i := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [this, hsum_rat, mul_zero]
  have hsolve := centralityVector_eq_of_solve (by omega : 2 ≤ 2) hV hU hConn hStd
    (by norm_num : (0 : ℝ) < 3) hxs_pos heig_s hnorm hlin horth
  have hxs_c : stdPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) = xs := by
    rw [hsolve.2, stdPartVec_mkDualVec]
  have hxd_c : dualPartVec (centralityVector (by omega : 2 ≤ 2) hV hU hConn hStd) = xd := by
    rw [hsolve.2, dualPartVec_mkDualVec]
  refine ⟨H, hV, hU, hConn, A, hStd, {2, 3}, rfl, he₁, by simp, by simp, ?_, hAd_spec, ?_⟩
  · intro i j
    rw [hxs_c, hxs_eq]
    rfl
  · rw [hxd_c]
    simp only [xd, Pi.smul_apply, smul_eq_mul, errataXdRat, errataXdInt]
    exact mul_lt_mul_of_pos_left (by norm_num) hs12_pos

end RankingRemarkErratum

end Papers.arxiv_2509_26202
