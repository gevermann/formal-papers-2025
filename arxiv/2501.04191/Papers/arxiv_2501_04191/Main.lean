module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Ji Hong, George D. Nasr, "IDP for
   2-Partition Maximal Symmetric Polytopes", arXiv:2501.04191, https://arxiv.org/abs/2501.04191.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04191.DecompRegion
public import PaperLib.Combinatorics.LatticePolytope.PlanarIDP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Problem 1, Theorem 4.3, Corollary 4.4, and Theorem 1.1

Formalization of Problem 1 (`problem:main`), Theorem 4.3 (`thm:snp`), Corollary 4.4,
and Theorem 1.1 (`thm:main`) from Su Ji Hong and George D. Nasr, *IDP for 2-Partition Maximal
Symmetric Polytopes* (`arXiv:2501.04191`):

## Main declarations

- Problem 1 (`problem:main`): `problem_main_negative_answer`.
- Erratum 4 counterexample (`thm:snp`, invalid WLOG): `thm_snp_wlog_counterexample`.
- Theorem 4.3 (`thm:snp`): `thm_snp`.
- Corollary 4.4 (`main.tex:694-697`): `cor_two_partition_same_size_IDP`.
- Theorem 1.1 (`thm:main`): `thm_main_of_nonneg`, `thm_main`,
  `hasIntegerDecomposition_exampleOnePolytope`.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.04191`).

- `problem:main` (`main.tex:184-186`): `problem_main_negative_answer`.
- `thm:snp` (`main.tex:648-692`): `thm_snp_wlog_counterexample`, `thm_snp`.
- Corollary 4.4 (`main.tex:694-697`): `cor_two_partition_same_size_IDP`.
- `thm:main` (`main.tex:196-198`): `thm_main_of_nonneg`, `thm_main`.

## Formalization Notes

The proof of Theorem 4.3 (`main.tex:654`) assumes without loss of generality that `λ₃ - μ₃ = 1`
after citing Lemma 4.1 (`lem:same_size_differ_1`). This WLOG fails for `λ = (6, 2, 2)` and
`μ = (5, 5, 0)` (witnessed by `thm_snp_wlog_counterexample`), where `λ₀ - μ₀ = 1` and
`|λ₂ - μ₂| = 2`. Moreover, `main.tex:670, 686` invokes strict interior `c > 0` and strict
inequality `x < α₁`. Here `thm_snp` handles both branches `λ₀ - μ₀ = 1` and `λ₂ - μ₂ = 1` using
repaired Lemma 4.2 (`c ≥ 0`), and `thm_main` establishes Theorem 1.1 unconditionally for all
2-partition maximal symmetric lattice polytopes contained in a hyperplane of `ℝ³`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2501_04191

public section

open scoped Pointwise

/-! ### Private helpers -/

private theorem coeff_diagramSchurPoly_nonneg {n : ℕ} (D : YoungDiagram) (u : Fin n →₀ ℕ) :
    0 ≤ (TauCeti.diagramSchurPoly n ℤ D).coeff u := by
  rw [TauCeti.coeff_diagramSchurPoly]
  exact Int.natCast_nonneg _

private theorem range_fin2_eq {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext v
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem toYoungDiagram_fin2 {n : ℕ} (a b : Fin n → ℤ) :
    (fun j : Fin 2 ↦ toYoungDiagram (![a, b] j)) = ![toYoungDiagram a, toYoungDiagram b] := by
  ext j : 1; fin_cases j <;> rfl

/-! ### Part 1: Section 1 Problem 1 -/

section Problem1

/-- **Negative answer to Problem 1** (`problem:main`, `main.tex:184-186`): there exists a
nonnegative 2-partition maximal symmetric lattice polytope in `ℝ³` that fails the integer
decomposition property, witnessed by `LatticePolytope.evenSumTetrahedron`. -/
theorem problem_main_negative_answer :
    ∃ P : Set (Fin 3 → ℝ),
      IsTwoPartitionMaximal P ∧ (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧
        ¬ LatticePolytope.HasIntegerDecomposition P :=
  ⟨LatticePolytope.evenSumTetrahedron, isTwoPartitionMaximal_evenSumTetrahedron,
    fun _ hx i ↦ LatticePolytope.nonneg_of_mem_evenSumTetrahedron hx i,
    LatticePolytope.not_hasIntegerDecomposition_evenSumTetrahedron⟩

end Problem1

/-! ### Part 2: Theorem 4.3 (`thm:snp`) and Erratum 4 Counterexample -/

section Theorem43

/-- **Erratum 4 counterexample** (`thm:snp`, `main.tex:654`): for `λ = (6, 2, 2)` and
`μ = (5, 5, 0)`, `P = symOrbitPolytope {λ, μ}` is 2-partition maximal with `MLP P = {λ, μ}`
and `μ₀ < λ₀`, yet `|λ₂ - μ₂| = 2 ≠ 1` while `λ₀ - μ₀ = 1`, refuting the WLOG `λ₃ - μ₃ = 1`.
-/
theorem thm_snp_wlog_counterexample :
    let lam : Fin 3 → ℤ := ![6, 2, 2]
    let μ : Fin 3 → ℤ := ![5, 5, 0]
    let P : Set (Fin 3 → ℝ) := symOrbitPolytope {lam, μ}
    IsTwoPartitionMaximal P ∧ MLP P = {lam, μ} ∧ ∑ i, lam i = ∑ i, μ i ∧ μ 0 < lam 0 ∧
      (lam 2 - μ 2).natAbs = 2 ∧ (lam 2 - μ 2).natAbs ≠ 1 ∧ lam 0 - μ 0 = 1 := by
  dsimp only
  let lam : Fin 3 → ℤ := ![6, 2, 2]
  let μ : Fin 3 → ℤ := ![5, 5, 0]
  have hMLP : MLP (symOrbitPolytope {lam, μ}) = {lam, μ} :=
    MLP_symOrbit_pair_helper (isPartitionVec_fin3 (by decide) le_rfl (by decide))
      (isPartitionVec_fin3 le_rfl (by decide) le_rfl) (by decide) rfl rfl rfl
      (by decide) (by decide)
  exact ⟨isTwoPartitionMaximal_iff.mpr ⟨isLatticePolytope_symOrbitPolytope _,
      isSymmetric_symOrbitPolytope _, lam, μ, by decide, hMLP⟩,
    hMLP, by decide, by decide, by decide, by decide, by decide⟩

private theorem dilatedTwoSchurSum_comm (D₁ D₂ : YoungDiagram) (n t : ℕ) :
    dilatedTwoSchurSum D₁ D₂ n t = dilatedTwoSchurSum D₂ D₁ n t := by
  rw [dilatedTwoSchurSum_def, dilatedTwoSchurSum_def]
  rw [← Finset.sum_range_reflect
    (fun i ↦ TauCeti.diagramSchurPoly n ℤ
      ((YoungDiagram.rowNSmul (t - i) D₁).rowAdd (YoungDiagram.rowNSmul i D₂))) (t + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hit]
  rw [YoungDiagram.rowAdd_comm]

private theorem coeff_dilatedTwoSchurSum_rename {D₁ D₂ : YoungDiagram} {n t : ℕ}
    (u : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n)) :
    (dilatedTwoSchurSum D₁ D₂ n t).coeff (Finsupp.mapDomain σ.symm u) =
      (dilatedTwoSchurSum D₁ D₂ n t).coeff u := by
  rw [dilatedTwoSchurSum_def, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hren := TauCeti.isSymmetric_diagramSchurPoly n ℤ
    ((YoungDiagram.rowNSmul (t - i) D₁).rowAdd (YoungDiagram.rowNSmul i D₂)) σ.symm
  conv_lhs => rw [← hren, MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective]

private theorem thm_snp_diff_case {lam μ w : Fin 3 → ℤ} {t : ℕ}
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0) (h2 : μ 2 < lam 2)
    (hdiff : lam 0 - μ 0 = 1 ∨ lam 2 - μ 2 = 1)
    (hw_sum : w 0 + w 1 + w 2 = (t : ℤ) * (lam 0 + lam 1 + lam 2))
    (hgt0 : (((t : ℤ) • μ) 0 : ℝ) < (w 0 : ℝ)) (hlt2 : (w 2 : ℝ) < (((t : ℤ) • lam) 2 : ℝ))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hcomb : LatticePolytope.intCast w =
      a • LatticePolytope.intCast ((t : ℤ) • lam) +
        b • LatticePolytope.intCast ((t : ℤ) • μ) +
        c • LatticePolytope.intCast ((t : ℤ) • iotaVec lam μ)) :
    ∃ i : ℕ, i ≤ t ∧ DominatesVec w ((t - i : ℤ) • lam + (i : ℤ) • μ) := by
  have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hcomb0 : (w 0 : ℝ) =
      a * ((t : ℝ) * (lam 0 : ℝ)) + b * ((t : ℝ) * (μ 0 : ℝ)) + c * ((t : ℝ) * (μ 0 : ℝ)) := by
    have h := congrFun hcomb 0
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LatticePolytope.intCast_apply,
      iotaVec_apply] using h
  have hcomb2 : (w 2 : ℝ) =
      a * ((t : ℝ) * (lam 2 : ℝ)) + b * ((t : ℝ) * (μ 2 : ℝ)) + c * ((t : ℝ) * (lam 2 : ℝ)) := by
    have h := congrFun hcomb 2
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LatticePolytope.intCast_apply,
      iotaVec_apply] using h
  have hμ0_lt : (μ 0 : ℝ) < (lam 0 : ℝ) := by exact_mod_cast h0
  have hμ2_lt : (μ 2 : ℝ) < (lam 2 : ℝ) := by exact_mod_cast h2
  have hw0_le : w 0 ≤ (t : ℤ) * lam 0 := by
    have hpos : 0 ≤ (t : ℝ) * (b + c) * ((lam 0 : ℝ) - (μ 0 : ℝ)) :=
      mul_nonneg (mul_nonneg htR (add_nonneg hb hc)) (sub_pos.mpr hμ0_lt).le
    have hdiff0 : (t : ℝ) * (lam 0 : ℝ) - (w 0 : ℝ) =
        (t : ℝ) * (b + c) * ((lam 0 : ℝ) - (μ 0 : ℝ)) := by
      calc (t : ℝ) * (lam 0 : ℝ) - (w 0 : ℝ)
          = (a + b + c) * ((t : ℝ) * (lam 0 : ℝ)) - (w 0 : ℝ) := by rw [habc, one_mul]
        _ = (t : ℝ) * (b + c) * ((lam 0 : ℝ) - (μ 0 : ℝ)) := by rw [hcomb0]; ring
    exact_mod_cast (show (w 0 : ℝ) ≤ (t : ℝ) * (lam 0 : ℝ) by linarith)
  have hw2_ge : (t : ℤ) * μ 2 ≤ w 2 := by
    have hpos : 0 ≤ (t : ℝ) * (a + c) * ((lam 2 : ℝ) - (μ 2 : ℝ)) :=
      mul_nonneg (mul_nonneg htR (add_nonneg ha hc)) (sub_pos.mpr hμ2_lt).le
    have hdiff2 : (w 2 : ℝ) - (t : ℝ) * (μ 2 : ℝ) =
        (t : ℝ) * (a + c) * ((lam 2 : ℝ) - (μ 2 : ℝ)) := by
      calc (w 2 : ℝ) - (t : ℝ) * (μ 2 : ℝ)
          = (w 2 : ℝ) - (a + b + c) * ((t : ℝ) * (μ 2 : ℝ)) := by rw [habc, one_mul]
        _ = (t : ℝ) * (a + c) * ((lam 2 : ℝ) - (μ 2 : ℝ)) := by rw [hcomb2]; ring
    exact_mod_cast (show (t : ℝ) * (μ 2 : ℝ) ≤ (w 2 : ℝ) by linarith)
  have hsum_α : ∀ i : ℕ, ((t - i : ℤ) • lam + (i : ℤ) • μ) 0 +
      ((t - i : ℤ) • lam + (i : ℤ) • μ) 1 +
      ((t - i : ℤ) • lam + (i : ℤ) • μ) 2 = w 0 + w 1 + w 2 := fun i ↦ by
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hw_sum - (i : ℤ) * hsum
  rcases hdiff with hdiff0 | hdiff2
  · let iZ : ℤ := (t : ℤ) * lam 0 - w 0
    have hiZ_nn : 0 ≤ iZ := by dsimp only [iZ]; omega
    have hiZ_le : iZ ≤ (t : ℤ) := by
      have hw0_gtR : (t : ℝ) * (μ 0 : ℝ) < (w 0 : ℝ) := by
        simpa [Pi.smul_apply, smul_eq_mul] using hgt0
      have hw0_gt : (t : ℤ) * μ 0 < w 0 := by exact_mod_cast hw0_gtR
      dsimp only [iZ]; nlinarith
    let i : ℕ := iZ.toNat
    have hi_coe : (i : ℤ) = iZ := Int.toNat_of_nonneg hiZ_nn
    refine ⟨i, by omega, dominatesVec_fin3_iff.mpr ⟨(hsum_α i).symm, ?_, ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hi_coe]; dsimp only [iZ]; linear_combination iZ * hdiff0
    · have h2_le : ((t - i : ℤ) * lam 2 + (i : ℤ) * μ 2 : ℝ) ≤ (w 2 : ℝ) := by
        have hiR : (i : ℝ) = (t : ℝ) * (lam 0 : ℝ) - (w 0 : ℝ) := by exact_mod_cast hi_coe
        have hdiff0R : (lam 0 : ℝ) - (μ 0 : ℝ) = 1 := by exact_mod_cast hdiff0
        have hi_eq : (i : ℝ) = (t : ℝ) * (b + c) := by
          linear_combination hiR - hcomb0 - (t : ℝ) * (lam 0 : ℝ) * habc +
            (t : ℝ) * (b + c) * hdiff0R
        have hpos : 0 ≤ (t : ℝ) * c * ((lam 2 : ℝ) - (μ 2 : ℝ)) :=
          mul_nonneg (mul_nonneg htR hc) (sub_pos.mpr hμ2_lt).le
        have hdiff_eq :
            ((t : ℝ) - (i : ℝ)) * (lam 2 : ℝ) + (i : ℝ) * (μ 2 : ℝ) +
              (t : ℝ) * c * ((lam 2 : ℝ) - (μ 2 : ℝ)) = (w 2 : ℝ) := by
          rw [hi_eq, hcomb2]
          linear_combination -((t : ℝ) * (lam 2 : ℝ) * habc)
        push_cast at hdiff_eq ⊢; linarith
      have h2_leZ : (t - i : ℤ) * lam 2 + (i : ℤ) * μ 2 ≤ w 2 := by exact_mod_cast h2_le
      have hsum_i := hsum_α i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_i ⊢
      omega
  · let iZ : ℤ := (t : ℤ) * lam 2 - w 2
    have hiZ_nn : 0 ≤ iZ := by
      have hw2_ltR : (w 2 : ℝ) < (t : ℝ) * (lam 2 : ℝ) := by
        simpa [Pi.smul_apply, smul_eq_mul] using hlt2
      have hw2_lt : w 2 < (t : ℤ) * lam 2 := by exact_mod_cast hw2_ltR
      dsimp only [iZ]; omega
    have hiZ_le : iZ ≤ (t : ℤ) := by dsimp only [iZ]; nlinarith
    let i : ℕ := iZ.toNat
    have hi_coe : (i : ℤ) = iZ := Int.toNat_of_nonneg hiZ_nn
    refine ⟨i, by omega, dominatesVec_fin3_iff.mpr ⟨(hsum_α i).symm, ?_, ?_⟩⟩
    · have h0_le : (w 0 : ℝ) ≤ ((t - i : ℤ) * lam 0 + (i : ℤ) * μ 0 : ℝ) := by
        have hiR : (i : ℝ) = (t : ℝ) * (lam 2 : ℝ) - (w 2 : ℝ) := by exact_mod_cast hi_coe
        have hdiff2R : (lam 2 : ℝ) - (μ 2 : ℝ) = 1 := by exact_mod_cast hdiff2
        have hi_eq : (i : ℝ) = (t : ℝ) * b := by
          linear_combination hiR - hcomb2 - (t : ℝ) * (lam 2 : ℝ) * habc +
            (t : ℝ) * b * hdiff2R
        have hpos : 0 ≤ (t : ℝ) * c * ((lam 0 : ℝ) - (μ 0 : ℝ)) :=
          mul_nonneg (mul_nonneg htR hc) (sub_pos.mpr hμ0_lt).le
        have hdiff_eq :
            (w 0 : ℝ) + (t : ℝ) * c * ((lam 0 : ℝ) - (μ 0 : ℝ)) =
              ((t : ℝ) - (i : ℝ)) * (lam 0 : ℝ) + (i : ℝ) * (μ 0 : ℝ) := by
          rw [hi_eq, hcomb0]
          linear_combination (t : ℝ) * (lam 0 : ℝ) * habc
        push_cast at hdiff_eq ⊢; linarith
      exact_mod_cast h0_le
    · have h2_eq : (t - i : ℤ) * lam 2 + (i : ℤ) * μ 2 = w 2 := by
        rw [hi_coe]; dsimp only [iZ]; linear_combination -(iZ * hdiff2)
      have hsum_i := hsum_α i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_i ⊢
      omega

private theorem thm_snp_of_lt {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P)
    {lam μ : Fin 3 → ℤ} (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P) (hne : lam ≠ μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (h0 : μ 0 < lam 0) {t : ℕ} (ht : 0 < t) :
    (dilatedTwoSchurSum (toYoungDiagram lam)
      (toYoungDiagram μ) 3 t).HasSaturatedNewtonPolytope := by
  have hlamPart : IsPartitionVec lam := (mem_LP_iff.mp (MLP_subset_LP P hlam)).2
  have hμPart : IsPartitionVec μ := (mem_LP_iff.mp (MLP_subset_LP P hμ)).2
  let f := dilatedTwoSchurSum (toYoungDiagram lam) (toYoungDiagram μ) 3 t
  let lam_t : Fin 3 → ℤ := (t : ℤ) • lam
  let μ_t : Fin 3 → ℤ := (t : ℤ) • μ
  have hf_eq_Q : f.newtonPolytope =
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope := by
    dsimp only [f]
    rw [← dilatedSchurSum_two_eq, ← toYoungDiagram_fin2 lam μ,
      newtonPolytope_dilatedSchurSum_eq_nsmul ht ![lam, μ]
        (fun j ↦ by fin_cases j <;> assumption)]
    have hsum2 :
        (∑ j : Fin 2, TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram (![lam, μ] j))) =
          TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam) +
            TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ) := by
      rw [Fin.sum_univ_two]; rfl
    rw [hsum2, nsmul_newtonPolytope_add_schur_eq hlamPart hμPart]
  rw [MvPolynomial.hasSaturatedNewtonPolytope_iff_forall_finsupp]
  intro u hu
  let z : Fin 3 → ℤ := fun j ↦ (u j : ℤ)
  let w : Fin 3 → ℤ := sortDescInt z
  obtain ⟨σ, hσ⟩ := exists_perm_eq_sortDescInt z
  let u' : Fin 3 →₀ ℕ := Finsupp.mapDomain σ.symm u
  have hu'_apply : ∀ j : Fin 3, (u' j : ℤ) = w j := fun j ↦ by
    have h1 : u' j = u (σ j) := by simp [u']
    rw [h1]; exact_mod_cast congrFun hσ j
  have hu'_cast : MvPolynomial.exponentCast u' = LatticePolytope.intCast w := by
    ext j; rw [MvPolynomial.exponentCast_apply, LatticePolytope.intCast_apply]
    exact_mod_cast hu'_apply j
  have hw_part : IsPartitionVec w := isPartitionVec_sortDescInt fun j ↦ Int.natCast_nonneg (u j)
  rw [MvPolynomial.mem_support_iff, ← coeff_dilatedTwoSchurSum_rename u σ,
    ← MvPolynomial.mem_support_iff]
  have hmem_f_of_dom : ∀ i : ℕ, i ≤ t →
      DominatesVec w ((t - i : ℤ) • lam + (i : ℤ) • μ) → u' ∈ f.support := by
    intro i hit hdom
    let α : Fin 3 → ℤ := (t - i : ℤ) • lam + (i : ℤ) • μ
    have hsub : (t - i : ℤ) = ((t - i : ℕ) : ℤ) := by omega
    have hα_part : IsPartitionVec α := by
      change IsPartitionVec ((t - i : ℤ) • lam + (i : ℤ) • μ)
      rw [hsub]; exact (hlamPart.nsmul (t - i)).add (hμPart.nsmul i)
    have hα_diag : toYoungDiagram α =
        (YoungDiagram.rowNSmul (t - i) (toYoungDiagram lam)).rowAdd
          (YoungDiagram.rowNSmul i (toYoungDiagram μ)) := by
      change toYoungDiagram ((t - i : ℤ) • lam + (i : ℤ) • μ) = _
      rw [hsub, toYoungDiagram_add (hlamPart.nsmul (t - i)) (hμPart.nsmul i),
        toYoungDiagram_nsmul hlamPart (t - i), toYoungDiagram_nsmul hμPart i]
    have hw_newt := (dominatesVec_iff_mem_newtonPolytope_schur hw_part hα_part).mp hdom
    rw [← hu'_cast] at hw_newt
    have hu'_supp : u' ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram α)).support :=
      MvPolynomial.exponentCast_mem_exponentSupport_iff.mp
        ((MvPolynomial.hasSaturatedNewtonPolytope_diagramSchurPoly (R := ℤ)
          colLen_zero_toYoungDiagram_le).mem_exponentSupport_of_mem_newtonPolytope hw_newt)
    rw [hα_diag] at hu'_supp
    dsimp only [f]
    rw [dilatedTwoSchurSum_def, MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
      (fun j _ d ↦ coeff_diagramSchurPoly_nonneg _ d), Finset.mem_biUnion]
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hit), hu'_supp⟩
  have hu'_newt : MvPolynomial.exponentCast u' ∈
      (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t) +
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope := by
    have hu_Q : MvPolynomial.exponentCast u ∈
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t) +
          TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope := by
      rwa [← hf_eq_Q]
    have hcomp : MvPolynomial.exponentCast u' = (MvPolynomial.exponentCast u) ∘ σ := by
      ext j; simp only [MvPolynomial.exponentCast_apply, Function.comp_apply]
      have h1 : u' j = u (σ j) := by simp [u']
      rw [h1]
    rw [hcomp]
    exact (isSymmetric_newtonPolytope_add_schur (hlamPart.nsmul t) (hμPart.nsmul t)).comp_perm
      σ hu_Q
  by_cases hmem_lam :
      MvPolynomial.exponentCast u' ∈
        (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t)).newtonPolytope
  · rw [hu'_cast, ← dominatesVec_iff_mem_newtonPolytope_schur hw_part (hlamPart.nsmul t)]
      at hmem_lam
    exact hmem_f_of_dom 0 (Nat.zero_le t) (by simpa [lam_t] using hmem_lam)
  · by_cases hmem_μ :
        MvPolynomial.exponentCast u' ∈
          (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope
    · rw [hu'_cast, ← dominatesVec_iff_mem_newtonPolytope_schur hw_part (hμPart.nsmul t)]
        at hmem_μ
      exact hmem_f_of_dom t le_rfl (by simpa [μ_t] using hmem_μ)
    · obtain ⟨h2, _, hdiff⟩ := lem_same_size_cases hP hlam hμ hsum h0
      have hsum_t : ∑ j, lam_t j = ∑ j, μ_t j := by
        simp only [lam_t, μ_t, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [hsum]
      have htZ : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
      have h0_t : μ_t 0 < lam_t 0 := mul_lt_mul_of_pos_left h0 htZ
      have h2_t : μ_t 2 < lam_t 2 := mul_lt_mul_of_pos_left h2 htZ
      have h21_t : ¬ DominatesVec μ_t lam_t :=
        mt (dominatesVec_nsmul_pos_iff ht).mp (not_dominatesVec_of_mem_MLP hμ hlam hne.symm)
      have hw_newt : LatticePolytope.intCast w ∈
          (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t) +
            TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope :=
        hu'_cast ▸ hu'_newt
      have hw_nlam : LatticePolytope.intCast w ∉
          (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram lam_t)).newtonPolytope :=
        hu'_cast ▸ hmem_lam
      have hw_nμ : LatticePolytope.intCast w ∉
          (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram μ_t)).newtonPolytope :=
        hu'_cast ▸ hmem_μ
      obtain ⟨⟨hgt0_R, hlt2_R⟩, _, _, a, b, c, ha, hb, hc, habc, hcomb⟩ :=
        mem_dec_region_of_mem_poly_diff_newt (hlamPart.nsmul t) (hμPart.nsmul t) hsum_t h21_t h0_t
          hw_newt hw_nlam hw_nμ (fun _ _ hij ↦ Int.cast_le.mpr (hw_part.antitone hij))
      rw [iotaVec_nsmul] at hcomb
      have hgt0 : (((t : ℤ) • μ) 0 : ℝ) < (w 0 : ℝ) := by
        simpa [LatticePolytope.intCast_apply] using hgt0_R
      have hlt2 : (w 2 : ℝ) < (((t : ℤ) • lam) 2 : ℝ) := by
        simpa [LatticePolytope.intCast_apply] using hlt2_R
      obtain ⟨hw_sumR, _, _, _⟩ := perm_union_bounds (hlamPart.nsmul t) (hμPart.nsmul t)
        hsum_t h0_t h2_t
        ((newtonPolytope_add_schur_eq_convexHull (hlamPart.nsmul t) (hμPart.nsmul t)) ▸ hw_newt)
      have hw_sum : w 0 + w 1 + w 2 = (t : ℤ) * (lam 0 + lam 1 + lam 2) := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hw_sumR
        simp only [LatticePolytope.intCast_apply, Pi.smul_apply, smul_eq_mul] at hw_sumR
        refine Int.cast_injective (α := ℝ) ?_
        push_cast at hw_sumR ⊢
        linear_combination hw_sumR
      obtain ⟨i, hit, hdom⟩ :=
        thm_snp_diff_case hsum h0 h2 hdiff hw_sum hgt0 hlt2 ha.le hb.le hc habc hcomb
      exact hmem_f_of_dom i hit hdom

/-- **Theorem 4.3** (`thm:snp`, `main.tex:648-692`): if `P ⊆ ℝ³` is a 2-partition maximal
symmetric lattice polytope whose two maximal partitions `λ, μ ∈ MLP P` have the same size, then
`dilatedTwoSchurSum (toYoungDiagram lam) (toYoungDiagram μ) 3 t` has a saturated Newton polytope
for every `t : ℕ`. -/
theorem thm_snp {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P) {lam μ : Fin 3 → ℤ}
    (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P) (hne : lam ≠ μ)
    (hsum : ∑ i, lam i = ∑ i, μ i) (t : ℕ) :
    (dilatedTwoSchurSum (toYoungDiagram lam)
      (toYoungDiagram μ) 3 t).HasSaturatedNewtonPolytope := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [dilatedTwoSchurSum_def, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      YoungDiagram.rowNSmul_zero, YoungDiagram.bot_rowAdd]
    exact MvPolynomial.hasSaturatedNewtonPolytope_diagramSchurPoly (by simp)
  · have h12 : ¬ DominatesVec lam μ := not_dominatesVec_of_mem_MLP hlam hμ hne
    have h21 : ¬ DominatesVec μ lam := not_dominatesVec_of_mem_MLP hμ hlam hne.symm
    rcases lt_or_gt_of_ne (ne_zero_coord_of_incomp hsum h12 h21) with h0 | h0
    · rw [dilatedTwoSchurSum_comm]
      exact thm_snp_of_lt hP hμ hlam hne.symm hsum.symm h0 ht
    · exact thm_snp_of_lt hP hlam hμ hne hsum h0 ht

end Theorem43

/-! ### Part 3: Corollary 4.4 and Theorem 1.1 (`thm:main`) -/

section Theorem11

/-- If `P ⊆ ℝ³` is a nonnegative 2-partition maximal symmetric polytope whose two maximal
partitions `lam, μ ∈ MLP P` have the same size, then `P` has the integer decomposition property. -/
theorem cor_two_partition_same_size_IDP {P : Set (Fin 3 → ℝ)}
    (hP : IsTwoPartitionMaximal P) (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    {lam μ : Fin 3 → ℤ} (hlam : lam ∈ MLP P) (hμ : μ ∈ MLP P)
    (hne : lam ≠ μ) (hsum : ∑ i, lam i = ∑ i, μ i) :
    LatticePolytope.HasIntegerDecomposition P := by
  rcases isTwoPartitionMaximal_iff.mp hP with ⟨hP_lat, hsymm, lam₀, μ₀, _, hMLP_eq⟩
  have hMLP : MLP P = {lam, μ} := mlp_eq_pair_of_mem hMLP_eq hlam hμ hne
  have hrange : Set.range ![lam, μ] = MLP P := by rw [hMLP, range_fin2_eq]
  refine thm_IDP_two_partition hP_lat hsymm hMLP fun t ht ↦
    ⟨?_, thm_snp hP hlam hμ hne hsum t⟩
  have hns := nsmul_eq_newtonPolytope_dilatedSchurSum hP_lat hsymm hnn hrange ht
  rwa [toYoungDiagram_fin2, dilatedSchurSum_two_eq] at hns

private theorem hasIntegerDecomposition_of_all_const_fin_three {P : Set (Fin 3 → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hne : P.Nonempty)
    (hconst : ∀ x ∈ P, ∀ i j : Fin 3, x i = x j) :
    LatticePolytope.HasIntegerDecomposition P := by
  classical
  rcases LatticePolytope.isLatticePolytope_iff.mp hP with ⟨S, rfl⟩
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.coe_empty, Set.image_empty,
      convexHull_empty] at hne
    exact hne.ne_empty rfl
  let S0 : Finset ℤ := S.image fun z ↦ z 0
  have hS0 : S0.Nonempty := hS.image _
  let m : ℤ := S0.min' hS0
  let M : ℤ := S0.max' hS0
  let u : Fin 3 → ℤ := fun _ ↦ m
  let v : Fin 3 → ℤ := fun _ ↦ M
  have hmem_const : ∀ z ∈ S, z = fun _ ↦ z 0 := fun z hz ↦ funext fun i ↦ by
    have hR := hconst (LatticePolytope.intCast z) (subset_convexHull ℝ _ ⟨z, hz, rfl⟩) i 0
    simp only [LatticePolytope.intCast_apply] at hR
    exact Int.cast_injective hR
  obtain ⟨z₁, hz₁, hz₁0⟩ := Finset.mem_image.mp (S0.min'_mem hS0)
  obtain ⟨z₂, hz₂, hz₂0⟩ := Finset.mem_image.mp (S0.max'_mem hS0)
  have huP : LatticePolytope.intCast u ∈
      convexHull ℝ (LatticePolytope.intCast '' (S : Set (Fin 3 → ℤ))) :=
    (funext fun i ↦ by rw [hmem_const z₁ hz₁, hz₁0] : z₁ = u) ▸
      subset_convexHull ℝ _ ⟨z₁, hz₁, rfl⟩
  have hvP : LatticePolytope.intCast v ∈
      convexHull ℝ (LatticePolytope.intCast '' (S : Set (Fin 3 → ℤ))) :=
    (funext fun i ↦ by rw [hmem_const z₂ hz₂, hz₂0] : z₂ = v) ▸
      subset_convexHull ℝ _ ⟨z₂, hz₂, rfl⟩
  have hconv_eq :
      convexHull ℝ (LatticePolytope.intCast '' (S : Set (Fin 3 → ℤ))) =
        convexHull ℝ ({LatticePolytope.intCast u,
          LatticePolytope.intCast v} : Set (Fin 3 → ℝ)) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min (by rintro y (rfl | rfl) <;> assumption) (convex_convexHull ℝ _))
    rintro _ ⟨z, hz, rfl⟩
    have hm_le : m ≤ z 0 := S0.min'_le _ (Finset.mem_image_of_mem _ hz)
    have hM_ge : z 0 ≤ M := S0.le_max' (z 0) (Finset.mem_image_of_mem _ hz)
    by_cases hmM : m = M
    · have hzu : z = u := funext fun i ↦ by
        have hzi : z i = z 0 := congrFun (hmem_const z hz) i
        dsimp only [u]; omega
      rw [hzu]; exact subset_convexHull ℝ _ (by simp)
    · have hmM_pos : (0 : ℝ) < (M : ℝ) - (m : ℝ) := by exact_mod_cast (by omega : 0 < M - m)
      let s : ℝ := ((z 0 : ℝ) - (m : ℝ)) / ((M : ℝ) - (m : ℝ))
      have hs0 : 0 ≤ s := div_nonneg (by exact_mod_cast (by omega : 0 ≤ z 0 - m)) hmM_pos.le
      have hs1 : s ≤ 1 :=
        (div_le_one hmM_pos).mpr (by exact_mod_cast (by omega : z 0 - m ≤ M - m))
      have hcomb : LatticePolytope.intCast z =
          (1 - s) • LatticePolytope.intCast u + s • LatticePolytope.intCast v := by
        ext i
        have hzi : z i = z 0 := by rw [hmem_const z hz]
        simp only [LatticePolytope.intCast_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hzi, u, v, s]
        field_simp [hmM_pos.ne']; ring
      rw [hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) hs0 (by ring)
  rw [hconv_eq]
  exact LatticePolytope.hasIntegerDecomposition_segment_intCast u v

/-- **Theorem 1.1 (nonnegative case)** (`thm:main`, `main.tex:196-198`): every nonnegative
2-partition maximal symmetric polytope contained in a hyperplane of `ℝ³` has the integer
decomposition property, proved directly via Section 4 (`thm_snp` + `thm_IDP_two_partition`)
when non-constant and via `hasIntegerDecomposition_segment_intCast` when constant. -/
theorem thm_main_of_nonneg {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hhyp : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∃ d : ℝ, ∀ x ∈ P, ∑ i, a i * x i = d) :
    LatticePolytope.HasIntegerDecomposition P := by
  rcases isTwoPartitionMaximal_iff.mp hP with ⟨hP_lat, hsymm, lam, μ, hne, hMLP⟩
  have hlam : lam ∈ MLP P := by rw [hMLP]; simp
  have hμ : μ ∈ MLP P := by rw [hMLP]; simp
  have hlamP : LatticePolytope.intCast lam ∈ P := (mem_LP_iff.mp (MLP_subset_LP P hlam)).1
  have hμP : LatticePolytope.intCast μ ∈ P := (mem_LP_iff.mp (MLP_subset_LP P hμ)).1
  by_cases hconst : ∀ x ∈ P, ∀ i j : Fin 3, x i = x j
  · exact hasIntegerDecomposition_of_all_const_fin_three hP_lat ⟨_, hlamP⟩ hconst
  · push Not at hconst
    rcases hconst with ⟨x₀, hx₀, i₀, j₀, hne₀⟩
    rcases hhyp with ⟨a, ha, d, hsub⟩
    have hsum_eq :=
      (LatticePolytope.isSymmetric_hyperplane_eq_sum_const hsymm ha hsub hx₀ ⟨i₀, j₀, hne₀⟩).2
    have hsum_Z : ∑ i, lam i = ∑ i, μ i := by
      have hR : ∑ i : Fin 3, (lam i : ℝ) = ∑ i : Fin 3, (μ i : ℝ) := by
        simpa [LatticePolytope.intCast_apply] using (hsum_eq _ hlamP).trans (hsum_eq _ hμP).symm
      exact_mod_cast hR
    exact cor_two_partition_same_size_IDP hP hnn hlam hμ hne hsum_Z

/-- **Theorem 1.1** (`thm:main`, `main.tex:196-198`): if a 2-partition maximal symmetric
polytope `P ⊆ ℝ³` is contained in a hyperplane of `ℝ³`, then `P` has the integer decomposition
property. -/
theorem thm_main {P : Set (Fin 3 → ℝ)} (hP : IsTwoPartitionMaximal P)
    (hhyp : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∃ d : ℝ, ∀ x ∈ P, ∑ i, a i * x i = d) :
    LatticePolytope.HasIntegerDecomposition P := by
  by_cases hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i
  · exact thm_main_of_nonneg hP hnn hhyp
  · rcases isTwoPartitionMaximal_iff.mp hP with ⟨hP_lat, hsymm, lam, _, _, hMLP⟩
    have hlam : lam ∈ MLP P := by rw [hMLP]; simp
    have hlamP : LatticePolytope.intCast lam ∈ P := (mem_LP_iff.mp (MLP_subset_LP P hlam)).1
    by_cases hconst : ∀ x ∈ P, ∀ i j : Fin 3, x i = x j
    · exact hasIntegerDecomposition_of_all_const_fin_three hP_lat ⟨_, hlamP⟩ hconst
    · push Not at hconst
      rcases hconst with ⟨x₀, hx₀, i₀, j₀, hne₀⟩
      rcases hhyp with ⟨a, ha, d, hsub⟩
      have hsum_eq :=
        (LatticePolytope.isSymmetric_hyperplane_eq_sum_const hsymm ha hsub hx₀ ⟨i₀, j₀, hne₀⟩).2
      exact LatticePolytope.hasIntegerDecomposition_of_sum_eq_const_fin_three hP_lat
        (∑ i, x₀ i) hsum_eq

/-- Joint non-vacuity witness for `thm_main`: `exampleOnePolytope` (Example 2.4) is a 2-partition
maximal symmetric lattice polytope lying in the hyperplane `x₀ + x₁ + x₂ = 13`, and hence has
the integer decomposition property. -/
theorem hasIntegerDecomposition_exampleOnePolytope :
    LatticePolytope.HasIntegerDecomposition exampleOnePolytope := by
  refine thm_main isTwoPartitionMaximal_exampleOnePolytope
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), 13, fun x hx ↦ ?_⟩
  rw [exampleOnePolytope_def, symOrbitPolytope_def] at hx
  have hconv : Convex ℝ {y : Fin 3 → ℝ | ∑ i : Fin 3, (1 : ℝ) * y i = 13} :=
    fun u hu v hv s t _ _ hst ↦ by
      have hu' : ∑ i : Fin 3, (1 : ℝ) * u i = 13 := hu
      have hv' : ∑ i : Fin 3, (1 : ℝ) * v i = 13 := hv
      change ∑ i : Fin 3, (1 : ℝ) * (s • u + t • v) i = 13
      have hlin : ∑ i : Fin 3, (1 : ℝ) * (s • u + t • v) i =
          s * (∑ i : Fin 3, (1 : ℝ) * u i) + t * (∑ i : Fin 3, (1 : ℝ) * v i) := by
        simp [Fin.sum_univ_three]; ring
      rw [hlin, hu', hv']
      linear_combination 13 * hst
  refine convexHull_min (fun y hy ↦ ?_) hconv hx
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_range,
    exists_prop] at hy
  rcases hy with ⟨v, rfl | rfl, σ, rfl⟩
  · have hs : ∑ i : Fin 3, ((![10, 2, 1] : Fin 3 → ℤ) (σ i) : ℝ) = 13 :=
      (Equiv.sum_comp σ fun i : Fin 3 ↦ ((![10, 2, 1] : Fin 3 → ℤ) i : ℝ)).trans
        (by norm_num [Fin.sum_univ_three])
    simpa [LatticePolytope.intCast_apply] using hs
  · have hs : ∑ i : Fin 3, ((![7, 6, 0] : Fin 3 → ℤ) (σ i) : ℝ) = 13 :=
      (Equiv.sum_comp σ fun i : Fin 3 ↦ ((![7, 6, 0] : Fin 3 → ℤ) i : ℝ)).trans
        (by norm_num [Fin.sum_univ_three])
    simpa [LatticePolytope.intCast_apply] using hs

end Theorem11

end

end Papers.arxiv_2501_04191
