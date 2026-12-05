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

public import Papers.arxiv_2501_04191.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: The Schur-SNP Method, Conjecture 3.4 Disproof, Theorem 3.5, and Example 3.6

Formalization of Section 3 of Su Ji Hong and George D. Nasr, *IDP for 2-Partition Maximal
Symmetric Polytopes* (`arXiv:2501.04191`):

1. **Lemma 3.1 (`support_sum_LP_eq_support_mlpSchurSum`, `newtonPolytope_mlpSchurSum_eq`)**:
   for every nonnegative symmetric lattice polytope `P`, `P = (mlpSchurSum P).newtonPolytope`,
   complemented by `exists_newtonPolytope_mlpSchurSum_ne` showing nonnegativity is necessary.
2. **Unconditional Newton polytope dilation (`newtonPolytope_dilatedSchurSum_eq_nsmul`,
   `nsmul_eq_newtonPolytope_dilatedSchurSum`)**: the first half `Newt(ts) = t Newt(s)` of
   Conjecture 3.4 holds unconditionally for all `t > 0`.
3. **Conjecture 3.4 and counterexample (`ConjectureSNPFor`, `disprove_conjecture_snp`)**:
   `LatticePolytope.evenSumTetrahedron` is 2-partition maximal with maximal partitions
   `(0, 0, 0)` and `(1, 1, 0)`, satisfies SNP at `t = 1`, yet fails SNP at `t = 2`.
4. **Theorem 3.5 and remarks (`thm_IDP`, `thm_IDP_two_partition`, `not_thm_IDP_of_one_step_SNP`,
   `thm_IDP_of_poly_eq_newt`)**: Conjecture 3.4 implies the integer decomposition property via
   bounded SSYT column splitting, whereas one-step SNP (`t = 1`) does not suffice.
5. **Example 3.6**: explicit semistandard Young tableau of shape `(8, 7, 2)` and its three
   component tableaux of shapes `(2, 2, 1)`, `(4, 3, 1)`, and `(2, 2, 0)`.

## Main declarations

- `support_sum_LP_eq_support_mlpSchurSum`, `newtonPolytope_sum_LP_eq`,
  `newtonPolytope_mlpSchurSum_eq`, `exists_newtonPolytope_mlpSchurSum_ne`.
- `newtonPolytope_dilatedSchurSum_eq_nsmul`, `nsmul_eq_newtonPolytope_dilatedSchurSum`.
- `ConjectureSNPFor`, `MLP_evenSumTetrahedron`, `isTwoPartitionMaximal_evenSumTetrahedron`,
  `hasSaturatedNewtonPolytope_mlpSchurSum_evenSumTetrahedron`,
  `not_hasSaturatedNewtonPolytope_dilatedTwo_evenSumTetrahedron`, `disprove_conjecture_snp`.
- `thm_IDP`, `thm_IDP_two_partition`, `not_thm_IDP_of_one_step_SNP`, `thm_IDP_of_poly_eq_newt`.
- `exampleThreeTableau`, `exampleThreeLamTableau`, `exampleThreeMuTableau`,
  `exampleThreeGammaTableau`, `rowSumFin_exampleThree`, `content_exampleThree_decomp`,
  `exampleThreeBoundedTableau`, `exampleThree_boundedSSYT_decomp`.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.04191`).

- Lemma 3.1 (`lem:newton_sum`, `main.tex:299-301`): `newtonPolytope_mlpSchurSum_eq`,
  `exists_newtonPolytope_mlpSchurSum_ne`.
- Conjecture 3.4 (`conjecture:snp`, `main.tex:337-339`): `ConjectureSNPFor`,
  `newtonPolytope_dilatedSchurSum_eq_nsmul`, `nsmul_eq_newtonPolytope_dilatedSchurSum`,
  `disprove_conjecture_snp`.
- Theorem 3.5 (`thm:IDP`, `main.tex:350-398`): `thm_IDP`, `thm_IDP_two_partition`,
  `not_thm_IDP_of_one_step_SNP`.
- Example 3.6 (`main.tex:401-510`): `exampleThreeTableau`, `exampleThreeLamTableau`,
  `exampleThreeMuTableau`, `exampleThreeGammaTableau`, `rowSumFin_exampleThree`,
  `content_exampleThree_decomp`, `exampleThreeBoundedTableau`, `exampleThree_boundedSSYT_decomp`.
- Remark 3.7 (`main.tex:518-525`): `thm_IDP_of_poly_eq_newt`.

## Formalization Notes

Lemma 3.1 (`main.tex:299`) omits the nonnegativity hypothesis `P ⊆ ℝ_{\ge 0}^n`, disproved by
`exists_newtonPolytope_mlpSchurSum_ne`. Theorem 3.5 (`main.tex:351`) parenthetically equates
Conjecture 3.4 with `s` having SNP, disproved by `not_thm_IDP_of_one_step_SNP` on
`LatticePolytope.evenSumTetrahedron`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2501_04191

public section

open scoped Pointwise

/-! ### Private helpers -/

private theorem coeff_diagramSchurPoly_nonneg {n : ℕ} (μ : YoungDiagram) (u : Fin n →₀ ℕ) :
    0 ≤ (TauCeti.diagramSchurPoly n ℤ μ).coeff u := by
  rw [TauCeti.coeff_diagramSchurPoly]
  exact Int.natCast_nonneg _

private theorem sum_count_multiset_fin {k : ℕ} (m : Multiset (Fin k)) :
    ∑ j : Fin k, m.count j = Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin k, (if j = a then 1 else 0) = 1 := by simp
    rw [h1, ih, add_comm]

private def symReplicateFin {k : ℕ} (t : ℕ) (j : Fin k) : Sym (Fin k) t :=
  ⟨Multiset.replicate t j, Multiset.card_replicate t j⟩

private theorem count_symReplicateFin {k : ℕ} (t : ℕ) (j j' : Fin k) :
    ((symReplicateFin t j : Sym (Fin k) t) : Multiset (Fin k)).count j' =
      if j = j' then t else 0 := by
  simp [symReplicateFin, Multiset.count_replicate]

private theorem isPartitionVec_fin3 {a b c : ℤ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    IsPartitionVec ![a, b, c] := by
  rw [isPartitionVec_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact hab | exact hbc |
        exact hbc.trans hab
  · fin_cases i
    exacts [hc.trans (hbc.trans hab), hc.trans hbc, hc]

private theorem range_fin2_eq {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext v
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem toYoungDiagram_fin2 {n : ℕ} (a b : Fin n → ℤ) :
    (fun j : Fin 2 ↦ toYoungDiagram (![a, b] j)) = ![toYoungDiagram a, toYoungDiagram b] := by
  ext j : 1; fin_cases j <;> rfl

private def castBoundedSSYT {N : ℕ} {μ ν : YoungDiagram} (h : μ = ν)
    (T : TauCeti.BoundedSSYT N μ) : TauCeti.BoundedSSYT N ν :=
  h ▸ T

private theorem weight_castBoundedSSYT {N : ℕ} {μ ν : YoungDiagram} (h : μ = ν)
    (T : TauCeti.BoundedSSYT N μ) :
    TauCeti.BoundedSSYT.weight (castBoundedSSYT h T) = TauCeti.BoundedSSYT.weight T := by
  subst h; rfl

private theorem isLatticePolytope_newtonPolytope {n : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) :
    LatticePolytope.IsLatticePolytope f.newtonPolytope := by
  classical
  refine LatticePolytope.isLatticePolytope_iff.mpr ⟨f.support.image (fun u i ↦ (u i : ℤ)), ?_⟩
  rw [MvPolynomial.newtonPolytope_def]
  congr 1; ext x
  rw [MvPolynomial.mem_exponentSupport_iff]
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i ↦ (u i : ℤ), ⟨u, hu, rfl⟩,
      funext fun i ↦ by simp [LatticePolytope.intCast_apply, MvPolynomial.exponentCast_apply]⟩
  · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu,
      funext fun i ↦ by simp [LatticePolytope.intCast_apply, MvPolynomial.exponentCast_apply]⟩

/-! ### Part 1: Lemma 3.1 (Newton polytope of the maximal-partition Schur sum) -/

section Lemma31

/-- For every lattice polytope `P`, the sum of Schur polynomials over `LP P` has the exact same
monomial support as `mlpSchurSum P`. -/
theorem support_sum_LP_eq_support_mlpSchurSum {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) :
    (∑ v ∈ (finite_LP_of_isLatticePolytope hP).toFinset,
        TauCeti.diagramSchurPoly n ℤ (toYoungDiagram v)).support =
      (mlpSchurSum P).support := by
  classical
  rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP),
    MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
      (fun v _ u ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram v) u),
    MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
      (fun v _ u ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram v) u)]
  ext u
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨v, hvLP, hu⟩
    obtain ⟨w, hwMLP, hdom⟩ := exists_mem_MLP_dominatesVec hP hvLP
    have hdiag := (dominatesVec_iff_youngDiagram
      (mem_LP_iff.mp hvLP).2 (mem_LP_iff.mp (MLP_subset_LP P hwMLP)).2).mp hdom
    exact ⟨w, hwMLP, (MvPolynomial.support_diagramSchurPoly_subset_iff (R := ℤ)
      colLen_zero_toYoungDiagram_le colLen_zero_toYoungDiagram_le).mpr hdiag hu⟩
  · rintro ⟨v, hvMLP, hu⟩
    exact ⟨v, MLP_subset_LP P hvMLP, hu⟩

/-- For every lattice polytope `P`, the sum of Schur polynomials over `LP P` has the same Newton
polytope as `mlpSchurSum P`. -/
theorem newtonPolytope_sum_LP_eq {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) :
    (∑ v ∈ (finite_LP_of_isLatticePolytope hP).toFinset,
        TauCeti.diagramSchurPoly n ℤ (toYoungDiagram v)).newtonPolytope =
      (mlpSchurSum P).newtonPolytope :=
  MvPolynomial.newtonPolytope_eq_of_support_eq (support_sum_LP_eq_support_mlpSchurSum hP)

/-- **Lemma 3.1**: Every nonnegative symmetric lattice polytope `P` equals the Newton polytope of
`mlpSchurSum P`. -/
theorem newtonPolytope_mlpSchurSum_eq {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i) :
    P = (mlpSchurSum P).newtonPolytope := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rcases LatticePolytope.isLatticePolytope_iff.mp hP with ⟨S, hPS⟩
    conv_lhs => rw [hPS]
    refine convexHull_min ?_ (MvPolynomial.convex_newtonPolytope _)
    rintro _ ⟨z, hzS, rfl⟩
    have hzP : LatticePolytope.intCast z ∈ P := hPS ▸ subset_convexHull ℝ _ ⟨z, hzS, rfl⟩
    have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by
      exact_mod_cast (by simpa [LatticePolytope.intCast_apply] using hnn _ hzP i)
    let v : Fin n → ℤ := sortDescInt z
    have hvPart : IsPartitionVec v := isPartitionVec_sortDescInt hz0
    obtain ⟨σ, hσ⟩ := exists_perm_eq_sortDescInt z
    have hvP : LatticePolytope.intCast v ∈ P := by
      convert hsymm.comp_perm σ hzP using 1
      ext i; simp [LatticePolytope.intCast_apply, v, ← hσ]
    have hvLP : v ∈ LP P := mem_LP_iff.mpr ⟨hvP, hvPart⟩
    rw [← newtonPolytope_sum_LP_eq hP]
    have hmem_schur : LatticePolytope.intCast z ∈
        (TauCeti.diagramSchurPoly n ℤ (toYoungDiagram v)).newtonPolytope := by
      rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le]
      refine subset_convexHull ℝ _ ⟨σ⁻¹, funext fun i ↦ ?_⟩
      dsimp only
      rw [rowLen_toYoungDiagram_cast hvPart]
      have hi : v (σ⁻¹ i) = z i := by
        have h := (congrFun hσ (σ⁻¹ i)).symm
        change v (σ⁻¹ i) = z (σ (σ.symm i)) at h
        rwa [Equiv.apply_symm_apply] at h
      rw [hi, LatticePolytope.intCast_apply]
    refine MvPolynomial.newtonPolytope_mono_of_support_subset ?_ hmem_schur
    rw [MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
      (fun u _ d ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram u) d)]
    exact Finset.subset_biUnion_of_mem
      (fun u ↦ (TauCeti.diagramSchurPoly n ℤ (toYoungDiagram u)).support)
      ((finite_LP_of_isLatticePolytope hP).mem_toFinset.mpr hvLP)
  · rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP),
      MvPolynomial.newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg _ _
        (fun v _ d ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram v) d)]
    refine convexHull_min ?_ hP.convex
    intro x hx
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop] at hx
    rcases hx with ⟨v, hvMLP, hx⟩
    have hvLP := MLP_subset_LP P hvMLP
    rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le] at hx
    refine convexHull_min ?_ hP.convex hx
    rintro _ ⟨σ, rfl⟩
    convert hsymm.comp_perm σ (mem_LP_iff.mp hvLP).1 using 1
    ext i; dsimp only; rw [rowLen_toYoungDiagram_cast (mem_LP_iff.mp hvLP).2]; rfl

/-- Nonnegativity is necessary for Lemma 3.1: `symOrbitPolytope {![(-1 : ℤ), 0]}` is a symmetric
lattice polytope in `ℝ^2` with `mlpSchurSum P = 0` and `(mlpSchurSum P).newtonPolytope ≠ P`. -/
theorem exists_newtonPolytope_mlpSchurSum_ne :
    ∃ P : Set (Fin 2 → ℝ),
      LatticePolytope.IsLatticePolytope P ∧ LatticePolytope.IsSymmetric P ∧
        mlpSchurSum P = 0 ∧ (mlpSchurSum P).newtonPolytope ≠ P := by
  let P : Set (Fin 2 → ℝ) := symOrbitPolytope {![(-1 : ℤ), 0]}
  have hP : LatticePolytope.IsLatticePolytope P := isLatticePolytope_symOrbitPolytope _
  have hsum_neg : ∀ x ∈ P, x 0 + x 1 = -1 := by
    intro x hx
    have hconv : Convex ℝ {y : Fin 2 → ℝ | y 0 + y 1 = -1} := fun a ha b hb s t _ _ hst ↦ by
      have ha' : a 0 + a 1 = -1 := ha; have hb' : b 0 + b 1 = -1 := hb
      change (s • a + t • b) 0 + (s • a + t • b) 1 = -1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination s * ha' + t * hb' - hst
    dsimp only [P] at hx; rw [symOrbitPolytope_def] at hx
    refine convexHull_min ?_ hconv hx
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_singleton, Set.mem_range, exists_prop] at hy
    rcases hy with ⟨v, rfl, σ, rfl⟩
    change ((![(-1 : ℤ), 0] (σ 0) : ℤ) : ℝ) + ((![(-1 : ℤ), 0] (σ 1) : ℤ) : ℝ) = -1
    rw [← Fin.sum_univ_two (fun i : Fin 2 ↦ ((![(-1 : ℤ), 0] (σ i) : ℤ) : ℝ)),
      Equiv.sum_comp σ (fun j : Fin 2 ↦ ((![(-1 : ℤ), 0] j : ℤ) : ℝ)), Fin.sum_univ_two]
    norm_num
  have hLP_empty : LP P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have hsum := hsum_neg _ (mem_LP_iff.mp hv).1
    have h0R : (0 : ℝ) ≤ (v 0 : ℝ) := Int.cast_nonneg ((mem_LP_iff.mp hv).2.nonneg 0)
    have h1R : (0 : ℝ) ≤ (v 1 : ℝ) := Int.cast_nonneg ((mem_LP_iff.mp hv).2.nonneg 1)
    simp only [LatticePolytope.intCast_apply] at hsum; linarith
  have hMLP_empty : MLP P = ∅ := Set.eq_empty_of_subset_empty (hLP_empty ▸ MLP_subset_LP P)
  have hschur0 : mlpSchurSum P = 0 := by
    rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP)]
    have hfin : (finite_MLP_of_isLatticePolytope hP).toFinset = ∅ := by ext v; simp [hMLP_empty]
    simp [hfin]
  have hmemP : LatticePolytope.intCast (![(-1 : ℤ), 0] : Fin 2 → ℤ) ∈ P := by
    dsimp only [P]; rw [symOrbitPolytope_def]
    refine subset_convexHull ℝ _ ?_
    simp only [Set.mem_iUnion, Finset.mem_singleton, Set.mem_range, exists_prop]
    exact ⟨![-1, 0], rfl, Equiv.refl (Fin 2), rfl⟩
  refine ⟨P, hP, isSymmetric_symOrbitPolytope _, hschur0, fun hne ↦ ?_⟩
  rw [hschur0, MvPolynomial.newtonPolytope_zero] at hne
  exact (hne ▸ hmemP : _ ∈ (∅ : Set (Fin 2 → ℝ)))

end Lemma31

/-! ### Part 2: Unconditional Newton polytope identity `Newt(ts) = t Newt(s)` -/

section DilatedNewton

/-- For any positive dilation factor `t > 0` and any finite family of partition vectors `lam`, the
Newton polytope of `dilatedSchurSum (toYoungDiagram ∘ lam) n t` equals `(t : ℝ) • Newt(s)`
unconditionally. -/
theorem newtonPolytope_dilatedSchurSum_eq_nsmul {k n t : ℕ} (ht : 0 < t)
    (lam : Fin k → Fin n → ℤ) (hlam : ∀ j, IsPartitionVec (lam j)) :
    (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).newtonPolytope =
      (t : ℝ) •
        (∑ j : Fin k, TauCeti.diagramSchurPoly n ℤ (toYoungDiagram (lam j))).newtonPolytope := by
  classical
  let D : Fin k → YoungDiagram := fun j ↦ toYoungDiagram (lam j)
  let S : Set (Fin n → ℝ) := (∑ j : Fin k, TauCeti.diagramSchurPoly n ℤ (D j)).newtonPolytope
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hS_conv : Convex ℝ S := MvPolynomial.convex_newtonPolytope _
  have htS_conv : Convex ℝ ((t : ℝ) • S) := hS_conv.smul (t : ℝ)
  have hS_union :
      S = convexHull ℝ (⋃ j : Fin k, (TauCeti.diagramSchurPoly n ℤ (D j)).newtonPolytope) := by
    dsimp only [S]
    rw [MvPolynomial.newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg _ _
      (fun j _ u ↦ coeff_diagramSchurPoly_nonneg (D j) u)]
    congr 1; ext x; simp
  have hT_union :
      (dilatedSchurSum D n t).newtonPolytope =
        convexHull ℝ (⋃ I : Sym (Fin k) t,
          (TauCeti.diagramSchurPoly n ℤ (rowSumSym D I)).newtonPolytope) := by
    rw [dilatedSchurSum_def, MvPolynomial.newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg _ _
      (fun I _ u ↦ coeff_diagramSchurPoly_nonneg (rowSumSym D I) u)]
    congr 1; ext x; simp
  refine Set.Subset.antisymm ?_ ?_
  · rw [hT_union]
    refine convexHull_min ?_ htS_conv
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨I, hxI⟩
    rw [MvPolynomial.newtonPolytope_diagramSchurPoly
      (colLen_zero_rowSumSym_le (fun _ ↦ colLen_zero_toYoungDiagram_le) I)] at hxI
    refine convexHull_min ?_ htS_conv hxI
    rintro _ ⟨σ, rfl⟩
    let c : Fin k → ℝ := fun j ↦ ((I : Multiset (Fin k)).count j : ℝ) / (t : ℝ)
    let y : Fin k → Fin n → ℝ := fun j i ↦ (lam j (σ i) : ℝ)
    have hc1 : ∑ j ∈ (Finset.univ : Finset (Fin k)), c j = 1 := by
      have hcard : Multiset.card (I : Multiset (Fin k)) = t := I.2
      dsimp only [c]
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_count_multiset_fin, hcard, div_self htpos.ne']
    have hyS : ∀ j ∈ (Finset.univ : Finset (Fin k)), y j ∈ S := fun j _ ↦ by
      rw [hS_union]
      refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le]
      exact subset_convexHull ℝ _
        ⟨σ, funext fun i ↦ rowLen_toYoungDiagram_cast (hlam j) (σ i)⟩
    refine ⟨∑ j : Fin k, c j • y j,
      hS_conv.sum_mem (fun j _ ↦ by positivity) hc1 hyS, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, c, y]
    rw [rowLen_rowSumSym, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, rowLen_toYoungDiagram_cast (hlam j) (σ i), ← mul_assoc,
      mul_div_cancel₀ _ htpos.ne']
  · change (t : ℝ) • S ⊆ _
    rw [hS_union, ← convexHull_smul, Set.smul_set_iUnion]
    refine convexHull_min ?_ (MvPolynomial.convex_newtonPolytope _)
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hx⟩
    let I : Sym (Fin k) t := symReplicateFin t j
    have hrowI : ∀ r : ℕ, ((rowSumSym D I).rowLen r : ℝ) = (t : ℝ) * ((D j).rowLen r : ℝ) :=
      fun r ↦ by
        rw [rowLen_rowSumSym, Nat.cast_sum, Finset.sum_eq_single j
          (fun j' _ hne ↦ by
            rw [Nat.cast_mul, count_symReplicateFin,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, Nat.cast_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ j) h),
          Nat.cast_mul, count_symReplicateFin, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub :
        (t : ℝ) • (TauCeti.diagramSchurPoly n ℤ (D j)).newtonPolytope ⊆
          (TauCeti.diagramSchurPoly n ℤ (rowSumSym D I)).newtonPolytope := by
      rw [MvPolynomial.newtonPolytope_diagramSchurPoly colLen_zero_toYoungDiagram_le,
        MvPolynomial.newtonPolytope_diagramSchurPoly
          (colLen_zero_rowSumSym_le (fun _ ↦ colLen_zero_toYoungDiagram_le) I),
        ← convexHull_smul]
      refine convexHull_mono ?_
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, funext fun i ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; exact hrowI (σ i)⟩
    have hsupp :
        (TauCeti.diagramSchurPoly n ℤ (rowSumSym D I)).support ⊆
          (dilatedSchurSum D n t).support := by
      rw [dilatedSchurSum_def, MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
        (fun I' _ u ↦ coeff_diagramSchurPoly_nonneg (rowSumSym D I') u)]
      exact Finset.subset_biUnion_of_mem
        (fun a ↦ (TauCeti.diagramSchurPoly n ℤ (rowSumSym D a)).support) (Finset.mem_univ I)
    exact MvPolynomial.newtonPolytope_mono_of_support_subset hsupp (hsub hx)

/-- Under Lemma 3.1's hypotheses, `(t : ℝ) • P = Newt(dilatedSchurSum lam n t)` holds
unconditionally for all `t > 0` whenever `lam` enumerates `MLP P`. -/
theorem nsmul_eq_newtonPolytope_dilatedSchurSum {k n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    (hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i) {lam : Fin k → Fin n → ℤ} (hlam : Set.range lam = MLP P)
    {t : ℕ} (ht : 0 < t) :
    (t : ℝ) • P = (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).newtonPolytope := by
  classical
  have hlamPart : ∀ j, IsPartitionVec (lam j) := fun j ↦
    (mem_LP_iff.mp (MLP_subset_LP P (hlam ▸ Set.mem_range_self j))).2
  have hsupp_eq :
      (∑ j : Fin k, TauCeti.diagramSchurPoly n ℤ (toYoungDiagram (lam j))).support =
        (mlpSchurSum P).support := by
    rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP),
      MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
        (fun j _ u ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram (lam j)) u),
      MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
        (fun v _ u ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram v) u)]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨lam j, hlam ▸ Set.mem_range_self j, hj⟩
    · rintro ⟨v, hvMLP, hu⟩
      rcases (hlam.symm ▸ hvMLP : v ∈ Set.range lam) with ⟨j, rfl⟩
      exact ⟨j, hu⟩
  rw [newtonPolytope_dilatedSchurSum_eq_nsmul ht lam hlamPart,
    MvPolynomial.newtonPolytope_eq_of_support_eq hsupp_eq,
    ← newtonPolytope_mlpSchurSum_eq hP hsymm hnn]

end DilatedNewton

/-! ### Part 3: Conjecture 3.4 and disproof on the even-sum tetrahedron -/

section Conjecture33

/-- The dilated Schur-sum saturated Newton polytope property instantiated for a polytope
`P ⊆ ℝ^n` and an enumeration `lam : Fin k → Fin n → ℤ` of `MLP P`: for every `t > 0`,
`t • P = Newt(ts)` and `ts` has a saturated Newton polytope. -/
def ConjectureSNPFor {k n : ℕ} (lam : Fin k → Fin n → ℤ) (P : Set (Fin n → ℝ)) : Prop :=
  (∀ j, lam j ∈ MLP P) ∧ Set.range lam = MLP P ∧
    ∀ t : ℕ, 0 < t →
      (t : ℝ) • P = (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).newtonPolytope ∧
        (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).HasSaturatedNewtonPolytope

/-- Definitional equality for `ConjectureSNPFor`. -/
theorem conjectureSNPFor_def {k n : ℕ} (lam : Fin k → Fin n → ℤ) (P : Set (Fin n → ℝ)) :
    ConjectureSNPFor lam P =
      ((∀ j, lam j ∈ MLP P) ∧ Set.range lam = MLP P ∧ ∀ t : ℕ, 0 < t →
        (t : ℝ) • P = (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).newtonPolytope ∧
        (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).HasSaturatedNewtonPolytope) := by
  rw [ConjectureSNPFor]

/-- Logical equivalence characterization of `ConjectureSNPFor`. -/
theorem conjectureSNPFor_iff {k n : ℕ} {lam : Fin k → Fin n → ℤ} {P : Set (Fin n → ℝ)} :
    ConjectureSNPFor lam P ↔
      (∀ j, lam j ∈ MLP P) ∧ Set.range lam = MLP P ∧ ∀ t : ℕ, 0 < t →
        (t : ℝ) • P = (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).newtonPolytope ∧
        (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).HasSaturatedNewtonPolytope := by
  rw [conjectureSNPFor_def]

private theorem LP_evenSumTetrahedron :
    LP LatticePolytope.evenSumTetrahedron = {![0, 0, 0], ![1, 1, 0]} := by
  ext v
  rw [mem_LP_iff, LatticePolytope.mem_evenSumTetrahedron_intCast_iff,
    LatticePolytope.mem_evenSumTetrahedronVertices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hvPart⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hle := hvPart.antitone (by decide : (1 : Fin 3) ≤ 2); norm_num at hle
    · have hle := hvPart.antitone (by decide : (0 : Fin 3) ≤ 1); norm_num at hle
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, isPartitionVec_fin3 le_rfl le_rfl le_rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), isPartitionVec_fin3 le_rfl (by norm_num) le_rfl⟩

/-- The maximal partition lattice points of `LatticePolytope.evenSumTetrahedron` are `(0, 0, 0)`
and `(1, 1, 0)`. -/
theorem MLP_evenSumTetrahedron :
    MLP LatticePolytope.evenSumTetrahedron = {![0, 0, 0], ![1, 1, 0]} := by
  have h01 : ¬ DominatesVec (![0, 0, 0] : Fin 3 → ℤ) ![1, 1, 0] := by
    rw [dominatesVec_iff]; intro ⟨hsum, _⟩; norm_num [Fin.sum_univ_three] at hsum
  have h10 : ¬ DominatesVec (![1, 1, 0] : Fin 3 → ℤ) ![0, 0, 0] := by
    rw [dominatesVec_iff]; intro ⟨hsum, _⟩; norm_num [Fin.sum_univ_three] at hsum
  ext v
  rw [mem_MLP_iff, LP_evenSumTetrahedron]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hvLP, _⟩; exact hvLP
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun w hw hvw ↦ ?_⟩
      rcases hw with rfl | rfl <;> [rfl; exact False.elim (h01 hvw)]
    · refine ⟨Or.inr rfl, fun w hw hvw ↦ ?_⟩
      rcases hw with rfl | rfl <;> [exact False.elim (h10 hvw); rfl]

/-- `LatticePolytope.evenSumTetrahedron` is 2-partition maximal. -/
theorem isTwoPartitionMaximal_evenSumTetrahedron :
    IsTwoPartitionMaximal LatticePolytope.evenSumTetrahedron :=
  isTwoPartitionMaximal_iff.mpr
    ⟨LatticePolytope.isLatticePolytope_evenSumTetrahedron,
      LatticePolytope.isSymmetric_evenSumTetrahedron,
      ![0, 0, 0], ![1, 1, 0], by decide, MLP_evenSumTetrahedron⟩

/-- At `t = 1`, `mlpSchurSum LatticePolytope.evenSumTetrahedron` has a saturated Newton polytope.
-/
theorem hasSaturatedNewtonPolytope_mlpSchurSum_evenSumTetrahedron :
    (mlpSchurSum LatticePolytope.evenSumTetrahedron).HasSaturatedNewtonPolytope := by
  classical
  have hp000 : IsPartitionVec (![0, 0, 0] : Fin 3 → ℤ) := isPartitionVec_fin3 le_rfl le_rfl le_rfl
  have hp110 : IsPartitionVec (![1, 1, 0] : Fin 3 → ℤ) :=
    isPartitionVec_fin3 le_rfl (by norm_num) le_rfl
  have hsum_eq :
      mlpSchurSum LatticePolytope.evenSumTetrahedron =
        TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ![0, 0, 0]) +
          TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ![1, 1, 0]) := by
    rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope
        LatticePolytope.isLatticePolytope_evenSumTetrahedron),
      show (finite_MLP_of_isLatticePolytope
          LatticePolytope.isLatticePolytope_evenSumTetrahedron).toFinset =
          {![0, 0, 0], ![1, 1, 0]} by ext v; simp [MLP_evenSumTetrahedron],
      Finset.sum_pair (by decide : (![0, 0, 0] : Fin 3 → ℤ) ≠ ![1, 1, 0])]
  have hnewt :
      (mlpSchurSum LatticePolytope.evenSumTetrahedron).newtonPolytope =
        LatticePolytope.evenSumTetrahedron :=
    (newtonPolytope_mlpSchurSum_eq
      LatticePolytope.isLatticePolytope_evenSumTetrahedron
      LatticePolytope.isSymmetric_evenSumTetrahedron
      (fun _ hx i ↦ LatticePolytope.nonneg_of_mem_evenSumTetrahedron hx i)).symm
  rw [MvPolynomial.hasSaturatedNewtonPolytope_iff_forall_finsupp]
  intro u hu
  rw [hnewt] at hu
  have hu' : LatticePolytope.intCast (fun i ↦ (u i : ℤ)) ∈
      LatticePolytope.evenSumTetrahedron := by
    convert hu using 1
    ext i; simp [LatticePolytope.intCast_apply, MvPolynomial.exponentCast_apply]
  rw [LatticePolytope.mem_evenSumTetrahedron_intCast_iff,
    LatticePolytope.mem_evenSumTetrahedronVertices] at hu'
  have hsupp_union :
      ∀ {d : Fin 3 →₀ ℕ},
        d ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ![0, 0, 0])).support ∨
          d ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram ![1, 1, 0])).support →
        d ∈ (mlpSchurSum LatticePolytope.evenSumTetrahedron).support := fun {d} hd ↦ by
    rw [hsum_eq, MvPolynomial.mem_support_iff,
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) d, Finsupp.add_apply]
    have h0 := coeff_diagramSchurPoly_nonneg (toYoungDiagram ![0, 0, 0]) d
    have h1 := coeff_diagramSchurPoly_nonneg (toYoungDiagram ![1, 1, 0]) d
    rcases hd with hd0 | hd1
    · exact (add_pos_of_pos_of_nonneg
        (lt_of_le_of_ne h0 (MvPolynomial.mem_support_iff.mp hd0).symm) h1).ne'
    · exact (add_pos_of_nonneg_of_pos h0
        (lt_of_le_of_ne h1 (MvPolynomial.mem_support_iff.mp hd1).symm)).ne'
  have hsupp_of_perm :
      ∀ {v : Fin 3 → ℤ} (hv : IsPartitionVec v) (σ : Equiv.Perm (Fin 3)),
        (fun i ↦ (u i : ℤ)) = v ∘ σ →
        u ∈ (TauCeti.diagramSchurPoly 3 ℤ (toYoungDiagram v)).support :=
      fun {v} hv σ hperm ↦ by
    rw [MvPolynomial.mem_support_diagramSchurPoly_iff colLen_zero_toYoungDiagram_le]
    have hrow : (fun i : Fin 3 ↦ (u i : ℝ)) =
        (fun i : Fin 3 ↦ ((toYoungDiagram v).rowLen i : ℝ)) ∘ σ := by
      ext i; rw [Function.comp_apply, rowLen_toYoungDiagram_cast hv (σ i)]
      exact_mod_cast congrFun hperm i
    rw [hrow]; exact (TauCeti.MajorizedBy.refl _).comp_perm_left σ
  refine hsupp_union ?_
  rcases hu' with h000 | h110 | h101 | h011
  · exact Or.inl (hsupp_of_perm hp000 1 (by simpa using h000))
  · exact Or.inr (hsupp_of_perm hp110 1 (by simpa using h110))
  · refine Or.inr (hsupp_of_perm hp110 (Equiv.swap 1 2) (funext fun i ↦ ?_))
    have hi := congrFun h101 i; fin_cases i <;> simp_all [Equiv.swap_apply_def]
  · refine Or.inr (hsupp_of_perm hp110 (Equiv.swap 0 2) (funext fun i ↦ ?_))
    have hi := congrFun h011 i; fin_cases i <;> simp_all [Equiv.swap_apply_def]

/-- At `t = 2`, the dilated Schur sum for `LatticePolytope.evenSumTetrahedron` fails to have a
saturated Newton polytope: `(1, 1, 1)` lies in `2 • evenSumTetrahedron = Newt(2s)`, while every
monomial in `2s` has even coordinate sum `0, 2`, or `4`. -/
theorem not_hasSaturatedNewtonPolytope_dilatedTwo_evenSumTetrahedron :
    ¬ (dilatedTwoSchurSum (toYoungDiagram ![0, 0, 0])
        (toYoungDiagram ![1, 1, 0]) 3 2).HasSaturatedNewtonPolytope := by
  intro hSNP
  let lam : Fin 2 → Fin 3 → ℤ := ![ ![0, 0, 0], ![1, 1, 0] ]
  have hrange : Set.range lam = MLP LatticePolytope.evenSumTetrahedron := by
    rw [MLP_evenSumTetrahedron, range_fin2_eq]
  have hnewt :
      (2 : ℝ) • LatticePolytope.evenSumTetrahedron =
        (dilatedTwoSchurSum (toYoungDiagram ![0, 0, 0])
          (toYoungDiagram ![1, 1, 0]) 3 2).newtonPolytope := by
    have hns := nsmul_eq_newtonPolytope_dilatedSchurSum
      LatticePolytope.isLatticePolytope_evenSumTetrahedron
      LatticePolytope.isSymmetric_evenSumTetrahedron
      (fun _ hx i ↦ LatticePolytope.nonneg_of_mem_evenSumTetrahedron hx i)
      hrange (by norm_num : 0 < 2)
    rwa [show (fun j : Fin 2 ↦ toYoungDiagram (lam j)) =
      ![toYoungDiagram ![0, 0, 0], toYoungDiagram ![1, 1, 0]] from
        toYoungDiagram_fin2 _ _, dilatedSchurSum_two_eq] at hns
  have hmem : LatticePolytope.intCast (![1, 1, 1] : Fin 3 → ℤ) ∈
      (dilatedTwoSchurSum (toYoungDiagram ![0, 0, 0])
        (toYoungDiagram ![1, 1, 0]) 3 2).newtonPolytope :=
    hnewt ▸ LatticePolytope.ones_mem_two_smul_evenSumTetrahedron
  rcases MvPolynomial.mem_exponentSupport_iff.mp
      (hSNP.mem_exponentSupport_of_mem_newtonPolytope hmem) with ⟨u, hu, hu_eq⟩
  have hu_sum : ∑ r : Fin 3, u r = 3 := by
    have hu_val : ∀ r : Fin 3, u r = 1 := fun r ↦ by
      have hr := congrFun hu_eq r
      simp only [MvPolynomial.exponentCast_apply] at hr
      exact_mod_cast Int.cast_injective (by fin_cases r <;> simpa using hr :
        ((u r : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
    rw [Fin.sum_univ_three, hu_val 0, hu_val 1, hu_val 2]
  rw [dilatedTwoSchurSum_def, MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
    (fun i _ d ↦ coeff_diagramSchurPoly_nonneg _ d), Finset.mem_biUnion] at hu
  rcases hu with ⟨i, _, hui⟩
  let D : YoungDiagram :=
    (YoungDiagram.rowNSmul (2 - i) (toYoungDiagram ![0, 0, 0])).rowAdd
      (YoungDiagram.rowNSmul i (toYoungDiagram ![1, 1, 0]))
  have hsum_nat : ∑ r : Fin 3, u r = ∑ r : Fin 3, D.rowLen r := by
    have hcolD : D.colLen 0 ≤ 3 := by
      rw [YoungDiagram.colLen_zero_rowAdd]
      exact max_le
        ((YoungDiagram.colLen_zero_rowNSmul_le _ _).trans colLen_zero_toYoungDiagram_le)
        ((YoungDiagram.colLen_zero_rowNSmul_le _ _).trans colLen_zero_toYoungDiagram_le)
    exact_mod_cast ((MvPolynomial.mem_support_diagramSchurPoly_iff (R := ℤ) hcolD).mp hui).sum_eq
  have hD_sum : ∑ r : Fin 3, D.rowLen r = 2 * i := by
    have h000 : IsPartitionVec (![0, 0, 0] : Fin 3 → ℤ) :=
      isPartitionVec_fin3 le_rfl le_rfl le_rfl
    have h110 : IsPartitionVec (![1, 1, 0] : Fin 3 → ℤ) :=
      isPartitionVec_fin3 le_rfl (by norm_num) le_rfl
    have hrow : ∀ r : Fin 3, D.rowLen r = i * ((![1, 1, 0] : Fin 3 → ℤ) r).toNat := fun r ↦ by
      simp only [D, YoungDiagram.rowLen_rowAdd, YoungDiagram.rowLen_rowNSmul,
        rowLen_toYoungDiagram h000, rowLen_toYoungDiagram h110]
      fin_cases r <;> simp
    rw [Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]; norm_num; omega
  omega

/-- `ConjectureSNPFor` fails on the 2-partition maximal symmetric lattice polytope
`LatticePolytope.evenSumTetrahedron` because the `t = 2` dilation fails SNP. -/
theorem disprove_conjecture_snp :
    ¬ ConjectureSNPFor ![ ![0, 0, 0], ![1, 1, 0] ] LatticePolytope.evenSumTetrahedron := by
  intro hconj
  have hsnp := ((conjectureSNPFor_iff.mp hconj).2.2 2 (by norm_num)).2
  rw [toYoungDiagram_fin2, dilatedSchurSum_two_eq] at hsnp
  exact not_hasSaturatedNewtonPolytope_dilatedTwo_evenSumTetrahedron hsnp

end Conjecture33

/-! ### Part 4: Theorem 3.5, two-partition specialization, and Remark 3.7 -/

section TheoremIDP

/-- If `P` is a symmetric lattice polytope satisfying `ConjectureSNPFor lam P` for an enumeration
`lam` of `MLP P`, then `P` has the integer decomposition property. -/
theorem thm_IDP {k n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    {lam : Fin k → Fin n → ℤ} (hconj : ConjectureSNPFor lam P) :
    LatticePolytope.HasIntegerDecomposition P := by
  classical
  rcases conjectureSNPFor_iff.mp hconj with ⟨hmem, _, hdt⟩
  let D : Fin k → YoungDiagram := fun j ↦ toYoungDiagram (lam j)
  have hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i := fun x hx i ↦ by
    have hx1 : x ∈ ((1 : ℕ) : ℝ) • P := by simpa using hx
    rw [(hdt 1 Nat.one_pos).1] at hx1
    exact MvPolynomial.nonneg_of_mem_newtonPolytope hx1 i
  have hP_newt : P = (mlpSchurSum P).newtonPolytope := newtonPolytope_mlpSchurSum_eq hP hsymm hnn
  rw [LatticePolytope.hasIntegerDecomposition_iff_pos]
  intro t ht z hz
  have hz_newt : (fun i ↦ (z i : ℝ)) ∈ (dilatedSchurSum D n t).newtonPolytope := by
    simpa [LatticePolytope.intCast_def, (hdt t ht).1] using hz
  rcases MvPolynomial.mem_exponentSupport_iff.mp
      ((hdt t ht).2.mem_exponentSupport_of_mem_newtonPolytope hz_newt) with
      ⟨u, hu_supp, hu_cast⟩
  have hu_eq_z : ∀ i : Fin n, (u i : ℤ) = z i := fun i ↦ by
    have hi := congrFun hu_cast i; rw [MvPolynomial.exponentCast_apply] at hi; exact_mod_cast hi
  rw [dilatedSchurSum_def, MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
    (fun I _ d ↦ coeff_diagramSchurPoly_nonneg (rowSumSym D I) d), Finset.mem_biUnion] at hu_supp
  rcases hu_supp with ⟨I, _, huI⟩
  obtain ⟨T, hT⟩ :
      ∃ T : TauCeti.BoundedSSYT n (rowSumSym D I), TauCeti.BoundedSSYT.weight T = u := by
    by_contra hemp; push Not at hemp
    have h0 : Nat.card {T : TauCeti.BoundedSSYT n (rowSumSym D I) //
        TauCeti.BoundedSSYT.weight T = u} = 0 :=
      @Nat.card_of_isEmpty _ ⟨fun ⟨T, hT⟩ ↦ hemp T hT⟩
    rw [TauCeti.BoundedSSYT.card_weight_eq] at h0
    exact MvPolynomial.mem_support_iff.mp huI
      (by rw [TauCeti.coeff_diagramSchurPoly, h0, Nat.cast_zero])
  obtain ⟨g, hg⟩ := exists_fin_fun_rowSumSym D I
  let T' : TauCeti.BoundedSSYT n (YoungDiagram.rowSumFin fun j ↦ D (g j)) :=
    castBoundedSSYT hg T
  have hT' : TauCeti.BoundedSSYT.weight T' = u := (weight_castBoundedSSYT hg T).trans hT
  obtain ⟨Ts, hTs⟩ := YoungDiagram.exists_boundedSSYT_decomp_rowSumFin (fun j ↦ D (g j)) T'
  let v : Fin t → Fin n → ℤ := fun j i ↦ (TauCeti.BoundedSSYT.weight (Ts j) i : ℤ)
  refine ⟨v, fun j ↦ ?_, funext fun i ↦ ?_⟩
  · have : Nonempty {S : TauCeti.BoundedSSYT n (D (g j)) //
        TauCeti.BoundedSSYT.weight S = TauCeti.BoundedSSYT.weight (Ts j)} := ⟨⟨Ts j, rfl⟩⟩
    have hw_supp :
        TauCeti.BoundedSSYT.weight (Ts j) ∈ (TauCeti.diagramSchurPoly n ℤ (D (g j))).support := by
      rw [MvPolynomial.mem_support_iff, TauCeti.coeff_diagramSchurPoly,
        ← TauCeti.BoundedSSYT.card_weight_eq]
      exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hw_newt :
        LatticePolytope.intCast (v j) ∈
          (TauCeti.diagramSchurPoly n ℤ (D (g j))).newtonPolytope := by
      convert MvPolynomial.exponentCast_mem_newtonPolytope hw_supp using 1
      ext i; simp [v, LatticePolytope.intCast_apply, MvPolynomial.exponentCast_apply]
    rw [hP_newt]
    refine MvPolynomial.newtonPolytope_mono_of_support_subset ?_ hw_newt
    rw [mlpSchurSum_eq_sum (finite_MLP_of_isLatticePolytope hP),
      MvPolynomial.support_sum_eq_biUnion_of_nonneg _ _
        (fun w _ d ↦ coeff_diagramSchurPoly_nonneg (toYoungDiagram w) d)]
    exact Finset.subset_biUnion_of_mem
      (fun w ↦ (TauCeti.diagramSchurPoly n ℤ (toYoungDiagram w)).support)
      ((finite_MLP_of_isLatticePolytope hP).mem_toFinset.mpr (hmem (g j)))
  · rw [Finset.sum_apply]
    have hi_nat : ∑ j : Fin t, TauCeti.BoundedSSYT.weight (Ts j) i = u i := by
      simpa using Finsupp.ext_iff.mp (hTs.trans hT') i
    exact (show ∑ j : Fin t, v j i = (u i : ℤ) by
      dsimp only [v]; rw [← Nat.cast_sum, hi_nat]).trans (hu_eq_z i)

/-- Two-partition (`k = 2`) specialization of `thm_IDP`: if `MLP P = {lam, μ}` and every
`dilatedTwoSchurSum lam μ n t` has Newton polytope `t • P` and SNP, then `P` has IDP. -/
theorem thm_IDP_two_partition {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hsymm : LatticePolytope.IsSymmetric P)
    {lam μ : Fin n → ℤ} (hMLP : MLP P = {lam, μ})
    (hdt : ∀ t : ℕ, 0 < t →
      (t : ℝ) • P =
        (dilatedTwoSchurSum (toYoungDiagram lam) (toYoungDiagram μ) n t).newtonPolytope ∧
      (dilatedTwoSchurSum (toYoungDiagram lam) (toYoungDiagram μ)
        n t).HasSaturatedNewtonPolytope) :
    LatticePolytope.HasIntegerDecomposition P := by
  have hrange : Set.range ![lam, μ] = MLP P := by rw [hMLP, range_fin2_eq]
  refine thm_IDP hP hsymm (conjectureSNPFor_iff.mpr
    ⟨fun j ↦ hrange ▸ Set.mem_range_self j, hrange, fun t ht ↦ ?_⟩)
  rw [toYoungDiagram_fin2, dilatedSchurSum_two_eq]
  exact hdt t ht

/-- Disproof of the parenthetical `(That is, s has SNP.)` gloss in `thm:IDP`: one-step SNP at
`t = 1` for `mlpSchurSum P` does not imply `HasIntegerDecomposition P`. -/
theorem not_thm_IDP_of_one_step_SNP :
    ¬ ∀ P : Set (Fin 3 → ℝ),
      LatticePolytope.IsLatticePolytope P →
      LatticePolytope.IsSymmetric P →
      (∀ x ∈ P, ∀ i, 0 ≤ x i) →
      (mlpSchurSum P).HasSaturatedNewtonPolytope →
      LatticePolytope.HasIntegerDecomposition P := fun h ↦
  LatticePolytope.not_hasIntegerDecomposition_evenSumTetrahedron
    (h LatticePolytope.evenSumTetrahedron
      LatticePolytope.isLatticePolytope_evenSumTetrahedron
      LatticePolytope.isSymmetric_evenSumTetrahedron
      (fun _ hx i ↦ LatticePolytope.nonneg_of_mem_evenSumTetrahedron hx i)
      hasSaturatedNewtonPolytope_mlpSchurSum_evenSumTetrahedron)

/-- If `P = f.newtonPolytope` is symmetric, `MLP P = Set.range lam`, and
`dilatedSchurSum (toYoungDiagram ∘ lam) n t` has SNP for all `t > 0`, then `P` has IDP. -/
theorem thm_IDP_of_poly_eq_newt {R : Type*} [CommSemiring R] {k n : ℕ}
    {f : MvPolynomial (Fin n) R} {P : Set (Fin n → ℝ)} (hPf : P = f.newtonPolytope)
    (hsymm : LatticePolytope.IsSymmetric P) {lam : Fin k → Fin n → ℤ}
    (hMLP : MLP P = Set.range lam)
    (hsnp : ∀ t : ℕ, 0 < t →
      (dilatedSchurSum (fun j ↦ toYoungDiagram (lam j)) n t).HasSaturatedNewtonPolytope) :
    LatticePolytope.HasIntegerDecomposition P := by
  have hP : LatticePolytope.IsLatticePolytope P := hPf ▸ isLatticePolytope_newtonPolytope f
  have hnn : ∀ x ∈ P, ∀ i, 0 ≤ x i := fun x hx i ↦
    MvPolynomial.nonneg_of_mem_newtonPolytope (hPf ▸ hx) i
  refine thm_IDP hP hsymm (conjectureSNPFor_iff.mpr
    ⟨fun j ↦ hMLP ▸ Set.mem_range_self j, hMLP.symm, fun t ht ↦
      ⟨nsmul_eq_newtonPolytope_dilatedSchurSum hP hsymm hnn hMLP.symm ht, hsnp t ht⟩⟩)

end TheoremIDP

/-! ### Part 5: Example 3.6 (explicit SSYT decomposition) -/

section Example35

private def listAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, j + 1 => listAt as j

private def rows3Entry (r0 r1 r2 : List ℕ) : ℕ → ℕ → ℕ
  | 0, j => listAt r0 j
  | 1, j => listAt r1 j
  | 2, j => listAt r2 j
  | _, _ => 0

private def fin3SSYTEntry (v : Fin 3 → ℤ) (r0 r1 r2 : List ℕ) (i j : ℕ) : ℕ :=
  if (i, j) ∈ toYoungDiagram v then rows3Entry r0 r1 r2 i j else 0

private theorem mem_toYoungDiagram_fin3 {v : Fin 3 → ℤ} (hv : IsPartitionVec v) {W i j : ℕ}
    (hW : (v 0).toNat ≤ W) (h : (i, j) ∈ toYoungDiagram v) :
    ∃ hi : i < 3, j < (v ⟨i, hi⟩).toNat ∧ j < W := by
  have hi : i < 3 :=
    (YoungDiagram.lt_colLen_zero_of_mem h).trans_le colLen_zero_toYoungDiagram_le
  have hj : j < (v ⟨i, hi⟩).toNat := by
    rw [← rowLen_toYoungDiagram hv ⟨i, hi⟩]; exact YoungDiagram.mem_iff_lt_rowLen.mp h
  exact ⟨hi, hj, hj.trans_le ((Int.toNat_le_toNat (hv.antitone (Fin.zero_le _))).trans hW)⟩

private def mkFin3SSYT {v : Fin 3 → ℤ} (hv : IsPartitionVec v) (r0 r1 r2 : List ℕ) (W : ℕ)
    (hW : (v 0).toNat ≤ W)
    (hrow : ∀ i : Fin 3, ∀ j1 j2 : Fin W, j1 < j2 → j2.1 < (v i).toNat →
      rows3Entry r0 r1 r2 i.1 j1.1 ≤ rows3Entry r0 r1 r2 i.1 j2.1)
    (hcol : ∀ i1 i2 : Fin 3, ∀ j : Fin W, i1 < i2 → j.1 < (v i2).toNat →
      rows3Entry r0 r1 r2 i1.1 j.1 < rows3Entry r0 r1 r2 i2.1 j.1) :
    SemistandardYoungTableau (toYoungDiagram v) where
  entry := fin3SSYTEntry v r0 r1 r2
  row_weak' {i j1 j2} hj h2 := by
    have h1 := (toYoungDiagram v).up_left_mem le_rfl hj.le h2
    obtain ⟨hi, hj2, hj2W⟩ := mem_toYoungDiagram_fin3 hv hW h2
    simp only [fin3SSYTEntry, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    exact hrow ⟨i, hi⟩ ⟨j1, hj.trans hj2W⟩ ⟨j2, hj2W⟩ hj hj2
  col_strict' {i1 i2 j} hi h2 := by
    have h1 := (toYoungDiagram v).up_left_mem hi.le le_rfl h2
    obtain ⟨hi2, hj, hjW⟩ := mem_toYoungDiagram_fin3 hv hW h2
    simp only [fin3SSYTEntry, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    exact hcol ⟨i1, hi.trans hi2⟩ ⟨i2, hi2⟩ ⟨j, hjW⟩ hi hj
  zeros' {_ _} hnot := by
    simp only [fin3SSYTEntry]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private theorem content_fin3SSYT_apply {v : Fin 3 → ℤ} (hv : IsPartitionVec v)
    (r0 r1 r2 : List ℕ) (T : SemistandardYoungTableau (toYoungDiagram v))
    (hT : ⇑T = fin3SSYTEntry v r0 r1 r2) (a : ℕ) :
    T.content a =
      ∑ i : Fin 3,
        ((Finset.range (v i).toNat).filter fun j ↦ rows3Entry r0 r1 r2 i.1 j = a).card := by
  classical
  rw [SemistandardYoungTableau.content_apply,
    YoungDiagram.card_filter_cells _ _ colLen_zero_toYoungDiagram_le,
    ← Fin.sum_univ_eq_sum_range _ 3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowLen_toYoungDiagram hv i]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj ↦ ?_
  have hmem : (i.1, j) ∈ toYoungDiagram v := by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_toYoungDiagram hv i]; exact hj
  rw [hT]; dsimp only [fin3SSYTEntry]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

private theorem fin3SSYT_entry_lt {v : Fin 3 → ℤ} (hv : IsPartitionVec v)
    (r0 r1 r2 : List ℕ) (W B : ℕ) (hW : (v 0).toNat ≤ W)
    (hb : ∀ i : Fin 3, ∀ j : Fin W, j.1 < (v i).toNat → rows3Entry r0 r1 r2 i.1 j.1 < B)
    (T : SemistandardYoungTableau (toYoungDiagram v)) (hT : ⇑T = fin3SSYTEntry v r0 r1 r2)
    {i c : ℕ} (hic : (i, c) ∈ toYoungDiagram v) :
    T i c < B := by
  obtain ⟨hi, hc, hcW⟩ := mem_toYoungDiagram_fin3 hv hW hic
  rw [hT]; dsimp only [fin3SSYTEntry]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hic h]
  exact hb ⟨i, hi⟩ ⟨c, hcW⟩ hc

private theorem content_eq_zero_of_lt {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {B a : ℕ} (hB : ∀ i c, (i, c) ∈ μ → T i c < B) (ha : B ≤ a) : T.content a = 0 := by
  rw [SemistandardYoungTableau.content_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx heq
  have := hB x.1 x.2 ((YoungDiagram.mem_cells x).mp hx)
  omega

private theorem hp221 : IsPartitionVec ![2, 2, 1] :=
  isPartitionVec_fin3 le_rfl (by decide) (by decide)
private theorem hp431 : IsPartitionVec ![4, 3, 1] :=
  isPartitionVec_fin3 (by decide) (by decide) (by decide)
private theorem hp220 : IsPartitionVec ![2, 2, 0] := isPartitionVec_fin3 le_rfl (by decide) le_rfl
private theorem hp872 : IsPartitionVec ![8, 7, 2] :=
  isPartitionVec_fin3 (by decide) (by decide) (by decide)

/-- Explicit semistandard Young tableau of shape `(8, 7, 2)` illustrating column-splitting
decomposition into shapes `(2, 2, 1)`, `(4, 3, 1)`, and `(2, 2, 0)`. -/
def exampleThreeTableau : SemistandardYoungTableau (toYoungDiagram ![8, 7, 2]) :=
  mkFin3SSYT hp872 [1, 1, 1, 2, 2, 3, 3, 3] [2, 2, 3, 3, 4, 4, 4] [3, 4] 8
    (by decide) (by decide) (by decide)

/-- First component semistandard Young tableau `T_λ` of shape `(2, 2, 1)` in the decomposition of
`exampleThreeTableau`. -/
def exampleThreeLamTableau : SemistandardYoungTableau (toYoungDiagram ![2, 2, 1]) :=
  mkFin3SSYT hp221 [1, 1] [2, 3] [3] 2 (by decide) (by decide) (by decide)

/-- Second component semistandard Young tableau `T_μ` of shape `(4, 3, 1)` in the decomposition of
`exampleThreeTableau`. -/
def exampleThreeMuTableau : SemistandardYoungTableau (toYoungDiagram ![4, 3, 1]) :=
  mkFin3SSYT hp431 [1, 2, 2, 3] [2, 3, 4] [4] 4 (by decide) (by decide) (by decide)

/-- Third component semistandard Young tableau `T_γ` of shape `(2, 2, 0)` in the decomposition of
`exampleThreeTableau`. -/
def exampleThreeGammaTableau : SemistandardYoungTableau (toYoungDiagram ![2, 2, 0]) :=
  mkFin3SSYT hp220 [3, 3] [4, 4] [] 2 (by decide) (by decide) (by decide)

/-- The row-wise sum of the three Young diagrams `(2, 2, 1)`, `(4, 3, 1)`, and `(2, 2, 0)` equals
`(8, 7, 2)`. -/
theorem rowSumFin_exampleThree :
    YoungDiagram.rowSumFin
        ![toYoungDiagram ![2, 2, 1], toYoungDiagram ![4, 3, 1], toYoungDiagram ![2, 2, 0]] =
      toYoungDiagram ![8, 7, 2] := by
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [YoungDiagram.rowLen_rowSumFin, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases hr : r < 3
  · rw [rowLen_toYoungDiagram hp221 ⟨r, hr⟩, rowLen_toYoungDiagram hp431 ⟨r, hr⟩,
      rowLen_toYoungDiagram hp220 ⟨r, hr⟩, rowLen_toYoungDiagram hp872 ⟨r, hr⟩]
    rcases r with _ | _ | _ | r <;> first | rfl | omega
  · have hle : 3 ≤ r := Nat.not_lt.mp hr
    simp only [YoungDiagram.rowLen_eq_zero_of_colLen_le (colLen_zero_toYoungDiagram_le.trans hle)]

/-- The explicit component tableaux `T_λ`, `T_μ`, and `T_γ` have contents summing to the content of
`exampleThreeTableau`. -/
theorem content_exampleThree_decomp :
    exampleThreeLamTableau.content + exampleThreeMuTableau.content +
        exampleThreeGammaTableau.content =
      exampleThreeTableau.content := by
  ext a
  rw [Finsupp.add_apply, Finsupp.add_apply]
  by_cases ha : a < 5
  · rw [content_fin3SSYT_apply hp221 [1, 1] [2, 3] [3] _ rfl,
      content_fin3SSYT_apply hp431 [1, 2, 2, 3] [2, 3, 4] [4] _ rfl,
      content_fin3SSYT_apply hp220 [3, 3] [4, 4] [] _ rfl,
      content_fin3SSYT_apply hp872 [1, 1, 1, 2, 2, 3, 3, 3] [2, 2, 3, 3, 4, 4, 4] [3, 4] _ rfl]
    rcases a with _ | _ | _ | _ | _ | a <;> first | decide | omega
  · have h5 : 5 ≤ a := Nat.not_lt.mp ha
    rw [content_eq_zero_of_lt _ (fun _ _ h ↦
        fin3SSYT_entry_lt hp221 [1, 1] [2, 3] [3] 2 5 (by decide) (by decide) _ rfl h) h5,
      content_eq_zero_of_lt _ (fun _ _ h ↦
        fin3SSYT_entry_lt hp431 [1, 2, 2, 3] [2, 3, 4] [4] 4 5
          (by decide) (by decide) _ rfl h) h5,
      content_eq_zero_of_lt _ (fun _ _ h ↦
        fin3SSYT_entry_lt hp220 [3, 3] [4, 4] [] 2 5 (by decide) (by decide) _ rfl h) h5,
      content_eq_zero_of_lt _ (fun _ _ h ↦
        fin3SSYT_entry_lt hp872 [1, 1, 1, 2, 2, 3, 3, 3] [2, 2, 3, 3, 4, 4, 4] [3, 4] 8 5
          (by decide) (by decide) _ rfl h) h5]

/-- Bounded lift of `exampleThreeTableau` to `TauCeti.BoundedSSYT 5` on the row-sum diagram
`rowSumFin ![toYoungDiagram ![2, 2, 1], toYoungDiagram ![4, 3, 1], toYoungDiagram ![2, 2, 0]]`. -/
def exampleThreeBoundedTableau :
    TauCeti.BoundedSSYT 5
      (YoungDiagram.rowSumFin
        ![toYoungDiagram ![2, 2, 1], toYoungDiagram ![4, 3, 1], toYoungDiagram ![2, 2, 0]]) :=
  castBoundedSSYT rowSumFin_exampleThree.symm
    ⟨exampleThreeTableau, fun _ _ hic ↦
      fin3SSYT_entry_lt hp872 [1, 1, 1, 2, 2, 3, 3, 3] [2, 2, 3, 3, 4, 4, 4] [3, 4] 8 5
        (by decide) (by decide) exampleThreeTableau rfl hic⟩

/-- Witnessing `YoungDiagram.exists_boundedSSYT_decomp_rowSumFin` on `exampleThreeBoundedTableau`.
-/
theorem exampleThree_boundedSSYT_decomp :
    ∃ Ts : ∀ j : Fin 3,
      TauCeti.BoundedSSYT 5
        (![toYoungDiagram ![2, 2, 1], toYoungDiagram ![4, 3, 1],
          toYoungDiagram ![2, 2, 0]] j),
      ∑ j, TauCeti.BoundedSSYT.weight (Ts j) =
        TauCeti.BoundedSSYT.weight exampleThreeBoundedTableau :=
  YoungDiagram.exists_boundedSSYT_decomp_rowSumFin _ exampleThreeBoundedTableau

end Example35

end

end Papers.arxiv_2501_04191
