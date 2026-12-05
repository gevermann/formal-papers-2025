module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2510_02473.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symbolic Proof Background: Matrix-Tree Theorem and Determinant Sum Lemma

Formalizes the matrix-tree and determinant-perturbation half of Section 2 (`\label{s:background}`,
lines 272–402) of Sawczuk and Gnang, *Two Proofs of the Hamiltonian Cycle Identity*
(`arXiv:2510.02473v1`), under standard Lean axioms:

1. **Tutte's Directed Matrix-Tree Theorem (TDMTT)** on rooted functional trees (`treePoly`),
   deduced from `DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum` on
   `completeDirectedMultigraph ι`, together with the explicit `Fin 3` illustration
   (`treePoly_fin_three_example`).
2. **Determinant Sum Lemma** (`determinant_sum_lemma`) and its principal-minor generalization
   (`principalMinor_add_diagonal`) via `Matrix.det_add_diagonal` and
   `Matrix.det_submatrix_diagonal`.

## Main declarations

- `Papers.arxiv_2510_02473.completeDirectedMultigraph`,
  `Papers.arxiv_2510_02473.outLaplacianMatrix_completeDirectedMultigraph`,
  `Papers.arxiv_2510_02473.completeArborescenceEquivFunctionalTree`,
  `Papers.arxiv_2510_02473.treePoly_rooted_eq_det_submatrix`,
  `Papers.arxiv_2510_02473.tutte_directed_matrix_tree_theorem`,
  `Papers.arxiv_2510_02473.treePoly_fin_three_example`
- `Papers.arxiv_2510_02473.principalMinor_diagonal`,
  `Papers.arxiv_2510_02473.principalMinor_mul_diagonal`,
  `Papers.arxiv_2510_02473.determinant_sum_lemma`,
  `Papers.arxiv_2510_02473.principalMinor_add_diagonal`

## Source correspondence

Corresponds to `main.tex` (lines 272–402):
- Theorem (`main.tex:274–279`, TDMTT): `treePoly_rooted_eq_det_submatrix`,
  `tutte_directed_matrix_tree_theorem`
- Example (`main.tex:281–340`, `n = 3` TDMTT): `treePoly_fin_three_example`
- Lemma (`main.tex:344–402`, Determinant Sum Lemma): `determinant_sum_lemma`,
  `principalMinor_add_diagonal`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset
open scoped Matrix

/-! ### Tutte's Directed Matrix-Tree Theorem on Functional Trees -/

section TDMTT

variable {ι R : Type*}

/-- The complete directed multigraph on `ι` (including all self-loops), with edge set `ι × ι`,
`src := Prod.fst`, and `tgt := Prod.snd`. -/
def completeDirectedMultigraph (ι : Type*) : DirectedMultigraph ι (ι × ι) where
  src := Prod.fst
  tgt := Prod.snd

/-- Definitional expansion of `completeDirectedMultigraph`. -/
theorem completeDirectedMultigraph_def (ι : Type*) :
    completeDirectedMultigraph ι = ⟨Prod.fst, Prod.snd⟩ := by rfl

/-- The source of an edge `e : ι × ι` in `completeDirectedMultigraph ι` is `e.1`. -/
@[simp, grind =]
theorem completeDirectedMultigraph_src (ι : Type*) (e : ι × ι) :
    (completeDirectedMultigraph ι).src e = e.1 := by rfl

/-- The target of an edge `e : ι × ι` in `completeDirectedMultigraph ι` is `e.2`. -/
@[simp, grind =]
theorem completeDirectedMultigraph_tgt (ι : Type*) (e : ι × ι) :
    (completeDirectedMultigraph ι).tgt e = e.2 := by rfl

/-- The outgoing edges from vertex `u` in `completeDirectedMultigraph ι` are the pairs
`(u, v)` for `v : ι`. -/
theorem outEdges_completeDirectedMultigraph [Fintype ι] [DecidableEq ι] (u : ι) :
    (completeDirectedMultigraph ι).outEdges u =
      Finset.univ.map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
  ext e
  simp only [DirectedMultigraph.mem_outEdges, completeDirectedMultigraph_src, Finset.mem_map,
    Finset.mem_univ, true_and]
  change e.1 = u ↔ ∃ v : ι, (u, v) = e
  exact ⟨fun h ↦ ⟨e.2, Prod.ext h.symm rfl⟩, fun ⟨v, hv⟩ ↦ (congrArg Prod.fst hv).symm⟩

/-- The outgoing Laplacian of `completeDirectedMultigraph ι` weighted by the entries of `A`
equals `Matrix.diagonal (A *ᵥ 1) - A`. -/
theorem outLaplacianMatrix_completeDirectedMultigraph [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    (completeDirectedMultigraph ι).outLaplacianMatrix (fun e : ι × ι ↦ A e.1 e.2) =
      Matrix.diagonal (A *ᵥ 1) - A := by
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  have hout :
      (∑ e ∈ (completeDirectedMultigraph ι).outEdges u, A e.1 e.2) = (A *ᵥ 1) u := by
    rw [outEdges_completeDirectedMultigraph, Finset.sum_map]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    rfl
  have hfilt :
      ((completeDirectedMultigraph ι).outEdges u).filter
        (fun e ↦ (completeDirectedMultigraph ι).tgt e = v) = {(u, v)} := by
    ext e
    simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, completeDirectedMultigraph_src,
      completeDirectedMultigraph_tgt, Finset.mem_singleton, Prod.ext_iff]
  rw [hout, hfilt, Finset.sum_singleton]

private lemma reachesIn_complete_of_iterate [Fintype ι] [DecidableEq ι] {r : ι} {f : ι → ι}
    (v : ι) :
    ∀ k : ℕ, (f^[k]) v = r →
      (completeDirectedMultigraph ι).ReachesIn
        ((Finset.univ.erase r).image fun x ↦ (x, f x)) v r
  | 0, hk => by
    rw [Function.iterate_zero_apply] at hk
    subst hk
    exact DirectedMultigraph.ReachesIn.refl _ _ _
  | k + 1, hk => by
    rw [Function.iterate_succ_apply] at hk
    by_cases hvr : v = r
    · subst hvr
      exact DirectedMultigraph.ReachesIn.refl _ _ _
    · have ih := reachesIn_complete_of_iterate (f v) k hk
      have hmem : (v, f v) ∈ (Finset.univ.erase r).image fun x ↦ (x, f x) :=
        Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩, rfl⟩
      exact (DirectedMultigraph.ReachesIn.single hmem).trans ih

private lemma isInArborescence_image_of_isFunctionalTreeRootedAt [Fintype ι] [DecidableEq ι]
    {r : ι} {f : ι → ι} (hf : IsFunctionalTreeRootedAt r f) :
    (completeDirectedMultigraph ι).IsInArborescence r
      ((Finset.univ.erase r).image fun v ↦ (v, f v)) := by
  rw [DirectedMultigraph.isInArborescence_def]
  have hf' := (isFunctionalTreeRootedAt_iff r f).mp hf
  refine ⟨fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      exact (Finset.mem_erase.mp hv).1,
    fun v hv ↦ ⟨(v, f v),
      ⟨Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, rfl⟩, rfl⟩,
      fun e ⟨he, hsrc⟩ ↦ by
        rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩; subst hsrc; rfl⟩,
    fun v ↦ let ⟨k, hk⟩ := hf'.2 v; reachesIn_complete_of_iterate v k hk⟩

/-- Equivalence between `r`-rooted in-arborescences in `completeDirectedMultigraph ι` and
functional trees rooted at `r`. -/
noncomputable def completeArborescenceEquivFunctionalTree [Fintype ι] [DecidableEq ι] (r : ι) :
    {T : Finset (ι × ι) // (completeDirectedMultigraph ι).IsInArborescence r T} ≃
      {f : ι → ι // IsFunctionalTreeRootedAt r f} where
  toFun T :=
    let φ := ((completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice r T).1
    ⟨fun v ↦ if hv : v = r then r else (φ ⟨v, hv⟩).2, by
      classical
      rw [isFunctionalTreeRootedAt_iff]
      refine ⟨dite_eq_left_iff.mpr fun h ↦ absurd rfl h, fun v ↦ ?_⟩
      by_cases hv : v = r
      · exact ⟨0, by simp [hv]⟩
      · have hreach :=
          ((completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice r T).2.2 ⟨v, hv⟩
        have hiter : ∀ {x : ι},
            Relation.ReflTransGen
              (fun a b ↦ ∃ ha : a ≠ r, (completeDirectedMultigraph ι).tgt (φ ⟨a, ha⟩) = b)
              x r →
            ∃ k : ℕ, ((fun u ↦ if hu : u = r then r else (φ ⟨u, hu⟩).2)^[k]) x = r := by
          intro x hx
          induction hx using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨0, rfl⟩
          | @head a b hab _ ih =>
            obtain ⟨ha, rfl⟩ := hab; obtain ⟨k, hk⟩ := ih
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [ha] using hk⟩
        exact hiter hreach⟩
  invFun f :=
    ⟨(Finset.univ.erase r).image fun v ↦ (v, f.1 v),
      isInArborescence_image_of_isFunctionalTreeRootedAt f.2⟩
  left_inv T := by
    apply Subtype.ext; ext e
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hsrc :=
        (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_src r T ⟨v, hv⟩
      have hmem :=
        (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_mem r T ⟨v, hv⟩
      have heq :
          (v, if h : v = r then r else
            (((completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice r T).1
              ⟨v, h⟩).2) =
            ((completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice r T).1 ⟨v, hv⟩ := by
        simp only [hv, ↓reduceDIte]; exact Prod.ext hsrc.symm rfl
      exact heq ▸ hmem
    · intro he
      have hne : e.1 ≠ r := T.2.1 e he
      have hmem :=
        (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_mem r T ⟨e.1, hne⟩
      have hsrc :=
        (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_src r T ⟨e.1, hne⟩
      have huniq := (T.2.2.1 e.1 hne).unique ⟨hmem, hsrc⟩ ⟨he, rfl⟩
      exact ⟨e.1, hne, by simp only [hne, ↓reduceDIte, congrArg Prod.snd huniq]⟩
  right_inv f := by
    apply Subtype.ext; funext v
    have hf := (isFunctionalTreeRootedAt_iff r f.1).mp f.2
    dsimp only
    by_cases hv : v = r
    · subst hv; simp [hf.1]
    · simp only [hv, ↓reduceDIte]
      let T0 : {T : Finset (ι × ι) // (completeDirectedMultigraph ι).IsInArborescence r T} :=
        ⟨(Finset.univ.erase r).image fun u ↦ (u, f.1 u),
          isInArborescence_image_of_isFunctionalTreeRootedAt f.2⟩
      have hmem := (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_mem r
        T0 ⟨v, hv⟩
      have hsrc := (completeDirectedMultigraph ι).inArborescenceEquivAcyclicChoice_apply_src r
        T0 ⟨v, hv⟩
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      have hwv : w = v := (congrArg Prod.fst hw).trans hsrc
      subst hwv; exact congrArg Prod.snd hw.symm

/-- Value of `(completeArborescenceEquivFunctionalTree r T).1` at `r` is `r`. -/
@[simp]
theorem completeArborescenceEquivFunctionalTree_apply_root [Fintype ι] [DecidableEq ι] (r : ι)
    (T : {T : Finset (ι × ι) // (completeDirectedMultigraph ι).IsInArborescence r T}) :
    (completeArborescenceEquivFunctionalTree r T).1 r = r :=
  ((isFunctionalTreeRootedAt_iff r _).mp (completeArborescenceEquivFunctionalTree r T).2).1

/-- Underlying edge finset of `(completeArborescenceEquivFunctionalTree r).symm f`. -/
@[simp]
theorem completeArborescenceEquivFunctionalTree_symm_coe [Fintype ι] [DecidableEq ι] (r : ι)
    (f : {f : ι → ι // IsFunctionalTreeRootedAt r f}) :
    ((completeArborescenceEquivFunctionalTree r).symm f).1 =
      (Finset.univ.erase r).image fun v ↦ (v, f.1 v) := by rfl

/-- Weight compatibility between an `r`-rooted in-arborescence `T` in
`completeDirectedMultigraph ι` and its corresponding functional tree. -/
theorem prod_completeArborescenceEquivFunctionalTree [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) (r : ι)
    (T : {T : Finset (ι × ι) // (completeDirectedMultigraph ι).IsInArborescence r T}) :
    A r r * ∏ e ∈ T.1, A e.1 e.2 =
      edgeWeight A (completeArborescenceEquivFunctionalTree r T).1 := by
  let f := completeArborescenceEquivFunctionalTree r T
  have hT : T.1 = (Finset.univ.erase r).image fun v ↦ (v, f.1 v) := by
    rw [← completeArborescenceEquivFunctionalTree_symm_coe r f]
    have hinv := (completeArborescenceEquivFunctionalTree r).symm_apply_apply T
    exact congrArg Subtype.val hinv.symm
  have hinj : Set.InjOn (fun v : ι ↦ (v, f.1 v)) (Finset.univ.erase r : Set ι) :=
    fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [hT, Finset.prod_image hinj, edgeWeight_def,
    ← Finset.mul_prod_erase Finset.univ (fun v ↦ A v (f.1 v)) (Finset.mem_univ r),
    completeArborescenceEquivFunctionalTree_apply_root]

/-- **Tutte's Directed Matrix-Tree Theorem** for a single root `r` on `functionalTreeRootedSet r`:
`∑ f ∈ functionalTreeRootedSet r, edgeWeight A f =`
`A r r * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({r}ᶜ)`. -/
theorem treePoly_rooted_eq_det_submatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    ∑ f ∈ functionalTreeRootedSet r, edgeWeight A f =
      A r r * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({r}ᶜ) := by
  classical
  let e : {v : ι // v ≠ r} ≃ ↥({r}ᶜ : Finset ι) :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr v.2)⟩
      invFun := fun x ↦ ⟨x.1, Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hminor :
      (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({r}ᶜ) =
        (completeDirectedMultigraph ι).arborescenceWeightSum (fun e : ι × ι ↦ A e.1 e.2) r := by
    rw [← outLaplacianMatrix_completeDirectedMultigraph, Matrix.principalMinor_def,
      ← Matrix.det_submatrix_equiv_self e]
    change (((completeDirectedMultigraph ι).outLaplacianMatrix
      (fun p : ι × ι ↦ A p.1 p.2)).submatrix Subtype.val Subtype.val).det = _
    exact (completeDirectedMultigraph ι).det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum
      (fun p : ι × ι ↦ A p.1 p.2) r
  rw [hminor, DirectedMultigraph.arborescenceWeightSum_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij
    (fun T hT ↦ (completeArborescenceEquivFunctionalTree r ⟨T, (Finset.mem_filter.mp hT).2⟩).1)
    (fun T hT ↦ mem_functionalTreeRootedSet_iff.mpr
      (completeArborescenceEquivFunctionalTree r ⟨T, (Finset.mem_filter.mp hT).2⟩).2)
    (fun T₁ hT₁ T₂ hT₂ heq ↦ congrArg Subtype.val
      ((completeArborescenceEquivFunctionalTree r).injective (Subtype.ext heq)))
    (fun f hf ↦ by
      let T := (completeArborescenceEquivFunctionalTree r).symm
        ⟨f, mem_functionalTreeRootedSet_iff.mp hf⟩
      exact ⟨T.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩, congrArg Subtype.val
        ((completeArborescenceEquivFunctionalTree r).apply_symm_apply
          ⟨f, mem_functionalTreeRootedSet_iff.mp hf⟩)⟩)
    (fun T hT ↦
      prod_completeArborescenceEquivFunctionalTree A r ⟨T, (Finset.mem_filter.mp hT).2⟩)

/-- **Tutte's Directed Matrix-Tree Theorem (TDMTT)** (`main.tex:274–279`):
`treePoly A = ∑ r : ι, A r r * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({r}ᶜ)`. -/
theorem tutte_directed_matrix_tree_theorem [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    treePoly A =
      ∑ r : ι, A r r * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({r}ᶜ) := by
  rw [treePoly_eq_sum_roots]
  exact Finset.sum_congr rfl fun r _ ↦ treePoly_rooted_eq_det_submatrix A r

private lemma principalMinor_compl_fin_three [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (k i j : Fin 3) (hi : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    M.principalMinor ({k}ᶜ) = M i i * M j j - M i j * M j i := by
  let e : Fin 2 ≃ ↥({k}ᶜ : Finset (Fin 3)) :=
    { toFun := ![⟨i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hik)⟩,
        ⟨j, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hjk)⟩]
      invFun := fun x ↦ if x.1 = i then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hi.ne.symm]
      right_inv := fun x ↦ by
        have hx : x.1 ≠ k := Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)
        have hdisj : x.1 = i ∨ x.1 = j := by omega
        rcases hdisj with h | h
        · exact Subtype.ext (by simp [h])
        · exact Subtype.ext (by simp [h, hi.ne.symm]) }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp [e]

/-- Explicit `n = 3` illustration of Tutte's Directed Matrix-Tree Theorem (`main.tex:281–340`). -/
theorem treePoly_fin_three_example [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    treePoly A =
      A 0 0 * A 1 0 * A 2 0 + A 0 0 * A 1 0 * A 2 1 + A 0 0 * A 1 2 * A 2 0 +
        A 1 1 * A 0 1 * A 2 0 + A 1 1 * A 0 1 * A 2 1 + A 1 1 * A 0 2 * A 2 1 +
        A 2 2 * A 0 1 * A 1 2 + A 2 2 * A 0 2 * A 1 0 + A 2 2 * A 0 2 * A 1 2 := by
  rw [tutte_directed_matrix_tree_theorem, Fin.sum_univ_three,
    principalMinor_compl_fin_three _ 0 1 2 (by decide) (by decide) (by decide),
    principalMinor_compl_fin_three _ 1 0 2 (by decide) (by decide) (by decide),
    principalMinor_compl_fin_three _ 2 0 1 (by decide) (by decide) (by decide)]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.one_apply, mul_one]
  norm_num
  ring

end TDMTT

/-! ### Determinant Sum Lemma -/

section DeterminantSum

variable {ι R : Type*}

/-- The principal minor of `Matrix.diagonal x` on `S` equals `∏ i ∈ S, x i`. -/
theorem principalMinor_diagonal [DecidableEq ι] [CommRing R] (x : ι → R) (S : Finset ι) :
    (Matrix.diagonal x).principalMinor S = ∏ i ∈ S, x i := by
  rw [Matrix.principalMinor_def, Matrix.det_submatrix_diagonal x Subtype.val_injective,
    Finset.prod_coe_sort S x]

/-- Right-multiplying `A` by `Matrix.diagonal x` scales the `S`-principal minor by
`∏ i ∈ S, x i`. -/
theorem principalMinor_mul_diagonal [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) (S : Finset ι) :
    (A * Matrix.diagonal x).principalMinor S = A.principalMinor S * ∏ i ∈ S, x i := by
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  have hsub :
      (A * Matrix.diagonal x).submatrix (Subtype.val : ↥S → ι) Subtype.val =
        Matrix.of fun i j : ↥S ↦ x j.1 * (A.submatrix Subtype.val Subtype.val) i j := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  rw [hsub, Matrix.det_mul_row (fun j : ↥S ↦ x j.1) (A.submatrix Subtype.val Subtype.val),
    Finset.prod_coe_sort S x, mul_comm]

/-- **Determinant Sum Lemma** (`main.tex:344–402`):
`(A + Matrix.diagonal x).det =`
`∑ S : Finset ι, A.principalMinor S * (Matrix.diagonal x).principalMinor Sᶜ`. -/
theorem determinant_sum_lemma [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) :
    (A + Matrix.diagonal x).det =
      ∑ S : Finset ι, A.principalMinor S * (Matrix.diagonal x).principalMinor Sᶜ := by
  rw [Matrix.det_add_diagonal]
  refine Finset.sum_bij (fun S _ ↦ Sᶜ) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ compl_inj_iff.mp h) (fun T _ ↦ ⟨Tᶜ, Finset.mem_univ _, compl_compl T⟩)
    (fun S _ ↦ ?_)
  simp only [compl_compl, principalMinor_diagonal, mul_comm]

/-- Principal-minor generalization of the Determinant Sum Lemma:
`(A + Matrix.diagonal x).principalMinor U =`
`∑ S ∈ U.powerset, A.principalMinor S * (Matrix.diagonal x).principalMinor (U \ S)`. -/
theorem principalMinor_add_diagonal [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (x : ι → R) (U : Finset ι) :
    (A + Matrix.diagonal x).principalMinor U =
      ∑ S ∈ U.powerset, A.principalMinor S * (Matrix.diagonal x).principalMinor (U \ S) := by
  rw [Matrix.principalMinor_def]
  have hsub :
      (A + Matrix.diagonal x).submatrix (Subtype.val : ↥U → ι) Subtype.val =
        A.submatrix Subtype.val Subtype.val + Matrix.diagonal (fun u : ↥U ↦ x u.1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.det_add_diagonal]
  let emb : ↥U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_bij (fun T _ ↦ Tᶜ.map emb)
    (fun T _ ↦ Finset.mem_powerset.mpr fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨u, _, rfl⟩; exact u.2)
    (fun T₁ _ T₂ _ h ↦ compl_inj_iff.mp (Finset.map_inj.mp h))
    (fun S hS ↦ by
      refine ⟨(Finset.univ.filter fun u : ↥U ↦ u.1 ∈ S)ᶜ, Finset.mem_univ _, ?_⟩
      ext z
      simp only [compl_compl, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu,
        fun hzS ↦ ⟨⟨z, Finset.mem_powerset.mp hS hzS⟩, hzS, rfl⟩⟩)
    (fun T _ ↦ ?_)
  have hminor :
      (A.submatrix (Subtype.val : ↥U → ι) Subtype.val).principalMinor Tᶜ =
        A.principalMinor (Tᶜ.map emb) :=
    Matrix.principalMinor_submatrix A emb Tᶜ
  have hsdiff : U \ Tᶜ.map emb = T.map emb := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_compl, emb,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    exact ⟨fun ⟨hzU, hnot⟩ ↦ ⟨⟨z, hzU⟩, by by_contra hzT; exact hnot ⟨z, hzU⟩ hzT rfl, rfl⟩,
      fun ⟨u, hu, h⟩ ↦ h ▸ ⟨u.2, fun v hv heq ↦ hv ((Subtype.ext heq : v = u) ▸ hu)⟩⟩
  rw [hminor, hsdiff, principalMinor_diagonal, Finset.prod_map]
  exact mul_comm _ _

end DeterminantSum

end Papers.arxiv_2510_02473
