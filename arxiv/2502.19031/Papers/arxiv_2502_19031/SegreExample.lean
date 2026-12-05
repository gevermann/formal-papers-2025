module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.Counting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Segre Embedding $\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$ Markov Basis Counts

This module formalizes the $7 \times 27$ Segre configuration matrix $A''$ of
$\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$ from Section 1.1 of Clarke and Milner
(`arXiv:2502.19031v1`) and proves all three Macaulay2 enumeration results (`o11`, `o12`, `o13`)
under standard Lean axioms:

1. **Column-reindexing invariance**: reindexing the columns of any configuration matrix along a
   bijection `σ : ι₁ ≃ ι₂` induces isomorphisms on all fiber graphs and preserves
   `generatingFiberFinset`, `fiberMarkovFactor`, `countMarkov`, `(indispensableSet k _).ncard`,
   `(universalMarkovFinset _).card`, and `(universalMarkovBasis k _).ncard`.
2. **Segre configuration matrix (`segreMatrix`) and cube model (`segreCubeMatrix`)**: explicit
   definition of the $7 \times 27$ matrix $A''$, row-by-row verification against lines 173--181 of
   `main.tex`, column bijection `segreColEquiv : Fin 27 ≃ Fin 3 × Fin 3 × Fin 3`, and proof of
   `IsConfigMatrix segreMatrix`.
3. **Marginal characterization and degree-2 generation**: characterization of fibers on
   `Fin 3 × Fin 3 × Fin 3` by total degree and the three 1D marginals, connectivity of all fibers
   under degree-2 coordinate-swap moves by induction on total degree, and deduction that every
   generating fiber has degree $t_0 = 2$.
4. **Exact fiber classification and headline counts**: classification of all $6^3 = 216$ degree-2
   fibers indexed by `Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)` into singleton fibers ($108$),
   2-element disconnected fibers ($81$, contributing $81$ indispensable pairs), and 4-element
   disconnected subcube-diagonal fibers ($27$, each contributing factor $4^{4-2} = 16$ to
   `countMarkov` and $\binom{4}{2} = 6$ pairs to `universalMarkovBasis`), establishing:
   - `countMarkov isConfigMatrix_segreMatrix = 324518553658426726783156020576256` ($= 16^{27}$),
   - `(indispensableSet k segreMatrix).ncard = 81`,
   - `(universalMarkovFinset isConfigMatrix_segreMatrix).card = 243` and
     `(universalMarkovBasis k segreMatrix).ncard = 243`.

## Main declarations

* `Papers.arxiv_2502_19031.segreMatrix`, `Papers.arxiv_2502_19031.segreCubeMatrix`,
  `Papers.arxiv_2502_19031.segreColEquiv`, `Papers.arxiv_2502_19031.segreMatrix_eq_submatrix`
* `Papers.arxiv_2502_19031.segreMatrix_row0` .. `Papers.arxiv_2502_19031.segreMatrix_row6`
* `Papers.arxiv_2502_19031.isConfigMatrix_segreCubeMatrix`,
  `Papers.arxiv_2502_19031.isConfigMatrix_segreMatrix`
* `Papers.arxiv_2502_19031.countMarkov_segreMatrix`
* `Papers.arxiv_2502_19031.ncard_indispensableSet_segreMatrix`
* `Papers.arxiv_2502_19031.card_universalMarkovFinset_segreMatrix`,
  `Papers.arxiv_2502_19031.ncard_universalMarkovBasis_segreMatrix`

## Source correspondence

* `main.tex` (`arXiv:2502.19031v1`), Section 1.1 (lines 171--208):
  the $7 \times 27$ Segre matrix $A''$ (`segreMatrix`, `segreMatrix_row0`--`segreMatrix_row6`),
  `countMarkov A'' = 324518553658426726783156020576256` (`o11`, `countMarkov_segreMatrix`),
  `|S(A'')| = 81` (`o12`, `ncard_indispensableSet_segreMatrix`), and `|U(A'')| = 243` (`o13`,
  `card_universalMarkovFinset_segreMatrix`, `ncard_universalMarkovBasis_segreMatrix`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

/-! ### 1. Column-Reindexing Invariance of Fiber Graphs and Markov Basis Counts -/

section ColumnReindex

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private lemma configMul_submatrix_id (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂) (u : ι₁ →₀ ℕ) :
    configMul (A.submatrix id σ) u = configMul A (Finsupp.equivCongrLeft σ u) := by
  ext r
  rw [configMul_def, configMul_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Fintype.sum_equiv σ (fun j ↦ A.submatrix id σ r j * (u j : ℤ))
    (fun j' ↦ A r j' * ((Finsupp.equivCongrLeft σ u) j' : ℤ)) fun j ↦ ?_
  simp [Matrix.submatrix_apply, Finsupp.equivCongrLeft_apply]

private lemma isConfigMatrix_submatrix_id {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) : IsConfigMatrix (A.submatrix id σ) := by
  rw [isConfigMatrix_def] at hA ⊢
  intro u hu
  let u' : ι₂ → ℕ := u ∘ σ.symm
  have hmul : A.mulVec (fun j' ↦ (u' j' : ℤ)) = 0 := by
    ext r
    rw [← hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, u', Function.comp_apply]
    exact Fintype.sum_equiv σ.symm (fun j' ↦ A r j' * (u (σ.symm j') : ℤ))
      (fun j ↦ A r (σ j) * (u j : ℤ)) fun j' ↦ by simp
  have hu'0 : u' = 0 := hA u' hmul
  ext j
  have hj := congr_fun hu'0 (σ j)
  simpa [u'] using hj

omit [Fintype ι₁] [Fintype ι₂] in
private lemma affineSemigroup_submatrix_id (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂) :
    affineSemigroup (A.submatrix id σ) = affineSemigroup A := by
  rw [affineSemigroup_def, affineSemigroup_def]
  congr 1
  ext col
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, by ext r; simp [configCols_apply]⟩
  · rintro ⟨j', rfl⟩
    exact ⟨σ.symm j', by ext r; simp [configCols_apply]⟩

private noncomputable def fiberSetEquivSubmatrix (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    fiberSet (A.submatrix id σ) t ≃ fiberSet A t where
  toFun x := ⟨Finsupp.equivCongrLeft σ x.1, by
    rw [mem_fiberSet_iff, ← configMul_submatrix_id]
    exact mem_fiberSet_iff.mp x.2⟩
  invFun y := ⟨(Finsupp.equivCongrLeft σ).symm y.1, by
    rw [mem_fiberSet_iff, configMul_submatrix_id, (Finsupp.equivCongrLeft σ).apply_symm_apply]
    exact mem_fiberSet_iff.mp y.2⟩
  left_inv x := Subtype.ext ((Finsupp.equivCongrLeft σ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((Finsupp.equivCongrLeft σ).apply_symm_apply y.1)

private lemma card_fiberFinset_submatrix_id {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    (fiberFinset (isConfigMatrix_submatrix_id hA σ) t).card = (fiberFinset hA t).card := by
  have heq : fiberFinset hA t =
      (fiberFinset (isConfigMatrix_submatrix_id hA σ) t).map
        (Finsupp.equivCongrLeft σ).toEmbedding := by
    ext v
    simp only [Finset.mem_map_equiv, mem_fiberFinset_iff, configMul_submatrix_id,
      (Finsupp.equivCongrLeft σ).apply_symm_apply]
  rw [heq, Finset.card_map]

private noncomputable def fiberGraphIsoSubmatrix (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    fiberGraph (A.submatrix id σ) t ≃g fiberGraph A t where
  toEquiv := fiberSetEquivSubmatrix A σ t
  map_rel_iff' := by
    intro x y
    rw [fiberGraph_adj, fiberGraph_adj]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨j', hjx, hjy⟩
      refine ⟨σ.symm j', ?_, ?_⟩
      · simpa [fiberSetEquivSubmatrix, Finsupp.equivCongrLeft_apply] using hjx
      · simpa [fiberSetEquivSubmatrix, Finsupp.equivCongrLeft_apply] using hjy
    · rintro ⟨j, hjx, hjy⟩
      refine ⟨σ j, ?_, ?_⟩
      · simpa [fiberSetEquivSubmatrix, Finsupp.equivCongrLeft_apply] using hjx
      · simpa [fiberSetEquivSubmatrix, Finsupp.equivCongrLeft_apply] using hjy

private lemma fiberGraph_connected_submatrix_iff (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    (fiberGraph (A.submatrix id σ) t).Connected ↔ (fiberGraph A t).Connected := by
  let iso := fiberGraphIsoSubmatrix A σ t
  constructor
  · intro hconn
    have _ : Nonempty (fiberSet A t) := Nonempty.map iso hconn.nonempty
    exact ⟨fun u v ↦ by
      have hreach := (hconn (iso.symm u) (iso.symm v)).map iso.toHom
      simpa using hreach⟩
  · intro hconn
    have _ : Nonempty (fiberSet (A.submatrix id σ) t) :=
      Nonempty.map iso.symm hconn.nonempty
    exact ⟨fun u v ↦ by
      have hreach := (hconn (iso u) (iso v)).map iso.symm.toHom
      simpa using hreach⟩

private lemma generatingFiberFinset_submatrix_id {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) :
    generatingFiberFinset (isConfigMatrix_submatrix_id hA σ) = generatingFiberFinset hA := by
  ext t
  rw [mem_generatingFiberFinset_iff, mem_generatingFiberFinset_iff,
    affineSemigroup_submatrix_id, fiberGraph_connected_submatrix_iff]

private noncomputable def connectedComponentEquivSubmatrix (A : Matrix κ ι₂ ℤ) (σ : ι₁ ≃ ι₂)
    (t : κ → ℤ) :
    (fiberGraph (A.submatrix id σ) t).ConnectedComponent ≃
      (fiberGraph A t).ConnectedComponent where
  toFun := Quot.lift
    (fun x ↦ (fiberGraph A t).connectedComponentMk (fiberGraphIsoSubmatrix A σ t x))
    (fun _ _ hxy ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (hxy.map (fiberGraphIsoSubmatrix A σ t).toHom))
  invFun := Quot.lift
    (fun y ↦ (fiberGraph (A.submatrix id σ) t).connectedComponentMk
      ((fiberGraphIsoSubmatrix A σ t).symm y))
    (fun _ _ hxy ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (hxy.map (fiberGraphIsoSubmatrix A σ t).symm.toHom))
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quot.mk_surjective c
    change (fiberGraph (A.submatrix id σ) t).connectedComponentMk
      ((fiberGraphIsoSubmatrix A σ t).symm (fiberGraphIsoSubmatrix A σ t x)) =
      (fiberGraph (A.submatrix id σ) t).connectedComponentMk x
    rw [(fiberGraphIsoSubmatrix A σ t).symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective c
    change (fiberGraph A t).connectedComponentMk
      (fiberGraphIsoSubmatrix A σ t ((fiberGraphIsoSubmatrix A σ t).symm y)) =
      (fiberGraph A t).connectedComponentMk y
    rw [(fiberGraphIsoSubmatrix A σ t).apply_symm_apply]

private noncomputable def fiberCompEquivSubmatrix {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    FiberComp (isConfigMatrix_submatrix_id hA σ) t ≃ FiberComp hA t where
  toFun c := ⟨connectedComponentEquivSubmatrix A σ t c.1, mem_componentFinset hA t _⟩
  invFun d := ⟨(connectedComponentEquivSubmatrix A σ t).symm d.1,
    mem_componentFinset (isConfigMatrix_submatrix_id hA σ) t _⟩
  left_inv c := Subtype.ext ((connectedComponentEquivSubmatrix A σ t).left_inv c.1)
  right_inv d := Subtype.ext ((connectedComponentEquivSubmatrix A σ t).right_inv d.1)

private lemma card_componentVertFinset_submatrix_id {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) (t : κ → ℤ) (c : FiberComp (isConfigMatrix_submatrix_id hA σ) t) :
    (componentVertFinset (isConfigMatrix_submatrix_id hA σ) t c.1).card =
      (componentVertFinset hA t (fiberCompEquivSubmatrix hA σ t c).1).card := by
  have heq : componentVertFinset hA t (fiberCompEquivSubmatrix hA σ t c).1 =
      (componentVertFinset (isConfigMatrix_submatrix_id hA σ) t c.1).map
        (Finsupp.equivCongrLeft σ).toEmbedding := by
    ext v
    simp only [Finset.mem_map_equiv, mem_componentVertFinset_iff]
    constructor
    · rintro ⟨hv, hcv⟩
      have hu : (Finsupp.equivCongrLeft σ).symm v ∈ fiberSet (A.submatrix id σ) t := by
        rw [mem_fiberSet_iff, configMul_submatrix_id,
          (Finsupp.equivCongrLeft σ).apply_symm_apply]
        exact mem_fiberSet_iff.mp hv
      refine ⟨hu, ?_⟩
      apply (connectedComponentEquivSubmatrix A σ t).injective
      change (fiberGraph A t).connectedComponentMk
        (fiberGraphIsoSubmatrix A σ t ⟨(Finsupp.equivCongrLeft σ).symm v, hu⟩) =
        connectedComponentEquivSubmatrix A σ t c.1
      have hiso : fiberGraphIsoSubmatrix A σ t
          ⟨(Finsupp.equivCongrLeft σ).symm v, hu⟩ = ⟨v, hv⟩ :=
        Subtype.ext ((Finsupp.equivCongrLeft σ).apply_symm_apply v)
      rw [hiso]
      exact hcv
    · rintro ⟨hu, hcu⟩
      have hv : v ∈ fiberSet A t := by
        have h1 := mem_fiberSet_iff.mp hu
        rw [configMul_submatrix_id, (Finsupp.equivCongrLeft σ).apply_symm_apply] at h1
        exact mem_fiberSet_iff.mpr h1
      refine ⟨hv, ?_⟩
      change (fiberGraph A t).connectedComponentMk ⟨v, hv⟩ =
        connectedComponentEquivSubmatrix A σ t c.1
      rw [← hcu]
      change (fiberGraph A t).connectedComponentMk ⟨v, hv⟩ =
        (fiberGraph A t).connectedComponentMk
          (fiberGraphIsoSubmatrix A σ t ⟨(Finsupp.equivCongrLeft σ).symm v, hu⟩)
      have hiso : fiberGraphIsoSubmatrix A σ t
          ⟨(Finsupp.equivCongrLeft σ).symm v, hu⟩ = ⟨v, hv⟩ :=
        Subtype.ext ((Finsupp.equivCongrLeft σ).apply_symm_apply v)
      rw [hiso]
  rw [heq, Finset.card_map]

private lemma fiberMarkovFactor_submatrix_id {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A)
    (σ : ι₁ ≃ ι₂) (t : κ → ℤ) :
    fiberMarkovFactor (isConfigMatrix_submatrix_id hA σ) t = fiberMarkovFactor hA t := by
  rw [fiberMarkovFactor_def, fiberMarkovFactor_def,
    card_fiberFinset_submatrix_id hA σ t,
    Fintype.card_congr (fiberCompEquivSubmatrix hA σ t)]
  congr 1
  exact Fintype.prod_equiv (fiberCompEquivSubmatrix hA σ t)
    (fun c ↦ (componentVertFinset (isConfigMatrix_submatrix_id hA σ) t c.1).card)
    (fun d ↦ (componentVertFinset hA t d.1).card)
    (card_componentVertFinset_submatrix_id hA σ t)

private lemma countMarkov_submatrix_eq {A' : Matrix κ ι₁ ℤ} {A : Matrix κ ι₂ ℤ}
    (hA' : IsConfigMatrix A') (hA : IsConfigMatrix A) (σ : ι₁ ≃ ι₂)
    (heq : A' = A.submatrix id σ) :
    countMarkov hA' = countMarkov hA := by
  subst heq
  have hsub : hA' = isConfigMatrix_submatrix_id hA σ := Subsingleton.elim _ _
  rw [hsub, countMarkov_def, countMarkov_def, generatingFiberFinset_submatrix_id hA σ]
  exact Finset.prod_congr rfl fun t _ ↦ fiberMarkovFactor_submatrix_id hA σ t

private lemma card_universalMarkovFinset_submatrix_eq {A' : Matrix κ ι₁ ℤ} {A : Matrix κ ι₂ ℤ}
    (hA' : IsConfigMatrix A') (hA : IsConfigMatrix A) (σ : ι₁ ≃ ι₂)
    (heq : A' = A.submatrix id σ) :
    (universalMarkovFinset hA').card = (universalMarkovFinset hA).card := by
  subst heq
  have hsub : hA' = isConfigMatrix_submatrix_id hA σ := Subsingleton.elim _ _
  rw [hsub, card_universalMarkovFinset, card_universalMarkovFinset,
    generatingFiberFinset_submatrix_id hA σ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [card_fiberFinset_submatrix_id hA σ t]
  have hsum : ∑ c : FiberComp (isConfigMatrix_submatrix_id hA σ) t,
      (componentVertFinset (isConfigMatrix_submatrix_id hA σ) t c.1).card ^ 2 =
      ∑ d : FiberComp hA t, (componentVertFinset hA t d.1).card ^ 2 :=
    Fintype.sum_equiv (fiberCompEquivSubmatrix hA σ t)
      (fun c ↦ (componentVertFinset (isConfigMatrix_submatrix_id hA σ) t c.1).card ^ 2)
      (fun d ↦ (componentVertFinset hA t d.1).card ^ 2)
      fun c ↦ by rw [card_componentVertFinset_submatrix_id hA σ t c]
  rw [hsum]

private lemma ncard_indispensableSet_submatrix_id {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι₂ ℤ} (hA : IsConfigMatrix A) (σ : ι₁ ≃ ι₂) :
    (indispensableSet k (A.submatrix id σ)).ncard = (indispensableSet k A).ncard := by
  let hA' := isConfigMatrix_submatrix_id hA σ
  let f : Sym2 (ι₁ →₀ ℕ) → Sym2 (ι₂ →₀ ℕ) := Sym2.map (Finsupp.equivCongrLeft σ)
  have hinj : Function.Injective f := Sym2.map.injective (Finsupp.equivCongrLeft σ).injective
  have himg : f '' indispensableSet k (A.submatrix id σ) = indispensableSet k A := by
    rw [indispensableSet_eq_toricIndispensableSet hA',
      indispensableSet_eq_toricIndispensableSet hA]
    ext b
    simp only [Set.mem_image]
    constructor
    · rintro ⟨a, ⟨t, ht, hcard, u, hu, v, hv, huv, rfl⟩, rfl⟩
      refine ⟨t, (generatingFiberFinset_submatrix_id hA σ) ▸ ht,
        (card_fiberFinset_submatrix_id hA σ t) ▸ hcard,
        Finsupp.equivCongrLeft σ u, ?_, Finsupp.equivCongrLeft σ v, ?_,
        (Finsupp.equivCongrLeft σ).injective.ne huv, rfl⟩
      · rw [mem_fiberFinset_iff, ← configMul_submatrix_id]
        exact (mem_fiberFinset_iff hA').mp hu
      · rw [mem_fiberFinset_iff, ← configMul_submatrix_id]
        exact (mem_fiberFinset_iff hA').mp hv
    · rintro ⟨t, ht, hcard, u', hu', v', hv', hu'v', rfl⟩
      let u := (Finsupp.equivCongrLeft σ).symm u'
      let v := (Finsupp.equivCongrLeft σ).symm v'
      have hu_inv : Finsupp.equivCongrLeft σ u = u' :=
        (Finsupp.equivCongrLeft σ).apply_symm_apply u'
      have hv_inv : Finsupp.equivCongrLeft σ v = v' :=
        (Finsupp.equivCongrLeft σ).apply_symm_apply v'
      refine ⟨s(u, v), ⟨t, (generatingFiberFinset_submatrix_id hA σ).symm ▸ ht,
        (card_fiberFinset_submatrix_id hA σ t).symm ▸ hcard, u, ?_, v, ?_,
        fun h ↦ hu'v' (by rw [← hu_inv, ← hv_inv, h]), rfl⟩, ?_⟩
      · rw [mem_fiberFinset_iff, configMul_submatrix_id, hu_inv]
        exact (mem_fiberFinset_iff hA).mp hu'
      · rw [mem_fiberFinset_iff, configMul_submatrix_id, hv_inv]
        exact (mem_fiberFinset_iff hA).mp hv'
      · change s(Finsupp.equivCongrLeft σ u, Finsupp.equivCongrLeft σ v) = s(u', v')
        rw [hu_inv, hv_inv]
  rw [← himg, Set.ncard_image_of_injective _ hinj]

end ColumnReindex

/-! ### 2. The $7 \times 27$ Segre Matrix $A''$ and Cube Reindexing -/

/-- Cube-indexed $7 \times (3 \times 3 \times 3)$ configuration matrix for the Segre embedding of
$\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$, recording total degree in row $0$ and the
first two indicator marginals along each of the three factors in rows $1$--$6$. -/
def segreCubeMatrix : Matrix (Fin 7) (Fin 3 × Fin 3 × Fin 3) ℤ :=
  Matrix.of fun (r : Fin 7) (p : Fin 3 × Fin 3 × Fin 3) ↦
    match r.1 with
    | 0 => 1
    | 1 => if p.1.1 = 0 then 1 else 0
    | 2 => if p.1.1 = 1 then 1 else 0
    | 3 => if p.2.1.1 = 0 then 1 else 0
    | 4 => if p.2.1.1 = 1 then 1 else 0
    | 5 => if p.2.2.1 = 0 then 1 else 0
    | 6 => if p.2.2.1 = 1 then 1 else 0
    | _ => 0

/-- Explicit unfolding of `segreCubeMatrix`. -/
theorem segreCubeMatrix_def :
    segreCubeMatrix = Matrix.of fun (r : Fin 7) (p : Fin 3 × Fin 3 × Fin 3) ↦
      match r.1 with
      | 0 => 1
      | 1 => if p.1.1 = 0 then 1 else 0
      | 2 => if p.1.1 = 1 then 1 else 0
      | 3 => if p.2.1.1 = 0 then 1 else 0
      | 4 => if p.2.1.1 = 1 then 1 else 0
      | 5 => if p.2.2.1 = 0 then 1 else 0
      | 6 => if p.2.2.1 = 1 then 1 else 0
      | _ => 0 := by
  rfl

/-- The exact $7 \times 27$ Segre configuration matrix $A''$ of
$\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$. -/
def segreMatrix : Matrix (Fin 7) (Fin 27) ℤ :=
  Matrix.of fun (r : Fin 7) (c : Fin 27) ↦
    match r.1 with
    | 0 => 1
    | 1 => if c.1 / 9 = 0 then 1 else 0
    | 2 => if c.1 / 9 = 1 then 1 else 0
    | 3 => if (c.1 / 3) % 3 = 0 then 1 else 0
    | 4 => if (c.1 / 3) % 3 = 1 then 1 else 0
    | 5 => if c.1 % 3 = 0 then 1 else 0
    | 6 => if c.1 % 3 = 1 then 1 else 0
    | _ => 0

/-- Explicit unfolding of `segreMatrix`. -/
theorem segreMatrix_def :
    segreMatrix = Matrix.of fun (r : Fin 7) (c : Fin 27) ↦
      match r.1 with
      | 0 => 1
      | 1 => if c.1 / 9 = 0 then 1 else 0
      | 2 => if c.1 / 9 = 1 then 1 else 0
      | 3 => if (c.1 / 3) % 3 = 0 then 1 else 0
      | 4 => if (c.1 / 3) % 3 = 1 then 1 else 0
      | 5 => if c.1 % 3 = 0 then 1 else 0
      | 6 => if c.1 % 3 = 1 then 1 else 0
      | _ => 0 := by
  rfl

/-- Base-$3$ column bijection `c ↦ (c / 9, (c / 3) % 3, c % 3)` between `Fin 27` and
`Fin 3 × Fin 3 × Fin 3`. -/
def segreColEquiv : Fin 27 ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun c := (⟨c.1 / 9, by omega⟩, ⟨(c.1 / 3) % 3, by omega⟩, ⟨c.1 % 3, by omega⟩)
  invFun p := ⟨9 * p.1.1 + 3 * p.2.1.1 + p.2.2.1, by omega⟩
  left_inv c := by ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨i, j, l⟩
    ext <;> (dsimp only; omega)

/-- Coordinate characterization of `segreColEquiv.symm`. -/
@[simp, grind =]
theorem segreColEquiv_symm_val (i j l : Fin 3) :
    (segreColEquiv.symm (i, j, l)).1 = 9 * i.1 + 3 * j.1 + l.1 := by
  rfl

/-- `segreMatrix` is obtained from `segreCubeMatrix` by reindexing columns via `segreColEquiv`. -/
theorem segreMatrix_eq_submatrix :
    segreMatrix = segreCubeMatrix.submatrix id segreColEquiv := by
  ext r c
  fin_cases r <;> rfl

/-- Explicit verification of row `0` of `segreMatrix`. -/
theorem segreMatrix_row0 :
    segreMatrix 0 = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `1` of `segreMatrix`. -/
theorem segreMatrix_row1 :
    segreMatrix 1 = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `2` of `segreMatrix`. -/
theorem segreMatrix_row2 :
    segreMatrix 2 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `3` of `segreMatrix`. -/
theorem segreMatrix_row3 :
    segreMatrix 3 = ![1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0,
      1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `4` of `segreMatrix`. -/
theorem segreMatrix_row4 :
    segreMatrix 4 = ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0,
      0, 0, 0, 1, 1, 1, 0, 0, 0] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `5` of `segreMatrix`. -/
theorem segreMatrix_row5 :
    segreMatrix 5 = ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
      1, 0, 0, 1, 0, 0, 1, 0, 0] := by
  ext c; fin_cases c <;> decide

/-- Explicit verification of row `6` of `segreMatrix`. -/
theorem segreMatrix_row6 :
    segreMatrix 6 = ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0,
      0, 1, 0, 0, 1, 0, 0, 1, 0] := by
  ext c; fin_cases c <;> decide

/-- `segreCubeMatrix` is a configuration matrix since its $0$-th row is identically $1$. -/
theorem isConfigMatrix_segreCubeMatrix : IsConfigMatrix segreCubeMatrix := by
  rw [isConfigMatrix_def]
  intro u hu
  have h0 : segreCubeMatrix.mulVec (fun p ↦ (u p : ℤ)) 0 = 0 := congr_fun hu 0
  have hsum : ∑ p : Fin 3 × Fin 3 × Fin 3, u p = 0 := by
    have h0' : ∑ p : Fin 3 × Fin 3 × Fin 3, (u p : ℤ) = 0 := by
      simpa [segreCubeMatrix, Matrix.mulVec, dotProduct] using h0
    exact_mod_cast h0'
  ext p
  exact Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans hsum.le)

/-- `segreMatrix` is a configuration matrix. -/
theorem isConfigMatrix_segreMatrix : IsConfigMatrix segreMatrix := by
  rw [segreMatrix_eq_submatrix]
  exact isConfigMatrix_submatrix_id isConfigMatrix_segreCubeMatrix segreColEquiv

/-! ### 3. Marginal Characterization and Degree-2 Generation on `Fin 3 × Fin 3 × Fin 3` -/

section Degree2Generation

private abbrev Cube : Type := Fin 3 × Fin 3 × Fin 3

/-- Total degree $\sum_{p} u_p$ of an exponent vector on `Fin 3 × Fin 3 × Fin 3`. -/
def segreCubeDeg (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) : ℕ :=
  ∑ p : Fin 3 × Fin 3 × Fin 3, u p

/-- Explicit unfolding of `segreCubeDeg`. -/
theorem segreCubeDeg_def (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) :
    segreCubeDeg u = ∑ p : Fin 3 × Fin 3 × Fin 3, u p := by
  rfl

/-- First-axis 1D marginal $\sum_{j, l} u_{(a, j, l)}$. -/
def segreMarg1 (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (a : Fin 3) : ℕ :=
  ∑ j : Fin 3, ∑ l : Fin 3, u (a, j, l)

/-- Explicit unfolding of `segreMarg1`. -/
theorem segreMarg1_def (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (a : Fin 3) :
    segreMarg1 u a = ∑ j : Fin 3, ∑ l : Fin 3, u (a, j, l) := by
  rfl

/-- Second-axis 1D marginal $\sum_{i, l} u_{(i, b, l)}$. -/
def segreMarg2 (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (b : Fin 3) : ℕ :=
  ∑ i : Fin 3, ∑ l : Fin 3, u (i, b, l)

/-- Explicit unfolding of `segreMarg2`. -/
theorem segreMarg2_def (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (b : Fin 3) :
    segreMarg2 u b = ∑ i : Fin 3, ∑ l : Fin 3, u (i, b, l) := by
  rfl

/-- Third-axis 1D marginal $\sum_{i, j} u_{(i, j, c)}$. -/
def segreMarg3 (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (c : Fin 3) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u (i, j, c)

/-- Explicit unfolding of `segreMarg3`. -/
theorem segreMarg3_def (u : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) (c : Fin 3) :
    segreMarg3 u c = ∑ i : Fin 3, ∑ j : Fin 3, u (i, j, c) := by
  rfl

private lemma sum_cube_eq_triple_sum (f : Cube → ℤ) :
    ∑ p : Cube, f p = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, f (i, j, l) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma sum_cube_nat_eq_triple_sum (f : Cube → ℕ) :
    ∑ p : Cube, f p = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, f (i, j, l) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma sum_marg1_eq_deg (u : Cube →₀ ℕ) :
    segreMarg1 u 0 + segreMarg1 u 1 + segreMarg1 u 2 = segreCubeDeg u := by
  rw [segreCubeDeg_def, sum_cube_nat_eq_triple_sum, Fin.sum_univ_three]
  rfl

private lemma sum_marg2_eq_deg (u : Cube →₀ ℕ) :
    segreMarg2 u 0 + segreMarg2 u 1 + segreMarg2 u 2 = segreCubeDeg u := by
  rw [segreCubeDeg_def, sum_cube_nat_eq_triple_sum, Finset.sum_comm]
  rw [Fin.sum_univ_three]
  rfl

private lemma sum_marg3_eq_deg (u : Cube →₀ ℕ) :
    segreMarg3 u 0 + segreMarg3 u 1 + segreMarg3 u 2 = segreCubeDeg u := by
  rw [segreCubeDeg_def, sum_cube_nat_eq_triple_sum]
  symm
  trans ∑ i : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, u (i, j, l)
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm, Fin.sum_univ_three]
    rfl

private lemma configMul_segreCubeMatrix_zero (u : Cube →₀ ℕ) :
    configMul segreCubeMatrix u 0 = (segreCubeDeg u : ℤ) := by
  rw [configMul_def, Matrix.mulVec, dotProduct, segreCubeDeg_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (1 : ℤ) * (u p : ℤ) = (u p : ℤ)
  exact one_mul _

private lemma configMul_segreCubeMatrix_rows (u : Cube →₀ ℕ) :
    configMul segreCubeMatrix u 1 = (segreMarg1 u 0 : ℤ) ∧
    configMul segreCubeMatrix u 2 = (segreMarg1 u 1 : ℤ) ∧
    configMul segreCubeMatrix u 3 = (segreMarg2 u 0 : ℤ) ∧
    configMul segreCubeMatrix u 4 = (segreMarg2 u 1 : ℤ) ∧
    configMul segreCubeMatrix u 5 = (segreMarg3 u 0 : ℤ) ∧
    configMul segreCubeMatrix u 6 = (segreMarg3 u 1 : ℤ) := by
  simp only [configMul_def, Matrix.mulVec, dotProduct, sum_cube_eq_triple_sum,
    Fin.sum_univ_three, segreCubeMatrix, Matrix.of_apply, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, ite_mul, one_mul, zero_mul,
    segreMarg1_def, segreMarg2_def, segreMarg3_def, Nat.cast_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Two exponent vectors on `Fin 3 × Fin 3 × Fin 3` lie in the same `segreCubeMatrix` fiber if and
only if they have the same total degree and equal 1D marginals along all three coordinate axes. -/
theorem configMul_segreCubeMatrix_eq_iff (u v : (Fin 3 × Fin 3 × Fin 3) →₀ ℕ) :
    configMul segreCubeMatrix u = configMul segreCubeMatrix v ↔
      segreCubeDeg u = segreCubeDeg v ∧
      (∀ a : Fin 3, segreMarg1 u a = segreMarg1 v a) ∧
      (∀ b : Fin 3, segreMarg2 u b = segreMarg2 v b) ∧
      (∀ c : Fin 3, segreMarg3 u c = segreMarg3 v c) := by
  have hu := configMul_segreCubeMatrix_rows u
  have hv := configMul_segreCubeMatrix_rows v
  constructor
  · intro heq
    have h0 : segreCubeDeg u = segreCubeDeg v := by
      have h := congr_fun heq 0
      rw [configMul_segreCubeMatrix_zero, configMul_segreCubeMatrix_zero] at h
      exact_mod_cast h
    have hm10 : segreMarg1 u 0 = segreMarg1 v 0 := by
      have h := congr_fun heq 1; rw [hu.1, hv.1] at h; exact_mod_cast h
    have hm11 : segreMarg1 u 1 = segreMarg1 v 1 := by
      have h := congr_fun heq 2; rw [hu.2.1, hv.2.1] at h; exact_mod_cast h
    have hm20 : segreMarg2 u 0 = segreMarg2 v 0 := by
      have h := congr_fun heq 3; rw [hu.2.2.1, hv.2.2.1] at h; exact_mod_cast h
    have hm21 : segreMarg2 u 1 = segreMarg2 v 1 := by
      have h := congr_fun heq 4; rw [hu.2.2.2.1, hv.2.2.2.1] at h; exact_mod_cast h
    have hm30 : segreMarg3 u 0 = segreMarg3 v 0 := by
      have h := congr_fun heq 5; rw [hu.2.2.2.2.1, hv.2.2.2.2.1] at h; exact_mod_cast h
    have hm31 : segreMarg3 u 1 = segreMarg3 v 1 := by
      have h := congr_fun heq 6; rw [hu.2.2.2.2.2, hv.2.2.2.2.2] at h; exact_mod_cast h
    have hs1u := sum_marg1_eq_deg u; have hs1v := sum_marg1_eq_deg v
    have hs2u := sum_marg2_eq_deg u; have hs2v := sum_marg2_eq_deg v
    have hs3u := sum_marg3_eq_deg u; have hs3v := sum_marg3_eq_deg v
    have hm12 : segreMarg1 u 2 = segreMarg1 v 2 := by omega
    have hm22 : segreMarg2 u 2 = segreMarg2 v 2 := by omega
    have hm32 : segreMarg3 u 2 = segreMarg3 v 2 := by omega
    refine ⟨h0, fun a ↦ ?_, fun b ↦ ?_, fun c ↦ ?_⟩
    · fin_cases a <;> assumption
    · fin_cases b <;> assumption
    · fin_cases c <;> assumption
  · rintro ⟨hdeg, hm1, hm2, hm3⟩
    ext r; fin_cases r
    · change configMul segreCubeMatrix u 0 = configMul segreCubeMatrix v 0
      rw [configMul_segreCubeMatrix_zero, configMul_segreCubeMatrix_zero, hdeg]
    · change configMul segreCubeMatrix u 1 = configMul segreCubeMatrix v 1; rw [hu.1, hv.1, hm1 0]
    · change configMul segreCubeMatrix u 2 = configMul segreCubeMatrix v 2
      rw [hu.2.1, hv.2.1, hm1 1]
    · change configMul segreCubeMatrix u 3 = configMul segreCubeMatrix v 3
      rw [hu.2.2.1, hv.2.2.1, hm2 0]
    · change configMul segreCubeMatrix u 4 = configMul segreCubeMatrix v 4
      rw [hu.2.2.2.1, hv.2.2.2.1, hm2 1]
    · change configMul segreCubeMatrix u 5 = configMul segreCubeMatrix v 5
      rw [hu.2.2.2.2.1, hv.2.2.2.2.1, hm3 0]
    · change configMul segreCubeMatrix u 6 = configMul segreCubeMatrix v 6
      rw [hu.2.2.2.2.2, hv.2.2.2.2.2, hm3 1]

private lemma configCols_segreCubeMatrix_injective :
    Function.Injective (configCols segreCubeMatrix) := by
  rintro ⟨i₁, j₁, l₁⟩ ⟨i₂, j₂, l₂⟩ h
  have h1 := congr_fun h 1; have h2 := congr_fun h 2
  have h3 := congr_fun h 3; have h4 := congr_fun h 4
  have h5 := congr_fun h 5; have h6 := congr_fun h 6
  simp only [configCols_apply, segreCubeMatrix, Matrix.of_apply] at h1 h2 h3 h4 h5 h6
  change (if i₁.1 = 0 then (1 : ℤ) else 0) = if i₂.1 = 0 then 1 else 0 at h1
  change (if i₁.1 = 1 then (1 : ℤ) else 0) = if i₂.1 = 1 then 1 else 0 at h2
  change (if j₁.1 = 0 then (1 : ℤ) else 0) = if j₂.1 = 0 then 1 else 0 at h3
  change (if j₁.1 = 1 then (1 : ℤ) else 0) = if j₂.1 = 1 then 1 else 0 at h4
  change (if l₁.1 = 0 then (1 : ℤ) else 0) = if l₂.1 = 0 then 1 else 0 at h5
  change (if l₁.1 = 1 then (1 : ℤ) else 0) = if l₂.1 = 1 then 1 else 0 at h6
  have hi : i₁ = i₂ := by ext; split_ifs at h1 h2 <;> omega
  have hj : j₁ = j₂ := by ext; split_ifs at h3 h4 <;> omega
  have hl : l₁ = l₂ := by ext; split_ifs at h5 h6 <;> omega
  rw [hi, hj, hl]

private noncomputable def deg2Pair (p q : Cube) : Cube →₀ ℕ :=
  Finsupp.single p 1 + Finsupp.single q 1

private lemma deg2Pair_comm (p q : Cube) : deg2Pair p q = deg2Pair q p := add_comm _ _

private lemma configMul_deg2Pair_zero (p q : Cube) :
    configMul segreCubeMatrix (deg2Pair p q) 0 = 2 := by
  rw [deg2Pair, configMul_add, configMul_single, configMul_single]
  simp only [Pi.add_apply, one_smul, configCols_apply, segreCubeMatrix, Matrix.of_apply,
    Fin.val_zero]
  norm_num

private lemma disjoint_support_deg2Pair_of_configMul_eq {p₁ p₂ q₁ q₂ : Cube}
    (hmul : configMul segreCubeMatrix (deg2Pair p₁ p₂) =
      configMul segreCubeMatrix (deg2Pair q₁ q₂))
    (hne : deg2Pair p₁ p₂ ≠ deg2Pair q₁ q₂) :
    Disjoint (deg2Pair p₁ p₂).support (deg2Pair q₁ q₂).support := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  have hxp : x = p₁ ∨ x = p₂ := by by_contra hc; push Not at hc; simp [deg2Pair, hc.1, hc.2] at hx₁
  have hxq : x = q₁ ∨ x = q₂ := by by_contra hc; push Not at hc; simp [deg2Pair, hc.1, hc.2] at hx₂
  have hcancel : ∀ {a b c : Cube},
      configMul segreCubeMatrix (deg2Pair a b) = configMul segreCubeMatrix (deg2Pair a c) →
      b = c := fun heq ↦ by
    rw [deg2Pair, deg2Pair, configMul_add, configMul_add, configMul_single, configMul_single,
      configMul_single, one_smul, one_smul, one_smul] at heq
    exact configCols_segreCubeMatrix_injective (add_left_cancel heq)
  rcases hxp with rfl | rfl <;> rcases hxq with rfl | rfl
  · exact hne (by rw [hcancel hmul])
  · rw [deg2Pair_comm q₁ x] at hmul; exact hne (by rw [hcancel hmul, deg2Pair_comm])
  · rw [deg2Pair_comm p₁ x] at hmul; exact hne (by rw [hcancel hmul, deg2Pair_comm])
  · rw [deg2Pair_comm p₁ x, deg2Pair_comm q₁ x] at hmul; exact hne (by rw [hcancel hmul])

private def segreDeg2MoveSet : Set (Cube → ℤ) :=
  {z | ∃ p₁ p₂ q₁ q₂ : Cube,
    configMul segreCubeMatrix (deg2Pair p₁ p₂) = configMul segreCubeMatrix (deg2Pair q₁ q₂) ∧
    deg2Pair p₁ p₂ ≠ deg2Pair q₁ q₂ ∧ z = vecDiff (deg2Pair p₁ p₂) (deg2Pair q₁ q₂)}

private lemma finite_segreDeg2MoveSet : segreDeg2MoveSet.Finite :=
  (Set.finite_range fun pq : (Cube × Cube) × (Cube × Cube) ↦
    vecDiff (deg2Pair pq.1.1 pq.1.2) (deg2Pair pq.2.1 pq.2.2)).subset
    fun _ ⟨p₁, p₂, q₁, q₂, _, _, hz⟩ ↦ ⟨((p₁, p₂), (q₁, q₂)), hz.symm⟩

private noncomputable def segreDeg2MoveFinset : Finset (Cube → ℤ) :=
  finite_segreDeg2MoveSet.toFinset

private lemma moveDeg_zero_of_mem_segreDeg2MoveFinset {z : Cube → ℤ}
    (hz : z ∈ segreDeg2MoveFinset) : moveDeg segreCubeMatrix z 0 = 2 := by
  obtain ⟨p₁, p₂, q₁, q₂, hmul, hne, rfl⟩ :=
    (Set.Finite.mem_toFinset finite_segreDeg2MoveSet).mp hz
  rw [moveDeg_def, posPart_vecDiff_of_disjoint (disjoint_support_deg2Pair_of_configMul_eq hmul hne),
    configMul_deg2Pair_zero]

private lemma deg2Pair_le_of_pos {u : Cube →₀ ℕ} {p₁ p₂ : Cube} (hne : p₁ ≠ p₂)
    (hp₁ : 0 < u p₁) (hp₂ : 0 < u p₂) : deg2Pair p₁ p₂ ≤ u := by
  intro x; simp only [deg2Pair, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases hx1 : p₁ = x
  · subst hx1; simp only [↓reduceIte, hne.symm]; omega
  · by_cases hx2 : p₂ = x
    · subst hx2; simp only [hx1, ↓reduceIte]; omega
    · simp [hx1, hx2]

private lemma reachable_deg2Swap {t : Fin 7 → ℤ} (u : fiberSet segreCubeMatrix t)
    {p₁ p₂ q₁ q₂ : Cube} (hne : p₁ ≠ p₂) (hp₁ : 0 < u.1 p₁) (hp₂ : 0 < u.1 p₂)
    (hmul : configMul segreCubeMatrix (deg2Pair p₁ p₂) =
      configMul segreCubeMatrix (deg2Pair q₁ q₂)) :
    ∃ u' : fiberSet segreCubeMatrix t,
      (moveGraph segreCubeMatrix segreDeg2MoveSet t).Reachable u u' ∧ 0 < u'.1 q₁ := by
  let w : Cube →₀ ℕ := u.1 - deg2Pair p₁ p₂
  have hu_eq : u.1 = w + deg2Pair p₁ p₂ := (tsub_add_cancel_of_le
    (deg2Pair_le_of_pos hne hp₁ hp₂)).symm
  let u'_val : Cube →₀ ℕ := w + deg2Pair q₁ q₂
  have hu'_mem : u'_val ∈ fiberSet segreCubeMatrix t := by
    rw [mem_fiberSet_iff, show u'_val = w + deg2Pair q₁ q₂ from rfl, configMul_add, ← hmul,
      ← configMul_add, ← hu_eq]
    exact mem_fiberSet_iff.mp u.2
  have hq₁_pos : 0 < u'_val q₁ := by
    simp only [u'_val, deg2Pair, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  by_cases heq : u'_val = u.1
  · exact ⟨u, .rfl, heq ▸ hq₁_pos⟩
  · refine ⟨⟨u'_val, hu'_mem⟩, SimpleGraph.Adj.reachable ?_, hq₁_pos⟩
    rw [moveGraph_adj]
    refine ⟨fun h ↦ heq (congrArg Subtype.val h).symm, Or.inl ?_⟩
    have hvd : vecDiff u.1 u'_val = vecDiff (deg2Pair p₁ p₂) (deg2Pair q₁ q₂) := by
      ext x; rw [vecDiff_apply, vecDiff_apply]; dsimp only [u'_val]; rw [hu_eq]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; omega
    rw [hvd]
    exact ⟨p₁, p₂, q₁, q₂, hmul, fun hpq ↦ heq (by dsimp only [u'_val]; rw [← hpq, ← hu_eq]), rfl⟩

private lemma configMul_swap_second (i₁ j₁ l₁ i₂ j₂ l₂ : Fin 3) :
    configMul segreCubeMatrix (deg2Pair (i₁, j₁, l₁) (i₂, j₂, l₂)) =
      configMul segreCubeMatrix (deg2Pair (i₁, j₂, l₁) (i₂, j₁, l₂)) := by
  ext r; simp only [deg2Pair, configMul_add, configMul_single, one_smul, Pi.add_apply,
    configCols_apply]
  fin_cases r <;> simp only [segreCubeMatrix, Matrix.of_apply] <;> omega

private lemma configMul_swap_third (i₁ j₁ l₁ i₂ j₂ l₂ : Fin 3) :
    configMul segreCubeMatrix (deg2Pair (i₁, j₁, l₁) (i₂, j₂, l₂)) =
      configMul segreCubeMatrix (deg2Pair (i₁, j₁, l₂) (i₂, j₂, l₁)) := by
  ext r; simp only [deg2Pair, configMul_add, configMul_single, one_smul, Pi.add_apply,
    configCols_apply]
  fin_cases r <;> simp only [segreCubeMatrix, Matrix.of_apply] <;> omega

private lemma exists_pos_of_double_sum_pos {f : Fin 3 → Fin 3 → ℕ}
    (h : 0 < ∑ x : Fin 3, ∑ y : Fin 3, f x y) : ∃ x y : Fin 3, 0 < f x y := by
  by_contra hc; push Not at hc
  have h0 : ∑ x : Fin 3, ∑ y : Fin 3, f x y = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ Nat.eq_zero_of_le_zero (hc x y)
  omega

private lemma le_double_sum (f : Fin 3 → Fin 3 → ℕ) (a b : Fin 3) :
    f a b ≤ ∑ x : Fin 3, ∑ y : Fin 3, f x y :=
  (Finset.single_le_sum (f := fun y ↦ f a y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun x ↦ ∑ y, f x y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

/-- Every fiber of `segreCubeMatrix` is connected under degree-$2$ coordinate-swap moves. -/
private theorem connected_moveGraph_segreDeg2MoveSet :
    ∀ t ∈ affineSemigroup segreCubeMatrix,
      (moveGraph segreCubeMatrix segreDeg2MoveSet t).Connected := by
  suffices hstep : ∀ N : ℕ, ∀ t ∈ affineSemigroup segreCubeMatrix, t 0 = (N : ℤ) →
      (moveGraph segreCubeMatrix segreDeg2MoveSet t).Connected by
    intro t ht; obtain ⟨u₀, hu₀⟩ := mem_affineSemigroup_iff.mp ht
    exact hstep (segreCubeDeg u₀) t ht (by rw [← hu₀, configMul_segreCubeMatrix_zero])
  intro N; induction N with
  | zero =>
    intro t ht ht0
    have _ : Nonempty (fiberSet segreCubeMatrix t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
    have hzero : ∀ w : fiberSet segreCubeMatrix t, w.1 = 0 := fun w ↦ by
      have h := configMul_segreCubeMatrix_zero w.1
      rw [mem_fiberSet_iff.mp w.2, ht0] at h
      have hd : segreCubeDeg w.1 = 0 := by exact_mod_cast h.symm
      ext p
      exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans hd.le)
    exact ⟨fun u v ↦ by rw [Subtype.ext ((hzero u).trans (hzero v).symm)]⟩
  | succ N ih =>
    intro t ht ht0
    have _ : Nonempty (fiberSet segreCubeMatrix t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
    refine ⟨fun u v ↦ ?_⟩
    have hv_deg : segreCubeDeg v.1 = N + 1 := by
      have h := configMul_segreCubeMatrix_zero v.1
      rw [mem_fiberSet_iff.mp v.2, ht0] at h; exact_mod_cast h.symm
    have hex_v : ∃ p₀ : Cube, 0 < v.1 p₀ := by
      by_contra hc; push Not at hc
      have h0 : segreCubeDeg v.1 = 0 :=
        Finset.sum_eq_zero fun p _ ↦ Nat.eq_zero_of_le_zero (hc p)
      omega
    obtain ⟨⟨i₀, j₀, l₀⟩, hv_pos⟩ := hex_v
    have hmarg_uv := (configMul_segreCubeMatrix_eq_iff u.1 v.1).mp
      ((mem_fiberSet_iff.mp u.2).trans (mem_fiberSet_iff.mp v.2).symm)
    obtain ⟨j₁, l₁, hp₁⟩ := exists_pos_of_double_sum_pos (f := fun j l ↦ u.1 (i₀, j, l)) (by
      rw [← segreMarg1_def, hmarg_uv.2.1 i₀, segreMarg1_def]
      exact lt_of_lt_of_le hv_pos (le_double_sum (fun j l ↦ v.1 (i₀, j, l)) j₀ l₀))
    obtain ⟨i₂, l₂, hp₂⟩ := exists_pos_of_double_sum_pos (f := fun i l ↦ u.1 (i, j₀, l)) (by
      rw [← segreMarg2_def, hmarg_uv.2.2.1 j₀, segreMarg2_def]
      exact lt_of_lt_of_le hv_pos (le_double_sum (fun i l ↦ v.1 (i, j₀, l)) i₀ l₀))
    have hstep1 : ∃ u' : fiberSet segreCubeMatrix t,
        (moveGraph segreCubeMatrix segreDeg2MoveSet t).Reachable u u' ∧
        0 < u'.1 (i₀, j₀, l₁) := by
      by_cases hj : j₁ = j₀
      · subst hj; exact ⟨u, .rfl, hp₁⟩
      · exact reachable_deg2Swap u (fun h ↦ hj (congrArg (fun x ↦ x.2.1) h)) hp₁ hp₂
          (configMul_swap_second i₀ j₁ l₁ i₂ j₀ l₂)
    obtain ⟨u', hreach1, hu'_pos⟩ := hstep1
    have hmarg_u'v := (configMul_segreCubeMatrix_eq_iff u'.1 v.1).mp
      ((mem_fiberSet_iff.mp u'.2).trans (mem_fiberSet_iff.mp v.2).symm)
    obtain ⟨i₃, j₃, hp₃⟩ := exists_pos_of_double_sum_pos (f := fun i j ↦ u'.1 (i, j, l₀)) (by
      rw [← segreMarg3_def, hmarg_u'v.2.2.2 l₀, segreMarg3_def]
      exact lt_of_lt_of_le hv_pos (le_double_sum (fun i j ↦ v.1 (i, j, l₀)) i₀ j₀))
    have hstep2 : ∃ u'' : fiberSet segreCubeMatrix t,
        (moveGraph segreCubeMatrix segreDeg2MoveSet t).Reachable u' u'' ∧
        0 < u''.1 (i₀, j₀, l₀) := by
      by_cases hl : l₁ = l₀
      · subst hl; exact ⟨u', .rfl, hu'_pos⟩
      · exact reachable_deg2Swap u' (fun h ↦ hl (congrArg (fun x ↦ x.2.2) h)) hu'_pos hp₃
          (configMul_swap_third i₀ j₀ l₁ i₃ j₃ l₀)
    obtain ⟨u'', hreach2, hu''_pos⟩ := hstep2
    let p₀ : Cube := (i₀, j₀, l₀)
    have ht_sub_mem : t - configCols segreCubeMatrix p₀ ∈ affineSemigroup segreCubeMatrix :=
      mem_affineSemigroup_iff.mpr ⟨v.1 - Finsupp.single p₀ 1, by
        rw [eq_sub_iff_add_eq, ← one_smul ℕ (configCols segreCubeMatrix p₀),
          ← configMul_single, ← configMul_add,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv_pos)]
        exact mem_fiberSet_iff.mp v.2⟩
    have ht_sub_0 : (t - configCols segreCubeMatrix p₀) 0 = (N : ℤ) := by
      simp only [Pi.sub_apply, ht0, configCols_apply, segreCubeMatrix, Matrix.of_apply,
        Fin.val_zero]; omega
    exact (hreach1.trans hreach2).trans (reachable_moveGraph_of_pos hu''_pos hv_pos
      (ih (t - configCols segreCubeMatrix p₀) ht_sub_mem ht_sub_0))

/-- Every generating fiber `t` of `segreCubeMatrix` has total degree `t 0 = 2`. -/
theorem generatingFiberFinset_segreCubeMatrix_deg_two {t : Fin 7 → ℤ}
    (ht : t ∈ generatingFiberFinset isConfigMatrix_segreCubeMatrix) : t 0 = 2 := by
  classical
  have hconn : ∀ s ∈ affineSemigroup segreCubeMatrix,
      (moveGraph segreCubeMatrix (segreDeg2MoveFinset : Set (Cube → ℤ)) s).Connected := by
    rw [segreDeg2MoveFinset, Set.Finite.coe_toFinset]
    exact connected_moveGraph_segreDeg2MoveSet
  have hsub := generatingFiberFinset_subset_image_moveDeg isConfigMatrix_segreCubeMatrix hconn ht
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hsub
  exact moveDeg_zero_of_mem_segreDeg2MoveFinset hz

end Degree2Generation

/-! ### 4. Classification of Degree-2 Fibers and Exact Enumeration (`o11`, `o12`, `o13`) -/

section Degree2Classification

private lemma card_componentVertFinset_eq_one_of_bot {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} (hbot : fiberGraph A t = ⊥)
    (C : (fiberGraph A t).ConnectedComponent) :
    (componentVertFinset hA t C).card = 1 := by
  obtain ⟨u₀, hu₀⟩ := nonempty_componentVertFinset hA t C
  refine Finset.card_eq_one.mpr ⟨u₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₀, fun v hv ↦ ?_⟩⟩
  obtain ⟨hv', hcv⟩ := (mem_componentVertFinset_iff hA t C v).mp hv
  obtain ⟨hu₀', hcu₀⟩ := (mem_componentVertFinset_iff hA t C u₀).mp hu₀
  obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.exact (hcv.trans hcu₀.symm)
  cases W with
  | nil => rfl
  | @cons _ _ _ hadj _ =>
    rw [hbot] at hadj
    exact hadj.elim

private lemma card_fiberComp_eq_card_fiberFinset_of_bot {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} (hbot : fiberGraph A t = ⊥) :
    Fintype.card (FiberComp hA t) = (fiberFinset hA t).card := by
  rw [Fintype.card_coe, ← sum_card_componentVertFinset_eq_card_fiberFinset hA t]
  have h1 : ∀ C ∈ componentFinset hA t, (componentVertFinset hA t C).card = 1 :=
    fun C _ ↦ card_componentVertFinset_eq_one_of_bot hA hbot C
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma mem_generatingFiberFinset_iff_of_bot {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} (hbot : fiberGraph A t = ⊥) :
    t ∈ generatingFiberFinset hA ↔ t ∈ affineSemigroup A ∧ 2 ≤ (fiberFinset hA t).card := by
  rw [← Finset.mem_coe, coe_generatingFiberFinset_eq_generatingFibers (k := ℤ) hA,
    mem_generatingFibers_iff_two_le_card_fiberComp hA,
    card_fiberComp_eq_card_fiberFinset_of_bot hA hbot]

private lemma fiberMarkovFactor_eq_of_bot {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} (hbot : fiberGraph A t = ⊥) :
    fiberMarkovFactor hA t = (fiberFinset hA t).card ^ ((fiberFinset hA t).card - 2) := by
  rw [fiberMarkovFactor_def, card_fiberComp_eq_card_fiberFinset_of_bot hA hbot]
  have hprod : ∏ c : FiberComp hA t, (componentVertFinset hA t c.1).card = 1 :=
    Finset.prod_eq_one fun c _ ↦ card_componentVertFinset_eq_one_of_bot hA hbot c.1
  rw [hprod, mul_one]

private lemma sum_sq_componentVertFinset_of_bot {κ ι : Type*} [Fintype ι]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} (hbot : fiberGraph A t = ⊥) :
    ∑ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 =
      (fiberFinset hA t).card := by
  have h1 : ∀ c : FiberComp hA t, (componentVertFinset hA t c.1).card ^ 2 = 1 := fun c ↦ by
    rw [card_componentVertFinset_eq_one_of_bot hA hbot c.1, one_pow]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    card_fiberComp_eq_card_fiberFinset_of_bot hA hbot]

private lemma ncard_indispensableSet_eq_card_filter_two {k κ ι : Type*} [CommRing k] [Nontrivial k]
    [Fintype ι] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (indispensableSet k A).ncard =
      ((generatingFiberFinset hA).filter fun t ↦ (fiberFinset hA t).card = 2).card := by
  classical
  let G₂ := (generatingFiberFinset hA).filter fun t ↦ (fiberFinset hA t).card = 2
  have hex_pair : ∀ t ∈ G₂, ∃ u ∈ fiberFinset hA t, ∃ v ∈ fiberFinset hA t, u ≠ v := by
    intro t ht
    have hcard : (fiberFinset hA t).card = 2 := (Finset.mem_filter.mp ht).2
    exact Finset.one_lt_card.mp (by omega)
  let φ : G₂ → Sym2 (ι →₀ ℕ) := fun t ↦
    s((hex_pair t.1 t.2).choose, (hex_pair t.1 t.2).choose_spec.2.choose)
  have hφ_deg : ∀ t : G₂, HasPairDeg A (φ t) t.1 := fun t ↦ by
    have hu := (hex_pair t.1 t.2).choose_spec.1
    have hv := (hex_pair t.1 t.2).choose_spec.2.choose_spec.1
    exact hasPairDeg_mk_iff.mpr ⟨(mem_fiberFinset_iff hA).mp hu, (mem_fiberFinset_iff hA).mp hv⟩
  have hφ_inj : Function.Injective φ := fun t₁ t₂ heq ↦
    Subtype.ext ((hφ_deg t₁).unique (heq ▸ hφ_deg t₂))
  have hrange : Set.range φ = indispensableSet k A := by
    rw [indispensableSet_eq_toricIndispensableSet hA]
    ext b
    simp only [Set.mem_range, mem_toricIndispensableSet_iff]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨ht_gen, hcard⟩ := Finset.mem_filter.mp t.2
      exact ⟨t.1, ht_gen, hcard,
        (hex_pair t.1 t.2).choose, (hex_pair t.1 t.2).choose_spec.1,
        (hex_pair t.1 t.2).choose_spec.2.choose,
        (hex_pair t.1 t.2).choose_spec.2.choose_spec.1,
        (hex_pair t.1 t.2).choose_spec.2.choose_spec.2, rfl⟩
    · rintro ⟨t, ht_gen, hcard, u, hu, v, hv, huv, rfl⟩
      have htG₂ : t ∈ G₂ := Finset.mem_filter.mpr ⟨ht_gen, hcard⟩
      refine ⟨⟨t, htG₂⟩, ?_⟩
      set u₀ := (hex_pair t htG₂).choose
      set v₀ := (hex_pair t htG₂).choose_spec.2.choose
      have hu₀ : u₀ ∈ fiberFinset hA t := (hex_pair t htG₂).choose_spec.1
      have hv₀ : v₀ ∈ fiberFinset hA t := (hex_pair t htG₂).choose_spec.2.choose_spec.1
      have huv₀ : u₀ ≠ v₀ := (hex_pair t htG₂).choose_spec.2.choose_spec.2
      have hset : ({u, v} : Finset (ι →₀ ℕ)) = fiberFinset hA t :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
          (by rw [Finset.card_pair huv, hcard])
      have hu₀_mem : u₀ ∈ ({u, v} : Finset (ι →₀ ℕ)) := hset ▸ hu₀
      have hv₀_mem : v₀ ∈ ({u, v} : Finset (ι →₀ ℕ)) := hset ▸ hv₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem hv₀_mem
      change s(u₀, v₀) = s(u, v)
      rcases hu₀_mem with h1 | h1 <;> rcases hv₀_mem with h2 | h2
      · exact (huv₀ (h1.trans h2.symm)).elim
      · rw [h1, h2]
      · rw [h1, h2]; exact Sym2.eq_swap
      · exact (huv₀ (h1.trans h2.symm)).elim
  rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_coe]

private def sym2Count (a : Fin 3) : Sym2 (Fin 3) → ℤ :=
  Sym2.lift ⟨fun x y ↦ (if x = a then 1 else 0) + (if y = a then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩

private lemma sym2Count_mk (a x y : Fin 3) :
    sym2Count a s(x, y) = (if x = a then 1 else 0) + (if y = a then 1 else 0) :=
  rfl

private lemma sym2Count_inj {s₁ s₂ : Sym2 (Fin 3)}
    (h0 : sym2Count 0 s₁ = sym2Count 0 s₂) (h1 : sym2Count 1 s₁ = sym2Count 1 s₂) :
    s₁ = s₂ := by
  revert h0 h1
  induction s₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction s₂ using Sym2.ind with
    | _ x₂ y₂ =>
      fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide

private def deg2Target (s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)) : Fin 7 → ℤ :=
  fun r ↦ match r.1 with
    | 0 => 2
    | 1 => sym2Count 0 s.1
    | 2 => sym2Count 1 s.1
    | 3 => sym2Count 0 s.2.1
    | 4 => sym2Count 1 s.2.1
    | 5 => sym2Count 0 s.2.2
    | 6 => sym2Count 1 s.2.2
    | _ => 0

private lemma deg2Target_injective : Function.Injective deg2Target := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have ha : a₁ = a₂ := sym2Count_inj (congr_fun h 1) (congr_fun h 2)
  have hb : b₁ = b₂ := sym2Count_inj (congr_fun h 3) (congr_fun h 4)
  have hc : c₁ = c₂ := sym2Count_inj (congr_fun h 5) (congr_fun h 6)
  rw [ha, hb, hc]

private lemma configMul_deg2Pair_eq_deg2Target (p q : Cube) :
    configMul segreCubeMatrix (deg2Pair p q) =
      deg2Target (s(p.1, q.1), s(p.2.1, q.2.1), s(p.2.2, q.2.2)) := by
  rcases p with ⟨i₁, j₁, l₁⟩; rcases q with ⟨i₂, j₂, l₂⟩; ext r
  rw [deg2Pair, configMul_add, configMul_single, configMul_single]
  simp only [Pi.add_apply, one_smul, configCols_apply, segreCubeMatrix, Matrix.of_apply,
    deg2Target, sym2Count_mk]
  fin_cases r <;> simp only [Fin.val_eq_zero_iff, Fin.ext_iff, Fin.val_one]; norm_num

private lemma eq_single_add_of_sum_succ {α : Type*} [Fintype α]
    {u : α →₀ ℕ} {n : ℕ} (hsum : ∑ x : α, u x = n + 1) :
    ∃ p : α, ∃ u' : α →₀ ℕ, u = Finsupp.single p 1 + u' ∧ ∑ x : α, u' x = n := by
  classical
  have hex : ∃ p : α, 0 < u p := by
    by_contra hc; push Not at hc
    have h0 : ∑ x : α, u x = 0 := Finset.sum_eq_zero fun x _ ↦ Nat.eq_zero_of_le_zero (hc x)
    omega
  obtain ⟨p, hp⟩ := hex
  let u' : α →₀ ℕ := u - Finsupp.single p 1
  have hu_eq : u = Finsupp.single p 1 + u' := by
    rw [add_comm]; exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp)).symm
  have hadd : ∑ x : α, u x = ∑ x : α, (Finsupp.single p 1 : α →₀ ℕ) x + ∑ x : α, u' x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hu_eq, Finsupp.coe_add, Pi.add_apply]
  have hsp : ∑ x : α, (Finsupp.single p 1 : α →₀ ℕ) x = 1 :=
    (Finset.sum_eq_single p (f := fun x : α ↦ (Finsupp.single p 1 : α →₀ ℕ) x)
      (fun b _ hbp ↦ Finsupp.single_eq_of_ne hbp)
      fun hm ↦ (hm (Finset.mem_univ p)).elim).trans Finsupp.single_eq_same
  exact ⟨p, u', hu_eq, by omega⟩

private lemma eq_deg2Pair_of_deg_two {u : Cube →₀ ℕ}
    (hdeg : configMul segreCubeMatrix u 0 = 2) : ∃ p q : Cube, u = deg2Pair p q := by
  have hsum : ∑ x : Cube, u x = 2 := by
    rw [← segreCubeDeg_def]
    have h0 := configMul_segreCubeMatrix_zero u; rw [hdeg] at h0; exact_mod_cast h0.symm
  obtain ⟨p, u', rfl, hsum1⟩ := eq_single_add_of_sum_succ hsum
  obtain ⟨q, u'', rfl, hsum0⟩ := eq_single_add_of_sum_succ hsum1
  have hu''0 : u'' = 0 := by
    ext x; exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans hsum0.le)
  exact ⟨p, q, by rw [hu''0, add_zero, deg2Pair]⟩

private lemma mem_fiberFinset_deg2Target_iff
    {s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)} {u : Cube →₀ ℕ} :
    u ∈ fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s) ↔
      ∃ p q : Cube, u = deg2Pair p q ∧
        s(p.1, q.1) = s.1 ∧ s(p.2.1, q.2.1) = s.2.1 ∧ s(p.2.2, q.2.2) = s.2.2 := by
  rw [mem_fiberFinset_iff]; constructor
  · intro hu
    obtain ⟨p, q, rfl⟩ := eq_deg2Pair_of_deg_two (by rw [hu]; rfl)
    have heq := deg2Target_injective ((configMul_deg2Pair_eq_deg2Target p q).symm.trans hu)
    exact ⟨p, q, rfl, congrArg Prod.fst heq,
      congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
  · rintro ⟨p, q, rfl, h1, h2, h3⟩; rw [configMul_deg2Pair_eq_deg2Target, h1, h2, h3]

private lemma deg2Target_mem_affineSemigroup (s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)) :
    deg2Target s ∈ affineSemigroup segreCubeMatrix := by
  rcases s with ⟨s₁, s₂, s₃⟩
  induction s₁ using Sym2.ind with | _ i₁ i₂ =>
  induction s₂ using Sym2.ind with | _ j₁ j₂ =>
  induction s₃ using Sym2.ind with | _ l₁ l₂ =>
  exact mem_affineSemigroup_iff.mpr
    ⟨deg2Pair (i₁, j₁, l₁) (i₂, j₂, l₂), configMul_deg2Pair_eq_deg2Target _ _⟩

private lemma exists_deg2Target_of_deg_two {t : Fin 7 → ℤ}
    (ht : t ∈ affineSemigroup segreCubeMatrix) (ht0 : t 0 = 2) :
    ∃ s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3), t = deg2Target s := by
  obtain ⟨u, rfl⟩ := mem_affineSemigroup_iff.mp ht
  obtain ⟨p, q, rfl⟩ := eq_deg2Pair_of_deg_two ht0
  exact ⟨(s(p.1, q.1), s(p.2.1, q.2.1), s(p.2.2, q.2.2)), configMul_deg2Pair_eq_deg2Target p q⟩

private lemma fiberGraph_deg_two_eq_bot {t : Fin 7 → ℤ} (ht0 : t 0 = 2) :
    fiberGraph segreCubeMatrix t = ⊥ := by
  ext u v; simp only [fiberGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
  intro hne x hux hvx
  obtain ⟨p₁, p₂, hu_eq⟩ := eq_deg2Pair_of_deg_two (by rw [mem_fiberSet_iff.mp u.2, ht0])
  obtain ⟨q₁, q₂, hv_eq⟩ := eq_deg2Pair_of_deg_two (by rw [mem_fiberSet_iff.mp v.2, ht0])
  have hmul : configMul segreCubeMatrix (deg2Pair p₁ p₂) =
      configMul segreCubeMatrix (deg2Pair q₁ q₂) := by
    rw [← hu_eq, ← hv_eq, mem_fiberSet_iff.mp u.2, mem_fiberSet_iff.mp v.2]
  have hne_val : deg2Pair p₁ p₂ ≠ deg2Pair q₁ q₂ := fun h ↦
    hne (Subtype.ext (hu_eq.trans (h.trans hv_eq.symm)))
  exact Finset.disjoint_left.mp (disjoint_support_deg2Pair_of_configMul_eq hmul hne_val)
    (Finsupp.mem_support_iff.mpr (hu_eq ▸ Nat.ne_of_gt hux))
    (Finsupp.mem_support_iff.mpr (hv_eq ▸ Nat.ne_of_gt hvx))

private def diagSym2Finset : Finset (Sym2 (Fin 3)) := {s(0, 0), s(1, 1), s(2, 2)}
private def offSym2Finset : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2), s(1, 2)}
private lemma card_diagSym2Finset : diagSym2Finset.card = 3 := by decide
private lemma card_offSym2Finset : offSym2Finset.card = 3 := by decide
private lemma disjoint_diag_off_sym2 : Disjoint diagSym2Finset offSym2Finset := by decide
private lemma mem_diagSym2Finset_iff (a : Sym2 (Fin 3)) :
    a ∈ diagSym2Finset ↔ a.IsDiag := by revert a; decide
private lemma mem_offSym2Finset_iff (a : Sym2 (Fin 3)) :
    a ∈ offSym2Finset ↔ ¬ a.IsDiag := by revert a; decide

private lemma exists_of_isDiag {a : Sym2 (Fin 3)} (ha : a.IsDiag) :
    ∃ x : Fin 3, a = s(x, x) := by
  induction a using Sym2.ind with | _ x y =>
  rw [Sym2.mk_isDiag_iff] at ha; exact ⟨x, congrArg (s(x, ·)) ha.symm⟩

private lemma exists_of_not_isDiag {a : Sym2 (Fin 3)} (ha : ¬ a.IsDiag) :
    ∃ x y : Fin 3, x ≠ y ∧ a = s(x, y) := by
  induction a using Sym2.ind with | _ x y =>
  rw [Sym2.mk_isDiag_iff] at ha; exact ⟨x, y, ha, rfl⟩

private lemma deg2Pair_ne_of_first_ne {p₁ q₁ p₂ q₂ : Cube}
    (h1 : p₁ ≠ p₂) (h2 : p₁ ≠ q₂) : deg2Pair p₁ q₁ ≠ deg2Pair p₂ q₂ := by
  intro heq
  have hval := congrArg (fun f : Cube →₀ ℕ ↦ f p₁) heq
  simp only [deg2Pair, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    ↓reduceIte, h1.symm, h2.symm] at hval
  omega

private lemma sym2_diag_eq_iff {a x y : Fin 3} : s(x, y) = s(a, a) ↔ x = a ∧ y = a := by
  rw [Sym2.eq_iff, or_self]

private lemma cube_eq {p : Cube} {a b c : Fin 3} (h1 : p.1 = a) (h2 : p.2.1 = b)
    (h3 : p.2.2 = c) : p = (a, b, c) :=
  Prod.ext h1 (Prod.ext h2 h3)

private lemma card_fiberFinset_le_one_of_two_isDiag
    {s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)}
    (h : (s.1.IsDiag ∧ s.2.1.IsDiag) ∨ (s.1.IsDiag ∧ s.2.2.IsDiag) ∨
      (s.2.1.IsDiag ∧ s.2.2.IsDiag)) :
    (fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  obtain ⟨p₁, q₁, rfl, hu1, hu2, hu3⟩ := mem_fiberFinset_deg2Target_iff.mp hu
  obtain ⟨p₂, q₂, rfl, hv1, hv2, hv3⟩ := mem_fiberFinset_deg2Target_iff.mp hv
  rcases h with ⟨hd1, hd2⟩ | ⟨hd1, hd3⟩ | ⟨hd2, hd3⟩
  · obtain ⟨a, ha⟩ := exists_of_isDiag hd1; obtain ⟨b, hb⟩ := exists_of_isDiag hd2
    obtain ⟨hp1a, hq1a⟩ := sym2_diag_eq_iff.mp (hu1.trans ha)
    obtain ⟨hp2a, hq2a⟩ := sym2_diag_eq_iff.mp (hv1.trans ha)
    obtain ⟨hp1b, hq1b⟩ := sym2_diag_eq_iff.mp (hu2.trans hb)
    obtain ⟨hp2b, hq2b⟩ := sym2_diag_eq_iff.mp (hv2.trans hb)
    rcases Sym2.eq_iff.mp (hu3.trans hv3.symm) with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · rw [cube_eq hp1a hp1b hc1, cube_eq hq1a hq1b hc2,
        cube_eq hp2a hp2b rfl, cube_eq hq2a hq2b rfl]
    · rw [cube_eq hp1a hp1b hc1, cube_eq hq1a hq1b hc2,
        cube_eq hp2a hp2b rfl, cube_eq hq2a hq2b rfl, deg2Pair_comm]
  · obtain ⟨a, ha⟩ := exists_of_isDiag hd1; obtain ⟨c, hc⟩ := exists_of_isDiag hd3
    obtain ⟨hp1a, hq1a⟩ := sym2_diag_eq_iff.mp (hu1.trans ha)
    obtain ⟨hp2a, hq2a⟩ := sym2_diag_eq_iff.mp (hv1.trans ha)
    obtain ⟨hp1c, hq1c⟩ := sym2_diag_eq_iff.mp (hu3.trans hc)
    obtain ⟨hp2c, hq2c⟩ := sym2_diag_eq_iff.mp (hv3.trans hc)
    rcases Sym2.eq_iff.mp (hu2.trans hv2.symm) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [cube_eq hp1a hb1 hp1c, cube_eq hq1a hb2 hq1c,
        cube_eq hp2a rfl hp2c, cube_eq hq2a rfl hq2c]
    · rw [cube_eq hp1a hb1 hp1c, cube_eq hq1a hb2 hq1c,
        cube_eq hp2a rfl hp2c, cube_eq hq2a rfl hq2c, deg2Pair_comm]
  · obtain ⟨b, hb⟩ := exists_of_isDiag hd2; obtain ⟨c, hc⟩ := exists_of_isDiag hd3
    obtain ⟨hp1b, hq1b⟩ := sym2_diag_eq_iff.mp (hu2.trans hb)
    obtain ⟨hp2b, hq2b⟩ := sym2_diag_eq_iff.mp (hv2.trans hb)
    obtain ⟨hp1c, hq1c⟩ := sym2_diag_eq_iff.mp (hu3.trans hc)
    obtain ⟨hp2c, hq2c⟩ := sym2_diag_eq_iff.mp (hv3.trans hc)
    rcases Sym2.eq_iff.mp (hu1.trans hv1.symm) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · rw [cube_eq ha1 hp1b hp1c, cube_eq ha2 hq1b hq1c,
        cube_eq rfl hp2b hp2c, cube_eq rfl hq2b hq2c]
    · rw [cube_eq ha1 hp1b hp1c, cube_eq ha2 hq1b hq1c,
        cube_eq rfl hp2b hp2c, cube_eq rfl hq2b hq2c, deg2Pair_comm]

private def twoOffFinset : Finset (Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)) :=
  (diagSym2Finset ×ˢ (offSym2Finset ×ˢ offSym2Finset)) ∪
    ((offSym2Finset ×ˢ (diagSym2Finset ×ˢ offSym2Finset)) ∪
      (offSym2Finset ×ˢ (offSym2Finset ×ˢ diagSym2Finset)))

private def threeOffFinset : Finset (Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)) :=
  offSym2Finset ×ˢ (offSym2Finset ×ˢ offSym2Finset)

private lemma card_twoOffFinset : twoOffFinset.card = 81 := by
  let A₁ := diagSym2Finset ×ˢ (offSym2Finset ×ˢ offSym2Finset)
  let A₂ := offSym2Finset ×ˢ (diagSym2Finset ×ˢ offSym2Finset)
  let A₃ := offSym2Finset ×ˢ (offSym2Finset ×ˢ diagSym2Finset)
  have hd123 : Disjoint A₁ (A₂ ∪ A₃) := Finset.disjoint_left.mpr fun s hs1 hs23 ↦ by
    have h1 := (Finset.mem_product.mp hs1).1
    rcases Finset.mem_union.mp hs23 with hs2 | hs3
    · exact Finset.disjoint_left.mp disjoint_diag_off_sym2 h1 (Finset.mem_product.mp hs2).1
    · exact Finset.disjoint_left.mp disjoint_diag_off_sym2 h1 (Finset.mem_product.mp hs3).1
  have hd23 : Disjoint A₂ A₃ := Finset.disjoint_left.mpr fun s hs2 hs3 ↦
    Finset.disjoint_left.mp disjoint_diag_off_sym2
      (Finset.mem_product.mp (Finset.mem_product.mp hs2).2).1
      (Finset.mem_product.mp (Finset.mem_product.mp hs3).2).1
  change (A₁ ∪ (A₂ ∪ A₃)).card = 81
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd23]
  simp only [A₁, A₂, A₃, Finset.card_product, card_diagSym2Finset, card_offSym2Finset]

private lemma card_threeOffFinset : threeOffFinset.card = 27 := by
  simp only [threeOffFinset, Finset.card_product, card_offSym2Finset]

private lemma card_two_of_emb {s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)}
    (emb : Fin 3 × Fin 3 → Cube) (hemb : Function.Injective emb)
    {x₀ x₁ y₀ y₁ : Fin 3} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (hmem0 : deg2Pair (emb (x₀, y₀)) (emb (x₁, y₁)) ∈
      fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s))
    (hmem1 : deg2Pair (emb (x₀, y₁)) (emb (x₁, y₀)) ∈
      fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s))
    (hcov : ∀ u ∈ fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s),
      u = deg2Pair (emb (x₀, y₀)) (emb (x₁, y₁)) ∨
        u = deg2Pair (emb (x₀, y₁)) (emb (x₁, y₀))) :
    (fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s)).card = 2 := by
  classical
  have hne : deg2Pair (emb (x₀, y₀)) (emb (x₁, y₁)) ≠ deg2Pair (emb (x₀, y₁)) (emb (x₁, y₀)) :=
    deg2Pair_ne_of_first_ne
      (fun h ↦ hy (congrArg Prod.snd (hemb h)))
      (fun h ↦ hx (congrArg Prod.fst (hemb h)))
  have heq : fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s) =
      {deg2Pair (emb (x₀, y₀)) (emb (x₁, y₁)), deg2Pair (emb (x₀, y₁)) (emb (x₁, y₀))} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hcov u, fun h ↦ h.elim (fun hu ↦ hu ▸ hmem0) (fun hu ↦ hu ▸ hmem1)⟩
  rw [heq, Finset.card_pair hne]

private lemma card_fiberFinset_eq_two_of_mem_twoOffFinset
    {s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)} (hs : s ∈ twoOffFinset) :
    (fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s)).card = 2 := by
  rcases s with ⟨s₁, s₂, s₃⟩
  simp only [twoOffFinset, Finset.mem_union, Finset.mem_product,
    mem_diagSym2Finset_iff, mem_offSym2Finset_iff] at hs
  rcases hs with ⟨hd1, ho2, ho3⟩ | ⟨ho1, hd2, ho3⟩ | ⟨ho1, ho2, hd3⟩
  · obtain ⟨a, rfl⟩ := exists_of_isDiag hd1
    obtain ⟨b₀, b₁, hb, rfl⟩ := exists_of_not_isDiag ho2
    obtain ⟨c₀, c₁, hc, rfl⟩ := exists_of_not_isDiag ho3
    refine card_two_of_emb (fun bc ↦ (a, bc.1, bc.2))
      (fun p q h ↦ Prod.ext (congrArg (fun x : Cube ↦ x.2.1) h)
        (congrArg (fun x : Cube ↦ x.2.2) h)) hb hc
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, rfl, rfl⟩)
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, rfl, Sym2.eq_swap⟩) fun u hu ↦ ?_
    obtain ⟨p, q, rfl, h1, h2, h3⟩ := mem_fiberFinset_deg2Target_iff.mp hu
    obtain ⟨hp1, hq1⟩ := sym2_diag_eq_iff.mp h1
    rcases Sym2.eq_iff.mp h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
      rcases Sym2.eq_iff.mp h3 with ⟨hp3, hq3⟩ | ⟨hp3, hq3⟩
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
  · obtain ⟨a₀, a₁, ha, rfl⟩ := exists_of_not_isDiag ho1
    obtain ⟨b, rfl⟩ := exists_of_isDiag hd2
    obtain ⟨c₀, c₁, hc, rfl⟩ := exists_of_not_isDiag ho3
    refine card_two_of_emb (fun ac ↦ (ac.1, b, ac.2))
      (fun p q h ↦ Prod.ext (congrArg (fun x : Cube ↦ x.1) h)
        (congrArg (fun x : Cube ↦ x.2.2) h)) ha hc
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, rfl, rfl⟩)
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, rfl, Sym2.eq_swap⟩) fun u hu ↦ ?_
    obtain ⟨p, q, rfl, h1, h2, h3⟩ := mem_fiberFinset_deg2Target_iff.mp hu
    obtain ⟨hp2, hq2⟩ := sym2_diag_eq_iff.mp h2
    rcases Sym2.eq_iff.mp h1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
      rcases Sym2.eq_iff.mp h3 with ⟨hp3, hq3⟩ | ⟨hp3, hq3⟩
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
  · obtain ⟨a₀, a₁, ha, rfl⟩ := exists_of_not_isDiag ho1
    obtain ⟨b₀, b₁, hb, rfl⟩ := exists_of_not_isDiag ho2
    obtain ⟨c, rfl⟩ := exists_of_isDiag hd3
    refine card_two_of_emb (fun ab ↦ (ab.1, ab.2, c))
      (fun p q h ↦ Prod.ext (congrArg (fun x : Cube ↦ x.1) h)
        (congrArg (fun x : Cube ↦ x.2.1) h)) ha hb
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, rfl, rfl⟩)
      (mem_fiberFinset_deg2Target_iff.mpr ⟨_, _, rfl, rfl, Sym2.eq_swap, rfl⟩) fun u hu ↦ ?_
    obtain ⟨p, q, rfl, h1, h2, h3⟩ := mem_fiberFinset_deg2Target_iff.mp hu
    obtain ⟨hp3, hq3⟩ := sym2_diag_eq_iff.mp h3
    rcases Sym2.eq_iff.mp h1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
      rcases Sym2.eq_iff.mp h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
    · exact Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
    · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])

private lemma card_fiberFinset_eq_four_of_mem_threeOffFinset
    {s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)} (hs : s ∈ threeOffFinset) :
    (fiberFinset isConfigMatrix_segreCubeMatrix (deg2Target s)).card = 4 := by
  classical
  rcases s with ⟨s₁, s₂, s₃⟩
  simp only [threeOffFinset, Finset.mem_product, mem_offSym2Finset_iff] at hs
  obtain ⟨ho1, ho2, ho3⟩ := hs
  obtain ⟨a₀, a₁, ha, rfl⟩ := exists_of_not_isDiag ho1
  obtain ⟨b₀, b₁, hb, rfl⟩ := exists_of_not_isDiag ho2
  obtain ⟨c₀, c₁, hc, rfl⟩ := exists_of_not_isDiag ho3
  let v₀₀ := deg2Pair (a₀, b₀, c₀) (a₁, b₁, c₁)
  let v₀₁ := deg2Pair (a₀, b₀, c₁) (a₁, b₁, c₀)
  let v₁₀ := deg2Pair (a₀, b₁, c₀) (a₁, b₀, c₁)
  let v₁₁ := deg2Pair (a₀, b₁, c₁) (a₁, b₀, c₀)
  have h00_01 : v₀₀ ≠ v₀₁ := deg2Pair_ne_of_first_ne
    (fun h ↦ hc (congrArg (fun x ↦ x.2.2) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have h00_10 : v₀₀ ≠ v₁₀ := deg2Pair_ne_of_first_ne
    (fun h ↦ hb (congrArg (fun x ↦ x.2.1) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have h00_11 : v₀₀ ≠ v₁₁ := deg2Pair_ne_of_first_ne
    (fun h ↦ hb (congrArg (fun x ↦ x.2.1) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have h01_10 : v₀₁ ≠ v₁₀ := deg2Pair_ne_of_first_ne
    (fun h ↦ hb (congrArg (fun x ↦ x.2.1) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have h01_11 : v₀₁ ≠ v₁₁ := deg2Pair_ne_of_first_ne
    (fun h ↦ hb (congrArg (fun x ↦ x.2.1) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have h10_11 : v₁₀ ≠ v₁₁ := deg2Pair_ne_of_first_ne
    (fun h ↦ hc (congrArg (fun x ↦ x.2.2) h)) (fun h ↦ ha (congrArg Prod.fst h))
  have heq : fiberFinset isConfigMatrix_segreCubeMatrix
      (deg2Target (s(a₀, a₁), s(b₀, b₁), s(c₀, c₁))) = {v₀₀, v₀₁, v₁₀, v₁₁} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton, mem_fiberFinset_deg2Target_iff]
    constructor
    · rintro ⟨p, q, rfl, h1, h2, h3⟩
      rcases Sym2.eq_iff.mp h1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;>
        rcases Sym2.eq_iff.mp h3 with ⟨hp3, hq3⟩ | ⟨hp3, hq3⟩
      · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])
      · exact Or.inr (Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3]))
      · exact Or.inr (Or.inr (Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])))
      · exact Or.inr (Or.inr (Or.inr (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3])))
      · exact Or.inr (Or.inr (Or.inr
          (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])))
      · exact Or.inr (Or.inr (Or.inl
          (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])))
      · exact Or.inr (Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm]))
      · exact Or.inl (by rw [cube_eq hp1 hp2 hp3, cube_eq hq1 hq2 hq3, deg2Pair_comm])
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(a₀, b₀, c₀), (a₁, b₁, c₁), rfl, rfl, rfl, rfl⟩
      · exact ⟨(a₀, b₀, c₁), (a₁, b₁, c₀), rfl, rfl, rfl, Sym2.eq_swap⟩
      · exact ⟨(a₀, b₁, c₀), (a₁, b₀, c₁), rfl, rfl, Sym2.eq_swap, rfl⟩
      · exact ⟨(a₀, b₁, c₁), (a₁, b₀, c₀), rfl, rfl, Sym2.eq_swap, Sym2.eq_swap⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair h10_11]
  · simp [h01_10, h01_11]
  · simp [h00_01, h00_10, h00_11]

private lemma sym2_triple_trichotomy (s : Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)) :
    s ∈ twoOffFinset ∨ s ∈ threeOffFinset ∨
      ((s.1.IsDiag ∧ s.2.1.IsDiag) ∨ (s.1.IsDiag ∧ s.2.2.IsDiag) ∨
        (s.2.1.IsDiag ∧ s.2.2.IsDiag)) := by
  rcases s with ⟨s₁, s₂, s₃⟩
  simp only [twoOffFinset, threeOffFinset, Finset.mem_union, Finset.mem_product,
    mem_diagSym2Finset_iff, mem_offSym2Finset_iff]
  by_cases h1 : s₁.IsDiag <;> by_cases h2 : s₂.IsDiag <;> by_cases h3 : s₃.IsDiag
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))
  · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3⟩)))
  · exact Or.inl (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)

private lemma generatingFiberFinset_segreCubeMatrix_eq :
    generatingFiberFinset isConfigMatrix_segreCubeMatrix =
      twoOffFinset.image deg2Target ∪ threeOffFinset.image deg2Target := by
  ext t
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro ht
    have ht0 : t 0 = 2 := generatingFiberFinset_segreCubeMatrix_deg_two ht
    have hbot := fiberGraph_deg_two_eq_bot ht0
    obtain ⟨ht_semi, hge2⟩ :=
      (mem_generatingFiberFinset_iff_of_bot isConfigMatrix_segreCubeMatrix hbot).mp ht
    obtain ⟨s, rfl⟩ := exists_deg2Target_of_deg_two ht_semi ht0
    rcases sym2_triple_trichotomy s with hs2 | hs3 | hdiag
    · exact Or.inl ⟨s, hs2, rfl⟩
    · exact Or.inr ⟨s, hs3, rfl⟩
    · have hle1 := card_fiberFinset_le_one_of_two_isDiag hdiag
      omega
  · rintro (⟨s, hs2, rfl⟩ | ⟨s, hs3, rfl⟩)
    · have hbot : fiberGraph segreCubeMatrix (deg2Target s) = ⊥ := fiberGraph_deg_two_eq_bot rfl
      rw [mem_generatingFiberFinset_iff_of_bot isConfigMatrix_segreCubeMatrix hbot,
        card_fiberFinset_eq_two_of_mem_twoOffFinset hs2]
      exact ⟨deg2Target_mem_affineSemigroup s, le_rfl⟩
    · have hbot : fiberGraph segreCubeMatrix (deg2Target s) = ⊥ := fiberGraph_deg_two_eq_bot rfl
      rw [mem_generatingFiberFinset_iff_of_bot isConfigMatrix_segreCubeMatrix hbot,
        card_fiberFinset_eq_four_of_mem_threeOffFinset hs3]
      exact ⟨deg2Target_mem_affineSemigroup s, by omega⟩

private lemma disjoint_image_twoOff_threeOff :
    Disjoint (twoOffFinset.image deg2Target) (threeOffFinset.image deg2Target) := by
  rw [Finset.disjoint_left]
  rintro t ht2 ht3
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ht2
  obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp ht3
  have hc1 := card_fiberFinset_eq_two_of_mem_twoOffFinset hs₁
  have hc2 := card_fiberFinset_eq_four_of_mem_threeOffFinset hs₂
  rw [heq] at hc2
  omega

/-- Exact count of minimal Markov bases for `segreCubeMatrix` ($16^{27}$). -/
theorem countMarkov_segreCubeMatrix :
    countMarkov isConfigMatrix_segreCubeMatrix =
      324518553658426726783156020576256 := by
  rw [countMarkov_def, generatingFiberFinset_segreCubeMatrix_eq,
    Finset.prod_union disjoint_image_twoOff_threeOff]
  have hp2 : ∏ t ∈ twoOffFinset.image deg2Target,
      fiberMarkovFactor isConfigMatrix_segreCubeMatrix t = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [fiberMarkovFactor_eq_of_bot isConfigMatrix_segreCubeMatrix (fiberGraph_deg_two_eq_bot rfl),
      card_fiberFinset_eq_two_of_mem_twoOffFinset hs]
    norm_num
  have hp4 : ∏ t ∈ threeOffFinset.image deg2Target,
      fiberMarkovFactor isConfigMatrix_segreCubeMatrix t = 16 ^ 27 := by
    have hconst : ∀ t ∈ threeOffFinset.image deg2Target,
        fiberMarkovFactor isConfigMatrix_segreCubeMatrix t = 16 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rw [fiberMarkovFactor_eq_of_bot isConfigMatrix_segreCubeMatrix
          (fiberGraph_deg_two_eq_bot rfl),
        card_fiberFinset_eq_four_of_mem_threeOffFinset hs]
      norm_num
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_image_of_injective _ deg2Target_injective, card_threeOffFinset]
  rw [hp2, hp4, one_mul]
  norm_num

/-- **Exact count of minimal Markov bases for the Segre matrix $A''$**: the $7 \times 27$ Segre
configuration matrix of $\mathbb{P}^2 \times \mathbb{P}^2 \times \mathbb{P}^2$ has
$16^{27} = 324518553658426726783156020576256$ minimal Markov bases. -/
theorem countMarkov_segreMatrix :
    countMarkov isConfigMatrix_segreMatrix =
      324518553658426726783156020576256 := by
  rw [countMarkov_submatrix_eq isConfigMatrix_segreMatrix isConfigMatrix_segreCubeMatrix
    segreColEquiv segreMatrix_eq_submatrix, countMarkov_segreCubeMatrix]

/-- **Exact cardinality of the indispensable set $S(A'')$**: over any nontrivial commutative ring
`k`, `segreMatrix` has exactly $81$ indispensable toric pairs. -/
theorem ncard_indispensableSet_segreMatrix {k : Type*} [CommRing k] [Nontrivial k] :
    (indispensableSet k segreMatrix).ncard = 81 := by
  rw [segreMatrix_eq_submatrix,
    ncard_indispensableSet_submatrix_id isConfigMatrix_segreCubeMatrix segreColEquiv,
    ncard_indispensableSet_eq_card_filter_two isConfigMatrix_segreCubeMatrix]
  have hfilt : ((generatingFiberFinset isConfigMatrix_segreCubeMatrix).filter
      fun t ↦ (fiberFinset isConfigMatrix_segreCubeMatrix t).card = 2) =
      twoOffFinset.image deg2Target := by
    ext t
    rw [Finset.mem_filter, generatingFiberFinset_segreCubeMatrix_eq, Finset.mem_union]
    constructor
    · rintro ⟨ht2 | ht4, hcard⟩
      · exact ht2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht4
        rw [card_fiberFinset_eq_four_of_mem_threeOffFinset hs] at hcard
        omega
    · intro ht2
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht2
      exact ⟨Or.inl ht2, card_fiberFinset_eq_two_of_mem_twoOffFinset hs⟩
  rw [hfilt, Finset.card_image_of_injective _ deg2Target_injective, card_twoOffFinset]

/-- **Exact cardinality of `universalMarkovFinset` for the Segre matrix $A''$**: `segreMatrix` has
$81 \cdot 1 + 27 \cdot 6 = 243$ universal Markov basis pairs. -/
theorem card_universalMarkovFinset_segreMatrix :
    (universalMarkovFinset isConfigMatrix_segreMatrix).card = 243 := by
  rw [card_universalMarkovFinset_submatrix_eq isConfigMatrix_segreMatrix
      isConfigMatrix_segreCubeMatrix segreColEquiv segreMatrix_eq_submatrix,
    card_universalMarkovFinset, generatingFiberFinset_segreCubeMatrix_eq,
    Finset.sum_union disjoint_image_twoOff_threeOff]
  have hs2 : ∑ t ∈ twoOffFinset.image deg2Target,
      ((fiberFinset isConfigMatrix_segreCubeMatrix t).card ^ 2 -
        ∑ c : FiberComp isConfigMatrix_segreCubeMatrix t,
          (componentVertFinset isConfigMatrix_segreCubeMatrix t c.1).card ^ 2) / 2 = 81 := by
    have hconst : ∀ t ∈ twoOffFinset.image deg2Target,
        ((fiberFinset isConfigMatrix_segreCubeMatrix t).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_segreCubeMatrix t,
            (componentVertFinset isConfigMatrix_segreCubeMatrix t c.1).card ^ 2) / 2 = 1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rw [sum_sq_componentVertFinset_of_bot isConfigMatrix_segreCubeMatrix
          (fiberGraph_deg_two_eq_bot rfl),
        card_fiberFinset_eq_two_of_mem_twoOffFinset hs]
      norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_image_of_injective _ deg2Target_injective, card_twoOffFinset,
      smul_eq_mul, mul_one]
  have hs4 : ∑ t ∈ threeOffFinset.image deg2Target,
      ((fiberFinset isConfigMatrix_segreCubeMatrix t).card ^ 2 -
        ∑ c : FiberComp isConfigMatrix_segreCubeMatrix t,
          (componentVertFinset isConfigMatrix_segreCubeMatrix t c.1).card ^ 2) / 2 = 162 := by
    have hconst : ∀ t ∈ threeOffFinset.image deg2Target,
        ((fiberFinset isConfigMatrix_segreCubeMatrix t).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_segreCubeMatrix t,
            (componentVertFinset isConfigMatrix_segreCubeMatrix t c.1).card ^ 2) / 2 = 6 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rw [sum_sq_componentVertFinset_of_bot isConfigMatrix_segreCubeMatrix
          (fiberGraph_deg_two_eq_bot rfl),
        card_fiberFinset_eq_four_of_mem_threeOffFinset hs]
      norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_image_of_injective _ deg2Target_injective, card_threeOffFinset,
      smul_eq_mul]
  rw [hs2, hs4]

/-- **Exact cardinality of the universal Markov basis $U(A'')$**: over any nontrivial commutative
ring `k`, `(universalMarkovBasis k segreMatrix).ncard = 243`. -/
theorem ncard_universalMarkovBasis_segreMatrix {k : Type*} [CommRing k] [Nontrivial k] :
    (universalMarkovBasis k segreMatrix).ncard = 243 := by
  rw [← coe_universalMarkovFinset_eq_universalMarkovBasis isConfigMatrix_segreMatrix,
    Set.ncard_coe_finset, card_universalMarkovFinset_segreMatrix]

end Degree2Classification

end Papers.arxiv_2502_19031

end
