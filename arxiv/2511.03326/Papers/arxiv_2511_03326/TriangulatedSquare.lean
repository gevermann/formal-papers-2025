module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_03326.Homology

import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Triangulated Boundary of a Square Homology Computation (`arXiv:2511.03326`, Section 6.1)

Formalization of the triangulated-square homology computation in Section 6 (*Computation of
Homology Group of Simplicial Complex*, `5HomologyGroups.tex`, lines 1582–1743, including the
TikZ orientation diagram Figure 6, *Triangulated Boundary of Square*) of Sanjay Mishra,
*Simplicial Homology Groups* (`arXiv:2511.03326`).

## Main declarations

- **Simplices, orientations, and chain bases on `triangulatedSquareComplex`**:
  - `Papers.arxiv_2511_03326.tsqV0`–`Papers.arxiv_2511_03326.tsqV3`,
    `Papers.arxiv_2511_03326.tsqE1`–`Papers.arxiv_2511_03326.tsqE5`,
    `Papers.arxiv_2511_03326.tsqS1`,
    `Papers.arxiv_2511_03326.tsqS2`,
    `Papers.arxiv_2511_03326.tsqOrient0`,
    `Papers.arxiv_2511_03326.tsqOrient1`,
    `Papers.arxiv_2511_03326.triangulatedSquareChain0Equiv`,
    `Papers.arxiv_2511_03326.triangulatedSquareChain1Equiv`,
    `Papers.arxiv_2511_03326.triangulatedSquareChain2Equiv`,
    `Papers.arxiv_2511_03326.triangulatedSquareChain3_subsingleton`.
- **Boundary operators `∂₂` and `∂₁`, matrix `[∂₁]`, ranks, and homology**:
  - `Papers.arxiv_2511_03326.triangulatedSquare_03_eq_neg_e4`,
    `Papers.arxiv_2511_03326.triangulatedSquare_d2_s1`,
    `Papers.arxiv_2511_03326.triangulatedSquare_d2_s2`,
    `Papers.arxiv_2511_03326.triangulatedSquare_d2_linearIndependent`,
    `Papers.arxiv_2511_03326.triangulatedSquare_boundaries1_iff`,
    `Papers.arxiv_2511_03326.triangulatedSquare_d1_e1`–
    `Papers.arxiv_2511_03326.triangulatedSquare_d1_e5`,
    `Papers.arxiv_2511_03326.triangulatedSquareMatrix1`,
    `Papers.arxiv_2511_03326.triangulatedSquare_d1_matrix_eq`,
    `Papers.arxiv_2511_03326.orientedBoundaryMatrix_triangulatedSquare_eq`,
    `Papers.arxiv_2511_03326.triangulatedSquare_cycles1_iff`,
    `Papers.arxiv_2511_03326.triangulatedSquareCycles1EquivIntProd`,
    `Papers.arxiv_2511_03326.triangulatedSquare_boundaries1_eq_cycles1`,
    `Papers.arxiv_2511_03326.triangulatedSquare_rank_computations`,
    `Papers.arxiv_2511_03326.triangulatedSquare_homology1_subsingleton`,
    `Papers.arxiv_2511_03326.triangulatedSquareHomology0EquivInt`,
    `Papers.arxiv_2511_03326.triangulatedSquare_homology2_subsingleton`.

## Source correspondence

- `5HomologyGroups.tex`
  (Example 6.3, *Homology Group of Triangulated Boundary of Square*, lines 1582–1743):
  `tsqV0`–`tsqV3`, `tsqE1`–`tsqE5`, `tsqS1`, `tsqS2`, `triangulatedSquareChain0Equiv`,
  `triangulatedSquareChain1Equiv`, `triangulatedSquareChain2Equiv`,
  `triangulatedSquareChain3_subsingleton`, `triangulatedSquare_03_eq_neg_e4`,
  `triangulatedSquare_d2_s1`, `triangulatedSquare_d2_s2`,
  `triangulatedSquare_d2_linearIndependent`, `triangulatedSquare_boundaries1_iff`,
  `triangulatedSquare_d1_e1`–`triangulatedSquare_d1_e5`, `triangulatedSquareMatrix1`,
  `triangulatedSquare_d1_matrix_eq`, `orientedBoundaryMatrix_triangulatedSquare_eq`,
  `triangulatedSquare_cycles1_iff`, `triangulatedSquareCycles1EquivIntProd`,
  `triangulatedSquare_boundaries1_eq_cycles1`, `triangulatedSquare_rank_computations`,
  `triangulatedSquare_homology1_subsingleton`, `triangulatedSquareHomology0EquivInt`,
  `triangulatedSquare_homology2_subsingleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### Private helpers -/

private lemma orientedSimplex_zero_eq_of_face_tsq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {σ τ : K.OrientedSimplex 0}
    (hface : σ.face = τ.face) : σ = τ := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω')

private lemma orientedSimplex_eq_or_opp_tsq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    {σ τ : K.OrientedSimplex p} (hface : σ.face = τ.face) :
    σ = τ ∨ σ = τ.opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  rcases SimplexOrientation.eq_or_eq_opposite hp ω ω' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma elem_zero_of_face_tsq {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (ht.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans hs))

private lemma cell_ne_tsq {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : s ≠ t) : σ.face ≠ τ.face :=
  fun h ↦ hne (hs.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans ht))

private lemma ofTuple_comp_eq_of_pointwise {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} {g₁ g₂ : Fin (p + 1) → ι}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K)
    (h : ∀ i : Fin (p + 1), g₁ i = g₂ i) :
    OrientedSimplex.ofTuple K g₁ hg₁ hK₁ = OrientedSimplex.ofTuple K g₂ hg₂ hK₂ :=
  (OrientedSimplex.ofTuple_eq_ofTuple_iff K hg₁ hg₂ hK₁ hK₂).mpr
    ⟨1, Subgroup.one_mem _, funext h⟩

private lemma boundary_edge_ofTuple_tsq {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {a b : ι}
    (inj : Function.Injective ![a, b]) (hm : Finset.univ.image ![a, b] ∈ K)
    {va vb : K.OrientedSimplex 0} (hva : va.face.1.1 = {a}) (hvb : vb.face.1.1 = {b}) :
    orientedBoundary K 0 (elementaryChain (OrientedSimplex.ofTuple K ![a, b] inj hm)) =
      elementaryChain vb - elementaryChain va := by
  have hmem : ∀ x : ι, Finset.univ.image (fun _ : Fin 1 ↦ x) ∈ K := fun x ↦ by
    have hs : Finset.univ.image (fun _ : Fin 1 ↦ x) = {x} := by ext y; simp
    rw [hs]; exact K.singleton_mem x
  rw [orientedBoundary_elementaryChain_zero_succ K ![a, b] inj hm (hmem b) (hmem a)]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face_tsq (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hvb]; ext y; simp [Matrix.cons_val_one, Matrix.cons_val_fin_one]))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face_tsq (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hva]; ext y; simp [Matrix.cons_val_zero]))))

private lemma boundary_triple_ofTuple {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {x y z : ι}
    (inj : Function.Injective ![x, y, z]) (hm : Finset.univ.image ![x, y, z] ∈ K)
    (hyz : Finset.univ.image ![y, z] ∈ K) (hxz : Finset.univ.image ![x, z] ∈ K)
    (hxy : Finset.univ.image ![x, y] ∈ K)
    {eyz exz exy : K.OrientedSimplex 1}
    (injyz : Function.Injective ![y, z]) (hyz' : Finset.univ.image ![y, z] ∈ K)
    (injxz : Function.Injective ![x, z]) (hxz' : Finset.univ.image ![x, z] ∈ K)
    (injxy : Function.Injective ![x, y]) (hxy' : Finset.univ.image ![x, y] ∈ K)
    (eqyz : OrientedSimplex.ofTuple K ![y, z] injyz hyz' = eyz)
    (eqxz : OrientedSimplex.ofTuple K ![x, z] injxz hxz' = exz)
    (eqxy : OrientedSimplex.ofTuple K ![x, y] injxy hxy' = exy) :
    orientedBoundary K 1 (elementaryChain (OrientedSimplex.ofTuple K ![x, y, z] inj hm)) =
      elementaryChain eyz - elementaryChain exz + elementaryChain exy := by
  have hKi : ∀ i : Fin 3, Finset.univ.image (![x, y, z] ∘ i.succAbove) ∈ K := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      have h0 : ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (0 : Fin 3).succAbove) ∈ K; rw [h0]; exact hyz
    | 1, _ =>
      have h1 : ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (1 : Fin 3).succAbove) ∈ K; rw [h1]; exact hxz
    | 2, _ =>
      have h2 : ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (2 : Fin 3).succAbove) ∈ K; rw [h2]; exact hxy
  rw [orientedBoundary_elementaryChain_ofTuple K ![x, y, z] inj hm hKi, Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple K (![x, y, z] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = eyz from by
        rw [← eqyz]; exact ofTuple_comp_eq_of_pointwise K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![x, y, z] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = exz from by
        rw [← eqxz]; exact ofTuple_comp_eq_of_pointwise K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![x, y, z] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = exy from by
        rw [← eqxy]; exact ofTuple_comp_eq_of_pointwise K _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma tsq_combo4_eval {K : AbstractSimplicialComplex (Fin 4)} {p : ℕ}
    (s : Fin 4 → K.OrientedSimplex p) (f : Fin 4 → Finset (Fin 4))
    (hface : ∀ j, (s j).face.1.1 = f j) (hinj : Function.Injective f)
    (v : Fin 4 → ℤ) (i : Fin 4) :
    (v 0 • elementaryChain (s 0) + v 1 • elementaryChain (s 1) +
      v 2 • elementaryChain (s 2) + v 3 • elementaryChain (s 3)) (s i) = v i := by
  have hz : ∀ j ≠ i, elementaryChain (s j) (s i) = 0 := fun j hj ↦
    elem_zero_of_face_tsq (hface j) (hface i) fun h ↦ hj (hinj h).symm
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 2 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]

private lemma tsq_combo5_eval
    (s : Fin 5 → triangulatedSquareComplex.OrientedSimplex 1)
    (f : Fin 5 → Finset (Fin 4))
    (hface : ∀ j, (s j).face.1.1 = f j) (hinj : Function.Injective f)
    (v : Fin 5 → ℤ) (i : Fin 5) :
    (v 0 • elementaryChain (s 0) + v 1 • elementaryChain (s 1) +
      v 2 • elementaryChain (s 2) + v 3 • elementaryChain (s 3) +
      v 4 • elementaryChain (s 4)) (s i) = v i := by
  have hz : ∀ j ≠ i, elementaryChain (s j) (s i) = 0 := fun j hj ↦
    elem_zero_of_face_tsq (hface j) (hface i) fun h ↦ hj (hinj h).symm
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · simp [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)]
  · simp [hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 3 (by decide), hz 4 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 4 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]

/-! ### Triangulated boundary of a square -/

section TriangulatedSquareExample

/-- Oriented `0`-simplex `[0]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqV0 : triangulatedSquareComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![0] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqV0_face : tsqV0.face.1.1 = {0} := by
  rw [tsqV0, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[1]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqV1 : triangulatedSquareComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![1] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqV1_face : tsqV1.face.1.1 = {1} := by
  rw [tsqV1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[2]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqV2 : triangulatedSquareComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![2] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqV2_face : tsqV2.face.1.1 = {2} := by
  rw [tsqV2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[3]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqV3 : triangulatedSquareComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![3] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqV3_face : tsqV3.face.1.1 = {3} := by
  rw [tsqV3, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₁ = [0, 1]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqE1 : triangulatedSquareComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![0, 1] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqE1_face : tsqE1.face.1.1 = {0, 1} := by
  rw [tsqE1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₂ = [1, 2]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqE2 : triangulatedSquareComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![1, 2] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqE2_face : tsqE2.face.1.1 = {1, 2} := by
  rw [tsqE2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₃ = [2, 3]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqE3 : triangulatedSquareComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![2, 3] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqE3_face : tsqE3.face.1.1 = {2, 3} := by
  rw [tsqE3, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₄ = [3, 0]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqE4 : triangulatedSquareComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![3, 0] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqE4_face : tsqE4.face.1.1 = {0, 3} := by
  rw [tsqE4, OrientedSimplex.ofTuple_face]; decide

/-- Oriented diagonal `1`-simplex `e₅ = [0, 2]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqE5 : triangulatedSquareComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![0, 2] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqE5_face : tsqE5.face.1.1 = {0, 2} := by
  rw [tsqE5, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `σ₁ = [0, 1, 2]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqS1 : triangulatedSquareComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![0, 1, 2] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqS1_face : tsqS1.face.1.1 = {0, 1, 2} := by
  rw [tsqS1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `σ₂ = [0, 2, 3]` on `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqS2 : triangulatedSquareComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple triangulatedSquareComplex ![0, 2, 3] (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
@[simp] theorem tsqS2_face : tsqS2.face.1.1 = {0, 2, 3} := by
  rw [tsqS2, OrientedSimplex.ofTuple_face]; decide

/-- Orientation choice on `0`-cells of `triangulatedSquareComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqOrient0 : triangulatedSquareComplex.OrientationChoice 0 := fun c ↦ by
  classical
  exact
    if h0 : c = tsqV0.face then h0 ▸ tsqV0.orient
    else if h1 : c = tsqV1.face then h1 ▸ tsqV1.orient
    else if h2 : c = tsqV2.face then h2 ▸ tsqV2.orient
    else
      have h3 : c = tsqV3.face := by
        rcases mem_triangulatedSquareComplex_card_one_iff.mp ⟨c.1.2, c.2⟩ with h | h | h | h
        · exact (h0 (RealizationCell.ext (h.trans tsqV0_face.symm))).elim
        · exact (h1 (RealizationCell.ext (h.trans tsqV1_face.symm))).elim
        · exact (h2 (RealizationCell.ext (h.trans tsqV2_face.symm))).elim
        · exact RealizationCell.ext (h.trans tsqV3_face.symm)
      h3 ▸ tsqV3.orient

/-- Orientation choice on `1`-cells of `triangulatedSquareComplex` selecting
`e₁, e₂, e₃, e₄, e₅`. -/
@[nolint defsWithUnderscore]
noncomputable def tsqOrient1 : triangulatedSquareComplex.OrientationChoice 1 := fun c ↦ by
  classical
  exact
    if h1 : c = tsqE1.face then h1 ▸ tsqE1.orient
    else if h2 : c = tsqE2.face then h2 ▸ tsqE2.orient
    else if h3 : c = tsqE3.face then h3 ▸ tsqE3.orient
    else if h4 : c = tsqE4.face then h4 ▸ tsqE4.orient
    else
      have h5 : c = tsqE5.face := by
        rcases mem_triangulatedSquareComplex_card_two_iff.mp ⟨c.1.2, c.2⟩ with
            h | h | h | h | h
        · exact (h1 (RealizationCell.ext (h.trans tsqE1_face.symm))).elim
        · exact (h2 (RealizationCell.ext (h.trans tsqE2_face.symm))).elim
        · exact (h3 (RealizationCell.ext (h.trans tsqE3_face.symm))).elim
        · exact (h4 (RealizationCell.ext (h.trans tsqE4_face.symm))).elim
        · exact RealizationCell.ext (h.trans tsqE5_face.symm)
      h5 ▸ tsqE5.orient

private lemma tsqOrient0_eq {σ : triangulatedSquareComplex.OrientedSimplex 0}
    (h : tsqOrient0 σ.face = σ.orient) : tsqOrient0.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma tsqOrient1_eq {σ : triangulatedSquareComplex.OrientedSimplex 1}
    (h : tsqOrient1 σ.face = σ.orient) : tsqOrient1.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma tsqOrient0_0 : tsqOrient0.simplex tsqV0.face = tsqV0 :=
  tsqOrient0_eq (by classical simp [tsqOrient0])
private lemma tsqOrient0_1 : tsqOrient0.simplex tsqV1.face = tsqV1 :=
  tsqOrient0_eq (by classical simp [tsqOrient0, cell_ne_tsq tsqV1_face tsqV0_face (by decide)])
private lemma tsqOrient0_2 : tsqOrient0.simplex tsqV2.face = tsqV2 :=
  tsqOrient0_eq (by
    classical simp [tsqOrient0, cell_ne_tsq tsqV2_face tsqV0_face (by decide),
      cell_ne_tsq tsqV2_face tsqV1_face (by decide)])
private lemma tsqOrient0_3 : tsqOrient0.simplex tsqV3.face = tsqV3 :=
  tsqOrient0_eq (by
    classical simp [tsqOrient0, cell_ne_tsq tsqV3_face tsqV0_face (by decide),
      cell_ne_tsq tsqV3_face tsqV1_face (by decide),
      cell_ne_tsq tsqV3_face tsqV2_face (by decide)])

private lemma tsqOrient1_1 : tsqOrient1.simplex tsqE1.face = tsqE1 :=
  tsqOrient1_eq (by classical simp [tsqOrient1])
private lemma tsqOrient1_2 : tsqOrient1.simplex tsqE2.face = tsqE2 :=
  tsqOrient1_eq (by classical simp [tsqOrient1, cell_ne_tsq tsqE2_face tsqE1_face (by decide)])
private lemma tsqOrient1_3 : tsqOrient1.simplex tsqE3.face = tsqE3 :=
  tsqOrient1_eq (by
    classical simp [tsqOrient1, cell_ne_tsq tsqE3_face tsqE1_face (by decide),
      cell_ne_tsq tsqE3_face tsqE2_face (by decide)])
private lemma tsqOrient1_4 : tsqOrient1.simplex tsqE4.face = tsqE4 :=
  tsqOrient1_eq (by
    classical simp [tsqOrient1, cell_ne_tsq tsqE4_face tsqE1_face (by decide),
      cell_ne_tsq tsqE4_face tsqE2_face (by decide), cell_ne_tsq tsqE4_face tsqE3_face (by decide)])
private lemma tsqOrient1_5 : tsqOrient1.simplex tsqE5.face = tsqE5 :=
  tsqOrient1_eq (by
    classical simp [tsqOrient1, cell_ne_tsq tsqE5_face tsqE1_face (by decide),
      cell_ne_tsq tsqE5_face tsqE2_face (by decide), cell_ne_tsq tsqE5_face tsqE3_face (by decide),
      cell_ne_tsq tsqE5_face tsqE4_face (by decide)])

private lemma tsq_simplex0_eq_or (σ : triangulatedSquareComplex.OrientedSimplex 0) :
    σ = tsqV0 ∨ σ = tsqV1 ∨ σ = tsqV2 ∨ σ = tsqV3 := by
  rcases mem_triangulatedSquareComplex_card_one_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h | h
  · exact Or.inl (orientedSimplex_zero_eq_of_face_tsq
      (RealizationCell.ext (h.trans tsqV0_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_zero_eq_of_face_tsq
      (RealizationCell.ext (h.trans tsqV1_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_zero_eq_of_face_tsq
      (RealizationCell.ext (h.trans tsqV2_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (orientedSimplex_zero_eq_of_face_tsq
      (RealizationCell.ext (h.trans tsqV3_face.symm)))))

private lemma tsq_simplex1_eq_or (σ : triangulatedSquareComplex.OrientedSimplex 1) :
    (σ = tsqE1 ∨ σ = tsqE1.opposite (by omega)) ∨
    (σ = tsqE2 ∨ σ = tsqE2.opposite (by omega)) ∨
    (σ = tsqE3 ∨ σ = tsqE3.opposite (by omega)) ∨
    (σ = tsqE4 ∨ σ = tsqE4.opposite (by omega)) ∨
    (σ = tsqE5 ∨ σ = tsqE5.opposite (by omega)) := by
  rcases mem_triangulatedSquareComplex_card_two_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with
      h | h | h | h | h
  · exact Or.inl (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqE1_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqE2_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqE3_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqE4_face.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqE5_face.symm))))))

private lemma tsq_simplex2_eq_or (σ : triangulatedSquareComplex.OrientedSimplex 2) :
    (σ = tsqS1 ∨ σ = tsqS1.opposite (by omega)) ∨
    (σ = tsqS2 ∨ σ = tsqS2.opposite (by omega)) := by
  rcases mem_triangulatedSquareComplex_card_three_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h
  · exact Or.inl (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqS1_face.symm)))
  · exact Or.inr (orientedSimplex_eq_or_opp_tsq (by omega)
      (RealizationCell.ext (h.trans tsqS2_face.symm)))

/-- `ℤ`-linear equivalence identifying `triangulatedSquareComplex.OrientedChain 0` with
`Fin 4 → ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangulatedSquareChain0Equiv :
    triangulatedSquareComplex.OrientedChain 0 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun c := ![c tsqV0, c tsqV1, c tsqV2, c tsqV3]
  invFun v := v 0 • elementaryChain tsqV0 + v 1 • elementaryChain tsqV1 +
    v 2 • elementaryChain tsqV2 + v 3 • elementaryChain tsqV3
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    let s : Fin 4 → triangulatedSquareComplex.OrientedSimplex 0 := ![tsqV0, tsqV1, tsqV2, tsqV3]
    let f : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, tsqV0_face, tsqV1_face, tsqV2_face, tsqV3_face]
    have hinj : Function.Injective f := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    rcases tsq_simplex0_eq_or σ with rfl | rfl | rfl | rfl
    · exact tsq_combo4_eval s f hf hinj _ 0
    · exact tsq_combo4_eval s f hf hinj _ 1
    · exact tsq_combo4_eval s f hf hinj _ 2
    · exact tsq_combo4_eval s f hf hinj _ 3
  right_inv v := by
    let s : Fin 4 → triangulatedSquareComplex.OrientedSimplex 0 := ![tsqV0, tsqV1, tsqV2, tsqV3]
    let f : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, tsqV0_face, tsqV1_face, tsqV2_face, tsqV3_face]
    have hinj : Function.Injective f := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    ext i; fin_cases i
    · exact tsq_combo4_eval s f hf hinj v 0
    · exact tsq_combo4_eval s f hf hinj v 1
    · exact tsq_combo4_eval s f hf hinj v 2
    · exact tsq_combo4_eval s f hf hinj v 3
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

/-- `ℤ`-linear equivalence identifying `triangulatedSquareComplex.OrientedChain 1` with
`Fin 5 → ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangulatedSquareChain1Equiv :
    triangulatedSquareComplex.OrientedChain 1 ≃ₗ[ℤ] (Fin 5 → ℤ) where
  toFun c := ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5]
  invFun v := v 0 • elementaryChain tsqE1 + v 1 • elementaryChain tsqE2 +
    v 2 • elementaryChain tsqE3 + v 3 • elementaryChain tsqE4 + v 4 • elementaryChain tsqE5
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    let s : Fin 5 → triangulatedSquareComplex.OrientedSimplex 1 :=
      ![tsqE1, tsqE2, tsqE3, tsqE4, tsqE5]
    let f : Fin 5 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 2}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, tsqE1_face, tsqE2_face, tsqE3_face, tsqE4_face, tsqE5_face]
    have hinj : Function.Injective f := by dsimp only [f]; decide
    rcases tsq_simplex1_eq_or σ with
        (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact tsq_combo5_eval s f hf hinj _ 0
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg
        (tsq_combo5_eval s f hf hinj ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5] 0)
    · exact tsq_combo5_eval s f hf hinj _ 1
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg
        (tsq_combo5_eval s f hf hinj ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5] 1)
    · exact tsq_combo5_eval s f hf hinj _ 2
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg
        (tsq_combo5_eval s f hf hinj ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5] 2)
    · exact tsq_combo5_eval s f hf hinj _ 3
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg
        (tsq_combo5_eval s f hf hinj ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5] 3)
    · exact tsq_combo5_eval s f hf hinj _ 4
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg
        (tsq_combo5_eval s f hf hinj ![c tsqE1, c tsqE2, c tsqE3, c tsqE4, c tsqE5] 4)
  right_inv v := by
    let s : Fin 5 → triangulatedSquareComplex.OrientedSimplex 1 :=
      ![tsqE1, tsqE2, tsqE3, tsqE4, tsqE5]
    let f : Fin 5 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 2}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, tsqE1_face, tsqE2_face, tsqE3_face, tsqE4_face, tsqE5_face]
    have hinj : Function.Injective f := by dsimp only [f]; decide
    ext i; fin_cases i
    · exact tsq_combo5_eval s f hf hinj v 0
    · exact tsq_combo5_eval s f hf hinj v 1
    · exact tsq_combo5_eval s f hf hinj v 2
    · exact tsq_combo5_eval s f hf hinj v 3
    · exact tsq_combo5_eval s f hf hinj v 4
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

/-- `ℤ`-linear equivalence identifying `triangulatedSquareComplex.OrientedChain 2` with
`Fin 2 → ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangulatedSquareChain2Equiv :
    triangulatedSquareComplex.OrientedChain 2 ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun c := ![c tsqS1, c tsqS2]
  invFun v := v 0 • elementaryChain tsqS1 + v 1 • elementaryChain tsqS2
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    rcases tsq_simplex2_eq_or σ with (rfl | rfl) | (rfl | rfl)
    · simp [elem_zero_of_face_tsq tsqS2_face tsqS1_face (by decide)]
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      simp [elem_zero_of_face_tsq tsqS2_face tsqS1_face (by decide)]
    · simp [elem_zero_of_face_tsq tsqS1_face tsqS2_face (by decide)]
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      simp [elem_zero_of_face_tsq tsqS1_face tsqS2_face (by decide)]
  right_inv v := by
    ext i; fin_cases i
    · simp [elem_zero_of_face_tsq tsqS2_face tsqS1_face (by decide)]
    · simp [elem_zero_of_face_tsq tsqS1_face tsqS2_face (by decide)]
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

/-- `triangulatedSquareComplex` has trivial (`Subsingleton`) `3`-chain group. -/
theorem triangulatedSquareChain3_subsingleton :
    Subsingleton (triangulatedSquareComplex.OrientedChain 3) := by
  have : IsEmpty (triangulatedSquareComplex.RealizationCell 3) :=
    isEmpty_realizationCell_triangulatedSquareComplex (le_refl 3)
  exact subsingleton_orientedChain_of_isEmpty triangulatedSquareComplex 3

/-- On `triangulatedSquareComplex`, `[0, 3]` is opposite to `e₄ = [3, 0]`, giving
`[0, 3] = -e₄`. -/
theorem triangulatedSquare_03_eq_neg_e4 :
    OrientedSimplex.ofTuple triangulatedSquareComplex ![0, 3] (by decide)
        (by rw [mem_triangulatedSquareComplex_iff]; decide) =
      tsqE4.opposite (by omega) := by
  rw [tsqE4, OrientedSimplex.opposite_ofTuple]
  exact ofTuple_comp_eq_of_pointwise triangulatedSquareComplex _ _ _ _ fun i ↦ by
    fin_cases i <;> rfl

/-- On `triangulatedSquareComplex`, `∂₂(σ₁) = e₂ - e₅ + e₁` (`= e₁ + e₂ - e₅`). -/
theorem triangulatedSquare_d2_s1 :
    orientedBoundary triangulatedSquareComplex 1 (elementaryChain tsqS1) =
      elementaryChain tsqE2 - elementaryChain tsqE5 + elementaryChain tsqE1 := by
  rw [tsqS1]
  exact boundary_triple_ofTuple triangulatedSquareComplex (by decide) _
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by decide) (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by decide) (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by decide) (by rw [mem_triangulatedSquareComplex_iff]; decide)
    rfl rfl rfl

/-- On `triangulatedSquareComplex`, `∂₂(σ₂) = e₃ + e₄ + e₅`. -/
theorem triangulatedSquare_d2_s2 :
    orientedBoundary triangulatedSquareComplex 1 (elementaryChain tsqS2) =
      elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5 := by
  have hm03 : Finset.univ.image (![0, 3] : Fin 2 → Fin 4) ∈ triangulatedSquareComplex := by
    rw [mem_triangulatedSquareComplex_iff]; decide
  have hbd := boundary_triple_ofTuple triangulatedSquareComplex
    (x := (0 : Fin 4)) (y := (2 : Fin 4)) (z := (3 : Fin 4)) (by decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    hm03
    (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (eyz := tsqE3) (exy := tsqE5)
    (by decide) (by rw [mem_triangulatedSquareComplex_iff]; decide)
    (by decide) hm03
    (by decide) (by rw [mem_triangulatedSquareComplex_iff]; decide)
    rfl triangulatedSquare_03_eq_neg_e4 rfl
  change orientedBoundary triangulatedSquareComplex 1 (elementaryChain tsqS2) = _ at hbd
  rw [hbd, elementaryChain_opposite, sub_neg_eq_add]

/-- The two images `∂₂(σ₁) = e₁ + e₂ - e₅` and `∂₂(σ₂) = e₃ + e₄ + e₅` are `ℤ`-linearly
independent in `C_1(triangulatedSquareComplex)`. -/
theorem triangulatedSquare_d2_linearIndependent :
    LinearIndependent ℤ ![
      elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5,
      elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  fin_cases i
  · have he := congrArg (fun c : triangulatedSquareComplex.OrientedChain 1 ↦ c tsqE1) hg
    simpa [elem_zero_of_face_tsq tsqE2_face tsqE1_face (by decide),
      elem_zero_of_face_tsq tsqE5_face tsqE1_face (by decide),
      elem_zero_of_face_tsq tsqE3_face tsqE1_face (by decide),
      elem_zero_of_face_tsq tsqE4_face tsqE1_face (by decide)] using he
  · have he := congrArg (fun c : triangulatedSquareComplex.OrientedChain 1 ↦ c tsqE3) hg
    simpa [elem_zero_of_face_tsq tsqE1_face tsqE3_face (by decide),
      elem_zero_of_face_tsq tsqE2_face tsqE3_face (by decide),
      elem_zero_of_face_tsq tsqE5_face tsqE3_face (by decide),
      elem_zero_of_face_tsq tsqE4_face tsqE3_face (by decide)] using he

/-- `1`-boundaries on `triangulatedSquareComplex` are precisely `ℤ`-linear combinations
`a • (e₁ + e₂ - e₅) + b • (e₃ + e₄ + e₅)`. -/
theorem triangulatedSquare_boundaries1_iff (c : triangulatedSquareComplex.OrientedChain 1) :
    c ∈ triangulatedSquareComplex.orientedBoundaries 1 ↔
      ∃ a b : ℤ, c = a • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
        b • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5) := by
  rw [mem_orientedBoundaries_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨d tsqS1, d tsqS2, ?_⟩
    conv_lhs => rw [(triangulatedSquareChain2Equiv.symm_apply_apply d).symm]
    change orientedBoundary triangulatedSquareComplex 1
        (d tsqS1 • elementaryChain tsqS1 + d tsqS2 • elementaryChain tsqS2) = _
    rw [map_add, map_zsmul, map_zsmul, triangulatedSquare_d2_s1, triangulatedSquare_d2_s2]
    simp only [smul_add, smul_sub]; abel
  · rintro ⟨a, b, rfl⟩
    refine ⟨a • elementaryChain tsqS1 + b • elementaryChain tsqS2, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, triangulatedSquare_d2_s1, triangulatedSquare_d2_s2]
    simp only [smul_add, smul_sub]; abel

/-- On `triangulatedSquareComplex`, `∂₁(e₁) = [1] - [0]`. -/
theorem triangulatedSquare_d1_e1 :
    orientedBoundary triangulatedSquareComplex 0 (elementaryChain tsqE1) =
      elementaryChain tsqV1 - elementaryChain tsqV0 :=
  boundary_edge_ofTuple_tsq triangulatedSquareComplex (by decide) _ tsqV0_face tsqV1_face

/-- On `triangulatedSquareComplex`, `∂₁(e₂) = [2] - [1]`. -/
theorem triangulatedSquare_d1_e2 :
    orientedBoundary triangulatedSquareComplex 0 (elementaryChain tsqE2) =
      elementaryChain tsqV2 - elementaryChain tsqV1 :=
  boundary_edge_ofTuple_tsq triangulatedSquareComplex (by decide) _ tsqV1_face tsqV2_face

/-- On `triangulatedSquareComplex`, `∂₁(e₃) = [3] - [2]`. -/
theorem triangulatedSquare_d1_e3 :
    orientedBoundary triangulatedSquareComplex 0 (elementaryChain tsqE3) =
      elementaryChain tsqV3 - elementaryChain tsqV2 :=
  boundary_edge_ofTuple_tsq triangulatedSquareComplex (by decide) _ tsqV2_face tsqV3_face

/-- On `triangulatedSquareComplex`, `∂₁(e₄) = [0] - [3]`. -/
theorem triangulatedSquare_d1_e4 :
    orientedBoundary triangulatedSquareComplex 0 (elementaryChain tsqE4) =
      elementaryChain tsqV0 - elementaryChain tsqV3 :=
  boundary_edge_ofTuple_tsq triangulatedSquareComplex (by decide) _ tsqV3_face tsqV0_face

/-- On `triangulatedSquareComplex`, `∂₁(e₅) = [2] - [0]`. -/
theorem triangulatedSquare_d1_e5 :
    orientedBoundary triangulatedSquareComplex 0 (elementaryChain tsqE5) =
      elementaryChain tsqV2 - elementaryChain tsqV0 :=
  boundary_edge_ofTuple_tsq triangulatedSquareComplex (by decide) _ tsqV0_face tsqV2_face

/-- The `4 × 5` boundary matrix `[∂₁]` for `triangulatedSquareComplex` relative to
`(e₁, e₂, e₃, e₄, e₅)` and `([0], [1], [2], [3])`. -/
@[nolint defsWithUnderscore]
def triangulatedSquareMatrix1 : Matrix (Fin 4) (Fin 5) ℤ :=
  Matrix.of
    ![ ![-1, 0, 0, 1, -1],
       ![1, -1, 0, 0, 0],
       ![0, 1, -1, 0, 1],
       ![0, 0, 1, -1, 0] ]

/-- `triangulatedSquareMatrix1` computes `∂₁` under `triangulatedSquareChain1Equiv` and
`triangulatedSquareChain0Equiv`. -/
theorem triangulatedSquare_d1_matrix_eq (v : Fin 5 → ℤ) :
    triangulatedSquareChain0Equiv
        (orientedBoundary triangulatedSquareComplex 0 (triangulatedSquareChain1Equiv.symm v)) =
      triangulatedSquareMatrix1.mulVec v := by
  have hexp : orientedBoundary triangulatedSquareComplex 0 (triangulatedSquareChain1Equiv.symm v) =
      (v 3 - v 0 - v 4) • elementaryChain tsqV0 + (v 0 - v 1) • elementaryChain tsqV1 +
        (v 1 - v 2 + v 4) • elementaryChain tsqV2 + (v 2 - v 3) • elementaryChain tsqV3 := by
    change orientedBoundary triangulatedSquareComplex 0 (v 0 • elementaryChain tsqE1 +
        v 1 • elementaryChain tsqE2 + v 2 • elementaryChain tsqE3 +
        v 3 • elementaryChain tsqE4 + v 4 • elementaryChain tsqE5) = _
    rw [map_add, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      triangulatedSquare_d1_e1, triangulatedSquare_d1_e2, triangulatedSquare_d1_e3,
      triangulatedSquare_d1_e4, triangulatedSquare_d1_e5]
    simp only [smul_sub, sub_smul, add_smul]; abel
  have h0 := tsqV0_face; have h1 := tsqV1_face; have h2 := tsqV2_face; have h3 := tsqV3_face
  rw [hexp]
  ext i
  fin_cases i <;>
    simp [triangulatedSquareChain0Equiv, triangulatedSquareMatrix1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five,
      elem_zero_of_face_tsq h0 h1 (by decide), elem_zero_of_face_tsq h0 h2 (by decide),
      elem_zero_of_face_tsq h0 h3 (by decide), elem_zero_of_face_tsq h1 h0 (by decide),
      elem_zero_of_face_tsq h1 h2 (by decide), elem_zero_of_face_tsq h1 h3 (by decide),
      elem_zero_of_face_tsq h2 h0 (by decide), elem_zero_of_face_tsq h2 h1 (by decide),
      elem_zero_of_face_tsq h2 h3 (by decide), elem_zero_of_face_tsq h3 h0 (by decide),
      elem_zero_of_face_tsq h3 h1 (by decide), elem_zero_of_face_tsq h3 h2 (by decide)] <;> ring

/-- Entrywise comparison between `orientedBoundaryMatrix tsqOrient1 tsqOrient0` and
`triangulatedSquareMatrix1`. -/
theorem orientedBoundaryMatrix_triangulatedSquare_eq (i : Fin 4) (j : Fin 5) :
    let vCell : Fin 4 → triangulatedSquareComplex.RealizationCell 0 :=
      ![tsqV0.face, tsqV1.face, tsqV2.face, tsqV3.face]
    let eCell : Fin 5 → triangulatedSquareComplex.RealizationCell 1 :=
      ![tsqE1.face, tsqE2.face, tsqE3.face, tsqE4.face, tsqE5.face]
    orientedBoundaryMatrix tsqOrient1 tsqOrient0 (vCell i) (eCell j) =
      triangulatedSquareMatrix1 i j := by
  intro vCell eCell
  rw [orientedBoundaryMatrix_apply]
  have h0 := tsqV0_face; have h1 := tsqV1_face; have h2 := tsqV2_face; have h3 := tsqV3_face
  fin_cases j
  · change (orientedBoundary triangulatedSquareComplex 0
        (elementaryChain (tsqOrient1.simplex tsqE1.face))) (tsqOrient0.simplex (vCell i)) = _
    rw [tsqOrient1_1, triangulatedSquare_d1_e1]
    fin_cases i <;> simp [vCell, tsqOrient0_0, tsqOrient0_1, tsqOrient0_2, tsqOrient0_3,
      triangulatedSquareMatrix1, elem_zero_of_face_tsq h1 h0 (by decide),
      elem_zero_of_face_tsq h0 h1 (by decide), elem_zero_of_face_tsq h1 h2 (by decide),
      elem_zero_of_face_tsq h0 h2 (by decide), elem_zero_of_face_tsq h1 h3 (by decide),
      elem_zero_of_face_tsq h0 h3 (by decide)]
  · change (orientedBoundary triangulatedSquareComplex 0
        (elementaryChain (tsqOrient1.simplex tsqE2.face))) (tsqOrient0.simplex (vCell i)) = _
    rw [tsqOrient1_2, triangulatedSquare_d1_e2]
    fin_cases i <;> simp [vCell, tsqOrient0_0, tsqOrient0_1, tsqOrient0_2, tsqOrient0_3,
      triangulatedSquareMatrix1, elem_zero_of_face_tsq h2 h0 (by decide),
      elem_zero_of_face_tsq h1 h0 (by decide), elem_zero_of_face_tsq h2 h1 (by decide),
      elem_zero_of_face_tsq h1 h2 (by decide), elem_zero_of_face_tsq h2 h3 (by decide),
      elem_zero_of_face_tsq h1 h3 (by decide)]
  · change (orientedBoundary triangulatedSquareComplex 0
        (elementaryChain (tsqOrient1.simplex tsqE3.face))) (tsqOrient0.simplex (vCell i)) = _
    rw [tsqOrient1_3, triangulatedSquare_d1_e3]
    fin_cases i <;> simp [vCell, tsqOrient0_0, tsqOrient0_1, tsqOrient0_2, tsqOrient0_3,
      triangulatedSquareMatrix1, elem_zero_of_face_tsq h3 h0 (by decide),
      elem_zero_of_face_tsq h2 h0 (by decide), elem_zero_of_face_tsq h3 h1 (by decide),
      elem_zero_of_face_tsq h2 h1 (by decide), elem_zero_of_face_tsq h3 h2 (by decide),
      elem_zero_of_face_tsq h2 h3 (by decide)]
  · change (orientedBoundary triangulatedSquareComplex 0
        (elementaryChain (tsqOrient1.simplex tsqE4.face))) (tsqOrient0.simplex (vCell i)) = _
    rw [tsqOrient1_4, triangulatedSquare_d1_e4]
    fin_cases i <;> simp [vCell, tsqOrient0_0, tsqOrient0_1, tsqOrient0_2, tsqOrient0_3,
      triangulatedSquareMatrix1, elem_zero_of_face_tsq h0 h1 (by decide),
      elem_zero_of_face_tsq h3 h1 (by decide), elem_zero_of_face_tsq h0 h2 (by decide),
      elem_zero_of_face_tsq h3 h2 (by decide), elem_zero_of_face_tsq h0 h3 (by decide),
      elem_zero_of_face_tsq h3 h0 (by decide)]
  · change (orientedBoundary triangulatedSquareComplex 0
        (elementaryChain (tsqOrient1.simplex tsqE5.face))) (tsqOrient0.simplex (vCell i)) = _
    rw [tsqOrient1_5, triangulatedSquare_d1_e5]
    fin_cases i <;> simp [vCell, tsqOrient0_0, tsqOrient0_1, tsqOrient0_2, tsqOrient0_3,
      triangulatedSquareMatrix1, elem_zero_of_face_tsq h2 h0 (by decide),
      elem_zero_of_face_tsq h0 h1 (by decide), elem_zero_of_face_tsq h2 h1 (by decide),
      elem_zero_of_face_tsq h0 h2 (by decide), elem_zero_of_face_tsq h2 h3 (by decide),
      elem_zero_of_face_tsq h0 h3 (by decide)]

/-- `1`-cycles on `triangulatedSquareComplex` are precisely integer combinations of
`e₁ + e₂ - e₅` and `e₃ + e₄ + e₅`. -/
theorem triangulatedSquare_cycles1_iff (z : triangulatedSquareComplex.OrientedChain 1) :
    z ∈ triangulatedSquareComplex.orientedCycles 1 ↔
      ∃ a b : ℤ, z = a • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
        b • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5) := by
  rw [mem_orientedCycles_succ_iff]
  constructor
  · intro hz
    let v := triangulatedSquareChain1Equiv z
    have hmul : triangulatedSquareMatrix1.mulVec v = 0 := by
      rw [← triangulatedSquare_d1_matrix_eq v,
        show triangulatedSquareChain1Equiv.symm v = z from
          triangulatedSquareChain1Equiv.symm_apply_apply z,
        hz, map_zero]
    have r0 : v 3 - v 0 - v 4 = 0 := by
      have h := congrFun hmul 0
      simp [triangulatedSquareMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h
      omega
    have r1 : v 0 - v 1 = 0 := by
      have h := congrFun hmul 1
      simp [triangulatedSquareMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h
      omega
    have r3 : v 2 - v 3 = 0 := by
      have h := congrFun hmul 3
      simp [triangulatedSquareMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h
      omega
    have hv1 : v 1 = v 0 := by omega
    have hv3 : v 3 = v 2 := by omega
    have hv4 : v 4 = v 2 - v 0 := by omega
    refine ⟨v 0, v 2, ?_⟩
    calc
      z = triangulatedSquareChain1Equiv.symm v :=
          (triangulatedSquareChain1Equiv.symm_apply_apply z).symm
      _ = v 0 • elementaryChain tsqE1 + v 1 • elementaryChain tsqE2 +
            v 2 • elementaryChain tsqE3 + v 3 • elementaryChain tsqE4 +
            v 4 • elementaryChain tsqE5 := rfl
      _ = v 0 • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
            v 2 • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5) := by
          rw [hv1, hv3, hv4, smul_add, smul_sub, smul_add, smul_add, sub_smul]
          abel
  · rintro ⟨a, b, rfl⟩
    rw [map_add, map_zsmul, map_zsmul, map_sub, map_add, map_add, map_add,
      triangulatedSquare_d1_e1, triangulatedSquare_d1_e2, triangulatedSquare_d1_e3,
      triangulatedSquare_d1_e4, triangulatedSquare_d1_e5]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel_nf

/-- `triangulatedSquareComplex.orientedCycles 1` is a free abelian group of rank `2`,
isomorphic to `ℤ × ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangulatedSquareCycles1EquivIntProd :
    triangulatedSquareComplex.orientedCycles 1 ≃+ (ℤ × ℤ) :=
  { toFun := fun z ↦ (z.1 tsqE1, z.1 tsqE3)
    invFun := fun p ↦
      ⟨p.1 • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
        p.2 • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5),
        (triangulatedSquare_cycles1_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
    left_inv := fun z ↦ by
      obtain ⟨a, b, hab⟩ := (triangulatedSquare_cycles1_iff z.1).mp z.2
      refine Subtype.ext ?_
      change (z.1 tsqE1) • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
        (z.1 tsqE3) • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5) = z.1
      have ha : z.1 tsqE1 = a := by
        rw [hab]
        simp [elem_zero_of_face_tsq tsqE2_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE5_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE3_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE4_face tsqE1_face (by decide)]
      have hb : z.1 tsqE3 = b := by
        rw [hab]
        simp [elem_zero_of_face_tsq tsqE1_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE2_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE5_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE4_face tsqE3_face (by decide)]
      rw [ha, hb, ← hab]
    right_inv := fun ⟨a, b⟩ ↦ by
      ext <;> dsimp only
      · simp [elem_zero_of_face_tsq tsqE2_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE5_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE3_face tsqE1_face (by decide),
          elem_zero_of_face_tsq tsqE4_face tsqE1_face (by decide)]
      · simp [elem_zero_of_face_tsq tsqE1_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE2_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE5_face tsqE3_face (by decide),
          elem_zero_of_face_tsq tsqE4_face tsqE3_face (by decide)]
    map_add' := fun _ _ ↦ by ext <;> rfl }

/-- On `triangulatedSquareComplex`, `B_1(K) = Z_1(K)`. -/
theorem triangulatedSquare_boundaries1_eq_cycles1 :
    triangulatedSquareComplex.orientedBoundaries 1 =
      triangulatedSquareComplex.orientedCycles 1 := by
  ext z
  rw [triangulatedSquare_boundaries1_iff, triangulatedSquare_cycles1_iff]

/-- Rank-nullity verification on `triangulatedSquareComplex`: `rank C₁ = 5`, `rank (ker ∂₁) = 2`,
`rank (im ∂₁) = 3`, and `rank (im ∂₂) = 2`. -/
theorem triangulatedSquare_rank_computations :
    Module.finrank ℤ (triangulatedSquareComplex.OrientedChain 1) = 5 ∧
      Module.finrank ℤ (triangulatedSquareComplex.orientedCycles 1).toIntSubmodule = 2 ∧
      Module.finrank ℤ (LinearMap.range (orientedBoundaryLinearMap triangulatedSquareComplex 0)) =
        3 ∧
      Module.finrank ℤ (triangulatedSquareComplex.orientedBoundaries 1).toIntSubmodule = 2 := by
  have hc1 : Module.finrank ℤ (triangulatedSquareComplex.OrientedChain 1) = 5 := by
    rw [triangulatedSquareChain1Equiv.finrank_eq, Module.finrank_fin_fun]
  have hz1 : Module.finrank ℤ (triangulatedSquareComplex.orientedCycles 1).toIntSubmodule = 2 := by
    have eLin : (triangulatedSquareComplex.orientedCycles 1).toIntSubmodule ≃ₗ[ℤ] (ℤ × ℤ) :=
      AddEquiv.toIntLinearEquiv triangulatedSquareCycles1EquivIntProd
    rw [eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have him1 : Module.finrank ℤ
      (LinearMap.range (orientedBoundaryLinearMap triangulatedSquareComplex 0)) = 3 := by
    have : Module.Finite ℤ (triangulatedSquareComplex.OrientedChain 1) :=
      Module.Finite.equiv triangulatedSquareChain1Equiv.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (orientedBoundaryLinearMap triangulatedSquareComplex 0)
    have hker : LinearMap.ker (orientedBoundaryLinearMap triangulatedSquareComplex 0) =
        (triangulatedSquareComplex.orientedCycles 1).toIntSubmodule := rfl
    rw [hker, hz1, hc1] at hrn
    omega
  have hb1 : Module.finrank ℤ (triangulatedSquareComplex.orientedBoundaries 1).toIntSubmodule =
      2 := by
    have hsub : (triangulatedSquareComplex.orientedBoundaries 1).toIntSubmodule =
        (triangulatedSquareComplex.orientedCycles 1).toIntSubmodule := by
      ext c
      change c ∈ triangulatedSquareComplex.orientedBoundaries 1 ↔
        c ∈ triangulatedSquareComplex.orientedCycles 1
      rw [triangulatedSquare_boundaries1_eq_cycles1]
    rw [hsub, hz1]
  exact ⟨hc1, hz1, him1, hb1⟩

/-- On `triangulatedSquareComplex`, `H_1(K) = 0` (`Subsingleton`). -/
theorem triangulatedSquare_homology1_subsingleton :
    Subsingleton (triangulatedSquareComplex.OrientedHomology 1) :=
  subsingleton_orientedHomology_of_boundaries_eq_cycles triangulatedSquare_boundaries1_eq_cycles1

/-- On `triangulatedSquareComplex`, `H_0(K) ≃+ ℤ` (vertex `0` is adjacent to `1, 2, 3`). -/
@[nolint defsWithUnderscore]
noncomputable def triangulatedSquareHomology0EquivInt :
    triangulatedSquareComplex.OrientedHomology 0 ≃+ ℤ :=
  orientedHomologyZeroEquivIntOfStar triangulatedSquareComplex 0 fun w hw ↦ by
    rw [mem_triangulatedSquareComplex_iff]
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    fin_cases w
    · exact (hw rfl).elim
    · left; decide
    · left; decide
    · right; decide

/-- On `triangulatedSquareComplex`, `H_2(K) = 0` (`Subsingleton`) since `∂₂` is injective and
`C_3 = 0`. -/
theorem triangulatedSquare_homology2_subsingleton :
    Subsingleton (triangulatedSquareComplex.OrientedHomology 2) := by
  have : IsEmpty (triangulatedSquareComplex.RealizationCell 3) :=
    isEmpty_realizationCell_triangulatedSquareComplex (le_refl 3)
  have hcyc : ∀ z ∈ triangulatedSquareComplex.orientedCycles 2, z = 0 := by
    intro z hz
    rw [mem_orientedCycles_succ_iff] at hz
    have hbd : z tsqS1 • (elementaryChain tsqE1 + elementaryChain tsqE2 - elementaryChain tsqE5) +
        z tsqS2 • (elementaryChain tsqE3 + elementaryChain tsqE4 + elementaryChain tsqE5) = 0 := by
      have hdecomp := (triangulatedSquareChain2Equiv.symm_apply_apply z).symm
      have h2 := congrArg (orientedBoundary triangulatedSquareComplex 1) hdecomp
      rw [hz] at h2
      change 0 = orientedBoundary triangulatedSquareComplex 1
          (z tsqS1 • elementaryChain tsqS1 + z tsqS2 • elementaryChain tsqS2) at h2
      rw [map_add, map_zsmul, map_zsmul, triangulatedSquare_d2_s1, triangulatedSquare_d2_s2] at h2
      rw [h2]
      simp only [smul_add, smul_sub]
      abel
    have ha : z tsqS1 = 0 := by
      have h := congrArg (fun c : triangulatedSquareComplex.OrientedChain 1 ↦ c tsqE1) hbd
      simpa [elem_zero_of_face_tsq tsqE2_face tsqE1_face (by decide),
        elem_zero_of_face_tsq tsqE5_face tsqE1_face (by decide),
        elem_zero_of_face_tsq tsqE3_face tsqE1_face (by decide),
        elem_zero_of_face_tsq tsqE4_face tsqE1_face (by decide)] using h
    have hb : z tsqS2 = 0 := by
      have h := congrArg (fun c : triangulatedSquareComplex.OrientedChain 1 ↦ c tsqE3) hbd
      simpa [elem_zero_of_face_tsq tsqE1_face tsqE3_face (by decide),
        elem_zero_of_face_tsq tsqE2_face tsqE3_face (by decide),
        elem_zero_of_face_tsq tsqE5_face tsqE3_face (by decide),
        elem_zero_of_face_tsq tsqE4_face tsqE3_face (by decide)] using h
    calc
      z = triangulatedSquareChain2Equiv.symm (triangulatedSquareChain2Equiv z) :=
          (triangulatedSquareChain2Equiv.symm_apply_apply z).symm
      _ = z tsqS1 • elementaryChain tsqS1 + z tsqS2 • elementaryChain tsqS2 := rfl
      _ = 0 := by rw [ha, hb, zero_smul, zero_smul, add_zero]
  exact ⟨fun x y ↦ by
    have he := orientedHomologyEquivCyclesOfIsEmpty triangulatedSquareComplex 2
    exact he.injective (Subtype.ext ((hcyc _ (he x).2).trans (hcyc _ (he y).2).symm))⟩

end TriangulatedSquareExample

end Papers.arxiv_2511_03326
