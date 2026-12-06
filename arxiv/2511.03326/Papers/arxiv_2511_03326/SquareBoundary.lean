module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_03326.Homology

/-!
# Boundary of a Square Homology Computation (`arXiv:2511.03326`, Section 6.1)

Formalization of the boundary-of-a-square homology computation in Section 6 (*Computation of
Homology Group of Simplicial Complex*, `5HomologyGroups.tex`, lines 1474–1580) of Sanjay Mishra,
*Simplicial Homology Groups* (`arXiv:2511.03326`).

## Main declarations

- **Oriented simplices, orientation choices, and chain-group bases on `squareBoundaryComplex`**:
  - `Papers.arxiv_2511_03326.sqV0`–`Papers.arxiv_2511_03326.sqV3`,
    `Papers.arxiv_2511_03326.sqE1`–`Papers.arxiv_2511_03326.sqE4`,
    `Papers.arxiv_2511_03326.sqOrient0`,
    `Papers.arxiv_2511_03326.sqOrient1`,
    `Papers.arxiv_2511_03326.squareBoundaryChain0Equiv`,
    `Papers.arxiv_2511_03326.squareBoundaryChain1Equiv`,
    `Papers.arxiv_2511_03326.squareBoundaryChain2_subsingleton`.
- **Boundary map `∂₁`, matrix `[∂₁]`, cycles, and homology (`H_1 ≃+ ℤ`, `H_0 ≃+ ℤ`)**:
  - `Papers.arxiv_2511_03326.squareBoundary_d1_e1`–
    `Papers.arxiv_2511_03326.squareBoundary_d1_e4`,
    `Papers.arxiv_2511_03326.squareBoundaryMatrix1`,
    `Papers.arxiv_2511_03326.squareBoundary_d1_matrix_eq`,
    `Papers.arxiv_2511_03326.orientedBoundaryMatrix_squareBoundary_eq`,
    `Papers.arxiv_2511_03326.squareBoundary_cycles1_iff`,
    `Papers.arxiv_2511_03326.squareBoundaryCycles1EquivInt`,
    `Papers.arxiv_2511_03326.squareBoundary_boundaries1_eq_bot`,
    `Papers.arxiv_2511_03326.squareBoundaryHomology1EquivInt`,
    `Papers.arxiv_2511_03326.squareBoundaryHomology0EquivInt`.

## Source correspondence

- `5HomologyGroups.tex`
  (Example 6.2, *Homology Group of Boundary of Square*, lines 1474–1580, including TikZ diagram
  Figure 5, *Boundary of Square*): `sqV0`–`sqV3`, `sqE1`–`sqE4`, `sqOrient0`, `sqOrient1`,
  `squareBoundaryChain0Equiv`, `squareBoundaryChain1Equiv`, `squareBoundaryChain2_subsingleton`,
  `squareBoundary_d1_e1`–`squareBoundary_d1_e4`, `squareBoundaryMatrix1`,
  `squareBoundary_d1_matrix_eq`, `orientedBoundaryMatrix_squareBoundary_eq`,
  `squareBoundary_cycles1_iff`, `squareBoundaryCycles1EquivInt`,
  `squareBoundary_boundaries1_eq_bot`, `squareBoundaryHomology1EquivInt`,
  `squareBoundaryHomology0EquivInt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### Private helpers -/

private lemma orientedSimplex_zero_eq_of_face_sq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {σ τ : K.OrientedSimplex 0}
    (hface : σ.face = τ.face) : σ = τ := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω')

private lemma orientedSimplex_eq_or_opp_sq {ι : Type*}
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    {σ τ : K.OrientedSimplex p} (hface : σ.face = τ.face) :
    σ = τ ∨ σ = τ.opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  rcases SimplexOrientation.eq_or_eq_opposite hp ω ω' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma elem_zero_of_face_sq {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (ht.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans hs))

private lemma cell_ne_sq {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : s ≠ t) : σ.face ≠ τ.face :=
  fun h ↦ hne (hs.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans ht))

private lemma boundary_edge_ofTuple_sq {ι : Type*} [DecidableEq ι]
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
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face_sq (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hvb]; ext y; simp [Matrix.cons_val_one, Matrix.cons_val_fin_one]))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face_sq (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hva]; ext y; simp [Matrix.cons_val_zero]))))

private lemma sq_combo4_eval {K : AbstractSimplicialComplex (Fin 4)} {p : ℕ}
    (s : Fin 4 → K.OrientedSimplex p) (f : Fin 4 → Finset (Fin 4))
    (hface : ∀ j, (s j).face.1.1 = f j) (hinj : Function.Injective f)
    (v : Fin 4 → ℤ) (i : Fin 4) :
    (v 0 • elementaryChain (s 0) + v 1 • elementaryChain (s 1) +
      v 2 • elementaryChain (s 2) + v 3 • elementaryChain (s 3)) (s i) = v i := by
  have hz : ∀ j ≠ i, elementaryChain (s j) (s i) = 0 := fun j hj ↦
    elem_zero_of_face_sq (hface j) (hface i) fun h ↦ hj (hinj h).symm
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 2 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 3 (by decide)]
  · simp [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]

/-! ### Boundary of a square -/

section SquareBoundaryExample

/-- Oriented `0`-simplex `[0]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqV0 : squareBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![0] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqV0_face : sqV0.face.1.1 = {0} := by
  rw [sqV0, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[1]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqV1 : squareBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![1] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqV1_face : sqV1.face.1.1 = {1} := by
  rw [sqV1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[2]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqV2 : squareBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![2] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqV2_face : sqV2.face.1.1 = {2} := by
  rw [sqV2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `0`-simplex `[3]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqV3 : squareBoundaryComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![3] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqV3_face : sqV3.face.1.1 = {3} := by
  rw [sqV3, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₁ = [0, 1]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqE1 : squareBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![0, 1] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqE1_face : sqE1.face.1.1 = {0, 1} := by
  rw [sqE1, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₂ = [1, 2]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqE2 : squareBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![1, 2] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqE2_face : sqE2.face.1.1 = {1, 2} := by
  rw [sqE2, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₃ = [2, 3]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqE3 : squareBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![2, 3] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqE3_face : sqE3.face.1.1 = {2, 3} := by
  rw [sqE3, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `1`-simplex `e₄ = [3, 0]` on `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqE4 : squareBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple squareBoundaryComplex ![3, 0] (by decide)
    (by rw [mem_squareBoundaryComplex_iff]; decide)
@[simp] theorem sqE4_face : sqE4.face.1.1 = {0, 3} := by
  rw [sqE4, OrientedSimplex.ofTuple_face]; decide

/-- Orientation choice on `0`-cells of `squareBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def sqOrient0 : squareBoundaryComplex.OrientationChoice 0 := fun c ↦ by
  classical
  exact
    if h0 : c = sqV0.face then h0 ▸ sqV0.orient
    else if h1 : c = sqV1.face then h1 ▸ sqV1.orient
    else if h2 : c = sqV2.face then h2 ▸ sqV2.orient
    else
      have h3 : c = sqV3.face := by
        rcases mem_squareBoundaryComplex_card_one_iff.mp ⟨c.1.2, c.2⟩ with h | h | h | h
        · exact (h0 (RealizationCell.ext (h.trans sqV0_face.symm))).elim
        · exact (h1 (RealizationCell.ext (h.trans sqV1_face.symm))).elim
        · exact (h2 (RealizationCell.ext (h.trans sqV2_face.symm))).elim
        · exact RealizationCell.ext (h.trans sqV3_face.symm)
      h3 ▸ sqV3.orient

/-- Orientation choice on `1`-cells of `squareBoundaryComplex` selecting `e₁, e₂, e₃, e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def sqOrient1 : squareBoundaryComplex.OrientationChoice 1 := fun c ↦ by
  classical
  exact
    if h1 : c = sqE1.face then h1 ▸ sqE1.orient
    else if h2 : c = sqE2.face then h2 ▸ sqE2.orient
    else if h3 : c = sqE3.face then h3 ▸ sqE3.orient
    else
      have h4 : c = sqE4.face := by
        rcases mem_squareBoundaryComplex_card_two_iff.mp ⟨c.1.2, c.2⟩ with h | h | h | h
        · exact (h1 (RealizationCell.ext (h.trans sqE1_face.symm))).elim
        · exact (h2 (RealizationCell.ext (h.trans sqE2_face.symm))).elim
        · exact (h3 (RealizationCell.ext (h.trans sqE3_face.symm))).elim
        · exact RealizationCell.ext (h.trans sqE4_face.symm)
      h4 ▸ sqE4.orient

private lemma sqOrient0_simplex_eq {σ : squareBoundaryComplex.OrientedSimplex 0}
    (h : sqOrient0 σ.face = σ.orient) : sqOrient0.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma sqOrient1_simplex_eq {σ : squareBoundaryComplex.OrientedSimplex 1}
    (h : sqOrient1 σ.face = σ.orient) : sqOrient1.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma sqOrient0_0 : sqOrient0.simplex sqV0.face = sqV0 :=
  sqOrient0_simplex_eq (by classical simp [sqOrient0])
private lemma sqOrient0_1 : sqOrient0.simplex sqV1.face = sqV1 :=
  sqOrient0_simplex_eq (by classical simp [sqOrient0, cell_ne_sq sqV1_face sqV0_face (by decide)])
private lemma sqOrient0_2 : sqOrient0.simplex sqV2.face = sqV2 :=
  sqOrient0_simplex_eq (by
    classical simp [sqOrient0, cell_ne_sq sqV2_face sqV0_face (by decide),
      cell_ne_sq sqV2_face sqV1_face (by decide)])
private lemma sqOrient0_3 : sqOrient0.simplex sqV3.face = sqV3 :=
  sqOrient0_simplex_eq (by
    classical simp [sqOrient0, cell_ne_sq sqV3_face sqV0_face (by decide),
      cell_ne_sq sqV3_face sqV1_face (by decide), cell_ne_sq sqV3_face sqV2_face (by decide)])

private lemma sqOrient1_1 : sqOrient1.simplex sqE1.face = sqE1 :=
  sqOrient1_simplex_eq (by classical simp [sqOrient1])
private lemma sqOrient1_2 : sqOrient1.simplex sqE2.face = sqE2 :=
  sqOrient1_simplex_eq (by classical simp [sqOrient1, cell_ne_sq sqE2_face sqE1_face (by decide)])
private lemma sqOrient1_3 : sqOrient1.simplex sqE3.face = sqE3 :=
  sqOrient1_simplex_eq (by
    classical simp [sqOrient1, cell_ne_sq sqE3_face sqE1_face (by decide),
      cell_ne_sq sqE3_face sqE2_face (by decide)])
private lemma sqOrient1_4 : sqOrient1.simplex sqE4.face = sqE4 :=
  sqOrient1_simplex_eq (by
    classical simp [sqOrient1, cell_ne_sq sqE4_face sqE1_face (by decide),
      cell_ne_sq sqE4_face sqE2_face (by decide), cell_ne_sq sqE4_face sqE3_face (by decide)])

private lemma sq_simplex0_eq_or (σ : squareBoundaryComplex.OrientedSimplex 0) :
    σ = sqV0 ∨ σ = sqV1 ∨ σ = sqV2 ∨ σ = sqV3 := by
  rcases mem_squareBoundaryComplex_card_one_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h | h
  · exact Or.inl (orientedSimplex_zero_eq_of_face_sq (RealizationCell.ext (h.trans sqV0_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_zero_eq_of_face_sq
      (RealizationCell.ext (h.trans sqV1_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_zero_eq_of_face_sq
      (RealizationCell.ext (h.trans sqV2_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (orientedSimplex_zero_eq_of_face_sq
      (RealizationCell.ext (h.trans sqV3_face.symm)))))

private lemma sq_simplex1_eq_or (σ : squareBoundaryComplex.OrientedSimplex 1) :
    (σ = sqE1 ∨ σ = sqE1.opposite (by omega)) ∨
    (σ = sqE2 ∨ σ = sqE2.opposite (by omega)) ∨
    (σ = sqE3 ∨ σ = sqE3.opposite (by omega)) ∨
    (σ = sqE4 ∨ σ = sqE4.opposite (by omega)) := by
  rcases mem_squareBoundaryComplex_card_two_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h | h
  · exact Or.inl (orientedSimplex_eq_or_opp_sq (by omega)
      (RealizationCell.ext (h.trans sqE1_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_eq_or_opp_sq (by omega)
      (RealizationCell.ext (h.trans sqE2_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_eq_or_opp_sq (by omega)
      (RealizationCell.ext (h.trans sqE3_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (orientedSimplex_eq_or_opp_sq (by omega)
      (RealizationCell.ext (h.trans sqE4_face.symm)))))

/-- `ℤ`-linear equivalence identifying `squareBoundaryComplex.OrientedChain 0` with `Fin 4 → ℤ`.
-/
@[nolint defsWithUnderscore]
noncomputable def squareBoundaryChain0Equiv :
    squareBoundaryComplex.OrientedChain 0 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun c := ![c sqV0, c sqV1, c sqV2, c sqV3]
  invFun v := v 0 • elementaryChain sqV0 + v 1 • elementaryChain sqV1 +
    v 2 • elementaryChain sqV2 + v 3 • elementaryChain sqV3
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    let s : Fin 4 → squareBoundaryComplex.OrientedSimplex 0 := ![sqV0, sqV1, sqV2, sqV3]
    let f : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, sqV0_face, sqV1_face, sqV2_face, sqV3_face]
    have hinj : Function.Injective f := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    rcases sq_simplex0_eq_or σ with rfl | rfl | rfl | rfl
    · exact sq_combo4_eval s f hf hinj _ 0
    · exact sq_combo4_eval s f hf hinj _ 1
    · exact sq_combo4_eval s f hf hinj _ 2
    · exact sq_combo4_eval s f hf hinj _ 3
  right_inv v := by
    let s : Fin 4 → squareBoundaryComplex.OrientedSimplex 0 := ![sqV0, sqV1, sqV2, sqV3]
    let f : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, sqV0_face, sqV1_face, sqV2_face, sqV3_face]
    have hinj : Function.Injective f := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    ext i; fin_cases i
    · exact sq_combo4_eval s f hf hinj v 0
    · exact sq_combo4_eval s f hf hinj v 1
    · exact sq_combo4_eval s f hf hinj v 2
    · exact sq_combo4_eval s f hf hinj v 3
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

/-- `ℤ`-linear equivalence identifying `squareBoundaryComplex.OrientedChain 1` with `Fin 4 → ℤ`.
-/
@[nolint defsWithUnderscore]
noncomputable def squareBoundaryChain1Equiv :
    squareBoundaryComplex.OrientedChain 1 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun c := ![c sqE1, c sqE2, c sqE3, c sqE4]
  invFun v := v 0 • elementaryChain sqE1 + v 1 • elementaryChain sqE2 +
    v 2 • elementaryChain sqE3 + v 3 • elementaryChain sqE4
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    let s : Fin 4 → squareBoundaryComplex.OrientedSimplex 1 := ![sqE1, sqE2, sqE3, sqE4]
    let f : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {0, 3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, sqE1_face, sqE2_face, sqE3_face, sqE4_face]
    have hinj : Function.Injective f := by dsimp only [f]; decide
    rcases sq_simplex1_eq_or σ with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact sq_combo4_eval s f hf hinj _ 0
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg (sq_combo4_eval s f hf hinj ![c sqE1, c sqE2, c sqE3, c sqE4] 0)
    · exact sq_combo4_eval s f hf hinj _ 1
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg (sq_combo4_eval s f hf hinj ![c sqE1, c sqE2, c sqE3, c sqE4] 1)
    · exact sq_combo4_eval s f hf hinj _ 2
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg (sq_combo4_eval s f hf hinj ![c sqE1, c sqE2, c sqE3, c sqE4] 2)
    · exact sq_combo4_eval s f hf hinj _ 3
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      exact congrArg Neg.neg (sq_combo4_eval s f hf hinj ![c sqE1, c sqE2, c sqE3, c sqE4] 3)
  right_inv v := by
    let s : Fin 4 → squareBoundaryComplex.OrientedSimplex 1 := ![sqE1, sqE2, sqE3, sqE4]
    let f : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {0, 3}]
    have hf : ∀ j, (s j).face.1.1 = f j := fun j ↦ by
      fin_cases j <;> simp [s, f, sqE1_face, sqE2_face, sqE3_face, sqE4_face]
    have hinj : Function.Injective f := by dsimp only [f]; decide
    ext i; fin_cases i
    · exact sq_combo4_eval s f hf hinj v 0
    · exact sq_combo4_eval s f hf hinj v 1
    · exact sq_combo4_eval s f hf hinj v 2
    · exact sq_combo4_eval s f hf hinj v 3
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl
  map_smul' a c := by ext i; fin_cases i <;> rfl

/-- `squareBoundaryComplex` has trivial (`Subsingleton`) `2`-chain group. -/
theorem squareBoundaryChain2_subsingleton :
    Subsingleton (squareBoundaryComplex.OrientedChain 2) := by
  have : IsEmpty (squareBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_squareBoundaryComplex (le_refl 2)
  exact subsingleton_orientedChain_of_isEmpty squareBoundaryComplex 2

/-- On `squareBoundaryComplex`, `∂₁(e₁) = [1] - [0]`. -/
theorem squareBoundary_d1_e1 :
    orientedBoundary squareBoundaryComplex 0 (elementaryChain sqE1) =
      elementaryChain sqV1 - elementaryChain sqV0 :=
  boundary_edge_ofTuple_sq squareBoundaryComplex (by decide) _ sqV0_face sqV1_face

/-- On `squareBoundaryComplex`, `∂₁(e₂) = [2] - [1]`. -/
theorem squareBoundary_d1_e2 :
    orientedBoundary squareBoundaryComplex 0 (elementaryChain sqE2) =
      elementaryChain sqV2 - elementaryChain sqV1 :=
  boundary_edge_ofTuple_sq squareBoundaryComplex (by decide) _ sqV1_face sqV2_face

/-- On `squareBoundaryComplex`, `∂₁(e₃) = [3] - [2]`. -/
theorem squareBoundary_d1_e3 :
    orientedBoundary squareBoundaryComplex 0 (elementaryChain sqE3) =
      elementaryChain sqV3 - elementaryChain sqV2 :=
  boundary_edge_ofTuple_sq squareBoundaryComplex (by decide) _ sqV2_face sqV3_face

/-- On `squareBoundaryComplex`, `∂₁(e₄) = [0] - [3]`. -/
theorem squareBoundary_d1_e4 :
    orientedBoundary squareBoundaryComplex 0 (elementaryChain sqE4) =
      elementaryChain sqV0 - elementaryChain sqV3 :=
  boundary_edge_ofTuple_sq squareBoundaryComplex (by decide) _ sqV3_face sqV0_face

/-- The `4 × 4` boundary matrix `[∂₁]` for `squareBoundaryComplex` relative to
`(e₁, e₂, e₃, e₄)` and `([0], [1], [2], [3])`. -/
@[nolint defsWithUnderscore]
def squareBoundaryMatrix1 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![ ![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1] ]

/-- `squareBoundaryMatrix1` computes `∂₁` under `squareBoundaryChain1Equiv` and
`squareBoundaryChain0Equiv`. -/
theorem squareBoundary_d1_matrix_eq (v : Fin 4 → ℤ) :
    squareBoundaryChain0Equiv
        (orientedBoundary squareBoundaryComplex 0 (squareBoundaryChain1Equiv.symm v)) =
      squareBoundaryMatrix1.mulVec v := by
  have hexp : orientedBoundary squareBoundaryComplex 0 (squareBoundaryChain1Equiv.symm v) =
      (v 3 - v 0) • elementaryChain sqV0 + (v 0 - v 1) • elementaryChain sqV1 +
        (v 1 - v 2) • elementaryChain sqV2 + (v 2 - v 3) • elementaryChain sqV3 := by
    change orientedBoundary squareBoundaryComplex 0 (v 0 • elementaryChain sqE1 +
        v 1 • elementaryChain sqE2 + v 2 • elementaryChain sqE3 +
        v 3 • elementaryChain sqE4) = _
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      squareBoundary_d1_e1, squareBoundary_d1_e2, squareBoundary_d1_e3, squareBoundary_d1_e4]
    simp only [smul_sub, sub_smul]; abel
  have h0 := sqV0_face; have h1 := sqV1_face; have h2 := sqV2_face; have h3 := sqV3_face
  rw [hexp]
  ext i
  fin_cases i <;>
    simp [squareBoundaryChain0Equiv, squareBoundaryMatrix1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four,
      elem_zero_of_face_sq h0 h1 (by decide), elem_zero_of_face_sq h0 h2 (by decide),
      elem_zero_of_face_sq h0 h3 (by decide), elem_zero_of_face_sq h1 h0 (by decide),
      elem_zero_of_face_sq h1 h2 (by decide), elem_zero_of_face_sq h1 h3 (by decide),
      elem_zero_of_face_sq h2 h0 (by decide), elem_zero_of_face_sq h2 h1 (by decide),
      elem_zero_of_face_sq h2 h3 (by decide), elem_zero_of_face_sq h3 h0 (by decide),
      elem_zero_of_face_sq h3 h1 (by decide), elem_zero_of_face_sq h3 h2 (by decide)] <;> ring

/-- Entrywise comparison between `orientedBoundaryMatrix sqOrient1 sqOrient0` and
`squareBoundaryMatrix1`. -/
theorem orientedBoundaryMatrix_squareBoundary_eq (i j : Fin 4) :
    let vCell : Fin 4 → squareBoundaryComplex.RealizationCell 0 :=
      ![sqV0.face, sqV1.face, sqV2.face, sqV3.face]
    let eCell : Fin 4 → squareBoundaryComplex.RealizationCell 1 :=
      ![sqE1.face, sqE2.face, sqE3.face, sqE4.face]
    orientedBoundaryMatrix sqOrient1 sqOrient0 (vCell i) (eCell j) =
      squareBoundaryMatrix1 i j := by
  intro vCell eCell
  rw [orientedBoundaryMatrix_apply]
  have h0 := sqV0_face; have h1 := sqV1_face; have h2 := sqV2_face; have h3 := sqV3_face
  fin_cases j
  · change (orientedBoundary squareBoundaryComplex 0
        (elementaryChain (sqOrient1.simplex sqE1.face))) (sqOrient0.simplex (vCell i)) = _
    rw [sqOrient1_1, squareBoundary_d1_e1]
    fin_cases i <;> simp [vCell, sqOrient0_0, sqOrient0_1, sqOrient0_2, sqOrient0_3,
      squareBoundaryMatrix1,
      elem_zero_of_face_sq h1 h0 (by decide), elem_zero_of_face_sq h0 h1 (by decide),
      elem_zero_of_face_sq h1 h2 (by decide), elem_zero_of_face_sq h0 h2 (by decide),
      elem_zero_of_face_sq h1 h3 (by decide), elem_zero_of_face_sq h0 h3 (by decide)]
  · change (orientedBoundary squareBoundaryComplex 0
        (elementaryChain (sqOrient1.simplex sqE2.face))) (sqOrient0.simplex (vCell i)) = _
    rw [sqOrient1_2, squareBoundary_d1_e2]
    fin_cases i <;> simp [vCell, sqOrient0_0, sqOrient0_1, sqOrient0_2, sqOrient0_3,
      squareBoundaryMatrix1,
      elem_zero_of_face_sq h2 h0 (by decide), elem_zero_of_face_sq h1 h0 (by decide),
      elem_zero_of_face_sq h2 h1 (by decide), elem_zero_of_face_sq h1 h2 (by decide),
      elem_zero_of_face_sq h2 h3 (by decide), elem_zero_of_face_sq h1 h3 (by decide)]
  · change (orientedBoundary squareBoundaryComplex 0
        (elementaryChain (sqOrient1.simplex sqE3.face))) (sqOrient0.simplex (vCell i)) = _
    rw [sqOrient1_3, squareBoundary_d1_e3]
    fin_cases i <;> simp [vCell, sqOrient0_0, sqOrient0_1, sqOrient0_2, sqOrient0_3,
      squareBoundaryMatrix1,
      elem_zero_of_face_sq h3 h0 (by decide), elem_zero_of_face_sq h2 h0 (by decide),
      elem_zero_of_face_sq h3 h1 (by decide), elem_zero_of_face_sq h2 h1 (by decide),
      elem_zero_of_face_sq h3 h2 (by decide), elem_zero_of_face_sq h2 h3 (by decide)]
  · change (orientedBoundary squareBoundaryComplex 0
        (elementaryChain (sqOrient1.simplex sqE4.face))) (sqOrient0.simplex (vCell i)) = _
    rw [sqOrient1_4, squareBoundary_d1_e4]
    fin_cases i <;> simp [vCell, sqOrient0_0, sqOrient0_1, sqOrient0_2, sqOrient0_3,
      squareBoundaryMatrix1,
      elem_zero_of_face_sq h0 h1 (by decide), elem_zero_of_face_sq h3 h1 (by decide),
      elem_zero_of_face_sq h0 h2 (by decide), elem_zero_of_face_sq h3 h2 (by decide),
      elem_zero_of_face_sq h0 h3 (by decide), elem_zero_of_face_sq h3 h0 (by decide)]

/-- `1`-cycles on `squareBoundaryComplex` are precisely integer multiples of
`e₁ + e₂ + e₃ + e₄`. -/
theorem squareBoundary_cycles1_iff (z : squareBoundaryComplex.OrientedChain 1) :
    z ∈ squareBoundaryComplex.orientedCycles 1 ↔
      ∃ x : ℤ, z = x • (elementaryChain sqE1 + elementaryChain sqE2 +
        elementaryChain sqE3 + elementaryChain sqE4) := by
  rw [mem_orientedCycles_succ_iff]
  constructor
  · intro hz
    let v := squareBoundaryChain1Equiv z
    have hmul : squareBoundaryMatrix1.mulVec v = 0 := by
      rw [← squareBoundary_d1_matrix_eq v,
        show squareBoundaryChain1Equiv.symm v = z from squareBoundaryChain1Equiv.symm_apply_apply z,
        hz, map_zero]
    have r1 : v 0 - v 1 = 0 := by
      have h := congrFun hmul 1
      simp [squareBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
      omega
    have r2 : v 1 - v 2 = 0 := by
      have h := congrFun hmul 2
      simp [squareBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
      omega
    have r3 : v 2 - v 3 = 0 := by
      have h := congrFun hmul 3
      simp [squareBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
      omega
    have hv1 : v 1 = v 0 := (sub_eq_zero.mp r1).symm
    have hv2 : v 2 = v 0 := (sub_eq_zero.mp r2).symm.trans hv1
    have hv3 : v 3 = v 0 := (sub_eq_zero.mp r3).symm.trans hv2
    refine ⟨v 0, ?_⟩
    calc
      z = squareBoundaryChain1Equiv.symm v := (squareBoundaryChain1Equiv.symm_apply_apply z).symm
      _ = v 0 • elementaryChain sqE1 + v 1 • elementaryChain sqE2 +
            v 2 • elementaryChain sqE3 + v 3 • elementaryChain sqE4 := rfl
      _ = v 0 • (elementaryChain sqE1 + elementaryChain sqE2 +
            elementaryChain sqE3 + elementaryChain sqE4) := by
          rw [hv1, hv2, hv3, smul_add, smul_add, smul_add]
  · rintro ⟨x, rfl⟩
    rw [map_zsmul, map_add, map_add, map_add, squareBoundary_d1_e1, squareBoundary_d1_e2,
      squareBoundary_d1_e3, squareBoundary_d1_e4]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel

/-- `squareBoundaryComplex.orientedCycles 1` is isomorphic to `ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def squareBoundaryCycles1EquivInt :
    squareBoundaryComplex.orientedCycles 1 ≃+ ℤ :=
  { toFun := fun z ↦ z.1 sqE1
    invFun := fun x ↦ ⟨x • (elementaryChain sqE1 + elementaryChain sqE2 +
        elementaryChain sqE3 + elementaryChain sqE4),
      (squareBoundary_cycles1_iff _).mpr ⟨x, rfl⟩⟩
    left_inv := fun z ↦ by
      obtain ⟨x, hx⟩ := (squareBoundary_cycles1_iff z.1).mp z.2
      refine Subtype.ext ?_
      change (z.1 sqE1) • (elementaryChain sqE1 + elementaryChain sqE2 +
        elementaryChain sqE3 + elementaryChain sqE4) = z.1
      have hev : z.1 sqE1 = x := by
        rw [hx, OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
          OrientedChain.add_apply, elementaryChain_apply_self,
          elem_zero_of_face_sq sqE2_face sqE1_face (by decide),
          elem_zero_of_face_sq sqE3_face sqE1_face (by decide),
          elem_zero_of_face_sq sqE4_face sqE1_face (by decide),
          add_zero, add_zero, add_zero, smul_eq_mul, mul_one]
      rw [hev, ← hx]
    right_inv := fun x ↦ by
      change (x • (elementaryChain sqE1 + elementaryChain sqE2 +
          elementaryChain sqE3 + elementaryChain sqE4)) sqE1 = x
      rw [OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
        OrientedChain.add_apply, elementaryChain_apply_self,
        elem_zero_of_face_sq sqE2_face sqE1_face (by decide),
        elem_zero_of_face_sq sqE3_face sqE1_face (by decide),
        elem_zero_of_face_sq sqE4_face sqE1_face (by decide),
        add_zero, add_zero, add_zero, smul_eq_mul, mul_one]
    map_add' := fun _ _ ↦ rfl }

/-- On `squareBoundaryComplex`, `B_1 = ⊥`. -/
theorem squareBoundary_boundaries1_eq_bot :
    squareBoundaryComplex.orientedBoundaries 1 = ⊥ := by
  have : IsEmpty (squareBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_squareBoundaryComplex (le_refl 2)
  exact orientedBoundaries_eq_bot_of_isEmpty squareBoundaryComplex 1

/-- On `squareBoundaryComplex`, `H_1(K) ≃+ ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def squareBoundaryHomology1EquivInt :
    squareBoundaryComplex.OrientedHomology 1 ≃+ ℤ := by
  have : IsEmpty (squareBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_squareBoundaryComplex (le_refl 2)
  exact (orientedHomologyEquivCyclesOfIsEmpty squareBoundaryComplex 1).trans
    squareBoundaryCycles1EquivInt

/-- On `squareBoundaryComplex`, `H_0(K) ≃+ ℤ` (since all four vertices lie in one connected
cycle). -/
@[nolint defsWithUnderscore]
noncomputable def squareBoundaryHomology0EquivInt :
    squareBoundaryComplex.OrientedHomology 0 ≃+ ℤ := by
  have h10 : elementaryChain sqV1 - elementaryChain sqV0 ∈
      squareBoundaryComplex.orientedBoundaries 0 :=
    ⟨elementaryChain sqE1, squareBoundary_d1_e1⟩
  have h20 : elementaryChain sqV2 - elementaryChain sqV0 ∈
      squareBoundaryComplex.orientedBoundaries 0 :=
    ⟨elementaryChain sqE1 + elementaryChain sqE2, by
      rw [map_add, squareBoundary_d1_e1, squareBoundary_d1_e2]; abel⟩
  have h30 : elementaryChain sqV3 - elementaryChain sqV0 ∈
      squareBoundaryComplex.orientedBoundaries 0 :=
    ⟨-elementaryChain sqE4, by rw [map_neg, squareBoundary_d1_e4]; abel⟩
  have hker : squareBoundaryComplex.orientedBoundaries 0 =
      squareBoundaryComplex.orientedAugmentation.ker := by
    apply le_antisymm
    · rw [orientedBoundaries_def, AddMonoidHom.range_le_ker_iff]
      exact orientedAugmentation_comp_orientedBoundary squareBoundaryComplex
    · intro z hz
      rw [AddMonoidHom.mem_ker] at hz
      have hdecomp : z = z sqV0 • elementaryChain sqV0 + z sqV1 • elementaryChain sqV1 +
          z sqV2 • elementaryChain sqV2 + z sqV3 • elementaryChain sqV3 :=
        (squareBoundaryChain0Equiv.symm_apply_apply z).symm
      have haug : z sqV0 + z sqV1 + z sqV2 + z sqV3 = 0 := by
        have h := congrArg squareBoundaryComplex.orientedAugmentation hdecomp
        rw [hz, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
          orientedAugmentation_elementaryChain, orientedAugmentation_elementaryChain,
          orientedAugmentation_elementaryChain, orientedAugmentation_elementaryChain] at h
        simpa [smul_eq_mul] using h.symm
      have hsub : z = z sqV1 • (elementaryChain sqV1 - elementaryChain sqV0) +
          z sqV2 • (elementaryChain sqV2 - elementaryChain sqV0) +
          z sqV3 • (elementaryChain sqV3 - elementaryChain sqV0) := by
        calc
          z = z sqV0 • elementaryChain sqV0 + z sqV1 • elementaryChain sqV1 +
                z sqV2 • elementaryChain sqV2 + z sqV3 • elementaryChain sqV3 := hdecomp
          _ = (-(z sqV1 + z sqV2 + z sqV3)) • elementaryChain sqV0 +
                z sqV1 • elementaryChain sqV1 + z sqV2 • elementaryChain sqV2 +
                z sqV3 • elementaryChain sqV3 := by
              rw [show z sqV0 = -(z sqV1 + z sqV2 + z sqV3) by omega]
          _ = z sqV1 • (elementaryChain sqV1 - elementaryChain sqV0) +
                z sqV2 • (elementaryChain sqV2 - elementaryChain sqV0) +
                z sqV3 • (elementaryChain sqV3 - elementaryChain sqV0) := by
              simp only [neg_smul, add_zsmul, smul_sub]; abel
      rw [hsub]
      exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ h10 _) (AddSubgroup.zsmul_mem _ h20 _))
        (AddSubgroup.zsmul_mem _ h30 _)
  let ψ : squareBoundaryComplex.orientedCycles 0 →+ ℤ :=
    squareBoundaryComplex.orientedAugmentation.comp (AddSubgroup.subtype _)
  have hψker : ψ.ker =
      (squareBoundaryComplex.orientedBoundaries 0).addSubgroupOf _ := by
    ext ⟨z, hz⟩
    simp only [ψ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddSubgroup.mem_addSubgroupOf, hker]
  have hψsurj : Function.Surjective ψ := fun n ↦
    ⟨⟨n • elementaryChain sqV0, trivial⟩, by
      dsimp only [ψ]; rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, map_zsmul,
        orientedAugmentation_elementaryChain, smul_eq_mul, mul_one]⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hψker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψsurj)

end SquareBoundaryExample

end Papers.arxiv_2511_03326
