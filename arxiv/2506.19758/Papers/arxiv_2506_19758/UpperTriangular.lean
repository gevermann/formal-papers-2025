module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Towers, Ismael Gutierrez, Luis
   Fernandez, "The nilpotent graph of a finite-dimensional Lie algebra", arXiv:2506.19758,
   https://arxiv.org/abs/2506.19758v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19758.NilpotentGraph

/-!
# Nilpotent Graphs of Upper Triangular Lie Algebras

This module formalizes the Section 2 matrix Lie algebra examples and the complete Section 4
structural analysis of the nilpotent graph of $\mathfrak{t}(2, F)$ (and its complement in
Section 6), covering:

1. **Section 2 Lie algebra examples**: nilpotency of strictly upper triangular matrices
   $\mathfrak{u}(n, R)$, solvability and non-nilpotency of $\mathfrak{t}(n, R)$ for $n \ge 2$,
   and solvability, non-nilpotency, derived series, and center triviality of the $2$-dimensional
   affine Lie algebra `TauCeti.LieAlgebra.AffineLine R`.
2. **Bracket, center, nilpotentizer, and pointwise nilpotentizers of $\mathfrak{t}(2, F)$**:
   for $L = \mathfrak{t}(2, F)$, $\mathrm{nil}(L) = Z(L) = F \cdot I_2$, $L^2 = F \cdot E_{01}$,
   $\langle x, w \rangle$ is nilpotent iff $[x, w] = 0$, and for every $x \notin Z(L)$ the
   pointwise nilpotentizer $\mathrm{nil}_L(x)$ is a $2$-dimensional abelian subalgebra.
3. **Components and regularity of $\Gamma_{\mathfrak{N}}(\mathfrak{t}(2, \mathbb{F}_q))$**:
   an explicit slope isomorphism `(nilpotentGraph F _).ConnectedComponent ≃ Option F`, giving
   $q + 1$ connected components each isomorphic to the complete graph $K_{q(q-1)}$, and
   $(q^2 - q - 1)$-regularity.
4. **Concrete finite-field specializations and complement connectivity**: exact component, complete
   clique, and invertible-matrix counts for $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_4$, and
   $\mathbb{F}_5$, plus connectedness of $\Gamma_{\mathfrak{N}}(\mathfrak{t}(2, \mathbb{F}_2))^c$.

## Main declarations

* `Papers.arxiv_2506_19758.strictUpperTriangular_isNilpotent`,
  `Papers.arxiv_2506_19758.upperTriangular_isSolvable_not_isNilpotent`,
  `Papers.arxiv_2506_19758.affineLine_solvable_not_isNilpotent`: Section 2 examples of nilpotent,
  solvable non-nilpotent, and centerless $2$-dimensional Lie algebras.
* `Papers.arxiv_2506_19758.upperTriangularFinTwo_bracket_eq`,
  `Papers.arxiv_2506_19758.mem_center_upperTriangularFinTwo_iff`,
  `Papers.arxiv_2506_19758.nilpotentizer_upperTriangularFinTwo_eq_center`,
  `Papers.arxiv_2506_19758.nilpotentizerAt_upperTriangularFinTwo_subalgebra`: Section 4 setup and
  Lemma 4.4.
* `Papers.arxiv_2506_19758.connectedComponentEquivOptionUpperTriangularFinTwo`,
  `Papers.arxiv_2506_19758.card_connectedComponent_upperTriangularFinTwo`,
  `Papers.arxiv_2506_19758.connectedComponent_iso_top_upperTriangularFinTwo`,
  `Papers.arxiv_2506_19758.isRegularOfDegree_nilpotentGraph_upperTriangularFinTwo`: Theorem 4.5
  and Corollary 4.6.
* `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_zmod2`,
  `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_zmod3`,
  `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_gf4_zmod5`,
  `Papers.arxiv_2506_19758.connected_nonNilpotentGraph_upperTriangularFinTwo_zmod2`: concrete
  finite-field examples from Sections 4 and 6.

## Source correspondence

From David Towers, Ismael Gutierrez, and Luis Fernandez,
*The nilpotent graph of a finite-dimensional Lie algebra* (`arXiv:2506.19758v1`):
* Section 2 (matrix & 2D examples, lines 207–212): `strictUpperTriangular_isNilpotent`,
  `upperTriangular_isSolvable_not_isNilpotent`, `affineLine_solvable_not_isNilpotent`.
* Section 4 (setup, line 730): `mem_center_upperTriangularFinTwo_iff`,
  `nilpotentizer_upperTriangularFinTwo_eq_center`,
  `derivedSeries_one_upperTriangularFinTwo_eq_span`.
* Section 4 (Lemma 4.4): `nilpotentizerAt_upperTriangularFinTwo_subalgebra`.
* Section 4 (Theorem 4.5): `connectedComponentEquivOptionUpperTriangularFinTwo`,
  `card_connectedComponent_upperTriangularFinTwo`,
  `connectedComponent_iso_top_upperTriangularFinTwo`.
* Section 4 (Corollary 4.6): `isRegularOfDegree_nilpotentGraph_upperTriangularFinTwo`.
* Section 4 (Example 4.1): `upperTriangularFinTwo_nilpotentGraph_zmod2`.
* Section 4 (Example 4.2, with corrected count of invertible scalar matrices):
  `upperTriangularFinTwo_nilpotentGraph_zmod3`.
* Section 4 (Remark 4.3): `upperTriangularFinTwo_nilpotentGraph_gf4_zmod5`.
* Section 6 (Example 6.6): `connected_nonNilpotentGraph_upperTriangularFinTwo_zmod2`.

## Formalization Notes

In Example 4.2, the remark that $\mathrm{diag}(2, 2)$ is the unique invertible matrix of
$\mathfrak{t}(2, \mathbb{F}_3)$ outside the graph components overlooks the identity matrix
$\mathrm{diag}(1, 1)$; both $I_2$ and $2 I_2$ lie in $\mathrm{nil}(\mathfrak{t}(2, \mathbb{F}_3))$
(see `Papers.arxiv_2506_19758.Errata`).
-/

public section

namespace Papers.arxiv_2506_19758

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix and affine-line Lie algebra examples (Section 2) -/

section MatrixAndAffineExamples

/-- For any commutative ring `R` and `n : ℕ`, the strictly upper triangular matrix Lie algebra
`TauCeti.strictUpperTriangular R (Fin n)` is nilpotent. -/
theorem strictUpperTriangular_isNilpotent (R : Type*) [CommRing R] (n : ℕ) :
    LieRing.IsNilpotent (TauCeti.strictUpperTriangular R (Fin n)) :=
  TauCeti.isNilpotent_strictUpperTriangular

private lemma single_mem_lcs_upperTriangular {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) :
    (⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : R),
      TauCeti.single_mem_upperTriangular (Fin.mk_le_mk.mpr (by omega)) 1⟩ :
      TauCeti.upperTriangular R (Fin n)) ∈
      LieModule.lowerCentralSeries R
        (TauCeti.upperTriangular R (Fin n)) (TauCeti.upperTriangular R (Fin n)) k := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let e00 : TauCeti.upperTriangular R (Fin n) :=
    ⟨Matrix.single i0 i0 1, TauCeti.single_mem_upperTriangular le_rfl 1⟩
  let e01 : TauCeti.upperTriangular R (Fin n) :=
    ⟨Matrix.single i0 i1 1, TauCeti.single_mem_upperTriangular (Fin.mk_le_mk.mpr (by omega)) 1⟩
  have hbr : ⁅e00, e01⁆ = e01 := Subtype.ext <| by
    have hne : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [i0, i1] at this
    simpa [e00, e01] using Matrix.lie_single_self_single_of_ne hne (1 : R)
  induction k with
  | zero => exact LieSubmodule.mem_top _
  | succ k ih =>
    change e01 ∈ LieModule.lowerCentralSeries R
      (TauCeti.upperTriangular R (Fin n)) (TauCeti.upperTriangular R (Fin n)) (k + 1)
    rw [LieModule.lowerCentralSeries_succ, ← hbr]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e00) ih

/-- For `n ≥ 2` over any nontrivial commutative ring `R`, `TauCeti.upperTriangular R (Fin n)` is
solvable (`LieAlgebra.IsSolvable`) and not nilpotent (`¬ LieRing.IsNilpotent`). -/
theorem upperTriangular_isSolvable_not_isNilpotent {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    LieAlgebra.IsSolvable (TauCeti.upperTriangular R (Fin n)) ∧
      ¬ LieRing.IsNilpotent (TauCeti.upperTriangular R (Fin n)) := by
  refine ⟨TauCeti.isSolvable_upperTriangular, fun hnil ↦ ?_⟩
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R
    (TauCeti.upperTriangular R (Fin n)) (TauCeti.upperTriangular R (Fin n))).mp hnil
  have hmem := single_mem_lcs_upperTriangular (R := R) hn k
  rw [hk, LieSubmodule.mem_bot] at hmem
  have h01 := congrArg (fun M : TauCeti.upperTriangular R (Fin n) ↦
    (M : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨1, by omega⟩) hmem
  simp only [Matrix.single_apply, and_self, ↓reduceIte, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Over any nontrivial commutative ring `R`, the `2`-dimensional non-abelian Lie algebra
`TauCeti.LieAlgebra.AffineLine R` is solvable, not nilpotent, has vanishing second derived ideal
`derivedSeries R (AffineLine R) 2 = ⊥`, and has trivial center. -/
theorem affineLine_solvable_not_isNilpotent (R : Type*) [CommRing R] [Nontrivial R] :
    LieAlgebra.IsSolvable (TauCeti.LieAlgebra.AffineLine R) ∧
      ¬ LieRing.IsNilpotent (TauCeti.LieAlgebra.AffineLine R) ∧
      derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 2 = ⊥ ∧
      LieAlgebra.center R (TauCeti.LieAlgebra.AffineLine R) = ⊥ := by
  have hds2 : derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 2 = ⊥ := by
    have h1 : ∀ u ∈ derivedSeries R (TauCeti.LieAlgebra.AffineLine R) 1, u.1 = 0 := by
      intro u hu
      rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
        derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨p, -, q, -, rfl⟩ := h; rfl
      | zero => rfl
      | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      | smul _ _ _ ih => simp [ih]
    rw [eq_bot_iff]
    intro a ha
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    rw [LieSubmodule.mem_bot]
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      ext <;> simp [h1 p hp, h1 q hq]
    | zero => rfl
    | add _ _ _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [ih, smul_zero]
  have hsolv : LieAlgebra.IsSolvable (TauCeti.LieAlgebra.AffineLine R) :=
    LieAlgebra.IsSolvable.mk (R := R) hds2
  have hnonnil : ¬ LieRing.IsNilpotent (TauCeti.LieAlgebra.AffineLine R) := by
    intro hnil
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R
      (TauCeti.LieAlgebra.AffineLine R) (TauCeti.LieAlgebra.AffineLine R)).mp hnil
    have hmem : ∀ m : ℕ, TauCeti.LieAlgebra.AffineLine.translation R ∈
        LieModule.lowerCentralSeries R
          (TauCeti.LieAlgebra.AffineLine R) (TauCeti.LieAlgebra.AffineLine R) m := by
      intro m
      induction m with
      | zero => exact LieSubmodule.mem_top _
      | succ m ih =>
        rw [LieModule.lowerCentralSeries_succ,
          ← TauCeti.LieAlgebra.AffineLine.lie_dilation_translation]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih
    have hbot := hmem k
    rw [hk, LieSubmodule.mem_bot] at hbot
    exact TauCeti.LieAlgebra.AffineLine.translation_ne_zero R hbot
  have hcent : LieAlgebra.center R (TauCeti.LieAlgebra.AffineLine R) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LieModule.mem_maxTrivSubmodule] at hu
    have h1 := congrArg Prod.snd (hu (TauCeti.LieAlgebra.AffineLine.translation R))
    have h2 := congrArg Prod.snd (hu (TauCeti.LieAlgebra.AffineLine.dilation R))
    simp only [TauCeti.LieAlgebra.AffineLine.snd_lie,
      TauCeti.LieAlgebra.AffineLine.fst_translation, TauCeti.LieAlgebra.AffineLine.snd_translation,
      TauCeti.LieAlgebra.AffineLine.fst_dilation, TauCeti.LieAlgebra.AffineLine.snd_dilation,
      zero_mul, one_mul, sub_zero, zero_sub, neg_eq_zero, Prod.snd_zero] at h1 h2
    rw [LieSubmodule.mem_bot]
    exact Prod.ext h1 h2
  exact ⟨hsolv, hnonnil, hds2, hcent⟩

end MatrixAndAffineExamples

/-! ### 2. Structure of `t(2, F)` and Lemma 4.4 -/

section UpperTriangularFinTwo

private def utId (R : Type*) [CommRing R] : TauCeti.upperTriangular R (Fin 2) :=
  ⟨1, TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def utSuper (R : Type*) [CommRing R] : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

private def utDiagTop (R : Type*) [CommRing R] : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single 0 0 1, TauCeti.single_mem_upperTriangular le_rfl 1⟩

@[simp]
private lemma utId_val {R : Type*} [CommRing R] :
    (utId R : Matrix (Fin 2) (Fin 2) R) = 1 := rfl

@[simp]
private lemma utSuper_val {R : Type*} [CommRing R] :
    (utSuper R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 0 1 1 := rfl

@[simp]
private lemma utDiagTop_val {R : Type*} [CommRing R] :
    (utDiagTop R : Matrix (Fin 2) (Fin 2) R) = Matrix.single 0 0 1 := rfl

private lemma utSuper_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : utSuper R ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : TauCeti.upperTriangular R (Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) R) 0 1) h
  simp at h01

private lemma mem_upperTriangular_finTwo_apply_one_zero {R : Type*} [CommRing R]
    (x : TauCeti.upperTriangular R (Fin 2)) :
    (x : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  TauCeti.mem_upperTriangular_iff.mp x.2 1 0 (by decide)

/-- Explicit commutator formula in `TauCeti.upperTriangular R (Fin 2)`:
`⁅x, w⁆ = ((x 0 0 - x 1 1) * w 0 1 - (w 0 0 - w 1 1) * x 0 1) • E₀₁`. -/
theorem upperTriangularFinTwo_bracket_eq {R : Type*} [CommRing R]
    (x w : TauCeti.upperTriangular R (Fin 2)) :
    ⁅x, w⁆ = (((x : Matrix (Fin 2) (Fin 2) R) 0 0 - (x : Matrix (Fin 2) (Fin 2) R) 1 1) *
        (w : Matrix (Fin 2) (Fin 2) R) 0 1 -
      ((w : Matrix (Fin 2) (Fin 2) R) 0 0 - (w : Matrix (Fin 2) (Fin 2) R) 1 1) *
        (x : Matrix (Fin 2) (Fin 2) R) 0 1) •
      ⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩ := by
  apply Subtype.ext
  ext i j
  have hx10 := mem_upperTriangular_finTwo_apply_one_zero x
  have hw10 := mem_upperTriangular_finTwo_apply_one_zero w
  change (((x : Matrix (Fin 2) (Fin 2) R) * (w : Matrix (Fin 2) (Fin 2) R) -
    (w : Matrix (Fin 2) (Fin 2) R) * (x : Matrix (Fin 2) (Fin 2) R)) i j) = _
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hw10, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hw10]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hw10, mul_comm]

/-- An element of `TauCeti.upperTriangular R (Fin 2)` lies in the center if and only if it is a
scalar matrix (`x 0 0 = x 1 1 ∧ x 0 1 = 0`). -/
theorem mem_center_upperTriangularFinTwo_iff {R : Type*} [CommRing R]
    (x : TauCeti.upperTriangular R (Fin 2)) :
    x ∈ LieAlgebra.center R (TauCeti.upperTriangular R (Fin 2)) ↔
      (x : Matrix (Fin 2) (Fin 2) R) 0 0 = (x : Matrix (Fin 2) (Fin 2) R) 1 1 ∧
        (x : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have hsup := congrArg (fun M : TauCeti.upperTriangular R (Fin 2) ↦
      (M : Matrix (Fin 2) (Fin 2) R) 0 1) (hx (utSuper R))
    have hdiag := congrArg (fun M : TauCeti.upperTriangular R (Fin 2) ↦
      (M : Matrix (Fin 2) (Fin 2) R) 0 1) (hx (utDiagTop R))
    rw [upperTriangularFinTwo_bracket_eq] at hsup hdiag
    simp only [utSuper_val, utDiagTop_val, Matrix.single_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply] at hsup hdiag
    norm_num at hsup hdiag
    exact ⟨(sub_eq_zero.mp hsup).symm, hdiag⟩
  · rintro ⟨hd, h01⟩ w
    rw [upperTriangularFinTwo_bracket_eq, hd, sub_self, zero_mul, h01, mul_zero, sub_self,
      zero_smul]

/-- The first derived ideal of `TauCeti.upperTriangular R (Fin 2)` is the `R`-span of `E₀₁`. -/
theorem derivedSeries_one_upperTriangularFinTwo_eq_span (R : Type*) [CommRing R] :
    (derivedSeries R (TauCeti.upperTriangular R (Fin 2)) 1).toSubmodule =
      Submodule.span R
        ({⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩} :
          Set (TauCeti.upperTriangular R (Fin 2))) := by
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, -, y, -, rfl⟩ := h
      rw [upperTriangularFinTwo_bracket_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    | zero => exact zero_mem _
    | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
    | smul _ _ _ ih => exact Submodule.smul_mem _ _ ih
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    have hbr : ⁅utDiagTop R, utSuper R⁆ = utSuper R := by
      rw [upperTriangularFinTwo_bracket_eq]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    change utSuper R ∈ _
    rw [← hbr]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

private lemma isLieAbelian_lieSpan_pair_of_eq_zero {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {x y : L} (hxy : ⁅x, y⁆ = 0) :
    IsLieAbelian (LieSubalgebra.lieSpan R L {x, y}) := by
  have hzero : ∀ a ∈ ({x, y} : Set L), ∀ b ∈ ({x, y} : Set L), ⁅a, b⁆ = 0 := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · exact lie_self _
    · exact hxy
    · rw [← lie_skew, hxy, neg_zero]
    · exact lie_self _
  have hsp := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (R := R) hzero
  have hall_right : ∀ a ∈ ({x, y} : Set L), ∀ b ∈ Submodule.span R ({x, y} : Set L),
      ⁅a, b⁆ = 0 := by
    intro a ha b hb
    induction hb using Submodule.span_induction with
    | mem z hz => exact hzero a ha z hz
    | zero => exact lie_zero a
    | add _ _ _ _ ih1 ih2 => rw [lie_add, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [lie_smul, ih, smul_zero]
  have hall : ∀ a ∈ Submodule.span R ({x, y} : Set L),
      ∀ b ∈ Submodule.span R ({x, y} : Set L), ⁅a, b⁆ = 0 := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem z hz => exact hall_right z hz b hb
    | zero => exact zero_lie b
    | add _ _ _ _ ih1 ih2 => rw [add_lie, ih1, ih2, zero_add]
    | smul _ _ _ ih => rw [smul_lie, ih, smul_zero]
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact Subtype.ext (hall a (hsp ▸ ha) b (hsp ▸ hb))

/-- Over any field `F`, two upper triangular `2 × 2` matrices generate a nilpotent Lie subalgebra
if and only if they commute. -/
theorem isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff {F : Type*} [Field F]
    (x w : TauCeti.upperTriangular F (Fin 2)) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan F (TauCeti.upperTriangular F (Fin 2)) {x, w}) ↔
      ⁅x, w⁆ = 0 := by
  constructor
  · intro hnil
    by_contra hbr
    let _ : LieRing.IsNilpotent
        (LieSubalgebra.lieSpan F (TauCeti.upperTriangular F (Fin 2)) {x, w}) := hnil
    let S := LieSubalgebra.lieSpan F (TauCeti.upperTriangular F (Fin 2)) {x, w}
    have hxS : x ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert x {w})
    have hwS : w ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton w))
    set c : F :=
      ((x : Matrix (Fin 2) (Fin 2) F) 0 0 - (x : Matrix (Fin 2) (Fin 2) F) 1 1) *
          (w : Matrix (Fin 2) (Fin 2) F) 0 1 -
        ((w : Matrix (Fin 2) (Fin 2) F) 0 0 - (w : Matrix (Fin 2) (Fin 2) F) 1 1) *
          (x : Matrix (Fin 2) (Fin 2) F) 0 1
    have hc0 : c ≠ 0 := by
      intro hc
      apply hbr
      rw [upperTriangularFinTwo_bracket_eq]
      change c • utSuper F = 0
      rw [hc, zero_smul]
    have hsupS : utSuper F ∈ S := by
      have hbr_mem : ⁅x, w⁆ ∈ S := S.lie_mem hxS hwS
      have heq : c • utSuper F = ⁅x, w⁆ := (upperTriangularFinTwo_bracket_eq x w).symm
      have hsm := S.smul_mem c⁻¹ hbr_mem
      rwa [← heq, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
    have hd_ne : ((x : Matrix (Fin 2) (Fin 2) F) 0 0 - (x : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0) ∨
        ((w : Matrix (Fin 2) (Fin 2) F) 0 0 - (w : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0) := by
      by_contra hboth
      push Not at hboth
      apply hc0
      dsimp only [c]
      rw [hboth.1, hboth.2, zero_mul, zero_mul, sub_zero]
    have ad_nonnil : ∀ (u : TauCeti.upperTriangular F (Fin 2)), u ∈ S →
        (u : Matrix (Fin 2) (Fin 2) F) 0 0 - (u : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 → False := by
      intro u huS hu_ne
      set α : F := (u : Matrix (Fin 2) (Fin 2) F) 0 0 - (u : Matrix (Fin 2) (Fin 2) F) 1 1
      have had : ∀ m : ℕ, (((LieAlgebra.ad F S ⟨u, huS⟩) ^ m) ⟨utSuper F, hsupS⟩ : S).1 =
          α ^ m • utSuper F := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
          change ⁅u, (((LieAlgebra.ad F S ⟨u, huS⟩) ^ m) ⟨utSuper F, hsupS⟩ : S).1⁆ = _
          rw [ih, lie_smul, upperTriangularFinTwo_bracket_eq]
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [α, pow_succ, mul_comm]
      obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra (R := F) (L := S)
      have h0 : (((LieAlgebra.ad F S ⟨u, huS⟩) ^ (k + 1)) ⟨utSuper F, hsupS⟩ : S).1 = 0 := by
        have hpow_zero : (LieAlgebra.ad F S ⟨u, huS⟩) ^ (k + 1) = 0 := by
          rw [pow_succ', hk ⟨u, huS⟩, mul_zero]
        have := congrArg Subtype.val
          (DFunLike.congr_fun hpow_zero ⟨utSuper F, hsupS⟩)
        simpa using this
      rw [had (k + 1)] at h0
      have hcoef := (smul_eq_zero.mp h0).resolve_right (utSuper_ne_zero (R := F))
      exact pow_ne_zero (k + 1) hu_ne hcoef
    rcases hd_ne with hx_ne | hw_ne
    · exact ad_nonnil x hxS hx_ne
    · exact ad_nonnil w hwS hw_ne
  · intro hbr
    have : IsLieAbelian (LieSubalgebra.lieSpan F (TauCeti.upperTriangular F (Fin 2)) {x, w}) :=
      isLieAbelian_lieSpan_pair_of_eq_zero hbr
    infer_instance

/-- Over any field `F`, `nilpotentizer F (TauCeti.upperTriangular F (Fin 2))` equals the center
(the scalar multiples of `I₂`). -/
theorem nilpotentizer_upperTriangularFinTwo_eq_center (F : Type*) [Field F] :
    nilpotentizer F (TauCeti.upperTriangular F (Fin 2)) =
      (center F (TauCeti.upperTriangular F (Fin 2)) : Set (TauCeti.upperTriangular F (Fin 2))) := by
  refine Set.Subset.antisymm ?_ center_subset_nilpotentizer
  intro x hx
  rw [SetLike.mem_coe, mem_center_upperTriangularFinTwo_iff]
  have h1 : ⁅x, utSuper F⁆ = 0 :=
    (isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff x (utSuper F)).mp (hx (utSuper F))
  have h2 : ⁅x, utDiagTop F⁆ = 0 :=
    (isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff x (utDiagTop F)).mp (hx (utDiagTop F))
  have h1' := congrArg (fun M : TauCeti.upperTriangular F (Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) F) 0 1) h1
  have h2' := congrArg (fun M : TauCeti.upperTriangular F (Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) F) 0 1) h2
  rw [upperTriangularFinTwo_bracket_eq] at h1' h2'
  simp only [utSuper_val, utDiagTop_val, Matrix.single_apply, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at h1' h2'
  norm_num at h1' h2'
  exact ⟨sub_eq_zero.mp h1', h2'⟩

private def utEquivFinThree (R : Type*) [CommRing R] :
    TauCeti.upperTriangular R (Fin 2) ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![(x : Matrix (Fin 2) (Fin 2) R) 0 0,
    (x : Matrix (Fin 2) (Fin 2) R) 1 1,
    (x : Matrix (Fin 2) (Fin 2) R) 0 1]
  invFun v := ⟨Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v 0
    | 1, 1 => v 1
    | 0, 1 => v 2
    | 1, 0 => 0,
    TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  left_inv x := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (mem_upperTriangular_finTwo_apply_one_zero x).symm
    · rfl
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

/-- Over any field `F`, `TauCeti.upperTriangular F (Fin 2)` has dimension `3`. -/
theorem finrank_upperTriangularFinTwo (F : Type*) [Field F] :
    Module.finrank F (TauCeti.upperTriangular F (Fin 2)) = 3 := by
  rw [(utEquivFinThree F).finrank_eq, Module.finrank_fin_fun]

/-- In `L = t(2, F)` over any field `F`, if `x ∉ Z(L)`, then `nil_L(x)` is a `2`-dimensional
abelian Lie subalgebra of `L` (namely `centralizerSubalgebra F x`, spanned by `I₂` and `x`). -/
theorem nilpotentizerAt_upperTriangularFinTwo_subalgebra {F : Type*} [Field F]
    {x : TauCeti.upperTriangular F (Fin 2)}
    (hx : x ∉ center F (TauCeti.upperTriangular F (Fin 2))) :
    ∃ S : LieSubalgebra F (TauCeti.upperTriangular F (Fin 2)),
      (S : Set (TauCeti.upperTriangular F (Fin 2))) =
        nilpotentizerAt F (TauCeti.upperTriangular F (Fin 2)) x ∧
      IsLieAbelian S ∧ Module.finrank F S = 2 := by
  let L := TauCeti.upperTriangular F (Fin 2)
  let S := centralizerSubalgebra F x
  have hS_set : (S : Set L) = nilpotentizerAt F L x := by
    ext w
    rw [SetLike.mem_coe, mem_centralizerSubalgebra_iff, mem_nilpotentizerAt_iff,
      isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff]
  have hx_not : ¬ ((x : Matrix (Fin 2) (Fin 2) F) 0 0 = (x : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
      (x : Matrix (Fin 2) (Fin 2) F) 0 1 = 0) := by
    rwa [← mem_center_upperTriangularFinTwo_iff]
  let c : L := ⟨x.1 - x.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F),
    (TauCeti.upperTriangular F (Fin 2)).sub_mem x.2
      ((TauCeti.upperTriangular F (Fin 2)).smul_mem (x.1 1 1) (utId F).2)⟩
  have hc0 : c ≠ 0 := by
    intro hc
    apply hx_not
    have h00 := congrArg (fun M : L ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) hc
    have h01 := congrArg (fun M : L ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hc
    simp only [c, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      ↓reduceIte, mul_one, ZeroMemClass.coe_zero, Matrix.zero_apply, zero_ne_one, mul_zero,
      sub_zero] at h00 h01
    exact ⟨sub_eq_zero.mp h00, h01⟩
  have hS_span : S.toSubmodule = Submodule.span F ({utId F, x} : Set L) := by
    refine le_antisymm ?_ ?_
    · intro w hw
      change w ∈ S at hw
      rw [mem_centralizerSubalgebra_iff, upperTriangularFinTwo_bracket_eq] at hw
      have hbr0 : ((x.1 0 0 - x.1 1 1) * w.1 0 1 - (w.1 0 0 - w.1 1 1) * x.1 0 1) = 0 := by
        have h01 := congrArg (fun M : L ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hw
        simpa [utSuper_val] using h01
      have hcomb :
          ∀ t : F, t • c = w - w.1 1 1 • utId F → w ∈ Submodule.span F ({utId F, x} : Set L) := by
        intro t ht
        have hw_eq : w = (w.1 1 1 - t * x.1 1 1) • utId F + t • x := by
          apply Subtype.ext
          have ht' := congrArg Subtype.val ht
          have hc_eq : (c : Matrix (Fin 2) (Fin 2) F) =
              x.1 - x.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F) := rfl
          have hw_sub : (w - w.1 1 1 • utId F : L).1 =
              w.1 - w.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F) := rfl
          rw [SetLike.val_smul, hc_eq] at ht'
          calc (w : Matrix (Fin 2) (Fin 2) F)
              = (w.1 - w.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F)) + w.1 1 1 • 1 := by abel
            _ = t • (x.1 - x.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F)) + w.1 1 1 • 1 := by
                rw [← hw_sub, ← ht']
            _ = (w.1 1 1 - t * x.1 1 1) • (utId F : Matrix (Fin 2) (Fin 2) F) + t • x.1 := by
                simp only [utId_val, smul_sub, smul_smul, sub_smul]
                abel
        rw [hw_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (utId F) {x})))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem (utId F) (Set.mem_singleton x))))
      by_cases hd : x.1 0 0 - x.1 1 1 = 0
      · have hx01 : x.1 0 1 ≠ 0 := fun h01 ↦ hx_not ⟨sub_eq_zero.mp hd, h01⟩
        have hwd : w.1 0 0 - w.1 1 1 = 0 := by
          rw [hd, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hbr0
          exact hbr0.resolve_right hx01
        refine hcomb (w.1 0 1 * (x.1 0 1)⁻¹) (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
        have hw10 := mem_upperTriangular_finTwo_apply_one_zero w
        have hx10 := mem_upperTriangular_finTwo_apply_one_zero x
        fin_cases i <;> fin_cases j <;>
          simp [c, hwd, sub_eq_zero.mp hd, hx10, hw10, mul_assoc, inv_mul_cancel₀ hx01]
      · refine hcomb ((w.1 0 0 - w.1 1 1) * (x.1 0 0 - x.1 1 1)⁻¹)
          (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
        have hw10 := mem_upperTriangular_finTwo_apply_one_zero w
        have hx10 := mem_upperTriangular_finTwo_apply_one_zero x
        fin_cases i <;> fin_cases j
        · simp [c, mul_assoc, inv_mul_cancel₀ hd]
        · have heq : (x.1 0 0 - x.1 1 1) * w.1 0 1 = (w.1 0 0 - w.1 1 1) * x.1 0 1 :=
            sub_eq_zero.mp hbr0
          calc (((w.1 0 0 - w.1 1 1) * (x.1 0 0 - x.1 1 1)⁻¹) • c : L).1 0 1
              = ((w.1 0 0 - w.1 1 1) * (x.1 0 0 - x.1 1 1)⁻¹) * x.1 0 1 := by simp [c]
            _ = (x.1 0 0 - x.1 1 1)⁻¹ * ((w.1 0 0 - w.1 1 1) * x.1 0 1) := by ring
            _ = (x.1 0 0 - x.1 1 1)⁻¹ * ((x.1 0 0 - x.1 1 1) * w.1 0 1) := by rw [← heq]
            _ = w.1 0 1 := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
            _ = (w - w.1 1 1 • utId F).1 0 1 := by simp
        · simp [c, hx10, hw10]
        · simp [c]
    · rw [Submodule.span_le]
      rintro y (rfl | hy)
      · change utId F ∈ S
        rw [mem_centralizerSubalgebra_iff, upperTriangularFinTwo_bracket_eq]
        simp
      · rw [hy]
        change x ∈ S
        rw [mem_centralizerSubalgebra_iff, lie_self]
  have hS_ab : IsLieAbelian S := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine Subtype.ext ?_
    have ha' : a ∈ Submodule.span F ({utId F, x} : Set L) := hS_span ▸ (ha : a ∈ S.toSubmodule)
    have hb' : b ∈ Submodule.span F ({utId F, x} : Set L) := hS_span ▸ (hb : b ∈ S.toSubmodule)
    rw [Submodule.mem_span_pair] at ha' hb'
    obtain ⟨r₁, s₁, rfl⟩ := ha'
    obtain ⟨r₂, s₂, rfl⟩ := hb'
    have hid_x : ⁅utId F, x⁆ = 0 := by rw [upperTriangularFinTwo_bracket_eq]; simp
    have hx_id : ⁅x, utId F⁆ = 0 := by rw [← lie_skew, hid_x, neg_zero]
    change ⁅r₁ • utId F + s₁ • x, r₂ • utId F + s₂ • x⁆ = 0
    simp [hid_x, hx_id]
  have hli : LinearIndependent F ![utId F, x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h10 : g 0 * 1 + g 1 * x.1 1 1 = 0 := by
      have h := congrArg (fun M : L ↦ (M : Matrix (Fin 2) (Fin 2) F) 1 1) hg
      simpa [Fin.sum_univ_two] using h
    have hc_mem : g 1 • c = 0 := by
      apply Subtype.ext
      have h0 := congrArg Subtype.val hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZeroMemClass.coe_zero] at h0
      have hg0 : g 0 = -(g 1 * x.1 1 1) := eq_neg_of_add_eq_zero_left (by simpa using h10)
      calc (g 1 • c : L).1
          = g 1 • (x.1 - x.1 1 1 • (1 : Matrix (Fin 2) (Fin 2) F)) := rfl
        _ = (-(g 1 * x.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) F) + g 1 • x.1 := by
            simp only [smul_sub, smul_smul, neg_smul]; abel
        _ = g 0 • (1 : Matrix (Fin 2) (Fin 2) F) + g 1 • x.1 := by rw [← hg0]
        _ = 0 := by simpa using h0
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hc_mem).resolve_right hc0
    have hg0 : g 0 = 0 := by simpa [hg1] using h10
    intro i
    fin_cases i <;> assumption
  have hS_dim : Module.finrank F S = 2 := by
    change Module.finrank F S.toSubmodule = 2
    rw [hS_span]
    have hset : ({utId F, x} : Set L) = Set.range ![utId F, x] := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨S, hS_set, hS_ab, hS_dim⟩

end UpperTriangularFinTwo

/-! ### 3. Connected components and regularity of `Γ_N(t(2, F_q))` (Theorem 4.5, Corollary 4.6) -/

section ComponentsAndRegularity

private noncomputable def upperTriangularFinTwoSlope {F : Type*} [Field F]
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) : Option F := by
  classical
  exact
    let m : Matrix (Fin 2) (Fin 2) F := v.1.1
    if m 0 0 = m 1 1 then none else some (m 0 1 / (m 0 0 - m 1 1))

private lemma upperTriangularFinTwo_notMem_nilpotentizer_iff {F : Type*} [Field F]
    (x : TauCeti.upperTriangular F (Fin 2)) :
    x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2)) ↔
      x.1 0 0 ≠ x.1 1 1 ∨ x.1 0 1 ≠ 0 := by
  rw [nilpotentizer_upperTriangularFinTwo_eq_center, SetLike.mem_coe,
    mem_center_upperTriangularFinTwo_iff]
  tauto

private lemma nilpotentGraph_upperTriangularFinTwo_adj_iff {F : Type*} [Field F]
    (u v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).Adj u v ↔
      u ≠ v ∧ upperTriangularFinTwoSlope u = upperTriangularFinTwoSlope v := by
  rw [nilpotentGraph_adj, isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff]
  refine and_congr Iff.rfl ?_
  have hbr0 : ⁅u.1, v.1⁆ = 0 ↔
      (u.1.1 0 0 - u.1.1 1 1) * v.1.1 0 1 - (v.1.1 0 0 - v.1.1 1 1) * u.1.1 0 1 = 0 := by
    rw [upperTriangularFinTwo_bracket_eq]
    constructor
    · intro h
      have h01 := congrArg (fun M : TauCeti.upperTriangular F (Fin 2) ↦
        (M : Matrix (Fin 2) (Fin 2) F) 0 1) h
      simpa [utSuper_val] using h01
    · intro h
      change _ • utSuper F = 0
      rw [h, zero_smul]
  rw [hbr0]
  have hu := (upperTriangularFinTwo_notMem_nilpotentizer_iff u.1).mp u.2
  have hv := (upperTriangularFinTwo_notMem_nilpotentizer_iff v.1).mp v.2
  dsimp only [upperTriangularFinTwoSlope]
  by_cases hu_d : u.1.1 0 0 = u.1.1 1 1 <;> by_cases hv_d : v.1.1 0 0 = v.1.1 1 1
  · rw [ite_eq_left hu_d, ite_eq_left hv_d]
    simp [hu_d, hv_d]
  · have hu01 : u.1.1 0 1 ≠ 0 := hu.resolve_left (fun h ↦ h hu_d)
    have hvd : v.1.1 0 0 - v.1.1 1 1 ≠ 0 := sub_ne_zero.mpr hv_d
    rw [ite_eq_left hu_d, ite_eq_right hv_d]
    simp [hu_d, neg_eq_zero, mul_ne_zero hvd hu01]
  · have hv01 : v.1.1 0 1 ≠ 0 := hv.resolve_left (fun h ↦ h hv_d)
    have hud : u.1.1 0 0 - u.1.1 1 1 ≠ 0 := sub_ne_zero.mpr hu_d
    rw [ite_eq_right hu_d, ite_eq_left hv_d]
    simp [hv_d, mul_ne_zero hud hv01]
  · have hud : u.1.1 0 0 - u.1.1 1 1 ≠ 0 := sub_ne_zero.mpr hu_d
    have hvd : v.1.1 0 0 - v.1.1 1 1 ≠ 0 := sub_ne_zero.mpr hv_d
    rw [ite_eq_right hu_d, ite_eq_right hv_d, Option.some.injEq,
      div_eq_div_iff hud hvd, sub_eq_zero]
    rw [mul_comm (v.1.1 0 1) (u.1.1 0 0 - u.1.1 1 1), mul_comm (u.1.1 0 1) (v.1.1 0 0 - v.1.1 1 1)]
    exact eq_comm

private lemma reachable_upperTriangularFinTwo_iff {F : Type*} [Field F]
    (u v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).Reachable u v ↔
      upperTriangularFinTwoSlope u = upperTriangularFinTwoSlope v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      exact ((nilpotentGraph_upperTriangularFinTwo_adj_iff a b).mp hab).2.trans ih
  · intro hslope
    by_cases huv : u = v
    · rw [huv]
    · exact ((nilpotentGraph_upperTriangularFinTwo_adj_iff u v).mpr ⟨huv, hslope⟩).reachable

private noncomputable def fiberVertexOfOption {F : Type*} [Field F] (r : Option F) :
    {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))} :=
  match r with
  | none => ⟨utSuper F, (upperTriangularFinTwo_notMem_nilpotentizer_iff (utSuper F)).mpr
      (Or.inr (by simp))⟩
  | some t =>
    let M : TauCeti.upperTriangular F (Fin 2) :=
      ⟨Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => t
        | 1, 0 => 0
        | 1, 1 => 0,
        TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all⟩
    ⟨M, (upperTriangularFinTwo_notMem_nilpotentizer_iff M).mpr (Or.inl (by simp [M]))⟩

private lemma upperTriangularFinTwoSlope_fiberVertexOfOption {F : Type*} [Field F]
    (r : Option F) :
    upperTriangularFinTwoSlope (fiberVertexOfOption (F := F) r) = r := by
  cases r with
  | none =>
    dsimp only [fiberVertexOfOption, upperTriangularFinTwoSlope]
    rw [ite_eq_left (by simp)]
  | some t =>
    dsimp only [fiberVertexOfOption, upperTriangularFinTwoSlope]
    rw [ite_eq_right (by simp)]
    simp

/-- Over any field `F`, the connected components of
`nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))` are in bijection with `Option F`
(projective slopes $\mathbb{P}^1(F)$). -/
noncomputable def connectedComponentEquivOptionUpperTriangularFinTwo (F : Type*) [Field F] :
    (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).ConnectedComponent ≃ Option F where
  toFun C := C.lift upperTriangularFinTwoSlope fun u v p _ ↦
    (reachable_upperTriangularFinTwo_iff u v).mp p.reachable
  invFun r := (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk
    (fiberVertexOfOption r)
  left_inv C := C.ind fun u ↦ by
    change (nilpotentGraph F _).connectedComponentMk
      (fiberVertexOfOption (upperTriangularFinTwoSlope u)) =
      (nilpotentGraph F _).connectedComponentMk u
    rw [SimpleGraph.ConnectedComponent.eq, reachable_upperTriangularFinTwo_iff,
      upperTriangularFinTwoSlope_fiberVertexOfOption]
  right_inv r := upperTriangularFinTwoSlope_fiberVertexOfOption r

private lemma connectedComponentEquivOptionUpperTriangularFinTwo_mk {F : Type*} [Field F]
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
      ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) =
      upperTriangularFinTwoSlope v := rfl

/-- Characterization of the `none` fiber of
`connectedComponentEquivOptionUpperTriangularFinTwo`: a vertex maps to `none` if and
only if its diagonal entries are equal. -/
theorem connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_none_iff {F : Type*} [Field F]
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
        ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) = none ↔
      (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  classical
  rw [connectedComponentEquivOptionUpperTriangularFinTwo_mk]
  dsimp only [upperTriangularFinTwoSlope]
  by_cases hd : (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1
  · rw [ite_eq_left hd]
    exact iff_of_true rfl hd
  · rw [ite_eq_right hd]
    exact iff_of_false (fun h ↦ by cases h) hd

/-- Characterization of the `some t` fiber of
`connectedComponentEquivOptionUpperTriangularFinTwo`: a vertex maps to `some t` if and
only if its diagonal entries differ and its slope `v 0 1 / (v 0 0 - v 1 1)` equals `t`. -/
theorem connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_some_iff {F : Type*} [Field F]
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) (t : F) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
        ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) =
        some t ↔
      (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
        (v.1 : Matrix (Fin 2) (Fin 2) F) 0 1 /
          ((v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 - (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1) = t := by
  classical
  rw [connectedComponentEquivOptionUpperTriangularFinTwo_mk]
  dsimp only [upperTriangularFinTwoSlope]
  by_cases hd : (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1
  · rw [ite_eq_left hd]
    exact iff_of_false (fun h ↦ by cases h) (fun h ↦ h.1 hd)
  · rw [ite_eq_right hd, Option.some.injEq]
    exact ⟨fun h ↦ ⟨hd, h⟩, fun h ↦ h.2⟩

@[simp]
theorem connectedComponentEquivOptionUpperTriangularFinTwo_mk_of_eq {F : Type*} [Field F]
    {v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}}
    (hd : (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
      ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) = none :=
  (connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_none_iff v).mpr hd

@[simp]
theorem connectedComponentEquivOptionUpperTriangularFinTwo_mk_of_ne {F : Type*} [Field F]
    {v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}}
    (hd : (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
        ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) =
      some ((v.1 : Matrix (Fin 2) (Fin 2) F) 0 1 /
        ((v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 - (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1)) :=
  (connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_some_iff v _).mpr ⟨hd, rfl⟩

/-- Two vertices of `nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))` map to the same slope
in `Option F` if and only if they commute. -/
theorem connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_mk_iff {F : Type*} [Field F]
    (u v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    connectedComponentEquivOptionUpperTriangularFinTwo F
        ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk u) =
      connectedComponentEquivOptionUpperTriangularFinTwo F
        ((nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v) ↔
      ⁅u.1, v.1⁆ = 0 := by
  rw [connectedComponentEquivOptionUpperTriangularFinTwo_mk,
    connectedComponentEquivOptionUpperTriangularFinTwo_mk,
    ← reachable_upperTriangularFinTwo_iff, ← SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    by_cases huv : u = v
    · subst huv; exact lie_self _
    · have hadj : (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).Adj u v :=
        (nilpotentGraph_upperTriangularFinTwo_adj_iff u v).mpr
          ⟨huv, (reachable_upperTriangularFinTwo_iff u v).mp
            (SimpleGraph.ConnectedComponent.eq.mp h)⟩
      exact (isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff u.1 v.1).mp
        (((nilpotentGraph_adj _ _).mp hadj).2)
  · intro hbr
    rw [SimpleGraph.ConnectedComponent.eq, reachable_upperTriangularFinTwo_iff]
    by_cases huv : u = v
    · rw [huv]
    · exact ((nilpotentGraph_upperTriangularFinTwo_adj_iff u v).mp
        ((nilpotentGraph_adj _ _).mpr
          ⟨huv, (isNilpotent_lieSpan_pair_upperTriangularFinTwo_iff u.1 v.1).mpr hbr⟩)).2

/-- Characterization of `(connectedComponentEquivOptionUpperTriangularFinTwo F).symm none`. -/
theorem connectedComponentEquivOptionUpperTriangularFinTwo_symm_none_eq_mk_iff {F : Type*}
    [Field F]
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    (connectedComponentEquivOptionUpperTriangularFinTwo F).symm none =
        (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v ↔
      (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  rw [Equiv.symm_apply_eq, eq_comm,
    connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_none_iff]

/-- Characterization of `(connectedComponentEquivOptionUpperTriangularFinTwo F).symm (some t)`. -/
theorem connectedComponentEquivOptionUpperTriangularFinTwo_symm_some_eq_mk_iff {F : Type*}
    [Field F] (t : F)
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    (connectedComponentEquivOptionUpperTriangularFinTwo F).symm (some t) =
        (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).connectedComponentMk v ↔
      (v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
        (v.1 : Matrix (Fin 2) (Fin 2) F) 0 1 /
          ((v.1 : Matrix (Fin 2) (Fin 2) F) 0 0 - (v.1 : Matrix (Fin 2) (Fin 2) F) 1 1) = t := by
  rw [Equiv.symm_apply_eq, eq_comm,
    connectedComponentEquivOptionUpperTriangularFinTwo_mk_eq_some_iff]

private lemma mem_supp_connectedComponent_upperTriangularFinTwo_iff {F : Type*} [Field F]
    (C : (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).ConnectedComponent)
    (v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))}) :
    v ∈ C.supp ↔ upperTriangularFinTwoSlope v =
      connectedComponentEquivOptionUpperTriangularFinTwo F C := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  constructor
  · intro h
    rw [← h, connectedComponentEquivOptionUpperTriangularFinTwo_mk]
  · intro h
    apply (connectedComponentEquivOptionUpperTriangularFinTwo F).injective
    rwa [connectedComponentEquivOptionUpperTriangularFinTwo_mk]

private lemma card_connectedComponent_supp_upperTriangularFinTwo {F : Type*} [Field F] [Fintype F]
    (C : (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).ConnectedComponent) :
    Nat.card C = Fintype.card F * (Fintype.card F - 1) := by
  classical
  set r := connectedComponentEquivOptionUpperTriangularFinTwo F C
  have hr_eq : ∀ v : {x : TauCeti.upperTriangular F (Fin 2) //
      x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))},
      v ∈ C ↔ upperTriangularFinTwoSlope v = r := fun v ↦
    mem_supp_connectedComponent_upperTriangularFinTwo_iff C v
  cases hr : r with
  | none =>
    let e : C ≃ F × {b : F // b ≠ 0} :=
      { toFun := fun v ↦
          let m := v.1.1.1
          have hslope : upperTriangularFinTwoSlope v.1 = none := (hr_eq v.1).mp v.2 |>.trans hr
          have hd : m 0 0 = m 1 1 := by
            by_contra hne
            dsimp only [upperTriangularFinTwoSlope] at hslope
            rw [ite_eq_right hne] at hslope
            cases hslope
          have hb : m 0 1 ≠ 0 :=
            ((upperTriangularFinTwo_notMem_nilpotentizer_iff v.1.1).mp v.1.2).resolve_left
              (fun hne ↦ hne hd)
          (m 0 0, ⟨m 0 1, hb⟩)
        invFun := fun p ↦
          let M : TauCeti.upperTriangular F (Fin 2) :=
            ⟨Matrix.of fun i j ↦
              match i, j with
              | 0, 0 => p.1
              | 0, 1 => p.2.1
              | 1, 0 => 0
              | 1, 1 => p.1,
              TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> simp_all⟩
          let v : {x : TauCeti.upperTriangular F (Fin 2) //
              x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))} :=
            ⟨M, (upperTriangularFinTwo_notMem_nilpotentizer_iff M).mpr (Or.inr p.2.2)⟩
          ⟨v, (hr_eq v).mpr (by
            rw [hr]
            dsimp only [upperTriangularFinTwoSlope, v, M]
            rw [ite_eq_left (by simp)])⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          ext i j
          have hslope : upperTriangularFinTwoSlope v.1 = none := (hr_eq v.1).mp v.2 |>.trans hr
          have hd : v.1.1.1 0 0 = v.1.1.1 1 1 := by
            by_contra hne
            dsimp only [upperTriangularFinTwoSlope] at hslope
            rw [ite_eq_right hne] at hslope
            cases hslope
          have h10 := mem_upperTriangular_finTwo_apply_one_zero v.1.1
          fin_cases i <;> fin_cases j <;> simp [hd, h10]
        right_inv := fun p ↦ Prod.ext rfl (Subtype.ext rfl) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype_compl]
    simp
  | some t =>
    let e : C ≃ {p : F × F // p.1 ≠ p.2} :=
      { toFun := fun v ↦
          have hslope : upperTriangularFinTwoSlope v.1 = some t :=
            (hr_eq v.1).mp v.2 |>.trans hr
          have hd : v.1.1.1 0 0 ≠ v.1.1.1 1 1 := by
            intro h
            dsimp only [upperTriangularFinTwoSlope] at hslope
            rw [ite_eq_left h] at hslope
            cases hslope
          ⟨(v.1.1.1 0 0, v.1.1.1 1 1), hd⟩
        invFun := fun p ↦
          let M : TauCeti.upperTriangular F (Fin 2) :=
            ⟨Matrix.of fun i j ↦
              match i, j with
              | 0, 0 => p.1.1
              | 0, 1 => t * (p.1.1 - p.1.2)
              | 1, 0 => 0
              | 1, 1 => p.1.2,
              TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> simp_all⟩
          let v : {x : TauCeti.upperTriangular F (Fin 2) //
              x ∉ nilpotentizer F (TauCeti.upperTriangular F (Fin 2))} :=
            ⟨M, (upperTriangularFinTwo_notMem_nilpotentizer_iff M).mpr (Or.inl p.2)⟩
          ⟨v, (hr_eq v).mpr (by
            rw [hr]
            have hne : p.1.1 ≠ p.1.2 := p.2
            have hsub : p.1.1 - p.1.2 ≠ 0 := sub_ne_zero.mpr hne
            dsimp only [upperTriangularFinTwoSlope, v, M]
            rw [ite_eq_right (by simpa using hne)]
            simp [mul_div_cancel_right₀ _ hsub])⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          ext i j
          have hslope : upperTriangularFinTwoSlope v.1 = some t :=
            (hr_eq v.1).mp v.2 |>.trans hr
          have hd : v.1.1.1 0 0 ≠ v.1.1.1 1 1 := by
            intro h
            dsimp only [upperTriangularFinTwoSlope] at hslope
            rw [ite_eq_left h] at hslope
            cases hslope
          have hdiv : v.1.1.1 0 1 / (v.1.1.1 0 0 - v.1.1.1 1 1) = t := by
            dsimp only [upperTriangularFinTwoSlope] at hslope
            rw [ite_eq_right hd, Option.some.injEq] at hslope
            exact hslope
          have h01 : t * (v.1.1.1 0 0 - v.1.1.1 1 1) = v.1.1.1 0 1 := by
            rw [← hdiv, div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
          have h10 := mem_upperTriangular_finTwo_apply_one_zero v.1.1
          fin_cases i <;> fin_cases j <;> simp [h01, h10]
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod]
    have heq_diag : {p : F × F // p.1 = p.2} ≃ F :=
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq_diag, ← Nat.mul_sub_one]

/-- Over a finite field `F`, the nilpotent graph of `TauCeti.upperTriangular F (Fin 2)` has
`Nat.card F + 1` connected components. -/
theorem card_connectedComponent_upperTriangularFinTwo (F : Type*) [Field F] [Finite F] :
    Nat.card (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).ConnectedComponent =
      Nat.card F + 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_congr (connectedComponentEquivOptionUpperTriangularFinTwo F),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- Over a finite field `F`, every connected component of
`nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))` is isomorphic to the complete graph on
`Nat.card F * (Nat.card F - 1)` vertices. -/
theorem connectedComponent_iso_top_upperTriangularFinTwo (F : Type*) [Field F] [Finite F]
    (C : (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).ConnectedComponent) :
    Nonempty
      (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (Nat.card F * (Nat.card F - 1))))) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hcard_f : Fintype.card C = Nat.card F * (Nat.card F - 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := F)]
    exact card_connectedComponent_supp_upperTriangularFinTwo C
  let e : C ≃ Fin (Nat.card F * (Nat.card F - 1)) := Fintype.equivFinOfCardEq hcard_f
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [SimpleGraph.top_adj, e.injective.ne_iff, iff_comm]
  change (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).Adj u.1 v.1 ↔ u ≠ v
  rw [nilpotentGraph_upperTriangularFinTwo_adj_iff]
  have hu :
      upperTriangularFinTwoSlope u.1 = connectedComponentEquivOptionUpperTriangularFinTwo F C :=
    (mem_supp_connectedComponent_upperTriangularFinTwo_iff C u.1).mp u.2
  have hv :
      upperTriangularFinTwoSlope v.1 = connectedComponentEquivOptionUpperTriangularFinTwo F C :=
    (mem_supp_connectedComponent_upperTriangularFinTwo_iff C v.1).mp v.2
  refine ⟨fun h heq ↦ h.1 (congrArg Subtype.val heq),
    fun h ↦ ⟨fun heq ↦ h (Subtype.ext heq), hu.trans hv.symm⟩⟩

/-- Over a finite field `F`, the nilpotent graph of `TauCeti.upperTriangular F (Fin 2)` is
`(Nat.card F ^ 2 - Nat.card F - 1)`-regular. -/
theorem isRegularOfDegree_nilpotentGraph_upperTriangularFinTwo (F : Type*) [Field F] [Finite F]
    [(nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).LocallyFinite] :
    (nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))).IsRegularOfDegree
      (Nat.card F ^ 2 - Nat.card F - 1) := by
  classical
  intro v
  let G := nilpotentGraph F (TauCeti.upperTriangular F (Fin 2))
  let C := G.connectedComponentMk v
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Finite C := Subtype.finite
  have _ : Fintype (C.toSimpleGraph.neighborSet ⟨v,
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩) := Fintype.ofFinite _
  obtain ⟨φ⟩ := connectedComponent_iso_top_upperTriangularFinTwo F C
  let vC : C := ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hdegC : C.toSimpleGraph.degree vC = Nat.card F * (Nat.card F - 1) - 1 := by
    have hdeg_eq := φ.degree_eq vC
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hdeg_eq
    exact hdeg_eq.symm
  have hnb : G.neighborFinset v =
      (C.toSimpleGraph.neighborFinset vC).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
    constructor
    · intro hadj
      have hwC : w ∈ C := (C.mem_supp_congr_adj hadj).mp vC.2
      exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
    · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hadj
      exact hadj
  have hdeg : G.degree v = C.toSimpleGraph.degree vC := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdeg, hdegC, sq, Nat.mul_sub_one]

end ComponentsAndRegularity

/-! ### 4. Examples 4.1, 4.2, Remark 4.3, and Example 6.6 -/

section ConcreteExamples

private lemma upperTriangularFinTwo_isUnit_iff {F : Type*} [Field F]
    (A : TauCeti.upperTriangular F (Fin 2)) :
    IsUnit (A : Matrix (Fin 2) (Fin 2) F) ↔
      (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two,
    mem_upperTriangular_finTwo_apply_one_zero A, mul_zero, sub_zero, mul_ne_zero_iff]

private lemma card_isUnit_upperTriangularFinTwo (F : Type*) [Field F] [Finite F] :
    Nat.card {A : TauCeti.upperTriangular F (Fin 2) //
      IsUnit (A : Matrix (Fin 2) (Fin 2) F)} =
      (Nat.card F - 1) * (Nat.card F - 1) * Nat.card F := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let e : {A : TauCeti.upperTriangular F (Fin 2) //
      IsUnit (A : Matrix (Fin 2) (Fin 2) F)} ≃
      ({a : F // a ≠ 0} × {d : F // d ≠ 0}) × F :=
    { toFun := fun A ↦
        have h := (upperTriangularFinTwo_isUnit_iff A.1).mp A.2
        ((⟨A.1.1 0 0, h.1⟩, ⟨A.1.1 1 1, h.2⟩), A.1.1 0 1)
      invFun := fun p ↦
        let M : TauCeti.upperTriangular F (Fin 2) :=
          ⟨Matrix.of fun i j ↦
            match i, j with
            | 0, 0 => p.1.1.1
            | 0, 1 => p.2
            | 1, 0 => 0
            | 1, 1 => p.1.2.1,
            TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;> simp_all⟩
        ⟨M, (upperTriangularFinTwo_isUnit_iff M).mpr ⟨p.1.1.2, p.1.2.2⟩⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        have h10 := mem_upperTriangular_finTwo_apply_one_zero A.1
        fin_cases i <;> fin_cases j <;> simp [h10]
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
  simp

/-- The nilpotent graph of `t(2, ZMod 2)` has `3` connected components each isomorphic to `K_2`,
and `t(2, ZMod 2)` contains exactly `2` invertible matrices. -/
theorem upperTriangularFinTwo_nilpotentGraph_zmod2 :
    let F := ZMod 2
    let L := TauCeti.upperTriangular F (Fin 2)
    Nat.card (nilpotentGraph F L).ConnectedComponent = 3 ∧
      (∀ C : (nilpotentGraph F L).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))) ∧
      Nat.card {A : L // IsUnit (A : Matrix (Fin 2) (Fin 2) F)} = 2 := by
  have hc : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  refine ⟨?_, ?_, ?_⟩
  · simpa [hc] using card_connectedComponent_upperTriangularFinTwo (ZMod 2)
  · intro C
    have h := connectedComponent_iso_top_upperTriangularFinTwo (ZMod 2) C
    rw [hc] at h
    exact h
  · simpa [hc] using card_isUnit_upperTriangularFinTwo (ZMod 2)

/-- The nilpotent graph of `t(2, ZMod 3)` has `4` connected components each isomorphic to `K_6`,
and `t(2, ZMod 3)` contains `12` invertible matrices, of which exactly the two nonzero scalar
matrices `I₂` and `2 • I₂` lie in `nil(t(2, ZMod 3))` (outside the graph components). -/
theorem upperTriangularFinTwo_nilpotentGraph_zmod3 :
    let F := ZMod 3
    let L := TauCeti.upperTriangular F (Fin 2)
    Nat.card (nilpotentGraph F L).ConnectedComponent = 4 ∧
      (∀ C : (nilpotentGraph F L).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 6)))) ∧
      Nat.card {A : L // IsUnit (A : Matrix (Fin 2) (Fin 2) F)} = 12 ∧
      (∀ A : L, IsUnit (A : Matrix (Fin 2) (Fin 2) F) →
        (A ∈ nilpotentizer F L ↔
          (A : Matrix (Fin 2) (Fin 2) F) = 1 ∨
            (A : Matrix (Fin 2) (Fin 2) F) = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F))) := by
  have hc : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hc] using card_connectedComponent_upperTriangularFinTwo (ZMod 3)
  · intro C
    have h := connectedComponent_iso_top_upperTriangularFinTwo (ZMod 3) C
    rw [hc] at h
    exact h
  · simpa [hc] using card_isUnit_upperTriangularFinTwo (ZMod 3)
  · intro A hA
    rw [nilpotentizer_upperTriangularFinTwo_eq_center, SetLike.mem_coe,
      mem_center_upperTriangularFinTwo_iff]
    have hunit := (upperTriangularFinTwo_isUnit_iff A).mp hA
    have h10 := mem_upperTriangular_finTwo_apply_one_zero A
    constructor
    · rintro ⟨hd, h01⟩
      have ha0 : (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 ≠ 0 := hunit.1
      have hcases : (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = 1 ∨
          (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = 2 := by
        generalize (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = a at ha0 ⊢
        fin_cases a
        · exact False.elim (ha0 rfl)
        · left; rfl
        · right; rfl
      rcases hcases with ha1 | ha2
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, ← hd, h01, h10]
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha2, ← hd, h01, h10]
    · rintro (h1 | h2)
      · simp [h1]
      · simp [h2]

/-- The nilpotent graph of `t(2, GaloisField 2 2)` has `5` connected components each isomorphic
to `K_{12}`, and the nilpotent graph of `t(2, ZMod 5)` has `6` connected components each
isomorphic to `K_{20}`. -/
theorem upperTriangularFinTwo_nilpotentGraph_gf4_zmod5 :
    (Nat.card
        (nilpotentGraph (GaloisField 2 2)
          (TauCeti.upperTriangular (GaloisField 2 2) (Fin 2))).ConnectedComponent = 5 ∧
      ∀ C : (nilpotentGraph (GaloisField 2 2)
          (TauCeti.upperTriangular (GaloisField 2 2) (Fin 2))).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 12)))) ∧
    (Nat.card
        (nilpotentGraph (ZMod 5) (TauCeti.upperTriangular (ZMod 5) (Fin 2))).ConnectedComponent =
        6 ∧
      ∀ C : (nilpotentGraph (ZMod 5)
          (TauCeti.upperTriangular (ZMod 5) (Fin 2))).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 20)))) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have _ : Finite (GaloisField 2 2) := Module.finite_of_finite (ZMod 2)
  have h4 : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by omega)
  have h5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [h4] using card_connectedComponent_upperTriangularFinTwo (GaloisField 2 2)
  · intro C
    have h := connectedComponent_iso_top_upperTriangularFinTwo (GaloisField 2 2) C
    rw [h4] at h
    exact h
  · simpa [h5] using card_connectedComponent_upperTriangularFinTwo (ZMod 5)
  · intro C
    have h := connectedComponent_iso_top_upperTriangularFinTwo (ZMod 5) C
    rw [h5] at h
    exact h

/-- The non-nilpotent graph of `t(2, ZMod 2)` is connected. -/
theorem connected_nonNilpotentGraph_upperTriangularFinTwo_zmod2 :
    (nonNilpotentGraph (ZMod 2) (TauCeti.upperTriangular (ZMod 2) (Fin 2))).Connected := by
  have hnonnil : ¬ LieRing.IsNilpotent (TauCeti.upperTriangular (ZMod 2) (Fin 2)) :=
    (upperTriangular_isSolvable_not_isNilpotent (R := ZMod 2) (n := 2) le_rfl).2
  have hdisc :
      ¬ (nilpotentGraph (ZMod 2) (TauCeti.upperTriangular (ZMod 2) (Fin 2))).Connected := by
    intro hconn
    have hcard1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    have hcard3 : Nat.card (nilpotentGraph (ZMod 2)
        (TauCeti.upperTriangular (ZMod 2) (Fin 2))).ConnectedComponent = 3 :=
      (upperTriangularFinTwo_nilpotentGraph_zmod2).1
    rw [hcard3] at hcard1
    omega
  exact nonNilpotentGraph_connected_of_not_connected hnonnil hdisc

end ConcreteExamples

end Papers.arxiv_2506_19758
