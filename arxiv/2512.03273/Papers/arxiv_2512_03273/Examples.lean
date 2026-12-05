module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.VClosed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal-Projection Remarks and Sharpness Examples (`arXiv:2512.03273`, Sections 1–2)

This module formalizes the geometric remarks and sharpness counterexamples from Sections 1–2 of
Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`), under
standard Lean axioms:

- **Orthogonal-projection lifting (`main.tex:188`)**: if `S` is a subspace admitting an orthogonal
  projection `π : E →L[ℝ] S` (`S.orthogonalProjectionOnto`, ambient `S.starProjection`) and
  `T'` is a `π(V)`-closed set in `S`, then `T' + Sᗮ` is `V`-closed in `E`, and whenever `T'` is
  nonempty and `Sᗮ` contains a nonzero vector, `T' + Sᗮ` contains an affine line.
- **Failure of non-parallelism under orthogonal projection (`main.tex:188`)**: an explicit
  non-parallel pair `V = {!₂[1, 0, 0], !₂[2, 0, 1]}` in `ℝ³` whose orthogonal projection onto the
  `xy`-plane `S = span {!₂[1, 0, 0], !₂[0, 1, 0]}` is distinct yet linearly dependent, so `π(V)`
  fails `IsNonParallel`.
- **Line in the Figure 1 (left) strip (`main.tex:188`)**: the unbounded lattice-strip set from
  `not_exists_vadd_subsetSums_strip_fin_two` has a convex hull containing `t ↦ t • ![1, 1]`.
- **Figure 1 (right) sharpness example (`main.tex:139-140`, `line.pdf` right)**: a 10-point
  non-extreme `V`-closed set `T` in `ℝ²` with `V = {![1, 0], ![0, 1]}` such that `![2, 1] ∈ T`
  is not contained in any translate `t +ᵥ Convex.subsetSums V id ⊆ closure (convexHull ℝ T)`.

## Main declarations

- `Papers.arxiv_2512_03273.mem_add_orthogonal_iff_starProjection_mem`,
  `Papers.arxiv_2512_03273.isVClosed_add_orthogonal`,
  `Papers.arxiv_2512_03273.isVClosed_subtype_image_add_orthogonal`,
  `Papers.arxiv_2512_03273.contains_line_add_orthogonal`.
- `Papers.arxiv_2512_03273.not_isNonParallel_orthogonalProjection_witness`.
- `Papers.arxiv_2512_03273.strip_fin_two_contains_line`,
  `Papers.arxiv_2512_03273.figure1_right_counterexample`,
  `Papers.arxiv_2512_03273.not_mem_extremePoints_figure1_right`.

## Source correspondence

Formalizes Section 1 (`main.tex:139-140`, Figure 1 right in `line.pdf`) and the Section 2 remark
(`main.tex:188`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise RealInnerProductSpace

/-! ### Orthogonal-projection lifting and non-parallel failure (`main.tex:188`) -/

section OrthogonalProjectionRemark

/-- Membership in `T' + (Sᗮ : Set E)` for `T' ⊆ S` is equivalent to `S.starProjection x ∈ T'`.
-/
theorem mem_add_orthogonal_iff_starProjection_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {T' : Set E} (hT'S : T' ⊆ (S : Set E)) {x : E} :
    x ∈ T' + (Sᗮ : Set E) ↔ S.starProjection x ∈ T' := by
  constructor
  · rintro ⟨y, hyT', z, hzS, rfl⟩
    rwa [S.eq_starProjection_of_mem_orthogonal' (hT'S hyT') hzS rfl]
  · intro hx
    refine ⟨S.starProjection x, hx, x - S.starProjection x,
      S.sub_starProjection_mem_orthogonal x, add_sub_cancel _ _⟩

/-- Membership in `(S.subtype '' T') + (Sᗮ : Set E)` for `T' : Set S` is equivalent to
`S.orthogonalProjectionOnto x ∈ T'`. -/
theorem mem_subtype_image_add_orthogonal_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {T' : Set S} {x : E} :
    x ∈ (S.subtype '' T') + (Sᗮ : Set E) ↔ S.orthogonalProjectionOnto x ∈ T' := by
  have hsub : (S.subtype '' T') ⊆ (S : Set E) := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  rw [mem_add_orthogonal_iff_starProjection_mem S hsub]
  exact ⟨fun ⟨y, hyT', hy⟩ ↦ by
    rwa [show S.orthogonalProjectionOnto x = y from Subtype.ext hy.symm],
    fun hx ↦ ⟨S.orthogonalProjectionOnto x, hx, rfl⟩⟩

/-- Lifting `V`-closedness from a subspace `S` along its orthogonal complement (`main.tex:188`):
if `T' ⊆ S` is `(S.starProjection '' V)`-closed, then `T' + Sᗮ` is `V`-closed in `E`. -/
theorem isVClosed_add_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] {V T' : Set E}
    (hT'S : T' ⊆ (S : Set E)) (hT' : IsVClosed (S.starProjection '' V) T') :
    IsVClosed V (T' + (Sᗮ : Set E)) := by
  have hpre : T' + (Sᗮ : Set E) = S.starProjection.toLinearMap ⁻¹' T' := by
    ext x
    exact mem_add_orthogonal_iff_starProjection_mem S hT'S
  rw [hpre]
  exact hT'.preimage_linearMap S.starProjection.toLinearMap

/-- Subtype-valued orthogonal-projection lifting (`main.tex:188`): if `T' : Set S` is
`(S.orthogonalProjectionOnto '' V)`-closed, then `(S.subtype '' T') + Sᗮ` is `V`-closed in `E`.
-/
theorem isVClosed_subtype_image_add_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {V : Set E} {T' : Set S} (hT' : IsVClosed (S.orthogonalProjectionOnto '' V) T') :
    IsVClosed V ((S.subtype '' T') + (Sᗮ : Set E)) := by
  have hpre : (S.subtype '' T') + (Sᗮ : Set E) =
      S.orthogonalProjectionOnto.toLinearMap ⁻¹' T' := by
    ext x
    exact mem_subtype_image_add_orthogonal_iff S
  rw [hpre]
  exact hT'.preimage_linearMap S.orthogonalProjectionOnto.toLinearMap

/-- Whenever `T'` is nonempty and `v ∈ Sᗮ`, the affine line `t ↦ y + t • v` (`y ∈ T'`) lies in
`T' + (Sᗮ : Set E)` (hence its convex hull contains a line when `v ≠ 0`; `main.tex:188`). -/
theorem contains_line_add_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) {T' : Set E} {y : E} (hy : y ∈ T') {v : E} (hv : v ∈ Sᗮ) (t : ℝ) :
    y + t • v ∈ T' + (Sᗮ : Set E) :=
  ⟨y, hy, t • v, Sᗮ.smul_mem t hv, rfl⟩

private lemma inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm,
    add_assoc]

/-- Failure of `IsNonParallel` under orthogonal projection (`main.tex:188`): for
`V = {!₂[1, 0, 0], !₂[2, 0, 1]}` and `S = span {!₂[1, 0, 0], !₂[0, 1, 0]}` in `ℝ³`, `V` satisfies
`IsNonParallel`, whereas its orthogonal projection onto `S` (both in `S` via
`S.orthogonalProjectionOnto` and in `ℝ³` via `S.starProjection`) consists of the distinct
collinear vectors `!₂[1, 0, 0]` and `!₂[2, 0, 0]`, so `IsNonParallel` fails. -/
theorem not_isNonParallel_orthogonalProjection_witness :
    let V : Finset (EuclideanSpace ℝ (Fin 3)) := {!₂[1, 0, 0], !₂[2, 0, 1]}
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ ({!₂[1, 0, 0], !₂[0, 1, 0]} : Set (EuclideanSpace ℝ (Fin 3)))
    IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ IsNonParallel (S.orthogonalProjectionOnto '' (V : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ¬ IsNonParallel (S.starProjection '' (V : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro V S
  let e₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 1]
  let w : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]
  have hliV : LinearIndependent ℝ ![e₁, v₂] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    have h2 : d = 0 := by simpa [e₁, v₂] using congrArg (· (2 : Fin 3)) hcd
    have h0 : c + d * 2 = 0 := by simpa [e₁, v₂] using congrArg (· (0 : Fin 3)) hcd
    exact ⟨by linarith, h2⟩
  have hV_nonpar : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [isNonParallel_iff]
    refine ⟨V.finite_toSet, fun u hu v hv huv ↦ ?_⟩
    simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hliV
    · exact LinearIndependent.pair_symm_iff.mp hliV
    · exact absurd rfl huv
  have he₁S : e₁ ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have he₂S : e₂ ∈ S := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw_eq : w = (2 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [w, e₁]
  have hwS : w ∈ S := hw_eq ▸ S.smul_mem 2 he₁S
  have hv₂_sub_w_orth : v₂ - w ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪v₂ - w, e₁⟫ = 0 := by
      rw [inner_fin3]; simp [e₁, v₂, w]
    have h2 : ⟪v₂ - w, e₂⟫ = 0 := by
      rw [inner_fin3]; simp [e₂, v₂, w]
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  have hstar_e₁ : S.starProjection e₁ = e₁ := S.starProjection_eq_self_iff.mpr he₁S
  have hstar_v₂ : S.starProjection v₂ = w :=
    S.eq_starProjection_of_mem_orthogonal hwS hv₂_sub_w_orth
  have honto_e₁ : S.orthogonalProjectionOnto e₁ = ⟨e₁, he₁S⟩ := Subtype.ext hstar_e₁
  have honto_v₂ : S.orthogonalProjectionOnto v₂ = ⟨w, hwS⟩ := Subtype.ext hstar_v₂
  have he₁_ne_w : e₁ ≠ w := fun h ↦ by
    have h0 := congrArg (· (0 : Fin 3)) h
    simp [e₁, w] at h0
  have he₁_mem : e₁ ∈ (V : Set (EuclideanSpace ℝ (Fin 3))) := by simp [V, e₁]
  have hv₂_mem : v₂ ∈ (V : Set (EuclideanSpace ℝ (Fin 3))) := by simp [V, v₂]
  refine ⟨hV_nonpar, ?_, ?_⟩
  · intro hnp
    have hli := (isNonParallel_iff.mp hnp).2
      ⟨e₁, he₁S⟩ ⟨e₁, he₁_mem, honto_e₁⟩
      ⟨w, hwS⟩ ⟨v₂, hv₂_mem, honto_v₂⟩
      (fun h ↦ he₁_ne_w (congrArg Subtype.val h))
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : (2 : ℝ) • (⟨e₁, he₁S⟩ : S) + (-1 : ℝ) • ⟨w, hwS⟩ = 0 := by
      ext i
      fin_cases i <;> simp [e₁, w]
    have h0 := hli ![(2 : ℝ), -1] (by simpa [Fin.sum_univ_two] using hsum) 0
    norm_num at h0
  · intro hnp
    have hli := (isNonParallel_iff.mp hnp).2
      e₁ ⟨e₁, he₁_mem, hstar_e₁⟩
      w ⟨v₂, hv₂_mem, hstar_v₂⟩
      he₁_ne_w
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : (2 : ℝ) • e₁ + (-1 : ℝ) • w = 0 := by
      ext i
      fin_cases i <;> simp [e₁, w]
    have h0 := hli ![(2 : ℝ), -1] (by simpa [Fin.sum_univ_two] using hsum) 0
    norm_num at h0

end OrthogonalProjectionRemark

/-! ### Figure 1 sharpness examples (`main.tex:139-140`, `main.tex:188`, `line.pdf`) -/

section Figure1Examples

/-- Line containment in the Figure 1 (left) strip (`main.tex:188`): every point `t • ![1, 1]`
lies in `convexHull ℝ T` (hence in `closure (convexHull ℝ T)`) for the lattice strip
`T = {(k₁, k₂) ∈ ℤ² | 0 ≤ k₂ - k₁ ≤ 1}`. -/
theorem strip_fin_two_contains_line (t : ℝ) :
    let T : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | (∃ k₁ k₂ : ℤ, x 0 = k₁ ∧ x 1 = k₂) ∧ 0 ≤ x 1 - x 0 ∧ x 1 - x 0 ≤ 1}
    (0 : Fin 2 → ℝ) + t • ![1, 1] ∈ convexHull ℝ T := by
  intro T
  let k : ℤ := ⌊t⌋
  let p : Fin 2 → ℝ := ![(k : ℝ), (k : ℝ)]
  let q : Fin 2 → ℝ := ![((k + 1 : ℤ) : ℝ), ((k + 1 : ℤ) : ℝ)]
  have hp : p ∈ T := ⟨⟨k, k, by simp [p]⟩, by simp [p], by simp [p]⟩
  have hq : q ∈ T := ⟨⟨k + 1, k + 1, by simp [q]⟩, by simp [q], by simp [q]⟩
  let a : ℝ := ((k + 1 : ℤ) : ℝ) - t
  let b : ℝ := t - (k : ℝ)
  have ha : 0 ≤ a := by
    have hk : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    dsimp [a]; push_cast; linarith
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_le t)
  have hab : a + b = 1 := by dsimp [a, b]; push_cast; ring
  have hcomb : a • p + b • q = (0 : Fin 2 → ℝ) + t • ![1, 1] := by
    ext i
    fin_cases i <;> dsimp [a, b, p, q] <;> push_cast <;> ring
  rw [← hcomb]
  exact (convex_convexHull ℝ T) (subset_convexHull ℝ T hp) (subset_convexHull ℝ T hq) ha hb hab

private def castFin2Int : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) where
  toFun z i := (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma castFin2Int_pair (a b : ℤ) :
    castFin2Int ![a, b] = ![(a : ℝ), (b : ℝ)] := by
  ext i; fin_cases i <;> rfl

private def figure1RightGeneratorsInt : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![0, 1]}

private def figure1RightSetInt : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2], ![3, 2], ![4, 2], ![3, 3], ![4, 3]}

private lemma figure1RightSetInt_isVClosed :
    IsVClosed (figure1RightGeneratorsInt : Set (Fin 2 → ℤ))
      (figure1RightSetInt : Set (Fin 2 → ℤ)) := by
  have hdec : ∀ t ∈ figure1RightSetInt, ∀ v ∈ figure1RightGeneratorsInt,
      t + v ∈ figure1RightSetInt ∨ t - v ∈ figure1RightSetInt := by
    decide
  exact isVClosed_iff.mpr hdec

private lemma figure1RightSetInt_linear_bounds :
    ∀ z ∈ figure1RightSetInt, -3 ≤ 2 * z 0 - 3 * z 1 ∧ 2 * z 0 - 3 * z 1 ≤ 2 := by
  decide

private lemma set_generators_eq_image :
    ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) =
      castFin2Int '' (figure1RightGeneratorsInt : Set (Fin 2 → ℤ)) := by
  ext x
  simp only [figure1RightGeneratorsInt, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨![1, 0], Or.inl rfl, by simpa using castFin2Int_pair 1 0⟩
    · exact ⟨![0, 1], Or.inr rfl, by simpa using castFin2Int_pair 0 1⟩
  · rintro ⟨z, rfl | rfl, rfl⟩
    · exact Or.inl (by simpa using castFin2Int_pair 1 0)
    · exact Or.inr (by simpa using castFin2Int_pair 0 1)

private lemma set_figure1Right_eq_image :
    ({![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2],
        ![3, 2], ![4, 2], ![3, 3], ![4, 3]} : Set (Fin 2 → ℝ)) =
      castFin2Int '' (figure1RightSetInt : Set (Fin 2 → ℤ)) := by
  ext x
  simp only [figure1RightSetInt, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨![0, 0], by simp, by simpa using castFin2Int_pair 0 0⟩
    · exact ⟨![1, 0], by simp, by simpa using castFin2Int_pair 1 0⟩
    · exact ⟨![0, 1], by simp, by simpa using castFin2Int_pair 0 1⟩
    · exact ⟨![1, 1], by simp, by simpa using castFin2Int_pair 1 1⟩
    · exact ⟨![2, 1], by simp, by simpa using castFin2Int_pair 2 1⟩
    · exact ⟨![2, 2], by simp, by simpa using castFin2Int_pair 2 2⟩
    · exact ⟨![3, 2], by simp, by simpa using castFin2Int_pair 3 2⟩
    · exact ⟨![4, 2], by simp, by simpa using castFin2Int_pair 4 2⟩
    · exact ⟨![3, 3], by simp, by simpa using castFin2Int_pair 3 3⟩
    · exact ⟨![4, 3], by simp, by simpa using castFin2Int_pair 4 3⟩
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [castFin2Int_pair]

/-- Figure 1 (right) sharpness example (`main.tex:139-140`, `line.pdf` right): for
`V = {![1, 0], ![0, 1]}` and the 10-point `V`-closed set
`T = {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2], ![3, 2], ![4, 2], ![3, 3], ![4, 3]}`,
`V` is non-parallel, `T` is closed and `V`-closed, `![2, 1] ∈ T`, yet no translate of
`Convex.subsetSums V id` contains `![2, 1]` and lies inside `closure (convexHull ℝ T)`. -/
theorem figure1_right_counterexample :
    let V : Finset (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let T : Finset (Fin 2 → ℝ) :=
      {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2], ![3, 2], ![4, 2], ![3, 3], ![4, 3]}
    IsNonParallel (V : Set (Fin 2 → ℝ)) ∧ IsClosed (T : Set (Fin 2 → ℝ)) ∧
      IsVClosed (V : Set (Fin 2 → ℝ)) (T : Set (Fin 2 → ℝ)) ∧
      (![2, 1] : Fin 2 → ℝ) ∈ (T : Set (Fin 2 → ℝ)) ∧
      ¬ ∃ t : Fin 2 → ℝ, (![2, 1] : Fin 2 → ℝ) ∈ t +ᵥ Convex.subsetSums V id ∧
        t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ (T : Set (Fin 2 → ℝ))) := by
  classical
  intro V T
  have hV_coe : (V : Set (Fin 2 → ℝ)) = ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
    simp [V]
  have hT_coe : (T : Set (Fin 2 → ℝ)) =
      ({![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2],
        ![3, 2], ![4, 2], ![3, 3], ![4, 3]} : Set (Fin 2 → ℝ)) := by
    simp [T]
  refine ⟨?_, T.finite_toSet.isClosed, ?_, by simp [T], ?_⟩
  · rw [isNonParallel_iff]
    refine ⟨V.finite_toSet, fun u hu v hv huv ↦ ?_⟩
    have hli : LinearIndependent ℝ ![(![1, 0] : Fin 2 → ℝ), ![0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      exact ⟨by simpa using congrArg (· (0 : Fin 2)) hst,
             by simpa using congrArg (· (1 : Fin 2)) hst⟩
    simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hli
    · exact LinearIndependent.pair_symm_iff.mp hli
    · exact absurd rfl huv
  · rw [isVClosed_iff, hT_coe, set_figure1Right_eq_image, hV_coe, set_generators_eq_image]
    rintro _ ⟨tz, htz, rfl⟩ _ ⟨vz, hvz, rfl⟩
    rcases isVClosed_iff.mp figure1RightSetInt_isVClosed tz htz vz hvz with hplus | hminus
    · exact Or.inl ⟨tz + vz, hplus, map_add castFin2Int tz vz⟩
    · exact Or.inr ⟨tz - vz, hminus, map_sub castFin2Int tz vz⟩
  · rintro ⟨t, hmem, hsub⟩
    let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ 2 * x 0 - 3 * x 1
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }
    have hT_Icc : ∀ x ∈ (T : Set (Fin 2 → ℝ)), φ x ∈ Set.Icc (-3) 2 := by
      rw [hT_coe, set_figure1Right_eq_image]
      rintro _ ⟨z, hz, rfl⟩
      have hbd := figure1RightSetInt_linear_bounds z (Finset.mem_coe.mp hz)
      have hz0 : (-3 : ℝ) ≤ 2 * (z 0 : ℝ) - 3 * (z 1 : ℝ) := by exact_mod_cast hbd.1
      have hz1 : 2 * (z 0 : ℝ) - 3 * (z 1 : ℝ) ≤ 2 := by exact_mod_cast hbd.2
      exact ⟨by simpa [φ, castFin2Int] using hz0, by simpa [φ, castFin2Int] using hz1⟩
    have hC_sub : _root_.closure (convexHull ℝ (T : Set (Fin 2 → ℝ))) ⊆ φ ⁻¹' Set.Icc (-3) 2 :=
      closure_minimal (convexHull_min hT_Icc ((convex_Icc (-3) 2).linear_preimage φ))
        (isClosed_Icc.preimage φ.continuous_of_finiteDimensional)
    have h_bd : ∀ y ∈ Convex.subsetSums V id, -3 ≤ φ (t + y) ∧ φ (t + y) ≤ 2 := fun y hy ↦
      hC_sub (hsub ⟨y, hy, rfl⟩)
    obtain ⟨w, hw, htw⟩ := Set.mem_vadd_set.mp hmem
    obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hw
    have htw' : t + ∑ v ∈ W, v = ![2, 1] := by simpa [vadd_eq_add] using htw
    have he₁V : (![1, 0] : Fin 2 → ℝ) ∈ V := by simp [V]
    have he₂V : (![0, 1] : Fin 2 → ℝ) ∈ V := by simp [V]
    have hne12 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
      have h0 := congrFun h 0
      norm_num at h0
    by_cases h1 : (![1, 0] : Fin 2 → ℝ) ∈ W
    · by_cases h2 : (![0, 1] : Fin 2 → ℝ) ∈ W
      · have hW : W = {![1, 0], ![0, 1]} := by
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hv ↦ by simpa [V] using hWV hv,
            fun hv ↦ by rcases hv with rfl | rfl <;> assumption⟩
        have ht_eq : t = ![1, 0] := by
          rw [hW, Finset.sum_pair hne12] at htw'
          ext i
          have hi := congrFun htw' i
          fin_cases i <;> simp at hi ⊢ <;> linarith
        have hbad := (h_bd ![1, 0] (Convex.apply_mem_subsetSums he₁V)).2
        rw [ht_eq] at hbad
        norm_num [φ] at hbad
      · have hW : W = {![1, 0]} := by
          ext v
          simp only [Finset.mem_singleton]
          constructor
          · intro hv
            rcases (by simpa [V] using hWV hv : v = ![1, 0] ∨ v = ![0, 1]) with rfl | rfl
            · rfl
            · exact absurd hv h2
          · rintro rfl; exact h1
        have ht_eq : t = ![1, 1] := by
          rw [hW, Finset.sum_singleton] at htw'
          ext i
          have hi := congrFun htw' i
          fin_cases i <;> simp at hi ⊢ <;> linarith
        have hbad := (h_bd ![0, 1] (Convex.apply_mem_subsetSums he₂V)).1
        rw [ht_eq] at hbad
        norm_num [φ] at hbad
    · have hw_add : (∑ v ∈ insert ![1, 0] W, id v) ∈ Convex.subsetSums V id :=
        Convex.mem_subsetSums_iff.mpr
          ⟨insert ![1, 0] W, Finset.insert_subset_iff.mpr ⟨he₁V, hWV⟩, rfl⟩
      have hsum_add : t + ∑ v ∈ insert ![1, 0] W, id v = ![3, 1] := by
        rw [Finset.sum_insert h1, id_eq, ← add_assoc, add_comm t ![1, 0], add_assoc,
          show ∑ x ∈ W, id x = ∑ v ∈ W, v from rfl, htw']
        ext i; fin_cases i <;> simp; norm_num
      have hbad := (h_bd _ hw_add).2
      rw [hsum_add] at hbad
      norm_num [φ] at hbad

/-- In `figure1_right_counterexample`, `![2, 1]` is not an extreme point of
`closure (convexHull ℝ T)` since it is the midpoint of `![0, 0]` and `![4, 2]`. -/
theorem not_mem_extremePoints_figure1_right :
    let T : Finset (Fin 2 → ℝ) :=
      {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![2, 2], ![3, 2], ![4, 2], ![3, 3], ![4, 3]}
    (![2, 1] : Fin 2 → ℝ) ∉
      (_root_.closure (convexHull ℝ (T : Set (Fin 2 → ℝ)))).extremePoints ℝ := by
  intro T hExt
  have h00 : (![0, 0] : Fin 2 → ℝ) ∈ _root_.closure (convexHull ℝ (T : Set (Fin 2 → ℝ))) :=
    subset_closure (subset_convexHull ℝ _ (by simp [T]))
  have h42 : (![4, 2] : Fin 2 → ℝ) ∈ _root_.closure (convexHull ℝ (T : Set (Fin 2 → ℝ))) :=
    subset_closure (subset_convexHull ℝ _ (by simp [T]))
  have hmid : (![2, 1] : Fin 2 → ℝ) ∈ openSegment ℝ (![0, 0] : Fin 2 → ℝ) ![4, 2] := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp; norm_num
  have h00_eq := (mem_extremePoints_iff_left.mp hExt).2 ![0, 0] h00 ![4, 2] h42 hmid
  have h0 := congrFun h00_eq 0
  norm_num at h0

end Figure1Examples

end Papers.arxiv_2512_03273
