module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2510_16488.Ellipsoid

/-!
# Centred Parallelepipeds in Euclidean Space

Centred $n$-dimensional parallelepipeds in `EuclideanSpace ℝ (Fin n)`, their underlying sets,
convex-hull and Mathlib `parallelepiped` characterizations, vertices, inscribed and
vertex-membership predicates, centring rigidity on ellipsoids, and equivalence of underlying sets
under edge permutations and sign flips.

## Main declarations

* `CentredParallelepiped`, `CentredParallelepiped.toBasis`, `CentredParallelepiped.toBasis_apply`,
  `CentredParallelepiped.toSet`, `CentredParallelepiped.toSet_def`,
  `CentredParallelepiped.mem_toSet_iff`, `CentredParallelepiped.toSet_eq_vadd_parallelepiped`,
  `CentredParallelepiped.isCompact_toSet`, `CentredParallelepiped.convex_toSet`,
  `CentredParallelepiped.vertex`, `CentredParallelepiped.vertex_def`,
  `CentredParallelepiped.vertex_mem_toSet`,
  `CentredParallelepiped.toSet_eq_convexHull_range_vertex`.
* `CentredParallelepiped.IsInscribed`, `CentredParallelepiped.isInscribed_def`,
  `CentredParallelepiped.isInscribed_iff`, `CentredParallelepiped.HasVertex`,
  `CentredParallelepiped.hasVertex_def`, `CentredParallelepiped.hasVertex_iff`,
  `CentredParallelepiped.eq_zero_of_vadd_inscribed`.
* `CentredParallelepiped.mapLinearEquiv`, `CentredParallelepiped.flipSigns`,
  `CentredParallelepiped.reindex`, `CentredParallelepiped.toSet_eq_iff`.

## Source correspondence

* `main.tex` (`arXiv:2510.16488v4`):
  - Section 2 (`\label{lem:parametrisation}`, `lines 168–226`): `CentredParallelepiped`,
    `CentredParallelepiped.toSet`, `CentredParallelepiped.vertex`,
    `CentredParallelepiped.IsInscribed`, `CentredParallelepiped.eq_zero_of_vadd_inscribed`.
  - Section 3 (`\label{eq:vertex-condition}`, `lines 302–307`) and Section 5 (`lines 562–564`):
    `CentredParallelepiped.HasVertex`, `CentredParallelepiped.flipSigns`,
    `CentredParallelepiped.reindex`, `CentredParallelepiped.toSet_eq_iff`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2510_16488

/-- A centred $n$-dimensional parallelepiped in `EuclideanSpace ℝ (Fin n)`, specified by a linearly
independent family of $n$ edge vectors `edgeVec`. -/
@[ext]
structure CentredParallelepiped (n : ℕ) where
  /-- The $n$ edge vectors generating the centred parallelepiped. -/
  edgeVec : Fin n → EuclideanSpace ℝ (Fin n)
  /-- Linear independence of the edge vectors. -/
  linearIndependent : LinearIndependent ℝ edgeVec

namespace CentredParallelepiped

/-- The basis of `EuclideanSpace ℝ (Fin n)` formed by the edge vectors of `P`. -/
noncomputable def toBasis {n : ℕ} (P : CentredParallelepiped n) :
    Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  basisOfLinearIndependentOfCardEqFinrank' P.edgeVec P.linearIndependent (by simp)

@[simp]
theorem toBasis_apply {n : ℕ} (P : CentredParallelepiped n) (i : Fin n) :
    P.toBasis i = P.edgeVec i := by
  simp [toBasis]

/-- The compact convex subset of `EuclideanSpace ℝ (Fin n)` spanned by `P`:
$\{\sum_i t_i v_i : |t_i| \le 1/2\}$. -/
@[expose] def toSet {n : ℕ} (P : CentredParallelepiped n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ t : Fin n → ℝ, (∀ i, |t i| ≤ 1 / 2) ∧ x = ∑ i, t i • P.edgeVec i}

theorem toSet_def {n : ℕ} (P : CentredParallelepiped n) :
    P.toSet = {x | ∃ t : Fin n → ℝ, (∀ i, |t i| ≤ 1 / 2) ∧ x = ∑ i, t i • P.edgeVec i} := rfl

theorem mem_toSet_iff {n : ℕ} {P : CentredParallelepiped n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.toSet ↔ ∃ t : Fin n → ℝ, (∀ i, |t i| ≤ 1 / 2) ∧ x = ∑ i, t i • P.edgeVec i :=
  Iff.rfl

/-- `P.toSet` is the translate of `parallelepiped P.edgeVec` by `-(1 / 2) • ∑ i, P.edgeVec i`. -/
theorem toSet_eq_vadd_parallelepiped {n : ℕ} (P : CentredParallelepiped n) :
    P.toSet = (-(1 / 2 : ℝ) • ∑ i, P.edgeVec i) +ᵥ parallelepiped P.edgeVec := by
  ext x
  rw [mem_toSet_iff, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [mem_parallelepiped_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    vadd_eq_add, neg_smul, neg_neg]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i ↦ t i + 1 / 2, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · linarith [(abs_le.mp (ht i)).1]
    · linarith [(abs_le.mp (ht i)).2]
    · simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      abel
  · rintro ⟨s, ⟨hs0, hs1⟩, hs⟩
    refine ⟨fun i ↦ s i - 1 / 2, fun i ↦ abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith [hs0 i]
    · linarith [hs1 i]
    · have hx : x = ∑ i, s i • P.edgeVec i - (1 / 2 : ℝ) • ∑ i, P.edgeVec i := by
        rw [← hs]
        abel
      rw [hx]
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- Every centred parallelepiped is compact. -/
theorem isCompact_toSet {n : ℕ} (P : CentredParallelepiped n) : IsCompact P.toSet := by
  rw [toSet_eq_vadd_parallelepiped]
  have hc : IsCompact (parallelepiped P.edgeVec) := by
    simpa [toBasis] using P.toBasis.parallelepiped.isCompact'
  exact hc.vadd (-(1 / 2 : ℝ) • ∑ i, P.edgeVec i)

/-- Every centred parallelepiped is convex. -/
theorem convex_toSet {n : ℕ} (P : CentredParallelepiped n) : Convex ℝ P.toSet := by
  rw [toSet_eq_vadd_parallelepiped]
  exact (convex_parallelepiped P.edgeVec).vadd _

/-- The vertex of `P` indexed by a sign vector `ε : Fin n → Bool`, namely
$\frac{1}{2} \sum_{i} \varepsilon_i v_i$ with $\varepsilon_i \in \{\pm 1\}$. -/
@[expose] noncomputable def vertex {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • ∑ i, (if ε i then (1 : ℝ) else -1) • P.edgeVec i

theorem vertex_def {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    P.vertex ε = (1 / 2 : ℝ) • ∑ i, (if ε i then (1 : ℝ) else -1) • P.edgeVec i := rfl

/-- Every vertex of `P` belongs to `P.toSet`. -/
theorem vertex_mem_toSet {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    P.vertex ε ∈ P.toSet := by
  refine ⟨fun i ↦ if ε i then 1 / 2 else -(1 / 2), fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [vertex_def, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> norm_num

/-- `P.toSet` is the convex hull of the set of its $2^n$ vertices. -/
theorem toSet_eq_convexHull_range_vertex {n : ℕ} (P : CentredParallelepiped n) :
    P.toSet = convexHull ℝ (Set.range P.vertex) := by
  let c : EuclideanSpace ℝ (Fin n) := -(1 / 2 : ℝ) • ∑ i, P.edgeVec i
  have hvadd :
      P.toSet = c +ᵥ convexHull ℝ (∑ i, {(0 : EuclideanSpace ℝ (Fin n)), P.edgeVec i}) := by
    rw [toSet_eq_vadd_parallelepiped, parallelepiped_eq_convexHull]
  have hrange :
      c +ᵥ (∑ i, {(0 : EuclideanSpace ℝ (Fin n)), P.edgeVec i}) = Set.range P.vertex := by
    ext y
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_finsetSum]
    simp only [Finset.mem_univ, forall_true_left, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range, vadd_eq_add]
    constructor
    · rintro ⟨f, hf, hsum⟩
      refine ⟨fun i ↦ decide (f i = P.edgeVec i), ?_⟩
      have hsub : y = c + ∑ i, f i := by
        rw [hsum, add_neg_cancel_left]
      have hterm : ∀ i, f i = if decide (f i = P.edgeVec i) then P.edgeVec i else 0 := by
        intro i
        rcases hf (i := i) with h0 | h1
        · have hne : P.edgeVec i ≠ 0 := P.linearIndependent.ne_zero i
          simp [h0, hne.symm]
        · simp [h1]
      rw [hsub, vertex_def]
      refine (calc
        c + ∑ i, f i = -(1 / 2 : ℝ) • ∑ i, P.edgeVec i +
            ∑ i, (if decide (f i = P.edgeVec i) then P.edgeVec i else 0) := by
          simp only [c]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (1 / 2 : ℝ) • ∑ i, (if decide (f i = P.edgeVec i) then (1 : ℝ) else -1) •
            P.edgeVec i := by
          simp only [neg_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hb : decide (f i = P.edgeVec i) <;> simp [hb]; module).symm
    · rintro ⟨ε, rfl⟩
      refine ⟨fun i ↦ if ε i then P.edgeVec i else 0, fun {i} ↦ ?_, ?_⟩
      · by_cases h : ε i <;> simp [h]
      · dsimp only [c]
        rw [neg_smul, neg_neg, vertex_def, Finset.smul_sum, Finset.smul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : ε i <;> simp [h]; module
  rw [hvadd, ← hrange]
  have himg := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) c).toAffineMap.image_convexHull
    (∑ i, {(0 : EuclideanSpace ℝ (Fin n)), P.edgeVec i})
  change (fun x ↦ c +ᵥ x) '' _ = convexHull ℝ ((fun x ↦ c +ᵥ x) '' _) at himg
  simp_rw [Set.image_vadd] at himg
  exact himg

/-- Predicate expressing that all $2^n$ vertices of `P` lie in `E`. -/
@[expose] def IsInscribed {n : ℕ} (P : CentredParallelepiped n)
    (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ε : Fin n → Bool, P.vertex ε ∈ E

theorem isInscribed_def {n : ℕ} (P : CentredParallelepiped n)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    P.IsInscribed E = ∀ ε : Fin n → Bool, P.vertex ε ∈ E := rfl

theorem isInscribed_iff {n : ℕ} {P : CentredParallelepiped n}
    {E : Set (EuclideanSpace ℝ (Fin n))} :
    P.IsInscribed E ↔ ∀ ε : Fin n → Bool, P.vertex ε ∈ E := Iff.rfl

/-- Predicate expressing that `x₀` is one of the $2^n$ vertices of `P`. -/
@[expose] def HasVertex {n : ℕ} (P : CentredParallelepiped n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε : Fin n → Bool, P.vertex ε = x₀

theorem hasVertex_def {n : ℕ} (P : CentredParallelepiped n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.HasVertex x₀ = ∃ ε : Fin n → Bool, P.vertex ε = x₀ := rfl

theorem hasVertex_iff {n : ℕ} {P : CentredParallelepiped n} {x₀ : EuclideanSpace ℝ (Fin n)} :
    P.HasVertex x₀ ↔ ∃ ε : Fin n → Bool, P.vertex ε = x₀ := Iff.rfl

private theorem vertex_not {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    P.vertex (fun i ↦ !(ε i)) = -P.vertex ε := by
  rw [vertex_def, vertex_def, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases ε i <;> simp

/-- If a translate `c + P` of a centred parallelepiped has all vertices on an ellipsoid
`ellipsoid A` (`A.PosDef`), then necessarily `c = 0`. -/
theorem eq_zero_of_vadd_inscribed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (P : CentredParallelepiped n) (c : EuclideanSpace ℝ (Fin n))
    (hc : ∀ ε : Fin n → Bool, c + P.vertex ε ∈ ellipsoid A) : c = 0 := by
  let hB := posDef_cfcSqrt hA
  let T := ((CFC.sqrt A)⁻¹.toEuclideanCLE hB.inv.det_pos.ne').toLinearEquiv
  have hT : ∀ v, T v = (CFC.sqrt A)⁻¹.toEuclideanLin v := fun v ↦ Matrix.toEuclideanCLE_apply _ _ v
  have hnorm : ∀ ε : Fin n → Bool, ‖T (c + P.vertex ε)‖ ^ 2 = 1 := by
    intro ε
    have hmem := (mem_ellipsoid_iff_inv_sqrt_mem_sphere hA (c + P.vertex ε)).mp (hc ε)
    rw [mem_sphere_zero_iff_norm] at hmem
    rw [hT, hmem, one_pow]
  have horth_v : ∀ ε : Fin n → Bool, ⟪T c, T (P.vertex ε)⟫_ℝ = 0 := by
    intro ε
    have hplus : ‖T c + T (P.vertex ε)‖ ^ 2 = 1 := by simpa [map_add] using hnorm ε
    have hminus : ‖T c - T (P.vertex ε)‖ ^ 2 = 1 := by
      have hneg := hnorm (fun i ↦ !(ε i))
      rwa [vertex_not, map_add, map_neg, ← sub_eq_add_neg] at hneg
    rw [norm_add_sq_real] at hplus
    rw [norm_sub_sq_real] at hminus
    linarith
  have horth_e : ∀ j : Fin n, ⟪T c, T (P.edgeVec j)⟫_ℝ = 0 := by
    intro j
    let ε₁ : Fin n → Bool := fun _ ↦ true
    let ε₂ : Fin n → Bool := fun i ↦ if i = j then false else true
    have hdiff : P.vertex ε₁ - P.vertex ε₂ = P.edgeVec j := by
      simp only [vertex_def, ε₁, ε₂, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_smul, Bool.false_eq_true, neg_smul]; module
      · intro b _ hb
        simp [hb]
      · simp
    calc
      ⟪T c, T (P.edgeVec j)⟫_ℝ = ⟪T c, T (P.vertex ε₁) - T (P.vertex ε₂)⟫_ℝ := by
        rw [← map_sub, hdiff]
      _ = ⟪T c, T (P.vertex ε₁)⟫_ℝ - ⟪T c, T (P.vertex ε₂)⟫_ℝ := inner_sub_right _ _ _
      _ = 0 := by rw [horth_v ε₁, horth_v ε₂, sub_self]
  have hself : ⟪T c, T c⟫_ℝ = 0 := by
    have hrepr : c = ∑ j, P.toBasis.repr c j • P.edgeVec j := by
      simpa using (P.toBasis.sum_repr c).symm
    nth_rw 2 [hrepr]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [horth_e j, mul_zero]
  exact T.injective (by simpa [map_zero] using inner_self_eq_zero.mp hself)

/-- Transport a centred parallelepiped along a linear equivalence. -/
@[expose] def mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) : CentredParallelepiped n where
  edgeVec i := T (P.edgeVec i)
  linearIndependent := P.linearIndependent.map' T.toLinearMap T.ker

@[simp]
theorem mapLinearEquiv_edgeVec {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) (i : Fin n) :
    (P.mapLinearEquiv T).edgeVec i = T (P.edgeVec i) := rfl

@[simp]
theorem mapLinearEquiv_toSet {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) :
    (P.mapLinearEquiv T).toSet = T '' P.toSet := by
  ext y
  simp only [mem_toSet_iff, mapLinearEquiv_edgeVec, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨∑ i, t i • P.edgeVec i, ⟨t, ht, rfl⟩, ?_⟩
    simp [map_sum, map_smul]
  · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [map_sum, map_smul]⟩

@[simp]
theorem mapLinearEquiv_vertex {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    (P.mapLinearEquiv T).vertex ε = T (P.vertex ε) := by
  simp only [vertex_def, mapLinearEquiv_edgeVec, map_smul, map_sum]

@[simp]
theorem isInscribed_mapLinearEquiv_iff {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (P.mapLinearEquiv T).IsInscribed E ↔ P.IsInscribed (T ⁻¹' E) := by
  simp [isInscribed_iff]

@[simp]
theorem hasVertex_mapLinearEquiv_iff {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (P.mapLinearEquiv T).HasVertex x₀ ↔ P.HasVertex (T.symm x₀) := by
  rw [hasVertex_iff, hasVertex_iff]
  exact exists_congr fun ε ↦ by
    rw [mapLinearEquiv_vertex]
    exact ⟨fun h ↦ by rw [← h, T.symm_apply_apply], fun h ↦ by rw [h, T.apply_symm_apply]⟩

@[simp]
theorem mapLinearEquiv_comp {n : ℕ}
    (T₂ T₁ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : CentredParallelepiped n) :
    (P.mapLinearEquiv T₁).mapLinearEquiv T₂ = P.mapLinearEquiv (T₁.trans T₂) := by
  ext i
  simp

@[simp]
theorem mapLinearEquiv_refl {n : ℕ} (P : CentredParallelepiped n) :
    P.mapLinearEquiv (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) = P := by
  ext i
  simp

/-- Flip the signs of edge vectors of `P` at the indices where `ε i = false`. -/
@[expose] def flipSigns {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    CentredParallelepiped n where
  edgeVec i := (if ε i then (1 : ℝ) else -1) • P.edgeVec i
  linearIndependent := by
    let u : Fin n → ℝˣ := fun i ↦ if ε i then 1 else -1
    have hu : (fun i ↦ (if ε i then (1 : ℝ) else -1) • P.edgeVec i) =
        fun i ↦ (u i : ℝ) • P.edgeVec i := by
      ext i
      cases h : ε i <;> simp [u, h]
    rw [hu]
    exact P.linearIndependent.units_smul u

@[simp]
theorem flipSigns_edgeVec {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) (i : Fin n) :
    (P.flipSigns ε).edgeVec i = (if ε i then (1 : ℝ) else -1) • P.edgeVec i := rfl

theorem flipSigns_vertex {n : ℕ} (P : CentredParallelepiped n) (ε δ : Fin n → Bool) :
    (P.flipSigns ε).vertex δ = P.vertex (fun i ↦ δ i == ε i) := by
  simp only [vertex_def, flipSigns_edgeVec, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases δ i <;> cases ε i <;> simp

@[simp]
theorem vertex_flipSigns_true {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    (P.flipSigns ε).vertex (fun _ ↦ true) = P.vertex ε := by
  simp [flipSigns_vertex]

@[simp]
theorem flipSigns_toSet {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    (P.flipSigns ε).toSet = P.toSet := by
  ext x
  simp only [mem_toSet_iff, flipSigns_edgeVec, smul_smul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i ↦ t i * (if ε i then 1 else -1), fun i ↦ ?_, rfl⟩
    dsimp only
    split_ifs <;> simpa using ht i
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i ↦ t i * (if ε i then 1 else -1), fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs <;> simpa using ht i
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : ε i <;> simp [h]

@[simp]
theorem isInscribed_flipSigns_iff {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    (P.flipSigns ε).IsInscribed E ↔ P.IsInscribed E := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun i ↦
      { toFun := fun b ↦ b == ε i
        invFun := fun b ↦ b == ε i
        left_inv := fun b ↦ by cases b <;> cases ε i <;> rfl
        right_inv := fun b ↦ by cases b <;> cases ε i <;> rfl }
  simp only [isInscribed_iff, flipSigns_vertex]
  exact ⟨fun h δ ↦ by simpa [e] using h (e.symm δ), fun h δ ↦ h (e δ)⟩

@[simp]
theorem hasVertex_flipSigns_iff {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (P.flipSigns ε).HasVertex x₀ ↔ P.HasVertex x₀ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun i ↦
      { toFun := fun b ↦ b == ε i
        invFun := fun b ↦ b == ε i
        left_inv := fun b ↦ by cases b <;> cases ε i <;> rfl
        right_inv := fun b ↦ by cases b <;> cases ε i <;> rfl }
  simp only [hasVertex_iff, flipSigns_vertex]
  exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨e δ, hδ⟩, fun ⟨δ, hδ⟩ ↦ ⟨e.symm δ, by simpa [e] using hδ⟩⟩

/-- Reindex the edge vectors of `P` by a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def reindex {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n)) :
    CentredParallelepiped n where
  edgeVec i := P.edgeVec (σ i)
  linearIndependent := P.linearIndependent.comp σ σ.injective

@[simp]
theorem reindex_edgeVec {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    (P.reindex σ).edgeVec i = P.edgeVec (σ i) := rfl

@[simp]
theorem reindex_vertex {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) :
    (P.reindex σ).vertex ε = P.vertex (ε ∘ σ.symm) := by
  simp only [vertex_def, reindex_edgeVec]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun i ↦ by simp

@[simp]
theorem reindex_toSet {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n)) :
    (P.reindex σ).toSet = P.toSet := by
  ext x
  simp only [mem_toSet_iff, reindex_edgeVec]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t ∘ σ.symm, fun i ↦ ht (σ.symm i), ?_⟩
    exact (Fintype.sum_equiv σ.symm _ _ fun i ↦ by simp).symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t ∘ σ, fun i ↦ ht (σ i), Fintype.sum_equiv σ.symm _ _ fun i ↦ by simp⟩

@[simp]
theorem isInscribed_reindex_iff {n : ℕ} (P : CentredParallelepiped n)
    (σ : Equiv.Perm (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) :
    (P.reindex σ).IsInscribed E ↔ P.IsInscribed E := by
  simp only [isInscribed_iff, reindex_vertex]
  exact ⟨fun h δ ↦ by simpa [Function.comp_def] using h (δ ∘ σ),
    fun h δ ↦ h (δ ∘ σ.symm)⟩

@[simp]
theorem hasVertex_reindex_iff {n : ℕ} (P : CentredParallelepiped n)
    (σ : Equiv.Perm (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (P.reindex σ).HasVertex x₀ ↔ P.HasVertex x₀ := by
  simp only [hasVertex_iff, reindex_vertex]
  exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ ∘ σ.symm, hδ⟩,
    fun ⟨δ, hδ⟩ ↦ ⟨δ ∘ σ, by simpa [Function.comp_def] using hδ⟩⟩

private lemma abs_sum_le_one_of_toSet_subset {n : ℕ} {P₁ P₂ : CentredParallelepiped n}
    (h : P₁.toSet ⊆ P₂.toSet) (j : Fin n) :
    ∑ i, |P₂.toBasis.repr (P₁.edgeVec i) j| ≤ 1 := by
  let ε : Fin n → Bool := fun i ↦ decide (0 ≤ P₂.toBasis.repr (P₁.edgeVec i) j)
  obtain ⟨t, ht, htx⟩ := h (P₁.vertex_mem_toSet ε)
  have hrepr : P₂.toBasis.repr (P₁.vertex ε) j = t j := by
    have hbase : ∀ x, P₂.toBasis.equivFun (P₂.edgeVec x) j = if x = j then 1 else 0 := by
      intro x
      rw [← P₂.toBasis_apply, Module.Basis.equivFun_self]
    rw [← Module.Basis.equivFun_apply, htx, map_sum, Finset.sum_apply]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, hbase]
    simp
  have hsum :
      P₂.toBasis.repr (P₁.vertex ε) j =
        (1 / 2 : ℝ) * ∑ i, |P₂.toBasis.repr (P₁.edgeVec i) j| := by
    rw [← Module.Basis.equivFun_apply, vertex_def, map_smul, map_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
    by_cases hnonneg : 0 ≤ P₂.toBasis.repr (P₁.edgeVec i) j
    · simp [ε, hnonneg, abs_of_nonneg hnonneg]
    · have hneg : P₂.toBasis.repr (P₁.edgeVec i) j < 0 := lt_of_not_ge hnonneg
      simp [ε, hnonneg, abs_of_neg hneg]
  have hle : |((1 / 2 : ℝ) * ∑ i, |P₂.toBasis.repr (P₁.edgeVec i) j|)| ≤ 1 / 2 := by
    rw [← hsum, hrepr]
    exact ht j
  have hnonneg_sum : 0 ≤ ∑ i, |P₂.toBasis.repr (P₁.edgeVec i) j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hnonneg_sum)] at hle
  linarith

private lemma abs_entry_eq_one_of_row_le_one {n : ℕ} (A B : Fin n → Fin n → ℝ)
    (hA : ∀ j, ∑ i, |A j i| ≤ 1) (hB : ∀ i, ∀ j, |B i j| ≤ 1)
    (hAB : ∀ j, ∑ i, A j i * B i j = 1) {j i : Fin n} (hne : A j i ≠ 0) :
    |B i j| = 1 := by
  have hsum_zero : ∑ k, |A j k| * (1 - |B k j|) = 0 := by
    have h1 : ∑ k, |A j k| * (1 - |B k j|) ≤ 0 := by
      calc
        ∑ k, |A j k| * (1 - |B k j|) = ∑ k, |A j k| - ∑ k, |A j k| * |B k j| := by
          simp [mul_sub, Finset.sum_sub_distrib]
        _ ≤ 1 - ∑ k, A j k * B k j := by
          refine sub_le_sub (hA j) (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [← abs_mul]
          exact le_abs_self _
        _ = 0 := by rw [hAB j, sub_self]
    exact le_antisymm h1 (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hB k j)))
  have hterm : |A j i| * (1 - |B i j|) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hB k j)))).mp hsum_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with hzero | hzero
  · exact absurd (abs_eq_zero.mp hzero) hne
  · linarith

/-- Two centred parallelepipeds have the same underlying set if and only if they differ by a
permutation and sign flips of their edge vectors. -/
theorem toSet_eq_iff {n : ℕ} {P₁ P₂ : CentredParallelepiped n} :
    P₁.toSet = P₂.toSet ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), P₁ = (P₂.reindex σ).flipSigns ε := by
  classical
  constructor
  · intro heq
    let M : Fin n → Fin n → ℝ := fun j i ↦ P₂.toBasis.repr (P₁.edgeVec i) j
    let N : Fin n → Fin n → ℝ := fun i j ↦ P₁.toBasis.repr (P₂.edgeVec j) i
    have hMrow : ∀ j, ∑ i, |M j i| ≤ 1 := abs_sum_le_one_of_toSet_subset (le_of_eq heq)
    have hNrow : ∀ i, ∑ j, |N i j| ≤ 1 := abs_sum_le_one_of_toSet_subset (le_of_eq heq.symm)
    have hMN : ∀ j, ∑ i, M j i * N i j = 1 := by
      intro j
      have h2 : P₂.edgeVec j = ∑ i, N i j • P₁.edgeVec i := by
        simpa [N] using (P₁.toBasis.sum_repr (P₂.edgeVec j)).symm
      have hrepr : P₂.toBasis.repr (P₂.edgeVec j) j = 1 := by
        rw [← P₂.toBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      conv_lhs at hrepr => rw [h2, map_sum]
      simpa [M, mul_comm] using hrepr
    have hNM : ∀ i, ∑ j, N i j * M j i = 1 := by
      intro i
      have h1 : P₁.edgeVec i = ∑ j, M j i • P₂.edgeVec j := by
        simpa [M] using (P₂.toBasis.sum_repr (P₁.edgeVec i)).symm
      have hrepr : P₁.toBasis.repr (P₁.edgeVec i) i = 1 := by
        rw [← P₁.toBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      conv_lhs at hrepr => rw [h1, map_sum]
      simpa [N, mul_comm] using hrepr
    have hN_le_one : ∀ i j, |N i j| ≤ 1 := fun i j ↦
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (N i k)) (Finset.mem_univ j)).trans (hNrow i)
    have hM_le_one : ∀ j i, |M j i| ≤ 1 := fun j i ↦
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M j k)) (Finset.mem_univ i)).trans (hMrow j)
    have hMN_abs : ∀ j i, M j i ≠ 0 → |N i j| = 1 :=
      fun _ _ h ↦ abs_entry_eq_one_of_row_le_one M N hMrow hN_le_one hMN h
    have hNM_abs : ∀ i j, N i j ≠ 0 → |M j i| = 1 :=
      fun _ _ h ↦ abs_entry_eq_one_of_row_le_one N M hNrow (fun i j ↦ hM_le_one i j) hNM h
    have hM_abs : ∀ j i, M j i ≠ 0 → |M j i| = 1 := fun j i hMne ↦
      hNM_abs i j (by intro hz; have := hMN_abs j i hMne; simp [hz] at this)
    have hexists_i : ∀ j, ∃ i, M j i ≠ 0 := by
      intro j
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i, M j i * N i j = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
      rw [hMN j] at hzero
      exact one_ne_zero hzero
    have hunique_j : ∀ i j₁ j₂, M j₁ i ≠ 0 → M j₂ i ≠ 0 → j₁ = j₂ := by
      intro i j₁ j₂ h1 h2
      by_contra hne
      have ha1 : |N i j₁| = 1 := hMN_abs j₁ i h1
      have ha2 : |N i j₂| = 1 := hMN_abs j₂ i h2
      have hsum2 : |N i j₁| + |N i j₂| ≤ ∑ j, |N i j| := by
        simpa [Finset.sum_pair hne] using
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j₁, j₂})
            (fun k _ _ ↦ abs_nonneg (N i k))
      linarith [hNrow i]
    let f : Fin n → Fin n := fun j ↦ Classical.choose (hexists_i j)
    have hf_spec : ∀ j, M j (f j) ≠ 0 := fun j ↦ Classical.choose_spec (hexists_i j)
    have hf_inj : Function.Injective f := fun j₁ j₂ hfeq ↦
      hunique_j (f j₁) j₁ j₂ (hf_spec j₁) (hfeq ▸ hf_spec j₂)
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, rfl⟩
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    let σ : Equiv.Perm (Fin n) := ρ.symm
    have hM_ne_diag : ∀ i, M (σ i) i ≠ 0 := fun i ↦ by
      have hfi : f (σ i) = i := ρ.apply_symm_apply i
      simpa [hfi] using hf_spec (σ i)
    have hM_diag : ∀ i, |M (σ i) i| = 1 := fun i ↦ hM_abs (σ i) i (hM_ne_diag i)
    have hM_off : ∀ j i, j ≠ σ i → M j i = 0 := by
      intro j i hjne
      by_contra hne
      exact hjne (hunique_j i j (σ i) hne (hM_ne_diag i))
    let ε : Fin n → Bool := fun i ↦ decide (0 ≤ M (σ i) i)
    refine ⟨σ, ε, CentredParallelepiped.ext (funext fun i ↦ ?_)⟩
    have hrepr : P₁.edgeVec i = ∑ j, M j i • P₂.edgeVec j := by
      simpa [M] using (P₂.toBasis.sum_repr (P₁.edgeVec i)).symm
    rw [hrepr, Finset.sum_eq_single (σ i) (fun j _ hjne ↦ by rw [hM_off j i hjne, zero_smul])
      (by simp)]
    simp only [flipSigns_edgeVec, reindex_edgeVec]
    congr 1
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hM_diag i) with hpos | hneg
    · simp [ε, hpos]
    · simp [ε, hneg]
  · rintro ⟨σ, ε, rfl⟩
    rw [flipSigns_toSet, reindex_toSet]

end CentredParallelepiped

end Papers.arxiv_2510_16488
