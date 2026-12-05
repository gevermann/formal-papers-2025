module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.OrbitRigidity.AffineMatrix

/-!
# Wallpaper Groups $pm$, $cm$, $pg$ and 1D Trivial Symmetric Flexes

This module formalizes the planar orientation-reversing wallpaper groups $pm = \mathbb{Z}^2 \rtimes
\mathcal{C}_s$ and its subgroups $cm$ and $pg$ as subgroups of `EuclideanSpace ℝ (Fin 2) ≃ᵢ
EuclideanSpace ℝ (Fin 2)`, together with their generator presentations, coordinate and
reflection-sign homomorphisms, parity invariants for $pg$, and the unified 1-dimensional space of
trivial symmetric infinitesimal flexes. All declarations live inside
`namespace Papers.arxiv_2502_14392`.

## Main declarations

* `pmElem`: planar isometry `(x₀, x₁) ↦ (x₀ + a, ε * x₁ + b)` for `a b : ℤ`
  and `ε : ℤˣ`, with multiplication, inverse, injectivity, and linear-part API.
* `pmGroup`, `cmGroup`, `pgGroup`: the wallpaper subgroups
  $pm, cm, pg \le \mathrm{Isom}(\mathbb{R}^2)$ and their generator presentations
  `pmGroup_eq_closure`, `cmGroup_eq_closure`, and `pgGroup_eq_closure`.
* `pmHoriz`, `pmVert`, `pmSign`, `subgroupReflectionSignHom`,
  `mem_ker_subgroupReflectionSignHom_iff`: coordinate and reflection-sign maps on `pmGroup` and
  arbitrary subgroups `H ≤ pmGroup`.
* `pgGroup_parity`, `pmHoriz_ne_of_pmSign_ne_pgGroup`: glide-reflection parity invariant showing
  distinct sign classes in $pg$ have distinct horizontal translation components.
* `isInfinitesimalRigidMotion_finTwo_iff`: explicit planar form `w x = ω • !₂[-x 1, x 0] + b` of
  infinitesimal rigid motions on $\mathbb{R}^2$.
* `symRigidMotionSubmodule_eq_span_horiz`, `trivialAffineSymFlexSubmodule_eq_span_horiz`,
  `finrank_trivialAffineSymFlexSubmodule_eq_one`, and specializations to `pmGroup`, `cmGroup`,
  `pgGroup`: proof that the space of trivial symmetric flexes is spanned by horizontal translations
  (`dim = 1`), plus negative sharpness checks for vertical translation and rotation.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Section `\ref{SectionReflection}` (ambient group $pm$,
  purely periodic condition, 1-dimensional trivial symmetric flex space in
  Lemma `\ref{NecessityReflective}`) and Section 5 (subgroups $cm$ and $pg$ inside $pm$, parity
  obstruction for glide reflections in $pg$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry
open scoped EuclideanGeometry Graph InnerProductSpace

/-! ### Planar isometries `pmElem` -/

section PmElem

/-- The planar Euclidean isometry `(x₀, x₁) ↦ (x₀ + a, (ε : ℝ) * x₁ + b)` representing
`(a, b, ε) ∈ ℤ² ⋊ ℤˣ`. -/
def pmElem (a b : ℤ) (ε : ℤˣ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 + a, (ε : ℝ) * x 1 + b]
  invFun x := !₂[x 0 - a, (ε : ℝ) * (x 1 - b)]
  left_inv x := by
    ext i; fin_cases i
    · change (x 0 + (a : ℝ)) - a = x 0; ring
    · change (ε : ℝ) * (((ε : ℝ) * x 1 + b) - b) = x 1
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  right_inv x := by
    ext i; fin_cases i
    · change (x 0 - (a : ℝ)) + a = x 0; ring
    · change (ε : ℝ) * ((ε : ℝ) * (x 1 - b)) + b = x 1
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    · simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      ring

/-- Definitional unfolding of `pmElem`. -/
theorem pmElem_def (a b : ℤ) (ε : ℤˣ) :
    (pmElem a b ε : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 + a, (ε : ℝ) * x 1 + b] := rfl

@[simp, grind =]
theorem pmElem_apply (a b : ℤ) (ε : ℤˣ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmElem a b ε x = !₂[x 0 + a, (ε : ℝ) * x 1 + b] := rfl

@[simp, grind =]
theorem pmElem_apply_zero (a b : ℤ) (ε : ℤˣ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmElem a b ε x 0 = x 0 + a := rfl

@[simp, grind =]
theorem pmElem_apply_one (a b : ℤ) (ε : ℤˣ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmElem a b ε x 1 = (ε : ℝ) * x 1 + b := rfl

@[simp]
theorem pmElem_zero_zero_one : pmElem 0 0 1 = 1 := by
  ext x i; fin_cases i <;> simp

@[simp]
theorem pmElem_mul (a₁ b₁ : ℤ) (ε₁ : ℤˣ) (a₂ b₂ : ℤ) (ε₂ : ℤˣ) :
    pmElem a₁ b₁ ε₁ * pmElem a₂ b₂ ε₂ =
      pmElem (a₁ + a₂) (b₁ + (ε₁ : ℤ) * b₂) (ε₁ * ε₂) := by
  ext x i; fin_cases i
  · change (x 0 + (a₂ : ℝ)) + a₁ = x 0 + ((a₁ + a₂ : ℤ) : ℝ); push_cast; ring
  · change (ε₁ : ℝ) * ((ε₂ : ℝ) * x 1 + b₂) + b₁ =
      ((ε₁ * ε₂ : ℤˣ) : ℝ) * x 1 + ((b₁ + (ε₁ : ℤ) * b₂ : ℤ) : ℝ)
    push_cast; ring

@[simp]
theorem pmElem_inv (a b : ℤ) (ε : ℤˣ) :
    (pmElem a b ε)⁻¹ = pmElem (-a) (-(ε : ℤ) * b) ε := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [pmElem_mul]
  have hb : b + (ε : ℤ) * (-(ε : ℤ) * b) = 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hε : ε * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  rw [add_neg_cancel, hb, hε, pmElem_zero_zero_one]

/-- Injectivity of the parameterization `(a, b, ε) ↦ pmElem a b ε`. -/
theorem pmElem_injective {a₁ b₁ a₂ b₂ : ℤ} {ε₁ ε₂ : ℤˣ}
    (h : pmElem a₁ b₁ ε₁ = pmElem a₂ b₂ ε₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ ε₁ = ε₂ := by
  have h00 := congrArg (fun g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) ↦ g 0 0) h
  have h01 := congrArg (fun g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) ↦ g 0 1) h
  have h11 := congrArg
    (fun g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) ↦ g !₂[0, 1] 1) h
  simp only [pmElem_apply_zero, pmElem_apply_one, PiLp.zero_apply, zero_add, mul_zero] at h00 h01
  have ha : a₁ = a₂ := Int.cast_injective h00
  have hb : b₁ = b₂ := Int.cast_injective h01
  have hεr : (ε₁ : ℝ) = (ε₂ : ℝ) := by
    have h01' : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
    change (ε₁ : ℝ) * (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 + b₁ =
      (ε₂ : ℝ) * (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 + b₂ at h11
    rw [h01', mul_one, mul_one, hb] at h11
    exact add_right_cancel h11
  exact ⟨ha, hb, Units.ext (Int.cast_injective hεr)⟩

@[grind =]
theorem isometryLinearPart_pmElem_apply (a b : ℤ) (ε : ℤˣ) (x : EuclideanSpace ℝ (Fin 2)) :
    isometryLinearPart (pmElem a b ε) x = !₂[x 0, (ε : ℝ) * x 1] := by
  rw [isometryLinearPart_apply]
  ext i; fin_cases i
  · change (x 0 + (a : ℝ)) - (0 + a) = x 0; ring
  · change ((ε : ℝ) * x 1 + b) - ((ε : ℝ) * 0 + b) = (ε : ℝ) * x 1; ring

/-- `pmElem a b ε` fixes the horizontal basis vector `!₂[1, 0]` linearly. -/
theorem isometryLinearPart_pmElem_basis_zero (a b : ℤ) (ε : ℤˣ) :
    isometryLinearPart (pmElem a b ε) !₂[1, 0] = !₂[1, 0] := by
  rw [isometryLinearPart_pmElem_apply]; ext i; fin_cases i <;> simp

/-- `pmElem a b ε` scales the vertical basis vector `!₂[0, 1]` linearly by `(ε : ℝ)`. -/
theorem isometryLinearPart_pmElem_basis_one (a b : ℤ) (ε : ℤˣ) :
    isometryLinearPart (pmElem a b ε) !₂[0, 1] = !₂[0, (ε : ℝ)] := by
  rw [isometryLinearPart_pmElem_apply]; ext i; fin_cases i <;> simp

/-- The linear part of `pmElem a b ε` is the identity iff `ε = 1`. -/
theorem isometryLinearPart_pmElem_eq_one_iff (a b : ℤ) (ε : ℤˣ) :
    isometryLinearPart (pmElem a b ε) = 1 ↔ ε = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L !₂[0, 1] 1) h
    have h01 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
    simp only [isometryLinearPart_pmElem_basis_one, LinearIsometryEquiv.coe_one, id_eq, h01,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    simpa using h1
  · subst h; ext x i; rw [isometryLinearPart_pmElem_apply]; fin_cases i <;> simp

/-- Determinant of the linear part of `pmElem a b ε` equals `(ε : ℝ)`. -/
theorem det_isometryLinearPart_pmElem (a b : ℤ) (ε : ℤˣ) :
    LinearMap.det (isometryLinearPart (pmElem a b ε)).toLinearMap = (ε : ℝ) := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have hentry : ∀ i j : Fin 2, LinearMap.toMatrix B B
      (isometryLinearPart (pmElem a b ε)).toLinearMap i j =
      isometryLinearPart (pmElem a b ε) (B j) i := fun i j ↦ by
    simp [B, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hB0 : B 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  have hB1 : B 1 = !₂[0, 1] := by ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  simp only [hentry, hB0, hB1, isometryLinearPart_pmElem_basis_zero,
    isometryLinearPart_pmElem_basis_one]
  change (1 : ℝ) * (ε : ℝ) - 0 * 0 = (ε : ℝ)
  ring

end PmElem

/-! ### Wallpaper subgroups `pmGroup`, `cmGroup`, `pgGroup` and generators -/

section WallpaperSubgroups

/-- The orientation-reversing wallpaper group $pm = \mathbb{Z}^2 \rtimes \mathcal{C}_s$
realized as a subgroup of `EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)`. -/
def pmGroup : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {g | ∃ a b : ℤ, ∃ ε : ℤˣ, g = pmElem a b ε}
  one_mem' := ⟨0, 0, 1, pmElem_zero_zero_one.symm⟩
  mul_mem' := by rintro _ _ ⟨a₁, b₁, ε₁, rfl⟩ ⟨a₂, b₂, ε₂, rfl⟩; exact ⟨_, _, _, pmElem_mul ..⟩
  inv_mem' := by rintro _ ⟨a, b, ε, rfl⟩; exact ⟨_, _, _, pmElem_inv ..⟩

theorem pmGroup_def :
    (pmGroup : Set (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) =
      {g | ∃ a b : ℤ, ∃ ε : ℤˣ, g = pmElem a b ε} := rfl

@[simp, grind =]
theorem mem_pmGroup_iff {g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} :
    g ∈ pmGroup ↔ ∃ a b : ℤ, ∃ ε : ℤˣ, g = pmElem a b ε := Iff.rfl

/-- Every `pmElem a b ε` belongs to `pmGroup`. -/
theorem pmElem_mem_pmGroup (a b : ℤ) (ε : ℤˣ) : pmElem a b ε ∈ pmGroup := ⟨a, b, ε, rfl⟩

/-- The centered reflectional wallpaper group $cm \le pm$, consisting of `pmElem a b ε` with
`Even (a + b)`. -/
def cmGroup : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {g | ∃ a b : ℤ, ∃ ε : ℤˣ, Even (a + b) ∧ g = pmElem a b ε}
  one_mem' := ⟨0, 0, 1, ⟨0, rfl⟩, pmElem_zero_zero_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, ε₁, h₁, rfl⟩ ⟨a₂, b₂, ε₂, h₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + (ε₁ : ℤ) * b₂, ε₁ * ε₂, ?_, pmElem_mul ..⟩
    rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · simpa [show a₁ + a₂ + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) by ring] using h₁.add h₂
    · have h' : a₁ + a₂ + (b₁ + ((-1 : ℤˣ) : ℤ) * b₂) =
          (a₁ + b₁) + (a₂ + b₂) - 2 * b₂ := by
        simp; ring
      rw [h']
      exact (h₁.add h₂).sub (even_two_mul b₂)
  inv_mem' := by
    rintro _ ⟨a, b, ε, h, rfl⟩
    refine ⟨-a, -(ε : ℤ) * b, ε, ?_, pmElem_inv ..⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [show -a + -b = -(a + b) by ring] using h.neg
    · have h' : -a + -((-1 : ℤˣ) : ℤ) * b = -(a + b) + 2 * b := by simp; ring
      rw [h']
      exact h.neg.add (even_two_mul b)

theorem cmGroup_def :
    (cmGroup : Set (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) =
      {g | ∃ a b : ℤ, ∃ ε : ℤˣ, Even (a + b) ∧ g = pmElem a b ε} := rfl

@[simp, grind =]
theorem mem_cmGroup_iff {g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} :
    g ∈ cmGroup ↔ ∃ a b : ℤ, ∃ ε : ℤˣ, Even (a + b) ∧ g = pmElem a b ε := Iff.rfl

/-- Inclusion `cmGroup ≤ pmGroup`. -/
theorem cmGroup_le_pmGroup : cmGroup ≤ pmGroup := fun _ ⟨a, b, ε, _, h⟩ ↦ ⟨a, b, ε, h⟩

/-- The glide-reflection wallpaper group $pg \le pm$, consisting of `pmElem a b ε` where `a` is
even when `ε = 1` and odd when `ε = -1`. -/
def pgGroup : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {g | ∃ a b : ℤ, ∃ ε : ℤˣ, (ε = 1 → Even a) ∧ (ε = -1 → Odd a) ∧ g = pmElem a b ε}
  one_mem' := ⟨0, 0, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), pmElem_zero_zero_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, ε₁, he₁, ho₁, rfl⟩ ⟨a₂, b₂, ε₂, he₂, ho₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + (ε₁ : ℤ) * b₂, ε₁ * ε₂, ?_, ?_, pmElem_mul ..⟩
    · rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl
      · intro _; exact (he₁ rfl).add (he₂ rfl)
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h (by decide)
      · intro _; exact (ho₁ rfl).add_odd (ho₂ rfl)
    · rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl
      · intro h; exact absurd h (by decide)
      · intro _; exact (he₁ rfl).add_odd (ho₂ rfl)
      · intro _; exact (ho₁ rfl).add_even (he₂ rfl)
      · intro h; exact absurd h (by decide)
  inv_mem' := by
    rintro _ ⟨a, b, ε, he, ho, rfl⟩
    exact ⟨-a, -(ε : ℤ) * b, ε, fun h ↦ (he h).neg, fun h ↦ (ho h).neg, pmElem_inv ..⟩

theorem pgGroup_def :
    (pgGroup : Set (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) =
      {g | ∃ a b : ℤ, ∃ ε : ℤˣ, (ε = 1 → Even a) ∧ (ε = -1 → Odd a) ∧ g = pmElem a b ε} := rfl

@[simp, grind =]
theorem mem_pgGroup_iff {g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} :
    g ∈ pgGroup ↔
      ∃ a b : ℤ, ∃ ε : ℤˣ, (ε = 1 → Even a) ∧ (ε = -1 → Odd a) ∧ g = pmElem a b ε := Iff.rfl

/-- Inclusion `pgGroup ≤ pmGroup`. -/
theorem pgGroup_le_pmGroup : pgGroup ≤ pmGroup := fun _ ⟨a, b, ε, _, _, h⟩ ↦ ⟨a, b, ε, h⟩

private lemma pmElem_diag_zpow (dx dy : ℤ) (k : ℤ) :
    (pmElem dx dy 1) ^ k = pmElem (k * dx) (k * dy) 1 := by
  have hnat : ∀ n : ℕ, (pmElem dx dy 1) ^ n = pmElem (n * dx) (n * dy) 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pmElem_mul]
      simp only [Units.val_one, one_mul, mul_one]
      congr 1 <;> push_cast <;> ring
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1), pmElem_inv]
    simp only [Units.val_one, Int.negSucc_eq]
    congr 1 <;> push_cast <;> ring

/-- Generator presentation of $pm$: generated by `(1, 0, 1)`, `(0, 1, 1)`, and `(0, 0, -1)`. -/
theorem pmGroup_eq_closure :
    pmGroup = Subgroup.closure {pmElem 1 0 1, pmElem 0 1 1, pmElem 0 0 (-1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, b, ε, rfl⟩
    let S := Subgroup.closure {pmElem 1 0 1, pmElem 0 1 1, pmElem 0 0 (-1)}
    have hx : pmElem a 0 1 ∈ S := by
      simpa [pmElem_diag_zpow] using
        S.zpow_mem (Subgroup.subset_closure (by simp : pmElem 1 0 1 ∈ _)) a
    have hy : pmElem 0 b 1 ∈ S := by
      simpa [pmElem_diag_zpow] using
        S.zpow_mem (Subgroup.subset_closure (by simp : pmElem 0 1 1 ∈ _)) b
    have hs : pmElem 0 0 ε ∈ S := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · exact Subgroup.subset_closure (by simp)
    have hprod : pmElem a 0 1 * pmElem 0 b 1 * pmElem 0 0 ε = pmElem a b ε := by
      rw [pmElem_mul, pmElem_mul]; simp
    exact hprod ▸ S.mul_mem (S.mul_mem hx hy) hs
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl) <;> [exact ⟨1, 0, 1, rfl⟩; exact ⟨0, 1, 1, rfl⟩;
      exact ⟨0, 0, -1, rfl⟩]

/-- Generator presentation of $cm$: generated by `(1, 1, 1)`, `(1, -1, 1)`, and `(0, 0, -1)`. -/
theorem cmGroup_eq_closure :
    cmGroup = Subgroup.closure {pmElem 1 1 1, pmElem 1 (-1) 1, pmElem 0 0 (-1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, b, ε, ⟨k, hk⟩, rfl⟩
    let S := Subgroup.closure {pmElem 1 1 1, pmElem 1 (-1) 1, pmElem 0 0 (-1)}
    have h1 : pmElem k k 1 ∈ S := by
      simpa [pmElem_diag_zpow] using
        S.zpow_mem (Subgroup.subset_closure (by simp : pmElem 1 1 1 ∈ _)) k
    have h2 : pmElem (a - k) (-(a - k)) 1 ∈ S := by
      simpa [pmElem_diag_zpow] using
        S.zpow_mem (Subgroup.subset_closure (by simp : pmElem 1 (-1) 1 ∈ _)) (a - k)
    have hs : pmElem 0 0 ε ∈ S := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · exact Subgroup.subset_closure (by simp)
    have hprod : pmElem k k 1 * pmElem (a - k) (-(a - k)) 1 * pmElem 0 0 ε = pmElem a b ε := by
      rw [pmElem_mul, pmElem_mul]
      have ha : k + (a - k) + 0 = a := by ring
      have hb : k + -(a - k) + 0 = b := by linarith
      simp only [Units.val_one, one_mul, mul_one, ha, hb]
    exact hprod ▸ S.mul_mem (S.mul_mem h1 h2) hs
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl) <;> [exact ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩;
      exact ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩; exact ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩]

/-- Generator presentation of $pg$: generated by `(0, 1, 1)` and `(1, 0, -1)`. -/
theorem pgGroup_eq_closure :
    pgGroup = Subgroup.closure {pmElem 0 1 1, pmElem 1 0 (-1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, b, ε, he, ho, rfl⟩
    let S := Subgroup.closure {pmElem 0 1 1, pmElem 1 0 (-1)}
    have hb : pmElem 0 b 1 ∈ S := by
      simpa [pmElem_diag_zpow] using
        S.zpow_mem (Subgroup.subset_closure (by simp : pmElem 0 1 1 ∈ _)) b
    have hg : pmElem 1 0 (-1) ∈ S := Subgroup.subset_closure (by simp)
    have hsq : pmElem 2 0 1 ∈ S := by
      simpa [pmElem_mul] using S.mul_mem hg hg
    rcases Int.units_eq_one_or ε with rfl | rfl
    · obtain ⟨k, hk⟩ := he rfl
      have ha : pmElem a 0 1 ∈ S := by
        have hmem := S.zpow_mem hsq k
        rw [pmElem_diag_zpow] at hmem
        have ha' : k * 2 = a := by linarith
        simpa [ha'] using hmem
      have hprod : pmElem 0 b 1 * pmElem a 0 1 = pmElem a b 1 := by rw [pmElem_mul]; simp
      exact hprod ▸ S.mul_mem hb ha
    · obtain ⟨k, hk⟩ := ho rfl
      have h2k : pmElem (2 * k) 0 1 ∈ S := by
        have hmem := S.zpow_mem hsq k
        rw [pmElem_diag_zpow] at hmem
        simpa [mul_comm] using hmem
      have ha : pmElem a 0 (-1) ∈ S := by
        have hmul : pmElem (2 * k) 0 1 * pmElem 1 0 (-1) = pmElem a 0 (-1) := by
          rw [pmElem_mul]; simp [hk]
        exact hmul ▸ S.mul_mem h2k hg
      have hprod : pmElem 0 b 1 * pmElem a 0 (-1) = pmElem a b (-1) := by rw [pmElem_mul]; simp
      exact hprod ▸ S.mul_mem hb ha
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    · exact ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩

end WallpaperSubgroups

/-! ### Coordinate extractors, reflection-sign homomorphism, and `pg` parity -/

section ExtractorsAndParity

/-- Horizontal integer translation component of `g : pmGroup`. -/
noncomputable def pmHoriz (g : pmGroup) : ℤ := Classical.choose g.2

/-- Vertical integer translation component of `g : pmGroup`. -/
noncomputable def pmVert (g : pmGroup) : ℤ := Classical.choose (Classical.choose_spec g.2)

/-- Reflection-sign group homomorphism `pmGroup →* ℤˣ` sending `pmElem a b ε` to `ε`. -/
noncomputable def pmSign : pmGroup →* ℤˣ where
  toFun g := Classical.choose (Classical.choose_spec (Classical.choose_spec g.2))
  map_one' := by
    have h0 := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (1 : pmGroup).2))).symm
    change pmElem _ _ _ = (1 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) at h0
    rw [← pmElem_zero_zero_one] at h0
    exact (pmElem_injective h0).2.2
  map_mul' g₁ g₂ := by
    let a₁ := pmHoriz g₁; let b₁ := pmVert g₁
    let ε₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec g₁.2))
    let a₂ := pmHoriz g₂; let b₂ := pmVert g₂
    let ε₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec g₂.2))
    have hg₁ : g₁.1 = pmElem a₁ b₁ ε₁ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₁.2))
    have hg₂ : g₂.1 = pmElem a₂ b₂ ε₂ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₂.2))
    have hg₁₂ : (g₁ * g₂).1 = pmElem (pmHoriz (g₁ * g₂)) (pmVert (g₁ * g₂))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (g₁ * g₂).2))) :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (g₁ * g₂).2))
    have hmul : (g₁ * g₂).1 = pmElem (a₁ + a₂) (b₁ + (ε₁ : ℤ) * b₂) (ε₁ * ε₂) := by
      change g₁.1 * g₂.1 = _; rw [hg₁, hg₂, pmElem_mul]
    exact (pmElem_injective (hg₁₂.symm.trans hmul)).2.2

theorem pmSign_def (g : pmGroup) :
    pmSign g = Classical.choose (Classical.choose_spec (Classical.choose_spec g.2)) := rfl

/-- Canonical decomposition `g.1 = pmElem (pmHoriz g) (pmVert g) (pmSign g)` for `g : pmGroup`. -/
theorem pmGroup_eq_pmElem (g : pmGroup) :
    g.1 = pmElem (pmHoriz g) (pmVert g) (pmSign g) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g.2))

@[simp, grind =]
theorem pmHoriz_pmElem (a b : ℤ) (ε : ℤˣ) (h : pmElem a b ε ∈ pmGroup) :
    pmHoriz ⟨pmElem a b ε, h⟩ = a :=
  (pmElem_injective (pmGroup_eq_pmElem ⟨pmElem a b ε, h⟩).symm).1

@[simp, grind =]
theorem pmVert_pmElem (a b : ℤ) (ε : ℤˣ) (h : pmElem a b ε ∈ pmGroup) :
    pmVert ⟨pmElem a b ε, h⟩ = b :=
  (pmElem_injective (pmGroup_eq_pmElem ⟨pmElem a b ε, h⟩).symm).2.1

@[simp, grind =]
theorem pmSign_pmElem (a b : ℤ) (ε : ℤˣ) (h : pmElem a b ε ∈ pmGroup) :
    pmSign ⟨pmElem a b ε, h⟩ = ε :=
  (pmElem_injective (pmGroup_eq_pmElem ⟨pmElem a b ε, h⟩).symm).2.2

@[simp]
theorem pmHoriz_one : pmHoriz 1 = 0 := by
  have h : (1 : pmGroup) = ⟨pmElem 0 0 1, pmElem_mem_pmGroup 0 0 1⟩ :=
    Subtype.ext pmElem_zero_zero_one.symm
  rw [h, pmHoriz_pmElem]

@[simp]
theorem pmHoriz_mul (g₁ g₂ : pmGroup) : pmHoriz (g₁ * g₂) = pmHoriz g₁ + pmHoriz g₂ := by
  have h : (g₁ * g₂ : pmGroup) = ⟨pmElem (pmHoriz g₁ + pmHoriz g₂)
      (pmVert g₁ + (pmSign g₁ : ℤ) * pmVert g₂) (pmSign g₁ * pmSign g₂),
      pmElem_mem_pmGroup _ _ _⟩ := by
    apply Subtype.ext
    change g₁.1 * g₂.1 = _
    rw [pmGroup_eq_pmElem g₁, pmGroup_eq_pmElem g₂, pmElem_mul]
  rw [h, pmHoriz_pmElem]

@[simp]
theorem pmHoriz_inv (g : pmGroup) : pmHoriz g⁻¹ = -pmHoriz g := by
  have h : (g⁻¹ : pmGroup) = ⟨pmElem (-pmHoriz g) (-(pmSign g : ℤ) * pmVert g) (pmSign g),
      pmElem_mem_pmGroup _ _ _⟩ := by
    apply Subtype.ext
    change g.1⁻¹ = _
    rw [pmGroup_eq_pmElem g, pmElem_inv]
  rw [h, pmHoriz_pmElem]

/-- Reflection-sign homomorphism `H →* ℤˣ` on any subgroup `H ≤ pmGroup`. -/
noncomputable def subgroupReflectionSignHom
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) : H →* ℤˣ :=
  pmSign.comp (Subgroup.inclusion hH)

theorem subgroupReflectionSignHom_def
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) :
    subgroupReflectionSignHom hH = pmSign.comp (Subgroup.inclusion hH) := rfl

@[simp, grind =]
theorem subgroupReflectionSignHom_apply
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (g : H) :
    subgroupReflectionSignHom hH g = pmSign ⟨g.1, hH g.2⟩ := rfl

/-- An element of `H ≤ pmGroup` lies in the kernel of `subgroupReflectionSignHom hH` iff its
linear part is the identity (i.e., it is a pure translation). -/
theorem mem_ker_subgroupReflectionSignHom_iff
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (g : H) :
    g ∈ (subgroupReflectionSignHom hH).ker ↔
      isometryLinearPart (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) = 1 := by
  rw [MonoidHom.mem_ker, subgroupReflectionSignHom_apply]
  have hg := pmGroup_eq_pmElem ⟨g.1, hH g.2⟩
  change g.1 = _ at hg
  conv_rhs => rw [hg]
  rw [isometryLinearPart_pmElem_eq_one_iff]

/-- Parity invariant for `pgGroup`: reflection sign `1` forces even horizontal translation, and
sign `-1` forces odd horizontal translation. -/
theorem pgGroup_parity (g : pgGroup) :
    (pmSign ⟨g.1, pgGroup_le_pmGroup g.2⟩ = 1 →
      Even (pmHoriz ⟨g.1, pgGroup_le_pmGroup g.2⟩)) ∧
    (pmSign ⟨g.1, pgGroup_le_pmGroup g.2⟩ = -1 →
      Odd (pmHoriz ⟨g.1, pgGroup_le_pmGroup g.2⟩)) := by
  obtain ⟨a, b, ε, he, ho, hg⟩ := g.2
  have hsub : (⟨g.1, pgGroup_le_pmGroup g.2⟩ : pmGroup) =
      ⟨pmElem a b ε, pmElem_mem_pmGroup a b ε⟩ := Subtype.ext hg
  rw [hsub, pmSign_pmElem, pmHoriz_pmElem]
  exact ⟨he, ho⟩

/-- Distinct reflection signs in `pgGroup` force distinct horizontal translation components. -/
theorem pmHoriz_ne_of_pmSign_ne_pgGroup {g₁ g₂ : pgGroup}
    (hne : subgroupReflectionSignHom pgGroup_le_pmGroup g₁ ≠
      subgroupReflectionSignHom pgGroup_le_pmGroup g₂) :
    pmHoriz ⟨g₁.1, pgGroup_le_pmGroup g₁.2⟩ ≠ pmHoriz ⟨g₂.1, pgGroup_le_pmGroup g₂.2⟩ := by
  simp only [subgroupReflectionSignHom_apply] at hne
  have hp₁ := pgGroup_parity g₁
  have hp₂ := pgGroup_parity g₂
  rcases Int.units_eq_one_or (pmSign ⟨g₁.1, pgGroup_le_pmGroup g₁.2⟩) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (pmSign ⟨g₂.1, pgGroup_le_pmGroup g₂.2⟩) with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hne
  · intro heq
    have hev := hp₁.1 h₁
    have hod := hp₂.2 h₂
    rw [heq] at hev
    exact (Int.not_odd_iff_even.mpr hev) hod
  · intro heq
    have hod := hp₁.2 h₁
    have hev := hp₂.1 h₂
    rw [heq] at hod
    exact (Int.not_odd_iff_even.mpr hev) hod
  · exact absurd (h₁.trans h₂.symm) hne

end ExtractorsAndParity

/-! ### Planar infinitesimal rigid motions and 1D trivial symmetric flexes -/

section PlanarTrivialFlexes

/-- Explicit coordinate characterization of infinitesimal rigid motions on `ℝ²`: `w` is an
infinitesimal rigid motion iff `w x = ω • !₂[-x 1, x 0] + b` for some `ω : ℝ` and `b : ℝ²`. -/
theorem isInfinitesimalRigidMotion_finTwo_iff
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsInfinitesimalRigidMotion w ↔
      ∃ ω : ℝ, ∃ b : EuclideanSpace ℝ (Fin 2), ∀ x, w x = ω • !₂[-x 1, x 0] + b := by
  constructor
  · intro hw
    obtain ⟨A, hA, b, hwAb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hw
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have h00 : A e₀ 0 = 0 := by
      have h := hA.inner_self_eq_zero e₀
      dsimp only [e₀] at h
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
      exact h
    have h11 : A e₁ 1 = 0 := by
      have h := hA.inner_self_eq_zero e₁
      dsimp only [e₁] at h
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
      exact h
    have h01 : A e₀ 1 + A e₁ 0 = 0 := by
      have h := hA e₀ e₁
      change ⟪A e₀, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ +
        ⟪EuclideanSpace.single 0 (1 : ℝ), A e₁⟫_ℝ = 0 at h
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h
      simpa using h
    refine ⟨A e₀ 1, b, fun x ↦ ?_⟩
    have hx : x = x 0 • e₀ + x 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    have hAx : A x = A e₀ 1 • !₂[-x 1, x 0] := by
      conv_lhs => rw [hx, map_add, map_smul, map_smul]
      ext i; fin_cases i
      · simp [h00, show A e₁ 0 = -A e₀ 1 by linarith]; ring
      · simp [h11]; ring
    rw [hwAb x, hAx]
  · rintro ⟨ω, b, hw⟩ x y
    rw [hw x, hw y]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    change (x 0 - y 0) * (ω * (-x 1) + b 0 - (ω * (-y 1) + b 0)) +
      (x 1 - y 1) * (ω * x 0 + b 1 - (ω * y 0 + b 1)) = 0
    ring

private lemma pmElem_transl_diff (ω : ℝ) (b : EuclideanSpace ℝ (Fin 2)) (a c : ℤ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (ω • !₂[-(pmElem a c 1 x₀ 1), pmElem a c 1 x₀ 0] + b) -
      (ω • !₂[-x₀ 1, x₀ 0] + b) = !₂[-ω * c, ω * a] := by
  ext i; fin_cases i <;> simp <;> ring

private lemma omega_eq_zero_of_two_transl {t₁₀ t₁₁ t₂₀ t₂₁ : ℤ} (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    {ω : ℝ} (h₁₀ : ω * t₁₀ = 0) (h₂₀ : ω * t₂₀ = 0) : ω = 0 := by
  have hdetR : ((t₁₀ : ℝ) * t₂₁ - (t₂₀ : ℝ) * t₁₁) ≠ 0 := by exact_mod_cast hdet
  have hmul : ω * ((t₁₀ : ℝ) * t₂₁ - (t₂₀ : ℝ) * t₁₁) = 0 := by
    calc ω * ((t₁₀ : ℝ) * t₂₁ - (t₂₀ : ℝ) * t₁₁)
        = (ω * t₁₀) * t₂₁ - (ω * t₂₀) * t₁₁ := by ring
      _ = 0 := by rw [h₁₀, h₂₀]; ring
  exact (mul_eq_zero.mp hmul).resolve_right hdetR

/-- **Unified 1D ambient rigid motion theorem**: if `H ≤ pmGroup` contains two linearly
independent pure translations `pmElem t₁₀ t₁₁ 1`, `pmElem t₂₀ t₂₁ 1` and a reflection/glide
`pmElem r₀ r₁ (-1)`, then `symRigidMotionSubmodule H.subtype` is spanned by the constant horizontal
translation `fun _ ↦ !₂[1, 0]`. -/
theorem symRigidMotionSubmodule_eq_span_horiz
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H) :
    symRigidMotionSubmodule H.subtype = Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} := by
  refine le_antisymm ?_ ?_
  · rintro w ⟨hw_rig, hw_eq⟩
    obtain ⟨ω, b, hw⟩ := isInfinitesimalRigidMotion_finTwo_iff w |>.mp hw_rig
    have hT_zero : ∀ {a c : ℤ}, pmElem a c 1 ∈ H → ω * a = 0 := fun {a c} hT ↦ by
      have heq := hw_eq ⟨pmElem a c 1, hT⟩ 0
      change w (pmElem a c 1 0) = isometryLinearPart (pmElem a c 1) (w 0) at heq
      have hlin : isometryLinearPart (pmElem a c 1) = 1 :=
        (isometryLinearPart_pmElem_eq_one_iff a c 1).mpr rfl
      rw [hlin, LinearIsometryEquiv.coe_one, id_eq, hw, hw] at heq
      have hdiff := sub_eq_zero.mpr heq
      rw [pmElem_transl_diff] at hdiff
      have ha0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hdiff
      simp only [PiLp.zero_apply, Matrix.cons_val_one] at ha0
      exact ha0
    have hω : ω = 0 := omega_eq_zero_of_two_transl hdet (hT_zero hT₁) (hT_zero hT₂)
    have hw_const : ∀ x, w x = b := fun x ↦ by simp [hw x, hω]
    have hReq := hw_eq ⟨pmElem r₀ r₁ (-1), hR⟩ 0
    change w (pmElem r₀ r₁ (-1) 0) = isometryLinearPart (pmElem r₀ r₁ (-1)) (w 0) at hReq
    rw [hw_const, hw_const, isometryLinearPart_pmElem_apply] at hReq
    have hb1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hReq
    have hb1' : b 1 = 0 := by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hb1
      linarith
    have hw_span : w = b 0 • (fun _ ↦ !₂[(1 : ℝ), 0]) := by
      ext x i; fin_cases i
      · simp [hw_const x]
      · simp [hw_const x, hb1']
    rw [hw_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨fun _ _ ↦ by simp, fun g _ ↦ ?_⟩
    obtain ⟨a, b, ε, hg⟩ := hH g.2
    change !₂[(1 : ℝ), 0] = isometryLinearPart g.1 !₂[(1 : ℝ), 0]
    rw [hg, isometryLinearPart_pmElem_basis_zero]

/-- **Unified 1D trivial symmetric flex theorem**: for any gain multigraph `M` over `H ≤ pmGroup`
with non-empty vertex set and `H` containing two independent translations and one reflection/glide,
`trivialAffineSymFlexSubmodule M H.subtype p` is spanned by the constant horizontal flex. -/
theorem trivialAffineSymFlexSubmodule_eq_span_horiz
    {α β : Type*} (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    (M : Graph.GainGraph α β H) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    trivialAffineSymFlexSubmodule M H.subtype p =
      Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} := by
  refine le_antisymm ?_ ?_
  · rintro u ⟨w, hw_rig, hwu⟩
    obtain ⟨v₀, hv₀⟩ := hV
    obtain ⟨ω, b, hw⟩ := isInfinitesimalRigidMotion_finTwo_iff w |>.mp hw_rig
    have h1 : w (p ⟨v₀, hv₀⟩) = u ⟨v₀, hv₀⟩ := by
      simpa [map_one] using hwu ⟨v₀, hv₀⟩ 1
    have hT_zero : ∀ {a c : ℤ}, pmElem a c 1 ∈ H → ω * a = 0 := fun {a c} hT ↦ by
      have heq := hwu ⟨v₀, hv₀⟩ ⟨pmElem a c 1, hT⟩
      change w (pmElem a c 1 (p ⟨v₀, hv₀⟩)) =
        isometryLinearPart (pmElem a c 1) (u ⟨v₀, hv₀⟩) at heq
      have hlin : isometryLinearPart (pmElem a c 1) = 1 :=
        (isometryLinearPart_pmElem_eq_one_iff a c 1).mpr rfl
      rw [hlin, LinearIsometryEquiv.coe_one, id_eq, ← h1, hw, hw] at heq
      have hdiff := sub_eq_zero.mpr heq
      rw [pmElem_transl_diff] at hdiff
      have ha0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hdiff
      simp only [PiLp.zero_apply, Matrix.cons_val_one] at ha0
      exact ha0
    have hω : ω = 0 := omega_eq_zero_of_two_transl hdet (hT_zero hT₁) (hT_zero hT₂)
    have hw_const : ∀ x, w x = b := fun x ↦ by simp [hw x, hω]
    have hu_const : ∀ v, u v = b := fun v ↦ by
      have hv := hwu v 1
      simpa [map_one, hw_const] using hv.symm
    have hReq := hwu ⟨v₀, hv₀⟩ ⟨pmElem r₀ r₁ (-1), hR⟩
    change w (pmElem r₀ r₁ (-1) (p ⟨v₀, hv₀⟩)) =
      isometryLinearPart (pmElem r₀ r₁ (-1)) (u ⟨v₀, hv₀⟩) at hReq
    rw [hw_const, hu_const, isometryLinearPart_pmElem_apply] at hReq
    have hb1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hReq
    have hb1' : b 1 = 0 := by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hb1
      linarith
    have hu_span : u = b 0 • (fun _ ↦ !₂[(1 : ℝ), 0]) := by
      ext v i; fin_cases i
      · simp [hu_const v]
      · simp [hu_const v, hb1']
    rw [hu_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hmem : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ !₂[(1 : ℝ), 0]) ∈
        symRigidMotionSubmodule H.subtype := by
      rw [symRigidMotionSubmodule_eq_span_horiz H hH hdet hT₁ hT₂ hR]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact symRigidMotion_restrict_mem_trivial M H.subtype p hmem

/-- Dimension `1` of the trivial symmetric flex space under the unified wallpaper hypotheses. -/
theorem finrank_trivialAffineSymFlexSubmodule_eq_one
    {α β : Type*} (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    (M : Graph.GainGraph α β H) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (trivialAffineSymFlexSubmodule M H.subtype p) = 1 := by
  rw [trivialAffineSymFlexSubmodule_eq_span_horiz H hH hdet hT₁ hT₂ hR M hV p]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h10 := congrArg (fun f : V(M.graph) → EuclideanSpace ℝ (Fin 2) ↦ f ⟨hV.some, hV.some_mem⟩ 0)
    h0
  change (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 at h10
  change (1 : ℝ) = 0 at h10
  norm_num at h10

/-- Rigidity reduces to a single generic witness under the unified wallpaper hypotheses. -/
theorem isOrbitRigid_iff_exists_isOrbitGeneric_of_wallpaper
    {α β : Type*} (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    (M : Graph.GainGraph α β H) (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitRigid M H.subtype ↔
      ∃ p : V(M.graph) → EuclideanSpace ℝ (Fin 2),
        IsOrbitGeneric M H.subtype p ∧ IsOrbitSymRigid M H.subtype p :=
  isOrbitRigid_iff_exists_isOrbitGeneric M H.subtype hVfin fun p q _ _ ↦ by
    rw [finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR M hVne p,
      finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR M hVne q]

/-! ### Specializations to `pmGroup`, `cmGroup`, and `pgGroup`, and sharpness witnesses -/

/-- For `pmGroup`, the ambient equivariant rigid motions are spanned by horizontal translation. -/
theorem symRigidMotionSubmodule_pmGroup :
    symRigidMotionSubmodule pmGroup.subtype = Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  symRigidMotionSubmodule_eq_span_horiz pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩

/-- For `cmGroup`, the ambient equivariant rigid motions are spanned by horizontal translation. -/
theorem symRigidMotionSubmodule_cmGroup :
    symRigidMotionSubmodule cmGroup.subtype = Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  symRigidMotionSubmodule_eq_span_horiz cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩

/-- For `pgGroup`, the ambient equivariant rigid motions are spanned by horizontal translation. -/
theorem symRigidMotionSubmodule_pgGroup :
    symRigidMotionSubmodule pgGroup.subtype = Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  symRigidMotionSubmodule_eq_span_horiz pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩

/-- Trivial `pmGroup`-symmetric flexes span the 1D horizontal translation subspace. -/
theorem trivialAffineSymFlexSubmodule_pmGroup {α β : Type*}
    (M : Graph.GainGraph α β pmGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    trivialAffineSymFlexSubmodule M pmGroup.subtype p =
      Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  trivialAffineSymFlexSubmodule_eq_span_horiz pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ M hV p

/-- Trivial `cmGroup`-symmetric flexes span the 1D horizontal translation subspace. -/
theorem trivialAffineSymFlexSubmodule_cmGroup {α β : Type*}
    (M : Graph.GainGraph α β cmGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    trivialAffineSymFlexSubmodule M cmGroup.subtype p =
      Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  trivialAffineSymFlexSubmodule_eq_span_horiz cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ M hV p

/-- Trivial `pgGroup`-symmetric flexes span the 1D horizontal translation subspace. -/
theorem trivialAffineSymFlexSubmodule_pgGroup {α β : Type*}
    (M : Graph.GainGraph α β pgGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    trivialAffineSymFlexSubmodule M pgGroup.subtype p =
      Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} :=
  trivialAffineSymFlexSubmodule_eq_span_horiz pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ M hV p

/-- Dimension `1` of trivial symmetric flexes for `pmGroup`. -/
theorem finrank_trivialAffineSymFlexSubmodule_pmGroup {α β : Type*}
    (M : Graph.GainGraph α β pmGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (trivialAffineSymFlexSubmodule M pmGroup.subtype p) = 1 :=
  finrank_trivialAffineSymFlexSubmodule_eq_one pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ M hV p

/-- Dimension `1` of trivial symmetric flexes for `cmGroup`. -/
theorem finrank_trivialAffineSymFlexSubmodule_cmGroup {α β : Type*}
    (M : Graph.GainGraph α β cmGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (trivialAffineSymFlexSubmodule M cmGroup.subtype p) = 1 :=
  finrank_trivialAffineSymFlexSubmodule_eq_one cmGroup cmGroup_le_pmGroup (by decide)
    ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩ M hV p

/-- Dimension `1` of trivial symmetric flexes for `pgGroup`. -/
theorem finrank_trivialAffineSymFlexSubmodule_pgGroup {α β : Type*}
    (M : Graph.GainGraph α β pgGroup) (hV : V(M.graph).Nonempty)
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (trivialAffineSymFlexSubmodule M pgGroup.subtype p) = 1 :=
  finrank_trivialAffineSymFlexSubmodule_eq_one pgGroup pgGroup_le_pmGroup (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩ M hV p

/-- Sharpness check: vertical translation `fun _ ↦ !₂[0, 1]` is not invariant under any
subgroup `H` containing an orientation-reversing element `pmElem r₀ r₁ (-1)`. -/
theorem not_mem_symRigidMotionSubmodule_vertical
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    {r₀ r₁ : ℤ} (hR : pmElem r₀ r₁ (-1) ∈ H) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ !₂[(0 : ℝ), 1]) ∉ symRigidMotionSubmodule H.subtype := by
  intro hw
  have heq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hw.2 ⟨pmElem r₀ r₁ (-1), hR⟩ 0)
  change (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 =
    isometryLinearPart (pmElem r₀ r₁ (-1)) !₂[(0 : ℝ), 1] 1 at heq
  rw [isometryLinearPart_pmElem_basis_one] at heq
  have h1 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
  have h2 : (!₂[(0 : ℝ), ((-1 : ℤˣ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = -1 := by simp
  rw [h1, h2] at heq
  norm_num at heq

/-- Sharpness check: infinitesimal rotation `fun x ↦ !₂[-x 1, x 0]` is not invariant under any
subgroup `H` containing a non-zero translation `pmElem a b 1` (`a ≠ 0 ∨ b ≠ 0`). -/
theorem not_mem_symRigidMotionSubmodule_rotation
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    {a b : ℤ} (hT : pmElem a b 1 ∈ H) (hab : a ≠ 0 ∨ b ≠ 0) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[-x 1, x 0]) ∉ symRigidMotionSubmodule H.subtype := by
  intro hw
  have heq := hw.2 ⟨pmElem a b 1, hT⟩ 0
  have hlin : isometryLinearPart (pmElem a b 1) = 1 :=
    (isometryLinearPart_pmElem_eq_one_iff a b 1).mpr rfl
  change (!₂[-(pmElem a b 1 0 1), pmElem a b 1 0 0] : EuclideanSpace ℝ (Fin 2)) =
    isometryLinearPart (pmElem a b 1) !₂[-(0 : EuclideanSpace ℝ (Fin 2)) 1,
      (0 : EuclideanSpace ℝ (Fin 2)) 0] at heq
  rw [hlin, LinearIsometryEquiv.coe_one, id_eq] at heq
  have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
  simp only [pmElem_apply_zero, pmElem_apply_one, PiLp.zero_apply, zero_add, mul_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero] at hc0 hc1
  rcases hab with ha | hb
  · exact ha (by exact_mod_cast hc1)
  · have hb0 : (b : ℝ) = 0 := neg_eq_zero.mp hc0
    exact hb (by exact_mod_cast hb0)

end PlanarTrivialFlexes

end Papers.arxiv_2502_14392
