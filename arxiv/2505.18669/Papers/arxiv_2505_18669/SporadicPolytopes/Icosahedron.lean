module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2505_18669.OptimalRatio
public import Papers.arxiv_2505_18669.SporadicPolytopes.Helpers

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Extreme

/-!
# Regular Icosahedron in `ℝ³` and Section 6 Thomas (2005) Application

Complete, axiom-free formalization under standard Lean axioms of the regular icosahedron in
`EuclideanSpace ℝ (Fin 3)` (Tarmet, Section 4.1 & Table 2): vertex and half-space descriptions,
polar duality with the dodecahedron vertex set, full flag-transitivity (`Convex.IsRegularPolytope`),
edge length `2`, parallel diameter `2 * φ`, optimal ratio `φ⁻¹`, and the Section 6 Thomas (2005)
interior-overlap result at `r = 1 / 2`.

## Main declarations

- **Vertex sets and polytope**: `icoVerts`, `icoVerts_def`, `icosahedron`, `icosahedron_def`,
  `dodecaTypeB`, `dodecaTypeB_def`, `dodecaVerts`, `dodecaVerts_def`, `mem_dodecaVerts_iff`,
  `norm_mem_icoVerts`, `norm_mem_dodecaVerts`.
- **Half-space, regularity, and polarity**: `icosahedron_eq_halfspace`, `isPolytope_icosahedron`,
  `isFullDimensional_icosahedron`, `zero_mem_interior_icosahedron`, `extremePoints_icosahedron`,
  `hasCentroidAtOrigin_icosahedron`, `icosahedron_polar_dodecaVerts`,
  `isRegularPolytope_icosahedron`.
- **Invariants and Section 6**: `isEdge_icosahedron_base`, `edgeLength_icosahedron`,
  `deltaParallel_icosahedron`, `optimalRatioFormula_icosahedron`, `isOptimalRatio_icosahedron`,
  `isOptimalRatio_icosahedron_iff`, `half_lt_optimalRatio_icosahedron`,
  `not_noInteriorOverlap_icosahedron_half`.

## Source correspondence

Corresponds to `main.tex`:
- Section 4.1 (lines 433–448): coordinate realization and $\delta_\parallel, r_{\mathrm{opt}}$ of
  the regular icosahedron.
- Section 5 (Table 2, line 484): regular icosahedron invariants.
- Section 6 (lines 527–543): Thomas (2005) on the icosahedron at $r = 1/2$.
-/

@[expose] public section

open Set TopologicalSpace Metric
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_18669

private noncomputable abbrev φ : ℝ := Real.goldenRatio

private lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
private lemma phi_pos : 0 < φ := Real.goldenRatio_pos
private lemma one_lt_phi : 1 < φ := Real.one_lt_goldenRatio
private lemma phi_lt_two : φ < 2 := Real.goldenRatio_lt_two
private lemma phi_inv_eq : φ⁻¹ = φ - 1 := by
  have h := Real.inv_goldenRatio; have h2 := Real.goldenRatio_add_goldenConj; linarith
private lemma phi_inv_sq : φ⁻¹ ^ 2 = 2 - φ := by rw [phi_inv_eq]; nlinarith [phi_sq]

private lemma rot5_left_aux (p : ℝ) (hp : p ^ 2 = p + 1) (a b c : ℝ) :
    ((p - 1) * (((p - 1) * a - b + p * c) / 2) + ((a + p * b + (p - 1) * c) / 2) -
      p * ((-p * a + (p - 1) * b + c) / 2)) / 2 = a ∧
    (-(((p - 1) * a - b + p * c) / 2) + p * ((a + p * b + (p - 1) * c) / 2) +
      (p - 1) * ((-p * a + (p - 1) * b + c) / 2)) / 2 = b ∧
    (p * (((p - 1) * a - b + p * c) / 2) + (p - 1) * ((a + p * b + (p - 1) * c) / 2) +
      ((-p * a + (p - 1) * b + c) / 2)) / 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; rw [hp]; ring)

private lemma rot5_right_aux (p : ℝ) (hp : p ^ 2 = p + 1) (a b c : ℝ) :
    ((p - 1) * (((p - 1) * a + b - p * c) / 2) - ((-a + p * b + (p - 1) * c) / 2) +
      p * ((p * a + (p - 1) * b + c) / 2)) / 2 = a ∧
    ((((p - 1) * a + b - p * c) / 2) + p * ((-a + p * b + (p - 1) * c) / 2) +
      (p - 1) * ((p * a + (p - 1) * b + c) / 2)) / 2 = b ∧
    (-p * (((p - 1) * a + b - p * c) / 2) + (p - 1) * ((-a + p * b + (p - 1) * c) / 2) +
      ((p * a + (p - 1) * b + c) / 2)) / 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; rw [hp]; ring)

private lemma rot5_norm_aux (p : ℝ) (hp : p ^ 2 = p + 1) (a b c : ℝ) :
    (((p - 1) * a - b + p * c) / 2) ^ 2 + ((a + p * b + (p - 1) * c) / 2) ^ 2 +
      ((-p * a + (p - 1) * b + c) / 2) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  ring_nf; rw [hp]; ring

private lemma ico_comb_aux (p y₀ y₁ y₂ : ℝ) (hp : p ≠ 0) :
    y₁ * p + (-(p ^ 2 * y₁ + y₂ - p * y₀) / p ^ 2) * p + y₂ / p = y₀ := by
  field_simp; ring

private lemma ico_comb_symm (p x₀ x₁ x₂ : ℝ) (hp : p ^ 2 = p + 1) (hp1 : p + 1 ≠ 0) :
    (p ^ 2 * x₂ + x₀ - p * x₁) / (2 * (p + 1)) +
      (p ^ 2 * x₀ + x₁ - p * x₂) / (2 * (p + 1)) * p = x₀ := by
  field_simp [hp1]
  have hp3 : p ^ 3 = p ^ 2 + p := by linear_combination p * hp
  ring_nf; rw [hp3, hp]; ring

private lemma ico_comb_sum (p y₀ y₁ y₂ : ℝ) (hp0 : p ≠ 0) :
    p ^ 2 * (y₁ + -(p ^ 2 * y₁ + y₂ - p * y₀) / p ^ 2 + y₂ / p) = p * y₀ + (p - 1) * y₂ := by
  field_simp [hp0]; ring

private noncomputable def icoVert (k : Fin 3) (b₁ b₂ : Bool) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | ⟨0, _⟩ => spVec3 0 (spSgn b₁ * φ) (spSgn b₂)
  | ⟨1, _⟩ => spVec3 (spSgn b₂) 0 (spSgn b₁ * φ)
  | ⟨2, _⟩ => spVec3 (spSgn b₁ * φ) (spSgn b₂) 0

/-- The 12 vertices `(0, ±φ, ±1)`, `(±1, 0, ±φ)`, `(±φ, ±1, 0)` of the regular icosahedron. -/
noncomputable def icoVerts : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image fun p : Fin 3 × Bool × Bool ↦
    let s₁ : ℝ := if p.2.1 then 1 else -1
    let s₂ : ℝ := if p.2.2 then 1 else -1
    WithLp.toLp 2 fun i : Fin 3 ↦ match p.1 with
      | ⟨0, _⟩ => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s₁ * Real.goldenRatio | ⟨2, _⟩ => s₂
      | ⟨1, _⟩ => match i with | ⟨0, _⟩ => s₂ | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s₁ * Real.goldenRatio
      | ⟨2, _⟩ => match i with | ⟨0, _⟩ => s₁ * Real.goldenRatio | ⟨1, _⟩ => s₂ | ⟨2, _⟩ => 0

/-- Definitional unfolding of `icoVerts`. -/
theorem icoVerts_def : icoVerts = Finset.univ.image fun p : Fin 3 × Bool × Bool ↦
    let s₁ : ℝ := if p.2.1 then 1 else -1
    let s₂ : ℝ := if p.2.2 then 1 else -1
    WithLp.toLp 2 fun i : Fin 3 ↦ match p.1 with
      | ⟨0, _⟩ => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s₁ * Real.goldenRatio | ⟨2, _⟩ => s₂
      | ⟨1, _⟩ => match i with | ⟨0, _⟩ => s₂ | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s₁ * Real.goldenRatio
      | ⟨2, _⟩ => match i with | ⟨0, _⟩ => s₁ * Real.goldenRatio | ⟨1, _⟩ => s₂ | ⟨2, _⟩ => 0 :=
  rfl

private lemma mem_icoVerts_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ icoVerts ↔ ∃ k : Fin 3, ∃ b₁ b₂ : Bool, v = icoVert k b₁ b₂ := by
  simp only [icoVerts, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨k, b₁, b₂, h⟩; refine ⟨k, b₁, b₂, h.symm.trans ?_⟩
    fin_cases k <;> rfl
  · rintro ⟨k, b₁, b₂, rfl⟩; refine ⟨k, b₁, b₂, ?_⟩
    fin_cases k <;> rfl

/-- The regular icosahedron in `EuclideanSpace ℝ (Fin 3)` as the convex hull of its 12 vertices. -/
noncomputable def icosahedron : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (icoVerts : Set _)

/-- Definitional unfolding of `icosahedron`. -/
theorem icosahedron_def : icosahedron = convexHull ℝ (icoVerts : Set _) := rfl

/-- Cyclic-permutation family of the 12 non-cube vertices of the regular dodecahedron. -/
noncomputable def dodecaTypeB (k : Fin 3) (b₁ b₂ : Bool) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | ⟨0, _⟩ => spVec3 0 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio)
  | ⟨1, _⟩ => spVec3 (spSgn b₂ * Real.goldenRatio) 0 (spSgn b₁ * Real.goldenRatio⁻¹)
  | ⟨2, _⟩ => spVec3 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio) 0

/-- Definitional unfolding of `dodecaTypeB`. -/
theorem dodecaTypeB_def (k : Fin 3) (b₁ b₂ : Bool) :
    dodecaTypeB k b₁ b₂ = match k with
      | ⟨0, _⟩ => spVec3 0 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio)
      | ⟨1, _⟩ => spVec3 (spSgn b₂ * Real.goldenRatio) 0 (spSgn b₁ * Real.goldenRatio⁻¹)
      | ⟨2, _⟩ => spVec3 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio) 0 :=
  rfl

@[simp] lemma dodecaTypeB_zero (b₁ b₂ : Bool) :
    dodecaTypeB 0 b₁ b₂ = spVec3 0 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio) :=
  rfl

@[simp] lemma dodecaTypeB_one (b₁ b₂ : Bool) :
    dodecaTypeB 1 b₁ b₂ = spVec3 (spSgn b₂ * Real.goldenRatio) 0 (spSgn b₁ * Real.goldenRatio⁻¹) :=
  rfl

@[simp] lemma dodecaTypeB_two (b₁ b₂ : Bool) :
    dodecaTypeB 2 b₁ b₂ = spVec3 (spSgn b₁ * Real.goldenRatio⁻¹) (spSgn b₂ * Real.goldenRatio) 0 :=
  rfl

/-- The 20 vertices `(±1, ±1, ±1)`, `(0, ±φ⁻¹, ±φ)`, `(±φ, 0, ±φ⁻¹)`, `(±φ⁻¹, ±φ, 0)`
of the dual regular dodecahedron. -/
noncomputable def dodecaVerts : Finset (EuclideanSpace ℝ (Fin 3)) :=
  (Finset.univ.image fun b : Bool × Bool × Bool ↦
    WithLp.toLp 2 fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => if b.1 then 1 else -1
      | ⟨1, _⟩ => if b.2.1 then 1 else -1
      | ⟨2, _⟩ => if b.2.2 then 1 else -1) ∪
  (Finset.univ.image fun p : Fin 3 × Bool × Bool ↦
    let s₁ : ℝ := if p.2.1 then 1 else -1
    let s₂ : ℝ := if p.2.2 then 1 else -1
    WithLp.toLp 2 fun i : Fin 3 ↦ match p.1 with
      | ⟨0, _⟩ => match i with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s₁ * Real.goldenRatio⁻¹ | ⟨2, _⟩ => s₂ * Real.goldenRatio
      | ⟨1, _⟩ => match i with
        | ⟨0, _⟩ => s₂ * Real.goldenRatio | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s₁ * Real.goldenRatio⁻¹
      | ⟨2, _⟩ => match i with
        | ⟨0, _⟩ => s₁ * Real.goldenRatio⁻¹ | ⟨1, _⟩ => s₂ * Real.goldenRatio | ⟨2, _⟩ => 0)

/-- Definitional unfolding of `dodecaVerts`. -/
theorem dodecaVerts_def : dodecaVerts =
    (Finset.univ.image fun b : Bool × Bool × Bool ↦
      WithLp.toLp 2 fun i : Fin 3 ↦ match i with
        | ⟨0, _⟩ => if b.1 then 1 else -1
        | ⟨1, _⟩ => if b.2.1 then 1 else -1
        | ⟨2, _⟩ => if b.2.2 then 1 else -1) ∪
    (Finset.univ.image fun p : Fin 3 × Bool × Bool ↦
      let s₁ : ℝ := if p.2.1 then 1 else -1
      let s₂ : ℝ := if p.2.2 then 1 else -1
      WithLp.toLp 2 fun i : Fin 3 ↦ match p.1 with
        | ⟨0, _⟩ => match i with
          | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s₁ * Real.goldenRatio⁻¹ | ⟨2, _⟩ => s₂ * Real.goldenRatio
        | ⟨1, _⟩ => match i with
          | ⟨0, _⟩ => s₂ * Real.goldenRatio | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s₁ * Real.goldenRatio⁻¹
        | ⟨2, _⟩ => match i with
          | ⟨0, _⟩ => s₁ * Real.goldenRatio⁻¹ | ⟨1, _⟩ => s₂ * Real.goldenRatio | ⟨2, _⟩ => 0) :=
  rfl

/-- Membership characterization for `dodecaVerts`. -/
theorem mem_dodecaVerts_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ dodecaVerts ↔
      (∃ b₀ b₁ b₂ : Bool, u = spVec3 (spSgn b₀) (spSgn b₁) (spSgn b₂)) ∨
        (∃ k : Fin 3, ∃ b₁ b₂ : Bool, u = dodecaTypeB k b₁ b₂) := by
  simp only [dodecaVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro (⟨b₀, b₁, b₂, h⟩ | ⟨k, b₁, b₂, h⟩)
    · exact Or.inl ⟨b₀, b₁, b₂, h.symm⟩
    · refine Or.inr ⟨k, b₁, b₂, h.symm.trans ?_⟩; fin_cases k <;> rfl
  · rintro (⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩)
    · exact Or.inl ⟨b₀, b₁, b₂, rfl⟩
    · refine Or.inr ⟨k, b₁, b₂, ?_⟩; fin_cases k <;> rfl

/-- Every vertex of `icoVerts` has Euclidean norm `√(Real.goldenRatio + 2)`. -/
theorem norm_mem_icoVerts {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ icoVerts) :
    ‖v‖ = √(Real.goldenRatio + 2) := by
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [phi_pos]),
    spE3NormSq]
  fin_cases k <;> simp [icoVert, mul_pow, spSgn_sq] <;> linarith [phi_sq]

/-- Every vertex of `dodecaVerts` has Euclidean norm `√3`. -/
theorem norm_mem_dodecaVerts {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ dodecaVerts) : ‖u‖ = √3 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num), spE3NormSq]
  rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · simp [spSgn_sq]; norm_num
  · have hsum : φ⁻¹ ^ 2 + φ ^ 2 = 3 := by linarith [phi_inv_sq, phi_sq]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;>
      simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0,
        spVec3_1, spVec3_2, mul_pow, spSgn_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, add_zero] <;> linarith

private lemma icoVerts_neg {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ icoVerts) : -v ∈ icoVerts := by
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  refine mem_icoVerts_iff.mpr ⟨k, !b₁, !b₂, ?_⟩
  ext i; fin_cases k <;> cases b₁ <;> cases b₂ <;> fin_cases i <;> simp [icoVert]

/-- `dodecaVerts` is closed under negation. -/
lemma dodecaVerts_neg {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ dodecaVerts) :
    -u ∈ dodecaVerts := by
  rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · refine mem_dodecaVerts_iff.mpr (Or.inl ⟨!b₀, !b₁, !b₂, ?_⟩)
    ext i; cases b₀ <;> cases b₁ <;> cases b₂ <;> fin_cases i <;> simp
  · refine mem_dodecaVerts_iff.mpr (Or.inr ⟨k, !b₁, !b₂, ?_⟩)
    ext i; fin_cases k <;> cases b₁ <;> cases b₂ <;> fin_cases i <;> simp

private lemma signFlip_mem_icoVerts (s : Fin 3 → Bool) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ icoVerts) : spSignFlip s v ∈ icoVerts := by
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  fin_cases k
  · exact mem_icoVerts_iff.mpr ⟨0, s 1 == b₁, s 2 == b₂, by
      ext i; fin_cases i <;> simp [icoVert, ← mul_assoc, spSgn_mul_spSgn]⟩
  · exact mem_icoVerts_iff.mpr ⟨1, s 2 == b₁, s 0 == b₂, by
      ext i; fin_cases i <;> simp [icoVert, ← mul_assoc, spSgn_mul_spSgn]⟩
  · exact mem_icoVerts_iff.mpr ⟨2, s 0 == b₁, s 1 == b₂, by
      ext i; fin_cases i <;> simp [icoVert, ← mul_assoc, spSgn_mul_spSgn]⟩

/-- `dodecaVerts` is closed under every coordinatewise sign flip. -/
lemma signFlip_mem_dodecaVerts (s : Fin 3 → Bool) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dodecaVerts) : spSignFlip s u ∈ dodecaVerts := by
  rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · exact mem_dodecaVerts_iff.mpr (Or.inl ⟨s 0 == b₀, s 1 == b₁, s 2 == b₂, by
      ext i; fin_cases i <;> simp [spSgn_mul_spSgn]⟩)
  · fin_cases k
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, s 1 == b₁, s 2 == b₂, by
        ext i; fin_cases i <;> simp [← mul_assoc, spSgn_mul_spSgn]⟩)
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨1, s 2 == b₁, s 0 == b₂, by
        ext i; fin_cases i <;> simp [← mul_assoc, spSgn_mul_spSgn]⟩)
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨2, s 0 == b₁, s 1 == b₂, by
        ext i; fin_cases i <;> simp [← mul_assoc, spSgn_mul_spSgn]⟩)

/-- Cyclic coordinate permutation `(0 1 2)` on `Fin 3`. -/
def spCycle3 : Equiv.Perm (Fin 3) where
  toFun i := match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
  invFun i := match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Action of `spCoordPerm spCycle3` on `spVec3`. -/
@[simp] lemma spCycle3_vec3 (a b c : ℝ) :
    spCoordPerm spCycle3 (spVec3 a b c) = spVec3 b c a := by
  ext i; fin_cases i <;> rfl

/-- Action of `spCoordPerm spCycle3.symm` on `spVec3`. -/
@[simp] lemma spCycle3_symm_vec3 (a b c : ℝ) :
    spCoordPerm spCycle3.symm (spVec3 a b c) = spVec3 c a b := by
  ext i; fin_cases i <;> rfl

private lemma cycle3_mem_icoVerts {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ icoVerts) :
    spCoordPerm spCycle3 v ∈ icoVerts := by
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  fin_cases k
  · exact mem_icoVerts_iff.mpr ⟨2, b₁, b₂, by simp [icoVert]⟩
  · exact mem_icoVerts_iff.mpr ⟨0, b₁, b₂, by simp [icoVert]⟩
  · exact mem_icoVerts_iff.mpr ⟨1, b₁, b₂, by simp [icoVert]⟩

private lemma cycle3_symm_mem_icoVerts {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ icoVerts) :
    spCoordPerm spCycle3.symm v ∈ icoVerts := by
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  fin_cases k
  · exact mem_icoVerts_iff.mpr ⟨1, b₁, b₂, by simp [icoVert]⟩
  · exact mem_icoVerts_iff.mpr ⟨2, b₁, b₂, by simp [icoVert]⟩
  · exact mem_icoVerts_iff.mpr ⟨0, b₁, b₂, by simp [icoVert]⟩

/-- `dodecaVerts` is invariant under the cyclic permutation `spCoordPerm spCycle3`. -/
lemma cycle3_mem_dodecaVerts {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ dodecaVerts) :
    spCoordPerm spCycle3 u ∈ dodecaVerts := by
  rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
  · exact mem_dodecaVerts_iff.mpr (Or.inl ⟨b₁, b₂, b₀, by simp⟩)
  · fin_cases k
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨2, b₁, b₂, by simp⟩)
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨0, b₁, b₂, by simp⟩)
    · exact mem_dodecaVerts_iff.mpr (Or.inr ⟨1, b₁, b₂, by simp⟩)

private noncomputable def rot5 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := spVec3 ((φ⁻¹ * x 0 - x 1 + φ * x 2) / 2)
    ((x 0 + φ * x 1 + φ⁻¹ * x 2) / 2) ((-φ * x 0 + φ⁻¹ * x 1 + x 2) / 2)
  invFun y := spVec3 ((φ⁻¹ * y 0 + y 1 - φ * y 2) / 2)
    ((-y 0 + φ * y 1 + φ⁻¹ * y 2) / 2) ((φ * y 0 + φ⁻¹ * y 1 + y 2) / 2)
  left_inv x := by
    have h := rot5_left_aux φ phi_sq (x 0) (x 1) (x 2)
    ext i; fin_cases i
    · simp only [spVec3_fin0]; rw [phi_inv_eq]; exact h.1
    · simp only [spVec3_fin1]; rw [phi_inv_eq]; exact h.2.1
    · simp only [spVec3_fin2]; rw [phi_inv_eq]; exact h.2.2
  right_inv y := by
    have h := rot5_right_aux φ phi_sq (y 0) (y 1) (y 2)
    ext i; fin_cases i
    · simp only [spVec3_fin0]; rw [phi_inv_eq]; exact h.1
    · simp only [spVec3_fin1]; rw [phi_inv_eq]; exact h.2.1
    · simp only [spVec3_fin2]; rw [phi_inv_eq]; exact h.2.2
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [spE3NormSq, phi_inv_eq]
    exact rot5_norm_aux φ phi_sq (x 0) (x 1) (x 2)

private lemma rot5_apply (x : EuclideanSpace ℝ (Fin 3)) :
    rot5 x = spVec3 ((φ⁻¹ * x 0 - x 1 + φ * x 2) / 2)
      ((x 0 + φ * x 1 + φ⁻¹ * x 2) / 2) ((-φ * x 0 + φ⁻¹ * x 1 + x 2) / 2) := rfl

private lemma rot5_mem_icoVerts {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ icoVerts) :
    rot5 v ∈ icoVerts := by
  have hpos : ∀ k : Fin 3, ∀ b₂ : Bool, rot5 (icoVert k true b₂) ∈ icoVerts := fun k b₂ ↦ by
    let tgt : Fin 3 → Bool → Fin 3 × Bool × Bool
      | ⟨0, _⟩, false => (2, false, true)
      | ⟨0, _⟩, true => (0, true, true)
      | ⟨1, _⟩, false => (1, true, true)
      | ⟨1, _⟩, true => (2, true, true)
      | ⟨2, _⟩, false => (1, false, true)
      | ⟨2, _⟩, true => (0, true, false)
    refine mem_icoVerts_iff.mpr ⟨(tgt k b₂).1, (tgt k b₂).2.1, (tgt k b₂).2.2, ?_⟩
    fin_cases k <;> cases b₂ <;>
      (ext i; fin_cases i <;>
        (dsimp only [tgt, icoVert]; rw [rot5_apply]
         simp only [spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0, spVec3_1, spVec3_2]
         repeat (first | rw [spSgn_true] | rw [spSgn_false] | rw [phi_inv_eq])
         first | (ring_nf; done) | (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring)))
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  cases b₁
  · have hneg : icoVert k false b₂ = -icoVert k true (!b₂) := by
      ext i; fin_cases k <;> cases b₂ <;> fin_cases i <;> simp [icoVert]
    rw [hneg, map_neg]; exact icoVerts_neg (hpos k (!b₂))
  · exact hpos k b₂

private lemma icosahedron_halfspace_forward {v u : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ icoVerts) (hu : u ∈ dodecaVerts) : ⟪v, u⟫ ≤ φ + 1 := by
  have h1 : ⟪v, u⟫ ≤ |v 0| * |u 0| + |v 1| * |u 1| + |v 2| * |u 2| := by
    rw [spE3Inner]
    have h0 := le_abs_self (v 0 * u 0); have h1 := le_abs_self (v 1 * u 1)
    have h2 := le_abs_self (v 2 * u 2); rw [abs_mul] at h0 h1 h2; linarith
  have hpos := phi_pos; have hinv := phi_inv_eq; have hsq := phi_sq
  have hphi_abs : |φ| = φ := abs_of_pos hpos
  have hinv_abs : |φ⁻¹| = φ⁻¹ := abs_of_pos (inv_pos.mpr hpos)
  have habs_v : (|v 0| = 0 ∧ |v 1| = φ ∧ |v 2| = 1) ∨
      (|v 0| = 1 ∧ |v 1| = 0 ∧ |v 2| = φ) ∨ (|v 0| = φ ∧ |v 1| = 1 ∧ |v 2| = 0) := by
    obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> cases b₁ <;> cases b₂ <;>
      simp only [icoVert, spVec3_0, spVec3_1, spVec3_2, abs_zero, abs_mul, spSgn_abs, one_mul,
        hphi_abs, true_and] <;> tauto
  have habs_u : (|u 0| = 1 ∧ |u 1| = 1 ∧ |u 2| = 1) ∨
      (|u 0| = 0 ∧ |u 1| = φ⁻¹ ∧ |u 2| = φ) ∨ (|u 0| = φ ∧ |u 1| = 0 ∧ |u 2| = φ⁻¹) ∨
      (|u 0| = φ⁻¹ ∧ |u 1| = φ ∧ |u 2| = 0) := by
    rcases mem_dodecaVerts_iff.mp hu with ⟨b₀, b₁, b₂, rfl⟩ | ⟨k, b₁, b₂, rfl⟩
    · left; cases b₀ <;> cases b₁ <;> cases b₂ <;> simp
    · right
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · left; simp only [dodecaTypeB_zero, spVec3_0, spVec3_1, spVec3_2, abs_zero, abs_mul,
          spSgn_abs, one_mul, hinv_abs, hphi_abs, and_self]
      · right; left; simp only [dodecaTypeB_one, spVec3_0, spVec3_1, spVec3_2, abs_zero, abs_mul,
          spSgn_abs, one_mul, hinv_abs, hphi_abs, and_self]
      · right; right; simp only [dodecaTypeB_two, spVec3_0, spVec3_1, spVec3_2, abs_zero, abs_mul,
          spSgn_abs, one_mul, hinv_abs, hphi_abs, and_self]
  have hphi_mul_inv : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have hphi_mul_phi : φ * φ = φ + 1 := by rw [← sq, hsq]
  rcases habs_v with ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩ <;>
    rcases habs_u with ⟨hu0, hu1, hu2⟩ | ⟨hu0, hu1, hu2⟩ | ⟨hu0, hu1, hu2⟩ | ⟨hu0, hu1, hu2⟩ <;>
    (rw [hv0, hv1, hv2, hu0, hu1, hu2] at h1
     simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, hphi_mul_inv,
       hphi_mul_phi] at h1
     linarith)

private lemma zero_mem_icosahedron : (0 : EuclideanSpace ℝ (Fin 3)) ∈ icosahedron :=
  spZero_mem_convexHull_of_neg_mem ⟨icoVert 0 true true, mem_icoVerts_iff.mpr ⟨0, true, true, rfl⟩⟩
    fun _ ↦ icoVerts_neg

private lemma basis_mem_icosahedron (i : Fin 3) :
    φ • EuclideanSpace.single i 1 ∈ icosahedron := by
  have hmid (k : Fin 3) (h : φ • EuclideanSpace.single i 1 =
      (1 / 2 : ℝ) • icoVert k true true + (1 / 2 : ℝ) • icoVert k true false) :
      φ • EuclideanSpace.single i 1 ∈ icosahedron :=
    h ▸ (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨k, true, true, rfl⟩))
      (subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨k, true, false, rfl⟩))
      (by norm_num) (by norm_num) (by norm_num)
  fin_cases i
  · exact hmid 2 (by ext j; fin_cases j <;> simp [icoVert]; ring)
  · exact hmid 0 (by ext j; fin_cases j <;> simp [icoVert]; ring)
  · exact hmid 1 (by ext j; fin_cases j <;> simp [icoVert]; ring)

private lemma icosahedron_halfspace_nonneg {x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hx2 : 0 ≤ x 2)
    (hle : ∀ u ∈ dodecaVerts, ⟪x, u⟫ ≤ φ + 1) : x ∈ icosahedron := by
  let v₁ := icoVert 0 true true
  let v₂ := icoVert 1 true true
  let v₃ := icoVert 2 true true
  have hv₁ : v₁ ∈ icosahedron := subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨0, true, true, rfl⟩)
  have hv₂ : v₂ ∈ icosahedron := subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩)
  have hv₃ : v₃ ∈ icosahedron := subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨2, true, true, rfl⟩)
  have h0P : (0 : EuclideanSpace ℝ (Fin 3)) ∈ icosahedron := zero_mem_icosahedron
  have hm₁ : spVec3 φ 0 0 ∈ icosahedron := by
    rw [show spVec3 φ 0 0 = φ • EuclideanSpace.single (0 : Fin 3) 1 by
      ext j; fin_cases j <;> simp]
    exact basis_mem_icosahedron 0
  have case_L1_neg : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ y 1 → 0 ≤ y 2 →
      φ ^ 2 * y 1 + y 2 - φ * y 0 < 0 → (∀ u ∈ dodecaVerts, ⟪y, u⟫ ≤ φ + 1) →
      y ∈ icosahedron := by
    intro y hy1 hy2 hL1 hyle
    have hdot := hyle (dodecaTypeB 1 true true)
      (mem_dodecaVerts_iff.mpr (Or.inr ⟨1, true, true, rfl⟩))
    rw [spE3Inner] at hdot
    simp only [dodecaTypeB_one, spSgn_true, one_mul, spVec3_0, spVec3_1, spVec3_2] at hdot
    let t₃ : ℝ := y 1
    let a : ℝ := -(φ ^ 2 * y 1 + y 2 - φ * y 0) / φ ^ 2
    let b : ℝ := y 2 / φ
    have hphi2_pos : 0 < φ ^ 2 := sq_pos_of_pos phi_pos
    have ha : 0 ≤ a := div_nonneg (by linarith) hphi2_pos.le
    have hb : 0 ≤ b := div_nonneg hy2 phi_pos.le
    have hsum : t₃ + a + b ≤ 1 := by
      have hmul : φ ^ 2 * (t₃ + a + b) = φ * y 0 + φ⁻¹ * y 2 := by
        rw [phi_inv_eq]; exact ico_comb_sum φ (y 0) (y 1) (y 2) phi_pos.ne'
      have hle_phi2 : φ * y 0 + φ⁻¹ * y 2 ≤ φ ^ 2 := by linarith [phi_sq]
      nlinarith
    have hy_eq : (1 - (t₃ + a + b)) • (0 : EuclideanSpace ℝ (Fin 3)) +
        t₃ • v₃ + a • spVec3 φ 0 0 + b • v₂ = y := by
      ext i; fin_cases i <;>
        (dsimp only [v₃, v₂, icoVert]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply, spSgn_true, spVec3_fin0, spVec3_fin1, spVec3_fin2, mul_zero, zero_add,
          add_zero, one_mul, mul_one])
      · exact ico_comb_aux φ (y 0) (y 1) (y 2) phi_pos.ne'
      · rfl
      · exact div_mul_cancel₀ (y 2) phi_pos.ne'
    rw [← hy_eq]
    exact spConvex_combo4 (convex_convexHull ℝ _) h0P hv₃ hm₁ hv₂ (by linarith) hy1 ha hb (by ring)
  have hperm_step : ∀ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v ∈ icoVerts, g v ∈ icoVerts) → (∀ u ∈ dodecaVerts, g u ∈ dodecaVerts) →
      ∀ y : EuclideanSpace ℝ (Fin 3), g y ∈ icosahedron → y ∈ icosahedron := by
    intro g hgV _ y hgy
    have himg : (g : _ → _) '' icosahedron = icosahedron :=
      spLinearIsometryEquiv_image_convexHull g icoVerts hgV
    obtain ⟨z, hz, hzy⟩ := (himg.symm ▸ hgy : g y ∈ (g : _ → _) '' icosahedron)
    exact (g.injective hzy) ▸ hz
  have hle_perm : ∀ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ u ∈ dodecaVerts, g u ∈ dodecaVerts) →
      ∀ u ∈ dodecaVerts, ⟪g x, u⟫ ≤ φ + 1 := by
    intro g hgU u hu
    have hu' : g.symm u ∈ dodecaVerts := by
      have hU : (g : _ → _) '' (dodecaVerts : Set _) = dodecaVerts := by
        classical
        have hfin : dodecaVerts.image g = dodecaVerts := Finset.eq_of_subset_of_card_le
          (fun w hw ↦ by rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩; exact hgU z hz)
          (by rw [Finset.card_image_of_injective _ g.injective])
        rw [← Finset.coe_image, hfin]
      rcases (hU.symm ▸ hu : u ∈ (g : _ → _) '' (dodecaVerts : Set _)) with ⟨w, hw, rfl⟩
      simpa using hw
    conv_lhs => rw [← g.apply_symm_apply u]
    rw [g.inner_map_map]
    exact hle (g.symm u) hu'
  by_cases hL1 : φ ^ 2 * x 1 + x 2 - φ * x 0 < 0
  · exact case_L1_neg x hx1 hx2 hL1 hle
  · by_cases hL2 : φ ^ 2 * x 2 + x 0 - φ * x 1 < 0
    · refine hperm_step (spCoordPerm spCycle3) (fun _ ↦ cycle3_mem_icoVerts)
        (fun _ ↦ cycle3_mem_dodecaVerts) x ?_
      exact case_L1_neg (spCoordPerm spCycle3 x) hx2 hx0 hL2
        (hle_perm (spCoordPerm spCycle3) (fun _ ↦ cycle3_mem_dodecaVerts))
    · by_cases hL0 : φ ^ 2 * x 0 + x 1 - φ * x 2 < 0
      · have hc3_symm_d : ∀ u ∈ dodecaVerts, spCoordPerm spCycle3.symm u ∈ dodecaVerts := by
          intro u hu
          have h2 : spCoordPerm spCycle3.symm u =
              spCoordPerm spCycle3 (spCoordPerm spCycle3 u) := by
            ext i; fin_cases i <;> rfl
          rw [h2]; exact cycle3_mem_dodecaVerts (cycle3_mem_dodecaVerts hu)
        refine hperm_step (spCoordPerm spCycle3.symm)
          (fun _ ↦ cycle3_symm_mem_icoVerts) hc3_symm_d x ?_
        exact case_L1_neg (spCoordPerm spCycle3.symm x) hx0 hx1 hL0
          (hle_perm (spCoordPerm spCycle3.symm) hc3_symm_d)
      · push Not at hL0 hL1 hL2
        let denom : ℝ := 2 * (φ + 1)
        have hden_pos : 0 < denom := by positivity [phi_pos]
        let c₁ : ℝ := (φ ^ 2 * x 1 + x 2 - φ * x 0) / denom
        let c₂ : ℝ := (φ ^ 2 * x 2 + x 0 - φ * x 1) / denom
        let c₃ : ℝ := (φ ^ 2 * x 0 + x 1 - φ * x 2) / denom
        have hdot1 : ⟪x, spVec3 1 1 1⟫ ≤ φ + 1 := hle (spVec3 1 1 1)
          (mem_dodecaVerts_iff.mpr (Or.inl ⟨true, true, true, rfl⟩))
        rw [spE3Inner] at hdot1
        simp only [spVec3_0, spVec3_1, spVec3_2, mul_one] at hdot1
        have hsum : c₁ + c₂ + c₃ ≤ 1 := by
          have hcalc : c₁ + c₂ + c₃ = (x 0 + x 1 + x 2) / (φ + 1) := by
            dsimp only [c₁, c₂, c₃, denom]; rw [phi_sq]; field_simp [hden_pos.ne']; ring
          rw [hcalc, div_le_one (by linarith [phi_pos])]
          exact hdot1
        have hx_eq : (1 - (c₁ + c₂ + c₃)) • (0 : EuclideanSpace ℝ (Fin 3)) +
            c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = x := by
          ext i; fin_cases i <;>
            (dsimp only [v₁, v₂, v₃, icoVert]; simp only [PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.zero_apply, spSgn_true, spVec3_fin0, spVec3_fin1, spVec3_fin2,
              mul_zero, zero_add, add_zero, one_mul, mul_one])
          · exact ico_comb_symm φ (x 0) (x 1) (x 2) phi_sq (by linarith [phi_pos])
          · rw [add_comm]; exact ico_comb_symm φ (x 1) (x 2) (x 0) phi_sq (by linarith [phi_pos])
          · exact ico_comb_symm φ (x 2) (x 0) (x 1) phi_sq (by linarith [phi_pos])
        rw [← hx_eq]
        exact spConvex_combo4 (convex_convexHull ℝ _) h0P hv₁ hv₂ hv₃ (by linarith)
          (div_nonneg hL1 hden_pos.le) (div_nonneg hL2 hden_pos.le)
          (div_nonneg hL0 hden_pos.le) (by ring)

/-- Half-space characterization of the regular icosahedron:
`icosahedron = {x | ∀ u ∈ dodecaVerts, ⟪x, u⟫ ≤ Real.goldenRatio + 1}`. -/
theorem icosahedron_eq_halfspace : icosahedron =
    {x : EuclideanSpace ℝ (Fin 3) | ∀ u ∈ dodecaVerts, ⟪x, u⟫ ≤ Real.goldenRatio + 1} := by
  refine Subset.antisymm ?_ ?_
  · have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | ∀ u ∈ dodecaVerts, ⟪x, u⟫ ≤ φ + 1} := by
      intro x hx y hy a b ha hb hab u hu
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
      calc a * ⟪x, u⟫ + b * ⟪y, u⟫ ≤ a * (φ + 1) + b * (φ + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
              (mul_le_mul_of_nonneg_left (hy u hu) hb)
        _ = φ + 1 := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun v hv u hu ↦ icosahedron_halfspace_forward (Finset.mem_coe.mp hv) hu)
      hconv
  · intro x hx
    let s : Fin 3 → Bool := fun i ↦ decide (0 ≤ x i)
    let g := spSignFlip s
    have hgx_nn (i : Fin 3) : 0 ≤ g x i := by
      change 0 ≤ spSgn (decide (0 ≤ x i)) * x i
      by_cases hi : 0 ≤ x i <;> simp [hi]; linarith
    have hgx_le : ∀ u ∈ dodecaVerts, ⟪g x, u⟫ ≤ φ + 1 := fun u hu ↦ by
      have hgu : g u ∈ dodecaVerts := signFlip_mem_dodecaVerts s hu
      have hin : ⟪g x, u⟫ = ⟪x, g u⟫ := by
        rw [← g.inner_map_map x (g u)]
        congr 1; exact (g.left_inv u).symm
      exact hin ▸ hx (g u) hgu
    have hgx_ico : g x ∈ icosahedron :=
      icosahedron_halfspace_nonneg (hgx_nn 0) (hgx_nn 1) (hgx_nn 2) hgx_le
    have himg : (g : _ → _) '' icosahedron = icosahedron :=
      spLinearIsometryEquiv_image_convexHull g icoVerts (fun _ ↦ signFlip_mem_icoVerts s)
    have hmem : g (g x) ∈ icosahedron := himg ▸ mem_image_of_mem g hgx_ico
    rwa [show g (g x) = x from g.left_inv x] at hmem

/-- `icosahedron` is a convex polytope. -/
theorem isPolytope_icosahedron : Convex.IsPolytope icosahedron := ⟨icoVerts, rfl⟩

/-- `icosahedron` is full-dimensional in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isFullDimensional_icosahedron : Convex.IsFullDimensional icosahedron :=
  spIsFullDimensional_of_basis_mem zero_mem_icosahedron phi_pos.ne' basis_mem_icosahedron

/-- The origin lies in the interior of `icosahedron`. -/
theorem zero_mem_interior_icosahedron : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior icosahedron :=
  spZero_mem_interior_of_neg_mem isPolytope_icosahedron isFullDimensional_icosahedron <| by
    have heq := spLinearIsometryEquiv_image_convexHull (spSignFlip (fun _ ↦ false)) icoVerts
      (fun _ ↦ signFlip_mem_icoVerts _)
    have himg : (spSignFlip (fun _ : Fin 3 ↦ false) : _ → _) '' icosahedron = -icosahedron := by
      ext y; simp only [mem_image, mem_neg]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hneg : -(spSignFlip (fun _ : Fin 3 ↦ false) z) = z := by ext i; simp
        rwa [hneg]
      · intro hy; refine ⟨-y, hy, ?_⟩; ext i; simp
    rw [← himg]; exact heq

/-- The extreme points of `icosahedron` are precisely `icoVerts`. -/
theorem extremePoints_icosahedron : icosahedron.extremePoints ℝ = (icoVerts : Set _) :=
  spExtremePoints_convexHull_of_norm_eq (Real.sqrt_pos.mpr (by linarith [phi_pos]))
    fun _ ↦ norm_mem_icoVerts

/-- The vertex centroid of `icosahedron` lies at the origin. -/
theorem hasCentroidAtOrigin_icosahedron : Convex.HasCentroidAtOrigin icosahedron :=
  spHasCentroidAtOrigin_of_neg_mem
    ⟨icoVert 0 true true, mem_icoVerts_iff.mpr ⟨0, true, true, rfl⟩⟩
    extremePoints_icosahedron fun _ ↦ icoVerts_neg

/-- Polar duality relation `icosahedron = (φ + 1) • (convexHull dodecaVerts)°` and
`convexHull dodecaVerts = (φ + 1) • icosahedron°`. -/
theorem icosahedron_polar_dodecaVerts :
    icosahedron = (Real.goldenRatio + 1) •
      InnerProductSpace.oneSidedPolar (convexHull ℝ (dodecaVerts : Set _)) ∧
    convexHull ℝ (dodecaVerts : Set _) =
      (Real.goldenRatio + 1) • InnerProductSpace.oneSidedPolar icosahedron :=
  spPolar_duality_of_halfspace (by linarith [phi_pos])
    (spZero_mem_convexHull_of_neg_mem
      ⟨spVec3 1 1 1, mem_dodecaVerts_iff.mpr (Or.inl ⟨true, true, true, rfl⟩)⟩
      fun _ ↦ dodecaVerts_neg) icosahedron_eq_halfspace

/-- The regular icosahedron is a regular polytope (`Convex.IsRegularPolytope icosahedron`). -/
theorem isRegularPolytope_icosahedron : Convex.IsRegularPolytope icosahedron := by
  let a₀ := icoVert 0 true true
  let b₀ := icoVert 1 true true
  let c₀ := icoVert 2 true true
  let u₀ := spVec3 1 1 1
  let H₀ := {x ∈ icosahedron | ⟪x, u₀⟫ = φ + 1}
  let F₀ : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) := ![{a₀}, segment ℝ a₀ b₀, H₀, icosahedron]
  let C₀ : Set (Set (EuclideanSpace ℝ (Fin 3))) := insert ∅ (Set.range F₀)
  refine spIsRegularPolytope_of_orbit_base_flag isPolytope_icosahedron
    isFullDimensional_icosahedron C₀ fun C hC ↦ ?_
  let e := Convex.flagEquivGradedFlagOfFinrank isPolytope_icosahedron isFullDimensional_icosahedron
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let F := (e ⟨C, hC⟩).1
  have hF := (e ⟨C, hC⟩).2
  have hC_eq : C = insert ∅ (Set.range F) := by
    have hsymm := Convex.flagEquivGradedFlagOfFinrank_symm_apply isPolytope_icosahedron
      isFullDimensional_icosahedron (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (e ⟨C, hC⟩)
    rw [e.symm_apply_apply] at hsymm
    exact hsymm
  have hdim3 : Convex.affineDim icosahedron = 3 := by
    rw [isFullDimensional_icosahedron.affineDim_eq, finrank_euclideanSpace_fin]
  have hF2_fac : Convex.IsFacet icosahedron (F 2) :=
    (Convex.isFacet_iff_isKFace_sub_one (P := icosahedron) (Q := F 2) (by omega)).mpr
      (by simpa [hdim3] using hF.isKFace 2)
  have hdod_ext : (convexHull ℝ (dodecaVerts : Set (EuclideanSpace ℝ (Fin 3)))).extremePoints ℝ =
      (dodecaVerts : Set _) :=
    spExtremePoints_convexHull_of_norm_eq (Real.sqrt_pos.mpr (by norm_num))
      fun _ ↦ norm_mem_dodecaVerts
  obtain ⟨u, hu_d, hu_eq⟩ := spFacet_eq_inter_dualVert_of_halfspace (by linarith [phi_pos])
    isPolytope_icosahedron zero_mem_interior_icosahedron hdod_ext
    icosahedron_polar_dodecaVerts.2 hF2_fac
  let s : Fin 3 → Bool := fun i ↦ decide (0 ≤ u i)
  let gs := spSignFlip s
  have hgs_u_nn (i : Fin 3) : 0 ≤ gs u i := by
    change 0 ≤ spSgn (decide (0 ≤ u i)) * u i
    by_cases hi : 0 ≤ u i <;> simp [hi]; linarith
  have hgs_u_mem : gs u ∈ dodecaVerts := signFlip_mem_dodecaVerts s hu_d
  have hgs_ico : (gs : _ → _) '' icosahedron = icosahedron :=
    spLinearIsometryEquiv_image_convexHull gs icoVerts (fun _ ↦ signFlip_mem_icoVerts s)
  obtain ⟨g₁, hg₁_ico, hg₁_u⟩ :
      ∃ g₁ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        (g₁ : _ → _) '' icosahedron = icosahedron ∧ g₁ u = u₀ := by
    rcases mem_dodecaVerts_iff.mp hgs_u_mem with ⟨b₀', b₁', b₂', hb⟩ | ⟨k, b₁', b₂', hk⟩
    · have hpos0 : 0 ≤ spSgn b₀' := by simpa [hb] using hgs_u_nn 0
      have hpos1 : 0 ≤ spSgn b₁' := by simpa [hb] using hgs_u_nn 1
      have hpos2 : 0 ≤ spSgn b₂' := by simpa [hb] using hgs_u_nn 2
      have hb0 : b₀' = true := by cases b₀' <;> norm_num at hpos0; rfl
      have hb1 : b₁' = true := by cases b₁' <;> norm_num at hpos1; rfl
      have hb2 : b₂' = true := by cases b₂' <;> norm_num at hpos2; rfl
      refine ⟨gs, hgs_ico, ?_⟩; rw [hb, hb0, hb1, hb2]; rfl
    · have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr phi_pos
      have hk_nn (j : Fin 3) : 0 ≤ dodecaTypeB k b₁' b₂' j := hk ▸ hgs_u_nn j
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      have hb1 : b₁' = true ∧ b₂' = true := by
        have h0 := hk_nn 0; have h1 := hk_nn 1; have h2 := hk_nn 2
        rcases hk_cases with rfl | rfl | rfl <;> cases b₁' <;> cases b₂' <;>
          simp only [dodecaTypeB_zero, dodecaTypeB_one, dodecaTypeB_two, spVec3_0, spVec3_1,
            spVec3_2, spSgn_true, spSgn_false, one_mul, neg_mul] at h0 h1 h2 <;>
          first | exact ⟨rfl, rfl⟩ | linarith [phi_pos, hinv_pos]
      rw [hb1.1, hb1.2] at hk
      have hrot5_u0 : rot5 (spVec3 0 φ⁻¹ φ) = u₀ := by
        ext i; fin_cases i <;>
          (rw [rot5_apply]; simp only [u₀, spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0,
            spVec3_1, spVec3_2]; rw [phi_inv_eq]; nlinarith [phi_sq])
      have hrot5_ico : (rot5 : _ → _) '' icosahedron = icosahedron :=
        spLinearIsometryEquiv_image_convexHull rot5 icoVerts (fun _ ↦ rot5_mem_icoVerts)
      have hc3_ico : (spCoordPerm spCycle3 : _ → _) '' icosahedron = icosahedron :=
        spLinearIsometryEquiv_image_convexHull _ icoVerts (fun _ ↦ cycle3_mem_icoVerts)
      have hc3s_ico : (spCoordPerm spCycle3.symm : _ → _) '' icosahedron = icosahedron :=
        spLinearIsometryEquiv_image_convexHull _ icoVerts (fun _ ↦ cycle3_symm_mem_icoVerts)
      rcases hk_cases with rfl | rfl | rfl
      · refine ⟨gs.trans rot5, ?_, ?_⟩
        · calc (⇑(gs.trans rot5) '' icosahedron) = ⇑rot5 '' (⇑gs '' icosahedron) := by ext y; simp
            _ = icosahedron := by rw [hgs_ico, hrot5_ico]
        · simpa [hk] using hrot5_u0
      · refine ⟨gs.trans ((spCoordPerm spCycle3).trans rot5), ?_, ?_⟩
        · calc (⇑(gs.trans ((spCoordPerm spCycle3).trans rot5)) '' icosahedron)
              = ⇑rot5 '' (⇑(spCoordPerm spCycle3) '' (⇑gs '' icosahedron)) := by ext y; simp
            _ = icosahedron := by rw [hgs_ico, hc3_ico, hrot5_ico]
        · simp only [LinearIsometryEquiv.trans_apply, hk, dodecaTypeB_one, spSgn_true, one_mul,
            spCycle3_vec3]; exact hrot5_u0
      · refine ⟨gs.trans ((spCoordPerm spCycle3.symm).trans rot5), ?_, ?_⟩
        · calc (⇑(gs.trans ((spCoordPerm spCycle3.symm).trans rot5)) '' icosahedron)
              = ⇑rot5 '' (⇑(spCoordPerm spCycle3.symm) '' (⇑gs '' icosahedron)) := by ext y; simp
            _ = icosahedron := by rw [hgs_ico, hc3s_ico, hrot5_ico]
        · simp only [LinearIsometryEquiv.trans_apply, hk, dodecaTypeB_two, spSgn_true, one_mul,
            spCycle3_symm_vec3]; exact hrot5_u0
  have hg₁_H : (g₁ : _ → _) '' F 2 = H₀ := by
    rw [hu_eq]; ext y; simp only [mem_image, mem_ofPred_eq, H₀]; constructor
    · rintro ⟨x, ⟨hxP, hxu⟩, rfl⟩
      exact ⟨hg₁_ico ▸ ⟨x, hxP, rfl⟩, by rw [← hg₁_u, g₁.inner_map_map, hxu]⟩
    · rintro ⟨hyP, hyu⟩
      have hxP : g₁.symm y ∈ icosahedron := by
        rcases (hg₁_ico ▸ hyP) with ⟨x, hx, rfl⟩; simpa using hx
      refine ⟨g₁.symm y, ⟨hxP, ?_⟩, g₁.apply_symm_apply y⟩
      rw [← g₁.inner_map_map (g₁.symm y) u, g₁.apply_symm_apply, hg₁_u, hyu]
  have hH₀_K : Convex.IsKFace icosahedron 2 H₀ := hg₁_H ▸
    spIsKFace_image_linearIsometryEquiv g₁ hg₁_ico (hF.isKFace 2)
  have hH₀_ext : icosahedron.extremePoints ℝ ∩ H₀ = {a₀, b₀, c₀} := by
    rw [extremePoints_icosahedron]
    ext v; simp only [mem_inter_iff, Finset.mem_coe, mem_ofPred_eq, H₀,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hv, -, hvu⟩
      obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
      rw [spE3Inner] at hvu
      fin_cases k <;> cases b₁ <;> cases b₂ <;>
        simp only [icoVert, u₀, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false, one_mul,
          neg_one_mul, mul_one, zero_add, add_zero] at hvu <;>
        first | (left; rfl) | (right; left; rfl) | (right; right; rfl) |
          linarith [one_lt_phi, phi_pos]
    · rintro (rfl | rfl | rfl)
      · exact ⟨mem_icoVerts_iff.mpr ⟨0, true, true, rfl⟩,
          subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨0, true, true, rfl⟩),
          by rw [spE3Inner]; simp only [a₀, icoVert, u₀, spVec3_0, spVec3_1, spVec3_2, spSgn_true,
            one_mul, mul_one, zero_add]⟩
      · exact ⟨mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩,
          subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩),
          by rw [spE3Inner]; simp only [b₀, icoVert, u₀, spVec3_0, spVec3_1, spVec3_2, spSgn_true,
            one_mul, mul_one, add_zero]; ring⟩
      · exact ⟨mem_icoVerts_iff.mpr ⟨2, true, true, rfl⟩,
          subset_convexHull ℝ _ (mem_icoVerts_iff.mpr ⟨2, true, true, rfl⟩),
          by rw [spE3Inner]; simp only [c₀, icoVert, u₀, spVec3_0, spVec3_1, spVec3_2, spSgn_true,
            one_mul, mul_one, add_zero]⟩
  have hab : a₀ ≠ b₀ := fun h ↦ by
    have := congrArg (· 0) h
    simp only [a₀, b₀, icoVert, spVec3_0, spSgn_true, one_mul] at this; norm_num at this
  have hac : a₀ ≠ c₀ := fun h ↦ by
    have := congrArg (· 0) h
    simp only [a₀, c₀, icoVert, spVec3_0, spSgn_true, one_mul] at this; exact phi_pos.ne' this.symm
  have hbc : b₀ ≠ c₀ := fun h ↦ by
    have := congrArg (· 2) h
    simp only [b₀, c₀, icoVert, spVec3_2, spSgn_true, one_mul] at this; exact phi_pos.ne' this
  have hg₁F1 := spIsKFace_image_linearIsometryEquiv g₁ hg₁_ico (hF.isKFace 1)
  have hg₁F0 := spIsKFace_image_linearIsometryEquiv g₁ hg₁_ico (hF.isKFace 0)
  have h01 : (g₁ : _ → _) '' F 0 ⊆ (g₁ : _ → _) '' F 1 :=
    Set.image_mono (hF.monotone (by decide : (0 : Fin 4) ≤ 1))
  have h12 : (g₁ : _ → _) '' F 1 ⊆ H₀ :=
    hg₁_H ▸ Set.image_mono (hF.monotone (by decide : (1 : Fin 4) ≤ 2))
  obtain ⟨v, hv, w, hw, hvw, hF0_eq, hF1_eq⟩ := spTriangle_face_classify isPolytope_icosahedron
    hab hac hbc (Convex.isKFace_iff.mp hH₀_K).1 (Convex.isKFace_iff.mp hH₀_K).2.2 hH₀_ext
    hg₁F1 hg₁F0 h01 h12
  have hc3_ico : (spCoordPerm spCycle3 : _ → _) '' icosahedron = icosahedron :=
    spLinearIsometryEquiv_image_convexHull _ icoVerts (fun _ ↦ cycle3_mem_icoVerts)
  have hc3s_ico : (spCoordPerm spCycle3.symm : _ → _) '' icosahedron = icosahedron :=
    spLinearIsometryEquiv_image_convexHull _ icoVerts (fun _ ↦ cycle3_symm_mem_icoVerts)
  obtain ⟨g₂, hg₂_ico, hg₂_u₀, hg₂_v, hg₂_w⟩ :
      ∃ g₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        (g₂ : _ → _) '' icosahedron = icosahedron ∧ g₂ u₀ = u₀ ∧
          g₂ v = a₀ ∧ (g₂ w = b₀ ∨ g₂ w = c₀) := by
    rcases hv with rfl | rfl | rfl
    · refine ⟨LinearIsometryEquiv.refl ℝ _, by simp, rfl, rfl, ?_⟩
      rcases hw with rfl | rfl | rfl; exacts [absurd rfl hvw, Or.inl rfl, Or.inr rfl]
    · refine ⟨spCoordPerm spCycle3, hc3_ico, by ext i; fin_cases i <;> rfl,
        by ext i; fin_cases i <;> simp [a₀, b₀, icoVert], ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact Or.inr (by ext i; fin_cases i <;> simp [a₀, c₀, icoVert])
      · exact absurd rfl hvw
      · exact Or.inl (by ext i; fin_cases i <;> simp [b₀, c₀, icoVert])
    · refine ⟨spCoordPerm spCycle3.symm, hc3s_ico, by ext i; fin_cases i <;> rfl,
        by ext i; fin_cases i <;> simp [a₀, c₀, icoVert], ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (by ext i; fin_cases i <;> simp [a₀, b₀, icoVert])
      · exact Or.inr (by ext i; fin_cases i <;> simp [b₀, c₀, icoVert])
      · exact absurd rfl hvw
  let sx := spSignFlip ![false, true, true]
  let flipSwap := sx.trans (rot5.trans rot5)
  have hfs_ico : (flipSwap : _ → _) '' icosahedron = icosahedron := by
    have hsx : (sx : _ → _) '' icosahedron = icosahedron :=
      spLinearIsometryEquiv_image_convexHull sx icoVerts (fun _ ↦ signFlip_mem_icoVerts _)
    have hr5 : (rot5 : _ → _) '' icosahedron = icosahedron :=
      spLinearIsometryEquiv_image_convexHull rot5 icoVerts (fun _ ↦ rot5_mem_icoVerts)
    calc (⇑flipSwap '' icosahedron)
        = ⇑rot5 '' (⇑rot5 '' (⇑sx '' icosahedron)) := by ext y; simp [flipSwap]
      _ = icosahedron := by rw [hsx, hr5, hr5]
  have hfs_u₀ : flipSwap u₀ = u₀ := by
    have hsx_u : sx u₀ = spVec3 (-1) 1 1 := by ext i; fin_cases i <;> simp [sx, u₀]
    have h1 : rot5 (spVec3 (-1) 1 1) = spVec3 0 φ⁻¹ φ := by
      ext i; fin_cases i <;>
        (rw [rot5_apply]; simp only [spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0, spVec3_1,
          spVec3_2]; rw [phi_inv_eq]; nlinarith [phi_sq])
    have h2 : rot5 (spVec3 0 φ⁻¹ φ) = u₀ := by
      ext i; fin_cases i <;>
        (rw [rot5_apply]; simp only [u₀, spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0, spVec3_1,
          spVec3_2]; rw [phi_inv_eq]; nlinarith [phi_sq])
    change rot5 (rot5 (sx u₀)) = u₀; rw [hsx_u, h1, h2]
  have hfs_a₀ : flipSwap a₀ = a₀ := by
    have hsx_a : sx a₀ = a₀ := by ext i; fin_cases i <;> simp [sx, a₀, icoVert]
    have hrot_a : rot5 a₀ = a₀ := by
      ext i; fin_cases i
      · rw [rot5_apply]; simp only [a₀, icoVert, spVec3_fin0, spVec3_0, spVec3_1, spVec3_2,
          spSgn_true]; ring
      · rw [rot5_apply]; simp only [a₀, icoVert, spVec3_fin1, spVec3_0, spVec3_1, spVec3_2,
          spSgn_true]; rw [phi_inv_eq]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        ring
      · rw [rot5_apply]; simp only [a₀, icoVert, spVec3_fin2, spVec3_0, spVec3_1, spVec3_2,
          spSgn_true]; rw [phi_inv_eq]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        ring
    change rot5 (rot5 (sx a₀)) = a₀; rw [hsx_a, hrot_a, hrot_a]
  have hfs_c₀ : flipSwap c₀ = b₀ := by
    have hsx_c : sx c₀ = icoVert 2 false true := by ext i; fin_cases i <;> simp [sx, c₀, icoVert]
    have h1 : rot5 (icoVert 2 false true) = icoVert 1 true false := by
      ext i; fin_cases i <;>
        (dsimp only [icoVert]; rw [rot5_apply]
         simp only [spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0, spVec3_1, spVec3_2]
         repeat (first | rw [spSgn_true] | rw [spSgn_false] | rw [phi_inv_eq])
         first | (ring_nf; done) | (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring))
    have h2 : rot5 (icoVert 1 true false) = b₀ := by
      ext i; fin_cases i <;>
        (dsimp only [b₀, icoVert]; rw [rot5_apply]
         simp only [spVec3_fin0, spVec3_fin1, spVec3_fin2, spVec3_0, spVec3_1, spVec3_2]
         repeat (first | rw [spSgn_true] | rw [spSgn_false] | rw [phi_inv_eq])
         first | (ring_nf; done) | (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring))
    change rot5 (rot5 (sx c₀)) = b₀; rw [hsx_c, h1, h2]
  obtain ⟨g₃, hg₃_ico, hg₃_u₀, hg₃_a, hg₃_w⟩ :
      ∃ g₃ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        (g₃ : _ → _) '' icosahedron = icosahedron ∧ g₃ u₀ = u₀ ∧
          g₃ a₀ = a₀ ∧ g₃ (g₂ w) = b₀ := by
    rcases hg₂_w with hw_b | hw_c
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp, rfl, rfl, hw_b⟩
    · exact ⟨flipSwap, hfs_ico, hfs_u₀, hfs_a₀, hw_c ▸ hfs_c₀⟩
  let g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := g₁.trans (g₂.trans g₃)
  have hg_ico : (g : _ → _) '' icosahedron = icosahedron := by
    calc (⇑g '' icosahedron) = ⇑g₃ '' (⇑g₂ '' (⇑g₁ '' icosahedron)) := by ext y; simp [g]
      _ = icosahedron := by rw [hg₁_ico, hg₂_ico, hg₃_ico]
  have hg_img_H₀ : (g₂.trans g₃ : _ → _) '' H₀ = H₀ := by
    have h23_ico : (⇑(g₂.trans g₃) '' icosahedron) = icosahedron := by
      calc (⇑(g₂.trans g₃) '' icosahedron) = ⇑g₃ '' (⇑g₂ '' icosahedron) := by ext y; simp
        _ = icosahedron := by rw [hg₂_ico, hg₃_ico]
    have h23_u₀ : (g₂.trans g₃) u₀ = u₀ := by simp [hg₂_u₀, hg₃_u₀]
    ext y; simp only [mem_image, mem_ofPred_eq, H₀]; constructor
    · rintro ⟨x, ⟨hxP, hxu⟩, rfl⟩
      exact ⟨h23_ico ▸ ⟨x, hxP, rfl⟩, by rw [← h23_u₀, (g₂.trans g₃).inner_map_map, hxu]⟩
    · rintro ⟨hyP, hyu⟩
      have hxP : (g₂.trans g₃).symm y ∈ icosahedron := by
        rcases (h23_ico ▸ hyP) with ⟨x, hx, rfl⟩; simpa using hx
      refine ⟨(g₂.trans g₃).symm y, ⟨hxP, ?_⟩, (g₂.trans g₃).apply_symm_apply y⟩
      rw [← (g₂.trans g₃).inner_map_map _ u₀, (g₂.trans g₃).apply_symm_apply, h23_u₀, hyu]
  have hg_F : ∀ i : Fin 4, (g : _ → _) '' F i = F₀ i := fun i ↦ by
    have hcomp (S : Set (EuclideanSpace ℝ (Fin 3))) :
        (g : _ → _) '' S = (g₂.trans g₃ : _ → _) '' ((g₁ : _ → _) '' S) := by ext y; simp [g]
    fin_cases i
    · change (g : _ → _) '' F 0 = F₀ 0; change (g₁ : _ → _) '' F 0 = {v} at hF0_eq
      rw [hcomp, hF0_eq]; simp [F₀, hg₂_v, hg₃_a]
    · change (g : _ → _) '' F 1 = F₀ 1; change (g₁ : _ → _) '' F 1 = segment ℝ v w at hF1_eq
      rw [hcomp, hF1_eq]
      have hseg := image_segment ℝ (g₂.trans g₃).toLinearEquiv.toLinearMap.toAffineMap v w
      change (g₂.trans g₃ : _ → _) '' segment ℝ v w = segment ℝ ((g₂.trans g₃) v) ((g₂.trans g₃) w)
        at hseg
      rw [hseg]; simp [F₀, hg₂_v, hg₃_a, hg₃_w]
    · change (g : _ → _) '' F 2 = F₀ 2; rw [hcomp, hg₁_H]; exact hg_img_H₀
    · change (g : _ → _) '' F 3 = icosahedron
      rw [show F 3 = icosahedron from hF.last_eq]; exact hg_ico
  refine ⟨g, hg_ico, ?_⟩; rw [hC_eq]; ext S
  simp only [C₀, mem_image, mem_insert_iff, mem_range,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  constructor
  · rintro ⟨T, rfl | ⟨i, rfl⟩, rfl⟩; exacts [Or.inl (by simp), Or.inr ⟨i, (hg_F i).symm⟩]
  · rintro (rfl | ⟨i, rfl⟩); exacts [⟨∅, Or.inl rfl, by simp⟩, ⟨F i, Or.inr ⟨i, rfl⟩, hg_F i⟩]

/-- The segment joining `(-1, 0, φ)` and `(1, 0, φ)` is an edge of `icosahedron`. -/
theorem isEdge_icosahedron_base : Convex.IsEdge icosahedron
    (segment ℝ (WithLp.toLp 2 ![-1, 0, Real.goldenRatio])
      (WithLp.toLp 2 ![1, 0, Real.goldenRatio])) := by
  have hu_eq : WithLp.toLp 2 ![-1, 0, Real.goldenRatio] = icoVert 1 true false := by
    ext i; fin_cases i <;> simp [icoVert]
  have hv_eq : WithLp.toLp 2 ![1, 0, Real.goldenRatio] = icoVert 1 true true := by
    ext i; fin_cases i <;> simp [icoVert]
  rw [hu_eq, hv_eq]
  refine spIsEdge_of_tight_two icosahedron_def
    (mem_icoVerts_iff.mpr ⟨1, true, false, rfl⟩) (mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩)
    (fun h ↦ by have := congrArg (· 0) h; simp [icoVert] at this; norm_num at this)
    (innerSL ℝ (spVec3 0 0 1)) φ (by simp [innerSL_apply_apply, spE3Inner, icoVert])
    (by simp [innerSL_apply_apply, spE3Inner, icoVert]) fun w hw hwu hwv ↦ ?_
  obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hw
  simp only [innerSL_apply_apply, spE3Inner, spVec3_0, spVec3_1, spVec3_2, zero_mul, zero_add,
    one_mul]
  fin_cases k <;> cases b₁ <;> cases b₂ <;>
    simp only [icoVert, spVec3_2, spSgn_true, spSgn_false, one_mul, neg_mul]
  all_goals first | exact absurd rfl hwu | exact absurd rfl hwv | linarith [phi_pos, one_lt_phi]

/-- The edge length of the regular icosahedron is `2`. -/
theorem edgeLength_icosahedron : edgeLength icosahedron = 2 := by
  have hu_eq : icoVert 1 true false = WithLp.toLp 2 ![-1, 0, Real.goldenRatio] := by
    ext i; fin_cases i <;> simp [icoVert]
  have hv_eq : icoVert 1 true true = WithLp.toLp 2 ![1, 0, Real.goldenRatio] := by
    ext i; fin_cases i <;> simp [icoVert]
  have hu : icoVert 1 true false ∈ icosahedron.extremePoints ℝ := by
    rw [extremePoints_icosahedron]; exact mem_icoVerts_iff.mpr ⟨1, true, false, rfl⟩
  have hv : icoVert 1 true true ∈ icosahedron.extremePoints ℝ := by
    rw [extremePoints_icosahedron]; exact mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩
  have hdist : dist (icoVert 1 true false) (icoVert 1 true true) = 2 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), spE3NormSq]
    simp [icoVert]; norm_num
  rw [← hdist]
  exact (dist_eq_edgeLength_of_isRegularPolytope isRegularPolytope_icosahedron
    isFullDimensional_icosahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv (hu_eq ▸ hv_eq ▸ isEdge_icosahedron_base)).symm

/-- The parallel diameter of the regular icosahedron is `2 * Real.goldenRatio`. -/
theorem deltaParallel_icosahedron : deltaParallel icosahedron = 2 * Real.goldenRatio := by
  let u := icoVert 1 true false; let v := icoVert 1 true true
  have hu_eq : u = WithLp.toLp 2 ![-1, 0, Real.goldenRatio] := by
    ext i; fin_cases i <;> simp [u, icoVert]
  have hv_eq : v = WithLp.toLp 2 ![1, 0, Real.goldenRatio] := by
    ext i; fin_cases i <;> simp [v, icoVert]
  have hu : u ∈ icosahedron.extremePoints ℝ := by
    rw [extremePoints_icosahedron]; exact mem_icoVerts_iff.mpr ⟨1, true, false, rfl⟩
  have hv : v ∈ icosahedron.extremePoints ℝ := by
    rw [extremePoints_icosahedron]; exact mem_icoVerts_iff.mpr ⟨1, true, true, rfl⟩
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope isRegularPolytope_icosahedron
    isFullDimensional_icosahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv (hu_eq ▸ hv_eq ▸ isEdge_icosahedron_base),
    directionalWidth_eq_extremePoints isPolytope_icosahedron,
    extremePoints_icosahedron, directionalWidth_def]
  have hvu : v - u = spVec3 2 0 0 := by ext i; fin_cases i <;> simp [u, v, icoVert]; norm_num
  have hnorm : ‖v - u‖ = 2 := by
    rw [hvu, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), spE3NormSq]; norm_num
  have hdir : ‖v - u‖⁻¹ • (v - u) = spVec3 1 0 0 := by
    rw [hnorm, hvu]; ext i; fin_cases i <;> simp
  rw [hdir]
  have hsup : sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 1 0 0⟫) '' icoVerts) = φ := by
    have himg : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 1 0 0⟫) '' icoVerts).Nonempty :=
      ⟨φ, icoVert 2 true true, mem_icoVerts_iff.mpr ⟨2, true, true, rfl⟩,
        by simp [spE3Inner, icoVert]⟩
    refine le_antisymm (csSup_le himg ?_) (le_csSup ((icoVerts.finite_toSet.image _).bddAbove)
      ⟨icoVert 2 true true, mem_icoVerts_iff.mpr ⟨2, true, true, rfl⟩,
        by simp [spE3Inner, icoVert]⟩)
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hw
    dsimp only; rw [spE3Inner]
    simp only [spVec3_0, spVec3_1, spVec3_2, mul_one, mul_zero, add_zero]
    fin_cases k <;> cases b₁ <;> cases b₂ <;> simp [icoVert] <;> linarith [phi_pos, one_lt_phi]
  have hinf : sInf ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 1 0 0⟫) '' icoVerts) = -φ := by
    have himg : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, spVec3 1 0 0⟫) '' icoVerts).Nonempty :=
      ⟨-φ, icoVert 2 false true, mem_icoVerts_iff.mpr ⟨2, false, true, rfl⟩,
        by simp [spE3Inner, icoVert]⟩
    refine le_antisymm (csInf_le ((icoVerts.finite_toSet.image _).bddBelow)
      ⟨icoVert 2 false true, mem_icoVerts_iff.mpr ⟨2, false, true, rfl⟩,
        by simp [spE3Inner, icoVert]⟩) (le_csInf himg ?_)
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨k, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hw
    dsimp only; rw [spE3Inner]
    simp only [spVec3_0, spVec3_1, spVec3_2, mul_one, mul_zero, add_zero]
    fin_cases k <;> cases b₁ <;> cases b₂ <;> simp [icoVert] <;> linarith [phi_pos, one_lt_phi]
  rw [hsup, hinf]; ring

/-- The optimal ratio formula for `icosahedron` equals `Real.goldenRatio⁻¹`. -/
theorem optimalRatioFormula_icosahedron :
    optimalRatioFormula icosahedron = Real.goldenRatio⁻¹ := by
  rw [optimalRatioFormula_def, deltaParallel_icosahedron, edgeLength_icosahedron]
  rw [show 2 * φ + 2 = 2 * (φ + 1) by ring, mul_div_mul_left _ _ (by norm_num),
    ← phi_sq, sq, div_mul_cancel_left₀ phi_pos.ne']

private lemma ico_inner_dichotomy {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ icoVerts) (hv : v ∈ icoVerts) (huv : u ≠ v) :
    ⟪u, v⟫ = φ ∨ ⟪u, v⟫ ≤ -φ := by
  obtain ⟨k₁, a₁, a₂, rfl⟩ := mem_icoVerts_iff.mp hu
  obtain ⟨k₂, b₁, b₂, rfl⟩ := mem_icoVerts_iff.mp hv
  rw [spE3Inner]
  have hφ2 : φ * φ = φ + 1 := by rw [← sq, phi_sq]
  have hφ2n : -φ * φ = -(φ + 1) := by rw [neg_mul, hφ2]
  fin_cases k₁ <;> fin_cases k₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [icoVert, spVec3_0, spVec3_1, spVec3_2, spSgn_true, spSgn_false, one_mul, mul_one,
      neg_one_mul, mul_neg, neg_neg, zero_mul, mul_zero, zero_add, add_zero, hφ2, hφ2n]
      at huv ⊢ <;>
    first | exact absurd rfl huv | (left; trivial) | (left; linarith) |
      (right; linarith [phi_pos])

private lemma isEdge_icosahedron_of_inner_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ icoVerts) (hv : v ∈ icoVerts) (huv : u ≠ v) (hinner : ⟪u, v⟫ = φ) :
    Convex.IsEdge icosahedron (segment ℝ u v) := by
  refine spIsEdge_of_tight_two icosahedron_def hu hv huv (innerSL ℝ (u + v)) (2 * φ + 2) ?_ ?_ ?_
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_icoVerts hu]
    rw [Real.sq_sqrt (by linarith [phi_pos]), real_inner_comm, hinner]; ring
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_icoVerts hv]
    rw [Real.sq_sqrt (by linarith [phi_pos]), hinner]; ring
  · intro w hw hwu hwv
    simp only [innerSL_apply_apply, inner_add_left]
    have h1 : ⟪u, w⟫ ≤ φ := (ico_inner_dichotomy hu hw hwu.symm).elim (le_of_eq)
      (fun h ↦ h.trans (by linarith [phi_pos]))
    have h2 : ⟪v, w⟫ ≤ φ := (ico_inner_dichotomy hv hw hwv.symm).elim (le_of_eq)
      (fun h ↦ h.trans (by linarith [phi_pos]))
    linarith

/-- The optimal GCG contraction ratio of the regular icosahedron is `Real.goldenRatio⁻¹`. -/
theorem isOptimalRatio_icosahedron : IsOptimalRatio icosahedron Real.goldenRatio⁻¹ := by
  rw [← optimalRatioFormula_icosahedron]
  refine isOptimalRatio_optimalRatioFormula_of_ball_separation isRegularPolytope_icosahedron
    isFullDimensional_icosahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    (convexHull_min (fun v hv ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, norm_mem_icoVerts (Finset.mem_coe.mp hv)])
      (convex_closedBall 0 √(φ + 2)))
    fun u hu v hv huv hnot ↦ ?_
  rw [extremePoints_icosahedron] at hu hv
  have hle : ⟪u, v⟫ ≤ -φ := (ico_inner_dichotomy hu hv huv).resolve_left fun heq ↦
    hnot (isEdge_icosahedron_of_inner_eq hu hv huv heq)
  have hdist_sq : (2 * φ) ^ 2 ≤ dist u v ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_mem_icoVerts hu, norm_mem_icoVerts hv,
      Real.sq_sqrt (by linarith [phi_pos])]
    nlinarith [phi_sq]
  have hdist : 2 * φ ≤ dist u v :=
    (sq_le_sq₀ (by positivity [phi_pos]) dist_nonneg).mp hdist_sq
  rw [deltaParallel_icosahedron, edgeLength_icosahedron, show 2 * φ / 2 = φ by ring]
  have hR_le : 2 * √(φ + 2) ≤ φ * (2 * φ) := by
    refine (sq_le_sq₀ (by positivity) (by positivity [phi_pos])).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith [phi_pos]), show (φ * (2 * φ)) ^ 2 = 4 * (φ ^ 2) ^ 2 by
      ring, phi_sq]
    nlinarith [phi_sq, phi_pos]
  exact hR_le.trans (mul_le_mul_of_nonneg_left hdist phi_pos.le)

/-- `Real.goldenRatio⁻¹` is the unique optimal GCG contraction ratio of `icosahedron`. -/
theorem isOptimalRatio_icosahedron_iff (r : ℝ) :
    IsOptimalRatio icosahedron r ↔ r = Real.goldenRatio⁻¹ :=
  ⟨fun hr ↦ isOptimalRatio_unique isPolytope_icosahedron isFullDimensional_icosahedron hr
    isOptimalRatio_icosahedron, fun hr ↦ hr ▸ isOptimalRatio_icosahedron⟩

/-- Section 6, Thomas (2005): `1 / 2` lies strictly below the optimal ratio `Real.goldenRatio⁻¹`
of the regular icosahedron. -/
theorem half_lt_optimalRatio_icosahedron : (1 / 2 : ℝ) < Real.goldenRatio⁻¹ := by
  rw [inv_eq_one_div]
  exact one_div_lt_one_div_of_lt phi_pos (by linarith [phi_lt_two])

/-- Section 6, Thomas (2005): playing the GCG on `icosahedron` with ratio `1 / 2` causes
scaled copies to have overlapping interiors (`¬ NoInteriorOverlap icosahedron (1 / 2)`). -/
theorem not_noInteriorOverlap_icosahedron_half : ¬ NoInteriorOverlap icosahedron (1 / 2) := by
  intro hno
  have hle := (adjacentNoInteriorOverlap_iff_ge isRegularPolytope_icosahedron
    isFullDimensional_icosahedron (by rw [finrank_euclideanSpace_fin]; norm_num)
    ⟨by norm_num, by norm_num⟩).mp hno.adjacent
  rw [optimalRatioFormula_icosahedron] at hle
  linarith [half_lt_optimalRatio_icosahedron]

end Papers.arxiv_2505_18669
