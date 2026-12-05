module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Braun and Filipe Fernandes,
   "Bifurcations of polynomial functions with diffeomorphic fibers", arXiv:2508.01104
   (2025-08-01), https://arxiv.org/abs/2508.01104. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.RegularValue.Level

import PaperLib.Geometry.Diffeomorphism.Basic
import PaperLib.Geometry.Diffeomorphism.EuclideanGluing
import PaperLib.Topology.BorsukUlam.PuncturedManifold
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Punctured Manifolds and Regular-Level Diffeomorphism Builders

Smooth open submanifolds obtained by puncturing Euclidean space $\mathbb{R}^n$ ($n \ge 2$) at
finitely many points, the canonical $3$-point punctured plane, the $3$-point punctured real line
with $4$ connected components, and regular-level diffeomorphism transfer builders via
`TauCeti.regularLevelChartedSpace`.

## Main declarations

- `Papers.arxiv_2508_01104.puncturedOpens`,
  `Papers.arxiv_2508_01104.connectedSpace_puncturedOpens`: finitely punctured $\mathbb{R}^n$
  as a smooth open submanifold and connectedness for $n \ge 2$.
- `Papers.arxiv_2508_01104.nonempty_diffeomorph_puncturedOpens_of_injective`,
  `Papers.arxiv_2508_01104.nonempty_diffeomorph_puncturedOpens_of_ncard_eq`: existence of smooth
  diffeomorphisms between $\mathbb{R}^n$ ($n \ge 2$) punctured at finite sets of equal
  cardinality.
- `Papers.arxiv_2508_01104.canonicalThreePoints`,
  `Papers.arxiv_2508_01104.finite_canonicalThreePoints`,
  `Papers.arxiv_2508_01104.ncard_canonicalThreePoints`,
  `Papers.arxiv_2508_01104.canonicalPuncturedPlane`,
  `Papers.arxiv_2508_01104.connectedSpace_canonicalPuncturedPlane`,
  `Papers.arxiv_2508_01104.nonempty_diffeomorph_canonicalPuncturedPlane`: canonical $3$-point
  punctured plane and its universal diffeomorphism property among $3$-point punctured planes.
- `Papers.arxiv_2508_01104.realPuncturedOpens`,
  `Papers.arxiv_2508_01104.diffeomorphRealPuncturedThree`,
  `Papers.arxiv_2508_01104.equivConnectedComponentsRealPuncturedThree`,
  `Papers.arxiv_2508_01104.card_connectedComponents_realPuncturedThree`: $3$-point punctured real
  line, explicit piecewise affine diffeomorphisms, and exact $4$-component count.
- `Papers.arxiv_2508_01104.regularLevelDiffeomorphOfMaps`,
  `Papers.arxiv_2508_01104.regularLevelDiffeomorphOpensOfMaps`: regular-level diffeomorphism
  builders from smooth inverse pairs into a manifold or an open submanifold.

## Source correspondence

- `Example_Arxiv.tex`:
  - `\label{R3}` (three-point punctured $\mathbb{R}^2$ fibers):
    `Papers.arxiv_2508_01104.canonicalPuncturedPlane`,
    `Papers.arxiv_2508_01104.connectedSpace_canonicalPuncturedPlane`,
    `Papers.arxiv_2508_01104.nonempty_diffeomorph_canonicalPuncturedPlane`.
  - `\label{456}` (four connected components of three-point punctured $\mathbb{R}$ fibers):
    `Papers.arxiv_2508_01104.diffeomorphRealPuncturedThree`,
    `Papers.arxiv_2508_01104.card_connectedComponents_realPuncturedThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_01104

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

/-! ### 1. Finitely Punctured Euclidean Space as a Smooth Open Submanifold -/

section PuncturedEuclidean

/-- The open submanifold of `EuclideanSpace ℝ (Fin n)` obtained by removing a finite set `F`. -/
def puncturedOpens {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (hF : F.Finite) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Fᶜ, hF.isClosed.isOpen_compl⟩

/-- Explicit constructor unfolding of `puncturedOpens`. -/
theorem puncturedOpens_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (hF : F.Finite) :
    puncturedOpens F hF = ⟨Fᶜ, hF.isClosed.isOpen_compl⟩ := by
  rw [puncturedOpens]

/-- The underlying carrier set of `puncturedOpens F hF` is `Fᶜ`. -/
@[simp]
theorem coe_puncturedOpens {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (hF : F.Finite) :
    (puncturedOpens F hF : Set (EuclideanSpace ℝ (Fin n))) = Fᶜ := by
  rw [puncturedOpens_def]
  rfl

/-- Membership in `puncturedOpens F hF` is non-membership in `F`. -/
@[simp, grind =]
theorem mem_puncturedOpens_iff {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {hF : F.Finite}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ puncturedOpens F hF ↔ x ∉ F := Iff.rfl

/-- For `2 ≤ n`, `EuclideanSpace ℝ (Fin n)` punctured at any finite set `F` is connected. -/
theorem connectedSpace_puncturedOpens {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : F.Finite) :
    ConnectedSpace (puncturedOpens F hF) := by
  have hc : IsConnected (univ \ F) :=
    isConnected_iff_connectedSpace.mpr (ChartedSpace.connectedSpace_subtype_univ_diff_finite hn hF)
  rw [← Set.compl_eq_univ_sdiff] at hc
  exact isConnected_iff_connectedSpace.mp hc

/-- Any two injective `ι`-tuples (`[Finite ι]`) in `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) have
smoothly diffeomorphic punctured complements. -/
theorem nonempty_diffeomorph_puncturedOpens_of_injective {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Finite ι] (p q : ι → EuclideanSpace ℝ (Fin n))
    (hp : Injective p) (hq : Injective q) :
    Nonempty (puncturedOpens (range p) (finite_range p) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      puncturedOpens (range q) (finite_range q)) := by
  obtain ⟨ε, hε, -, -, -, H, -, hH_in⟩ :=
    EuclideanSpace.exists_diffeomorph_rearrange_points hn isOpen_univ isPreconnected_univ
      p q hp hq (subset_univ _) (subset_univ _)
  have himg_range : H '' range p = range q := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simpa using (hH_in i (p i) (Metric.mem_ball_self hε)).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨p i, mem_range_self i, ?_⟩
      simpa using hH_in i (p i) (Metric.mem_ball_self hε)
  have himg_compl : H '' (puncturedOpens (range p) (finite_range p) :
      Set (EuclideanSpace ℝ (Fin n))) =
      (puncturedOpens (range q) (finite_range q) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_puncturedOpens, coe_puncturedOpens, ← H.coe_toEquiv, H.toEquiv.image_compl,
      H.coe_toEquiv, himg_range]
  exact ⟨H.restrictOpens (puncturedOpens (range p) (finite_range p))
    (puncturedOpens (range q) (finite_range q)) himg_compl⟩

/-- Any two finite subsets of `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) of equal cardinality have
smoothly diffeomorphic punctured complements. -/
theorem nonempty_diffeomorph_puncturedOpens_of_ncard_eq {n : ℕ} (hn : 2 ≤ n)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} (hF₁ : F₁.Finite) (hF₂ : F₂.Finite)
    (hcard : F₁.ncard = F₂.ncard) :
    Nonempty (puncturedOpens F₁ hF₁ ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      puncturedOpens F₂ hF₂) := by
  have : Finite ↥F₁ := hF₁
  have : Finite ↥F₂ := hF₂
  have hnat : Nat.card ↥F₁ = Nat.card ↥F₂ := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard]
  obtain ⟨e⟩ := Finite.card_eq.mp hnat
  let p : ↥F₁ → EuclideanSpace ℝ (Fin n) := Subtype.val
  let q : ↥F₁ → EuclideanSpace ℝ (Fin n) := fun x ↦ (e x).1
  have hp : Injective p := Subtype.val_injective
  have hq : Injective q := Subtype.val_injective.comp e.injective
  have hrp : range p = F₁ := Subtype.range_coe
  have hrq : range q = F₂ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact (e x).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp [q]⟩
  obtain ⟨Φ⟩ := nonempty_diffeomorph_puncturedOpens_of_injective hn p q hp hq
  let idM : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      EuclideanSpace ℝ (Fin n) :=
    Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞
  let Φ₁ := idM.restrictOpens (puncturedOpens F₁ hF₁)
    (puncturedOpens (range p) (finite_range p)) (by simp [idM, hrp])
  let Φ₂ := idM.restrictOpens (puncturedOpens (range q) (finite_range q))
    (puncturedOpens F₂ hF₂) (by simp [idM, hrq])
  exact ⟨(Φ₁.trans Φ).trans Φ₂⟩

/-- The canonical three-point puncture set `{(1, 0), (2, 0), (3, 0)}` in `ℝ²`. -/
def canonicalThreePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 0], WithLp.toLp 2 ![(3 : ℝ), 0]}

/-- Explicit constructor unfolding of `canonicalThreePoints`. -/
theorem canonicalThreePoints_def :
    canonicalThreePoints =
      {WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 0],
        WithLp.toLp 2 ![(3 : ℝ), 0]} := by
  rw [canonicalThreePoints]

/-- `canonicalThreePoints` is finite. -/
theorem finite_canonicalThreePoints : canonicalThreePoints.Finite := by
  simp [canonicalThreePoints]

/-- `canonicalThreePoints` has cardinality `3`. -/
theorem ncard_canonicalThreePoints : canonicalThreePoints.ncard = 3 := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [p₁, p₂] at hc
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [p₁, p₃] at hc
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [p₂, p₃] at hc
  change ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]) ((Set.finite_singleton p₃).insert p₂),
    Set.ncard_insert_of_notMem (by simp [h23]) (Set.finite_singleton p₃),
    Set.ncard_singleton]

/-- The canonical three-point punctured plane `ℝ² \ {(1, 0), (2, 0), (3, 0)}`. -/
def canonicalPuncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  puncturedOpens canonicalThreePoints finite_canonicalThreePoints

/-- Explicit constructor unfolding of `canonicalPuncturedPlane`. -/
theorem canonicalPuncturedPlane_def :
    canonicalPuncturedPlane = puncturedOpens canonicalThreePoints finite_canonicalThreePoints := by
  rw [canonicalPuncturedPlane]

/-- The canonical three-point punctured plane is connected. -/
theorem connectedSpace_canonicalPuncturedPlane : ConnectedSpace canonicalPuncturedPlane :=
  connectedSpace_puncturedOpens le_rfl finite_canonicalThreePoints

/-- Any three-point punctured plane `ℝ² \ F` (`F.ncard = 3`) is smoothly diffeomorphic to
`canonicalPuncturedPlane`. -/
theorem nonempty_diffeomorph_canonicalPuncturedPlane {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : F.Finite) (hcard : F.ncard = 3) :
    Nonempty (puncturedOpens F hF ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      canonicalPuncturedPlane) :=
  nonempty_diffeomorph_puncturedOpens_of_ncard_eq le_rfl hF finite_canonicalThreePoints
    (hcard.trans ncard_canonicalThreePoints.symm)

end PuncturedEuclidean

/-! ### 2. Three-Point Punctured `ℝ` (`Example2D`) -/

section RealPunctured

/-- The open submanifold of `ℝ` obtained by removing a finite set `F`. -/
def realPuncturedOpens (F : Set ℝ) (hF : F.Finite) : Opens ℝ :=
  ⟨Fᶜ, hF.isClosed.isOpen_compl⟩

/-- Explicit constructor unfolding of `realPuncturedOpens`. -/
theorem realPuncturedOpens_def (F : Set ℝ) (hF : F.Finite) :
    realPuncturedOpens F hF = ⟨Fᶜ, hF.isClosed.isOpen_compl⟩ := by
  rw [realPuncturedOpens]

/-- The underlying carrier set of `realPuncturedOpens F hF` is `Fᶜ`. -/
@[simp]
theorem coe_realPuncturedOpens (F : Set ℝ) (hF : F.Finite) :
    (realPuncturedOpens F hF : Set ℝ) = Fᶜ := by
  rw [realPuncturedOpens_def]
  rfl

/-- Membership in `realPuncturedOpens F hF` is non-membership in `F`. -/
@[simp, grind =]
theorem mem_realPuncturedOpens_iff {F : Set ℝ} {hF : F.Finite} {x : ℝ} :
    x ∈ realPuncturedOpens F hF ↔ x ∉ F := Iff.rfl

private noncomputable def piecewiseAffineThree (x₁ x₂ x₃ y₁ y₂ y₃ x : ℝ) : ℝ :=
  if x < x₁ then y₁ + (x - x₁)
  else if x < x₂ then y₁ + (y₂ - y₁) / (x₂ - x₁) * (x - x₁)
  else if x < x₃ then y₂ + (y₃ - y₂) / (x₃ - x₂) * (x - x₂)
  else y₃ + (x - x₃)

private theorem piecewiseAffineThree_mem {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃)
    {x : ℝ} (hx : x ∉ ({x₁, x₂, x₃} : Set ℝ)) :
    piecewiseAffineThree x₁ x₂ x₃ y₁ y₂ y₃ x ∉ ({y₁, y₂, y₃} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx ⊢
  rcases hx with ⟨hx1, hx2, hx3⟩
  have hdx12 : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have hdx23 : 0 < x₃ - x₂ := sub_pos.mpr hx₂₃
  have hdy12 : 0 < y₂ - y₁ := sub_pos.mpr hy₁₂
  have hdy23 : 0 < y₃ - y₂ := sub_pos.mpr hy₂₃
  by_cases h1 : x < x₁
  · simp only [piecewiseAffineThree, h1, ↓reduceIte]
    have hlt1 : y₁ + (x - x₁) < y₁ := by linarith
    exact ⟨hlt1.ne, (hlt1.trans hy₁₂).ne, (hlt1.trans (hy₁₂.trans hy₂₃)).ne⟩
  · have hx1' : x₁ < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)
    by_cases h2 : x < x₂
    · simp only [piecewiseAffineThree, h1, h2, ↓reduceIte]
      have hpos : 0 < (y₂ - y₁) / (x₂ - x₁) * (x - x₁) :=
        mul_pos (div_pos hdy12 hdx12) (sub_pos.mpr hx1')
      have hlt : (y₂ - y₁) / (x₂ - x₁) * (x - x₁) < y₂ - y₁ := by
        rw [div_mul_comm, mul_lt_iff_lt_one_left hdy12]
        exact (div_lt_one hdx12).mpr (by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have hx2' : x₂ < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx2)
      by_cases h3 : x < x₃
      · simp only [piecewiseAffineThree, h1, h2, h3, ↓reduceIte]
        have hpos : 0 < (y₃ - y₂) / (x₃ - x₂) * (x - x₂) :=
          mul_pos (div_pos hdy23 hdx23) (sub_pos.mpr hx2')
        have hlt : (y₃ - y₂) / (x₃ - x₂) * (x - x₂) < y₃ - y₂ := by
          rw [div_mul_comm, mul_lt_iff_lt_one_left hdy23]
          exact (div_lt_one hdx23).mpr (by linarith)
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · have hx3' : x₃ < x := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx3)
        simp only [piecewiseAffineThree, h1, h2, h3, ↓reduceIte]
        have hgt3 : y₃ < y₃ + (x - x₃) := by linarith
        exact ⟨((hy₁₂.trans hy₂₃).trans hgt3).ne', (hy₂₃.trans hgt3).ne', hgt3.ne'⟩

private theorem piecewiseAffineThree_left_inv {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃)
    {x : ℝ} (hx : x ∉ ({x₁, x₂, x₃} : Set ℝ)) :
    piecewiseAffineThree y₁ y₂ y₃ x₁ x₂ x₃ (piecewiseAffineThree x₁ x₂ x₃ y₁ y₂ y₃ x) = x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  have hdx12 : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have hdx23 : 0 < x₃ - x₂ := sub_pos.mpr hx₂₃
  have hdy12 : 0 < y₂ - y₁ := sub_pos.mpr hy₁₂
  have hdy23 : 0 < y₃ - y₂ := sub_pos.mpr hy₂₃
  by_cases h1 : x < x₁
  · have hy1 : y₁ + (x - x₁) < y₁ := by linarith
    simp only [piecewiseAffineThree, h1, ↓reduceIte, hy1]
    ring
  · have hx1' : x₁ < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)
    by_cases h2 : x < x₂
    · have hpos : 0 < (y₂ - y₁) / (x₂ - x₁) * (x - x₁) :=
        mul_pos (div_pos hdy12 hdx12) (sub_pos.mpr hx1')
      have hlt : (y₂ - y₁) / (x₂ - x₁) * (x - x₁) < y₂ - y₁ := by
        rw [div_mul_comm, mul_lt_iff_lt_one_left hdy12]
        exact (div_lt_one hdx12).mpr (by linarith)
      have hy1 : ¬ (y₁ + (y₂ - y₁) / (x₂ - x₁) * (x - x₁) < y₁) := not_lt.mpr (by linarith)
      have hy2 : y₁ + (y₂ - y₁) / (x₂ - x₁) * (x - x₁) < y₂ := by linarith
      simp only [piecewiseAffineThree, h1, h2, ↓reduceIte, hy1, hy2]
      field_simp [hdx12.ne', hdy12.ne']
      ring
    · have hx2' : x₂ < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx2)
      by_cases h3 : x < x₃
      · have hpos : 0 < (y₃ - y₂) / (x₃ - x₂) * (x - x₂) :=
          mul_pos (div_pos hdy23 hdx23) (sub_pos.mpr hx2')
        have hlt : (y₃ - y₂) / (x₃ - x₂) * (x - x₂) < y₃ - y₂ := by
          rw [div_mul_comm, mul_lt_iff_lt_one_left hdy23]
          exact (div_lt_one hdx23).mpr (by linarith)
        have hy1 : ¬ (y₂ + (y₃ - y₂) / (x₃ - x₂) * (x - x₂) < y₁) :=
          not_lt.mpr (by linarith)
        have hy2 : ¬ (y₂ + (y₃ - y₂) / (x₃ - x₂) * (x - x₂) < y₂) :=
          not_lt.mpr (by linarith)
        have hy3 : y₂ + (y₃ - y₂) / (x₃ - x₂) * (x - x₂) < y₃ := by linarith
        simp only [piecewiseAffineThree, h1, h2, h3, ↓reduceIte, hy1, hy2, hy3]
        field_simp [hdx23.ne', hdy23.ne']
        ring
      · have hx3' : x₃ < x := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx3)
        have hy1 : ¬ (y₃ + (x - x₃) < y₁) := not_lt.mpr (by linarith)
        have hy2 : ¬ (y₃ + (x - x₃) < y₂) := not_lt.mpr (by linarith)
        have hy3 : ¬ (y₃ + (x - x₃) < y₃) := not_lt.mpr (by linarith)
        simp only [piecewiseAffineThree, h1, h2, h3, ↓reduceIte, hy1, hy2, hy3]
        ring

private theorem contMDiffAt_piecewiseAffineThree {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) {x : ℝ} (hx : x ∉ ({x₁, x₂, x₃} : Set ℝ)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (piecewiseAffineThree x₁ x₂ x₃ y₁ y₂ y₃) x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  by_cases h1 : x < x₁
  · have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ ↦ y₁ + (z - x₁)) x :=
      (contDiff_const.add (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h1] with z (hz : z < x₁)
    simp [piecewiseAffineThree, hz]
  · have hx1' : x₁ < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)
    by_cases h2 : x < x₂
    · have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ ↦ y₁ + (y₂ - y₁) / (x₂ - x₁) * (z - x₁)) x :=
        (contDiff_const.add
          (contDiff_const.mul (contDiff_id.sub contDiff_const))).contMDiff.contMDiffAt
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1', h2⟩] with z (hz : z ∈ Ioo x₁ x₂)
      simp [piecewiseAffineThree, not_lt.mpr hz.1.le, hz.2]
    · have hx2' : x₂ < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx2)
      by_cases h3 : x < x₃
      · have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
            (fun z : ℝ ↦ y₂ + (y₃ - y₂) / (x₃ - x₂) * (z - x₂)) x :=
          (contDiff_const.add
            (contDiff_const.mul (contDiff_id.sub contDiff_const))).contMDiff.contMDiffAt
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx2', h3⟩] with z (hz : z ∈ Ioo x₂ x₃)
        have hzx1 : ¬ z < x₁ := not_lt.mpr (hx₁₂.le.trans hz.1.le)
        simp [piecewiseAffineThree, hzx1, not_lt.mpr hz.1.le, hz.2]
      · have hx3' : x₃ < x := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx3)
        have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ ↦ y₃ + (z - x₃)) x :=
          (contDiff_const.add (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hx3'] with z (hz : x₃ < z)
        have hzx1 : ¬ z < x₁ := not_lt.mpr ((hx₁₂.trans hx₂₃).le.trans hz.le)
        have hzx2 : ¬ z < x₂ := not_lt.mpr (hx₂₃.le.trans hz.le)
        simp [piecewiseAffineThree, hzx1, hzx2, not_lt.mpr hz.le]

/-- Explicit smooth diffeomorphism between any two three-point punctured real lines
`ℝ \ {x₁, x₂, x₃}` (`x₁ < x₂ < x₃`) and `ℝ \ {y₁, y₂, y₃}` (`y₁ < y₂ < y₃`) constructed via a
piecewise affine map on `(-∞, x₁)`, `(x₁, x₂)`, `(x₂, x₃)`, and `(x₃, +∞)`. -/
noncomputable def diffeomorphRealPuncturedThree {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃) :
    realPuncturedOpens {x₁, x₂, x₃} (by simp) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      realPuncturedOpens {y₁, y₂, y₃} (by simp) where
  toFun x :=
    ⟨if x.1 < x₁ then y₁ + (x.1 - x₁)
      else if x.1 < x₂ then y₁ + (y₂ - y₁) / (x₂ - x₁) * (x.1 - x₁)
      else if x.1 < x₃ then y₂ + (y₃ - y₂) / (x₃ - x₂) * (x.1 - x₂)
      else y₃ + (x.1 - x₃),
     by exact piecewiseAffineThree_mem hx₁₂ hx₂₃ hy₁₂ hy₂₃ x.2⟩
  invFun y :=
    ⟨if y.1 < y₁ then x₁ + (y.1 - y₁)
      else if y.1 < y₂ then x₁ + (x₂ - x₁) / (y₂ - y₁) * (y.1 - y₁)
      else if y.1 < y₃ then x₂ + (x₃ - x₂) / (y₃ - y₂) * (y.1 - y₂)
      else x₃ + (y.1 - y₃),
     by exact piecewiseAffineThree_mem hy₁₂ hy₂₃ hx₁₂ hx₂₃ y.2⟩
  left_inv x := by exact Subtype.ext (piecewiseAffineThree_left_inv hx₁₂ hx₂₃ hy₁₂ hy₂₃ x.2)
  right_inv y := by exact Subtype.ext (piecewiseAffineThree_left_inv hy₁₂ hy₂₃ hx₁₂ hx₂₃ y.2)
  contMDiff_toFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (realPuncturedOpens {y₁, y₂, y₃} (by simp))
      _).mp (fun x ↦ ?_)
    exact (contMDiffAt_piecewiseAffineThree hx₁₂ hx₂₃ x.2).comp x
      (contMDiff_subtype_val x)
  contMDiff_invFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (realPuncturedOpens {x₁, x₂, x₃} (by simp))
      _).mp (fun y ↦ ?_)
    exact (contMDiffAt_piecewiseAffineThree hy₁₂ hy₂₃ y.2).comp y
      (contMDiff_subtype_val y)

/-- Inverting `diffeomorphRealPuncturedThree` swaps the source and target puncture triples. -/
@[simp]
theorem diffeomorphRealPuncturedThree_symm {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃) :
    (diffeomorphRealPuncturedThree hx₁₂ hx₂₃ hy₁₂ hy₂₃).symm =
      diffeomorphRealPuncturedThree hy₁₂ hy₂₃ hx₁₂ hx₂₃ := by
  rw [diffeomorphRealPuncturedThree, diffeomorphRealPuncturedThree]
  rfl

private noncomputable def realRegionFin4 (x₁ x₂ x₃ x : ℝ) : Fin 4 :=
  if x < x₁ then 0
  else if x < x₂ then 1
  else if x < x₃ then 2
  else 3

private lemma isLocallyConstant_realRegionFin4 {x₁ x₂ x₃ : ℝ} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    IsLocallyConstant
      (fun x : realPuncturedOpens {x₁, x₂, x₃} (by simp) ↦ realRegionFin4 x₁ x₂ x₃ x.1) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hx := x.2
  simp only [mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  by_cases h1 : x.1 < x₁
  · filter_upwards [isOpen_Iio.preimage continuous_subtype_val |>.mem_nhds h1] with
      z (hz : z.1 < x₁)
    simp [realRegionFin4, h1, hz]
  · have hx1' : x₁ < x.1 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)
    by_cases h2 : x.1 < x₂
    · filter_upwards [isOpen_Ioo.preimage continuous_subtype_val |>.mem_nhds ⟨hx1', h2⟩] with
        z (hz : z.1 ∈ Ioo x₁ x₂)
      simp [realRegionFin4, h1, h2, not_lt.mpr hz.1.le, hz.2]
    · have hx2' : x₂ < x.1 := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx2)
      by_cases h3 : x.1 < x₃
      · filter_upwards
            [isOpen_Ioo.preimage continuous_subtype_val |>.mem_nhds ⟨hx2', h3⟩] with
          z (hz : z.1 ∈ Ioo x₂ x₃)
        have hz1 : ¬ z.1 < x₁ := not_lt.mpr (hx₁₂.le.trans hz.1.le)
        simp [realRegionFin4, h1, h2, h3, hz1, not_lt.mpr hz.1.le, hz.2]
      · have hx3' : x₃ < x.1 := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx3)
        filter_upwards [isOpen_Ioi.preimage continuous_subtype_val |>.mem_nhds hx3'] with
          z (hz : x₃ < z.1)
        have hz1 : ¬ z.1 < x₁ := not_lt.mpr ((hx₁₂.trans hx₂₃).le.trans hz.le)
        have hz2 : ¬ z.1 < x₂ := not_lt.mpr (hx₂₃.le.trans hz.le)
        simp [realRegionFin4, h1, h2, h3, hz1, hz2, not_lt.mpr hz.le]

/-- Explicit equivalence between the connected components of `ℝ \ {x₁, x₂, x₃}` (`x₁ < x₂ < x₃`)
and `Fin 4`, sending the components of `(-∞, x₁)`, `(x₁, x₂)`, `(x₂, x₃)`, and `(x₃, +∞)` to
`0`, `1`, `2`, `3` respectively. -/
noncomputable def equivConnectedComponentsRealPuncturedThree {x₁ x₂ x₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    ConnectedComponents (realPuncturedOpens {x₁, x₂, x₃} (by simp)) ≃ Fin 4 :=
  let U := realPuncturedOpens {x₁, x₂, x₃} (by simp)
  let r0 : U := ⟨x₁ - 1, by
    simp only [U, mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
  let r1 : U := ⟨(x₁ + x₂) / 2, by
    simp only [U, mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
  let r2 : U := ⟨(x₂ + x₃) / 2, by
    simp only [U, mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
  let r3 : U := ⟨x₃ + 1, by
    simp only [U, mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩⟩
  let rep : Fin 4 → U
    | 0 => r0
    | 1 => r1
    | 2 => r2
    | 3 => r3
  { toFun := Continuous.connectedComponentsLift
      (f := fun x : U ↦ realRegionFin4 x₁ x₂ x₃ x.1)
      (isLocallyConstant_realRegionFin4 hx₁₂ hx₂₃).continuous
    invFun := fun i ↦ ConnectedComponents.mk (rep i)
    left_inv := fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [Continuous.connectedComponentsLift_apply_coe, ConnectedComponents.coe_eq_coe']
      have hx := x.2
      simp only [mem_realPuncturedOpens_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at hx
      rcases hx with ⟨hx1, hx2, hx3⟩
      have hjoin : ∀ {s : Set ℝ} (hs_conn : IsPreconnected s) (hs_sub : s ⊆ (U : Set ℝ))
          {y : U} (hx_s : x.1 ∈ s) (hy_s : y.1 ∈ s), y ∈ connectedComponent x := by
        intro s hs_conn hs_sub y hx_s hy_s
        let T : Set U := Subtype.val ⁻¹' s
        have hT_img : Subtype.val '' T = s := Set.Subset.antisymm
          (by rintro _ ⟨a, ha, rfl⟩; exact ha) fun _ hz ↦ ⟨⟨_, hs_sub hz⟩, hz, rfl⟩
        have hT_conn : IsPreconnected T :=
          (Topology.IsEmbedding.subtypeVal.isPreconnected_image (s := T)).mp (hT_img ▸ hs_conn)
        exact hT_conn.subset_connectedComponent hx_s hy_s
      by_cases h1 : x.1 < x₁
      · simp only [realRegionFin4, h1, ↓reduceIte, rep]
        exact hjoin isPreconnected_Iio (fun z (hz : z < x₁) ↦ by
          simp only [U, coe_realPuncturedOpens, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨hz.ne, (hz.trans hx₁₂).ne, (hz.trans (hx₁₂.trans hx₂₃)).ne⟩)
          h1 (by change x₁ - 1 < x₁; linarith)
      · have hx1' : x₁ < x.1 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)
        by_cases h2 : x.1 < x₂
        · simp only [realRegionFin4, h1, h2, ↓reduceIte, rep]
          exact hjoin isPreconnected_Ioo (fun z (hz : z ∈ Ioo x₁ x₂) ↦ by
            simp only [U, coe_realPuncturedOpens, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or]
            exact ⟨hz.1.ne', hz.2.ne, (hz.2.trans hx₂₃).ne⟩)
            ⟨hx1', h2⟩ ⟨by change x₁ < (x₁ + x₂) / 2; linarith,
              by change (x₁ + x₂) / 2 < x₂; linarith⟩
        · have hx2' : x₂ < x.1 := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx2)
          by_cases h3 : x.1 < x₃
          · simp only [realRegionFin4, h1, h2, h3, ↓reduceIte, rep]
            exact hjoin isPreconnected_Ioo (fun z (hz : z ∈ Ioo x₂ x₃) ↦ by
              simp only [U, coe_realPuncturedOpens, Set.mem_compl_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff, not_or]
              exact ⟨(hx₁₂.trans hz.1).ne', hz.1.ne', hz.2.ne⟩)
              ⟨hx2', h3⟩ ⟨by change x₂ < (x₂ + x₃) / 2; linarith,
                by change (x₂ + x₃) / 2 < x₃; linarith⟩
          · have hx3' : x₃ < x.1 := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx3)
            simp only [realRegionFin4, h1, h2, h3, ↓reduceIte, rep]
            exact hjoin isPreconnected_Ioi (fun z (hz : x₃ < z) ↦ by
              simp only [U, coe_realPuncturedOpens, Set.mem_compl_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff, not_or]
              exact ⟨((hx₁₂.trans hx₂₃).trans hz).ne', (hx₂₃.trans hz).ne', hz.ne'⟩)
              hx3' (by change x₃ < x₃ + 1; linarith)
    right_inv := fun i ↦ by
      fin_cases i
      · simp [Continuous.connectedComponentsLift_apply_coe, realRegionFin4, rep, r0]
      · simp [Continuous.connectedComponentsLift_apply_coe, realRegionFin4, rep, r1,
          not_lt.mpr (by linarith : x₁ ≤ (x₁ + x₂) / 2),
          show (x₁ + x₂) / 2 < x₂ by linarith]
      · simp [Continuous.connectedComponentsLift_apply_coe, realRegionFin4, rep, r2,
          not_lt.mpr (by linarith : x₁ ≤ (x₂ + x₃) / 2),
          not_lt.mpr (by linarith : x₂ ≤ (x₂ + x₃) / 2),
          show (x₂ + x₃) / 2 < x₃ by linarith]
      · simp [Continuous.connectedComponentsLift_apply_coe, realRegionFin4, rep, r3,
          not_lt.mpr (by linarith : x₁ ≤ x₃ + 1),
          not_lt.mpr (by linarith : x₂ ≤ x₃ + 1),
          not_lt.mpr (by linarith : x₃ ≤ x₃ + 1)] }

/-- Any three-point punctured real line `ℝ \ {x₁, x₂, x₃}` (`x₁ < x₂ < x₃`) has exactly `4`
connected components. -/
theorem card_connectedComponents_realPuncturedThree {x₁ x₂ x₃ : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    Nat.card (ConnectedComponents (realPuncturedOpens {x₁, x₂, x₃} (by simp))) = 4 :=
  (Nat.card_congr (equivConnectedComponentsRealPuncturedThree hx₁₂ hx₂₃)).trans (Nat.card_fin 4)

end RealPunctured

/-! ### 3. Regular-Level Diffeomorphism Transfer Builders -/

section RegularLevelTransfer

/-- Construct a `C^∞` diffeomorphism from `N` to the regular level `{w : M // f w = c}`
(equipped with `TauCeti.regularLevelChartedSpace`) from an explicit smooth inverse pair `φ : N → M`
and `ψ : M → N`. -/
noncomputable def regularLevelDiffeomorphOfMaps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (φ : N → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u, f (φ u) = c)
    (hleft : ∀ u, ψ (φ u) = u)
    (hright : ∀ w, f w = c → φ (ψ w) = w) :
    let _ := TauCeti.regularLevelChartedSpace (n := d)
      (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simpa [Module.finrank_self] using hn)
    N ≃ₘ^∞⟮J, 𝓘(ℝ, Fin d → ℝ)⟯ {w : M // f w = c} :=
  let hn' : Module.finrank ℝ E - Module.finrank ℝ ℝ = d := by simpa [Module.finrank_self] using hn
  let _ := TauCeti.regularLevelChartedSpace (n := d) (fun x _ ↦ (hf x).of_le (by simp)) hreg hn'
  have hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞
      (Subtype.val : {w : M // f w = c} → M) := by
    exact TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn'
  { toFun := fun u ↦ ⟨φ u, hfφ u⟩
    invFun := fun w ↦ ψ w.1
    left_inv := hleft
    right_inv := fun w ↦ Subtype.ext (hright w.1 w.2)
    contMDiff_toFun := by exact (hEmb.contMDiff_iff_comp).mpr hφ
    contMDiff_invFun := by exact hψ.comp hEmb.contMDiff }

/-- Evaluating `regularLevelDiffeomorphOfMaps` at `u : N` yields `φ u` in `M`. -/
@[simp]
theorem coe_regularLevelDiffeomorphOfMaps_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (φ : N → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u, f (φ u) = c)
    (hleft : ∀ u, ψ (φ u) = u)
    (hright : ∀ w, f w = c → φ (ψ w) = w) (u : N) :
    ((regularLevelDiffeomorphOfMaps hf hreg hn φ hφ ψ hψ hfφ hleft hright u : {w : M // f w = c}) :
      M) = φ u := by
  rw [regularLevelDiffeomorphOfMaps]
  rfl

/-- Evaluating `(regularLevelDiffeomorphOfMaps ...).symm` at `w` yields `ψ w.1` in `N`. -/
theorem regularLevelDiffeomorphOfMaps_symm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (φ : N → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u, f (φ u) = c)
    (hleft : ∀ u, ψ (φ u) = u)
    (hright : ∀ w, f w = c → φ (ψ w) = w) (w : {w : M // f w = c}) :
    let _ := TauCeti.regularLevelChartedSpace (n := d)
      (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simpa [Module.finrank_self] using hn)
    (regularLevelDiffeomorphOfMaps hf hreg hn φ hφ ψ hψ hfφ hleft hright).symm w = ψ w.1 := by
  rw [regularLevelDiffeomorphOfMaps]
  rfl

/-- Construct a `C^∞` diffeomorphism from an open submanifold `U : Opens N` to the regular level
`{w : M // f w = c}` (equipped with `TauCeti.regularLevelChartedSpace`) from smooth inverse maps
`φ : U → M` and `ψ : M → N` taking values in `U` along the level. -/
noncomputable def regularLevelDiffeomorphOpensOfMaps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (U : Opens N)
    (φ : U → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u : U, f (φ u) = c)
    (hmem : ∀ w, f w = c → ψ w ∈ U)
    (hleft : ∀ u : U, ψ (φ u) = u.1)
    (hright : ∀ w (hw : f w = c), φ ⟨ψ w, hmem w hw⟩ = w) :
    let _ := TauCeti.regularLevelChartedSpace (n := d)
      (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simpa [Module.finrank_self] using hn)
    U ≃ₘ^∞⟮J, 𝓘(ℝ, Fin d → ℝ)⟯ {w : M // f w = c} :=
  let hn' : Module.finrank ℝ E - Module.finrank ℝ ℝ = d := by simpa [Module.finrank_self] using hn
  let _ := TauCeti.regularLevelChartedSpace (n := d) (fun x _ ↦ (hf x).of_le (by simp)) hreg hn'
  have hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞
      (Subtype.val : {w : M // f w = c} → M) := by
    exact TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn'
  { toFun := fun u ↦ ⟨φ u, hfφ u⟩
    invFun := fun w ↦ ⟨ψ w.1, hmem w.1 w.2⟩
    left_inv := fun u ↦ Subtype.ext (hleft u)
    right_inv := fun w ↦ Subtype.ext (hright w.1 w.2)
    contMDiff_toFun := by exact (hEmb.contMDiff_iff_comp).mpr hφ
    contMDiff_invFun := by
      exact (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp (hψ.comp hEmb.contMDiff) }

/-- Evaluating `regularLevelDiffeomorphOpensOfMaps` at `u : U` yields `φ u` in `M`. -/
@[simp]
theorem coe_regularLevelDiffeomorphOpensOfMaps_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (U : Opens N)
    (φ : U → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u : U, f (φ u) = c)
    (hmem : ∀ w, f w = c → ψ w ∈ U)
    (hleft : ∀ u : U, ψ (φ u) = u.1)
    (hright : ∀ w (hw : f w = c), φ ⟨ψ w, hmem w hw⟩ = w) (u : U) :
    ((regularLevelDiffeomorphOpensOfMaps hf hreg hn U φ hφ ψ hψ hfφ hmem hleft hright u :
      {w : M // f w = c}) : M) = φ u := by
  rw [regularLevelDiffeomorphOpensOfMaps]
  rfl

/-- Evaluating `(regularLevelDiffeomorphOpensOfMaps ...).symm` at `w` yields `ψ w.1` in `N`. -/
theorem coe_regularLevelDiffeomorphOpensOfMaps_symm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → ℝ} {c : ℝ} {d : ℕ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : TauCeti.IsRegularValue I 𝓘(ℝ) f c)
    (hn : Module.finrank ℝ E - 1 = d)
    (U : Opens N)
    (φ : U → M) (hφ : ContMDiff J I ∞ φ)
    (ψ : M → N) (hψ : ContMDiff I J ∞ ψ)
    (hfφ : ∀ u : U, f (φ u) = c)
    (hmem : ∀ w, f w = c → ψ w ∈ U)
    (hleft : ∀ u : U, ψ (φ u) = u.1)
    (hright : ∀ w (hw : f w = c), φ ⟨ψ w, hmem w hw⟩ = w) (w : {w : M // f w = c}) :
    let _ := TauCeti.regularLevelChartedSpace (n := d)
      (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simpa [Module.finrank_self] using hn)
    ((regularLevelDiffeomorphOpensOfMaps hf hreg hn U φ hφ ψ hψ hfφ hmem hleft hright).symm w :
      N) = ψ w.1 := by
  rw [regularLevelDiffeomorphOpensOfMaps]
  rfl

end RegularLevelTransfer

end Papers.arxiv_2508_01104
