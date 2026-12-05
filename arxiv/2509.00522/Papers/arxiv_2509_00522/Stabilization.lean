module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Papers.arxiv_2509_00522.MassLumping

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stabilization by Local Polynomial Extension

Formalizes Section 4 (`Article.tex:432-463`) of Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. **Element classification & local extension (`\eqref{eq: good_element}`)**:
   large `T_h^L` (`|T ∩ S| ≥ γ |T|`) vs small `T_h^S` elements, disjoint partition
   `T_h = T_h^L ∪ T_h^S`, and local polynomial extension `stabilizedElemPiece`.
2. **Sparsity pattern containment (`Article.tex:441`, citing `[voet2025stabilization]`)**:
   nonzero stabilized mass entries imply co-active unstabilized basis functions on a good target
   element `e' ∈ T_h^L`, so the stabilized consistent mass sparsity pattern is contained in the
   unstabilized consistent mass sparsity pattern (`(M̃_u)_{ij} ≠ 0 → (M_u)_{ij} ≠ 0`).
3. **1D cubic `C^2` extension (`1D_poly_ext.pdf`, `Article.tex:443, 449-451`)**:
   exact piecewise polynomial match to `BSpline.basis Nat.cast 3` on `[3, 4)`, global partition of
   unity, endpoint extension values `(-1/6, 2/3, -5/6, 4/3)` at `t = 2`, strict negativity on
   `(1, 2]` (for `p₀`) and `[7/4, 2]` (for `p₂`), and resulting negative consistent mass entry
   `∫_0^2 p₀(t) p₃(t) dt = -13/315 < 0`.
4. **2D quadratic `C^1` non-conformity (`2D_poly_ext.pdf`, `Article.tex:441, 456-462`)**:
   explicit inter-element jump discontinuity along a shared mesh edge between a locally extended
   quadratic `C^1` tensor-product B-spline cell and an unextended neighboring cell.

## Source correspondence

* Section 4 (`Article.tex:432-463`, `\eqref{eq: good_element}`, `1D_poly_ext.pdf`,
  `2D_poly_ext.pdf`)

## Formalization Notes

None in Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Matrix MeasureTheory ParametricSurface WithLp
open scoped Topology

/-! ### 1. Large/small element partition and local polynomial extension -/

section ElementPartition

/-- Large (good) mesh element predicate `|T ∩ S| ≥ γ |T|` (`\eqref{eq: good_element}`,
`Article.tex:439`) with respect to 2D Lebesgue volume `volume.real`. -/
def IsLargeElement (γ : ℝ) (S T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  γ * volume.real T ≤ volume.real (T ∩ S)

theorem isLargeElement_iff (γ : ℝ) (S T : Set (EuclideanSpace ℝ (Fin 2))) :
    IsLargeElement γ S T ↔ γ * volume.real T ≤ volume.real (T ∩ S) := Iff.rfl

/-- Large element subset `T_h^L` of the active mesh `T_h` (`Article.tex:441`). -/
def largeElements {ι : Type*} (mesh : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ IsLargeElement γ S (elem e)] : Finset ι :=
  mesh.filter fun e ↦ IsLargeElement γ S (elem e)

/-- Small element subset `T_h^S` of the active mesh `T_h` (`Article.tex:441`). -/
def smallElements {ι : Type*} (mesh : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ IsLargeElement γ S (elem e)] : Finset ι :=
  mesh.filter fun e ↦ ¬ IsLargeElement γ S (elem e)

theorem disjoint_large_smallElements {ι : Type*} (mesh : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ IsLargeElement γ S (elem e)] :
    Disjoint (largeElements mesh elem γ S) (smallElements mesh elem γ S) :=
  Finset.disjoint_filter.mpr fun _ _ hL hS ↦ hS hL

theorem union_large_smallElements {ι : Type*} [DecidableEq ι] (mesh : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ IsLargeElement γ S (elem e)] :
    largeElements mesh elem γ S ∪ smallElements mesh elem γ S = mesh :=
  Finset.filter_union_filter_not_eq _ _

/-- Locally extended polynomial piece on element `e` pulled from target `extTarget e`. -/
def stabilizedElemPiece {ι : Type*} {m : ℕ} (extTarget : ι → ι)
    (polyPiece : ι → Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (e : ι) (i : Fin m) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  polyPiece (extTarget e) i

theorem stabilizedElemPiece_def {ι : Type*} {m : ℕ} (extTarget : ι → ι)
    (polyPiece : ι → Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (e : ι) (i : Fin m) :
    stabilizedElemPiece extTarget polyPiece e i = polyPiece (extTarget e) i := by rfl

end ElementPartition

/-! ### 2. Sparsity pattern containment (Section 4) -/

section SparsityContainment

/-- Elementwise consistent displacement mass integral over `T ∩ S` for local shape functions
`f, g`. -/
def elemDispMassIntegral (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S T : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ ξ in T ∩ S, rhou ξ * f ξ * g ξ * surfaceAreaElement F ξ

theorem elemDispMassIntegral_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S T : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    elemDispMassIntegral F S T rhou f g =
      ∫ ξ in T ∩ S, rhou ξ * f ξ * g ξ * surfaceAreaElement F ξ := by rfl

private lemma elemDispMassIntegral_eq_zero_of_zero
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S T : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hzero : f = 0 ∨ g = 0) :
    elemDispMassIntegral F S T rhou f g = 0 := by
  rw [elemDispMassIntegral_def]
  rcases hzero with rfl | rfl <;> simp

/-- **Sparsity pattern containment (`Article.tex:441`, citing `[voet2025stabilization]`):**
if the assembled stabilized element mass `(M̃_u)_{ij}` is nonzero, then there exists a good
element `e' ∈ T_h^L` where BOTH unstabilized polynomial pieces `polyPiece e' i` and
`polyPiece e' j` are nonzero. -/
theorem sparsity_pattern_containment_of_localExtension {ι : Type*} {m : ℕ}
    (mesh : Finset ι) (elem : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (extTarget : ι → ι) (good : ι → Prop) (hgood : ∀ e ∈ mesh, good (extTarget e))
    (polyPiece : ι → Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin m)
    (hne : (∑ e ∈ mesh, elemDispMassIntegral F S (elem e) rhou
      (stabilizedElemPiece extTarget polyPiece e i)
      (stabilizedElemPiece extTarget polyPiece e j)) ≠ 0) :
    ∃ e' : ι, good e' ∧ polyPiece e' i ≠ 0 ∧ polyPiece e' j ≠ 0 := by
  obtain ⟨e, he, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨extTarget e, hgood e he, ?_, ?_⟩
  · intro hi
    exact he_ne (elemDispMassIntegral_eq_zero_of_zero F S (elem e) rhou (Or.inl hi))
  · intro hj
    exact he_ne (elemDispMassIntegral_eq_zero_of_zero F S (elem e) rhou (Or.inr hj))

/-- Explicit consistent-mass sparsity containment (`Article.tex:441`): if `(M̃_u)_{ij} ≠ 0` on a
trimmed mesh, then both `B_i` and `B_j` share positive-measure support on a good element
`e' ∈ T_h^L`, so the unstabilized consistent mass entry satisfies `(M_u)_{ij} ≠ 0`. -/
theorem dispMassBlock_stabilized_sparsity_subset {ι : Type*} {m : ℕ}
    (mesh : Finset ι) (elem : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (rhou : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (polyPiece : ι → Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (extTarget : ι → ι)
    (largeSet : Finset ι) (hlarge : ∀ e ∈ mesh, extTarget e ∈ largeSet)
    (hmS : MeasurableSet S)
    (hB_match : ∀ e ∈ largeSet, ∀ k, ∀ ξ ∈ elem e ∩ S, B k ξ = polyPiece e k ξ)
    (hB_nn : ∀ k, ∀ ξ ∈ S, 0 ≤ B k ξ)
    (hρ : ∀ ξ ∈ S, 0 < rhou ξ) (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0)
    (hpos_good : ∀ e ∈ largeSet, ∀ a b,
      polyPiece e a ≠ 0 → polyPiece e b ≠ 0 →
        0 < volume {ξ ∈ elem e ∩ S | 0 < polyPiece e a ξ ∧ 0 < polyPiece e b ξ})
    (i j : Fin m)
    (hint : IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S)
    (hne : (∑ e ∈ mesh, elemDispMassIntegral F S (elem e) rhou
      (stabilizedElemPiece extTarget polyPiece e i)
      (stabilizedElemPiece extTarget polyPiece e j)) ≠ 0) :
    dispMassBlock F S rhou B i j ≠ 0 := by
  obtain ⟨e', he', hi, hj⟩ := sparsity_pattern_containment_of_localExtension mesh elem S F rhou
    extTarget (fun e ↦ e ∈ largeSet) hlarge polyPiece i j hne
  let integrand := fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ
  have hnn : 0 ≤ᵐ[volume.restrict S] integrand := by
    change ∀ᵐ ξ ∂volume.restrict S, 0 ≤ integrand ξ
    rw [ae_restrict_iff' hmS]
    exact Filter.Eventually.of_forall fun ξ hξ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hρ ξ hξ).le
      (hB_nn i ξ hξ)) (hB_nn j ξ hξ)) (surfaceAreaElement_nonneg F ξ)
  suffices hpos : 0 < dispMassBlock F S rhou B i j from hpos.ne'
  rw [dispMassBlock_apply, setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hvol := hpos_good e' he' i j hi hj
  refine hvol.trans_le (measure_mono fun ξ hξ ↦ ?_)
  have hSξ : ξ ∈ S := hξ.1.2
  have hBi : 0 < B i ξ := (hB_match e' he' i ξ hξ.1).symm ▸ hξ.2.1
  have hBj : 0 < B j ξ := (hB_match e' he' j ξ hξ.1).symm ▸ hξ.2.2
  have harea : 0 < surfaceAreaElement F ξ :=
    (surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hSξ)
  exact ⟨(mul_pos (mul_pos (mul_pos (hρ ξ hSξ) hBi) hBj) harea).ne', hSξ⟩

end SparsityContainment

/-! ### 3. 1D cubic `C^2` extension and 2D quadratic `C^1` jump (`1D_poly_ext`, `2D_poly_ext`) -/

section ExtensionCounterexamples

/-- Cubic `C^2` uniform B-spline polynomial pieces on `[3, 4]` for uniform integer knots
`k i = i` (`1D_poly_ext.pdf`, `Article.tex:449-451`), in local coordinate `t = x - 3`. -/
def uniformCubicBSplinePoly (r : Fin 4) (t : ℝ) : ℝ :=
  match r with
  | 0 => (1 - t) ^ 3 / 6
  | 1 => (3 * t ^ 3 - 6 * t ^ 2 + 4) / 6
  | 2 => (-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6
  | 3 => t ^ 3 / 6

theorem uniformCubicBSplinePoly_def (r : Fin 4) (t : ℝ) :
    uniformCubicBSplinePoly r t =
      match r with
      | 0 => (1 - t) ^ 3 / 6
      | 1 => (3 * t ^ 3 - 6 * t ^ 2 + 4) / 6
      | 2 => (-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6
      | 3 => t ^ 3 / 6 := by rfl

private lemma bspline_zero_natCast_eq_ite {k : ℕ} {x : ℝ} (hx0 : (k : ℝ) ≤ x)
    (hx1 : x < (k : ℝ) + 1) (m : ℕ) :
    BSpline.basis Nat.cast 0 m x = if m = k then 1 else 0 := by
  rw [BSpline.basis_zero_apply]
  by_cases hm : m = k
  · subst hm
    simp [hx0, hx1]
  · simp only [hm, ↓reduceIte]
    split_ifs with h
    · exfalso
      rw [Nat.cast_add, Nat.cast_one] at h
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith [h.2]
      · have hgt' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        linarith [h.1]
    · rfl

/-- **Figure `1D_poly_ext.pdf` exact cubic `C^2` spline representation:**
for the uniform integer knot vector `k_unif i = (i : ℝ)`, on the good interval `[3, 4)` the
four active cubic B-splines `BSpline.basis Nat.cast 3 r x` coincide with
`uniformCubicBSplinePoly r (x - 3)`. -/
theorem uniformCubicBSpline_eq_poly {x : ℝ} (hx0 : 3 ≤ x) (hx1 : x < 4) (r : Fin 4) :
    BSpline.basis Nat.cast 3 r x = uniformCubicBSplinePoly r (x - 3) := by
  have hb0 : ∀ m : ℕ, BSpline.basis Nat.cast 0 m x = if m = 3 then 1 else 0 :=
    bspline_zero_natCast_eq_ite (k := 3) (by norm_num; exact hx0) (by norm_num; exact hx1)
  have hb1 : ∀ m : ℕ, BSpline.basis Nat.cast 1 m x =
      if m = 2 then (4 - x) else if m = 3 then (x - 3) else 0 := fun m ↦ by
    rw [BSpline.basis_succ_apply, hb0 m, hb0 (m + 1)]
    rcases eq_or_ne m 2 with rfl | h2
    · norm_num
    · rcases eq_or_ne m 3 with rfl | h3
      · norm_num
      · simp [h2, h3, show m + 1 ≠ 3 by omega]
  have hb2 : ∀ m : ℕ, BSpline.basis Nat.cast 2 m x =
      if m = 1 then (4 - x) ^ 2 / 2
      else if m = 2 then (-2 * (x - 3) ^ 2 + 2 * (x - 3) + 1) / 2
      else if m = 3 then (x - 3) ^ 2 / 2 else 0 := fun m ↦ by
    rw [BSpline.basis_succ_apply, hb1 m, hb1 (m + 1)]
    rcases eq_or_ne m 1 with rfl | h1
    · norm_num; ring
    · rcases eq_or_ne m 2 with rfl | h2
      · norm_num; ring
      · rcases eq_or_ne m 3 with rfl | h3
        · norm_num; ring
        · simp [h1, h2, h3, show m + 1 ≠ 2 by omega, show m + 1 ≠ 3 by omega]
  fin_cases r <;>
    · rw [BSpline.basis_succ_apply, hb2, hb2]
      norm_num [uniformCubicBSplinePoly]
      ring

/-- **Figure `1D_poly_ext.pdf` properties (`Article.tex:443, 449-451`):**
extending the 1D cubic `C^2` splines from `[0, 1]` into `[1, 2]` (1) preserves the partition of
unity `∑ r, p_r(t) = 1` globally, (2) attains exact endpoint values `-1/6, 2/3, -5/6, 4/3` at
`t = 2`, and (3) loses nonnegativity (`p₀(t) < 0` on `(1, 2]`, and `p₂(t) < 0` on `[7/4, 2]`). -/
theorem uniformCubicExtension_partition_and_negativity :
    (∀ t : ℝ, ∑ r : Fin 4, uniformCubicBSplinePoly r t = 1) ∧
      (uniformCubicBSplinePoly 0 2 = -1 / 6 ∧ uniformCubicBSplinePoly 1 2 = 2 / 3 ∧
        uniformCubicBSplinePoly 2 2 = -5 / 6 ∧ uniformCubicBSplinePoly 3 2 = 4 / 3) ∧
      (∀ t ∈ Set.Ioc (1 : ℝ) 2, uniformCubicBSplinePoly 0 t < 0) ∧
      (∀ t ∈ Set.Icc (7 / 4 : ℝ) 2, uniformCubicBSplinePoly 2 t < 0) := by
  refine ⟨fun t ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [Fin.sum_univ_four, uniformCubicBSplinePoly]; ring
  · norm_num [uniformCubicBSplinePoly]
  · simp only [uniformCubicBSplinePoly]
    have h1 : 1 - t < 0 := by linarith [ht.1]
    have hsq : 0 < (1 - t) ^ 2 := sq_pos_of_neg h1
    have hcub : (1 - t) ^ 3 < 0 := by rw [pow_succ]; nlinarith
    linarith
  · simp only [uniformCubicBSplinePoly]
    have hfac : -3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1 = 4 - 3 * (t - 1) ^ 2 * (t + 1) := by ring
    have hlo : (3 / 4 : ℝ) ≤ t - 1 := by linarith [ht.1]
    have hpos : 0 < t + 1 := by linarith [ht.1]
    have h1 : (9 / 16 : ℝ) ≤ (t - 1) ^ 2 := by nlinarith
    have h2 : (11 / 4 : ℝ) ≤ t + 1 := by linarith [ht.1]
    have h3 : (4 : ℝ) < 3 * (t - 1) ^ 2 * (t + 1) := by nlinarith
    linarith

/-- **Negative consistent mass entry induced by polynomial extension (`Article.tex:443`):**
because `p₀` turns negative on `(1, 2]` while `p₃ > 0`, the stabilized consistent mass entry
`∫_0^2 p₀(t) p₃(t) dt = -13 / 315 < 0` across the union of the good cell `[0, 1]` and its
extended neighbor `[1, 2]`. -/
theorem uniformCubicExtension_neg_consistentMassEntry :
    (∫ t in Set.Ioo (0 : ℝ) 2,
        uniformCubicBSplinePoly 0 t * uniformCubicBSplinePoly 3 t) = -13 / 315 ∧
      (∫ t in Set.Ioo (0 : ℝ) 2,
        uniformCubicBSplinePoly 0 t * uniformCubicBSplinePoly 3 t) < 0 := by
  have heq :
      (fun t : ℝ ↦ uniformCubicBSplinePoly 0 t * uniformCubicBSplinePoly 3 t) =
        fun t : ℝ ↦ (t ^ 3 - 3 * t ^ 4 + 3 * t ^ 5 - t ^ 6) / 36 := by
    ext t
    simp only [uniformCubicBSplinePoly]
    ring
  have hval :
      (∫ t in Set.Ioo (0 : ℝ) 2,
          uniformCubicBSplinePoly 0 t * uniformCubicBSplinePoly 3 t) = -13 / 315 := by
    rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3 / 36) volume 0 2 :=
      ((continuous_pow 3).div_const 36).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ (3 * t ^ 4) / 36) volume 0 2 :=
      ((continuous_const.mul (continuous_pow 4)).div_const 36).intervalIntegrable _ _
    have hi5 : IntervalIntegrable (fun t : ℝ ↦ (3 * t ^ 5) / 36) volume 0 2 :=
      ((continuous_const.mul (continuous_pow 5)).div_const 36).intervalIntegrable _ _
    have hi6 : IntervalIntegrable (fun t : ℝ ↦ t ^ 6 / 36) volume 0 2 :=
      ((continuous_pow 6).div_const 36).intervalIntegrable _ _
    have hsplit :
        (fun t : ℝ ↦ (t ^ 3 - 3 * t ^ 4 + 3 * t ^ 5 - t ^ 6) / 36) =
          fun t : ℝ ↦ t ^ 3 / 36 - (3 * t ^ 4) / 36 + (3 * t ^ 5) / 36 - t ^ 6 / 36 := by
      ext t; ring
    rw [hsplit, intervalIntegral.integral_sub ((hi3.sub hi4).add hi5) hi6,
      intervalIntegral.integral_add (hi3.sub hi4) hi5, intervalIntegral.integral_sub hi3 hi4]
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Quadratic `C^1` uniform B-spline representation on `[2, 3)`:
for `x ∈ [2, 3)`, `BSpline.basis Nat.cast 2 0 x = (3 - x)^2 / 2` and
`BSpline.basis Nat.cast 2 2 x = (x - 2)^2 / 2`. -/
theorem uniformQuadraticBSpline_eq_poly {x : ℝ} (hx0 : 2 ≤ x) (hx1 : x < 3) :
    BSpline.basis Nat.cast 2 0 x = (3 - x) ^ 2 / 2 ∧
      BSpline.basis Nat.cast 2 2 x = (x - 2) ^ 2 / 2 := by
  have hb0 : ∀ m : ℕ, BSpline.basis Nat.cast 0 m x = if m = 2 then 1 else 0 :=
    bspline_zero_natCast_eq_ite (k := 2) (by norm_num; exact hx0) (by norm_num; exact hx1)
  have hb1 : ∀ m : ℕ, BSpline.basis Nat.cast 1 m x =
      if m = 1 then (3 - x) else if m = 2 then (x - 2) else 0 := fun m ↦ by
    rw [BSpline.basis_succ_apply, hb0 m, hb0 (m + 1)]
    rcases eq_or_ne m 1 with rfl | h1
    · norm_num
    · rcases eq_or_ne m 2 with rfl | h2
      · norm_num
      · simp [h1, h2, show m + 1 ≠ 2 by omega]
  constructor
  · rw [BSpline.basis_succ_apply, hb1 0, hb1 1]; norm_num; ring
  · rw [BSpline.basis_succ_apply, hb1 2, hb1 3]; norm_num; ring

/-- **Figure `2D_poly_ext.pdf` non-conformity (`Article.tex:441, 456-462`):**
extending a quadratic `C^1` 2D tensor-product B-spline (`BSpline.tensorBasis`) from a good cell
`[2, 3) × [2, 3)` into a small trimmed neighbor `[2, 3) × [3, 4)` while an adjacent cell
`[1, 2) × [3, 4)` keeps the unextended B-spline creates a jump discontinuity along the shared
vertical mesh edge `{2} × (3, 4)`, so the stabilized field fails `ContinuousAt` (and hence
`ContinuousOn`). -/
theorem tensorExtension_nonconforming_jump :
    let qExt : ℝ → ℝ := fun y ↦ (y - 2) ^ 2 / 2
    let b1 : ℝ → ℝ := BSpline.basis Nat.cast 2 0
    let uStab : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ξ ↦ if 2 ≤ ξ 0 then b1 (ξ 0) * qExt (ξ 1) else
        BSpline.tensorBasis (fun i ↦ BSpline.basis Nat.cast 2 i)
          (fun j ↦ BSpline.basis Nat.cast 2 j) (0, 2) (ξ 0, ξ 1)
    ∃ p : EuclideanSpace ℝ (Fin 2), p 0 = 2 ∧ p 1 ∈ Set.Ioo (3 : ℝ) 4 ∧
      ¬ ContinuousAt uStab p := by
  intro qExt b1 uStab
  let b2 : ℝ → ℝ := BSpline.basis Nat.cast 2 2
  let p : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2, 7 / 2]
  refine ⟨p, by simp [p], by simp [p]; norm_num, fun hcont ↦ ?_⟩
  have hb1_2 : b1 2 = 1 / 2 := by
    have h := (uniformQuadraticBSpline_eq_poly (x := 2) le_rfl (by norm_num)).1
    simpa [b1] using h.trans (by norm_num)
  have hp_val : uStab p = 9 / 16 := by
    have hp0 : (2 : ℝ) ≤ p 0 := by simp [p]
    have hp1 : p 1 = 7 / 2 := by simp [p]
    simp only [uStab, hp0, ↓reduceIte, hp1]
    rw [show p 0 = 2 from by simp [p], hb1_2]
    norm_num [qExt]
  have hb0_left : ∀ x : ℝ, x ∈ Set.Ico (1 : ℝ) 2 →
      b1 x = (-2 * x ^ 2 + 6 * x - 3) / 2 := fun x hx ↦ by
    have hb0 : ∀ m : ℕ, BSpline.basis Nat.cast 0 m x = if m = 1 then 1 else 0 :=
      bspline_zero_natCast_eq_ite (k := 1) (by norm_num; exact hx.1) (by norm_num; exact hx.2)
    have hb1' : ∀ m : ℕ, BSpline.basis Nat.cast 1 m x =
        if m = 0 then (2 - x) else if m = 1 then (x - 1) else 0 := fun m ↦ by
      rw [BSpline.basis_succ_apply, hb0 m, hb0 (m + 1)]
      rcases eq_or_ne m 0 with rfl | h0
      · norm_num
      · rcases eq_or_ne m 1 with rfl | h1
        · norm_num
        · simp [h0, h1]
    change BSpline.basis Nat.cast 2 0 x = _
    rw [BSpline.basis_succ_apply, hb1' 0, hb1' 1]
    norm_num; ring
  have hlim_b2 : b2 (7 / 2) = 3 / 4 := by
    have h0_3 : ∀ m : ℕ, BSpline.basis Nat.cast 0 m (7 / 2) = if m = 3 then 1 else 0 :=
      bspline_zero_natCast_eq_ite (k := 3) (by norm_num) (by norm_num)
    have h1_3 : ∀ m : ℕ, BSpline.basis Nat.cast 1 m (7 / 2) =
        if m = 2 then (1 / 2 : ℝ) else if m = 3 then (1 / 2 : ℝ) else 0 :=
      fun m ↦ by
        rw [BSpline.basis_succ_apply, h0_3 m, h0_3 (m + 1)]
        rcases eq_or_ne m 2 with rfl | h2
        · norm_num
        · rcases eq_or_ne m 3 with rfl | h3
          · norm_num
          · simp [h2, h3, show m + 1 ≠ 3 by omega]
    change BSpline.basis Nat.cast 2 2 (7 / 2) = 3 / 4
    rw [BSpline.basis_succ_apply, h1_3 2, h1_3 3]
    norm_num
  have hseq : Filter.Tendsto (fun n : ℕ ↦ toLp 2 ![2 - ((n : ℝ) + 2)⁻¹, 7 / 2])
      Filter.atTop (𝓝 p) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 2 - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinv
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (7 / 2 : ℝ)) Filter.atTop (𝓝 (7 / 2)) :=
      tendsto_const_nhds
    have hpi : Filter.Tendsto (fun n : ℕ ↦ ![2 - ((n : ℝ) + 2)⁻¹, 7 / 2])
        Filter.atTop (𝓝 ![2, 7 / 2]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i <;> [exact h0; exact h1]
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hpi
  have hu_comp := hcont.tendsto.comp hseq
  have hval : Filter.Tendsto
      (fun n : ℕ ↦ uStab (toLp 2 ![2 - ((n : ℝ) + 2)⁻¹, 7 / 2])) Filter.atTop (𝓝 (3 / 8)) := by
    have heq : ∀ n : ℕ, uStab (toLp 2 ![2 - ((n : ℝ) + 2)⁻¹, 7 / 2]) =
        ((-2 * (2 - ((n : ℝ) + 2)⁻¹) ^ 2 + 6 * (2 - ((n : ℝ) + 2)⁻¹) - 3) / 2) * (3 / 4) :=
      fun n ↦ by
        have hn_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have hn_le1 : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (by positivity)]; linarith
        have hlt2 : ¬ (2 : ℝ) ≤ 2 - ((n : ℝ) + 2)⁻¹ := by linarith
        have hmem : 2 - ((n : ℝ) + 2)⁻¹ ∈ Set.Ico (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        simp only [uStab, Matrix.cons_val_zero, Matrix.cons_val_one, hlt2, ↓reduceIte,
          BSpline.tensorBasis_apply]
        change b1 (2 - ((n : ℝ) + 2)⁻¹) * b2 (7 / 2) = _
        rw [hb0_left _ hmem, hlim_b2]
    simp_rw [heq]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx : Filter.Tendsto (fun n : ℕ ↦ 2 - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinv
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦
          ((-2 * (2 - ((n : ℝ) + 2)⁻¹) ^ 2 + 6 * (2 - ((n : ℝ) + 2)⁻¹) - 3) / 2) * (3 / 4))
        Filter.atTop
        (𝓝 (((-2 * (2 : ℝ) ^ 2 + 6 * (2 : ℝ) - 3) / 2) * (3 / 4))) :=
      ((((tendsto_const_nhds.mul (hx.pow 2)).add (tendsto_const_nhds.mul hx)).sub
        tendsto_const_nhds).div_const 2).mul_const _
    convert hlim using 2
    norm_num
  have hneq := tendsto_nhds_unique hu_comp hval
  rw [hp_val] at hneq
  norm_num at hneq

end ExtensionCounterexamples

end Papers.arxiv_2509_00522
