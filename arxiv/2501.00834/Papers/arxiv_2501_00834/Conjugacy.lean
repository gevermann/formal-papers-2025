module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.SinglePerturbation
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2501_00834.ParallelGluing

/-!
# Inverse Shadowing and Topological Conjugacy Properties

Formalization of Proposition `\ref{p:inv}` and Section 6.1 (`\label{s:conj}`, including the
examples after Question `\ref{q:conj-h}` and Proposition `\ref{p:conj}`) of Michael Blank,
*Inheritance of shadowing for dynamical semigroups* (`arXiv:2501.00834v1`).

## Main declarations

- **Inverse shadowing (Proposition `\ref{p:inv}`)**: `HasShadowingProp.inv_of_biLipschitz` and
  `hasShadowingProp_inv_iff_of_biLipschitz` for bi-Lipschitz bijections `e : X ≃ X`.
- **Topological conjugacy and Question `\ref{q:conj-h}` examples**: `IsTopologicallyConjugate`,
  `negOnePoint`, `mulTwoOnePoint`, `negOnePoint_not_isTopologicallyConjugate_mulTwoOnePoint`,
  `isTopologicallyConjugate_add_one_add_two`, `hyperbolicConj`, `hyperbolicConjHomeomorph`,
  `hyperbolicConj_not_lipschitz`, and `isTopologicallyConjugate_two_mul_three_mul`.
- **Uniformly conjugate systems (Proposition `\ref{p:conj}`)**:
  `hasNAShadowingProp_iff_of_uniformConjugacy`,
  `hasNAShadowingProp_iff_of_constUniformConjugacy`,
  `hasShadowingProp_iff_of_commonUniformConjugacy`,
  `hasShadowingProp_iff_of_uniformConjugacy` (`\label{e:u-dist1}` for indexed multi-generator
  families), `uniformConjugacy_cross_dist_eq`, `exists_multigenerator_uniformConjugacy_witness`,
  and `exists_pairwise_isometric_conjugate_not_equiv_shadowing`.

## Source correspondence

- Proposition `\ref{p:inv}` (lines 769–791): inverse map inheritance of `(α, β)`-shadowing.
- Section 6.1 (`\label{s:conj}`, lines 793–864): topological conjugacy, Question `\ref{q:conj-h}`
  examples on `OnePoint ℝ` and `ℝ`, and Proposition `\ref{p:conj}` (including the `x = x'`
  constancy consequence of Eq. `(e:u-dist1)` and the `Fin 4` failure of pairwise isometric
  conjugacy when `(e:u-dist1)` is omitted).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology OnePoint

/-! ### 1. Shadowing for the inverse of a bi-Lipschitz bijection (Proposition `\ref{p:inv}`) -/

section InverseShadowing
variable {X : Type*} [PseudoMetricSpace X]

private lemma biLipschitz_equiv_symm {e : X ≃ X} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x y : X, C⁻¹ * dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y)
    (u v : X) :
    C⁻¹ * dist u v ≤ dist (e.symm u) (e.symm v) ∧
      dist (e.symm u) (e.symm v) ≤ C * dist u v := by
  have h1 := (hC (e.symm u) (e.symm v)).1
  have h2 := (hC (e.symm u) (e.symm v)).2
  simp only [Equiv.apply_symm_apply] at h1 h2
  exact ⟨(inv_mul_le_iff₀ hC0).mpr h2, (inv_mul_le_iff₀ hC0).mp h1⟩

private lemma stepGap_reflect_bounds {e : X ≃ X} {C : ℝ}
    (hC : ∀ x y : X, C⁻¹ * dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y)
    (y : ℤ → X) (k : ℤ) :
    C⁻¹ * stepGap {(e.symm : X → X)} (y (-k - 1)) (y (-k)) ≤
        stepGap {(e : X → X)} (y (-k)) (y (-(k + 1))) ∧
      stepGap {(e : X → X)} (y (-k)) (y (-(k + 1))) ≤
        C * stepGap {(e.symm : X → X)} (y (-k - 1)) (y (-k)) := by
  simp only [stepGap_singleton]
  have hm : -(k + 1) = -k - 1 := by ring
  rw [hm]
  have hb := hC (y (-k)) (e.symm (y (-k - 1)))
  rw [Equiv.apply_symm_apply, dist_comm (y (-k)) (e.symm (y (-k - 1)))] at hb
  exact ⟨hb.1, hb.2⟩

private lemma perturbationSet_reflect_eq {e : X ≃ X} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x y : X, C⁻¹ * dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y)
    (y : ℤ → X) {m₀ : ℤ} (hm₀ : perturbationSet {(e.symm : X → X)} y = {m₀}) :
    perturbationSet {(e : X → X)} (fun k ↦ y (-k)) = {-m₀ - 1} := by
  have hCinv : 0 < C⁻¹ := inv_pos.mpr hC0
  ext k
  simp only [mem_perturbationSet_iff, mem_singleton_iff]
  have hb := stepGap_reflect_bounds hC y k
  have hpos : 0 < stepGap {(e : X → X)} (y (-k)) (y (-(k + 1))) ↔
      0 < stepGap {(e.symm : X → X)} (y (-k - 1)) (y (-k)) :=
    ⟨fun h ↦ pos_of_mul_pos_right (h.trans_le hb.2) hC0.le,
     fun h ↦ (mul_pos hCinv h).trans_le hb.1⟩
  have hmem : 0 < stepGap {(e.symm : X → X)} (y (-k - 1)) (y (-k)) ↔ -k - 1 = m₀ := by
    have h1 := Set.ext_iff.mp hm₀ (-k - 1)
    simpa only [mem_perturbationSet_iff, show -k - 1 + 1 = -k by ring,
      mem_singleton_iff] using h1
  rw [hpos, hmem]
  omega

/-- If a bijection `e : X ≃ X` satisfies the two-sided bi-Lipschitz bound
and `{e}` has `(α, β)`-shadowing, then `{e.symm}` also has `(α, β)`-shadowing
(Proposition `\ref{p:inv}`). -/
theorem HasShadowingProp.inv_of_biLipschitz {e : X ≃ X} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x y : X, C⁻¹ * dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y)
    {α : PseudoType} {β : ShadowType}
    (h : HasShadowingProp ({(e : X → X)} : Set (X → X)) α β) :
    HasShadowingProp ({(e.symm : X → X)} : Set (X → X)) α β := by
  rw [hasShadowingProp_iff] at h ⊢
  intro δ hδ
  rcases h δ hδ with ⟨ε₀, hε₀, H₀⟩
  refine ⟨ε₀ / C, div_pos hε₀ hC0, fun y hy ↦ ?_⟩
  let x : ℤ → X := fun k ↦ y (-k)
  have hx : IsPseudoTrajectory {(e : X → X)} α ε₀ x := by
    cases α with
    | uniform =>
      rw [isPseudoTrajectory_uniform_iff] at hy ⊢
      intro k
      have hk := hy (-k - 1); rw [show -k - 1 + 1 = -k by ring] at hk
      exact (stepGap_reflect_bounds hC y k).2.trans
        ((mul_le_mul_of_nonneg_left hk hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))
    | average =>
      rw [isPseudoTrajectory_average_iff] at hy ⊢
      rcases hy with ⟨hBdd, havg⟩
      rcases hasBoundedGaps_iff.mp hBdd with ⟨B, hB0, hB⟩
      refine ⟨hasBoundedGaps_iff.mpr ⟨C * B, mul_nonneg hC0.le hB0, fun k ↦ by
        have hk := hB (-k - 1); rw [show -k - 1 + 1 = -k by ring] at hk
        exact (stepGap_reflect_bounds hC y k).2.trans (mul_le_mul_of_nonneg_left hk hC0.le)⟩, ?_⟩
      let u : ℤ → ℝ := fun m ↦ stepGap {(e.symm : X → X)} (y m) (y (m + 1))
      have hu0 : ∀ m, 0 ≤ u m := fun _ ↦ stepGap_nonneg _ _ _
      have hneg : HasCesaroLimsupLe (fun k ↦ u (-k)) (ε₀ / C) :=
        (hasCesaroLimsupLe_neg_iff u (ε₀ / C)).mpr havg
      have hshift : HasCesaroLimsupLe (fun k ↦ u (-(k + 1))) (ε₀ / C) :=
        (hasCesaroLimsupLe_shift_iff_of_nonneg (fun k ↦ hu0 (-k))
          ⟨B, fun k ↦ hB (-k)⟩ 1 (ε₀ / C)).mpr hneg
      have hmul : HasCesaroLimsupLe (fun k ↦ C * u (-(k + 1))) (C * (ε₀ / C)) :=
        hshift.const_mul hC0.le (fun k ↦ hu0 (-(k + 1)))
      rw [mul_div_cancel₀ ε₀ hC0.ne'] at hmul
      refine hmul.mono_left (fun _ ↦ stepGap_nonneg _ _ _) fun k ↦ ?_
      have hb := (stepGap_reflect_bounds hC y k).2
      simpa only [u, x, show -(k + 1) = -k - 1 by ring, show -k - 1 + 1 = -k by ring] using hb
    | single =>
      rw [isPseudoTrajectory_single_iff] at hy ⊢
      rcases hy with ⟨m₀, hm₀⟩
      exact ⟨-m₀ - 1, perturbationSet_reflect_eq hC0 hC y hm₀⟩
    | singleBounded =>
      rw [isPseudoTrajectory_singleBounded_iff] at hy ⊢
      rcases hy with ⟨m₀, hm₀, hgap⟩
      refine ⟨-m₀ - 1, perturbationSet_reflect_eq hC0 hC y hm₀, ?_⟩
      dsimp only [x]
      have h1 : -(-m₀ - 1) = m₀ + 1 := by ring
      rw [h1]
      have hb := (stepGap_reflect_bounds hC y (-m₀ - 1)).2
      rw [h1, add_sub_cancel_right] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_left hgap hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))
  rcases H₀ x hx with ⟨x', hx', hshad⟩
  refine ⟨fun k ↦ x' (-k), ?_, ?_⟩
  · rw [isTrajectory_singleton_iff] at hx' ⊢
    intro k
    have hk := hx' (-(k + 1))
    rw [show -(k + 1) + 1 = -k by ring] at hk
    rw [hk, Equiv.symm_apply_apply]
  · cases β with
    | uniform =>
      rw [shadows_uniform_iff] at hshad ⊢
      exact fun k ↦ by simpa only [x, neg_neg] using hshad (-k)
    | average =>
      rw [shadows_average_iff] at hshad ⊢
      simpa only [x, neg_neg] using
        (hasCesaroLimsupLe_neg_iff (fun k ↦ dist (x' k) (x k)) δ).mpr hshad
    | limit =>
      rw [shadows_limit_iff] at hshad ⊢
      exact ⟨by simpa only [x, neg_neg] using hshad.2,
        by simpa only [x, neg_neg] using hshad.1⟩

/-- Equivalence form of Proposition `\ref{p:inv}`: for a bi-Lipschitz bijection `e : X ≃ X`,
`{e}` and `{e.symm}` have the exact same `(α, β)`-shadowing properties. -/
theorem hasShadowingProp_inv_iff_of_biLipschitz {e : X ≃ X} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x y : X, C⁻¹ * dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y)
    (α : PseudoType) (β : ShadowType) :
    HasShadowingProp ({(e : X → X)} : Set (X → X)) α β ↔
      HasShadowingProp ({(e.symm : X → X)} : Set (X → X)) α β :=
  ⟨HasShadowingProp.inv_of_biLipschitz hC0 hC, fun h ↦ by
    simpa only [Equiv.symm_symm] using h.inv_of_biLipschitz hC0 (biLipschitz_equiv_symm hC0 hC)⟩

end InverseShadowing

/-! ### 2. Topological conjugacy and Question `\ref{q:conj-h}` examples (Section 6.1) -/

section TopologicalConjugacy

/-- Two continuous self-maps `f : X → X` and `g : Y → Y` are topologically conjugate if there
exists a homeomorphism `h : X ≃ₜ Y` such that `h (f x) = g (h x)` for all `x : X`. -/
def IsTopologicallyConjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, ∀ x : X, h (f x) = g (h x)

lemma isTopologicallyConjugate_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) :
    IsTopologicallyConjugate f g = ∃ h : X ≃ₜ Y, ∀ x : X, h (f x) = g (h x) := by rfl

@[simp, grind =] lemma isTopologicallyConjugate_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y} :
    IsTopologicallyConjugate f g ↔ ∃ h : X ≃ₜ Y, ∀ x : X, h (f x) = g (h x) := by exact Iff.rfl

theorem isTopologicallyConjugate_refl {X : Type*} [TopologicalSpace X] (f : X → X) :
    IsTopologicallyConjugate f f := ⟨Homeomorph.refl X, fun _ ↦ rfl⟩

theorem IsTopologicallyConjugate.symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (hfg : IsTopologicallyConjugate f g) :
    IsTopologicallyConjugate g f :=
  let ⟨h, hh⟩ := hfg
  ⟨h.symm, fun y ↦ h.injective (by simp only [Homeomorph.apply_symm_apply, hh])⟩

theorem IsTopologicallyConjugate.trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → X} {g : Y → Y} {k : Z → Z}
    (hfg : IsTopologicallyConjugate f g) (hgk : IsTopologicallyConjugate g k) :
    IsTopologicallyConjugate f k :=
  let ⟨h₁, hh₁⟩ := hfg; let ⟨h₂, hh₂⟩ := hgk
  ⟨h₁.trans h₂, fun x ↦ by simp only [Homeomorph.trans_apply, hh₁, hh₂]⟩

/-- Extension of `x ↦ -x` on `ℝ` to a homeomorphism of `OnePoint ℝ`. -/
noncomputable def negOnePoint : OnePoint ℝ ≃ₜ OnePoint ℝ := (Homeomorph.neg ℝ).onePointCongr

lemma negOnePoint_def : negOnePoint = (Homeomorph.neg ℝ).onePointCongr := by rfl
@[simp] lemma negOnePoint_infty : negOnePoint ∞ = ∞ := by simp [negOnePoint_def]
@[simp] lemma negOnePoint_coe (x : ℝ) : negOnePoint (x : OnePoint ℝ) = (-x : ℝ) := by
  simp [negOnePoint_def]

/-- Extension of `x ↦ 2 * x` on `ℝ` to a homeomorphism of `OnePoint ℝ`. -/
noncomputable def mulTwoOnePoint : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).onePointCongr

lemma mulTwoOnePoint_def :
    mulTwoOnePoint = (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).onePointCongr := by rfl
@[simp] lemma mulTwoOnePoint_infty : mulTwoOnePoint ∞ = ∞ := by simp [mulTwoOnePoint_def]
@[simp] lemma mulTwoOnePoint_coe (x : ℝ) : mulTwoOnePoint (x : OnePoint ℝ) = (2 * x : ℝ) := by
  simp [mulTwoOnePoint_def]

/-- The fixed-point set of `negOnePoint` on `OnePoint ℝ` is `{0, ∞}`. -/
theorem fixedPoints_negOnePoint :
    {p : OnePoint ℝ | negOnePoint p = p} = {((0 : ℝ) : OnePoint ℝ), ∞} := by
  ext p; induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    simp only [mem_ofPred_eq, negOnePoint_coe, OnePoint.coe_eq_coe, mem_insert_iff,
      mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The fixed-point set of `mulTwoOnePoint` on `OnePoint ℝ` is `{0, ∞}`. -/
theorem fixedPoints_mulTwoOnePoint :
    {p : OnePoint ℝ | mulTwoOnePoint p = p} = {((0 : ℝ) : OnePoint ℝ), ∞} := by
  ext p; induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    simp only [mem_ofPred_eq, mulTwoOnePoint_coe, OnePoint.coe_eq_coe, mem_insert_iff,
      mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Question `\ref{q:conj-h}` counterexample: `negOnePoint` and `mulTwoOnePoint` have the exact
same fixed-point set `{0, ∞}` on `OnePoint ℝ`, yet are not topologically conjugate because
`negOnePoint` is an involution while `mulTwoOnePoint (mulTwoOnePoint 1) ≠ 1`. -/
theorem negOnePoint_not_isTopologicallyConjugate_mulTwoOnePoint :
    ¬ IsTopologicallyConjugate negOnePoint mulTwoOnePoint := by
  rintro ⟨h, hconj⟩
  have hinv : ∀ p : OnePoint ℝ, negOnePoint (negOnePoint p) = p := fun p ↦ by
    induction p using OnePoint.rec <;> simp
  have h2 : ∀ p : OnePoint ℝ, mulTwoOnePoint (mulTwoOnePoint (h p)) = h p := fun p ↦ by
    rw [← hconj p, ← hconj (negOnePoint p), hinv p]
  have h1 := h2 (h.symm ((1 : ℝ) : OnePoint ℝ))
  simp only [Homeomorph.apply_symm_apply, mulTwoOnePoint_coe, OnePoint.coe_eq_coe] at h1
  norm_num at h1

/-- Example 2 after Question `\ref{q:conj-h}`: the shifts `x ↦ x + 1` and `x ↦ x + 2` on `ℝ`
are topologically conjugate via `x ↦ 2 * x`. -/
theorem isTopologicallyConjugate_add_one_add_two :
    IsTopologicallyConjugate (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x + 2) :=
  ⟨Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero, fun x ↦ by simp only [Homeomorph.coe_mulLeft₀]; ring⟩

/-- Signed power map `h_α(x) = sign(x) * |x|^α` on `ℝ`. -/
noncomputable def hyperbolicConj (α : ℝ) (x : ℝ) : ℝ := Real.sign x * |x| ^ α

lemma hyperbolicConj_def (α : ℝ) (x : ℝ) : hyperbolicConj α x = Real.sign x * |x| ^ α := by rfl
@[simp] lemma hyperbolicConj_zero (α : ℝ) : hyperbolicConj α 0 = 0 := by simp [hyperbolicConj_def]

lemma hyperbolicConj_of_pos {α x : ℝ} (hx : 0 < x) : hyperbolicConj α x = x ^ α := by
  simp [hyperbolicConj_def, Real.sign_of_pos hx, abs_of_pos hx]

lemma hyperbolicConj_of_neg {α x : ℝ} (hx : x < 0) : hyperbolicConj α x = -((-x) ^ α) := by
  simp [hyperbolicConj_def, Real.sign_of_neg hx, abs_of_neg hx]

lemma hyperbolicConj_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    hyperbolicConj α x = x ^ α :=
  (eq_or_lt_of_le hx).elim (by rintro rfl; simp [Real.zero_rpow hα.ne']) hyperbolicConj_of_pos

lemma hyperbolicConj_of_nonpos {α x : ℝ} (hα : 0 < α) (hx : x ≤ 0) :
    hyperbolicConj α x = -((-x) ^ α) :=
  (eq_or_lt_of_le hx).elim (by rintro rfl; simp [Real.zero_rpow hα.ne']) hyperbolicConj_of_neg

private lemma hyperbolicConj_one (x : ℝ) : hyperbolicConj 1 x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hyperbolicConj_of_neg hx]
  · simp
  · simp [hyperbolicConj_of_pos hx]

private lemma hyperbolicConj_comp {α β : ℝ} (x : ℝ) :
    hyperbolicConj β (hyperbolicConj α x) = hyperbolicConj (α * β) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : hyperbolicConj α x = -((-x) ^ α) := hyperbolicConj_of_neg hx
    have hneg : -((-x) ^ α) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hx) α)
    rw [h1, hyperbolicConj_of_neg hneg, neg_neg, ← Real.rpow_mul (neg_nonneg.mpr hx.le),
      hyperbolicConj_of_neg hx]
  · simp
  · have h1 : hyperbolicConj α x = x ^ α := hyperbolicConj_of_pos hx
    have hpos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    rw [h1, hyperbolicConj_of_pos hpos, ← Real.rpow_mul hx.le, hyperbolicConj_of_pos hx]

/-- Continuity of `hyperbolicConj α` on `ℝ` for every `α > 0`. -/
theorem continuous_hyperbolicConj {α : ℝ} (hα : 0 < α) : Continuous (hyperbolicConj α) := by
  have heq : hyperbolicConj α = fun x : ℝ ↦ if 0 ≤ x then x ^ α else -((-x) ^ α) := by
    ext x; by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, hyperbolicConj_of_nonneg hα hx]
    · rw [ite_eq_right hx, hyperbolicConj_of_nonpos hα (le_of_not_ge hx)]
  rw [heq]
  exact Continuous.if_le (Real.continuous_rpow_const hα.le)
    ((Real.continuous_rpow_const hα.le).comp continuous_neg).neg
    continuous_const continuous_id (by rintro x rfl; simp [Real.zero_rpow hα.ne'])

/-- For every `α > 0`, `x ↦ sign(x) * |x|^α` is a homeomorphism `ℝ ≃ₜ ℝ` with inverse
`y ↦ sign(y) * |y|^(α⁻¹)`. -/
noncomputable def hyperbolicConjHomeomorph (α : ℝ) (hα : 0 < α) : ℝ ≃ₜ ℝ where
  toFun := hyperbolicConj α
  invFun := hyperbolicConj α⁻¹
  left_inv x := by rw [hyperbolicConj_comp, mul_inv_cancel₀ hα.ne', hyperbolicConj_one]
  right_inv x := by rw [hyperbolicConj_comp, inv_mul_cancel₀ hα.ne', hyperbolicConj_one]
  continuous_toFun := continuous_hyperbolicConj hα
  continuous_invFun := continuous_hyperbolicConj (inv_pos.mpr hα)

lemma hyperbolicConjHomeomorph_apply (α : ℝ) (hα : 0 < α) (x : ℝ) :
    hyperbolicConjHomeomorph α hα x = hyperbolicConj α x := by rw [hyperbolicConjHomeomorph]; rfl

lemma hyperbolicConj_mul_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (x : ℝ) :
    hyperbolicConj α (c * x) = c ^ α * hyperbolicConj α x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [Real.zero_rpow hα.ne']
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [hyperbolicConj_of_neg (mul_neg_of_pos_of_neg hcpos hx), hyperbolicConj_of_neg hx,
        show -(c * x) = c * -x by ring, Real.mul_rpow (LT.lt.le hcpos) (neg_nonneg.mpr hx.le)]
      ring
    · simp
    · rw [hyperbolicConj_of_pos (mul_pos hcpos hx), hyperbolicConj_of_pos hx,
        Real.mul_rpow (LT.lt.le hcpos) hx.le]

/-- For every `α > 0` with `α ≠ 1`, `hyperbolicConj α` is not globally Lipschitz on `ℝ`. -/
theorem hyperbolicConj_not_lipschitz {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ¬ ∃ K : ℝ, ∀ x y : ℝ, dist (hyperbolicConj α x) (hyperbolicConj α y) ≤ K * dist x y := by
  rintro ⟨K, hK⟩
  set M : ℝ := max K 1
  have hM1 : 0 < M + 1 := by linarith [le_max_right K 1]
  have hbound : ∀ x : ℝ, 0 < x → x ^ (α - 1) ≤ M := fun x hx ↦ by
    have h0 := hK x 0
    simp only [hyperbolicConj_of_pos hx, hyperbolicConj_zero, Real.dist_eq, sub_zero,
      abs_of_pos hx] at h0
    have hpow : x ^ α = x ^ (α - 1) * x := by
      rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']
    rw [abs_of_pos (Real.rpow_pos_of_pos hx α), hpow] at h0
    exact (le_of_mul_le_mul_right h0 hx).trans (le_max_left K 1)
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hpos : 0 < 1 - α := sub_pos.mpr hlt
    let x : ℝ := ((M + 1) ^ (1 - α)⁻¹)⁻¹
    have hx : 0 < x := inv_pos.mpr (Real.rpow_pos_of_pos hM1 _)
    have hxpow : x ^ (α - 1) = M + 1 := by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
      dsimp only [x]
      rw [inv_inv, ← Real.rpow_mul hM1.le, inv_mul_cancel₀ hpos.ne', Real.rpow_one]
    linarith [hbound x hx]
  · have hpos : 0 < α - 1 := sub_pos.mpr hgt
    let x : ℝ := (M + 1) ^ (α - 1)⁻¹
    have hx : 0 < x := Real.rpow_pos_of_pos hM1 _
    have hxpow : x ^ (α - 1) = M + 1 := by
      rw [← Real.rpow_mul hM1.le, inv_mul_cancel₀ hpos.ne', Real.rpow_one]
    linarith [hbound x hx]

/-- Example 3 after Question `\ref{q:conj-h}`: the hyperbolic linear maps `x ↦ 2 * x` and
`x ↦ 3 * x` on `ℝ` are topologically conjugate via the non-Lipschitz homeomorphism
`hyperbolicConjHomeomorph (Real.log 3 / Real.log 2)`. -/
theorem isTopologicallyConjugate_two_mul_three_mul :
    IsTopologicallyConjugate (fun x : ℝ ↦ 2 * x) (fun x : ℝ ↦ 3 * x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα : 0 < Real.log 3 / Real.log 2 := div_pos hlog3 hlog2
  refine ⟨hyperbolicConjHomeomorph (Real.log 3 / Real.log 2) hα, fun x ↦ ?_⟩
  simp only [hyperbolicConjHomeomorph_apply]
  rw [hyperbolicConj_mul_nonneg hα zero_le_two x, Real.rpow_def_of_pos zero_lt_two,
    mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by norm_num)]

end TopologicalConjugacy

/-! ### 3. Shadowing for uniformly conjugate systems (Proposition `\ref{p:conj}`) -/

section UniformConjugacy

private lemma shadows_of_dist_le_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C δ : ℝ} (hC0 : 0 < C) {x' x : ℤ → X} {y' y : ℤ → Y}
    (hdist : ∀ k : ℤ, dist (y' k) (y k) ≤ C * dist (x' k) (x k))
    {β : ShadowType} (hshad : Shadows β (δ / C) x' x) : Shadows β δ y' y := by
  cases β with
  | uniform =>
    rw [shadows_uniform_iff] at hshad ⊢
    exact fun k ↦ (hdist k).trans
      ((mul_le_mul_of_nonneg_left (hshad k) hC0.le).trans_eq (mul_div_cancel₀ δ hC0.ne'))
  | average =>
    rw [shadows_average_iff] at hshad ⊢
    have hmul := hshad.const_mul hC0.le (fun _ ↦ dist_nonneg)
    rw [mul_div_cancel₀ δ hC0.ne'] at hmul
    exact hmul.mono_left (fun _ ↦ dist_nonneg) hdist
  | limit =>
    rw [shadows_limit_iff] at hshad ⊢
    refine ⟨squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hdist n) ?_,
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hdist (-(n : ℤ))) ?_⟩
    · simpa using hshad.1.const_mul C
    · simpa using hshad.2.const_mul C

private lemma biLipschitz_homeo_symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h₀ : X ≃ₜ Y) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x x' : X, C⁻¹ * dist x x' ≤ dist (h₀ x) (h₀ x') ∧ dist (h₀ x) (h₀ x') ≤ C * dist x x')
    (y y' : Y) :
    C⁻¹ * dist y y' ≤ dist (h₀.symm y) (h₀.symm y') ∧
      dist (h₀.symm y) (h₀.symm y') ≤ C * dist y y' := by
  have h1 := (hC (h₀.symm y) (h₀.symm y')).1
  have h2 := (hC (h₀.symm y) (h₀.symm y')).2
  simp only [Homeomorph.apply_symm_apply] at h1 h2
  exact ⟨(inv_mul_le_iff₀ hC0).mpr h2, (inv_mul_le_iff₀ hC0).mp h1⟩

private lemma pos_iff_of_twoSided {C u v : ℝ} (hC0 : 0 < C)
    (hb : C⁻¹ * v ≤ u ∧ u ≤ C * v) : 0 < u ↔ 0 < v :=
  ⟨fun hp ↦ pos_of_mul_pos_right (hp.trans_le hb.2) hC0.le,
   fun hp ↦ (mul_pos (inv_pos.mpr hC0) hp).trans_le hb.1⟩

private lemma naStepGap_conj_bounds {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : NonAutonomousSystem X} {F : NonAutonomousSystem Y}
    (h : ℤ → X ≃ₜ Y) (hconj : ∀ (k : ℤ) (x : X), h (k + 1) (G k x) = F k (h k x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (k : ℤ) (x x' : X),
      C⁻¹ * dist x x' ≤ dist (h k x) (h k x') ∧ dist (h k x) (h k x') ≤ C * dist x x')
    (y : ℤ → Y) (k : ℤ) :
    C⁻¹ * dist (F k (y k)) (y (k + 1)) ≤
        dist (G k ((h k).symm (y k))) ((h (k + 1)).symm (y (k + 1))) ∧
      dist (G k ((h k).symm (y k))) ((h (k + 1)).symm (y (k + 1))) ≤
        C * dist (F k (y k)) (y (k + 1)) := by
  have hb := hC (k + 1) (G k ((h k).symm (y k))) ((h (k + 1)).symm (y (k + 1)))
  rw [hconj k ((h k).symm (y k)), Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hb
  exact ⟨(inv_mul_le_iff₀ hC0).mpr hb.2, (inv_mul_le_iff₀ hC0).mp hb.1⟩

private lemma hasNAShadowingProp_imp_of_uniformConjugacy {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : NonAutonomousSystem X} {F : NonAutonomousSystem Y}
    (h : ℤ → X ≃ₜ Y) (hconj : ∀ (k : ℤ) (x : X), h (k + 1) (G k x) = F k (h k x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (k : ℤ) (x x' : X),
      C⁻¹ * dist x x' ≤ dist (h k x) (h k x') ∧ dist (h k x) (h k x') ≤ C * dist x x')
    {α : PseudoType} {β : ShadowType} (hG : HasNAShadowingProp G α β) :
    HasNAShadowingProp F α β := by
  rw [hasNAShadowingProp_iff] at hG ⊢
  intro δ hδ
  rcases hG (δ / C) (div_pos hδ hC0) with ⟨ε₀, hε₀, H₀⟩
  refine ⟨ε₀ / C, div_pos hε₀ hC0, fun y hy ↦ ?_⟩
  let x : ℤ → X := fun k ↦ (h k).symm (y k)
  have hpert : naPerturbationSet G x = naPerturbationSet F y := by
    ext k; simp only [mem_naPerturbationSet_iff]
    exact pos_iff_of_twoSided hC0 (naStepGap_conj_bounds h hconj hC0 hC y k)
  have hx : IsNAPseudoTrajectory G α ε₀ x := by
    cases α with
    | uniform =>
      rw [isNAPseudoTrajectory_uniform_iff] at hy ⊢
      exact fun k ↦ (naStepGap_conj_bounds h hconj hC0 hC y k).2.trans
        ((mul_le_mul_of_nonneg_left (hy k) hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))
    | average =>
      rw [isNAPseudoTrajectory_average_iff] at hy ⊢
      rcases hy with ⟨hBdd, havg⟩; rcases hasNABoundedGaps_iff.mp hBdd with ⟨B, hB0, hB⟩
      refine ⟨hasNABoundedGaps_iff.mpr ⟨C * B, mul_nonneg hC0.le hB0, fun k ↦
        (naStepGap_conj_bounds h hconj hC0 hC y k).2.trans
          (mul_le_mul_of_nonneg_left (hB k) hC0.le)⟩, ?_⟩
      have hmul := havg.const_mul hC0.le (fun _ ↦ dist_nonneg)
      rw [mul_div_cancel₀ ε₀ hC0.ne'] at hmul
      exact hmul.mono_left (fun _ ↦ dist_nonneg)
        (fun k ↦ (naStepGap_conj_bounds h hconj hC0 hC y k).2)
    | single =>
      rw [isNAPseudoTrajectory_single_iff] at hy ⊢
      rcases hy with ⟨t₀, ht₀⟩; exact ⟨t₀, hpert.trans ht₀⟩
    | singleBounded =>
      rw [isNAPseudoTrajectory_singleBounded_iff] at hy ⊢
      rcases hy with ⟨t₀, ht₀, hgap⟩
      exact ⟨t₀, hpert.trans ht₀, (naStepGap_conj_bounds h hconj hC0 hC y t₀).2.trans
        ((mul_le_mul_of_nonneg_left hgap hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))⟩
  rcases H₀ x hx with ⟨x', hx', hshad⟩
  refine ⟨fun k ↦ h k (x' k), isNATrajectory_iff.mpr fun k ↦ by
    rw [isNATrajectory_iff.mp hx' k, hconj k (x' k)],
    shadows_of_dist_le_mul hC0 (fun k ↦ by
      simpa only [x, Homeomorph.apply_symm_apply] using (hC k (x' k) (x k)).2) hshad⟩

/-- Proposition `\ref{p:conj}` (part 1): uniformly bi-Lipschitz conjugate
non-autonomous systems `G` and `F` satisfy the exact same `(α, β)`-shadowing properties. -/
theorem hasNAShadowingProp_iff_of_uniformConjugacy {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : NonAutonomousSystem X} {F : NonAutonomousSystem Y}
    (h : ℤ → X ≃ₜ Y) (hconj : ∀ (k : ℤ) (x : X), h (k + 1) (G k x) = F k (h k x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (k : ℤ) (x x' : X),
      C⁻¹ * dist x x' ≤ dist (h k x) (h k x') ∧ dist (h k x) (h k x') ≤ C * dist x x')
    (α : PseudoType) (β : ShadowType) :
    HasNAShadowingProp G α β ↔ HasNAShadowingProp F α β :=
  ⟨hasNAShadowingProp_imp_of_uniformConjugacy h hconj hC0 hC,
    hasNAShadowingProp_imp_of_uniformConjugacy (fun k ↦ (h k).symm)
      (fun k y ↦ (h (k + 1)).injective (by simp only [Homeomorph.apply_symm_apply, hconj]))
      hC0 (fun k ↦ biLipschitz_homeo_symm (h k) hC0 (hC k))⟩

/-- Specialization of Proposition `\ref{p:conj}` (part 1) to a time-independent bi-Lipschitz
conjugacy `h : X ≃ₜ Y` between non-autonomous systems `G` and `F`. -/
theorem hasNAShadowingProp_iff_of_constUniformConjugacy {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : NonAutonomousSystem X} {F : NonAutonomousSystem Y}
    (h : X ≃ₜ Y) (hconj : ∀ (k : ℤ) (x : X), h (G k x) = F k (h x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (x x' : X),
      C⁻¹ * dist x x' ≤ dist (h x) (h x') ∧ dist (h x) (h x') ≤ C * dist x x')
    (α : PseudoType) (β : ShadowType) :
    HasNAShadowingProp G α β ↔ HasNAShadowingProp F α β :=
  hasNAShadowingProp_iff_of_uniformConjugacy (fun _ ↦ h) hconj hC0 (fun _ ↦ hC) α β

private lemma stepGap_semigroup_conj_bounds {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : Set (X → X)} {F : Set (Y → Y)} (hG : G.Nonempty) (hF : F.Nonempty) (h₀ : X ≃ₜ Y)
    (hGF : ∀ g ∈ G, ∃ f ∈ F, ∀ x : X, h₀ (g x) = f (h₀ x))
    (hFG : ∀ f ∈ F, ∃ g ∈ G, ∀ x : X, h₀ (g x) = f (h₀ x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x x' : X, C⁻¹ * dist x x' ≤ dist (h₀ x) (h₀ x') ∧ dist (h₀ x) (h₀ x') ≤ C * dist x x')
    (x₁ x₂ : X) :
    C⁻¹ * stepGap F (h₀ x₁) (h₀ x₂) ≤ stepGap G x₁ x₂ ∧
      stepGap G x₁ x₂ ≤ C * stepGap F (h₀ x₁) (h₀ x₂) := by
  refine ⟨(le_stepGap_iff hG).mpr fun g hg ↦ ?_,
    (inv_mul_le_iff₀ hC0).mp ((le_stepGap_iff hF).mpr fun f hf ↦ ?_)⟩
  · rcases hGF g hg with ⟨f, hf, hgf⟩
    calc C⁻¹ * stepGap F (h₀ x₁) (h₀ x₂)
        ≤ C⁻¹ * dist (f (h₀ x₁)) (h₀ x₂) :=
          mul_le_mul_of_nonneg_left (stepGap_le_dist hf _ _) (inv_nonneg.mpr hC0.le)
      _ = C⁻¹ * dist (h₀ (g x₁)) (h₀ x₂) := by rw [hgf]
      _ ≤ dist (g x₁) x₂ := (inv_mul_le_iff₀ hC0).mpr (hC (g x₁) x₂).2
  · rcases hFG f hf with ⟨g, hg, hgf⟩
    have hlow := (hC (g x₁) x₂).1; rw [hgf] at hlow
    exact (mul_le_mul_of_nonneg_left (stepGap_le_dist hg _ _) (inv_nonneg.mpr hC0.le)).trans hlow

private lemma hasShadowingProp_imp_of_singleUniformConjugacy {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : Set (X → X)} {F : Set (Y → Y)} (hG : G.Nonempty) (hF : F.Nonempty) (h₀ : X ≃ₜ Y)
    (hGF : ∀ g ∈ G, ∃ f ∈ F, ∀ x : X, h₀ (g x) = f (h₀ x))
    (hFG : ∀ f ∈ F, ∃ g ∈ G, ∀ x : X, h₀ (g x) = f (h₀ x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x x' : X, C⁻¹ * dist x x' ≤ dist (h₀ x) (h₀ x') ∧ dist (h₀ x) (h₀ x') ≤ C * dist x x')
    {α : PseudoType} {β : ShadowType} (hGshad : HasShadowingProp G α β) :
    HasShadowingProp F α β := by
  rw [hasShadowingProp_iff] at hGshad ⊢
  intro δ hδ
  rcases hGshad (δ / C) (div_pos hδ hC0) with ⟨ε₀, hε₀, H₀⟩
  refine ⟨ε₀ / C, div_pos hε₀ hC0, fun y hy ↦ ?_⟩
  let x : ℤ → X := fun k ↦ h₀.symm (y k)
  have hstep : ∀ k : ℤ,
      C⁻¹ * stepGap F (y k) (y (k + 1)) ≤ stepGap G (x k) (x (k + 1)) ∧
        stepGap G (x k) (x (k + 1)) ≤ C * stepGap F (y k) (y (k + 1)) := fun k ↦ by
    simpa only [x, Homeomorph.apply_symm_apply] using
      stepGap_semigroup_conj_bounds hG hF h₀ hGF hFG hC0 hC (x k) (x (k + 1))
  have hpert : perturbationSet G x = perturbationSet F y := by
    ext k
    simp only [mem_perturbationSet_iff]
    exact pos_iff_of_twoSided hC0 (hstep k)
  have hx : IsPseudoTrajectory G α ε₀ x := by
    cases α with
    | uniform =>
      rw [isPseudoTrajectory_uniform_iff] at hy ⊢
      exact fun k ↦ (hstep k).2.trans
        ((mul_le_mul_of_nonneg_left (hy k) hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))
    | average =>
      rw [isPseudoTrajectory_average_iff] at hy ⊢
      rcases hy with ⟨hBdd, havg⟩
      rcases hasBoundedGaps_iff.mp hBdd with ⟨B, hB0, hB⟩
      refine ⟨hasBoundedGaps_iff.mpr ⟨C * B, mul_nonneg hC0.le hB0, fun k ↦
        (hstep k).2.trans (mul_le_mul_of_nonneg_left (hB k) hC0.le)⟩, ?_⟩
      have hmul := havg.const_mul hC0.le (fun _ ↦ stepGap_nonneg _ _ _)
      rw [mul_div_cancel₀ ε₀ hC0.ne'] at hmul
      exact hmul.mono_left (fun _ ↦ stepGap_nonneg _ _ _) (fun k ↦ (hstep k).2)
    | single =>
      rw [isPseudoTrajectory_single_iff] at hy ⊢
      rcases hy with ⟨t₀, ht₀⟩; exact ⟨t₀, hpert.trans ht₀⟩
    | singleBounded =>
      rw [isPseudoTrajectory_singleBounded_iff] at hy ⊢
      rcases hy with ⟨t₀, ht₀, hgap⟩
      exact ⟨t₀, hpert.trans ht₀, (hstep t₀).2.trans
        ((mul_le_mul_of_nonneg_left hgap hC0.le).trans_eq (mul_div_cancel₀ ε₀ hC0.ne'))⟩
  rcases H₀ x hx with ⟨x', hx', hshad⟩
  refine ⟨fun k ↦ h₀ (x' k), isTrajectory_iff.mpr fun k ↦ ?_,
    shadows_of_dist_le_mul hC0 (fun k ↦ by
      simpa only [x, Homeomorph.apply_symm_apply] using (hC (x' k) (x k)).2) hshad⟩
  rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx' k) with ⟨g, hg, hgx⟩
  rcases hGF g hg with ⟨f, hf, hgf⟩
  exact mem_stepSet_iff.mpr ⟨f, hf, by rw [← hgf, hgx]⟩

/-- Multi-generator common bi-Lipschitz conjugacy (Proposition `\ref{p:conj}`): if nonempty
generator sets `G` on `X` and `F` on `Y` correspond under a common bi-Lipschitz homeomorphism
`h₀ : X ≃ₜ Y`, then `G` and `F` satisfy the exact same `(α, β)`-shadowing properties. -/
theorem hasShadowingProp_iff_of_commonUniformConjugacy {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : Set (X → X)} {F : Set (Y → Y)} (hG : G.Nonempty) (hF : F.Nonempty) (h₀ : X ≃ₜ Y)
    (hGF : ∀ g ∈ G, ∃ f ∈ F, ∀ x : X, h₀ (g x) = f (h₀ x))
    (hFG : ∀ f ∈ F, ∃ g ∈ G, ∀ x : X, h₀ (g x) = f (h₀ x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x x' : X, C⁻¹ * dist x x' ≤ dist (h₀ x) (h₀ x') ∧ dist (h₀ x) (h₀ x') ≤ C * dist x x')
    (α : PseudoType) (β : ShadowType) :
    HasShadowingProp G α β ↔ HasShadowingProp F α β :=
  ⟨hasShadowingProp_imp_of_singleUniformConjugacy hG hF h₀ hGF hFG hC0 hC,
    hasShadowingProp_imp_of_singleUniformConjugacy hF hG h₀.symm
      (fun f hf ↦ let ⟨g, hg, hgf⟩ := hFG f hf; ⟨g, hg, fun y ↦ h₀.injective
        (by rw [Homeomorph.apply_symm_apply, hgf, Homeomorph.apply_symm_apply])⟩)
      (fun g hg ↦ let ⟨f, hf, hgf⟩ := hGF g hg; ⟨f, hf, fun y ↦ h₀.injective
        (by rw [Homeomorph.apply_symm_apply, hgf, Homeomorph.apply_symm_apply])⟩)
      hC0 (biLipschitz_homeo_symm h₀ hC0 hC)⟩

/-- Evaluating the cross-index upper bound `dist (h i x) (h j x') ≤ C * dist x x'` of
Eq. `(\ref{e:u-dist1})` (`main.tex:824`) at `x = x'` forces `h i = h j` for all `i, j : I`. -/
theorem uniformConjugacy_cross_dist_eq {I X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {h : I → X → Y} {C : ℝ} (hC : ∀ (i j : I) (x x' : X), dist (h i x) (h j x') ≤ C * dist x x')
    (i j : I) : h i = h j := by
  ext x
  have h0 := hC i j x x
  rw [dist_self, mul_zero] at h0
  exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)

/-- Proposition `\ref{p:conj}` (part 2): if nonempty indexed generator
families `g : I → (X → X)` and `f : I → (Y → Y)` on metric spaces `X` and `Y` are pairwise
conjugated by homeomorphisms `h : I → (X ≃ₜ Y)` (`h i (g i x) = f i (h i x)`) satisfying the
uniform cross-generator bi-Lipschitz bound, then `range g` and `range f`
satisfy the exact same `(α, β)`-shadowing properties. -/
theorem hasShadowingProp_iff_of_uniformConjugacy {I X Y : Type*} [Nonempty I]
    [MetricSpace X] [MetricSpace Y]
    {g : I → X → X} {f : I → Y → Y} (h : I → X ≃ₜ Y)
    (hconj : ∀ (i : I) (x : X), h i (g i x) = f i (h i x))
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (i j : I) (x x' : X),
      C⁻¹ * dist x x' ≤ dist (h i x) (h j x') ∧ dist (h i x) (h j x') ≤ C * dist x x')
    (α : PseudoType) (β : ShadowType) :
    HasShadowingProp (range g) α β ↔ HasShadowingProp (range f) α β := by
  let i₀ : I := Classical.arbitrary I
  let h₀ : X ≃ₜ Y := h i₀
  have heq : ∀ (i : I) (x : X), h i x = h₀ x := fun i x ↦
    congrFun (uniformConjugacy_cross_dist_eq (fun i j u v ↦ (hC i j u v).2) i i₀) x
  have hGF : ∀ g' ∈ range g, ∃ f' ∈ range f, ∀ x : X, h₀ (g' x) = f' (h₀ x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, mem_range_self i, fun x ↦ by rw [← heq i (g i x), hconj i x, heq i x]⟩
  have hFG : ∀ f' ∈ range f, ∃ g' ∈ range g, ∀ x : X, h₀ (g' x) = f' (h₀ x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, mem_range_self i, fun x ↦ by rw [← heq i (g i x), hconj i x, heq i x]⟩
  exact hasShadowingProp_iff_of_commonUniformConjugacy (range_nonempty g) (range_nonempty f) h₀
    hGF hFG hC0 (hC i₀ i₀) α β

/-- Non-vacuity witness for `hasShadowingProp_iff_of_uniformConjugacy` on multi-generator sets
with two distinct generators on each side (`g false ≠ g true` and `f false ≠ f true`). -/
theorem exists_multigenerator_uniformConjugacy_witness :
    ∃ (g f : Bool → ℝ → ℝ) (h : Bool → ℝ ≃ₜ ℝ),
      g false ≠ g true ∧ f false ≠ f true ∧
      (∀ (i : Bool) (x : ℝ), h i (g i x) = f i (h i x)) ∧
      (∀ (i j : Bool) (x x' : ℝ),
        (1 : ℝ)⁻¹ * dist x x' ≤ dist (h i x) (h j x') ∧
          dist (h i x) (h j x') ≤ (1 : ℝ) * dist x x') := by
  refine ⟨fun b x ↦ if b then 2 * x + 1 else 2 * x,
    fun b y ↦ if b then 2 * y - 1 else 2 * y, fun _ ↦ Homeomorph.neg ℝ, ?_, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrFun heq 0; norm_num at h0
  · intro heq; have h0 := congrFun heq 0; norm_num at h0
  · intro b x; cases b <;> simp [Homeomorph.coe_neg]; ring
  · intro _ _ x x'; simp [Homeomorph.coe_neg, dist_neg_neg]

end UniformConjugacy

/-! ### 4. Counterexample when cross-generator bound `(\ref{e:u-dist1})` is omitted -/

section PairwiseConjugacyCounterexample

private structure DiscFin4 where
  val : Fin 4
  deriving DecidableEq

private def discFin4Equiv : Fin 4 ≃ DiscFin4 :=
  ⟨DiscFin4.mk, DiscFin4.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private instance : Finite DiscFin4 := Finite.of_equiv (Fin 4) discFin4Equiv

@[instance_reducible]
private def discFin4MetricSpace : MetricSpace DiscFin4 where
  dist x y := if x = y then 0 else 1
  dist_self x := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  dist_comm x y := by split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  dist_triangle x y z := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_cases hxy : x = y
    · exact hxy
    · rw [ite_eq_right hxy] at h; norm_num at h

attribute [local instance] discFin4MetricSpace

private lemma discFin4_dist_eq (x y : DiscFin4) : dist x y = if x = y then 0 else 1 := rfl

private lemma discFin4_continuous (m : DiscFin4 → DiscFin4) : Continuous m :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [NNReal.coe_one, one_mul, discFin4_dist_eq, ite_eq_right hxy]
      split_ifs <;> norm_num).continuous

private def c012Raw : Fin 4 → Fin 4 := ![1, 2, 0, 3]
private def c021Raw : Fin 4 → Fin 4 := ![2, 0, 1, 3]
private def c123Raw : Fin 4 → Fin 4 := ![0, 2, 3, 1]

private def c012 (x : DiscFin4) : DiscFin4 := ⟨c012Raw x.val⟩
private def c021 (x : DiscFin4) : DiscFin4 := ⟨c021Raw x.val⟩
private def c123 (x : DiscFin4) : DiscFin4 := ⟨c123Raw x.val⟩

private lemma c012_c021_raw : ∀ v : Fin 4, c012Raw (c021Raw v) = v := by decide

private def conjPermRaw : Fin 4 ≃ Fin 4 :=
  ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

private def conjPermHomeo : DiscFin4 ≃ₜ DiscFin4 where
  toFun x := ⟨conjPermRaw x.val⟩
  invFun x := ⟨conjPermRaw.symm x.val⟩
  left_inv x := by cases x; simp [conjPermRaw.symm_apply_apply]
  right_inv x := by cases x; simp [conjPermRaw.apply_symm_apply]
  continuous_toFun := discFin4_continuous _
  continuous_invFun := discFin4_continuous _

private lemma conjPerm_c123_raw : ∀ v : Fin 4,
    conjPermRaw (c123Raw v) = c021Raw (conjPermRaw v) := by decide

private lemma conjPerm_c123 (x : DiscFin4) :
    conjPermHomeo (c123 x) = c021 (conjPermHomeo x) :=
  congrArg DiscFin4.mk (conjPerm_c123_raw x.val)

private lemma fin4_bridge_raw : ∀ u v : Fin 4, ∃ b₁ b₂ b₃ : Fin 4,
    (c012Raw u = b₁ ∨ c123Raw u = b₁) ∧ (c012Raw b₁ = b₂ ∨ c123Raw b₁ = b₂) ∧
      (c012Raw b₂ = b₃ ∨ c123Raw b₂ = b₃) ∧ (c012Raw b₃ = v ∨ c123Raw b₃ = v) := by decide

private lemma discFin4_mem_stepSet_pair {g₁ g₂ : DiscFin4 → DiscFin4} {x y : DiscFin4} :
    y ∈ stepSet ({g₁, g₂} : Set (DiscFin4 → DiscFin4)) x ↔ g₁ x = y ∨ g₂ x = y := by
  simp [mem_stepSet_iff]

private lemma discFin4_stepGap_pair (g₁ g₂ : DiscFin4 → DiscFin4) (x y : DiscFin4) :
    stepGap ({g₁, g₂} : Set (DiscFin4 → DiscFin4)) x y =
      if g₁ x = y ∨ g₂ x = y then 0 else 1 := by
  split_ifs with h
  · exact stepGap_eq_zero_of_mem_stepSet (discFin4_mem_stepSet_pair.mpr h)
  · refine le_antisymm ((stepGap_le_dist (mem_insert g₁ _) x y).trans ?_) ?_
    · rw [discFin4_dist_eq]; split_ifs <;> norm_num
    · rw [le_stepGap_iff (insert_nonempty _ _)]
      rintro g (rfl | rfl) <;> rw [discFin4_dist_eq] <;> split_ifs with heq
      · exact absurd (Or.inl heq) h
      · exact le_rfl
      · exact absurd (Or.inr heq) h
      · exact le_rfl

private lemma hasStrongSinglePerturbation_discFin4_G :
    HasStrongSinglePerturbation ({c012, c123} : Set (DiscFin4 → DiscFin4))
      (fun m : ℤ ↦ if m ∈ ({-3, -2, -1} : Finset ℤ) then (1 : ℝ) else 0) := by
  let φ : ℤ → ℝ := fun m ↦ if m ∈ ({-3, -2, -1} : Finset ℤ) then 1 else 0
  have hGne : ({c012, c123} : Set (DiscFin4 → DiscFin4)).Nonempty := insert_nonempty _ _
  have hGfin : ({c012, c123} : Set (DiscFin4 → DiscFin4)).Finite := (finite_singleton _).insert _
  rw [hasStrongSinglePerturbation_iff]
  refine ⟨fun m ↦ by change 0 ≤ φ m; dsimp only [φ]; split_ifs <;> norm_num, fun t₀ y hy ↦ ?_⟩
  have hbr := fin4_bridge_raw (y (t₀ - 4)).val (y t₀).val
  let b₁ : DiscFin4 := ⟨hbr.choose⟩
  let b₂ : DiscFin4 := ⟨hbr.choose_spec.choose⟩
  let b₃ : DiscFin4 := ⟨hbr.choose_spec.choose_spec.choose⟩
  rcases hbr.choose_spec.choose_spec.choose_spec with ⟨hs1, hs2, hs3, hs4⟩
  let x : ℤ → DiscFin4 := fun k ↦
    if k = t₀ - 3 then b₁ else if k = t₀ - 2 then b₂ else if k = t₀ - 1 then b₃ else y k
  have hmk_or : ∀ {u v : DiscFin4} {f₁ f₂ : Fin 4 → Fin 4},
      (f₁ u.val = v.val ∨ f₂ u.val = v.val) →
      ((⟨f₁ u.val⟩ : DiscFin4) = v ∨ (⟨f₂ u.val⟩ : DiscFin4) = v) := by
    rintro ⟨u⟩ ⟨v⟩ f₁ f₂ (h | h) <;> [exact Or.inl (congrArg _ h); exact Or.inr (congrArg _ h)]
  refine ⟨x, isTrajectory_iff.mpr fun k ↦ ?_, approximatesStrongly_iff.mpr fun k ↦ ?_⟩
  · by_cases hk4 : k = t₀ - 4
    · subst hk4
      have hx0 : x (t₀ - 4) = y (t₀ - 4) := by
        dsimp only [x]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hx1 : x (t₀ - 4 + 1) = b₁ := by dsimp only [x]; rw [ite_eq_left (by omega)]
      rw [hx0, hx1, discFin4_mem_stepSet_pair]; exact hmk_or hs1
    · by_cases hk3 : k = t₀ - 3
      · subst hk3
        have hx0 : x (t₀ - 3) = b₁ := by dsimp only [x]; rw [ite_eq_left rfl]
        have hx1 : x (t₀ - 3 + 1) = b₂ := by
          dsimp only [x]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hx0, hx1, discFin4_mem_stepSet_pair]; exact hmk_or hs2
      · by_cases hk2 : k = t₀ - 2
        · subst hk2
          have hx0 : x (t₀ - 2) = b₂ := by
            dsimp only [x]; rw [ite_eq_right (by omega), ite_eq_left rfl]
          have hx1 : x (t₀ - 2 + 1) = b₃ := by
            dsimp only [x]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [hx0, hx1, discFin4_mem_stepSet_pair]; exact hmk_or hs3
        · by_cases hk1 : k = t₀ - 1
          · subst hk1
            have hx0 : x (t₀ - 1) = b₃ := by
              dsimp only [x]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
            have hx1 : x (t₀ - 1 + 1) = y t₀ := by
              dsimp only [x]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                show t₀ - 1 + 1 = t₀ by omega]
            rw [hx0, hx1, discFin4_mem_stepSet_pair]; exact hmk_or hs4
          · have hx0 : x k = y k := by
              dsimp only [x]
              rw [ite_eq_right hk3, ite_eq_right hk2, ite_eq_right hk1]
            have hx1 : x (k + 1) = y (k + 1) := by
              dsimp only [x]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have hnot : k ∉ perturbationSet ({c012, c123} : Set _) y := by
              rw [hy]; exact fun hk ↦ hk1 (mem_singleton_iff.mp hk)
            rw [hx0, hx1]
            exact mem_stepSet_of_stepGap_eq_zero_of_finite hGne hGfin
              (notMem_perturbationSet_iff.mp hnot)
  · have ht₀_mem : t₀ - 1 ∈ perturbationSet ({c012, c123} : Set _) y := by rw [hy]; simp
    rw [mem_perturbationSet_iff, discFin4_stepGap_pair, show t₀ - 1 + 1 = t₀ by omega] at ht₀_mem
    have hgap1 : stepGap ({c012, c123} : Set _) (y (t₀ - 1)) (y t₀) = 1 := by
      rw [discFin4_stepGap_pair]; split_ifs at ht₀_mem ⊢
      · linarith
      · rfl
    change dist (x k) (y k) ≤ φ (k - t₀) * stepGap ({c012, c123} : Set _) (y (t₀ - 1)) (y t₀)
    rw [hgap1, mul_one]
    by_cases hmem : k - t₀ ∈ ({-3, -2, -1} : Finset ℤ)
    · have hφ1 : φ (k - t₀) = 1 := ite_eq_left hmem
      rw [hφ1, discFin4_dist_eq]; split_ifs <;> norm_num
    · have hφ0 : φ (k - t₀) = 0 := ite_eq_right hmem
      have hxk : x k = y k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        dsimp only [x]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hxk, dist_self, hφ0]

private def fin4JumpSeq (k : ℤ) : DiscFin4 :=
  ⟨if 0 < k then 3 else if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else 2⟩

private lemma fin4JumpSeq_perturbationSet :
    perturbationSet ({c012, c021} : Set (DiscFin4 → DiscFin4)) fin4JumpSeq = {0} := by
  ext k; simp only [mem_perturbationSet_iff, mem_singleton_iff, discFin4_stepGap_pair]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have heq : c012 (fin4JumpSeq k) = fin4JumpSeq (k + 1) := by
      apply congrArg DiscFin4.mk
      have hk1 : ¬ (0 : ℤ) < k + 1 := by omega
      have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      dsimp only [fin4JumpSeq, c012]
      rw [ite_eq_right hk.not_gt, ite_eq_right hk1]
      rcases hrem with h0 | h1 | h2
      · have h0' : (k + 1) % 3 = 1 := by omega
        rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left h0']; rfl
      · have h1' : (k + 1) % 3 = 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_right (by omega)]; rfl
      · have h2' : (k + 1) % 3 = 0 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2']; rfl
    rw [ite_eq_left (Or.inl heq)]; simp [hk.ne]
  · have hnot : ¬ (c012 (fin4JumpSeq 0) = fin4JumpSeq 1 ∨
        c021 (fin4JumpSeq 0) = fin4JumpSeq 1) := by decide
    rw [zero_add, ite_eq_right hnot]; simp
  · have heq : c012 (fin4JumpSeq k) = fin4JumpSeq (k + 1) := by
      apply congrArg DiscFin4.mk
      dsimp only [fin4JumpSeq, c012]
      rw [ite_eq_left hk, ite_eq_left (by omega : (0 : ℤ) < k + 1)]; rfl
    rw [ite_eq_left (Or.inl heq)]; simp [hk.ne']

private lemma fin4_F_fix_three_raw : ∀ v : Fin 4,
    (c012Raw v = 3 ↔ v = 3) ∧ (c021Raw v = 3 ↔ v = 3) := by decide

private lemma fin4_F_traj_three_iff {x : ℤ → DiscFin4}
    (hx : IsTrajectory ({c012, c021} : Set (DiscFin4 → DiscFin4)) x) (k : ℤ) :
    x k = ⟨3⟩ ↔ x 0 = ⟨3⟩ := by
  have hstep : ∀ m : ℤ, x (m + 1) = ⟨3⟩ ↔ x m = ⟨3⟩ := fun m ↦ by
    rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hx m) with ⟨f, rfl | rfl, hfx⟩
    · rw [← hfx]; cases x m with | mk v =>
        simp only [c012, DiscFin4.mk.injEq]; exact (fin4_F_fix_three_raw v).1
    · rw [← hfx]; cases x m with | mk v =>
        simp only [c021, DiscFin4.mk.injEq]; exact (fin4_F_fix_three_raw v).2
  induction k using Int.induction_on with
  | zero => exact Iff.rfl
  | succ n ih => exact (hstep n).trans ih
  | pred n ih =>
    have hs := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hs
    exact hs.symm.trans ih

/-- Pairwise isometric conjugacy (`C = 1` in `\label{e:u-dist0}` for each generator pair
individually, without the cross-generator condition `\label{e:u-dist1}`) does NOT preserve
`(A, A)`- or `(S, L)`-shadowing across two-generator families (`|range g| = |range f| = 2`), even
on a finite compact metric space (`Fin 4`). -/
theorem exists_pairwise_isometric_conjugate_not_equiv_shadowing :
    ∃ (X : Type) (_ : MetricSpace X) (g f : Bool → X → X) (h : Bool → X ≃ₜ X),
      CompactSpace X ∧ g false ≠ g true ∧ f false ≠ f true ∧
      (∀ (i : Bool) (x : X), h i (g i x) = f i (h i x)) ∧
      (∀ (i : Bool) (x x' : X), dist (h i x) (h i x') = dist x x') ∧
      HasShadowingProp (range g) .average .average ∧
      ¬ HasShadowingProp (range f) .average .average ∧
      HasShadowingProp (range g) .single .limit ∧
      ¬ HasShadowingProp (range f) .single .limit := by
  let g : Bool → DiscFin4 → DiscFin4 := fun b ↦ if b then c123 else c012
  let f : Bool → DiscFin4 → DiscFin4 := fun b ↦ if b then c021 else c012
  let h : Bool → DiscFin4 ≃ₜ DiscFin4 := fun b ↦
    if b then conjPermHomeo else Homeomorph.refl DiscFin4
  have hrg : range g = {c012, c123} := by
    ext u; simp only [mem_range, Bool.exists_bool, g, Bool.false_eq_true, ↓reduceIte,
      mem_insert_iff, mem_singleton_iff, eq_comm]
  have hrf : range f = {c012, c021} := by
    ext u; simp only [mem_range, Bool.exists_bool, f, Bool.false_eq_true, ↓reduceIte,
      mem_insert_iff, mem_singleton_iff, eq_comm]
  let φ : ℤ → ℝ := fun m ↦ if m ∈ ({-3, -2, -1} : Finset ℤ) then 1 else 0
  have hφ_cocomp : Tendsto φ (cocompact ℤ) (nhds 0) := by
    rw [tendsto_cocompact_int_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ mem_atTop_sets.mpr ⟨0, fun n _ ↦ ?_⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ mem_atTop_sets.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    · have hnot : (n : ℤ) ∉ ({-3, -2, -1} : Finset ℤ) := by simp
      change dist (φ (n : ℤ)) 0 < ε
      rw [show φ (n : ℤ) = 0 from ite_eq_right hnot, dist_self]; exact hε
    · have hnot : -(n : ℤ) ∉ ({-3, -2, -1} : Finset ℤ) := by simp; omega
      change dist (φ (-(n : ℤ))) 0 < ε
      rw [show φ (-(n : ℤ)) = 0 from ite_eq_right hnot, dist_self]; exact hε
  have hφ_sum : Summable φ :=
    summable_of_ne_finset_zero (s := {-3, -2, -1}) fun m hm ↦ ite_eq_right hm
  have hG_shad : HasShadowingProp ({c012, c123} : Set _) .uniform .uniform ∧
      HasShadowingProp ({c012, c123} : Set _) .average .average :=
    hasStrongSinglePerturbation_discFin4_G.hasShadowingProp_uniform_and_average
      (insert_nonempty _ _)
      (fun x ↦ ⟨c021 x, mem_stepSet_iff.mpr ⟨c012, mem_insert _ _, by
        cases x with | mk v => exact congrArg DiscFin4.mk (c012_c021_raw v)⟩⟩)
      (isClosed_stepRel_of_finite_continuous ((finite_singleton _).insert _)
        fun m _ ↦ discFin4_continuous m)
      hφ_sum
  have hG_sl : HasShadowingProp ({c012, c123} : Set _) .single .limit :=
    hasStrongSinglePerturbation_discFin4_G.hasShadowingProp_single_limit hφ_cocomp
  have hy_le_zero : ∀ k ≤ (0 : ℤ), fin4JumpSeq k ≠ ⟨3⟩ := fun k hk h3 ↦ by
    have hv : (if 0 < k then (3 : Fin 4) else if k % 3 = 0 then 0 else if k % 3 = 1 then 1
        else 2) = 3 := congrArg DiscFin4.val h3
    rw [ite_eq_right hk.not_gt] at hv; split_ifs at hv <;> revert hv <;> decide
  have hF_not_sl : ¬ HasShadowingProp ({c012, c021} : Set _) .single .limit := by
    rw [hasShadowingProp_iff]; push Not
    refine ⟨1, zero_lt_one, fun ε _ ↦ ⟨fin4JumpSeq,
      isPseudoTrajectory_single_iff.mpr ⟨0, fin4JumpSeq_perturbationSet⟩, fun x hx hshad ↦ ?_⟩⟩
    rcases shadows_limit_iff.mp hshad with ⟨ht1, ht2⟩
    by_cases hx0 : x 0 = ⟨3⟩
    · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp ht2 (1 / 2) (by norm_num)) with ⟨N, hN⟩
      have h1 : dist (dist (x (-(N : ℤ))) (fin4JumpSeq (-(N : ℤ)))) 0 < 1 / 2 := hN N le_rfl
      have hxk : x (-(N : ℤ)) = ⟨3⟩ := (fin4_F_traj_three_iff hx (-(N : ℤ))).mpr hx0
      have hyk : fin4JumpSeq (-(N : ℤ)) ≠ ⟨3⟩ := hy_le_zero _ (by omega)
      rw [Real.dist_eq, sub_zero, discFin4_dist_eq,
        ite_eq_right (by rw [hxk]; exact Ne.symm hyk), abs_one] at h1
      norm_num at h1
    · rcases mem_atTop_sets.mp (Metric.tendsto_nhds.mp ht1 (1 / 2) (by norm_num)) with ⟨N, hN⟩
      have h1 : dist (dist (x ((N + 1 : ℕ) : ℤ)) (fin4JumpSeq ((N + 1 : ℕ) : ℤ))) 0 < 1 / 2 :=
        hN (N + 1) (Nat.le_succ N)
      have hxk : x ((N + 1 : ℕ) : ℤ) ≠ ⟨3⟩ :=
        fun h3 ↦ hx0 ((fin4_F_traj_three_iff hx ((N + 1 : ℕ) : ℤ)).mp h3)
      have hyk : fin4JumpSeq ((N + 1 : ℕ) : ℤ) = ⟨3⟩ :=
        congrArg DiscFin4.mk (ite_eq_left (by omega))
      rw [Real.dist_eq, sub_zero, discFin4_dist_eq,
        ite_eq_right (by rw [hyk]; exact hxk), abs_one] at h1
      norm_num at h1
  have hF_not_aa : ¬ HasShadowingProp ({c012, c021} : Set _) .average .average := by
    rw [hasShadowingProp_iff]; push Not
    refine ⟨1 / 4, by norm_num, fun ε hε ↦ ⟨fin4JumpSeq,
      IsPseudoTrajectory.average_of_single hε.le
        (isPseudoTrajectory_single_iff.mpr ⟨0, fin4JumpSeq_perturbationSet⟩),
      fun x hx hshad ↦ ?_⟩⟩
    rcases mem_atTop_sets.mp ((shadows_average_iff.mp hshad).eventually_le_of_gt
      (by norm_num : (1 / 4 : ℝ) < 1 / 3)) with ⟨N₀, hN₀⟩
    set N := max N₀ 2
    have havg : twoSidedWindowAvg (fun k ↦ dist (x k) (fin4JumpSeq k)) N ≤ 1 / 3 :=
      hN₀ N (le_max_left N₀ 2)
    have hsum_ge :
        (N : ℝ) ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (fin4JumpSeq k) := by
      by_cases hx0 : x 0 = ⟨3⟩
      · let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc.symm
          _ ≤ ∑ k ∈ S, dist (x k) (fin4JumpSeq k) := Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_Icc] at hk
              have hxk : x k = ⟨3⟩ := (fin4_F_traj_three_iff hx k).mpr hx0
              have hyk : fin4JumpSeq k ≠ ⟨3⟩ := hy_le_zero k (by omega)
              rw [discFin4_dist_eq, ite_eq_right (by rw [hxk]; exact Ne.symm hyk)]
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (fin4JumpSeq k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                (fun _ _ _ ↦ dist_nonneg)
      · let S : Finset ℤ := Finset.Icc 1 (N : ℤ)
        have hc : S.card = N := by dsimp [S]; rw [Int.card_Icc]; omega
        calc (N : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc.symm
          _ ≤ ∑ k ∈ S, dist (x k) (fin4JumpSeq k) := Finset.sum_le_sum fun k hk ↦ by
              simp only [S, Finset.mem_Icc] at hk
              have hxk : x k ≠ ⟨3⟩ := fun h3 ↦ hx0 ((fin4_F_traj_three_iff hx k).mp h3)
              have hyk : fin4JumpSeq k = ⟨3⟩ := congrArg DiscFin4.mk (ite_eq_left (by omega))
              rw [discFin4_dist_eq, ite_eq_right (by rw [hyk]; exact hxk)]
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (fin4JumpSeq k) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                (fun _ _ _ ↦ dist_nonneg)
    have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 2
    rw [twoSidedWindowAvg_def, div_le_iff₀ (by positivity)] at havg
    linarith [hsum_ge.trans havg]
  refine ⟨DiscFin4, discFin4MetricSpace, g, f, h, Finite.compactSpace,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrArg DiscFin4.val (congrFun heq ⟨0⟩)
    revert h0; decide
  · intro heq; have h0 := congrArg DiscFin4.val (congrFun heq ⟨0⟩)
    revert h0; decide
  · intro b x; cases b
    · rfl
    · exact conjPerm_c123 x
  · intro b x x'; cases b
    · rfl
    · change dist (conjPermHomeo x) (conjPermHomeo x') = dist x x'
      simp only [discFin4_dist_eq, conjPermHomeo.injective.eq_iff]
  · rw [hrg]; exact hG_shad.2
  · rw [hrf]; exact hF_not_aa
  · rw [hrg]; exact hG_sl
  · rw [hrf]; exact hF_not_sl

end PairwiseConjugacyCounterexample

end Papers.arxiv_2501_00834
