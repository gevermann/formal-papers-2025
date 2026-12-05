module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Foundations for Primitive Periodic Points of Order-Zero Entire Maps

Foundational definitions and basic API for Adi Glücksam and Shira Tanny,
*On the (Dis)connection Between Growth and Primitive Periodic Points*
(`arXiv:2503.20034`, `P-periodic-points.tex`).

## Main declarations

- **Primitive and isolated periodic points**:
  - `Papers.arxiv_2503_20034.IsPrimitivePeriodicPt`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_def`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_iff`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_iff_iterate`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_conj_iff`.
  - `Papers.arxiv_2503_20034.IsIsolatedPeriodicPt`,
    `Papers.arxiv_2503_20034.IsIsolatedPrimitivePeriodicPt`,
    `Papers.arxiv_2503_20034.isIsolatedPeriodicPt_conj_iff`,
    `Papers.arxiv_2503_20034.isIsolatedPrimitivePeriodicPt_conj_iff`,
    `Papers.arxiv_2503_20034.IsIsolatedPrimitivePeriodicPt.exists_nhds_inter_eq_singleton`.
  - `Papers.arxiv_2503_20034.isIsolatedPeriodicPt_of_isInvertible_fderiv_sub_id`,
    `Papers.arxiv_2503_20034.isIsolatedPeriodicPt_of_upperTriangular_fderiv`: Inverse Function
    Theorem
    isolation criteria in general complete complex normed spaces and in `EuclideanSpace ℂ (Fin 2)`.
  - `Papers.arxiv_2503_20034.primitivePeriodicCount`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount_le_primitivePeriodicCount`,
    `Papers.arxiv_2503_20034.primitivePeriodicCount_mono`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount_mono`,
    `Papers.arxiv_2503_20034.card_le_primitivePeriodicCount`,
    `Papers.arxiv_2503_20034.card_le_isolatedPrimitivePeriodicCount`,
    `Papers.arxiv_2503_20034.primitivePeriodicCount_scaleConj`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount_scaleConj`.
- **Maximum modulus and order-zero growth**:
  - `Papers.arxiv_2503_20034.maxModulus`, `Papers.arxiv_2503_20034.maxModulus_def`,
    `Papers.arxiv_2503_20034.maxModulus_nonneg`, `Papers.arxiv_2503_20034.norm_le_maxModulus`,
    `Papers.arxiv_2503_20034.maxModulus_le_of_forall_norm_le`,
    `Papers.arxiv_2503_20034.maxModulus_mono`,
    `Papers.arxiv_2503_20034.maxModulus_eq_sphere`,
    `Papers.arxiv_2503_20034.maxModulus_scaleConj`.
  - `Papers.arxiv_2503_20034.IsOrderZero`, `Papers.arxiv_2503_20034.isOrderZero_def`,
    `Papers.arxiv_2503_20034.isOrderZero_iff`,
    `Papers.arxiv_2503_20034.isOrderZero_iff_orderLE_zero`,
    `Papers.arxiv_2503_20034.isOrderZero_of_norm_le_exp_sq_log`,
    `Papers.arxiv_2503_20034.IsOrderZero.add`,
    `Papers.arxiv_2503_20034.IsOrderZero.const_smul`,
    `Papers.arxiv_2503_20034.IsOrderZero.comp_smul`,
    `Papers.arxiv_2503_20034.isOrderZero_id`, `Papers.arxiv_2503_20034.isOrderZero_const`.
- **Standard plane rotation and single-period construction**:
  - `Papers.arxiv_2503_20034.planeRot`, `Papers.arxiv_2503_20034.planeRot_def`,
    `Papers.arxiv_2503_20034.planeRot_apply`,
    `Papers.arxiv_2503_20034.differentiable_planeRot`, `Papers.arxiv_2503_20034.norm_planeRot`,
    `Papers.arxiv_2503_20034.planeRot_iterate`, `Papers.arxiv_2503_20034.planeRot_iterate_self`,
    `Papers.arxiv_2503_20034.isPrimitivePeriodicPt_planeRot_iff`.
  - `Papers.arxiv_2503_20034.single_period_example`,
    `Papers.arxiv_2503_20034.single_period_example_counterexample_zero`.
- **Gluing claim sign counterexample & `[Nontrivial]` witnesses**:
  - `gluing_claim_wrong_normal_sign_counterexample`,
    `exists_isPrimitivePeriodicPt_and_not_isPrimitivePeriodicPt`,
    `exists_isIsolatedPrimitivePeriodicPt_and_not_isIsolatedPrimitivePeriodicPt`,
    `isIsolatedPrimitivePeriodicPt_sq_sub_one_zero`,
    `not_isIsolatedPrimitivePeriodicPt_planeRot_two_one`,
    `not_isOrderZero_cexp`, `exists_isOrderZero_and_not_isOrderZero`.

## Source correspondence

In `P-periodic-points.tex`:

- Section 1 (`\label{sec:intro}`, lines 24, 32, 37--48):
  `Papers.arxiv_2503_20034.IsPrimitivePeriodicPt`,
  `Papers.arxiv_2503_20034.IsIsolatedPeriodicPt`,
  `Papers.arxiv_2503_20034.IsIsolatedPrimitivePeriodicPt`,
  `Papers.arxiv_2503_20034.primitivePeriodicCount`,
  `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount`,
  `Papers.arxiv_2503_20034.maxModulus`, `Papers.arxiv_2503_20034.IsOrderZero`.
- Section 2 (`\label{clm:glueing}`, lines 107--113):
  `Papers.arxiv_2503_20034.gluing_claim_wrong_normal_sign_counterexample`.
- Section 3.2 (`\label{ex:single_period}`, lines 265--276): `Papers.arxiv_2503_20034.planeRot`,
  `Papers.arxiv_2503_20034.single_period_example`,
  `Papers.arxiv_2503_20034.single_period_example_counterexample_zero`.

## Formalization Notes

1. In `\label{clm:glueing}` (lines 107--113), the boundary inequality is written
   $\partial f / \partial n_1 \le \partial f / \partial n_2$ where $n_1$ is the outer normal to
   $\Omega_1$ and $n_2 = -n_1$ is the outer normal to $\Omega \setminus \Omega_1$; the correct
   subharmonic gluing condition requires
   $\partial f / \partial n_1 + \partial f / \partial n_2 \le 0$ (same-direction jump). Refuted by
   `Papers.arxiv_2503_20034.gluing_claim_wrong_normal_sign_counterexample`.
2. In `\label{ex:single_period}` (lines 266--276), the hypothesis $z_j \neq 0$ (and $1 \le p$,
   plus the typo $k - 1$ for $p - 1$) is omitted: if $z_j = 0$, the origin is fixed by $\Theta_p$
   and fails to have primitive period $p \ge 2$. Repaired in
   `Papers.arxiv_2503_20034.single_period_example` and refuted without $z_j \neq 0$ in
   `Papers.arxiv_2503_20034.single_period_example_counterexample_zero`.
-/

@[expose] public section

open Asymptotics Bornology Filter Metric Set
open scoped Pointwise Topology

namespace Papers.arxiv_2503_20034

/-! ### Primitive and isolated periodic points -/

section PeriodicPts

variable {α β : Type*}

/-- A point `z` is a **`p`-primitive periodic point** of `f : α → α` if `0 < p` and the minimal
period of `z` under `f` equals `p`. -/
def IsPrimitivePeriodicPt (f : α → α) (p : ℕ) (z : α) : Prop :=
  0 < p ∧ Function.minimalPeriod f z = p

/-- Unfolding identity for `Papers.arxiv_2503_20034.IsPrimitivePeriodicPt`. -/
theorem isPrimitivePeriodicPt_def (f : α → α) (p : ℕ) (z : α) :
    IsPrimitivePeriodicPt f p z = (0 < p ∧ Function.minimalPeriod f z = p) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2503_20034.IsPrimitivePeriodicPt`. -/
@[simp, grind =]
theorem isPrimitivePeriodicPt_iff {f : α → α} {p : ℕ} {z : α} :
    IsPrimitivePeriodicPt f p z ↔ 0 < p ∧ Function.minimalPeriod f z = p :=
  Iff.rfl

/-- A primitive periodic point of period `p` has positive period `0 < p`. -/
theorem IsPrimitivePeriodicPt.pos {f : α → α} {p : ℕ} {z : α}
    (h : IsPrimitivePeriodicPt f p z) : 0 < p :=
  h.1

/-- The minimal period of a `p`-primitive periodic point equals `p`. -/
theorem IsPrimitivePeriodicPt.minimalPeriod_eq {f : α → α} {p : ℕ} {z : α}
    (h : IsPrimitivePeriodicPt f p z) : Function.minimalPeriod f z = p :=
  h.2

/-- A `p`-primitive periodic point is fixed by `f^[p]`. -/
theorem IsPrimitivePeriodicPt.iterate_eq {f : α → α} {p : ℕ} {z : α}
    (h : IsPrimitivePeriodicPt f p z) : f^[p] z = z := by
  rw [← h.2]
  exact Function.iterate_minimalPeriod

/-- No positive iterate strictly smaller than `p` fixes a `p`-primitive periodic point. -/
theorem IsPrimitivePeriodicPt.iterate_ne {f : α → α} {p : ℕ} {z : α}
    (h : IsPrimitivePeriodicPt f p z) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    f^[j] z ≠ z :=
  Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (h.2.symm ▸ hjp)

/-- Iterate characterization of `p`-primitive periodic points: `0 < p`, `f^[p] z = z`, and
`f^[j] z ≠ z` for all `1 ≤ j < p`. -/
theorem isPrimitivePeriodicPt_iff_iterate {f : α → α} {p : ℕ} {z : α} :
    IsPrimitivePeriodicPt f p z ↔
      0 < p ∧ f^[p] z = z ∧ ∀ j : ℕ, 1 ≤ j → j < p → f^[j] z ≠ z := by
  refine ⟨fun h ↦ ⟨h.pos, h.iterate_eq, fun _ hj1 hjp ↦ h.iterate_ne hj1 hjp⟩, ?_⟩
  rintro ⟨hp, hper, hmin⟩
  refine ⟨hp, le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hp hper) ?_⟩
  by_contra! hlt
  have hpos : 0 < Function.minimalPeriod f z := Function.IsPeriodicPt.minimalPeriod_pos hp hper
  exact hmin (Function.minimalPeriod f z) hpos hlt Function.iterate_minimalPeriod

/-- Primitive periodicity is preserved and reflected under semiconjugacy by a bijection. -/
theorem isPrimitivePeriodicPt_semiconj_equiv_iff (e : α ≃ β) {f : α → α} {g : β → β}
    (hconj : Function.Semiconj e f g) (p : ℕ) (z : α) :
    IsPrimitivePeriodicPt g p (e z) ↔ IsPrimitivePeriodicPt f p z := by
  have hiter : ∀ k : ℕ, g^[k] (e z) = e (f^[k] z) := fun k ↦ (hconj.iterate_right k z).symm
  simp only [isPrimitivePeriodicPt_iff_iterate, hiter, ne_eq, e.injective.eq_iff]

/-- Conjugation by a bijection `e : α ≃ β` preserves and reflects primitive periodic points. -/
theorem isPrimitivePeriodicPt_conj_iff (e : α ≃ β) (f : α → α) (p : ℕ) (z : α) :
    IsPrimitivePeriodicPt (fun y ↦ e (f (e.symm y))) p (e z) ↔ IsPrimitivePeriodicPt f p z :=
  isPrimitivePeriodicPt_semiconj_equiv_iff e (fun x ↦ by simp) p z

end PeriodicPts

section IsolatedPeriodicPts

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- A point `z` is an **isolated `p`-periodic point** of `f : E → E` if `f^[p] z = z` and `z` is
the unique fixed point of `f^[p]` in some neighborhood of `z`. -/
def IsIsolatedPeriodicPt (f : E → E) (p : ℕ) (z : E) : Prop :=
  f^[p] z = z ∧ ∃ U ∈ 𝓝 z, ∀ w ∈ U, f^[p] w = w → w = z

/-- Unfolding identity for `Papers.arxiv_2503_20034.IsIsolatedPeriodicPt`. -/
theorem isIsolatedPeriodicPt_def (f : E → E) (p : ℕ) (z : E) :
    IsIsolatedPeriodicPt f p z =
      (f^[p] z = z ∧ ∃ U ∈ 𝓝 z, ∀ w ∈ U, f^[p] w = w → w = z) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2503_20034.IsIsolatedPeriodicPt`. -/
@[simp, grind =]
theorem isIsolatedPeriodicPt_iff {f : E → E} {p : ℕ} {z : E} :
    IsIsolatedPeriodicPt f p z ↔
      f^[p] z = z ∧ ∃ U ∈ 𝓝 z, ∀ w ∈ U, f^[p] w = w → w = z :=
  Iff.rfl

/-- An isolated `p`-periodic point is fixed by `f^[p]`. -/
theorem IsIsolatedPeriodicPt.iterate_eq {f : E → E} {p : ℕ} {z : E}
    (h : IsIsolatedPeriodicPt f p z) : f^[p] z = z :=
  h.1

/-- Conjugation by a homeomorphism `e : E ≃ₜ F` preserves and reflects isolated `p`-periodic
points. -/
theorem isIsolatedPeriodicPt_conj_iff (e : E ≃ₜ F) (f : E → E) (p : ℕ) (z : E) :
    IsIsolatedPeriodicPt (fun y ↦ e (f (e.symm y))) p (e z) ↔ IsIsolatedPeriodicPt f p z := by
  let g : F → F := fun y ↦ e (f (e.symm y))
  have hsem : Function.Semiconj e f g := fun x ↦ by simp [g]
  have hiter : ∀ x : E, g^[p] (e x) = e (f^[p] x) := fun x ↦ (hsem.iterate_right p x).symm
  constructor
  · rintro ⟨hfix, V, hV, hiso⟩
    refine ⟨e.injective (by rwa [← hiter]), e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV,
      fun w hw hfw ↦ ?_⟩
    exact e.injective (hiso (e w) hw (by rw [hiter, hfw]))
  · rintro ⟨hfix, U, hU, hiso⟩
    refine ⟨by rw [hiter, hfix], e.symm ⁻¹' U, ?_, fun y hy hgy ↦ ?_⟩
    · exact (e.symm.continuous.continuousAt (x := e z)).preimage_mem_nhds (by simpa using hU)
    · have hfw : f^[p] (e.symm y) = e.symm y := by
        apply e.injective
        rw [← hiter, e.apply_symm_apply, hgy]
      have hw : e.symm y = z := hiso (e.symm y) hy hfw
      simpa [hw] using (e.apply_symm_apply y).symm

/-- A point `z` is an **isolated `p`-primitive periodic point** of `f : E → E` if it is both a
`p`-primitive periodic point and an isolated `p`-periodic point. -/
def IsIsolatedPrimitivePeriodicPt (f : E → E) (p : ℕ) (z : E) : Prop :=
  IsPrimitivePeriodicPt f p z ∧ IsIsolatedPeriodicPt f p z

/-- Unfolding identity for `Papers.arxiv_2503_20034.IsIsolatedPrimitivePeriodicPt`. -/
theorem isIsolatedPrimitivePeriodicPt_def (f : E → E) (p : ℕ) (z : E) :
    IsIsolatedPrimitivePeriodicPt f p z =
      (IsPrimitivePeriodicPt f p z ∧ IsIsolatedPeriodicPt f p z) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2503_20034.IsIsolatedPrimitivePeriodicPt`. -/
@[simp, grind =]
theorem isIsolatedPrimitivePeriodicPt_iff {f : E → E} {p : ℕ} {z : E} :
    IsIsolatedPrimitivePeriodicPt f p z ↔
      IsPrimitivePeriodicPt f p z ∧ IsIsolatedPeriodicPt f p z :=
  Iff.rfl

/-- An isolated `p`-primitive periodic point is in particular a `p`-primitive periodic point. -/
theorem IsIsolatedPrimitivePeriodicPt.isPrimitivePeriodicPt {f : E → E} {p : ℕ} {z : E}
    (h : IsIsolatedPrimitivePeriodicPt f p z) : IsPrimitivePeriodicPt f p z :=
  h.1

/-- An isolated `p`-primitive periodic point is in particular an isolated `p`-periodic point. -/
theorem IsIsolatedPrimitivePeriodicPt.isIsolatedPeriodicPt {f : E → E} {p : ℕ} {z : E}
    (h : IsIsolatedPrimitivePeriodicPt f p z) : IsIsolatedPeriodicPt f p z :=
  h.2

/-- Conjugation by a homeomorphism `e : E ≃ₜ F` preserves and reflects isolated `p`-primitive
periodic points. -/
theorem isIsolatedPrimitivePeriodicPt_conj_iff (e : E ≃ₜ F) (f : E → E) (p : ℕ) (z : E) :
    IsIsolatedPrimitivePeriodicPt (fun y ↦ e (f (e.symm y))) p (e z) ↔
      IsIsolatedPrimitivePeriodicPt f p z := by
  simp only [isIsolatedPrimitivePeriodicPt_iff, isIsolatedPeriodicPt_conj_iff]
  exact and_congr_left' (isPrimitivePeriodicPt_conj_iff e.toEquiv f p z)

/-- An isolated `p`-primitive periodic point `z` is isolated within the set of all `p`-primitive
periodic points of `f`. -/
theorem IsIsolatedPrimitivePeriodicPt.exists_nhds_inter_eq_singleton {f : E → E} {p : ℕ} {z : E}
    (hz : IsIsolatedPrimitivePeriodicPt f p z) :
    ∃ U ∈ 𝓝 z, U ∩ {w | IsPrimitivePeriodicPt f p w} = {z} := by
  obtain ⟨_, U, hU, hiso⟩ := hz.isIsolatedPeriodicPt
  refine ⟨U, hU, Set.Subset.antisymm ?_ ?_⟩
  · rintro w ⟨hwU, hwp⟩
    exact Set.mem_singleton_iff.2 (hiso w hwU hwp.iterate_eq)
  · rintro w rfl
    exact ⟨mem_of_mem_nhds hU, hz.isPrimitivePeriodicPt⟩

end IsolatedPeriodicPts

/-! ### Inverse Function Theorem isolation criteria -/

section IFTIsolation

/-- **Inverse Function Theorem isolation criterion.** On a complete complex normed space `E`, if
`f^[p] z = z` and `w ↦ f^[p] w - w` has an invertible strict `ℂ`-Fréchet derivative `L` at `z`,
then `z` is an isolated `p`-periodic point of `f`. -/
theorem isIsolatedPeriodicPt_of_isInvertible_fderiv_sub_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : E → E} {p : ℕ} {z : E}
    (hfz : f^[p] z = z) (L : E ≃L[ℂ] E)
    (hderiv : HasStrictFDerivAt (fun w ↦ f^[p] w - w) (L : E →L[ℂ] E) z) :
    IsIsolatedPeriodicPt f p z := by
  let g : E → E := fun w ↦ f^[p] w - w
  have hg : HasStrictFDerivAt g (L : E →L[ℂ] E) z := hderiv
  refine ⟨hfz, {w | hg.localInverse g L z (g w) = w}, hg.eventually_left_inverse, ?_⟩
  intro w hw hfw
  have hgw : g w = g z := by simp [g, hfw, hfz]
  have hleft : hg.localInverse g L z (g w) = w := hw
  rw [hgw, hg.localInverse_apply_image] at hleft
  exact hleft.symm

private lemma differentiable_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → E} (hf : Differentiable ℂ f) (p : ℕ) : Differentiable ℂ (f^[p]) := by
  induction p with
  | zero => exact differentiable_id
  | succ p ih =>
    simpa only [Function.iterate_succ] using ih.comp hf

private lemma euclideanSpace_fin2_decomp (x : EuclideanSpace ℂ (Fin 2)) :
    x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  ext i
  fin_cases i <;> simp

private lemma continuousLinearEquiv_of_upperTriangular
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) {a b c : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0)
    (h0 : T (EuclideanSpace.single 0 1) = a • EuclideanSpace.single 0 1)
    (h1 : T (EuclideanSpace.single 1 1) =
      b • EuclideanSpace.single 0 1 + c • EuclideanSpace.single 1 1) :
    ∃ L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
      (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = T := by
  have hT_apply : ∀ x : EuclideanSpace ℂ (Fin 2),
      (T x) 0 = a * x 0 + b * x 1 ∧ (T x) 1 = c * x 1 := fun x ↦ by
    have hTx : T x = x 0 • (a • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        x 1 • (b • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
      conv_lhs => rw [euclideanSpace_fin2_decomp x]
      rw [map_add, map_smul, map_smul, h0, h1]
    rw [hTx]
    constructor <;> simp [mul_comm]
  let invFun : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun y ↦
    WithLp.toLp 2 ![a⁻¹ * (y 0 - b * c⁻¹ * y 1), c⁻¹ * y 1]
  let e : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toLinearMap := T.toLinearMap
      invFun := invFun
      left_inv := fun x ↦ by
        ext i
        have ⟨hT0, hT1⟩ := hT_apply x
        fin_cases i
        · dsimp [invFun]
          rw [hT0, hT1]
          field_simp [ha, hc]
          ring
        · dsimp [invFun]
          rw [hT1]
          field_simp [hc]
      right_inv := fun y ↦ by
        ext i
        have ⟨hT0, hT1⟩ := hT_apply (invFun y)
        fin_cases i
        · change (T (invFun y)) 0 = y 0
          rw [hT0]
          dsimp [invFun]
          field_simp [ha, hc]
          ring
        · change (T (invFun y)) 1 = y 1
          rw [hT1]
          dsimp [invFun]
          field_simp [hc] }
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext x i
  rfl

/-- **Upper-triangular Jacobian isolation criterion in `ℂ²`.** For an entire map
`f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)` with `f^[p] z = z`, if
`fderiv ℂ (f^[p]) z - id` acts upper-triangularly on the standard basis with nonzero diagonal
entries `a ≠ 0` and `c ≠ 0`, then `z` is an isolated `p`-periodic point of `f`. -/
theorem isIsolatedPeriodicPt_of_upperTriangular_fderiv
    {f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hf : Differentiable ℂ f)
    {p : ℕ} {z : EuclideanSpace ℂ (Fin 2)} (hfz : f^[p] z = z) {a b c : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0)
    (h0 : (fderiv ℂ (f^[p]) z - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (h1 : (fderiv ℂ (f^[p]) z - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      b • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        c • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) :
    IsIsolatedPeriodicPt f p z := by
  let g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun w ↦ f^[p] w - w
  have hf_iter : Differentiable ℂ (f^[p]) := differentiable_iterate hf p
  have hg_diff : Differentiable ℂ g := hf_iter.sub differentiable_id
  have hg_anal : AnalyticAt ℂ g z :=
    hg_diff.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem
  have hg_strict : HasStrictFDerivAt g (fderiv ℂ g z) z := hg_anal.hasStrictFDerivAt
  have hfderiv_eq : fderiv ℂ g z =
      fderiv ℂ (f^[p]) z - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
    ((hf_iter z).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
  obtain ⟨L, hL⟩ := continuousLinearEquiv_of_upperTriangular
    (fderiv ℂ (f^[p]) z - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) ha hc h0 h1
  rw [hfderiv_eq, ← hL] at hg_strict
  exact isIsolatedPeriodicPt_of_isInvertible_fderiv_sub_id hfz L hg_strict

end IFTIsolation

/-! ### Counting functions for primitive periodic points -/

section Counting

variable {E : Type*} [NormedAddCommGroup E]

/-- Number (in `ℕ∞`) of `p`-primitive periodic points of `f : E → E` in the open ball
`Metric.ball 0 r`. -/
noncomputable def primitivePeriodicCount (f : E → E) (p : ℕ) (r : ℝ) : ℕ∞ :=
  (Metric.ball (0 : E) r ∩ {z | IsPrimitivePeriodicPt f p z}).encard

/-- Number (in `ℕ∞`) of isolated `p`-primitive periodic points of `f : E → E` in the open ball
`Metric.ball 0 r`. -/
noncomputable def isolatedPrimitivePeriodicCount (f : E → E) (p : ℕ) (r : ℝ) : ℕ∞ :=
  (Metric.ball (0 : E) r ∩ {z | IsIsolatedPrimitivePeriodicPt f p z}).encard

/-- Unfolding identity for `Papers.arxiv_2503_20034.primitivePeriodicCount`. -/
theorem primitivePeriodicCount_def (f : E → E) (p : ℕ) (r : ℝ) :
    primitivePeriodicCount f p r =
      (Metric.ball (0 : E) r ∩ {z | IsPrimitivePeriodicPt f p z}).encard :=
  rfl

/-- Unfolding identity for `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount`. -/
theorem isolatedPrimitivePeriodicCount_def (f : E → E) (p : ℕ) (r : ℝ) :
    isolatedPrimitivePeriodicCount f p r =
      (Metric.ball (0 : E) r ∩ {z | IsIsolatedPrimitivePeriodicPt f p z}).encard :=
  rfl

/-- The count of isolated `p`-primitive periodic points is at most the count of all `p`-primitive
periodic points. -/
theorem isolatedPrimitivePeriodicCount_le_primitivePeriodicCount (f : E → E) (p : ℕ) (r : ℝ) :
    isolatedPrimitivePeriodicCount f p r ≤ primitivePeriodicCount f p r :=
  Set.encard_le_encard fun _ hz ↦ ⟨hz.1, hz.2.isPrimitivePeriodicPt⟩

/-- `primitivePeriodicCount` is monotone in the radius `r`. -/
theorem primitivePeriodicCount_mono (f : E → E) (p : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    primitivePeriodicCount f p r₁ ≤ primitivePeriodicCount f p r₂ :=
  Set.encard_le_encard (Set.inter_subset_inter_left _ (Metric.ball_subset_ball h))

/-- `isolatedPrimitivePeriodicCount` is monotone in the radius `r`. -/
theorem isolatedPrimitivePeriodicCount_mono (f : E → E) (p : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    isolatedPrimitivePeriodicCount f p r₁ ≤ isolatedPrimitivePeriodicCount f p r₂ :=
  Set.encard_le_encard (Set.inter_subset_inter_left _ (Metric.ball_subset_ball h))

/-- A `Finset` of `p`-primitive periodic points inside `Metric.ball 0 r` gives a lower bound on
`primitivePeriodicCount f p r`. -/
theorem card_le_primitivePeriodicCount {f : E → E} {p : ℕ} {r : ℝ} {S : Finset E}
    (hball : ∀ z ∈ S, z ∈ Metric.ball (0 : E) r)
    (hper : ∀ z ∈ S, IsPrimitivePeriodicPt f p z) :
    (S.card : ℕ∞) ≤ primitivePeriodicCount f p r := by
  rw [← Set.encard_coe_eq_coe_finsetCard, primitivePeriodicCount_def]
  exact Set.encard_le_encard fun z hz ↦ ⟨hball z hz, hper z hz⟩

/-- A `Finset` of isolated `p`-primitive periodic points inside `Metric.ball 0 r` gives a lower
bound on `isolatedPrimitivePeriodicCount f p r`. -/
theorem card_le_isolatedPrimitivePeriodicCount {f : E → E} {p : ℕ} {r : ℝ} {S : Finset E}
    (hball : ∀ z ∈ S, z ∈ Metric.ball (0 : E) r)
    (hper : ∀ z ∈ S, IsIsolatedPrimitivePeriodicPt f p z) :
    (S.card : ℕ∞) ≤ isolatedPrimitivePeriodicCount f p r := by
  rw [← Set.encard_coe_eq_coe_finsetCard, isolatedPrimitivePeriodicCount_def]
  exact Set.encard_le_encard fun z hz ↦ ⟨hball z hz, hper z hz⟩

section ScaleConj

variable [NormedSpace ℂ E]

private noncomputable def scaleHomeomorph {c : ℝ} (hc : 0 < c) : E ≃ₜ E where
  toFun z := (c : ℂ) • z
  invFun z := (c⁻¹ : ℂ) • z
  left_inv z := by
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_smul]
  right_inv z := by
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_smul]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private lemma scaleHomeomorph_apply {c : ℝ} (hc : 0 < c) (z : E) :
    scaleHomeomorph hc z = (c : ℂ) • z :=
  rfl

private lemma mem_ball_scaleHomeomorph_iff {c r : ℝ} (hc : 0 < c) (z : E) :
    scaleHomeomorph hc z ∈ Metric.ball (0 : E) (c * r) ↔ z ∈ Metric.ball (0 : E) r := by
  rw [scaleHomeomorph_apply, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc]

private lemma encard_ball_inter_scaleHomeomorph {c r : ℝ} (hc : 0 < c) {P Q : E → Prop}
    (hPQ : ∀ z : E, P z ↔ Q (scaleHomeomorph hc z)) :
    (Metric.ball (0 : E) r ∩ {z | P z}).encard =
      (Metric.ball (0 : E) (c * r) ∩ {w | Q w}).encard := by
  let e : E ≃ₜ E := scaleHomeomorph hc
  have himg : e '' (Metric.ball (0 : E) r ∩ {z | P z}) =
      Metric.ball (0 : E) (c * r) ∩ {w | Q w} := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzb, hzp⟩, rfl⟩
      exact ⟨(mem_ball_scaleHomeomorph_iff hc z).2 hzb, (hPQ z).1 hzp⟩
    · rintro ⟨hwb, hwp⟩
      refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
      · exact (mem_ball_scaleHomeomorph_iff hc (e.symm w)).1 (by rwa [e.apply_symm_apply])
      · exact (hPQ (e.symm w)).2 (by rwa [e.apply_symm_apply])
  rw [← himg, e.injective.encard_image]

/-- Scaling-conjugacy identity for `primitivePeriodicCount`: conjugating `f` by `z ↦ (c : ℂ) • z`
(`0 < c`) rescales the counting radius from `r` to `c * r`. -/
theorem primitivePeriodicCount_scaleConj (f : E → E) (p : ℕ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    primitivePeriodicCount (fun z ↦ (c⁻¹ : ℂ) • f ((c : ℂ) • z)) p r =
      primitivePeriodicCount f p (c * r) := by
  rw [primitivePeriodicCount_def, primitivePeriodicCount_def]
  refine encard_ball_inter_scaleHomeomorph hc fun z ↦ ?_
  have h := isPrimitivePeriodicPt_conj_iff (scaleHomeomorph hc).toEquiv.symm f p
    ((scaleHomeomorph hc).toEquiv z)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Scaling-conjugacy identity for `isolatedPrimitivePeriodicCount`: conjugating `f` by
`z ↦ (c : ℂ) • z` (`0 < c`) rescales the counting radius from `r` to `c * r`. -/
theorem isolatedPrimitivePeriodicCount_scaleConj (f : E → E) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (r : ℝ) :
    isolatedPrimitivePeriodicCount (fun z ↦ (c⁻¹ : ℂ) • f ((c : ℂ) • z)) p r =
      isolatedPrimitivePeriodicCount f p (c * r) := by
  rw [isolatedPrimitivePeriodicCount_def, isolatedPrimitivePeriodicCount_def]
  refine encard_ball_inter_scaleHomeomorph hc fun z ↦ ?_
  have h := isIsolatedPrimitivePeriodicPt_conj_iff (scaleHomeomorph hc).symm f p
    (scaleHomeomorph hc z)
  rw [Homeomorph.symm_apply_apply] at h
  exact h

end ScaleConj

end Counting

/-! ### Maximum modulus function and order zero -/

section MaxModulus

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The **maximum modulus function** `M_f(r) = sup {‖f z‖ : z ∈ closedBall 0 r}` of `f : E → F`. -/
noncomputable def maxModulus (f : E → F) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : E) r)

/-- Unfolding identity for `Papers.arxiv_2503_20034.maxModulus`. -/
theorem maxModulus_def (f : E → F) (r : ℝ) :
    maxModulus f r = sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : E) r) :=
  rfl

/-- The maximum modulus function is always nonnegative. -/
theorem maxModulus_nonneg (f : E → F) (r : ℝ) : 0 ≤ maxModulus f r :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- For a continuous map `f : E → F` on a proper normed group `E`, `‖f z‖ ≤ maxModulus f r`
whenever `z ∈ Metric.closedBall 0 r`. -/
theorem norm_le_maxModulus [ProperSpace E] {f : E → F} (hf : Continuous f) {r : ℝ} {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) r) : ‖f z‖ ≤ maxModulus f r :=
  le_csSup ((isCompact_closedBall (0 : E) r).image hf.norm).bddAbove (Set.mem_image_of_mem _ hz)

/-- If `‖f z‖ ≤ C` on `Metric.closedBall 0 r` with `0 ≤ C`, then `maxModulus f r ≤ C`. -/
theorem maxModulus_le_of_forall_norm_le {f : E → F} {r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ Metric.closedBall (0 : E) r, ‖f z‖ ≤ C) : maxModulus f r ≤ C :=
  Real.sSup_le (fun _ ⟨z, hz, hy⟩ ↦ hy ▸ h z hz) hC

/-- For a continuous map `f : E → F` on a proper normed group `E`, `maxModulus f` is monotone in
the radius `r`. -/
theorem maxModulus_mono [ProperSpace E] {f : E → F} (hf : Continuous f) {r₁ r₂ : ℝ}
    (h : r₁ ≤ r₂) : maxModulus f r₁ ≤ maxModulus f r₂ :=
  maxModulus_le_of_forall_norm_le (maxModulus_nonneg f r₂) fun _ hz ↦
    norm_le_maxModulus hf (Metric.closedBall_subset_closedBall h hz)

/-- By the maximum modulus principle, the maximum modulus of an entire map on a finite-dimensional
nontrivial complex normed space agrees with the supremum of `‖f‖` on the boundary sphere
`Metric.sphere 0 r` for every `0 ≤ r`. -/
theorem maxModulus_eq_sphere [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [NormedSpace ℂ F] {f : E → F} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    maxModulus f r = sSup ((fun z ↦ ‖f z‖) '' Metric.sphere (0 : E) r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [maxModulus_def]
  have hreal : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hprop : ProperSpace E := FiniteDimensional.proper ℂ E
  have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : E) r) :=
    ((isCompact_closedBall (0 : E) r).image hf.continuous.norm).bddAbove
  have hbdd_sp : BddAbove ((fun z ↦ ‖f z‖) '' Metric.sphere (0 : E) r) :=
    ((isCompact_sphere (0 : E) r).image hf.continuous.norm).bddAbove
  obtain ⟨z₀, hz₀_fr, hz₀_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : E)) (r := r)) (Metric.nonempty_ball.2 hrpos)
    hf.diffContOnCl
  rw [frontier_ball (0 : E) hrpos.ne'] at hz₀_fr
  rw [closure_ball (0 : E) hrpos.ne'] at hz₀_max
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Metric.nonempty_closedBall.2 hr).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hz₀_max hz).trans (le_csSup hbdd_sp (Set.mem_image_of_mem _ hz₀_fr))
  · exact csSup_le_csSup hbdd_cl (Set.Nonempty.image _ ⟨z₀, hz₀_fr⟩)
      (Set.image_mono Metric.sphere_subset_closedBall)

/-- Scaling-conjugacy identity for `maxModulus`: for `0 < c`,
`maxModulus (fun z ↦ (c⁻¹ : ℂ) • f ((c : ℂ) • z)) r = c⁻¹ * maxModulus f (c * r)`. -/
theorem maxModulus_scaleConj [NormedSpace ℂ E] [NormedSpace ℂ F] (f : E → F) {c : ℝ}
    (hc : 0 < c) (r : ℝ) :
    maxModulus (fun z ↦ (c⁻¹ : ℂ) • f ((c : ℂ) • z)) r = c⁻¹ * maxModulus f (c * r) := by
  have himg : (fun z ↦ ‖(c⁻¹ : ℂ) • f ((c : ℂ) • z)‖) '' Metric.closedBall (0 : E) r =
      c⁻¹ • ((fun w ↦ ‖f w‖) '' Metric.closedBall (0 : E) (c * r)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨‖f ((c : ℂ) • z)‖, ⟨(c : ℂ) • z, ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        exact mul_le_mul_of_nonneg_left hz hc.le
      · dsimp only
        rw [smul_eq_mul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(c⁻¹ : ℂ) • w, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff] at hw ⊢
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
        calc c⁻¹ * ‖w‖ ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hc.le)
          _ = r := inv_mul_cancel_left₀ hc.ne' r
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_smul,
          norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, smul_eq_mul]
  rw [maxModulus_def, maxModulus_def, himg, Real.sSup_smul_of_nonneg (inv_nonneg.2 hc.le),
    smul_eq_mul]

end MaxModulus

section OrderZero

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A map `f : E → F` has **order zero** if for every `ε > 0`, `f z = O(exp (‖z‖ ^ ε))` along
`Bornology.cobounded E`. -/
def IsOrderZero (f : E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → f =O[cobounded E] (fun z : E ↦ Real.exp (‖z‖ ^ ε))

/-- Unfolding identity for `Papers.arxiv_2503_20034.IsOrderZero`. -/
theorem isOrderZero_def (f : E → F) :
    IsOrderZero f = ∀ ε : ℝ, 0 < ε → f =O[cobounded E] (fun z : E ↦ Real.exp (‖z‖ ^ ε)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2503_20034.IsOrderZero`. -/
@[simp, grind =]
theorem isOrderZero_iff {f : E → F} :
    IsOrderZero f ↔ ∀ ε : ℝ, 0 < ε → f =O[cobounded E] (fun z : E ↦ Real.exp (‖z‖ ^ ε)) :=
  Iff.rfl

/-- On `ℂ → ℂ`, `Papers.arxiv_2503_20034.IsOrderZero` coincides with `TauCeti.OrderLE f 0`. -/
theorem isOrderZero_iff_orderLE_zero (f : ℂ → ℂ) :
    IsOrderZero f ↔ TauCeti.OrderLE f 0 := by
  rw [isOrderZero_iff, TauCeti.orderLE_def]

/-- A map dominated along `cobounded E` by an order-zero map also has order zero. -/
theorem IsOrderZero.of_isBigO {G : Type*} [NormedAddCommGroup G] {f : E → F} {g : E → G}
    (hg : IsOrderZero g) (hfg : f =O[cobounded E] g) : IsOrderZero f :=
  fun ε hε ↦ hfg.trans (hg ε hε)

/-- Any map satisfying a `C₁ * exp (C₂ * (log (‖z‖ + 1)) ^ 2)` bound has order zero. -/
theorem isOrderZero_of_norm_le_exp_sq_log {f : E → F} {C₁ C₂ : ℝ}
    (h : ∀ z : E, ‖f z‖ ≤ C₁ * Real.exp (C₂ * (Real.log (‖z‖ + 1)) ^ 2)) :
    IsOrderZero f := by
  intro ε hε
  have hlog : (fun x : ℝ ↦ Real.log (x + 1)) =o[atTop] (fun x : ℝ ↦ x ^ (ε / 2)) := by
    have h1 : (fun x : ℝ ↦ Real.log (x + 1)) =o[atTop] (fun x : ℝ ↦ (x + 1) ^ (ε / 2)) :=
      (isLittleO_log_rpow_atTop (half_pos hε)).comp_tendsto
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have h2 : (fun x : ℝ ↦ (x + 1) ^ (ε / 2)) =O[atTop] (fun x : ℝ ↦ x ^ (ε / 2)) := by
      refine IsBigO.of_bound ((2 : ℝ) ^ (ε / 2)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), ← Real.mul_rpow zero_le_two hx0]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (half_pos hε).le
    exact h1.trans_isBigO h2
  have hsq : (fun x : ℝ ↦ C₂ * (Real.log (x + 1)) ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ ε) := by
    have hmul := (hlog.mul hlog).const_mul_left C₂
    refine hmul.congr' (Eventually.of_forall fun x ↦ by ring) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  have hle : ∀ᶠ x : ℝ in atTop, C₂ * (Real.log (x + 1)) ^ 2 ≤ x ^ ε := by
    filter_upwards [hsq.def zero_lt_one, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact (le_abs_self _).trans hx
  refine IsBigO.of_bound (max C₁ 0) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually hle] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖f z‖ ≤ C₁ * Real.exp (C₂ * (Real.log (‖z‖ + 1)) ^ 2) := h z
    _ ≤ max C₁ 0 * Real.exp (C₂ * (Real.log (‖z‖ + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C₁ 0 * Real.exp (‖z‖ ^ ε) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hz) (le_max_right _ _)

/-- The sum of two order-zero maps has order zero. -/
theorem IsOrderZero.add {f g : E → F} (hf : IsOrderZero f) (hg : IsOrderZero g) :
    IsOrderZero (fun z ↦ f z + g z) :=
  fun ε hε ↦ (hf ε hε).add (hg ε hε)

/-- A constant scalar multiple of an order-zero map has order zero. -/
theorem IsOrderZero.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] {f : E → F}
    (hf : IsOrderZero f) (c : 𝕜) : IsOrderZero (fun z ↦ c • f z) :=
  fun ε hε ↦ (hf ε hε).const_smul_left c

/-- Constant maps have order zero. -/
theorem isOrderZero_const (c : F) : IsOrderZero (fun _ : E ↦ c) := fun ε _ ↦
  (isBigO_const_one ℝ c _).trans <| isBigO_of_le _ fun z ↦ by
    simpa using Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) ε)

/-- The identity map has order zero. -/
theorem isOrderZero_id : IsOrderZero (id : E → E) := fun ε hε ↦
  (isBigO_of_le _ fun z ↦ by simp).trans (TauCeti.isBigO_norm_pow_exp_norm_rpow 1 hε)

/-- Precomposition with scalar multiplication preserves order zero. -/
theorem IsOrderZero.comp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {f : E → F}
    (hf : IsOrderZero f) (c : 𝕜) : IsOrderZero (fun z ↦ f (c • z)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isOrderZero_const (E := E) (f 0)
  have ht : Tendsto (fun z : E ↦ c • z) (cobounded E) (cobounded E) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h := tendsto_norm_cobounded_atTop (E := E) |>.const_mul_atTop (norm_pos_iff.2 hc)
    simpa [norm_smul] using h
  intro ε hε
  refine ((hf (ε / 2) (half_pos hε)).comp_tendsto ht).trans ?_
  refine (TauCeti.isBigO_exp_mul_norm_rpow (E := E) (‖c‖ ^ (ε / 2)) (half_lt_self hε)).congr_left
    fun z ↦ ?_
  simp only [Function.comp_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg z)]

end OrderZero

/-! ### Standard plane rotation `Θ_p` -/

section PlaneRot

/-- Standard counterclockwise rotation of `ℂ` by angle `2π / p`:
`planeRot p z = exp (2 * π * I / p) * z`. -/
noncomputable def planeRot (p : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) * z

/-- Unfolding identity for `Papers.arxiv_2503_20034.planeRot`. -/
theorem planeRot_def (p : ℕ) (z : ℂ) :
    planeRot p z = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) * z :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2503_20034.planeRot`. -/
@[simp, grind =]
theorem planeRot_apply (p : ℕ) (z : ℂ) :
    planeRot p z = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) * z :=
  rfl

/-- `planeRot p` is entire (`ℂ`-differentiable on all of `ℂ`). -/
theorem differentiable_planeRot (p : ℕ) : Differentiable ℂ (planeRot p) :=
  differentiable_id.const_mul _

/-- `planeRot p` preserves the modulus of every complex number. -/
theorem norm_planeRot (p : ℕ) (z : ℂ) : ‖planeRot p z‖ = ‖z‖ := by
  rw [planeRot_def, norm_mul]
  have harg : (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [div_mul_eq_mul_div]
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The `k`-th iterate of `planeRot p` rotates by `2πk / p`. -/
theorem planeRot_iterate (p k : ℕ) (z : ℂ) :
    (planeRot p)^[k] z = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, planeRot_def, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    rw [← add_div]
    congr 1
    ring

/-- The `p`-th iterate of `planeRot p` is the identity on `ℂ`. -/
theorem planeRot_iterate_self (p : ℕ) (z : ℂ) : (planeRot p)^[p] z = z := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [planeRot_iterate, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hp),
    Complex.exp_two_pi_mul_I, one_mul]

/-- Characterization of `p`-primitive periodic points of `planeRot p`: a complex number `z` is a
`p`-primitive periodic point of `planeRot p` if and only if `p = 1` or (`0 < p` and `z ≠ 0`). -/
theorem isPrimitivePeriodicPt_planeRot_iff {p : ℕ} {z : ℂ} :
    IsPrimitivePeriodicPt (planeRot p) p z ↔ p = 1 ∨ (0 < p ∧ z ≠ 0) := by
  rw [isPrimitivePeriodicPt_iff_iterate]
  constructor
  · rintro ⟨hp, _, hmin⟩
    rcases eq_or_ne p 1 with rfl | hp1
    · exact Or.inl rfl
    · refine Or.inr ⟨hp, fun hz0 ↦ ?_⟩
      subst hz0
      have h1lt : 1 < p := by omega
      exact hmin 1 le_rfl h1lt (by simp [planeRot_apply])
  · rintro (rfl | ⟨hp, hz⟩)
    · refine ⟨Nat.one_pos, planeRot_iterate_self 1 z, fun j hj1 hjlt ↦ by omega⟩
    · refine ⟨hp, planeRot_iterate_self p z, fun j hj1 hjp heq ↦ ?_⟩
      rw [planeRot_iterate] at heq
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (p : ℂ)) = 1 :=
        mul_right_cancel₀ hz (by simpa using heq)
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨n, hn⟩ := hexp
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (j : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * Real.pi * Complex.I * ((j : ℂ) / (p : ℂ))
            = 2 * Real.pi * Complex.I * (j : ℂ) / (p : ℂ) := by rw [mul_div_assoc]
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := mul_comm _ _
      have hjp_c : (j : ℂ) = (n : ℂ) * (p : ℂ) :=
        (div_eq_iff (Nat.cast_ne_zero.2 hp.ne')).1 hdiv
      have hjp_z : (j : ℤ) = n * (p : ℤ) := by
        exact_mod_cast hjp_c
      have hlt_z : (0 : ℤ) < (j : ℤ) := by omega
      have hgt_z : (j : ℤ) < (p : ℤ) := by omega
      have hn_pos : 0 < n := by nlinarith
      nlinarith

/-- For `0 < p` and `z ≠ 0`, `z` is a `p`-primitive periodic point of `planeRot p`. -/
theorem isPrimitivePeriodicPt_planeRot_of_ne_zero {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ≠ 0) :
    IsPrimitivePeriodicPt (planeRot p) p z :=
  isPrimitivePeriodicPt_planeRot_iff.2 (Or.inr ⟨hp, hz⟩)

/-- For `2 ≤ p`, the origin `0` is not a `p`-primitive periodic point of `planeRot p`. -/
theorem not_isPrimitivePeriodicPt_planeRot_zero {p : ℕ} (hp : 2 ≤ p) :
    ¬ IsPrimitivePeriodicPt (planeRot p) p 0 := by
  simp only [isPrimitivePeriodicPt_planeRot_iff, ne_eq, not_true_eq_false, and_false, or_false]
  omega

end PlaneRot

/-! ### Single-period construction and zero-coordinate counterexample -/

section SinglePeriodExample

private noncomputable def planeRotProdCLM (p : ℕ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![planeRot p (x 0), x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [planeRot_apply, mul_add]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i
        · simp [planeRot_apply]
          ring
        · simp }

private lemma planeRotProdCLM_apply (p : ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    planeRotProdCLM p x = WithLp.toLp 2 ![planeRot p (x 0), x 1] :=
  rfl

private lemma norm_planeRotProdCLM (p : ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖planeRotProdCLM p x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, planeRotProdCLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, norm_planeRot]

/-- **Repaired single-period construction.** Let `1 ≤ p`, let `F : ℂ² → ℂ²` be entire of order
zero, and let `m : ℕ → ℕ`. Suppose that for every `n`, `Metric.ball 0 (2 ^ n)` contains a finite
set of cardinality `m n` whose points `x` satisfy `p = 1 ∨ x 0 ≠ 0` and whose `planeRot p`-orbit
in the first coordinate lies in the zero set of `F`. Then `F_p x = F x + (planeRot p (x 0), x 1)`
is entire, has order zero, and satisfies `(m n : ℕ∞) ≤ primitivePeriodicCount F_p p (2 ^ n)` for
every `n`. -/
theorem single_period_example {p : ℕ} (hp : 1 ≤ p)
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hF_diff : Differentiable ℂ F) (hF_ord : IsOrderZero F) (m : ℕ → ℕ)
    (hzeros : ∀ n : ℕ, ∃ S : Finset (EuclideanSpace ℂ (Fin 2)),
      S.card = m n ∧
      (∀ x ∈ S, x ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) ((2 : ℝ) ^ n)) ∧
      (∀ x ∈ S, p = 1 ∨ x 0 ≠ 0) ∧
      (∀ x ∈ S, ∀ l < p, F (WithLp.toLp 2 ![(planeRot p)^[l] (x 0), x 1]) = 0)) :
    let F_p : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ F x + WithLp.toLp 2 ![planeRot p (x 0), x 1]
    Differentiable ℂ F_p ∧ IsOrderZero F_p ∧
      ∀ n : ℕ, (m n : ℕ∞) ≤ primitivePeriodicCount F_p p ((2 : ℝ) ^ n) := by
  intro F_p
  have hFp_eq : F_p = fun x ↦ F x + planeRotProdCLM p x := rfl
  have hR_ord : IsOrderZero (fun x ↦ planeRotProdCLM p x) :=
    isOrderZero_id.of_isBigO (isBigO_of_le _ fun x ↦ by rw [norm_planeRotProdCLM]; rfl)
  refine ⟨hFp_eq ▸ hF_diff.add (planeRotProdCLM p).differentiable, hF_ord.add hR_ord, fun n ↦ ?_⟩
  obtain ⟨S, hScard, hSball, hSx0, hSF⟩ := hzeros n
  rw [← hScard]
  refine card_le_primitivePeriodicCount hSball fun x hxS ↦ ?_
  have hiter : ∀ l : ℕ, l ≤ p →
      F_p^[l] x = WithLp.toLp 2 ![(planeRot p)^[l] (x 0), x 1] := fun l hl ↦ by
    induction l with
    | zero =>
      ext i
      fin_cases i <;> simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hl)]
      have hFz : F (WithLp.toLp 2 ![(planeRot p)^[l] (x 0), x 1]) = 0 :=
        hSF x hxS l (Nat.lt_of_succ_le hl)
      dsimp only [F_p]
      rw [hFz, zero_add]
      ext i
      fin_cases i <;> simp [Function.iterate_succ_apply']
  rw [isPrimitivePeriodicPt_iff_iterate]
  refine ⟨hp, ?_, fun j hj1 hjp heq ↦ ?_⟩
  · rw [hiter p le_rfl, planeRot_iterate_self]
    ext i
    fin_cases i <;> simp
  · rw [hiter j hjp.le] at heq
    have h0 : (planeRot p)^[j] (x 0) = x 0 := by
      have hcongr := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
      simpa using hcongr
    have hprot : IsPrimitivePeriodicPt (planeRot p) p (x 0) :=
      isPrimitivePeriodicPt_planeRot_iff.2 (by
        rcases hSx0 x hxS with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, hne⟩)
    exact hprot.iterate_ne hj1 hjp h0

/-- **Counterexample showing the necessity of `x 0 ≠ 0` in the single-period construction.**
For `p = 2`, constant rate `m _ = 1`, and `F = id`, the origin `(0, 0)` lies in every ball
`Metric.ball 0 (2 ^ n)` and is an isolated `planeRot 2`-symmetric zero of `F`, yet
`F₂ x = F x + (planeRot 2 (x 0), x 1)` has zero `2`-primitive periodic points in every ball
`Metric.ball 0 (2 ^ n)`. -/
theorem single_period_example_counterexample_zero :
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := id
    let F₂ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ F x + WithLp.toLp 2 ![planeRot 2 (x 0), x 1]
    Differentiable ℂ F ∧ IsOrderZero F ∧
      (F 0 = 0 ∧ ∀ x, F x = 0 → x = 0) ∧
      (∀ n : ℕ, (0 : EuclideanSpace ℂ (Fin 2)) ∈ Metric.ball 0 ((2 : ℝ) ^ n)) ∧
      (∀ l < 2, F (WithLp.toLp 2 ![(planeRot 2)^[l] ((0 : EuclideanSpace ℂ (Fin 2)) 0),
        (0 : EuclideanSpace ℂ (Fin 2)) 1]) = 0) ∧
      (∀ n : ℕ, primitivePeriodicCount F₂ 2 ((2 : ℝ) ^ n) = 0) := by
  intro F F₂
  have hrot2 : ∀ z : ℂ, planeRot 2 z = -z := fun z ↦ by
    rw [planeRot_def]
    have harg : (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [harg, Complex.exp_pi_mul_I, neg_one_mul]
  have hF2_coords : ∀ x : EuclideanSpace ℂ (Fin 2), (F₂ x) 0 = 0 ∧ (F₂ x) 1 = 2 * x 1 := fun x ↦ by
    constructor
    · simp only [F₂, F, id_eq, PiLp.add_apply, Matrix.cons_val_zero, hrot2, add_neg_cancel]
    · simp only [F₂, F, id_eq, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  refine ⟨differentiable_id, isOrderZero_id, ⟨rfl, fun _ hx ↦ hx⟩, fun n ↦ ?_, fun l _ ↦ ?_,
    fun n ↦ ?_⟩
  · rw [mem_ball_zero_iff, norm_zero]
    positivity
  · ext i
    fin_cases i
    · simp [F, planeRot_iterate]
    · simp [F]
  · rw [primitivePeriodicCount_def]
    suffices h : Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) ((2 : ℝ) ^ n) ∩
        {z | IsPrimitivePeriodicPt F₂ 2 z} = ∅ by
      rw [h, Set.encard_empty]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hper
    have hfix : F₂^[2] x = x := hper.iterate_eq
    have hx0 : x 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hfix
      simpa [Function.iterate_succ_apply', (hF2_coords (F₂ x)).1] using h0.symm
    have hx1 : x 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hfix
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, (hF2_coords (F₂ x)).2,
        (hF2_coords x).2] at h1
      have h3 : (3 : ℂ) * x 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
    have hx_zero : x = 0 := by
      ext i
      fin_cases i <;> simp [hx0, hx1]
    have hfix1 : F₂^[1] x = x := by
      rw [Function.iterate_one, hx_zero]
      ext i
      fin_cases i <;> simp [(hF2_coords 0).1, (hF2_coords 0).2]
    exact hper.iterate_ne le_rfl (by omega) hfix1

end SinglePeriodExample

/-! ### Counterexample to the normal-derivative sign in the subharmonic gluing claim -/

section GluingCounterexample

/-- **Counterexample to the sign convention in the subharmonic gluing claim.**
For `f z = min 0 (-Real.log ‖z‖)` on `Ω = Set.univ` with `Ω₁ = Metric.ball 0 1`:
1. `f` is continuous on `ℂ`;
2. `f` is harmonic on `Ω₁` and on `Ω \ Metric.closedBall 0 1`;
3. Along `∂Ω₁ = Metric.sphere 0 1`, the outer normal derivative to `Ω₁` (in direction `n₁ = ξ`)
   equals `0`, while the outer normal derivative to `Ω \ Ω₁` (in direction `n₂ = -ξ`) equals `1`,
   so `∂f / ∂n₁ = 0 ≤ 1 = ∂f / ∂n₂`;
4. Yet `z ↦ (f z : EReal)` is not plurisubharmonic on `Set.univ`. -/
theorem gluing_claim_wrong_normal_sign_counterexample :
    let f : ℂ → ℝ := fun z ↦ min 0 (-Real.log ‖z‖)
    Continuous f ∧
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicOnNhd f (Set.univ \ Metric.closedBall (0 : ℂ) 1) ∧
      (∀ ξ ∈ Metric.sphere (0 : ℂ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ f (ξ + (t : ℂ) * ξ)) 0 (Set.Iic 0) 0 ∧
        HasDerivWithinAt (fun t : ℝ ↦ f (ξ + (t : ℂ) * (-ξ))) 1 (Set.Iic 0) 0) ∧
      ¬ Complex.IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Set.univ := by
  intro f
  have hf_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [f]
    · have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) hz.le
      exact min_eq_left (neg_nonneg.2 hlog)
  have hf_ext : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = -Real.log ‖z‖ := fun z hz ↦
    min_eq_right (neg_nonpos.2 (Real.log_nonneg hz))
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · have hev : f =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with w hw
        exact hf_ball w hw
      exact continuousAt_const.congr hev.symm
    · exact continuousAt_const.min (Real.continuousAt_log (norm_ne_zero_iff.2 hz0) |>.comp
        continuous_norm.continuousAt |>.neg)
  have hharm₁ : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hf_ball w hw
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).2
      (InnerProductSpace.harmonicAt_const (c := (0 : ℝ)))
  have hharm₂ : InnerProductSpace.HarmonicOnNhd f (Set.univ \ Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hgt : 1 < ‖z‖ := by
      simpa [mem_closedBall_zero_iff] using hz.2
    have hopen : IsOpen ((Metric.closedBall (0 : ℂ) 1)ᶜ) := isClosed_closedBall.isOpen_compl
    have hev : f =ᶠ[𝓝 z] (fun w ↦ -Real.log ‖w‖) := by
      filter_upwards [hopen.mem_nhds hz.2] with w hw
      have hwgt : 1 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      exact hf_ext w hwgt.le
    have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hgt)
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).2
      (analyticAt_id.harmonicAt_log_norm hz0).neg
  have hnormal : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ f (ξ + (t : ℂ) * ξ)) 0 (Set.Iic 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ ↦ f (ξ + (t : ℂ) * (-ξ))) 1 (Set.Iic 0) 0 := by
    intro ξ hξ
    have hξnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ
    constructor
    · have hval : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, f (ξ + (t : ℂ) * ξ) = 0 := fun t ⟨ht1, ht2⟩ ↦ by
        refine hf_ball _ ?_
        rw [mem_ball_zero_iff]
        have hfac : ξ + (t : ℂ) * ξ = ((1 + t : ℝ) : ℂ) * ξ := by push_cast; ring
        rw [hfac, norm_mul, hξnorm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have h0 : f (ξ + ((0 : ℝ) : ℂ) * ξ) = 0 := by
        simp [hf_ext ξ hξnorm.ge, hξnorm]
      have hev : (fun t : ℝ ↦ f (ξ + (t : ℂ) * ξ)) =ᶠ[𝓝[≤] (0 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
        have hIoc : Set.Ioc (-1 : ℝ) 0 ∈ 𝓝[≤] (0 : ℝ) :=
          Ioc_mem_nhdsLE (by norm_num)
        filter_upwards [hIoc] with t ht
        rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · exact h0
        · exact hval t ⟨ht.1, htlt⟩
      exact (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr_of_eventuallyEq hev h0
    · have hval : ∀ t ∈ Set.Iic (0 : ℝ), f (ξ + (t : ℂ) * (-ξ)) = -Real.log (1 - t) :=
        fun t ht ↦ by
          have h1t : 1 ≤ 1 - t := by linarith [Set.mem_Iic.1 ht]
          have hfac : ξ + (t : ℂ) * (-ξ) = ((1 - t : ℝ) : ℂ) * ξ := by push_cast; ring
          have hnorm : ‖ξ + (t : ℂ) * (-ξ)‖ = 1 - t := by
            rw [hfac, norm_mul, hξnorm, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]
          rw [hf_ext _ (hnorm ▸ h1t), hnorm]
      have hderiv : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) 1 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - 0)) 0 :=
          h1.log (by norm_num)
        simpa using h2.fun_neg
      exact hderiv.hasDerivWithinAt.congr hval (hval 0 (Set.mem_Iic.2 le_rfl))
  refine ⟨hcont, hharm₁, hharm₂, hnormal, fun hpsh ↦ ?_⟩
  have havg := hpsh.le_circleAverage_of_pos hcont.continuousOn (Set.mem_univ (0 : ℂ)) (v := (1 : ℂ))
    (r := 2) zero_lt_two (Set.subset_univ _)
  have hf0 : f 0 = 0 := by simp [f]
  have hcongr : Real.circleAverage (fun ζ : ℂ ↦ f (0 + ζ • (1 : ℂ))) 0 2 = -Real.log 2 := by
    have hsp : Set.EqOn (fun ζ : ℂ ↦ f (0 + ζ • (1 : ℂ))) (fun _ ↦ -Real.log 2)
        (Metric.sphere (0 : ℂ) |(2 : ℝ)|) := fun ζ hζ ↦ by
      have hζnorm : ‖ζ‖ = 2 := by simpa [abs_of_pos (zero_lt_two (α := ℝ))] using hζ
      simpa [hζnorm] using hf_ext ζ (by linarith)
    rw [Real.circleAverage_congr_sphere hsp, Real.circleAverage_const]
  rw [hf0, hcongr] at havg
  linarith [Real.log_pos one_lt_two]

end GluingCounterexample

/-! ### Non-vacuity and non-tautology witnesses on nontrivial carriers -/

section Witnesses

/-- On every nontrivial complex normed space, `IsPrimitivePeriodicPt` is both inhabited and
refuted (via `z ↦ -z` of period `2` at a nonzero vector vs. at `0`). -/
theorem exists_isPrimitivePeriodicPt_and_not_isPrimitivePeriodicPt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] :
    (∃ (f : E → E) (p : ℕ) (z : E), IsPrimitivePeriodicPt f p z) ∧
      (∃ (f : E → E) (p : ℕ) (z : E), ¬ IsPrimitivePeriodicPt f p z) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  refine ⟨⟨fun w ↦ -w, 2, z, ?_⟩, ⟨fun w ↦ -w, 2, 0, ?_⟩⟩
  · rw [isPrimitivePeriodicPt_iff_iterate]
    refine ⟨by omega, by simp [Function.iterate_succ_apply'], fun j hj1 hj2 heq ↦ ?_⟩
    have hj : j = 1 := by omega
    subst hj
    have h2 : (2 : ℂ) • z = 0 := by
      have hneg : -z = z := by simpa using heq
      calc (2 : ℂ) • z = z + z := two_smul ℂ z
        _ = z + (-z) := by nth_rw 2 [← hneg]
        _ = 0 := add_neg_cancel z
    exact hz ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  · rw [isPrimitivePeriodicPt_iff_iterate]
    rintro ⟨_, _, hmin⟩
    exact hmin 1 le_rfl (by omega) (by simp)

/-- On every nontrivial complex normed space, `IsIsolatedPrimitivePeriodicPt` is both inhabited
(the constant zero map at `0`, period `1`) and refuted among primitive periodic points (the
identity map at `0`, period `1`). -/
theorem exists_isIsolatedPrimitivePeriodicPt_and_not_isIsolatedPrimitivePeriodicPt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] :
    (∃ (f : E → E) (p : ℕ) (z : E), IsIsolatedPrimitivePeriodicPt f p z) ∧
      (∃ (f : E → E) (p : ℕ) (z : E),
        IsPrimitivePeriodicPt f p z ∧ ¬ IsIsolatedPrimitivePeriodicPt f p z) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨fun _ ↦ 0, 1, 0, ?_⟩, ⟨id, 1, 0, ?_, ?_⟩⟩
  · refine ⟨?_, ⟨by simp, Set.univ, Filter.univ_mem, fun w _ hw ↦ by simpa using hw.symm⟩⟩
    rw [isPrimitivePeriodicPt_iff_iterate]
    exact ⟨Nat.one_pos, by simp, fun j hj1 hj2 ↦ by omega⟩
  · rw [isPrimitivePeriodicPt_iff_iterate]
    exact ⟨Nat.one_pos, by simp, fun j hj1 hj2 ↦ by omega⟩
  · rintro ⟨_, _, U, hU, hiso⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let w : E := ((r / (2 * ‖v‖) : ℝ) : ℂ) • v
    have hw_mem : w ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      calc r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
        _ < r := half_lt_self hr
    have hw_eq : w = 0 := hiso w hw_mem rfl
    have hcoeff : ((r / (2 * ‖v‖) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hr (mul_pos zero_lt_two (norm_pos_iff.2 hv))).ne'
    exact hv ((smul_eq_zero.1 hw_eq).resolve_left hcoeff)

/-- Explicit higher-period complex witness: `0` is an isolated `2`-primitive periodic point of
`z ↦ z ^ 2 - 1` on `ℂ`. -/
theorem isIsolatedPrimitivePeriodicPt_sq_sub_one_zero :
    IsIsolatedPrimitivePeriodicPt (fun z : ℂ ↦ z ^ 2 - 1) 2 0 := by
  refine ⟨?_, ?_⟩
  · rw [isPrimitivePeriodicPt_iff_iterate]
    refine ⟨by omega, by norm_num [Function.iterate_succ_apply'], fun j hj1 hj2 heq ↦ ?_⟩
    have hj : j = 1 := by omega
    subst hj
    norm_num [Function.iterate_one] at heq
  · refine ⟨by norm_num [Function.iterate_succ_apply'], Metric.ball (0 : ℂ) (1 / 4),
      Metric.ball_mem_nhds 0 (by norm_num), fun w hw hfix ↦ ?_⟩
    have hwlt : ‖w‖ < 1 / 4 := by simpa [mem_ball_zero_iff] using hw
    have hpoly : w * (w ^ 3 - 2 * w - 1) = 0 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hfix
      linear_combination hfix
    refine (mul_eq_zero.1 hpoly).resolve_right fun hfac ↦ ?_
    have h1 : (1 : ℂ) = w ^ 3 - 2 * w := by linear_combination -hfac
    have hnorm : (1 : ℝ) ≤ ‖w‖ ^ 3 + 2 * ‖w‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖w ^ 3 - 2 * w‖ := by rw [h1]
        _ ≤ ‖w ^ 3‖ + ‖2 * w‖ := norm_sub_le _ _
        _ = ‖w‖ ^ 3 + 2 * ‖w‖ := by simp [norm_pow]
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith [sq_nonneg ‖w‖]

/-- Explicit higher-period non-isolated witness: `1` is a `2`-primitive periodic point of
`planeRot 2` on `ℂ` that is not isolated. -/
theorem not_isIsolatedPrimitivePeriodicPt_planeRot_two_one :
    IsPrimitivePeriodicPt (planeRot 2) 2 1 ∧ ¬ IsIsolatedPrimitivePeriodicPt (planeRot 2) 2 1 := by
  refine ⟨isPrimitivePeriodicPt_planeRot_of_ne_zero (by omega) one_ne_zero, ?_⟩
  rintro ⟨_, _, U, hU, hiso⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let w : ℂ := 1 + ((r / 2 : ℝ) : ℂ)
  have hwU : w ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have hweq : w = 1 := hiso w hwU (planeRot_iterate_self 2 w)
  have hr0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination hweq
  have : r / 2 = 0 := by exact_mod_cast hr0
  linarith

/-- The complex exponential `Complex.exp` does not have order zero. -/
theorem not_isOrderZero_cexp : ¬ IsOrderZero Complex.exp := by
  rw [isOrderZero_iff_orderLE_zero, TauCeti.orderLE_cexp_iff]
  norm_num

/-- On any pair of nontrivial real normed spaces `E` and `F`, `IsOrderZero` is both inhabited
(by a constant map) and refuted (by `z ↦ Real.exp ‖z‖ • v` for any `v ≠ 0`). -/
theorem exists_isOrderZero_and_not_isOrderZero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    (∃ f : E → F, IsOrderZero f) ∧ (∃ f : E → F, ¬ IsOrderZero f) := by
  refine ⟨⟨fun _ ↦ 0, isOrderZero_const 0⟩, ?_⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨fun z : E ↦ Real.exp ‖z‖ • v, fun hord ↦ ?_⟩
  have hbig := hord (1 / 2) (by norm_num)
  have hnorm_ray : ∀ t : ℝ, 0 ≤ t → ‖(t / ‖e‖) • e‖ = t := fun t ht0 ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht0 (norm_nonneg e)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 he)]
  have ht : Tendsto (fun t : ℝ ↦ (t / ‖e‖) • e) atTop (cobounded E) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    simp only [id_eq, hnorm_ray t ht0]
  have hcomp : (fun t : ℝ ↦ Real.exp t) =O[atTop] (fun t : ℝ ↦ Real.exp (t ^ (1 / 2 : ℝ))) := by
    have h1 := ((hbig.comp_tendsto ht).norm_left).const_mul_left (‖v‖⁻¹)
    refine h1.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      rw [Function.comp_apply, hnorm_ray t ht0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), mul_one]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      rw [Function.comp_apply, hnorm_ray t ht0]
  rw [Real.isBigO_exp_comp_exp_comp] at hcomp
  have ht_sub : Tendsto (fun t : ℝ ↦ t - t ^ (1 / 2 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max (2 * M) 4, fun t ht ↦ ?_⟩
    have ht4 : (4 : ℝ) ≤ t := (le_max_right _ _).trans ht
    have htM : 2 * M ≤ t := (le_max_left _ _).trans ht
    have hsq : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hsqrt_le : t ^ (1 / 2 : ℝ) ≤ t / 2 := by
      nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (1 / 2 : ℝ)]
    linarith
  exact not_isBoundedUnder_of_tendsto_atTop ht_sub hcomp

end Witnesses

end Papers.arxiv_2503_20034
