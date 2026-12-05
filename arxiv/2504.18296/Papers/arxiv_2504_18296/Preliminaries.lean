/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Preliminaries (Section 2 of arXiv:2504.18296)

Formalization of Section 2 (`sections/2_Preliminaries.tex`) of Max Nilsson and Pontus Giselsson,
*The Symmetry Coefficient of Positively Homogeneous Functions* (`arXiv:2504.18296`), together with
Legendre and Fenchel-conjugate building blocks for power potentials:

1. Unconditional Legendre conjugation invariance of `bregmanSymmetryCoeff` (no supercoercivity).
2. Proposition 2.1 (`basic proposition`): invariance under Fenchel conjugation, affine
   perturbations, domain translations, positive scaling, and invertible linear maps (`Equiv` and
   nonsingular matrices).
3. Proposition 2.2 (`General Symmetry Lower Bound`): Legendre property and lower bound for finite
   sums of Legendre functions with intersecting domain interiors.
4. Proposition 2.3 (`Symmetry when Separable`): exact symmetry coefficient for separable sums of
   one-dimensional Legendre functions.
5. Bauschke–Bolte–Teboulle (2017) Proposition 2: `bregmanSymmetryCoeff h = 0` whenever `dom h` is
   not open.
6. Legendre, derivative/gradient, and conjugate identities for `absPow`, `lpNormPow`, and
   `l2NormPow`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open Optimization (bregmanSymmetryCoeff bregmanSymmetryCoeff_def erealBregmanDiv
  erealBregmanDiv_def)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre
  IsRockafellarEssentiallySmooth)
open scoped InnerProductSpace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma bregmanSymmetryCoeff_eq_of_bij_erealBregmanDiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ω₁ : E → EReal} {ω₂ : F → EReal}
    (e : E → F) (eInv : F → E)
    (he : ∀ x ∈ interior {z | ω₁ z ≠ ⊤}, e x ∈ interior {z | ω₂ z ≠ ⊤})
    (heInv : ∀ u ∈ interior {z | ω₂ z ≠ ⊤}, eInv u ∈ interior {z | ω₁ z ≠ ⊤})
    (hleft : ∀ x ∈ interior {z | ω₁ z ≠ ⊤}, eInv (e x) = x)
    (hright : ∀ u ∈ interior {z | ω₂ z ≠ ⊤}, e (eInv u) = u) {c : ℝ} (hc : 0 < c)
    (hdiv : ∀ x ∈ interior {z | ω₁ z ≠ ⊤}, ∀ y ∈ interior {z | ω₁ z ≠ ⊤},
      erealBregmanDiv ω₁ x y = c * erealBregmanDiv ω₂ (e x) (e y)) :
    bregmanSymmetryCoeff ω₁ = bregmanSymmetryCoeff ω₂ := by
  rw [bregmanSymmetryCoeff_def, bregmanSymmetryCoeff_def]; congr 1; ext r
  simp only [mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨e x, he x hx, e y, he y hy, fun h ↦ hxy
      (by simpa [hleft x hx, hleft y hy] using congrArg eInv h), ?_⟩
    rw [hdiv x hx y hy, hdiv y hy x hx, mul_div_mul_left _ _ hc.ne']
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨eInv u, heInv u hu, eInv v, heInv v hv, fun h ↦ huv
      (by simpa [hright u hu, hright v hv] using congrArg e h), ?_⟩
    rw [hdiv _ (heInv u hu) _ (heInv v hv), hdiv _ (heInv v hv) _ (heInv u hu),
      hright u hu, hright v hv, mul_div_mul_left _ _ hc.ne']

private lemma coe_mul_sub_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) (a : EReal) :
    ((c * r : ℝ) : EReal) - (c : EReal) * a = (c : EReal) * ((r : EReal) - a) := by
  induction a with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_sub_bot, EReal.coe_sub_bot,
      EReal.coe_mul_top_of_pos hc]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.sub_top, EReal.sub_top,
      EReal.coe_mul_bot_of_pos hc]
  | coe _ => simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨆ i, g i) = ⨆ i, ((c : EReal) * g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    mul_le_mul_of_nonneg_left (le_iSup g i) (EReal.coe_nonneg.2 hc.le))
  have h2 := mul_le_mul_of_nonneg_left (iSup_le fun i ↦ show g i ≤ ((c⁻¹ : ℝ) : EReal) *
      (⨆ j, ((c : EReal) * g j)) by
    rw [← EReal.coe_mul_le_coe_mul_iff hc, ← mul_assoc, ← EReal.coe_mul,
      mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
    exact le_iSup (fun j ↦ (c : EReal) * g j) i) (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h2

private lemma ereal_coe_add_iSup {α : Type*} (r : ℝ) (ψ : α → EReal) :
    (r : EReal) + ⨆ b, ψ b = ⨆ b, ((r : EReal) + ψ b) := by
  simp_rw [show ∀ u : EReal, (r : EReal) + u = u - ((-r : ℝ) : EReal) from fun u ↦ by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]]
  exact (EReal.iSup_sub_coe _ _).symm

private lemma ereal_iSup_add_iSup {α β : Type*} [Nonempty α] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) :
    (⨆ a, (f a : EReal)) + (⨆ b, (g b : EReal)) =
      ⨆ p : α × β, ((f p.1 + g p.2 : ℝ) : EReal) := by
  set A := ⨆ a, (f a : EReal); set B := ⨆ b, (g b : EReal)
  have hA_bot : A ≠ ⊥ := ne_bot_of_gt <| (EReal.bot_lt_coe _).trans_le
    (le_iSup (fun a ↦ (f a : EReal)) (Classical.arbitrary α))
  have hB_bot : B ≠ ⊥ := ne_bot_of_gt <| (EReal.bot_lt_coe _).trans_le
    (le_iSup (fun b ↦ (g b : EReal)) (Classical.arbitrary β))
  have hstep : A + B = ⨆ a, ((f a : EReal) + B) := by
    rcases eq_or_ne B ⊤ with hBt | hBt
    · rw [hBt, EReal.add_top_of_ne_bot hA_bot]; exact (ciSup_const (a := (⊤ : EReal))).symm.trans
        (iSup_congr fun a ↦ (EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)).symm)
    · rw [← EReal.coe_toReal hBt hB_bot, add_comm, ereal_coe_add_iSup]
      exact iSup_congr fun _ ↦ add_comm _ _
  rw [hstep, show (⨆ a, ((f a : EReal) + B)) = ⨆ a, ⨆ b, ((f a + g b : ℝ) : EReal) from
    iSup_congr fun a ↦ (ereal_coe_add_iSup (f a) _).trans
      (iSup_congr fun b ↦ (EReal.coe_add _ _).symm)]
  exact le_antisymm (iSup₂_le fun a b ↦ le_iSup (fun p : α × β ↦ ((f p.1 + g p.2 : ℝ) : EReal))
    (a, b)) (iSup_le fun p ↦ le_iSup₂ (f := fun a b ↦ ((f a + g b : ℝ) : EReal)) p.1 p.2)

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
    EReal.coe_add, ih]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) ha

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : (∑ i ∈ s, a i) ≠ ⊤ :=
  Finset.sum_induction a (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (EReal.coe_ne_top 0) ha

private lemma sum_ereal_toReal {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  rw [← EReal.toReal_coe (∑ i ∈ s, (a i).toReal), coe_finset_sum]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm

private lemma setOf_finset_sum_ne_top {E ι : Type*} (s : Finset ι) (h : ι → E → EReal)
    (hbot : ∀ i ∈ s, ∀ x : E, h i x ≠ ⊥) :
    {x : E | (∑ i ∈ s, h i x) ≠ ⊤} = ⋂ i ∈ s, {x : E | h i x ≠ ⊤} := by
  classical
  ext x; simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun hx i hi htop ↦ hx ?_, fun hx ↦ sum_ereal_ne_top s _ hx⟩
  rw [← Finset.add_sum_erase s _ hi, htop]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ _ fun j hj ↦
    hbot j (Finset.mem_of_mem_erase hj) x)

private lemma exists_ne_mem_interior_effDom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {h : E → EReal} (hne : (interior {z : E | h z ≠ ⊤}).Nonempty) :
    ∃ x ∈ interior {z : E | h z ≠ ⊤}, ∃ y ∈ interior {z : E | h z ≠ ⊤}, x ≠ y := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨x₀ + (δ / (2 * ‖v‖)) • v, hball ?_, x₀, hx₀, fun h0 ↦
    hv ((by simpa using congrArg (· - x₀) h0 : δ = 0 ∨ v = 0).resolve_left hδ.ne')⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    show δ / (2 * ‖v‖) * ‖v‖ = δ / 2 by field_simp [hvn.ne']]; linarith

private lemma mul_norm_grad_sub_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {x₀ : E} {r M : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ interior {z : E | h z ≠ ⊤})
    (hM : ∀ z ∈ closedBall x₀ r, (h z).toReal ≤ M)
    {u : E} (hu : u ∈ interior {z : E | h z ≠ ⊤}) :
    r * ‖gradient (fun z ↦ (h z).toReal) u‖ + (h u).toReal - M ≤
      ⟪gradient (fun z ↦ (h z).toReal) u, u - x₀⟫_ℝ := by
  set g := gradient (fun z ↦ (h z).toReal) u
  have hsub : g ∈ subdifferential (innerₗ E) h u :=
    (Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG hL hu).mpr rfl
  rcases eq_or_ne g 0 with hg0 | hg0
  · have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
      (interior_subset (hball (mem_closedBall_self hr.le)))
    simp only [hg0, innerₗ_apply_apply, inner_zero_right, inner_zero_left, add_zero, norm_zero,
      mul_zero, zero_add] at hineq ⊢; linarith [hM x₀ (mem_closedBall_self hr.le)]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0; set z : E := x₀ + (r / ‖g‖) • g
    have hz_ball : z ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm, show z - x₀ = (r / ‖g‖) • g by simp [z], norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hgn.le), div_mul_cancel₀ _ hgn.ne']
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub
      (interior_subset (hball hz_ball))
    rw [show innerₗ E (z - u) g = -⟪g, u - x₀⟫_ℝ + r * ‖g‖ by
      rw [innerₗ_apply_apply, show z - u = -(u - x₀) + (r / ‖g‖) • g by dsimp only [z]; module,
        inner_add_left, inner_neg_left, real_inner_comm (u - x₀) g, real_inner_smul_left,
        real_inner_self_eq_norm_sq, div_mul_eq_mul_div,
        show r * ‖g‖ ^ 2 / ‖g‖ = r * ‖g‖ by field_simp [hgn.ne']]] at hineq
    linarith [hM z hz_ball]

private lemma hasFDerivAt_norm_rpow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) : HasFDerivAt (fun z : E ↦ ‖z‖ ^ p) (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_norm (E := E)).rpow_const (p := p - 1)
      fun _ ↦ Or.inr (by linarith)).tendsto (0 : E)
    rwa [norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] at h
  filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with h hh
  rw [zero_add, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, zero_apply, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) p)]
  by_cases h0 : h = 0
  · subst h0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [show ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ by
      rw [← Real.rpow_add_one (norm_pos_iff.mpr h0).ne', sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

end PrivateHelpers

/-! ### 1. Unconditional Legendre Conjugation Invariance -/

section ConjugationInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any Legendre `h ∈ Γ₀(E)` (without supercoercivity), `∇h` maps `interior (dom h)` into
`interior (dom h*)`. -/
theorem gradient_mem_interior_fenchelConjugate_of_isLegendre {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {x : E} (hx : x ∈ interior {z : E | h z ≠ ⊤}) :
    gradient (fun z ↦ (h z).toReal) x ∈
      interior {z : E | fenchelConjugate (innerₗ E) h z ≠ ⊤} := by
  have hsub := hG.mem_subdifferential_fenchelConjugate_iff.mpr
    ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG hL hx).mpr rfl)
  by_contra hnot; rw [Optimization.subdifferential_eq_empty_of_notMem_interior hG.fenchelConjugate
    (hG.isLegendre_fenchelConjugate_iff.mpr hL).isEssentiallySmooth hnot] at hsub; exact hsub

/-- Left inversion for general Legendre functions: `∇(h*)(∇h(x)) = x` on `interior (dom h)`. -/
theorem gradient_fenchelConjugate_comp_gradient_of_isLegendre {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {x : E} (hx : x ∈ interior {z : E | h z ≠ ⊤}) :
    gradient (fun z ↦ (fenchelConjugate (innerₗ E) h z).toReal)
      (gradient (fun z ↦ (h z).toReal) x) = x :=
  ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG.fenchelConjugate
    (hG.isLegendre_fenchelConjugate_iff.mpr hL)
    (gradient_mem_interior_fenchelConjugate_of_isLegendre hG hL hx)).mp
    (hG.mem_subdifferential_fenchelConjugate_iff.mpr
      ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG hL hx).mpr rfl))).symm

/-- Right inversion for general Legendre functions: `∇h(∇(h*)(y)) = y` on `interior (dom h*)`. -/
theorem gradient_comp_gradient_fenchelConjugate_of_isLegendre {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {y : E}
    (hy : y ∈ interior {z : E | fenchelConjugate (innerₗ E) h z ≠ ⊤}) :
    gradient (fun z ↦ (h z).toReal)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ E) h z).toReal) y) = y := by
  have hinv := gradient_fenchelConjugate_comp_gradient_of_isLegendre
    hG.fenchelConjugate (hG.isLegendre_fenchelConjugate_iff.mpr hL) hy
  rwa [hG.biconjugate_eq] at hinv

/-- Mirror identity for general Legendre `h ∈ Γ₀(E)` (without supercoercivity):
`D_h(x, y) = D_{h*}(∇h(y), ∇h(x))` for all `x, y ∈ interior (dom h)`. -/
theorem erealBregmanDiv_eq_erealBregmanDiv_fenchelConjugate {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {x y : E}
    (hx : x ∈ interior {z : E | h z ≠ ⊤}) (hy : y ∈ interior {z : E | h z ≠ ⊤}) :
    erealBregmanDiv h x y =
      erealBregmanDiv (fenchelConjugate (innerₗ E) h)
        (gradient (fun z ↦ (h z).toReal) y) (gradient (fun z ↦ (h z).toReal) x) := by
  let gx := gradient (fun z ↦ (h z).toReal) x; let gy := gradient (fun z ↦ (h z).toReal) y
  have hfy_x := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E)
    ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG hL hx).mpr rfl)
  have hfy_y := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E)
    ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hG hL hy).mpr rfl)
  simp only [innerₗ_apply_apply] at hfy_x hfy_y
  rw [Optimization.erealBregmanDiv_eq_inner
      (Optimization.differentiableAt_toReal_of_isLegendre hG hL y hy) x,
    Optimization.erealBregmanDiv_eq_inner (Optimization.differentiableAt_toReal_of_isLegendre
      hG.fenchelConjugate (hG.isLegendre_fenchelConjugate_iff.mpr hL) gx
      (gradient_mem_interior_fenchelConjugate_of_isLegendre hG hL hx)) gy,
    gradient_fenchelConjugate_comp_gradient_of_isLegendre hG hL hx]
  change (h x).toReal - (h y).toReal - ⟪gy, x - y⟫_ℝ =
    (fenchelConjugate (innerₗ E) h gy).toReal -
      (fenchelConjugate (innerₗ E) h gx).toReal - ⟪x, gy - gx⟫_ℝ
  rw [inner_sub_right, inner_sub_right]; dsimp only [gx, gy]
  linarith [real_inner_comm x gy, real_inner_comm y gy]

/-- **Unconditional Legendre conjugation invariance of the symmetry coefficient**: for any
Legendre `h ∈ Γ₀(E)` on a finite-dimensional real Hilbert space (without `IsSupercoercive`),
`bregmanSymmetryCoeff (fenchelConjugate (innerₗ E) h) = bregmanSymmetryCoeff h`. -/
theorem bregmanSymmetryCoeff_fenchelConjugate {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) :
    bregmanSymmetryCoeff (fenchelConjugate (innerₗ E) h) = bregmanSymmetryCoeff h := by
  let g (z : E) := gradient (fun w ↦ (h w).toReal) z
  let gs (z : E) := gradient (fun w ↦ (fenchelConjugate (innerₗ E) h w).toReal) z
  have hgm {x} (hx : x ∈ interior {z : E | h z ≠ ⊤}) :=
    gradient_mem_interior_fenchelConjugate_of_isLegendre hG hL hx
  have hgsm {y} (hy : y ∈ interior {z : E | fenchelConjugate (innerₗ E) h z ≠ ⊤}) :
      gs y ∈ interior {z : E | h z ≠ ⊤} := by
    have h1 := gradient_mem_interior_fenchelConjugate_of_isLegendre
      hG.fenchelConjugate (hG.isLegendre_fenchelConjugate_iff.mpr hL) hy
    rwa [hG.biconjugate_eq] at h1
  symm; rw [bregmanSymmetryCoeff_def, bregmanSymmetryCoeff_def]; congr 1; ext r
  simp only [mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨g y, hgm hy, g x, hgm hx, fun h0 ↦ hxy ?_, ?_⟩
    · simpa [gs, g, gradient_fenchelConjugate_comp_gradient_of_isLegendre hG hL hx,
        gradient_fenchelConjugate_comp_gradient_of_isLegendre hG hL hy] using congrArg gs h0.symm
    · rw [erealBregmanDiv_eq_erealBregmanDiv_fenchelConjugate hG hL hx hy,
        erealBregmanDiv_eq_erealBregmanDiv_fenchelConjugate hG hL hy hx]
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨gs v, hgsm hv, gs u, hgsm hu, fun h0 ↦ huv ?_, ?_⟩
    · simpa [g, gs, gradient_comp_gradient_fenchelConjugate_of_isLegendre hG hL hu,
        gradient_comp_gradient_fenchelConjugate_of_isLegendre hG hL hv] using congrArg g h0.symm
    · rw [erealBregmanDiv_eq_erealBregmanDiv_fenchelConjugate hG hL (hgsm hv) (hgsm hu),
        erealBregmanDiv_eq_erealBregmanDiv_fenchelConjugate hG hL (hgsm hu) (hgsm hv)]
      simp only [gs, gradient_comp_gradient_fenchelConjugate_of_isLegendre hG hL hu,
        gradient_comp_gradient_fenchelConjugate_of_isLegendre hG hL hv]

end ConjugationInvariance

/-! ### 2. Proposition 2.1 (`basic proposition`) -/

section BasicPropositionNoFinDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding an affine function `x ↦ ⟪b, x⟫_ℝ + c` preserves `InGamma0`. -/
theorem inGamma0_add_inner_const {h : E → EReal} (hG : InGamma0 h) (b : E) (c : ℝ) :
    InGamma0 (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) := by
  simpa only [real_inner_comm b] using hG.add_affine b c

/-- Adding an affine function `x ↦ ⟪b, x⟫_ℝ + c` preserves `IsEssentiallySmooth`. -/
theorem isEssentiallySmooth_add_inner_const {h : E → EReal} (hES : IsEssentiallySmooth h)
    (b : E) (c : ℝ) : IsEssentiallySmooth (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) := by
  have hdom : {x : E | h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal) ≠ ⊤} = {x : E | h x ≠ ⊤} := by
    ext x; simp [EReal.add_eq_top_iff, EReal.coe_ne_top]
  rw [VariationalAnalysis.isEssentiallySmooth_iff, hdom]
  refine ⟨hES.nonempty_interior_effDom, fun x y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  simp only [show (fun z ↦ h z + ((⟪b, z⟫_ℝ + c : ℝ) : EReal)) =
      fun z ↦ h z + ((innerₗ E z b + c : ℝ) : EReal) from
    funext fun z ↦ by rw [innerₗ_apply_apply, real_inner_comm],
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) b c] at hy₁ hy₂
  exact sub_left_inj.mp (hES.isAtMostSingleValued_subdifferential x hy₁ hy₂)

private lemma fenchelConjugate_add_inner_const (h : E → EReal) (b : E) (c : ℝ) (y : E) :
    fenchelConjugate (innerₗ E) (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) y =
      fenchelConjugate (innerₗ E) h (y - b) + ((-c : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, EReal.coe_neg,
    ← sub_eq_add_neg, ← EReal.iSup_sub_coe]
  refine iSup_congr fun x ↦ ?_; rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_sub_right]
  induction h x with
  | bot => rw [EReal.bot_add, EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.sub_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
  | top => rw [EReal.top_add_coe, EReal.sub_top, EReal.sub_top]; simp
  | coe _ => rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff, real_inner_comm b x]; ring

/-- Translating the argument `x ↦ h (x - x₀)` preserves `InGamma0`. -/
theorem inGamma0_comp_sub {h : E → EReal} (hG : InGamma0 h) (x₀ : E) :
    InGamma0 (fun x ↦ h (x - x₀)) := hG.comp_sub x₀

/-- Translating the argument `x ↦ h (x - x₀)` preserves `IsEssentiallySmooth`. -/
theorem isEssentiallySmooth_comp_sub {h : E → EReal} (hES : IsEssentiallySmooth h) (x₀ : E) :
    IsEssentiallySmooth (fun x ↦ h (x - x₀)) := by
  have hint : interior {x : E | h (x - x₀) ≠ ⊤} =
      (Homeomorph.subRight x₀) ⁻¹' interior {z : E | h z ≠ ⊤} := by
    change interior ((Homeomorph.subRight x₀) ⁻¹' {z : E | h z ≠ ⊤}) = _
    exact ((Homeomorph.subRight x₀).preimage_interior _).symm
  obtain ⟨z₀, hz₀⟩ := hES.nonempty_interior_effDom
  refine ⟨⟨z₀ + x₀, by rw [hint]; simpa using hz₀⟩, fun x y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hsub (y : E) : y ∈ subdifferential (innerₗ E) (fun z ↦ h (z - x₀)) x ↔
      y ∈ subdifferential (innerₗ E) h (x - x₀) := by
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hall z ↦ ?_, fun hall z ↦ ?_⟩
    · simpa only [innerₗ_apply_apply, add_sub_cancel_right,
        show z + x₀ - x = z - (x - x₀) by abel] using hall (z + x₀)
    · simpa only [innerₗ_apply_apply, show z - x₀ - (x - x₀) = z - x by abel] using hall (z - x₀)
  exact hES.isAtMostSingleValued_subdifferential (x - x₀) ((hsub y₁).mp hy₁) ((hsub y₂).mp hy₂)

private lemma fenchelConjugate_comp_sub (h : E → EReal) (x₀ y : E) :
    fenchelConjugate (innerₗ E) (fun x ↦ h (x - x₀)) y =
      fenchelConjugate (innerₗ E) h y + ((⟪x₀, y⟫_ℝ + 0 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, add_zero,
    ← (Equiv.subRight x₀).symm.iSup_comp,
    show ∀ a : EReal, a + ((⟪x₀, y⟫_ℝ : ℝ) : EReal) = a - ((-⟪x₀, y⟫_ℝ : ℝ) : EReal) from
      fun a ↦ by rw [sub_eq_add_neg, EReal.coe_neg, neg_neg], ← EReal.iSup_sub_coe]
  refine iSup_congr fun z ↦ ?_
  simp only [Equiv.subRight_symm_apply, add_sub_cancel_right, innerₗ_apply_apply, inner_add_left]
  induction h z with
  | bot => rw [EReal.coe_sub_bot, EReal.coe_sub_bot, EReal.top_sub_coe]
  | top => rw [EReal.sub_top, EReal.sub_top, EReal.bot_sub]
  | coe _ => simp only [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- Adding an affine function `x ↦ ⟪b, x⟫_ℝ + c` preserves `IsLegendre`. -/
theorem isLegendre_add_inner_const {h : E → EReal} (hL : IsLegendre h) (b : E) (c : ℝ) :
    IsLegendre (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) := by
  refine ⟨isEssentiallySmooth_add_inner_const hL.isEssentiallySmooth b c, ?_⟩
  rw [VariationalAnalysis.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    funext (fenchelConjugate_add_inner_const h b c),
    VariationalAnalysis.isEssentiallySmooth_add_const_iff]
  exact isEssentiallySmooth_comp_sub hL.isEssentiallyStrictlyConvex b

/-- Adding an affine function `x ↦ ⟪b, x⟫_ℝ + c` preserves `InGamma0 ∧ IsLegendre`. -/
theorem inGamma0_and_isLegendre_add_inner_const {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (b : E) (c : ℝ) :
    InGamma0 (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) ∧
      IsLegendre (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) :=
  ⟨inGamma0_add_inner_const hG b c, isLegendre_add_inner_const hL b c⟩

/-- Translating the argument `x ↦ h (x - x₀)` preserves `IsLegendre`. -/
theorem isLegendre_comp_sub {h : E → EReal} (hL : IsLegendre h) (x₀ : E) :
    IsLegendre (fun x ↦ h (x - x₀)) := by
  refine ⟨isEssentiallySmooth_comp_sub hL.isEssentiallySmooth x₀, ?_⟩
  rw [VariationalAnalysis.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    funext (fenchelConjugate_comp_sub h x₀)]
  exact isEssentiallySmooth_add_inner_const hL.isEssentiallyStrictlyConvex x₀ 0

/-- Translating the argument `x ↦ h (x - x₀)` preserves `InGamma0 ∧ IsLegendre`. -/
theorem inGamma0_and_isLegendre_comp_sub {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (x₀ : E) :
    InGamma0 (fun x ↦ h (x - x₀)) ∧ IsLegendre (fun x ↦ h (x - x₀)) :=
  ⟨inGamma0_comp_sub hG x₀, isLegendre_comp_sub hL x₀⟩

/-- Positive scalar multiplication `x ↦ (lam : EReal) * h x` preserves `InGamma0`. -/
theorem inGamma0_smul_pos {h : E → EReal} (hG : InGamma0 h) {lam : ℝ} (hlam : 0 < lam) :
    InGamma0 (fun x ↦ (lam : EReal) * h x) := hG.smul_pos hlam

/-- Positive scalar multiplication `x ↦ (lam : EReal) * h x` preserves `IsEssentiallySmooth`. -/
theorem isEssentiallySmooth_smul_pos {h : E → EReal} (hES : IsEssentiallySmooth h)
    {lam : ℝ} (hlam : 0 < lam) : IsEssentiallySmooth (fun x ↦ (lam : EReal) * h x) := by
  have hdom : {x : E | (lam : EReal) * h x ≠ ⊤} = {x : E | h x ≠ ⊤} := by
    ext x; simp only [mem_ofPred_eq]
    induction h x <;> simp [EReal.coe_mul_bot_of_pos hlam, EReal.coe_mul_top_of_pos hlam,
      ← EReal.coe_mul]
  rw [VariationalAnalysis.isEssentiallySmooth_iff, hdom]
  refine ⟨hES.nonempty_interior_effDom, fun x y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hsub (y : E) : y ∈ subdifferential (innerₗ E) (fun z ↦ (lam : EReal) * h z) x ↔
      lam⁻¹ • y ∈ subdifferential (innerₗ E) h x := by
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    cases hfx : h x with
    | bot => simp [EReal.coe_mul_bot_of_pos hlam]
    | top => simp [EReal.coe_mul_top_of_pos hlam]
    | coe rx =>
      simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
        true_and]
      refine forall_congr' fun x' ↦ ?_
      cases hfx' : h x' with
      | top => simp [EReal.coe_mul_top_of_pos hlam]
      | bot =>
        rw [EReal.coe_mul_bot_of_pos hlam, ← EReal.coe_add, ← EReal.coe_add]
        constructor <;> exact fun h0 ↦ absurd h0 (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
          EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
        have hinv := inv_mul_cancel₀ hlam.ne'; constructor <;> intro h0
        · have h1 := mul_le_mul_of_nonneg_left h0 (inv_pos.2 hlam).le
          rwa [mul_add, ← mul_assoc, hinv, one_mul, ← mul_assoc, hinv, one_mul] at h1
        · have h1 := mul_le_mul_of_nonneg_left h0 hlam.le
          rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h1
  simpa [smul_smul, mul_inv_cancel₀ hlam.ne'] using congrArg (lam • ·)
    (hES.isAtMostSingleValued_subdifferential x ((hsub y₁).mp hy₁) ((hsub y₂).mp hy₂))

private lemma fenchelConjugate_smul_pos (h : E → EReal) {lam : ℝ} (hlam : 0 < lam) (y : E) :
    fenchelConjugate (innerₗ E) (fun x ↦ (lam : EReal) * h x) y =
      (lam : EReal) * fenchelConjugate (innerₗ E) h (lam⁻¹ • y) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, coe_mul_iSup_of_pos hlam]
  refine iSup_congr fun x ↦ ?_
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
  nth_rw 1 [show ⟪x, y⟫_ℝ = lam * (lam⁻¹ * ⟪x, y⟫_ℝ) by field_simp [hlam.ne']]
  exact coe_mul_sub_of_pos hlam (lam⁻¹ * ⟪x, y⟫_ℝ) (h x)

/-- Positive scalar multiplication preserves `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_smul_pos {h : E → EReal} {lam : ℝ} (hlam : 0 < lam) :
    bregmanSymmetryCoeff (fun x ↦ (lam : EReal) * h x) = bregmanSymmetryCoeff h := by
  have hdom : {z : E | (lam : EReal) * h z ≠ ⊤} = {z : E | h z ≠ ⊤} := by
    ext z; simp only [mem_ofPred_eq]
    induction h z <;> simp [EReal.coe_mul_bot_of_pos hlam, EReal.coe_mul_top_of_pos hlam,
      ← EReal.coe_mul]
  refine bregmanSymmetryCoeff_eq_of_bij_erealBregmanDiv id id (fun _ hx ↦ by rwa [hdom] at hx)
    (fun _ hx ↦ by rwa [← hdom] at hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hlam fun x _ y _ ↦ ?_
  rw [erealBregmanDiv_def, erealBregmanDiv_def,
    show (fun z ↦ ((lam : EReal) * h z).toReal) = fun z ↦ lam * (h z).toReal from
      funext fun z ↦ by simp [EReal.toReal_mul]]
  simp only [id_eq, bregmanDivergence_const_mul]

end BasicPropositionNoFinDim

section BasicProposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def linearEquivToCLE (L : E ≃ₗ[ℝ] E) : E ≃L[ℝ] E :=
  { L with
    continuous_toFun := L.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }

private noncomputable def linearEquivAdjoint (L : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint L.toLinearMap) (LinearMap.adjoint L.symm.toLinearMap)
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.symm_comp, LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.comp_symm, LinearMap.adjoint_id])

private lemma inner_symm_linearEquivAdjoint (L : E ≃ₗ[ℝ] E) (x y : E) :
    ⟪L.symm x, y⟫_ℝ = ⟪x, (linearEquivAdjoint L).symm y⟫_ℝ :=
  (LinearMap.adjoint_inner_right L.symm.toLinearMap x y).symm

/-- Precomposing with a linear equivalence `L : E ≃ₗ[ℝ] E` preserves `InGamma0`. -/
theorem inGamma0_comp_linearEquiv {h : E → EReal} (hG : InGamma0 h) (L : E ≃ₗ[ℝ] E) :
    InGamma0 (fun x ↦ h (L x)) :=
  ⟨⟨fun x ↦ hG.ne_bot (L x),
    let ⟨z₀, hz₀⟩ := hG.exists_ne_top; ⟨L.symm z₀, by simpa using hz₀⟩⟩,
    hG.lowerSemicontinuous.comp (linearEquivToCLE L).continuous,
    fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ by
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
      simpa [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul] using
        hG.convex_epigraph (x := (L x₁, t₁)) (y := (L x₂, t₂)) h₁ h₂ ha hb hab⟩

/-- Precomposing with a linear equivalence `L : E ≃ₗ[ℝ] E` preserves `IsEssentiallySmooth`. -/
theorem isEssentiallySmooth_comp_linearEquiv {h : E → EReal} (hES : IsEssentiallySmooth h)
    (L : E ≃ₗ[ℝ] E) : IsEssentiallySmooth (fun x ↦ h (L x)) := by
  let e := linearEquivToCLE L
  have hint : interior {x : E | h (L x) ≠ ⊤} =
      e.toHomeomorph ⁻¹' interior {z : E | h z ≠ ⊤} := by
    change interior (e.toHomeomorph ⁻¹' {z : E | h z ≠ ⊤}) = _
    exact (e.toHomeomorph.preimage_interior _).symm
  obtain ⟨z₀, hz₀⟩ := hES.nonempty_interior_effDom
  refine ⟨⟨L.symm z₀, by rw [hint]; simpa [e, linearEquivToCLE] using hz₀⟩,
    fun x y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  let Lad := linearEquivAdjoint L
  have hsub (y : E) : y ∈ subdifferential (innerₗ E) (fun z ↦ h (L z)) x ↔
      Lad.symm y ∈ subdifferential (innerₗ E) h (L x) := by
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hall u ↦ ?_, fun hall z ↦ ?_⟩
    · have h1 := hall (L.symm u); simp only [innerₗ_apply_apply, L.apply_symm_apply] at h1 ⊢
      rwa [show L.symm u - x = L.symm (u - L x) by simp [map_sub],
        inner_symm_linearEquivAdjoint] at h1
    · have h1 := hall (L z); simp only [innerₗ_apply_apply] at h1 ⊢
      rwa [← map_sub, show ⟪L (z - x), Lad.symm y⟫_ℝ = ⟪z - x, y⟫_ℝ by
        simpa [Lad] using (inner_symm_linearEquivAdjoint L (L (z - x)) y).symm] at h1
  exact Lad.symm.injective (hES.isAtMostSingleValued_subdifferential (L x)
    ((hsub y₁).mp hy₁) ((hsub y₂).mp hy₂))

private lemma fenchelConjugate_comp_linearEquiv (h : E → EReal) (L : E ≃ₗ[ℝ] E) (y : E) :
    fenchelConjugate (innerₗ E) (fun x ↦ h (L x)) y =
      fenchelConjugate (innerₗ E) h ((linearEquivAdjoint L).symm y) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, ← L.symm.toEquiv.iSup_comp]
  refine iSup_congr fun z ↦ ?_
  change ((innerₗ E (L.symm z) y : ℝ) : EReal) - h (L (L.symm z)) = _
  simp only [L.apply_symm_apply, innerₗ_apply_apply]; rw [inner_symm_linearEquivAdjoint]

/-- Precomposing with a linear equivalence `L : E ≃ₗ[ℝ] E` preserves `IsLegendre`. -/
theorem isLegendre_comp_linearEquiv {h : E → EReal} (hL : IsLegendre h) (L : E ≃ₗ[ℝ] E) :
    IsLegendre (fun x ↦ h (L x)) := by
  refine ⟨isEssentiallySmooth_comp_linearEquiv hL.isEssentiallySmooth L, ?_⟩
  rw [VariationalAnalysis.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    funext (fenchelConjugate_comp_linearEquiv h L)]
  exact isEssentiallySmooth_comp_linearEquiv hL.isEssentiallyStrictlyConvex
    (linearEquivAdjoint L).symm

/-- Precomposing with a linear equivalence `L : E ≃ₗ[ℝ] E` preserves `InGamma0 ∧ IsLegendre`. -/
theorem inGamma0_and_isLegendre_comp_linearEquiv {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (L : E ≃ₗ[ℝ] E) :
    InGamma0 (fun x ↦ h (L x)) ∧ IsLegendre (fun x ↦ h (L x)) :=
  ⟨inGamma0_comp_linearEquiv hG L, isLegendre_comp_linearEquiv hL L⟩

/-- Positive scalar multiplication `x ↦ (lam : EReal) * h x` preserves `IsLegendre`. -/
theorem isLegendre_smul_pos {h : E → EReal} (hL : IsLegendre h) {lam : ℝ} (hlam : 0 < lam) :
    IsLegendre (fun x ↦ (lam : EReal) * h x) := by
  refine ⟨isEssentiallySmooth_smul_pos hL.isEssentiallySmooth hlam, ?_⟩
  rw [VariationalAnalysis.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
    funext (fenchelConjugate_smul_pos h hlam)]
  let L : E ≃ₗ[ℝ] E :=
    { toFun := (lam⁻¹ • ·), map_add' := fun _ _ ↦ smul_add _ _ _,
      map_smul' := fun _ _ ↦ smul_comm _ _ _, invFun := (lam • ·),
      left_inv := fun _ ↦ by simp [smul_smul, mul_inv_cancel₀ hlam.ne'],
      right_inv := fun _ ↦ by simp [smul_smul, inv_mul_cancel₀ hlam.ne'] }
  exact isEssentiallySmooth_smul_pos
    (isEssentiallySmooth_comp_linearEquiv hL.isEssentiallyStrictlyConvex L) hlam

/-- Positive scalar multiplication `x ↦ (lam : EReal) * h x` preserves `InGamma0 ∧ IsLegendre`. -/
theorem inGamma0_and_isLegendre_smul_pos {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) {lam : ℝ} (hlam : 0 < lam) :
    InGamma0 (fun x ↦ (lam : EReal) * h x) ∧ IsLegendre (fun x ↦ (lam : EReal) * h x) :=
  ⟨inGamma0_smul_pos hG hlam, isLegendre_smul_pos hL hlam⟩

/-- Adding an affine function preserves `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_add_inner_const {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (b : E) (c : ℝ) :
    bregmanSymmetryCoeff (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) =
      bregmanSymmetryCoeff h := by
  have hdom : {z : E | h z + ((⟪b, z⟫_ℝ + c : ℝ) : EReal) ≠ ⊤} = {z : E | h z ≠ ⊤} := by
    ext z; simp [EReal.add_eq_top_iff, EReal.coe_ne_top]
  refine bregmanSymmetryCoeff_eq_of_bij_erealBregmanDiv id id (fun _ hx ↦ by rwa [hdom] at hx)
    (fun _ hx ↦ by rwa [← hdom] at hx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) zero_lt_one
    fun x hx y hy ↦ ?_
  rw [hdom] at hx hy
  have hval (z : E) (hzt : h z ≠ ⊤) :
      (h z + ((⟪b, z⟫_ℝ + c : ℝ) : EReal)).toReal = (h z).toReal + innerSL ℝ b z + c := by
    rw [EReal.toReal_add hzt (hG.ne_bot z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, innerSL_apply_apply]; ring
  have hev : (fun z ↦ (h z + ((⟪b, z⟫_ℝ + c : ℝ) : EReal)).toReal) =ᶠ[𝓝 y]
      fun z ↦ (h z).toReal + innerSL ℝ b z + c :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hy) fun z hz ↦ hval z (interior_subset hz)
  simp only [id_eq]
  rw [erealBregmanDiv_def, erealBregmanDiv_def, one_mul, bregmanDivergence_def,
    hev.fderiv_eq, hval x (interior_subset hx), hval y (interior_subset hy),
    ← bregmanDivergence_def (fun z ↦ (h z).toReal + innerSL ℝ b z + c) x y,
    bregmanDivergence_add_clm_add_const
      (Optimization.differentiableAt_toReal_of_isLegendre hG hL y hy) (innerSL ℝ b) c x]

private lemma bregmanSymmetryCoeff_comp_affine {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (L : E ≃ₗ[ℝ] E) (x₀ : E) :
    bregmanSymmetryCoeff (fun x ↦ h (L x - x₀)) = bregmanSymmetryCoeff h := by
  let e : E ≃ₜ E := (linearEquivToCLE L).toHomeomorph.trans (Homeomorph.subRight x₀)
  have he_apply (z : E) : e z = L z - x₀ := rfl
  have hint : interior {z : E | h (L z - x₀) ≠ ⊤} = e ⁻¹' interior {z : E | h z ≠ ⊤} := by
    change interior (e ⁻¹' {z : E | h z ≠ ⊤}) = _; exact (e.preimage_interior _).symm
  refine bregmanSymmetryCoeff_eq_of_bij_erealBregmanDiv e e.symm
    (fun x hx ↦ by simpa [hint] using hx) (fun u hu ↦ by simpa [hint] using hu)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.apply_symm_apply _) zero_lt_one
    fun x _ y hy ↦ ?_
  have hy' : L y - x₀ ∈ interior {z : E | h z ≠ ⊤} := by simpa [hint, he_apply] using hy
  have hL_fderiv : HasFDerivAt (fun z : E ↦ L z - x₀)
      (linearEquivToCLE L).toContinuousLinearMap y :=
    (linearEquivToCLE L).toContinuousLinearMap.hasFDerivAt.sub_const x₀
  have hcomp : HasFDerivAt (fun z ↦ (h (L z - x₀)).toReal)
      ((fderiv ℝ (fun u ↦ (h u).toReal) (L y - x₀)).comp
        (linearEquivToCLE L).toContinuousLinearMap) y := by
    simpa only [Function.comp_def] using
      (Optimization.differentiableAt_toReal_of_isLegendre hG hL (L y - x₀) hy').hasFDerivAt.comp y
        hL_fderiv
  rw [erealBregmanDiv_def, erealBregmanDiv_def, one_mul, hcomp.bregmanDivergence_eq,
    bregmanDivergence_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he_apply,
    show (linearEquivToCLE L) (x - y) = L x - x₀ - (L y - x₀) by
      change L (x - y) = L x - x₀ - (L y - x₀); rw [map_sub]; abel]

/-- Translating the argument preserves `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_comp_sub {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (x₀ : E) :
    bregmanSymmetryCoeff (fun x ↦ h (x - x₀)) = bregmanSymmetryCoeff h :=
  bregmanSymmetryCoeff_comp_affine hG hL (LinearEquiv.refl ℝ E) x₀

/-- Precomposing with a linear equivalence `L : E ≃ₗ[ℝ] E` preserves `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_comp_linearEquiv {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (L : E ≃ₗ[ℝ] E) :
    bregmanSymmetryCoeff (fun x ↦ h (L x)) = bregmanSymmetryCoeff h := by
  simpa only [sub_zero] using bregmanSymmetryCoeff_comp_affine hG hL L 0

/-- Combined affine/scaling/linear transform preserves `InGamma0` and `IsLegendre`
(`eq::invariance`). -/
theorem inGamma0_and_isLegendre_affineTransform {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (b x₀ : E) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (L : E ≃ₗ[ℝ] E) :
    InGamma0 (fun x ↦ ((lam : EReal) * h (L x - x₀)) + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) ∧
      IsLegendre (fun x ↦ ((lam : EReal) * h (L x - x₀)) + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) :=
  inGamma0_and_isLegendre_add_inner_const
    (inGamma0_smul_pos (inGamma0_comp_linearEquiv (inGamma0_comp_sub hG x₀) L) hlam)
    (isLegendre_smul_pos (isLegendre_comp_linearEquiv (isLegendre_comp_sub hL x₀) L) hlam) b c

/-- Combined affine/scaling/linear transform invariance (`eq::invariance`):
`bregmanSymmetryCoeff (fun x ↦ (lam : EReal) * h (L x - x₀) + (⟪b, x⟫_ℝ + c))`
equals `bregmanSymmetryCoeff h`. -/
theorem bregmanSymmetryCoeff_affineTransform {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (b x₀ : E) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (L : E ≃ₗ[ℝ] E) :
    bregmanSymmetryCoeff
        (fun x ↦ ((lam : EReal) * h (L x - x₀)) + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) =
      bregmanSymmetryCoeff h := by
  have h3 := inGamma0_and_isLegendre_smul_pos
    (inGamma0_comp_linearEquiv (inGamma0_comp_sub hG x₀) L)
    (isLegendre_comp_linearEquiv (isLegendre_comp_sub hL x₀) L) hlam
  rw [bregmanSymmetryCoeff_add_inner_const h3.1 h3.2 b c, bregmanSymmetryCoeff_smul_pos hlam,
    bregmanSymmetryCoeff_comp_affine hG hL L x₀]

/-- **Proposition 2.1 (`basic proposition`)** on a finite-dimensional real inner product space:
invariance of `bregmanSymmetryCoeff` under Fenchel conjugation, affine tilts, translations,
positive scaling, and invertible linear transformations, together with
`bregmanSymmetryCoeff h ∈ Icc 0 1`. -/
theorem basic_proposition_general {h : E → EReal} (hG : InGamma0 h) (hL : IsLegendre h)
    (b x₀ : E) (c : ℝ) {lam : ℝ} (hlam : 0 < lam) (L : E ≃ₗ[ℝ] E) :
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fenchelConjugate (innerₗ E) h) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ h (x - x₀)) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ (lam : EReal) * h x) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ h (L x)) ∧
    bregmanSymmetryCoeff h ∈ Icc 0 1 :=
  ⟨(bregmanSymmetryCoeff_fenchelConjugate hG hL).symm,
    (bregmanSymmetryCoeff_add_inner_const hG hL b c).symm,
    (bregmanSymmetryCoeff_comp_sub hG hL x₀).symm, (bregmanSymmetryCoeff_smul_pos hlam).symm,
    (bregmanSymmetryCoeff_comp_linearEquiv hG hL L).symm,
    Optimization.bregmanSymmetryCoeff_nonneg hG hL,
    Optimization.bregmanSymmetryCoeff_le_one hG hL⟩

private noncomputable def matrixToEuclideanEquiv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap (Matrix.toEuclideanLin L) (Matrix.toEuclideanLin L⁻¹)
    (by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv L hL_unit])
    (by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L hL_unit])

private lemma matrixToEuclideanEquiv_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanEquiv L hL_unit x = WithLp.toLp 2 (L *ᵥ x.ofLp) := by
  simp [matrixToEuclideanEquiv, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Precomposing with an invertible `n × n` matrix preserves `InGamma0` and `IsLegendre`. -/
theorem inGamma0_and_isLegendre_comp_matrix {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hG : InGamma0 h) (hL : IsLegendre h)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_unit : IsUnit L.det) :
    InGamma0 (fun x : EuclideanSpace ℝ (Fin n) ↦ h (WithLp.toLp 2 (L *ᵥ x.ofLp))) ∧
      IsLegendre (fun x : EuclideanSpace ℝ (Fin n) ↦ h (WithLp.toLp 2 (L *ᵥ x.ofLp))) := by
  simpa only [matrixToEuclideanEquiv_apply] using
    inGamma0_and_isLegendre_comp_linearEquiv hG hL (matrixToEuclideanEquiv L hL_unit)

/-- Precomposing with an invertible `n × n` matrix preserves `bregmanSymmetryCoeff`. -/
theorem bregmanSymmetryCoeff_comp_matrix {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hG : InGamma0 h) (hL : IsLegendre h)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_unit : IsUnit L.det) :
    bregmanSymmetryCoeff (fun x : EuclideanSpace ℝ (Fin n) ↦ h (WithLp.toLp 2 (L *ᵥ x.ofLp))) =
      bregmanSymmetryCoeff h := by
  simpa only [matrixToEuclideanEquiv_apply] using
    bregmanSymmetryCoeff_comp_linearEquiv hG hL (matrixToEuclideanEquiv L hL_unit)

/-- **Proposition 2.1 (`basic proposition`)** on `EuclideanSpace ℝ (Fin n)` with a nonsingular
`n × n` matrix `L`. -/
theorem basic_proposition {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL_unit : IsUnit L.det) :
    bregmanSymmetryCoeff h =
      bregmanSymmetryCoeff (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) h) ∧
    bregmanSymmetryCoeff h =
      bregmanSymmetryCoeff (fun x ↦ h x + ((⟪b, x⟫_ℝ + c : ℝ) : EReal)) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ h (x - x₀)) ∧
    bregmanSymmetryCoeff h = bregmanSymmetryCoeff (fun x ↦ (lam : EReal) * h x) ∧
    bregmanSymmetryCoeff h =
      bregmanSymmetryCoeff
        (fun x : EuclideanSpace ℝ (Fin n) ↦ h (WithLp.toLp 2 (L *ᵥ x.ofLp))) ∧
    bregmanSymmetryCoeff h ∈ Icc 0 1 := by
  have hg := basic_proposition_general hG hL b x₀ c hlam (matrixToEuclideanEquiv L hL_unit)
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    by simpa only [matrixToEuclideanEquiv_apply] using hg.2.2.2.2.1, hg.2.2.2.2.2⟩

end BasicProposition

/-! ### 3. Proposition 2.2 (`General Symmetry Lower Bound`) -/

section GeneralSymmetryLowerBound

private lemma inGamma0_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    (s : Finset ι) (h : ι → E → EReal) (hh : ∀ i ∈ s, InGamma0 (h i))
    (hinter : (⋂ i ∈ s, {x : E | h i x ≠ ⊤}).Nonempty) :
    InGamma0 (fun x ↦ ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (VariationalAnalysis.inGamma0_const_zero : InGamma0 (fun _ : E ↦ (0 : EReal)))
  | cons a t ha ih =>
    obtain ⟨x₀, hx₀⟩ := hinter; simp only [mem_iInter, Finset.mem_cons, forall_eq_or_imp] at hx₀
    simpa only [Finset.sum_cons] using (hh a (Finset.mem_cons_self a t)).add_of_exists_ne_top
      (ih (fun i hi ↦ hh i (Finset.mem_cons_of_mem hi))
        ⟨x₀, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun hi ↦ hx₀.2 i hi⟩)
      ⟨x₀, hx₀.1, sum_ereal_ne_top t (fun i ↦ h i x₀) fun i hi ↦ hx₀.2 i hi⟩

/-- **Proposition 2.2 (`General Symmetry Lower Bound`)**: for a nonempty finite family of Legendre
functions `h i ∈ Γ₀(E)` whose domain interiors intersect, `H := ∑ i, h i` is Legendre in `Γ₀(E)`
and satisfies `min_i α(h_i) ≤ α(H) ≤ 1`. -/
theorem general_symmetry_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} [NeZero m] {h : Fin m → E → EReal}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i))
    (hinter : (⋂ i, interior {x : E | h i x ≠ ⊤}).Nonempty) :
    (InGamma0 (fun x ↦ ∑ i, h i x) ∧ IsLegendre (fun x ↦ ∑ i, h i x)) ∧
    bregmanSymmetryCoeff (fun x ↦ ∑ i, h i x) ∈
      Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ bregmanSymmetryCoeff (h i))) 1 := by
  let H : E → EReal := fun x ↦ ∑ i, h i x
  have hG_i : ∀ i, InGamma0 (h i) := fun i ↦ (hh i).1
  have hL_i : ∀ i, IsLegendre (h i) := fun i ↦ (hh i).2
  have hH_G : InGamma0 H := inGamma0_finset_sum Finset.univ h (fun i _ ↦ hG_i i) <| by
    obtain ⟨x₀, hx₀⟩ := hinter
    exact ⟨x₀, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun _ ↦
      interior_subset (mem_iInter.mp hx₀ i)⟩
  have hint_H : interior {x : E | H x ≠ ⊤} = ⋂ i, interior {x : E | h i x ≠ ⊤} := by
    rw [show {x : E | H x ≠ ⊤} = ⋂ i, {x : E | h i x ≠ ⊤} by
      simpa [H] using setOf_finset_sum_ne_top Finset.univ h fun i _ x ↦ (hG_i i).ne_bot x,
      interior_iInter_of_finite]
  have hH_toReal : ∀ x ∈ interior {z : E | H z ≠ ⊤},
      (H x).toReal = ∑ i, (h i x).toReal := fun x hx ↦
    sum_ereal_toReal Finset.univ (fun i ↦ h i x) (fun i _ ↦ (hG_i i).ne_bot x)
      fun i _ ↦ interior_subset ((mem_iInter.mp (hint_H ▸ hx)) i)
  have hH_grad : ∀ x ∈ interior {z : E | H z ≠ ⊤},
      HasGradientAt (fun z ↦ (H z).toReal)
        (∑ i, gradient (fun z ↦ (h i z).toReal) x) x := fun x hx ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact (HasFDerivAt.fun_sum fun i _ ↦ (Optimization.differentiableAt_toReal_of_isLegendre
      (hG_i i) (hL_i i) x ((mem_iInter.mp (hint_H ▸ hx)) i)).hasGradientAt.hasFDerivAt
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) hH_toReal)
  have hH_RS : IsRockafellarEssentiallySmooth H := by
    refine ⟨hint_H ▸ hinter, fun x hx ↦ (hH_grad x hx).differentiableAt, fun x hx u hu hlim ↦ ?_⟩
    have hx_not : x ∉ interior {z : E | H z ≠ ⊤} := by simpa [interior_interior] using hx.2
    rw [hint_H, mem_iInter] at hx_not; push Not at hx_not; obtain ⟨i₀, hi₀⟩ := hx_not
    have htend_i₀ := (((hG_i i₀).isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mp
      (hL_i i₀).isEssentiallySmooth).tendsto_norm_gradient_atTop
      ⟨closure_mono (fun z hz ↦ (mem_iInter.mp (hint_H ▸ hz)) i₀) hx.1,
        by simpa [interior_interior] using hi₀⟩ (fun k ↦ (mem_iInter.mp (hint_H ▸ hu k)) i₀) hlim
    obtain ⟨x₀, hx₀⟩ := hinter
    obtain ⟨r, hr_pos, hball⟩ := nhds_basis_closedBall.mem_iff.mp
      (isOpen_interior.mem_nhds (hint_H ▸ hx₀))
    have hball_i : ∀ i, closedBall x₀ r ⊆ interior {z : E | h i z ≠ ⊤} := fun i z hz ↦
      (mem_iInter.mp (hint_H ▸ hball hz)) i
    have hbd_M (i : Fin m) : ∃ M : ℝ, ∀ z ∈ closedBall x₀ r, (h i z).toReal ≤ M :=
      let ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
        ((TauCeti.convexOn_toReal (hG_i i).convex_epigraph
          (hG_i i).ne_bot).continuousOn_interior.mono (hball_i i))
      ⟨M, fun z hz ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)⟩
    choose M hM using hbd_M
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall x₀).mp hlim.cauchySeq.isBounded_range
    set R' : ℝ := max R 1; have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hu_norm (k : ℕ) : ‖u k - x₀‖ ≤ R' :=
      (dist_eq_norm (u k) x₀ ▸ mem_closedBall.mp (hR ⟨k, rfl⟩)).trans (le_max_left R 1)
    let g0 : Fin m → E := fun i ↦ gradient (fun z ↦ (h i z).toReal) x₀
    let C : Fin m → ℝ := fun i ↦ M i - (h i x₀).toReal + R' * ‖g0 i‖
    have hinner_ge (i : Fin m) (k : ℕ) : r * ‖gradient (fun z ↦ (h i z).toReal) (u k)‖ - C i ≤
        ⟪gradient (fun z ↦ (h i z).toReal) (u k), u k - x₀⟫_ℝ := by
      have huk_i : u k ∈ interior {z : E | h i z ≠ ⊤} := (mem_iInter.mp (hint_H ▸ hu k)) i
      have h1 := mul_norm_grad_sub_le_inner (hG_i i) (hL_i i) hr_pos (hball_i i) (hM i) huk_i
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
        ((Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre
          (hG_i i) (hL_i i) (mem_iInter.mp hx₀ i)).mpr rfl) (interior_subset huk_i)
      rw [innerₗ_apply_apply] at h2; dsimp only [C]
      linarith [(abs_le.mp (abs_real_inner_le_norm (u k - x₀) (g0 i))).1,
        mul_le_mul_of_nonneg_right (hu_norm k) (norm_nonneg (g0 i))]
    have hnorm_bound (k : ℕ) : (r * ‖gradient (fun z ↦ (h i₀ z).toReal) (u k)‖ + -∑ i, C i) / R' ≤
        ‖gradient (fun z ↦ (H z).toReal) (u k)‖ := by
      have hsum_inner : ∑ i, (r * ‖gradient (fun z ↦ (h i z).toReal) (u k)‖ - C i) ≤
          ⟪gradient (fun z ↦ (H z).toReal) (u k), u k - x₀⟫_ℝ := by
        rw [(hH_grad (u k) (hu k)).gradient, sum_inner]
        exact Finset.sum_le_sum fun i _ ↦ hinner_ge i k
      rw [Finset.sum_sub_distrib] at hsum_inner; rw [div_le_iff₀ hR'_pos]
      linarith [Finset.single_le_sum
          (f := fun i ↦ r * ‖gradient (fun z ↦ (h i z).toReal) (u k)‖)
          (fun i _ ↦ mul_nonneg hr_pos.le (norm_nonneg _)) (Finset.mem_univ i₀),
        (le_abs_self _).trans ((abs_real_inner_le_norm (gradient (fun z ↦ (H z).toReal) (u k))
          (u k - x₀)).trans (mul_le_mul_of_nonneg_left (hu_norm k) (norm_nonneg _)))]
    exact tendsto_atTop_mono hnorm_bound (((htend_i₀.const_mul_atTop hr_pos).atTop_add
      (tendsto_const_nhds (x := -∑ i, C i))).atTop_div_const hR'_pos)
  have hH_strict : StrictConvexOn ℝ (interior {x : E | H x ≠ ⊤}) (fun x ↦ (H x).toReal) := by
    have hconv_int : Convex ℝ (interior {x : E | H x ≠ ⊤}) :=
      (TauCeti.convex_setOf_ne_top hH_G.convex_epigraph).interior
    refine ⟨hconv_int, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩; dsimp only
    rw [hH_toReal x hx, hH_toReal y hy,
      hH_toReal (a • x + b • y) (hconv_int hx hy ha.le hb.le hab)]
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      simpa only [smul_eq_mul] using ((inGamma0_and_isLegendre_iff.mp (hh i)).2.2).2
        ((mem_iInter.mp (hint_H ▸ hx)) i) ((mem_iInter.mp (hint_H ▸ hy)) i) hxy ha hb hab
  have hH_L : IsLegendre H := (inGamma0_and_isLegendre_iff.mpr ⟨hH_G, hH_RS, hH_strict⟩).2
  refine ⟨⟨hH_G, hH_L⟩, ?_, Optimization.bregmanSymmetryCoeff_le_one hH_G hH_L⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · have hzero : ∀ i : Fin m, bregmanSymmetryCoeff (h i) = 0 := fun i ↦
      Optimization.bregmanSymmetryCoeff_of_subsingleton (h i)
    simp only [hzero, Finset.inf'_const,
      Optimization.bregmanSymmetryCoeff_of_subsingleton, le_refl]
  · rw [bregmanSymmetryCoeff_def]
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := exists_ne_mem_interior_effDom (hint_H ▸ hinter)
    refine le_csInf ⟨_, x₁, hx₁, x₂, hx₂, hxne, rfl⟩ ?_; rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    have hdiv_sum (u v : E) (hu : u ∈ interior {z | H z ≠ ⊤}) (hv : v ∈ interior {z | H z ≠ ⊤}) :
        erealBregmanDiv H u v = ∑ i, erealBregmanDiv (h i) u v := by
      rw [Optimization.erealBregmanDiv_eq_inner (hH_grad v hv).differentiableAt u, hH_toReal u hu,
        hH_toReal v hv, (hH_grad v hv).gradient, sum_inner, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Optimization.erealBregmanDiv_eq_inner
        (Optimization.differentiableAt_toReal_of_isLegendre (hG_i i) (hL_i i) v
          ((mem_iInter.mp (hint_H ▸ hv)) i)) u).symm
    rw [le_div_iff₀ (erealBregmanDiv_pos_of_isLegendre hH_G hH_L
        (interior_subset hy) hx hxy.symm), hdiv_sum x y hx hy, hdiv_sum y x hy hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := (mem_iInter.mp (hint_H ▸ hx)) i; have hyi := (mem_iInter.mp (hint_H ▸ hy)) i
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
      (Optimization.erealBregmanDiv_nonneg_of_isLegendre (hG_i i) (hL_i i)
        (interior_subset hyi) hxi)).trans
      (Optimization.bregmanSymmetryCoeff_mul_le (hG_i i) (hL_i i) hxi hyi)

end GeneralSymmetryLowerBound

/-! ### 4. Proposition 2.3 (`Symmetry when Separable`) -/

section SymmetryWhenSeparable

private noncomputable def update_euclideanSpace {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (j : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Function.update x.ofLp j t)

@[simp] private lemma update_euclideanSpace_apply_self {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (j : Fin m) (t : ℝ) : (update_euclideanSpace x j t) j = t := by simp [update_euclideanSpace]

@[simp] private lemma update_euclideanSpace_apply_ne {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    {i j : Fin m} (hij : i ≠ j) (t : ℝ) : (update_euclideanSpace x j t) i = x i := by
  simp [update_euclideanSpace, Function.update_of_ne hij]

private lemma inGamma0_separable_sum {m : ℕ} {h : Fin m → ℝ → EReal}
    (hh : ∀ i, InGamma0 (h i)) :
    InGamma0 (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i)) := by
  refine inGamma0_finset_sum Finset.univ (fun i (x : EuclideanSpace ℝ (Fin m)) ↦ h i (x i))
    (fun i _ ↦ ?_) (let ⟨z₀, hz₀⟩ := Classical.axiom_of_choice fun i ↦ (hh i).exists_ne_top
      ⟨WithLp.toLp 2 z₀, by simp [hz₀]⟩)
  refine ⟨⟨fun x ↦ (hh i).ne_bot (x i),
    let ⟨t₀, ht₀⟩ := (hh i).exists_ne_top; ⟨WithLp.toLp 2 (fun _ ↦ t₀), by simpa using ht₀⟩⟩,
    (hh i).lowerSemicontinuous.comp (EuclideanSpace.proj i).continuous,
    fun ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, PiLp.add_apply,
    PiLp.smul_apply] at h₁ h₂ ⊢
  simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
    (hh i).convex_epigraph (x := (x₁ i, r₁)) (y := (x₂ i, r₂)) h₁ h₂ ha hb hab

private lemma interior_effDom_separable_sum {m : ℕ} {h : Fin m → ℝ → EReal}
    (hh : ∀ i, InGamma0 (h i)) :
    interior {x : EuclideanSpace ℝ (Fin m) | (∑ i, h i (x i)) ≠ ⊤} =
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ interior {t : ℝ | h i t ≠ ⊤}} := by
  rw [show {x : EuclideanSpace ℝ (Fin m) | (∑ i, h i (x i)) ≠ ⊤} =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | h i (x i) ≠ ⊤} by
    simpa using setOf_finset_sum_ne_top Finset.univ
      (fun i (x : EuclideanSpace ℝ (Fin m)) ↦ h i (x i)) fun i _ x ↦ (hh i).ne_bot (x i),
    interior_iInter_of_finite]
  ext x; simp only [mem_iInter, mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
  rw [show {z : EuclideanSpace ℝ (Fin m) | h i (z i) ≠ ⊤} =
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph ⁻¹'
        Set.pi {i} (fun _ ↦ {t : ℝ | h i t ≠ ⊤}) by ext z; simp,
    ← (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.preimage_interior, mem_preimage,
    interior_pi_set (Set.finite_singleton i)]; simp

private lemma isEssentiallySmooth_separable_sum {m : ℕ} {h : Fin m → ℝ → EReal}
    (hh : ∀ i, InGamma0 (h i)) (hES : ∀ i, IsEssentiallySmooth (h i)) :
    IsEssentiallySmooth (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i)) := by
  rw [(inGamma0_separable_sum hh).isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential]
  intro x y₁ hy₁ y₂ hy₂
  have hmem (y : EuclideanSpace ℝ (Fin m))
      (hy : y ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ ∑ i, h i (z i)) x)
      (i : Fin m) : y i ∈ subdifferential (innerₗ ℝ) (h i) (x i) := by
    have hfx_top (j : Fin m) : h j (x j) ≠ ⊤ := fun htop ↦
      ((TauCeti.mem_subdifferential_iff _).mp hy).2.1 <| by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), htop]
        exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ _ fun k _ ↦ (hh k).ne_bot (x k))
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) (hh i).ne_bot
      (hfx_top i)).mpr fun t ht ↦ ?_
    let x' := update_euclideanSpace x i t
    have hx'_top (j : Fin m) : h j (x' j) ≠ ⊤ := by
      rcases eq_or_ne j i with rfl | hj <;> simp [x', *]
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin m))) hy
      (sum_ereal_ne_top Finset.univ (fun j ↦ h j (x' j)) fun j _ ↦ hx'_top j)
    rw [innerₗ_apply_apply, PiLp.inner_apply, sum_ereal_toReal Finset.univ _ (fun j _ ↦
        (hh j).ne_bot (x j)) (fun j _ ↦ hfx_top j), sum_ereal_toReal Finset.univ _ (fun j _ ↦
        (hh j).ne_bot (x' j)) (fun j _ ↦ hx'_top j),
      show (∑ j : Fin m, ⟪(x' - x) j, y j⟫_ℝ) = (t - x i) * y i by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_zero
          (fun j hj ↦ by simp [x', PiLp.sub_apply, Finset.ne_of_mem_erase hj]), add_zero]
        simp [x', PiLp.sub_apply, mul_comm],
      show ∑ j : Fin m, (h j (x' j)).toReal = (h i t).toReal +
          ∑ j ∈ Finset.univ.erase i, (h j (x j)).toReal by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [x', update_euclideanSpace_apply_self]
        exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ congrArg (fun z ↦ (h j z).toReal)
          (update_euclideanSpace_apply_ne x (Finset.ne_of_mem_erase hj) t)),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (h j (x j)).toReal) (Finset.mem_univ i)]
      at hineq
    rw [innerₗ_apply_apply, Real.inner_apply]; linarith
  ext i; exact (hES i).isAtMostSingleValued_subdifferential (x i) (hmem y₁ hy₁ i) (hmem y₂ hy₂ i)

private lemma fenchelConjugate_separable_sum {m : ℕ} {h : Fin m → ℝ → EReal}
    (hh : ∀ i, InGamma0 (h i)) (y : EuclideanSpace ℝ (Fin m)) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i)) y =
      ∑ i : Fin m, fenchelConjugate (innerₗ ℝ) (h i) (y i) := by
  let D : Fin m → Type := fun i ↦ {t : ℝ // h i t ≠ ⊤}
  have hD_ne : ∀ i, Nonempty (D i) := fun i ↦ let ⟨t, ht⟩ := (hh i).exists_ne_top; ⟨⟨t, ht⟩⟩
  have heq_f (i : Fin m) (yv : ℝ) : fenchelConjugate (innerₗ ℝ) (h i) yv =
      ⨆ u : D i, ((u.1 * yv - (h i u.1).toReal : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun u ↦ ?_)
    · rcases eq_or_ne (h i t) ⊤ with htop | hfin
      · simp [htop]
      · exact (le_of_eq (by rw [innerₗ_apply_apply, Real.inner_apply, EReal.coe_sub,
          EReal.coe_toReal hfin ((hh i).ne_bot t)])).trans (le_iSup (fun u : D i ↦
            ((u.1 * yv - (h i u.1).toReal : ℝ) : EReal)) ⟨t, hfin⟩)
    · exact (le_of_eq (by rw [innerₗ_apply_apply, Real.inner_apply, EReal.coe_sub,
        EReal.coe_toReal u.2 ((hh i).ne_bot u.1)])).trans (le_iSup
          (fun t : ℝ ↦ ((innerₗ ℝ t yv : ℝ) : EReal) - h i t) u.1)
  have hsum_iSup (s : Finset (Fin m)) (φ : ∀ i, D i → ℝ) :
      (∑ i ∈ s, ⨆ u : D i, (φ i u : EReal)) =
        ⨆ u : ∀ i, D i, ((∑ i ∈ s, φ i (u i) : ℝ) : EReal) := by
    classical
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, ih, ereal_iSup_add_iSup]
      refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun u ↦ ?_)
      · rw [show φ a p.1 + ∑ i ∈ t, φ i (p.2 i) =
            ∑ i ∈ Finset.cons a t ha, φ i (Function.update p.2 a p.1 i) by
          rw [Finset.sum_cons, Function.update_self]
          exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ (congrArg (φ i)
            (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) p.1 p.2)).symm)]
        exact le_iSup (fun w : ∀ i, D i ↦ ((∑ i ∈ Finset.cons a t ha, φ i (w i) : ℝ) : EReal)) _
      · rw [Finset.sum_cons]
        exact le_iSup (fun p : D a × (∀ i, D i) ↦
          ((φ a p.1 + ∑ i ∈ t, φ i (p.2 i) : ℝ) : EReal)) (u a, u)
  rw [Finset.sum_congr rfl fun i _ ↦ heq_f i (y i),
    hsum_iSup Finset.univ (fun i (u : D i) ↦ u.1 * y i - (h i u.1).toReal),
    TauCeti.fenchelConjugate_apply]
  have hle_pt (x : EuclideanSpace ℝ (Fin m)) (hx : ∀ i, h i (x i) ≠ ⊤) :
      ((innerₗ (EuclideanSpace ℝ (Fin m)) x y : ℝ) : EReal) - ∑ i, h i (x i) =
        ((∑ i : Fin m, (x i * y i - (h i (x i)).toReal) : ℝ) : EReal) := by
    rw [innerₗ_apply_apply, PiLp.inner_apply, ← EReal.coe_toReal (sum_ereal_ne_top _ _ fun i _ ↦
        hx i) (sum_ereal_ne_bot _ _ fun i _ ↦ (hh i).ne_bot (x i)), sum_ereal_toReal Finset.univ _
        (fun i _ ↦ (hh i).ne_bot (x i)) (fun i _ ↦ hx i), ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_sub_distrib]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun u ↦ ?_)
  · by_cases hx : ∀ i, h i (x i) ≠ ⊤
    · exact (hle_pt x hx).le.trans (le_iSup (fun u : ∀ i, D i ↦
        ((∑ i : Fin m, ((u i).1 * y i - (h i (u i).1).toReal) : ℝ) : EReal)) fun i ↦ ⟨x i, hx i⟩)
    · push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
      rw [(show (∑ i, h i (x i)) = ⊤ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
        exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ _ fun j _ ↦ (hh j).ne_bot (x j))),
        EReal.sub_top]; exact bot_le
  · exact (hle_pt (WithLp.toLp 2 fun i ↦ (u i).1) fun i ↦ (u i).2).symm.le.trans (le_iSup
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ((innerₗ (EuclideanSpace ℝ (Fin m)) x y : ℝ) : EReal) -
        ∑ i, h i (x i)) (WithLp.toLp 2 fun i ↦ (u i).1))

/-- **Proposition 2.3 (`Symmetry when Separable`)**: for a nonempty finite family of
one-dimensional Legendre functions `h i ∈ Γ₀(ℝ)`, the separable sum
`H x := ∑ i, h i (x i)` on `EuclideanSpace ℝ (Fin m)` is Legendre in `Γ₀` and has
`bregmanSymmetryCoeff H = min_i bregmanSymmetryCoeff (h i)`. -/
theorem symmetry_when_separable {m : ℕ} [NeZero m] {h : Fin m → ℝ → EReal}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i)) :
    (InGamma0 (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i)) ∧
      IsLegendre (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i))) ∧
    bregmanSymmetryCoeff (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i, h i (x i)) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ bregmanSymmetryCoeff (h i)) := by
  let H : EuclideanSpace ℝ (Fin m) → EReal := fun x ↦ ∑ i, h i (x i)
  have hG_i (i : Fin m) : InGamma0 (h i) := (hh i).1
  have hL_i (i : Fin m) : IsLegendre (h i) := (hh i).2
  have hH_G : InGamma0 H := inGamma0_separable_sum hG_i
  have hH_ES := isEssentiallySmooth_separable_sum hG_i fun i ↦ (hL_i i).isEssentiallySmooth
  have hH_L : IsLegendre H := ⟨hH_ES, by
    rw [VariationalAnalysis.isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_fenchelConjugate,
      funext (fenchelConjugate_separable_sum hG_i)]
    exact isEssentiallySmooth_separable_sum (fun i ↦ (hG_i i).fenchelConjugate)
      fun i ↦ (hL_i i).isEssentiallyStrictlyConvex⟩
  have hint_H := interior_effDom_separable_sum hG_i
  have hmem_coord {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ interior {z | H z ≠ ⊤}) :
      ∀ i, x i ∈ interior {t : ℝ | h i t ≠ ⊤} := by simpa [H, hint_H] using hx
  have hH_toReal (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ interior {z | H z ≠ ⊤}) :
      (H x).toReal = ∑ i, (h i (x i)).toReal := sum_ereal_toReal Finset.univ (fun i ↦ h i (x i))
    (fun i _ ↦ (hG_i i).ne_bot (x i)) fun i _ ↦ interior_subset (hmem_coord hx i)
  have hH_div (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ interior {z | H z ≠ ⊤})
      (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ interior {z | H z ≠ ⊤}) :
      erealBregmanDiv H x y = ∑ i, erealBregmanDiv (h i) (x i) (y i) := by
    have hH_fderiv : HasFDerivAt (fun z ↦ (H z).toReal)
        (∑ i, (fderiv ℝ (fun t : ℝ ↦ (h i t).toReal) (y i)).comp
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) y :=
      (HasFDerivAt.fun_sum fun i _ ↦ by
        simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
          (Optimization.differentiableAt_toReal_of_isLegendre (hG_i i) (hL_i i) (y i)
            (hmem_coord hy i)).hasFDerivAt.comp y
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt
        ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hy) hH_toReal)
    rw [erealBregmanDiv_def, hH_fderiv.bregmanDivergence_eq, hH_toReal x hx, hH_toReal y hy]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      PiLp.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [erealBregmanDiv_def, bregmanDivergence_def]
  refine ⟨⟨hH_G, hH_L⟩, le_antisymm ?_ ?_⟩
  · rw [Finset.le_inf'_iff]; intro j _
    obtain ⟨x₀, hx₀⟩ := hH_ES.nonempty_interior_effDom; have hx₀_i := hmem_coord hx₀
    rw [bregmanSymmetryCoeff_def]
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := exists_ne_mem_interior_effDom ⟨x₀ j, hx₀_i j⟩
    refine le_csInf ⟨_, a₀, ha₀, b₀, hb₀, hab₀, rfl⟩ ?_; rintro s ⟨a, ha, b, hb, hab, rfl⟩
    have hmem_upd (c : ℝ) (hc : c ∈ interior {t : ℝ | h j t ≠ ⊤}) :
        update_euclideanSpace x₀ j c ∈ interior {z : EuclideanSpace ℝ (Fin m) | H z ≠ ⊤} := by
      rw [show interior {z | H z ≠ ⊤} = _ from hint_H]
      intro i; by_cases hi : i = j <;> simp [hi, hc, hx₀_i]
    have hdiv_upd (u v : ℝ) (hu : u ∈ interior {t : ℝ | h j t ≠ ⊤})
        (hv : v ∈ interior {t : ℝ | h j t ≠ ⊤}) :
        erealBregmanDiv H (update_euclideanSpace x₀ j u) (update_euclideanSpace x₀ j v) =
          erealBregmanDiv (h j) u v := by
      rw [hH_div _ (hmem_upd u hu) _ (hmem_upd v hv),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_eq_zero fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]]; simp
    rw [← hdiv_upd a b ha hb, ← hdiv_upd b a hb ha]
    exact bregmanSymmetryCoeff_le_div hH_G hH_L (hmem_upd a ha) (hmem_upd b hb) fun heq ↦
      hab (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) heq)
  · rw [bregmanSymmetryCoeff_def]
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
      exists_ne_mem_interior_effDom hH_ES.nonempty_interior_effDom
    refine le_csInf ⟨_, x₁, hx₁, x₂, hx₂, hxne, rfl⟩ ?_; rintro s ⟨x, hx, y, hy, hxy, rfl⟩
    rw [le_div_iff₀ (erealBregmanDiv_pos_of_isLegendre hH_G hH_L
        (interior_subset hy) hx hxy.symm), hH_div x hx y hy, hH_div y hy x hx, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
      (Finset.inf'_le _ (Finset.mem_univ i)) (Optimization.erealBregmanDiv_nonneg_of_isLegendre
        (hG_i i) (hL_i i) (interior_subset (hmem_coord hy i)) (hmem_coord hx i))).trans
      (Optimization.bregmanSymmetryCoeff_mul_le (hG_i i) (hL_i i)
        (hmem_coord hx i) (hmem_coord hy i))

end SymmetryWhenSeparable

/-! ### 5. Bauschke–Bolte–Teboulle (2017) Proposition 2 -/

section NonOpenDomain

/-- **Bauschke–Bolte–Teboulle (2017) Proposition 2**: if `h ∈ Γ₀(E)` is Legendre on a
finite-dimensional real Hilbert space and `dom h` is not open, then
`bregmanSymmetryCoeff h = 0`. -/
theorem bregmanSymmetryCoeff_eq_zero_of_not_isOpen_effDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) (hnot : ¬ IsOpen {x : E | h x ≠ ⊤}) :
    bregmanSymmetryCoeff h = 0 := by
  obtain ⟨xbar, hxbar_dom, hxbar_not_int⟩ : ∃ xbar : E, h xbar ≠ ⊤ ∧
      xbar ∉ interior {x : E | h x ≠ ⊤} := by
    by_contra hall; push Not at hall
    exact hnot ((Set.Subset.antisymm interior_subset fun x hx ↦ hall x hx) ▸ isOpen_interior)
  obtain ⟨x₀, hx₀⟩ := hL.isEssentiallySmooth.nonempty_interior_effDom
  have hx₀_ne_xbar : x₀ ≠ xbar := fun h0 ↦ hxbar_not_int (h0 ▸ hx₀)
  obtain ⟨r, hr_pos, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((TauCeti.convexOn_toReal hG.convex_epigraph hG.ne_bot).continuousOn_interior.mono hball)
  have hM_le : ∀ z ∈ closedBall x₀ r, (h z).toReal ≤ M := fun z hz ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let t : ℕ → ℝ := fun k ↦ 1 - s k
  let x : ℕ → E := fun k ↦ xbar + s k • (x₀ - xbar)
  have hs_pos (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
  have hs_lt_one (k : ℕ) : s k < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hx_int (k : ℕ) : x k ∈ interior {z : E | h z ≠ ⊤} :=
    (TauCeti.convex_setOf_ne_top hG.convex_epigraph).add_smul_sub_mem_interior hxbar_dom hx₀
      ⟨hs_pos k, (hs_lt_one k).le⟩
  have hx_ne (k : ℕ) : x k ≠ x₀ := fun h0 ↦ by
    have hdiff : x k - x₀ = -t k • (x₀ - xbar) := by dsimp only [x, t]; module
    rw [h0, sub_self, eq_comm, smul_eq_zero] at hdiff
    rcases hdiff with ht0 | h0'
    · linarith [hs_lt_one k]
    · exact hx₀_ne_xbar (sub_eq_zero.mp h0')
  have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds))
  have hx_lim : Tendsto x atTop (𝓝 xbar) := by
    simpa [x] using (tendsto_const_nhds (x := xbar)).add (hs_tend.smul_const (x₀ - xbar))
  have hg_tend := ((hG.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mp
    hL.isEssentiallySmooth).tendsto_norm_gradient_atTop
    ⟨mem_closure_of_tendsto hx_lim (Eventually.of_forall hx_int),
      by simpa [interior_interior] using hxbar_not_int⟩ hx_int hx_lim
  set K : ℝ := erealBregmanDiv h xbar x₀
  have hK_pos : 0 < K := erealBregmanDiv_pos_of_isLegendre hG hL hxbar_dom hx₀ hx₀_ne_xbar.symm
  have hnum_le (k : ℕ) : erealBregmanDiv h (x k) x₀ ≤ K := by
    have hcomb := TauCeti.le_coe_of_convex_epigraph hG.convex_epigraph hxbar_dom
      (interior_subset hx₀) (sub_nonneg.mpr (hs_lt_one k).le) (hs_pos k).le (by ring)
    rw [show t k • xbar + s k • x₀ = x k by dsimp only [x, t]; module,
      ← EReal.coe_toReal (interior_subset (hx_int k)) (hG.ne_bot (x k)),
      EReal.coe_le_coe_iff] at hcomb
    have hdx₀ := Optimization.differentiableAt_toReal_of_isLegendre hG hL x₀ hx₀
    rw [Optimization.erealBregmanDiv_eq_inner hdx₀ (x k),
      show x k - x₀ = t k • (xbar - x₀) by dsimp only [x, t]; module, real_inner_smul_right]
    have hstep1 : (h (x k)).toReal - (h x₀).toReal -
        t k * ⟪gradient (fun z ↦ (h z).toReal) x₀, xbar - x₀⟫_ℝ ≤ t k * K := by
      dsimp only [K]; rw [Optimization.erealBregmanDiv_eq_inner hdx₀ xbar]
      nlinarith [show (h x₀).toReal = t k * (h x₀).toReal + s k * (h x₀).toReal by
        dsimp [t]; ring]
    exact hstep1.trans (mul_le_of_le_one_left hK_pos.le (by dsimp only [t]; linarith [hs_pos k]))
  have hden_ge (k : ℕ) : r * ‖gradient (fun z ↦ (h z).toReal) (x k)‖ + ((h x₀).toReal - M) ≤
      erealBregmanDiv h x₀ (x k) := by
    have hinner := mul_norm_grad_sub_le_inner hG hL hr_pos hball hM_le (hx_int k)
    rw [Optimization.erealBregmanDiv_eq_inner
      (Optimization.differentiableAt_toReal_of_isLegendre hG hL (x k) (hx_int k)) x₀,
      show x₀ - x k = -(x k - x₀) by abel, inner_neg_right]; linarith
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono hden_ge ((hg_tend.const_mul_atTop hr_pos).atTop_add
        (tendsto_const_nhds (x := (h x₀).toReal - M)))))
      fun k ↦ (bregmanSymmetryCoeff_le_div hG hL (hx_int k) hx₀ (hx_ne k)).trans
        (div_le_div_of_nonneg_right (hnum_le k) (erealBregmanDiv_pos_of_isLegendre hG hL
          (interior_subset hx₀) (hx_int k) (hx_ne k).symm).le))
    (Optimization.bregmanSymmetryCoeff_nonneg hG hL)

end NonOpenDomain

/-! ### 6. Legendre & Conjugate Building Blocks for Power Functions -/

section PowerBuildingBlocks

/-- Real-valued formula for `absPow p`: `(absPow p x).toReal = |x| ^ p`. -/
theorem toReal_absPow (p x : ℝ) : (absPow p x).toReal = |x| ^ p := by simp

/-- Real-valued formula for `lpNormPow n p`: `(lpNormPow n p x).toReal = ∑ i, |x i| ^ p`. -/
theorem toReal_lpNormPow (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lpNormPow n p x).toReal = ∑ i : Fin n, |x i| ^ p := by simp

/-- Real-valued formula for `l2NormPow n p`: `(l2NormPow n p x).toReal = ‖x‖ ^ p`. -/
theorem toReal_l2NormPow (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (l2NormPow n p x).toReal = ‖x‖ ^ p := by simp

/-- Derivative of `x ↦ |x| ^ p` for `1 < p`: `p * Real.sign x * |x| ^ (p - 1)`. -/
theorem hasDerivAt_absPow_toReal {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (absPow p z).toReal) (p * Real.sign x * |x| ^ (p - 1)) x := by
  simp only [toReal_absPow]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((Real.hasDerivAt_rpow_const (p := p) (x := -x) (Or.inl (neg_ne_zero.mpr hx.ne))).comp
      x (hasDerivAt_neg x)).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun z hz ↦ by simp [abs_of_neg hz])).congr_deriv ?_
    rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simpa [Real.norm_eq_abs, Real.sign_zero] using
      (hasFDerivAt_norm_rpow_zero (E := ℝ) hp).hasDerivAt
  · refine ((Real.hasDerivAt_rpow_const (p := p) (x := x) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ by
        simp [abs_of_pos hz])).congr_deriv ?_
    rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Explicit `deriv` formula for `(absPow p ·).toReal` (`1 < p`). -/
theorem deriv_absPow_toReal {p : ℝ} (hp : 1 < p) (x : ℝ) :
    deriv (fun z : ℝ ↦ (absPow p z).toReal) x = p * Real.sign x * |x| ^ (p - 1) :=
  (hasDerivAt_absPow_toReal hp x).deriv

/-- `HasGradientAt` formula for `(absPow p ·).toReal` (`1 < p`). -/
theorem hasGradientAt_absPow_toReal {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasGradientAt (fun z : ℝ ↦ (absPow p z).toReal) (p * Real.sign x * |x| ^ (p - 1)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasDerivAt_absPow_toReal hp x).hasFDerivAt using 1; ext; simp [smul_eq_mul, mul_comm]

/-- Explicit `gradient` formula for `(absPow p ·).toReal` (`1 < p`). -/
theorem gradient_absPow_toReal {p : ℝ} (hp : 1 < p) (x : ℝ) :
    gradient (fun z : ℝ ↦ (absPow p z).toReal) x = p * Real.sign x * |x| ^ (p - 1) :=
  (hasGradientAt_absPow_toReal hp x).gradient

private lemma strictMono_absPow_deriv {p : ℝ} (hp : 1 < p) :
    StrictMono (fun x : ℝ ↦ p * Real.sign x * |x| ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  intro x y hxy; dsimp only
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · have hlt := Real.rpow_lt_rpow (neg_pos.mpr hy).le (by linarith : -y < -x) hp1
    simp only [Real.sign_of_neg hx, Real.sign_of_neg hy, abs_of_neg hx, abs_of_neg hy]; nlinarith
  · have hneg : p * Real.sign x * |x| ^ (p - 1) < 0 := by
      rw [Real.sign_of_neg hx, abs_of_neg hx]
      nlinarith [Real.rpow_pos_of_pos (neg_pos.mpr hx) (p - 1)]
    have hsy : 0 ≤ Real.sign y := by
      rcases eq_or_lt_of_le hy with rfl | h <;> simp [Real.sign_of_pos, *]
    exact hneg.trans_le (mul_nonneg (mul_nonneg hp0.le hsy) (Real.rpow_nonneg (abs_nonneg y) _))
  · linarith
  · have hy_pos : 0 < y := by linarith
    have hlt := Real.rpow_lt_rpow hx hxy hp1
    rw [Real.sign_of_pos hy_pos, abs_of_pos hy_pos, abs_of_nonneg hx]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [Real.sign_zero, mul_zero, Real.zero_rpow hp1.ne'] at hlt ⊢; nlinarith
    · rw [Real.sign_of_pos hx_pos]; nlinarith

private lemma inGamma0_and_isLegendre_of_strictConvexOn_univ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → EReal} (hcoe : ∀ x : E, h x = ((h x).toReal : EReal))
    (hcont : Continuous (fun x : E ↦ (h x).toReal))
    (hstrict : StrictConvexOn ℝ Set.univ (fun x : E ↦ (h x).toReal))
    (hdiff : ∀ x : E, DifferentiableAt ℝ (fun z : E ↦ (h z).toReal) x) :
    InGamma0 h ∧ IsLegendre h := by
  have hG : InGamma0 h := ⟨⟨fun x ↦ hcoe x ▸ EReal.coe_ne_bot _, 0, hcoe 0 ▸ EReal.coe_ne_top _⟩,
    (show h = Real.toEReal ∘ fun x ↦ (h x).toReal from funext hcoe) ▸
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, by
    convert hstrict.convexOn.convex_epigraph using 1; ext ⟨z, r⟩
    simp only [mem_ofPred_eq, mem_univ, true_and]; rw [← EReal.coe_le_coe_iff, ← hcoe z]⟩
  have hdom : {z : E | h z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, hcoe z]; exact EReal.coe_ne_top _
  exact inGamma0_and_isLegendre_iff.mpr ⟨hG, ⟨by rw [hdom, interior_univ]; exact ⟨0, mem_univ 0⟩,
    fun x _ ↦ hdiff x, fun x hx ↦ absurd (by rwa [hdom, interior_univ, frontier_univ] at hx)
      (notMem_empty x)⟩, by simpa [hdom] using hstrict⟩

/-- For `1 < p`, `absPow p` belongs to `Γ₀(ℝ)` and is Legendre. -/
theorem inGamma0_and_isLegendre_absPow {p : ℝ} (hp : 1 < p) :
    InGamma0 (absPow p) ∧ IsLegendre (absPow p) := by
  have hstrict : StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ (absPow p z).toReal) := by
    rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hasDerivAt_absPow_toReal hp z).hasFDerivAt.hasFDerivWithinAt)]
    intro x _ y _ hxy
    simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hxy with hlt | hgt <;>
      [have := strictMono_absPow_deriv hp hlt;
        have := strictMono_absPow_deriv hp hgt] <;> nlinarith
  exact inGamma0_and_isLegendre_of_strictConvexOn_univ
    (fun z ↦ by rw [toReal_absPow, absPow_apply])
    (by simp only [toReal_absPow]; exact continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    hstrict fun z ↦ (hasDerivAt_absPow_toReal hp z).differentiableAt

/-- For `[NeZero n]` and `1 < p`, `lpNormPow n p` belongs to `Γ₀` and is Legendre. -/
theorem inGamma0_and_isLegendre_lpNormPow {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    InGamma0 (lpNormPow n p) ∧ IsLegendre (lpNormPow n p) := by
  rw [show lpNormPow n p = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, absPow p (x i) from
    funext fun x ↦ by simp only [lpNormPow_apply, absPow_apply]; exact coe_finset_sum _ _]
  exact (symmetry_when_separable (fun _ ↦ inGamma0_and_isLegendre_absPow hp)).1

/-- Gradient of `x ↦ ‖x‖ ^ p` at `x ≠ 0` (`p : ℝ`): `(p * ‖x‖ ^ (p - 2)) • x`. -/
theorem hasGradientAt_l2NormPow_toReal_of_ne_zero {n : ℕ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal)
      ((p * ‖x‖ ^ (p - 2)) • x) x := by
  simp only [toReal_l2NormPow]
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasFDerivAt_half_norm_sq x).const_smul (2 : ℝ) using 1; funext z; simp [smul_eq_mul]
  have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2) (x := ‖x‖ ^ 2)
    (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne')).comp_hasFDerivAt x hnorm_sq
  rw [show ((fun t : ℝ ↦ t ^ (p / 2)) ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
    fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p from funext fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero]] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]; convert hcomp using 1; ext v
  have hpow_eq : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring]
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, hpow_eq]; ring

/-- Gradient of `x ↦ ‖x‖ ^ p` at `0` (`1 < p`) is `0`. -/
theorem hasGradientAt_l2NormPow_toReal_zero {n : ℕ} {p : ℝ} (hp : 1 < p) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) 0 0 := by
  simp only [toReal_l2NormPow, hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_norm_rpow_zero hp

/-- Explicit `gradient` formula for `(l2NormPow n p ·).toReal` (`p : ℝ`) away from `0`. -/
theorem gradient_l2NormPow_toReal_of_ne_zero {n : ℕ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) x =
      (p * ‖x‖ ^ (p - 2)) • x :=
  (hasGradientAt_l2NormPow_toReal_of_ne_zero hx).gradient

/-- Explicit `gradient` formula for `(l2NormPow n p ·).toReal` (`1 < p`) at `0`. -/
theorem gradient_l2NormPow_toReal_zero {n : ℕ} {p : ℝ} (hp : 1 < p) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) 0 = 0 :=
  (hasGradientAt_l2NormPow_toReal_zero hp).gradient

/-- Unified `gradient` formula for `(l2NormPow n p ·).toReal` (`1 < p`): `(p * ‖x‖ ^ (p - 2)) • x`
at every point `x` (including `x = 0`). -/
theorem gradient_l2NormPow_toReal {n : ℕ} {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) x =
      (p * ‖x‖ ^ (p - 2)) • x := by
  by_cases hx : x = 0
  · subst hx; rw [gradient_l2NormPow_toReal_zero hp, smul_zero]
  · exact gradient_l2NormPow_toReal_of_ne_zero hx

/-- For any `n : ℕ` and `1 < p`, `l2NormPow n p` belongs to `Γ₀` and is Legendre. -/
theorem inGamma0_and_isLegendre_l2NormPow {n : ℕ} {p : ℝ} (hp : 1 < p) :
    InGamma0 (l2NormPow n p) ∧ IsLegendre (l2NormPow n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hstrict_abs : StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ |z| ^ p) := by
    simpa [toReal_absPow] using
      (inGamma0_and_isLegendre_iff.mp (inGamma0_and_isLegendre_absPow hp)).2.2
  have hstrict : StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [toReal_l2NormPow, smul_eq_mul]
    by_cases hnorm : ‖x‖ = ‖y‖
    · have hinner_lt : ⟪x, y⟫_ℝ < ‖x‖ ^ 2 := by
        have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
        rw [norm_sub_sq_real, ← hnorm] at hpos; linarith
      have hcomb_sq : ‖a • x + b • y‖ ^ 2 < ‖x‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, mul_pow, ← hnorm]
        nlinarith [mul_pos ha hb, hinner_lt, show (a ^ 2 + 2 * (a * b) + b ^ 2) * ‖x‖ ^ 2 =
          ‖x‖ ^ 2 by linear_combination ‖x‖ ^ 2 * (a + b + 1) * hab]
      have hrpow_lt := Real.rpow_lt_rpow (norm_nonneg _) (show ‖a • x + b • y‖ < ‖x‖ by
        nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x]) hp0
      nlinarith [show a * ‖x‖ ^ p + b * ‖y‖ ^ p = ‖x‖ ^ p by
        rw [hnorm]; linear_combination ‖y‖ ^ p * hab]
    · have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
      have hlt : (a * ‖x‖ + b * ‖y‖) ^ p < a * ‖x‖ ^ p + b * ‖y‖ ^ p := by
        simpa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y),
          abs_of_nonneg (add_nonneg (mul_nonneg ha.le (norm_nonneg x))
            (mul_nonneg hb.le (norm_nonneg y))), smul_eq_mul] using
          hstrict_abs.2 (mem_univ ‖x‖) (mem_univ ‖y‖) hnorm ha hb hab
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans_lt hlt
  refine inGamma0_and_isLegendre_of_strictConvexOn_univ
    (fun z ↦ by rw [toReal_l2NormPow, l2NormPow_apply])
    (by simp only [toReal_l2NormPow]; exact continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le)
    hstrict fun x ↦ ?_
  by_cases hx : x = 0 <;> [exact hx ▸ (hasGradientAt_l2NormPow_toReal_zero hp).differentiableAt;
    exact (hasGradientAt_l2NormPow_toReal_of_ne_zero hx).differentiableAt]

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr ⟨hp, by
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'; have hp0 : p ≠ 0 := by linarith
    field_simp; ring⟩

private lemma fenchelConjugate_norm_rpow_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p) :
    fenchelConjugate (innerₗ E) (fun x : E ↦ ((p⁻¹ : ℝ) : EReal) * ((‖x‖ ^ p : ℝ) : EReal)) =
      fun y : E ↦ (((p / (p - 1))⁻¹ : ℝ) : EReal) * ((‖y‖ ^ (p / (p - 1)) : ℝ) : EReal) := by
  set q : ℝ := p / (p - 1); have hpq := holderConjugate_of_one_lt hp
  have hq : 1 < q := hpq.symm.lt; have hpq_sum : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  funext y; refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hyoung := Real.young_inequality ‖x‖ ‖y‖ hpq
    rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y), div_eq_inv_mul,
      div_eq_inv_mul] at hyoung; linarith [real_inner_le_norm x y]
  · by_cases hy : y = 0
    · subst hy; refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ _) _ 0 0)
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    · have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy; set x : E := (‖y‖ ^ (q - 2)) • y
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ _) _ x y)
      rw [innerₗ_apply_apply, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hx_norm : ‖x‖ = ‖y‖ ^ (q - 1) := by
        dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy_norm.le _),
          ← Real.rpow_add_one hy_norm.ne']; ring_nf
      rw [show ⟪x, y⟫_ℝ = ‖y‖ ^ q by
          dsimp only [x]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
            ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_norm]; ring_nf,
        show ‖x‖ ^ p = ‖y‖ ^ q by
          rw [hx_norm, ← Real.rpow_mul hy_norm.le]; congr 1
          dsimp only [q]; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'; field_simp; ring]
      linarith [show p⁻¹ * ‖y‖ ^ q + q⁻¹ * ‖y‖ ^ q = ‖y‖ ^ q by rw [← add_mul, hpq_sum, one_mul]]

private lemma bregmanSymmetryCoeff_norm_rpow_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ} (hp : 1 < p)
    (hG : InGamma0 (fun x : E ↦ ((‖x‖ ^ p : ℝ) : EReal)))
    (hL : IsLegendre (fun x : E ↦ ((‖x‖ ^ p : ℝ) : EReal))) :
    bregmanSymmetryCoeff (fun x : E ↦ ((‖x‖ ^ p : ℝ) : EReal)) =
      bregmanSymmetryCoeff (fun x : E ↦ ((‖x‖ ^ (p / (p - 1)) : ℝ) : EReal)) := by
  have hp_inv : 0 < p⁻¹ := inv_pos.mpr (zero_lt_one.trans hp)
  have hq_inv : 0 < (p / (p - 1))⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans (holderConjugate_of_one_lt hp).symm.lt)
  obtain ⟨hpG', hpL'⟩ := inGamma0_and_isLegendre_smul_pos hG hL hp_inv
  rw [← bregmanSymmetryCoeff_smul_pos hp_inv, ← bregmanSymmetryCoeff_fenchelConjugate hpG' hpL',
    fenchelConjugate_norm_rpow_div hp, bregmanSymmetryCoeff_smul_pos hq_inv]

/-- Fenchel conjugate of `x ↦ p⁻¹ * |x|^p` (`p > 1`): `y ↦ q⁻¹ * |y|^q` (`q = p / (p - 1)`). -/
theorem fenchelConjugate_absPow_div {p : ℝ} (hp : 1 < p) :
    fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((p⁻¹ : ℝ) : EReal) * absPow p x) =
      fun y : ℝ ↦ (((p / (p - 1))⁻¹ : ℝ) : EReal) * absPow (p / (p - 1)) y := by
  simpa only [absPow_apply, Real.norm_eq_abs] using fenchelConjugate_norm_rpow_div (E := ℝ) hp

/-- Explicit `q = p / (p - 1)` equality variant of `fenchelConjugate_absPow_div`. -/
theorem fenchelConjugate_absPow_div_eq {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) :
    fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((p⁻¹ : ℝ) : EReal) * absPow p x) =
      fun y : ℝ ↦ ((q⁻¹ : ℝ) : EReal) * absPow q y := by
  subst hq; exact fenchelConjugate_absPow_div hp

/-- Symmetry coefficient conjugation invariance for 1D `p`-th powers (`p > 1`):
`bregmanSymmetryCoeff (absPow p) = bregmanSymmetryCoeff (absPow (p / (p - 1)))`. -/
theorem bregmanSymmetryCoeff_absPow_conj {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (absPow p) = bregmanSymmetryCoeff (absPow (p / (p - 1))) := by
  obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_absPow hp
  have heq (r : ℝ) : absPow r = fun x : ℝ ↦ ((‖x‖ ^ r : ℝ) : EReal) :=
    funext fun x ↦ by rw [absPow_apply, Real.norm_eq_abs]
  rw [heq p] at hG hL; rw [heq p, heq (p / (p - 1))]
  exact bregmanSymmetryCoeff_norm_rpow_conj hp hG hL

/-- Fenchel conjugate of `x ↦ p⁻¹ * ‖x‖^p` (`p > 1`) on `EuclideanSpace ℝ (Fin n)`:
`y ↦ q⁻¹ * ‖y‖^q` where `q = p / (p - 1)`. -/
theorem fenchelConjugate_l2NormPow_div {n : ℕ} {p : ℝ} (hp : 1 < p) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((p⁻¹ : ℝ) : EReal) * l2NormPow n p x) =
      fun y ↦ (((p / (p - 1))⁻¹ : ℝ) : EReal) * l2NormPow n (p / (p - 1)) y := by
  simpa only [l2NormPow_apply] using
    fenchelConjugate_norm_rpow_div (E := EuclideanSpace ℝ (Fin n)) hp

/-- Explicit `q = p / (p - 1)` equality variant of `fenchelConjugate_l2NormPow_div`. -/
theorem fenchelConjugate_l2NormPow_div_eq {n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((p⁻¹ : ℝ) : EReal) * l2NormPow n p x) =
      fun y ↦ ((q⁻¹ : ℝ) : EReal) * l2NormPow n q y := by
  subst hq; exact fenchelConjugate_l2NormPow_div hp

/-- Symmetry coefficient conjugation invariance for Euclidean `p`-th powers (`p > 1`):
`bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (l2NormPow n (p / (p - 1)))`. -/
theorem bregmanSymmetryCoeff_l2NormPow_conj {n : ℕ} {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (l2NormPow n (p / (p - 1))) := by
  obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_l2NormPow (n := n) hp
  have heq (r : ℝ) : l2NormPow n r = fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ r : ℝ) : EReal) :=
    funext fun x ↦ l2NormPow_apply n r x
  rw [heq p] at hG hL; rw [heq p, heq (p / (p - 1))]
  exact bregmanSymmetryCoeff_norm_rpow_conj hp hG hL

end PowerBuildingBlocks

end Papers.arxiv_2504_18296
