module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2512_08138.MirrorExamples
public import Papers.arxiv_2512_08138.MirrorMaps
public import Papers.arxiv_2512_08138.PolyhedralSeparation
public import Papers.arxiv_2512_08138.StrategicRobustness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Decomposable Kernels, Polyhedral Steepness, and Single-Domain Rates (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of decomposable regularizer kernels on `[0, ∞)`, boundary
derivative limits, the inverse-derivative rate function, canonical quadratic, entropic, and
negative square-root kernels, induced regularizers on compact polyhedral strategy sets, the
polyhedral relative-interior and steepness characterizations, pointedness / active-coordinate `ℓ¹`
norm control on `ker A`, and the unified steep/non-steep single-domain polyhedral convergence
rate engine (`thm:rate` and Robbins–Monro schedule remark) from Section 4.1 and Appendix C.2 of
Lotidis, Mertikopoulos, Bambos, and Blanchet, *Robust equilibria in continuous games: From
strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

* `Papers.«arxiv-2512.08138».DecomposableKernel`,
  `Papers.«arxiv-2512.08138».DecomposableKernel.rightSlope`,
  `Papers.«arxiv-2512.08138».DecomposableKernel.rateFun`: decomposable kernels on `[0, ∞)`,
  boundary derivative limits `θ'(0^+)`, and inverse-derivative rate functions.
* `Papers.«arxiv-2512.08138».quadraticKernel`, `Papers.«arxiv-2512.08138».entropicKernel`,
  `Papers.«arxiv-2512.08138».negTwoSqrtKernel`: canonical kernels with explicit `rightSlope` and
  `rateFun` formulas.
* `Papers.«arxiv-2512.08138».decomposableReg`,
  `Papers.«arxiv-2512.08138».DecomposableKernel.regularizer`,
  `Papers.«arxiv-2512.08138».mirrorMap_eq_of_eq`: induced polyhedral strongly convex regularizers
  and mirror-map agreement.
* `Papers.«arxiv-2512.08138».intrinsicInterior_polyhedralSetLp`,
  `Papers.«arxiv-2512.08138».DecomposableKernel.isSteep_regularizer_of_rightSlope_eq_bot`:
  polyhedral relative interior and steepness when `θ.rightSlope = ⊥`.
* `Papers.«arxiv-2512.08138».eq_zero_of_mulVec_eq_zero_of_activeCoords`,
  `Papers.«arxiv-2512.08138».rowSpace_sup_activeSpan_eq_top`,
  `Papers.«arxiv-2512.08138».exists_norm_le_sum_activeCoords_of_pointed`: pointedness and
  active-coordinate `ℓ¹` norm control on `ker A`.
* `Papers.«arxiv-2512.08138».exists_uniform_rateFun_of_polyhedral_drift_at`,
  `Papers.«arxiv-2512.08138».exists_norm_sub_le_rateFun_of_polyhedral_drift_at`,
  `Papers.«arxiv-2512.08138».exists_norm_sub_le_rateFun_of_polyhedral_drift`,
  `Papers.«arxiv-2512.08138».rateFun_bound_eventually_eq_of_rightSlope_ne_bot`,
  `Papers.«arxiv-2512.08138».eventually_mirrorMap_eq_of_polyhedral_drift_of_rightSlope_ne_bot`,
  `Papers.«arxiv-2512.08138».exists_uniform_rateFun_le_of_steep_growth`,
  `Papers.«arxiv-2512.08138».exists_rateFun_le_norm_sub_of_steep_growth`: single-polyhedron
  unified rate engine, non-steep finite-time identification, and steep two-sided lower bounds.

## Source correspondence

* `thm:rate` (`Body/Dynamic.tex:75-95`, `Appendix/App-Dynamic.tex:380-508`): `DecomposableKernel`,
  `DecomposableKernel.rightSlope`, `DecomposableKernel.rateFun`, `decomposableReg`,
  `DecomposableKernel.regularizer`,
  `DecomposableKernel.isSteep_regularizer_of_rightSlope_eq_bot`,
  `exists_norm_sub_le_rateFun_of_polyhedral_drift`,
  `eventually_mirrorMap_eq_of_polyhedral_drift_of_rightSlope_ne_bot`,
  `exists_rateFun_le_norm_sub_of_steep_growth`.
* `ex:euclidean`, `ex:logit`, and square-root regularizers (`Body/Prelims.tex:140-158`,
  `Body/Dynamic.tex:96-99,196-203`): `quadraticKernel`, `entropicKernel`, `negTwoSqrtKernel`.
* Robbins–Monro Remark (`Body/Dynamic.tex:101-105`):
  `exists_norm_sub_le_rateFun_of_polyhedral_drift_at`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset Metric Set
open scoped BigOperators Topology InnerProductSpace

/-! ### Section 1: Decomposable Kernels, Rate Functions, and Canonical Instances -/

section DecomposableKernels

/-- A decomposable regularizer kernel `θ : ℝ → ℝ` on `[0, ∞)`: continuous on `[0, ∞)`,
differentiable on `(0, ∞)` with continuous strictly increasing derivative `deriv θ.toFun`, and
strongly convex on every compact interval `[0, B]` (`B > 0`). -/
@[ext]
structure DecomposableKernel where
  /-- Underlying scalar kernel function `θ : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Continuity of `θ` on `[0, ∞)`. -/
  continuousOn : ContinuousOn toFun (Set.Ici 0)
  /-- Differentiability of `θ` on `(0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ toFun (Set.Ioi 0)
  /-- Continuity of `deriv θ` on `(0, ∞)`. -/
  continuousOn_deriv : ContinuousOn (deriv toFun) (Set.Ioi 0)
  /-- Strict monotonicity of `deriv θ` on `(0, ∞)`. -/
  strictMonoOn_deriv : StrictMonoOn (deriv toFun) (Set.Ioi 0)
  /-- Positive strong-convexity modulus on every compact interval `[0, B]` (`B > 0`). -/
  strongConvexOn_Icc : ∀ B > 0, ∃ μ > 0, StrongConvexOn (Set.Icc 0 B) μ toFun

/-- Function coercion evaluating a `DecomposableKernel` at `t : ℝ`. -/
instance instCoeFunDecomposableKernel : CoeFun DecomposableKernel (fun _ ↦ ℝ → ℝ) where
  coe := DecomposableKernel.toFun

namespace DecomposableKernel

/-- Coercion of `DecomposableKernel.mk` evaluates to `f`. -/
@[simp]
theorem coe_mk (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0))
    (hd : DifferentiableOn ℝ f (Set.Ioi 0)) (hcd : ContinuousOn (deriv f) (Set.Ioi 0))
    (hsd : StrictMonoOn (deriv f) (Set.Ioi 0))
    (hsc : ∀ B > 0, ∃ μ > 0, StrongConvexOn (Set.Icc 0 B) μ f) :
    ((DecomposableKernel.mk f hc hd hcd hsd hsc : DecomposableKernel) : ℝ → ℝ) = f := by
  rfl

/-- Exact derivative of `θ` at any strictly positive `t > 0`. -/
theorem hasDerivAt (θ : DecomposableKernel) {t : ℝ} (ht : 0 < t) :
    HasDerivAt θ.toFun (deriv θ.toFun t) t :=
  (θ.differentiableOn.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt

/-- Right-hand boundary derivative `θ'(0^+) = inf_{t > 0} θ'(t)` in `EReal`. -/
noncomputable def rightSlope (θ : DecomposableKernel) : EReal :=
  sInf ((fun t : ℝ ↦ ((deriv θ.toFun t : ℝ) : EReal)) '' Set.Ioi 0)

/-- Definitional unfolding of `DecomposableKernel.rightSlope`. -/
theorem rightSlope_def (θ : DecomposableKernel) :
    θ.rightSlope = sInf ((fun t : ℝ ↦ ((deriv θ.toFun t : ℝ) : EReal)) '' Set.Ioi 0) := by
  rfl

/-- Strict monotonicity of `deriv θ` forces `deriv θ t → θ.rightSlope` in `EReal` as `t → 0^+`. -/
theorem tendsto_deriv_nhdsGT_zero (θ : DecomposableKernel) :
    Filter.Tendsto (fun t : ℝ ↦ ((deriv θ.toFun t : ℝ) : EReal)) (𝓝[>] 0) (𝓝 θ.rightSlope) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact ha.trans_le (sInf_le ⟨t, ht, rfl⟩)
  · rw [rightSlope_def, gt_iff_lt, sInf_lt_iff] at hb
    rcases hb with ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (EReal.coe_le_coe_iff.mpr (θ.strictMonoOn_deriv ht.1 ht₀ ht.2).le).trans_lt hlt

/-- For every `t > 0`, `θ.rightSlope` is strictly below `deriv θ t`. -/
theorem rightSlope_lt_deriv (θ : DecomposableKernel) {t : ℝ} (ht : 0 < t) :
    θ.rightSlope < ((deriv θ.toFun t : ℝ) : EReal) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hle : θ.rightSlope ≤ ((deriv θ.toFun (t / 2) : ℝ) : EReal) :=
    sInf_le ⟨t / 2, ht2, rfl⟩
  exact hle.trans_lt
    (EReal.coe_lt_coe_iff.mpr (θ.strictMonoOn_deriv ht2 ht (half_lt_self ht)))

/-- Rate function `rateFun θ z` returning `(θ')⁻¹(z)` when `z` lies in the range of `deriv θ` on
`(0, ∞)`, and `0` otherwise (in particular whenever `z ≤ θ.rightSlope`). -/
noncomputable def rateFun (θ : DecomposableKernel) (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ x : ℝ, 0 < x ∧ deriv θ.toFun x = z then Classical.choose h else 0

/-- Definitional unfolding of `DecomposableKernel.rateFun`. -/
theorem rateFun_def (θ : DecomposableKernel) (z : ℝ) :
    θ.rateFun z =
      @dite ℝ (∃ x : ℝ, 0 < x ∧ deriv θ.toFun x = z) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  rfl

/-- `θ.rateFun z` is always nonnegative. -/
theorem rateFun_nonneg (θ : DecomposableKernel) (z : ℝ) : 0 ≤ θ.rateFun z := by
  classical
  rw [rateFun_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1.le
  · exact le_rfl

/-- Whenever `(z : EReal) ≤ θ.rightSlope`, `θ.rateFun z = 0`. -/
theorem rateFun_of_le_rightSlope (θ : DecomposableKernel) {z : ℝ}
    (hz : (z : EReal) ≤ θ.rightSlope) : θ.rateFun z = 0 := by
  classical
  rw [rateFun_def]
  refine dite_eq_right_iff.mpr fun h ↦ False.elim ?_
  rcases h with ⟨x, hx, rfl⟩
  exact (θ.rightSlope_lt_deriv hx).not_ge hz

/-- Left inverse identity: `θ.rateFun (deriv θ x) = x` for every `x > 0`. -/
@[simp]
theorem rateFun_deriv (θ : DecomposableKernel) {x : ℝ} (hx : 0 < x) :
    θ.rateFun (deriv θ.toFun x) = x := by
  rw [rateFun_def]
  have h : ∃ u : ℝ, 0 < u ∧ deriv θ.toFun u = deriv θ.toFun x := ⟨x, hx, rfl⟩
  rw [dite_eq_left h]
  exact θ.strictMonoOn_deriv.injOn (Classical.choose_spec h).1 hx (Classical.choose_spec h).2

/-- Right inverse characterization on `(θ.rightSlope, deriv θ B]` for `B > 0`. -/
theorem deriv_rateFun_eq (θ : DecomposableKernel) {B z : ℝ} (hB : 0 < B)
    (hlo : θ.rightSlope < (z : EReal)) (hhi : z ≤ deriv θ.toFun B) :
    0 < θ.rateFun z ∧ θ.rateFun z ≤ B ∧ deriv θ.toFun (θ.rateFun z) = z := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [θ.rateFun_deriv hB]; exact ⟨hB, le_rfl, rfl⟩
  · rw [rightSlope_def, sInf_lt_iff] at hlo
    rcases hlo with ⟨_, ⟨a, ha, rfl⟩, haz⟩
    rw [EReal.coe_lt_coe_iff] at haz
    have haB : a < B := by
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot with rfl | hBa
      · linarith
      · linarith [θ.strictMonoOn_deriv hB ha hBa]
    have hcont : ContinuousOn (deriv θ.toFun) (Set.Icc a B) :=
      θ.continuousOn_deriv.mono fun t ht ↦ lt_of_lt_of_le ha ht.1
    obtain ⟨x, hx, hxz⟩ := intermediate_value_Ioo haB.le hcont ⟨haz, hlt⟩
    have hx_pos : 0 < x := ha.trans hx.1
    have hrate_eq : θ.rateFun z = x := by rw [← hxz, θ.rateFun_deriv hx_pos]
    rw [hrate_eq]
    exact ⟨hx_pos, hx.2.le, hxz⟩

/-- Lower-bound inversion: if `0 < x` and `z ≤ deriv θ x`, then `θ.rateFun z ≤ x`. -/
theorem rateFun_le_of_le_deriv (θ : DecomposableKernel) {x z : ℝ} (hx : 0 < x)
    (hz : z ≤ deriv θ.toFun x) : θ.rateFun z ≤ x := by
  rcases le_or_gt (z : EReal) θ.rightSlope with hlo | hlo
  · rw [θ.rateFun_of_le_rightSlope hlo]; exact hx.le
  · exact (θ.deriv_rateFun_eq hx hlo hz).2.1

/-- Upper-bound inversion: if `0 < x`, `deriv θ x ≤ z`, and `z ≤ deriv θ B` (`B > 0`), then
`x ≤ θ.rateFun z`. -/
theorem le_rateFun_of_deriv_le (θ : DecomposableKernel) {B x z : ℝ} (hB : 0 < B) (hx : 0 < x)
    (hz : deriv θ.toFun x ≤ z) (hhi : z ≤ deriv θ.toFun B) : x ≤ θ.rateFun z := by
  have hlo : θ.rightSlope < (z : EReal) :=
    (θ.rightSlope_lt_deriv hx).trans_le (EReal.coe_le_coe_iff.mpr hz)
  have hdr := θ.deriv_rateFun_eq hB hlo hhi
  by_contra hlt; push Not at hlt
  linarith [θ.strictMonoOn_deriv hdr.1 hx hlt, hdr.2.2]

/-- Monotonicity of `θ.rateFun` on `(-∞, deriv θ B]` for any `B > 0`. -/
theorem rateFun_monoOn (θ : DecomposableKernel) {B : ℝ} (hB : 0 < B) :
    MonotoneOn θ.rateFun (Set.Iic (deriv θ.toFun B)) := by
  intro z₁ hz₁ z₂ hz₂ hle
  rcases le_or_gt (z₁ : EReal) θ.rightSlope with hlo₁ | hlo₁
  · rw [θ.rateFun_of_le_rightSlope hlo₁]; exact θ.rateFun_nonneg z₂
  · have h₁ := θ.deriv_rateFun_eq hB hlo₁ hz₁
    have h₂ := θ.deriv_rateFun_eq hB (hlo₁.trans_le (EReal.coe_le_coe_iff.mpr hle)) hz₂
    by_contra hgt; push Not at hgt
    linarith [θ.strictMonoOn_deriv h₂.1 h₁.1 hgt, h₁.2.2, h₂.2.2]

end DecomposableKernel

/-- Sum-decomposable regularizer functional `x ↦ ∑ j : Fin d, θ (x j)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def decomposableReg (θ : DecomposableKernel) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, θ (x j)

/-- Definitional unfolding of `decomposableReg`. -/
theorem decomposableReg_def (θ : DecomposableKernel) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    decomposableReg θ d x = ∑ j : Fin d, θ (x j) := by rfl

/-- Simp evaluation of `decomposableReg`. -/
@[simp]
theorem decomposableReg_apply (θ : DecomposableKernel) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    decomposableReg θ d x = ∑ j : Fin d, θ (x j) := by rfl

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {d : ℕ} {s : Set α}
    {f : Fin d → α → ℝ} (hf : ∀ j : Fin d, ContinuousOn (f j) s) :
    ContinuousOn (fun x ↦ ∑ j : Fin d, f j x) s := by
  induction d with
  | zero => simpa using continuousOn_const
  | succ d ih => simpa [Fin.sum_univ_succ] using (hf 0).fun_add (ih fun j ↦ hf j.succ)

private lemma convexOn_sum_fin {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {d : ℕ} {f : Fin d → E → ℝ} (hf : ∀ j : Fin d, ConvexOn ℝ s (f j)) :
    ConvexOn ℝ s (fun x ↦ ∑ j : Fin d, f j x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc ∑ j : Fin d, f j (a • x + b • y)
      ≤ ∑ j : Fin d, (a * f j x + b * f j y) :=
        Finset.sum_le_sum fun j _ ↦ by simpa [smul_eq_mul] using (hf j).2 hx hy ha hb hab
    _ = a • ∑ j : Fin d, f j x + b • ∑ j : Fin d, f j y := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]

/-- A `DecomposableKernel` induces a `Regularizer` on every nonempty compact standard-form
polyhedron `polyhedralSetLp A b`. -/
noncomputable def DecomposableKernel.regularizer (θ : DecomposableKernel) {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hne : (polyhedralSetLp A b).Nonempty) (hcomp : IsCompact (polyhedralSetLp A b)) :
    Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b) :=
  let hbd : ∃ R : ℝ, ∀ x ∈ polyhedralSetLp A b, ‖x‖ ≤ R := hcomp.isBounded.exists_norm_le
  let B : ℝ := max 1 hbd.choose
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left 1 _)
  let hsc := θ.strongConvexOn_Icc B hB
  { toFun := decomposableReg θ d
    modulus := hsc.choose
    modulus_pos := hsc.choose_spec.1
    nonempty := hne
    isCompact := hcomp
    continuousOn := continuousOn_sum_fin fun j ↦ θ.continuousOn.comp
      (PiLp.continuous_apply 2 _ j).continuousOn fun x hx ↦
        ((mem_polyhedralSetLp_iff A b x).mp hx).2 j
    strongConvexOn := by
      rw [strongConvexOn_iff_convex]
      have hconv_X : Convex ℝ (polyhedralSetLp A b) := convex_polyhedralSetLp A b
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
          decomposableReg θ d x - hsc.choose / 2 * ‖x‖ ^ 2) =
          fun x ↦ ∑ j : Fin d, (θ (x j) - hsc.choose / 2 * ‖x j‖ ^ 2) := by
        ext x
        rw [decomposableReg_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [heq]; refine convexOn_sum_fin hconv_X fun j ↦ ?_
      let proj : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (LinearMap.proj j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap
      refine ((strongConvexOn_iff_convex.mp hsc.choose_spec.2).comp_linearMap proj).subset
        (fun x hx ↦ ⟨((mem_polyhedralSetLp_iff A b x).mp hx).2 j, ?_⟩) hconv_X
      have hxj := (le_abs_self (x j)).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
      exact hxj.trans ((hbd.choose_spec x hx).trans (le_max_right 1 _)) }

/-- Evaluation of `θ.regularizer A b hne hcomp`. -/
@[simp]
theorem DecomposableKernel.regularizer_apply (θ : DecomposableKernel) {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hne : (polyhedralSetLp A b).Nonempty) (hcomp : IsCompact (polyhedralSetLp A b))
    (x : EuclideanSpace ℝ (Fin d)) :
    θ.regularizer A b hne hcomp x = ∑ j : Fin d, θ (x j) := by rfl

private lemma strongConvexOn_Icc_of_deriv2_ge {B μ : ℝ} {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 B))
    (hf_deriv : ∀ t ∈ Set.Ioo 0 B, HasDerivAt f (f' t) t)
    (hf_deriv2 : ∀ t ∈ Set.Ioo 0 B, HasDerivAt f' (f'' t) t)
    (hge : ∀ t ∈ Set.Ioo 0 B, μ ≤ f'' t) : StrongConvexOn (Set.Icc 0 B) μ f := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun t : ℝ ↦ f t - μ / 2 * ‖t‖ ^ 2) = fun t ↦ f t - (μ / 2) * t ^ 2 := by
    ext t; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]; set g : ℝ → ℝ := fun t ↦ f t - (μ / 2) * t ^ 2
  have hg_deriv : ∀ t ∈ Set.Ioo 0 B, HasDerivAt g (f' t - μ * t) t := fun t ht ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ (μ / 2) * s ^ 2) (μ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (μ / 2) using 1; ring
    exact (hf_deriv t ht).sub hpow
  have hg_deriv2 : ∀ t ∈ Set.Ioo 0 B, HasDerivAt (deriv g) (f'' t - μ) t := fun t ht ↦
    ((hf_deriv2 t ht).sub (by simpa using (hasDerivAt_id t).const_mul μ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hg_deriv s hs).deriv)
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 B)
    (hf_cont.sub (continuous_const.mul (continuous_pow 2)).continuousOn)
    (by
      rw [interior_Icc]
      exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      exact fun t ht ↦ (hg_deriv2 t ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; change 0 ≤ deriv (deriv g) t; rw [(hg_deriv2 t ht).deriv]
      linarith [hge t ht]

private lemma deriv_half_sq : deriv (fun t : ℝ ↦ t ^ 2 / 2) = fun t ↦ t := funext fun t ↦
  (by simpa using (hasDerivAt_pow 2 t).div_const 2 :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).deriv

/-- Canonical quadratic kernel `t ↦ t ^ 2 / 2`. -/
noncomputable def quadraticKernel : DecomposableKernel where
  toFun t := t ^ 2 / 2
  continuousOn := ((continuous_pow 2).div_const 2).continuousOn
  differentiableOn := ((differentiable_pow 2).div_const 2).differentiableOn
  continuousOn_deriv := by rw [deriv_half_sq]; exact continuous_id.continuousOn
  strictMonoOn_deriv := by rw [deriv_half_sq]; exact strictMono_id.strictMonoOn _
  strongConvexOn_Icc B _ := ⟨1, zero_lt_one, by
    have heq : (fun t : ℝ ↦ t ^ 2 / 2) = euclideanReg :=
      funext fun t ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact strongConvexOn_euclideanReg (convex_Icc 0 B)⟩

/-- Evaluation of `quadraticKernel`. -/
@[simp] theorem quadraticKernel_apply (t : ℝ) : quadraticKernel t = t ^ 2 / 2 := by rfl

/-- Derivative formula `deriv quadraticKernel.toFun t = t`. -/
@[simp] theorem deriv_quadraticKernel (t : ℝ) : deriv quadraticKernel.toFun t = t :=
  congrFun deriv_half_sq t

/-- Boundary derivative of `quadraticKernel`: `quadraticKernel.rightSlope = 0`. -/
@[simp] theorem rightSlope_quadraticKernel : quadraticKernel.rightSlope = 0 := by
  rw [DecomposableKernel.rightSlope_def]
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_) (le_sInf ?_)
  · have hr0 : 0 < r := EReal.coe_lt_coe_iff.mp (by simpa using hr)
    have hle := sInf_le (s := (fun t : ℝ ↦ ((deriv quadraticKernel.toFun t : ℝ) : EReal)) ''
      Set.Ioi 0) ⟨r / 2, half_pos hr0, rfl⟩
    dsimp only at hle; rw [deriv_quadraticKernel] at hle
    exact hle.trans (EReal.coe_le_coe_iff.mpr (half_lt_self hr0).le)
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only; rw [deriv_quadraticKernel]; exact EReal.coe_nonneg.mpr ht.le

/-- Explicit rate function formula `quadraticKernel.rateFun z = max z 0`. -/
@[simp] theorem rateFun_quadraticKernel (z : ℝ) : quadraticKernel.rateFun z = max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [quadraticKernel.rateFun_of_le_rightSlope (by simpa using EReal.coe_le_coe_iff.mpr hz),
      max_eq_right hz]
  · have heq := quadraticKernel.rateFun_deriv hz; rw [deriv_quadraticKernel] at heq
    rw [heq, max_eq_left hz.le]

/-- Canonical entropic kernel `t ↦ t * Real.log t`. -/
noncomputable def entropicKernel : DecomposableKernel where
  toFun t := t * Real.log t
  continuousOn := Real.continuous_mul_log.continuousOn
  differentiableOn t ht :=
    (Real.hasDerivAt_mul_log (Set.mem_Ioi.mp ht).ne').differentiableAt.differentiableWithinAt
  continuousOn_deriv := ContinuousOn.congr (f := fun t : ℝ ↦ Real.log t + 1)
    ((Real.continuousOn_log.mono fun _ ht ↦ (Set.mem_Ioi.mp ht).ne').add continuousOn_const)
    fun _ ht ↦ (Real.hasDerivAt_mul_log (Set.mem_Ioi.mp ht).ne').deriv
  strictMonoOn_deriv s hs t ht hst := by
    have hs0 : 0 < s := Set.mem_Ioi.mp hs; have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [(Real.hasDerivAt_mul_log hs0.ne').deriv, (Real.hasDerivAt_mul_log ht0.ne').deriv]
    linarith [Real.log_lt_log hs0 hst]
  strongConvexOn_Icc B hB := ⟨1 / B, div_pos zero_lt_one hB, strongConvexOn_Icc_of_deriv2_ge
    Real.continuous_mul_log.continuousOn (fun t ht ↦ Real.hasDerivAt_mul_log ht.1.ne')
    (fun t ht ↦ (Real.hasDerivAt_log ht.1.ne').add_const 1)
    fun t ht ↦ by rw [one_div]; exact inv_anti₀ ht.1 ht.2.le⟩

/-- Evaluation of `entropicKernel`. -/
@[simp] theorem entropicKernel_apply (t : ℝ) : entropicKernel t = t * Real.log t := by rfl

/-- Derivative formula `deriv entropicKernel.toFun t = Real.log t + 1` for `t > 0`. -/
@[simp] theorem deriv_entropicKernel {t : ℝ} (ht : 0 < t) :
    deriv entropicKernel.toFun t = Real.log t + 1 := (Real.hasDerivAt_mul_log ht.ne').deriv

/-- Boundary derivative of `entropicKernel`: `entropicKernel.rightSlope = ⊥`. -/
@[simp] theorem rightSlope_entropicKernel : entropicKernel.rightSlope = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]; intro y
  have ht : 0 < Real.exp (y - 2) := Real.exp_pos _
  have hle : entropicKernel.rightSlope ≤
      ((deriv entropicKernel.toFun (Real.exp (y - 2)) : ℝ) : EReal) :=
    sInf_le ⟨Real.exp (y - 2), ht, rfl⟩
  rw [deriv_entropicKernel ht, Real.log_exp] at hle
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- Explicit rate function formula `entropicKernel.rateFun z = Real.exp (z - 1)`. -/
@[simp] theorem rateFun_entropicKernel (z : ℝ) : entropicKernel.rateFun z = Real.exp (z - 1) := by
  have hx : 0 < Real.exp (z - 1) := Real.exp_pos _
  have heq := entropicKernel.rateFun_deriv hx
  rwa [deriv_entropicKernel hx, Real.log_exp, sub_add_cancel] at heq

private lemma hasDerivAt_negTwoSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -2 * Real.sqrt s) (-(Real.sqrt t)⁻¹) t := by
  convert (Real.hasDerivAt_sqrt ht.ne').const_mul (-2 : ℝ) using 1; rw [one_div, mul_inv]; ring

/-- Canonical negative square-root kernel `t ↦ -2 * Real.sqrt t`. -/
noncomputable def negTwoSqrtKernel : DecomposableKernel where
  toFun t := -2 * Real.sqrt t
  continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  differentiableOn t ht :=
    (hasDerivAt_negTwoSqrt (Set.mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
  continuousOn_deriv := ContinuousOn.congr (Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦
    (Real.sqrt_pos.mpr (Set.mem_Ioi.mp ht)).ne').neg
    fun t ht ↦ (hasDerivAt_negTwoSqrt (Set.mem_Ioi.mp ht)).deriv
  strictMonoOn_deriv s hs t ht hst := by
    have hs0 : 0 < s := Set.mem_Ioi.mp hs; have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [(hasDerivAt_negTwoSqrt hs0).deriv, (hasDerivAt_negTwoSqrt ht0).deriv, neg_lt_neg_iff]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hs0) (Real.sqrt_lt_sqrt hs0.le hst)
  strongConvexOn_Icc B hB := by
    let μ : ℝ := (1 / 2 : ℝ) * B ^ (-3 / 2 : ℝ)
    refine ⟨μ, by positivity, strongConvexOn_Icc_of_deriv2_ge
      (f' := fun t ↦ -(Real.sqrt t)⁻¹) (f'' := fun t ↦ (2 * t * Real.sqrt t)⁻¹)
      (continuous_const.mul Real.continuous_sqrt).continuousOn
      (fun t ht ↦ hasDerivAt_negTwoSqrt ht.1)
      (fun t ht ↦ by
        convert ((Real.hasDerivAt_sqrt ht.1.ne').inv (Real.sqrt_pos.mpr ht.1).ne').neg using 1
        rw [Real.sq_sqrt ht.1.le]; field_simp)
      fun t ht ↦ ?_⟩
    have hrpow : B ^ (-3 / 2 : ℝ) = (B * Real.sqrt B)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hB.le,
        Real.rpow_add hB, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hμ_eq : μ = (2 * B * Real.sqrt B)⁻¹ := by dsimp only [μ]; rw [hrpow]; ring
    rw [hμ_eq]
    exact inv_anti₀ (mul_pos (mul_pos two_pos ht.1) (Real.sqrt_pos.mpr ht.1))
      (mul_le_mul (by linarith [ht.2]) (Real.sqrt_le_sqrt ht.2.le)
        (Real.sqrt_nonneg t) (by linarith))

/-- Evaluation of `negTwoSqrtKernel`. -/
@[simp] theorem negTwoSqrtKernel_apply (t : ℝ) : negTwoSqrtKernel t = -2 * Real.sqrt t := by rfl

/-- Derivative formula `deriv negTwoSqrtKernel.toFun t = -(Real.sqrt t)⁻¹` for `t > 0`. -/
@[simp] theorem deriv_negTwoSqrtKernel {t : ℝ} (ht : 0 < t) :
    deriv negTwoSqrtKernel.toFun t = -(Real.sqrt t)⁻¹ := (hasDerivAt_negTwoSqrt ht).deriv

/-- Boundary derivative of `negTwoSqrtKernel`: `negTwoSqrtKernel.rightSlope = ⊥`. -/
@[simp] theorem rightSlope_negTwoSqrtKernel : negTwoSqrtKernel.rightSlope = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]; intro y
  let m : ℝ := max 1 (-y + 1); have hm : 0 < m := zero_lt_one.trans_le (le_max_left 1 _)
  have ht : 0 < m⁻¹ ^ 2 := pow_pos (inv_pos.mpr hm) 2
  have hle :
      negTwoSqrtKernel.rightSlope ≤ ((deriv negTwoSqrtKernel.toFun (m⁻¹ ^ 2) : ℝ) : EReal) :=
    sInf_le ⟨m⁻¹ ^ 2, ht, rfl⟩
  rw [deriv_negTwoSqrtKernel ht, Real.sqrt_sq (inv_pos.mpr hm).le, inv_inv] at hle
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [le_max_right (1 : ℝ) (-y + 1)]))

/-- Explicit rate function formula `negTwoSqrtKernel.rateFun z = (-z) ^ (-2 : ℝ)` for `z < 0`. -/
theorem rateFun_negTwoSqrtKernel {z : ℝ} (hz : z < 0) :
    negTwoSqrtKernel.rateFun z = (-z) ^ (-2 : ℝ) := by
  have hnz : 0 < -z := neg_pos.mpr hz; have hx : 0 < (-z)⁻¹ ^ 2 := pow_pos (inv_pos.mpr hnz) 2
  have heq := negTwoSqrtKernel.rateFun_deriv hx
  rw [deriv_negTwoSqrtKernel hx, Real.sqrt_sq (inv_pos.mpr hnz).le, inv_inv, neg_neg] at heq
  rw [heq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnz.le,
    Real.rpow_natCast, inv_pow]

/-- Inverse-square form `negTwoSqrtKernel.rateFun z = 1 / z ^ 2` for `z < 0`. -/
theorem rateFun_negTwoSqrtKernel_eq_inv_sq {z : ℝ} (hz : z < 0) :
    negTwoSqrtKernel.rateFun z = 1 / z ^ 2 := by
  rw [rateFun_negTwoSqrtKernel hz, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (neg_pos.mpr hz).le, Real.rpow_natCast, neg_sq, one_div]

/-- For `z ≥ 0`, `negTwoSqrtKernel.rateFun z = 0`. -/
theorem rateFun_negTwoSqrtKernel_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    negTwoSqrtKernel.rateFun z = 0 := by
  classical
  rw [DecomposableKernel.rateFun_def]
  refine dite_eq_right_iff.mpr fun ⟨x, hx, hdx⟩ ↦ False.elim ?_
  rw [deriv_negTwoSqrtKernel hx] at hdx; linarith [inv_pos.mpr (Real.sqrt_pos.mpr hx)]

end DecomposableKernels

/-! ### Section 2: Polyhedral Relative Interior, Steepness, and Mirror-Map Agreement -/

section PolyhedralSteepness

/-- Two regularizers with identical values on `X` induce the exact same mirror map. -/
theorem mirrorMap_eq_of_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} {R₁ R₂ : Regularizer F X} (h : ∀ x ∈ X, R₁ x = R₂ x) (y : F) :
    R₁.mirrorMap y = R₂.mirrorMap y := by
  symm; rw [R₂.eq_mirrorMap_iff_mem_regSubdiff, mem_regSubdiff_iff]
  have h₁ := mem_regSubdiff_iff.mp (R₁.mirrorMap_mem_regSubdiff y)
  refine ⟨h₁.1, fun x' hx' ↦ ?_⟩; rw [← h _ h₁.1, ← h x' hx']; exact h₁.2 x' hx'

private lemma ofLp_mem_polyhedralSet {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ polyhedralSetLp A b) :
    x.ofLp ∈ polyhedralSet A b :=
  (mem_polyhedralSet_iff A b x.ofLp).mpr ((mem_polyhedralSetLp_iff A b x).mp hx)

/-- Characterization of `intrinsicInterior ℝ (polyhedralSetLp A b)` via strict positivity off
`identZeroCoords (polyhedralSet A b)`. -/
theorem intrinsicInterior_polyhedralSetLp {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    intrinsicInterior ℝ (polyhedralSetLp A b) =
      {x ∈ polyhedralSetLp A b |
        ∀ j : Fin d, j ∉ identZeroCoords (polyhedralSet A b) → 0 < x j} := by
  ext x; constructor
  · intro hx
    have hxX : x ∈ polyhedralSetLp A b := intrinsicInterior_subset hx
    refine ⟨hxX, fun j hj ↦ ?_⟩
    rw [mem_identZeroCoords_iff] at hj; push Not at hj; rcases hj with ⟨p, hp_mem, hpj⟩
    have hp_pos : 0 < p j := lt_of_le_of_ne (((mem_polyhedralSet_iff A b p).mp hp_mem).2 j)
      (Ne.symm hpj)
    let pLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 p
    have hpLp : pLp ∈ polyhedralSetLp A b :=
      (mem_polyhedralSetLp_iff A b pLp).mpr ((mem_polyhedralSet_iff A b p).mp hp_mem)
    have hdir : pLp - x ∈ (affineSpan ℝ (polyhedralSetLp A b)).direction := by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hpLp hxX
    obtain ⟨t, ht_mem, ht_neg⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hdir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
    have hnn : 0 ≤ (x + t • (pLp - x)) j := ((mem_polyhedralSetLp_iff A b _).mp ht_mem).2 j
    rcases eq_or_lt_of_le (((mem_polyhedralSetLp_iff A b x).mp hxX).2 j) with hxj0 | hpos
    · have hcoord : (x + t • (pLp - x)) j = t * p j := by simp [pLp, ← hxj0]
      linarith [mul_neg_of_neg_of_pos (Set.mem_Iio.mp ht_neg) hp_pos]
    · exact hpos
  · rintro ⟨hxX, hpos⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ (polyhedralSetLp A b) hxX, ?_⟩
    let K_sub : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {v | A.mulVec v.ofLp = 0 ∧ ∀ j ∈ identZeroCoords (polyhedralSet A b), v j = 0}
        add_mem' := fun {u v} hu hv ↦ ⟨by
          change A.mulVec (u.ofLp + v.ofLp) = 0; rw [Matrix.mulVec_add, hu.1, hv.1, add_zero],
          fun j hj ↦ by simp [hu.2 j hj, hv.2 j hj]⟩
        zero_mem' := ⟨Matrix.mulVec_zero _, fun _ _ ↦ rfl⟩
        smul_mem' := fun c u hu ↦ ⟨by
          change A.mulVec (c • u.ofLp) = 0; rw [Matrix.mulVec_smul, hu.1, smul_zero],
          fun j hj ↦ by simp [hu.2 j hj]⟩ }
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' x K_sub
    have haff_le : affineSpan ℝ (polyhedralSetLp A b) ≤ H := affineSpan_le.mpr fun z hz ↦ by
      change z -ᵥ x ∈ K_sub; rw [vsub_eq_sub]; refine ⟨?_, fun j hj ↦ ?_⟩
      · change A.mulVec (z.ofLp - x.ofLp) = 0
        rw [Matrix.mulVec_sub, ((mem_polyhedralSetLp_iff A b z).mp hz).1,
          ((mem_polyhedralSetLp_iff A b x).mp hxX).1, sub_self]
      · simp [(mem_identZeroCoords_iff _ j).mp hj z.ofLp (ofLp_mem_polyhedralSet hz),
          (mem_identZeroCoords_iff _ j).mp hj x.ofLp (ofLp_mem_polyhedralSet hxX)]
    have hpos_nhds : ∀ᶠ y in 𝓝 x,
        ∀ j : Fin d, j ∉ identZeroCoords (polyhedralSet A b) → 0 < y j := by
      rw [Filter.eventually_all]; intro j; by_cases hj : j ∈ identZeroCoords (polyhedralSet A b)
      · exact .of_forall fun _ hnot ↦ absurd hj hnot
      · exact ((PiLp.continuous_apply 2 _ j).continuousAt.eventually
          (lt_mem_nhds (hpos j hj))).mono fun _ hy _ ↦ hy
    filter_upwards [hpos_nhds] with y hy hy_aff
    have hyH : y -ᵥ x ∈ K_sub := haff_le hy_aff; rw [vsub_eq_sub] at hyH
    rw [mem_polyhedralSetLp_iff]; refine ⟨?_, fun j ↦ ?_⟩
    · have hmul : A.mulVec (y.ofLp - x.ofLp) = 0 := hyH.1
      rwa [Matrix.mulVec_sub, sub_eq_zero, ((mem_polyhedralSetLp_iff A b x).mp hxX).1] at hmul
    · by_cases hj : j ∈ identZeroCoords (polyhedralSet A b)
      · have hx0 := (mem_identZeroCoords_iff _ j).mp hj x.ofLp (ofLp_mem_polyhedralSet hxX)
        linarith [show y j - x j = 0 from hyH.2 j hj]
      · exact (hy j hj).le

/-- Whenever `θ.rightSlope = ⊥`, the induced polyhedral regularizer is steep. -/
theorem DecomposableKernel.isSteep_regularizer_of_rightSlope_eq_bot (θ : DecomposableKernel)
    (hbot : θ.rightSlope = ⊥) {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hne : (polyhedralSetLp A b).Nonempty) (hcomp : IsCompact (polyhedralSetLp A b)) :
    IsSteep (polyhedralSetLp A b) (θ.regularizer A b hne hcomp) := by
  classical
  let R := θ.regularizer A b hne hcomp
  rw [isSteep_iff]; refine Set.Subset.antisymm ?_ R.intrinsicInterior_subset_proxDom
  intro x hx; obtain ⟨hxX, y, hy⟩ := mem_proxDom_iff.mp hx
  rw [intrinsicInterior_polyhedralSetLp]; refine ⟨hxX, fun j₀ hj₀ ↦ ?_⟩
  by_contra hnot
  have hxj₀ : x j₀ = 0 :=
    le_antisymm (not_lt.mp hnot) (((mem_polyhedralSetLp_iff A b x).mp hxX).2 j₀)
  rw [mem_identZeroCoords_iff] at hj₀; push Not at hj₀; rcases hj₀ with ⟨p, hp_mem, hpj₀⟩
  have hp_nonneg : ∀ j, 0 ≤ p j := ((mem_polyhedralSet_iff A b p).mp hp_mem).2
  have hp_pos : 0 < p j₀ := lt_of_le_of_ne (hp_nonneg j₀) (Ne.symm hpj₀)
  let pLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 p
  have hpLp : pLp ∈ polyhedralSetLp A b :=
    (mem_polyhedralSetLp_iff A b pLp).mpr ((mem_polyhedralSet_iff A b p).mp hp_mem)
  let w : EuclideanSpace ℝ (Fin d) := pLp - x
  let f : Fin d → ℝ → ℝ := fun j t ↦ (θ (x j + t * w j) - θ (x j)) / t
  have hC_pos : ∀ j : Fin d, 0 < x j → ∃ Cj : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, f j t ≤ Cj := fun j hxj ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ x j + s * w j) (w j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (x j)
    have hd_j : HasDerivAt (fun s : ℝ ↦ θ.toFun (x j + s * w j)) (deriv θ.toFun (x j) * w j) 0 :=
      ((θ.hasDerivAt (by simpa using hxj)).comp 0 harg).congr_deriv (by simp)
    have hslope : Tendsto (f j) (𝓝[>] 0) (𝓝 (deriv θ.toFun (x j) * w j)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hd_j).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t _
      simp [f, slope_def_field]
    exact ⟨deriv θ.toFun (x j) * w j + 1,
      (hslope.eventually (gt_mem_nhds (lt_add_one (deriv θ.toFun (x j) * w j)))).mono
        fun _ h ↦ h.le⟩
  let Ctot : ℝ := ∑ j : Fin d, if h : 0 < x j then (hC_pos j h).choose else 0
  have hevt_pos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ j : Fin d, 0 < x j → f j t ≤ if h : 0 < x j then (hC_pos j h).choose else 0 := by
    rw [Filter.eventually_all]; intro j; by_cases hxj : 0 < x j
    · exact (hC_pos j hxj).choose_spec.mono fun _ ht _ ↦ by simpa [hxj] using ht
    · exact .of_forall fun _ h ↦ absurd h hxj
  let M₀ : ℝ := min 0 ((⟪y, w⟫_ℝ - 1 - Ctot) / w j₀)
  have htend_bot : Tendsto (fun s : ℝ ↦ ((deriv θ.toFun s : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ⊥) := by
    simpa [hbot] using θ.tendsto_deriv_nhdsGT_zero
  have hmem_M₀ : {s : ℝ | deriv θ.toFun s ≤ M₀} ∈ 𝓝[>] 0 :=
    (htend_bot.eventually (gt_mem_nhds (EReal.bot_lt_coe (M₀ - 1)))).mono fun _ hs ↦
      ((EReal.coe_lt_coe_iff.mp hs).trans (by linarith)).le
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset (s := {s : ℝ | deriv θ.toFun s ≤ M₀})).mp hmem_M₀
  let W : ℝ := 1 + ∑ j : Fin d, |w j|; have hW_pos : 0 < W := by positivity
  obtain ⟨t, ht_Ioo, ht_pos_j⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hδ_pos hW_pos)))).and hevt_pos).exists
  have ht0 : 0 < t := ht_Ioo.1; have ht1 : t < 1 := ht_Ioo.2.trans_le (min_le_left 1 _)
  have ht_conv : x + t • w ∈ polyhedralSetLp A b := by
    rw [show x + t • w = (1 - t) • x + t • pLp from by simp [w]; module]
    exact convex_polyhedralSetLp A b hxX hpLp (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hsubg := (mem_regSubdiff_iff.mp hy).2 (x + t • w) ht_conv
  rw [add_sub_cancel_left, inner_smul_right] at hsubg
  have hsum_ge : ⟪y, w⟫_ℝ ≤ ∑ j : Fin d, f j t := by
    simp only [DecomposableKernel.regularizer_apply] at hsubg
    have hle : t * ⟪y, w⟫_ℝ ≤ ∑ j : Fin d, (θ (x j + t * w j) - θ (x j)) := by
      rw [Finset.sum_sub_distrib]
      change t * ⟪y, w⟫_ℝ ≤ (∑ j : Fin d, θ ((x + t • w) j)) - ∑ j : Fin d, θ (x j); linarith
    calc ⟪y, w⟫_ℝ = (t * ⟪y, w⟫_ℝ) / t := by field_simp [ht0.ne']
      _ ≤ (∑ j : Fin d, (θ (x j + t * w j) - θ (x j))) / t :=
          div_le_div_of_nonneg_right hle ht0.le
      _ = ∑ j : Fin d, f j t := by rw [Finset.sum_div]
  have hzero_bd : ∀ j : Fin d, x j = 0 → 0 < w j → f j t ≤ w j * M₀ := fun j hxj hwj ↦ by
    obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope θ.toFun (deriv θ.toFun)
      (mul_pos ht0 hwj) (θ.continuousOn.mono fun _ hs ↦ hs.1) (fun _ hs ↦ θ.hasDerivAt hs.1)
    have hc_lt_δ : c < δ := by
      have hw_le : w j ≤ W := (le_abs_self (w j)).trans
        ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (w k))
          (Finset.mem_univ j)).trans (by linarith))
      exact hc.2.trans ((mul_le_mul_of_nonneg_left hw_le ht0.le).trans_lt
        ((mul_lt_mul_of_pos_right (ht_Ioo.2.trans_le (min_le_right 1 _)) hW_pos).trans_eq
          (div_mul_cancel₀ _ hW_pos.ne')))
    have hfj : f j t = w j * deriv θ.toFun c := by
      dsimp only [f]; rw [hxj, zero_add]; change (θ.toFun (t * w j) - θ.toFun 0) / t = _
      rw [hc_slope, sub_zero]; field_simp [ht0.ne', hwj.ne']
    rw [hfj]; exact mul_le_mul_of_nonneg_left (hδ_le ⟨hc.1, hc_lt_δ⟩) hwj.le
  have hsum_le : ∑ j : Fin d, f j t ≤ ⟪y, w⟫_ℝ - 1 := by
    have hterm : ∀ j : Fin d, f j t ≤ (if h : 0 < x j then (hC_pos j h).choose else 0) +
        (if j = j₀ then ⟪y, w⟫_ℝ - 1 - Ctot else 0) := fun j ↦ by
      by_cases hxj : 0 < x j
      · have hj : j ≠ j₀ := fun h ↦ by subst h; linarith [hxj, hxj₀]
        simpa [hxj, hj] using ht_pos_j j hxj
      · have hxj0 : x j = 0 :=
          le_antisymm (not_lt.mp hxj) (((mem_polyhedralSetLp_iff A b x).mp hxX).2 j)
        have hwj_nn : 0 ≤ w j := by change 0 ≤ p j - x j; linarith [hp_nonneg j]
        by_cases hj : j = j₀
        · subst hj
          have hwj_pos : 0 < w j := by change 0 < p j - x j; linarith [hp_pos, hxj₀]
          have hmul : w j * M₀ ≤ ⟪y, w⟫_ℝ - 1 - Ctot := calc
            w j * M₀ ≤ w j * ((⟪y, w⟫_ℝ - 1 - Ctot) / w j) := mul_le_mul_of_nonneg_left
              (min_le_right 0 _) hwj_pos.le
            _ = ⟪y, w⟫_ℝ - 1 - Ctot := mul_div_cancel₀ _ hwj_pos.ne'
          simpa [hxj] using (hzero_bd j hxj0 hwj_pos).trans hmul
        · rcases eq_or_lt_of_le hwj_nn with hwj0 | hwj_pos
          · simp [f, hxj, hj, ← hwj0]
          · simpa [hxj, hj] using (hzero_bd j hxj0 hwj_pos).trans
              (mul_nonpos_of_nonneg_of_nonpos hwj_pos.le (min_le_left 0 _))
    calc ∑ j : Fin d, f j t
        ≤ ∑ j : Fin d, ((if h : 0 < x j then (hC_pos j h).choose else 0) +
            (if j = j₀ then ⟪y, w⟫_ℝ - 1 - Ctot else 0)) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ⟪y, w⟫_ℝ - 1 := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [Ctot]
  linarith

end PolyhedralSteepness

/-! ### Section 3: Polyhedral Active-Coordinate Geometry and Single-Domain Rate Engine -/

section PolyhedralRates

/-- If `tangentCone (polyhedralSetLp A b) xStar` is pointed (no nonzero `±u`), then `ker A` and
`{u | ∀ j ∈ activeCoords xStar.ofLp, u j = 0}` intersect trivially. -/
theorem eq_zero_of_mulVec_eq_zero_of_activeCoords {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    (hpointed : ∀ u ∈ tangentCone (polyhedralSetLp A b) xStar,
      -u ∈ tangentCone (polyhedralSetLp A b) xStar → u = 0)
    {u : Fin d → ℝ} (huA : A.mulVec u = 0) (hu_act : ∀ j ∈ activeCoords xStar.ofLp, u j = 0) :
    u = 0 := by
  have hfeas := feasibleDirCone_polyhedralSet_eq A b (ofLp_mem_polyhedralSet hxStar)
  have hu_feas : u ∈ VariationalAnalysis.feasibleDirCone (polyhedralSet A b) xStar.ofLp := by
    rw [hfeas]; exact ⟨huA, fun j hj ↦ (hu_act j hj).ge⟩
  have hnu_feas : -u ∈ VariationalAnalysis.feasibleDirCone (polyhedralSet A b) xStar.ofLp := by
    rw [hfeas]; exact ⟨by rw [Matrix.mulVec_neg, huA, neg_zero], fun j hj ↦ by simp [hu_act j hj]⟩
  have mem_tc : ∀ w : Fin d → ℝ,
      w ∈ VariationalAnalysis.feasibleDirCone (polyhedralSet A b) xStar.ofLp →
      WithLp.toLp 2 w ∈ tangentCone (polyhedralSetLp A b) xStar := fun w ⟨α, hα, hw⟩ ↦
    mem_tangentCone_iff.mpr (subset_closure ⟨α, hα,
      (mem_polyhedralSetLp_iff A b _).mpr ((mem_polyhedralSet_iff A b _).mp hw)⟩)
  have h0 : WithLp.toLp 2 u = 0 :=
    hpointed (WithLp.toLp 2 u) (mem_tc u hu_feas) (by simpa using mem_tc (-u) hnu_feas)
  ext j; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) h0

/-- Row-space plus active-coordinate span equality (`ℝ^d = row(A) + span{e_j : j ∈ act(x*)}`). -/
theorem rowSpace_sup_activeSpan_eq_top {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    (hpointed : ∀ u ∈ tangentCone (polyhedralSetLp A b) xStar,
      -u ∈ tangentCone (polyhedralSetLp A b) xStar → u = 0) :
    Submodule.span ℝ (Set.range fun i : Fin m ↦ WithLp.toLp 2 (A i)) ⊔
      Submodule.span ℝ ((fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) ''
        (activeCoords xStar.ofLp : Set (Fin d))) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro u hu; rw [Submodule.mem_orthogonal] at hu
  have huA : A.mulVec u.ofLp = 0 := by
    ext i
    have hi := hu _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hu_act : ∀ j ∈ activeCoords xStar.ofLp, u j = 0 := fun j hj ↦ by
    simpa [EuclideanSpace.inner_single_left] using
      hu _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, hj, rfl⟩))
  ext j; exact congrFun (eq_zero_of_mulVec_eq_zero_of_activeCoords hxStar hpointed huA hu_act) j

/-- Active-coordinate `ℓ¹` norm dominance on `ker A`: when
`tangentCone (polyhedralSetLp A b) xStar` is pointed, `∃ K_act ≥ 1` such that
`‖WithLp.toLp 2 u‖ ≤ K_act * ∑ j ∈ act(x*), |u j|` for every `u ∈ ker A`. -/
theorem exists_norm_le_sum_activeCoords_of_pointed {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    (hpointed : ∀ u ∈ tangentCone (polyhedralSetLp A b) xStar,
      -u ∈ tangentCone (polyhedralSetLp A b) xStar → u = 0) :
    ∃ K_act ≥ (1 : ℝ), ∀ u : Fin d → ℝ, A.mulVec u = 0 →
      ‖WithLp.toLp 2 u‖ ≤ K_act * ∑ j ∈ activeCoords xStar.ofLp, |u j| := by
  classical
  let K := LinearMap.ker ((Matrix.mulVecLin A).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap)
  let φ : K → ℝ := fun u ↦ ∑ j ∈ activeCoords xStar.ofLp, |u.1 j|
  let S : Set K := Metric.sphere (0 : K) 1
  have mem_S : ∀ uK : K, uK ≠ 0 → ‖uK‖⁻¹ • uK ∈ S := fun uK hu0 ↦ by
    have hp : 0 < ‖uK‖ := norm_pos_iff.mpr hu0
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  by_cases hS : S.Nonempty
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : K) 1).exists_isMinOn hS (by fun_prop : Continuous φ).continuousOn
    have hφ_pos : 0 < φ u₀ := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun _ ↦ by
      have hact : ∀ j ∈ activeCoords xStar.ofLp, u₀.1 j = 0 := fun j hj ↦ by
        have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (u₀.1 k)) hj
        exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
      have hu₀0 : u₀ = 0 := Subtype.ext (PiLp.ext fun j ↦
        congrFun (eq_zero_of_mulVec_eq_zero_of_activeCoords hxStar hpointed u₀.2 hact) j)
      have hnorm1 : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
      simp [hu₀0] at hnorm1
    refine ⟨max 1 (φ u₀)⁻¹, le_max_left 1 _, fun u huA ↦ ?_⟩
    let uK : K := ⟨WithLp.toLp 2 u, huA⟩
    by_cases hu0 : uK = 0
    · rw [show WithLp.toLp 2 u = 0 from congrArg Subtype.val hu0, norm_zero]
      exact mul_nonneg (zero_le_one.trans (le_max_left 1 _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · have hnorm_pos : 0 < ‖uK‖ := norm_pos_iff.mpr hu0
      have hmin : φ u₀ ≤ ‖uK‖⁻¹ * ∑ j ∈ activeCoords xStar.ofLp, |u j| := by
        simpa [φ, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), ← Finset.mul_sum] using
          hu₀_min (mem_S uK hu0)
      have h1 : ‖uK‖ * φ u₀ ≤ ∑ j ∈ activeCoords xStar.ofLp, |u j| := by
        have := mul_le_mul_of_nonneg_left hmin hnorm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
      have hnorm_le : ‖uK‖ ≤ (φ u₀)⁻¹ * ∑ j ∈ activeCoords xStar.ofLp, |u j| := by
        rw [mul_comm, ← le_div_iff₀' hφ_pos, div_eq_mul_inv] at h1; linarith
      exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · refine ⟨1, le_rfl, fun u huA ↦ ?_⟩
    have hu0 : (⟨WithLp.toLp 2 u, huA⟩ : K) = 0 :=
      by_contra fun hne ↦ hS ⟨_, mem_S ⟨WithLp.toLp 2 u, huA⟩ hne⟩
    rw [show WithLp.toLp 2 u = 0 from congrArg Subtype.val hu0, norm_zero]
    exact mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma sum_deriv_mul_eq_inner_of_mem_regSubdiff {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} (θ : DecomposableKernel)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ z ∈ polyhedralSetLp A b, R z = decomposableReg θ d z)
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ regSubdiff (polyhedralSetLp A b) R x)
    {w : Fin d → ℝ} (hwA : A.mulVec w = 0) (hw_pos : ∀ j : Fin d, w j ≠ 0 → 0 < x j) :
    (∑ j : Fin d, if w j = 0 then 0 else deriv θ.toFun (x j) * w j) =
      ⟪y, WithLp.toLp 2 w⟫_ℝ := by
  let wLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  let φ : ℝ → ℝ := fun t ↦ (∑ j : Fin d, θ.toFun ((x + t • wLp) j)) - t * ⟪y, wLp⟫_ℝ
  have hx := (mem_regSubdiff_iff.mp hy).1
  have hx_prop := (mem_polyhedralSetLp_iff A b x).mp hx
  have hevt_feas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • wLp ∈ polyhedralSetLp A b := by
    have hcoord : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : Fin d, 0 ≤ x j + t * w j := by
      rw [Filter.eventually_all]; intro j; by_cases hwj : w j = 0
      · exact .of_forall fun _ ↦ by rw [hwj, mul_zero, add_zero]; exact hx_prop.2 j
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).eventually
          (lt_mem_nhds (by simpa using hw_pos j hwj))).mono fun _ ht ↦ ht.le
    filter_upwards [hcoord] with t ht
    rw [mem_polyhedralSetLp_iff]; refine ⟨?_, ht⟩
    change A.mulVec (x.ofLp + t • w) = b
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx_prop.1, hwA, smul_zero, add_zero]
  have hmin : IsLocalMin φ 0 := by
    rw [IsLocalMin, IsMinFilter]; filter_upwards [hevt_feas] with t ht
    have hsub := (mem_regSubdiff_iff.mp hy).2 (x + t • wLp) ht
    rw [add_sub_cancel_left, inner_smul_right, hR x hx, hR (x + t • wLp) ht,
      decomposableReg_apply, decomposableReg_apply] at hsub
    change φ 0 ≤ φ t; simp only [φ, zero_smul, add_zero, zero_mul, sub_zero]; linarith
  have hd_term : ∀ j : Fin d, HasDerivAt (fun t : ℝ ↦ θ.toFun ((x + t • wLp) j))
        (if w j = 0 then 0 else deriv θ.toFun (x j) * w j) 0 := fun j ↦ by
    by_cases hwj : w j = 0
    · simp only [hwj, ↓reduceIte]; convert hasDerivAt_const (0 : ℝ) (θ.toFun (x j)) using 1
      ext t; change θ.toFun (x j + t * w j) = θ.toFun (x j); simp [hwj]
    · simp only [hwj, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ ↦ x j + t * w j) (w j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (x j)
      exact ((θ.hasDerivAt (by simpa using hw_pos j hwj)).comp 0 harg).congr_deriv (by simp)
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero ((HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ ↦ hd_term j).sub (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪y, wLp⟫_ℝ)))

private lemma polyhedral_nonact_setup {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (θ : DecomposableKernel) (R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b) :
    let nonact := Finset.univ.filter fun j : Fin d ↦ j ∉ activeCoords xStar.ofLp
    ∃ B > (0 : ℝ), ∃ M_na ≥ (0 : ℝ),
      (∀ x ∈ polyhedralSetLp A b, ∀ j : Fin d, x j ≤ B) ∧
      (∀ j ∈ nonact, 0 < xStar j) ∧
      (∀ j ∈ nonact, ∀ t ∈ Set.Icc (xStar j / 2) B, |deriv θ.toFun t| ≤ M_na) := by
  classical
  intro nonact
  obtain ⟨R_bd, hR_bd⟩ := R.isCompact.isBounded.exists_norm_le
  let B : ℝ := max 1 R_bd
  have hx_le_B : ∀ x ∈ polyhedralSetLp A b, ∀ j : Fin d, x j ≤ B := fun x hx j ↦
    ((le_abs_self (x j)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)).trans
      ((hR_bd x hx).trans (le_max_right 1 _))
  have hnonact_pos : ∀ j ∈ nonact, 0 < xStar j := fun j hj ↦
    lt_of_le_of_ne (((mem_polyhedralSetLp_iff A b xStar).mp hxStar).2 j)
      (Ne.symm (by simpa [nonact, mem_activeCoords_iff] using hj))
  have hbd : ∀ j : Fin d, ∃ Mj : ℝ, 0 ≤ Mj ∧
      (j ∈ nonact → ∀ t ∈ Set.Icc (xStar j / 2) B, |deriv θ.toFun t| ≤ Mj) := fun j ↦ by
    by_cases hj : j ∈ nonact
    · have hcont : ContinuousOn (fun t ↦ |deriv θ.toFun t|) (Set.Icc (xStar j / 2) B) :=
        (θ.continuousOn_deriv.mono fun t (ht : t ∈ Set.Icc (xStar j / 2) B) ↦
          lt_of_lt_of_le (half_pos (hnonact_pos j hj)) ht.1).abs
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
        ⟨xStar j, by linarith [hnonact_pos j hj], hx_le_B xStar hxStar j⟩ hcont
      exact ⟨|deriv θ.toFun t₀|, abs_nonneg _, fun _ t ht ↦ ht₀ ht⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  exact ⟨B, zero_lt_one.trans_le (le_max_left 1 _), ∑ j ∈ nonact, (hbd j).choose,
    Finset.sum_nonneg fun j _ ↦ (hbd j).choose_spec.1, hx_le_B, hnonact_pos,
    fun j hj t ht ↦ ((hbd j).choose_spec.2 hj t ht).trans
      (Finset.single_le_sum (fun k _ ↦ (hbd k).choose_spec.1) hj)⟩

private lemma eventually_nonact_ge_half {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    {xStar : EuclideanSpace ℝ (Fin d)} (nonact : Finset (Fin d))
    (hnonact_pos : ∀ j ∈ nonact, 0 < xStar j) {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ nonact, xStar j / 2 ≤ R.mirrorMap (y n) j := by
  rw [Filter.eventually_all]; intro j; by_cases hj : j ∈ nonact
  · exact (((PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hx_lim).eventually
      (Ici_mem_nhds (a := xStar j / 2) (by linarith [hnonact_pos j hj]))).mono fun _ hn _ ↦ hn
  · exact .of_forall fun _ h ↦ absurd h hj

private lemma sum_if_mul_split {d : ℕ} (θ : DecomposableKernel) (x : EuclideanSpace ℝ (Fin d))
    (xStar_vec w : Fin d → ℝ) {I : Finset (Fin d)} (hIact : I ⊆ activeCoords xStar_vec)
    (hwI : ∀ j ∈ I, w j = 0) :
    (∑ j : Fin d, if w j = 0 then 0 else deriv θ.toFun (x j) * w j) =
      (∑ j ∈ activeCoords xStar_vec \ I, deriv θ.toFun (x j) * w j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ∉ activeCoords xStar_vec),
          deriv θ.toFun (x j) * w j := by
  have hp1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin d ↦ j ∈ activeCoords xStar_vec)
    (fun j : Fin d ↦ if w j = 0 then 0 else deriv θ.toFun (x j) * w j)).symm
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hp1
  have hs1 := (Finset.sum_sdiff_eq_sub hIact
    (f := fun j ↦ if w j = 0 then 0 else deriv θ.toFun (x j) * w j)).symm
  have hI0 : (∑ j ∈ I, if w j = 0 then 0 else deriv θ.toFun (x j) * w j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hwI j hj]
  rw [hI0, sub_zero] at hs1; rw [hp1, hs1]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with hwj <;> simp [hwj]

private lemma abs_sum_nonact_le {d : ℕ} (θ : DecomposableKernel)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) (nonact : Finset (Fin d)) {M_na : ℝ}
    (hM_nn : 0 ≤ M_na) (hM : ∀ j ∈ nonact, |deriv θ.toFun (x j)| ≤ M_na) :
    |∑ j ∈ nonact, deriv θ.toFun (x j) * w j| ≤ M_na * ∑ j : Fin d, |w j| := by
  calc |∑ j ∈ nonact, deriv θ.toFun (x j) * w j|
      ≤ ∑ j ∈ nonact, |deriv θ.toFun (x j)| * |w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ j ∈ nonact, M_na * |w j| :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hM j hj) (abs_nonneg _)
    _ ≤ M_na * ∑ j : Fin d, |w j| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _) hM_nn

private lemma pointed_of_hull_neg_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {D : Finset F} {S : Set F}
    (hD_cone : S ⊆ (PointedCone.hull ℝ (D : Set F) : Set F))
    {v : F} (hv : ∀ z ∈ D, ⟪v, z⟫_ℝ < 0) {u : F} (hu : u ∈ S) (hnu : -u ∈ S) : u = 0 := by
  have hull_nonpos : ∀ w ∈ (PointedCone.hull ℝ (D : Set F) : Set F),
      ⟪v, w⟫_ℝ ≤ 0 ∧ (⟪v, w⟫_ℝ = 0 → w = 0) := fun w hw ↦ by
    obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp hw
    have hw_eq : w = ∑ z ∈ c.support, c z • z := hc_sum.symm
    have hinner_eq : ⟪v, w⟫_ℝ = ∑ z ∈ c.support, ⟪v, c z • z⟫_ℝ := by rw [hw_eq, inner_sum]
    have hterm_le : ∀ z ∈ c.support, ⟪v, c z • z⟫_ℝ ≤ 0 := fun z hz ↦ by
      rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (hc_nn z) (hv z (hc_supp hz)).le
    refine ⟨hinner_eq ▸ Finset.sum_nonpos hterm_le, fun h0 ↦ ?_⟩
    rw [hinner_eq] at h0; rw [hw_eq]; refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp h0 z hz
    rw [inner_smul_right, mul_eq_zero] at hz0
    exact hz0.elim (fun hcz ↦ by simp [hcz]) (fun hi ↦ absurd hi (hv z (hc_supp hz)).ne)
  have h1 := (hull_nonpos u (hD_cone hu)).1
  have h2 := (hull_nonpos (-u) (hD_cone hnu)).1
  rw [inner_neg_right, neg_nonpos] at h2
  exact (hull_nonpos u (hD_cone hu)).2 (le_antisymm h1 h2)

/-- Uniform-constant version of the single-polyhedron active-coordinate convergence rate: `K > 0`
and `c > 0` depend only on `(A, b, θ, R, xStar, D, c₀)` and are independent of `(g, y)`. -/
theorem exists_uniform_rateFun_of_polyhedral_drift_at
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} (θ : DecomposableKernel)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    {D : Finset (EuclideanSpace ℝ (Fin d))} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone (polyhedralSetLp A b) xStar ⊆
      (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) : Set _))
    (hv : ∃ v : EuclideanSpace ℝ (Fin d), ∀ z ∈ D, ⟪v, z⟫_ℝ < 0) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K > 0, ∃ c > 0, ∀ (g : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)),
      Filter.Tendsto g Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
      (∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * g n) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * g n) := by
  classical
  rcases hv with ⟨v, hv_neg⟩
  obtain ⟨K_act, hK_act, hnorm_act⟩ := exists_norm_le_sum_activeCoords_of_pointed hxStar
    fun _ hu hnu ↦ pointed_of_hull_neg_inner hD_cone hv_neg hu hnu
  obtain ⟨C, hC1, hsep⟩ := polyhedral_active_separation A b (ofLp_mem_polyhedralSet hxStar)
  let nonact := Finset.univ.filter fun j : Fin d ↦ j ∉ activeCoords xStar.ofLp
  obtain ⟨B, hB, M_na, hM_na_nn, hx_le_B, hnonact_pos, hM_na⟩ :=
    polyhedral_nonact_setup θ R hxStar
  let d_pos : ℝ := (max d 1 : ℕ); have hd_pos : 0 < d_pos := by positivity
  have card_le_d : ∀ S : Finset (Fin d), (S.card : ℝ) ≤ d_pos := fun S ↦ by
    dsimp only [d_pos]
    exact_mod_cast (Finset.card_le_univ S).trans ((Fintype.card_fin d).le.trans (le_max_left d 1))
  let c : ℝ := c₀ / (2 * d_pos * C); have hc : 0 < c := div_pos hc₀ (by positivity)
  let K : ℝ := K_act * d_pos * C ^ d
  refine ⟨K, by positivity, c, hc, fun g y hg hx_lim hev_drift ↦ ?_⟩
  have hev_Mna : ∀ᶠ n : ℕ in Filter.atTop, M_na * C ≤ (c₀ / 2) * g n :=
    (hg.eventually (Filter.eventually_ge_atTop ((M_na * C) / (c₀ / 2)))).mono fun _ hn ↦ by
      rw [div_le_iff₀ (half_pos hc₀)] at hn; nlinarith
  have hev_B : ∀ᶠ n : ℕ in Filter.atTop, -c * g n ≤ deriv θ.toFun B :=
    (hg.eventually (Filter.eventually_ge_atTop ((-deriv θ.toFun B) / c))).mono fun _ hn ↦ by
      rw [div_le_iff₀ hc] at hn; linarith
  filter_upwards [hev_drift, eventually_nonact_ge_half nonact hnonact_pos hx_lim, hev_Mna, hev_B,
      hg.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with
      n hn_drift hn_na hn_Mna hn_B hn_nn
  set x := R.mirrorMap (y n)
  have hx_mem : x ∈ polyhedralSetLp A b := R.mirrorMap_mem (y n)
  have hx_prop := (mem_polyhedralSetLp_iff A b x).mp hx_mem
  have base_bd : ∀ I : Finset (Fin d), activeCoords xStar.ofLp ⊆ I →
      (∀ l ∈ I, x l ≤ C ^ I.card * θ.rateFun (-c * g n)) →
      ∀ j ∈ activeCoords xStar.ofLp, x j ≤ C ^ d * θ.rateFun (-c * g n) :=
    fun I hsub hPI j hj ↦ (hPI j (hsub hj)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC1 ((Finset.card_le_univ I).trans_eq (Fintype.card_fin d)))
      (θ.rateFun_nonneg _))
  have hind : ∀ k : ℕ, ∀ I : Finset (Fin d), (activeCoords xStar.ofLp \ I).card ≤ k →
      identZeroCoords (polyhedralSet A b) ⊆ I → I ⊆ activeCoords xStar.ofLp →
      (∀ l ∈ I, x l ≤ C ^ I.card * θ.rateFun (-c * g n)) →
      ∀ j ∈ activeCoords xStar.ofLp, x j ≤ C ^ d * θ.rateFun (-c * g n) := by
    intro k; induction k with
    | zero =>
      intro I hcard _ _ hPI
      exact base_bd I (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))) hPI
    | succ k ih =>
      intro I hcard hI₀ hIact hPI; by_cases hrem : (activeCoords xStar.ofLp \ I).Nonempty
      · have hex : ∃ j ∈ activeCoords xStar.ofLp \ I,
            x j ≤ C ^ (insert j I).card * θ.rateFun (-c * g n) := by
          rcases hsep I hI₀ hIact with ⟨hI, j, hj, hbd⟩ | ⟨w, hwA, hwl1, _, hwI, hwact⟩
          · refine ⟨j, hj, ?_⟩
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2, pow_succ']
            calc x j ≤ C * I.sup' hI x := hbd x.ofLp (ofLp_mem_polyhedralSet hx_mem)
              _ ≤ C * (C ^ I.card * θ.rateFun (-c * g n)) :=
                  mul_le_mul_of_nonneg_left (Finset.sup'_le hI _ hPI) (zero_le_one.trans hC1)
              _ = C * C ^ I.card * θ.rateFun (-c * g n) := by ring
          · by_cases hzero : ∃ j ∈ activeCoords xStar.ofLp \ I, x j = 0
            · rcases hzero with ⟨j, hj, hxj0⟩
              exact ⟨j, hj, hxj0.symm ▸ mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _)
                (θ.rateFun_nonneg _)⟩
            · push Not at hzero
              have hw_pos : ∀ j : Fin d, w j ≠ 0 → 0 < x j := fun j hwj ↦ by
                by_cases hj_act : j ∈ activeCoords xStar.ofLp
                · exact lt_of_le_of_ne (hx_prop.2 j) (Ne.symm (hzero j (Finset.mem_sdiff.mpr
                    ⟨hj_act, fun hm ↦ hwj (hwI j hm)⟩)))
                · have hj_na : j ∈ nonact := by simpa [nonact] using hj_act
                  exact lt_of_lt_of_le (half_pos (hnonact_pos j hj_na)) (hn_na j hj_na)
              have hfermat := sum_deriv_mul_eq_inner_of_mem_regSubdiff θ hR
                (R.mirrorMap_mem_regSubdiff (y n)) hwA hw_pos
              have hw_tc : WithLp.toLp 2 w ∈ tangentCone (polyhedralSetLp A b) xStar := by
                have hwf : w ∈ VariationalAnalysis.feasibleDirCone (polyhedralSet A b)
                    xStar.ofLp := by
                  rw [feasibleDirCone_polyhedralSet_eq A b (ofLp_mem_polyhedralSet hxStar)]
                  exact ⟨hwA, fun j hj ↦ by
                    by_cases hjI : j ∈ I
                    · exact (hwI j hjI).ge
                    · exact le_trans zero_le_one (hwact j (Finset.mem_sdiff.mpr ⟨hj, hjI⟩)).1⟩
                rcases hwf with ⟨α, hα, hm⟩
                exact mem_tangentCone_iff.mpr (subset_closure ⟨α, hα,
                  (mem_polyhedralSetLp_iff A b _).mpr ((mem_polyhedralSet_iff A b _).mp hm)⟩)
              obtain ⟨coeff, hsupp, hnn, hsum⟩ := PointedCone.mem_hull_set.mp (hD_cone hw_tc)
              rcases hrem with ⟨j₁, hj₁⟩
              have hcsum_ge : 1 ≤ ∑ z ∈ coeff.support, coeff z := calc
                (1 : ℝ) ≤ ‖WithLp.toLp 2 w‖ := (hwact j₁ hj₁).1.trans ((le_abs_self (w j₁)).trans
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 w) j₁))
                _ = ‖∑ z ∈ coeff.support, coeff z • z‖ := by rw [← hsum, Finsupp.sum]
                _ ≤ ∑ z ∈ coeff.support, coeff z := (norm_sum_le _ _).trans_eq
                    (Finset.sum_congr rfl fun z hz ↦ by
                      rw [norm_smul, Real.norm_of_nonneg (hnn z), hD_unit z (hsupp hz), mul_one])
              have hinner_bd : ⟪y n, WithLp.toLp 2 w⟫_ℝ ≤ -c₀ * g n := by
                rw [← hsum, Finsupp.sum, inner_sum]
                calc ∑ z ∈ coeff.support, ⟪y n, coeff z • z⟫_ℝ
                    ≤ ∑ z ∈ coeff.support, coeff z * (-c₀ * g n) :=
                      Finset.sum_le_sum fun z hz ↦ by
                        rw [inner_smul_right]
                        exact mul_le_mul_of_nonneg_left (hn_drift z (hsupp hz)) (hnn z)
                  _ = (-c₀ * g n) * ∑ z ∈ coeff.support, coeff z := by
                      rw [← Finset.sum_mul, mul_comm]
                  _ ≤ (-c₀ * g n) * 1 := mul_le_mul_of_nonpos_left hcsum_ge (by nlinarith)
                  _ = -c₀ * g n := mul_one _
              have hsplit_sum := sum_if_mul_split θ x xStar.ofLp w hIact hwI
              have hna_abs := (abs_sum_nonact_le θ x w nonact hM_na_nn fun j hj ↦
                hM_na j hj (x j) ⟨hn_na j hj, hx_le_B x hx_mem j⟩).trans
                (mul_le_mul_of_nonneg_left hwl1 hM_na_nn)
              have hact_sum_le :
                  ∑ j ∈ activeCoords xStar.ofLp \ I, deriv θ.toFun (x j) * w j ≤
                    -(c₀ / 2) * g n := by linarith [(abs_le.mp hna_abs).1]
              have hmul_le := mul_le_mul_of_nonpos_left
                ((div_le_one hd_pos).mpr (card_le_d (activeCoords xStar.ofLp \ I)))
                (show -(c₀ / 2) * g n ≤ 0 by nlinarith)
              have hrhs : ∑ j ∈ activeCoords xStar.ofLp \ I, deriv θ.toFun (x j) * w j ≤
                  ∑ _j ∈ activeCoords xStar.ofLp \ I, (-(c₀ / 2) * g n / d_pos) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                linarith [show -(c₀ / 2) * g n * (((activeCoords xStar.ofLp \ I).card : ℝ) /
                    d_pos) = ((activeCoords xStar.ofLp \ I).card : ℝ) *
                    (-(c₀ / 2) * g n / d_pos) by ring]
              obtain ⟨j, hj, hj_mul⟩ := Finset.exists_le_of_sum_le ⟨j₁, hj₁⟩ hrhs
              have hj_pos : 0 < x j := lt_of_le_of_ne (hx_prop.2 j) (Ne.symm (hzero j hj))
              have hwj_pos : 0 < w j := zero_lt_one.trans_le (hwact j hj).1
              have hderiv_le : deriv θ.toFun (x j) ≤ -c * g n := by
                have h1 := (le_div_iff₀ hwj_pos).mpr hj_mul
                have h2 := mul_le_mul_of_nonpos_left (inv_anti₀ hwj_pos (hwact j hj).2)
                  (div_nonpos_of_nonpos_of_nonneg (show -(c₀ / 2) * g n ≤ 0 by nlinarith) hd_pos.le)
                rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h2
                linarith [show (-(c₀ / 2) * g n / d_pos) / C = -c * g n by dsimp only [c]; ring]
              refine ⟨j, hj, (θ.le_rateFun_of_deriv_le hB hj_pos hderiv_le hn_B).trans ?_⟩
              simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hC1) (θ.rateFun_nonneg _)
        rcases hex with ⟨j₀, hj₀, hPj₀⟩
        have hsub : activeCoords xStar.ofLp \ insert j₀ I ⊂ activeCoords xStar.ofLp \ I :=
          (Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl
            (Finset.subset_insert _ _))).mpr ⟨j₀, hj₀, by simp⟩
        exact ih (insert j₀ I) (Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hcard))
          (hI₀.trans (Finset.subset_insert j₀ I))
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hj₀).1, hIact⟩)
          (fun k hk ↦ (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hPj₀) fun hkI ↦
            (hPI k hkI).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hC1 (Finset.card_le_card (Finset.subset_insert _ _)))
              (θ.rateFun_nonneg _)))
      · exact base_bd I (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hrem)) hPI
  have hact_bd := hind (activeCoords xStar.ofLp \ identZeroCoords (polyhedralSet A b)).card
    (identZeroCoords (polyhedralSet A b)) le_rfl (Finset.Subset.refl _)
    (identZeroCoords_subset_activeCoords (ofLp_mem_polyhedralSet hxStar)) fun l hl ↦ by
      rw [(mem_identZeroCoords_iff _ l).mp hl x.ofLp (ofLp_mem_polyhedralSet hx_mem)]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _) (θ.rateFun_nonneg _)
  have hA_diff : A.mulVec (x - xStar).ofLp = 0 := by
    change A.mulVec (x.ofLp - xStar.ofLp) = 0
    rw [Matrix.mulVec_sub, hx_prop.1, ((mem_polyhedralSetLp_iff A b xStar).mp hxStar).1, sub_self]
  have hsum_act : ∑ j ∈ activeCoords xStar.ofLp, |(x - xStar).ofLp j| ≤
      d_pos * (C ^ d * θ.rateFun (-c * g n)) := by
    calc ∑ j ∈ activeCoords xStar.ofLp, |(x - xStar).ofLp j|
        ≤ ∑ _j ∈ activeCoords xStar.ofLp, (C ^ d * θ.rateFun (-c * g n)) :=
          Finset.sum_le_sum fun j hj ↦ by
            change |x j - xStar j| ≤ _
            rw [(mem_activeCoords_iff _ j).mp hj, sub_zero, abs_of_nonneg (hx_prop.2 j)]
            exact hact_bd j hj
      _ ≤ d_pos * (C ^ d * θ.rateFun (-c * g n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_le_d _)
            (mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _) (θ.rateFun_nonneg _))
  calc ‖x - xStar‖ ≤ K_act * ∑ j ∈ activeCoords xStar.ofLp, |(x - xStar).ofLp j| :=
        hnorm_act (x - xStar).ofLp hA_diff
    _ ≤ K_act * (d_pos * (C ^ d * θ.rateFun (-c * g n))) :=
        mul_le_mul_of_nonneg_left hsum_act (zero_le_one.trans hK_act)
    _ = K * θ.rateFun (-c * g n) := by dsimp only [K]; ring

/-- General-schedule unified polyhedral active-coordinate rate theorem (`thm:rate` and
Robbins–Monro remark): for any growth schedule `g : ℕ → ℝ` tending to `+∞`, if
`x n = R.mirrorMap (y n) → xStar` and `y n` drifts at rate `-c₀ * g n` along a finite unit-vector
cover `D` of `tangentCone (polyhedralSetLp A b) xStar`, then
`‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * g n)` eventually. -/
theorem exists_norm_sub_le_rateFun_of_polyhedral_drift_at
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} (θ : DecomposableKernel)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    {D : Finset (EuclideanSpace ℝ (Fin d))} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone (polyhedralSetLp A b) xStar ⊆
      (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) : Set _))
    {g : ℕ → ℝ} (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * g n) :
    ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * g n) := by
  rcases hy_drift with ⟨c₀, hc₀, hev_drift⟩
  obtain ⟨n₀, hn₀_g, hn₀_d⟩ :=
    ((hg.eventually (Filter.eventually_ge_atTop (1 : ℝ))).and hev_drift).exists
  have hv : ∃ v : EuclideanSpace ℝ (Fin d), ∀ z ∈ D, ⟪v, z⟫_ℝ < 0 :=
    ⟨y n₀, fun z hz ↦ by linarith [hn₀_d z hz, mul_pos hc₀ (zero_lt_one.trans_le hn₀_g)]⟩
  obtain ⟨K, hK, c, hc, hunif⟩ :=
    exists_uniform_rateFun_of_polyhedral_drift_at θ hR hxStar hD_unit hD_cone hv hc₀
  exact ⟨K, hK, c, hc, hunif g y hg hx_lim hev_drift⟩

/-- Unified polyhedral active-coordinate convergence rate (`thm:rate`): for any decomposable
kernel `θ` on a nonempty compact polyhedron `polyhedralSetLp A b`, if `x n = R.mirrorMap (y n)`
converges to `xStar ∈ polyhedralSetLp A b` and `y n` drifts at linear rate `-c₀ * n` along a
finite unit-vector cover `D` of `tangentCone (polyhedralSetLp A b) xStar`, then eventually
`‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * n)` for constants `K > 0`, `c > 0`. -/
theorem exists_norm_sub_le_rateFun_of_polyhedral_drift
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} (θ : DecomposableKernel)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    {D : Finset (EuclideanSpace ℝ (Fin d))} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone (polyhedralSetLp A b) xStar ⊆
      (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) : Set _))
    {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) :
    ∃ K > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ‖R.mirrorMap (y n) - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ)) :=
  exists_norm_sub_le_rateFun_of_polyhedral_drift_at θ hR hxStar hD_unit hD_cone
    tendsto_natCast_atTop_atTop hx_lim hy_drift

/-- Non-steep finite-time collapse: whenever `θ.rightSlope ≠ ⊥` and
`‖x n - xStar‖ ≤ K * θ.rateFun (-c * n)` eventually (`c > 0`), `x n = xStar` eventually. -/
theorem rateFun_bound_eventually_eq_of_rightSlope_ne_bot {F : Type*}
    [NormedAddCommGroup F] (θ : DecomposableKernel) (hne_bot : θ.rightSlope ≠ ⊥)
    {x : ℕ → F} {xStar : F} {K c : ℝ} (hc : 0 < c)
    (hrate : ∀ᶠ n : ℕ in Filter.atTop, ‖x n - xStar‖ ≤ K * θ.rateFun (-c * (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop, x n = xStar := by
  have hne_top : θ.rightSlope ≠ ⊤ :=
    ne_top_of_lt ((θ.rightSlope_lt_deriv zero_lt_one).trans (EReal.coe_lt_top _))
  have hcoe : (θ.rightSlope.toReal : EReal) = θ.rightSlope := EReal.coe_toReal hne_top hne_bot
  obtain ⟨N, hN⟩ := exists_nat_ge ((-θ.rightSlope.toReal) / c)
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop, ((-c * (n : ℝ) : ℝ) : EReal) ≤ θ.rightSlope :=
    Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have hn_r : (-θ.rightSlope.toReal) / c ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      rw [div_le_iff₀ hc] at hn_r; rw [← hcoe, EReal.coe_le_coe_iff]; linarith⟩
  filter_upwards [hrate, hev_le] with n hnorm hle
  rw [θ.rateFun_of_le_rightSlope hle, mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

/-- Non-steep finite-time exact identification: when `θ.rightSlope ≠ ⊥`, any sequence satisfying
the hypotheses of `exists_norm_sub_le_rateFun_of_polyhedral_drift` hits `xStar` in finite time. -/
theorem eventually_mirrorMap_eq_of_polyhedral_drift_of_rightSlope_ne_bot
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (θ : DecomposableKernel) (hne_bot : θ.rightSlope ≠ ⊥)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    {D : Finset (EuclideanSpace ℝ (Fin d))} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone (polyhedralSetLp A b) xStar ⊆
      (PointedCone.hull ℝ (D : Set (EuclideanSpace ℝ (Fin d))) : Set _))
    {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_drift : ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, R.mirrorMap (y n) = xStar := by
  obtain ⟨K, _, c, hc, hrate⟩ :=
    exists_norm_sub_le_rateFun_of_polyhedral_drift θ hR hxStar hD_unit hD_cone hx_lim hy_drift
  exact rateFun_bound_eventually_eq_of_rightSlope_ne_bot θ hne_bot hc hrate

/-- Uniform-constant steep lower rate bound: `k_lo > 0` and `c_lo > 0` depend only on
`(A, b, θ, R, xStar, C₁)` and are independent of the sequence `y`. -/
theorem exists_uniform_rateFun_le_of_steep_growth
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    (hact_ne : (activeCoords xStar.ofLp \ identZeroCoords (polyhedralSet A b)).Nonempty)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∀ y : ℕ → EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) →
      (∀ᶠ n : ℕ in Filter.atTop, ‖y n‖ ≤ C₁ * (n : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ := by
  classical
  rcases hact_ne with ⟨j₀, hj₀⟩
  obtain ⟨hj₀_act, hj₀_not_id⟩ := Finset.mem_sdiff.mp hj₀
  have hj₀_ex := hj₀_not_id; rw [mem_identZeroCoords_iff] at hj₀_ex; push Not at hj₀_ex
  rcases hj₀_ex with ⟨p, hp_mem, hp0⟩
  have hp_prop := (mem_polyhedralSet_iff A b p).mp hp_mem
  have hpj₀ : 0 < p j₀ := lt_of_le_of_ne (hp_prop.2 j₀) (Ne.symm hp0)
  let w : Fin d → ℝ := p - xStar.ofLp; let wLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hwA : A.mulVec w = 0 := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, hp_prop.1, ((mem_polyhedralSetLp_iff A b xStar).mp hxStar).1, sub_self]
  have hw_id : ∀ j ∈ identZeroCoords (polyhedralSet A b), w j = 0 := fun j hj ↦ by
    simp [w, (mem_identZeroCoords_iff _ j).mp hj p hp_mem,
      (mem_identZeroCoords_iff _ j).mp hj xStar.ofLp (ofLp_mem_polyhedralSet hxStar)]
  have hw_act : ∀ j ∈ activeCoords xStar.ofLp, 0 ≤ w j := fun j hj ↦ by
    change 0 ≤ p j - xStar j; linarith [(mem_activeCoords_iff _ j).mp hj, hp_prop.2 j]
  have hwj₀ : w j₀ = p j₀ := by
    change p j₀ - xStar j₀ = p j₀; linarith [(mem_activeCoords_iff _ j₀).mp hj₀_act]
  let R₀ := θ.regularizer A b R.nonempty R.isCompact
  have hsteep := θ.isSteep_regularizer_of_rightSlope_eq_bot hbot A b R.nonempty R.isCompact
  let nonact := Finset.univ.filter fun j : Fin d ↦ j ∉ activeCoords xStar.ofLp
  obtain ⟨B, _, M_na, hM_na_nn, hx_le_B, hnonact_pos, hM_na⟩ :=
    polyhedral_nonact_setup θ R hxStar
  have htend_bot : Tendsto (fun s : ℝ ↦ ((deriv θ.toFun s : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ⊥) := by
    simpa [hbot] using θ.tendsto_deriv_nhdsGT_zero
  have hmem_Ioo : {s : ℝ | deriv θ.toFun s ≤ 0} ∈ 𝓝[>] 0 :=
    (htend_bot.eventually (gt_mem_nhds (EReal.bot_lt_coe (0 : ℝ)))).mono fun _ hs ↦
      (EReal.coe_lt_coe_iff.mp hs).le
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset (s := {s : ℝ | deriv θ.toFun s ≤ 0})).mp hmem_Ioo
  let M_tot : ℝ := M_na * ∑ j : Fin d, |w j|; obtain ⟨N, hN⟩ := exists_nat_ge M_tot
  have hev_M : ∀ᶠ n : ℕ in Filter.atTop, M_tot ≤ (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans (Nat.cast_le.mpr hn)⟩
  let c_lo : ℝ := (C₁ * ‖wLp‖ + 1) / p j₀
  refine ⟨1, zero_lt_one, c_lo, div_pos (by positivity) hpj₀, fun y hx_lim hev_growth ↦ ?_⟩
  have hx_pos_all : ∀ n : ℕ, ∀ j : Fin d,
      j ∉ identZeroCoords (polyhedralSet A b) → 0 < R.mirrorMap (y n) j := fun n j hj ↦ by
    have hmem_prox : R.mirrorMap (y n) ∈ proxDom (polyhedralSetLp A b) R₀ := by
      rw [mirrorMap_eq_of_eq (R₂ := R₀) (fun z hz ↦ by
        rw [hR z hz, decomposableReg_def, θ.regularizer_apply]) (y n),
        ← R₀.range_mirrorMap_eq_proxDom]
      exact ⟨y n, rfl⟩
    rw [isSteep_iff.mp hsteep, intrinsicInterior_polyhedralSetLp] at hmem_prox
    exact hmem_prox.2 j hj
  have hev_act_small : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ j ∈ activeCoords xStar.ofLp, R.mirrorMap (y n) j < δ := by
    rw [Filter.eventually_all]; intro j; by_cases hj : j ∈ activeCoords xStar.ofLp
    · have hcomp : Tendsto (fun n ↦ R.mirrorMap (y n) j) Filter.atTop (𝓝 (xStar j)) :=
        (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hx_lim
      rw [(mem_activeCoords_iff _ j).mp hj] at hcomp
      exact (hcomp.eventually (gt_mem_nhds hδ_pos)).mono fun _ hn _ ↦ hn
    · exact .of_forall fun _ h ↦ absurd h hj
  filter_upwards [hev_act_small, eventually_nonact_ge_half nonact hnonact_pos hx_lim,
    hev_growth, hev_M] with n hn_act hn_na hn_grow hn_M
  set x := R.mirrorMap (y n)
  have hx_mem : x ∈ polyhedralSetLp A b := R.mirrorMap_mem (y n)
  have hx_prop := (mem_polyhedralSetLp_iff A b x).mp hx_mem
  have hfermat := sum_deriv_mul_eq_inner_of_mem_regSubdiff θ hR
    (R.mirrorMap_mem_regSubdiff (y n)) hwA fun j hwj ↦
      hx_pos_all n j fun hmem ↦ hwj (hw_id j hmem)
  have hinner_ge : -(C₁ * ‖wLp‖) * (n : ℝ) ≤ ⟪y n, wLp⟫_ℝ := by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (y n) wLp)).1
    nlinarith [norm_nonneg wLp, hn_grow]
  have hsplit := sum_if_mul_split θ x xStar.ofLp w
    (identZeroCoords_subset_activeCoords (ofLp_mem_polyhedralSet hxStar)) hw_id
  have hna_abs : ∑ j ∈ nonact, deriv θ.toFun (x j) * w j ≤ M_tot :=
    (le_abs_self _).trans (abs_sum_nonact_le θ x w nonact hM_na_nn fun j hj ↦
      hM_na j hj (x j) ⟨hn_na j hj, hx_le_B x hx_mem j⟩)
  have hterm_nonpos : ∀ j ∈ activeCoords xStar.ofLp \ identZeroCoords (polyhedralSet A b),
      deriv θ.toFun (x j) * w j ≤ 0 := fun j hj ↦
    mul_nonpos_of_nonpos_of_nonneg
      (hδ_le ⟨hx_pos_all n j (Finset.mem_sdiff.mp hj).2, hn_act j (Finset.mem_sdiff.mp hj).1⟩)
      (hw_act j (Finset.mem_sdiff.mp hj).1)
  have hj₀_mul_ge :
      ∑ j ∈ activeCoords xStar.ofLp \ identZeroCoords (polyhedralSet A b),
          deriv θ.toFun (x j) * w j ≤ deriv θ.toFun (x j₀) * w j₀ := by
    have hs := Finset.single_le_sum (fun j hj ↦ neg_nonneg.mpr (hterm_nonpos j hj)) hj₀
    rw [Finset.sum_neg_distrib] at hs; linarith
  have hj₀_deriv_ge : -c_lo * (n : ℝ) ≤ deriv θ.toFun (x j₀) := by
    have hmul_ge : -(C₁ * ‖wLp‖ + 1) * (n : ℝ) ≤ deriv θ.toFun (x j₀) * p j₀ := by
      rw [← hwj₀]; linarith
    have := (div_le_iff₀ hpj₀).mpr hmul_ge
    rwa [show -(C₁ * ‖wLp‖ + 1) * (n : ℝ) / p j₀ = -c_lo * (n : ℝ) by dsimp only [c_lo]; ring]
      at this
  have hxj₀_ge := θ.rateFun_le_of_le_deriv (hx_pos_all n j₀ hj₀_not_id) hj₀_deriv_ge
  have hle : |x j₀ - xStar j₀| ≤ ‖x - xStar‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - xStar) j₀
  rw [(mem_activeCoords_iff _ j₀).mp hj₀_act, sub_zero, abs_of_nonneg (hx_prop.2 j₀)] at hle
  simpa only [one_mul] using hxj₀_ge.trans hle

/-- Steep two-sided lower rate bound: when `θ.rightSlope = ⊥`, at least one active coordinate
at `xStar` is not identically zero on `polyhedralSet A b`, `R.mirrorMap (y n) → xStar`, and
`‖y n‖ ≤ C₁ * n` eventually, there exist `k_lo > 0` and `c_lo > 0` such that
`k_lo * θ.rateFun (-c_lo * n) ≤ ‖R.mirrorMap (y n) - xStar‖` eventually. -/
theorem exists_rateFun_le_norm_sub_of_steep_growth
    {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (EuclideanSpace ℝ (Fin d)) (polyhedralSetLp A b)}
    (hR : ∀ x ∈ polyhedralSetLp A b, R x = decomposableReg θ d x)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ polyhedralSetLp A b)
    (hact_ne : (activeCoords xStar.ofLp \ identZeroCoords (polyhedralSet A b)).Nonempty)
    {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_lim : Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar))
    (hy_growth : ∃ C₁ > 0, ∀ᶠ n : ℕ in Filter.atTop, ‖y n‖ ≤ C₁ * (n : ℝ)) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∀ᶠ n : ℕ in Filter.atTop,
      k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤ ‖R.mirrorMap (y n) - xStar‖ := by
  rcases hy_growth with ⟨C₁, hC₁, hev⟩
  obtain ⟨k_lo, hk_lo, c_lo, hc_lo, hunif⟩ :=
    exists_uniform_rateFun_le_of_steep_growth θ hbot hR hxStar hact_ne hC₁
  exact ⟨k_lo, hk_lo, c_lo, hc_lo, hunif y hx_lim hev⟩

end PolyhedralRates

end Papers.arxiv_2512_08138
