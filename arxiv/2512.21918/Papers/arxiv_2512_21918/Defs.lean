module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.Order.Interval.Finite
public import TauCeti.Topology.Order.Interval

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Classical Problem of the Calculus of Variations: Definitions and Necessary Conditions

Core variational framework on a compact interval `[t₀, t₁]` (`t₀ < t₁`) in a complete real inner
product space `E` (in particular `EuclideanSpace ℝ (Fin n)`):

- Piecewise smooth (`KC¹([t₀, t₁], E)`) trajectories and fixed-endpoint admissible curves;
- The variational action functional `S(L)(x) = ∫ t in t₀..t₁, L t (x t) (deriv x t)`;
- Uniform (`C([t₀, t₁], E)`) and essential-supremum (`L^∞([t₀, t₁], E)`) norms, together with
  absolute, strong local, and weak local minimality;
- Canonical partial gradients `gradX`, `gradY` and second partial operators `hessX`, `hessY`;
- The first variation `firstVariation`, integral Euler equation / extremal condition,
  Weierstrass--Erdmann corner conditions, and the Weierstrass and Legendre necessary conditions.

## Main declarations

* `Papers.arxiv_2512_21918.IsPiecewiseSmooth`: piecewise `C¹` trajectories on `[t₀, t₁]`.
* `Papers.arxiv_2512_21918.IsAdmissible`: piecewise smooth trajectories with fixed endpoints.
* `Papers.arxiv_2512_21918.action`: the integral action functional `S(L)(x)`.
* `Papers.arxiv_2512_21918.supNormOn`, `Papers.arxiv_2512_21918.essSupNormOn`: uniform and
  `L^∞` norms on `[t₀, t₁]`.
* `Papers.arxiv_2512_21918.IsAbsMin`, `Papers.arxiv_2512_21918.IsStrongLocalMin`,
  `Papers.arxiv_2512_21918.IsWeakLocalMin`: global, strong local, and weak local minima.
* `Papers.arxiv_2512_21918.gradX`, `Papers.arxiv_2512_21918.gradY`,
  `Papers.arxiv_2512_21918.hessX`, `Papers.arxiv_2512_21918.hessY`: canonical partial
  derivatives of the integrand.
* `Papers.arxiv_2512_21918.IsIntegrandC1On`, `Papers.arxiv_2512_21918.IsIntegrandC2XOn`:
  continuous differentiability hypotheses for integrands on `[t₀, t₁] × E × E`.
* `Papers.arxiv_2512_21918.firstVariation`, `Papers.arxiv_2512_21918.IsExtremal`: first
  variation and extremal characterization.
* `Papers.arxiv_2512_21918.weierstrassE`, `Papers.arxiv_2512_21918.weierstrassAlong`:
  the Weierstrass excess function.

## Source correspondence

Formalizes Section 1 (equations `(1.1)`--`(1.9)`) of
`elsarticle-template_09.tex` (`arXiv:2512.21918v1`).
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2512_21918

section PiecewiseSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` belongs to the piecewise smooth class `KC¹([t₀, t₁], E)` when it is
continuous on `[t₀, t₁]` and `C¹` on every closed subinterval whose interior avoids a finite
corner set in `(t₀, t₁)`. -/
def IsPiecewiseSmooth (t₀ t₁ : ℝ) (x : ℝ → E) : Prop :=
  TauCeti.IsPiecewiseC1On x t₀ t₁

/-- Unfolding lemma for `IsPiecewiseSmooth`. -/
theorem isPiecewiseSmooth_def {t₀ t₁ : ℝ} {x : ℝ → E} :
    IsPiecewiseSmooth t₀ t₁ x ↔ TauCeti.IsPiecewiseC1On x t₀ t₁ :=
  Iff.rfl

/-- Every piecewise smooth curve on `[t₀, t₁]` is continuous on `[t₀, t₁]`. -/
theorem IsPiecewiseSmooth.continuousOn {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) : ContinuousOn x (uIcc t₀ t₁) :=
  TauCeti.IsPiecewiseC1On.continuousOn hx

/-- A curve that is `C¹` on `[t₀, t₁]` is piecewise smooth on `[t₀, t₁]`. -/
theorem IsPiecewiseSmooth.of_contDiffOn {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : ContDiffOn ℝ 1 x (uIcc t₀ t₁)) : IsPiecewiseSmooth t₀ t₁ x :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn hx

/-- Sum of two piecewise smooth curves is piecewise smooth. -/
theorem IsPiecewiseSmooth.add {t₀ t₁ : ℝ} {x y : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) (hy : IsPiecewiseSmooth t₀ t₁ y) :
    IsPiecewiseSmooth t₀ t₁ (fun t ↦ x t + y t) :=
  TauCeti.IsPiecewiseC1On.add hx hy

/-- Difference of two piecewise smooth curves is piecewise smooth. -/
theorem IsPiecewiseSmooth.sub {t₀ t₁ : ℝ} {x y : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) (hy : IsPiecewiseSmooth t₀ t₁ y) :
    IsPiecewiseSmooth t₀ t₁ (fun t ↦ x t - y t) :=
  TauCeti.IsPiecewiseC1On.sub hx hy

/-- Scalar multiple of a piecewise smooth curve is piecewise smooth. -/
theorem IsPiecewiseSmooth.smul {t₀ t₁ : ℝ} (c : ℝ) {x : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) :
    IsPiecewiseSmooth t₀ t₁ (fun t ↦ c • x t) :=
  TauCeti.IsPiecewiseC1On.const_smul c hx

/-- Restricting a piecewise smooth curve to a subinterval preserves piecewise smoothness. -/
theorem IsPiecewiseSmooth.mono {t₀ t₁ c d : ℝ} {x : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) (hsub : uIcc c d ⊆ uIcc t₀ t₁) :
    IsPiecewiseSmooth c d x :=
  TauCeti.IsPiecewiseC1On.mono hx hsub

/-- Concatenating two piecewise smooth curves at a shared interior point produces a piecewise
smooth curve. -/
theorem IsPiecewiseSmooth.if_le {t₀ m t₁ : ℝ} {x y : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ m x) (hy : IsPiecewiseSmooth m t₁ y)
    (h₁ : t₀ ≤ m) (h₂ : m ≤ t₁) (hm : x m = y m) :
    IsPiecewiseSmooth t₀ t₁ (fun t ↦ if t ≤ m then x t else y t) :=
  TauCeti.IsPiecewiseC1On.if_le hx hy h₁ h₂ hm

/-- Extracting the finite corner set of a piecewise smooth curve on `[t₀, t₁]` (`t₀ < t₁`),
together with `C¹` regularity on corner-free pieces, interior differentiability, and continuity
of `deriv x` away from the corner points and endpoints. -/
theorem IsPiecewiseSmooth.exists_corners {t₀ t₁ : ℝ} {x : ℝ → E}
    (ht : t₀ < t₁) (hx : IsPiecewiseSmooth t₀ t₁ x) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      (∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
        ContDiffOn ℝ 1 x (Icc c d)) ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ x t) ∧
      ContinuousOn (deriv x) (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
  obtain ⟨τ, hτsub, hC1⟩ := TauCeti.IsPiecewiseC1On.exists_breakpoints hx
  rw [min_eq_left ht.le, max_eq_right ht.le] at hτsub
  have hC1' : ∀ c d : ℝ, Icc c d ⊆ Icc t₀ t₁ → Disjoint (τ : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 x (Icc c d) := fun c d hcd hdisj ↦ hC1 c d (uIcc_of_le ht.le ▸ hcd) hdisj
  have hdiff : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ x t := fun t hmem ↦ by
    obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
      TauCeti.exists_Icc_subset_uIcc_disjoint (a := t₀) (b := t₁) τ.finite_toSet.isClosed
        (by
          simpa [min_eq_left ht.le, max_eq_right ht.le] using hmem.1)
        hmem.2
    exact ((hC1 c d hsub hdisj).differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds htcd.1 htcd.2)
  have hcont : ContinuousOn (deriv x) (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
    intro t htmem
    obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
      TauCeti.exists_Icc_subset_uIcc_disjoint (a := t₀) (b := t₁)
        τ.finite_toSet.isClosed (by simpa [min_eq_left ht.le, max_eq_right ht.le] using htmem.1)
        htmem.2
    have hcd' : c < d := htcd.1.trans htcd.2
    have hcontw : ContinuousOn (derivWithin x (Icc c d)) (Icc c d) :=
      (hC1' c d (uIcc_of_le ht.le ▸ hsub) hdisj).continuousOn_derivWithin
        (uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')) le_rfl
    have heq : EqOn (derivWithin x (Icc c d)) (deriv x) (Ioo c d) := fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hcat : ContinuousAt (deriv x) t :=
      ((hcontw.continuousWithinAt (Ioo_subset_Icc_self htcd)).continuousAt
        (Icc_mem_nhds htcd.1 htcd.2)).congr
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds htcd.1 htcd.2) fun s hs ↦ heq hs)
    exact hcat.continuousWithinAt
  exact ⟨τ, hτsub, hC1', hdiff, hcont⟩

/-- Derivative of a piecewise smooth curve is interval-integrable on `[t₀, t₁]`. -/
theorem IsPiecewiseSmooth.intervalIntegrable_deriv {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) :
    IntervalIntegrable (fun t ↦ deriv x t) volume t₀ t₁ :=
  TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv hx

/-- Derivative of a piecewise smooth curve has bounded image on `[t₀, t₁]`. -/
theorem IsPiecewiseSmooth.isBounded_image_deriv {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : IsPiecewiseSmooth t₀ t₁ x) :
    Bornology.IsBounded ((fun t ↦ deriv x t) '' uIcc t₀ t₁) :=
  TauCeti.IsPiecewiseC1On.isBounded_image_deriv hx

/-- Fundamental theorem of calculus for piecewise smooth curves:
`∫ t in a..b, deriv x t = x b - x a` for any `[a, b] ⊆ [t₀, t₁]`. -/
theorem IsPiecewiseSmooth.integral_deriv_eq_sub [CompleteSpace E] {t₀ t₁ a b : ℝ} {x : ℝ → E}
    (ht : t₀ < t₁) (hx : IsPiecewiseSmooth t₀ t₁ x) (hab : a ≤ b)
    (ha : a ∈ Icc t₀ t₁) (hb : b ∈ Icc t₀ t₁) :
    ∫ t in a..b, deriv x t = x b - x a := by
  obtain ⟨τ, -, hC1, -⟩ := hx.exists_corners ht
  have hsub0 : Icc a b ⊆ Icc t₀ t₁ := fun t ht' ↦ ⟨ha.1.trans ht'.1, ht'.2.trans hb.2⟩
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
    (Q := fun c d ↦ ∫ t in c..d, deriv x t = x d - x c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) hab hsub0
  · rcases eq_or_lt_of_le hcd with rfl | hcd'
    · simp
    have hcont : ContinuousOn x (Icc c d) :=
      (uIcc_of_le ht.le ▸ hx.continuousOn).mono hsub
    have hC1cd := (hC1 c d hsub hdisj).mono (uIcc_of_le hcd).le
    have hint : IntervalIntegrable (fun t ↦ deriv x t) volume c d :=
      hC1cd.intervalIntegrable_deriv le_rfl
    have hderiv : ∀ t ∈ Ioo c d, HasDerivAt x (deriv x t) t := fun t ht' ↦
      ((hC1 c d hsub hdisj).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht'.1 ht'.2) |>.hasDerivAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hcont hderiv hint
  · have hcm_sub : uIcc c m ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le hcm, uIcc_of_le ht.le]
      exact (Icc_subset_Icc_right hmd).trans hsub
    have hmd_sub : uIcc m d ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le hmd, uIcc_of_le ht.le]
      exact (Icc_subset_Icc_left hcm).trans hsub
    have hint₁ : IntervalIntegrable (fun t ↦ deriv x t) volume c m :=
      (hx.mono hcm_sub).intervalIntegrable_deriv
    have hint₂ : IntervalIntegrable (fun t ↦ deriv x t) volume m d :=
      (hx.mono hmd_sub).intervalIntegrable_deriv
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, h₁, h₂]
    abel

/-- The set `D` of admissible curves: piecewise smooth curves on `[t₀, t₁]` satisfying the
boundary conditions `x t₀ = x₀` and `x t₁ = x₁`. -/
def IsAdmissible (t₀ t₁ : ℝ) (x₀ x₁ : E) (x : ℝ → E) : Prop :=
  IsPiecewiseSmooth t₀ t₁ x ∧ x t₀ = x₀ ∧ x t₁ = x₁

/-- Unfolding lemma for `IsAdmissible`. -/
theorem isAdmissible_def {t₀ t₁ : ℝ} {x₀ x₁ : E} {x : ℝ → E} :
    IsAdmissible t₀ t₁ x₀ x₁ x ↔ IsPiecewiseSmooth t₀ t₁ x ∧ x t₀ = x₀ ∧ x t₁ = x₁ :=
  Iff.rfl

/-- An admissible curve is piecewise smooth. -/
theorem IsAdmissible.isPiecewiseSmooth {t₀ t₁ : ℝ} {x₀ x₁ : E} {x : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) : IsPiecewiseSmooth t₀ t₁ x :=
  hx.1

/-- An admissible curve satisfies the initial boundary condition `x t₀ = x₀`. -/
theorem IsAdmissible.left_eq {t₀ t₁ : ℝ} {x₀ x₁ : E} {x : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) : x t₀ = x₀ :=
  hx.2.1

/-- An admissible curve satisfies the terminal boundary condition `x t₁ = x₁`. -/
theorem IsAdmissible.right_eq {t₀ t₁ : ℝ} {x₀ x₁ : E} {x : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) : x t₁ = x₁ :=
  hx.2.2

/-- Difference of two admissible curves is a zero-boundary piecewise smooth variation. -/
theorem IsAdmissible.sub_admissible_zero {t₀ t₁ : ℝ} {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    IsAdmissible t₀ t₁ 0 0 (fun t ↦ x t - xbar t) :=
  ⟨hx.1.sub hxbar.1, sub_eq_zero.2 (hx.2.1.trans hxbar.2.1.symm),
    sub_eq_zero.2 (hx.2.2.trans hxbar.2.2.symm)⟩

/-- Adding a zero-boundary variation to an admissible curve yields an admissible curve. -/
theorem IsAdmissible.add_zero_boundary {t₀ t₁ : ℝ} {x₀ x₁ : E} {xbar dx : ℝ → E}
    (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) (hdx : IsAdmissible t₀ t₁ 0 0 dx) :
    IsAdmissible t₀ t₁ x₀ x₁ (fun t ↦ xbar t + dx t) :=
  ⟨hxbar.1.add hdx.1, by simp [hxbar.2.1, hdx.2.1], by simp [hxbar.2.2, hdx.2.2]⟩

end PiecewiseSmooth

section NormsAndMinima

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform supremum norm `‖f‖_{C([t₀, t₁], E)} = sSup {‖f t‖ | t ∈ [t₀, t₁]}` on `[t₀, t₁]`. -/
noncomputable def supNormOn (t₀ t₁ : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖f t‖) '' Icc t₀ t₁)

/-- Unfolding lemma for `supNormOn`. -/
theorem supNormOn_def (t₀ t₁ : ℝ) (f : ℝ → E) :
    supNormOn t₀ t₁ f = sSup ((fun t ↦ ‖f t‖) '' Icc t₀ t₁) :=
  rfl

/-- Essential supremum norm `‖g‖_{L^∞([t₀, t₁], E)}` with respect to Lebesgue measure restricted
to `[t₀, t₁]`. -/
noncomputable def essSupNormOn (t₀ t₁ : ℝ) (g : ℝ → E) : ℝ :=
  ((essSup (fun t ↦ ‖g t‖₊) (volume.restrict (Icc t₀ t₁)) : ℝ≥0) : ℝ)

/-- Unfolding lemma for `essSupNormOn`. -/
theorem essSupNormOn_def (t₀ t₁ : ℝ) (g : ℝ → E) :
    essSupNormOn t₀ t₁ g =
      ((essSup (fun t ↦ ‖g t‖₊) (volume.restrict (Icc t₀ t₁)) : ℝ≥0) : ℝ) :=
  rfl

/-- Almost-everywhere congruence on `[t₀, t₁]` preserves `essSupNormOn`. -/
theorem essSupNormOn_congr_ae {t₀ t₁ : ℝ} {g₁ g₂ : ℝ → E}
    (h : g₁ =ᵐ[volume.restrict (Icc t₀ t₁)] g₂) :
    essSupNormOn t₀ t₁ g₁ = essSupNormOn t₀ t₁ g₂ := by
  simp only [essSupNormOn]
  congr 1
  exact essSup_congr_ae (h.fun_comp (‖·‖₊))

/-- Nonnegativity of `essSupNormOn`. -/
theorem essSupNormOn_nonneg (t₀ t₁ : ℝ) (g : ℝ → E) :
    0 ≤ essSupNormOn t₀ t₁ g :=
  NNReal.coe_nonneg _

/-- Characterization of `supNormOn t₀ t₁ f ≤ δ` (`0 ≤ δ`) for `f` continuous on `[t₀, t₁]`. -/
theorem supNormOn_le_iff {t₀ t₁ δ : ℝ} (ht : t₀ ≤ t₁) {f : ℝ → E}
    (hf : ContinuousOn f (Icc t₀ t₁)) :
    supNormOn t₀ t₁ f ≤ δ ↔ ∀ t ∈ Icc t₀ t₁, ‖f t‖ ≤ δ := by
  have hne : ((fun t ↦ ‖f t‖) '' Icc t₀ t₁).Nonempty :=
    ⟨‖f t₀‖, mem_image_of_mem _ (left_mem_Icc.2 ht)⟩
  have hbdd : BddAbove ((fun t ↦ ‖f t‖) '' Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  rw [supNormOn, csSup_le_iff hbdd hne]
  aesop

/-- Pointwise bound `‖f t‖ ≤ supNormOn t₀ t₁ f` for continuous functions on `[t₀, t₁]`. -/
theorem norm_le_supNormOn {t₀ t₁ : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖f t‖ ≤ supNormOn t₀ t₁ f := by
  have hbdd : BddAbove ((fun s ↦ ‖f s‖) '' Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  exact le_csSup hbdd (mem_image_of_mem _ ht)

/-- Nonnegativity of `supNormOn` on nonempty intervals. -/
theorem supNormOn_nonneg {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (f : ℝ → E) :
    0 ≤ supNormOn t₀ t₁ f := by
  by_cases hbdd : BddAbove ((fun s ↦ ‖f s‖) '' Icc t₀ t₁)
  · exact le_trans (norm_nonneg (f t₀)) (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.2 ht)))
  · simp [supNormOn, Real.sSup_of_not_bddAbove hbdd]

/-- Helper: the complement of `Ioo t₀ t₁ \ τ` in `Icc t₀ t₁` is countable. -/
private theorem countable_Icc_sdiff_Ioo_sdiff {t₀ t₁ : ℝ} (τ : Finset ℝ) :
    (Icc t₀ t₁ \ (Ioo t₀ t₁ \ (τ : Set ℝ))).Countable := by
  have hsub : Icc t₀ t₁ \ (Ioo t₀ t₁ \ (τ : Set ℝ)) ⊆ (τ : Set ℝ) ∪ {t₀, t₁} := by
    intro t ⟨ht1, ht2⟩
    by_cases htmem : t ∈ (τ : Set ℝ)
    · exact Or.inl htmem
    · have hnIoo : t ∉ Ioo t₀ t₁ := fun h ↦ ht2 ⟨h, htmem⟩
      rcases eq_or_lt_of_le ht1.1 with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le ht1.2 with rfl | hgt
        · exact Or.inr (Or.inr rfl)
        · exact absurd ⟨hlt, hgt⟩ hnIoo
  exact (τ.finite_toSet.union (Set.toFinite {t₀, t₁})).countable.mono hsub

/-- Characterization of `essSupNormOn t₀ t₁ g ≤ δ` for bounded piecewise-continuous `g`. -/
theorem essSupNormOn_le_iff_of_piecewiseContinuous {t₀ t₁ δ : ℝ} (hδ : 0 ≤ δ)
    {g : ℝ → E} (τ : Finset ℝ) (hbdd : Bornology.IsBounded (g '' Icc t₀ t₁))
    (hcont : ContinuousOn g (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    essSupNormOn t₀ t₁ g ≤ δ ↔ ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ‖g t‖ ≤ δ := by
  set μ := volume.restrict (Icc t₀ t₁)
  let δnn : ℝ≥0 := Real.toNNReal δ
  have hδeq : (δnn : ℝ) = δ := Real.coe_toNNReal δ hδ
  have hcompl : (Icc t₀ t₁ \ (Ioo t₀ t₁ \ (τ : Set ℝ))).Countable :=
    countable_Icc_sdiff_Ioo_sdiff τ
  rw [essSupNormOn, ← hδeq, NNReal.coe_le_coe]
  constructor
  · intro hle t htmem
    obtain ⟨C, hCpos, hC⟩ := hbdd.exists_pos_norm_le
    let Cnn : ℝ≥0 := Real.toNNReal C
    have hbdd_under :
        Filter.IsBoundedUnder (fun x y : ℝ≥0 ↦ x ≤ y) (ae μ) (fun s ↦ ‖g s‖₊) := by
      refine ⟨Cnn, Filter.eventually_map.2 <| ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsIcc
      exact (hC _ (mem_image_of_mem g hsIcc)).trans_eq (Real.coe_toNNReal C hCpos.le).symm
    have hae : ∀ᵐ s ∂μ, ‖g s‖ ≤ δ := by
      filter_upwards [ae_le_essSup hbdd_under] with s hs
      exact (NNReal.coe_le_coe.2 (hs.trans hle)).trans_eq hδeq
    by_contra hgt
    push Not at hgt
    have hopen_sdiff : IsOpen (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      isOpen_Ioo.sdiff τ.finite_toSet.isClosed
    have hcont_at : ContinuousAt (fun s ↦ ‖g s‖) t :=
      (hcont.continuousWithinAt htmem).norm.continuousAt (hopen_sdiff.mem_nhds htmem)
    obtain ⟨r, hrpos, hrball⟩ := Metric.tendsto_nhds_nhds.1 hcont_at.tendsto
      (‖g t‖ - δ) (sub_pos.2 (hδeq ▸ hgt))
    have hopen_ball : IsOpen (Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ))) :=
      Metric.isOpen_ball.inter hopen_sdiff
    have hnonempty : (Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ))).Nonempty :=
      ⟨t, Metric.mem_ball_self hrpos, htmem⟩
    have hsub_icc : Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ)) ⊆ Icc t₀ t₁ :=
      inter_subset_right.trans (sdiff_subset.trans Ioo_subset_Icc_self)
    have hpos_meas : 0 < μ (Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ))) := by
      rw [Measure.restrict_apply hopen_ball.measurableSet, inter_eq_self_of_subset_left hsub_icc]
      exact hopen_ball.measure_pos volume hnonempty
    have hae_sub : ∀ᵐ s ∂volume,
        s ∈ Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ)) → ‖g s‖ ≤ δ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae] with s hs hmem'
      exact hs (sdiff_subset.trans Ioo_subset_Icc_self hmem'.2)
    have hzero_meas : μ (Metric.ball t r ∩ (Ioo t₀ t₁ \ (τ : Set ℝ))) = 0 := by
      rw [Measure.restrict_apply hopen_ball.measurableSet, inter_eq_self_of_subset_left hsub_icc]
      refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.1 hae_sub)
      push Not
      refine ⟨hs, ?_⟩
      have hdist := hrball hs.1
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
    exact hpos_meas.ne' hzero_meas
  · intro hpt
    refine essSup_le_of_ae_le δnn ?_
    change ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), ‖g t‖₊ ≤ δnn
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcompl.ae_notMem volume] with t htnot htIcc
    by_cases htmem : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)
    · exact NNReal.coe_le_coe.1 (hpt t htmem)
    · exact absurd ⟨htIcc, htmem⟩ htnot

/-- The classical variational action functional `S(L)(x) = ∫ t in t₀..t₁, L t (x t) (deriv x t)`. -/
noncomputable def action [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x : ℝ → E) : ℝ :=
  TauCeti.lagrangianAction (fun t pv ↦ L t pv.1 pv.2) x t₀ t₁

/-- Bridge between `action` and `TauCeti.lagrangianAction`. -/
theorem action_eq_lagrangianAction [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ)
    (x : ℝ → E) :
    action L t₀ t₁ x = TauCeti.lagrangianAction (fun t pv ↦ L t pv.1 pv.2) x t₀ t₁ :=
  rfl

/-- Unfolding lemma for `action`. -/
theorem action_def [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x : ℝ → E) :
    action L t₀ t₁ x = ∫ t in t₀..t₁, L t (x t) (deriv x t) :=
  TauCeti.lagrangianAction_def _ x t₀ t₁

/-- Action over a degenerate interval `[t₀, t₀]` vanishes. -/
@[simp, grind =]
theorem action_same [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ : ℝ) (x : ℝ → E) :
    action L t₀ t₀ x = 0 :=
  TauCeti.lagrangianAction_same _ x t₀

/-- An admissible trajectory `xbar` is an absolute minimum if `S(L)(x) ≥ S(L)(xbar)` for all
admissible trajectories `x`. -/
def IsAbsMin [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) : Prop :=
  IsAdmissible t₀ t₁ x₀ x₁ xbar ∧
    ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x → action L t₀ t₁ x ≥ action L t₀ t₁ xbar

/-- An admissible trajectory `xbar` is a strong local minimum if there exists `δ > 0` such that
`S(L)(x) ≥ S(L)(xbar)` for all admissible `x` with `‖x - xbar‖_{C([t₀, t₁], E)} ≤ δ`. -/
def IsStrongLocalMin [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) : Prop :=
  IsAdmissible t₀ t₁ x₀ x₁ xbar ∧
    ∃ δ > 0, ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x →
      supNormOn t₀ t₁ (fun t ↦ x t - xbar t) ≤ δ →
      action L t₀ t₁ x ≥ action L t₀ t₁ xbar

/-- An admissible trajectory `xbar` is a weak local minimum if there exists `δ > 0` such that
`S(L)(x) ≥ S(L)(xbar)` for all admissible `x` with
`max ‖x - xbar‖_{C([t₀, t₁], E)} ‖deriv x - deriv xbar‖_{L^∞([t₀, t₁], E)} ≤ δ`. -/
def IsWeakLocalMin [NormedSpace ℝ E] (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) : Prop :=
  IsAdmissible t₀ t₁ x₀ x₁ xbar ∧
    ∃ δ > 0, ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x →
      max (supNormOn t₀ t₁ (fun t ↦ x t - xbar t))
        (essSupNormOn t₀ t₁ (fun t ↦ deriv x t - deriv xbar t)) ≤ δ →
      action L t₀ t₁ x ≥ action L t₀ t₁ xbar

/-- Every absolute minimum is a strong local minimum. -/
theorem IsAbsMin.isStrongLocalMin [NormedSpace ℝ E] {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (h : IsAbsMin L t₀ t₁ x₀ x₁ xbar) :
    IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar :=
  ⟨h.1, 1, zero_lt_one, fun x hx _ ↦ h.2 x hx⟩

/-- Every strong local minimum is a weak local minimum. -/
theorem IsStrongLocalMin.isWeakLocalMin [NormedSpace ℝ E] {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (h : IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar) :
    IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar := by
  obtain ⟨hxbar, δ, hδ, hmin⟩ := h
  exact ⟨hxbar, δ, hδ, fun x hx hmax ↦ hmin x hx ((le_max_left _ _).trans hmax)⟩

/-- Every absolute minimum is a weak local minimum. -/
theorem IsAbsMin.isWeakLocalMin [NormedSpace ℝ E] {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (h : IsAbsMin L t₀ t₁ x₀ x₁ xbar) :
    IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar :=
  h.isStrongLocalMin.isWeakLocalMin

end NormsAndMinima

/-- Action of the identically zero integrand vanishes. -/
@[simp, grind =]
theorem action_zero_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ t₁ : ℝ) (x : ℝ → E) :
    action (fun _ _ _ ↦ 0) t₀ t₁ x = 0 :=
  (action_def _ t₀ t₁ x).trans intervalIntegral.integral_zero

section PartialDerivativesAndExtremals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Partial gradient `L_x(t, x, y)` of `L(t, x, y)` with respect to the state variable `x`. -/
noncomputable def gradX (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L t x' y) x)

/-- Partial gradient `L_{\dot{x}}(t, x, y)` of `L(t, x, y)` with respect to the velocity variable
`y`. -/
noncomputable def gradY (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L t x y') y)

/-- Second partial derivative operator `L_{xx}(t, x, y)` with respect to `x`. -/
noncomputable def hessX (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) : E →L[ℝ] E :=
  fderiv ℝ (fun x' ↦ gradX L t x' y) x

/-- Second partial derivative operator `L_{\dot{x}\dot{x}}(t, x, y)` with respect to `y`. -/
noncomputable def hessY (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) : E →L[ℝ] E :=
  fderiv ℝ (fun y' ↦ gradY L t x y') y

/-- Unfolding lemma for `gradX`. -/
theorem gradX_def (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) :
    gradX L t x y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L t x' y) x) :=
  rfl

/-- Unfolding lemma for `gradY`. -/
theorem gradY_def (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) :
    gradY L t x y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L t x y') y) :=
  rfl

/-- Unfolding lemma for `hessX`. -/
theorem hessX_def (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) :
    hessX L t x y = fderiv ℝ (fun x' ↦ gradX L t x' y) x :=
  rfl

/-- Unfolding lemma for `hessY`. -/
theorem hessY_def (L : ℝ → E → E → ℝ) (t : ℝ) (x y : E) :
    hessY L t x y = fderiv ℝ (fun y' ↦ gradY L t x y') y :=
  rfl

/-- Inner product with `gradX L t x y` equals the directional Fréchet derivative in `x`. -/
@[simp]
theorem inner_gradX_eq_fderiv (L : ℝ → E → E → ℝ) (t : ℝ) (x y v : E) :
    ⟪gradX L t x y, v⟫_ℝ = fderiv ℝ (fun x' ↦ L t x' y) x v := by
  simp [gradX]

/-- Inner product with `gradY L t x y` equals the directional Fréchet derivative in `y`. -/
@[simp]
theorem inner_gradY_eq_fderiv (L : ℝ → E → E → ℝ) (t : ℝ) (x y v : E) :
    ⟪gradY L t x y, v⟫_ℝ = fderiv ℝ (fun y' ↦ L t x y') y v := by
  simp [gradY]

/-- Identifying `gradX` from an explicit `HasFDerivAt` witness. -/
theorem gradX_eq_of_hasFDerivAt {L : ℝ → E → E → ℝ} {t : ℝ} {x y g : E}
    (h : HasFDerivAt (fun x' ↦ L t x' y) (innerSL ℝ g) x) :
    gradX L t x y = g := by
  apply ext_inner_right ℝ
  intro v
  simp [h.fderiv, innerSL_apply_apply]

/-- Identifying `gradY` from an explicit `HasFDerivAt` witness. -/
theorem gradY_eq_of_hasFDerivAt {L : ℝ → E → E → ℝ} {t : ℝ} {x y g : E}
    (h : HasFDerivAt (fun y' ↦ L t x y') (innerSL ℝ g) y) :
    gradY L t x y = g := by
  apply ext_inner_right ℝ
  intro v
  simp [h.fderiv, innerSL_apply_apply]

/-- Identifying `hessX` from an explicit `HasFDerivAt` witness for `gradX`. -/
theorem hessX_eq_of_hasFDerivAt {L : ℝ → E → E → ℝ} {t : ℝ} {x y : E} {H : E →L[ℝ] E}
    (h : HasFDerivAt (fun x' ↦ gradX L t x' y) H x) :
    hessX L t x y = H :=
  h.fderiv

/-- Identifying `hessY` from an explicit `HasFDerivAt` witness for `gradY`. -/
theorem hessY_eq_of_hasFDerivAt {L : ℝ → E → E → ℝ} {t : ℝ} {x y : E} {H : E →L[ℝ] E}
    (h : HasFDerivAt (fun y' ↦ gradY L t x y') H y) :
    hessY L t x y = H :=
  h.fderiv

/-- Continuous first-order partial differentiability of `L` in `(x, y)` on `[t₀, t₁] × E × E`. -/
def IsIntegrandC1On (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × E × E ↦ gradX L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × E × E ↦ gradY L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ x y : E, DifferentiableAt ℝ (fun x' ↦ L t x' y) x) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ x y : E, DifferentiableAt ℝ (fun y' ↦ L t x y') y) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ p : E × E, DifferentiableAt ℝ (fun q : E × E ↦ L t q.1 q.2) p)

/-- Joint Fréchet derivative of `(x, y) ↦ L t x y` in terms of `gradX` and `gradY`. -/
theorem IsIntegrandC1On.hasFDerivAt_prod {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (hL : IsIntegrandC1On L t₀ t₁) {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x y : E) :
    HasFDerivAt (fun q : E × E ↦ L t q.1 q.2)
      ((innerSL ℝ (gradX L t x y)).comp (fst ℝ E E) +
        (innerSL ℝ (gradY L t x y)).comp (snd ℝ E E)) (x, y) := by
  let f : E × E → ℝ := fun q ↦ L t q.1 q.2
  have hf : DifferentiableAt ℝ f (x, y) := hL.2.2.2.2.2 t ht (x, y)
  have hx_eq : fderiv ℝ f (x, y) ∘L inl ℝ E E = innerSL ℝ (gradX L t x y) := by
    have hinl : HasFDerivAt (fun x' : E ↦ (x', y)) (inl ℝ E E) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hcomp : HasFDerivAt (fun x' : E ↦ L t x' y) (fderiv ℝ f (x, y) ∘L inl ℝ E E) x :=
      hf.hasFDerivAt.comp (g := f) x hinl
    rw [gradX, hcomp.fderiv]
    ext v
    simp
  have hy_eq : fderiv ℝ f (x, y) ∘L inr ℝ E E = innerSL ℝ (gradY L t x y) := by
    have hinr : HasFDerivAt (fun y' : E ↦ (x, y')) (inr ℝ E E) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have hcomp : HasFDerivAt (fun y' : E ↦ L t x y') (fderiv ℝ f (x, y) ∘L inr ℝ E E) y :=
      hf.hasFDerivAt.comp (g := f) y hinr
    rw [gradY, hcomp.fderiv]
    ext v
    simp
  have hfderiv : fderiv ℝ f (x, y) =
      (innerSL ℝ (gradX L t x y)).comp (fst ℝ E E) +
        (innerSL ℝ (gradY L t x y)).comp (snd ℝ E E) := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    have hv : (v₁, v₂) = (inl ℝ E E) v₁ + (inr ℝ E E) v₂ := by
      rw [inl_apply, inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    conv_lhs => rw [hv]
    rw [map_add, ← ContinuousLinearMap.comp_apply, hx_eq,
      ← ContinuousLinearMap.comp_apply, hy_eq]
    simp
  simpa [hfderiv] using hf.hasFDerivAt

/-- Continuous second-order partial differentiability in `x` (together with `IsIntegrandC1On`)
on `[t₀, t₁] × E × E`. -/
def IsIntegrandC2XOn (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) : Prop :=
  IsIntegrandC1On L t₀ t₁ ∧
    ContinuousOn (fun p : ℝ × E × E ↦ hessX L p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) ∧
    (∀ t ∈ Icc t₀ t₁, ∀ x y : E, DifferentiableAt ℝ (fun x' ↦ gradX L t x' y) x)

/-- Any globally `C¹` integrand satisfies `IsIntegrandC1On`. -/
theorem IsIntegrandC1On.of_contDiff {L : ℝ → E → E → ℝ} (t₀ t₁ : ℝ)
    (hL : ContDiff ℝ 1 (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2)) :
    IsIntegrandC1On L t₀ t₁ := by
  let F : ℝ × E × E → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have hdiff : ∀ p, DifferentiableAt ℝ F p :=
    fun p ↦ (hL.differentiable one_ne_zero).differentiableAt
  have hfderiv : Continuous (fderiv ℝ F) := hL.continuous_fderiv one_ne_zero
  let jX : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inl ℝ E E)
  let jY : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inr ℝ E E)
  let jXY : E × E →L[ℝ] ℝ × E × E := inr ℝ ℝ (E × E)
  have hjX : ∀ p : ℝ × E × E,
      HasFDerivAt (fun x' ↦ (p.1, x', p.2.2)) jX p.2.1 := fun p ↦ by
    have h1 : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.1 := hasFDerivAt_const p.1 p.2.1
    have h2 : HasFDerivAt (fun x' : E ↦ (x', p.2.2)) (inl ℝ E E) p.2.1 :=
      (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
    exact h1.prodMk h2
  have hjY : ∀ p : ℝ × E × E,
      HasFDerivAt (fun y' ↦ (p.1, p.2.1, y')) jY p.2.2 := fun p ↦ by
    have h1 : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.2 := hasFDerivAt_const p.1 p.2.2
    have h2 : HasFDerivAt (fun y' : E ↦ (p.2.1, y')) (inr ℝ E E) p.2.2 :=
      (hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2)
    exact h1.prodMk h2
  have hjXY : ∀ (t : ℝ) (p : E × E),
      HasFDerivAt (fun q : E × E ↦ (t, q)) jXY p := fun t p ↦
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hgx_eq : (fun p : ℝ × E × E ↦ gradX L p.1 p.2.1 p.2.2) =
      fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F p).comp jX) := by
    funext p
    have hcomp : HasFDerivAt (fun x' ↦ F (p.1, x', p.2.2))
        ((fderiv ℝ F p).comp jX) p.2.1 :=
      (hdiff p).hasFDerivAt.comp (g := F) p.2.1 (hjX p)
    simp only [gradX, F, hcomp.fderiv]
  have hgy_eq : (fun p : ℝ × E × E ↦ gradY L p.1 p.2.1 p.2.2) =
      fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F p).comp jY) := by
    funext p
    have hcomp : HasFDerivAt (fun y' ↦ F (p.1, p.2.1, y'))
        ((fderiv ℝ F p).comp jY) p.2.2 :=
      (hdiff p).hasFDerivAt.comp (g := F) p.2.2 (hjY p)
    simp only [gradY, F, hcomp.fderiv]
  refine ⟨hL.continuous.continuousOn, ?_, ?_, fun t _ x y ↦ ?_, fun t _ x y ↦ ?_,
      fun t _ p ↦ ?_⟩
  · rw [hgx_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jX).continuous.comp
        hfderiv)).continuousOn
  · rw [hgy_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jY).continuous.comp
        hfderiv)).continuousOn
  · exact ((hdiff (t, x, y)).hasFDerivAt.comp (g := F) x (hjX (t, x, y))).differentiableAt
  · exact ((hdiff (t, x, y)).hasFDerivAt.comp (g := F) y (hjY (t, x, y))).differentiableAt
  · exact ((hdiff (t, p.1, p.2)).hasFDerivAt.comp (g := F) p (hjXY t p)).differentiableAt

/-- Any globally `C²` integrand satisfies `IsIntegrandC2XOn`. -/
theorem IsIntegrandC2XOn.of_contDiff {L : ℝ → E → E → ℝ} (t₀ t₁ : ℝ)
    (hL : ContDiff ℝ 2 (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2)) :
    IsIntegrandC2XOn L t₀ t₁ := by
  let F : ℝ × E × E → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have h1 := IsIntegrandC1On.of_contDiff t₀ t₁ (hL.of_le (by norm_num))
  let jX : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inl ℝ E E)
  have hjX : ∀ p : ℝ × E × E,
      HasFDerivAt (fun x' ↦ (p.1, x', p.2.2)) jX p.2.1 := fun p ↦ by
    have h1' : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.1 := hasFDerivAt_const p.1 p.2.1
    have h2' : HasFDerivAt (fun x' : E ↦ (x', p.2.2)) (inl ℝ E E) p.2.1 :=
      (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
    exact h1'.prodMk h2'
  let G : ℝ × E × E → E := fun p ↦ gradX L p.1 p.2.1 p.2.2
  have hgx_c1 : ContDiff ℝ 1 G := by
    have hdiff : ∀ p, DifferentiableAt ℝ F p :=
      fun p ↦ (hL.differentiable (by norm_num)).differentiableAt
    have hgx_eq : G = fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F p).comp jX) := by
      funext p
      have hcomp : HasFDerivAt (fun x' ↦ F (p.1, x', p.2.2))
          ((fderiv ℝ F p).comp jX) p.2.1 :=
        (hdiff p).hasFDerivAt.comp (g := F) p.2.1 (hjX p)
      dsimp only [G]
      simp only [gradX, F, hcomp.fderiv]
    rw [hgx_eq]
    let dualMap : StrongDual ℝ E →L[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact dualMap.contDiff.comp
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jX).contDiff.comp
        (hL.fderiv_right (by norm_num)))
  have hdiff_gx : ∀ p, DifferentiableAt ℝ G p :=
    fun p ↦ (hgx_c1.differentiable one_ne_zero).differentiableAt
  have hhx_eq : (fun p : ℝ × E × E ↦ hessX L p.1 p.2.1 p.2.2) =
      fun p : ℝ × E × E ↦ (fderiv ℝ G p).comp jX := by
    funext p
    have hcomp : HasFDerivAt (fun x' ↦ G (p.1, x', p.2.2))
        ((fderiv ℝ G p).comp jX) p.2.1 :=
      (hdiff_gx p).hasFDerivAt.comp (g := G) p.2.1 (hjX p)
    exact hcomp.fderiv
  refine ⟨h1, ?_, fun t _ x y ↦ ?_⟩
  · rw [hhx_eq]
    exact (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) E).flip jX).continuous.comp
      (hgx_c1.continuous_fderiv one_ne_zero)).continuousOn
  · exact ((hdiff_gx (t, x, y)).hasFDerivAt.comp (g := G) x (hjX (t, x, y))).differentiableAt

/-- Any integrand that is `C¹` on an open slab `(a, b) × E × E` containing `[t₀, t₁] × E × E`
satisfies `IsIntegrandC1On L t₀ t₁`. -/
theorem IsIntegrandC1On.of_contDiffOn_Ioo {L : ℝ → E → E → ℝ} {a b t₀ t₁ : ℝ}
    (hab : Icc t₀ t₁ ⊆ Ioo a b)
    (hL : ContDiffOn ℝ 1 (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ)) :
    IsIntegrandC1On L t₀ t₁ := by
  let U : Set (ℝ × E × E) := Ioo a b ×ˢ univ
  let F : ℝ × E × E → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hsub : Icc t₀ t₁ ×ˢ (univ : Set (E × E)) ⊆ U := Set.prod_mono hab Subset.rfl
  have hdiff : ∀ p ∈ U, DifferentiableAt ℝ F p := fun p hp ↦
    (hL.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hfderiv : ContinuousOn (fderiv ℝ F) U := by
    refine (hL.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr ?_
    intro p hp
    exact (fderivWithin_of_isOpen hU hp).symm
  let jX : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inl ℝ E E)
  let jY : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inr ℝ E E)
  let jXY : E × E →L[ℝ] ℝ × E × E := inr ℝ ℝ (E × E)
  have hjX : ∀ p : ℝ × E × E,
      HasFDerivAt (fun x' ↦ (p.1, x', p.2.2)) jX p.2.1 := fun p ↦ by
    have h1 : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.1 := hasFDerivAt_const p.1 p.2.1
    have h2 : HasFDerivAt (fun x' : E ↦ (x', p.2.2)) (inl ℝ E E) p.2.1 :=
      (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
    exact h1.prodMk h2
  have hjY : ∀ p : ℝ × E × E,
      HasFDerivAt (fun y' ↦ (p.1, p.2.1, y')) jY p.2.2 := fun p ↦ by
    have h1 : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.2 := hasFDerivAt_const p.1 p.2.2
    have h2 : HasFDerivAt (fun y' : E ↦ (p.2.1, y')) (inr ℝ E E) p.2.2 :=
      (hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2)
    exact h1.prodMk h2
  have hjXY : ∀ (t : ℝ) (p : E × E),
      HasFDerivAt (fun q : E × E ↦ (t, q)) jXY p := fun t p ↦
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hgx_eq : Set.EqOn (fun p : ℝ × E × E ↦ gradX L p.1 p.2.1 p.2.2)
      (fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ F p).comp jX)) U := by
    intro p hp
    have hcomp : HasFDerivAt (fun x' ↦ F (p.1, x', p.2.2))
        ((fderiv ℝ F p).comp jX) p.2.1 :=
      (hdiff p hp).hasFDerivAt.comp (g := F) p.2.1 (hjX p)
    simp only [gradX, F, hcomp.fderiv]
  have hgy_eq : Set.EqOn (fun p : ℝ × E × E ↦ gradY L p.1 p.2.1 p.2.2)
      (fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ F p).comp jY)) U := by
    intro p hp
    have hcomp : HasFDerivAt (fun y' ↦ F (p.1, p.2.1, y'))
        ((fderiv ℝ F p).comp jY) p.2.2 :=
      (hdiff p hp).hasFDerivAt.comp (g := F) p.2.2 (hjY p)
    simp only [gradY, F, hcomp.fderiv]
  refine ⟨hL.continuousOn.mono hsub, ?_, ?_, fun t ht x y ↦ ?_, fun t ht x y ↦ ?_,
      fun t ht p ↦ ?_⟩
  · refine (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jX).continuous.comp_continuousOn
          hfderiv)).congr hgx_eq).mono hsub
  · refine (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jY).continuous.comp_continuousOn
          hfderiv)).congr hgy_eq).mono hsub
  · exact ((hdiff (t, x, y) ⟨hab ht, mem_univ _⟩).hasFDerivAt.comp (g := F) x
      (hjX (t, x, y))).differentiableAt
  · exact ((hdiff (t, x, y) ⟨hab ht, mem_univ _⟩).hasFDerivAt.comp (g := F) y
      (hjY (t, x, y))).differentiableAt
  · exact ((hdiff (t, p.1, p.2) ⟨hab ht, mem_univ _⟩).hasFDerivAt.comp (g := F) p
      (hjXY t p)).differentiableAt

/-- Any integrand that is `C²` on an open slab `(a, b) × E × E` containing `[t₀, t₁] × E × E`
satisfies `IsIntegrandC2XOn L t₀ t₁`. -/
theorem IsIntegrandC2XOn.of_contDiffOn_Ioo {L : ℝ → E → E → ℝ} {a b t₀ t₁ : ℝ}
    (hab : Icc t₀ t₁ ⊆ Ioo a b)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × E × E ↦ L p.1 p.2.1 p.2.2) (Ioo a b ×ˢ univ)) :
    IsIntegrandC2XOn L t₀ t₁ := by
  let U : Set (ℝ × E × E) := Ioo a b ×ˢ univ
  let F : ℝ × E × E → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hsub : Icc t₀ t₁ ×ˢ (univ : Set (E × E)) ⊆ U := Set.prod_mono hab Subset.rfl
  have h1 := IsIntegrandC1On.of_contDiffOn_Ioo hab (hL.of_le (by norm_num))
  let jX : E →L[ℝ] ℝ × E × E := (inr ℝ ℝ (E × E)).comp (inl ℝ E E)
  have hjX : ∀ p : ℝ × E × E,
      HasFDerivAt (fun x' ↦ (p.1, x', p.2.2)) jX p.2.1 := fun p ↦ by
    have h1' : HasFDerivAt (fun _ : E ↦ p.1) (0 : E →L[ℝ] ℝ) p.2.1 := hasFDerivAt_const p.1 p.2.1
    have h2' : HasFDerivAt (fun x' : E ↦ (x', p.2.2)) (inl ℝ E E) p.2.1 :=
      (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
    exact h1'.prodMk h2'
  let G : ℝ × E × E → E := fun p ↦ gradX L p.1 p.2.1 p.2.2
  have hgx_c1 : ContDiffOn ℝ 1 G U := by
    have hdiff : ∀ p ∈ U, DifferentiableAt ℝ F p := fun p hp ↦
      (hL.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
    have hgx_eq : Set.EqOn G (fun p : ℝ × E × E ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderivWithin ℝ F U p).comp jX)) U := by
      intro p hp
      have hcomp : HasFDerivAt (fun x' ↦ F (p.1, x', p.2.2))
          ((fderiv ℝ F p).comp jX) p.2.1 :=
        (hdiff p hp).hasFDerivAt.comp (g := F) p.2.1 (hjX p)
      dsimp only [G]
      simp only [gradX, F, hcomp.fderiv, fderivWithin_of_isOpen hU hp]
    let dualMap : StrongDual ℝ E →L[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hL_fd : ContDiffOn ℝ 1 (fderivWithin ℝ F U) U :=
      hL.fderivWithin hU.uniqueDiffOn (by norm_num)
    refine (dualMap.contDiff.comp_contDiffOn
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × E) ℝ).flip jX).contDiff.comp_contDiffOn
        hL_fd)).congr hgx_eq
  have hdiff_gx : ∀ p ∈ U, DifferentiableAt ℝ G p := fun p hp ↦
    (hgx_c1.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hhx_eq : Set.EqOn (fun p : ℝ × E × E ↦ hessX L p.1 p.2.1 p.2.2)
      (fun p : ℝ × E × E ↦ (fderiv ℝ G p).comp jX) U := by
    intro p hp
    have hcomp : HasFDerivAt (fun x' ↦ G (p.1, x', p.2.2))
        ((fderiv ℝ G p).comp jX) p.2.1 :=
      (hdiff_gx p hp).hasFDerivAt.comp (g := G) p.2.1 (hjX p)
    exact hcomp.fderiv
  have hfderiv_G : ContinuousOn (fderiv ℝ G) U := by
    refine (hgx_c1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr ?_
    intro p hp
    exact (fderivWithin_of_isOpen hU hp).symm
  refine ⟨h1, ?_, fun t ht x y ↦ ?_⟩
  · refine ((((ContinuousLinearMap.compL ℝ E (ℝ × E × E) E).flip jX).continuous.comp_continuousOn
        hfderiv_G).congr hhx_eq).mono hsub
  · exact ((hdiff_gx (t, x, y) ⟨hab ht, mem_univ _⟩).hasFDerivAt.comp (g := G) x
      (hjX (t, x, y))).differentiableAt

/-- The first variation `δS(L)(dx; xbar)` of `S(L)` at `xbar` along variation `dx`. -/
noncomputable def firstVariation (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ)
    (xbar dx : ℝ → E) : ℝ :=
  ∫ t in t₀..t₁, (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
    ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ)

/-- Unfolding lemma for `firstVariation`. -/
theorem firstVariation_def (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (xbar dx : ℝ → E) :
    firstVariation L t₀ t₁ xbar dx =
      ∫ t in t₀..t₁, (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
        ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) :=
  rfl

/-- An admissible curve `xbar` is an extremal of the problem if its first variation vanishes along
every zero-boundary piecewise smooth variation `dx`. -/
def IsExtremal (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E) (xbar : ℝ → E) : Prop :=
  IsAdmissible t₀ t₁ x₀ x₁ xbar ∧
    ∀ dx : ℝ → E, IsAdmissible t₀ t₁ 0 0 dx → firstVariation L t₀ t₁ xbar dx = 0

/-- The Weierstrass excess function `E(L)(t, x, y, z) = L(t, x, z) - L(t, x, y) -
⟪L_{\dot{x}}(t, x, y), z - y⟫_ℝ`. -/
noncomputable def weierstrassE (L : ℝ → E → E → ℝ) (t : ℝ) (x y z : E) : ℝ :=
  L t x z - L t x y - ⟪gradY L t x y, z - y⟫_ℝ

/-- Unfolding lemma for `weierstrassE`. -/
theorem weierstrassE_def (L : ℝ → E → E → ℝ) (t : ℝ) (x y z : E) :
    weierstrassE L t x y z = L t x z - L t x y - ⟪gradY L t x y, z - y⟫_ℝ :=
  rfl

/-- Weierstrass function evaluated along a trajectory `xbar`:
`E(L)(t, xbar t, deriv xbar t, deriv xbar t + ξ)`. -/
noncomputable def weierstrassAlong (L : ℝ → E → E → ℝ) (xbar : ℝ → E) (t : ℝ) (ξ : E) : ℝ :=
  weierstrassE L t (xbar t) (deriv xbar t) (deriv xbar t + ξ)

/-- Unfolding lemma for `weierstrassAlong`. -/
theorem weierstrassAlong_def (L : ℝ → E → E → ℝ) (xbar : ℝ → E) (t : ℝ) (ξ : E) :
    weierstrassAlong L xbar t ξ =
      L t (xbar t) (deriv xbar t + ξ) - L t (xbar t) (deriv xbar t) -
        ⟪gradY L t (xbar t) (deriv xbar t), ξ⟫_ℝ := by
  simp [weierstrassAlong, weierstrassE]

/-- Expressing `weierstrassAlong` directly via `weierstrassE`. -/
theorem weierstrassAlong_eq_weierstrassE (L : ℝ → E → E → ℝ) (xbar : ℝ → E) (t : ℝ) (ξ : E) :
    weierstrassAlong L xbar t ξ =
      weierstrassE L t (xbar t) (deriv xbar t) (deriv xbar t + ξ) :=
  rfl

/-- Vanishing of the Weierstrass excess function at `ξ = 0`. -/
@[simp, grind =]
theorem weierstrassAlong_zero (L : ℝ → E → E → ℝ) (xbar : ℝ → E) (t : ℝ) :
    weierstrassAlong L xbar t 0 = 0 := by
  simp [weierstrassAlong_def]

end PartialDerivativesAndExtremals

/-- Helper: composition `t ↦ F t (x t) (deriv x t)` is interval-integrable on `[t₀, t₁]` whenever
`F` is continuous on `[t₀, t₁] × E × E` and `x` is piecewise smooth on `[t₀, t₁]`. -/
theorem intervalIntegrable_along_piecewiseSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hF : ContinuousOn (fun p : ℝ × E × E ↦ F p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    {x : ℝ → E} (hx : IsPiecewiseSmooth t₀ t₁ x) :
    IntervalIntegrable (fun t ↦ F t (x t) (deriv x t)) volume t₀ t₁ := by
  obtain ⟨τ, -, hC1, -⟩ := hx.exists_corners ht
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
    (Q := fun c d ↦ IntervalIntegrable (fun t ↦ F t (x t) (deriv x t)) volume c d)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d _ _ _ h₁ h₂ ↦ h₁.trans h₂) ht.le Subset.rfl
  rcases eq_or_lt_of_le hcd with rfl | hcd'
  · simp
  have hC1cd : ContDiffOn ℝ 1 x (Icc c d) := hC1 c d hsub hdisj
  have hu : UniqueDiffOn ℝ (Icc c d) :=
    uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')
  have hjet : ContinuousOn (fun t ↦ (t, x t, derivWithin x (Icc c d) t)) (Icc c d) :=
    continuousOn_id.prodMk (hC1cd.continuousOn.prodMk (hC1cd.continuousOn_derivWithin hu le_rfl))
  have hint_within : IntervalIntegrable
      (fun t ↦ F t (x t) (derivWithin x (Icc c d) t)) volume c d :=
    (hF.comp hjet (fun t ht' ↦ ⟨hsub ht', mem_univ _⟩)).intervalIntegrable_of_Icc hcd
  refine hint_within.congr_ae ?_
  rw [uIoc_of_le hcd]
  have hmeas : (volume.restrict (Ioc c d)) = volume.restrict (Ioo c d) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hmeas]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htIoo
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)]

/-- Integral of `t ↦ F t (x t) (deriv x t)` depends only on `deriv x` away from finitely many
points. -/
theorem integral_along_piecewiseSmooth_congr_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (x : ℝ → E) {g : ℝ → E}
    (S : Finset ℝ) (heq : ∀ t ∈ Ioo t₀ t₁ \ (S : Set ℝ), deriv x t = g t) :
    (∫ t in t₀..t₁, F t (x t) (deriv x t)) = ∫ t in t₀..t₁, F t (x t) (g t) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hS : ∀ᵐ t ∂volume, t ∉ ((S ∪ {t₁} : Finset ℝ) : Set ℝ) :=
    (S ∪ {t₁}).finite_toSet.countable.ae_notMem volume
  rw [uIoc_of_le ht.le]
  filter_upwards [hS] with t htS htIoc
  simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or] at htS
  exact congrArg (F t (x t)) (heq t ⟨⟨htIoc.1, lt_of_le_of_ne htIoc.2 htS.2⟩, htS.1⟩)

end Papers.arxiv_2512_21918
