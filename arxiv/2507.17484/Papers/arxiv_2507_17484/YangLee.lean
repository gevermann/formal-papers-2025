module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Yang–Lee Analyticity and Locally Uniform Derivative Convergence

This module formalizes the complex-analytic Yang–Lee theorems on star-convex and arbitrary
preconnected root-free domains, together with the real-parameter (`α`-coordinate) derivative
convergence theorem and moving-point second-derivative convergence corollary for
`arXiv:2507.17484v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_17484.logDerivOp`, `Papers.arxiv_2507_17484.holomorphicLogPoly`:
  the logarithmic differential operator `z d/dz` and the explicit single-valued holomorphic
  logarithm of a complex polynomial on a star-convex root-free region.
* `Papers.arxiv_2507_17484.yangLee_starConvex`: Yang–Lee analyticity and locally uniform
  convergence of all iterated logarithmic derivatives `(z d/dz)^k` on star-convex root-free domains.
* `Papers.arxiv_2507_17484.yangLee_logDeriv_preconnected`: extension to arbitrary preconnected
  root-free domains via Vitali's theorem on the single-valued logarithmic derivative.
* `Papers.arxiv_2507_17484.yangLee_real_exp`,
  `Papers.arxiv_2507_17484.yangLee_real_exp_secondDeriv_tendsto`,
  `Papers.arxiv_2507_17484.yangLee_real_exp_of_right_nhd`,
  `Papers.arxiv_2507_17484.yangLee_real_exp_secondDeriv_tendsto_of_right_nhd`: real-analyticity
  and uniform convergence of `α`-derivatives on compact neighborhoods (from two-sided or one-sided
  pointwise convergence), plus moving-point second-derivative convergence.

## Source correspondence

* Theorem 4.2, Proposition 4.5, and Lemma 4.7: `yangLee_starConvex`,
  `yangLee_logDeriv_preconnected`,
  `yangLee_real_exp`, and `yangLee_real_exp_secondDeriv_tendsto`.
-/

public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_2507_17484

/-- The complex logarithmic differential operator `z \cdot \frac{d}{dz} = \frac{d}{d(\ln z)}`. -/
noncomputable def logDerivOp (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

theorem logDerivOp_def (f : ℂ → ℂ) (z : ℂ) : logDerivOp f z = z * deriv f z := by rfl

@[simp, grind =]
theorem logDerivOp_apply (f : ℂ → ℂ) (z : ℂ) : logDerivOp f z = z * deriv f z := by rfl

/-- Explicit single-valued holomorphic logarithm of a complex polynomial `P` on any star-convex
root-free region centered at a positive real point `x₀`, defined via the root-product expansion. -/
noncomputable def holomorphicLogPoly (P : Polynomial ℂ) (x₀ : ℝ) (z : ℂ) : ℂ :=
  (Real.log (P.eval (x₀ : ℂ)).re : ℂ) +
    (P.roots.map fun ζ ↦ Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))).sum

theorem holomorphicLogPoly_def (P : Polynomial ℂ) (x₀ : ℝ) (z : ℂ) :
    holomorphicLogPoly P x₀ z =
      (Real.log (P.eval (x₀ : ℂ)).re : ℂ) +
        (P.roots.map fun ζ ↦ Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))).sum := by
  rfl

private theorem multiset_sum_map_mul_left (c : ℂ) (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map fun a ↦ c * f a).sum = c * (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

private theorem cexp_multiset_sum (s : Multiset ℂ) :
    Complex.exp s.sum = (s.map Complex.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

private theorem hasDerivAt_multiset_sum {s : Multiset ℂ} {f : ℂ → ℂ → ℂ} {f' : ℂ → ℂ} {z : ℂ}
    (h : ∀ ζ ∈ s, HasDerivAt (f ζ) (f' ζ) z) :
    HasDerivAt (fun w ↦ (s.map fun ζ ↦ f ζ w).sum) ((s.map f').sum) z := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const z (0 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ))

/-- Partial-fraction expansion of `P'(z) / P(z)` over the complex roots of `P` (counted with
multiplicity). -/
theorem eval_derivative_div_eval_eq_sum_roots {P : Polynomial ℂ} {z : ℂ} (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = (P.roots.map fun ζ ↦ (z - ζ)⁻¹).sum := by
  classical
  have hsp : P.Splits := IsAlgClosed.splits P
  have hne : ∀ a ∈ P.roots, z - a ≠ 0 := fun a ha hza ↦
    hz (sub_eq_zero.mp hza ▸ isRoot_of_mem_roots ha)
  have herase : P.roots.map (fun a ↦ ((P.roots.erase a).map (z - ·)).prod) =
      P.roots.map (fun a ↦ (P.roots.map (z - ·)).prod * (z - a)⁻¹) := by
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    have hcons : (P.roots.map (z - ·)).prod = (z - a) * ((P.roots.erase a).map (z - ·)).prod := by
      conv_lhs => rw [← Multiset.cons_erase ha]
      simp
    rw [hcons, mul_comm (z - a), mul_assoc, mul_inv_cancel₀ (hne a ha), mul_one]
  rw [hsp.eval_derivative, herase, multiset_sum_map_mul_left, ← mul_assoc,
    ← hsp.eval_eq_prod_roots, mul_div_cancel_left₀ _ hz]

private theorem one_sub_div_mem_slitPlane_of_starConvex {R : Set ℂ} {x₀ z ζ : ℂ}
    (hstar : StarConvex ℝ x₀ R) (hz : z ∈ R) (hζ : ζ ∉ R) :
    1 - (z - x₀) / (ζ - x₀) ∈ Complex.slitPlane := by
  have hx₀ : x₀ ∈ R := by simpa using hstar hz (zero_le_one' ℝ) le_rfl (add_zero (1 : ℝ))
  have hζx₀ : ζ - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ (h ▸ hx₀)
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  let u : ℂ := 1 - (z - x₀) / (ζ - x₀)
  have hu : u = (u.re : ℂ) := Complex.ext rfl hnot.2
  let c : ℝ := 1 - u.re
  have hc1 : 1 ≤ c := by
    have hre : u.re ≤ 0 := hnot.1
    dsimp [c]; linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hdiv : (z - x₀) / (ζ - x₀) = (c : ℂ) := by
    have h1 : (z - x₀) / (ζ - x₀) = 1 - u := by dsimp [u]; ring
    rw [h1, hu]; push_cast [c]; ring
  have hmul : z - x₀ = (c : ℂ) * (ζ - x₀) := (div_eq_iff hζx₀).mp hdiv
  let t : ℝ := c⁻¹
  have ht0 : 0 ≤ t := inv_nonneg.mpr hc0.le
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hseg : (1 - t) • x₀ + t • z = ζ := by
    rw [Complex.real_smul, Complex.real_smul, eq_add_of_sub_eq' hmul]
    push_cast [t]
    have htc : (c : ℂ)⁻¹ * (c : ℂ) = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc0.ne')
    linear_combination (ζ - x₀) * htc
  exact hζ (hseg ▸ hstar hz (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))

private theorem isPreconnected_of_starConvex {R : Set ℂ} {x₀ : ℂ}
    (hstar : StarConvex ℝ x₀ R) : IsPreconnected R := by
  refine isPreconnected_of_forall x₀ fun z hz ↦ ?_
  refine ⟨(fun t : ℝ ↦ (1 - t) • x₀ + t • z) '' Set.Icc (0 : ℝ) 1, ?_,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    isPreconnected_Icc.image _ (by fun_prop)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hstar hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem exp_holomorphicLogPoly {P : Polynomial ℂ} {R : Set ℂ} {x₀ : ℝ}
    (hstar : StarConvex ℝ (x₀ : ℂ) R) (hroot : ∀ z ∈ R, P.eval z ≠ 0)
    (hx₀_pos : 0 < (P.eval (x₀ : ℂ)).re) (hx₀_im : (P.eval (x₀ : ℂ)).im = 0)
    {z : ℂ} (hz : z ∈ R) : Complex.exp (holomorphicLogPoly P x₀ z) = P.eval z := by
  have hx₀ : (x₀ : ℂ) ∈ R := by simpa using hstar hz (zero_le_one' ℝ) le_rfl (add_zero (1 : ℝ))
  have hPx₀ : P.eval (x₀ : ℂ) = ((P.eval (x₀ : ℂ)).re : ℂ) := Complex.ext rfl hx₀_im
  rw [holomorphicLogPoly, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx₀_pos,
    ← hPx₀, cexp_multiset_sum, Multiset.map_map]
  have hlog : (P.roots.map (Complex.exp ∘ fun ζ ↦
      Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))))).prod =
      (P.roots.map fun ζ ↦ 1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))).prod := by
    congr 1
    refine Multiset.map_congr rfl fun ζ hζ ↦ Complex.exp_log (Complex.slitPlane_ne_zero
      (one_sub_div_mem_slitPlane_of_starConvex hstar hz
        fun hmem ↦ hroot ζ hmem (isRoot_of_mem_roots hζ)))
  have hsp : P.Splits := IsAlgClosed.splits P
  rw [hlog, hsp.eval_eq_prod_roots (x₀ : ℂ), mul_assoc, ← Multiset.prod_map_mul,
    hsp.eval_eq_prod_roots z]
  congr 2
  refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
  have hζx₀ : ζ - (x₀ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hroot ζ (h ▸ hx₀) (isRoot_of_mem_roots hζ)
  field_simp [hζx₀]; ring

theorem hasDerivAt_holomorphicLogPoly {P : Polynomial ℂ} {R : Set ℂ} {x₀ : ℝ}
    (hstar : StarConvex ℝ (x₀ : ℂ) R) (hroot : ∀ z ∈ R, P.eval z ≠ 0)
    {z : ℂ} (hz : z ∈ R) :
    HasDerivAt (holomorphicLogPoly P x₀) (P.derivative.eval z / P.eval z) z := by
  have hx₀ : (x₀ : ℂ) ∈ R := by simpa using hstar hz (zero_le_one' ℝ) le_rfl (add_zero (1 : ℝ))
  rw [eval_derivative_div_eval_eq_sum_roots (hroot z hz)]
  unfold holomorphicLogPoly
  have hterm : ∀ ζ ∈ P.roots,
      HasDerivAt (fun w ↦ Complex.log (1 - (w - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))) (z - ζ)⁻¹ z := by
    intro ζ hζ
    have hζR : ζ ∉ R := fun hmem ↦ hroot ζ hmem (isRoot_of_mem_roots hζ)
    have hζx₀ : ζ - (x₀ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hζR (h ▸ hx₀)
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (w - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))
        (-(1 / (ζ - (x₀ : ℂ)))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))
          (1 * (ζ - (x₀ : ℂ))⁻¹) z :=
        ((hasDerivAt_id z).sub_const (x₀ : ℂ)).div_const (ζ - (x₀ : ℂ))
      exact ((hasDerivAt_const z (1 : ℂ)).sub h1).congr_deriv (by simp [div_eq_mul_inv])
    refine (hlin.clog (one_sub_div_mem_slitPlane_of_starConvex hstar hz hζR)).congr_deriv ?_
    have hdiv : 1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)) = (ζ - z) / (ζ - (x₀ : ℂ)) := by
      field_simp [hζx₀]; ring
    rw [hdiv, neg_div, div_div_div_cancel_right₀ hζx₀, one_div, neg_inv, neg_sub]
  have hsum := hasDerivAt_multiset_sum
    (f := fun ζ w ↦ Complex.log (1 - (w - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))))
    (f' := fun ζ ↦ (z - ζ)⁻¹) hterm
  convert (hasDerivAt_const z (Real.log (P.eval (x₀ : ℂ)).re : ℂ)).add hsum using 1
  simp

theorem differentiableOn_holomorphicLogPoly {P : Polynomial ℂ} {R : Set ℂ} {x₀ : ℝ}
    (hstar : StarConvex ℝ (x₀ : ℂ) R) (hroot : ∀ z ∈ R, P.eval z ≠ 0) :
    DifferentiableOn ℂ (holomorphicLogPoly P x₀) R :=
  fun _ hz ↦ (hasDerivAt_holomorphicLogPoly hstar hroot hz).differentiableAt.differentiableWithinAt

theorem deriv_holomorphicLogPoly {P : Polynomial ℂ} {R : Set ℂ} {x₀ : ℝ}
    (hstar : StarConvex ℝ (x₀ : ℂ) R) (hroot : ∀ z ∈ R, P.eval z ≠ 0)
    {z : ℂ} (hz : z ∈ R) : deriv (holomorphicLogPoly P x₀) z = P.derivative.eval z / P.eval z :=
  (hasDerivAt_holomorphicLogPoly hstar hroot hz).deriv

private theorem eq_of_hasDerivAt_zero_Ioo {φ : ℝ → ℂ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ 0 t) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    φ t = φ x₀ := by
  have hreal : ∀ ψ : ℝ → ℝ, (∀ u ∈ Set.Ioo a b, HasDerivAt ψ 0 u) → ψ t = ψ x₀ := by
    intro ψ hψ
    rcases lt_trichotomy t x₀ with hlt | rfl | hgt
    · have hsub : Set.Icc t x₀ ⊆ Set.Ioo a b := fun u hu ↦
        ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 hx₀.2⟩
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hlt
        (fun u hu ↦ (hψ u (hsub hu)).continuousAt.continuousWithinAt)
        fun u hu ↦ hψ u (hsub ⟨hu.1.le, hu.2.le⟩)
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
    · rfl
    · have hsub : Set.Icc x₀ t ⊆ Set.Ioo a b := fun u hu ↦
        ⟨lt_of_lt_of_le hx₀.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hgt
        (fun u hu ↦ (hψ u (hsub hu)).continuousAt.continuousWithinAt)
        fun u hu ↦ hψ u (hsub ⟨hu.1.le, hu.2.le⟩)
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')]
  have hre : (φ t).re = (φ x₀).re := hreal (fun u ↦ (φ u).re) fun u hu ↦
    by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hderiv u hu)
  have him : (φ t).im = (φ x₀).im := hreal (fun u ↦ (φ u).im) fun u hu ↦
    by simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hderiv u hu)
  exact Complex.ext hre him

theorem holomorphicLogPoly_ofReal_eq {P : Polynomial ℂ} {R : Set ℂ} {a b x₀ : ℝ}
    (hstar : StarConvex ℝ (x₀ : ℂ) R) (hroot : ∀ z ∈ R, P.eval z ≠ 0)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hsub : ∀ t ∈ Set.Ioo a b, (t : ℂ) ∈ R)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < (P.eval (t : ℂ)).re ∧ (P.eval (t : ℂ)).im = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    holomorphicLogPoly P x₀ (t : ℂ) = (Real.log (P.eval (t : ℂ)).re : ℂ) := by
  let φ (u : ℝ) : ℂ := holomorphicLogPoly P x₀ (u : ℂ) - Complex.log (P.eval (u : ℂ))
  have hφ_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt φ 0 u := by
    intro u hu
    have hd1 : HasDerivAt (fun s : ℝ ↦ holomorphicLogPoly P x₀ (s : ℂ))
        (P.derivative.eval (u : ℂ) / P.eval (u : ℂ)) u :=
      (hasDerivAt_holomorphicLogPoly hstar hroot (hsub u hu)).comp_ofReal
    have hdP : HasDerivAt (fun s : ℝ ↦ P.eval (s : ℂ)) (P.derivative.eval (u : ℂ)) u :=
      (P.hasDerivAt (u : ℂ)).comp_ofReal
    have hd2 := hdP.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos u hu).1))
    convert hd1.sub hd2 using 1
    exact (sub_self _).symm
  have hφx₀ : φ x₀ = 0 := by
    have hPx₀ : P.eval (x₀ : ℂ) = ((P.eval (x₀ : ℂ)).re : ℂ) := Complex.ext rfl (hpos x₀ hx₀).2
    have h0 : holomorphicLogPoly P x₀ (x₀ : ℂ) = (Real.log (P.eval (x₀ : ℂ)).re : ℂ) := by
      simp [holomorphicLogPoly]
    have hlogx₀ : Complex.log (P.eval (x₀ : ℂ)) = (Real.log (P.eval (x₀ : ℂ)).re : ℂ) := by
      conv_lhs => rw [hPx₀]
      exact (Complex.ofReal_log (hpos x₀ hx₀).1.le).symm
    change holomorphicLogPoly P x₀ (x₀ : ℂ) - Complex.log (P.eval (x₀ : ℂ)) = 0
    rw [h0, hlogx₀, sub_self]
  have hφt : φ t = 0 := (eq_of_hasDerivAt_zero_Ioo hx₀ hφ_deriv ht).trans hφx₀
  have hPt : P.eval (t : ℂ) = ((P.eval (t : ℂ)).re : ℂ) := Complex.ext rfl (hpos t ht).2
  have hlogt : Complex.log (P.eval (t : ℂ)) = (Real.log (P.eval (t : ℂ)).re : ℂ) := by
    conv_lhs => rw [hPt]
    exact (Complex.ofReal_log (hpos t ht).1.le).symm
  exact (sub_eq_zero.mp hφt).trans hlogt

private theorem norm_multiset_sum_le {s : Multiset ℂ} {B : ℝ}
    (h : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.sum‖ ≤ s.card * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    calc ‖a + s.sum‖
      _ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ B + s.card * B := add_le_add (h a (Multiset.mem_cons_self a s))
          (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
      _ = (s.card + 1) * B := by ring

private theorem accPt_ofReal_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    AccPt (x₀ : ℂ) (𝓟 (Complex.ofReal '' Set.Ioo a b)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let d : ℝ := min ((b - x₀) / 2) (ε / 2)
  have hd : 0 < d := lt_min (by linarith [hx₀.2]) (by linarith)
  refine ⟨((x₀ + d : ℝ) : ℂ), ⟨hball ?_, ⟨x₀ + d, ⟨by linarith [hx₀.1], ?_⟩, rfl⟩⟩, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show x₀ + d - x₀ = d by ring, abs_of_pos hd]
    linarith [min_le_right ((b - x₀) / 2) (ε / 2)]
  · linarith [hx₀.2, min_le_left ((b - x₀) / 2) (ε / 2)]
  · exact Complex.ofReal_injective.ne (by linarith)

private theorem tendstoLocallyUniformlyOn_id_mul {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hconv : TendstoLocallyUniformlyOn F g atTop Ω) :
    TendstoLocallyUniformlyOn (fun n z ↦ z * F n z) (fun z ↦ z * g z) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ] at hconv ⊢
  intro K hKΩ hK
  have hKconv := hconv K hKΩ hK
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  let B : ℝ := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  rw [Metric.tendstoUniformlyOn_iff] at hKconv ⊢
  intro ε hε
  filter_upwards [hKconv (ε / B) (div_pos hε hB)] with n hn z hz
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  calc ‖z‖ * ‖g z - F n z‖
    _ ≤ B * ‖g z - F n z‖ :=
        mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left C 1)) (norm_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hn z hz) hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

private theorem tendstoLocallyUniformlyOn_logDerivOp_iter {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) Ω)
    (hg : DifferentiableOn ℂ g Ω) (hconv : TendstoLocallyUniformlyOn F g atTop Ω) (k : ℕ) :
    DifferentiableOn ℂ (logDerivOp^[k] g) Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ logDerivOp^[k] (F n)) (logDerivOp^[k] g) atTop Ω := by
  induction k with
  | zero => exact ⟨hg, hconv⟩
  | succ k ih =>
    have hFk : ∀ᶠ n in atTop, DifferentiableOn ℂ (logDerivOp^[k] (F n)) Ω := by
      filter_upwards [hF] with n hn
      clear ih hg hconv hF
      induction k with
      | zero => exact hn
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact differentiableOn_id.mul (ihm.analyticOnNhd hΩ).deriv.differentiableOn
    have hgk_succ : DifferentiableOn ℂ (logDerivOp^[k + 1] g) Ω := by
      rw [Function.iterate_succ_apply']
      exact differentiableOn_id.mul (ih.1.analyticOnNhd hΩ).deriv.differentiableOn
    have hconv_deriv : TendstoLocallyUniformlyOn (fun n ↦ deriv (logDerivOp^[k] (F n)))
        (deriv (logDerivOp^[k] g)) atTop Ω := ih.2.deriv hFk hΩ
    have hconv_succ : TendstoLocallyUniformlyOn
        (fun n ↦ logDerivOp^[k + 1] (F n)) (logDerivOp^[k + 1] g) atTop Ω := by
      have hmul := tendstoLocallyUniformlyOn_id_mul hΩ hconv_deriv
      convert hmul using 1
      · funext n z; simp [Function.iterate_succ_apply', logDerivOp]
      · funext z; simp [Function.iterate_succ_apply', logDerivOp]
    exact ⟨hgk_succ, hconv_succ⟩

private theorem iteratedDeriv_ofReal_eq {U : Set ℂ} {I : Set ℝ} {Φ : ℂ → ℂ} {ψ : ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hIU : ∀ u ∈ I, (u : ℂ) ∈ U)
    (hΦ : DifferentiableOn ℂ Φ U) (hEq : ∀ u ∈ I, Φ (u : ℂ) = (ψ u : ℂ)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k Φ) U ∧
      ∀ u ∈ I, iteratedDeriv k Φ (u : ℂ) = ((iteratedDeriv k ψ u : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hΦ, hEq⟩
  | succ k ih =>
    refine ⟨by rw [iteratedDeriv_succ]; exact (ih.1.analyticOnNhd hU).deriv.differentiableOn,
      fun u hu ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hd_comp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k Φ (t : ℂ))
        (deriv (iteratedDeriv k Φ) (u : ℂ)) u :=
      (ih.1.differentiableAt (hU.mem_nhds (hIU u hu))).hasDerivAt.comp_ofReal
    have hd_re : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k Φ (t : ℂ)).re)
        (deriv (iteratedDeriv k Φ) (u : ℂ)).re u := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd_comp
    have hd_im : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k Φ (t : ℂ)).im)
        (deriv (iteratedDeriv k Φ) (u : ℂ)).im u := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd_comp
    have hψ_ev : iteratedDeriv k ψ =ᶠ[𝓝 u] fun t : ℝ ↦ (iteratedDeriv k Φ (t : ℂ)).re := by
      filter_upwards [hI.mem_nhds hu] with t ht; rw [ih.2 t ht, Complex.ofReal_re]
    have him_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (iteratedDeriv k Φ (t : ℂ)).im := by
      filter_upwards [hI.mem_nhds hu] with t ht; rw [ih.2 t ht, Complex.ofReal_im]
    have hderiv_re : deriv (iteratedDeriv k ψ) u = (deriv (iteratedDeriv k Φ) (u : ℂ)).re :=
      (hd_re.congr_of_eventuallyEq hψ_ev).deriv
    have hderiv_im : (deriv (iteratedDeriv k Φ) (u : ℂ)).im = 0 :=
      (hd_im.congr_of_eventuallyEq him_ev).deriv.symm.trans (deriv_const u (0 : ℝ))
    exact Complex.ext hderiv_re.symm hderiv_im

private theorem tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ n, DifferentiableOn ℂ (F n) Ω) (hg : DifferentiableOn ℂ g Ω)
    (hconv : TendstoLocallyUniformlyOn F g atTop Ω) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k g) Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n)) (iteratedDeriv k g) atTop Ω := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hg, hconv⟩
  | succ k ih =>
    have hFk : ∀ n, DifferentiableOn ℂ (iteratedDeriv k (F n)) Ω := fun n ↦ by
      clear ih hg hconv
      induction k with
      | zero => simpa only [iteratedDeriv_zero] using hF n
      | succ m ihm => rw [iteratedDeriv_succ]; exact (ihm.analyticOnNhd hΩ).deriv.differentiableOn
    have hconv_d : TendstoLocallyUniformlyOn (fun n ↦ deriv (iteratedDeriv k (F n)))
        (deriv (iteratedDeriv k g)) atTop Ω := ih.2.deriv (.of_forall hFk) hΩ
    exact ⟨by rw [iteratedDeriv_succ]; exact (ih.1.analyticOnNhd hΩ).deriv.differentiableOn,
      by simpa only [iteratedDeriv_succ] using hconv_d⟩

/-- **Yang–Lee Analyticity and Locally Uniform Convergence on Star-Convex Root-Free Domains.**
On any open complex domain `R` that is star-convex with respect to a positive real point
`x₀ ∈ (a, b)` with `(a, b) ⊆ R`, if the polynomials `P n` are eventually root-free on `R`,
take positive real values on `(a, b)`, satisfy `deg (P n) ≤ C * V n` with `0 < V n`, and their
scaled real logarithms `(1 / V n) * log (P n x)` converge pointwise on `(a, b)`, then the scaled
holomorphic logarithms `(1 / V n) * holomorphicLogPoly (P n) x₀` and all iterated logarithmic
derivatives `(z d/dz)^k` converge locally uniformly on `R` to complex-analytic limits, commuting
`lim_{n → ∞}` and `(d / d(ln z))^k` throughout `R`. -/
theorem yangLee_starConvex {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ} {C : ℝ} {R : Set ℂ}
    {a b x₀ : ℝ} (hR : IsOpen R) (hstar : StarConvex ℝ (x₀ : ℂ) R)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hsub : ∀ t ∈ Set.Ioo a b, (t : ℂ) ∈ R)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ R, (P n).eval z ≠ 0)
    (hpos : ∀ᶠ n in atTop, ∀ t ∈ Set.Ioo a b,
      0 < ((P n).eval (t : ℂ)).re ∧ ((P n).eval (t : ℂ)).im = 0)
    (hlim : ∀ t ∈ Set.Ioo a b,
      ∃ y : ℝ, Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (t : ℂ)).re) atTop (𝓝 y)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g R ∧
      (∀ t ∈ Set.Ioo a b,
        Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (t : ℂ)).re) atTop (𝓝 (g (t : ℂ)).re) ∧
          (g (t : ℂ)).im = 0) ∧
      ∀ k : ℕ, AnalyticOnNhd ℂ (logDerivOp^[k] g) R ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ logDerivOp^[k] (fun z ↦ ((1 / V n : ℝ) : ℂ) * holomorphicLogPoly (P n) x₀ z))
          (logDerivOp^[k] g) atTop R := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hV.and (hdeg.and (hroot.and hpos)))
  let P' (n : ℕ) : Polynomial ℂ := if N₀ ≤ n then P n else P N₀
  let V' (n : ℕ) : ℝ := if N₀ ≤ n then V n else V N₀
  let C' : ℝ := max C 0
  have hgood' : ∀ n, 0 < V' n ∧ ((P' n).natDegree : ℝ) ≤ C' * V' n ∧
      (∀ z ∈ R, (P' n).eval z ≠ 0) ∧
      (∀ t ∈ Set.Ioo a b, 0 < ((P' n).eval (t : ℂ)).re ∧ ((P' n).eval (t : ℂ)).im = 0) := by
    intro n
    have hn : 0 < V' n ∧ ((P' n).natDegree : ℝ) ≤ C * V' n ∧
        (∀ z ∈ R, (P' n).eval z ≠ 0) ∧
        (∀ t ∈ Set.Ioo a b, 0 < ((P' n).eval (t : ℂ)).re ∧ ((P' n).eval (t : ℂ)).im = 0) := by
      dsimp [P', V']; split_ifs with hle; exacts [hN₀ n hle, hN₀ N₀ le_rfl]
    exact ⟨hn.1, hn.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hn.1.le),
      hn.2.2.1, hn.2.2.2⟩
  let F' (n : ℕ) (z : ℂ) : ℂ := ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₀ z
  have hF'_diff : ∀ n, DifferentiableOn ℂ (F' n) R := fun n ↦
    (differentiableOn_holomorphicLogPoly hstar (hgood' n).2.2.1).const_mul _
  have hF'_bdd : TauCeti.IsLocallyBoundedOn F' R := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKR hK
    obtain ⟨δ₁, hδ₁, hKδ₁⟩ := hK.exists_cthickening_subset_open hR hKR
    obtain ⟨δ₂, hδ₂, hx₀δ₂⟩ := Metric.isOpen_iff.mp hR (x₀ : ℂ) (hsub x₀ hx₀)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨D₀, hD₀⟩ := (hK.image (continuous_id.sub continuous_const)).isBounded.exists_norm_le
    let D : ℝ := max D₀ 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
    have hDK : ∀ z ∈ K, ‖z - (x₀ : ℂ)‖ ≤ D := fun z hz ↦
      (hD₀ (z - (x₀ : ℂ)) ⟨z, hz, rfl⟩).trans (le_max_left D₀ 1)
    obtain ⟨y₀, hy₀⟩ := hlim x₀ hx₀
    have hy₀' : Tendsto (fun n ↦ (1 / V' n) * Real.log ((P' n).eval (x₀ : ℂ)).re)
        atTop (𝓝 y₀) := by
      refine hy₀.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn; simp [P', V', hn]
    obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto _ hy₀').exists_norm_le
    let M₁ : ℝ := max M₀ 0
    let BK : ℝ := max 1 (|Real.log (δ / (2 * D))| + |Real.log (1 + D / δ)| + Real.pi)
    refine ⟨M₁ + C' * BK, fun n z hz ↦ ?_⟩
    have hVn : 0 < V' n := (hgood' n).1
    have hterm : ∀ ζ ∈ (P' n).roots,
        ‖Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))‖ ≤ BK := by
      intro ζ hζ
      have hζR : ζ ∉ R := fun hmem ↦ (hgood' n).2.2.1 ζ hmem (isRoot_of_mem_roots hζ)
      have hζx₀_ge : δ ≤ ‖ζ - (x₀ : ℂ)‖ := by
        by_contra hlt; push Not at hlt
        have hlt2 : ‖ζ - (x₀ : ℂ)‖ < δ₂ := lt_of_lt_of_le hlt (min_le_right _ _)
        exact hζR (hx₀δ₂ (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt2)))
      by_cases hfar : 2 * D ≤ ‖ζ - (x₀ : ℂ)‖
      · let w : ℂ := -((z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))
        have hw : ‖w‖ ≤ 1 / 2 := by
          rw [norm_neg, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hfar)]
          linarith [hDK z hz]
        rw [show 1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)) = 1 + w by dsimp [w]; ring]
        exact (Complex.norm_log_one_add_half_le_self hw).trans
          ((by linarith [norm_nonneg w] : (3 / 2) * ‖w‖ ≤ 1).trans (le_max_left _ _))
      · push Not at hfar
        have hζz_ge : δ ≤ ‖ζ - z‖ := by
          by_contra hlt; push Not at hlt
          have hle1 : ‖ζ - z‖ ≤ δ₁ := (lt_of_lt_of_le hlt (min_le_left _ _)).le
          exact hζR (hKδ₁ (Metric.closedBall_subset_cthickening hz δ₁
            (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hle1))))
        let u : ℂ := 1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))
        have hζx₀_pos : 0 < ‖ζ - (x₀ : ℂ)‖ := lt_of_lt_of_le hδ hζx₀_ge
        have hu_eq : u = (ζ - z) / (ζ - (x₀ : ℂ)) := by
          dsimp [u]; field_simp [norm_ne_zero_iff.mp hζx₀_pos.ne']; ring
        have hu_low : δ / (2 * D) ≤ ‖u‖ := by
          rw [hu_eq, norm_div]
          exact (div_le_div_of_nonneg_right hζz_ge (by positivity)).trans
            (div_le_div_of_nonneg_left (norm_nonneg _) hζx₀_pos hfar.le)
        have hu_high : ‖u‖ ≤ 1 + D / δ := by
          calc ‖1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))‖
            _ ≤ ‖(1 : ℂ)‖ + ‖(z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ))‖ := norm_sub_le _ _
            _ = 1 + ‖z - (x₀ : ℂ)‖ / ‖ζ - (x₀ : ℂ)‖ := by rw [norm_one, norm_div]
            _ ≤ 1 + D / δ := by gcongr; exact hDK z hz
        have hlog_low := Real.log_le_log (by positivity) hu_low
        have hlog_high := Real.log_le_log (lt_of_lt_of_le (by positivity) hu_low) hu_high
        have habs_log : |Real.log ‖u‖| ≤ |Real.log (δ / (2 * D))| + |Real.log (1 + D / δ)| :=
          abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (δ / (2 * D))), abs_nonneg (Real.log (1 + D / δ))],
             by linarith [le_abs_self (Real.log (1 + D / δ)), abs_nonneg (Real.log (δ / (2 * D)))]⟩
        have hnorm_clog : ‖Complex.log u‖ ≤ |Real.log ‖u‖| + Real.pi := by
          rw [Complex.log]
          exact (norm_add_le _ _).trans (by
            simpa [Real.norm_eq_abs] using add_le_add_left (Complex.abs_arg_le_pi u) |Real.log ‖u‖|)
        exact (hnorm_clog.trans (by linarith)).trans (le_max_right _ _)
    have hsum_le : ‖((P' n).roots.map fun ζ ↦
        Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))).sum‖ ≤ C' * V' n * BK := by
      have h1 := norm_multiset_sum_le (B := BK) fun w hw ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hw; exact hterm ζ hζ
      rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_right (hgood' n).2.1 (le_trans zero_le_one (le_max_left _ _)))
    have hbase : ‖((1 / V' n) * Real.log ((P' n).eval (x₀ : ℂ)).re : ℝ)‖ ≤ M₁ :=
      (hM₀ _ ⟨n, rfl⟩).trans (le_max_left M₀ 0)
    have hsplit : F' n z = (((1 / V' n) * Real.log ((P' n).eval (x₀ : ℂ)).re : ℝ) : ℂ) +
        ((1 / V' n : ℝ) : ℂ) * ((P' n).roots.map fun ζ ↦
          Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))).sum := by
      simp [F', holomorphicLogPoly, mul_add]
    rw [hsplit]
    calc _ ≤ ‖(((1 / V' n) * Real.log ((P' n).eval (x₀ : ℂ)).re : ℝ) : ℂ)‖ +
            ‖((1 / V' n : ℝ) : ℂ) * ((P' n).roots.map fun ζ ↦
              Complex.log (1 - (z - (x₀ : ℂ)) / (ζ - (x₀ : ℂ)))).sum‖ := norm_add_le _ _
      _ ≤ M₁ + (1 / V' n) * (C' * V' n * BK) := by
          rw [Complex.norm_real]
          refine add_le_add hbase ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M₁ + C' * BK := by congr 1; field_simp [hVn.ne']
  have hF'_lim : ∀ t ∈ Set.Ioo a b, ∀ y : ℝ,
      Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (t : ℂ)).re) atTop (𝓝 y) →
      Tendsto (fun n ↦ F' n (t : ℂ)) atTop (𝓝 (y : ℂ)) := by
    intro t ht y hy
    have hreal : ∀ n,
        F' n (t : ℂ) = (((1 / V' n) * Real.log ((P' n).eval (t : ℂ)).re : ℝ) : ℂ) := by
      intro n
      rw [show F' n (t : ℂ) = ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₀ (t : ℂ) from rfl,
        holomorphicLogPoly_ofReal_eq hstar (hgood' n).2.2.1 hx₀ hsub (hgood' n).2.2.2 ht]
      push_cast; rfl
    simp_rw [hreal]
    refine (Complex.continuous_ofReal.tendsto y).comp (hy.congr' ?_)
    filter_upwards [eventually_ge_atTop N₀] with n hn; simp [P', V', hn]
  have hAsub : Complex.ofReal '' Set.Ioo a b ⊆ R := by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht
  obtain ⟨g, hg_diff, hconv'⟩ := TauCeti.vitali hR (isPreconnected_of_starConvex hstar)
    hF'_diff hF'_bdd hAsub (hsub x₀ hx₀) (accPt_ofReal_Ioo hx₀) fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨y, hy⟩ := hlim t ht
      exact ⟨(y : ℂ), hF'_lim t ht y hy⟩
  refine ⟨g, hg_diff.analyticOnNhd hR, fun t ht ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hlim t ht
    have hgy : g (t : ℂ) = (y : ℂ) :=
      tendsto_nhds_unique (hconv'.tendsto_at (hsub t ht)) (hF'_lim t ht y hy)
    rw [hgy, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hy, rfl⟩
  · obtain ⟨hgk_diff, hgk_conv'⟩ :=
      tendstoLocallyUniformlyOn_logDerivOp_iter hR (.of_forall hF'_diff) hg_diff hconv' k
    refine ⟨hgk_diff.analyticOnNhd hR, hgk_conv'.congr_inseparable ?_⟩
    filter_upwards [eventually_ge_atTop N₀] with n hn z _
    have hFn : F' n = fun w ↦ ((1 / V n : ℝ) : ℂ) * holomorphicLogPoly (P n) x₀ w := by
      ext w; simp [F', P', V', hn]
    rw [hFn]

/-- **Yang–Lee Theorem and Locally Uniform Convergence on Arbitrary Preconnected Root-Free
Domains.** On any open preconnected complex domain `R` containing a positive real segment
`(a, b)` (without requiring simple connectivity or star-convexity), if the polynomials `P n` are
eventually root-free on `R`, take positive real values on `(a, b)`, satisfy
`deg (P n) ≤ C * V n` with `0 < V n`, and `(1 / V n) * log (P n x)` converges pointwise on
`(a, b)`, then the single-valued first logarithmic derivative
`z ↦ (1 / V n) * z * (P n)'(z) / (P n)(z)` and all higher logarithmic derivatives
`(z d/dz)^m` converge locally uniformly on the whole region `R` to complex-analytic limits,
switching `lim_{n → ∞}` and `z d/dz` throughout `R`. -/
theorem yangLee_logDeriv_preconnected {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ} {C : ℝ} {R : Set ℂ}
    {a b : ℝ} (hR : IsOpen R) (hconn : IsPreconnected R) (hab : a < b)
    (hsub : ∀ t ∈ Set.Ioo a b, (t : ℂ) ∈ R)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ R, (P n).eval z ≠ 0)
    (hpos : ∀ᶠ n in atTop, ∀ t ∈ Set.Ioo a b,
      0 < ((P n).eval (t : ℂ)).re ∧ ((P n).eval (t : ℂ)).im = 0)
    (hlim : ∀ t ∈ Set.Ioo a b,
      ∃ y : ℝ, Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (t : ℂ)).re) atTop (𝓝 y)) :
    ∃ g₁ : ℂ → ℂ, AnalyticOnNhd ℂ g₁ R ∧
      ∀ m : ℕ, AnalyticOnNhd ℂ (logDerivOp^[m] g₁) R ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ logDerivOp^[m]
            (fun z ↦ ((1 / V n : ℝ) : ℂ) * (z * (P n).derivative.eval z / (P n).eval z)))
          (logDerivOp^[m] g₁) atTop R := by
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hR (x₀ : ℂ) (hsub x₀ hx₀)
  let r : ℝ := min r₀ (min (x₀ - a) (b - x₀))
  have hr : 0 < r := lt_min hr₀ (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hBR : Metric.ball (x₀ : ℂ) r ⊆ R := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hIsub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo a b := fun t ht ↦
    ⟨by linarith [ht.1, (min_le_right r₀ _).trans (min_le_left (x₀ - a) (b - x₀))],
      by linarith [ht.2, (min_le_right r₀ _).trans (min_le_right (x₀ - a) (b - x₀))]⟩
  have hBsub : ∀ t ∈ Set.Ioo (x₀ - r) (x₀ + r), (t : ℂ) ∈ Metric.ball (x₀ : ℂ) r := fun t ht ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstarB : StarConvex ℝ (x₀ : ℂ) (Metric.ball (x₀ : ℂ) r) :=
    (convex_ball (x₀ : ℂ) r).starConvex (Metric.mem_ball_self hr)
  obtain ⟨g₀, _, _, hB_iter⟩ := yangLee_starConvex Metric.isOpen_ball hstarB
    ⟨by linarith, by linarith⟩ hBsub hV hdeg
    (hroot.mono fun _ hn z hz ↦ hn z (hBR hz))
    (hpos.mono fun _ hn t ht ↦ hn t (hIsub ht))
    (fun t ht ↦ hlim t (hIsub ht))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hV.and (hdeg.and hroot))
  let P' (n : ℕ) : Polynomial ℂ := if N₀ ≤ n then P n else P N₀
  let V' (n : ℕ) : ℝ := if N₀ ≤ n then V n else V N₀
  let C' : ℝ := max C 0
  have hgood' : ∀ n, 0 < V' n ∧ ((P' n).natDegree : ℝ) ≤ C' * V' n ∧
      (∀ z ∈ R, (P' n).eval z ≠ 0) := by
    intro n
    have hn : 0 < V' n ∧ ((P' n).natDegree : ℝ) ≤ C * V' n ∧ (∀ z ∈ R, (P' n).eval z ≠ 0) := by
      dsimp [P', V']; split_ifs with hle; exacts [hN₀ n hle, hN₀ N₀ le_rfl]
    exact ⟨hn.1, hn.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hn.1.le), hn.2.2⟩
  let G' (n : ℕ) (z : ℂ) : ℂ :=
    ((1 / V' n : ℝ) : ℂ) * (z * (P' n).derivative.eval z / (P' n).eval z)
  have hG'_diff : ∀ n, DifferentiableOn ℂ (G' n) R := fun n ↦
    ((differentiableOn_id.mul (P' n).derivative.differentiableOn).div
      (P' n).differentiableOn fun z hz ↦ (hgood' n).2.2 z hz).const_mul _
  have hG'_bdd : TauCeti.IsLocallyBoundedOn G' R := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKR hK
    obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hR hKR
    obtain ⟨D₀, hD₀⟩ := hK.isBounded.exists_norm_le
    let D : ℝ := max D₀ 0
    refine ⟨C' * D / δ, fun n z hz ↦ ?_⟩
    have hVn : 0 < V' n := (hgood' n).1
    have hdiv_le : ‖(P' n).derivative.eval z / (P' n).eval z‖ ≤ C' * V' n * δ⁻¹ := by
      rw [eval_derivative_div_eval_eq_sum_roots ((hgood' n).2.2 z (hKR hz))]
      have h1 := norm_multiset_sum_le (B := δ⁻¹) fun w hw ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hw
        have hζR : ζ ∉ R := fun hmem ↦ (hgood' n).2.2 ζ hmem (isRoot_of_mem_roots hζ)
        have hdist : δ ≤ ‖z - ζ‖ := by
          by_contra hlt; push Not at hlt
          exact hζR (hKδ (Metric.closedBall_subset_cthickening hz δ
            (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hlt.le))))
        rw [norm_inv]; exact inv_anti₀ hδ hdist
      rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hgood' n).2.1 (inv_nonneg.mpr hδ.le))
    dsimp [G']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc, norm_mul]
    calc (1 / V' n) * (‖z‖ * ‖(P' n).derivative.eval z / (P' n).eval z‖)
      _ ≤ (1 / V' n) * (D * (C' * V' n * δ⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ((hD₀ z hz).trans (le_max_left D₀ 0)) hdiv_le (norm_nonneg _)
              (le_max_right D₀ 0)) (by positivity)
      _ = C' * D / δ := by field_simp [hVn.ne']
  have haccB : AccPt (x₀ : ℂ) (𝓟 (Metric.ball (x₀ : ℂ) r)) :=
    (accPt_ofReal_Ioo (a := x₀ - r) (b := x₀ + r) ⟨by linarith, by linarith⟩).mono
      (principal_mono.mpr fun _ ⟨t, ht, htz⟩ ↦ htz ▸ hBsub t ht)
  obtain ⟨g₁, hg₁_diff, hG'_conv⟩ := TauCeti.vitali hR hconn hG'_diff hG'_bdd hBR
    (hsub x₀ hx₀) haccB fun z hz ↦ by
      refine ⟨logDerivOp g₀ z, ((hB_iter 1).2.tendsto_at hz).congr' ?_⟩
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hrootB : ∀ w ∈ Metric.ball (x₀ : ℂ) r, (P n).eval w ≠ 0 :=
        fun w hw ↦ (hN₀ n hn).2.2 w (hBR hw)
      have hd : deriv (fun w ↦ ((1 / V n : ℝ) : ℂ) * holomorphicLogPoly (P n) x₀ w) z =
          ((1 / V n : ℝ) : ℂ) * ((P n).derivative.eval z / (P n).eval z) := by
        rw [deriv_const_mul _ ((differentiableOn_holomorphicLogPoly hstarB hrootB).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz)), deriv_holomorphicLogPoly hstarB hrootB hz]
      have hGn_z : G' n z = ((1 / V n : ℝ) : ℂ) * (z * (P n).derivative.eval z / (P n).eval z) := by
        simp [G', P', V', hn]
      rw [Function.iterate_one, logDerivOp, hd, hGn_z]; ring
  refine ⟨g₁, hg₁_diff.analyticOnNhd hR, fun m ↦ ?_⟩
  obtain ⟨hgm_diff, hgm_conv'⟩ :=
    tendstoLocallyUniformlyOn_logDerivOp_iter hR (.of_forall hG'_diff) hg₁_diff hG'_conv m
  refine ⟨hgm_diff.analyticOnNhd hR, hgm_conv'.congr_inseparable ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn z _
  have hGn : G' n =
      fun w ↦ ((1 / V n : ℝ) : ℂ) * (w * (P n).derivative.eval w / (P n).eval w) := by
    ext w; simp [G', P', V', hn]
  rw [hGn]

/-- **Real-Parameter (`α`-Coordinate) Yang–Lee Theorem.**
Suppose `(1 / V n) * log (P n (e^a))` converges pointwise to `f a` for `a ∈ (α₀ - δ, α₀ + δ)`,
`deg (P n) ≤ C * V n` with `0 < V n`, `P n (e^a)` is positive real on `(α₀ - δ, α₀ + δ)`, and
`P n` is eventually root-free in `Metric.ball (e^{α₀}) ρ` (`ρ > 0`). Then there exists
`η ∈ (0, δ)` such that `f` is real-analytic on `(α₀ - η, α₀ + η)` (in particular
`AnalyticAt ℝ f α₀`) and for every order `k : ℕ`, the `k`-th real derivative of
`u ↦ (1 / V n) * log (P n (e^u))` converges uniformly on `[α₀ - η, α₀ + η]` to
`iteratedDeriv k f`. -/
theorem yangLee_real_exp {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ} {C : ℝ} {f : ℝ → ℝ}
    {α₀ δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hpos : ∀ᶠ n in atTop, ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      0 < ((P n).eval (Real.exp a : ℂ)).re ∧ ((P n).eval (Real.exp a : ℂ)).im = 0)
    (hlim : ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (Real.exp a : ℂ)).re) atTop (𝓝 (f a)))
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (Real.exp α₀ : ℂ) ρ, (P n).eval z ≠ 0) :
    ∃ η > 0, η < δ ∧
      AnalyticOnNhd ℝ f (Set.Ioo (α₀ - η) (α₀ + η)) ∧
      AnalyticAt ℝ f α₀ ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n a ↦ iteratedDeriv k
          (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re) a)
        (iteratedDeriv k f) atTop (Set.Icc (α₀ - η) (α₀ + η)) := by
  let x₀ : ℝ := Real.exp α₀
  have hball_mem : Complex.exp ⁻¹' Metric.ball (x₀ : ℂ) ρ ∈ 𝓝 (α₀ : ℂ) :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [Complex.ofReal_exp]; exact Metric.mem_ball_self hρ))
  obtain ⟨r_w, hr_w, hsub_exp⟩ := Metric.mem_nhds_iff.mp hball_mem
  let η : ℝ := min (r_w / 3) (δ / 3)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
  have h2ηδ : 2 * η < δ := by linarith [min_le_right (r_w / 3) (δ / 3)]
  have h2ηrw : 2 * η < r_w := by linarith [min_le_left (r_w / 3) (δ / 3)]
  let Uw : Set ℂ := Metric.ball (α₀ : ℂ) (2 * η)
  have hUw_exp : MapsTo Complex.exp Uw (Metric.ball (x₀ : ℂ) ρ) := fun _ hw ↦
    hsub_exp (Metric.ball_subset_ball h2ηrw.le hw)
  let a₁ : ℝ := Real.exp (α₀ - 2 * η)
  let b₁ : ℝ := Real.exp (α₀ + 2 * η)
  have hx₀_ab : x₀ ∈ Set.Ioo a₁ b₁ :=
    ⟨Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩
  have hlog_bounds : ∀ t ∈ Set.Ioo a₁ b₁, α₀ - 2 * η < Real.log t ∧ Real.log t < α₀ + 2 * η := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (α₀ - 2 * η)]; exact Real.log_lt_log (Real.exp_pos _) ht.1
    · rw [← Real.log_exp (α₀ + 2 * η)]
      exact Real.log_lt_log (lt_trans (Real.exp_pos _) ht.1) ht.2
  have hab_sub : ∀ t ∈ Set.Ioo a₁ b₁, (t : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ := by
    intro t ht
    have hbd := hlog_bounds t ht
    have hlog_mem : (Real.log t : ℂ) ∈ Uw := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    have hexp_log : Complex.exp (Real.log t : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (lt_trans (Real.exp_pos _) ht.1)]
    exact hexp_log ▸ hUw_exp hlog_mem
  have hlog_Ioo : ∀ t ∈ Set.Ioo a₁ b₁, Real.log t ∈ Set.Ioo (α₀ - δ) (α₀ + δ) := fun t ht ↦ by
    have hbd := hlog_bounds t ht; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hstarB : StarConvex ℝ (x₀ : ℂ) (Metric.ball (x₀ : ℂ) ρ) :=
    (convex_ball (x₀ : ℂ) ρ).starConvex (Metric.mem_ball_self hρ)
  obtain ⟨gz, hgz_ana, hgz_real, hgz_iter⟩ := yangLee_starConvex Metric.isOpen_ball hstarB
    hx₀_ab hab_sub hV hdeg hroot
    (hpos.mono fun _ hn t ht ↦ by
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht.1)] using hn (Real.log t) (hlog_Ioo t ht))
    (fun t ht ↦ ⟨f (Real.log t), by
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht.1)] using
        hlim (Real.log t) (hlog_Ioo t ht)⟩)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hV.and (hdeg.and (hroot.and hpos)))
  let P' (n : ℕ) : Polynomial ℂ := if N₀ ≤ n then P n else P N₀
  let V' (n : ℕ) : ℝ := if N₀ ≤ n then V n else V N₀
  let Hn (n : ℕ) (w : ℂ) : ℂ :=
    ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₀ (Complex.exp w)
  let H (w : ℂ) : ℂ := gz (Complex.exp w)
  have hP'_good : ∀ n, (∀ z ∈ Metric.ball (x₀ : ℂ) ρ, (P' n).eval z ≠ 0) ∧
      (∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
        0 < ((P' n).eval (Real.exp a : ℂ)).re ∧ ((P' n).eval (Real.exp a : ℂ)).im = 0) := by
    intro n; dsimp [P']; split_ifs with hle
    · exact ⟨(hN₀ n hle).2.2.1, (hN₀ n hle).2.2.2⟩
    · exact ⟨(hN₀ N₀ le_rfl).2.2.1, (hN₀ N₀ le_rfl).2.2.2⟩
  have hHn_diff : ∀ n, DifferentiableOn ℂ (Hn n) Uw := fun n ↦
    ((differentiableOn_holomorphicLogPoly hstarB (hP'_good n).1).comp
      Complex.differentiable_exp.differentiableOn hUw_exp).const_mul _
  have hH_diff : DifferentiableOn ℂ H Uw :=
    hgz_ana.differentiableOn.comp Complex.differentiable_exp.differentiableOn hUw_exp
  have hH_conv : TendstoLocallyUniformlyOn Hn H atTop Uw := by
    have h0 : TendstoLocallyUniformlyOn
        (fun n z ↦ ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₀ z) gz
        atTop (Metric.ball (x₀ : ℂ) ρ) := by
      refine (hgz_iter 0).2.congr_inseparable ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn z _; simp [P', V', hn]
    exact h0.comp Complex.exp hUw_exp Complex.continuous_exp.continuousOn
  let fn' (n : ℕ) (u : ℝ) : ℝ := (1 / V' n) * Real.log ((P' n).eval (Real.exp u : ℂ)).re
  let I2 : Set ℝ := Set.Ioo (α₀ - 2 * η) (α₀ + 2 * η)
  have hI2_Uw : ∀ u ∈ I2, (u : ℂ) ∈ Uw := fun u hu ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hHn_eq : ∀ n, ∀ u ∈ I2, Hn n (u : ℂ) = (fn' n u : ℂ) := by
    intro n u hu
    have hexp_ab : Real.exp u ∈ Set.Ioo a₁ b₁ :=
      ⟨Real.exp_lt_exp.mpr hu.1, Real.exp_lt_exp.mpr hu.2⟩
    have hpos_ab : ∀ t ∈ Set.Ioo a₁ b₁,
        0 < ((P' n).eval (t : ℂ)).re ∧ ((P' n).eval (t : ℂ)).im = 0 := fun t ht ↦ by
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht.1)] using
        (hP'_good n).2 (Real.log t) (hlog_Ioo t ht)
    change ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₀ (Complex.exp (u : ℂ)) =
      (fn' n u : ℂ)
    rw [← Complex.ofReal_exp,
      holomorphicLogPoly_ofReal_eq hstarB (hP'_good n).1 hx₀_ab hab_sub hpos_ab hexp_ab]
    simp [fn']
  have hH_eq : ∀ u ∈ I2, H (u : ℂ) = (f u : ℂ) := by
    intro u hu
    have hgz_u := hgz_real (Real.exp u) ⟨Real.exp_lt_exp.mpr hu.1, Real.exp_lt_exp.mpr hu.2⟩
    have hre_eq := tendsto_nhds_unique hgz_u.1 (hlim u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    change gz (Complex.exp (u : ℂ)) = (f u : ℂ)
    rw [← Complex.ofReal_exp]; exact Complex.ext hre_eq hgz_u.2
  have hf_ana : AnalyticOnNhd ℝ f I2 := by
    intro u hu
    have hHu : AnalyticAt ℝ H (u : ℂ) :=
      ((hH_diff.analyticOnNhd Metric.isOpen_ball) (u : ℂ) (hI2_Uw u hu)).restrictScalars
    refine ((Complex.reCLM.analyticAt _).comp (hHu.comp (Complex.ofRealCLM.analyticAt u))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    change (H (t : ℂ)).re = f t
    rw [hH_eq t ht, Complex.ofReal_re]
  refine ⟨η, hη, hηδ, hf_ana.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    hf_ana α₀ ⟨by linarith, by linarith⟩, fun k ↦ ?_⟩
  have hiter_conv :=
    (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hHn_diff hH_diff hH_conv k).2
  let K : Set ℂ := Complex.ofReal '' Set.Icc (α₀ - η) (α₀ + η)
  have hK_unif : TendstoUniformlyOn (fun n ↦ iteratedDeriv k (Hn n)) (iteratedDeriv k H)
      atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.image Complex.continuous_ofReal)).mp
      (hiter_conv.mono fun _ ⟨u, hu, hzu⟩ ↦ hzu ▸ hI2_Uw u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hH_k := (iteratedDeriv_ofReal_eq Metric.isOpen_ball isOpen_Ioo hI2_Uw hH_diff hH_eq k).2
  rw [Metric.tendstoUniformlyOn_iff] at hK_unif ⊢
  intro ε hε
  filter_upwards [hK_unif ε hε, eventually_ge_atTop N₀] with n hn_eps hn_ge a ha
  have ha_I2 : a ∈ I2 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hHn_k :=
    (iteratedDeriv_ofReal_eq Metric.isOpen_ball isOpen_Ioo hI2_Uw (hHn_diff n) (hHn_eq n) k).2
      a ha_I2
  have hfn_eq : fn' n = fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re := by
    ext u; simp [fn', P', V', hn_ge]
  have hdist := hn_eps (a : ℂ) ⟨a, ha, rfl⟩
  rw [hH_k a ha_I2, hHn_k, hfn_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    ← dist_eq_norm] at hdist
  exact hdist

/-- Moving-point second-derivative convergence corollary: under the hypotheses of
`yangLee_real_exp`, for any sequence `t n → 0`, the second derivative wrt `α` of the scaled
finite-size free energy evaluated at `α₀ + t n` converges to `deriv (deriv f) α₀`. -/
theorem yangLee_real_exp_secondDeriv_tendsto {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ} {C : ℝ}
    {f : ℝ → ℝ} {α₀ δ ρ : ℝ} {t : ℕ → ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hpos : ∀ᶠ n in atTop, ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      0 < ((P n).eval (Real.exp a : ℂ)).re ∧ ((P n).eval (Real.exp a : ℂ)).im = 0)
    (hlim : ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (Real.exp a : ℂ)).re) atTop (𝓝 (f a)))
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (Real.exp α₀ : ℂ) ρ, (P n).eval z ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ deriv (deriv
        (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re)) (α₀ + t n))
      atTop (𝓝 (deriv (deriv f) α₀)) := by
  obtain ⟨η, hη, _, hf_ana_nhd, _, hunif⟩ := yangLee_real_exp hδ hρ hV hdeg hpos hlim hroot
  have hunif2 := hunif 2
  have h2_eq : ∀ g : ℝ → ℝ, iteratedDeriv 2 g = deriv (deriv g) := fun g ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [h2_eq] at hunif2
  have hf''_cont : ContinuousAt (deriv (deriv f)) α₀ :=
    ((hf_ana_nhd.deriv.deriv) α₀ ⟨by linarith, by linarith⟩).continuousAt
  have hshift : Tendsto (fun n ↦ α₀ + t n) atTop (𝓝 α₀) := by
    simpa using tendsto_const_nhds.add ht
  have hf''_tendsto : Tendsto (fun n ↦ deriv (deriv f) (α₀ + t n)) atTop
      (𝓝 (deriv (deriv f) α₀)) := hf''_cont.tendsto.comp hshift
  rw [Metric.tendsto_nhds] at hf''_tendsto ht ⊢
  rw [Metric.tendstoUniformlyOn_iff] at hunif2
  intro ε hε
  filter_upwards [hunif2 (ε / 2) (half_pos hε), hf''_tendsto (ε / 2) (half_pos hε),
    ht η hη] with n hn_u hn_f hn_t
  have hmem : α₀ + t n ∈ Set.Icc (α₀ - η) (α₀ + η) := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hn_t
    exact ⟨by linarith [hn_t.1], by linarith [hn_t.2]⟩
  calc dist (deriv (deriv (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re))
          (α₀ + t n)) (deriv (deriv f) α₀)
    _ ≤ dist (deriv (deriv (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re))
          (α₀ + t n)) (deriv (deriv f) (α₀ + t n)) +
        dist (deriv (deriv f) (α₀ + t n)) (deriv (deriv f) α₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hn_u (α₀ + t n) hmem) hn_f
    _ = ε := add_halves ε

/-- One-sided-limit variant of `yangLee_real_exp` for boundary couplings (such as `β₂ = 0` in the
three-parameter model): if `f` is real-analytic on `(α₀ - δ, α₀ + δ)`, `P n (e^a)` is positive real
on `(α₀ - δ, α₀ + δ)`, `P n` is eventually root-free in `Metric.ball (e^{α₀}) ρ`, and
`(1 / V n) * log (P n (e^a))` converges pointwise to `f a` on the open right half-interval
`(α₀, α₀ + δ)`, then for some `η ∈ (0, δ)` all `k`-th real derivatives converge uniformly to
`iteratedDeriv k f` on `[α₀ - η, α₀ + η]`. -/
theorem yangLee_real_exp_of_right_nhd {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ} {C : ℝ} {f : ℝ → ℝ}
    {α₀ δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hpos : ∀ᶠ n in atTop, ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      0 < ((P n).eval (Real.exp a : ℂ)).re ∧ ((P n).eval (Real.exp a : ℂ)).im = 0)
    (hf_ana : AnalyticOnNhd ℝ f (Set.Ioo (α₀ - δ) (α₀ + δ)))
    (hlim : ∀ a ∈ Set.Ioo α₀ (α₀ + δ),
      Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (Real.exp a : ℂ)).re) atTop (𝓝 (f a)))
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (Real.exp α₀ : ℂ) ρ, (P n).eval z ≠ 0) :
    ∃ η > 0, η < δ ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n a ↦ iteratedDeriv k
          (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re) a)
        (iteratedDeriv k f) atTop (Set.Icc (α₀ - η) (α₀ + η)) := by
  let x₀ : ℝ := Real.exp α₀
  have hball_mem : Complex.exp ⁻¹' Metric.ball (x₀ : ℂ) ρ ∈ 𝓝 (α₀ : ℂ) :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [Complex.ofReal_exp]; exact Metric.mem_ball_self hρ))
  obtain ⟨r_w, hr_w, hsub_exp⟩ := Metric.mem_nhds_iff.mp hball_mem
  let η : ℝ := min (r_w / 3) (δ / 3)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
  have h2ηδ : 2 * η < δ := by linarith [min_le_right (r_w / 3) (δ / 3)]
  have h2ηrw : 2 * η < r_w := by linarith [min_le_left (r_w / 3) (δ / 3)]
  let Uw : Set ℂ := Metric.ball (α₀ : ℂ) (2 * η)
  have hUw_exp : MapsTo Complex.exp Uw (Metric.ball (x₀ : ℂ) ρ) := fun _ hw ↦
    hsub_exp (Metric.ball_subset_ball h2ηrw.le hw)
  let a₁ : ℝ := Real.exp (α₀ - 2 * η)
  let b₁ : ℝ := Real.exp (α₀ + 2 * η)
  let x₁ : ℝ := Real.exp (α₀ + η)
  have hx₁_ab : x₁ ∈ Set.Ioo a₁ b₁ :=
    ⟨Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩
  have hx₁_right : x₁ ∈ Set.Ioo x₀ b₁ :=
    ⟨Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩
  have hlog_bounds : ∀ t ∈ Set.Ioo a₁ b₁, α₀ - 2 * η < Real.log t ∧ Real.log t < α₀ + 2 * η := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (α₀ - 2 * η)]; exact Real.log_lt_log (Real.exp_pos _) ht.1
    · rw [← Real.log_exp (α₀ + 2 * η)]
      exact Real.log_lt_log (lt_trans (Real.exp_pos _) ht.1) ht.2
  have hab_sub : ∀ t ∈ Set.Ioo a₁ b₁, (t : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ := by
    intro t ht
    have hbd := hlog_bounds t ht
    have hlog_mem : (Real.log t : ℂ) ∈ Uw := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    have hexp_log : Complex.exp (Real.log t : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (lt_trans (Real.exp_pos _) ht.1)]
    exact hexp_log ▸ hUw_exp hlog_mem
  have hright_sub_ab : Set.Ioo x₀ b₁ ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
    ⟨lt_trans (Real.exp_lt_exp.mpr (by linarith)) ht.1, ht.2⟩
  have hright_sub : ∀ t ∈ Set.Ioo x₀ b₁, (t : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ :=
    fun t ht ↦ hab_sub t (hright_sub_ab ht)
  have hlog_Ioo : ∀ t ∈ Set.Ioo a₁ b₁, Real.log t ∈ Set.Ioo (α₀ - δ) (α₀ + δ) := fun t ht ↦ by
    have hbd := hlog_bounds t ht; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hlog_right : ∀ t ∈ Set.Ioo x₀ b₁, Real.log t ∈ Set.Ioo α₀ (α₀ + δ) := fun t ht ↦ by
    refine ⟨?_, (hlog_Ioo t (hright_sub_ab ht)).2⟩
    rw [← Real.log_exp α₀]; exact Real.log_lt_log (Real.exp_pos α₀) ht.1
  have hstarB₁ : StarConvex ℝ (x₁ : ℂ) (Metric.ball (x₀ : ℂ) ρ) :=
    (convex_ball (x₀ : ℂ) ρ).starConvex (hab_sub x₁ hx₁_ab)
  obtain ⟨gz, hgz_ana, hgz_real, hgz_iter⟩ := yangLee_starConvex Metric.isOpen_ball hstarB₁
    hx₁_right hright_sub hV hdeg hroot
    (hpos.mono fun _ hn t ht ↦ by
      have ht' := hright_sub_ab ht
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht'.1)] using
        hn (Real.log t) (hlog_Ioo t ht'))
    (fun t ht ↦ ⟨f (Real.log t), by
      have ht' := hright_sub_ab ht
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht'.1)] using
        hlim (Real.log t) (hlog_right t ht)⟩)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hV.and (hdeg.and (hroot.and hpos)))
  let P' (n : ℕ) : Polynomial ℂ := if N₀ ≤ n then P n else P N₀
  let V' (n : ℕ) : ℝ := if N₀ ≤ n then V n else V N₀
  let Hn (n : ℕ) (w : ℂ) : ℂ :=
    ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₁ (Complex.exp w)
  let H (w : ℂ) : ℂ := gz (Complex.exp w)
  have hP'_good : ∀ n, (∀ z ∈ Metric.ball (x₀ : ℂ) ρ, (P' n).eval z ≠ 0) ∧
      (∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
        0 < ((P' n).eval (Real.exp a : ℂ)).re ∧ ((P' n).eval (Real.exp a : ℂ)).im = 0) := by
    intro n; dsimp [P']; split_ifs with hle
    · exact ⟨(hN₀ n hle).2.2.1, (hN₀ n hle).2.2.2⟩
    · exact ⟨(hN₀ N₀ le_rfl).2.2.1, (hN₀ N₀ le_rfl).2.2.2⟩
  have hHn_diff : ∀ n, DifferentiableOn ℂ (Hn n) Uw := fun n ↦
    ((differentiableOn_holomorphicLogPoly hstarB₁ (hP'_good n).1).comp
      Complex.differentiable_exp.differentiableOn hUw_exp).const_mul _
  have hH_diff : DifferentiableOn ℂ H Uw :=
    hgz_ana.differentiableOn.comp Complex.differentiable_exp.differentiableOn hUw_exp
  have hH_conv : TendstoLocallyUniformlyOn Hn H atTop Uw := by
    have h0 : TendstoLocallyUniformlyOn
        (fun n z ↦ ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₁ z) gz
        atTop (Metric.ball (x₀ : ℂ) ρ) := by
      refine (hgz_iter 0).2.congr_inseparable ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn z _; simp [P', V', hn]
    exact h0.comp Complex.exp hUw_exp Complex.continuous_exp.continuousOn
  let fn' (n : ℕ) (u : ℝ) : ℝ := (1 / V' n) * Real.log ((P' n).eval (Real.exp u : ℂ)).re
  let I2 : Set ℝ := Set.Ioo (α₀ - 2 * η) (α₀ + 2 * η)
  have hI2_Uw : ∀ u ∈ I2, (u : ℂ) ∈ Uw := fun u hu ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hHn_eq : ∀ n, ∀ u ∈ I2, Hn n (u : ℂ) = (fn' n u : ℂ) := by
    intro n u hu
    have hexp_ab : Real.exp u ∈ Set.Ioo a₁ b₁ :=
      ⟨Real.exp_lt_exp.mpr hu.1, Real.exp_lt_exp.mpr hu.2⟩
    have hpos_ab : ∀ t ∈ Set.Ioo a₁ b₁,
        0 < ((P' n).eval (t : ℂ)).re ∧ ((P' n).eval (t : ℂ)).im = 0 := fun t ht ↦ by
      simpa [Real.exp_log (lt_trans (Real.exp_pos _) ht.1)] using
        (hP'_good n).2 (Real.log t) (hlog_Ioo t ht)
    change ((1 / V' n : ℝ) : ℂ) * holomorphicLogPoly (P' n) x₁ (Complex.exp (u : ℂ)) =
      (fn' n u : ℂ)
    rw [← Complex.ofReal_exp,
      holomorphicLogPoly_ofReal_eq hstarB₁ (hP'_good n).1 hx₁_ab hab_sub hpos_ab hexp_ab]
    simp [fn']
  have hH_im : ∀ u ∈ I2, (H (u : ℂ)).im = 0 := by
    intro u hu
    have him_lim : Tendsto (fun n ↦ (Hn n (u : ℂ)).im) atTop (𝓝 (H (u : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp (hH_conv.tendsto_at (hI2_Uw u hu))
    have him_zero : (fun n ↦ (Hn n (u : ℂ)).im) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ by rw [hHn_eq n u hu, Complex.ofReal_im]
    rw [him_zero] at him_lim
    exact tendsto_nhds_unique him_lim tendsto_const_nhds
  have hRe_ana : AnalyticOnNhd ℝ (fun u : ℝ ↦ (H (u : ℂ)).re) I2 := by
    intro u hu
    have hHu : AnalyticAt ℝ H (u : ℂ) :=
      ((hH_diff.analyticOnNhd Metric.isOpen_ball) (u : ℂ) (hI2_Uw u hu)).restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (hHu.comp (Complex.ofRealCLM.analyticAt u))
  have hf_ana_I2 : AnalyticOnNhd ℝ f I2 :=
    hf_ana.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hev_re : (fun u : ℝ ↦ (H (u : ℂ)).re) =ᶠ[𝓝 (α₀ + η)] f := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show α₀ + η ∈ Set.Ioo α₀ (α₀ + 2 * η) from ⟨by linarith, by linarith⟩)] with t ht
    have hgz_t := hgz_real (Real.exp t) ⟨Real.exp_lt_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩
    have hre_eq := tendsto_nhds_unique hgz_t.1 (hlim t ⟨ht.1, by linarith [ht.2]⟩)
    change (gz (Complex.exp (t : ℂ))).re = f t
    rwa [← Complex.ofReal_exp]
  have hRe_eq : Set.EqOn (fun u : ℝ ↦ (H (u : ℂ)).re) f I2 :=
    hRe_ana.eqOn_of_preconnected_of_eventuallyEq hf_ana_I2 isPreconnected_Ioo
      ⟨by linarith, by linarith⟩ hev_re
  have hH_eq : ∀ u ∈ I2, H (u : ℂ) = (f u : ℂ) := fun u hu ↦
    Complex.ext (by simpa using hRe_eq hu) (by simpa using hH_im u hu)
  refine ⟨η, hη, hηδ, fun k ↦ ?_⟩
  have hiter_conv :=
    (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hHn_diff hH_diff hH_conv k).2
  let K : Set ℂ := Complex.ofReal '' Set.Icc (α₀ - η) (α₀ + η)
  have hK_unif : TendstoUniformlyOn (fun n ↦ iteratedDeriv k (Hn n)) (iteratedDeriv k H)
      atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.image Complex.continuous_ofReal)).mp
      (hiter_conv.mono fun _ ⟨u, hu, hzu⟩ ↦ hzu ▸ hI2_Uw u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hH_k := (iteratedDeriv_ofReal_eq Metric.isOpen_ball isOpen_Ioo hI2_Uw hH_diff hH_eq k).2
  rw [Metric.tendstoUniformlyOn_iff] at hK_unif ⊢
  intro ε hε
  filter_upwards [hK_unif ε hε, eventually_ge_atTop N₀] with n hn_eps hn_ge a ha
  have ha_I2 : a ∈ I2 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hHn_k :=
    (iteratedDeriv_ofReal_eq Metric.isOpen_ball isOpen_Ioo hI2_Uw (hHn_diff n) (hHn_eq n) k).2
      a ha_I2
  have hfn_eq : fn' n = fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re := by
    ext u; simp [fn', P', V', hn_ge]
  have hdist := hn_eps (a : ℂ) ⟨a, ha, rfl⟩
  rw [hH_k a ha_I2, hHn_k, hfn_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    ← dist_eq_norm] at hdist
  exact hdist

/-- Moving-point second-derivative convergence under one-sided pointwise free-energy convergence on
`(α₀, α₀ + δ)` and real-analyticity of `f` on `(α₀ - δ, α₀ + δ)`. -/
theorem yangLee_real_exp_secondDeriv_tendsto_of_right_nhd {P : ℕ → Polynomial ℂ} {V : ℕ → ℝ}
    {C : ℝ} {f : ℝ → ℝ} {α₀ δ ρ : ℝ} {t : ℕ → ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hV : ∀ᶠ n in atTop, 0 < V n)
    (hdeg : ∀ᶠ n in atTop, ((P n).natDegree : ℝ) ≤ C * V n)
    (hpos : ∀ᶠ n in atTop, ∀ a ∈ Set.Ioo (α₀ - δ) (α₀ + δ),
      0 < ((P n).eval (Real.exp a : ℂ)).re ∧ ((P n).eval (Real.exp a : ℂ)).im = 0)
    (hf_ana : AnalyticOnNhd ℝ f (Set.Ioo (α₀ - δ) (α₀ + δ)))
    (hlim : ∀ a ∈ Set.Ioo α₀ (α₀ + δ),
      Tendsto (fun n ↦ (1 / V n) * Real.log ((P n).eval (Real.exp a : ℂ)).re) atTop (𝓝 (f a)))
    (hroot : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (Real.exp α₀ : ℂ) ρ, (P n).eval z ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ deriv (deriv
        (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re)) (α₀ + t n))
      atTop (𝓝 (deriv (deriv f) α₀)) := by
  obtain ⟨η, hη, _, hunif⟩ :=
    yangLee_real_exp_of_right_nhd hδ hρ hV hdeg hpos hf_ana hlim hroot
  have hunif2 := hunif 2
  have h2_eq : ∀ g : ℝ → ℝ, iteratedDeriv 2 g = deriv (deriv g) := fun g ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [h2_eq] at hunif2
  have hf''_cont : ContinuousAt (deriv (deriv f)) α₀ :=
    ((hf_ana.deriv.deriv) α₀ ⟨by linarith, by linarith⟩).continuousAt
  have hshift : Tendsto (fun n ↦ α₀ + t n) atTop (𝓝 α₀) := by
    simpa using tendsto_const_nhds.add ht
  have hf''_tendsto : Tendsto (fun n ↦ deriv (deriv f) (α₀ + t n)) atTop
      (𝓝 (deriv (deriv f) α₀)) := hf''_cont.tendsto.comp hshift
  rw [Metric.tendsto_nhds] at hf''_tendsto ht ⊢
  rw [Metric.tendstoUniformlyOn_iff] at hunif2
  intro ε hε
  filter_upwards [hunif2 (ε / 2) (half_pos hε), hf''_tendsto (ε / 2) (half_pos hε),
    ht η hη] with n hn_u hn_f hn_t
  have hmem : α₀ + t n ∈ Set.Icc (α₀ - η) (α₀ + η) := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hn_t
    exact ⟨by linarith [hn_t.1], by linarith [hn_t.2]⟩
  calc dist (deriv (deriv (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re))
          (α₀ + t n)) (deriv (deriv f) α₀)
    _ ≤ dist (deriv (deriv (fun u : ℝ ↦ (1 / V n) * Real.log ((P n).eval (Real.exp u : ℂ)).re))
          (α₀ + t n)) (deriv (deriv f) (α₀ + t n)) +
        dist (deriv (deriv f) (α₀ + t n)) (deriv (deriv f) α₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hn_u (α₀ + t n) hmem) hn_f
    _ = ε := add_halves ε

end Papers.arxiv_2507_17484
