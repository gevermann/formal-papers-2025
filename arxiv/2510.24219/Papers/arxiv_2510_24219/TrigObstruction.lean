module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Trigonometric Zero-Free Approximation Obstruction and Multi-Periodic Diagonal Density

Two analytic and Diophantine tools underlying the negative total-variation approximation theorems
for discrete and general rational-infinitely divisible distributions under standard Lean axioms:

1. **Kutlu's two-variable trigonometric obstruction**: `kutluPhi`, its sharp quantitative
   `(1/3 : ℝ)` uniform approximation lower bound `exists_mem_Icc_norm_sub_kutluPhi_ge` and
   `not_exists_zeroFree_approx_kutluPhi_one_third` on `[-π, π]²`, the qualitative
   non-approximation statement `lm_Kutlu`, and sequential zero-existence corollaries
   `eventually_exists_eq_zero_of_tendstoUniformlyOn_kutluPhi` and
   `eventually_exists_eq_zero_of_norm_sub_kutluPhi_le`.
2. **Kronecker multi-periodic diagonal value-density**:
   `exists_diag_approx_of_periodic_linearIndependent` and
   `le_norm_of_periodic_linearIndependent_diag`, showing that for `ℚ`-linearly independent
   frequencies `β : Fin M → ℝ`, the diagonal values `s ↦ Φ (fun _ ↦ s)` of a continuous
   coordinatewise `(2π / β j)`-periodic map `Φ : (Fin M → ℝ) → ℂ` are dense in the image of `Φ`.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{lm_Kutlu}` (`DensenessQ_Arxiv_v2.tex`): `kutluPhi`, `lm_Kutlu`,
  `exists_mem_Icc_norm_sub_kutluPhi_ge`, `not_exists_zeroFree_approx_kutluPhi_one_third`.
- `arXiv:2510.24219v2`, Section 4 Kronecker diagonal step (`DensenessQ_Arxiv_v2.tex`):
  `exists_diag_approx_of_periodic_linearIndependent`,
  `le_norm_of_periodic_linearIndependent_diag`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter Set
open scoped Topology

/-! ### Part 1: Kutlu's trigonometric polynomial and zero-free uniform obstruction -/

/-- Kutlu's two-variable trigonometric polynomial
`φ(t₁, t₂) = (1/3) e^{i t₁} + (1/3) e^{i t₂} + (1/3) e^{i (t₁ + t₂)}`. -/
noncomputable def kutluPhi (t₁ t₂ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
    (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)) +
    (1 / 3 : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ))

/-- Unapplied equation for `kutluPhi`. -/
theorem kutluPhi_def :
    kutluPhi = fun t₁ t₂ : ℝ ↦
      (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
        (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)) +
        (1 / 3 : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `kutluPhi`. -/
@[simp, grind =]
theorem kutluPhi_apply (t₁ t₂ : ℝ) :
    kutluPhi t₁ t₂ =
      (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
        (1 / 3 : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)) +
        (1 / 3 : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) := by
  rfl

/-- Uncurried `kutluPhi` is continuous on `ℝ × ℝ`. -/
theorem continuous_kutluPhi : Continuous fun p : ℝ × ℝ ↦ kutluPhi p.1 p.2 := by
  simp only [kutluPhi_apply]
  fun_prop

private noncomputable def kutluSubsquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) Real.pi ×ˢ Icc (-Real.pi) 0

private lemma kutluSubsquare_subset :
    kutluSubsquare ⊆ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hxpi⟩, ⟨hynpi, hy0⟩⟩
  exact ⟨⟨by linarith [Real.pi_pos], hxpi⟩, ⟨hynpi, by linarith [Real.pi_pos]⟩⟩

private noncomputable def clampKutluSubsquare (p : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min Real.pi p.1), max (-Real.pi) (min 0 p.2))

private lemma continuous_clampKutluSubsquare : Continuous clampKutluSubsquare := by
  unfold clampKutluSubsquare
  fun_prop

private lemma clampKutluSubsquare_mem (p : ℝ × ℝ) :
    clampKutluSubsquare p ∈ kutluSubsquare := by
  refine ⟨⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩⟩

private lemma clampKutluSubsquare_eq_self {p : ℝ × ℝ} (hp : p ∈ kutluSubsquare) :
    clampKutluSubsquare p = p := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨hx0, hxpi⟩, ⟨hynpi, hy0⟩⟩
  simp [clampKutluSubsquare, min_eq_right hxpi, max_eq_right hx0,
    min_eq_right hy0, max_eq_right hynpi]

/-- Any continuous nonvanishing function on `kutluSubsquare = [0, π] × [-π, 0]` admits a global
continuous logarithm on `ℝ × ℝ` agreeing with `g` on `kutluSubsquare`. -/
private lemma exists_continuous_exp_eq_on_kutluSubsquare {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g kutluSubsquare) (h0 : ∀ p ∈ kutluSubsquare, g p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p ∈ kutluSubsquare, Complex.exp (L p) = g p := by
  have hgc : Continuous (fun p : ℝ × ℝ ↦ g (clampKutluSubsquare p)) :=
    hg.comp_continuous continuous_clampKutluSubsquare clampKutluSubsquare_mem
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨g (clampKutluSubsquare p), h0 _ (clampKutluSubsquare_mem p)⟩,
      hgc.subtype_mk _⟩
  let a₀ : ℝ × ℝ := (0, 0)
  let e₀ : ℂ := Complex.log (g (clampKutluSubsquare a₀))
  have he₀ : (⟨Complex.exp e₀, Complex.exp_ne_zero e₀⟩ : {z : ℂ // z ≠ 0}) = f a₀ := by
    ext
    exact Complex.exp_log (h0 _ (clampKutluSubsquare_mem a₀))
  have hcontr : ContractibleSpace (ℝ × ℝ) := by infer_instance
  obtain ⟨L, ⟨_, hL_lifts⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀ e₀ he₀
  refine ⟨L, L.continuous, fun p hp ↦ ?_⟩
  have hp' := congr_fun hL_lifts p
  have hval : Complex.exp (L p) = g (clampKutluSubsquare p) := congr_arg Subtype.val hp'
  rwa [clampKutluSubsquare_eq_self hp] at hval

private lemma kutluPhi_neg_pi_right (t : ℝ) :
    kutluPhi t (-Real.pi) = (-1 / 3 : ℂ) := by
  have hexp_neg_pi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have h1 : Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_sum :
      Complex.exp (Complex.I * ((t + -Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (t : ℂ)) := by
    have h2 :
        Complex.I * ((t + -Real.pi : ℝ) : ℂ) =
          Complex.I * (t : ℂ) + Complex.I * ((-Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, hexp_neg_pi]
    ring
  rw [kutluPhi_apply, hexp_neg_pi, hexp_sum]
  ring

private lemma kutluPhi_pi_left (t : ℝ) :
    kutluPhi Real.pi t = (-1 / 3 : ℂ) := by
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hexp_sum :
      Complex.exp (Complex.I * ((Real.pi + t : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (t : ℂ)) := by
    have h2 :
        Complex.I * ((Real.pi + t : ℝ) : ℂ) =
          Complex.I * (Real.pi : ℂ) + Complex.I * (t : ℂ) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, hexp_pi]
    ring
  rw [kutluPhi_apply, hexp_pi, hexp_sum]
  ring

private noncomputable def kutluAuxFactor (t : ℝ) : ℂ :=
  (2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp (-Complex.I * (t : ℂ))

private lemma kutluAuxFactor_mem_slitPlane (t : ℝ) :
    kutluAuxFactor t ∈ Complex.slitPlane := by
  have hnorm : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
    have h1 : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  have hdiff : ‖kutluAuxFactor t - (2 / 3 : ℂ)‖ = 1 / 3 := by
    have hsub :
        kutluAuxFactor t - (2 / 3 : ℂ) =
          (1 / 3 : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) := by
      unfold kutluAuxFactor
      ring
    rw [hsub, norm_mul, hnorm]
    norm_num
  have hre : |(kutluAuxFactor t - (2 / 3 : ℂ)).re| ≤ 1 / 3 :=
    (Complex.abs_re_le_norm _).trans_eq hdiff
  have hre_pos : 0 < (kutluAuxFactor t).re := by
    have hre' := abs_le.mp hre
    have h23 : ((2 / 3 : ℂ)).re = 2 / 3 := by norm_num
    rw [Complex.sub_re, h23] at hre'
    linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)

private lemma kutluAuxFactor_ne_zero (t : ℝ) : kutluAuxFactor t ≠ 0 :=
  Complex.slitPlane_ne_zero (kutluAuxFactor_mem_slitPlane t)

private noncomputable def kutluEdgeLog (t : ℝ) : ℂ :=
  Complex.I * (t : ℂ) + Complex.log (kutluAuxFactor t)

private lemma continuous_kutluEdgeLog : Continuous kutluEdgeLog := by
  unfold kutluEdgeLog
  refine Continuous.add (by fun_prop) ?_
  refine Continuous.clog ?_ kutluAuxFactor_mem_slitPlane
  unfold kutluAuxFactor
  fun_prop

private lemma exp_kutluEdgeLog (t : ℝ) :
    Complex.exp (kutluEdgeLog t) =
      (2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + (1 / 3 : ℂ) := by
  unfold kutluEdgeLog
  rw [Complex.exp_add, Complex.exp_log (kutluAuxFactor_ne_zero t)]
  unfold kutluAuxFactor
  have hmul :
      Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * (t : ℂ)) *
        ((2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) =
        (2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
          (1 / 3 : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ))) := by
      ring
    _ = (2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + (1 / 3 : ℂ) := by
      rw [hmul, mul_one]

private lemma kutluPhi_zero_right (t : ℝ) :
    kutluPhi t 0 = Complex.exp (kutluEdgeLog t) := by
  rw [kutluPhi_apply, exp_kutluEdgeLog]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_zero]
  ring

private lemma kutluPhi_zero_left (t : ℝ) :
    kutluPhi 0 t = Complex.exp (kutluEdgeLog t) := by
  rw [kutluPhi_apply, exp_kutluEdgeLog]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_add]
  ring

private lemma one_third_le_norm_exp_kutluEdgeLog (t : ℝ) :
    (1 / 3 : ℝ) ≤ ‖Complex.exp (kutluEdgeLog t)‖ := by
  rw [exp_kutluEdgeLog]
  have hnorm1 : ‖(2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = 2 / 3 := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hnorm2 : ‖(-1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have htri :=
    norm_sub_norm_le ((2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) (-1 / 3 : ℂ)
  have hsub :
      (2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - (-1 / 3 : ℂ) =
        (2 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) + (1 / 3 : ℂ) := by
    ring
  rw [hsub, hnorm1, hnorm2] at htri
  linarith

private lemma kutluEdgeLog_zero : kutluEdgeLog 0 = 0 := by
  unfold kutluEdgeLog kutluAuxFactor
  have h1 : (2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 1 := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    norm_num
  rw [h1]
  simp

private lemma kutluEdgeLog_pi :
    kutluEdgeLog Real.pi = (Real.log (1 / 3) : ℂ) + Complex.I * (Real.pi : ℂ) := by
  unfold kutluEdgeLog kutluAuxFactor
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have h1 : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hval : (2 / 3 : ℂ) + (1 / 3 : ℂ) * (-1) = ((1 / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, hval, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1 / 3)]
  ring

private lemma kutluEdgeLog_neg_pi :
    kutluEdgeLog (-Real.pi) = (Real.log (1 / 3) : ℂ) - Complex.I * (Real.pi : ℂ) := by
  unfold kutluEdgeLog kutluAuxFactor
  have hexp : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have h1 : -Complex.I * ((-Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_pi_mul_I]
  have hval : (2 / 3 : ℂ) + (1 / 3 : ℂ) * (-1) = ((1 / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, hval, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1 / 3)]
  push_cast
  ring

private lemma exp_const_edgeLog :
    Complex.exp ((Real.log (1 / 3) : ℂ) + Complex.I * (Real.pi : ℂ)) = (-1 / 3 : ℂ) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity : (0 : ℝ) < 1 / 3),
    mul_comm Complex.I, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- Along any continuous path `γ : [a, b] → kutluSubsquare` on which `kutluPhi` has norm at least
`1 / 3` and admits a continuous logarithm `m`, if `‖g - kutluPhi‖ < 1 / 3` along `γ` then
`L (γ t) - m t - Complex.log (g (γ t) / kutluPhi (γ t).1 (γ t).2)` is constant on `[a, b]`. -/
private lemma sub_log_div_eq_on_Icc {a b : ℝ} (hab : a ≤ b) {g L : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g kutluSubsquare) (hL_cont : Continuous L)
    (hL_exp : ∀ p ∈ kutluSubsquare, Complex.exp (L p) = g p)
    (happrox : ∀ p ∈ kutluSubsquare, ‖g p - kutluPhi p.1 p.2‖ < 1 / 3)
    (γ : ℝ → ℝ × ℝ) (hγ_cont : Continuous γ) (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ kutluSubsquare)
    (m : ℝ → ℂ) (hm_cont : Continuous m)
    (hm_exp : ∀ t ∈ Icc a b, Complex.exp (m t) = kutluPhi (γ t).1 (γ t).2)
    (hφ_ge : ∀ t ∈ Icc a b, (1 / 3 : ℝ) ≤ ‖kutluPhi (γ t).1 (γ t).2‖) :
    L (γ a) - m a - Complex.log (g (γ a) / kutluPhi (γ a).1 (γ a).2) =
      L (γ b) - m b - Complex.log (g (γ b) / kutluPhi (γ b).1 (γ b).2) := by
  let q : ℝ → ℂ := fun t ↦ g (γ t) / kutluPhi (γ t).1 (γ t).2
  have hφ_pos : ∀ t ∈ Icc a b, 0 < ‖kutluPhi (γ t).1 (γ t).2‖ := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hφ_ge t ht)
  have hφ_ne : ∀ t ∈ Icc a b, kutluPhi (γ t).1 (γ t).2 ≠ 0 := fun t ht ↦
    norm_pos_iff.mp (hφ_pos t ht)
  have hq_slit : ∀ t ∈ Icc a b, q t ∈ Complex.slitPlane := by
    intro t ht
    have hlt : ‖g (γ t) - kutluPhi (γ t).1 (γ t).2‖ < ‖kutluPhi (γ t).1 (γ t).2‖ :=
      (happrox (γ t) (hγ_mem t ht)).trans_le (hφ_ge t ht)
    have hnorm_lt : ‖q t - 1‖ < 1 := by
      have hsub :
          q t - 1 = (g (γ t) - kutluPhi (γ t).1 (γ t).2) / kutluPhi (γ t).1 (γ t).2 :=
        div_sub_one (hφ_ne t ht)
      rw [hsub, norm_div, div_lt_one (hφ_pos t ht)]
      exact hlt
    have hre : |(q t - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hnorm_lt
    have hre_pos : 0 < (q t).re := by
      have hre' := abs_lt.mp hre
      simp only [Complex.sub_re, Complex.one_re] at hre'
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hq_cont : ContinuousOn q (Icc a b) := by
    refine ContinuousOn.div ?_ ?_ hφ_ne
    · exact hg.comp hγ_cont.continuousOn hγ_mem
    · exact (continuous_kutluPhi.comp hγ_cont).continuousOn
  let δ : ℝ → ℂ := fun t ↦ L (γ t) - m t - Complex.log (q t)
  have hδ_cont : ContinuousOn δ (Icc a b) :=
    ((hL_cont.comp hγ_cont).continuousOn.sub hm_cont.continuousOn).sub (hq_cont.clog hq_slit)
  have hδ_exp : ∀ t ∈ Icc a b, Complex.exp (δ t) = 1 := by
    intro t ht
    have hq_ne : q t ≠ 0 := Complex.slitPlane_ne_zero (hq_slit t ht)
    simp only [δ, Complex.exp_sub, hL_exp (γ t) (hγ_mem t ht), hm_exp t ht,
      Complex.exp_log hq_ne]
    exact div_self hq_ne
  exact Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc hδ_cont
    (fun t ht t' ht' ↦ Subtype.ext (show Complex.exp (δ t) = Complex.exp (δ t') by
      rw [hδ_exp t ht, hδ_exp t' ht']))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- Sharp quantitative zero-free uniform approximation lower bound for `kutluPhi`: every function
`g : ℝ × ℝ → ℂ` that is continuous and nonvanishing on `[-π, π]²` satisfies
`1 / 3 ≤ ‖g p - kutluPhi p.1 p.2‖` at some point `p ∈ [-π, π]²`. -/
theorem exists_mem_Icc_norm_sub_kutluPhi_ge {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi))
    (h0 : ∀ p ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi, g p ≠ 0) :
    ∃ p ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi,
      (1 / 3 : ℝ) ≤ ‖g p - kutluPhi p.1 p.2‖ := by
  by_contra! hlt
  have hgQ : ContinuousOn g kutluSubsquare := hg.mono kutluSubsquare_subset
  have h0Q : ∀ p ∈ kutluSubsquare, g p ≠ 0 := fun p hp ↦ h0 p (kutluSubsquare_subset hp)
  have hltQ : ∀ p ∈ kutluSubsquare, ‖g p - kutluPhi p.1 p.2‖ < 1 / 3 := fun p hp ↦
    hlt p (kutluSubsquare_subset hp)
  obtain ⟨L, hL_cont, hL_exp⟩ := exists_continuous_exp_eq_on_kutluSubsquare hgQ h0Q
  let cLog : ℂ := (Real.log (1 / 3) : ℂ) + Complex.I * (Real.pi : ℂ)
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.log (g p / kutluPhi p.1 p.2)
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hnpi0 : -Real.pi ≤ (0 : ℝ) := by linarith [Real.pi_pos]
  -- Bottom edge: `(t, -π)` for `t ∈ [0, π]`
  have hE1 : L (0, -Real.pi) - cLog - Ψ (0, -Real.pi) =
      L (Real.pi, -Real.pi) - cLog - Ψ (Real.pi, -Real.pi) :=
    sub_log_div_eq_on_Icc hpi0 hgQ hL_cont hL_exp hltQ
      (fun t ↦ (t, -Real.pi)) (by fun_prop)
      (fun t ht ↦ ⟨ht, ⟨le_rfl, hnpi0⟩⟩)
      (fun _ ↦ cLog) continuous_const
      (fun t _ ↦ by dsimp; rw [kutluPhi_neg_pi_right, exp_const_edgeLog])
      (fun t _ ↦ by dsimp; rw [kutluPhi_neg_pi_right]; norm_num)
  -- Right edge: `(π, t)` for `t ∈ [-π, 0]`
  have hE2 : L (Real.pi, -Real.pi) - cLog - Ψ (Real.pi, -Real.pi) =
      L (Real.pi, 0) - cLog - Ψ (Real.pi, 0) :=
    sub_log_div_eq_on_Icc hnpi0 hgQ hL_cont hL_exp hltQ
      (fun t ↦ (Real.pi, t)) (by fun_prop)
      (fun t ht ↦ ⟨⟨hpi0, le_rfl⟩, ht⟩)
      (fun _ ↦ cLog) continuous_const
      (fun t _ ↦ by dsimp; rw [kutluPhi_pi_left, exp_const_edgeLog])
      (fun t _ ↦ by dsimp; rw [kutluPhi_pi_left]; norm_num)
  -- Top edge: `(t, 0)` for `t ∈ [0, π]`
  have hE3 : L (0, 0) - kutluEdgeLog 0 - Ψ (0, 0) =
      L (Real.pi, 0) - kutluEdgeLog Real.pi - Ψ (Real.pi, 0) :=
    sub_log_div_eq_on_Icc hpi0 hgQ hL_cont hL_exp hltQ
      (fun t ↦ (t, 0)) (by fun_prop)
      (fun t ht ↦ ⟨ht, ⟨hnpi0, le_rfl⟩⟩)
      kutluEdgeLog continuous_kutluEdgeLog
      (fun t _ ↦ (kutluPhi_zero_right t).symm)
      (fun t _ ↦ by dsimp; rw [kutluPhi_zero_right]; exact one_third_le_norm_exp_kutluEdgeLog t)
  -- Left edge: `(0, t)` for `t ∈ [-π, 0]`
  have hE4 : L (0, -Real.pi) - kutluEdgeLog (-Real.pi) - Ψ (0, -Real.pi) =
      L (0, 0) - kutluEdgeLog 0 - Ψ (0, 0) :=
    sub_log_div_eq_on_Icc hnpi0 hgQ hL_cont hL_exp hltQ
      (fun t ↦ (0, t)) (by fun_prop)
      (fun t ht ↦ ⟨⟨le_rfl, hpi0⟩, ht⟩)
      kutluEdgeLog continuous_kutluEdgeLog
      (fun t _ ↦ (kutluPhi_zero_left t).symm)
      (fun t _ ↦ by dsimp; rw [kutluPhi_zero_left]; exact one_third_le_norm_exp_kutluEdgeLog t)
  rw [kutluEdgeLog_zero, kutluEdgeLog_pi] at hE3
  rw [kutluEdgeLog_neg_pi, kutluEdgeLog_zero] at hE4
  have hloop :
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 0 := by
    have hcomb :
        (L (0, -Real.pi) - ((Real.log (1 / 3) : ℂ) - Complex.I * (Real.pi : ℂ)) -
            Ψ (0, -Real.pi)) -
          (L (0, -Real.pi) - cLog - Ψ (0, -Real.pi)) = 0 := by
      rw [hE4, hE3, ← hE2, ← hE1]
      dsimp [cLog]
      ring
    dsimp [cLog] at hcomb
    linear_combination hcomb
  exact Complex.two_pi_I_ne_zero hloop

/-- No continuous zero-free function `g : ℝ × ℝ → ℂ` approximates `kutluPhi` within `< 1 / 3`
uniformly on `[-π, π]²`. -/
theorem not_exists_zeroFree_approx_kutluPhi_one_third :
    ¬ ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ (∀ p : ℝ × ℝ, g p ≠ 0) ∧
      ∀ t₁ ∈ Icc (-Real.pi) Real.pi, ∀ t₂ ∈ Icc (-Real.pi) Real.pi,
        ‖g (t₁, t₂) - kutluPhi t₁ t₂‖ < 1 / 3 := by
  rintro ⟨g, hg, h0, hlt⟩
  obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hge⟩ :=
    exists_mem_Icc_norm_sub_kutluPhi_ge hg.continuousOn (fun p _ ↦ h0 p)
  exact (not_lt_of_ge hge) (hlt t₁ ht₁ t₂ ht₂)

/-- `kutluPhi` cannot be approximated arbitrarily well by zero-free continuous functions
`ℝ × ℝ → ℂ` with respect to uniform convergence on `[-π, π]²`. -/
theorem lm_Kutlu :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ (∀ p : ℝ × ℝ, g p ≠ 0) ∧
      ∀ t₁ ∈ Icc (-Real.pi) Real.pi, ∀ t₂ ∈ Icc (-Real.pi) Real.pi,
        ‖g (t₁, t₂) - kutluPhi t₁ t₂‖ < ε := by
  intro hall
  exact not_exists_zeroFree_approx_kutluPhi_one_third (hall (1 / 3) (by positivity))

/-- Any continuous function `g : ℝ → ℝ → ℂ` within `< 1 / 3` of `kutluPhi` on `[-π, π]²` has a
zero in `[-π, π]²` (and in particular in `ℝ²`). -/
theorem exists_eq_zero_of_norm_sub_kutluPhi_lt {g : ℝ → ℝ → ℂ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (happrox : ∀ t₁ ∈ Icc (-Real.pi) Real.pi, ∀ t₂ ∈ Icc (-Real.pi) Real.pi,
      ‖g t₁ t₂ - kutluPhi t₁ t₂‖ < 1 / 3) :
    ∃ t₁ t₂ : ℝ, g t₁ t₂ = 0 := by
  by_contra! hne
  obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hge⟩ :=
    exists_mem_Icc_norm_sub_kutluPhi_ge hg.continuousOn (fun p _ ↦ hne p.1 p.2)
  exact (not_lt_of_ge hge) (happrox t₁ ht₁ t₂ ht₂)

/-- If a sequence of continuous functions `g n : ℝ → ℝ → ℂ` converges uniformly on `[-π, π]²`
to `kutluPhi`, then for all sufficiently large `n`, `g n` has a zero in `ℝ²`. -/
theorem eventually_exists_eq_zero_of_tendstoUniformlyOn_kutluPhi {g : ℕ → ℝ → ℝ → ℂ}
    (hg : ∀ n : ℕ, Continuous fun p : ℝ × ℝ ↦ g n p.1 p.2)
    (hunif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ g n p.1 p.2)
      (fun p : ℝ × ℝ ↦ kutluPhi p.1 p.2) atTop
      (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)) :
    ∀ᶠ n in atTop, ∃ t₁ t₂ : ℝ, g n t₁ t₂ = 0 := by
  have hev :=
    (Metric.tendstoUniformlyOn_iff.mp hunif) (1 / 3) (by positivity)
  filter_upwards [hev] with n hn
  refine exists_eq_zero_of_norm_sub_kutluPhi_lt (hg n) (fun t₁ ht₁ t₂ ht₂ ↦ ?_)
  have hd := hn (t₁, t₂) ⟨ht₁, ht₂⟩
  rwa [dist_comm, dist_eq_norm] at hd

/-- If a sequence of continuous functions `g n : ℝ → ℝ → ℂ` satisfies
`‖g n t₁ t₂ - kutluPhi t₁ t₂‖ ≤ Δ n` on `[-π, π]²` with `Δ n → 0`, then for all sufficiently
large `n`, `g n` has a zero in `ℝ²`. -/
theorem eventually_exists_eq_zero_of_norm_sub_kutluPhi_le {g : ℕ → ℝ → ℝ → ℂ} {Δ : ℕ → ℝ}
    (hg : ∀ n : ℕ, Continuous fun p : ℝ × ℝ ↦ g n p.1 p.2)
    (hbound : ∀ (n : ℕ), ∀ t₁ ∈ Icc (-Real.pi) Real.pi, ∀ t₂ ∈ Icc (-Real.pi) Real.pi,
      ‖g n t₁ t₂ - kutluPhi t₁ t₂‖ ≤ Δ n)
    (hΔ : Tendsto Δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ t₁ t₂ : ℝ, g n t₁ t₂ = 0 := by
  have hev : ∀ᶠ n in atTop, Δ n < 1 / 3 :=
    hΔ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 3))
  filter_upwards [hev] with n hn
  exact exists_eq_zero_of_norm_sub_kutluPhi_lt (hg n)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hbound n t₁ ht₁ t₂ ht₂).trans_lt hn)

/-! ### Part 2: Kronecker multi-periodic diagonal value-density -/

private lemma exists_scale_kronecker_indep {M : ℕ} {β : Fin M → ℝ}
    (hβ : LinearIndependent ℚ β) :
    ∃ γ : ℝ, γ ≠ 0 ∧
      ∀ x : ℤ × (Fin M → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * (γ * β j) = 0 → x = 0 := by
  let bad : ℤ × (Fin M → ℤ) → ℝ := fun x ↦ -(x.1 : ℝ) / ∑ j, (x.2 j : ℝ) * β j
  have hcount : (Set.range bad ∪ {0}).Countable :=
    (Set.countable_range bad).union (Set.countable_singleton 0)
  have hne : ((Set.range bad ∪ {0})ᶜ : Set ℝ).Nonempty := by
    rw [Set.nonempty_compl]
    intro hall
    exact Cardinal.not_countable_real (hall ▸ hcount)
  obtain ⟨γ, hγ⟩ := hne
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hγ
  rcases hγ with ⟨hγ_bad, hγ0⟩
  refine ⟨γ, hγ0, fun x hx ↦ ?_⟩
  have hsum_eq : ∑ j, (x.2 j : ℝ) * (γ * β j) = γ * ∑ j, (x.2 j : ℝ) * β j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq] at hx
  by_cases hS : ∑ j, (x.2 j : ℝ) * β j = 0
  · rw [hS, mul_zero, add_zero, Int.cast_eq_zero] at hx
    have hlin : ∑ j, (x.2 j : ℚ) • β j = 0 := by
      simpa [Rat.smul_def] using hS
    have hx2 : x.2 = 0 := by
      ext j
      have hj : (x.2 j : ℚ) = 0 := Fintype.linearIndependent_iff.mp hβ (fun i ↦ (x.2 i : ℚ)) hlin j
      exact Int.cast_eq_zero.mp hj
    exact Prod.ext hx hx2
  · exfalso
    apply hγ_bad
    refine ⟨x, ?_⟩
    dsimp [bad]
    rw [div_eq_iff hS]
    linarith

private lemma periodic_update_int_mul {M : ℕ} {P : Fin M → ℝ} {Φ : (Fin M → ℝ) → ℂ}
    (hper : ∀ (j : Fin M) (x : Fin M → ℝ), Φ (Function.update x j (x j + P j)) = Φ x)
    (j : Fin M) (k : ℤ) (x : Fin M → ℝ) :
    Φ (Function.update x j (x j + (k : ℝ) * P j)) = Φ x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep :
        Function.update x j (x j + (((n : ℤ) + 1 : ℤ) : ℝ) * P j) =
          Function.update (Function.update x j (x j + ((n : ℤ) : ℝ) * P j)) j
            (Function.update x j (x j + ((n : ℤ) : ℝ) * P j) j + P j) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      · simp [hi]
    rw [hstep, hper, ih]
  | pred n ih =>
    have hstep :
        Function.update (Function.update x j (x j + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P j)) j
            (Function.update x j (x j + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P j) j + P j) =
          Function.update x j (x j + Int.cast (-(n : ℤ)) * P j) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
          Int.cast_one]
        ring
      · simp [hi]
    rw [← ih, ← hstep, hper]

private lemma periodic_shift_finset {M : ℕ} {P : Fin M → ℝ} {Φ : (Fin M → ℝ) → ℂ}
    (hper : ∀ (j : Fin M) (x : Fin M → ℝ), Φ (Function.update x j (x j + P j)) = Φ x)
    (S : Finset (Fin M)) (y : Fin M → ℝ) (m : Fin M → ℤ) :
    Φ (fun j ↦ if j ∈ S then y j + (m j : ℝ) * P j else y j) = Φ y := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons j₀ S hj₀ ih =>
    have hupd :
        (fun j ↦ if j ∈ Finset.cons j₀ S hj₀ then y j + (m j : ℝ) * P j else y j) =
          Function.update (fun j ↦ if j ∈ S then y j + (m j : ℝ) * P j else y j) j₀
            ((if j₀ ∈ S then y j₀ + (m j₀ : ℝ) * P j₀ else y j₀) + (m j₀ : ℝ) * P j₀) := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        simp [hj₀]
      · simp [hj]
    rw [hupd, periodic_update_int_mul hper j₀ (m j₀), ih]

/-- Multi-periodic Kronecker diagonal value-density: if `β : Fin M → ℝ` is `ℚ`-linearly
independent and `Φ : (Fin M → ℝ) → ℂ` is continuous and periodic in each coordinate `j` with
period `2 * Real.pi / β j`, then for every `t : Fin M → ℝ` and every `ε > 0` there exists
`s : ℝ` such that `‖Φ (fun _ ↦ s) - Φ t‖ < ε`. -/
theorem exists_diag_approx_of_periodic_linearIndependent {M : ℕ} {β : Fin M → ℝ}
    (hβ : LinearIndependent ℚ β) {Φ : (Fin M → ℝ) → ℂ} (hΦ : Continuous Φ)
    (hper : ∀ (j : Fin M) (x : Fin M → ℝ),
      Φ (Function.update x j (x j + 2 * Real.pi / β j)) = Φ x)
    (t : Fin M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, ‖Φ (fun _ ↦ s) - Φ t‖ < ε := by
  cases isEmpty_or_nonempty (Fin M)
  · refine ⟨0, ?_⟩
    have hsub : (fun _ : Fin M ↦ (0 : ℝ)) = t := Subsingleton.elim _ _
    simp [hsub, hε]
  obtain ⟨γ, _, hα⟩ := exists_scale_kronecker_indep hβ
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.continuousAt_iff.mp hΦ.continuousAt ε hε
  have hβ_ne : ∀ j : Fin M, β j ≠ 0 := fun j ↦ hβ.ne_zero j
  have hβ_abs_pos : ∀ j : Fin M, 0 < |β j| := fun j ↦ abs_pos.mpr (hβ_ne j)
  let bMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |β j|)
  have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hβ_abs_pos j
  have hbMin_le : ∀ j : Fin M, bMin ≤ |β j| := fun j ↦
    Finset.inf'_le (fun i ↦ |β i|) (Finset.mem_univ j)
  let η : ℝ := (δ / 2) * bMin / (2 * Real.pi)
  have hη : 0 < η := by positivity
  let θ : Fin M → ℝ := fun j ↦ β j * t j / (2 * Real.pi)
  obtain ⟨⟨m, p⟩, hmp⟩ := (TauCeti.kronecker_approximation hα θ hη).nonempty
  let s : ℝ := 2 * Real.pi * γ * (p : ℝ)
  let y : Fin M → ℝ := fun j ↦ s - (m j : ℝ) * (2 * Real.pi / β j)
  have hΦ_eq : Φ (fun _ ↦ s) = Φ y := by
    have hshift := periodic_shift_finset hper Finset.univ y m
    simpa [y] using hshift
  refine ⟨s, ?_⟩
  rw [hΦ_eq, ← dist_eq_norm]
  refine hΦδ ?_
  rw [dist_pi_lt_iff hδ]
  intro j
  rw [Real.dist_eq]
  have htwo_pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hj_ne : β j ≠ 0 := hβ_ne j
  have hdiff :
      y j - t j =
        (2 * Real.pi / β j) * (γ * β j * (p : ℝ) - (m j : ℝ) - θ j) := by
    dsimp [y, s, θ]
    field_simp
  rw [hdiff, abs_mul, abs_div, abs_of_pos Real.two_pi_pos]
  have hj_approx : |γ * β j * (p : ℝ) - (m j : ℝ) - θ j| ≤ η := hmp j
  have hmul_le :
      2 * Real.pi / |β j| * |γ * β j * (p : ℝ) - (m j : ℝ) - θ j| ≤
        2 * Real.pi / |β j| * η :=
    mul_le_mul_of_nonneg_left hj_approx (by positivity)
  have hη_bound : 2 * Real.pi / |β j| * η ≤ δ / 2 := by
    have hratio : bMin / |β j| ≤ 1 := (div_le_one (hβ_abs_pos j)).mpr (hbMin_le j)
    have hrew : 2 * Real.pi / |β j| * η = (δ / 2) * (bMin / |β j|) := by
      dsimp [η]
      field_simp
    rw [hrew]
    nlinarith
  linarith

/-- If `β : Fin M → ℝ` is `ℚ`-linearly independent and `Φ : (Fin M → ℝ) → ℂ` is continuous and
periodic in each coordinate `j` with period `2 * Real.pi / β j`, then any lower bound on the norm
along the diagonal `s ↦ Φ (fun _ ↦ s)` extends to every `t : Fin M → ℝ`. -/
theorem le_norm_of_periodic_linearIndependent_diag {M : ℕ} {β : Fin M → ℝ}
    (hβ : LinearIndependent ℚ β) {Φ : (Fin M → ℝ) → ℂ} (hΦ : Continuous Φ)
    (hper : ∀ (j : Fin M) (x : Fin M → ℝ),
      Φ (Function.update x j (x j + 2 * Real.pi / β j)) = Φ x)
    {c : ℝ} (hdiag : ∀ s : ℝ, c ≤ ‖Φ (fun _ ↦ s)‖) (t : Fin M → ℝ) :
    c ≤ ‖Φ t‖ := by
  by_contra! hlt
  obtain ⟨s, hs⟩ :=
    exists_diag_approx_of_periodic_linearIndependent hβ hΦ hper t (sub_pos.mpr hlt)
  have htri : ‖Φ (fun _ ↦ s)‖ ≤ ‖Φ t‖ + ‖Φ (fun _ ↦ s) - Φ t‖ := norm_le_insert' _ _
  linarith [hdiag s]

end Papers.arxiv_2510_24219
