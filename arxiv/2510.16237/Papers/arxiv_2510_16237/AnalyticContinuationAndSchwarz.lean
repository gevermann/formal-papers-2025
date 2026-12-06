/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuji Nakatsukasa and Lloyd N. Trefethen,
   "Applications of AAA rational approximation", arXiv:2510.16237 (v1),
   https://arxiv.org/abs/2510.16237 (DOI: https://doi.org/10.1017/S0962492925100263). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnalyticContinuationStability
public import PaperLib.Analysis.Complex.SchwarzFunction
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Convex

/-!
# Analytic Continuation and the Schwarz Function

Formalization of Sections 10–11 (Analytic Continuation and the Schwarz Function, `p.tex:2128–2480`):

1. **Ill-posedness of unbounded analytic continuation (Theorem 10.1)** (`theorem_9_1_value`,
   `theorem_9_1_bound`, `analcont_thm1_witness`): without a global bound on `Ω`, a function
   analytic on `Ω ∪ E` with `‖f‖_E ≤ ε` can attain any target value or arbitrarily large modulus at
   any point `z ∈ Ω \ closure E` outside `TauCeti.filledHull (closure E)`.
2. **Conditional Hölder stability of analytic continuation (Theorem 10.2)**
   (`IsPiecewiseSmoothContinuum`, `theorem_9_2`, `theorem_9_2_of_subset`,
   `analcont_thm2_witness`, `theorem_9_2_nonemptyInterior`, `theorem_9_2_interiorC1Arc`,
   `theorem_9_2_boundaryC1Arc`, `annulus_falloff_exponent`, `annulus_falloff_sharp_witness`): under
   `‖f‖_Ω ≤ 1`, continuation from a piecewise-smooth continuum `E ⊆ closure Ω` (meeting `Ω` or
   admitting a one-sided collar, or unconditionally when `E ⊆ Ω`) to `z ∈ Ω \ closure E` satisfies
   `‖f z‖ ≤ ε ^ α` for an `f`-independent exponent `α ∈ (0, 1)`, with explicit Hadamard
   three-circles annulus falloff `1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)`.
3. **Schwarz reflection principle across the real axis (Theorem 11.1)** (`theorem_10_1`,
   `theorem_10_1_witness`): unique analytic continuation across `Ω ∩ ℝ` via
   `TauCeti.schwarzReflection f`.
4. **Schwarz function and reflection across an analytic curve (Theorem 11.2)** (`theorem_10_2`,
   `theorem_10_2_unique`, `unit_circle_schwarz_function`): unique analytic continuation across a
   regular analytic curve `Γ` on a `Complex.IsReflectionDomain` via
   `Complex.schwarzFunctionReflection Ω⁺ Γ S f`, plus the unit-circle benchmark `S(z) = z⁻¹`.

## Main declarations

* `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_1_value`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_1_bound`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.analcont_thm1_witness`: ill-posedness of
  unbounded analytic continuation (Theorem 10.1) and joint non-vacuity witness on `ball 0 2` and
  `[-1, 1]`.
* `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.IsPiecewiseSmoothContinuum`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2_of_subset`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.analcont_thm2_witness`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2_nonemptyInterior`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2_interiorC1Arc`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_9_2_boundaryC1Arc`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.annulus_falloff_exponent`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.annulus_falloff_sharp_witness`:
  conditional Hölder stability (Theorem 10.2) for piecewise-smooth continua and exact Hadamard
  annulus falloff.
* `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_1`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_1_witness`: Schwarz
  reflection principle across the real axis (Theorem 11.1) and disc witness.
* `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_2`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.theorem_10_2_unique`,
  `Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz.unit_circle_schwarz_function`:
  reflection across an analytic curve (Theorem 11.2) and unit-circle Schwarz function benchmark
  `S(z) = z⁻¹`.

## Source correspondence

* Section 10, Theorem 10.1 (`p.tex:2161–2170`): `theorem_9_1_value`, `theorem_9_1_bound`,
  `analcont_thm1_witness`.
* Section 10, Theorem 10.2 (`p.tex:2180–2192`): `IsPiecewiseSmoothContinuum`, `theorem_9_2`,
  `theorem_9_2_of_subset`, `analcont_thm2_witness`, and the underlying regime lemmas
  `theorem_9_2_nonemptyInterior`, `theorem_9_2_interiorC1Arc`, `theorem_9_2_boundaryC1Arc`.
* Section 10, annulus falloff (`p.tex:2198–2205`): `annulus_falloff_exponent`,
  `annulus_falloff_sharp_witness`.
* Section 11, Theorem 11.1 (`p.tex:2365–2382`): `theorem_10_1`, `theorem_10_1_witness`.
* Section 11, Theorem 11.2 (`p.tex:2402–2468`): `theorem_10_2`, `theorem_10_2_unique`,
  `unit_circle_schwarz_function` (building on `Complex.IsReflectionDomain`,
  `Complex.isRegularAnalyticCurve_of_circle_image`, and
  `Complex.isRegularAnalyticCurve_of_circle_arc_image`).
-/

public section

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz

/-! ### Section 10: Ill-Posedness and Conditional Stability of Analytic Continuation -/

/-- **Ill-posedness of unbounded analytic continuation (prescribed value)**: if `E ⊆ ℂ` is bounded
and `closure E` does not enclose any point of `Ω \ closure E`, then for any `z ∈ Ω \ closure E`,
any `ε > 0`, and any target `c : ℂ`, there exists a function `f : ℂ → ℂ` analytic on `Ω ∪ E`
(in fact entire, given by a polynomial) satisfying `‖f w‖ ≤ ε` on `E` and `f z = c`. -/
theorem theorem_9_1_value {Ω E : Set ℂ} (hE : IsBounded E)
    (hHull : ∀ w ∈ Ω \ closure E, w ∉ TauCeti.filledHull (closure E))
    {z : ℂ} (hz : z ∈ Ω \ closure E) {ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Ω ∪ E) ∧ (∀ w ∈ E, ‖f w‖ ≤ ε) ∧ f z = c := by
  obtain ⟨P, hP_le, hP_eq⟩ :=
    Complex.exists_polynomial_norm_le_and_eval_eq hE (hHull z hz) hε c
  exact ⟨fun w ↦ P.eval w, fun w _ ↦ AnalyticOnNhd.eval_polynomial P w trivial, hP_le, hP_eq⟩

/-- **Ill-posedness of unbounded analytic continuation (unbounded modulus)**: if `E ⊆ ℂ` is
bounded and `closure E` does not enclose any point of `Ω \ closure E`, then for any
`z ∈ Ω \ closure E`, any `ε > 0`, and any `M : ℝ`, there exists an entire function `f : ℂ → ℂ`
(hence analytic on `Ω ∪ E`) with `‖f w‖ ≤ ε` on `E` and `M < ‖f z‖`. -/
theorem theorem_9_1_bound {Ω E : Set ℂ} (hE : IsBounded E)
    (hHull : ∀ w ∈ Ω \ closure E, w ∉ TauCeti.filledHull (closure E))
    {z : ℂ} (hz : z ∈ Ω \ closure E) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Set.univ ∧ (∀ w ∈ E, ‖f w‖ ≤ ε) ∧ M < ‖f z‖ :=
  Complex.exists_entire_norm_le_and_gt hE (hHull z hz) hε M

/-- **Joint non-vacuity witness for unbounded analytic continuation**: on `Ω = Metric.ball 0 2`,
`E = Complex.ofReal '' Set.Icc (-1) 1`, and `z = Complex.I`, all domain, continuum, enclosure, and
interior-target hypotheses are jointly satisfied, yielding an analytic function on `Ω ∪ E` bounded
by `1 / 100` on `E` with `f Complex.I = 1000`. -/
theorem analcont_thm1_witness :
    let Ω : Set ℂ := Metric.ball 0 2
    let E : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    let z : ℂ := Complex.I
    IsOpen Ω ∧ IsConnected Ω ∧ IsBounded E ∧ E.Nonempty ∧ IsConnected E ∧ E ⊆ closure Ω ∧
      (∀ w ∈ Ω \ closure E, w ∉ TauCeti.filledHull (closure E)) ∧ z ∈ Ω \ closure E ∧
      ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Ω ∪ E) ∧
        (∀ w ∈ E, ‖f w‖ ≤ (1 / 100 : ℝ)) ∧ f z = 1000 := by
  intro Ω E z
  have hE_compact : IsCompact E := isCompact_Icc.image Complex.continuous_ofReal
  have hE_closed : IsClosed E := hE_compact.isClosed
  have hE_cl : closure E = E := hE_closed.closure_eq
  have hE_bdd : IsBounded E := hE_compact.isBounded
  have hE_conn : IsConnected E :=
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)).image _ Complex.continuous_ofReal.continuousOn
  have hE_sub : E ⊆ closure Ω := by
    rintro _ ⟨t, ht, rfl⟩
    refine subset_closure ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [(abs_le.mpr ht)]
  have hEc_preconn : IsPreconnected Eᶜ := by
    let U₁ : Set ℂ := {w : ℂ | 0 < w.im}
    let U₂ : Set ℂ := {w : ℂ | w.im < 0}
    let U₃ : Set ℂ := {w : ℂ | 1 < w.re}
    let U₄ : Set ℂ := {w : ℂ | w.re < -1}
    have hU₁ : IsPreconnected U₁ := (convex_halfSpace_im_gt 0).isPreconnected
    have hU₂ : IsPreconnected U₂ := (convex_halfSpace_im_lt 0).isPreconnected
    have hU₃ : IsPreconnected U₃ := (convex_halfSpace_re_gt 1).isPreconnected
    have hU₄ : IsPreconnected U₄ := (convex_halfSpace_re_lt (-1)).isPreconnected
    have hU₁₃ : IsPreconnected (U₁ ∪ U₃) :=
      hU₁.union' ⟨2 + Complex.I, by simp [U₁], by simp [U₃]⟩ hU₃
    have hU₁₃₂ : IsPreconnected ((U₁ ∪ U₃) ∪ U₂) :=
      hU₁₃.union' ⟨2 - Complex.I, Or.inr (by simp [U₃]), by simp [U₂]⟩ hU₂
    have hU_all : IsPreconnected (((U₁ ∪ U₃) ∪ U₂) ∪ U₄) :=
      hU₁₃₂.union' ⟨-2 + Complex.I, Or.inl (Or.inl (by simp [U₁])), by simp [U₄]⟩ hU₄
    have hEq : (((U₁ ∪ U₃) ∪ U₂) ∪ U₄) = Eᶜ := by
      ext w
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, U₁, U₂, U₃, U₄]
      constructor
      · rintro (((h | h) | h) | h) ⟨t, ht, rfl⟩ <;> simp at h <;> linarith [ht.1, ht.2]
      · intro hw
        rcases lt_trichotomy 0 w.im with him | him | him
        · exact Or.inl (Or.inl (Or.inl him))
        · have hre : ¬ (-1 ≤ w.re ∧ w.re ≤ 1) := by
            intro ⟨h1, h2⟩
            exact hw ⟨w.re, ⟨h1, h2⟩, Complex.ext rfl him⟩
          rcases not_and_or.mp hre with hlt | hgt
          · exact Or.inr (lt_of_not_ge hlt)
          · exact Or.inl (Or.inl (Or.inr (lt_of_not_ge hgt)))
        · exact Or.inl (Or.inr him)
    rwa [← hEq]
  have hEc_unbdd : ¬ IsBounded Eᶜ := by
    intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
    have hn_mem : ((n : ℝ) : ℂ) ∈ Eᶜ := by
      rintro ⟨t, ht, heq⟩
      have hnt : (t : ℝ) = n := Complex.ofReal_injective heq
      linarith [ht.2, le_max_right R 1, hn]
    have hle := hR ((n : ℝ) : ℂ) hn_mem
    rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    linarith [le_max_left R 1, hn]
  have hHull : ∀ w ∈ Ω \ closure E, w ∉ TauCeti.filledHull (closure E) := by
    intro w hw
    rw [hE_cl, TauCeti.filledHull_eq_self hEc_preconn hEc_unbdd]
    exact hE_cl ▸ hw.2
  have hz : z ∈ Ω \ closure E := by
    refine ⟨?_, ?_⟩
    · simp [Ω, z]
    · rw [hE_cl]
      rintro ⟨t, _, heq⟩
      have := congrArg Complex.im heq
      simp [z] at this
  exact ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) 2).isConnected (Metric.nonempty_ball.mpr
    (by norm_num)), hE_bdd, hE_conn.nonempty, hE_conn, hE_sub, hHull, hz,
    theorem_9_1_value hE_bdd hHull hz (by norm_num) 1000⟩

/-- **Conditional Hölder stability (nonempty interior)**: if `Ω ⊆ ℂ` is open and connected,
`E ⊆ closure Ω` has nonempty interior, and `z ∈ Ω \ closure E`, then there exists `α ∈ (0, 1)`
such that every `f : ℂ → ℂ` differentiable on `Ω` with `‖f‖_Ω ≤ 1` and `‖f‖_E ≤ ε` (`ε > 0`)
satisfies `‖f z‖ ≤ ε ^ α`. -/
theorem theorem_9_2_nonemptyInterior {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hE : E ⊆ closure Ω) (hE_int : (interior E).Nonempty) {z : ℂ} (hz : z ∈ Ω \ closure E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α :=
  Complex.exists_exponent_of_nonempty_interior hΩ hΩ_conn hE hE_int hz.1

/-- **Conditional Hölder stability (regular $C^1$ arc meeting `Ω`)**: if `Ω ⊆ ℂ` is open and
connected, `E` contains a regular $C^1$ arc `γ : (a, b) → ℂ` passing through `γ t₀ ∈ Ω` with
`deriv γ t₀ ≠ 0` at some `t₀ ∈ (a, b)`, and `z ∈ Ω \ closure E`, then there exists `α ∈ (0, 1)`
such that every `f : ℂ → ℂ` differentiable on `Ω` with `‖f‖_Ω ≤ 1` and `‖f‖_E ≤ ε` (`ε > 0`)
satisfies `‖f z‖ ≤ ε ^ α`. -/
theorem theorem_9_2_interiorC1Arc {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ioo a b)) (hderiv : deriv γ t₀ ≠ 0)
    (hγE : γ '' Set.Ioo a b ⊆ E) (hγΩ : γ t₀ ∈ Ω) {z : ℂ} (hz : z ∈ Ω \ closure E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α :=
  Complex.exists_exponent_of_c1_arc_subset_open hΩ hΩ_conn ht₀ hγ hderiv hγE hγΩ hz.1

/-- **Conditional Hölder stability (boundary smooth arc / one-sided collar)**: if `Ω ⊆ ℂ` is open
and connected, `(Ω, E)` satisfies `Complex.HasOneSidedC1Collar Ω E`, and `z ∈ Ω \ closure E`, then
there exists `α ∈ (0, 1)` such that every `f : ℂ → ℂ` differentiable on `Ω` and continuous on
`Ω ∪ E` with `‖f‖_Ω ≤ 1` and `‖f‖_E ≤ ε` (`ε > 0`) satisfies `‖f z‖ ≤ ε ^ α`. -/
theorem theorem_9_2_boundaryC1Arc {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hcollar : Complex.HasOneSidedC1Collar Ω E) {z : ℂ} (hz : z ∈ Ω \ closure E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      ContinuousOn f (Ω ∪ E) → (∀ w ∈ Ω, ‖f w‖ ≤ 1) →
      ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α :=
  Complex.exists_exponent_of_hasOneSidedC1Collar hΩ hΩ_conn hcollar hz.1

/-- A bounded nonempty nondegenerate continuum `E ⊆ ℂ` whose boundary `frontier E` is a finite
union of regular $C^1$ arcs (`a i < b i`, continuous on `[a i, b i]`, `C¹` on `(a i, b i)` with
nonvanishing derivative). -/
@[nolint defsWithUnderscore]
def IsPiecewiseSmoothContinuum (E : Set ℂ) : Prop :=
  IsCompact E ∧ E.Nonempty ∧ E.Nontrivial ∧ IsConnected E ∧
    ∃ (k : ℕ) (a b : Fin k → ℝ) (γ : Fin k → ℝ → ℂ),
      (∀ i, a i < b i ∧ ContinuousOn (γ i) (Icc (a i) (b i)) ∧
        ContDiffOn ℝ 1 (γ i) (Ioo (a i) (b i)) ∧
        ∀ t ∈ Ioo (a i) (b i), deriv (γ i) t ≠ 0) ∧
      frontier E = ⋃ i, γ i '' Icc (a i) (b i)

private lemma exists_c1_arc_in_open_of_frontier_inter {Ω E : Set ℂ} (hΩ : IsOpen Ω)
    (hE_closed : IsClosed E) (hInt_empty : interior E = ∅)
    (hEΩ : (E ∩ Ω).Nonempty)
    {k : ℕ} {a b : Fin k → ℝ} {γ : Fin k → ℝ → ℂ}
    (hγ_spec : ∀ i, a i < b i ∧ ContinuousOn (γ i) (Icc (a i) (b i)) ∧
      ContDiffOn ℝ 1 (γ i) (Ioo (a i) (b i)) ∧
      ∀ t ∈ Ioo (a i) (b i), deriv (γ i) t ≠ 0)
    (hγ_eq : frontier E = ⋃ i, γ i '' Icc (a i) (b i)) :
    ∃ (i : Fin k) (t₀ : ℝ), t₀ ∈ Ioo (a i) (b i) ∧ γ i t₀ ∈ Ω ∧
      γ i '' Ioo (a i) (b i) ⊆ E := by
  have hfrontier : frontier E = E := by
    rw [frontier, hE_closed.closure_eq, hInt_empty, Set.sdiff_empty]
  obtain ⟨w, hwE, hwΩ⟩ := hEΩ
  have hwF : w ∈ ⋃ i, γ i '' Icc (a i) (b i) := by rwa [← hγ_eq, hfrontier]
  obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hwF
  obtain ⟨hab, hγ_cont, _, _⟩ := hγ_spec i
  have hpre : γ i ⁻¹' Ω ∈ 𝓝[Icc (a i) (b i)] t :=
    (hγ_cont t ht).preimage_mem_nhdsWithin (hΩ.mem_nhds hwΩ)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let ε' : ℝ := min (δ / 2) ((b i - a i) / 4)
  have hε'_pos : 0 < ε' := lt_min (half_pos hδ) (by linarith)
  have hε'_lt_δ : ε' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε'_le_quarter : ε' ≤ (b i - a i) / 4 := min_le_right _ _
  have hγ_sub : γ i '' Ioo (a i) (b i) ⊆ E := by
    rw [← hfrontier, hγ_eq]
    exact (Set.image_mono Ioo_subset_Icc_self).trans
      (Set.subset_iUnion (fun j ↦ γ j '' Icc (a j) (b j)) i)
  by_cases hle : t ≤ (a i + b i) / 2
  · refine ⟨i, t + ε', ⟨by linarith [ht.1], by linarith⟩, ?_, hγ_sub⟩
    refine hsub ⟨?_, ⟨by linarith [ht.1], by linarith⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε'_pos]
    exact hε'_lt_δ
  · push Not at hle
    refine ⟨i, t - ε', ⟨by linarith, by linarith [ht.2]⟩, ?_, hγ_sub⟩
    refine hsub ⟨?_, ⟨by linarith, by linarith [ht.2]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε'_pos]
    exact hε'_lt_δ

/-- **Theorem 10.2 (Conditional Hölder stability of analytic continuation, `p.tex:2180–2192`)**:
If `Ω ⊆ ℂ` is open and connected, `E ⊆ closure Ω` is a bounded nonempty piecewise-smooth continuum
(`IsPiecewiseSmoothContinuum E`) meeting `Ω` or admitting a one-sided collar
`(E ∩ Ω).Nonempty ∨ Complex.HasOneSidedC1Collar Ω E`, and `z ∈ Ω \ closure E`, then there exists
`α ∈ (0, 1)`, independent of `f`, such that every `f : ℂ → ℂ` analytic on `Ω ∪ E` with
`‖f‖_Ω ≤ 1` and `‖f‖_E ≤ ε` (`ε > 0`) satisfies `‖f z‖ ≤ ε ^ α`. -/
theorem theorem_9_2 {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hE_sub : E ⊆ closure Ω) (hE : IsPiecewiseSmoothContinuum E)
    (haccess : (E ∩ Ω).Nonempty ∨ Complex.HasOneSidedC1Collar Ω E)
    {z : ℂ} (hz : z ∈ Ω \ closure E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (Ω ∪ E) →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α := by
  by_cases hInt : (interior E).Nonempty
  · obtain ⟨α, hα, hbound⟩ :=
      Complex.exists_exponent_of_nonempty_interior hΩ hΩ_conn hE_sub hInt hz.1
    exact ⟨α, hα, fun f hf ↦ hbound f (hf.differentiableOn.mono Set.subset_union_left)⟩
  · have hInt_empty : interior E = ∅ := Set.not_nonempty_iff_eq_empty.mp hInt
    rcases haccess with hEΩ | hcollar
    · obtain ⟨k, a, b, γ, hγ_spec, hγ_eq⟩ := hE.2.2.2.2
      obtain ⟨i, t₀, ht₀, hγΩ, hγE⟩ := exists_c1_arc_in_open_of_frontier_inter hΩ hE.1.isClosed
        hInt_empty hEΩ hγ_spec hγ_eq
      obtain ⟨_, _, hγ_diff, hγ_deriv⟩ := hγ_spec i
      obtain ⟨α, hα, hbound⟩ := Complex.exists_exponent_of_c1_arc_subset_open hΩ hΩ_conn ht₀
        hγ_diff (hγ_deriv t₀ ht₀) hγE hγΩ hz.1
      exact ⟨α, hα, fun f hf ↦ hbound f (hf.differentiableOn.mono Set.subset_union_left)⟩
    · obtain ⟨α, hα, hbound⟩ :=
        Complex.exists_exponent_of_hasOneSidedC1Collar hΩ hΩ_conn hcollar hz.1
      exact ⟨α, hα, fun f hf ↦
        hbound f (hf.differentiableOn.mono Set.subset_union_left) hf.continuousOn⟩

/-- **Conditional Hölder stability for an interior piecewise-smooth continuum (`E ⊆ Ω`)**:
when `E ⊆ Ω` is a piecewise-smooth continuum (`IsPiecewiseSmoothContinuum E`), conditional Hölder
stability holds for every `f` differentiable on `Ω` without any boundary collar hypothesis. -/
theorem theorem_9_2_of_subset {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hE_sub : E ⊆ Ω) (hE : IsPiecewiseSmoothContinuum E) {z : ℂ} (hz : z ∈ Ω \ closure E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      (∀ w ∈ Ω, ‖f w‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → (∀ w ∈ E, ‖f w‖ ≤ ε) → ‖f z‖ ≤ ε ^ α := by
  by_cases hInt : (interior E).Nonempty
  · exact Complex.exists_exponent_of_nonempty_interior hΩ hΩ_conn
      (hE_sub.trans subset_closure) hInt hz.1
  · have hInt_empty : interior E = ∅ := Set.not_nonempty_iff_eq_empty.mp hInt
    obtain ⟨w, hwE⟩ := hE.2.1
    obtain ⟨k, a, b, γ, hγ_spec, hγ_eq⟩ := hE.2.2.2.2
    obtain ⟨i, t₀, ht₀, hγΩ, hγE⟩ := exists_c1_arc_in_open_of_frontier_inter hΩ hE.1.isClosed
      hInt_empty ⟨w, hwE, hE_sub hwE⟩ hγ_spec hγ_eq
    obtain ⟨_, _, hγ_diff, hγ_deriv⟩ := hγ_spec i
    exact Complex.exists_exponent_of_c1_arc_subset_open hΩ hΩ_conn ht₀
      hγ_diff (hγ_deriv t₀ ht₀) hγE hγΩ hz.1

/-- **Joint non-vacuity witness for Theorem 10.2 (`theorem_9_2` / `theorem_9_2_of_subset`)**:
on `Ω = Metric.ball 0 2`, `E = Complex.ofReal '' Set.Icc (-1 : ℝ) 1`, and `z = Complex.I`, all
hypotheses of `theorem_9_2` and `theorem_9_2_of_subset` hold jointly. -/
theorem analcont_thm2_witness :
    let Ω : Set ℂ := Metric.ball 0 2
    let E : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    let z : ℂ := Complex.I
    IsOpen Ω ∧ IsConnected Ω ∧ E ⊆ Ω ∧ E ⊆ closure Ω ∧ IsPiecewiseSmoothContinuum E ∧
      z ∈ Ω \ closure E := by
  intro Ω E z
  have hE_compact : IsCompact E := isCompact_Icc.image Complex.continuous_ofReal
  have hE_conn : IsConnected E :=
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)).image _ Complex.continuous_ofReal.continuousOn
  have hE_nontriv : E.Nontrivial :=
    ⟨(-1 : ℂ), ⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩,
      (1 : ℂ), ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩, by norm_num⟩
  have hE_int_empty : interior E = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hmem : w + Complex.I * ((r / 2 : ℝ) : ℂ) ∈ E := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hwE : w ∈ E := interior_subset hw
    obtain ⟨t₁, _, ht₁⟩ := hwE
    obtain ⟨t₂, _, ht₂⟩ := hmem
    have him1 : w.im = 0 := by rw [← ht₁]; simp
    have him2 : (w + Complex.I * ((r / 2 : ℝ) : ℂ)).im = 0 := by rw [← ht₂]; simp
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at him2
    linarith
  have hfrontier : frontier E = E := by
    rw [frontier, hE_compact.isClosed.closure_eq, hE_int_empty, Set.sdiff_empty]
  have hE_sub_Ω : E ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [(abs_le.mpr ht)]
  have hE_ps : IsPiecewiseSmoothContinuum E := by
    refine ⟨hE_compact, hE_conn.nonempty, hE_nontriv, hE_conn, 1, fun _ ↦ -1, fun _ ↦ 1,
      fun _ t ↦ (t : ℂ), fun _ ↦ ⟨by norm_num, Complex.continuous_ofReal.continuousOn, ?_, ?_⟩,
      ?_⟩
    · exact Complex.ofRealCLM.contDiff.contDiffOn
    · intro t _
      have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      rw [hd.deriv]
      exact one_ne_zero
    · rw [hfrontier, Set.iUnion_const]
  have hz : z ∈ Ω \ closure E := by
    refine ⟨by simp [Ω, z], ?_⟩
    rw [hE_compact.isClosed.closure_eq]
    rintro ⟨t, _, heq⟩
    have := congrArg Complex.im heq
    simp [z] at this
  exact ⟨Metric.isOpen_ball,
    (convex_ball (0 : ℂ) 2).isConnected (Metric.nonempty_ball.mpr (by norm_num)),
    hE_sub_Ω, hE_sub_Ω.trans subset_closure, hE_ps, hz⟩

/-- **Explicit Hadamard three-circles annulus falloff**: for `0 < r₁ < r₂` and `r₁ < ‖z‖ < r₂`,
the exponent `α(z) = 1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)` lies in `(0, 1)`, and every
function continuous on `Complex.closedAnnulus r₁ r₂` and differentiable on
`Complex.openAnnulusAt 0 r₁ r₂` with `‖f‖ ≤ 1` on `Metric.sphere 0 r₂` and `‖f‖ ≤ ε` on
`Metric.sphere 0 r₁` satisfies `‖f z‖ ≤ ε ^ α(z)`. -/
theorem annulus_falloff_exponent {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz₁ : r₁ < ‖z‖) (hz₂ : ‖z‖ < r₂) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (Complex.closedAnnulus r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (Complex.openAnnulusAt 0 r₁ r₂))
    (hf_outer : ∀ w ∈ Metric.sphere (0 : ℂ) r₂, ‖f w‖ ≤ 1)
    {ε : ℝ} (hf_inner : ∀ w ∈ Metric.sphere (0 : ℂ) r₁, ‖f w‖ ≤ ε) :
    (1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁) ∈ Set.Ioo (0 : ℝ) 1) ∧
      ‖f z‖ ≤ ε ^ (1 - Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)) := by
  have hθ : Complex.annulusExponent r₁ r₂ ‖z‖ ∈ Set.Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo hr₁ ⟨hz₁, hz₂⟩
  rw [Complex.annulusExponent_def] at hθ
  exact ⟨⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩,
    Complex.annulus_continuation_bound hr₁ hr hz₁ hz₂ hf_cont hf_diff hf_outer hf_inner⟩

/-- **Sharpness witness for annulus falloff**: on `closedAnnulus 1 4`, `f(w) = w / 4` satisfies the
bounds with `ε = 1 / 4` and attains equality at `z = 2` with exponent `1 / 2`. -/
theorem annulus_falloff_sharp_witness :
    let f : ℂ → ℂ := fun w ↦ w / 4
    ContinuousOn f (Complex.closedAnnulus 1 4) ∧
      DifferentiableOn ℂ f (Complex.openAnnulusAt 0 1 4) ∧
      (∀ w ∈ Metric.sphere (0 : ℂ) 4, ‖f w‖ ≤ 1) ∧
      (∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖f w‖ ≤ (1 / 4 : ℝ)) ∧
      ‖f 2‖ = (1 / 4 : ℝ) ^ (1 - Real.log (‖(2 : ℂ)‖ / 1) / Real.log (4 / 1)) :=
  Complex.annulus_continuation_bound_sharp_witness

/-! ### Section 11: Schwarz Reflection Principle and the Schwarz Function -/

/-- **Schwarz reflection principle across the real axis**: let `Ω ⊆ ℂ` be open, connected, and
conjugation-symmetric (`(starRingEnd ℂ) '' Ω = Ω`), with `Γ := Ω ∩ {z : ℂ | z.im = 0}`,
`Ω⁺ := Ω ∩ {z : ℂ | 0 < z.im}`, and `Ω⁻ := Ω ∩ {z : ℂ | z.im < 0}`. Any `f : ℂ → ℂ`
differentiable on `Ω⁺`, continuous on `Ω⁺ ∪ Γ`, and real-valued on `Γ` admits a unique analytic
continuation `F` to `Ω`, given explicitly by `TauCeti.schwarzReflection f`, satisfying
`F (conj z) = conj (F z)` on `Ω` and `F z = conj (f (conj z))` on `Ω⁻`. -/
theorem theorem_10_1 {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_symm : (starRingEnd ℂ) '' Ω = Ω) {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < z.im}))
    (hf_cont : ContinuousOn f ((Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0})))
    (hf_real : ∀ z ∈ Ω ∩ {z : ℂ | z.im = 0}, (f z).im = 0) :
    let Γ := Ω ∩ {z : ℂ | z.im = 0}
    let Ω_pos := Ω ∩ {z : ℂ | 0 < z.im}
    let Ω_neg := Ω ∩ {z : ℂ | z.im < 0}
    let F := TauCeti.schwarzReflection f
    AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F f (Ω_pos ∪ Γ) ∧
      (∀ z ∈ Ω, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧
      (∀ z ∈ Ω_neg, F z = starRingEnd ℂ (f (starRingEnd ℂ z))) ∧
      (∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω → Set.EqOn G f (Ω_pos ∪ Γ) → Set.EqOn G F Ω) := by
  intro Γ Ω_pos Ω_neg F
  have hmaps : Set.MapsTo (starRingEnd ℂ) Ω Ω := fun z hz ↦ by
    rw [← hΩ_symm]
    exact Set.mem_image_of_mem _ hz
  have hnonneg_eq : Ω_pos ∪ Γ = Ω ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp only [Ω_pos, Γ, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨hz, hpos⟩ | ⟨hz, hzero⟩)
      · exact ⟨hz, hpos.le⟩
      · exact ⟨hz, hzero.ge⟩
    · rintro ⟨hz, hle⟩
      rcases eq_or_lt_of_le hle with hzero | hpos
      · exact Or.inr ⟨hz, hzero.symm⟩
      · exact Or.inl ⟨hz, hpos⟩
  have hcont' : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}) := hnonneg_eq ▸ hf_cont
  have hreal' : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0 := fun z hz hzim ↦ hf_real z ⟨hz, hzim⟩
  have hF_diff : DifferentiableOn ℂ F Ω :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric hΩ_open hmaps hcont' hf_holo hreal'
  have hF_an : AnalyticOnNhd ℂ F Ω := hF_diff.analyticOnNhd hΩ_open
  have hpos_ne : Ω_pos.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hΩ_conn.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
    let z₁ : ℂ := z₀ + Complex.I * ((r / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show z₁ - z₀ = Complex.I * ((r / 2 : ℝ) : ℂ) by ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    rcases lt_trichotomy 0 z₁.im with him | him | him
    · exact ⟨z₁, hz₁_mem, him⟩
    · have hz₀_im : z₀.im = -(r / 2) := by
        have h : z₀.im + r / 2 = 0 := by simpa [z₁] using him.symm
        linarith
      refine ⟨starRingEnd ℂ z₀, hmaps hz₀, ?_⟩
      rw [Set.mem_ofPred_eq, starRingEnd_apply, Complex.star_def, Complex.conj_im, hz₀_im, neg_neg]
      exact half_pos hr
    · refine ⟨starRingEnd ℂ z₁, hmaps hz₁_mem, ?_⟩
      rw [Set.mem_ofPred_eq, starRingEnd_apply, Complex.star_def, Complex.conj_im]
      exact neg_pos.mpr him
  refine ⟨hF_an, ?_, fun z hz ↦ TauCeti.schwarzReflection_conj_of_real_on_axis hreal' hz,
    fun z hz ↦ TauCeti.schwarzReflection_of_im_neg hz.2, fun G hG hG_eq ↦ ?_⟩
  · rw [hnonneg_eq]
    exact TauCeti.eqOn_schwarzReflection_of_subset_im_nonneg (fun _ hz ↦ hz.2)
  · obtain ⟨w₀, hw₀⟩ := hpos_ne
    have hΩ_pos_open : IsOpen Ω_pos :=
      hΩ_open.inter (isOpen_lt continuous_const Complex.continuous_im)
    refine hG.eqOn_of_preconnected_of_frequently_eq hF_an hΩ_conn.isPreconnected hw₀.1 ?_
    have hev : ∀ᶠ z in 𝓝[≠] w₀, G z = F z := by
      filter_upwards [nhdsWithin_le_nhds (hΩ_pos_open.mem_nhds hw₀)] with z hz
      have hz_nonneg : z ∈ Ω_pos ∪ Γ := Or.inl hz
      have hF_eq : F z = f z :=
        TauCeti.eqOn_schwarzReflection_of_subset_im_nonneg (S := {w : ℂ | 0 ≤ w.im})
          (fun _ hw ↦ hw) (le_of_lt (show 0 < z.im from hz.2))
      rw [hG_eq hz_nonneg, hF_eq]
    exact hev.frequently

/-- **Non-vacuity witness for real-axis Schwarz reflection**: `f(z) = z ^ 2` on the unit disc
extends analytically across `(-1, 1)` to `Metric.ball 0 1` via `TauCeti.schwarzReflection`. -/
theorem theorem_10_1_witness :
    let Ω : Set ℂ := Metric.ball 0 1
    let F := TauCeti.schwarzReflection (fun z : ℂ ↦ z ^ 2)
    AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F (fun z : ℂ ↦ z ^ 2) (Ω ∩ {z : ℂ | 0 ≤ z.im}) ∧
      ∀ z ∈ Ω, F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := by
  intro Ω F
  have hmaps : Set.MapsTo (starRingEnd ℂ) Ω Ω := fun z hz ↦ by
    rwa [Metric.mem_ball, ← map_zero (starRingEnd ℂ), Complex.dist_conj_conj]
  have hdiff := TauCeti.differentiableOn_schwarzReflection_of_symmetric (f := fun z : ℂ ↦ z ^ 2)
    Metric.isOpen_ball hmaps (continuous_id.pow 2).continuousOn
    (differentiable_id.pow 2).differentiableOn (fun z _ hzim ↦ by
      have hzr : z = (z.re : ℂ) := Complex.ext rfl hzim
      rw [hzr]; norm_cast)
  exact ⟨hdiff.analyticOnNhd Metric.isOpen_ball,
    TauCeti.eqOn_schwarzReflection_of_subset_im_nonneg (fun _ hz ↦ hz.2),
    fun z hz ↦ TauCeti.schwarzReflection_conj_of_real_on_axis (fun w _ hwim ↦ by
      have hwr : w = (w.re : ℂ) := Complex.ext rfl hwim
      rw [hwr]; norm_cast) hz⟩

/-- **Schwarz reflection across a regular analytic curve**: on a reflection domain
`Complex.IsReflectionDomain Ω Ω⁺ Ω⁻ Γ S`, any function `f` differentiable on `Ω⁺`, continuous on
`Ω⁺ ∪ Γ`, and real-valued on `Γ` extends via `F := Complex.schwarzFunctionReflection Ω⁺ Γ S f` to
an analytic function on all of `Ω` agreeing with `f` on `Ω⁺ ∪ Γ`, intertwining `z ↦ conj (S z)`
with conjugation on `Ω`, and satisfying `F z = conj (f (conj (S z)))` on `Ω⁻`. -/
theorem theorem_10_2 {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : Complex.IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0) :
    let F := Complex.schwarzFunctionReflection Ω_pos Γ S f
    AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F f (Ω_pos ∪ Γ) ∧
      (∀ z ∈ Ω, F (starRingEnd ℂ (S z)) = starRingEnd ℂ (F z)) ∧
      (∀ z ∈ Ω_neg, F z = starRingEnd ℂ (f (starRingEnd ℂ (S z)))) :=
  ⟨Complex.analyticOnNhd_schwarzFunctionReflection hdom hf_holo hf_cont hf_real,
    Complex.eqOn_schwarzFunctionReflection_pos_union_curve Ω_pos Γ S f,
    fun _ hz ↦ Complex.schwarzFunctionReflection_reflect hdom hf_real hz,
    fun _ hz ↦ Complex.schwarzFunctionReflection_of_mem_neg hdom f hz⟩

/-- **Uniqueness of Schwarz reflection across an analytic curve**: if `Ω` is connected and
`Ω_pos` is nonempty, then any function `G` analytic on `Ω` agreeing with `f` on `Ω_pos` coincides
on all of `Ω` with `Complex.schwarzFunctionReflection Ω_pos Γ S f`. -/
theorem theorem_10_2_unique {Ω Ω_pos Ω_neg Γ : Set ℂ} {S f G : ℂ → ℂ}
    (hdom : Complex.IsReflectionDomain Ω Ω_pos Ω_neg Γ S)
    (hΩ_conn : IsConnected Ω) (hpos_ne : Ω_pos.Nonempty)
    (hf_holo : DifferentiableOn ℂ f Ω_pos)
    (hf_cont : ContinuousOn f (Ω_pos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0)
    (hG : AnalyticOnNhd ℂ G Ω) (hG_eq : Set.EqOn G f Ω_pos) :
    Set.EqOn G (Complex.schwarzFunctionReflection Ω_pos Γ S f) Ω :=
  Complex.eqOn_schwarzFunctionReflection_of_connected hdom hΩ_conn.isPreconnected hpos_ne
    hf_holo hf_cont hf_real hG.differentiableOn hG_eq

/-- **Unit-circle Schwarz function benchmark**: on `{z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}`, the unit
circle `Metric.sphere 0 1` forms a reflection domain with Schwarz function `S(z) = z⁻¹` satisfying
`z⁻¹ = conj z` on `Metric.sphere 0 1`, and `f(z) = z + z⁻¹` reflects analytically across it. -/
theorem unit_circle_schwarz_function :
    Complex.IsReflectionDomain
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
      {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
      (Metric.sphere (0 : ℂ) 1)
      Inv.inv ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, z⁻¹ = starRingEnd ℂ z) ∧
    AnalyticOnNhd ℂ
      (Complex.schwarzFunctionReflection
        {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
        (Metric.sphere (0 : ℂ) 1)
        Inv.inv (fun z : ℂ ↦ z + z⁻¹))
      {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} :=
  ⟨Complex.isReflectionDomain_unitCircle,
    Complex.isReflectionDomain_unitCircle.S_eq_conj_on_curve,
    Complex.differentiableOn_schwarzFunctionReflection_unitCircle_witness.analyticOnNhd
      Complex.isReflectionDomain_unitCircle.isOpen_domain⟩

end Papers.arxiv_2510_16237.AnalyticContinuationAndSchwarz
