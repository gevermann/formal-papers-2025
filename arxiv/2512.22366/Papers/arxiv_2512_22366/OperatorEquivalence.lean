module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22366.Defs
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oscillatory Boundary Example & Operator Conjugation (`arXiv:2512.22366v1`, Section 3)

Formalizes Example 2 and Theorem 2 of El Ghazouani, Amir, Mohamed, and Elomari
(`arXiv:2512.22366v1`, Section 3) under standard Lean axioms:

- **Example 2**: For $f(x) = x^\alpha \sin(x^{1-\alpha})$ ($x > 0$) and $f(x) = 0$ ($x \le 0$)
  with $0 < \alpha < 1$, the Khalil right-hand conformable derivative at $0$ is $0$ whereas the
  right-hand classical derivative at $0$ is $1$.
- **Theorem 2**: General operator reparametrization equivalence
  $D_1 f(a) = D_2 (f \circ \varphi^{-1})(\varphi(a))$ under a homeomorphism $\varphi$,
  transferring pointwise evaluation, differentiability domains, composition chain rules, and
  Leibniz rules, together with the conjugation-order counterexample
  (`theorem2_conjugation_order_counterexample`).

## Main declarations

- `example2_func`: oscillatory boundary test function $x^\alpha \sin(x^{1-\alpha})$.
- `example2_khalilWeightedConformableDeriv_at_zero`, `example2_hasDerivWithinAt_zero`:
  conformable derivative $0$ versus right-hand classical derivative $1$ at $0$.
- `classicalDiffDomain`, `reparamDiffDomain`: pointwise classical and reparametrized
  differentiability domains.
- `theorem2_pointwise_correspondence`, `theorem2_domain_bijection`,
  `theorem2_global_domain_bijection`, `theorem2_chain_rule_transfer`,
  `theorem2_leibniz_transfer`, `theorem2_equivalence`: general homeomorphism conjugation
  equivalence.
- `theorem2_conjugation_order_counterexample`: refutation of $D_1 f(a) = D_2 f(\varphi(a))$ and
  $\mathcal{D}(D_1) = \{f \circ \varphi^{-1} \mid f \in \mathcal{D}(D_2)\}$.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 3):
- Example 2 (lines 202–226): `example2_func`, `example2_khalilWeightedConformableDeriv_at_zero`,
  `example2_hasDerivWithinAt_zero`.
- Theorem 2 (lines 230–248): `classicalDiffDomain`, `reparamDiffDomain`,
  `theorem2_pointwise_correspondence`, `theorem2_domain_bijection`,
  `theorem2_global_domain_bijection`, `theorem2_chain_rule_transfer`,
  `theorem2_leibniz_transfer`, `theorem2_equivalence`, `theorem2_conjugation_order_counterexample`.

## Formalization Notes

Theorem 2 (`Critical.tex`, line 232) states $D_1 f(a) = D_2 f(\varphi(a))$, and line 247 writes
$\mathcal{D}(D_1) = \{f \circ \varphi^{-1} \mid f \in \mathcal{D}(D_2)\}$; under the time
reparametrization $g = f \circ \varphi^{-1}$, the conjugated operator is
$D_1 f(a) = D_2 (f \circ \varphi^{-1})(\varphi(a))$ with domain
$\{g \circ \varphi \mid g \in \mathcal{D}(D_2)\}$. Both discrepancies are refuted in
`theorem2_conjugation_order_counterexample`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus Set
open scoped Topology

public section

section Example2

/-- Piecewise oscillatory test function: $f(x) = x^\alpha \sin(x^{1-\alpha})$ for $x > 0$ and
$f(x) = 0$ for $x \le 0$. -/
noncomputable def example2_func (α x : ℝ) : ℝ :=
  if 0 < x then x ^ α * Real.sin (x ^ (1 - α)) else 0

/-- Definitional unfolding of `example2_func`. -/
theorem example2_func_def (α : ℝ) :
    example2_func α = fun x ↦ if 0 < x then x ^ α * Real.sin (x ^ (1 - α)) else 0 := by
  rfl

/-- Pointwise evaluation of `example2_func`. -/
@[simp]
theorem example2_func_apply (α x : ℝ) :
    example2_func α x = if 0 < x then x ^ α * Real.sin (x ^ (1 - α)) else 0 := by
  rfl

/-- Evaluation of `example2_func` at $0$. -/
theorem example2_func_zero (α : ℝ) : example2_func α 0 = 0 := by
  simp [example2_func_apply]

/-- Evaluation of `example2_func` for $x > 0$. -/
theorem example2_func_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    example2_func α x = x ^ α * Real.sin (x ^ (1 - α)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `example2_func` for $x \le 0$. -/
theorem example2_func_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    example2_func α x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

private lemma example2_hasDerivAt_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (example2_func α)
      ((1 * α * x ^ (α - 1)) * Real.sin (x ^ (1 - α)) +
        x ^ α * (Real.cos (x ^ (1 - α)) * (1 * (1 - α) * x ^ ((1 - α) - 1)))) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (1 * α * x ^ (α - 1)) x :=
    (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) (1 * (1 - α) * x ^ ((1 - α) - 1)) x :=
    (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s ^ (1 - α)))
      (Real.cos (x ^ (1 - α)) * (1 * (1 - α) * x ^ ((1 - α) - 1))) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Real.hasDerivAt_sin (x ^ (1 - α))).scomp x h2
  have hmul := h1.mul hsin
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with s (hs : 0 < s)
  exact example2_func_of_pos α hs

private lemma example2_weighted_deriv_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - α) * deriv (example2_func α) x =
      α * Real.sin (x ^ (1 - α)) + (1 - α) * x ^ (1 - α) * Real.cos (x ^ (1 - α)) := by
  rw [(example2_hasDerivAt_pos α hx).deriv]
  have hpow1 : x ^ (1 - α) * x ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hx]
    have hexp : (1 - α) + (α - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hpow2 : x ^ α * x ^ ((1 - α) - 1) = 1 := by
    rw [← Real.rpow_add hx]
    have hexp : α + ((1 - α) - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc
    x ^ (1 - α) *
        ((1 * α * x ^ (α - 1)) * Real.sin (x ^ (1 - α)) +
          x ^ α * (Real.cos (x ^ (1 - α)) * (1 * (1 - α) * x ^ ((1 - α) - 1))))
        = α * (x ^ (1 - α) * x ^ (α - 1)) * Real.sin (x ^ (1 - α)) +
            (1 - α) * x ^ (1 - α) * (x ^ α * x ^ ((1 - α) - 1)) * Real.cos (x ^ (1 - α)) := by
          ring
    _ = α * Real.sin (x ^ (1 - α)) + (1 - α) * x ^ (1 - α) * Real.cos (x ^ (1 - α)) := by
          rw [hpow1, hpow2, mul_one, mul_one]

private lemma tendsto_rpow_one_sub_nhdsWithin_Ioi {α : ℝ} (hα : α < 1) :
    Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have h0 : (0 : ℝ) ^ (1 - α) = 0 := Real.zero_rpow hpos.ne'
  have hcont : Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (nhds 0) (nhds 0) := by
    simpa [h0] using (Real.continuous_rpow_const hpos.le).tendsto 0
  exact hcont.mono_left nhdsWithin_le_nhds

/-- For $0 < \alpha < 1$, the Khalil right-hand weighted conformable derivative of `example2_func α`
at $0$ exists and equals $0$. -/
theorem example2_khalilWeightedConformableDeriv_at_zero {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    HasWeightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - α)) (example2_func α) 0 ∧
      weightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - α)) (example2_func α) = 0 := by
  have hdiff : DifferentiableOn ℝ (example2_func α) (Ioo 0 1) :=
    fun x hx ↦ (example2_hasDerivAt_pos α hx.1).differentiableAt.differentiableWithinAt
  have hrpow := tendsto_rpow_one_sub_nhdsWithin_Ioi hα1
  have hsin : Tendsto (fun x : ℝ ↦ α * Real.sin (x ^ (1 - α)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 := (Real.continuous_sin.tendsto 0).comp hrpow
    simpa [Real.sin_zero] using h1.const_mul α
  have hcos : Tendsto (fun x : ℝ ↦ (1 - α) * x ^ (1 - α) * Real.cos (x ^ (1 - α)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 - α) * x ^ (1 - α)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hrpow.const_mul (1 - α)
    have h2 : Tendsto (fun x : ℝ ↦ Real.cos (x ^ (1 - α)))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.cos 0)) :=
      (Real.continuous_cos.tendsto 0).comp hrpow
    simpa using h1.mul h2
  have hsum : Tendsto (fun x : ℝ ↦ (x ^ (1 - α)) • deriv (example2_func α) x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hadd : Tendsto (fun x : ℝ ↦
        α * Real.sin (x ^ (1 - α)) + (1 - α) * x ^ (1 - α) * Real.cos (x ^ (1 - α)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hsin.add hcos
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [smul_eq_mul, example2_weighted_deriv_pos α hx]
  have hz : HasWeightedConformableDerivAtZero (fun s : ℝ ↦ s ^ (1 - α)) (example2_func α) 0 :=
    hasWeightedConformableDerivAtZero_of_differentiableOn zero_lt_one hdiff hsum
  exact ⟨hz, hz.weightedConformableDerivAtZero_eq⟩

/-- For $0 < \alpha < 1$, the right-hand classical derivative of `example2_func α` at $0$ equals
$1$. -/
theorem example2_hasDerivWithinAt_zero {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivWithinAt (example2_func α) 1 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (1 - α))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_rpow_one_sub_nhdsWithin_Ioi hα1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (Real.rpow_pos_of_pos hx (1 - α)).ne'
  have hsin_div : Tendsto (fun u : ℝ ↦ Real.sin u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, inv_mul_eq_div] using h
  refine (hsin_div.comp hrpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply, slope_def_field, example2_func_of_pos α hx,
    example2_func_zero, sub_zero]
  have hx1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
  have hpow : x ^ α / x = (x ^ (1 - α))⁻¹ := by
    calc
      x ^ α / x = x ^ α / x ^ (1 : ℝ) := by nth_rw 2 [hx1]
      _ = x ^ (α - 1) := (Real.rpow_sub hx α 1).symm
      _ = x ^ (-(1 - α)) := by ring_nf
      _ = (x ^ (1 - α))⁻¹ := Real.rpow_neg hx.le (1 - α)
  calc
    Real.sin (x ^ (1 - α)) / x ^ (1 - α)
        = (x ^ (1 - α))⁻¹ * Real.sin (x ^ (1 - α)) := (inv_mul_eq_div _ _).symm
    _ = (x ^ α / x) * Real.sin (x ^ (1 - α)) := by rw [hpow]
    _ = (x ^ α * Real.sin (x ^ (1 - α))) / x :=
          div_mul_eq_mul_div (x ^ α) x (Real.sin (x ^ (1 - α)))

end Example2

section Theorem2

/-- Classical differentiability domain
$\mathcal{D}_\tau = \{g : \mathbb{R} \to \mathbb{R} \mid
\mathrm{DifferentiableAt}\ \mathbb{R}\ g\ \tau\}$ at $\tau \in \mathbb{R}$. -/
def classicalDiffDomain (τ : ℝ) : Set (ℝ → ℝ) :=
  {g | DifferentiableAt ℝ g τ}

/-- Definitional unfolding of `classicalDiffDomain`. -/
theorem classicalDiffDomain_def (τ : ℝ) :
    classicalDiffDomain τ = {g | DifferentiableAt ℝ g τ} := by
  rfl

/-- Membership characterization of `classicalDiffDomain`. -/
@[simp]
theorem mem_classicalDiffDomain_iff (τ : ℝ) (g : ℝ → ℝ) :
    g ∈ classicalDiffDomain τ ↔ DifferentiableAt ℝ g τ := by
  rfl

/-- Reparametrized differentiability domain
$\mathcal{D}_{\varphi, a} = \{h : \mathbb{R} \to \mathbb{R} \mid
\mathrm{DifferentiableAt}\ \mathbb{R}\ (h \circ \varphi^{-1})\ (\varphi(a))\}$
induced by a homeomorphism $\varphi \colon \mathbb{R} \simeq_t \mathbb{R}$. -/
def reparamDiffDomain (φ : ℝ ≃ₜ ℝ) (a : ℝ) : Set (ℝ → ℝ) :=
  {h | DifferentiableAt ℝ (h ∘ φ.symm) (φ a)}

/-- Definitional unfolding of `reparamDiffDomain`. -/
theorem reparamDiffDomain_def (φ : ℝ ≃ₜ ℝ) (a : ℝ) :
    reparamDiffDomain φ a = {h | DifferentiableAt ℝ (h ∘ φ.symm) (φ a)} := by
  rfl

/-- Membership characterization of `reparamDiffDomain`. -/
@[simp]
theorem mem_reparamDiffDomain_iff (φ : ℝ ≃ₜ ℝ) (a : ℝ) (h : ℝ → ℝ) :
    h ∈ reparamDiffDomain φ a ↔ DifferentiableAt ℝ (h ∘ φ.symm) (φ a) := by
  rfl

/-- Bidirectional pointwise correspondence: if $D_1 f(a) = D_2 (f \circ \varphi^{-1})(\varphi(a))$
for a homeomorphism $\varphi$, then $D_2 g(\tau) = D_1 (g \circ \varphi)(\varphi^{-1}(\tau))$. -/
theorem theorem2_pointwise_correspondence {D₁ D₂ : (ℝ → ℝ) → ℝ → ℝ} (φ : ℝ ≃ₜ ℝ)
    (hrel : ∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a)) :
    (∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a)) ∧
      (∀ g τ, D₂ g τ = D₁ (g ∘ φ) (φ.symm τ)) := by
  refine ⟨hrel, fun g τ ↦ ?_⟩
  rw [hrel (g ∘ φ) (φ.symm τ), φ.apply_symm_apply]
  have hcomp : (g ∘ φ) ∘ φ.symm = g := by
    ext u
    simp
  rw [hcomp]

/-- Domain bijection: precomposition with $\varphi$ and $\varphi^{-1}$ induces a bijection between
the reparametrized differentiability domain at $a$ and the classical differentiability domain at
$\varphi(a)$. -/
theorem theorem2_domain_bijection (φ : ℝ ≃ₜ ℝ) (a : ℝ) :
    (∀ f : ℝ → ℝ, f ∈ reparamDiffDomain φ a ↔ (f ∘ φ.symm) ∈ classicalDiffDomain (φ a)) ∧
      reparamDiffDomain φ a = (fun g : ℝ → ℝ ↦ g ∘ φ) '' classicalDiffDomain (φ a) ∧
      classicalDiffDomain (φ a) = (fun h : ℝ → ℝ ↦ h ∘ φ.symm) '' reparamDiffDomain φ a := by
  refine ⟨fun f ↦ by simp, ?_, ?_⟩
  · ext f
    simp only [mem_reparamDiffDomain_iff, mem_image, mem_classicalDiffDomain_iff]
    constructor
    · intro hf
      refine ⟨f ∘ φ.symm, hf, ?_⟩
      ext x
      simp
    · rintro ⟨g, hg, rfl⟩
      have hcomp : (g ∘ φ) ∘ φ.symm = g := by
        ext u
        simp
      rwa [hcomp]
  · ext g
    simp only [mem_classicalDiffDomain_iff, mem_image, mem_reparamDiffDomain_iff]
    constructor
    · intro hg
      have hcomp : (g ∘ φ) ∘ φ.symm = g := by
        ext u
        simp
      exact ⟨g ∘ φ, by rwa [hcomp], hcomp⟩
    · rintro ⟨h, hh, rfl⟩
      exact hh

/-- Global domain bijection:
$\{h \mid \mathrm{Differentiable}\ \mathbb{R}\ (h \circ \varphi^{-1})\} =
\{g \circ \varphi \mid g \in \mathrm{Differentiable}\ \mathbb{R}\}$. -/
theorem theorem2_global_domain_bijection (φ : ℝ ≃ₜ ℝ) :
    {h : ℝ → ℝ | Differentiable ℝ (h ∘ φ.symm)} =
      (fun g : ℝ → ℝ ↦ g ∘ φ) '' {g : ℝ → ℝ | Differentiable ℝ g} := by
  ext f
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hf
    refine ⟨f ∘ φ.symm, hf, ?_⟩
    ext x
    simp
  · rintro ⟨g, hg, rfl⟩
    have hcomp : (g ∘ φ) ∘ φ.symm = g := by
      ext u
      simp
    rwa [hcomp]

/-- Composition chain rule transfer under homeomorphism conjugation. -/
theorem theorem2_chain_rule_transfer {D₁ D₂ : (ℝ → ℝ) → ℝ → ℝ} (φ : ℝ ≃ₜ ℝ)
    (hrel : ∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a))
    (f g : ℝ → ℝ) (a : ℝ)
    (hchain : D₂ ((f ∘ φ.symm) ∘ (φ ∘ g ∘ φ.symm)) (φ a) =
      D₂ (f ∘ φ.symm) ((φ ∘ g ∘ φ.symm) (φ a)) * D₂ (φ ∘ g ∘ φ.symm) (φ a)) :
    D₁ (f ∘ g) a = D₁ f (g a) * D₂ (φ ∘ g ∘ φ.symm) (φ a) := by
  have hcomp : (f ∘ g) ∘ φ.symm = (f ∘ φ.symm) ∘ (φ ∘ g ∘ φ.symm) := by
    ext u
    simp
  have heval : (φ ∘ g ∘ φ.symm) (φ a) = φ (g a) := by
    simp
  rw [hrel (f ∘ g) a, hcomp, hchain, heval, ← hrel f (g a)]

/-- Leibniz rule transfer under homeomorphism conjugation. -/
theorem theorem2_leibniz_transfer {D₁ D₂ : (ℝ → ℝ) → ℝ → ℝ} (φ : ℝ ≃ₜ ℝ)
    (hrel : ∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a))
    (f g : ℝ → ℝ) (a : ℝ)
    (hleibniz : D₂ (fun τ : ℝ ↦ (f ∘ φ.symm) τ * (g ∘ φ.symm) τ) (φ a) =
      D₂ (f ∘ φ.symm) (φ a) * (g ∘ φ.symm) (φ a) +
        (f ∘ φ.symm) (φ a) * D₂ (g ∘ φ.symm) (φ a)) :
    D₁ (fun x : ℝ ↦ f x * g x) a = D₁ f a * g a + f a * D₁ g a := by
  have hcomp : (fun x : ℝ ↦ f x * g x) ∘ φ.symm =
      fun τ : ℝ ↦ (f ∘ φ.symm) τ * (g ∘ φ.symm) τ :=
    rfl
  rw [hrel (fun x ↦ f x * g x) a, hcomp, hleibniz]
  simp only [Function.comp_apply, φ.symm_apply_apply, ← hrel]

/-- Combined operator reparametrization equivalence package: pointwise correspondence, domain
bijection, chain rule transfer, and Leibniz rule transfer for
$D_1 f(a) = D_2 (f \circ \varphi^{-1})(\varphi(a))$. -/
theorem theorem2_equivalence {D₁ D₂ : (ℝ → ℝ) → ℝ → ℝ} (φ : ℝ ≃ₜ ℝ)
    (hrel : ∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a)) :
    (∀ f a, D₁ f a = D₂ (f ∘ φ.symm) (φ a)) ∧
      (∀ g τ, D₂ g τ = D₁ (g ∘ φ) (φ.symm τ)) ∧
      (∀ a, reparamDiffDomain φ a = (fun g : ℝ → ℝ ↦ g ∘ φ) '' classicalDiffDomain (φ a)) ∧
      (∀ f g a,
        D₂ ((f ∘ φ.symm) ∘ (φ ∘ g ∘ φ.symm)) (φ a) =
          D₂ (f ∘ φ.symm) ((φ ∘ g ∘ φ.symm) (φ a)) * D₂ (φ ∘ g ∘ φ.symm) (φ a) →
        D₁ (f ∘ g) a = D₁ f (g a) * D₂ (φ ∘ g ∘ φ.symm) (φ a)) ∧
      (∀ f g a,
        D₂ (fun τ : ℝ ↦ (f ∘ φ.symm) τ * (g ∘ φ.symm) τ) (φ a) =
          D₂ (f ∘ φ.symm) (φ a) * (g ∘ φ.symm) (φ a) +
            (f ∘ φ.symm) (φ a) * D₂ (g ∘ φ.symm) (φ a) →
        D₁ (fun x : ℝ ↦ f x * g x) a = D₁ f a * g a + f a * D₁ g a) :=
  ⟨hrel,
    (theorem2_pointwise_correspondence φ hrel).2,
    fun a ↦ (theorem2_domain_bijection φ a).2.1,
    fun f g a h ↦ theorem2_chain_rule_transfer φ hrel f g a h,
    fun f g a h ↦ theorem2_leibniz_transfer φ hrel f g a h⟩

private noncomputable def scaleTwoHomeo : ℝ ≃ₜ ℝ where
  toFun x := 2 * x
  invFun y := y / 2
  left_inv x := by dsimp only; ring
  right_inv y := by dsimp only; ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_id.div_const 2

private noncomputable def kinkHomeo : ℝ ≃ₜ ℝ where
  toFun x := x + max 0 x
  invFun y := y - max 0 (y / 2)
  left_inv x := by
    dsimp only
    rcases le_total 0 x with hx | hx
    · have hx2 : 0 ≤ (2 * x) / 2 := by linarith
      rw [max_eq_right hx, show x + x = 2 * x by ring, max_eq_right hx2]
      ring
    · have hx2 : x / 2 ≤ 0 := by linarith
      rw [max_eq_left hx, add_zero, max_eq_left hx2, sub_zero]
  right_inv y := by
    dsimp only
    rcases le_total 0 y with hy | hy
    · have hy2 : 0 ≤ y / 2 := by linarith
      rw [max_eq_right hy2, show y - y / 2 = y / 2 by ring, max_eq_right hy2]
      ring
    · have hy2 : y / 2 ≤ 0 := by linarith
      rw [max_eq_left hy2, sub_zero, max_eq_left hy, add_zero]
  continuous_toFun := continuous_id.add (continuous_const.max continuous_id)
  continuous_invFun := continuous_id.sub (continuous_const.max (continuous_id.div_const 2))

private lemma kinkHomeo_apply (x : ℝ) : kinkHomeo x = x + max 0 x := rfl

private lemma kinkHomeo_symm_apply (y : ℝ) : kinkHomeo.symm y = y - max 0 (y / 2) := rfl

/-- Erratum counterexample for the operator conjugation order:
1. For `φ(x) = 2 * x`, `D₂ = deriv`, and `D₁ f a = D₂ (f ∘ φ.symm) (φ a)`, we have
   `D₁ id 0 = 1 / 2 ≠ 1 = D₂ id (φ 0)`, refuting `D₁ f a = D₂ f (φ a)`.
2. For the piecewise-linear homeomorphism `ψ(x) = x + max 0 x`, `id ∈ classicalDiffDomain (ψ 0)`
   yet `id ∘ ψ.symm ∉ reparamDiffDomain ψ 0`, refuting
   `reparamDiffDomain ψ 0 = (fun g ↦ g ∘ ψ.symm) '' classicalDiffDomain (ψ 0)`. -/
theorem theorem2_conjugation_order_counterexample :
    (∃ φ : ℝ ≃ₜ ℝ,
      let D₁ : (ℝ → ℝ) → ℝ → ℝ := fun f a ↦ deriv (f ∘ φ.symm) (φ a)
      (∀ f a, D₁ f a = deriv (f ∘ φ.symm) (φ a)) ∧
        D₁ id 0 = 1 / 2 ∧
        deriv (id : ℝ → ℝ) (φ 0) = 1 ∧
        D₁ id 0 ≠ deriv (id : ℝ → ℝ) (φ 0)) ∧
    (∃ ψ : ℝ ≃ₜ ℝ,
      (id : ℝ → ℝ) ∈ classicalDiffDomain (ψ 0) ∧
        (id : ℝ → ℝ) ∘ ψ.symm ∉ reparamDiffDomain ψ 0 ∧
        reparamDiffDomain ψ 0 ≠ (fun g : ℝ → ℝ ↦ g ∘ ψ.symm) '' classicalDiffDomain (ψ 0)) := by
  refine ⟨⟨scaleTwoHomeo, ?_⟩, ⟨kinkHomeo, ?_⟩⟩
  · dsimp only
    have hid : deriv ((id : ℝ → ℝ) ∘ scaleTwoHomeo.symm) (scaleTwoHomeo 0) = 1 / 2 := by
      have hfn : ((id : ℝ → ℝ) ∘ scaleTwoHomeo.symm) = fun y : ℝ ↦ y / 2 := rfl
      rw [hfn]
      exact ((hasDerivAt_id (scaleTwoHomeo 0)).div_const (2 : ℝ)).deriv.trans (by norm_num)
    have h0 : scaleTwoHomeo 0 = 0 := by
      change 2 * (0 : ℝ) = 0
      norm_num
    have hderiv_id : deriv (id : ℝ → ℝ) (scaleTwoHomeo 0) = 1 := by
      rw [h0, deriv_id]
    refine ⟨fun _ _ ↦ rfl, hid, hderiv_id, ?_⟩
    rw [hid, hderiv_id]
    norm_num
  · have hψ0 : kinkHomeo 0 = 0 := by
      rw [kinkHomeo_apply]
      norm_num
    have hin : (id : ℝ → ℝ) ∈ classicalDiffDomain (kinkHomeo 0) :=
      differentiableAt_id
    have hnot : (id : ℝ → ℝ) ∘ kinkHomeo.symm ∉ reparamDiffDomain kinkHomeo 0 := by
      rw [mem_reparamDiffDomain_iff, hψ0]
      intro hd
      have hpos : HasDerivWithinAt (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm)
          (1 / 4 : ℝ) (Ioi 0) 0 := by
        have h0 : (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm) 0 = (0 : ℝ) / 4 := by
          simp only [Function.comp_apply, id_eq, kinkHomeo_symm_apply]
          norm_num
        have hbase : HasDerivWithinAt (fun y : ℝ ↦ y / 4) (1 / 4 : ℝ) (Ioi 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).div_const (4 : ℝ)).hasDerivWithinAt
        refine hbase.congr_of_eventuallyEq ?_ h0
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have hy2 : 0 ≤ y / 2 := by linarith
        have hy4 : 0 ≤ (y / 2) / 2 := by linarith
        simp only [Function.comp_apply, id_eq, kinkHomeo_symm_apply]
        rw [max_eq_right hy2, show y - y / 2 = y / 2 by ring, max_eq_right hy4]
        ring
      have hneg : HasDerivWithinAt (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm)
          (1 : ℝ) (Iio 0) 0 := by
        have h0 : (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm) 0 = (0 : ℝ) := by
          simp only [Function.comp_apply, id_eq, kinkHomeo_symm_apply]
          norm_num
        refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ h0
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
        have hy2 : y / 2 ≤ 0 := by linarith
        simp only [Function.comp_apply, id_eq, kinkHomeo_symm_apply]
        rw [max_eq_left hy2, sub_zero, max_eq_left hy2, sub_zero]
      have hd1 : deriv (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm) 0 = 1 / 4 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
          (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0))
      have hd2 : deriv (((id : ℝ → ℝ) ∘ kinkHomeo.symm) ∘ kinkHomeo.symm) 0 = 1 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
          (hneg.derivWithin (uniqueDiffWithinAt_Iio 0))
      linarith
    refine ⟨hin, hnot, fun heq ↦ hnot ?_⟩
    rw [heq]
    exact mem_image_of_mem _ hin

end Theorem2

end

end Papers.arxiv_2512_22366
