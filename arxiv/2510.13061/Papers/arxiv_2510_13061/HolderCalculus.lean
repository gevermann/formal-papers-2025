module

/- Source paper attribution (adapted work):
   Adapted from: Maria Girardi and Ralph Howard,
   "Continuous nowhere differentiable multivariate functions", arXiv:2510.13061,
   https://arxiv.org/abs/2510.13061.
   Copyright © 2025 Maria Girardi and Ralph Howard, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2510_13061.Defs

/-!
# Hölder Calculus and Sums of Precisely `C^{0,\alpha}` Functions

Paper-scoped recalls of Section 2 (`prop:not_diff`, `lem:sum`, `lem:fou`, and `thm:main_example`)
of Maria Girardi and Ralph Howard, *Continuous nowhere differentiable multivariate functions*
(`arXiv:2510.13061`), instantiated from `PaperLib.Analysis.Holder.PreciselyHolder` and
`PaperLib.Analysis.Holder.StronglyNowhereDiff`.

All declarations in this module live in `namespace Papers.arxiv_2510_13061` and are proved
using only standard Lean axioms.

## Main declarations

- **Non-differentiability of precisely `C^{0,\alpha}` functions (`prop:not_diff`)**:
  `Papers.arxiv_2510_13061.not_differentiableWithinAt_of_isPreciselyHolderAt`,
  `Papers.arxiv_2510_13061.not_differentiableWithinAt_Icc_of_isPreciselyHolderAt`,
  `Papers.arxiv_2510_13061.not_differentiableAt_of_isPreciselyHolderAt`.
- **Sums with differentiable functions**:
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_add_differentiableWithinAt`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_differentiableWithinAt_add`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_add_differentiableAt`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_differentiableAt_add`.
- **Sums of precisely `C^{0,\alpha}` functions (`lem:sum`)**:
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_add`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_sum`.
- **Composition with `C^1` and `C^{1,\gamma}` maps (`lem:fou`)**:
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_comp_of_deriv_ne_zero`,
  `Papers.arxiv_2510_13061.hasDerivAt_comp_of_deriv_eq_zero`,
  `Papers.arxiv_2510_13061.differentiableAt_comp_of_deriv_eq_zero`,
  `Papers.arxiv_2510_13061.deriv_comp_of_deriv_eq_zero`.
- **Separated-coordinate examples along `C^{1,\gamma}` test curves (`thm:main_example`)**:
  `Papers.arxiv_2510_13061.continuous_sum_of_isPreciselyHolderAt`,
  `Papers.arxiv_2510_13061.continuous_sum_of_isPreciselyHolder`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_sum_comp_of_isPreciselyHolder`,
  `Papers.arxiv_2510_13061.not_differentiableAt_sum_comp_of_isTestCurveWithOn`,
  `Papers.arxiv_2510_13061.not_differentiableAt_sum_comp_of_isPreciselyHolder`.

## Source correspondence

- Section 2, Proposition (`prop:not_diff`):
  `not_differentiableWithinAt_of_isPreciselyHolderAt`,
  `not_differentiableWithinAt_Icc_of_isPreciselyHolderAt`,
  `not_differentiableAt_of_isPreciselyHolderAt`.
- Section 2, Lemma (`lem:sum`):
  `isPreciselyHolderAt_add`, `isPreciselyHolderAt_sum`.
- Section 2, Lemma (`lem:fou`):
  `isPreciselyHolderAt_comp_of_deriv_ne_zero`,
  `hasDerivAt_comp_of_deriv_eq_zero`, `differentiableAt_comp_of_deriv_eq_zero`,
  `deriv_comp_of_deriv_eq_zero`.
- Section 2, Theorem (`thm:main_example`):
  `continuous_sum_of_isPreciselyHolderAt`, `continuous_sum_of_isPreciselyHolder`,
  `isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn`,
  `isPreciselyHolderAt_sum_comp_of_isPreciselyHolder`,
  `not_differentiableAt_sum_comp_of_isTestCurveWithOn`,
  `not_differentiableAt_sum_comp_of_isPreciselyHolder`.
- Section 2–3, preservation under adding differentiable perturbations:
  `isPreciselyHolderAt_add_differentiableWithinAt`,
  `isPreciselyHolderAt_differentiableWithinAt_add`,
  `isPreciselyHolderAt_add_differentiableAt`,
  `isPreciselyHolderAt_differentiableAt_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13061

open Filter Set Topology
open scoped ENNReal NNReal

section NonDiff

/-- Proposition `prop:not_diff` (within `I`): a function precisely `C^{0,\alpha}` at `x₀`
relative to `I` with `α < 1` is not differentiable within `I` at `x₀`. -/
theorem not_differentiableWithinAt_of_isPreciselyHolderAt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1) :
    ¬ DifferentiableWithinAt ℝ f I x₀ :=
  hf.not_differentiableWithinAt hα

/-- Proposition `prop:not_diff` (within `Icc a b`): a function precisely `C^{0,\alpha}` at `x₀`
relative to `Icc a b` with `α < 1` is not differentiable within `Icc a b` at `x₀`. -/
theorem not_differentiableWithinAt_Icc_of_isPreciselyHolderAt {α a b : ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α (Icc a b) f x₀) (hα : α < 1) :
    ¬ DifferentiableWithinAt ℝ f (Icc a b) x₀ :=
  hf.not_differentiableWithinAt_Icc hα

/-- Proposition `prop:not_diff` (full derivative): a function precisely `C^{0,\alpha}` at `x₀`
relative to any set `I` with `α < 1` is not differentiable at `x₀`. -/
theorem not_differentiableAt_of_isPreciselyHolderAt {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1) :
    ¬ DifferentiableAt ℝ f x₀ :=
  hf.not_differentiableAt hα

end NonDiff

section PerturbationAndSum

/-- Adding a function `g` differentiable within `I` at `x₀` to `f` precisely `C^{0,\alpha}`
(`α < 1`) preserves precise `C^{0,\alpha}` regularity at `x₀` relative to `I`. -/
theorem isPreciselyHolderAt_add_differentiableWithinAt {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableWithinAt ℝ g I x₀) :
    IsPreciselyHolderAt α I (fun x ↦ f x + g x) x₀ :=
  hf.add_differentiableWithinAt hα hg

/-- Adding `f` precisely `C^{0,\alpha}` (`α < 1`) to `g` differentiable within `I` at `x₀`
yields a function precisely `C^{0,\alpha}` at `x₀` relative to `I`. -/
theorem isPreciselyHolderAt_differentiableWithinAt_add {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableWithinAt ℝ g I x₀) :
    IsPreciselyHolderAt α I (fun x ↦ g x + f x) x₀ :=
  hf.differentiableWithinAt_add hα hg

/-- Adding a function `g` differentiable at `x₀` to `f` precisely `C^{0,\alpha}` (`α < 1`)
preserves precise `C^{0,\alpha}` regularity at `x₀` relative to `I`. -/
theorem isPreciselyHolderAt_add_differentiableAt {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableAt ℝ g x₀) :
    IsPreciselyHolderAt α I (fun x ↦ f x + g x) x₀ :=
  hf.add_differentiableAt hα hg

/-- Adding `f` precisely `C^{0,\alpha}` (`α < 1`) to `g` differentiable at `x₀` yields a
function precisely `C^{0,\alpha}` at `x₀` relative to `I`. -/
theorem isPreciselyHolderAt_differentiableAt_add {α : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f x₀) (hα : α < 1)
    (hg : DifferentiableAt ℝ g x₀) :
    IsPreciselyHolderAt α I (fun x ↦ g x + f x) x₀ :=
  hf.differentiableAt_add hα hg

/-- Lemma `lem:sum` (binary case): the sum of functions precisely `C^{0,\alpha₁}` and
`C^{0,\alpha₂}` at `x₀` relative to `I` with `α₁ < α₂` is precisely `C^{0,\alpha₁}`. -/
theorem isPreciselyHolderAt_add {α₁ α₂ : ℝ} {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} {x₀ : ℝ}
    (hα : α₁ < α₂) (hf₁ : IsPreciselyHolderAt α₁ I f₁ x₀)
    (hf₂ : IsPreciselyHolderAt α₂ I f₂ x₀) :
    IsPreciselyHolderAt α₁ I (fun x ↦ f₁ x + f₂ x) x₀ :=
  hf₁.add hα hf₂

/-- Lemma `lem:sum` (finite sum): a finite nonempty sum of functions precisely `C^{0,\alpha j}`
at `x₀` relative to `I` with pairwise distinct exponents `α j` is precisely `C^{0,\min α}`. -/
theorem isPreciselyHolderAt_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {α : ι → ℝ} (hα : (s : Set ι).Pairwise (fun i j ↦ α i ≠ α j))
    {I : Set ℝ} {f : ι → ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ j ∈ s, IsPreciselyHolderAt (α j) I (f j) x₀) :
    IsPreciselyHolderAt (s.inf' hs α) I (fun x ↦ ∑ j ∈ s, f j x) x₀ :=
  Real.IsPreciselyHolderAt.sum hs hα hf

end PerturbationAndSum

section Composition

/-- Lemma `lem:fou` part (a): if `u` is `C^1` on `J` with `x₀ ∈ interior J`, maps `J` into `I`,
and satisfies `deriv u x₀ ≠ 0`, and if `f` is precisely `C^{0,\alpha}` at `u x₀` relative to `I`,
then `f ∘ u` is precisely `C^{0,\alpha}` at `x₀` relative to `J`. -/
theorem isPreciselyHolderAt_comp_of_deriv_ne_zero {α : ℝ} {I J : Set ℝ} {f u : ℝ → ℝ}
    {x₀ : ℝ} (hf : IsPreciselyHolderAt α I f (u x₀)) (hx₀ : x₀ ∈ interior J)
    (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J) (hderiv : deriv u x₀ ≠ 0) :
    IsPreciselyHolderAt α J (f ∘ u) x₀ :=
  hf.comp_of_deriv_ne_zero hx₀ hmaps hu hderiv

/-- Lemma `lem:fou` part (b) (`HasDerivAt`): if `u` is `C^{1,\gamma}` on `J` with
`x₀ ∈ interior J`, `MapsTo u J I`, `deriv u x₀ = 0`, and `f` is precisely `C^{0,\alpha}` at
`u x₀` relative to `I` with `1 / (1 + γ) < α`, then `HasDerivAt (f ∘ u) 0 x₀`. -/
theorem hasDerivAt_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    HasDerivAt (f ∘ u) 0 x₀ :=
  Real.hasDerivAt_comp_of_deriv_eq_zero hx₀ hmaps hu hγ hα hhold hf hderiv

/-- Lemma `lem:fou` part (b) (`DifferentiableAt`): under the hypotheses of
`hasDerivAt_comp_of_deriv_eq_zero`, `f ∘ u` is differentiable at `x₀`. -/
theorem differentiableAt_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    DifferentiableAt ℝ (f ∘ u) x₀ :=
  Real.differentiableAt_comp_of_deriv_eq_zero hx₀ hmaps hu hγ hα hhold hf hderiv

/-- Lemma `lem:fou` part (b) (`deriv`): under the hypotheses of
`hasDerivAt_comp_of_deriv_eq_zero`, `deriv (f ∘ u) x₀ = 0`. -/
theorem deriv_comp_of_deriv_eq_zero {I J : Set ℝ} {u f : ℝ → ℝ} {α γ x₀ : ℝ}
    (hx₀ : x₀ ∈ interior J) (hmaps : MapsTo u J I) (hu : ContDiffOn ℝ 1 u J)
    (hγ : γ ∈ Ioc 0 1) (hα : 1 / (1 + γ) < α)
    (hhold : ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ x ∈ J, ∀ y ∈ J, |derivWithin u J x - derivWithin u J y| ≤ ρ * |x - y| ^ γ)
    (hf : IsPreciselyHolderAt α I f (u x₀)) (hderiv : deriv u x₀ = 0) :
    deriv (f ∘ u) x₀ = 0 :=
  Real.deriv_comp_of_deriv_eq_zero hx₀ hmaps hu hγ hα hhold hf hderiv

end Composition

section MainExample

/-- Theorem `thm:main_example` (continuity, pointwise): a separated coordinate sum
`x ↦ ∑ j, f j (x j)` is continuous when each `f j` is pointwise precisely `C^{0,\alpha j}`
everywhere on `ℝ`. -/
theorem continuous_sum_of_isPreciselyHolderAt {d : ℕ} {α : Fin d → ℝ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j : Fin d, ∀ y : ℝ, IsPreciselyHolderAt (α j) univ (f j) y) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) :=
  EuclideanSpace.continuous_sum_of_isPreciselyHolderAt hf

/-- Theorem `thm:main_example` (continuity, global): a separated coordinate sum
`x ↦ ∑ j, f j (x j)` is continuous when each `f j` is globally precisely `C^{0,\alpha j}`. -/
theorem continuous_sum_of_isPreciselyHolder {d : ℕ} {α : Fin d → ℝ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j : Fin d, IsPreciselyHolder (α j) (f j)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) :=
  EuclideanSpace.continuous_sum_of_isPreciselyHolder hf

/-- Theorem `thm:main_example` (precise Hölder along `C^{1,\gamma}` test curves, pointwise):
for distinct `α j ∈ (1 / (1 + γ), 1)` and pointwise precisely `C^{0,\alpha j}` functions `f j`,
`(fun x ↦ ∑ j, f j (x j)) ∘ c` is precisely `C^{0,\alpha j}` at `s₀ ∈ Ioo a b` for some `j`. -/
theorem isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, ∀ y : ℝ, IsPreciselyHolderAt (α j) univ (f j) y)
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ∃ j : Fin d, IsPreciselyHolderAt (α j) (Icc a b)
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  EuclideanSpace.isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn hγ hα_inj hα_mem hf hc hs₀

/-- Theorem `thm:main_example` (precise Hölder along `C^{1,\gamma}` test curves, global):
variant of `isPreciselyHolderAt_sum_comp_of_isTestCurveWithOn` for globally precisely
`C^{0,\alpha j}` coordinate functions. -/
theorem isPreciselyHolderAt_sum_comp_of_isPreciselyHolder {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, IsPreciselyHolder (α j) (f j))
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ∃ j : Fin d, IsPreciselyHolderAt (α j) (Icc a b)
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  EuclideanSpace.isPreciselyHolderAt_sum_comp_of_isPreciselyHolder hγ hα_inj hα_mem hf hc hs₀

/-- Theorem `thm:main_example` (nowhere differentiability along `C^{1,\gamma}` test curves,
pointwise): for distinct `α j ∈ (1 / (1 + γ), 1)` and pointwise precisely `C^{0,\alpha j}`
functions `f j`, `(fun x ↦ ∑ j, f j (x j)) ∘ c` is nowhere differentiable on `(a, b)`. -/
theorem not_differentiableAt_sum_comp_of_isTestCurveWithOn {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, ∀ y : ℝ, IsPreciselyHolderAt (α j) univ (f j) y)
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  EuclideanSpace.not_differentiableAt_sum_comp_of_isTestCurveWithOn hγ hα_inj hα_mem hf hc hs₀

/-- Theorem `thm:main_example` (nowhere differentiability along `C^{1,\gamma}` test curves,
global): variant of `not_differentiableAt_sum_comp_of_isTestCurveWithOn` for globally precisely
`C^{0,\alpha j}` coordinate functions. -/
theorem not_differentiableAt_sum_comp_of_isPreciselyHolder {d : ℕ} {γ : ℝ} {α : Fin d → ℝ}
    {f : Fin d → ℝ → ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα_inj : Function.Injective α)
    (hα_mem : ∀ j : Fin d, α j ∈ Ioo (1 / (1 + γ)) 1)
    (hf : ∀ j : Fin d, IsPreciselyHolder (α j) (f j))
    {a b : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsTestCurveWithOn γ a b c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    ¬ DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, f j (x j)) ∘ c) s₀ :=
  EuclideanSpace.not_differentiableAt_sum_comp_of_isPreciselyHolder hγ hα_inj hα_mem hf hc hs₀

end MainExample

end Papers.arxiv_2510_13061
