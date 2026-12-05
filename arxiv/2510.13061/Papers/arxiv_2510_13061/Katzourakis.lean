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

public import PaperLib.Analysis.Holder.KatzourakisSawtooth
public import Papers.arxiv_2510_13061.Defs

/-!
# Katzourakis' Precisely `C^{0,\alpha}` Auxiliary Functions

Paper-scoped recalls of Section 5 (Appendix: Katzourakis' example) and Section 2 Theorem
`thm:strict_fcn` of Maria Girardi and Ralph Howard, *Continuous nowhere differentiable
multivariate functions* (`arXiv:2510.13061`), instantiated from
`PaperLib.Analysis.Holder.KatzourakisSawtooth`.

All declarations in this module live in `namespace Papers.arxiv_2510_13061` and are proved
using only standard Lean axioms.

## Main declarations

- **Sawtooth function**:
  `Papers.arxiv_2510_13061.evenIntSet`,
  `Papers.arxiv_2510_13061.katzourakisSawtooth`,
  `Papers.arxiv_2510_13061.katzourakisSawtooth_nonneg`,
  `Papers.arxiv_2510_13061.katzourakisSawtooth_le_one`,
  `Papers.arxiv_2510_13061.katzourakisSawtooth_neg`,
  `Papers.arxiv_2510_13061.katzourakisSawtooth_periodic`,
  `Papers.arxiv_2510_13061.abs_sub_katzourakisSawtooth_le`,
  `Papers.arxiv_2510_13061.continuous_katzourakisSawtooth`.
- **Katzourakis sawtooth series**:
  `Papers.arxiv_2510_13061.katzourakisSeries`,
  `Papers.arxiv_2510_13061.summable_katzourakisSeries`,
  `Papers.arxiv_2510_13061.continuous_katzourakisSeries`,
  `Papers.arxiv_2510_13061.katzourakisSeries_neg`,
  `Papers.arxiv_2510_13061.katzourakisSeries_periodic`,
  `Papers.arxiv_2510_13061.abs_katzourakisSeries_le`.
- **Oscillation, Hölder regularity, and non-improvability**:
  `Papers.arxiv_2510_13061.abs_sub_le_two_mul_of_mem_Icc`,
  `Papers.arxiv_2510_13061.katzourakisSeries_holder`,
  `Papers.arxiv_2510_13061.holderWith_katzourakisSeries`,
  `Papers.arxiv_2510_13061.exists_katzourakisSeries_holder`,
  `Papers.arxiv_2510_13061.katzourakisSeries_dyadic_sub_ge`,
  `Papers.arxiv_2510_13061.limsup_katzourakisSeries_eq_top`.
- **Main existence theorems**:
  `Papers.arxiv_2510_13061.isPreciselyHolder_katzourakisSeries`,
  `Papers.arxiv_2510_13061.exists_isPreciselyHolder_even_periodic_bounded`.

## Source correspondence

- Appendix, `eq:phi_lip`: `evenIntSet`, `katzourakisSawtooth`, `katzourakisSawtooth_nonneg`,
  `katzourakisSawtooth_le_one`, `katzourakisSawtooth_neg`, `katzourakisSawtooth_periodic`,
  `abs_sub_katzourakisSawtooth_le`, `continuous_katzourakisSawtooth`.
- Appendix, `eq:Phi_def`: `katzourakisSeries`, `summable_katzourakisSeries`,
  `continuous_katzourakisSeries`, `katzourakisSeries_neg`, `katzourakisSeries_periodic`,
  `abs_katzourakisSeries_le`.
- Appendix, Lemma `lem:a<x<b`: `abs_sub_le_two_mul_of_mem_Icc`.
- Appendix, Proposition `prop:C-alpha`: `katzourakisSeries_holder`,
  `holderWith_katzourakisSeries`, `exists_katzourakisSeries_holder`.
- Appendix, Proposition `prop:sup=infty` and `eq:Phi-diff-lower`:
  `katzourakisSeries_dyadic_sub_ge`, `limsup_katzourakisSeries_eq_top`.
- Appendix, Theorem `thm:Kat`: `isPreciselyHolder_katzourakisSeries`.
- Section 2, Theorem `thm:strict_fcn`: `exists_isPreciselyHolder_even_periodic_bounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13061

open Filter Set Topology
open scoped ENNReal NNReal

section Definitions

/-- The set `2ℤ ⊆ ℝ` of even integers (`Real.evenIntSet`). -/
abbrev evenIntSet := Real.evenIntSet

/-- Katzourakis' sawtooth function `φ(x) = dist(x, 2ℤ)` (`Real.katzourakisSawtooth`). -/
noncomputable abbrev katzourakisSawtooth := Real.katzourakisSawtooth

/-- Katzourakis' lacunary sawtooth series `Φ(x) = ∑_{k=0}^∞ b^{-kα} φ(b^k x)`
(`Real.katzourakisSeries`). -/
noncomputable abbrev katzourakisSeries := Real.katzourakisSeries

end Definitions

section SawtoothAndSeries

/-- `katzourakisSawtooth x` is everywhere nonnegative. -/
theorem katzourakisSawtooth_nonneg (x : ℝ) : 0 ≤ katzourakisSawtooth x :=
  Real.katzourakisSawtooth_nonneg x

/-- `katzourakisSawtooth x` is bounded above by `1`. -/
theorem katzourakisSawtooth_le_one (x : ℝ) : katzourakisSawtooth x ≤ 1 :=
  Real.katzourakisSawtooth_le_one x

/-- `katzourakisSawtooth` is even: `φ(-x) = φ(x)`. -/
theorem katzourakisSawtooth_neg (x : ℝ) : katzourakisSawtooth (-x) = katzourakisSawtooth x :=
  Real.katzourakisSawtooth_neg x

/-- `katzourakisSawtooth` is `2`-periodic. -/
theorem katzourakisSawtooth_periodic : Function.Periodic katzourakisSawtooth 2 :=
  Real.katzourakisSawtooth_periodic

/-- `|φ(x) - φ(y)| ≤ |x - y|` for all `x, y : ℝ`. -/
theorem abs_sub_katzourakisSawtooth_le (x y : ℝ) :
    |katzourakisSawtooth x - katzourakisSawtooth y| ≤ |x - y| :=
  Real.abs_sub_katzourakisSawtooth_le x y

/-- `katzourakisSawtooth` is continuous on `ℝ`. -/
theorem continuous_katzourakisSawtooth : Continuous katzourakisSawtooth :=
  Real.continuous_katzourakisSawtooth

/-- The defining series of `katzourakisSeries` is summable whenever `0 < α` and `2 ≤ b`. -/
theorem summable_katzourakisSeries {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) (x : ℝ) :
    Summable (fun k : ℕ ↦ (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x)) :=
  Real.summable_katzourakisSeries hα hb x

/-- `katzourakisSeries α b` is continuous on `ℝ` whenever `0 < α` and `2 ≤ b`. -/
theorem continuous_katzourakisSeries {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) :
    Continuous (katzourakisSeries α b) :=
  Real.continuous_katzourakisSeries hα hb

/-- `katzourakisSeries α b` is even: `Φ(-x) = Φ(x)`. -/
theorem katzourakisSeries_neg (α : ℝ) (b : ℕ) (x : ℝ) :
    katzourakisSeries α b (-x) = katzourakisSeries α b x :=
  Real.katzourakisSeries_neg α b x

/-- `katzourakisSeries α b` is `2`-periodic. -/
theorem katzourakisSeries_periodic (α : ℝ) (b : ℕ) :
    Function.Periodic (katzourakisSeries α b) 2 :=
  Real.katzourakisSeries_periodic α b

/-- Explicit uniform upper bound `|Φ(x)| ≤ (1 - b^{-α})⁻¹` when `0 < α` and `2 ≤ b`. -/
theorem abs_katzourakisSeries_le {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) (x : ℝ) :
    |katzourakisSeries α b x| ≤ (1 - (b : ℝ) ^ (-α))⁻¹ :=
  Real.abs_katzourakisSeries_le hα hb x

end SawtoothAndSeries

section AppendixAndSectionTwo

/-- Appendix Lemma `lem:a<x<b`: interval oscillation bound from pointwise `β`-Hölder control at an
interior point `x ∈ [x₀, x₁]`. -/
theorem abs_sub_le_two_mul_of_mem_Icc {f : ℝ → ℝ} {x x₀ x₁ C β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ y : ℝ, |f x - f y| ≤ C * |x - y| ^ β) (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁) :
    |f x₁ - f x₀| ≤ 2 * C * |x₁ - x₀| ^ β :=
  Real.abs_sub_le_two_mul_of_mem_Icc hβ h hx₀ hx₁

/-- Appendix Proposition `prop:C-alpha`: global `α`-Hölder continuity of `katzourakisSeries α b`
with explicit constant `C_α = b^{1-α} / (1 - b^{-(1-α)}) + b^{-α} / (1 - b^{-α})`. -/
theorem katzourakisSeries_holder {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 2 ≤ b)
    (x y : ℝ) :
    |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
        (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * |x - y| ^ α :=
  Real.katzourakisSeries_holder hα0 hα1 hb x y

/-- Bundled `HolderWith` form of `katzourakisSeries_holder`. -/
theorem holderWith_katzourakisSeries {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 2 ≤ b) :
    HolderWith
      (((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
        (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))).toNNReal)
      α.toNNReal (katzourakisSeries α b) :=
  Real.holderWith_katzourakisSeries hα0 hα1 hb

/-- Existence of a positive `α`-Hölder constant for `katzourakisSeries α b` when `0 < α < 1` and
`2 ≤ b`. -/
theorem exists_katzourakisSeries_holder {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      C * |x - y| ^ α :=
  Real.exists_katzourakisSeries_holder hα0 hα1 hb

/-- Appendix `eq:Phi-diff-lower`: dyadic-step lower bound on `katzourakisSeries α b` for even
positive `b`. -/
theorem katzourakisSeries_dyadic_sub_ge {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (m j : ℕ) :
    (1 - 1 / ((b : ℝ) ^ (1 - α) - 1)) * (b : ℝ) ^ (-α * (m : ℝ)) ≤
      |katzourakisSeries α b ((b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1)) -
        katzourakisSeries α b ((b : ℝ) ^ (-(m : ℤ)) * (j : ℝ))| :=
  Real.katzourakisSeries_dyadic_sub_ge hα0 hα1 hb hbpos m j

/-- Appendix Proposition `prop:sup=infty`: non-improvability of the Hölder exponent `α` for
`katzourakisSeries α b` when `0 < α < 1`, `b` is even and positive, and `2 < b^{1 - α}`. -/
theorem limsup_katzourakisSeries_eq_top {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (hbpow : 2 < (b : ℝ) ^ (1 - α)) {β : ℝ} (hβ : α < β)
    (x : ℝ) :
    Filter.limsup
      (fun y ↦ ENNReal.ofReal (|katzourakisSeries α b x - katzourakisSeries α b y| /
        |x - y| ^ β))
      (𝓝[≠] x) = ⊤ :=
  Real.limsup_katzourakisSeries_eq_top hα0 hα1 hb hbpos hbpow hβ x

/-- Appendix Theorem `thm:Kat`: `katzourakisSeries α b` is globally precisely `C^{0,\alpha}`
whenever `0 < α < 1`, `b` is even and positive, and `2 < b^{1 - α}`. -/
theorem isPreciselyHolder_katzourakisSeries {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (hbpow : 2 < (b : ℝ) ^ (1 - α)) :
    IsPreciselyHolder α (katzourakisSeries α b) :=
  Real.isPreciselyHolder_katzourakisSeries hα0 hα1 hb hbpos hbpow

/-- Section 2 Theorem `thm:strict_fcn`: for every `α ∈ (0, 1)`, there exists a globally precisely
`C^{0,\alpha}` function `f : ℝ → ℝ` that is even, `2`-periodic, and bounded. -/
theorem exists_isPreciselyHolder_even_periodic_bounded {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ f : ℝ → ℝ, IsPreciselyHolder α f ∧ (∀ x, f (-x) = f x) ∧
      Function.Periodic f 2 ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M :=
  Real.exists_isPreciselyHolder_even_periodic_bounded hα0 hα1

end AppendixAndSectionTwo

end Papers.arxiv_2510_13061
