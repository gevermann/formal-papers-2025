module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2509_09568.LorentzInvariants
public import Papers.arxiv_2509_09568.Metrics
public import Papers.arxiv_2509_09568.PhaseSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generalized Snyder-Poisson Algebras and the Canonical Phase-Space Ansatz

This module formalizes the generalized Snyder-Poisson algebra bracket predicates (Snyder-de Sitter,
Snyder, projective de Sitter, and Yang Poisson algebras), the canonical phase-space ansatz
`x_μ = a(u, v, z) ȳ_μ + b(u, v, z) ξ̄_μ` and `p_μ = c(u, v, z) ȳ_μ + d(u, v, z) ξ̄_μ`, its Cramer
inversion formulas, the master Poisson bracket identities `{x_μ, x_ν}`, `{p_μ, p_ν}`, and
`{x_μ, p_ν}`, the master PDE-algebraic system on `(a, b, c, d)`, and the coordinate maps for the
`z`-linear, `v`-dependent, and `u`-dependent canonical realizations from Sections 1 and 2 of
`arXiv:2509.09568v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_09568.IsSnyderDeSitterBrackets`,
  `Papers.arxiv_2509_09568.IsSnyderBrackets`,
  `Papers.arxiv_2509_09568.IsDeSitterBrackets`,
  `Papers.arxiv_2509_09568.IsYangBrackets`: Poisson bracket algebra predicates for the
  Snyder-de Sitter, Snyder, projective de Sitter, and Yang models.
- `Papers.arxiv_2509_09568.ansatzX`, `Papers.arxiv_2509_09568.ansatzP`: canonical phase-space
  ansatz `x_μ = a ȳ_μ + b ξ̄_μ` and `p_μ = c ȳ_μ + d ξ̄_μ`, Cramer inverses, and `M_{μν}`
  determinant identities.
- `Papers.arxiv_2509_09568.canonicalBracket_lorentzGen_ansatzX`,
  `Papers.arxiv_2509_09568.canonicalBracket_lorentzGen_ansatzP`,
  `Papers.arxiv_2509_09568.canonicalBracket_ansatzX_ansatzP`,
  `Papers.arxiv_2509_09568.canonicalBracket_ansatzX_ansatzX`,
  `Papers.arxiv_2509_09568.canonicalBracket_ansatzP_ansatzP`: Lorentz vector transformation laws
  and master Poisson bracket expansions.
- `AreAnsatzCoefficients`: the master PDE-algebraic equations– on `(a, b, c, d)` and induced
  `{x_μ, x_ν}` and `{p_μ, p_ν}`
  brackets.
- `Papers.arxiv_2509_09568.zLin1XCon`, `Papers.arxiv_2509_09568.zLin1X`,
  `Papers.arxiv_2509_09568.zLin1P`, `Papers.arxiv_2509_09568.zLin1InvY`,
  `Papers.arxiv_2509_09568.zLin1InvXi`, `Papers.arxiv_2509_09568.zLin2XCon`,
  `Papers.arxiv_2509_09568.zLin2X`, `Papers.arxiv_2509_09568.zLin2PCon`,
  `Papers.arxiv_2509_09568.zLin2P`, `Papers.arxiv_2509_09568.zLin2InvY`,
  `Papers.arxiv_2509_09568.zLin2InvXi`, `Papers.arxiv_2509_09568.vDepX`,
  `Papers.arxiv_2509_09568.vDepXCon`, `Papers.arxiv_2509_09568.vDepP`,
  `Papers.arxiv_2509_09568.vDepPCon`, `Papers.arxiv_2509_09568.vDepInvY`,
  `Papers.arxiv_2509_09568.vDepInvYCon`, `Papers.arxiv_2509_09568.vDepInvXi`,
  `Papers.arxiv_2509_09568.uDepX`, `Papers.arxiv_2509_09568.uDepXCon`,
  `Papers.arxiv_2509_09568.uDepP`, `Papers.arxiv_2509_09568.uDepInvY`,
  `Papers.arxiv_2509_09568.uDepInvXi`: shared forward and inverse coordinate maps for the four
  elementary Snyder-de Sitter realizations.

## Source correspondence

- Section 1, Eqs.,,, (lines 549–568),
  and Section 3, Eq. (line 1001): `IsYangBrackets`, `IsSnyderDeSitterBrackets`,
  `IsSnyderBrackets`, `IsDeSitterBrackets`, `isSnyderBrackets_iff_sds_zero`,
  `isDeSitterBrackets_iff_sds_zero`.
- Section 2, Eqs.– and (2.6)–(2.7) (lines 602–614): `ansatzX`,
  `ansatzP`, `ansatz_inv_coordYCov`, `ansatz_inv_coordXi`, `lorentzGen_eq_ansatz_div`,
  `lorentzGen_eq_ansatz_of_det_one`.
- Section 2, Eqs. (2.8)–(2.11) and (lines 618–635):
  `canonicalBracket_ansatzX_ansatzX`, `canonicalBracket_ansatzP_ansatzP`,
  `canonicalBracket_ansatzX_ansatzP`.
- Section 2, Eqs.– (lines 650–655): `AreAnsatzCoefficients`,
  `AreAnsatzCoefficients.canonicalBracket_ansatzX_ansatzX`,
  `AreAnsatzCoefficients.canonicalBracket_ansatzP_ansatzP`.
- Section 2.1–2.3, Eqs.–,–,–, and lines 828–829: realization coordinate
  maps.

## Formalization Notes

- In Section 1, Eq. (`\label{h}`, line 553), the printed first relation `{x_μ, x_ν} = η_{μν} h` is
  a typographical error for `{x_μ, p_ν} = η_{μν} h` (as confirmed by Section 2.5, line 919,
  `{x_μ, p_ν} = η_{μν} a d` with `h = a d`, and Eq. `\label{gS}`, `{x_μ, x_ν} = β^2 M_{μν}`).
  `IsYangBrackets` encodes the repaired mixed bracket `{x_μ, p_ν} = η_{μν} h`; the disproof of the
  literal printed identity is proved in `Papers.arxiv_2509_09568.Errata`.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace

/-! ### 1. Generalized Snyder-Poisson Algebra Predicates -/

section AlgebraPredicates

variable {ι : Type*}

/-- Predicate stating that covariant coordinate functions `x, p : ι → PhaseSpace ι → ℝ` satisfy the
Snyder-de Sitter (SdS) Poisson algebra at a point `w : PhaseSpace ι`:
`{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)`, `{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)`, and
`{x_μ, p_ν} = η_{μν} + β^2 p_μ p_ν + α^2 x_μ x_ν + 2 α β p_μ x_ν`. -/
structure IsSnyderDeSitterBrackets [Fintype ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (w : PhaseSpace ι) : Prop where
  /-- Position-position bracket `{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)`. -/
  xx : ∀ μ ν, canonicalBracket (x μ) (x ν) w = β ^ 2 * (x μ w * p ν w - x ν w * p μ w)
  /-- Momentum-momentum bracket `{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)`. -/
  pp : ∀ μ ν, canonicalBracket (p μ) (p ν) w = α ^ 2 * (x μ w * p ν w - x ν w * p μ w)
  /-- Mixed position-momentum bracket
  `{x_μ, p_ν} = η_{μν} + β^2 p_μ p_ν + α^2 x_μ x_ν + 2 α β p_μ x_ν`. -/
  xp : ∀ μ ν, canonicalBracket (x μ) (p ν) w =
    η μ ν + β ^ 2 * p μ w * p ν w + α ^ 2 * x μ w * x ν w + 2 * α * β * p μ w * x ν w

/-- Predicate stating that `x, p : ι → PhaseSpace ι → ℝ` satisfy the flat Snyder Poisson algebra
at `w : PhaseSpace ι`: `{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)`,
`{x_μ, p_ν} = η_{μν} + β^2 p_μ p_ν`, and `{p_μ, p_ν} = 0`. -/
structure IsSnyderBrackets [Fintype ι] (η : Matrix ι ι ℝ) (β : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (w : PhaseSpace ι) : Prop where
  /-- Position-position bracket `{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)`. -/
  xx : ∀ μ ν, canonicalBracket (x μ) (x ν) w = β ^ 2 * (x μ w * p ν w - x ν w * p μ w)
  /-- Momentum-momentum bracket `{p_μ, p_ν} = 0`. -/
  pp : ∀ μ ν, canonicalBracket (p μ) (p ν) w = 0
  /-- Mixed position-momentum bracket `{x_μ, p_ν} = η_{μν} + β^2 p_μ p_ν`. -/
  xp : ∀ μ ν, canonicalBracket (x μ) (p ν) w = η μ ν + β ^ 2 * p μ w * p ν w

/-- Predicate stating that `x, p : ι → PhaseSpace ι → ℝ` satisfy the commutative projective
de Sitter Poisson algebra at `w : PhaseSpace ι`: `{x_μ, x_ν} = 0`,
`{x_μ, p_ν} = η_{μν} + α^2 x_μ x_ν`, and `{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)`. -/
structure IsDeSitterBrackets [Fintype ι] (η : Matrix ι ι ℝ) (α : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (w : PhaseSpace ι) : Prop where
  /-- Commuting position coordinates `{x_μ, x_ν} = 0`. -/
  xx : ∀ μ ν, canonicalBracket (x μ) (x ν) w = 0
  /-- Momentum-momentum bracket `{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)`. -/
  pp : ∀ μ ν, canonicalBracket (p μ) (p ν) w = α ^ 2 * (x μ w * p ν w - x ν w * p μ w)
  /-- Mixed position-momentum bracket `{x_μ, p_ν} = η_{μν} + α^2 x_μ x_ν`. -/
  xp : ∀ μ ν, canonicalBracket (x μ) (p ν) w = η μ ν + α ^ 2 * x μ w * x ν w

/-- Predicate stating that `(x, p, M, h)` satisfy the Yang Poisson algebra (`\label{M1}`, and
repaired `\label{h}`) at `w : PhaseSpace ι`. -/
structure IsYangBrackets [Fintype ι] (η : Matrix ι ι ℝ) (α β : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (M : ι → ι → PhaseSpace ι → ℝ)
    (h : PhaseSpace ι → ℝ) (w : PhaseSpace ι) : Prop where
  /-- Lorentz algebra bracket `{M_{μν}, M_{ρσ}}`. -/
  MM : ∀ μ ν ρ σ, canonicalBracket (M μ ν) (M ρ σ) w =
    η μ ρ * M ν σ w - η μ σ * M ν ρ w - η ν ρ * M μ σ w + η ν σ * M μ ρ w
  /-- Vector action `{M_{μν}, x_ρ} = η_{μρ} x_ν - η_{νρ} x_μ`. -/
  Mx : ∀ μ ν ρ, canonicalBracket (M μ ν) (x ρ) w = η μ ρ * x ν w - η ν ρ * x μ w
  /-- Vector action `{M_{μν}, p_ρ} = η_{μρ} p_ν - η_{νρ} p_μ`. -/
  Mp : ∀ μ ν ρ, canonicalBracket (M μ ν) (p ρ) w = η μ ρ * p ν w - η ν ρ * p μ w
  /-- Position-position bracket `{x_μ, x_ν} = β^2 M_{μν}`. -/
  xx : ∀ μ ν, canonicalBracket (x μ) (x ν) w = β ^ 2 * M μ ν w
  /-- Momentum-momentum bracket `{p_μ, p_ν} = α^2 M_{μν}`. -/
  pp : ∀ μ ν, canonicalBracket (p μ) (p ν) w = α ^ 2 * M μ ν w
  /-- Repaired mixed bracket `{x_μ, p_ν} = η_{μν} h`. -/
  xp : ∀ μ ν, canonicalBracket (x μ) (p ν) w = η μ ν * h w
  /-- Bracket `{h, x_μ} = β^2 p_μ`. -/
  hx : ∀ μ, canonicalBracket h (x μ) w = β ^ 2 * p μ w
  /-- Bracket `{h, p_μ} = -α^2 x_μ`. -/
  hp : ∀ μ, canonicalBracket h (p μ) w = -α ^ 2 * x μ w
  /-- Lorentz invariance `{h, M_{μν}} = 0`. -/
  hM : ∀ μ ν, canonicalBracket h (M μ ν) w = 0

/-- In the flat limit `α = 0`, `IsSnyderDeSitterBrackets` coincides with `IsSnyderBrackets`. -/
@[simp] theorem isSnyderBrackets_iff_sds_zero [Fintype ι] (η : Matrix ι ι ℝ) (β : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    IsSnyderBrackets η β x p w ↔ IsSnyderDeSitterBrackets η 0 β x p w := by
  constructor
  · rintro ⟨hxx, hpp, hxp⟩
    exact ⟨hxx, fun μ ν ↦ by simp [hpp μ ν], fun μ ν ↦ by simpa using hxp μ ν⟩
  · rintro ⟨hxx, hpp, hxp⟩
    exact ⟨hxx, fun μ ν ↦ by simpa using hpp μ ν, fun μ ν ↦ by simpa using hxp μ ν⟩

/-- In the commutative limit `β = 0`, `IsSnyderDeSitterBrackets` coincides with
`IsDeSitterBrackets`. -/
@[simp] theorem isDeSitterBrackets_iff_sds_zero [Fintype ι] (η : Matrix ι ι ℝ) (α : ℝ)
    (x p : ι → PhaseSpace ι → ℝ) (w : PhaseSpace ι) :
    IsDeSitterBrackets η α x p w ↔ IsSnyderDeSitterBrackets η α 0 x p w := by
  constructor
  · rintro ⟨hxx, hpp, hxp⟩
    exact ⟨fun μ ν ↦ by simp [hxx μ ν], hpp, fun μ ν ↦ by simpa using hxp μ ν⟩
  · rintro ⟨hxx, hpp, hxp⟩
    exact ⟨fun μ ν ↦ by simpa using hxx μ ν, hpp, fun μ ν ↦ by simpa using hxp μ ν⟩

end AlgebraPredicates

/-! ### 2. Canonical Phase-Space Ansatz and Master System -/

section CanonicalAnsatz

variable {ι : Type*} [Fintype ι]

/-- Canonical phase-space ansatz for the covariant noncommutative position coordinate:
`x_μ(w) = a(w) ȳ_μ(w) + b(w) ξ̄_μ(w)`. -/
def ansatzX (η : Matrix ι ι ℝ) (a b : PhaseSpace ι → ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  a w * coordYCov η μ w + b w * coordXi μ w

theorem ansatzX_def (η : Matrix ι ι ℝ) (a b : PhaseSpace ι → ℝ) (μ : ι) :
    ansatzX η a b μ = fun w : PhaseSpace ι ↦ a w * coordYCov η μ w + b w * coordXi μ w :=
  funext fun w ↦ by rw [ansatzX]

@[simp, grind =]
theorem ansatzX_apply (η : Matrix ι ι ℝ) (a b : PhaseSpace ι → ℝ) (μ : ι) (w : PhaseSpace ι) :
    ansatzX η a b μ w = a w * coordYCov η μ w + b w * coordXi μ w := by
  rw [ansatzX_def]

/-- Canonical phase-space ansatz for the covariant momentum coordinate:
`p_μ(w) = c(w) ȳ_μ(w) + d(w) ξ̄_μ(w)`. -/
def ansatzP (η : Matrix ι ι ℝ) (c d : PhaseSpace ι → ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  c w * coordYCov η μ w + d w * coordXi μ w

theorem ansatzP_def (η : Matrix ι ι ℝ) (c d : PhaseSpace ι → ℝ) (μ : ι) :
    ansatzP η c d μ = fun w : PhaseSpace ι ↦ c w * coordYCov η μ w + d w * coordXi μ w :=
  funext fun w ↦ by rw [ansatzP]

@[simp, grind =]
theorem ansatzP_apply (η : Matrix ι ι ℝ) (c d : PhaseSpace ι → ℝ) (μ : ι) (w : PhaseSpace ι) :
    ansatzP η c d μ w = c w * coordYCov η μ w + d w * coordXi μ w := by
  rw [ansatzP_def]

/-- Differentiability of `ansatzX` at `w` when `a` and `b` are differentiable at `w`. -/
theorem differentiableAt_ansatzX (η : Matrix ι ι ℝ) {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (ha : DifferentiableAt ℝ a w) (hb : DifferentiableAt ℝ b w) (μ : ι) :
    DifferentiableAt ℝ (ansatzX η a b μ) w := by
  rw [ansatzX_def]
  exact (ha.fun_mul (differentiableAt_coordYCov η μ w)).add
    (hb.fun_mul (differentiableAt_coordXi μ w))

/-- Differentiability of `ansatzP` at `w` when `c` and `d` are differentiable at `w`. -/
theorem differentiableAt_ansatzP (η : Matrix ι ι ℝ) {c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hc : DifferentiableAt ℝ c w) (hd : DifferentiableAt ℝ d w) (μ : ι) :
    DifferentiableAt ℝ (ansatzP η c d μ) w :=
  differentiableAt_ansatzX η hc hd μ

/-- Cramer inverse formula expressing `ȳ_μ` in terms of `x_μ = ansatzX η a b μ` and
`p_μ = ansatzP η c d μ` when `a(w) d(w) - b(w) c(w) ≠ 0`. -/
theorem ansatz_inv_coordYCov (η : Matrix ι ι ℝ) (a b c d : PhaseSpace ι → ℝ)
    (μ : ι) (w : PhaseSpace ι) (hdet : a w * d w - b w * c w ≠ 0) :
    coordYCov η μ w =
      (d w * ansatzX η a b μ w - b w * ansatzP η c d μ w) / (a w * d w - b w * c w) := by
  rw [eq_div_iff hdet]; simp only [ansatzX_apply, ansatzP_apply]; ring

/-- Cramer inverse formula expressing `ξ̄_μ` in terms of `x_μ = ansatzX η a b μ` and
`p_μ = ansatzP η c d μ` when `a(w) d(w) - b(w) c(w) ≠ 0`. -/
theorem ansatz_inv_coordXi (η : Matrix ι ι ℝ) (a b c d : PhaseSpace ι → ℝ)
    (μ : ι) (w : PhaseSpace ι) (hdet : a w * d w - b w * c w ≠ 0) :
    coordXi μ w =
      (a w * ansatzP η c d μ w - c w * ansatzX η a b μ w) / (a w * d w - b w * c w) := by
  rw [eq_div_iff hdet]; simp only [ansatzX_apply, ansatzP_apply]; ring

/-- Determinant identity `x_μ p_ν - x_ν p_μ = (a d - b c) M_{μν}` for the canonical ansatz. -/
theorem ansatzX_mul_ansatzP_sub (η : Matrix ι ι ℝ) (a b c d : PhaseSpace ι → ℝ)
    (μ ν : ι) (w : PhaseSpace ι) :
    ansatzX η a b μ w * ansatzP η c d ν w - ansatzX η a b ν w * ansatzP η c d μ w =
      (a w * d w - b w * c w) * lorentzGen η μ ν w := by
  simp only [ansatzX_apply, ansatzP_apply, lorentzGen_apply]; ring

/-- Expression of the Lorentz generator `M_{μν} = (x_μ p_ν - x_ν p_μ) / (a d - b c)` in terms of
the canonical ansatz coordinates when `a(w) d(w) - b(w) c(w) ≠ 0`. -/
theorem lorentzGen_eq_ansatz_div (η : Matrix ι ι ℝ) (a b c d : PhaseSpace ι → ℝ)
    (μ ν : ι) (w : PhaseSpace ι) (hdet : a w * d w - b w * c w ≠ 0) :
    lorentzGen η μ ν w =
      (ansatzX η a b μ w * ansatzP η c d ν w - ansatzX η a b ν w * ansatzP η c d μ w) /
        (a w * d w - b w * c w) := by
  rw [ansatzX_mul_ansatzP_sub, mul_div_cancel_left₀ _ hdet]

/-- Under the unimodular condition `a(w) d(w) - b(w) c(w) = 1`, the Lorentz generator takes the
standard form `M_{μν} = x_μ p_ν - x_ν p_μ`. -/
theorem lorentzGen_eq_ansatz_of_det_one (η : Matrix ι ι ℝ) (a b c d : PhaseSpace ι → ℝ)
    (μ ν : ι) (w : PhaseSpace ι) (hdet : a w * d w - b w * c w = 1) :
    lorentzGen η μ ν w =
      ansatzX η a b μ w * ansatzP η c d ν w - ansatzX η a b ν w * ansatzP η c d μ w := by
  rw [ansatzX_mul_ansatzP_sub, hdet, one_mul]

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Lorentz vector transformation law `{M_{μν}, x_ρ} = η_{μρ} x_ν - η_{νρ} x_μ` for the canonical
ansatz `x_ρ = ansatzX η a b ρ` whenever `a` and `b` are functions of the Lorentz invariants. -/
theorem canonicalBracket_lorentzGen_ansatzX (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dua dva dza dub dvb dzb : ℝ}
    (ha : HasInvariantPartials η a w dua dva dza)
    (hb : HasInvariantPartials η b w dub dvb dzb) (μ ν ρ : ι) :
    canonicalBracket (lorentzGen η μ ν) (ansatzX η a b ρ) w =
      η μ ρ * ansatzX η a b ν w - η ν ρ * ansatzX η a b μ w := by
  rw [ansatzX_def η a b ρ,
    canonicalBracket_add_right _ (ha.diff.fun_mul (differentiableAt_coordYCov η ρ w))
      (hb.diff.fun_mul (differentiableAt_coordXi ρ w)),
    canonicalBracket_leibniz _ ha.diff (differentiableAt_coordYCov η ρ w),
    canonicalBracket_leibniz _ hb.diff (differentiableAt_coordXi ρ w),
    ha.canonicalBracket_lorentzGen hη, hb.canonicalBracket_lorentzGen hη,
    canonicalBracket_lorentzGen_coordYCov hη, canonicalBracket_lorentzGen_coordXi]
  simp only [ansatzX_apply]; ring

/-- Lorentz vector transformation law `{M_{μν}, p_ρ} = η_{μρ} p_ν - η_{νρ} p_μ` for the canonical
ansatz `p_ρ = ansatzP η c d ρ` whenever `c` and `d` are functions of the Lorentz invariants. -/
theorem canonicalBracket_lorentzGen_ansatzP (hη : IsMinkowskiMetric η)
    {c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {duc dvc dzc dud dvd dzd : ℝ}
    (hc : HasInvariantPartials η c w duc dvc dzc)
    (hd : HasInvariantPartials η d w dud dvd dzd) (μ ν ρ : ι) :
    canonicalBracket (lorentzGen η μ ν) (ansatzP η c d ρ) w =
      η μ ρ * ansatzP η c d ν w - η ν ρ * ansatzP η c d μ w := by
  have heq : ansatzP η c d = ansatzX η c d :=
    funext fun σ ↦ funext fun w' ↦ by simp [ansatzP_apply, ansatzX_apply]
  simp_rw [heq]
  exact canonicalBracket_lorentzGen_ansatzX hη hc hd μ ν ρ

private theorem partialY_ansatzX {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (ha : DifferentiableAt ℝ a w) (hb : DifferentiableAt ℝ b w) (ρ μ : ι) :
    partialY ρ (ansatzX η a b μ) w =
      (partialY ρ a w * coordYCov η μ w + partialY ρ b w * coordXi μ w) + a w * η μ ρ := by
  rw [ansatzX_def, partialY_add ρ (ha.fun_mul (differentiableAt_coordYCov η μ w))
      (hb.fun_mul (differentiableAt_coordXi μ w)),
    partialY_mul ρ ha (differentiableAt_coordYCov η μ w),
    partialY_mul ρ hb (differentiableAt_coordXi μ w)]
  simp only [partialY_coordYCov, partialY_coordXi, mul_zero, zero_add]; ring

private theorem partialXi_ansatzX {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (ha : DifferentiableAt ℝ a w) (hb : DifferentiableAt ℝ b w) (ρ μ : ι) :
    partialXi ρ (ansatzX η a b μ) w =
      (partialXi ρ a w * coordYCov η μ w + partialXi ρ b w * coordXi μ w) +
        b w * (if μ = ρ then 1 else 0) := by
  rw [ansatzX_def, partialXi_add ρ (ha.fun_mul (differentiableAt_coordYCov η μ w))
      (hb.fun_mul (differentiableAt_coordXi μ w)),
    partialXi_mul ρ ha (differentiableAt_coordYCov η μ w),
    partialXi_mul ρ hb (differentiableAt_coordXi μ w)]
  simp only [partialXi_coordYCov, partialXi_coordXi, mul_zero, zero_add]; ring

/-- Master mixed Poisson bracket formula `{x_μ, p_ν}` for the canonical ansatz
`x_μ = a ȳ_μ + b ξ̄_μ`, `p_ν = c ȳ_ν + d ξ̄_ν`:
`{x_μ, p_ν} = (a d - b c) η_{μν}
  + ȳ_μ ȳ_ν ({a, c} + a ∂_z c - c ∂_z a + d ∂_u a - b ∂_u c)
  + ȳ_μ ξ̄_ν ({a, d} + (a ∂_z d + d ∂_z a) - c ∂_v a - b ∂_u d)
  + ξ̄_μ ȳ_ν ({b, c} + a ∂_v c + d ∂_u b - (b ∂_z c + c ∂_z b))
  + ξ̄_μ ξ̄_ν ({b, d} + d ∂_z b - b ∂_z d + a ∂_v d - c ∂_v b)`. -/
theorem canonicalBracket_ansatzX_ansatzP (hη : IsMinkowskiMetric η)
    {a b c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd : ℝ}
    (ha : HasInvariantPartials η a w dua dva dza)
    (hb : HasInvariantPartials η b w dub dvb dzb)
    (hc : HasInvariantPartials η c w duc dvc dzc)
    (hd : HasInvariantPartials η d w dud dvd dzd) (μ ν : ι) :
    canonicalBracket (ansatzX η a b μ) (ansatzP η c d ν) w =
      (a w * d w - b w * c w) * η μ ν +
      coordYCov η μ w * coordYCov η ν w *
        (canonicalBracket a c w + a w * dzc - c w * dza + d w * dua - b w * duc) +
      coordYCov η μ w * coordXi ν w *
        (canonicalBracket a d w + (a w * dzd + d w * dza) - c w * dva - b w * dud) +
      coordXi μ w * coordYCov η ν w *
        (canonicalBracket b c w + a w * dvc + d w * dub - (b w * dzc + c w * dzb)) +
      coordXi μ w * coordXi ν w *
        (canonicalBracket b d w + d w * dzb - b w * dzd + a w * dvd - c w * dvb) := by
  have heq : ansatzP η c d ν = ansatzX η c d ν := funext fun w' ↦ by simp [ansatzP_apply]
  rw [heq, canonicalBracket_eq_sum]
  simp only [partialY_ansatzX ha.diff hb.diff, partialXi_ansatzX ha.diff hb.diff,
    partialY_ansatzX hc.diff hd.diff, partialXi_ansatzX hc.diff hd.diff]
  have hsplit : (∑ ρ,
      (((partialY ρ a w * coordYCov η μ w + partialY ρ b w * coordXi μ w) + a w * η μ ρ) *
        ((partialXi ρ c w * coordYCov η ν w + partialXi ρ d w * coordXi ν w) +
          d w * (if ν = ρ then 1 else 0)) -
      ((partialXi ρ a w * coordYCov η μ w + partialXi ρ b w * coordXi μ w) +
        b w * (if μ = ρ then 1 else 0)) *
        ((partialY ρ c w * coordYCov η ν w + partialY ρ d w * coordXi ν w) + c w * η ν ρ))) =
      coordYCov η μ w * coordYCov η ν w * canonicalBracket a c w +
      coordYCov η μ w * coordXi ν w * canonicalBracket a d w +
      coordXi μ w * coordYCov η ν w * canonicalBracket b c w +
      coordXi μ w * coordXi ν w * canonicalBracket b d w +
      (d w * coordYCov η μ w * (∑ ρ, (if ν = ρ then 1 else 0) * partialY ρ a w) +
        d w * coordXi μ w * (∑ ρ, (if ν = ρ then 1 else 0) * partialY ρ b w)) +
      (a w * coordYCov η ν w * (∑ ρ, η μ ρ * partialXi ρ c w) +
        a w * coordXi ν w * (∑ ρ, η μ ρ * partialXi ρ d w)) +
      (a w * d w * (∑ ρ, (if ν = ρ then 1 else 0) * η μ ρ) -
        b w * c w * (∑ ρ, (if μ = ρ then 1 else 0) * η ν ρ)) -
      (c w * coordYCov η μ w * (∑ ρ, η ν ρ * partialXi ρ a w) +
        c w * coordXi μ w * (∑ ρ, η ν ρ * partialXi ρ b w)) -
      (b w * coordYCov η ν w * (∑ ρ, (if μ = ρ then 1 else 0) * partialY ρ c w) +
        b w * coordXi ν w * (∑ ρ, (if μ = ρ then 1 else 0) * partialY ρ d w)) := by
    simp only [canonicalBracket_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [hsplit, hc.sum_eta_mul_partialXi hη μ, hd.sum_eta_mul_partialXi hη μ,
    ha.sum_eta_mul_partialXi hη ν, hb.sum_eta_mul_partialXi hη ν]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ha.partialY_eq, hb.partialY_eq, hc.partialY_eq, hd.partialY_eq, hη.apply_symm ν μ]
  ring

/-- Master position-position Poisson bracket identity for the canonical ansatz:
`{x_μ, x_ν} = ({a, b} + (a ∂_z b + b ∂_z a) - a ∂_v a - b ∂_u b) M_{μν}`. -/
theorem canonicalBracket_ansatzX_ansatzX (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dua dva dza dub dvb dzb : ℝ}
    (ha : HasInvariantPartials η a w dua dva dza)
    (hb : HasInvariantPartials η b w dub dvb dzb) (μ ν : ι) :
    canonicalBracket (ansatzX η a b μ) (ansatzX η a b ν) w =
      (canonicalBracket a b w + (a w * dzb + b w * dza) - a w * dva - b w * dub) *
        lorentzGen η μ ν w := by
  have heq : ansatzX η a b ν = ansatzP η a b ν := funext fun w' ↦ by simp [ansatzP_apply]
  rw [heq, canonicalBracket_ansatzX_ansatzP hη ha hb ha hb μ ν,
    canonicalBracket_self, canonicalBracket_self, canonicalBracket_symm b a, lorentzGen_apply]
  ring

/-- Master momentum-momentum Poisson bracket identity for the canonical ansatz:
`{p_μ, p_ν} = ({c, d} + (c ∂_z d + d ∂_z c) - c ∂_v c - d ∂_u d) M_{μν}`. -/
theorem canonicalBracket_ansatzP_ansatzP (hη : IsMinkowskiMetric η)
    {c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {duc dvc dzc dud dvd dzd : ℝ}
    (hc : HasInvariantPartials η c w duc dvc dzc)
    (hd : HasInvariantPartials η d w dud dvd dzd) (μ ν : ι) :
    canonicalBracket (ansatzP η c d μ) (ansatzP η c d ν) w =
      (canonicalBracket c d w + (c w * dzd + d w * dzc) - c w * dvc - d w * dud) *
        lorentzGen η μ ν w := by
  have heq1 : ansatzP η c d μ = ansatzX η c d μ := funext fun w' ↦ by simp [ansatzP_apply]
  have heq2 : ansatzP η c d ν = ansatzX η c d ν := funext fun w' ↦ by simp [ansatzP_apply]
  rw [heq1, heq2]
  exact canonicalBracket_ansatzX_ansatzX hη hc hd μ ν

/-- Master PDE-algebraic conditions– on coefficient functions
`(a, b, c, d)` at a phase-space point `w`, ensuring that `(ansatzX η a b, ansatzP η c d)` satisfies
`{x_μ, x_ν} = β^2 M_{μν}`, `{p_μ, p_ν} = α^2 M_{μν}`, and `M_{μν} = x_μ p_ν - x_ν p_μ`. -/
structure AreAnsatzCoefficients (η : Matrix ι ι ℝ) (α β : ℝ) (a b c d : PhaseSpace ι → ℝ)
    (w : PhaseSpace ι) (dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd : ℝ) : Prop where
  /-- Invariant chain-rule partials for `a`. -/
  ha : HasInvariantPartials η a w dua dva dza
  /-- Invariant chain-rule partials for `b`. -/
  hb : HasInvariantPartials η b w dub dvb dzb
  /-- Invariant chain-rule partials for `c`. -/
  hc : HasInvariantPartials η c w duc dvc dzc
  /-- Invariant chain-rule partials for `d`. -/
  hd : HasInvariantPartials η d w dud dvd dzd
  /-- First master PDE condition: `{a, b} + ∂_z(a b) - a ∂_v a - b ∂_u b = β^2`. -/
  eq_s1 :
    2 * invU η w * (dua * dzb - dza * dub) +
      2 * invV η w * (dza * dvb - dva * dzb) +
      invZ w * (dua * dvb - dva * dub) +
      (a w * dzb + b w * dza) - a w * dva - b w * dub = β ^ 2
  /-- Second master PDE condition: `{c, d} + ∂_z(c d) - c ∂_v c - d ∂_u d = α^2`. -/
  eq_s2 :
    2 * invU η w * (duc * dzd - dzc * dud) +
      2 * invV η w * (dzc * dvd - dvc * dzd) +
      invZ w * (duc * dvd - dvc * dud) +
      (c w * dzd + d w * dzc) - c w * dvc - d w * dud = α ^ 2
  /-- Third master unimodularity condition: `a d - b c = 1`. -/
  eq_s3 : a w * d w - b w * c w = 1

/-- Under `AreAnsatzCoefficients`, the position-position bracket satisfies
`{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)`. -/
theorem AreAnsatzCoefficients.canonicalBracket_ansatzX_ansatzX (hη : IsMinkowskiMetric η)
    {α β : ℝ} {a b c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd : ℝ}
    (hs : AreAnsatzCoefficients η α β a b c d w dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd)
    (μ ν : ι) :
    canonicalBracket (ansatzX η a b μ) (ansatzX η a b ν) w =
      β ^ 2 * (ansatzX η a b μ w * ansatzP η c d ν w -
        ansatzX η a b ν w * ansatzP η c d μ w) := by
  rw [Papers.arxiv_2509_09568.canonicalBracket_ansatzX_ansatzX hη hs.ha hs.hb μ ν,
    hs.ha.canonicalBracket_eq hη hs.hb, hs.eq_s1,
    lorentzGen_eq_ansatz_of_det_one η a b c d μ ν w hs.eq_s3]

/-- Under `AreAnsatzCoefficients`, the momentum-momentum bracket satisfies
`{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)`. -/
theorem AreAnsatzCoefficients.canonicalBracket_ansatzP_ansatzP (hη : IsMinkowskiMetric η)
    {α β : ℝ} {a b c d : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd : ℝ}
    (hs : AreAnsatzCoefficients η α β a b c d w dua dva dza dub dvb dzb duc dvc dzc dud dvd dzd)
    (μ ν : ι) :
    canonicalBracket (ansatzP η c d μ) (ansatzP η c d ν) w =
      α ^ 2 * (ansatzX η a b μ w * ansatzP η c d ν w -
        ansatzX η a b ν w * ansatzP η c d μ w) := by
  rw [Papers.arxiv_2509_09568.canonicalBracket_ansatzP_ansatzP hη hs.hc hs.hd μ ν,
    hs.hc.canonicalBracket_eq hη hs.hd, hs.eq_s2,
    lorentzGen_eq_ansatz_of_det_one η a b c d μ ν w hs.eq_s3]

end CanonicalAnsatz

/-! ### 3. Shared Realization Coordinate Maps -/

section SharedRealizationMaps

variable {ι : Type*} [Fintype ι]

/-- Contravariant position map `x^μ = ȳ^μ + β^2 z̄ ξ̄^μ` of `z`-linear Possibility 1. -/
noncomputable def zLin1XCon (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w

theorem zLin1XCon_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    zLin1XCon η β μ = fun w ↦ coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w :=
  funext fun w ↦ by rw [zLin1XCon]

@[simp, grind =] theorem zLin1XCon_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin1XCon η β μ w = coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w := by
  rw [zLin1XCon_def]

/-- Covariant position map `x_μ = ȳ_μ + β^2 z̄ ξ̄_μ` of `z`-linear Possibility 1. -/
noncomputable def zLin1X (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzX η (fun _ ↦ 1) (fun w' ↦ β ^ 2 * invZ w') μ w

theorem zLin1X_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    zLin1X η β μ = ansatzX η (fun _ ↦ 1) (fun w' ↦ β ^ 2 * invZ w') μ :=
  funext fun w ↦ by rw [zLin1X]

@[simp, grind =] theorem zLin1X_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin1X η β μ w = coordYCov η μ w + β ^ 2 * invZ w * coordXi μ w := by
  rw [zLin1X_def, ansatzX_apply, one_mul]

/-- Covariant momentum map `p_μ = -(α/β) ȳ_μ + (1 - α β z̄) ξ̄_μ` of `z`-linear Possibility 1. -/
noncomputable def zLin1P (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzP η (fun _ ↦ -(α / β)) (fun w' ↦ 1 - α * β * invZ w') μ w

theorem zLin1P_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zLin1P η α β μ = ansatzP η (fun _ ↦ -(α / β)) (fun w' ↦ 1 - α * β * invZ w') μ :=
  funext fun w ↦ by rw [zLin1P]

@[simp, grind =] theorem zLin1P_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin1P η α β μ w = -(α / β) * coordYCov η μ w + (1 - α * β * invZ w) * coordXi μ w := by
  rw [zLin1P_def, ansatzP_apply]

/-- Contravariant momentum map `p^μ = -(α/β) ȳ^μ + (1 - α β z̄) ξ̄^μ` of Possibility 1. -/
noncomputable def zLin1PCon (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  -(α / β) * coordY μ w + (1 - α * β * invZ w) * coordXiCon η μ w

theorem zLin1PCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zLin1PCon η α β μ = fun w ↦ -(α / β) * coordY μ w + (1 - α * β * invZ w) * coordXiCon η μ w :=
  funext fun w ↦ by rw [zLin1PCon]

@[simp, grind =] theorem zLin1PCon_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin1PCon η α β μ w = -(α / β) * coordY μ w + (1 - α * β * invZ w) * coordXiCon η μ w := by
  rw [zLin1PCon_def]

/-- Inverse contravariant position map
`ȳ^μ = x^μ - ((α x^2 + β (x · p)) / (1 + (α x + β p)^2)) (α x^μ + β p^μ)` for Possibility 1. -/
noncomputable def zLin1InvY (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    xCon μ -
      ((α * minkowskiNormSq η xCon + β * minkowskiInner η xCon pCon) /
        (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
        (α * xCon μ + β * pCon μ)

theorem zLin1InvY_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCon pCon : EuclideanSpace ℝ ι) :
    zLin1InvY η α β xCon pCon = WithLp.toLp 2 fun μ ↦
      xCon μ -
        ((α * minkowskiNormSq η xCon + β * minkowskiInner η xCon pCon) /
          (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
          (α * xCon μ + β * pCon μ) := by rw [zLin1InvY]

@[simp, grind =] theorem zLin1InvY_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) (μ : ι) :
    zLin1InvY η α β xCon pCon μ =
      xCon μ -
        ((α * minkowskiNormSq η xCon + β * minkowskiInner η xCon pCon) /
          (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
          (α * xCon μ + β * pCon μ) := by rw [zLin1InvY_def]

omit [Fintype ι] in
/-- Inverse contravariant momentum map `ξ̄^μ = p^μ + (α/β) x^μ` for Possibility 1. -/
noncomputable def zLin1InvXiCon (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ pCon μ + (α / β) * xCon μ

omit [Fintype ι] in
theorem zLin1InvXiCon_def (α β : ℝ) (xCon pCon : EuclideanSpace ℝ ι) :
    zLin1InvXiCon α β xCon pCon = WithLp.toLp 2 fun μ ↦ pCon μ + (α / β) * xCon μ := by
  rw [zLin1InvXiCon]

omit [Fintype ι] in
@[simp, grind =] theorem zLin1InvXiCon_apply (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) (μ : ι) :
    zLin1InvXiCon α β xCon pCon μ = pCon μ + (α / β) * xCon μ := by rw [zLin1InvXiCon_def]

/-- Contravariant position map `x^μ = (1 - α β z̃) ỹ^μ - (β/α) ξ̃^μ` of `z`-linear Possibility 2. -/
noncomputable def zLin2XCon (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  (1 - α * β * invZ w) * coordY μ w - (β / α) * coordXiCon η μ w

theorem zLin2XCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zLin2XCon η α β μ = fun w ↦ (1 - α * β * invZ w) * coordY μ w - (β / α) * coordXiCon η μ w :=
  funext fun w ↦ by rw [zLin2XCon]

@[simp, grind =] theorem zLin2XCon_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin2XCon η α β μ w = (1 - α * β * invZ w) * coordY μ w - (β / α) * coordXiCon η μ w := by
  rw [zLin2XCon_def]

/-- Covariant position map `x_μ = (1 - α β z̃) ỹ_μ - (β/α) ξ̃_μ` of `z`-linear Possibility 2. -/
noncomputable def zLin2X (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzX η (fun w' ↦ 1 - α * β * invZ w') (fun _ ↦ -(β / α)) μ w

theorem zLin2X_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zLin2X η α β μ = ansatzX η (fun w' ↦ 1 - α * β * invZ w') (fun _ ↦ -(β / α)) μ :=
  funext fun w ↦ by rw [zLin2X]

@[simp, grind =] theorem zLin2X_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin2X η α β μ w = (1 - α * β * invZ w) * coordYCov η μ w - (β / α) * coordXi μ w := by
  rw [zLin2X_def, ansatzX_apply]; ring

/-- Contravariant momentum map `p^μ = α^2 z̃ ỹ^μ + ξ̃^μ` of `z`-linear Possibility 2. -/
noncomputable def zLin2PCon (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  α ^ 2 * invZ w * coordY μ w + coordXiCon η μ w

theorem zLin2PCon_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    zLin2PCon η α μ = fun w ↦ α ^ 2 * invZ w * coordY μ w + coordXiCon η μ w :=
  funext fun w ↦ by rw [zLin2PCon]

@[simp, grind =] theorem zLin2PCon_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin2PCon η α μ w = α ^ 2 * invZ w * coordY μ w + coordXiCon η μ w := by rw [zLin2PCon_def]

/-- Covariant momentum map `p_μ = α^2 z̃ ỹ_μ + ξ̃_μ` of `z`-linear Possibility 2. -/
noncomputable def zLin2P (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzP η (fun w' ↦ α ^ 2 * invZ w') (fun _ ↦ 1) μ w

theorem zLin2P_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    zLin2P η α μ = ansatzP η (fun w' ↦ α ^ 2 * invZ w') (fun _ ↦ 1) μ :=
  funext fun w ↦ by rw [zLin2P]

@[simp, grind =] theorem zLin2P_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zLin2P η α μ w = α ^ 2 * invZ w * coordYCov η μ w + coordXi μ w := by
  rw [zLin2P_def, ansatzP_apply, one_mul]

omit [Fintype ι] in
/-- Inverse contravariant position map `ỹ^μ = x^μ + (β/α) p^μ` for Possibility 2. -/
noncomputable def zLin2InvY (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ xCon μ + (β / α) * pCon μ

omit [Fintype ι] in
theorem zLin2InvY_def (α β : ℝ) (xCon pCon : EuclideanSpace ℝ ι) :
    zLin2InvY α β xCon pCon = WithLp.toLp 2 fun μ ↦ xCon μ + (β / α) * pCon μ := by
  rw [zLin2InvY]

omit [Fintype ι] in
@[simp, grind =] theorem zLin2InvY_apply (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) (μ : ι) :
    zLin2InvY α β xCon pCon μ = xCon μ + (β / α) * pCon μ := by rw [zLin2InvY_def]

/-- Inverse contravariant momentum map
`ξ̃^μ = p^μ - ((α (x · p) + β p^2) / (1 + (α x + β p)^2)) (α x^μ + β p^μ)` for Possibility 2. -/
noncomputable def zLin2InvXiCon (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    pCon μ -
      ((α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon) /
        (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
        (α * xCon μ + β * pCon μ)

theorem zLin2InvXiCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCon pCon : EuclideanSpace ℝ ι) :
    zLin2InvXiCon η α β xCon pCon = WithLp.toLp 2 fun μ ↦
      pCon μ -
        ((α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon) /
          (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
          (α * xCon μ + β * pCon μ) := by rw [zLin2InvXiCon]

@[simp, grind =] theorem zLin2InvXiCon_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCon : EuclideanSpace ℝ ι) (μ : ι) :
    zLin2InvXiCon η α β xCon pCon μ =
      pCon μ -
        ((α * minkowskiInner η xCon pCon + β * minkowskiNormSq η pCon) /
          (1 + minkowskiNormSq η (α • xCon + β • pCon))) *
          (α * xCon μ + β * pCon μ) := by rw [zLin2InvXiCon_def]

/-- Covariant position coordinate map `x_μ = ȳ_μ √(1 - β^2 ξ̄^2)` of the `v`-dependent
Snyder-de Sitter realization. -/
noncomputable def vDepX (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem vDepX_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    vDepX η β μ = fun w ↦ coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [vDepX]

@[simp, grind =] theorem vDepX_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    vDepX η β μ w = coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [vDepX_def]

/-- Contravariant position coordinate map `x^μ = ȳ^μ √(1 - β^2 ξ̄^2)` of the `v`-dependent
Snyder-de Sitter realization. -/
noncomputable def vDepXCon (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem vDepXCon_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    vDepXCon η β μ = fun w ↦ coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [vDepXCon]

@[simp, grind =] theorem vDepXCon_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    vDepXCon η β μ w = coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [vDepXCon_def]

/-- Covariant momentum coordinate map
`p_μ = -(α/β) ȳ_μ √(1 - β^2 ξ̄^2) + ξ̄_μ / √(1 - β^2 ξ̄^2)` of the `v`-dependent Snyder-de Sitter
realization. -/
noncomputable def vDepP (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  -(α / β) * coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
    coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem vDepP_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    vDepP η α β μ = fun w ↦
      -(α / β) * coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
        coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [vDepP]

@[simp, grind =] theorem vDepP_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    vDepP η α β μ w =
      -(α / β) * coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
        coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [vDepP_def]

/-- Contravariant momentum coordinate map
`p^μ = -(α/β) ȳ^μ √(1 - β^2 ξ̄^2) + ξ̄^μ / √(1 - β^2 ξ̄^2)` of the `v`-dependent realization. -/
noncomputable def vDepPCon (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  -(α / β) * coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
    coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem vDepPCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    vDepPCon η α β μ = fun w ↦
      -(α / β) * coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
        coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [vDepPCon]

@[simp, grind =] theorem vDepPCon_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    vDepPCon η α β μ w =
      -(α / β) * coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) +
        coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [vDepPCon_def]

/-- Inverse covariant position map `ȳ_μ = x_μ √(1 + (β p + α x)^2)`. -/
noncomputable def vDepInvY (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    xCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov))

theorem vDepInvY_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    vDepInvY η α β xCov pCov = WithLp.toLp 2 fun μ ↦
      xCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [vDepInvY]

@[simp, grind =] theorem vDepInvY_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ : ι) :
    vDepInvY η α β xCov pCov μ =
      xCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [vDepInvY_def]

/-- Inverse contravariant position map `ȳ^μ = x^μ √(1 + (β p + α x)^2)`. -/
noncomputable def vDepInvYCon (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    xCon μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • lowerVec η xCon))

theorem vDepInvYCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCon pCov : EuclideanSpace ℝ ι) :
    vDepInvYCon η α β xCon pCov = WithLp.toLp 2 fun μ ↦
      xCon μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • lowerVec η xCon)) := by
  rw [vDepInvYCon]

@[simp, grind =] theorem vDepInvYCon_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) (μ : ι) :
    vDepInvYCon η α β xCon pCov μ =
      xCon μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • lowerVec η xCon)) := by
  rw [vDepInvYCon_def]

/-- Inverse covariant momentum map `ξ̄_μ = (1/β) (β p_μ + α x_μ) / √(1 + (β p + α x)^2)`. -/
noncomputable def vDepInvXi (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    (1 / β) * (β * pCov μ + α * xCov μ) /
      Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov))

theorem vDepInvXi_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    vDepInvXi η α β xCov pCov = WithLp.toLp 2 fun μ ↦
      (1 / β) * (β * pCov μ + α * xCov μ) /
        Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [vDepInvXi]

@[simp, grind =] theorem vDepInvXi_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ : ι) :
    vDepInvXi η α β xCov pCov μ =
      (1 / β) * (β * pCov μ + α * xCov μ) /
        Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [vDepInvXi_def]

/-- Covariant position coordinate map
`x_μ = ỹ_μ / √(1 - α^2 ỹ^2) - (β/α) ξ̃_μ √(1 - α^2 ỹ^2)` of the `u`-dependent Snyder-de Sitter
realization. -/
noncomputable def uDepX (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
    (β / α) * coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem uDepX_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    uDepX η α β μ = fun w ↦
      coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
        (β / α) * coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun w ↦ by rw [uDepX]

@[simp, grind =] theorem uDepX_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    uDepX η α β μ w =
      coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
        (β / α) * coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  rw [uDepX_def]

/-- Contravariant position coordinate map
`x^μ = ỹ^μ / √(1 - α^2 ỹ^2) - (β/α) ξ̃^μ √(1 - α^2 ỹ^2)` of the `u`-dependent realization. -/
noncomputable def uDepXCon (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
    (β / α) * coordXiCon η μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem uDepXCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    uDepXCon η α β μ = fun w ↦
      coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
        (β / α) * coordXiCon η μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun w ↦ by rw [uDepXCon]

@[simp, grind =] theorem uDepXCon_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    uDepXCon η α β μ w =
      coordY μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) -
        (β / α) * coordXiCon η μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  rw [uDepXCon_def]

/-- Covariant momentum coordinate map `p_μ = ξ̃_μ √(1 - α^2 ỹ^2)` of the `u`-dependent
Snyder-de Sitter realization. -/
noncomputable def uDepP (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)

theorem uDepP_def (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    uDepP η α μ = fun w ↦ coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun w ↦ by rw [uDepP]

@[simp, grind =] theorem uDepP_apply (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    uDepP η α μ w = coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  rw [uDepP_def]

/-- Inverse covariant position map `ỹ_μ = (α x_μ + β p_μ) / (α √(1 + (β p + α x)^2))` for the
`u`-dependent realization (Section 2.3, line 828). -/
noncomputable def uDepInvY (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    (α * xCov μ + β * pCov μ) /
      (α * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)))

theorem uDepInvY_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    uDepInvY η α β xCov pCov = WithLp.toLp 2 fun μ ↦
      (α * xCov μ + β * pCov μ) /
        (α * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov))) := by rw [uDepInvY]

@[simp, grind =] theorem uDepInvY_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ : ι) :
    uDepInvY η α β xCov pCov μ =
      (α * xCov μ + β * pCov μ) /
        (α * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov))) := by rw [uDepInvY_def]

/-- Inverse covariant momentum map `ξ̃_μ = p_μ √(1 + (β p + α x)^2)` for the `u`-dependent
realization (Section 2.3, line 829). -/
noncomputable def uDepInvXi (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦
    pCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov))

theorem uDepInvXi_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    uDepInvXi η α β xCov pCov = WithLp.toLp 2 fun μ ↦
      pCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [uDepInvXi]

@[simp, grind =] theorem uDepInvXi_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ : ι) :
    uDepInvXi η α β xCov pCov μ =
      pCov μ * Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) := by rw [uDepInvXi_def]

end SharedRealizationMaps

end Papers.arxiv_2509_09568
end
