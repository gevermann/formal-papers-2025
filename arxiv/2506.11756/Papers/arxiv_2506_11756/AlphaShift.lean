module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11756.MomentIdentifiability
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Case 4: Almost-Everywhere Identification under `α` Shifts (`F = {α}`)

Formalization of Section 3.4 (Theorem `th:case 4`, Algorithm `alg:case 4`) and Appendix A.1
(lines 1174–1313) of Kivva, Akbari, Salehkaleybar, and Kiyavash, *Causal Effect Identification in
Heterogeneous Environments from Higher-Order Moments* (`arXiv:2506.11756v1`).

## Main declarations

- `Papers.arxiv_2506_11756.case4QuadA`, `Papers.arxiv_2506_11756.case4QuadB`,
  `Papers.arxiv_2506_11756.case4QuadC`, `Papers.arxiv_2506_11756.case4RootPlus`,
  `Papers.arxiv_2506_11756.case4RootMinus`, `Papers.arxiv_2506_11756.case4Phi1`,
  `Papers.arxiv_2506_11756.case4Phi2`, `Papers.arxiv_2506_11756.case4MinOrder`,
  `Papers.arxiv_2506_11756.case4Score`, `Papers.arxiv_2506_11756.algCase4`: purely
  observational functionals implementing `alg:case 4`.
- `Papers.arxiv_2506_11756.case4_roots_eq`: closed-form characterization of the quadratic roots
  `M₁.β` and `M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)` (and the `α₁ + α₂ = 0` linear case).
- `Papers.arxiv_2506_11756.case4Phi_eq`: cumulant expansion of `case4Phi1`/`case4Phi2` via
  `crossMoment_two_sub_eq_cumulant`.
- `Papers.arxiv_2506_11756.case4BadPoly`, `Papers.arxiv_2506_11756.case4BadPoly_ne_zero`,
  `Papers.arxiv_2506_11756.case4_bad_locus_measure_zero`: non-vanishing multivariate polynomial
  capturing the exceptional locus in `(α₁, α₂, γ)` for both odd and even minimal non-Gaussian
  orders `n₀ ≥ 3`, and proof that its zero set has Lebesgue measure zero.
- `Papers.arxiv_2506_11756.algCase4_eq_beta` and
  `Papers.arxiv_2506_11756.thm_case4_ae_identifiable`: recovery of `β` and almost-everywhere
  identifiability (`IdentifiableInClass`).

## Source correspondence

- `uai2025.tex`: Section 3.4 (`th:case 4`, `alg:case 4`, lines
  605–643) and Appendix A.1 (lines 1174–1313).

## Formalization Notes

- In `uai2025.tex:1192`, the quadratic coefficients of `β̂²` and the constant term are swapped (`Y`
  and `T` reversed); we implement the true expansion of `E[(Y₁ - β̂ T₁)²] - E[(Y₂ - β̂ T₂)²]`.
- In `uai2025.tex:633`, `alg:case 4` tests only `Φ⁽¹⁾ ≠ 0`, which fails if `α₁ = 0`; following
  Appendix line 1261, `case4MinOrder` tests `Φ⁽¹⁾ ≠ 0 ∨ Φ⁽²⁾ ≠ 0`.
- In `uai2025.tex:637`, the criterion uses a ratio form; we use the cleared-denominator form
  `|E[X₁ T₁] Φ₂ - E[X₂ T₂] Φ₁|` from line 1308 so `α₂ = 0` is handled without division by zero.
- In `uai2025.tex:1310`, the top-degree term in `a₁` vanishes identically when `n₀` is even; we
  prove `case4BadPoly_ne_zero` directly via `(X, 2X, 1)` evaluation using `0 < E[εt²]` for even
  `n₀ ≥ 4`.
- See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace Papers.arxiv_2506_11756

universe u v w₁ w₂

/-! ### Observational functionals for `alg:case 4` -/

section Algorithm4Defs

/-- Leading quadratic coefficient `A = E[T₁²] - E[T₂²]` of
`E[(Y₁ - β̂ T₁)²] - E[(Y₂ - β̂ T₂)²] = A β̂² - 2 B β̂ + C`. -/
noncomputable def case4QuadA (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₁) - (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₂)

/-- Definitional expansion of `case4QuadA`. -/
theorem case4QuadA_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    case4QuadA μ₁ μ₂ = (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₁) - (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₂) := by
  rfl

/-- Linear half-coefficient `B = E[T₁ Y₁] - E[T₂ Y₂]` of
`E[(Y₁ - β̂ T₁)²] - E[(Y₂ - β̂ T₂)²] = A β̂² - 2 B β̂ + C`. -/
noncomputable def case4QuadB (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₁) - (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₂)

/-- Definitional expansion of `case4QuadB`. -/
theorem case4QuadB_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    case4QuadB μ₁ μ₂ = (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₁) - (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₂) := by
  rfl

/-- Constant coefficient `C = E[Y₁²] - E[Y₂²]` of
`E[(Y₁ - β̂ T₁)²] - E[(Y₂ - β̂ T₂)²] = A β̂² - 2 B β̂ + C`. -/
noncomputable def case4QuadC (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  (∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₁) - (∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₂)

/-- Definitional expansion of `case4QuadC`. -/
theorem case4QuadC_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    case4QuadC μ₁ μ₂ = (∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₁) - (∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ₂) := by
  rfl

/-- First candidate root of `A β̂² - 2 B β̂ + C = 0` (`C / (2 B)` when `A = 0`). -/
noncomputable def case4RootPlus (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  let A := case4QuadA μ₁ μ₂
  let B := case4QuadB μ₁ μ₂
  let C := case4QuadC μ₁ μ₂
  if A = 0 then C / (2 * B) else (B + Real.sqrt (B ^ 2 - A * C)) / A

/-- Definitional expansion of `case4RootPlus`. -/
theorem case4RootPlus_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    case4RootPlus μ₁ μ₂ =
      if case4QuadA μ₁ μ₂ = 0 then case4QuadC μ₁ μ₂ / (2 * case4QuadB μ₁ μ₂)
      else (case4QuadB μ₁ μ₂ +
        Real.sqrt (case4QuadB μ₁ μ₂ ^ 2 - case4QuadA μ₁ μ₂ * case4QuadC μ₁ μ₂)) /
        case4QuadA μ₁ μ₂ := by
  rfl

/-- Second candidate root of `A β̂² - 2 B β̂ + C = 0` (`C / (2 B)` when `A = 0`). -/
noncomputable def case4RootMinus (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  let A := case4QuadA μ₁ μ₂
  let B := case4QuadB μ₁ μ₂
  let C := case4QuadC μ₁ μ₂
  if A = 0 then C / (2 * B) else (B - Real.sqrt (B ^ 2 - A * C)) / A

/-- Definitional expansion of `case4RootMinus`. -/
theorem case4RootMinus_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    case4RootMinus μ₁ μ₂ =
      if case4QuadA μ₁ μ₂ = 0 then case4QuadC μ₁ μ₂ / (2 * case4QuadB μ₁ μ₂)
      else (case4QuadB μ₁ μ₂ -
        Real.sqrt (case4QuadB μ₁ μ₂ ^ 2 - case4QuadA μ₁ μ₂ * case4QuadC μ₁ μ₂)) /
        case4QuadA μ₁ μ₂ := by
  rfl

/-- Residual cross-cumulant statistic `Φ(bhat, n)` on a joint `(T, Y)` law `μ`:
`E[(Y - bhat * T)^(n - 1) * T] - (n - 1) * E[(Y - bhat * T) * T] * E[(Y - bhat * T)^(n - 2)]`. -/
noncomputable def case4Phi (μ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) : ℝ :=
  (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ (n - 1) * p.1 ∂μ) -
    ((n : ℝ) - 1) * (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ) *
      (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ (n - 2) ∂μ)

/-- Definitional expansion of `case4Phi`. -/
theorem case4Phi_def (μ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) :
    case4Phi μ bhat n =
      (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ (n - 1) * p.1 ∂μ) -
        ((n : ℝ) - 1) * (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ) *
          (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ (n - 2) ∂μ) := by
  rfl

/-- Domain-1 cross-cumulant statistic `Φ⁽¹⁾(bhat, n)` in `alg:case 4`. -/
noncomputable def case4Phi1 (μ₁ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) : ℝ :=
  case4Phi μ₁ bhat n

/-- Definitional expansion of `case4Phi1`. -/
theorem case4Phi1_def (μ₁ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) :
    case4Phi1 μ₁ bhat n = case4Phi μ₁ bhat n := by
  rfl

/-- Domain-2 cross-cumulant statistic `Φ⁽²⁾(bhat, n)` in `alg:case 4`. -/
noncomputable def case4Phi2 (μ₂ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) : ℝ :=
  case4Phi μ₂ bhat n

/-- Definitional expansion of `case4Phi2`. -/
theorem case4Phi2_def (μ₂ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) :
    case4Phi2 μ₂ bhat n = case4Phi μ₂ bhat n := by
  rfl

/-- Minimal moment order `n ≥ 3` at which `case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0`
(defaulting to `0` if none exists). -/
noncomputable def case4MinOrder (μ₁ μ₂ : Measure (ℝ × ℝ)) (bhat : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 3 ≤ n ∧ (case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0)
    then Nat.find h else 0

private lemma case4MinOrder_exists_find {μ₁ μ₂ : Measure (ℝ × ℝ)} {bhat : ℝ}
    (h : ∃ n : ℕ, 3 ≤ n ∧ (case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0)) :
    ∃ h' : ∃ n : ℕ, 3 ≤ n ∧ (case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0),
      case4MinOrder μ₁ μ₂ bhat = Nat.find h' := by
  rw [case4MinOrder]
  split_ifs
  exact ⟨h, rfl⟩

/-- Specification of `case4MinOrder` when a witness `n ≥ 3` exists. -/
theorem case4MinOrder_spec {μ₁ μ₂ : Measure (ℝ × ℝ)} {bhat : ℝ}
    (h : ∃ n : ℕ, 3 ≤ n ∧ (case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0)) :
    3 ≤ case4MinOrder μ₁ μ₂ bhat ∧
      (case4Phi1 μ₁ bhat (case4MinOrder μ₁ μ₂ bhat) ≠ 0 ∨
        case4Phi2 μ₂ bhat (case4MinOrder μ₁ μ₂ bhat) ≠ 0) := by
  obtain ⟨h', hm⟩ := case4MinOrder_exists_find h
  rw [hm]
  exact Nat.find_spec h'

/-- Upper bound on `case4MinOrder` from any non-vanishing witness `n ≥ 3`. -/
theorem case4MinOrder_le {μ₁ μ₂ : Measure (ℝ × ℝ)} {bhat : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hphi : case4Phi1 μ₁ bhat n ≠ 0 ∨ case4Phi2 μ₂ bhat n ≠ 0) :
    case4MinOrder μ₁ μ₂ bhat ≤ n := by
  obtain ⟨h', hm⟩ := case4MinOrder_exists_find ⟨n, hn, hphi⟩
  rw [hm]
  exact Nat.find_le ⟨hn, hphi⟩

/-- Minimality of `case4MinOrder`: every `3 ≤ j < case4MinOrder μ₁ μ₂ bhat` has vanishing
`case4Phi1` and `case4Phi2`. -/
theorem case4MinOrder_min {μ₁ μ₂ : Measure (ℝ × ℝ)} {bhat : ℝ} {j : ℕ} (hj : 3 ≤ j)
    (hjlt : j < case4MinOrder μ₁ μ₂ bhat) :
    case4Phi1 μ₁ bhat j = 0 ∧ case4Phi2 μ₂ bhat j = 0 := by
  rw [case4MinOrder] at hjlt
  split_ifs at hjlt with h'
  · by_contra hnot
    have hphi : case4Phi1 μ₁ bhat j ≠ 0 ∨ case4Phi2 μ₂ bhat j ≠ 0 := by
      by_cases h1 : case4Phi1 μ₁ bhat j = 0
      · right; intro h2; exact hnot ⟨h1, h2⟩
      · exact Or.inl h1
    exact Nat.find_min h' hjlt ⟨hj, hphi⟩
  · omega

/-- `case4MinOrder` returns `0` when `case4Phi1` and `case4Phi2` vanish for all `n ≥ 3`. -/
theorem case4MinOrder_eq_zero_of_forall {μ₁ μ₂ : Measure (ℝ × ℝ)} {bhat : ℝ}
    (h : ∀ n : ℕ, 3 ≤ n → case4Phi1 μ₁ bhat n = 0 ∧ case4Phi2 μ₂ bhat n = 0) :
    case4MinOrder μ₁ μ₂ bhat = 0 := by
  rw [case4MinOrder]
  split_ifs with hex
  · rcases hex with ⟨n, hn, hne | hne⟩
    · exact absurd (h n hn).1 hne
    · exact absurd (h n hn).2 hne
  · rfl

/-- Cleared-denominator Case-4 selection score
`|E[X₁ T₁] Φ⁽²⁾(bhat, n) - E[X₂ T₂] Φ⁽¹⁾(bhat, n)|` where `Xᵢ = Yᵢ - bhat * Tᵢ`. -/
noncomputable def case4Score (μ₁ μ₂ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) : ℝ :=
  |(∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ₁) * case4Phi2 μ₂ bhat n -
    (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ₂) * case4Phi1 μ₁ bhat n|

/-- Definitional expansion of `case4Score`. -/
theorem case4Score_def (μ₁ μ₂ : Measure (ℝ × ℝ)) (bhat : ℝ) (n : ℕ) :
    case4Score μ₁ μ₂ bhat n =
      |(∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ₁) * case4Phi2 μ₂ bhat n -
        (∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂μ₂) * case4Phi1 μ₁ bhat n| := by
  rfl

/-- Observational estimator implementing `alg:case 4` (`F = {α}`): computes the two quadratic
roots `rP, rM`, finds minimal non-vanishing orders `nP, nM`, selects `arg max nᵢ` when
`nP ≠ nM`, and selects `arg min case4Score` when `nP = nM`. -/
noncomputable def algCase4 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  let rP := case4RootPlus μ₁ μ₂
  let rM := case4RootMinus μ₁ μ₂
  let nP := case4MinOrder μ₁ μ₂ rP
  let nM := case4MinOrder μ₁ μ₂ rM
  if rP = rM then rP
  else if nP ≠ nM then if nM < nP then rP else rM
  else if case4Score μ₁ μ₂ rP nP ≤ case4Score μ₁ μ₂ rM nM then rP else rM

/-- Definitional expansion of `algCase4`. -/
theorem algCase4_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    algCase4 μ₁ μ₂ =
      let rP := case4RootPlus μ₁ μ₂
      let rM := case4RootMinus μ₁ μ₂
      let nP := case4MinOrder μ₁ μ₂ rP
      let nM := case4MinOrder μ₁ μ₂ rM
      if rP = rM then rP
      else if nP ≠ nM then if nM < nP then rP else rM
      else if case4Score μ₁ μ₂ rP nP ≤ case4Score μ₁ μ₂ rM nM then rP else rM := by
  rfl

/-- Minimal order `n ≥ 3` at which `cumulant X n P ≠ 0` (defaulting to `0` if none exists). -/
noncomputable def minimalNonGaussOrder {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0 then Nat.find h else 0

private lemma minimalNonGaussOrder_exists_find {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (h : ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0) :
    ∃ h' : ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0, minimalNonGaussOrder X P = Nat.find h' := by
  rw [minimalNonGaussOrder]
  split_ifs
  exact ⟨h, rfl⟩

/-- Specification and minimality of `minimalNonGaussOrder` when a non-Gaussian cumulant order
`≥ 3` exists. -/
theorem minimalNonGaussOrder_spec_of_exists {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (h : ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0) :
    3 ≤ minimalNonGaussOrder X P ∧ cumulant X (minimalNonGaussOrder X P) P ≠ 0 ∧
      ∀ j : ℕ, 3 ≤ j → j < minimalNonGaussOrder X P → cumulant X j P = 0 := by
  obtain ⟨h', hm⟩ := minimalNonGaussOrder_exists_find h
  rw [hm]
  refine ⟨(Nat.find_spec h').1, (Nat.find_spec h').2, fun j hj3 hjm ↦ ?_⟩
  by_contra hne
  exact Nat.find_min h' hjm ⟨hj3, hne⟩

end Algorithm4Defs

/-! ### Quadratic roots and cross-moment formulas -/

section RootsAndPhi

private lemma integral_sq_eq_of_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {P : Measure Ω₁} {Q : Measure Ω₂} (hXY : IdentDistrib X Y P Q) :
    ∫ ω, X ω ^ 2 ∂P = ∫ ω', Y ω' ^ 2 ∂Q := by
  rw [← integral_map hXY.aemeasurable_fst (continuous_pow 2).aestronglyMeasurable,
    ← integral_map hXY.aemeasurable_snd (continuous_pow 2).aestronglyMeasurable, hXY.map_eq]

private lemma case4Quad_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) :
    let u2 := ∫ ω, M₁.εu ω ^ 2 ∂M₁.P
    case4QuadA M₁.obsDist M₂.obsDist = (M₁.α ^ 2 - M₂.α ^ 2) * u2 ∧
      case4QuadB M₁.obsDist M₂.obsDist =
        ((M₁.α ^ 2 - M₂.α ^ 2) * M₁.β + (M₁.α - M₂.α) * M₁.γ) * u2 ∧
      case4QuadC M₁.obsDist M₂.obsDist =
        ((M₁.α ^ 2 - M₂.α ^ 2) * M₁.β ^ 2 + 2 * (M₁.α - M₂.α) * M₁.γ * M₁.β) * u2 := by
  obtain ⟨_, hγ, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  have hu2 : ∫ ω, M₂.εu ω ^ 2 ∂M₂.P = ∫ ω, M₁.εu ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hU).symm
  have ht2 : ∫ ω, M₂.εt ω ^ 2 ∂M₂.P = ∫ ω, M₁.εt ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hT).symm
  have hy2 : ∫ ω, M₂.εy ω ^ 2 ∂M₂.P = ∫ ω, M₁.εy ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hY).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [case4QuadA_def, M₁.moment_T_eq_obsDist 2, M₂.moment_T_eq_obsDist 2,
      M₁.moment_sq_T, M₂.moment_sq_T, hu2, ht2]
    ring
  · rw [case4QuadB_def, show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist) =
        ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₁.obsDist by simp,
      show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₂.obsDist) =
        ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₂.obsDist by simp,
      M₁.integral_mul_pow_eq_obsDist 1 1, M₂.integral_mul_pow_eq_obsDist 1 1]
    simp only [pow_one]
    rw [M₁.moment_mul_T_Y, M₂.moment_mul_T_Y, hu2, ht2, hγ, hβ]
    ring
  · rw [case4QuadC_def, M₁.moment_Y_eq_obsDist 2, M₂.moment_Y_eq_obsDist 2,
      M₁.moment_sq_Y, M₂.moment_sq_Y, hu2, ht2, hy2, hγ, hβ]
    ring

/-- Under `nonInvariantFactors M₁ M₂ = {.alpha}` and `M₁.β = M₂.β`:
1. If `M₁.α + M₂.α ≠ 0`, the two quadratic roots are `M₁.β` and
   `M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)`.
2. If `M₁.α + M₂.α = 0` and `M₁.γ ≠ 0`, then `case4QuadA = 0` and both roots equal `M₁.β`. -/
theorem case4_roots_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) :
    (M₁.α + M₂.α ≠ 0 →
      (case4RootPlus M₁.obsDist M₂.obsDist = M₁.β ∧
        case4RootMinus M₁.obsDist M₂.obsDist = M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)) ∨
      (case4RootMinus M₁.obsDist M₂.obsDist = M₁.β ∧
        case4RootPlus M₁.obsDist M₂.obsDist = M₁.β + 2 * M₁.γ / (M₁.α + M₂.α))) ∧
    (M₁.α + M₂.α = 0 → M₁.γ ≠ 0 →
      case4QuadA M₁.obsDist M₂.obsDist = 0 ∧
        case4RootPlus M₁.obsDist M₂.obsDist = M₁.β ∧
        case4RootMinus M₁.obsDist M₂.obsDist = M₁.β) := by
  obtain ⟨hα_ne, _, _, _, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  obtain ⟨hA, hB, hC⟩ := case4Quad_eq M₁ M₂ hF hβ
  set u2 : ℝ := ∫ ω, M₁.εu ω ^ 2 ∂M₁.P
  have hu2_pos : 0 < u2 := M₁.var_pos_εu
  have hu2_ne : u2 ≠ 0 := hu2_pos.ne'
  have hdiff_ne : M₁.α - M₂.α ≠ 0 := sub_ne_zero.mpr hα_ne
  constructor
  · intro hsum_ne
    have hA_ne : case4QuadA M₁.obsDist M₂.obsDist ≠ 0 := by
      rw [hA, show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring]
      exact mul_ne_zero (mul_ne_zero hdiff_ne hsum_ne) hu2_ne
    have hdisc : case4QuadB M₁.obsDist M₂.obsDist ^ 2 -
        case4QuadA M₁.obsDist M₂.obsDist * case4QuadC M₁.obsDist M₂.obsDist =
        (M₁.γ * (M₁.α - M₂.α) * u2) ^ 2 := by
      rw [hA, hB, hC]
      ring
    have hsqrt : Real.sqrt (case4QuadB M₁.obsDist M₂.obsDist ^ 2 -
        case4QuadA M₁.obsDist M₂.obsDist * case4QuadC M₁.obsDist M₂.obsDist) =
        |M₁.γ * (M₁.α - M₂.α) * u2| := by
      rw [hdisc, Real.sqrt_sq_eq_abs]
    have hsq_ne : M₁.α ^ 2 - M₂.α ^ 2 ≠ 0 := by
      rw [show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring]
      exact mul_ne_zero hdiff_ne hsum_ne
    rw [case4RootPlus_def, case4RootMinus_def]
    split_ifs with hA0
    · exact absurd hA0 hA_ne
    rw [hsqrt]
    rcases abs_cases (M₁.γ * (M₁.α - M₂.α) * u2) with ⟨habs, _⟩ | ⟨habs, _⟩
    · right
      rw [habs, hA, hB]
      constructor
      · field_simp [hsq_ne, hsum_ne, hdiff_ne, hu2_ne]
        ring
      · field_simp [hsq_ne, hsum_ne, hdiff_ne, hu2_ne]
        ring
    · left
      rw [habs, hA, hB]
      constructor
      · field_simp [hsq_ne, hsum_ne, hdiff_ne, hu2_ne]
        ring
      · field_simp [hsq_ne, hsum_ne, hdiff_ne, hu2_ne]
        ring
  · intro hsum_eq hγ_ne
    have hA_eq : case4QuadA M₁.obsDist M₂.obsDist = 0 := by
      rw [hA, show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring,
        hsum_eq, mul_zero, zero_mul]
    have hB_eq : case4QuadB M₁.obsDist M₂.obsDist = (M₁.α - M₂.α) * M₁.γ * u2 := by
      rw [hB, show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring, hsum_eq]
      ring
    have hC_eq : case4QuadC M₁.obsDist M₂.obsDist = 2 * (M₁.α - M₂.α) * M₁.γ * M₁.β * u2 := by
      rw [hC, show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring, hsum_eq]
      ring
    refine ⟨hA_eq, ?_, ?_⟩
    · rw [case4RootPlus_def]
      split_ifs
      rw [hC_eq, hB_eq]
      field_simp [hdiff_ne, hγ_ne, hu2_ne]
    · rw [case4RootMinus_def]
      split_ifs
      rw [hC_eq, hB_eq]
      field_simp [hdiff_ne, hγ_ne, hu2_ne]

private lemma integral_obsDist_residual_pow_mul_T (M : ConfLinearSCM.{u}) (bhat : ℝ) (k m : ℕ) :
    ∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ k * p.1 ^ m ∂M.obsDist =
      ∫ ω, (((M.β - bhat) * M.α + M.γ) * M.εu ω + (M.β - bhat) * M.εt ω +
        1 * M.εy ω) ^ k * (M.α * M.εu ω + 1 * M.εt ω) ^ m ∂M.P := by
  have heq1 : ∫ p : ℝ × ℝ, (p.2 - bhat * p.1) ^ k * p.1 ^ m ∂M.obsDist =
      ∫ p : ℝ × ℝ, ((-bhat) * p.1 + 1 * p.2) ^ k * (1 * p.1 + 0 * p.2) ^ m ∂M.obsDist := by
    congr 1 with p
    ring
  rw [heq1, M.integral_linear_pow_mul_obsDist (-bhat) 1 1 0 k m]
  congr 1 with ω
  rw [M.T_apply, M.Y_eq_noise]
  ring

private lemma case4CrossCov_eq (M : ConfLinearSCM.{u}) (bhat : ℝ) :
    ∫ p : ℝ × ℝ, (p.2 - bhat * p.1) * p.1 ∂M.obsDist =
      M.α * ((M.β - bhat) * M.α + M.γ) * (∫ ω, M.εu ω ^ 2 ∂M.P) +
        (M.β - bhat) * (∫ ω, M.εt ω ^ 2 ∂M.P) := by
  have h1 := integral_obsDist_residual_pow_mul_T M bhat 1 1
  simp only [pow_one] at h1
  rw [h1]
  have h2 : ∫ ω, (((M.β - bhat) * M.α + M.γ) * M.εu ω + (M.β - bhat) * M.εt ω + 1 * M.εy ω) *
      (M.α * M.εu ω + 1 * M.εt ω) ∂M.P =
      ∫ ω, (((M.β - bhat) * M.α + M.γ) * M.εu ω + (M.β - bhat) * M.εt ω + 1 * M.εy ω) *
        (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) ∂M.P := by
    congr 1 with ω; ring
  rw [h2, M.integral_mul_linear3]
  ring

/-- Exact formula for `case4Phi M.obsDist M.β n` at the true `β` assuming only that cumulants
of `M.εu` of orders `3 ≤ j < n` vanish (no assumption on cumulants of `M.εt`). -/
theorem case4Phi_eq_at_beta (M : ConfLinearSCM.{u}) {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εu j M.P = 0) :
    case4Phi M.obsDist M.β n = M.α * M.γ ^ (n - 1) * cumulant M.εu n M.P := by
  rw [case4Phi_def]
  have hterm1 : ∫ p : ℝ × ℝ, (p.2 - M.β * p.1) ^ (n - 1) * p.1 ∂M.obsDist =
      ∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * (M.α * M.εu ω + M.εt ω) ∂M.P := by
    have h := integral_obsDist_residual_pow_mul_T M M.β (n - 1) 1
    simp only [pow_one, sub_self, zero_mul, zero_add, add_zero, one_mul] at h
    exact h
  have hterm2 : ∫ p : ℝ × ℝ, (p.2 - M.β * p.1) * p.1 ∂M.obsDist =
      M.α * M.γ * (∫ ω, M.εu ω ^ 2 ∂M.P) := by
    rw [case4CrossCov_eq, sub_self]
    ring
  have hterm3 : ∫ p : ℝ × ℝ, (p.2 - M.β * p.1) ^ (n - 2) ∂M.obsDist =
      ∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 2) ∂M.P := by
    have h := integral_obsDist_residual_pow_mul_T M M.β (n - 2) 0
    simp only [pow_zero, mul_one, sub_self, zero_mul, zero_add, add_zero, one_mul] at h
    exact h
  have hmZ : Measurable (fun ω ↦ M.γ * M.εu ω + M.εy ω) :=
    (measurable_const.mul M.meas_εu).add M.meas_εy
  have hZ_mem : MemLp (fun ω ↦ (M.γ * M.εu ω + M.εy ω) ^ (n - 1)) 2 M.P := by
    refine (memLp_two_iff_integrable_sq (hmZ.pow_const (n - 1)).aestronglyMeasurable).mpr ?_
    have hsq : (fun ω ↦ ((M.γ * M.εu ω + M.εy ω) ^ (n - 1)) ^ 2) =
        fun ω ↦ (M.γ * M.εu ω + 0 * M.εt ω + 1 * M.εy ω) ^ ((n - 1) * 2) := by
      ext ω; rw [← pow_mul]; ring
    rw [hsq]
    exact M.integrable_pow_linear3 M.γ 0 1 ((n - 1) * 2)
  have hZ_ind_t : (fun ω ↦ M.γ * M.εu ω + M.εy ω) ⟂ᵢ[M.P] M.εt := by
    have hind2 : iIndepFun ![M.εt, M.εu, M.εy] M.P := by
      have h := M.indep.precomp (g := ![1, 0, 2]) (by decide)
      convert h using 1
      ext i ω; fin_cases i <;> rfl
    have hs := hind2.comp (fun (i : Fin 3) x ↦ ![1, M.γ, 1] i * x)
      (fun _ ↦ measurable_const.mul measurable_id)
    have hmeas : ∀ i : Fin 3,
        Measurable ((fun j : Fin 3 ↦ (fun x ↦ ![1, M.γ, 1] j * x) ∘ ![M.εt, M.εu, M.εy] j) i) := by
      intro i; fin_cases i
      · exact measurable_const.mul M.meas_εt
      · exact measurable_const.mul M.meas_εu
      · exact measurable_const.mul M.meas_εy
    have h := (hs.indepFun_add_right hmeas 0 1 2 (by decide) (by decide)).symm
    convert h using 1
    · ext ω; simp
    · ext ω; simp
  have hZt_zero : ∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εt ω ∂M.P = 0 := by
    have hp : (fun ω ↦ (M.γ * M.εu ω + M.εy ω) ^ (n - 1)) ⟂ᵢ[M.P] M.εt :=
      hZ_ind_t.comp (measurable_id.pow_const (n - 1)) measurable_id
    have hmul := hp.integral_fun_mul_eq_mul_integral
      (hmZ.pow_const (n - 1)).aestronglyMeasurable M.meas_εt.aestronglyMeasurable
    rw [hmul, M.mean_εt, mul_zero]
  have hint1 : Integrable (fun ω ↦ M.α * ((M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εu ω)) M.P :=
    (hZ_mem.integrable_mul M.memLp_εu).const_mul M.α
  have hint2 : Integrable (fun ω ↦ (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εt ω) M.P :=
    hZ_mem.integrable_mul M.memLp_εt
  have hsplit : (fun ω ↦ (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * (M.α * M.εu ω + M.εt ω)) =
      fun ω ↦ M.α * ((M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εu ω) +
        (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εt ω := by
    ext ω; ring
  have hsplit_int : ∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * (M.α * M.εu ω + M.εt ω) ∂M.P =
      M.α * ∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εu ω ∂M.P := by
    rw [hsplit, integral_add hint1 hint2, integral_const_mul, hZt_zero, add_zero]
  have hsingle := crossMoment_single_sub_eq_cumulant M.meas_εu M.meas_εy M.indep_εu_εy
    M.zero_mem_interior_integrableExpSet_εu M.zero_mem_interior_integrableExpSet_εy
    M.mean_εu M.γ hn hvanU
  rw [hterm1, hterm2, hterm3, hsplit_int]
  calc M.α * (∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εu ω ∂M.P) -
        ((n : ℝ) - 1) * (M.α * M.γ * (∫ ω, M.εu ω ^ 2 ∂M.P)) *
          (∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 2) ∂M.P)
      = M.α * ((∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 1) * M.εu ω ∂M.P) -
          ((n : ℝ) - 1) * M.γ * (∫ ω, M.εu ω ^ 2 ∂M.P) *
            (∫ ω, (M.γ * M.εu ω + M.εy ω) ^ (n - 2) ∂M.P)) := by ring
    _ = M.α * (M.γ ^ (n - 1) * cumulant M.εu n M.P) := by rw [hsingle]
    _ = M.α * M.γ ^ (n - 1) * cumulant M.εu n M.P := by ring

/-- General cross-cumulant formula for `case4Phi M.obsDist bhat n` via
`crossMoment_two_sub_eq_cumulant`, when cumulants of `M.εu` and `M.εt` vanish for `3 ≤ j < n`. -/
theorem case4Phi_eq_single (M : ConfLinearSCM.{u}) (bhat : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εu j M.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M.εt j M.P = 0) :
    case4Phi M.obsDist bhat n =
      M.α * ((M.β - bhat) * M.α + M.γ) ^ (n - 1) * cumulant M.εu n M.P +
        (M.β - bhat) ^ (n - 1) * cumulant M.εt n M.P := by
  rw [case4Phi_def]
  have h1 := integral_obsDist_residual_pow_mul_T M bhat (n - 1) 1
  have h2 := integral_obsDist_residual_pow_mul_T M bhat 1 1
  have h3 := integral_obsDist_residual_pow_mul_T M bhat (n - 2) 0
  simp only [pow_one, pow_zero, mul_one] at h1 h2 h3
  rw [h1, h2, h3]
  have hcross := crossMoment_two_sub_eq_cumulant M.meas_εu M.meas_εt M.meas_εy M.indep
    M.zero_mem_interior_integrableExpSet_εu M.zero_mem_interior_integrableExpSet_εt
    M.zero_mem_interior_integrableExpSet_εy M.mean_εu M.mean_εt
    ((M.β - bhat) * M.α + M.γ) (M.β - bhat) 1 M.α 1 hn hvanU hvanT
  simpa only [one_mul] using hcross

/-- Joint two-environment version of `case4Phi_eq_single` under
`nonInvariantFactors M₁ M₂ = {.alpha}` and `M₁.β = M₂.β`. -/
theorem case4Phi_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) (bhat : ℝ)
    {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εu j M₁.P = 0)
    (hvanT : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₁.εt j M₁.P = 0) :
    case4Phi1 M₁.obsDist bhat n =
        M₁.α * ((M₁.β - bhat) * M₁.α + M₁.γ) ^ (n - 1) * cumulant M₁.εu n M₁.P +
          (M₁.β - bhat) ^ (n - 1) * cumulant M₁.εt n M₁.P ∧
      case4Phi2 M₂.obsDist bhat n =
        M₂.α * ((M₁.β - bhat) * M₂.α + M₁.γ) ^ (n - 1) * cumulant M₁.εu n M₁.P +
          (M₁.β - bhat) ^ (n - 1) * cumulant M₁.εt n M₁.P := by
  obtain ⟨_, hγ, hU, hT, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  have hvanU₂ : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₂.εu j M₂.P = 0 := fun j hj3 hjn ↦ by
    rw [← cumulant_congr_identDistrib hU j]
    exact hvanU j hj3 hjn
  have hvanT₂ : ∀ j : ℕ, 3 ≤ j → j < n → cumulant M₂.εt j M₂.P = 0 := fun j hj3 hjn ↦ by
    rw [← cumulant_congr_identDistrib hT j]
    exact hvanT j hj3 hjn
  refine ⟨case4Phi_eq_single M₁ bhat hn hvanU hvanT, ?_⟩
  rw [case4Phi2_def, case4Phi_eq_single M₂ bhat hn hvanU₂ hvanT₂,
    ← cumulant_congr_identDistrib hU n, ← cumulant_congr_identDistrib hT n, hβ, hγ]

end RootsAndPhi

/-! ### Polynomial non-vanishing and Lebesgue nullity of the exceptional locus -/

section BadLocus

/-- Multivariate polynomial in `(α₁, α₂, γ)` (coordinates `X 0, X 1, X 2`) whose zero locus
contains the exceptional parameters where `alg:case 4` cannot distinguish `β*` from `β`. -/
noncomputable def case4BadPoly (u2 t2 ku kt : ℝ) (n₀ : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (X 0 + X 1) * (X 2) ^ n₀ *
    ((X 0 * (X 1 - X 0) * C u2 - C (2 * t2)) *
        (X 1 * (-(X 1 - X 0)) ^ (n₀ - 1) * C ku + C ((-2 : ℝ) ^ (n₀ - 1) * kt)) -
      (-X 1 * (X 1 - X 0) * C u2 - C (2 * t2)) *
        (X 0 * (X 1 - X 0) ^ (n₀ - 1) * C ku + C ((-2 : ℝ) ^ (n₀ - 1) * kt)))

/-- Definitional expansion of `case4BadPoly`. -/
theorem case4BadPoly_def (u2 t2 ku kt : ℝ) (n₀ : ℕ) :
    case4BadPoly u2 t2 ku kt n₀ =
      (X 0 + X 1) * (X 2) ^ n₀ *
        ((X 0 * (X 1 - X 0) * C u2 - C (2 * t2)) *
            (X 1 * (-(X 1 - X 0)) ^ (n₀ - 1) * C ku + C ((-2 : ℝ) ^ (n₀ - 1) * kt)) -
          (-X 1 * (X 1 - X 0) * C u2 - C (2 * t2)) *
            (X 0 * (X 1 - X 0) ^ (n₀ - 1) * C ku + C ((-2 : ℝ) ^ (n₀ - 1) * kt))) := by
  rfl

/-- Non-vanishing of `case4BadPoly u2 t2 ku kt n₀` for all `0 < u2`, `0 < t2`, `ku ≠ 0`, and
`3 ≤ n₀` (handling both odd `n₀` via `u2 * ku` and even `n₀ ≥ 4` via `t2 * ku`). -/
theorem case4BadPoly_ne_zero {u2 t2 ku kt : ℝ} {n₀ : ℕ}
    (hu2 : 0 < u2) (ht2 : 0 < t2) (hku : ku ≠ 0) (hn₀ : 3 ≤ n₀) :
    case4BadPoly u2 t2 ku kt n₀ ≠ 0 := by
  intro hzero
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval ![Polynomial.X, 2 * Polynomial.X, (1 : Polynomial ℝ)]
  have hg0 : φ (case4BadPoly u2 t2 ku kt n₀) = 0 := by
    rw [hzero, map_zero]
  set s : ℝ := (-1 : ℝ) ^ (n₀ - 1)
  set akt : ℝ := (-2 : ℝ) ^ (n₀ - 1) * kt
  have hn_succ : n₀ - 1 + 1 = n₀ := by omega
  have hnegX : (-Polynomial.X) ^ (n₀ - 1) = Polynomial.C s * Polynomial.X ^ (n₀ - 1) := by
    rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← Polynomial.C_pow]
  have hXpow : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (n₀ - 1) = Polynomial.X ^ n₀ := by
    rw [← pow_succ', hn_succ]
  have hX3 : (Polynomial.X : Polynomial ℝ) ^ (n₀ + 3) = Polynomial.X ^ 3 * Polynomial.X ^ n₀ := by
    rw [pow_add, mul_comm]
  have hX1 : (Polynomial.X : Polynomial ℝ) ^ (n₀ + 1) = Polynomial.X * Polynomial.X ^ n₀ := by
    rw [pow_succ']
  have hg_eval : φ (case4BadPoly u2 t2 ku kt n₀) =
      Polynomial.C (3 * (2 * s + 2) * u2 * ku) * Polynomial.X ^ (n₀ + 3) +
        Polynomial.C (3 * (-4 * s + 2) * t2 * ku) * Polynomial.X ^ (n₀ + 1) +
        Polynomial.C (9 * u2 * akt) * Polynomial.X ^ 3 := by
    simp only [φ, case4BadPoly_def, map_mul, map_add, map_sub, map_neg, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
    simp only [Polynomial.smul_eq_C_mul, mul_one]
    have h2X : 2 * (Polynomial.X : Polynomial ℝ) - Polynomial.X = Polynomial.X := by ring
    have hakt : (-Polynomial.C 2 : Polynomial ℝ) ^ (n₀ - 1) * Polynomial.C kt =
        Polynomial.C akt := by
      simp [akt]
    rw [h2X, hnegX, hakt]
    have hmul1 : Polynomial.X * (Polynomial.C s * Polynomial.X ^ (n₀ - 1)) =
        Polynomial.C s * Polynomial.X ^ n₀ := by
      calc Polynomial.X * (Polynomial.C s * Polynomial.X ^ (n₀ - 1))
          = Polynomial.C s * (Polynomial.X * Polynomial.X ^ (n₀ - 1)) := by ring
        _ = Polynomial.C s * Polynomial.X ^ n₀ := by rw [hXpow]
    have hmul2 : 2 * Polynomial.X * (Polynomial.C s * Polynomial.X ^ (n₀ - 1)) =
        2 * (Polynomial.C s * Polynomial.X ^ n₀) := by
      rw [mul_assoc, hmul1]
    rw [hmul2, hXpow, hX3, hX1]
    simp only [Polynomial.C_ofNat]
    ring
  rw [hg_eval] at hg0
  rcases Nat.even_or_odd n₀ with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn4 : 4 ≤ n₀ := by omega
    have hs_neg : s = -1 := by
      have hm_odd : n₀ - 1 = 2 * (k - 1) + 1 := by omega
      dsimp only [s]
      rw [hm_odd, pow_succ, pow_mul]
      norm_num
    have hcoeff : (Polynomial.C (3 * (2 * s + 2) * u2 * ku) * Polynomial.X ^ (n₀ + 3) +
        Polynomial.C (3 * (-4 * s + 2) * t2 * ku) * Polynomial.X ^ (n₀ + 1) +
        Polynomial.C (9 * u2 * akt) * Polynomial.X ^ 3).coeff (n₀ + 1) =
        18 * t2 * ku := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      have hne1 : n₀ + 1 ≠ n₀ + 3 := by omega
      have hne3 : n₀ + 1 ≠ 3 := by omega
      simp only [hne1, hne3, ↓reduceIte, zero_add, add_zero]
      rw [hs_neg]
      ring
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    have hne0 : (18 * t2 * ku : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht2.ne') hku
    exact hne0 hcoeff.symm
  · have hs_pos : s = 1 := by
      have hm_even : n₀ - 1 = 2 * k := by omega
      dsimp only [s]
      rw [hm_even, pow_mul]
      norm_num
    have hcoeff : (Polynomial.C (3 * (2 * s + 2) * u2 * ku) * Polynomial.X ^ (n₀ + 3) +
        Polynomial.C (3 * (-4 * s + 2) * t2 * ku) * Polynomial.X ^ (n₀ + 1) +
        Polynomial.C (9 * u2 * akt) * Polynomial.X ^ 3).coeff (n₀ + 3) =
        12 * u2 * ku := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      have hne1 : n₀ + 3 ≠ n₀ + 1 := by omega
      have hne3 : n₀ + 3 ≠ 3 := by omega
      simp only [hne1, hne3, ↓reduceIte, add_zero]
      rw [hs_pos]
      ring
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    have hne0 : (12 * u2 * ku : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hu2.ne') hku
    exact hne0 hcoeff.symm

/-- The exceptional locus `{p : Fin 3 → ℝ | MvPolynomial.eval p (case4BadPoly u2 t2 ku kt n₀) = 0}`
has Lebesgue `volume` zero whenever `0 < u2`, `0 < t2`, `ku ≠ 0`, and `3 ≤ n₀`. -/
theorem case4_bad_locus_measure_zero {u2 t2 ku kt : ℝ} {n₀ : ℕ}
    (hu2 : 0 < u2) (ht2 : 0 < t2) (hku : ku ≠ 0) (hn₀ : 3 ≤ n₀) :
    volume {p : Fin 3 → ℝ | MvPolynomial.eval p (case4BadPoly u2 t2 ku kt n₀) = 0} = 0 :=
  MvPolynomial.volume_setOfPred_eval_eq_zero (case4BadPoly u2 t2 ku kt n₀)
    (case4BadPoly_ne_zero hu2 ht2 hku hn₀)

private lemma case4BadPoly_eval_eq (α₁ α₂ γ u2 t2 ku kt : ℝ) {n₀ : ℕ} (hn₀ : 3 ≤ n₀)
    (hsum : α₁ + α₂ ≠ 0) :
    let b := -2 * γ / (α₁ + α₂)
    let a₁ := b * α₁ + γ
    let a₂ := b * α₂ + γ
    let c₁ := α₁ * a₁ * u2 + b * t2
    let c₂ := α₂ * a₂ * u2 + b * t2
    let p₁ := α₁ * a₁ ^ (n₀ - 1) * ku + b ^ (n₀ - 1) * kt
    let p₂ := α₂ * a₂ ^ (n₀ - 1) * ku + b ^ (n₀ - 1) * kt
    (α₁ + α₂) ^ (n₀ + 1) * (c₁ * p₂ - c₂ * p₁) =
      MvPolynomial.eval ![α₁, α₂, γ] (case4BadPoly u2 t2 ku kt n₀) := by
  intro b a₁ a₂ c₁ c₂ p₁ p₂
  set r : ℝ := γ / (α₁ + α₂)
  have hb : b = r * (-2) := by dsimp [b, r]; ring
  have ha₁ : a₁ = r * (α₂ - α₁) := by
    dsimp [a₁, b, r]
    field_simp [hsum]
    ring
  have ha₂ : a₂ = r * (-(α₂ - α₁)) := by
    dsimp [a₂, b, r]
    field_simp [hsum]
    ring
  have hc₁ : c₁ = r * (α₁ * (α₂ - α₁) * u2 - 2 * t2) := by
    dsimp [c₁]
    rw [ha₁, hb]
    ring
  have hc₂ : c₂ = r * (-α₂ * (α₂ - α₁) * u2 - 2 * t2) := by
    dsimp [c₂]
    rw [ha₂, hb]
    ring
  have hp₁ : p₁ = r ^ (n₀ - 1) * (α₁ * (α₂ - α₁) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt) := by
    dsimp [p₁]
    rw [ha₁, hb, mul_pow, mul_pow]
    ring
  have hp₂ : p₂ =
      r ^ (n₀ - 1) * (α₂ * (-(α₂ - α₁)) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt) := by
    dsimp [p₂]
    rw [ha₂, hb, mul_pow, mul_pow]
    ring
  have hr_pow : r * r ^ (n₀ - 1) = γ ^ n₀ / (α₁ + α₂) ^ n₀ := by
    have hn_succ : n₀ - 1 + 1 = n₀ := by omega
    rw [← pow_succ', hn_succ, div_pow]
  have hsum_pow : (α₁ + α₂) ^ (n₀ + 1) = (α₁ + α₂) * (α₁ + α₂) ^ n₀ := by
    rw [pow_succ']
  have hpow_ne : (α₁ + α₂) ^ n₀ ≠ 0 := pow_ne_zero n₀ hsum
  simp only [case4BadPoly_def, map_mul, map_add, map_sub, map_neg, map_pow,
    eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [hc₁, hc₂, hp₁, hp₂]
  calc (α₁ + α₂) ^ (n₀ + 1) *
        (r * (α₁ * (α₂ - α₁) * u2 - 2 * t2) *
            (r ^ (n₀ - 1) * (α₂ * (-(α₂ - α₁)) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt)) -
          r * (-α₂ * (α₂ - α₁) * u2 - 2 * t2) *
            (r ^ (n₀ - 1) * (α₁ * (α₂ - α₁) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt)))
      = (α₁ + α₂) ^ (n₀ + 1) * (r * r ^ (n₀ - 1)) *
          ((α₁ * (α₂ - α₁) * u2 - 2 * t2) *
              (α₂ * (-(α₂ - α₁)) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt) -
            (-α₂ * (α₂ - α₁) * u2 - 2 * t2) *
              (α₁ * (α₂ - α₁) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt)) := by ring
    _ = ((α₁ + α₂) * γ ^ n₀) *
          ((α₁ * (α₂ - α₁) * u2 - 2 * t2) *
              (α₂ * (-(α₂ - α₁)) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt) -
            (-α₂ * (α₂ - α₁) * u2 - 2 * t2) *
              (α₁ * (α₂ - α₁) ^ (n₀ - 1) * ku + (-2 : ℝ) ^ (n₀ - 1) * kt)) := by
          rw [hr_pow, hsum_pow]
          congr 1
          field_simp [hpow_ne]
    _ = _ := by ring

end BadLocus

/-! ### Correctness of `algCase4` and almost-everywhere identifiability (`th:case 4`) -/

section MainTheorem

/-- When `α₁ + α₂ = 0` and `γ ≠ 0`, `algCase4` recovers `M₁.β` directly from the linear root. -/
theorem algCase4_eq_beta_of_add_eq_zero (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hsum : M₁.α + M₂.α = 0) (hγ : M₁.γ ≠ 0) :
    algCase4 M₁.obsDist M₂.obsDist = M₁.β := by
  obtain ⟨_, hP, hM⟩ := (case4_roots_eq M₁ M₂ hF hβ).2 hsum hγ
  rw [algCase4_def]
  dsimp only
  split_ifs <;> first | exact hP | exact hM

private lemma algCase4_pick_of_lt {μ₁ μ₂ : Measure (ℝ × ℝ)} {β βstar : ℝ}
    (hroots : (case4RootPlus μ₁ μ₂ = β ∧ case4RootMinus μ₁ μ₂ = βstar) ∨
      (case4RootMinus μ₁ μ₂ = β ∧ case4RootPlus μ₁ μ₂ = βstar))
    (hβ_ne : β ≠ βstar)
    (hlt : case4MinOrder μ₁ μ₂ βstar < case4MinOrder μ₁ μ₂ β) :
    algCase4 μ₁ μ₂ = β := by
  rw [algCase4_def]
  dsimp only
  rcases hroots with ⟨hrP, hrM⟩ | ⟨hrM, hrP⟩
  · rw [hrP, hrM]
    split_ifs <;> first | rfl | exact absurd hlt.ne' ‹_›
  · rw [hrP, hrM]
    split_ifs <;> first
      | rfl | exact absurd ‹_› hβ_ne.symm | exact absurd hlt.ne ‹_› | exact absurd ‹_› hlt.not_gt

private lemma algCase4_pick_of_score {μ₁ μ₂ : Measure (ℝ × ℝ)} {β βstar : ℝ} {n₀ : ℕ}
    (hroots : (case4RootPlus μ₁ μ₂ = β ∧ case4RootMinus μ₁ μ₂ = βstar) ∨
      (case4RootMinus μ₁ μ₂ = β ∧ case4RootPlus μ₁ μ₂ = βstar))
    (hβ_ne : β ≠ βstar) (hn1 : case4MinOrder μ₁ μ₂ β = n₀)
    (hn2 : case4MinOrder μ₁ μ₂ βstar = n₀) (hs1 : case4Score μ₁ μ₂ β n₀ = 0)
    (hs2 : 0 < case4Score μ₁ μ₂ βstar n₀) :
    algCase4 μ₁ μ₂ = β := by
  rw [algCase4_def]
  dsimp only
  rcases hroots with ⟨hrP, hrM⟩ | ⟨hrM, hrP⟩
  · rw [hrP, hrM, hn1, hn2, hs1]
    split_ifs
    · exact absurd ‹_› hβ_ne
    · exact absurd rfl ‹_›
    · exact absurd rfl ‹_›
    · rfl
    · exact absurd hs2.le ‹_›
  · rw [hrP, hrM, hn1, hn2, hs1]
    split_ifs
    · exact absurd ‹_› hβ_ne.symm
    · exact absurd rfl ‹_›
    · exact absurd rfl ‹_›
    · exact absurd ‹_› (not_le_of_gt hs2)
    · rfl

private lemma minimalNonGaussOrder_spec (M : ConfLinearSCM.{u})
    (hng : HasNonGaussianMoment M.εu M.P) :
    3 ≤ minimalNonGaussOrder M.εu M.P ∧
      cumulant M.εu (minimalNonGaussOrder M.εu M.P) M.P ≠ 0 ∧
      ∀ j : ℕ, 3 ≤ j → j < minimalNonGaussOrder M.εu M.P → cumulant M.εu j M.P = 0 :=
  minimalNonGaussOrder_spec_of_exists
    ((hasNonGaussianMoment_iff_exists_cumulant_ne_zero M.zero_mem_interior_integrableExpSet_εu
      M.mean_εu).mp hng)

private lemma case4MinOrder_at_beta (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P) (hγ : M₁.γ ≠ 0) :
    case4MinOrder M₁.obsDist M₂.obsDist M₁.β = minimalNonGaussOrder M₁.εu M₁.P := by
  obtain ⟨hα_ne, hγ_eq, hU, _, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  obtain ⟨hn₀_ge, hku_ne, hvanU⟩ := minimalNonGaussOrder_spec M₁ hng
  set n₀ := minimalNonGaussOrder M₁.εu M₁.P
  have hvanU₂ : ∀ j : ℕ, 3 ≤ j → j < n₀ → cumulant M₂.εu j M₂.P = 0 := fun j hj3 hjn ↦ by
    rw [← cumulant_congr_identDistrib hU j]
    exact hvanU j hj3 hjn
  have hphi_n₀ : case4Phi1 M₁.obsDist M₁.β n₀ ≠ 0 ∨ case4Phi2 M₂.obsDist M₁.β n₀ ≠ 0 := by
    have h1 : case4Phi1 M₁.obsDist M₁.β n₀ = M₁.α * M₁.γ ^ (n₀ - 1) * cumulant M₁.εu n₀ M₁.P :=
      case4Phi_eq_at_beta M₁ hn₀_ge hvanU
    have h2 : case4Phi2 M₂.obsDist M₁.β n₀ = M₂.α * M₁.γ ^ (n₀ - 1) * cumulant M₁.εu n₀ M₁.P := by
      rw [case4Phi2_def, hβ, case4Phi_eq_at_beta M₂ hn₀_ge hvanU₂,
        ← cumulant_congr_identDistrib hU n₀, hγ_eq]
    have hnz : M₁.γ ^ (n₀ - 1) * cumulant M₁.εu n₀ M₁.P ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hγ) hku_ne
    rcases ne_or_eq M₁.α 0 with hα1 | hα1
    · left; rw [h1, mul_assoc]; exact mul_ne_zero hα1 hnz
    · have hα2 : M₂.α ≠ 0 := by rw [hα1] at hα_ne; exact hα_ne.symm
      right; rw [h2, mul_assoc]; exact mul_ne_zero hα2 hnz
  apply le_antisymm
  · exact case4MinOrder_le hn₀_ge hphi_n₀
  · by_contra hlt
    have hm_lt : case4MinOrder M₁.obsDist M₂.obsDist M₁.β < n₀ := Nat.lt_of_not_le hlt
    have hm_spec := case4MinOrder_spec ⟨n₀, hn₀_ge, hphi_n₀⟩
    set m := case4MinOrder M₁.obsDist M₂.obsDist M₁.β
    have hvanUm : ∀ j : ℕ, 3 ≤ j → j < m → cumulant M₁.εu j M₁.P = 0 :=
      fun j hj3 hjm ↦ hvanU j hj3 (hjm.trans hm_lt)
    have hvanU₂m : ∀ j : ℕ, 3 ≤ j → j < m → cumulant M₂.εu j M₂.P = 0 :=
      fun j hj3 hjm ↦ hvanU₂ j hj3 (hjm.trans hm_lt)
    have h1 : case4Phi1 M₁.obsDist M₁.β m = 0 := by
      rw [case4Phi1_def, case4Phi_eq_at_beta M₁ hm_spec.1 hvanUm,
        hvanU m hm_spec.1 hm_lt, mul_zero]
    have h2 : case4Phi2 M₂.obsDist M₁.β m = 0 := by
      rw [case4Phi2_def, hβ, case4Phi_eq_at_beta M₂ hm_spec.1 hvanU₂m,
        hvanU₂ m hm_spec.1 hm_lt, mul_zero]
    rcases hm_spec.2 with hne1 | hne2
    · exact hne1 h1
    · exact hne2 h2

private lemma case4_order_and_score (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hsum_ne : M₁.α + M₂.α ≠ 0) (hγ_ne : M₁.γ ≠ 0) :
    let n₀ := minimalNonGaussOrder M₁.εu M₁.P
    let βstar := M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)
    let u2 := ∫ ω, M₁.εu ω ^ 2 ∂M₁.P
    let t2 := ∫ ω, M₁.εt ω ^ 2 ∂M₁.P
    let ku := cumulant M₁.εu n₀ M₁.P
    let kt := cumulant M₁.εt n₀ M₁.P
    case4MinOrder M₁.obsDist M₂.obsDist M₁.β = n₀ ∧
      case4Score M₁.obsDist M₂.obsDist M₁.β n₀ = 0 ∧
      3 ≤ case4MinOrder M₁.obsDist M₂.obsDist βstar ∧
      case4MinOrder M₁.obsDist M₂.obsDist βstar ≤ n₀ ∧
      (case4MinOrder M₁.obsDist M₂.obsDist βstar = n₀ →
        MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ] (case4BadPoly u2 t2 ku kt n₀) ≠ 0 →
          0 < case4Score M₁.obsDist M₂.obsDist βstar n₀) := by
  classical
  dsimp only
  set n₀ := minimalNonGaussOrder M₁.εu M₁.P
  set βstar : ℝ := M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)
  set u2 := ∫ ω, M₁.εu ω ^ 2 ∂M₁.P
  set t2 := ∫ ω, M₁.εt ω ^ 2 ∂M₁.P
  set ku := cumulant M₁.εu n₀ M₁.P
  set kt := cumulant M₁.εt n₀ M₁.P
  obtain ⟨hα_ne, hγ_eq, hU, hT, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  obtain ⟨hn₀_ge, hku_ne, hvanU⟩ := minimalNonGaussOrder_spec M₁ hng
  have hn_true : case4MinOrder M₁.obsDist M₂.obsDist M₁.β = n₀ :=
    case4MinOrder_at_beta M₁ M₂ hF hβ hng hγ_ne
  have hu2_eq : ∫ ω, M₂.εu ω ^ 2 ∂M₂.P = u2 := (integral_sq_eq_of_identDistrib hU).symm
  have ht2_eq : ∫ ω, M₂.εt ω ^ 2 ∂M₂.P = t2 := (integral_sq_eq_of_identDistrib hT).symm
  have hscore_true : case4Score M₁.obsDist M₂.obsDist M₁.β n₀ = 0 := by
    have hc1 : ∫ p : ℝ × ℝ, (p.2 - M₁.β * p.1) * p.1 ∂M₁.obsDist = M₁.α * M₁.γ * u2 := by
      rw [case4CrossCov_eq, sub_self]; ring
    have hc2 : ∫ p : ℝ × ℝ, (p.2 - M₁.β * p.1) * p.1 ∂M₂.obsDist = M₂.α * M₁.γ * u2 := by
      rw [case4CrossCov_eq, hβ, sub_self, hu2_eq, hγ_eq]; ring
    have hvanU₂ : ∀ j : ℕ, 3 ≤ j → j < n₀ → cumulant M₂.εu j M₂.P = 0 := fun j hj3 hjn ↦ by
      rw [← cumulant_congr_identDistrib hU j]
      exact hvanU j hj3 hjn
    have hp1 : case4Phi1 M₁.obsDist M₁.β n₀ = M₁.α * M₁.γ ^ (n₀ - 1) * ku :=
      case4Phi_eq_at_beta M₁ hn₀_ge hvanU
    have hp2 : case4Phi2 M₂.obsDist M₁.β n₀ = M₂.α * M₁.γ ^ (n₀ - 1) * ku := by
      rw [case4Phi2_def, hβ, case4Phi_eq_at_beta M₂ hn₀_ge hvanU₂,
        ← cumulant_congr_identDistrib hU n₀, hγ_eq]
    rw [case4Score_def, hc1, hc2, hp1, hp2]
    have hdiff0 : (M₁.α * M₁.γ * u2) * (M₂.α * M₁.γ ^ (n₀ - 1) * ku) -
        (M₂.α * M₁.γ * u2) * (M₁.α * M₁.γ ^ (n₀ - 1) * ku) = 0 := by ring
    rw [hdiff0, abs_zero]
  have hβ_ne : M₁.β ≠ βstar := by
    intro h0
    have hdiv : 2 * M₁.γ / (M₁.α + M₂.α) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · exact hγ_ne (by linarith)
    · exact hsum_ne hden
  have hb_eq : M₁.β - βstar = -2 * M₁.γ / (M₁.α + M₂.α) := by dsimp [βstar]; ring
  have hb_ne : M₁.β - βstar ≠ 0 := sub_ne_zero.mpr hβ_ne
  have ha1_eq : (M₁.β - βstar) * M₁.α + M₁.γ = M₁.γ * (M₂.α - M₁.α) / (M₁.α + M₂.α) := by
    rw [hb_eq]; field_simp [hsum_ne]; ring
  have ha2_eq : (M₁.β - βstar) * M₂.α + M₁.γ = -(M₁.γ * (M₂.α - M₁.α) / (M₁.α + M₂.α)) := by
    rw [hb_eq]; field_simp [hsum_ne]; ring
  have ha1_ne : (M₁.β - βstar) * M₁.α + M₁.γ ≠ 0 := by
    rw [ha1_eq]
    exact div_ne_zero (mul_ne_zero hγ_ne (sub_ne_zero.mpr hα_ne.symm)) hsum_ne
  refine ⟨hn_true, hscore_true, ?_⟩
  by_cases ht_early : ∃ m : ℕ, 3 ≤ m ∧ m < n₀ ∧ cumulant M₁.εt m M₁.P ≠ 0
  · let m₀ := Nat.find ht_early
    have hm₀_spec : 3 ≤ m₀ ∧ m₀ < n₀ ∧ cumulant M₁.εt m₀ M₁.P ≠ 0 := Nat.find_spec ht_early
    have hm₀_vanT : ∀ j : ℕ, 3 ≤ j → j < m₀ → cumulant M₁.εt j M₁.P = 0 := fun j hj3 hjm ↦ by
      by_contra hne
      exact Nat.find_min ht_early hjm ⟨hj3, hjm.trans hm₀_spec.2.1, hne⟩
    have hm₀_vanU : ∀ j : ℕ, 3 ≤ j → j < m₀ → cumulant M₁.εu j M₁.P = 0 :=
      fun j hj3 hjm ↦ hvanU j hj3 (hjm.trans hm₀_spec.2.1)
    have hphi1_m₀ : case4Phi1 M₁.obsDist βstar m₀ =
        (M₁.β - βstar) ^ (m₀ - 1) * cumulant M₁.εt m₀ M₁.P := by
      have h := (case4Phi_eq M₁ M₂ hF hβ βstar hm₀_spec.1 hm₀_vanU hm₀_vanT).1
      rw [hvanU m₀ hm₀_spec.1 hm₀_spec.2.1, mul_zero, zero_add] at h
      exact h
    have hphi1_ne : case4Phi1 M₁.obsDist βstar m₀ ≠ 0 := by
      rw [hphi1_m₀]; exact mul_ne_zero (pow_ne_zero _ hb_ne) hm₀_spec.2.2
    have h3_star : 3 ≤ case4MinOrder M₁.obsDist M₂.obsDist βstar :=
      (case4MinOrder_spec ⟨m₀, hm₀_spec.1, Or.inl hphi1_ne⟩).1
    have hlt_star : case4MinOrder M₁.obsDist M₂.obsDist βstar < n₀ :=
      lt_of_le_of_lt (case4MinOrder_le hm₀_spec.1 (Or.inl hphi1_ne)) hm₀_spec.2.1
    exact ⟨h3_star, hlt_star.le, fun heq _ ↦ absurd heq hlt_star.ne⟩
  · have hvanT : ∀ j : ℕ, 3 ≤ j → j < n₀ → cumulant M₁.εt j M₁.P = 0 := fun j hj3 hjn ↦ by
      by_contra hne
      exact ht_early ⟨j, hj3, hjn, hne⟩
    obtain ⟨hphi1_n₀, hphi2_n₀⟩ := case4Phi_eq M₁ M₂ hF hβ βstar hn₀_ge hvanU hvanT
    have hdiff_phi : case4Phi1 M₁.obsDist βstar n₀ - case4Phi2 M₂.obsDist βstar n₀ ≠ 0 := by
      rw [hphi1_n₀, hphi2_n₀]
      have hneg_a2 : ((M₁.β - βstar) * M₂.α + M₁.γ) =
          (-1 : ℝ) * ((M₁.β - βstar) * M₁.α + M₁.γ) := by
        rw [ha2_eq, ha1_eq]; ring
      have hfactor :
          (M₁.α * ((M₁.β - βstar) * M₁.α + M₁.γ) ^ (n₀ - 1) * ku +
              (M₁.β - βstar) ^ (n₀ - 1) * kt) -
            (M₂.α * ((M₁.β - βstar) * M₂.α + M₁.γ) ^ (n₀ - 1) * ku +
              (M₁.β - βstar) ^ (n₀ - 1) * kt) =
            (M₁.α - M₂.α * (-1 : ℝ) ^ (n₀ - 1)) *
              ((M₁.β - βstar) * M₁.α + M₁.γ) ^ (n₀ - 1) * ku := by
        rw [hneg_a2, mul_pow]
        ring
      change (M₁.α * ((M₁.β - βstar) * M₁.α + M₁.γ) ^ (n₀ - 1) * ku +
            (M₁.β - βstar) ^ (n₀ - 1) * kt) -
          (M₂.α * ((M₁.β - βstar) * M₂.α + M₁.γ) ^ (n₀ - 1) * ku +
            (M₁.β - βstar) ^ (n₀ - 1) * kt) ≠ 0
      rw [hfactor]
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ ha1_ne)) hku_ne
      rcases Nat.even_or_odd n₀ with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm_odd : n₀ - 1 = 2 * (k - 1) + 1 := by omega
        rw [hm_odd, pow_succ, pow_mul]; norm_num; exact hsum_ne
      · have hm_even : n₀ - 1 = 2 * k := by omega
        rw [hm_even, pow_mul]; norm_num; exact sub_ne_zero.mpr hα_ne
    have hphi_nz : case4Phi1 M₁.obsDist βstar n₀ ≠ 0 ∨ case4Phi2 M₂.obsDist βstar n₀ ≠ 0 := by
      by_contra hboth
      have h1 : case4Phi1 M₁.obsDist βstar n₀ = 0 := by
        by_contra h; exact hboth (Or.inl h)
      have h2 : case4Phi2 M₂.obsDist βstar n₀ = 0 := by
        by_contra h; exact hboth (Or.inr h)
      exact hdiff_phi (by rw [h1, h2, sub_zero])
    have hn_star : case4MinOrder M₁.obsDist M₂.obsDist βstar = n₀ := by
      apply le_antisymm
      · exact case4MinOrder_le hn₀_ge hphi_nz
      · by_contra hlt
        have hm_lt : case4MinOrder M₁.obsDist M₂.obsDist βstar < n₀ := Nat.lt_of_not_le hlt
        have hm_spec := case4MinOrder_spec ⟨n₀, hn₀_ge, hphi_nz⟩
        set m := case4MinOrder M₁.obsDist M₂.obsDist βstar
        have hm_vanU : ∀ j : ℕ, 3 ≤ j → j < m → cumulant M₁.εu j M₁.P = 0 :=
          fun j hj3 hjm ↦ hvanU j hj3 (hjm.trans hm_lt)
        have hm_vanT : ∀ j : ℕ, 3 ≤ j → j < m → cumulant M₁.εt j M₁.P = 0 :=
          fun j hj3 hjm ↦ hvanT j hj3 (hjm.trans hm_lt)
        obtain ⟨h1, h2⟩ := case4Phi_eq M₁ M₂ hF hβ βstar hm_spec.1 hm_vanU hm_vanT
        rw [hvanU m hm_spec.1 hm_lt, hvanT m hm_spec.1 hm_lt,
          mul_zero, mul_zero, add_zero] at h1 h2
        rcases hm_spec.2 with hne1 | hne2
        · exact hne1 h1
        · exact hne2 h2
    refine ⟨hn_star ▸ hn₀_ge, hn_star.le, fun _ hgood ↦ ?_⟩
    have hc1 : ∫ p : ℝ × ℝ, (p.2 - βstar * p.1) * p.1 ∂M₁.obsDist =
        M₁.α * ((M₁.β - βstar) * M₁.α + M₁.γ) * u2 + (M₁.β - βstar) * t2 :=
      case4CrossCov_eq M₁ βstar
    have hc2 : ∫ p : ℝ × ℝ, (p.2 - βstar * p.1) * p.1 ∂M₂.obsDist =
        M₂.α * ((M₁.β - βstar) * M₂.α + M₁.γ) * u2 + (M₁.β - βstar) * t2 := by
      rw [case4CrossCov_eq M₂ βstar, hβ, hγ_eq, hu2_eq, ht2_eq]
    rw [case4Score_def, hc1, hc2, hphi1_n₀, hphi2_n₀]
    have hev := case4BadPoly_eval_eq M₁.α M₂.α M₁.γ u2 t2 ku kt hn₀_ge hsum_ne
    dsimp only at hev
    rw [← hb_eq] at hev
    have hprod_ne : (M₁.α + M₂.α) ^ (n₀ + 1) *
        ((M₁.α * ((M₁.β - βstar) * M₁.α + M₁.γ) * u2 + (M₁.β - βstar) * t2) *
            (M₂.α * ((M₁.β - βstar) * M₂.α + M₁.γ) ^ (n₀ - 1) * ku +
              (M₁.β - βstar) ^ (n₀ - 1) * kt) -
          (M₂.α * ((M₁.β - βstar) * M₂.α + M₁.γ) * u2 + (M₁.β - βstar) * t2) *
            (M₁.α * ((M₁.β - βstar) * M₁.α + M₁.γ) ^ (n₀ - 1) * ku +
              (M₁.β - βstar) ^ (n₀ - 1) * kt)) ≠ 0 := by
      rw [hev]; exact hgood
    exact abs_pos.mpr (right_ne_zero_of_mul hprod_ne)

private lemma case4_good_params (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    M₁.α + M₂.α ≠ 0 ∧ M₁.γ ≠ 0 := by
  dsimp only at hgood
  have hn₀_ge : 3 ≤ minimalNonGaussOrder M₁.εu M₁.P :=
    (minimalNonGaussOrder_spec M₁ hng).1
  refine ⟨fun h0 ↦ hgood ?_, fun h0 ↦ hgood ?_⟩
  · simp [case4BadPoly_def, h0]
  · have hpow0 : (0 : ℝ) ^ minimalNonGaussOrder M₁.εu M₁.P = 0 := zero_pow (by omega)
    simp [case4BadPoly_def, h0, hpow0]

/-- Correctness of `algCase4`: off the polynomial exceptional locus in `(α₁, α₂, γ)`,
`algCase4 M₁.obsDist M₂.obsDist = M₁.β`. -/
theorem algCase4_eq_beta (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    algCase4 M₁.obsDist M₂.obsDist = M₁.β := by
  obtain ⟨hsum_ne, hγ_ne⟩ := case4_good_params M₁ M₂ hng hgood
  have hβ_ne : M₁.β ≠ M₁.β + 2 * M₁.γ / (M₁.α + M₂.α) := by
    intro h0
    have hdiv : 2 * M₁.γ / (M₁.α + M₂.α) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · exact hγ_ne (by linarith)
    · exact hsum_ne hden
  have hroots := (case4_roots_eq M₁ M₂ hF hβ).1 hsum_ne
  obtain ⟨hn_true, hscore_true, _, hle, heq_imp⟩ :=
    case4_order_and_score M₁ M₂ hF hβ hng hsum_ne hγ_ne
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact algCase4_pick_of_lt hroots hβ_ne (hn_true ▸ hlt)
  · exact algCase4_pick_of_score hroots hβ_ne hn_true heq hscore_true (heq_imp heq hgood)

/-- **Theorem 3.4 (`th:case 4`)**: When `F(M₁, M₂) = {α}` and `εu` is non-Gaussian, the
treatment effect `β` is identifiable from `(M₁.obsDist, M₂.obsDist)` off the Lebesgue-null
zero locus of `case4BadPoly`. -/
theorem thm_case4_ae_identifiable (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    IdentifiableInClass
      (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
        nonInvariantFactors A B = {.alpha}) M₁ M₂ := by
  rw [identifiableInClass_iff]
  intro A B hFAB hβAB hobsA hobsB
  obtain ⟨hsum_ne, hγ_ne⟩ := case4_good_params M₁ M₂ hng hgood
  obtain ⟨hα_ne, _, _, _, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  set βstar : ℝ := M₁.β + 2 * M₁.γ / (M₁.α + M₂.α)
  have hβ_ne : M₁.β ≠ βstar := by
    intro h0
    have hdiv : 2 * M₁.γ / (M₁.α + M₂.α) = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hnum | hden
    · exact hγ_ne (by linarith)
    · exact hsum_ne hden
  have hroots := (case4_roots_eq M₁ M₂ hF hβ).1 hsum_ne
  obtain ⟨hn_true, _, h3_star, hle_star, heq_imp⟩ :=
    case4_order_and_score M₁ M₂ hF hβ hng hsum_ne hγ_ne
  have hQuadA_ne : case4QuadA A.obsDist B.obsDist ≠ 0 := by
    rw [hobsA, hobsB, (case4Quad_eq M₁ M₂ hF hβ).1,
      show M₁.α ^ 2 - M₂.α ^ 2 = (M₁.α - M₂.α) * (M₁.α + M₂.α) by ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hα_ne) hsum_ne) M₁.var_pos_εu.ne'
  have hsumAB : A.α + B.α ≠ 0 := by
    intro h0
    apply hQuadA_ne
    rw [(case4Quad_eq A B hFAB hβAB).1,
      show A.α ^ 2 - B.α ^ 2 = (A.α - B.α) * (A.α + B.α) by ring, h0, mul_zero, zero_mul]
  have hrootsAB := (case4_roots_eq A B hFAB hβAB).1 hsumAB
  rw [hobsA, hobsB] at hrootsAB
  set βstarAB : ℝ := A.β + 2 * A.γ / (A.α + B.α)
  have hr_ne : case4RootPlus M₁.obsDist M₂.obsDist ≠ case4RootMinus M₁.obsDist M₂.obsDist := by
    rcases hroots with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hβ_ne
    · rw [h1, h2]; exact hβ_ne.symm
  have hAB_ne : A.β ≠ βstarAB := by
    rcases hrootsAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hr_ne
    · rw [← h1, ← h2]; exact hr_ne.symm
  have hγAB : A.γ ≠ 0 := by
    intro h0
    apply hAB_ne
    dsimp [βstarAB]
    rw [h0, mul_zero, zero_div, add_zero]
  by_contra hA_ne
  have hpair : A.β = βstar ∧ A.β + 2 * A.γ / (A.α + B.α) = M₁.β := by
    rcases hroots with ⟨hP, hM⟩ | ⟨hM, hP⟩ <;> rcases hrootsAB with ⟨hPA, hMA⟩ | ⟨hMA, hPA⟩
    · have h1 : A.β = M₁.β := hPA.symm.trans hP
      exact absurd h1 hA_ne
    · exact ⟨hMA.symm.trans hM, hPA.symm.trans hP⟩
    · exact ⟨hPA.symm.trans hP, hMA.symm.trans hM⟩
    · have h1 : A.β = M₁.β := hMA.symm.trans hM
      exact absurd h1 hA_ne
  by_cases hngA : HasNonGaussianMoment A.εu A.P
  · obtain ⟨hn_A, hscore_A, _, hle_A, _⟩ :=
      case4_order_and_score A B hFAB hβAB hngA hsumAB hγAB
    rw [hobsA, hobsB] at hn_A hscore_A hle_A
    rw [hpair.2, hn_true] at hle_A
    rw [hpair.1] at hn_A hscore_A
    have hn_eq : minimalNonGaussOrder A.εu A.P = minimalNonGaussOrder M₁.εu M₁.P :=
      le_antisymm (hn_A ▸ hle_star) hle_A
    have hstar_eq : case4MinOrder M₁.obsDist M₂.obsDist βstar = minimalNonGaussOrder M₁.εu M₁.P :=
      hn_A.trans hn_eq
    have hpos : 0 < case4Score M₁.obsDist M₂.obsDist βstar (minimalNonGaussOrder M₁.εu M₁.P) :=
      (heq_imp hstar_eq) hgood
    rw [hn_eq] at hscore_A
    exact hpos.ne' hscore_A
  · have hvanU_all : ∀ n : ℕ, 3 ≤ n → cumulant A.εu n A.P = 0 := by
      intro n hn
      by_contra hne
      apply hngA
      exact (hasNonGaussianMoment_iff_exists_cumulant_ne_zero
        A.zero_mem_interior_integrableExpSet_εu A.mean_εu).mpr ⟨n, hn, hne⟩
    obtain ⟨_, _, hU_AB, _, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff A B).mp hFAB
    have hvanU_B : ∀ n : ℕ, 3 ≤ n → cumulant B.εu n B.P = 0 := fun n hn ↦ by
      rw [← cumulant_congr_identDistrib hU_AB n]
      exact hvanU_all n hn
    have hmin0 : case4MinOrder A.obsDist B.obsDist A.β = 0 := by
      refine case4MinOrder_eq_zero_of_forall fun n hn ↦ ⟨?_, ?_⟩
      · rw [case4Phi1_def, case4Phi_eq_at_beta A hn (fun j hj _ ↦ hvanU_all j hj),
          hvanU_all n hn, mul_zero]
      · rw [case4Phi2_def, hβAB, case4Phi_eq_at_beta B hn (fun j hj _ ↦ hvanU_B j hj),
          hvanU_B n hn, mul_zero]
    rw [hobsA, hobsB, hpair.1] at hmin0
    dsimp only [βstar] at hmin0
    omega

end MainTheorem

end Papers.arxiv_2506_11756

