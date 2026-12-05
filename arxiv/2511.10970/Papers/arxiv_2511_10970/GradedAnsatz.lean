module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Papers.arxiv_2511_10970.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Graded Left-Symmetric Ansatz, Compatibility System, and Constructive Solutions

This module formalizes the graded bilinear ansatz (3.2), the compatibility characterization system
(3.3), the Virasoro ansatz (3.4), and the constructive sufficiency theorem for compatible
left-symmetric algebraic structures on the generalized loop Heisenberg-Virasoro algebra
$\mathcal{L}(\Gamma)$ over $\mathbb{C}$ associated with an additive subgroup
$\Gamma \le \mathbb{C}$, under standard Lean axioms.

## Main declarations

- **Graded ansatz (`gradedMul`, `IsGradedMul`)**:
  - `gradedMul`: the $\mathbb{C}$-bilinear multiplication on `GenLoopHeisenbergVirasoro Γ`
    associated to coefficient functions `a b c d e : Γ → ℤ → Γ → ℤ → ℂ`, together with
    evaluation lemmas on basis generators and coefficient injectivity `gradedMul_eq_iff`.
  - `IsGradedMul`: predicate asserting that a bilinear product has the graded form
    `gradedMul a b c d e`.
- **Characterization of graded compatible left-symmetric products (`GradedCompatibleSystem`,
  `PrintedSystem33`)**:
  - `PrintedSystem33`: the 12-equation system literally as printed in (3.3) of the source preprint.
  - `GradedCompatibleSystem`: the repaired 12-equation characterization of compatible
    left-symmetric products of graded form.
  - `isCompatibleLeftSymmetric_gradedMul_iff`: exact equivalence
    `IsCompatibleLeftSymmetric (gradedMul a b c d e) ↔ GradedCompatibleSystem a b c d e`
    for arbitrary `Γ : AddSubgroup ℂ`.
- **Virasoro-sector ansatz, unified `(m, κ, λ)` family, and constructive existence**:
  - `virAnsatz34`: the Virasoro-sector coefficients
    $a(\alpha,i,\beta,j) = -\beta(1+\varepsilon\beta)/(1+\varepsilon(\alpha+\beta))$.
  - `heisLeftCoeff`, `heisRightCoeff`, `heisVirCoeff`, `heisHeisCoeff`: the unified `(m, κ, λ)`
    coefficient family with mode-dependent `m : ℤ → ℂ` and `(κ, λ)` subject to
    `(∀ s, m s = 0) ∨ (κ = 0 ∧ λ = 0)`.
  - `paperGradedLSA`: the graded generalized loop Heisenberg-Virasoro left-symmetric algebra
    multiplication $\mathcal{A}$ of the source paper, equipped with `LeftPreLieRing` and
    `LeftPreLieAlgebra ℂ` instances via `LinearMap.BilinAlg`.
  - `gradedCompatibleSystem_unified`, `isCompatibleLeftSymmetric_unified`,
    `isCompatibleLeftSymmetric_paperGradedLSA`, `isCompatibleLeftSymmetric_paperGradedLSA_int`:
    constructive sufficiency theorems.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3:
  - Lines 452–459 (eq. (3.2)): `gradedMul`, `IsGradedMul`.
  - Lines 461–473 (Theorem 13, referred to in line 475's heading as Theorem 2; see also eq. (3.4)
    on line 647): `virAnsatz34`, `paperGradedLSA`, `isCompatibleLeftSymmetric_paperGradedLSA`,
    `isCompatibleLeftSymmetric_paperGradedLSA_int`.
  - Lines 476–643 (the first lemma of Section 3.1, 14th theorem-like environment, eq. (3.3)):
    `PrintedSystem33`, `GradedCompatibleSystem`, `isCompatibleLeftSymmetric_gradedMul_iff`.

## Formalization Notes

- **Printed fifth and eleventh equations in (3.3)**: `renqingyan1105.tex` line 483 prints
  $a(\alpha,i,\gamma,k)a(\beta,j,\alpha+\gamma,i+k)$ in place of
  $b(\alpha,i,\gamma,k)b(\beta,j,\alpha+\gamma,i+k)$ (derived in line 552 of the proof), and
  lines 489–490 / 630–638 place the $d \cdot c$ terms on swapped sides of the equality in the
  $(H, H, H)$ $H$-component. `GradedCompatibleSystem` states the exact 12-equation
  characterization equivalent to `IsCompatibleLeftSymmetric (gradedMul a b c d e)`, while
  `PrintedSystem33` records the literally printed system; compiling counterexamples are given in
  `Papers/arxiv_2511_10970/GradedCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

noncomputable section GradedAnsatz

variable {Γ : AddSubgroup ℂ}

/-- Graded multiplication formula on pairs of basis tags determined by five complex-valued
coefficient functions `a, b, c, d, e : Γ → ℤ → Γ → ℤ → ℂ`. -/
def gradedMulOnBasis (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    BasisTag Γ → BasisTag Γ → GenLoopHeisenbergVirasoro Γ
  | .vir α i, .vir β j => a α i β j • virGen (α + β) (i + j)
  | .vir α i, .heis β j => b α i β j • heisGen (α + β) (i + j)
  | .heis α i, .vir β j => c α i β j • heisGen (α + β) (i + j)
  | .heis α i, .heis β j =>
      d α i β j • virGen (α + β) (i + j) + e α i β j • heisGen (α + β) (i + j)

/-- $\mathbb{C}$-bilinear multiplication on `GenLoopHeisenbergVirasoro Γ` sending basis pairs
$(L_{\alpha,i}, L_{\beta,j})$, $(L_{\alpha,i}, H_{\beta,j})$, $(H_{\alpha,i}, L_{\beta,j})$, and
$(H_{\alpha,i}, H_{\beta,j})$ into weight $(\alpha + \beta, i + j)$ via `a, b, c, d, e`. -/
def gradedMul (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
  mkBilin (gradedMulOnBasis a b c d e)

/-- Definitional unfolding of `gradedMul`. -/
theorem gradedMul_def (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    gradedMul a b c d e = mkBilin (gradedMulOnBasis a b c d e) := rfl

@[simp, grind =]
theorem gradedMul_virGen_virGen (a b c d e : Γ → ℤ → Γ → ℤ → ℂ)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    gradedMul a b c d e (virGen α i) (virGen β j) = a α i β j • virGen (α + β) (i + j) := by
  rw [gradedMul_def, mkBilin_virGen_virGen]; rfl

@[simp, grind =]
theorem gradedMul_virGen_heisGen (a b c d e : Γ → ℤ → Γ → ℤ → ℂ)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    gradedMul a b c d e (virGen α i) (heisGen β j) = b α i β j • heisGen (α + β) (i + j) := by
  rw [gradedMul_def, mkBilin_virGen_heisGen]; rfl

@[simp, grind =]
theorem gradedMul_heisGen_virGen (a b c d e : Γ → ℤ → Γ → ℤ → ℂ)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    gradedMul a b c d e (heisGen α i) (virGen β j) = c α i β j • heisGen (α + β) (i + j) := by
  rw [gradedMul_def, mkBilin_heisGen_virGen]; rfl

@[simp, grind =]
theorem gradedMul_heisGen_heisGen (a b c d e : Γ → ℤ → Γ → ℤ → ℂ)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    gradedMul a b c d e (heisGen α i) (heisGen β j) =
      d α i β j • virGen (α + β) (i + j) + e α i β j • heisGen (α + β) (i + j) := by
  rw [gradedMul_def, mkBilin_heisGen_heisGen]; rfl

/-- Injectivity of `gradedMul` with respect to the five coefficient functions `a, b, c, d, e`. -/
theorem gradedMul_eq_iff {a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : Γ → ℤ → Γ → ℤ → ℂ} :
    gradedMul a₁ b₁ c₁ d₁ e₁ = gradedMul a₂ b₂ c₂ d₂ e₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext α i β j
    · have hc := congr_arg (fun f ↦ virCoord (α + β) (i + j) (f (virGen α i) (virGen β j))) h
      simpa using hc
    · have hc := congr_arg (fun f ↦ heisCoord (α + β) (i + j) (f (virGen α i) (heisGen β j))) h
      simpa using hc
    · have hc := congr_arg (fun f ↦ heisCoord (α + β) (i + j) (f (heisGen α i) (virGen β j))) h
      simpa using hc
    · have hc := congr_arg (fun f ↦ virCoord (α + β) (i + j) (f (heisGen α i) (heisGen β j))) h
      simpa using hc
    · have hc := congr_arg (fun f ↦ heisCoord (α + β) (i + j) (f (heisGen α i) (heisGen β j))) h
      simpa using hc
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Predicate stating that a $\mathbb{C}$-bilinear multiplication on
`GenLoopHeisenbergVirasoro Γ` has the basis-graded form `gradedMul a b c d e`. -/
def IsGradedMul (mul : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ) : Prop :=
  ∃ a b c d e, mul = gradedMul a b c d e

/-- Definitional unfolding of `IsGradedMul`. -/
theorem isGradedMul_def (mul : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ) :
    IsGradedMul mul = (∃ a b c d e, mul = gradedMul a b c d e) := rfl

end GradedAnsatz

/-! ### 1. Compatibility System, Equivalence, and Printed System -/

section System33

variable {Γ : AddSubgroup ℂ}

/-- The unedited 12-equation system on five coefficient functions
`a, b, c, d, e : Γ → ℤ → Γ → ℤ → ℂ`, retaining $a(\alpha,i,\gamma,k)a(\beta,j,\alpha+\gamma,i+k)$
in `eq5_printed` and swapped $d \cdot c$ terms in `eq11`. -/
structure PrintedSystem33 (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) : Prop where
  /-- Skew-adjusted difference $a(\alpha,i,\beta,j) - a(\beta,j,\alpha,i) = \alpha - \beta$. -/
  eq1 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
    a α i β j - a β j α i = (α : ℂ) - (β : ℂ)
  /-- Mixed difference identity $b(\alpha,i,\beta,j) - c(\beta,j,\alpha,i) = -\beta$. -/
  eq2 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
    b α i β j - c β j α i = -(β : ℂ)
  /-- Symmetry identity $d(\alpha,i,\beta,j) = d(\beta,j,\alpha,i)$. -/
  eq3a : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), d α i β j = d β j α i
  /-- Symmetry identity $e(\alpha,i,\beta,j) = e(\beta,j,\alpha,i)$. -/
  eq3b : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), e α i β j = e β j α i
  /-- Quadratic associator identity on $(L, L, L)$. -/
  eq4 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    a β j γ k * a α i (β + γ) (j + k) - a α i γ k * a β j (α + γ) (i + k) =
      ((α : ℂ) - (β : ℂ)) * a (α + β) (i + j) γ k
  /-- Unedited quadratic identity with $a \cdot a$ in the second product rather than $b \cdot b$. -/
  eq5_printed : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    b β j γ k * b α i (β + γ) (j + k) - a α i γ k * a β j (α + γ) (i + k) =
      ((α : ℂ) - (β : ℂ)) * b (α + β) (i + j) γ k
  /-- Quadratic associator identity on $(L, H, L)$. -/
  eq6 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * b α i (β + γ) (j + k) - a α i γ k * c β j (α + γ) (i + k) =
      -(β : ℂ) * c (α + β) (i + j) γ k
  /-- $L$-component quadratic associator identity on $(L, H, H)$. -/
  eq7 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    d β j γ k * a α i (β + γ) (j + k) - b α i γ k * d β j (α + γ) (i + k) =
      -(β : ℂ) * d (α + β) (i + j) γ k
  /-- $H$-component quadratic associator identity on $(L, H, H)$. -/
  eq8 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    e β j γ k * b α i (β + γ) (j + k) - b α i γ k * e β j (α + γ) (i + k) =
      -(β : ℂ) * e (α + β) (i + j) γ k
  /-- $L$-component quadratic associator identity on $(H, H, L)$. -/
  eq9 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * d α i (β + γ) (j + k) - c α i γ k * d β j (α + γ) (i + k) = 0
  /-- $H$-component quadratic associator identity on $(H, H, L)$. -/
  eq10 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * e α i (β + γ) (j + k) - c α i γ k * e β j (α + γ) (i + k) = 0
  /-- Unedited $H$-component quadratic identity on $(H, H, H)$ with swapped $d \cdot c$ terms. -/
  eq11 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    e β j γ k * e α i (β + γ) (j + k) + d α i γ k * c β j (α + γ) (i + k) =
      d β j γ k * c α i (β + γ) (j + k) + e α i γ k * e β j (α + γ) (i + k)
  /-- $L$-component quadratic associator identity on $(H, H, H)$. -/
  eq12 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    e β j γ k * d α i (β + γ) (j + k) - e α i γ k * d β j (α + γ) (i + k) = 0

/-- Exact 12-equation characterization of basis-graded compatible left-symmetric products on
`GenLoopHeisenbergVirasoro Γ`. -/
structure GradedCompatibleSystem (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) : Prop where
  /-- Commutator compatibility on $(L, L)$: $a(\alpha,i,\beta,j) - a(\beta,j,\alpha,i) =
  \alpha - \beta$. -/
  eq1 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
    a α i β j - a β j α i = (α : ℂ) - (β : ℂ)
  /-- Commutator compatibility on $(L, H)$: $b(\alpha,i,\beta,j) - c(\beta,j,\alpha,i) = -\beta$. -/
  eq2 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
    b α i β j - c β j α i = -(β : ℂ)
  /-- Commutator compatibility on $(H, H)$, $L$-part:
  $d(\alpha,i,\beta,j) = d(\beta,j,\alpha,i)$. -/
  eq3a : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), d α i β j = d β j α i
  /-- Commutator compatibility on $(H, H)$, $H$-part:
  $e(\alpha,i,\beta,j) = e(\beta,j,\alpha,i)$. -/
  eq3b : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), e α i β j = e β j α i
  /-- Left-symmetry associator condition on $(L, L, L)$. -/
  eq4 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    a β j γ k * a α i (β + γ) (j + k) - a α i γ k * a β j (α + γ) (i + k) =
      ((α : ℂ) - (β : ℂ)) * a (α + β) (i + j) γ k
  /-- Repaired fifth equation: left-symmetry associator condition on $(L, L, H)$. -/
  eq5 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    b β j γ k * b α i (β + γ) (j + k) - b α i γ k * b β j (α + γ) (i + k) =
      ((α : ℂ) - (β : ℂ)) * b (α + β) (i + j) γ k
  /-- Left-symmetry associator condition on $(L, H, L)$. -/
  eq6 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * b α i (β + γ) (j + k) - a α i γ k * c β j (α + γ) (i + k) =
      -(β : ℂ) * c (α + β) (i + j) γ k
  /-- Left-symmetry associator condition on $(L, H, H)$, $L$-component. -/
  eq7 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    d β j γ k * a α i (β + γ) (j + k) - b α i γ k * d β j (α + γ) (i + k) =
      -(β : ℂ) * d (α + β) (i + j) γ k
  /-- Left-symmetry associator condition on $(L, H, H)$, $H$-component. -/
  eq8 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    e β j γ k * b α i (β + γ) (j + k) - b α i γ k * e β j (α + γ) (i + k) =
      -(β : ℂ) * e (α + β) (i + j) γ k
  /-- Left-symmetry associator condition on $(H, H, L)$, $L$-component. -/
  eq9 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * d α i (β + γ) (j + k) - c α i γ k * d β j (α + γ) (i + k) = 0
  /-- Left-symmetry associator condition on $(H, H, L)$, $H$-component. -/
  eq10 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    c β j γ k * e α i (β + γ) (j + k) - c α i γ k * e β j (α + γ) (i + k) = 0
  /-- Left-symmetry associator condition on $(H, H, H)$, $H$-component. -/
  eq11 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k) =
      d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k)
  /-- Left-symmetry associator condition on $(H, H, H)$, $L$-component. -/
  eq12 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
    e β j γ k * d α i (β + γ) (j + k) - e α i γ k * d β j (α + γ) (i + k) = 0

private theorem commBracket_gradedMul_eq_lie_iff (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    (∀ x y : GenLoopHeisenbergVirasoro Γ,
      gradedMul a b c d e x y - gradedMul a b c d e y x = ⁅x, y⁆) ↔
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), a α i β j - a β j α i = (α : ℂ) - (β : ℂ)) ∧
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), b α i β j - c β j α i = -(β : ℂ)) ∧
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), d α i β j = d β j α i) ∧
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), e α i β j = e β j α i) := by
  let mul := gradedMul a b c d e
  have hbilin : (∀ x y : GenLoopHeisenbergVirasoro Γ, mul x y - mul y x = ⁅x, y⁆) ↔
      LinearMap.commBracket mul = LieAlgebra.lieBracket ℂ (GenLoopHeisenbergVirasoro Γ) := by
    refine ⟨fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y,
      fun h x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h x) y⟩
  rw [hbilin]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro α i β j
    · have hc := congr_arg (fun T ↦ virCoord (α + β) (i + j) (T (virGen α i) (virGen β j))) h
      simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, mul,
        gradedMul_virGen_virGen, lie_virGen_virGen, map_sub, map_smul, virCoord_virGen_same,
        smul_eq_mul, mul_one, add_comm β α, add_comm j i] at hc
      exact hc
    · have hc := congr_arg (fun T ↦ heisCoord (α + β) (i + j) (T (virGen α i) (heisGen β j))) h
      simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, mul,
        gradedMul_virGen_heisGen, gradedMul_heisGen_virGen, lie_virGen_heisGen, map_sub, map_smul,
        heisCoord_heisGen_same, smul_eq_mul, mul_one, add_comm β α, add_comm j i] at hc
      exact hc
    · have hc := congr_arg (fun T ↦ virCoord (α + β) (i + j) (T (heisGen α i) (heisGen β j))) h
      simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, mul,
        gradedMul_heisGen_heisGen, lie_heisGen_heisGen, map_sub, map_add, map_smul,
        virCoord_virGen_same, virCoord_heisGen, smul_eq_mul, mul_one, mul_zero, add_zero,
        map_zero, add_comm β α, add_comm j i, sub_eq_zero] at hc
      exact hc
    · have hc := congr_arg (fun T ↦ heisCoord (α + β) (i + j) (T (heisGen α i) (heisGen β j))) h
      simp only [LinearMap.commBracket_apply, LieAlgebra.lieBracket_apply, mul,
        gradedMul_heisGen_heisGen, lie_heisGen_heisGen, map_sub, map_add, map_smul,
        heisCoord_virGen, heisCoord_heisGen_same, smul_eq_mul, mul_zero, mul_one, zero_add,
        map_zero, add_comm β α, add_comm j i, sub_eq_zero] at hc
      exact hc
  · rintro ⟨h1, h2, h3a, h3b⟩
    refine bilin_ext ?_ ?_ ?_ ?_ <;> intro α i β j
    · simp only [LinearMap.commBracket_apply, mul, gradedMul_virGen_virGen,
        LieAlgebra.lieBracket_apply, lie_virGen_virGen, add_comm β α, add_comm j i, ← sub_smul]
      rw [h1 α i β j]
    · simp only [LinearMap.commBracket_apply, mul, gradedMul_virGen_heisGen,
        gradedMul_heisGen_virGen, LieAlgebra.lieBracket_apply, lie_virGen_heisGen, add_comm β α,
        add_comm j i, ← sub_smul]
      rw [h2 α i β j]
    · simp only [LinearMap.commBracket_apply, mul, gradedMul_heisGen_virGen,
        gradedMul_virGen_heisGen, LieAlgebra.lieBracket_apply, lie_heisGen_virGen, add_comm β α,
        add_comm j i, ← sub_smul]
      have h2' := congr_arg Neg.neg (h2 β j α i)
      rw [neg_sub, neg_neg] at h2'
      rw [h2']
    · simp only [LinearMap.commBracket_apply, mul, gradedMul_heisGen_heisGen,
        LieAlgebra.lieBracket_apply, lie_heisGen_heisGen, add_comm β α, add_comm j i]
      rw [h3a α i β j, h3b α i β j, sub_self]

private noncomputable def assocCurvTrilin {Γ : AddSubgroup ℂ}
    (mul : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ) :
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
  mkLinear fun r ↦ mkLinear fun s ↦ mkLinear fun t ↦
    mul (mul (basisGen r) (basisGen s)) (basisGen t) -
      mul (basisGen r) (mul (basisGen s) (basisGen t)) -
      (mul (mul (basisGen s) (basisGen r)) (basisGen t) -
        mul (basisGen s) (mul (basisGen r) (basisGen t)))

private theorem assocCurvTrilin_apply {Γ : AddSubgroup ℂ}
    (mul : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ)
    (x y z : GenLoopHeisenbergVirasoro Γ) :
    assocCurvTrilin mul x y z =
      mul (mul x y) z - mul x (mul y z) - (mul (mul y x) z - mul y (mul x z)) := by
  let rhs : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦
                mul (mul u v) w - mul u (mul v w) - (mul (mul v u) w - mul v (mul u w))
              map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
              map_smul' := fun c w ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
          map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
              RingHom.id_apply, smul_sub] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_sub] }
  have heq : assocCurvTrilin mul = rhs := by
    refine trilin_ext_basisGen fun r s t ↦ ?_
    simp [assocCurvTrilin, rhs]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun heq x) y) z

private theorem isLeftSymmetric_gradedMul_of_comm {a b c d e : Γ → ℤ → Γ → ℤ → ℂ}
    (h1 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), a α i β j - a β j α i = (α : ℂ) - (β : ℂ))
    (h2 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), b α i β j - c β j α i = -(β : ℂ))
    (h3a : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), d α i β j = d β j α i)
    (h3b : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), e α i β j = e β j α i) :
    LinearMap.IsLeftSymmetric (gradedMul a b c d e) ↔
      (∀ α i β j γ k, a β j γ k * a α i (β + γ) (j + k) - a α i γ k * a β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * a (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, b β j γ k * b α i (β + γ) (j + k) - b α i γ k * b β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * b (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, c β j γ k * b α i (β + γ) (j + k) - a α i γ k * c β j (α + γ) (i + k) =
        -(β : ℂ) * c (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, d β j γ k * a α i (β + γ) (j + k) - b α i γ k * d β j (α + γ) (i + k) =
        -(β : ℂ) * d (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, e β j γ k * b α i (β + γ) (j + k) - b α i γ k * e β j (α + γ) (i + k) =
        -(β : ℂ) * e (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, c β j γ k * d α i (β + γ) (j + k) - c α i γ k * d β j (α + γ) (i + k) = 0) ∧
      (∀ α i β j γ k, c β j γ k * e α i (β + γ) (j + k) - c α i γ k * e β j (α + γ) (i + k) = 0) ∧
      (∀ α i β j γ k, d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k) =
        d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k)) ∧
      (∀ α i β j γ k,
        e β j γ k * d α i (β + γ) (j + k) - e α i γ k * d β j (α + γ) (i + k) = 0) := by
  let mul := gradedMul a b c d e
  have htrilin : LinearMap.IsLeftSymmetric mul ↔ assocCurvTrilin mul = 0 := by
    constructor
    · intro h
      refine trilin_ext_basisGen fun r s t ↦ ?_
      rw [assocCurvTrilin_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
        sub_eq_zero]
      exact h (basisGen r) (basisGen s) (basisGen t)
    · intro h x y z
      have hz := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z
      rw [assocCurvTrilin_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
        sub_eq_zero] at hz
      exact hz
  rw [htrilin]
  have add3Γ : ∀ α β γ : Γ, α + β + γ = α + (β + γ) ∧ β + α + γ = α + (β + γ) ∧
      β + (α + γ) = α + (β + γ) := fun _ _ _ ↦ ⟨by abel, by abel, by abel⟩
  have add3Z : ∀ i j k : ℤ, i + j + k = i + (j + k) ∧ j + i + k = i + (j + k) ∧
      j + (i + k) = i + (j + k) := fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩
  have htag : assocCurvTrilin mul = 0 ↔
      (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (virGen β j) (virGen γ k) = 0) ∧
      (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (virGen β j) (heisGen γ k) = 0) ∧
      (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (heisGen β j) (virGen γ k) = 0) ∧
      (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (heisGen β j) (heisGen γ k) = 0) ∧
      (∀ α i β j γ k, assocCurvTrilin mul (heisGen α i) (heisGen β j) (virGen γ k) = 0) ∧
      (∀ α i β j γ k, assocCurvTrilin mul (heisGen α i) (heisGen β j) (heisGen γ k) = 0) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro α i β j γ k <;> simp [h]
    · rintro ⟨hvvv, hvvh, hvhv, hvhh, hhhv, hhhh⟩
      refine trilin_ext_basisGen fun r s t ↦ ?_
      have hskew : ∀ u v w : GenLoopHeisenbergVirasoro Γ,
          assocCurvTrilin mul u v w = -assocCurvTrilin mul v u w := by
        intro u v w
        simp only [assocCurvTrilin_apply]
        abel
      cases r with
      | vir α i =>
        cases s with
        | vir β j =>
          cases t with
          | vir γ k => exact hvvv α i β j γ k
          | heis γ k => exact hvvh α i β j γ k
        | heis β j =>
          cases t with
          | vir γ k => exact hvhv α i β j γ k
          | heis γ k => exact hvhh α i β j γ k
      | heis α i =>
        cases s with
        | vir β j =>
          cases t with
          | vir γ k =>
            change assocCurvTrilin mul (heisGen α i) (virGen β j) (virGen γ k) = 0
            rw [hskew, hvhv β j α i γ k, neg_zero]
          | heis γ k =>
            change assocCurvTrilin mul (heisGen α i) (virGen β j) (heisGen γ k) = 0
            rw [hskew, hvhh β j α i γ k, neg_zero]
        | heis β j =>
          cases t with
          | vir γ k => exact hhhv α i β j γ k
          | heis γ k => exact hhhh α i β j γ k
  rw [htag]
  have heq4 : (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (virGen β j) (virGen γ k) = 0) ↔
      (∀ α i β j γ k, a β j γ k * a α i (β + γ) (j + k) - a α i γ k * a β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * a (α + β) (i + j) γ k) := by
    refine forall_congr' fun α ↦ forall_congr' fun i ↦ forall_congr' fun β ↦
      forall_congr' fun j ↦ forall_congr' fun γ ↦ forall_congr' fun k ↦ ?_
    rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
    rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
    have hsum_Γ : β + α = α + β := add_comm β α
    have hsum_Z : j + i = i + j := add_comm j i
    have hcoeff : a α i β j - a β j α i = (α : ℂ) - (β : ℂ) := h1 α i β j
    rw [assocCurvTrilin_apply]
    simp only [mul, gradedMul_virGen_virGen, map_smul, LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ,
      hsum_Z]
    rw [hΓ1, hZ1]
    have hsum :
        a α i β j • a (α + β) (i + j) γ k • virGen (α + (β + γ)) (i + (j + k)) -
          a β j γ k • a α i (β + γ) (j + k) • virGen (α + (β + γ)) (i + (j + k)) -
          (a β j α i • a (α + β) (i + j) γ k • virGen (α + (β + γ)) (i + (j + k)) -
            a α i γ k • a β j (α + γ) (i + k) • virGen (α + (β + γ)) (i + (j + k))) =
          ((a α i β j - a β j α i) * a (α + β) (i + j) γ k -
            (a β j γ k * a α i (β + γ) (j + k) -
              a α i γ k * a β j (α + γ) (i + k))) •
            virGen (α + (β + γ)) (i + (j + k)) := by
      module
    rw [hsum, smul_eq_zero]
    simp only [virGen_ne_zero, or_false, sub_eq_zero, hcoeff]
    exact eq_comm
  have heq5 : (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (virGen β j) (heisGen γ k) = 0) ↔
      (∀ α i β j γ k, b β j γ k * b α i (β + γ) (j + k) - b α i γ k * b β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * b (α + β) (i + j) γ k) := by
    refine forall_congr' fun α ↦ forall_congr' fun i ↦ forall_congr' fun β ↦
      forall_congr' fun j ↦ forall_congr' fun γ ↦ forall_congr' fun k ↦ ?_
    rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
    rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
    have hsum_Γ : β + α = α + β := add_comm β α
    have hsum_Z : j + i = i + j := add_comm j i
    have hcoeff : a α i β j - a β j α i = (α : ℂ) - (β : ℂ) := h1 α i β j
    rw [assocCurvTrilin_apply]
    simp only [mul, gradedMul_virGen_virGen, gradedMul_virGen_heisGen, map_smul,
      LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ, hsum_Z]
    rw [hΓ1, hZ1]
    have hsum :
        a α i β j • b (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) -
          b β j γ k • b α i (β + γ) (j + k) • heisGen (α + (β + γ)) (i + (j + k)) -
          (a β j α i • b (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) -
            b α i γ k • b β j (α + γ) (i + k) • heisGen (α + (β + γ)) (i + (j + k))) =
          ((a α i β j - a β j α i) * b (α + β) (i + j) γ k -
            (b β j γ k * b α i (β + γ) (j + k) -
              b α i γ k * b β j (α + γ) (i + k))) •
            heisGen (α + (β + γ)) (i + (j + k)) := by
      module
    rw [hsum, smul_eq_zero]
    simp only [heisGen_ne_zero, or_false, sub_eq_zero, hcoeff]
    exact eq_comm
  have heq6 : (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (heisGen β j) (virGen γ k) = 0) ↔
      (∀ α i β j γ k, c β j γ k * b α i (β + γ) (j + k) - a α i γ k * c β j (α + γ) (i + k) =
        -(β : ℂ) * c (α + β) (i + j) γ k) := by
    refine forall_congr' fun α ↦ forall_congr' fun i ↦ forall_congr' fun β ↦
      forall_congr' fun j ↦ forall_congr' fun γ ↦ forall_congr' fun k ↦ ?_
    rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
    rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
    have hsum_Γ : β + α = α + β := add_comm β α
    have hsum_Z : j + i = i + j := add_comm j i
    have hcoeff : b α i β j - c β j α i = -(β : ℂ) := h2 α i β j
    rw [assocCurvTrilin_apply]
    simp only [mul, gradedMul_virGen_heisGen, gradedMul_heisGen_virGen, gradedMul_virGen_virGen,
      map_smul, LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ, hsum_Z]
    rw [hΓ1, hZ1]
    have hsum :
        b α i β j • c (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) -
          c β j γ k • b α i (β + γ) (j + k) • heisGen (α + (β + γ)) (i + (j + k)) -
          (c β j α i • c (α + β) (i + j) γ k • heisGen (α + (β + γ)) (i + (j + k)) -
            a α i γ k • c β j (α + γ) (i + k) • heisGen (α + (β + γ)) (i + (j + k))) =
          ((b α i β j - c β j α i) * c (α + β) (i + j) γ k -
            (c β j γ k * b α i (β + γ) (j + k) -
              a α i γ k * c β j (α + γ) (i + k))) •
            heisGen (α + (β + γ)) (i + (j + k)) := by
      module
    rw [hsum, smul_eq_zero]
    simp only [heisGen_ne_zero, or_false, sub_eq_zero, hcoeff]
    exact eq_comm
  have heq78 :
      (∀ α i β j γ k, assocCurvTrilin mul (virGen α i) (heisGen β j) (heisGen γ k) = 0) ↔
      (∀ α i β j γ k, d β j γ k * a α i (β + γ) (j + k) - b α i γ k * d β j (α + γ) (i + k) =
        -(β : ℂ) * d (α + β) (i + j) γ k) ∧
      (∀ α i β j γ k, e β j γ k * b α i (β + γ) (j + k) - b α i γ k * e β j (α + γ) (i + k) =
        -(β : ℂ) * e (α + β) (i + j) γ k) := by
    have hpt : ∀ α i β j γ k,
        assocCurvTrilin mul (virGen α i) (heisGen β j) (heisGen γ k) =
          ((-(β : ℂ)) * d (α + β) (i + j) γ k -
            (d β j γ k * a α i (β + γ) (j + k) - b α i γ k * d β j (α + γ) (i + k))) •
              virGen (α + (β + γ)) (i + (j + k)) +
          ((-(β : ℂ)) * e (α + β) (i + j) γ k -
            (e β j γ k * b α i (β + γ) (j + k) - b α i γ k * e β j (α + γ) (i + k))) •
              heisGen (α + (β + γ)) (i + (j + k)) := by
      intro α i β j γ k
      rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
      rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
      have hsum_Γ : β + α = α + β := add_comm β α
      have hsum_Z : j + i = i + j := add_comm j i
      have hcoeff : b α i β j - c β j α i = -(β : ℂ) := h2 α i β j
      rw [assocCurvTrilin_apply]
      simp only [mul, gradedMul_virGen_heisGen, gradedMul_heisGen_virGen, gradedMul_heisGen_heisGen,
        map_add, map_smul, LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ, hsum_Z]
      simp only [gradedMul_virGen_virGen, hΓ1, hZ1]
      rw [← hcoeff]
      module
    constructor
    · intro h
      refine ⟨fun α i β j γ k ↦ ?_, fun α i β j γ k ↦ ?_⟩
      · have hc := congr_arg (virCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, virCoord_virGen_same, virCoord_heisGen, smul_eq_mul, mul_one,
          mul_zero, add_zero, map_zero, sub_eq_zero] at hc
        exact hc.symm
      · have hc := congr_arg (heisCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, heisCoord_virGen, heisCoord_heisGen_same, smul_eq_mul,
          mul_zero, mul_one, zero_add, map_zero, sub_eq_zero] at hc
        exact hc.symm
    · rintro ⟨hd, he⟩ α i β j γ k
      rw [hpt, hd α i β j γ k, he α i β j γ k]
      simp
  have heq910 :
      (∀ α i β j γ k, assocCurvTrilin mul (heisGen α i) (heisGen β j) (virGen γ k) = 0) ↔
      (∀ α i β j γ k,
        c β j γ k * d α i (β + γ) (j + k) - c α i γ k * d β j (α + γ) (i + k) = 0) ∧
      (∀ α i β j γ k,
        c β j γ k * e α i (β + γ) (j + k) - c α i γ k * e β j (α + γ) (i + k) = 0) := by
    have hpt : ∀ α i β j γ k,
        assocCurvTrilin mul (heisGen α i) (heisGen β j) (virGen γ k) =
          (-(c β j γ k * d α i (β + γ) (j + k) - c α i γ k * d β j (α + γ) (i + k))) •
              virGen (α + (β + γ)) (i + (j + k)) +
          (-(c β j γ k * e α i (β + γ) (j + k) - c α i γ k * e β j (α + γ) (i + k))) •
              heisGen (α + (β + γ)) (i + (j + k)) := by
      intro α i β j γ k
      rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
      rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
      have hd : d β j α i = d α i β j := (h3a α i β j).symm
      have he : e β j α i = e α i β j := (h3b α i β j).symm
      have hsum_Γ : β + α = α + β := add_comm β α
      have hsum_Z : j + i = i + j := add_comm j i
      rw [assocCurvTrilin_apply]
      simp only [mul, gradedMul_heisGen_heisGen, gradedMul_heisGen_virGen, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ, hsum_Z, hd, he]
      simp only [gradedMul_virGen_virGen, hΓ1, hZ1]
      module
    constructor
    · intro h
      refine ⟨fun α i β j γ k ↦ ?_, fun α i β j γ k ↦ ?_⟩
      · have hc := congr_arg (virCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, virCoord_virGen_same, virCoord_heisGen, smul_eq_mul, mul_one,
          mul_zero, add_zero, map_zero, neg_eq_zero] at hc
        exact hc
      · have hc := congr_arg (heisCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, heisCoord_virGen, heisCoord_heisGen_same, smul_eq_mul,
          mul_zero, mul_one, zero_add, map_zero, neg_eq_zero] at hc
        exact hc
    · rintro ⟨hd, he⟩ α i β j γ k
      rw [hpt, hd α i β j γ k, he α i β j γ k]
      simp
  have heq1112 :
      (∀ α i β j γ k, assocCurvTrilin mul (heisGen α i) (heisGen β j) (heisGen γ k) = 0) ↔
      (∀ α i β j γ k,
        d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k) =
          d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k)) ∧
      (∀ α i β j γ k,
        e β j γ k * d α i (β + γ) (j + k) - e α i γ k * d β j (α + γ) (i + k) = 0) := by
    have hpt : ∀ α i β j γ k,
        assocCurvTrilin mul (heisGen α i) (heisGen β j) (heisGen γ k) =
          (-(e β j γ k * d α i (β + γ) (j + k) - e α i γ k * d β j (α + γ) (i + k))) •
              virGen (α + (β + γ)) (i + (j + k)) +
          (d α i γ k * c β j (α + γ) (i + k) + e α i γ k * e β j (α + γ) (i + k) -
            (d β j γ k * c α i (β + γ) (j + k) + e β j γ k * e α i (β + γ) (j + k))) •
              heisGen (α + (β + γ)) (i + (j + k)) := by
      intro α i β j γ k
      rcases add3Γ α β γ with ⟨hΓ1, hΓ2, hΓ3⟩
      rcases add3Z i j k with ⟨hZ1, hZ2, hZ3⟩
      have hd : d β j α i = d α i β j := (h3a α i β j).symm
      have he : e β j α i = e α i β j := (h3b α i β j).symm
      have hsum_Γ : β + α = α + β := add_comm β α
      have hsum_Z : j + i = i + j := add_comm j i
      rw [assocCurvTrilin_apply]
      simp only [mul, gradedMul_heisGen_heisGen, gradedMul_heisGen_virGen, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hΓ3, hZ3, hsum_Γ, hsum_Z, hd, he]
      simp only [gradedMul_virGen_heisGen, hΓ1, hZ1]
      module
    constructor
    · intro h
      refine ⟨fun α i β j γ k ↦ ?_, fun α i β j γ k ↦ ?_⟩
      · have hc := congr_arg (heisCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, heisCoord_virGen, heisCoord_heisGen_same, smul_eq_mul,
          mul_zero, mul_one, zero_add, map_zero, sub_eq_zero] at hc
        exact hc
      · have hc := congr_arg (virCoord (α + (β + γ)) (i + (j + k))) (h α i β j γ k)
        rw [hpt] at hc
        simp only [map_add, map_smul, virCoord_virGen_same, virCoord_heisGen, smul_eq_mul, mul_one,
          mul_zero, add_zero, map_zero, neg_eq_zero] at hc
        exact hc
    · rintro ⟨he, hd⟩ α i β j γ k
      rw [hpt, hd α i β j γ k, he α i β j γ k]
      simp
  rw [heq4, heq5, heq6, heq78, heq910, heq1112]
  constructor
  · rintro ⟨h4, h5, h6, ⟨h7, h8⟩, ⟨h9, h10⟩, ⟨h11, h12⟩⟩
    exact ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h4, h5, h6, ⟨h7, h8⟩, ⟨h9, h10⟩, ⟨h11, h12⟩⟩

/-- For any additive subgroup $\Gamma \le \mathbb{C}$, `gradedMul a b c d e` defines a compatible
left-symmetric algebra structure on `GenLoopHeisenbergVirasoro Γ` if and only if
`(a, b, c, d, e)` satisfies `GradedCompatibleSystem`. -/
theorem isCompatibleLeftSymmetric_gradedMul_iff (a b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    IsCompatibleLeftSymmetric (gradedMul a b c d e) ↔ GradedCompatibleSystem a b c d e := by
  rw [isCompatibleLeftSymmetric_iff, commBracket_gradedMul_eq_lie_iff]
  constructor
  · rintro ⟨hls, ⟨h1, h2, h3a, h3b⟩⟩
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      (isLeftSymmetric_gradedMul_of_comm h1 h2 h3a h3b).mp hls
    exact ⟨h1, h2, h3a, h3b, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · intro h
    refine ⟨(isLeftSymmetric_gradedMul_of_comm h.eq1 h.eq2 h.eq3a h.eq3b).mpr
      ⟨h.eq4, h.eq5, h.eq6, h.eq7, h.eq8, h.eq9, h.eq10, h.eq11, h.eq12⟩,
      ⟨h.eq1, h.eq2, h.eq3a, h.eq3b⟩⟩

end System33

/-! ### 2. Virasoro Ansatz, Unified Coefficient Family, and Constructive Existence -/

section Ansatz34AndTheorem2

noncomputable section

variable {Γ : AddSubgroup ℂ}

/-- Mode-independent Virasoro-sector coefficient function
$a(\alpha, i, \beta, j) = -\beta (1 + \varepsilon \beta) / (1 + \varepsilon (\alpha + \beta))$. -/
def virAnsatz34 (ε : ℂ) (α : Γ) (_i : ℤ) (β : Γ) (_j : ℤ) : ℂ :=
  -(β : ℂ) * (1 + ε * (β : ℂ)) / (1 + ε * ((α : ℂ) + (β : ℂ)))

/-- Definitional unfolding of `virAnsatz34`. -/
theorem virAnsatz34_def (ε : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    virAnsatz34 ε α i β j = -(β : ℂ) * (1 + ε * (β : ℂ)) / (1 + ε * ((α : ℂ) + (β : ℂ))) := rfl

@[simp, grind =]
theorem virAnsatz34_apply (ε : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    virAnsatz34 ε α i β j = -(β : ℂ) * (1 + ε * (β : ℂ)) / (1 + ε * ((α : ℂ) + (β : ℂ))) := rfl

/-- Left mixed coefficient $b(\alpha, i, \beta, j)$ of the unified `(m, κ, λ)` family:
$-\beta (1 + (1 - \varepsilon\beta) m(i + j) \delta_{\alpha+\beta,0})$. -/
def heisLeftCoeff (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) : ℂ :=
  -(β : ℂ) * (1 + (1 - ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0))

/-- Definitional unfolding of `heisLeftCoeff`. -/
theorem heisLeftCoeff_def (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisLeftCoeff ε m α i β j =
      -(β : ℂ) * (1 + (1 - ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0)) := rfl

@[simp, grind =]
theorem heisLeftCoeff_apply (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisLeftCoeff ε m α i β j =
      -(β : ℂ) * (1 + (1 - ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0)) := rfl

/-- Right mixed coefficient $c(\alpha, i, \beta, j)$ of the unified `(m, κ, λ)` family:
$\beta (1 + \varepsilon\beta) m(i + j) \delta_{\alpha+\beta,0}$. -/
def heisRightCoeff (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) : ℂ :=
  (β : ℂ) * (1 + ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0)

/-- Definitional unfolding of `heisRightCoeff`. -/
theorem heisRightCoeff_def (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisRightCoeff ε m α i β j =
      (β : ℂ) * (1 + ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0) := rfl

@[simp, grind =]
theorem heisRightCoeff_apply (ε : ℂ) (m : ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisRightCoeff ε m α i β j =
      (β : ℂ) * (1 + ε * (β : ℂ)) * (if α + β = 0 then m (i + j) else 0) := rfl

/-- Heisenberg-into-Virasoro coefficient $d(\alpha, i, \beta, j) = \kappa /
(1 + \varepsilon (\alpha + \beta))$ of the unified `(m, κ, λ)` family. -/
def heisVirCoeff (ε κ : ℂ) (α : Γ) (_i : ℤ) (β : Γ) (_j : ℤ) : ℂ :=
  κ / (1 + ε * ((α : ℂ) + (β : ℂ)))

/-- Definitional unfolding of `heisVirCoeff`. -/
theorem heisVirCoeff_def (ε κ : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisVirCoeff ε κ α i β j = κ / (1 + ε * ((α : ℂ) + (β : ℂ))) := rfl

@[simp, grind =]
theorem heisVirCoeff_apply (ε κ : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisVirCoeff ε κ α i β j = κ / (1 + ε * ((α : ℂ) + (β : ℂ))) := rfl

/-- Heisenberg-into-Heisenberg coefficient $e(\alpha, i, \beta, j) = \lambda$ of the unified
`(m, κ, λ)` family. -/
def heisHeisCoeff (lam : ℂ) (_α : Γ) (_i : ℤ) (_β : Γ) (_j : ℤ) : ℂ := lam

/-- Definitional unfolding of `heisHeisCoeff`. -/
theorem heisHeisCoeff_def (lam : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisHeisCoeff lam α i β j = lam := rfl

@[simp, grind =]
theorem heisHeisCoeff_apply (lam : ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    heisHeisCoeff lam α i β j = lam := rfl

/-- Graded compatible left-symmetric multiplication $\mathcal{A}$ on
`GenLoopHeisenbergVirasoro Γ` extending `virAnsatz34 ε` with constant $m_0 \in \mathbb{C}$ and
$d = e = 0$. -/
def paperGradedLSA (Γ : AddSubgroup ℂ) (ε m₀ : ℂ) :
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
  gradedMul (virAnsatz34 ε) (heisLeftCoeff ε (fun _ ↦ m₀)) (heisRightCoeff ε (fun _ ↦ m₀)) 0 0

/-- Definitional unfolding of `paperGradedLSA`. -/
theorem paperGradedLSA_def (Γ : AddSubgroup ℂ) (ε m₀ : ℂ) :
    paperGradedLSA Γ ε m₀ =
      gradedMul (virAnsatz34 ε) (heisLeftCoeff ε (fun _ ↦ m₀))
        (heisRightCoeff ε (fun _ ↦ m₀)) 0 0 :=
  rfl

/-- Equivalence connecting `α + β = 0` in `Γ` to `(α : ℂ) = -(β : ℂ)`. -/
private theorem add_eq_zero_iff_coe_eq_neg {α β : Γ} :
    α + β = 0 ↔ (α : ℂ) = -(β : ℂ) := by
  constructor
  · intro h
    have h0 : (α : ℂ) + (β : ℂ) = 0 := by simpa using congr_arg Subtype.val h
    exact eq_neg_of_add_eq_zero_left h0
  · intro h
    ext
    simp [h]

/-- For any $\Gamma \le \mathbb{C}$, any $\varepsilon \in \mathbb{C}$ satisfying
$1 + \varepsilon \mu \neq 0$ for all $\mu \in \Gamma$, any mode function
$m : \mathbb{Z} \to \mathbb{C}$, and any $\kappa, \lambda \in \mathbb{C}$ such that either $m = 0$
identically or $\kappa = \lambda = 0$, the unified coefficients satisfy
`GradedCompatibleSystem`. -/
theorem gradedCompatibleSystem_unified {Γ : AddSubgroup ℂ} {ε : ℂ}
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (m : ℤ → ℂ) {κ lam : ℂ}
    (hbranch : (∀ s : ℤ, m s = 0) ∨ (κ = 0 ∧ lam = 0)) :
    GradedCompatibleSystem (Γ := Γ) (virAnsatz34 ε) (heisLeftCoeff ε m) (heisRightCoeff ε m)
      (heisVirCoeff ε κ) (heisHeisCoeff lam) := by
  have hne : ∀ x y : Γ, 1 + ε * ((x : ℂ) + (y : ℂ)) ≠ 0 := fun x y ↦ by
    simpa [AddSubgroup.coe_add] using hε (x + y)
  have heq1 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      virAnsatz34 ε α i β j - virAnsatz34 ε β j α i = (α : ℂ) - (β : ℂ) := by
    intro α i β j
    have hden : 1 + ε * ((α : ℂ) + (β : ℂ)) ≠ 0 := hne α β
    simp only [virAnsatz34_apply]
    rw [add_comm (β : ℂ) (α : ℂ)]
    field_simp [hden]
    ring
  have heq4 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      virAnsatz34 ε β j γ k * virAnsatz34 ε α i (β + γ) (j + k) -
        virAnsatz34 ε α i γ k * virAnsatz34 ε β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * virAnsatz34 ε (α + β) (i + j) γ k := by
    intro α i β j γ k
    have hbg : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := hne β γ
    have hag : 1 + ε * ((α : ℂ) + (γ : ℂ)) ≠ 0 := hne α γ
    have habg : 1 + ε * ((α : ℂ) + ((β : ℂ) + (γ : ℂ))) ≠ 0 := by
      simpa [add_assoc] using hne α (β + γ)
    have habg' : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [add_assoc] using habg
    have hbag : 1 + ε * ((β : ℂ) + ((α : ℂ) + (γ : ℂ))) ≠ 0 := by
      rw [← add_assoc, add_comm (β : ℂ) (α : ℂ)]; exact habg'
    simp only [virAnsatz34_apply, AddSubgroup.coe_add]
    field_simp [hbg, hag, habg, habg', hbag]
    ring
  have heq2 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      heisLeftCoeff ε m α i β j - heisRightCoeff ε m β j α i = -(β : ℂ) := by
    intro α i β j
    simp only [heisLeftCoeff_apply, heisRightCoeff_apply]
    by_cases h : α + β = 0
    · have h' : β + α = 0 := by rw [add_comm]; exact h
      have hα : (α : ℂ) = -(β : ℂ) := add_eq_zero_iff_coe_eq_neg.mp h
      simp only [h, h', ↓reduceIte, hα, add_comm j i]
      ring
    · have h' : β + α ≠ 0 := fun hba ↦ h (by rw [add_comm]; exact hba)
      simp only [h, h', ↓reduceIte]
      ring
  have heq3a : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      heisVirCoeff ε κ α i β j = heisVirCoeff ε κ β j α i := by
    intro α i β j
    simp [heisVirCoeff_apply, add_comm]
  have heq3b : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      heisHeisCoeff lam α i β j = heisHeisCoeff lam β j α i := fun _ _ _ _ ↦ rfl
  have heq5 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      heisLeftCoeff ε m β j γ k * heisLeftCoeff ε m α i (β + γ) (j + k) -
        heisLeftCoeff ε m α i γ k * heisLeftCoeff ε m β j (α + γ) (i + k) =
        ((α : ℂ) - (β : ℂ)) * heisLeftCoeff ε m (α + β) (i + j) γ k := by
    intro α i β j γ k
    have hs : j + (i + k) = i + (j + k) ∧ i + j + k = i + (j + k) := ⟨by omega, by omega⟩
    have hΓs : β + (α + γ) = α + (β + γ) ∧ α + β + γ = α + (β + γ) := ⟨by abel, by abel⟩
    simp only [heisLeftCoeff_apply, AddSubgroup.coe_add, hs.1, hs.2, hΓs.1, hΓs.2]
    by_cases hbg : β + γ = 0 <;> by_cases hag : α + γ = 0 <;>
      by_cases habg : α + (β + γ) = 0
    · have hα : (α : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hag
      have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      have hγ : (γ : ℂ) = 0 := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        rw [hα, hβ] at h0
        linear_combination -h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg), ite_eq_left_of_eq_true _ _ (eq_true habg),
        ite_eq_left_of_eq_true _ _ (eq_true hag), hα, hβ, hγ]
      ring
    · have hα : (α : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hag
      have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg), ite_eq_right_of_eq_false _ _ (eq_false habg),
        ite_eq_left_of_eq_true _ _ (eq_true hag), hα, hβ]
      ring
    · have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      have hα : (α : ℂ) = 0 := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        rw [hβ] at h0
        simpa using h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg), ite_eq_left_of_eq_true _ _ (eq_true habg),
        ite_eq_right_of_eq_false _ _ (eq_false hag), hα, hβ]
      ring
    · have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg), ite_eq_right_of_eq_false _ _ (eq_false habg),
        ite_eq_right_of_eq_false _ _ (eq_false hag), hβ]
      ring
    · have hα : (α : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hag
      have hβ : (β : ℂ) = 0 := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        rw [hα] at h0
        linear_combination h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_left_of_eq_true _ _ (eq_true habg),
        ite_eq_left_of_eq_true _ _ (eq_true hag), hα, hβ]
      ring
    · have hα : (α : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hag
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_right_of_eq_false _ _ (eq_false habg),
        ite_eq_left_of_eq_true _ _ (eq_true hag), hα]
      ring
    · have hα : (α : ℂ) = -(β : ℂ) - (γ : ℂ) := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        linear_combination h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_left_of_eq_true _ _ (eq_true habg),
        ite_eq_right_of_eq_false _ _ (eq_false hag), hα]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_right_of_eq_false _ _ (eq_false habg),
        ite_eq_right_of_eq_false _ _ (eq_false hag)]
      ring
  have heq6 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      heisRightCoeff ε m β j γ k * heisLeftCoeff ε m α i (β + γ) (j + k) -
        virAnsatz34 ε α i γ k * heisRightCoeff ε m β j (α + γ) (i + k) =
        -(β : ℂ) * heisRightCoeff ε m (α + β) (i + j) γ k := by
    intro α i β j γ k
    have hs : j + (i + k) = i + (j + k) ∧ i + j + k = i + (j + k) := ⟨by omega, by omega⟩
    have hΓs : β + (α + γ) = α + (β + γ) ∧ α + β + γ = α + (β + γ) := ⟨by abel, by abel⟩
    have hag : 1 + ε * ((α : ℂ) + (γ : ℂ)) ≠ 0 := hne α γ
    simp only [heisRightCoeff_apply, heisLeftCoeff_apply, virAnsatz34_apply, AddSubgroup.coe_add,
      hs.1, hs.2, hΓs.1, hΓs.2]
    by_cases hbg : β + γ = 0 <;> by_cases habg : α + (β + γ) = 0
    · have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      have hα : (α : ℂ) = 0 := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        rw [hβ] at h0
        simpa using h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg),
        ite_eq_left_of_eq_true _ _ (eq_true habg), hα, hβ]
      have hag0 : 1 + ε * (0 + (γ : ℂ)) ≠ 0 := by simpa [hα] using hag
      field_simp [hag0]
      ring
    · have hβ : (β : ℂ) = -(γ : ℂ) := add_eq_zero_iff_coe_eq_neg.mp hbg
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbg),
        ite_eq_right_of_eq_false _ _ (eq_false habg), hβ]
      ring
    · have hα : (α : ℂ) = -(β : ℂ) - (γ : ℂ) := by
        have h0 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by
          simpa [AddSubgroup.coe_add] using congr_arg Subtype.val habg
        linear_combination h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_left_of_eq_true _ _ (eq_true habg)]
      field_simp [hag]
      rw [hα]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbg), ite_eq_right_of_eq_false _ _ (eq_false habg)]
      ring
  rcases hbranch with hm | ⟨rfl, rfl⟩
  · have hm0 : m = 0 := funext hm
    subst hm0
    refine ⟨heq1, heq2, heq3a, heq3b, heq4, heq5, heq6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro α i β j γ k
      have hbg : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := hne β γ
      have hag : 1 + ε * ((α : ℂ) + (γ : ℂ)) ≠ 0 := hne α γ
      have habg : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
        simpa [add_assoc] using hne α (β + γ)
      have habg' : 1 + ε * ((α : ℂ) + ((β : ℂ) + (γ : ℂ))) ≠ 0 := by
        simpa [add_assoc] using habg
      have hbag : 1 + ε * ((β : ℂ) + ((α : ℂ) + (γ : ℂ))) ≠ 0 := by
        rw [← add_assoc, add_comm (β : ℂ) (α : ℂ)]; exact habg
      simp only [heisVirCoeff_apply, virAnsatz34_apply, heisLeftCoeff_apply, Pi.zero_apply,
        ite_self, mul_zero, add_zero, AddSubgroup.coe_add]
      field_simp [hbg, habg, habg', hbag]
      ring
    · intro α i β j γ k
      simp only [heisHeisCoeff_apply, heisLeftCoeff_apply, Pi.zero_apply, ite_self, mul_zero,
        add_zero, AddSubgroup.coe_add]
      ring
    · intro α i β j γ k; simp
    · intro α i β j γ k; simp
    · intro α i β j γ k; simp [heisHeisCoeff_apply]
    · intro α i β j γ k; simp [heisHeisCoeff_apply, heisVirCoeff_apply]; ring
  · refine ⟨heq1, heq2, heq3a, heq3b, heq4, heq5, heq6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro α i β j γ k <;> simp [heisVirCoeff_apply, heisHeisCoeff_apply]

/-- Under $1 + \varepsilon \mu \neq 0$ for all $\mu \in \Gamma$ and the `(m, κ, λ)` branch
condition `(∀ s, m s = 0) ∨ (κ = 0 ∧ λ = 0)`, the unified graded product is a compatible
left-symmetric structure on `GenLoopHeisenbergVirasoro Γ`. -/
theorem isCompatibleLeftSymmetric_unified {Γ : AddSubgroup ℂ} {ε : ℂ}
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (m : ℤ → ℂ) {κ lam : ℂ}
    (hbranch : (∀ s : ℤ, m s = 0) ∨ (κ = 0 ∧ lam = 0)) :
    IsCompatibleLeftSymmetric
      (gradedMul (Γ := Γ) (virAnsatz34 ε) (heisLeftCoeff ε m) (heisRightCoeff ε m)
        (heisVirCoeff ε κ) (heisHeisCoeff lam)) :=
  (isCompatibleLeftSymmetric_gradedMul_iff _ _ _ _ _).mpr
    (gradedCompatibleSystem_unified hε m hbranch)

/-- For any additive subgroup $\Gamma \le \mathbb{C}$, any $\varepsilon \in \mathbb{C}$ with
$1 + \varepsilon \mu \neq 0$ for all $\mu \in \Gamma$, and any $m_0 \in \mathbb{C}$,
`paperGradedLSA Γ ε m₀` is a compatible left-symmetric algebra structure on
`GenLoopHeisenbergVirasoro Γ`. -/
theorem isCompatibleLeftSymmetric_paperGradedLSA (Γ : AddSubgroup ℂ) {ε : ℂ}
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (m₀ : ℂ) :
    IsCompatibleLeftSymmetric (paperGradedLSA Γ ε m₀) := by
  have heq : paperGradedLSA Γ ε m₀ =
      gradedMul (Γ := Γ) (virAnsatz34 ε) (heisLeftCoeff ε (fun _ ↦ m₀))
        (heisRightCoeff ε (fun _ ↦ m₀)) (heisVirCoeff ε 0) (heisHeisCoeff 0) := by
    rw [paperGradedLSA_def, gradedMul_eq_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> ext <;> simp
  rw [heq]
  exact isCompatibleLeftSymmetric_unified hε (fun _ ↦ m₀) (Or.inr ⟨rfl, rfl⟩)

/-- Under `IsAdmissibleEps ε`, `paperGradedLSA intAddSubgroup ε m₀` is unconditionally a compatible
left-symmetric algebra structure on `GenLoopHeisenbergVirasoro intAddSubgroup`. -/
theorem isCompatibleLeftSymmetric_paperGradedLSA_int {ε : ℂ} (hε : IsAdmissibleEps ε) (m₀ : ℂ) :
    IsCompatibleLeftSymmetric (paperGradedLSA intAddSubgroup ε m₀) := by
  refine isCompatibleLeftSymmetric_paperGradedLSA intAddSubgroup (fun μ ↦ ?_) m₀
  rcases mem_intAddSubgroup_iff.mp μ.2 with ⟨n, hn⟩
  rw [← hn]
  exact hε.one_add_mul_intCast_ne_zero n

/-- Canonical `LeftPreLieRing` instance on `LinearMap.BilinAlg (paperGradedLSA Γ ε m₀)` for the
graded generalized loop Heisenberg-Virasoro left-symmetric algebra $\mathcal{A}$. -/
@[instance_reducible]
def paperGradedLSA.leftPreLieRing (Γ : AddSubgroup ℂ) {ε : ℂ}
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (m₀ : ℂ) :
    LeftPreLieRing (LinearMap.BilinAlg (paperGradedLSA Γ ε m₀)) :=
  LinearMap.BilinAlg.leftPreLieRing (isCompatibleLeftSymmetric_paperGradedLSA Γ hε m₀).1

/-- Canonical `LeftPreLieAlgebra ℂ` instance on `LinearMap.BilinAlg (paperGradedLSA Γ ε m₀)` for
the graded generalized loop Heisenberg-Virasoro left-symmetric algebra $\mathcal{A}$. -/
@[instance_reducible]
def paperGradedLSA.leftPreLieAlgebra (Γ : AddSubgroup ℂ) {ε : ℂ}
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (m₀ : ℂ) :
    @LeftPreLieAlgebra ℂ _ (LinearMap.BilinAlg (paperGradedLSA Γ ε m₀))
      (paperGradedLSA.leftPreLieRing Γ hε m₀) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isCompatibleLeftSymmetric_paperGradedLSA Γ hε m₀).1

end

end Ansatz34AndTheorem2

end Papers.arxiv_2511_10970
