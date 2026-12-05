module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2511_21026.ErgodicDecomposition
public import Papers.arxiv_2511_21026.HomBanachMalcev
public import Papers.arxiv_2511_21026.OperatorApplications
public import Papers.arxiv_2511_21026.Preliminaries
public import Papers.arxiv_2511_21026.SpectralDecomposition
public import PaperLib.Algebra.HomAlgebra.Malcev
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Counterexamples for Source Discrepancies in `arXiv:2511.21026`

This module provides compiling Lean 4 counterexamples on genuine complex Banach algebra and
Banach--Malcev algebra carriers (satisfying every standing assumption of Marwa Ennaceur,
*"Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras"*, `arXiv:2511.21026`,
2025-11-26) for the statement and proof discrepancies documented in
`Papers/arxiv_2511_21026/README.md` (`## Formalization Notes` / `## Refuted Key Results`):

1. **Remark 2.2 & Definition 2.3 (non-multiplicative twist)**: On the complex Banach algebra
   `B(ℂ²) = (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)`, the bounded linear map corresponding to
   `M ↦ M 0 0 • E_{01} + M 0 1 • E_{10} + M 1 0 • E_{11}` fails to induce a Hom--Lie bracket
   via `[A, B]_α = α(A B - B A)` and fails to make `ad_α(E_{00})` an `α`-twisted derivation.
2. **Theorem 3.8**: On the 4-dimensional complex Malcev algebra
   `SagleMalcev4 ℂ` and its genuine complex Banach--Malcev algebra realization
   `BanachSagleMalcev4` (`NormedMalcevRing`, `NormedMalcevAlgebra ℂ`, `CompleteSpace`, and
   `HomBanachBracketAlgebra.ofMalcevAlgebra`), the bounded linear twist `diag(-1, 2, 1, 1)`
   (`sagleMalcev4ComplexTwist`, `banachSagleMalcev4Twist`) satisfies the cyclic morphism-defect
   condition `\eqref{eq:Phi-condition}` identically yet fails the Hom--Malcev identity.
3. **Theorem 3.4 proof identity (`\eqref{eq:flow-bracket-comm}`) & Theorem 4.4**: On `B(ℂ³)` with
   `U = diag(1, -1, 1)`, `α(T) = U T U`, and `X = diag(i, 0, -i)`, all hypotheses of Theorems 3.4
   and 4.4 hold (`involutionTwist3_satisfies_hypotheses`, including `(A1)` compact orbits and `(A2)`
   `α δ = δ α`), yet the derivation product identity `δ([a, b]_α) = [δ a, b]_α + [a, δ b]_α`,
   the flow automorphism identity `e^{t δ}[a, b]_α = [e^{t δ} a, e^{t δ} b]_α` (at `t = π / 4`),
   and the direct-sum / bracket-closure claims fail.
4. **Section 8.1 Setup (`numX 8`, `numShift 8`)**: The diagonal matrix
   `X = diag(e^{i k ω})_{k=0}^7` with `ω = √2 / 10` is unitary (`X^* X = I`) rather than
   self-adjoint (`X^* ≠ X`), and the `innerTwistedGroup` orbit of the cyclic shift matrix
   `numShift 8` is unbounded (hence not relatively compact, refuting `main.tex:970`).

## Main declarations

- `nonMultTwist2`, `not_isHomLie_ofBanachAlgebra_nonMultTwist2`,
  `not_isTwistedDerivation_adTwisted_nonMultTwist2`
- `sagleMalcev4ComplexTwist`, `sagleMalcev4ComplexTwist_cyclic_morphDefect`,
  `not_isHomMalcev_sagleMalcev4ComplexTwist`, `BanachSagleMalcev4`,
  `banachSagleMalcev4_bracket_bound`, `banachSagleMalcev4Twist`,
  `banachSagleMalcev4Twist_cyclic_morphDefect`, `not_isHomMalcev_banachSagleMalcev4Twist`
- `involutionTwist3`, `involutionGen3`, `involutionTwist3_comm_adTwisted`,
  `involutionTwist3_satisfies_hypotheses`, `not_adTwisted_bracket_leibniz`,
  `not_exp_adTwisted_bracket_comm`,
  `not_isCompl_almostPeriodicSubspace_ergodicSubspace_involution3`,
  `bracket_e01_e10_not_mem_ergodicSubspace_involution3`
- `star_numX_mul_self`, `star_numX_eight_ne`, `not_isCompact_orbit_numShift_eight`

## Source correspondence

- `main.tex`:
  - §2.2 Remark 2.2 (ll. 239–250) & §2.3 Definition 2.3 (ll. 254–267)
  - §3 Theorem 3.4 proof `\eqref{eq:flow-bracket-comm}` (ll. 378–388)
  - §3 Theorem 3.8 `\label{thm:non-morphism-HM}` (ll. 450–460)
  - §4 Theorem 4.4 `\label{thm:AP-ergodic-decomposition}` (ll. 666–699)
  - §8.1 Setup (ll. 963–970)

## Source notes

See `Papers/arxiv_2511_21026/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for full explanations and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

open Filter Topology

/-! ### 1. Non-Multiplicative Twist Counterexample (Remark 2.2 & Definition 2.3) -/

section NonMultiplicativeTwist

/-- Complex Banach operator algebra `B(ℂ²) = (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)` on `ℂ²`. -/
abbrev Op2 := (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)

/-- Embed a `2 × 2` complex matrix as a bounded operator on `Fin 2 → ℂ`. -/
def op2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Op2 :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
theorem op2_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    op2 M v = M.mulVec v := rfl

/-- Bounded complex-linear map corresponding to
`M ↦ M 0 0 • E_{01} + M 0 1 • E_{10} + M 1 0 • E_{11}` on `B(ℂ²)`. -/
def nonMultTwist2 : Op2 →L[ℂ] Op2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦
        op2 (Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 0
          | 0, 1 => (T ![1, 0]) 0
          | 1, 0 => (T ![0, 1]) 0
          | 1, 1 => (T ![1, 0]) 1)
      map_add' := fun A B ↦ by
        ext v i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      map_smul' := fun c A ↦ by
        ext v i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring }

@[simp, grind =]
theorem nonMultTwist2_apply (T : Op2) :
    nonMultTwist2 T =
      op2 (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => (T ![1, 0]) 0
        | 1, 0 => (T ![0, 1]) 0
        | 1, 1 => (T ![1, 0]) 1) := rfl

/-- On the complex Banach algebra `B(ℂ²)`, `[A, B]_α = α(A B - B A)` for `α = nonMultTwist2`
violates the Hom--Jacobi identity (`homJacobiator E_{00} E_{01} E_{11} = E_{01} ≠ 0`). -/
theorem not_isHomLie_ofBanachAlgebra_nonMultTwist2 :
    ¬ (HomBanachBracketAlgebra.ofBanachAlgebra Op2 nonMultTwist2).toHomBracketAlgebra.IsHomLie := by
  intro h
  have hj := h.hom_jacobi
    (op2 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
    (op2 (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)))
    (op2 (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)))
  have h01 := congrArg (fun T : Op2 ↦ T ![0, 1] 0) hj
  simp only [HomBracketAlgebra.homJacobiator_def,
    HomBanachBracketAlgebra.toHomBracketAlgebra_twist,
    HomBanachBracketAlgebra.toHomBracketAlgebra_bracket,
    HomBanachBracketAlgebra.ofBanachAlgebra_twistCLM,
    HomBanachBracketAlgebra.ofBanachAlgebra_bracketCLM,
    nonMultTwist2_apply, add_apply, sub_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, op2_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add] at h01
  norm_num at h01

/-- On `B(ℂ²)` with `α = nonMultTwist2` and `X = op2 E_{00}`, the inner twisted commutator
`adTwisted α X` fails the `α`-twisted Leibniz rule (`E_{10} ≠ E_{00}` on `(E_{00}, E_{01})`). -/
theorem not_isTwistedDerivation_adTwisted_nonMultTwist2 :
    ¬ IsTwistedDerivation nonMultTwist2
        (adTwisted nonMultTwist2 (op2 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))) := by
  intro h
  have hab := h
    (op2 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)))
    (op2 (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)))
  have h10 := congrArg (fun T : Op2 ↦ T ![1, 0] 1) hab
  simp only [adTwisted_apply, nonMultTwist2_apply, add_apply, sub_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, op2_apply,
    Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.single_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h10
  norm_num at h10

end NonMultiplicativeTwist

/-! ### 2. Cyclic Morphism-Defect Counterexample for Malcev Algebras (Theorem 3.8) -/

section MalcevCyclicDefectCounterexample

open HomBracketAlgebra in
/-- Complex diagonal twist `diag(-1, 2, 1, 1)` on the 4-dimensional complex Malcev algebra
`SagleMalcev4 ℂ`. -/
def sagleMalcev4ComplexTwist : SagleMalcev4 ℂ →ₗ[ℂ] SagleMalcev4 ℂ where
  toFun x := ⟨![-x.coord 0, 2 * x.coord 1, x.coord 2, x.coord 3]⟩
  map_add' x y := by
    ext i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp
    · simp
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

@[simp, grind =]
theorem sagleMalcev4ComplexTwist_coord_zero (x : HomBracketAlgebra.SagleMalcev4 ℂ) :
    (sagleMalcev4ComplexTwist x).coord 0 = -x.coord 0 := rfl

@[simp, grind =]
theorem sagleMalcev4ComplexTwist_coord_one (x : HomBracketAlgebra.SagleMalcev4 ℂ) :
    (sagleMalcev4ComplexTwist x).coord 1 = 2 * x.coord 1 := rfl

@[simp, grind =]
theorem sagleMalcev4ComplexTwist_coord_two (x : HomBracketAlgebra.SagleMalcev4 ℂ) :
    (sagleMalcev4ComplexTwist x).coord 2 = x.coord 2 := rfl

@[simp, grind =]
theorem sagleMalcev4ComplexTwist_coord_three (x : HomBracketAlgebra.SagleMalcev4 ℂ) :
    (sagleMalcev4ComplexTwist x).coord 3 = x.coord 3 := rfl

/-- `sagleMalcev4ComplexTwist` satisfies the cyclic morphism-defect identity
`\eqref{eq:Phi-condition}` identically on `SagleMalcev4 ℂ`. -/
theorem sagleMalcev4ComplexTwist_cyclic_morphDefect
    (x y z : HomBracketAlgebra.SagleMalcev4 ℂ) :
    (HomBracketAlgebra.ofMalcevAlgebra ℂ (HomBracketAlgebra.SagleMalcev4 ℂ)).morphDefect
        sagleMalcev4ComplexTwist ⁅x, y⁆ z +
      (HomBracketAlgebra.ofMalcevAlgebra ℂ (HomBracketAlgebra.SagleMalcev4 ℂ)).morphDefect
        sagleMalcev4ComplexTwist ⁅y, z⁆ x +
      (HomBracketAlgebra.ofMalcevAlgebra ℂ (HomBracketAlgebra.SagleMalcev4 ℂ)).morphDefect
        sagleMalcev4ComplexTwist ⁅z, x⁆ y = 0 := by
  ext i
  fin_cases i <;> simp [HomBracketAlgebra.morphDefect_def] <;> ring

/-- Despite satisfying the cyclic morphism-defect condition identically on `SagleMalcev4 ℂ`,
twisting `SagleMalcev4 ℂ` by `sagleMalcev4ComplexTwist` fails the Hom--Malcev identity. -/
theorem not_isHomMalcev_sagleMalcev4ComplexTwist :
    ¬ ((HomBracketAlgebra.ofMalcevAlgebra ℂ (HomBracketAlgebra.SagleMalcev4 ℂ)).twistBy
        sagleMalcev4ComplexTwist).IsHomMalcev := by
  intro h
  have hiff := (HomBracketAlgebra.isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic
    sagleMalcev4ComplexTwist sagleMalcev4ComplexTwist_cyclic_morphDefect).mp h
  have hval := hiff
    (HomBracketAlgebra.SagleMalcev4.basisVec ℂ 0)
    (HomBracketAlgebra.SagleMalcev4.basisVec ℂ 1)
    (HomBracketAlgebra.SagleMalcev4.basisVec ℂ 2)
  have h3 := congrArg (fun w : HomBracketAlgebra.SagleMalcev4 ℂ ↦ w.coord 3) hval
  simp only [malcevJacobian_apply,
    HomBracketAlgebra.SagleMalcev4.add_coord,
    HomBracketAlgebra.SagleMalcev4.lie_coord_zero,
    HomBracketAlgebra.SagleMalcev4.lie_coord_one,
    HomBracketAlgebra.SagleMalcev4.lie_coord_two,
    HomBracketAlgebra.SagleMalcev4.lie_coord_three,
    sagleMalcev4ComplexTwist_coord_zero, sagleMalcev4ComplexTwist_coord_one,
    sagleMalcev4ComplexTwist_coord_two, sagleMalcev4ComplexTwist_coord_three,
    HomBracketAlgebra.SagleMalcev4.basisVec_coord, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h3
  have hre := congrArg Complex.re (congrArg (· + (6 : ℂ)) h3)
  simp only [Complex.add_re, Complex.re_ofNat, Complex.neg_re] at hre
  norm_num at hre

/-- Complex Banach--Malcev algebra structure on `SagleMalcev4 ℂ`, with the sup norm induced by
its coordinate embedding into `Fin 4 → ℂ`. -/
@[ext]
structure BanachSagleMalcev4 where
  /-- Underlying element of `HomBracketAlgebra.SagleMalcev4 ℂ`. -/
  toSagle : HomBracketAlgebra.SagleMalcev4 ℂ

namespace BanachSagleMalcev4

/-- Coordinate map `BanachSagleMalcev4 → (Fin 4 → ℂ)`. -/
def toCoord (x : BanachSagleMalcev4) : Fin 4 → ℂ := x.toSagle.coord

theorem toSagle_injective : Function.Injective toSagle :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg BanachSagleMalcev4.mk h

theorem toCoord_injective : Function.Injective toCoord := by
  intro x y h
  ext i
  exact congrFun h i

instance instZero : Zero BanachSagleMalcev4 := ⟨⟨0⟩⟩
instance instInhabited : Inhabited BanachSagleMalcev4 := ⟨0⟩
instance instAdd : Add BanachSagleMalcev4 := ⟨fun x y ↦ ⟨x.toSagle + y.toSagle⟩⟩
instance instNeg : Neg BanachSagleMalcev4 := ⟨fun x ↦ ⟨-x.toSagle⟩⟩
instance instSub : Sub BanachSagleMalcev4 := ⟨fun x y ↦ ⟨x.toSagle - y.toSagle⟩⟩
instance instSMul {S : Type*} [SMul S ℂ] : SMul S BanachSagleMalcev4 :=
  ⟨fun s x ↦ ⟨s • x.toSagle⟩⟩

@[simp, grind =] theorem zero_toSagle : (0 : BanachSagleMalcev4).toSagle = 0 := rfl
@[simp, grind =] theorem add_toSagle (x y : BanachSagleMalcev4) :
    (x + y).toSagle = x.toSagle + y.toSagle := rfl
@[simp, grind =] theorem neg_toSagle (x : BanachSagleMalcev4) :
    (-x).toSagle = -x.toSagle := rfl
@[simp, grind =] theorem sub_toSagle (x y : BanachSagleMalcev4) :
    (x - y).toSagle = x.toSagle - y.toSagle := rfl
@[simp, grind =] theorem smul_toSagle {S : Type*} [SMul S ℂ] (s : S)
    (x : BanachSagleMalcev4) : (s • x).toSagle = s • x.toSagle := rfl

instance instAddCommGroup : AddCommGroup BanachSagleMalcev4 :=
  Function.Injective.addCommGroup toSagle toSagle_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance instModule : Module ℂ BanachSagleMalcev4 :=
  Function.Injective.module ℂ ⟨⟨toSagle, rfl⟩, fun _ _ ↦ rfl⟩
    toSagle_injective fun _ _ ↦ rfl

instance instBracket : Bracket BanachSagleMalcev4 BanachSagleMalcev4 :=
  ⟨fun x y ↦ ⟨⁅x.toSagle, y.toSagle⁆⟩⟩

@[simp, grind =] theorem lie_toSagle (x y : BanachSagleMalcev4) :
    ⁅x, y⁆.toSagle = ⁅x.toSagle, y.toSagle⁆ := rfl

instance instMalcevRing : MalcevRing BanachSagleMalcev4 :=
  { toAddCommGroup := instAddCommGroup
    toBracket := instBracket
    add_lie := fun x y z ↦ toSagle_injective (MalcevRing.add_lie x.toSagle y.toSagle z.toSagle)
    lie_add := fun x y z ↦ toSagle_injective (MalcevRing.lie_add x.toSagle y.toSagle z.toSagle)
    lie_self := fun x ↦ toSagle_injective (MalcevRing.lie_self x.toSagle)
    malcev_jacobi := fun x y z ↦ toSagle_injective <| by
      simpa only [malcevJacobian_apply, add_toSagle, lie_toSagle] using
        MalcevRing.malcev_jacobi x.toSagle y.toSagle z.toSagle }

instance instMalcevAlgebra : MalcevAlgebra ℂ BanachSagleMalcev4 :=
  { toModule := instModule
    smul_lie := fun r x y ↦ toSagle_injective (MalcevAlgebra.smul_lie r x.toSagle y.toSagle)
    lie_smul := fun r x y ↦ toSagle_injective (MalcevAlgebra.lie_smul r x.toSagle y.toSagle) }

/-- Coordinate linear embedding `BanachSagleMalcev4 →ₗ[ℂ] (Fin 4 → ℂ)`. -/
def toCoordLinearMap : BanachSagleMalcev4 →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := toCoord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toCoordLinearMap_apply (x : BanachSagleMalcev4) :
    toCoordLinearMap x = x.toCoord := rfl

instance instNormedAddCommGroup : NormedAddCommGroup BanachSagleMalcev4 :=
  NormedAddCommGroup.induced BanachSagleMalcev4 (Fin 4 → ℂ)
    toCoordLinearMap.toAddMonoidHom toCoord_injective

instance instNormedSpace : NormedSpace ℂ BanachSagleMalcev4 :=
  NormedSpace.induced ℂ BanachSagleMalcev4 (Fin 4 → ℂ) toCoordLinearMap

instance instNormedMalcevRing : NormedMalcevRing BanachSagleMalcev4 where

instance instNormedMalcevAlgebra : NormedMalcevAlgebra ℂ BanachSagleMalcev4 where

theorem norm_eq_toCoord (x : BanachSagleMalcev4) : ‖x‖ = ‖x.toCoord‖ := rfl

instance instFiniteDimensional : FiniteDimensional ℂ BanachSagleMalcev4 :=
  Module.Finite.of_injective toCoordLinearMap toCoord_injective

instance instCompleteSpace : CompleteSpace BanachSagleMalcev4 :=
  FiniteDimensional.completeSpace ℂ BanachSagleMalcev4

/-- Standard `i`-th basis vector of `BanachSagleMalcev4`. -/
def basisVec (i : Fin 4) : BanachSagleMalcev4 :=
  ⟨HomBracketAlgebra.SagleMalcev4.basisVec ℂ i⟩

@[simp, grind =] theorem basisVec_toSagle (i : Fin 4) :
    (basisVec i).toSagle = HomBracketAlgebra.SagleMalcev4.basisVec ℂ i := rfl

end BanachSagleMalcev4

/-- Boundedness of the Malcev bracket on `BanachSagleMalcev4` (`‖⁅x, y⁆‖ ≤ 4 * ‖x‖ * ‖y‖`). -/
theorem banachSagleMalcev4_bracket_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : BanachSagleMalcev4, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖ := by
  refine ⟨4, by norm_num, fun x y ↦ ?_⟩
  rw [BanachSagleMalcev4.norm_eq_toCoord, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hx : ∀ j : Fin 4, ‖x.toCoord j‖ ≤ ‖x‖ := fun j ↦ norm_le_pi_norm x.toCoord j
  have hy : ∀ j : Fin 4, ‖y.toCoord j‖ ≤ ‖y‖ := fun j ↦ norm_le_pi_norm y.toCoord j
  have hterm : ∀ j k : Fin 4, ‖x.toCoord j * y.toCoord k‖ ≤ ‖x‖ * ‖y‖ := fun j k ↦ by
    rw [norm_mul]
    exact mul_le_mul (hx j) (hy k) (norm_nonneg _) (norm_nonneg _)
  have hterm' : ∀ j k : Fin 4, ‖y.toCoord j * x.toCoord k‖ ≤ ‖x‖ * ‖y‖ := fun j k ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hx k) (hy j) (norm_nonneg _) (norm_nonneg _)
  fin_cases i
  · change ‖⁅x.toSagle, y.toSagle⁆.coord 0‖ ≤ 4 * ‖x‖ * ‖y‖
    rw [HomBracketAlgebra.SagleMalcev4.lie_coord_zero, norm_zero]
    positivity
  · change ‖⁅x.toSagle, y.toSagle⁆.coord 1‖ ≤ 4 * ‖x‖ * ‖y‖
    rw [HomBracketAlgebra.SagleMalcev4.lie_coord_one]
    have h1 : ‖x.toCoord 0 * y.toCoord 1 - y.toCoord 0 * x.toCoord 1‖ ≤ 2 * (‖x‖ * ‖y‖) :=
      ((norm_sub_le _ _).trans (add_le_add (hterm 0 1) (hterm' 0 1))).trans_eq (by ring)
    exact h1.trans (by linarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)])
  · change ‖⁅x.toSagle, y.toSagle⁆.coord 2‖ ≤ 4 * ‖x‖ * ‖y‖
    rw [HomBracketAlgebra.SagleMalcev4.lie_coord_two]
    have h2 : ‖x.toCoord 0 * y.toCoord 2 - y.toCoord 0 * x.toCoord 2‖ ≤ 2 * (‖x‖ * ‖y‖) :=
      ((norm_sub_le _ _).trans (add_le_add (hterm 0 2) (hterm' 0 2))).trans_eq (by ring)
    exact h2.trans (by linarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)])
  · change ‖⁅x.toSagle, y.toSagle⁆.coord 3‖ ≤ 4 * ‖x‖ * ‖y‖
    rw [HomBracketAlgebra.SagleMalcev4.lie_coord_three]
    have h31 : ‖-(x.toCoord 0 * y.toCoord 3 - y.toCoord 0 * x.toCoord 3)‖ ≤ 2 * (‖x‖ * ‖y‖) := by
      rw [norm_neg]
      exact ((norm_sub_le _ _).trans (add_le_add (hterm 0 3) (hterm' 0 3))).trans_eq (by ring)
    have h32 : ‖x.toCoord 1 * y.toCoord 2 - x.toCoord 2 * y.toCoord 1‖ ≤ 2 * (‖x‖ * ‖y‖) :=
      ((norm_sub_le _ _).trans (add_le_add (hterm 1 2) (hterm 2 1))).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add h31 h32)).trans_eq (by ring)

/-- Bounded complex-linear diagonal twist `diag(-1, 2, 1, 1)` on the Banach--Malcev algebra
`BanachSagleMalcev4`. -/
def banachSagleMalcev4Twist : BanachSagleMalcev4 →L[ℂ] BanachSagleMalcev4 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨sagleMalcev4ComplexTwist x.toSagle⟩
      map_add' := fun x y ↦ BanachSagleMalcev4.toSagle_injective (map_add _ _ _)
      map_smul' := fun c x ↦ BanachSagleMalcev4.toSagle_injective (map_smul _ _ _) }
    2 fun x ↦ by
      rw [BanachSagleMalcev4.norm_eq_toCoord, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hx : ∀ j : Fin 4, ‖x.toCoord j‖ ≤ ‖x‖ := fun j ↦ norm_le_pi_norm x.toCoord j
      fin_cases i
      · change ‖(sagleMalcev4ComplexTwist x.toSagle).coord 0‖ ≤ 2 * ‖x‖
        rw [sagleMalcev4ComplexTwist_coord_zero, norm_neg]
        exact (hx 0).trans (by linarith [norm_nonneg x])
      · change ‖(sagleMalcev4ComplexTwist x.toSagle).coord 1‖ ≤ 2 * ‖x‖
        rw [sagleMalcev4ComplexTwist_coord_one, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hx 1) zero_le_two
      · change ‖(sagleMalcev4ComplexTwist x.toSagle).coord 2‖ ≤ 2 * ‖x‖
        rw [sagleMalcev4ComplexTwist_coord_two]
        exact (hx 2).trans (by linarith [norm_nonneg x])
      · change ‖(sagleMalcev4ComplexTwist x.toSagle).coord 3‖ ≤ 2 * ‖x‖
        rw [sagleMalcev4ComplexTwist_coord_three]
        exact (hx 3).trans (by linarith [norm_nonneg x])

@[simp, grind =]
theorem banachSagleMalcev4Twist_toSagle (x : BanachSagleMalcev4) :
    (banachSagleMalcev4Twist x).toSagle = sagleMalcev4ComplexTwist x.toSagle := rfl

/-- `banachSagleMalcev4Twist` satisfies the cyclic morphism-defect identity
`\eqref{eq:Phi-condition}` identically on `BanachSagleMalcev4`. -/
theorem banachSagleMalcev4Twist_cyclic_morphDefect (x y z : BanachSagleMalcev4) :
    (HomBracketAlgebra.ofMalcevAlgebra ℂ BanachSagleMalcev4).morphDefect
        banachSagleMalcev4Twist.toLinearMap ⁅x, y⁆ z +
      (HomBracketAlgebra.ofMalcevAlgebra ℂ BanachSagleMalcev4).morphDefect
        banachSagleMalcev4Twist.toLinearMap ⁅y, z⁆ x +
      (HomBracketAlgebra.ofMalcevAlgebra ℂ BanachSagleMalcev4).morphDefect
        banachSagleMalcev4Twist.toLinearMap ⁅z, x⁆ y = 0 := by
  apply BanachSagleMalcev4.toSagle_injective
  simpa only [HomBracketAlgebra.morphDefect_def, BanachSagleMalcev4.add_toSagle,
    BanachSagleMalcev4.sub_toSagle, BanachSagleMalcev4.zero_toSagle,
    HomBracketAlgebra.ofMalcevAlgebra_bracket, BanachSagleMalcev4.lie_toSagle,
    ContinuousLinearMap.coe_coe, banachSagleMalcev4Twist_toSagle] using
    sagleMalcev4ComplexTwist_cyclic_morphDefect x.toSagle y.toSagle z.toSagle

/-- Refutation of Theorem 3.8 directly on the genuine Banach--Malcev algebra
`BanachSagleMalcev4`: `banachSagleMalcev4Twist` satisfies the cyclic morphism-defect condition
identically, yet `HomBanachBracketAlgebra.ofMalcevAlgebra BanachSagleMalcev4 ...` fails
`IsHomMalcev`. -/
theorem not_isHomMalcev_banachSagleMalcev4Twist :
    ¬ (HomBanachBracketAlgebra.ofMalcevAlgebra BanachSagleMalcev4 banachSagleMalcev4Twist
      banachSagleMalcev4_bracket_bound).toHomBracketAlgebra.IsHomMalcev := by
  intro h
  have hiff := (HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebra_iff_of_cyclic
    BanachSagleMalcev4 banachSagleMalcev4Twist banachSagleMalcev4_bracket_bound
    banachSagleMalcev4Twist_cyclic_morphDefect).mp h
  have hval := congrArg BanachSagleMalcev4.toSagle
    (hiff (BanachSagleMalcev4.basisVec 0) (BanachSagleMalcev4.basisVec 1)
      (BanachSagleMalcev4.basisVec 2))
  have h3 := congrArg (fun w : HomBracketAlgebra.SagleMalcev4 ℂ ↦ w.coord 3) hval
  simp only [malcevJacobian_apply, BanachSagleMalcev4.add_toSagle,
    BanachSagleMalcev4.lie_toSagle, banachSagleMalcev4Twist_toSagle,
    BanachSagleMalcev4.basisVec_toSagle,
    HomBracketAlgebra.SagleMalcev4.add_coord,
    HomBracketAlgebra.SagleMalcev4.lie_coord_zero,
    HomBracketAlgebra.SagleMalcev4.lie_coord_one,
    HomBracketAlgebra.SagleMalcev4.lie_coord_two,
    HomBracketAlgebra.SagleMalcev4.lie_coord_three,
    sagleMalcev4ComplexTwist_coord_zero, sagleMalcev4ComplexTwist_coord_one,
    sagleMalcev4ComplexTwist_coord_two, sagleMalcev4ComplexTwist_coord_three,
    HomBracketAlgebra.SagleMalcev4.basisVec_coord, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h3
  have hre := congrArg Complex.re (congrArg (· + (6 : ℂ)) h3)
  simp only [Complex.add_re, Complex.re_ofNat, Complex.neg_re] at hre
  norm_num at hre

end MalcevCyclicDefectCounterexample

/-! ### 3. Flow-Bracket Commutation Counterexample (Theorems 3.4 & 4.4) -/

section FlowBracketCounterexample

/-- Complex Banach operator algebra `B(ℂ³) = (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)` on `ℂ³`. -/
abbrev Op3 := (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)

/-- Embed a `3 × 3` complex matrix as a bounded operator on `Fin 3 → ℂ`. -/
def op3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Op3 :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
theorem op3_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    op3 M v = M.mulVec v := rfl

theorem op3_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    op3 (A * B) = op3 A * op3 B := by
  ext v i
  simp [Matrix.mulVec_mulVec]

theorem op3_one : op3 (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext v i
  simp

/-- Diagonal involution matrix `U = diag(1, -1, 1)` in `Matrix (Fin 3) (Fin 3) ℂ`. -/
def involutionDiag3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1, 1]

/-- Inner involutive `*`-automorphism `T ↦ op3 U * T * op3 U` on `B(ℂ³)`. -/
def involutionTwist3 : Op3 →L[ℂ] Op3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ op3 involutionDiag3 * T * op3 involutionDiag3
      map_add' := fun A B ↦ by simp only [mul_add, add_mul]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }

@[simp, grind =]
theorem involutionTwist3_apply (T : Op3) :
    involutionTwist3 T = op3 involutionDiag3 * T * op3 involutionDiag3 := rfl

/-- `involutionTwist3` is multiplicative on `B(ℂ³)`. -/
theorem involutionTwist3_map_mul (A B : Op3) :
    involutionTwist3 (A * B) = involutionTwist3 A * involutionTwist3 B := by
  have hu2 : op3 involutionDiag3 * op3 involutionDiag3 = 1 := by
    rw [← op3_mul, ← op3_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [involutionDiag3, Matrix.mul_apply, Fin.sum_univ_three]
  calc op3 involutionDiag3 * (A * B) * op3 involutionDiag3
      = op3 involutionDiag3 * A * 1 * B * op3 involutionDiag3 := by simp [mul_assoc]
    _ = op3 involutionDiag3 * A * (op3 involutionDiag3 * op3 involutionDiag3) * B *
          op3 involutionDiag3 := by rw [hu2]
    _ = (op3 involutionDiag3 * A * op3 involutionDiag3) *
          (op3 involutionDiag3 * B * op3 involutionDiag3) := by simp only [mul_assoc]

/-- Generator `X = op3 diag(i, 0, -i)` in `B(ℂ³)`, fixed by `involutionTwist3`. -/
def involutionGen3 : Op3 :=
  op3 (Matrix.diagonal ![Complex.I, 0, -Complex.I])

/-- `involutionTwist3` fixes `involutionGen3`, so `involutionTwist3` commutes with
`adTwisted involutionTwist3 involutionGen3` (Assumption `(A2)` holds). -/
theorem involutionTwist3_comm_adTwisted :
    involutionTwist3.comp (adTwisted involutionTwist3 involutionGen3) =
      (adTwisted involutionTwist3 involutionGen3).comp involutionTwist3 := by
  refine adTwisted_comm_twist_of_map_mul involutionTwist3 involutionTwist3_map_mul ?_
  ext v i
  fin_cases i <;>
    simp [involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma adTwisted_involution_e01 :
    adTwisted involutionTwist3 involutionGen3
      (op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))) =
    (-Complex.I) • op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)) := by
  ext v i
  fin_cases i <;>
    simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma adTwisted_involution_e12 :
    adTwisted involutionTwist3 involutionGen3
      (op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))) =
    (-Complex.I) • op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ)) := by
  ext v i
  fin_cases i <;>
    simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma adTwisted_involution_e02 :
    adTwisted involutionTwist3 involutionGen3
      (op3 (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ))) =
    ((2 : ℂ) * Complex.I) • op3 (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ)) := by
  ext v i
  fin_cases i <;>
    simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  ring

private lemma bracket_involution_e01_e12 :
    (HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3).bracketCLM
      (op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)))
      (op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))) =
    op3 (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ)) := by
  ext v i
  fin_cases i <;>
    simp [HomBanachBracketAlgebra.ofBanachAlgebra_bracketCLM, involutionDiag3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Even when `(A, [·, ·]_α, α)` is a Hom--Lie Banach algebra and `α` commutes with
`δ = ad_α(X)`, the derivation Leibniz identity `δ([a, b]_α) = [δ a, b]_α + [a, δ b]_α` used
in the proof of Theorem 3.4 fails (`2 i E_{02} ≠ -2 i E_{02}`). -/
theorem not_adTwisted_bracket_leibniz :
    let H := HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3
    let δ := adTwisted involutionTwist3 involutionGen3
    let a := op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
    let b := op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))
    δ (H.bracketCLM a b) ≠ H.bracketCLM (δ a) b + H.bracketCLM a (δ b) := by
  dsimp only
  rw [bracket_involution_e01_e12, adTwisted_involution_e02, adTwisted_involution_e01,
    adTwisted_involution_e12, map_smul, smul_apply, map_smul,
    bracket_involution_e01_e12]
  intro h
  have h02 := congrArg (fun T : Op3 ↦ T ![0, 0, 1] 0) h
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, op3_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.single_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] at h02
  have him := congrArg Complex.im h02
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, Complex.im_ofNat, Complex.I_re,
    Complex.add_im, Complex.neg_im] at him
  norm_num at him

private lemma exp_real_smul_restrictScalars_apply_of_apply_eq_smul
    (δ : Op3 →L[ℂ] Op3) (t : ℝ) {x : Op3} {μ : ℂ} (hx : δ x = μ • x) :
    NormedSpace.exp (t • δ.restrictScalars ℝ) x = Complex.exp ((t : ℂ) * μ) • x := by
  have hpow : ∀ n : ℕ, ((t • δ.restrictScalars ℝ) ^ n) x = (((t : ℂ) * μ) ^ n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      change (t • δ) ((((t : ℂ) * μ) ^ n) • x) = _
      rw [smul_apply, map_smul, hx, smul_smul, ← smul_assoc, Complex.real_smul, pow_succ']
      congr 1
      ring
  have heval : (ContinuousLinearMap.apply ℝ Op3 x)
      (NormedSpace.exp (t • δ.restrictScalars ℝ)) =
      Complex.exp ((t : ℂ) * μ) • x := by
    have hsum : Summable (fun n : ℕ ↦
        (Nat.factorial n : ℝ)⁻¹ • ((t • δ.restrictScalars ℝ) ^ n)) := by
      have hs := NormedSpace.expSeries_summable (𝕂 := ℝ) (t • δ.restrictScalars ℝ)
      simpa [NormedSpace.expSeries] using hs
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [(ContinuousLinearMap.apply ℝ Op3 x).map_tsum hsum]
    have hterm : (fun n : ℕ ↦ (ContinuousLinearMap.apply ℝ Op3 x)
        ((Nat.factorial n : ℝ)⁻¹ • ((t • δ.restrictScalars ℝ) ^ n))) =
        fun n : ℕ ↦ (((t : ℂ) * μ) ^ n / (Nat.factorial n : ℂ)) • x := by
      ext n
      simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow n]
      rw [← smul_assoc, Complex.real_smul]
      simp [div_eq_mul_inv, mul_comm]
    rw [hterm]
    have hcexp := ((NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) * μ)).hasSum).smul_const x
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simpa [NormedSpace.expSeries, div_eq_mul_inv, mul_comm] using hcexp.tsum_eq
  exact heval

/-- Equation `\eqref{eq:flow-bracket-comm}` (`T(t)[a, b]_α = [T(t)a, T(t)b]_α`) in the proof of
Theorem 3.4 fails at `t = π / 4` (`i E_{02} ≠ -i E_{02}`). -/
theorem not_exp_adTwisted_bracket_comm :
    let H := HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3
    let δ := adTwisted involutionTwist3 involutionGen3
    let T := fun t : ℝ ↦ NormedSpace.exp (t • δ.restrictScalars ℝ)
    let a := op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
    let b := op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))
    T (Real.pi / 4) (H.bracketCLM a b) ≠
      H.bracketCLM (T (Real.pi / 4) a) (T (Real.pi / 4) b) := by
  dsimp only
  set δ := adTwisted involutionTwist3 involutionGen3
  set a := op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
  set b := op3 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))
  have h1 := exp_real_smul_restrictScalars_apply_of_apply_eq_smul
    δ (Real.pi / 4) adTwisted_involution_e02
  have h2 := exp_real_smul_restrictScalars_apply_of_apply_eq_smul
    δ (Real.pi / 4) adTwisted_involution_e01
  have h3 := exp_real_smul_restrictScalars_apply_of_apply_eq_smul
    δ (Real.pi / 4) adTwisted_involution_e12
  rw [bracket_involution_e01_e12, h1, h2, h3]
  simp only [map_smul, smul_apply, bracket_involution_e01_e12, smul_smul, ← Complex.exp_add]
  intro h
  have h02 := congrArg (fun T : Op3 ↦ T ![0, 0, 1] 0) h
  simp only [smul_apply, Pi.smul_apply, op3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at h02
  have hexp1 : ((Real.pi / 4 : ℝ) : ℂ) * ((2 : ℂ) * Complex.I) =
      (Real.pi / 2 : ℝ) * Complex.I := by push_cast; ring
  have hexp2 : ((Real.pi / 4 : ℝ) : ℂ) * (-Complex.I) +
      ((Real.pi / 4 : ℝ) : ℂ) * (-Complex.I) = (-(Real.pi / 2) : ℝ) * Complex.I := by
    push_cast; ring
  rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at h02
  have him := congrArg Complex.im h02
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, ↓reduceIte, and_self, mul_one, mul_zero, add_zero, zero_add] at him
  norm_num at him

private lemma adTwisted_involution_e10 :
    adTwisted involutionTwist3 involutionGen3
      (op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ))) =
    Complex.I • op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ)) := by
  ext v i
  fin_cases i <;>
    simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

private lemma adTwisted_involution_single (i j : Fin 3) :
    ∃ r : ℝ,
      adTwisted involutionTwist3 involutionGen3 (op3 (Matrix.single i j (1 : ℂ))) =
        ((r : ℂ) * Complex.I) • op3 (Matrix.single i j (1 : ℂ)) := by
  fin_cases i <;> fin_cases j
  · refine ⟨0, ?_⟩
    ext v k; fin_cases k <;>
      simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  · refine ⟨-1, ?_⟩
    simpa using adTwisted_involution_e01
  · refine ⟨2, ?_⟩
    simpa using adTwisted_involution_e02
  · refine ⟨1, ?_⟩
    simpa using adTwisted_involution_e10
  · refine ⟨0, ?_⟩
    ext v k; fin_cases k <;>
      simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  · refine ⟨-1, ?_⟩
    simpa using adTwisted_involution_e12
  · refine ⟨-2, ?_⟩
    ext v k; fin_cases k <;>
      simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three];
      ring
  · refine ⟨1, ?_⟩
    ext v k; fin_cases k <;>
      simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  · refine ⟨0, ?_⟩
    ext v k; fin_cases k <;>
      simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]

private lemma innerTwistedGroup_apply_of_adTwisted_eq_smul
    (α : Op3 →L[ℂ] Op3) (X : Op3) {v : Op3} {μ : ℂ}
    (hv : adTwisted α X v = μ • v) (t : ℝ) :
    innerTwistedGroup α X t v = Complex.exp ((t : ℂ) * μ) • v := by
  rw [innerTwistedGroup_def, TauCeti.Semigroups.StronglyContinuousGroup.ofBounded_apply]
  exact exp_real_smul_restrictScalars_apply_of_apply_eq_smul (adTwisted α X) t hv

/-- Assumption `(A1)` (relative compactness of all orbits) holds on `B(ℂ³)` for
`involutionTwist3` and `involutionGen3`. -/
theorem involutionTwist3_isCompact_orbit (a : Op3) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup involutionTwist3 involutionGen3 t a)) := by
  have ha_eq : a = ∑ i : Fin 3, ∑ j : Fin 3,
      (a (Pi.single j 1) i) • op3 (Matrix.single i j (1 : ℂ)) := by
    ext v k
    have hv : v = ∑ j : Fin 3, v j • Pi.single j (1 : ℂ) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    fin_cases k <;>
      simp [Fin.sum_univ_three, op3_apply, Matrix.mulVec, dotProduct, Matrix.single_apply,
        mul_comm]
  let r : Fin 3 → Fin 3 → ℝ := fun i j ↦ (adTwisted_involution_single i j).choose
  have hr : ∀ i j : Fin 3,
      adTwisted involutionTwist3 involutionGen3 (op3 (Matrix.single i j (1 : ℂ))) =
        ((r i j : ℂ) * Complex.I) • op3 (Matrix.single i j (1 : ℂ)) :=
    fun i j ↦ (adTwisted_involution_single i j).choose_spec
  let K : Set (Fin 3 × Fin 3 → ℂ) :=
    Set.univ.pi fun p : Fin 3 × Fin 3 ↦ Metric.closedBall (0 : ℂ) ‖a (Pi.single p.2 1) p.1‖
  let Φ : (Fin 3 × Fin 3 → ℂ) → Op3 := fun c ↦
    ∑ p : Fin 3 × Fin 3, c p • op3 (Matrix.single p.1 p.2 (1 : ℂ))
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hΦ : Continuous Φ := by fun_prop
  have hsub : Set.range (fun t : ℝ ↦
      innerTwistedGroup involutionTwist3 involutionGen3 t a) ⊆ Φ '' K := by
    rintro _ ⟨t, rfl⟩
    refine ⟨fun p : Fin 3 × Fin 3 ↦
        a (Pi.single p.2 1) p.1 * Complex.exp ((t : ℂ) * ((r p.1 p.2 : ℂ) * Complex.I)),
      fun p _ ↦ ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_mul]
      have harg : (t : ℂ) * ((r p.1 p.2 : ℂ) * Complex.I) =
          Complex.I * ((t * r p.1 p.2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal, mul_one]
    · conv_rhs => rw [ha_eq]
      dsimp only [Φ]
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(innerTwistedGroup involutionTwist3 involutionGen3).isComplexLinear_apply
        (isComplexLinear_innerTwistedGroup involutionTwist3 involutionGen3) t,
        innerTwistedGroup_apply_of_adTwisted_eq_smul
          involutionTwist3 involutionGen3 (hr i j) t, smul_smul]
  exact (hK.image hΦ).of_isClosed_subset isClosed_closure
    ((hK.image hΦ).isClosed.closure_subset_iff.mpr hsub)

/-- Bundle of ALL hypotheses of Theorems 3.4 and 4.4 verified simultaneously for `Op3`,
`involutionTwist3`, and `involutionGen3`: Hom--Lie structure, `α`-twisted derivation property,
relative compactness of all orbits (Assumption 4.1), and commutation with both `δ` and `T(t)`
(Assumption 4.3). -/
theorem involutionTwist3_satisfies_hypotheses :
    (HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3).toHomBracketAlgebra.IsHomLie ∧
      IsTwistedDerivation involutionTwist3 (adTwisted involutionTwist3 involutionGen3) ∧
      (∀ a : Op3, IsCompact (closure (Set.range fun t : ℝ ↦
        innerTwistedGroup involutionTwist3 involutionGen3 t a))) ∧
      involutionTwist3.comp (adTwisted involutionTwist3 involutionGen3) =
        (adTwisted involutionTwist3 involutionGen3).comp involutionTwist3 ∧
      (∀ t : ℝ,
        involutionTwist3.comp
          ((innerTwistedGroup involutionTwist3 involutionGen3).complexOperator
            (isComplexLinear_innerTwistedGroup _ _) t) =
        ((innerTwistedGroup involutionTwist3 involutionGen3).complexOperator
          (isComplexLinear_innerTwistedGroup _ _) t).comp involutionTwist3) :=
  ⟨HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
      Op3 involutionTwist3 involutionTwist3_map_mul,
    isTwistedDerivation_adTwisted_of_map_mul
      involutionTwist3 involutionTwist3_map_mul involutionGen3,
    involutionTwist3_isCompact_orbit,
    involutionTwist3_comm_adTwisted,
    (innerTwistedGroup_comm_iff involutionTwist3 involutionGen3).mpr
      involutionTwist3_comm_adTwisted⟩

private lemma mem_ergodicSubspace_involution3_of_eigenvector {v : Op3} {ω : ℝ} (hω : 0 ≠ ω)
    (heig : ∀ t : ℝ, innerTwistedGroup involutionTwist3 involutionGen3 t v =
      Complex.exp ((ω : ℂ) * Complex.I * t) • v) :
    v ∈ ergodicSubspace involutionTwist3 involutionGen3 := by
  have hp := ((innerTwistedGroup involutionTwist3 involutionGen3).bohrProj_apply_eq_self_iff
    (isComplexLinear_innerTwistedGroup involutionTwist3 involutionGen3)
    involutionTwist3_isCompact_orbit ω v).mpr heig
  have h0 : (innerTwistedGroup involutionTwist3 involutionGen3).bohrProj
      (isComplexLinear_innerTwistedGroup involutionTwist3 involutionGen3)
      involutionTwist3_isCompact_orbit 0 v = 0 := by
    rw [← hp]
    exact (innerTwistedGroup involutionTwist3 involutionGen3).bohrProj_bohrProj_eq_zero
      (isComplexLinear_innerTwistedGroup involutionTwist3 involutionGen3)
      involutionTwist3_isCompact_orbit hω v
  have ht := (innerTwistedGroup involutionTwist3 involutionGen3).tendsto_bohrMean_bohrProj
    (isComplexLinear_innerTwistedGroup involutionTwist3 involutionGen3)
    involutionTwist3_isCompact_orbit 0 v
  rw [h0] at ht
  refine ht.congr fun R ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousGroup.bohrMean_def,
    TauCeti.Semigroups.StronglyContinuousGroup.complexTwist_zero]

/-- On `B(ℂ³)` with `involutionTwist3` and `involutionGen3`, `E_{01}` lies in
`ergodicSubspace` (as a `-i`-eigenvector of `δ = ad_α(X)`). -/
theorem e01_mem_ergodicSubspace_involution3 :
    op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)) ∈
      ergodicSubspace involutionTwist3 involutionGen3 := by
  let e01 := op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
  have heig : ∀ t : ℝ,
      innerTwistedGroup involutionTwist3 involutionGen3 t e01 =
        Complex.exp ((-1 : ℝ) * Complex.I * t) • e01 := by
    intro t
    have h := innerTwistedGroup_apply_of_adTwisted_eq_smul
      involutionTwist3 involutionGen3 adTwisted_involution_e01 t
    have harg : (t : ℂ) * (-Complex.I) = ((-1 : ℝ) : ℂ) * Complex.I * (t : ℂ) := by
      push_cast; ring
    simpa [e01, harg] using h
  exact mem_ergodicSubspace_involution3_of_eigenvector (by norm_num) heig

/-- On `B(ℂ³)` with `involutionTwist3` and `involutionGen3`, `E_{10}` also lies in
`ergodicSubspace` (as a `+i`-eigenvector of `δ = ad_α(X)`). -/
theorem e10_mem_ergodicSubspace_involution3 :
    op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ)) ∈
      ergodicSubspace involutionTwist3 involutionGen3 := by
  let e10 := op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ))
  have heig : ∀ t : ℝ,
      innerTwistedGroup involutionTwist3 involutionGen3 t e10 =
        Complex.exp ((1 : ℝ) * Complex.I * t) • e10 := by
    intro t
    have h := innerTwistedGroup_apply_of_adTwisted_eq_smul
      involutionTwist3 involutionGen3 adTwisted_involution_e10 t
    simpa [e10, mul_comm] using h
  exact mem_ergodicSubspace_involution3_of_eigenvector (by norm_num) heig

/-- Because `E_{01} ∈ ergodicSubspace \ {0}` while `almostPeriodicSubspace = ⊤`, the direct-sum
assertion `A = A_ap(δ) ⊕ A_erg(δ)` of Theorems 3.4 and 4.4 fails on `B(ℂ³)` with
`involutionTwist3` and `involutionGen3` (even though Assumptions 4.1 and 4.3 hold). -/
theorem not_isCompl_almostPeriodicSubspace_ergodicSubspace_involution3 :
    ¬ IsCompl (almostPeriodicSubspace involutionTwist3 involutionGen3)
      (ergodicSubspace involutionTwist3 involutionGen3) := by
  rw [isCompl_almostPeriodicSubspace_ergodicSubspace_iff
    involutionTwist3 involutionGen3 involutionTwist3_isCompact_orbit]
  intro hbot
  have hmem := e01_mem_ergodicSubspace_involution3
  rw [hbot, Submodule.mem_bot] at hmem
  have h01 := congrArg (fun T : Op3 ↦ T ![0, 1, 0] 0) hmem
  simp [op3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h01

/-- On `B(ℂ³)` with `involutionTwist3` and `involutionGen3`, `E_{01}, E_{10} ∈ ergodicSubspace`,
yet their twisted bracket `[E_{01}, E_{10}]_α = op3 diag(1, -1, 0)` lies in `fixedSubspace \ {0}`
and thus outside `ergodicSubspace` (refuting bracket closure of `A_erg(δ)` in Theorem 3.4). -/
theorem bracket_e01_e10_not_mem_ergodicSubspace_involution3 :
    let H := HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3
    let e01 := op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
    let e10 := op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ))
    e01 ∈ ergodicSubspace involutionTwist3 involutionGen3 ∧
      e10 ∈ ergodicSubspace involutionTwist3 involutionGen3 ∧
      H.bracketCLM e01 e10 ∉ ergodicSubspace involutionTwist3 involutionGen3 := by
  refine ⟨e01_mem_ergodicSubspace_involution3, e10_mem_ergodicSubspace_involution3, ?_⟩
  have hbr :
      (HomBanachBracketAlgebra.ofBanachAlgebra Op3 involutionTwist3).bracketCLM
        (op3 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)))
        (op3 (Matrix.single (1 : Fin 3) (0 : Fin 3) (1 : ℂ))) =
      op3 (Matrix.diagonal ![(1 : ℂ), -1, 0]) := by
    ext v i
    fin_cases i <;>
      simp [HomBanachBracketAlgebra.ofBanachAlgebra_bracketCLM, involutionDiag3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hbr]
  have hfixed : op3 (Matrix.diagonal ![(1 : ℂ), -1, 0]) ∈
      fixedSubspace involutionTwist3 involutionGen3 := by
    intro t
    have h0 : adTwisted involutionTwist3 involutionGen3
        (op3 (Matrix.diagonal ![(1 : ℂ), -1, 0])) =
        (0 : ℂ) • op3 (Matrix.diagonal ![(1 : ℂ), -1, 0]) := by
      ext v i
      fin_cases i <;>
        simp [adTwisted_apply, involutionGen3, involutionDiag3, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    simpa using innerTwistedGroup_apply_of_adTwisted_eq_smul
      involutionTwist3 involutionGen3 h0 t
  have hdisj := (isCompl_fixedSubspace_ergodicSubspace
    involutionTwist3 involutionGen3 involutionTwist3_isCompact_orbit).1
  intro herg
  have hbot : op3 (Matrix.diagonal ![(1 : ℂ), -1, 0]) ∈
      (⊥ : Submodule ℂ Op3) := by
    rw [← disjoint_iff.mp hdisj]
    exact ⟨hfixed, herg⟩
  rw [Submodule.mem_bot] at hbot
  have h00 := congrArg (fun T : Op3 ↦ T ![1, 0, 0] 0) hbot
  simp [op3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h00

end FlowBracketCounterexample

/-! ### 4. Unitary vs. Self-Adjoint Generator and Orbit Growth in Section 8.1 (`numX 8`) -/

section NumericalGeneratorNonSelfAdjoint

/-- The diagonal matrix `X = diag(exp(i k ω))_{k=0}^{N-1}` of §8.1 is unitary (`X^* X = 1`). -/
theorem star_numX_mul_self (N : ℕ) : star (numX N) * numX N = 1 := by
  rw [numX_def, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext k
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have harg : (starRingEnd ℂ) (Complex.I * (k.val : ℂ) * (numOmega : ℂ)) +
      Complex.I * (k.val : ℂ) * (numOmega : ℂ) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    ring
  rw [harg, Complex.exp_zero]

/-- For `N = 8` and `ω = √2 / 10`, `X = diag(exp(i k ω))_{k=0}^7` is not self-adjoint
(`X^* ≠ X`) because its `(1, 1)` entry has imaginary part `sin(√2 / 10) > 0`. -/
theorem star_numX_eight_ne : star (numX 8) ≠ numX 8 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ ↦ M 1 1) h
  simp only [Matrix.star_apply, Complex.star_def, numX_def, Matrix.diagonal_apply_eq, Fin.val_one,
    Nat.cast_one, mul_one] at h11
  rw [mul_comm Complex.I] at h11
  have him := congrArg Complex.im h11
  simp only [Complex.conj_im, Complex.exp_ofReal_mul_I_im] at him
  have hpos : 0 < Real.sin numOmega := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [numOmega_def]; positivity
    · have hsq : Real.sqrt 2 < 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      rw [numOmega_def]
      linarith
  linarith

section OrbitGrowth

open scoped Matrix.Norms.L2Operator

private lemma mat8_entry_norm_le (M : Matrix (Fin 8) (Fin 8) ℂ) (i j : Fin 8) :
    ‖M i j‖ ≤ ‖M‖ := by
  let ej : EuclideanSpace ℂ (Fin 8) := EuclideanSpace.single j 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hmul : ((EuclideanSpace.equiv (Fin 8) ℂ).symm (M.mulVec ej)) i = M i j := by simp [ej]
  calc ‖M i j‖ = ‖((EuclideanSpace.equiv (Fin 8) ℂ).symm (M.mulVec ej)) i‖ := by rw [hmul]
    _ ≤ ‖(EuclideanSpace.equiv (Fin 8) ℂ).symm (M.mulVec ej)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖M‖ * ‖ej‖ := M.l2_opNorm_mulVec ej
    _ = ‖M‖ := by rw [hej, mul_one]

/-- Disproof of the compactness claim in `main.tex:970`: in the §8.1 matrix setup (`N = 8`), the
`innerTwistedGroup` orbit of the cyclic shift matrix `numShift 8` is unbounded (its `(0, 1)` entry
grows as `exp((-μ.re) * R)` as `t = -R → -∞`, with `μ.re < 0`) and hence not relatively compact. -/
theorem not_isCompact_orbit_numShift_eight :
    ¬ IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup (numTwistCLM 8) (numX 8) t (numShift 8))) := by
  let ev01 : Matrix (Fin 8) (Fin 8) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M 0 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by rw [one_mul]; exact mat8_entry_norm_le M 0 1
  let μ : ℂ :=
    Complex.exp (-(2 * Real.pi * Complex.I * (numOmega : ℂ))) *
      (1 - Complex.exp (Complex.I * (numOmega : ℂ)))
  have hev_ad : ∀ M : Matrix (Fin 8) (Fin 8) ℂ,
      ev01 (adTwisted (numTwistCLM 8) (numX 8) M) = μ * ev01 M := by
    intro M
    change (numTwist 8 (numX 8 * M - M * numX 8)) 0 1 = μ * M 0 1
    have hnumU : numU 8 = Matrix.diagonal fun k : Fin 8 ↦
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (numOmega : ℂ)) := rfl
    rw [numTwist_def, hnumU, numX_def, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_eight,
      Fin.isValue, ite_mul, zero_mul, mul_ite, mul_zero, Fin.reduceEq, ↓reduceIte, add_zero,
      zero_add, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      Complex.exp_zero, one_mul, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * Complex.I * (numOmega : ℂ)) =
          -(2 * Real.pi * Complex.I * (numOmega : ℂ)) := by
      simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    simp only [μ]
    ring
  have hev_pow : ∀ (t : ℝ) (n : ℕ) (M : Matrix (Fin 8) (Fin 8) ℂ),
      ev01 ((((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)) ^ n) M) =
        ((t : ℂ) * μ) ^ n * ev01 M := by
    intro t n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, hev_ad, smul_eq_mul, pow_succ]
      ring
  have hev_exp : ∀ t : ℝ,
      ev01 (innerTwistedGroup (numTwistCLM 8) (numX 8) t (numShift 8)) =
        Complex.exp ((t : ℂ) * μ) := by
    intro t
    let evS : (Matrix (Fin 8) (Fin 8) ℂ →L[ℂ] Matrix (Fin 8) (Fin 8) ℂ) →L[ℂ]
        Matrix (Fin 8) (Fin 8) ℂ :=
      ContinuousLinearMap.apply ℂ (Matrix (Fin 8) (Fin 8) ℂ) (numShift 8)
    have hsum : Summable (fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ • ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)) ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8))
    have hsum_apply : Summable (fun n : ℕ ↦
        ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)) ^ n)
          (numShift 8)) :=
      hsum.map evS evS.continuous
    rw [innerTwistedGroup_apply]
    change ev01 (evS (NormedSpace.exp ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)))) = _
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    rw [evS.map_tsum hsum]
    change ev01 (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ •
      ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)) ^ n) (numShift 8)) = _
    rw [ev01.map_tsum hsum_apply]
    have hterm : (fun n : ℕ ↦ ev01 (((n.factorial : ℂ)⁻¹ •
        ((t : ℂ) • adTwisted (numTwistCLM 8) (numX 8)) ^ n) (numShift 8))) =
        fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ n := by
      ext n
      rw [smul_apply, map_smul, hev_pow, smul_eq_mul]
      have hs01 : ev01 (numShift 8) = 1 := by
        change (numShift 8) 0 1 = 1
        simp [numShift_apply]
      rw [hs01, mul_one]
    rw [hterm, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hcexp := (NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) * μ)).hasSum
    simp only [NormedSpace.expSeries_apply_eq, smul_eq_mul] at hcexp
    exact hcexp.tsum_eq.symm
  have hμ_re : μ.re = Real.cos (2 * Real.pi * numOmega) -
      Real.cos ((2 * Real.pi - 1) * numOmega) := by
    have hμ_eq : μ =
        Complex.exp (((-(2 * Real.pi * numOmega) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-((2 * Real.pi - 1) * numOmega) : ℝ) : ℂ) * Complex.I) := by
      simp only [μ, mul_sub, mul_one, ← Complex.exp_add]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
    rw [hμ_eq, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.cos_neg]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hμ_neg : μ.re < 0 := by
    have hω_pos : 0 < numOmega := by rw [numOmega_def]; positivity
    have hsq : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hω_lt : numOmega < 1 / 5 := by rw [numOmega_def]; linarith
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have h1_mem : (2 * Real.pi - 1) * numOmega ∈ Set.Icc 0 Real.pi := by
      constructor <;> nlinarith
    have h2_mem : 2 * Real.pi * numOmega ∈ Set.Icc 0 Real.pi := by
      constructor <;> nlinarith
    have hlt : (2 * Real.pi - 1) * numOmega < 2 * Real.pi * numOmega := by nlinarith
    have hcos := Real.strictAntiOn_cos h1_mem h2_mem hlt
    linarith
  intro hcomp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  have hbound : ∀ R : ℝ, Real.exp (R * (-μ.re)) ≤ C := fun R ↦ by
    have hmem : innerTwistedGroup (numTwistCLM 8) (numX 8) (-R) (numShift 8) ∈
        closure (Set.range fun t : ℝ ↦
          innerTwistedGroup (numTwistCLM 8) (numX 8) t (numShift 8)) :=
      subset_closure ⟨-R, rfl⟩
    have hle := hC _ hmem
    have hev : ‖ev01 (innerTwistedGroup (numTwistCLM 8) (numX 8) (-R) (numShift 8))‖ ≤
        ‖innerTwistedGroup (numTwistCLM 8) (numX 8) (-R) (numShift 8)‖ :=
      mat8_entry_norm_le _ 0 1
    rw [hev_exp (-R), Complex.norm_exp] at hev
    have hre : (((-R : ℝ) : ℂ) * μ).re = R * (-μ.re) := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre] at hev
    exact hev.trans hle
  have htend : Tendsto (fun R : ℝ ↦ Real.exp (R * (-μ.re))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by linarith : 0 < -μ.re))
  obtain ⟨R, hR⟩ := (htend.eventually_gt_atTop C).exists
  linarith [hbound R]

end OrbitGrowth

end NumericalGeneratorNonSelfAdjoint

end

end Papers.arxiv_2511_21026
