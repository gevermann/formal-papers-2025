module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianwen Zhu, Guilai Liu, Qinxiu Sun,
   "Extending structures for pre-Poisson algebras and pre-Poisson bialgebras", arXiv:2504.15092
   (v1), https://arxiv.org/abs/2504.15092, DOI: https://doi.org/10.1080/00927872.2025.2557367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15092.PreLieBialgebras

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Pre-Poisson Algebras, Pre-Poisson Bialgebras, and Matched Pairs

This module formalizes Section 4.2 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, covering quadratic pre-Poisson algebras (Definition 4.7 and Proposition `\label{pro:4.8}`),
pre-Poisson coalgebras and finite-dimensional duality (Definition 4.9, Eqs.
`\label{Pc1.1}`–`\label{Pc1.2}`), pre-Poisson bialgebras (Definition 4.10, Eqs.
`\label{ppba eq1.4}`, `\label{ppba eq1.1}`, `\label{ppba eq1.3}`, `\label{ppba eq1.2}`), matched
pairs of Poisson algebras (Proposition `\label{pro:411}` and Lemma `\label{lem:pre to poisson}`),
and the four-way Manin-triple equivalence of Theorem 4.13 (`\label{equiva1}`–`\label{equiva4}`).

## Main declarations

- `IsQuadraticPrePoisson`, `IsQuadraticPrePoisson.connes_symplectic`,
  `prePoissonOfConnesSymplectic`, `existsUnique_quadraticPrePoissonOfPoisson`: Definition 4.7 and
  Proposition `\label{pro:4.8}`.
- `IsPrePoissonCoalgebra`, `isPrePoissonCoalgebra_iff_dual`: Definition 4.9 and finite-dimensional
  duality (`zls.tex`, lines 1509–1518).
- `IsPrePoissonBialgebra`: Definition 4.10 (`zls.tex`, lines 1519–1549), with repaired sign on
  Eq. `\label{ppba eq1.4}`.
- `IsPoissonMatchedPair`, `isPoissonMatchedPair_iff_poissonDouble`: Proposition `\label{pro:411}`
  (`zls.tex`, lines 1551–1593).
- `IsPrePoissonMatchedPair.toPoissonMatchedPair`: Lemma `\label{lem:pre to poisson}` (`zls.tex`,
  lines 1595–1615).
- `prePoissonBialgebra_equiv_quadratic_matched`: Theorem 4.13 (`\label{equiva1}`–`\label{equiva4}`,
  `zls.tex`, lines 1618–1695).

## Source correspondence

- `zls.tex`, Section 4.2 (lines 1489–1695):
  - Definition 4.7 (lines 1490–1493): `IsQuadraticPrePoisson`.
  - Proposition `\label{pro:4.8}` (lines 1497–1505): `IsQuadraticPrePoisson.connes_symplectic`,
    `prePoissonOfConnesSymplectic`, `existsUnique_quadraticPrePoissonOfPoisson`.
  - Definition 4.9 & duality (lines 1509–1518): `IsPrePoissonCoalgebra`,
    `isPrePoissonCoalgebra_iff_dual`.
  - Definition 4.10 (lines 1519–1549): `IsPrePoissonBialgebra`.
  - Proposition `\label{pro:411}` (lines 1551–1593): `IsPoissonMatchedPair`,
    `isPoissonMatchedPair_iff_poissonDouble`.
  - Lemma `\label{lem:pre to poisson}` (lines 1595–1615):
    `IsPrePoissonMatchedPair.toPoissonMatchedPair`.
  - Theorem 4.13 (lines 1618–1695): `prePoissonBialgebra_equiv_quadratic_matched`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap TensorProduct

section PrePoissonBialgebras

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-! ### 1. Quadratic Pre-Poisson Algebras (Definition 4.7 & Proposition `\label{pro:4.8}`) -/

/-- Definition 4.7 (`zls.tex`, lines 1490–1493): `(P, ω)` is a quadratic pre-Poisson algebra if
`(P.zinbiel, ω)` is a quadratic Zinbiel algebra and `(P.preLie, ω)` is a quadratic pre-Lie algebra.
-/
def IsQuadraticPrePoisson (P : PrePoissonAlgebra k A) (ω : LinearMap.BilinForm k A) : Prop :=
  IsQuadraticZinbiel P.zinbiel ω ∧ IsQuadraticPreLie P.preLie ω

/-- Forward direction of Proposition `\label{pro:4.8}` (`zls.tex`, lines 1497–1500): on a quadratic
pre-Poisson algebra `(P, ω)`, `ω` is both a Connes cocycle on `(A, ★)` and a symplectic form on
`(A, [·,·])`. -/
theorem IsQuadraticPrePoisson.connes_symplectic {P : PrePoissonAlgebra k A}
    {ω : LinearMap.BilinForm k A} (h : IsQuadraticPrePoisson P ω) :
    IsConnesCocycle P.star ω ∧ IsSymplecticLie P.bracket ω := by
  refine ⟨⟨h.1.1, h.1.2.1, fun x y z ↦ ?_⟩, h.2.isSymplecticLie⟩
  have h1 := h.1.2.2 x y z
  have h2 := h.1.2.2 y x z
  have hyz : ω y (P.zinbiel.totalMul x z) = -ω (P.zinbiel.totalMul z x) y := by
    rw [P.zinbiel.totalMul_comm z x, h.1.2.1 y (P.zinbiel.totalMul x z)]
  have hxz : ω x (P.zinbiel.totalMul y z) = -ω (P.zinbiel.totalMul y z) x :=
    h.1.2.1 x (P.zinbiel.totalMul y z)
  have hst : ω (P.zinbiel.totalMul x y) z =
      ω (zinbielMul P.zinbiel x y) z + ω (zinbielMul P.zinbiel y x) z := by
    rw [zinbiel_totalMul_eq_add_flip, map_add, LinearMap.add_apply]
  change ω (P.zinbiel.totalMul x y) z + ω (P.zinbiel.totalMul y z) x +
    ω (P.zinbiel.totalMul z x) y = 0
  linear_combination hst + h1 + h2 + hyz + hxz

/-- Converse construction of Proposition `\label{pro:4.8}` (`zls.tex`, lines 1500–1505) for
arbitrary dimension when bilinear maps `mul` and `circ` satisfying Eqs. `\label{ef1}` and
`\label{ef2}` are given. -/
def prePoissonOfConnesSymplectic {star bracket : A →ₗ[k] A →ₗ[k] A}
    (hPois : IsPoissonAlgOps star bracket)
    {ω : LinearMap.BilinForm k A}
    (hConnes : IsConnesCocycle star ω) (hSymp : IsSymplecticLie bracket ω)
    (mul circ : A →ₗ[k] A →ₗ[k] A)
    (hmul : ∀ x y z : A, ω (mul x y) z = ω y (star x z))
    (hcirc : ∀ x y z : A, ω (circ x y) z = -ω y (bracket x z)) :
    PrePoissonAlgebra k A :=
  let Z := zinbielOfConnesCocycle hPois.2.1 hPois.1 hConnes mul hmul
  have hZ_mul : zinbielMul Z = mul := zinbielMul_zinbielAlgebraOfMul _ _
  have hZ_tot : Z.totalMul = star :=
    zinbielOfConnesCocycle_totalMul hPois.2.1 hPois.1 hConnes mul hmul
  have hLS := preLieOfSymplecticLie hSymp circ hcirc
  have hbr_skew : ∀ x y : A, bracket y x = -bracket x y := fun x y ↦ by
    have h0 := hPois.2.2.1 (x + y)
    simp only [map_add, LinearMap.add_apply, hPois.2.2.1 x, hPois.2.2.1 y, zero_add,
      add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  { zinbiel := Z
    preLie := circ
    preLie_leftSymm' := hLS.1
    comm_zinbiel' := fun x y z ↦ by
      rw [hZ_mul, hLS.2]
      apply sub_eq_zero.mp
      apply hConnes.1.1; intro w
      simp only [map_sub, LinearMap.sub_apply, hmul, hcirc]
      have hleib := hPois.2.2.2.2 y w x
      have heq : star (bracket x y) w = bracket x (star y w) - star y (bracket x w) := by
        rw [hleib]; abel
      rw [heq, map_sub]
      ring
    total_preLie' := fun x y z ↦ by
      rw [hZ_mul, hZ_tot]
      apply sub_eq_zero.mp
      apply hConnes.1.1; intro w
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hmul, hcirc]
      have hl1 := hPois.2.2.2.2 x w y
      have hl2 := hPois.2.2.2.2 y w x
      have hl3 := hPois.2.2.2.2 x y w
      have hsum : bracket y (star x w) + bracket x (star y w) = bracket (star x y) w := by
        rw [hl1, hl2, hbr_skew x y]
        simp only [map_neg, LinearMap.neg_apply]
        have hs1 : star x (bracket y w) = -star x (bracket w y) := by
          rw [hbr_skew w y, map_neg]
        have hs2 : star y (bracket x w) = -star (bracket w x) y := by
          rw [hPois.2.1 y (bracket x w), hbr_skew w x, map_neg, LinearMap.neg_apply]
        have hs3 : bracket (star x y) w = -bracket w (star x y) := hbr_skew w (star x y)
        rw [hs1, hs2, hs3, hl3]
        abel
      have hw_sum : -ω z (bracket y (star x w)) - ω z (bracket x (star y w)) =
          -ω z (bracket (star x y) w) := by
        rw [← hsum, map_add]; ring
      linear_combination -hw_sum }

/-- Proposition `\label{pro:4.8}` (`zls.tex`, lines 1500–1505) on a finite-dimensional Poisson
algebra `(A, star, bracket)`: if `ω` is both a Connes cocycle on `(A, star)` and a symplectic form
on `(A, bracket)`, there exists a unique compatible quadratic pre-Poisson algebra `P` on `A` with
`P.star = star` and `P.bracket = bracket`. -/
theorem existsUnique_quadraticPrePoissonOfPoisson [FiniteDimensional k A]
    {star bracket : A →ₗ[k] A →ₗ[k] A} (hPois : IsPoissonAlgOps star bracket)
    {ω : LinearMap.BilinForm k A}
    (hConnes : IsConnesCocycle star ω) (hSymp : IsSymplecticLie bracket ω) :
    ∃! P : PrePoissonAlgebra k A,
      IsQuadraticPrePoisson P ω ∧ P.star = star ∧ P.bracket = bracket := by
  obtain ⟨Z₀, ⟨hZ_compat, hZ_tot⟩, hZ_uniq⟩ :=
    existsUnique_zinbielOfConnesCocycle hPois.2.1 hPois.1 hConnes
  obtain ⟨circ₀, ⟨hL_compat, hL_ls, hL_br⟩, hL_uniq⟩ := existsUnique_preLieOfSymplecticLie hSymp
  let P₀ := prePoissonOfConnesSymplectic hPois hConnes hSymp (zinbielMul Z₀) circ₀
    hZ_compat hL_compat
  have hP₀_mul : P₀.mul = zinbielMul Z₀ := by ext x y; rfl
  have hP₀_star : P₀.star = star :=
    zinbielOfConnesCocycle_totalMul hPois.2.1 hPois.1 hConnes (zinbielMul Z₀) hZ_compat
  have hP₀_br : P₀.bracket = bracket := hL_br
  refine ⟨P₀, ⟨⟨⟨hConnes.1, hConnes.2.1, fun x y z ↦ ?_⟩,
    ⟨hL_ls, hConnes.1, hConnes.2.1, fun x y z ↦ ?_⟩⟩, hP₀_star, hP₀_br⟩, ?_⟩
  · change ω (P₀.mul x y) z = ω y (P₀.star x z)
    rw [hP₀_mul, hP₀_star]; exact hZ_compat x y z
  · change ω (P₀.preLie x y) z = -ω y (P₀.bracket x z)
    rw [hP₀_br]; exact hL_compat x y z
  · rintro P' ⟨⟨hQZ, hQL⟩, hS', hB'⟩
    have hZ_eq : P'.zinbiel = P₀.zinbiel := by
      have h1 : P'.zinbiel = Z₀ := hZ_uniq P'.zinbiel ⟨by
        intro x y z; rw [← hS']; exact hQZ.2.2 x y z, hS'⟩
      have h2 : P₀.zinbiel = Z₀ := hZ_uniq P₀.zinbiel ⟨by
        intro x y z; change ω (P₀.mul x y) z = _; rw [hP₀_mul]; exact hZ_compat x y z, hP₀_star⟩
      exact h1.trans h2.symm
    have hL_eq : P'.preLie = P₀.preLie := by
      refine hL_uniq P'.preLie ⟨?_, hQL.1, hB'⟩
      intro x y z
      rw [← hB']
      exact hQL.2.2.2 x y z
    exact PrePoissonAlgebra.ext hZ_eq hL_eq

/-! ### 2. Pre-Poisson Coalgebras and Pre-Poisson Bialgebras (Definitions 4.9 & 4.10) -/

/-- Definition 4.9 (`zls.tex`, lines 1509–1515, Eqs. `\label{Pc1.1}`–`\label{Pc1.2}`): `(A, Δ, δ)`
is a pre-Poisson coalgebra if `(A, Δ)` is a Zinbiel coalgebra, `(A, δ)` is a pre-Lie coalgebra,
and Eqs. `\label{Pc1.1}` and `\label{Pc1.2}` hold. -/
def IsPrePoissonCoalgebra (Δ δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  IsZinbielCoalgebra Δ ∧
  IsPreLieCoalgebra δ ∧
  (∀ x : A,
    TensorProduct.map ((LinearMap.id - tensorSwap k A).comp δ) LinearMap.id (Δ x) =
      assocLeft k A (TensorProduct.map LinearMap.id Δ (δ x)) -
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)))) ∧
  (∀ x : A,
    TensorProduct.map ((LinearMap.id + tensorSwap k A).comp Δ) LinearMap.id (δ x) =
      assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)) +
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x))))

/-- Finite-dimensional duality (`zls.tex`, lines 1517–1518): `(A, Δ, δ)` is a pre-Poisson coalgebra
if and only if `(A*, Δ*, δ*)` is a pre-Poisson algebra. -/
theorem isPrePoissonCoalgebra_iff_dual [FiniteDimensional k A] (Δ δ : A →ₗ[k] A ⊗[k] A) :
    IsPrePoissonCoalgebra Δ δ ↔
      ∃ P₂ : PrePoissonAlgebra k (Module.Dual k A),
        P₂.mul = dualComul Δ ∧ P₂.preLie = dualComul δ := by
  have heval_diff : ∀ (a b c : Module.Dual k A) (t : A ⊗[k] A),
      evalTensor3 a b c
          (TensorProduct.map ((LinearMap.id - tensorSwap k A).comp δ) LinearMap.id t) =
        evalTensor2 (commBracket (dualComul δ) a b) c t := by
    intro a b c t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [evalTensor3_map_left]
      simp [commBracket_apply, evalTensor2_tensorSwap]
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have heval_sum : ∀ (a b c : Module.Dual k A) (t : A ⊗[k] A),
      evalTensor3 a b c
          (TensorProduct.map ((LinearMap.id + tensorSwap k A).comp Δ) LinearMap.id t) =
        evalTensor2 (dualComul Δ a b + dualComul Δ b a) c t := by
    intro a b c t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [evalTensor3_map_left]
      simp [evalTensor2_tensorSwap]
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  constructor
  · rintro ⟨hZ, hL, hpc1, hpc2⟩
    let Z₂ := zinbielAlgebraOfMul (dualComul Δ) ((isZinbielCoalgebra_iff_dual Δ).mp hZ)
    have hZ₂_mul : zinbielMul Z₂ = dualComul Δ := zinbielMul_zinbielAlgebraOfMul _ _
    refine ⟨{
      zinbiel := Z₂
      preLie := dualComul δ
      preLie_leftSymm' := (isPreLieCoalgebra_iff_dual δ).mp hL
      comm_zinbiel' := fun a b c ↦ by
        rw [hZ₂_mul]
        ext x
        have hx := congrArg (evalTensor3 a b c) (hpc1 x)
        simp only [heval_diff, map_sub, evalTensor3_tensorSwap12, evalTensor3_map_right] at hx
        simpa [LinearMap.sub_apply] using hx
      total_preLie' := fun a b c ↦ by
        rw [zinbiel_totalMul_eq_add_flip, hZ₂_mul]
        ext x
        have hx := congrArg (evalTensor3 a b c) (hpc2 x)
        simp only [heval_sum, map_add, evalTensor3_tensorSwap12, evalTensor3_map_right] at hx
        simpa [LinearMap.add_apply] using hx }, hZ₂_mul, rfl⟩
  · rintro ⟨P₂, hΔ, hδ⟩
    refine ⟨(isZinbielCoalgebra_iff_dual Δ).mpr fun a b c ↦ ?_,
      (isPreLieCoalgebra_iff_dual δ).mpr (hδ ▸ P₂.preLie_leftSymm),
      fun x ↦ ?_, fun x ↦ ?_⟩
    · have hz := zinbiel_mul_assoc_law P₂.zinbiel a b c
      rwa [← P₂.mul_def, hΔ] at hz
    · apply eq_of_forall_evalTensor3_eq; intro a b c
      have hx := DFunLike.congr_fun (P₂.comm_zinbiel a b c) x
      rw [P₂.bracket_def, hΔ, hδ] at hx
      simp only [LinearMap.sub_apply, dualComul_apply] at hx
      simp only [heval_diff, map_sub, evalTensor3_tensorSwap12, evalTensor3_map_right]
      exact hx
    · apply eq_of_forall_evalTensor3_eq; intro a b c
      have hx := DFunLike.congr_fun (P₂.total_preLie a b c) x
      rw [P₂.star_apply, hΔ, hδ] at hx
      simp only [LinearMap.add_apply, dualComul_apply] at hx
      simp only [heval_sum, map_add, evalTensor3_tensorSwap12, evalTensor3_map_right]
      exact hx

/-- Definition 4.10 (`zls.tex`, lines 1519–1549, Eqs. `\label{ppba eq1.4}`, `\label{ppba eq1.1}`,
`\label{ppba eq1.3}`, `\label{ppba eq1.2}`, with the repaired sign on `\label{ppba eq1.4}`):
`(P, Δ, δ)` is a pre-Poisson bialgebra. -/
def IsPrePoissonBialgebra (P : PrePoissonAlgebra k A) (Δ δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  IsPrePoissonCoalgebra Δ δ ∧
  IsZinbielBialgebra P.zinbiel Δ ∧
  IsPreLieBialgebra P.preLie δ ∧
  (∀ x y : A,
    δ (P.star x y) =
      TensorProduct.map LinearMap.id (leftMulLin P.star x) (δ y) +
        TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) -
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        TensorProduct.map (leftMulLin P.preLie y) LinearMap.id (Δ x)) ∧
  (∀ x y : A,
    Δ (P.bracket x y) =
      TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) +
        TensorProduct.map (leftMulLin P.mul y) LinearMap.id (δ x) +
        TensorProduct.map LinearMap.id (leftMulLin P.bracket x) (Δ y)) ∧
  (∀ x y : A,
    δ (P.mul x y) - tensorSwap k A (δ (P.mul x y)) =
      TensorProduct.map LinearMap.id (leftMulLin P.mul x) (δ y) -
        tensorSwap k A (TensorProduct.map (leftMulLin P.mul x) LinearMap.id (δ y)) -
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) +
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) +
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.preLie y) (Δ x))) ∧
  (∀ x y : A,
    Δ (P.preLie x y) + tensorSwap k A (Δ (P.preLie x y)) =
      TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) +
        tensorSwap k A (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y)) +
        TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y) +
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) -
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) -
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x)))

/-! ### 3. Matched Pairs of Poisson Algebras (Proposition `\label{pro:411}` & Lemma 4.12) -/

/-- Definition in Proposition `\label{pro:411}` (`zls.tex`, lines 1563–1593, Eqs.
`\label{P1}`–`\label{P4}`): `(P₁, P₂, μ₁, ρ₁, μ₂, ρ₂)` is a matched pair of Poisson algebras. -/
def IsPoissonMatchedPair {B : Type*} [AddCommGroup B] [Module k B]
    (star₁ br₁ : A →ₗ[k] A →ₗ[k] A) (star₂ br₂ : B →ₗ[k] B →ₗ[k] B)
    (μ₁ ρ₁ : A →ₗ[k] Module.End k B) (μ₂ ρ₂ : B →ₗ[k] Module.End k A) : Prop :=
  IsCommAssocMatchedPair star₁ star₂ μ₁ μ₂ ∧
  IsLieMatchedPair br₁ br₂ ρ₁ ρ₂ ∧
  IsPoissonRep star₁ br₁ μ₁ ρ₁ ∧
  IsPoissonRep star₂ br₂ μ₂ ρ₂ ∧
  (∀ (x y : A) (a : B),
    ρ₂ a (star₁ x y) =
      star₁ (ρ₂ a x) y + star₁ x (ρ₂ a y) - μ₂ (ρ₁ x a) y - μ₂ (ρ₁ y a) x) ∧
  (∀ (x y : A) (a : B),
    br₁ x (μ₂ a y) - ρ₂ (μ₁ y a) x =
      μ₂ (ρ₁ x a) y - star₁ (ρ₂ a x) y + μ₂ a (br₁ x y)) ∧
  (∀ (x : A) (a b : B),
    ρ₁ x (star₂ a b) =
      star₂ (ρ₁ x a) b + star₂ a (ρ₁ x b) - μ₁ (ρ₂ a x) b - μ₁ (ρ₂ b x) a) ∧
  (∀ (x : A) (a b : B),
    br₂ a (μ₁ x b) - ρ₁ (μ₂ b x) a =
      μ₁ (ρ₂ a x) b - star₂ (ρ₁ x a) b + μ₁ x (br₂ a b))

/-- Proposition `\label{pro:411}` (`zls.tex`, lines 1551–1593): For Poisson algebras
`(P₁, ★₁, [·,·]₁)` and `(P₂, ★₂, [·,·]₂)`, the double operations `commAssocDoubleMul`
(`\label{eq:141}`) and `lieDoubleBracket` (`\label{eq:140}`) form a Poisson algebra on `P₁ × P₂` if
and only if `(P₁, P₂, μ₁, ρ₁, μ₂, ρ₂)` is a matched pair of Poisson algebras. -/
theorem isPoissonMatchedPair_iff_poissonDouble {B : Type*} [AddCommGroup B] [Module k B]
    {star₁ br₁ : A →ₗ[k] A →ₗ[k] A} (hP₁ : IsPoissonAlgOps star₁ br₁)
    {star₂ br₂ : B →ₗ[k] B →ₗ[k] B} (hP₂ : IsPoissonAlgOps star₂ br₂)
    (μ₁ ρ₁ : A →ₗ[k] Module.End k B) (μ₂ ρ₂ : B →ₗ[k] Module.End k A) :
    IsPoissonMatchedPair star₁ br₁ star₂ br₂ μ₁ ρ₁ μ₂ ρ₂ ↔
      IsPoissonAlgOps (commAssocDoubleMul star₁ star₂ μ₁ μ₂)
        (lieDoubleBracket br₁ br₂ ρ₁ ρ₂) := by
  let S := commAssocDoubleMul star₁ star₂ μ₁ μ₂
  let L := lieDoubleBracket br₁ br₂ ρ₁ ρ₂
  have hS_comm : ∀ u v : A × B, S u v = S v u := fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
    apply Prod.ext <;> simp [S, hP₁.2.1 x y, hP₂.2.1 a b] <;> abel
  have hL_self : ∀ u : A × B, L u u = 0 := fun ⟨x, a⟩ ↦ by
    apply Prod.ext <;> simp [L, hP₁.2.2.1 x, hP₂.2.2.1 a]
  let D : A × B → A × B → A × B → A × B := fun u v w ↦ L w (S u v) - (S (L w u) v + S u (L w v))
  have hD_swap : ∀ u v w, D v u w = D u v w := fun u v w ↦ by
    simp only [D, hS_comm v u, hS_comm (L w v) u, hS_comm v (L w u)]; abel
  have hD_add₁ : ∀ u₁ u₂ v w, D (u₁ + u₂) v w = D u₁ v w + D u₂ v w := fun _ _ _ _ ↦ by
    simp only [D, map_add, LinearMap.add_apply]; abel
  have hD_add₂ : ∀ u v₁ v₂ w, D u (v₁ + v₂) w = D u v₁ w + D u v₂ w := fun _ _ _ _ ↦ by
    simp only [D, map_add]; abel
  have hD_add₃ : ∀ u v w₁ w₂, D u v (w₁ + w₂) = D u v w₁ + D u v w₂ := fun _ _ _ _ ↦ by
    simp only [D, map_add, LinearMap.add_apply]; abel
  constructor
  · rintro ⟨hca, hlie, hrep₁, hrep₂, hp₁, hp₂, hp₃, hp₄⟩
    refine ⟨(isCommAssocMatchedPair_iff_assoc hP₁.2.1 hP₁.1 hP₂.2.1 hP₂.1 μ₁ μ₂).mp hca,
      hS_comm, hL_self,
      (isLieMatchedPair_iff_jacobi hP₁.2.2.1 hP₁.2.2.2.1 hP₂.2.2.1 hP₂.2.2.2.1 ρ₁ ρ₂).mp hlie,
      fun u v w ↦ ?_⟩
    apply sub_eq_zero.mp; change D u v w = 0
    have hu : u = (u.1, 0) + (0, u.2) := by apply Prod.ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by apply Prod.ext <;> simp
    have hw : w = (w.1, 0) + (0, w.2) := by apply Prod.ext <;> simp
    have d_xxx : ∀ x y z : A, D (x, 0) (y, 0) (z, 0) = 0 := fun x y z ↦ by
      apply Prod.ext
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, Prod.fst_sub,
          Prod.fst_add, Prod.fst_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
        exact sub_eq_zero.mpr (hP₁.2.2.2.2 x y z)
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, Prod.snd_sub,
          Prod.snd_add, Prod.snd_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
    have d_aaa : ∀ a b c : B, D (0, a) (0, b) (0, c) = 0 := fun a b c ↦ by
      apply Prod.ext
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, Prod.fst_sub,
          Prod.fst_add, Prod.fst_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, Prod.snd_sub,
          Prod.snd_add, Prod.snd_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero]
        exact sub_eq_zero.mpr (hP₂.2.2.2.2 a b c)
    have d_xxa : ∀ (x y : A) (c : B), D (x, 0) (y, 0) (0, c) = 0 := fun x y c ↦ by
      apply Prod.ext
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
          LinearMap.neg_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_zero, hp₁ x y c]
        abel
      · have hr := DFunLike.congr_fun (hrep₁.2.2.1 x y) c
        simp only [LinearMap.add_apply, mul_apply_eq_comp] at hr
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.snd_sub,
          Prod.snd_add, Prod.snd_zero, hr]
        abel
    have d_aax : ∀ (z : A) (a b : B), D (0, a) (0, b) (z, 0) = 0 := fun z a b ↦ by
      apply Prod.ext
      · have hr := DFunLike.congr_fun (hrep₂.2.2.1 a b) z
        simp only [LinearMap.add_apply, mul_apply_eq_comp] at hr
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
          Prod.fst_add, Prod.fst_zero, hr]
        abel
      · simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
          LinearMap.neg_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_zero, hp₃ z a b]
        abel
    have d_xax : ∀ (x y : A) (a : B), D (y, 0) (0, a) (x, 0) = 0 := fun x y a ↦ by
      apply Prod.ext
      · have hp := hp₂ x y a
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
          Prod.fst_add, Prod.fst_zero]
        rw [hP₁.2.1 y (ρ₂ a x), hp]
        abel
      · have hr := DFunLike.congr_fun (hrep₁.2.2.2 x y) a
        simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hr
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.snd_sub,
          Prod.snd_add, Prod.snd_zero, hr]
        abel
    have d_xaa : ∀ (x : A) (a b : B), D (x, 0) (0, b) (0, a) = 0 := fun x a b ↦ by
      apply Prod.ext
      · have hr := DFunLike.congr_fun (hrep₂.2.2.2 a b) x
        simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hr
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
          Prod.fst_add, Prod.fst_zero, hr]
        abel
      · have hp := hp₄ x a b
        simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
          LinearMap.neg_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_zero]
        rw [hp]
        abel
    rw [hu, hv, hw]
    simp only [hD_add₁, hD_add₂, hD_add₃]
    have d_axx : ∀ (x z : A) (a : B), D (0, a) (x, 0) (z, 0) = 0 := fun x z a ↦ by
      rw [hD_swap (x, 0) (0, a) (z, 0), d_xax]
    have d_axa : ∀ (x : A) (a c : B), D (0, a) (x, 0) (0, c) = 0 := fun x a c ↦ by
      rw [hD_swap (x, 0) (0, a) (0, c), d_xaa]
    simp only [d_xxx, d_xxa, d_xax, d_xaa, d_axx, d_axa, d_aax, d_aaa, add_zero]
  · rintro ⟨hassoc, _, _, hjac, hleib⟩
    have hca := (isCommAssocMatchedPair_iff_assoc hP₁.2.1 hP₁.1 hP₂.2.1 hP₂.1 μ₁ μ₂).mpr hassoc
    have hlie := (isLieMatchedPair_iff_jacobi hP₁.2.2.1 hP₁.2.2.2.1 hP₂.2.2.1 hP₂.2.2.2.1
      ρ₁ ρ₂).mpr hjac
    have hD0 : ∀ u v w, D u v w = 0 := fun u v w ↦ sub_eq_zero.mpr (hleib u v w)
    refine ⟨hca, hlie,
      ⟨hca.1, hlie.1, fun x y ↦ ?_, fun x y ↦ ?_⟩,
      ⟨hca.2.1, hlie.2.1, fun a b ↦ ?_, fun a b ↦ ?_⟩,
      fun x y a ↦ ?_, fun x y a ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_⟩
    · ext c
      have e := congrArg Prod.snd (hD0 (x, 0) (y, 0) (0, c))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.snd_sub,
        Prod.snd_add, Prod.snd_zero, LinearMap.add_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · ext c
      have e := congrArg Prod.snd (hD0 (y, 0) (0, c) (x, 0))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.snd_sub,
        Prod.snd_add, Prod.snd_zero, LinearMap.sub_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · ext z
      have e := congrArg Prod.fst (hD0 (0, a) (0, b) (z, 0))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
        Prod.fst_add, Prod.fst_zero, LinearMap.add_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · ext z
      have e := congrArg Prod.fst (hD0 (z, 0) (0, b) (0, a))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
        Prod.fst_add, Prod.fst_zero, LinearMap.sub_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · have e := congrArg Prod.fst (hD0 (x, 0) (y, 0) (0, a))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
        LinearMap.neg_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at e
      exact eq_of_expr_zero_pos e (by abel)
    · have e := congrArg Prod.fst (hD0 (y, 0) (0, a) (x, 0))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, Prod.fst_sub,
        Prod.fst_add, Prod.fst_zero] at e
      rw [hP₁.2.1 y (ρ₂ a x)] at e
      exact eq_of_expr_zero_pos e (by abel)
    · have e := congrArg Prod.snd (hD0 (0, a) (0, b) (x, 0))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
        LinearMap.neg_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at e
      exact eq_of_expr_zero_pos e (by abel)
    · have e := congrArg Prod.snd (hD0 (x, 0) (0, b) (0, a))
      simp only [D, S, L, commAssocDoubleMul_apply, lieDoubleBracket_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg,
        LinearMap.neg_apply, Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at e
      exact eq_of_expr_zero_pos e (by abel)

/-- Lemma `\label{lem:pre to poisson}` (`zls.tex`, lines 1595–1615): Every matched pair of
pre-Poisson algebras `(P₁, P₂, l₁, r₁, ρ₁, μ₁, l₂, r₂, ρ₂, μ₂)` induces a matched pair of their
sub-adjacent Poisson algebras `(P₁, P₂, l₁ + r₁, ρ₁ - μ₁, l₂ + r₂, ρ₂ - μ₂)`. -/
theorem IsPrePoissonMatchedPair.toPoissonMatchedPair {V : Type*} [AddCommGroup V] [Module k V]
    {P₁ : PrePoissonAlgebra k A} {P₂ : PrePoissonAlgebra k V}
    {l₁ r₁ ρ₁ μ₁ : A →ₗ[k] Module.End k V} {l₂ r₂ ρ₂ μ₂ : V →ₗ[k] Module.End k A}
    (h : IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂) :
    IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket
      (l₁ + r₁) (ρ₁ - μ₁) (l₂ + r₂) (ρ₂ - μ₂) := by
  let Ω : PrePoissonExtendingDatum k A V :=
    { l₁ := l₁, r₁ := r₁, ρ₁ := ρ₁, μ₁ := μ₁,
      l₂ := l₂, r₂ := r₂, ρ₂ := ρ₂, μ₂ := μ₂,
      f := 0, g := 0, mul₂ := P₂.mul, preLie₂ := P₂.preLie }
  have hExt : IsPrePoissonExtendingStruct P₁ Ω :=
    (isPrePoissonMatchedPair_iff_extendingStruct P₁ P₂ l₁ r₁ ρ₁ μ₁ l₂ r₂ ρ₂ μ₂).mp h
  let P_D := hExt.prePoissonAlgebra
  have hS : P_D.star = commAssocDoubleMul P₁.star P₂.star (l₁ + r₁) (l₂ + r₂) := by
    apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
    rw [P_D.star_apply]
    have hm : P_D.mul = zinbielUnifiedMul P₁.zinbiel Ω.toZinbiel := hExt.1.zinbielMul_zinbielAlgebra
    rw [hm]
    apply Prod.ext <;> simp [Ω] <;> abel
  have hL : P_D.bracket = lieDoubleBracket P₁.bracket P₂.bracket (ρ₁ - μ₁) (ρ₂ - μ₂) := by
    apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
    rw [P_D.bracket_apply]
    apply Prod.ext <;> simp [P_D, Ω] <;> abel
  rw [isPoissonMatchedPair_iff_poissonDouble P₁.subAdjacentPoisson P₂.subAdjacentPoisson,
    ← hS, ← hL]
  exact P_D.subAdjacentPoisson

/-! ### 4. Manin-Triple Equivalence for Pre-Poisson Bialgebras (Theorem 4.13) -/

private theorem poissonMatchedPair_iff_prePoissonBialgebra [FiniteDimensional k A]
    (P₁ : PrePoissonAlgebra k A) (Δ δ : A →ₗ[k] A ⊗[k] A)
    (P₂ : PrePoissonAlgebra k (Module.Dual k A))
    (hΔ : P₂.mul = dualComul Δ) (hδ : P₂.preLie = dualComul δ) :
    IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket
      (-dualEnd (leftMulLin P₁.mul)) (dualEnd (leftMulLin P₁.preLie))
      (-coadjDualEnd (leftMulLin P₂.mul)) (coadjDualEnd (leftMulLin P₂.preLie)) ↔
      IsPrePoissonBialgebra P₁ Δ δ := by
  let μ₁ := -dualEnd (leftMulLin P₁.mul)
  let ρ₁ := dualEnd (leftMulLin P₁.preLie)
  let μ₂ := -coadjDualEnd (leftMulLin P₂.mul)
  let ρ₂ := coadjDualEnd (leftMulLin P₂.preLie)
  have hZ_thm := zinbielBialgebra_equiv_quadratic_matched P₁.zinbiel Δ P₂.zinbiel hΔ
  have hL_thm := preLieBialgebra_equiv_quadratic_matched P₁.preLie_leftSymm δ P₂.preLie_leftSymm hδ
  have hcoal : IsPrePoissonCoalgebra Δ δ :=
    (isPrePoissonCoalgebra_iff_dual Δ δ).mpr ⟨P₂, hΔ, hδ⟩
  have hrep₁ : IsPoissonRep P₁.star P₁.bracket μ₁ ρ₁ :=
    (prePoissonDualRegularAndPoissonReps P₁).2.2
  have hrep₂ : IsPoissonRep P₂.star P₂.bracket μ₂ ρ₂ := by
    have hd := (prePoissonDualRegularAndPoissonReps P₂).2.2
    let e := Module.evalEquiv k A
    have hev : ∀ (f : Module.Dual k A →ₗ[k] Module.End k (Module.Dual k A)) b y,
        Module.Dual.eval k A (coadjDualEnd f b y) =
          dualEnd f b (Module.Dual.eval k A y) :=
      fun f b y ↦ by simpa using evalEquiv_coadjDualEnd f b y
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · apply LinearMap.ext; intro x; apply e.injective
      have h := DFunLike.congr_fun (hd.1 a b) (e x)
      simpa [e, μ₂, mul_apply_eq_comp, hev] using h
    · apply LinearMap.ext; intro x; apply e.injective
      have h := DFunLike.congr_fun (hd.2.1 a b) (e x)
      simpa [e, ρ₂, mul_apply_eq_comp, hev] using h
    · apply LinearMap.ext; intro x; apply e.injective
      have h := DFunLike.congr_fun (hd.2.2.1 a b) (e x)
      simpa [e, μ₂, ρ₂, mul_apply_eq_comp, hev] using h
    · apply LinearMap.ext; intro x; apply e.injective
      have h := DFunLike.congr_fun (hd.2.2.2 a b) (e x)
      simpa [e, μ₂, ρ₂, mul_apply_eq_comp, hev] using h
  have hp1_iff : (∀ (x y : A) (a : Module.Dual k A),
        ρ₂ a (P₁.star x y) =
          P₁.star (ρ₂ a x) y + P₁.star x (ρ₂ a y) - μ₂ (ρ₁ x a) y - μ₂ (ρ₁ y a) x) ↔
      (∀ x y : A,
        δ (P₁.star x y) =
          TensorProduct.map LinearMap.id (leftMulLin P₁.star x) (δ y) +
            TensorProduct.map LinearMap.id (leftMulLin P₁.star y) (δ x) -
            TensorProduct.map (leftMulLin P₁.preLie x) LinearMap.id (Δ y) -
            TensorProduct.map (leftMulLin P₁.preLie y) LinearMap.id (Δ x)) := by
    constructor
    · intro hp1 x y
      apply eq_of_forall_evalTensor2_eq; intro a b
      have e := congrArg b (hp1 x y a)
      simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id, LinearMap.id_apply]
      have hc : P₁.star (ρ₂ a x) y = P₁.star y (ρ₂ a x) := P₁.zinbiel.totalMul_comm _ _
      rw [hc] at e
      simp only [ρ₁, μ₂, ρ₂, map_add, map_sub, LinearMap.neg_apply, map_neg,
        apply_coadjDualEnd, leftMulLin_apply, neg_neg, hΔ, hδ, dualComul_apply] at e
      have hd1 : b (P₁.star y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
          -evalTensor2 a ((leftMulLin P₁.star y).dualMap b) (δ x) := by
        change ((leftMulLin P₁.star y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hd2 : b (P₁.star x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) =
          -evalTensor2 a ((leftMulLin P₁.star x).dualMap b) (δ y) := by
        change ((leftMulLin P₁.star x).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a y) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) y a) b (Δ x) =
          -evalTensor2 ((leftMulLin P₁.preLie y).dualMap a) b (Δ x) := by
        have hm : dualEnd (leftMulLin P₁.preLie) y a = -(leftMulLin P₁.preLie y).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e - hd1 - hd2 + hl1 + hl2
    · intro heq x y a
      apply eq_of_forall_dual_apply_eq k; intro b
      have e := congrArg (evalTensor2 a b) (heq x y)
      simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id,
        LinearMap.id_apply] at e
      have hc : P₁.star (ρ₂ a x) y = P₁.star y (ρ₂ a x) := P₁.zinbiel.totalMul_comm _ _
      rw [hc]
      simp only [ρ₁, μ₂, ρ₂, map_add, map_sub, LinearMap.neg_apply, map_neg,
        apply_coadjDualEnd, leftMulLin_apply, neg_neg, hΔ, hδ, dualComul_apply]
      have hd1 : b (P₁.star y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
          -evalTensor2 a ((leftMulLin P₁.star y).dualMap b) (δ x) := by
        change ((leftMulLin P₁.star y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hd2 : b (P₁.star x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) =
          -evalTensor2 a ((leftMulLin P₁.star x).dualMap b) (δ y) := by
        change ((leftMulLin P₁.star x).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a y) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) y a) b (Δ x) =
          -evalTensor2 ((leftMulLin P₁.preLie y).dualMap a) b (Δ x) := by
        have hm : dualEnd (leftMulLin P₁.preLie) y a = -(leftMulLin P₁.preLie y).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e - hd1 - hd2 + hl1 + hl2
  have hp2_iff : (∀ (x y : A) (a : Module.Dual k A),
        P₁.bracket x (μ₂ a y) - ρ₂ (μ₁ y a) x =
          μ₂ (ρ₁ x a) y - P₁.star (ρ₂ a x) y + μ₂ a (P₁.bracket x y)) ↔
      (∀ x y : A,
        Δ (P₁.bracket x y) =
          TensorProduct.map (leftMulLin P₁.preLie x) LinearMap.id (Δ y) -
            TensorProduct.map LinearMap.id (leftMulLin P₁.star y) (δ x) +
            TensorProduct.map (leftMulLin P₁.mul y) LinearMap.id (δ x) +
            TensorProduct.map LinearMap.id (leftMulLin P₁.bracket x) (Δ y)) := by
    constructor
    · intro hp2 x y
      apply eq_of_forall_evalTensor2_eq; intro a b
      have e := congrArg b (hp2 x y a)
      have hc : P₁.star (ρ₂ a x) y = P₁.star y (ρ₂ a x) := P₁.zinbiel.totalMul_comm _ _
      rw [hc] at e
      simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id, LinearMap.id_apply]
      simp only [μ₁, ρ₁, μ₂, ρ₂, map_add, map_sub, LinearMap.neg_apply, map_neg,
        apply_coadjDualEnd, leftMulLin_apply, neg_neg, hΔ, hδ, dualComul_apply] at e
      have hd1 : -b (P₁.bracket x (coadjDualEnd (leftMulLin (dualComul Δ)) a y)) =
          evalTensor2 a ((leftMulLin P₁.bracket x).dualMap b) (Δ y) := by
        change -(((leftMulLin P₁.bracket x).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul Δ)) a y)) = _; simp
      have hd2 : b (P₁.star y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
          -evalTensor2 a ((leftMulLin P₁.star y).dualMap b) (δ x) := by
        change ((leftMulLin P₁.star y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.mul) y a) b (δ x) =
          -evalTensor2 ((leftMulLin P₁.mul y).dualMap a) b (δ x) := by
        have hm : dualEnd (leftMulLin P₁.mul) y a = -(leftMulLin P₁.mul y).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e + hd1 - hl1 - hl2 + hd2
    · intro heq x y a
      apply eq_of_forall_dual_apply_eq k; intro b
      have e := congrArg (evalTensor2 a b) (heq x y)
      simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id,
        LinearMap.id_apply] at e
      have hc : P₁.star (ρ₂ a x) y = P₁.star y (ρ₂ a x) := P₁.zinbiel.totalMul_comm _ _
      rw [hc]
      simp only [μ₁, ρ₁, μ₂, ρ₂, map_add, map_sub, LinearMap.neg_apply, map_neg,
        apply_coadjDualEnd, leftMulLin_apply, neg_neg, hΔ, hδ, dualComul_apply]
      have hd1 : -b (P₁.bracket x (coadjDualEnd (leftMulLin (dualComul Δ)) a y)) =
          evalTensor2 a ((leftMulLin P₁.bracket x).dualMap b) (Δ y) := by
        change -(((leftMulLin P₁.bracket x).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul Δ)) a y)) = _; simp
      have hd2 : b (P₁.star y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
          -evalTensor2 a ((leftMulLin P₁.star y).dualMap b) (δ x) := by
        change ((leftMulLin P₁.star y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.mul) y a) b (δ x) =
          -evalTensor2 ((leftMulLin P₁.mul y).dualMap a) b (δ x) := by
        have hm : dualEnd (leftMulLin P₁.mul) y a = -(leftMulLin P₁.mul y).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e + hd1 - hl1 - hl2 + hd2
  have hp3_iff : (∀ (x : A) (a b : Module.Dual k A),
        ρ₁ x (P₂.star a b) =
          P₂.star (ρ₁ x a) b + P₂.star a (ρ₁ x b) - μ₁ (ρ₂ a x) b - μ₁ (ρ₂ b x) a) ↔
      (∀ x y : A,
        Δ (P₁.preLie x y) + tensorSwap k A (Δ (P₁.preLie x y)) =
          TensorProduct.map (leftMulLin P₁.preLie x) LinearMap.id (Δ y) +
            tensorSwap k A (TensorProduct.map (leftMulLin P₁.preLie x) LinearMap.id (Δ y)) +
            TensorProduct.map LinearMap.id (leftMulLin P₁.preLie x) (Δ y) +
            tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P₁.preLie x) (Δ y)) -
            TensorProduct.map LinearMap.id (rightMulLin P₁.mul y) (δ x) -
            tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P₁.mul y) (δ x))) := by
    constructor
    · intro hp3 x y
      apply eq_of_forall_evalTensor2_eq; intro a b
      have e := DFunLike.congr_fun (hp3 x a b) y
      simp only [map_add, map_sub, evalTensor2_tensorSwap, evalTensor2_map,
        LinearMap.dualMap_id, LinearMap.id_apply]
      simp only [μ₁, ρ₁, ρ₂, P₂.star_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg,
        hΔ, hδ, dualComul_apply] at e
      have hr1 : b (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
          -evalTensor2 a ((rightMulLin P₁.mul y).dualMap b) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hr2 : a (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) b x) y) =
          -evalTensor2 b ((rightMulLin P₁.mul y).dualMap a) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap a)
          (coadjDualEnd (leftMulLin (dualComul δ)) b x) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 b (dualEnd (leftMulLin P₁.preLie) x a) (Δ y) =
          -evalTensor2 b ((leftMulLin P₁.preLie x).dualMap a) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl3 : evalTensor2 a (dualEnd (leftMulLin P₁.preLie) x b) (Δ y) =
          -evalTensor2 a ((leftMulLin P₁.preLie x).dualMap b) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x b = -(leftMulLin P₁.preLie x).dualMap b := rfl
        rw [hm]; simp
      have hl4 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x b) a (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap b) a (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x b = -(leftMulLin P₁.preLie x).dualMap b := rfl
        rw [hm]; simp
      linear_combination -e - hl1 - hl2 - hl3 - hl4 + hr1 + hr2
    · intro heq x a b
      ext y
      have e := congrArg (evalTensor2 a b) (heq x y)
      simp only [map_add, map_sub, evalTensor2_tensorSwap, evalTensor2_map,
        LinearMap.dualMap_id, LinearMap.id_apply] at e
      simp only [μ₁, ρ₁, ρ₂, P₂.star_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg,
        hΔ, hδ, dualComul_apply]
      have hr1 : b (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
          -evalTensor2 a ((rightMulLin P₁.mul y).dualMap b) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hr2 : a (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) b x) y) =
          -evalTensor2 b ((rightMulLin P₁.mul y).dualMap a) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap a)
          (coadjDualEnd (leftMulLin (dualComul δ)) b x) = _; simp
      have hl1 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl2 : evalTensor2 b (dualEnd (leftMulLin P₁.preLie) x a) (Δ y) =
          -evalTensor2 b ((leftMulLin P₁.preLie x).dualMap a) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl3 : evalTensor2 a (dualEnd (leftMulLin P₁.preLie) x b) (Δ y) =
          -evalTensor2 a ((leftMulLin P₁.preLie x).dualMap b) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x b = -(leftMulLin P₁.preLie x).dualMap b := rfl
        rw [hm]; simp
      have hl4 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x b) a (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap b) a (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x b = -(leftMulLin P₁.preLie x).dualMap b := rfl
        rw [hm]; simp
      linear_combination -e - hl1 - hl2 - hl3 - hl4 + hr1 + hr2
  have hp4_iff : (∀ (x : A) (a b : Module.Dual k A),
        P₂.bracket a (μ₁ x b) - ρ₁ (μ₂ b x) a =
          μ₁ (ρ₂ a x) b - P₂.star (ρ₁ x a) b + μ₁ x (P₂.bracket a b)) ↔
      (∀ x y : A,
        δ (P₁.mul x y) - tensorSwap k A (δ (P₁.mul x y)) =
          TensorProduct.map LinearMap.id (leftMulLin P₁.mul x) (δ y) -
            tensorSwap k A (TensorProduct.map (leftMulLin P₁.mul x) LinearMap.id (δ y)) -
            TensorProduct.map (leftMulLin P₁.preLie x) LinearMap.id (Δ y) -
            tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P₁.preLie x) (Δ y)) +
            TensorProduct.map LinearMap.id (rightMulLin P₁.mul y) (δ x) +
            tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P₁.preLie y) (Δ x))) := by
    constructor
    · intro hp4 x y
      apply eq_of_forall_evalTensor2_eq; intro a b
      have e := DFunLike.congr_fun (hp4 x a b) y
      simp only [map_add, map_sub, evalTensor2_tensorSwap, evalTensor2_map,
        LinearMap.dualMap_id, LinearMap.id_apply]
      simp only [μ₁, ρ₁, μ₂, ρ₂, P₂.bracket_apply, P₂.star_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg,
        hΔ, hδ, dualComul_apply] at e
      have hd1 : a (P₁.preLie (-coadjDualEnd (leftMulLin (dualComul Δ)) b x) y) =
          evalTensor2 b ((rightMulLin P₁.preLie y).dualMap a) (Δ x) := by
        rw [map_neg, LinearMap.neg_apply, map_neg]
        change -(((rightMulLin P₁.preLie y).dualMap a)
          (coadjDualEnd (leftMulLin (dualComul Δ)) b x)) = _; simp
      have hd2 : b (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
          -evalTensor2 a ((rightMulLin P₁.mul y).dualMap b) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hl1 : evalTensor2 a (-dualEnd (leftMulLin P₁.mul) x b) (δ y) =
          evalTensor2 a ((leftMulLin P₁.mul x).dualMap b) (δ y) := by
        congr 1; ext w; simp
      have hl2 : evalTensor2 (-dualEnd (leftMulLin P₁.mul) x b) a (δ y) =
          evalTensor2 ((leftMulLin P₁.mul x).dualMap b) a (δ y) := by
        congr 1; ext w; simp
      have hl3 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl4 : evalTensor2 b (dualEnd (leftMulLin P₁.preLie) x a) (Δ y) =
          -evalTensor2 b ((leftMulLin P₁.preLie x).dualMap a) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e + hl1 - hl2 + hd1 - hd2 + hl3 + hl4
    · intro heq x a b
      ext y
      have e := congrArg (evalTensor2 a b) (heq x y)
      simp only [map_add, map_sub, evalTensor2_tensorSwap, evalTensor2_map,
        LinearMap.dualMap_id, LinearMap.id_apply] at e
      simp only [μ₁, ρ₁, μ₂, ρ₂, P₂.bracket_apply, P₂.star_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg,
        hΔ, hδ, dualComul_apply]
      have hd1 : a (P₁.preLie (-coadjDualEnd (leftMulLin (dualComul Δ)) b x) y) =
          evalTensor2 b ((rightMulLin P₁.preLie y).dualMap a) (Δ x) := by
        rw [map_neg, LinearMap.neg_apply, map_neg]
        change -(((rightMulLin P₁.preLie y).dualMap a)
          (coadjDualEnd (leftMulLin (dualComul Δ)) b x)) = _; simp
      have hd2 : b (P₁.mul (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
          -evalTensor2 a ((rightMulLin P₁.mul y).dualMap b) (δ x) := by
        change ((rightMulLin P₁.mul y).dualMap b)
          (coadjDualEnd (leftMulLin (dualComul δ)) a x) = _; simp
      have hl1 : evalTensor2 a (-dualEnd (leftMulLin P₁.mul) x b) (δ y) =
          evalTensor2 a ((leftMulLin P₁.mul x).dualMap b) (δ y) := by
        congr 1; ext w; simp
      have hl2 : evalTensor2 (-dualEnd (leftMulLin P₁.mul) x b) a (δ y) =
          evalTensor2 ((leftMulLin P₁.mul x).dualMap b) a (δ y) := by
        congr 1; ext w; simp
      have hl3 : evalTensor2 (dualEnd (leftMulLin P₁.preLie) x a) b (Δ y) =
          -evalTensor2 ((leftMulLin P₁.preLie x).dualMap a) b (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      have hl4 : evalTensor2 b (dualEnd (leftMulLin P₁.preLie) x a) (Δ y) =
          -evalTensor2 b ((leftMulLin P₁.preLie x).dualMap a) (Δ y) := by
        have hm : dualEnd (leftMulLin P₁.preLie) x a = -(leftMulLin P₁.preLie x).dualMap a := rfl
        rw [hm]; simp
      linear_combination -e + hl1 - hl2 + hd1 - hd2 + hl3 + hl4
  constructor
  · rintro ⟨hca, hlie, _, _, hp1, hp2, hp3, hp4⟩
    exact ⟨hcoal, hZ_thm.2.2.mp hca, hL_thm.2.2.mp hlie,
      hp1_iff.mp hp1, hp2_iff.mp hp2, hp4_iff.mp hp4, hp3_iff.mp hp3⟩
  · rintro ⟨_, hzb, hlb, hb1, hb2, hb3, hb4⟩
    exact ⟨hZ_thm.2.2.mpr hzb, hL_thm.2.2.mpr hlb, hrep₁, hrep₂,
      hp1_iff.mpr hb1, hp2_iff.mpr hb2, hp3_iff.mpr hb4, hp4_iff.mpr hb3⟩

/-- Theorem 4.13 (`zls.tex`, lines 1618–1695, items `\label{equiva1}`–`\label{equiva4}`): For a
finite-dimensional pre-Poisson algebra `P₁` on `A` and comultiplications `Δ, δ : A →ₗ[k] A ⊗[k] A`
inducing a pre-Poisson algebra `P₂` on `A*` (`P₂.mul = Δ*`, `P₂.preLie = δ*`), conditions
`\label{equiva1}` quadratic pre-Poisson double on `A × A*`, `\label{equiva2}` matched pair of
Poisson algebras `(A, A*, -L_{*₁}*, L_{∘₁}*, -L_{*₂}*, L_{∘₂}*)`, `\label{equiva3}` matched pair of
pre-Poisson algebras, and `\label{equiva4}` pre-Poisson bialgebra `(P₁, Δ, δ)` are mutually
equivalent. -/
theorem prePoissonBialgebra_equiv_quadratic_matched [FiniteDimensional k A]
    (P₁ : PrePoissonAlgebra k A) (Δ δ : A →ₗ[k] A ⊗[k] A)
    (P₂ : PrePoissonAlgebra k (Module.Dual k A))
    (hΔ : P₂.mul = dualComul Δ) (hδ : P₂.preLie = dualComul δ) :
    let μ₁ := -dualEnd (leftMulLin P₁.mul)
    let ρ₁ := dualEnd (leftMulLin P₁.preLie)
    let μ₂ := -coadjDualEnd (leftMulLin P₂.mul)
    let ρ₂ := coadjDualEnd (leftMulLin P₂.preLie)
    let l₁ := -dualEnd (leftMulLin P₁.star)
    let r₁ := dualEnd (rightMulLin P₁.mul)
    let ρ_ad₁ := dualEnd (leftMulLin P₁.bracket)
    let μ_R₁ := -dualEnd (rightMulLin P₁.preLie)
    let l₂ := -coadjDualEnd (leftMulLin P₂.star)
    let r₂ := coadjDualEnd (rightMulLin P₂.mul)
    let ρ_ad₂ := coadjDualEnd (leftMulLin P₂.bracket)
    let μ_R₂ := -coadjDualEnd (rightMulLin P₂.preLie)
    ((∃ P_D : PrePoissonAlgebra k (A × Module.Dual k A),
        IsQuadraticPrePoisson P_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, P_D.mul (x, 0) (y, 0) = (P₁.mul x y, 0)) ∧
        (∀ x y : A, P_D.preLie (x, 0) (y, 0) = (P₁.preLie x y, 0)) ∧
        (∀ a b : Module.Dual k A, P_D.mul (0, a) (0, b) = (0, P₂.mul a b)) ∧
        (∀ a b : Module.Dual k A, P_D.preLie (0, a) (0, b) = (0, P₂.preLie a b))) ↔
      IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ_ad₁ μ_R₁ l₂ r₂ ρ_ad₂ μ_R₂) ∧
    (IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ_ad₁ μ_R₁ l₂ r₂ ρ_ad₂ μ_R₂ ↔
      IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket μ₁ ρ₁ μ₂ ρ₂) ∧
    (IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket μ₁ ρ₁ μ₂ ρ₂ ↔
      IsPrePoissonBialgebra P₁ Δ δ) := by
  intro μ₁ ρ₁ μ₂ ρ₂ l₁ r₁ ρ_ad₁ μ_R₁ l₂ r₂ ρ_ad₂ μ_R₂
  have hZ_thm := zinbielBialgebra_equiv_quadratic_matched P₁.zinbiel Δ P₂.zinbiel hΔ
  have hL_thm := preLieBialgebra_equiv_quadratic_matched P₁.preLie_leftSymm δ P₂.preLie_leftSymm hδ
  have hl₁_sum : l₁ + r₁ = μ₁ := by
    ext x a y
    simp only [LinearMap.add_apply, l₁, r₁, μ₁, LinearMap.neg_apply, dualEnd_apply,
      leftMulLin_apply, rightMulLin_apply, P₁.star_apply, map_add]
    ring
  have hρ₁_diff : ρ_ad₁ - μ_R₁ = ρ₁ := by
    ext x a y
    simp only [LinearMap.sub_apply, ρ_ad₁, μ_R₁, ρ₁, LinearMap.neg_apply, dualEnd_apply,
      leftMulLin_apply, rightMulLin_apply, P₁.bracket_apply, map_sub]
    ring
  have hl₂_sum : l₂ + r₂ = μ₂ := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    apply eq_of_forall_dual_apply_eq k; intro b
    simp only [LinearMap.add_apply, map_add, l₂, r₂, μ₂, LinearMap.neg_apply, map_neg,
      apply_coadjDualEnd, leftMulLin_apply, rightMulLin_apply, neg_neg, P₂.star_apply]
    ring
  have hρ₂_diff : ρ_ad₂ - μ_R₂ = ρ₂ := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    apply eq_of_forall_dual_apply_eq k; intro b
    simp only [LinearMap.sub_apply, map_sub, ρ_ad₂, μ_R₂, ρ₂, LinearMap.neg_apply, map_neg,
      apply_coadjDualEnd, leftMulLin_apply, rightMulLin_apply, P₂.bracket_apply]
    ring
  have h12_fwd : (∃ P_D : PrePoissonAlgebra k (A × Module.Dual k A),
        IsQuadraticPrePoisson P_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, P_D.mul (x, 0) (y, 0) = (P₁.mul x y, 0)) ∧
        (∀ x y : A, P_D.preLie (x, 0) (y, 0) = (P₁.preLie x y, 0)) ∧
        (∀ a b : Module.Dual k A, P_D.mul (0, a) (0, b) = (0, P₂.mul a b)) ∧
        (∀ a b : Module.Dual k A, P_D.preLie (0, a) (0, b) = (0, P₂.preLie a b))) →
      IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket μ₁ ρ₁ μ₂ ρ₂ := by
    rintro ⟨P_D, ⟨hQZ, hQL⟩, hm₁, hp₁, hm₂, hp₂⟩
    have hst_aa : ∀ x y : A, P_D.star (x, 0) (y, 0) = (P₁.star x y, 0) :=
      fun x y ↦ by rw [P_D.star_apply, P₁.star_apply, hm₁, hm₁]; apply Prod.ext <;> simp
    have hst_bb : ∀ a b : Module.Dual k A, P_D.star (0, a) (0, b) = (0, P₂.star a b) :=
      fun a b ↦ by rw [P_D.star_apply, P₂.star_apply, hm₂, hm₂]; apply Prod.ext <;> simp
    have hst_xa : ∀ (x : A) (a : Module.Dual k A),
        P_D.star (x, 0) (0, a) = (μ₂ a x, μ₁ x a) := fun x a ↦ by
      apply Prod.ext
      · apply eq_of_forall_dual_apply_eq k; intro c
        have e := hQZ.2.2 (0, a) (0, c) (x, 0)
        rw [← P_D.mul_def, hm₂, P_D.zinbiel.totalMul_comm (0, a) (x, 0), ← P_D.star_def] at e
        simp only [stdSymplecticBilin_apply, map_zero, zero_sub, μ₂, LinearMap.neg_apply, map_neg,
          apply_coadjDualEnd, leftMulLin_apply, neg_neg, P₂.mul_apply] at e ⊢
        linear_combination e
      · ext z
        have e := hQZ.2.2 (x, 0) (z, 0) (0, a)
        rw [← P_D.mul_def, ← P_D.star_def, hm₁] at e
        simp only [stdSymplecticBilin_apply, LinearMap.zero_apply, sub_zero, μ₁,
          LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg, P₁.mul_apply] at e ⊢
        exact e.symm
    have hbr_aa : ∀ x y : A, P_D.bracket (x, 0) (y, 0) = (P₁.bracket x y, 0) :=
      fun x y ↦ by rw [P_D.bracket_apply, P₁.bracket_apply, hp₁, hp₁]; apply Prod.ext <;> simp
    have hbr_bb : ∀ a b : Module.Dual k A, P_D.bracket (0, a) (0, b) = (0, P₂.bracket a b) :=
      fun a b ↦ by rw [P_D.bracket_apply, P₂.bracket_apply, hp₂, hp₂]; apply Prod.ext <;> simp
    have hbr_xa : ∀ (x : A) (a : Module.Dual k A),
        P_D.bracket (x, 0) (0, a) = (-ρ₂ a x, ρ₁ x a) := fun x a ↦ by
      apply Prod.ext
      · apply eq_of_forall_dual_apply_eq k; intro c
        have e := hQL.2.2.2 (0, a) (0, c) (x, 0)
        have hsk : commBracket P_D.preLie (0, a) (x, 0) = -P_D.bracket (x, 0) (0, a) := by
          simp only [P_D.bracket_def, commBracket_apply]; abel
        rw [hp₂, hsk, map_neg] at e
        simp only [stdSymplecticBilin_apply, map_zero, zero_sub, neg_neg, ρ₂, map_neg,
          apply_coadjDualEnd, leftMulLin_apply] at e ⊢
        linear_combination e
      · ext z
        have e := hQL.2.2.2 (x, 0) (z, 0) (0, a)
        rw [hp₁, ← P_D.bracket_def] at e
        simp only [stdSymplecticBilin_apply, LinearMap.zero_apply, sub_zero, ρ₁, dualEnd_apply,
          leftMulLin_apply] at e ⊢
        linear_combination e
    have hS_eq : P_D.star = commAssocDoubleMul P₁.star P₂.star μ₁ μ₂ := by
      apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
      have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
        apply Prod.ext <;> simp
      have hq : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
        apply Prod.ext <;> simp
      have hst_ax : ∀ (y : A) (b : Module.Dual k A),
          P_D.star (0, b) (y, 0) = (μ₂ b y, μ₁ y b) := fun y b ↦ by
        rw [P_D.star_def, P_D.zinbiel.totalMul_comm, ← P_D.star_def, hst_xa]
      conv_lhs => rw [hp, hq]
      simp only [map_add, LinearMap.add_apply, hst_aa, hst_bb, hst_xa, hst_ax]
      apply Prod.ext <;> simp; abel
    have hL_eq : P_D.bracket = lieDoubleBracket P₁.bracket P₂.bracket ρ₁ ρ₂ := by
      apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
      have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
        apply Prod.ext <;> simp
      have hq : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
        apply Prod.ext <;> simp
      have hbr_ax : ∀ (y : A) (b : Module.Dual k A),
          P_D.bracket (0, b) (y, 0) = (ρ₂ b y, -ρ₁ y b) := fun y b ↦ by
        have hs : P_D.bracket (0, b) (y, 0) = -P_D.bracket (y, 0) (0, b) := by
          simp only [P_D.bracket_apply]; abel
        rw [hs, hbr_xa]; apply Prod.ext <;> simp
      conv_lhs => rw [hp, hq]
      simp only [map_add, LinearMap.add_apply, hbr_aa, hbr_bb, hbr_xa, hbr_ax]
      apply Prod.ext <;> simp <;> abel
    rw [isPoissonMatchedPair_iff_poissonDouble P₁.subAdjacentPoisson P₂.subAdjacentPoisson,
      ← hS_eq, ← hL_eq]
    exact P_D.subAdjacentPoisson
  have h21_fwd : IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket μ₁ ρ₁ μ₂ ρ₂ →
      ∃ P_D : PrePoissonAlgebra k (A × Module.Dual k A),
        IsQuadraticPrePoisson P_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, P_D.mul (x, 0) (y, 0) = (P₁.mul x y, 0)) ∧
        (∀ x y : A, P_D.preLie (x, 0) (y, 0) = (P₁.preLie x y, 0)) ∧
        (∀ a b : Module.Dual k A, P_D.mul (0, a) (0, b) = (0, P₂.mul a b)) ∧
        (∀ a b : Module.Dual k A, P_D.preLie (0, a) (0, b) = (0, P₂.preLie a b)) := by
    intro hpmp
    let S := commAssocDoubleMul P₁.star P₂.star μ₁ μ₂
    let L := lieDoubleBracket P₁.bracket P₂.bracket ρ₁ ρ₂
    have hPois_D : IsPoissonAlgOps S L :=
      (isPoissonMatchedPair_iff_poissonDouble P₁.subAdjacentPoisson P₂.subAdjacentPoisson
        μ₁ ρ₁ μ₂ ρ₂).mp hpmp
    have hConnes : IsConnesCocycle S (stdSymplecticBilin k A) := by
      refine ⟨stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
        fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
      simp [S, μ₁, μ₂]; ring
    have hSymp : IsSymplecticLie L (stdSymplecticBilin k A) := by
      refine ⟨hPois_D.2.2.1, hPois_D.2.2.2.1, stdSymplecticBilin_nondegenerate k A,
        stdSymplecticBilin_skew, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
      simp [L, ρ₁, ρ₂]; ring
    obtain ⟨P_D, ⟨hQ, hS_eq, hL_eq⟩, -⟩ :=
      existsUnique_quadraticPrePoissonOfPoisson hPois_D hConnes hSymp
    refine ⟨P_D, hQ, fun x y ↦ ?_, fun x y ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
      have e := hQ.1.2.2 (x, 0) (y, 0) (z, c)
      rw [← P_D.mul_def, ← P_D.star_def, hS_eq] at e
      rw [e]; simp [S, μ₁]
    · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
      have e := hQ.2.2.2.2 (x, 0) (y, 0) (z, c)
      rw [← P_D.bracket_def, hL_eq] at e
      rw [e]; simp [L, ρ₁]
    · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
      have e := hQ.1.2.2 (0, a) (0, b) (z, c)
      rw [← P_D.mul_def, ← P_D.star_def, hS_eq] at e
      rw [e]; simp [S, μ₂]
    · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
      have e := hQ.2.2.2.2 (0, a) (0, b) (z, c)
      rw [← P_D.bracket_def, hL_eq] at e
      rw [e]; simp [L, ρ₂]
  have h13 : (∃ P_D : PrePoissonAlgebra k (A × Module.Dual k A),
        IsQuadraticPrePoisson P_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, P_D.mul (x, 0) (y, 0) = (P₁.mul x y, 0)) ∧
        (∀ x y : A, P_D.preLie (x, 0) (y, 0) = (P₁.preLie x y, 0)) ∧
        (∀ a b : Module.Dual k A, P_D.mul (0, a) (0, b) = (0, P₂.mul a b)) ∧
        (∀ a b : Module.Dual k A, P_D.preLie (0, a) (0, b) = (0, P₂.preLie a b))) ↔
      IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ_ad₁ μ_R₁ l₂ r₂ ρ_ad₂ μ_R₂ := by
    constructor
    · intro h1
      rcases h1 with ⟨P_D, ⟨hQZ, hQL⟩, hm₁, hp₁, hm₂, hp₂⟩
      have hZ_mp : IsZinbielMatchedPair P₁.zinbiel P₂.zinbiel l₁ r₁ l₂ r₂ :=
        hZ_thm.1.mp ⟨P_D.zinbiel, hQZ, hm₁, hm₂⟩
      have hL_mp : IsPreLieMatchedPair P₁.preLie P₂.preLie ρ_ad₁ μ_R₁ ρ_ad₂ μ_R₂ :=
        hL_thm.1.mp ⟨P_D.preLie, hQL, hp₁, hp₂⟩
      let hZ_ext := (isZinbielMatchedPair_iff_extendingStruct P₁.zinbiel P₂.zinbiel
        l₁ r₁ l₂ r₂).mp hZ_mp
      let hL_ext := (isPreLieMatchedPair_iff_extendingStruct P₁.preLie P₁.preLie_leftSymm
        P₂.preLie ρ_ad₁ μ_R₁ ρ_ad₂ μ_R₂).mp hL_mp
      let Z_u := hZ_ext.zinbielAlgebra
      let circ_u := preLieUnifiedMul P₁.preLie
        { ρ₁ := ρ_ad₁, μ₁ := μ_R₁, ρ₂ := ρ_ad₂, μ₂ := μ_R₂, g := 0, preLie₂ := P₂.preLie }
      obtain ⟨hConnes, hSymp⟩ := (IsQuadraticPrePoisson.connes_symplectic ⟨hQZ, hQL⟩)
      have hZ_u_tot : Z_u.totalMul = P_D.star := by
        have htot_S : Z_u.totalMul = commAssocDoubleMul P₁.star P₂.star μ₁ μ₂ := by
          apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
          rw [zinbiel_totalMul_eq_add_flip, hZ_ext.zinbielMul_zinbielAlgebra,
            ← hl₁_sum, ← hl₂_sum]
          apply Prod.ext <;> simp <;> abel
        have hPD_S : P_D.star = commAssocDoubleMul P₁.star P₂.star μ₁ μ₂ := by
          apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
          have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
            apply Prod.ext <;> simp
          have hq : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
            apply Prod.ext <;> simp
          have hst_xa : ∀ (x : A) (a : Module.Dual k A),
              P_D.star (x, 0) (0, a) = (μ₂ a x, μ₁ x a) := fun x a ↦ by
            apply Prod.ext
            · apply eq_of_forall_dual_apply_eq k; intro d
              have e := hQZ.2.2 (0, a) (0, d) (x, 0)
              rw [← P_D.mul_def, hm₂,
                P_D.zinbiel.totalMul_comm (0, a) (x, 0), ← P_D.star_def] at e
              simp only [stdSymplecticBilin_apply, map_zero, zero_sub, μ₂, LinearMap.neg_apply,
                map_neg, apply_coadjDualEnd, leftMulLin_apply, neg_neg, P₂.mul_apply] at e ⊢
              linear_combination e
            · ext w
              have e := hQZ.2.2 (x, 0) (w, 0) (0, a)
              rw [← P_D.mul_def, ← P_D.star_def, hm₁] at e
              simp only [stdSymplecticBilin_apply, LinearMap.zero_apply, sub_zero, μ₁,
                LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg, P₁.mul_apply] at e ⊢
              exact e.symm
          have hst_ax : ∀ (y : A) (b : Module.Dual k A),
              P_D.star (0, b) (y, 0) = (μ₂ b y, μ₁ y b) := fun y b ↦ by
            rw [P_D.star_def, P_D.zinbiel.totalMul_comm, ← P_D.star_def, hst_xa]
          have hst_aa : ∀ x y : A, P_D.star (x, 0) (y, 0) = (P₁.star x y, 0) :=
            fun x y ↦ by rw [P_D.star_apply, P₁.star_apply, hm₁, hm₁]; apply Prod.ext <;> simp
          have hst_bb : ∀ a b : Module.Dual k A, P_D.star (0, a) (0, b) = (0, P₂.star a b) :=
            fun a b ↦ by rw [P_D.star_apply, P₂.star_apply, hm₂, hm₂]; apply Prod.ext <;> simp
          conv_lhs => rw [hp, hq]
          simp only [map_add, LinearMap.add_apply, hst_aa, hst_bb, hst_xa, hst_ax]
          apply Prod.ext <;> simp; abel
        exact htot_S.trans hPD_S.symm
      have hZ_u_eq : Z_u = P_D.zinbiel := by
        obtain ⟨_, _, huniq⟩ := existsUnique_zinbielOfConnesCocycle
          P_D.zinbiel.totalMul_comm P_D.zinbiel.totalMul_assoc hConnes
        have hZu_q : ∀ u v w,
            stdSymplecticBilin k A (zinbielMul Z_u u v) w =
              stdSymplecticBilin k A v (P_D.star u w) := by
          rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
          rw [← hZ_u_tot, zinbiel_totalMul_eq_add_flip, hZ_ext.zinbielMul_zinbielAlgebra]
          simp [l₁, r₁, l₂, r₂]; ring
        exact (huniq Z_u ⟨hZu_q, hZ_u_tot⟩).trans
          (huniq P_D.zinbiel ⟨hQZ.2.2, rfl⟩).symm
      have hcirc_u_br : commBracket circ_u = P_D.bracket := by
        have hbr_L : commBracket circ_u =
            lieDoubleBracket P₁.bracket P₂.bracket ρ₁ ρ₂ := by
          apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
          rw [← hρ₁_diff, ← hρ₂_diff]
          apply Prod.ext <;> simp [circ_u, commBracket_apply] <;> abel
        have hPD_L : P_D.bracket = lieDoubleBracket P₁.bracket P₂.bracket ρ₁ ρ₂ := by
          apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
          have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
            apply Prod.ext <;> simp
          have hq : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
            apply Prod.ext <;> simp
          have hbr_xa : ∀ (x : A) (a : Module.Dual k A),
              P_D.bracket (x, 0) (0, a) = (-ρ₂ a x, ρ₁ x a) := fun x a ↦ by
            apply Prod.ext
            · apply eq_of_forall_dual_apply_eq k; intro c
              have e := hQL.2.2.2 (0, a) (0, c) (x, 0)
              have hsk : commBracket P_D.preLie (0, a) (x, 0) = -P_D.bracket (x, 0) (0, a) := by
                simp only [P_D.bracket_def, commBracket_apply]; abel
              rw [hp₂, hsk, map_neg] at e
              simp only [stdSymplecticBilin_apply, map_zero, zero_sub, neg_neg, ρ₂, map_neg,
                apply_coadjDualEnd, leftMulLin_apply] at e ⊢
              linear_combination e
            · ext z
              have e := hQL.2.2.2 (x, 0) (z, 0) (0, a)
              rw [hp₁, ← P_D.bracket_def] at e
              simp only [stdSymplecticBilin_apply, LinearMap.zero_apply, sub_zero, ρ₁,
                dualEnd_apply, leftMulLin_apply] at e ⊢
              linear_combination e
          have hbr_ax : ∀ (y : A) (b : Module.Dual k A),
              P_D.bracket (0, b) (y, 0) = (ρ₂ b y, -ρ₁ y b) := fun y b ↦ by
            have hs : P_D.bracket (0, b) (y, 0) = -P_D.bracket (y, 0) (0, b) := by
              simp only [P_D.bracket_apply]; abel
            rw [hs, hbr_xa]; apply Prod.ext <;> simp
          have hbr_aa : ∀ x y : A, P_D.bracket (x, 0) (y, 0) = (P₁.bracket x y, 0) :=
            fun x y ↦ by rw [P_D.bracket_apply, P₁.bracket_apply, hp₁, hp₁]; apply Prod.ext <;> simp
          have hbr_bb : ∀ a b : Module.Dual k A,
              P_D.bracket (0, a) (0, b) = (0, P₂.bracket a b) :=
            fun a b ↦ by rw [P_D.bracket_apply, P₂.bracket_apply, hp₂, hp₂]; apply Prod.ext <;> simp
          conv_lhs => rw [hp, hq]
          simp only [map_add, LinearMap.add_apply, hbr_aa, hbr_bb, hbr_xa, hbr_ax]
          apply Prod.ext <;> simp <;> abel
        exact hbr_L.trans hPD_L.symm
      have hcirc_u_eq : circ_u = P_D.preLie := by
        obtain ⟨_, _, huniq⟩ := existsUnique_preLieOfSymplecticLie hSymp
        have hcu_q : ∀ u v w,
            stdSymplecticBilin k A (circ_u u v) w =
              -stdSymplecticBilin k A v (P_D.bracket u w) := by
          rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
          rw [← hcirc_u_br]
          simp [circ_u, ρ_ad₁, μ_R₁, ρ_ad₂, μ_R₂, commBracket_apply]; ring
        exact (huniq circ_u ⟨hcu_q, hL_ext, hcirc_u_br⟩).trans
          (huniq P_D.preLie ⟨hQL.2.2.2, hQL.1, rfl⟩).symm
      rw [isPrePoissonMatchedPair_iff_extendingStruct]
      refine ⟨hZ_ext, hL_ext, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
      · have hzm : zinbielUnifiedMul P₁.zinbiel
            { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul } = P_D.mul := by
          rw [P₂.mul_def, ← hZ_ext.zinbielMul_zinbielAlgebra]
          exact congrArg zinbielMul hZ_u_eq
        change (zinbielUnifiedMul P₁.zinbiel
            { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul })
            (commBracket circ_u u v) w =
          circ_u u ((zinbielUnifiedMul P₁.zinbiel
            { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) v w) -
            (zinbielUnifiedMul P₁.zinbiel
              { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) v (circ_u u w)
        rw [hzm, hcirc_u_eq]
        exact P_D.comm_zinbiel u v w
      · have hzm : zinbielUnifiedMul P₁.zinbiel
            { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul } = P_D.mul := by
          rw [P₂.mul_def, ← hZ_ext.zinbielMul_zinbielAlgebra]
          exact congrArg zinbielMul hZ_u_eq
        change circ_u ((zinbielUnifiedMul P₁.zinbiel
            { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) u v +
            (zinbielUnifiedMul P₁.zinbiel
              { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) v u) w =
          (zinbielUnifiedMul P₁.zinbiel
              { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) u
              (circ_u v w) +
            (zinbielUnifiedMul P₁.zinbiel
              { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := P₂.mul }) v (circ_u u w)
        rw [hzm, hcirc_u_eq, ← P_D.star_apply]
        exact P_D.total_preLie u v w
    · intro hmp
      have hpmp := hmp.toPoissonMatchedPair
      rw [hl₁_sum, hρ₁_diff, hl₂_sum, hρ₂_diff] at hpmp
      exact h21_fwd hpmp
  have h32 : IsPrePoissonMatchedPair P₁ P₂ l₁ r₁ ρ_ad₁ μ_R₁ l₂ r₂ ρ_ad₂ μ_R₂ ↔
      IsPoissonMatchedPair P₁.star P₁.bracket P₂.star P₂.bracket μ₁ ρ₁ μ₂ ρ₂ := by
    refine ⟨fun hmp ↦ ?_, fun hpmp ↦ h13.mp (h21_fwd hpmp)⟩
    have hp := hmp.toPoissonMatchedPair
    rwa [hl₁_sum, hρ₁_diff, hl₂_sum, hρ₂_diff] at hp
  exact ⟨h13, h32, poissonMatchedPair_iff_prePoissonBialgebra P₁ Δ δ P₂ hΔ hδ⟩

end PrePoissonBialgebras

end Papers.arxiv_2504_15092
