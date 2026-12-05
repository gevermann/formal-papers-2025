module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Fadaee, Hoger Ghahramani, Ayyoub
   Majidi, "Characterization of Lie centralizable mappings on B(X)", arXiv:2502.01213,
   https://arxiv.org/abs/2502.01213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01213.Defs
public import Papers.arxiv_2502_01213.PeirceTools

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Brešar Commuting-Map Structure on Bounded Operators and Nonzero Scalar Identity Case

This module formalizes Brešar's characterization of additive commuting maps on the bounded operator
algebra `X →L[ℂ] X` over a complex normed space `X`, derives the nonzero scalar identity case of
the characterization of Lie centralizable mappings at $\xi I$, and provides an explicit
finite-dimensional witness separating commuting maps and local Lie centralizability from global Lie
centralizers, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01213.exists_scalar_add_central_of_isCommutingFun`: every additive
  commuting map `φ` on `X →L[ℂ] X` decomposes as `φ A = c • A + μ A` for a scalar `c : ℂ` and an
  additive map `μ` valued in `Submodule.span ℂ {(1 : X →L[ℂ] X)}`.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_smul_one_iff_of_ne_zero`: characterization of
  additive maps on `X →L[ℂ] X` (`X` complete) that are Lie centralizable at `ξ • 1` for `ξ ≠ 0`.
* `Papers.arxiv_2502_01213.offDiagScalarMap`,
  `Papers.arxiv_2502_01213.offDiagScalarMap_def`,
  `Papers.arxiv_2502_01213.offDiagScalarMap_apply`: explicit scalar-valued additive operator map
  on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` extracting the `(1, 2)` matrix entry.
* `Papers.arxiv_2502_01213.isCommutingFun_offDiagScalarMap`,
  `Papers.arxiv_2502_01213.not_isLieCentralizer_offDiagScalarMap`,
  `Papers.arxiv_2502_01213.isLieCentralizableAt_one_offDiagScalarMap`: proof that
  `offDiagScalarMap` is a commuting map and Lie centralizable at `1`, yet not a Lie centralizer.

## Source correspondence

* Section 3 commuting-map remarks (`main.tex`, line 475): `offDiagScalarMap`,
  `isCommutingFun_offDiagScalarMap`, `not_isLieCentralizer_offDiagScalarMap`, and
  `isLieCentralizableAt_one_offDiagScalarMap` (illustrating that a commuting map or locally Lie
  centralizable map need not be a Lie centralizer).
* Section 3 application of Brešar's commuting-map theorem (`\cite[Theorem A]{bre1}`, used in
  `main.tex`, line 496): `exists_scalar_add_central_of_isCommutingFun` (proved self-containedly via
  the rank-one Peirce decomposition from `PeirceTools`).
* Theorem `\label{invertible}` for $\xi \neq 0$ (`main.tex`, lines 495–505):
  `isLieCentralizableAt_smul_one_iff_of_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01213

/-! ### Private Peirce commutator helpers -/

private lemma u22_mul_lie_mul_u22 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) {A₂₂ : U}
    (hA₂₂ : A₂₂ ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) (1 - P₁)) (x : U) :
    (1 - P₁) * ⁅x, A₂₂⁆ * (1 - P₁) =
      ((1 - P₁) * x * (1 - P₁)) * A₂₂ - A₂₂ * ((1 - P₁) * x * (1 - P₁)) := by
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hPA : P₂ * A₂₂ = A₂₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂ hA₂₂
  have hAP : A₂₂ * P₂ = A₂₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₂₂
  change P₂ * ⁅x, A₂₂⁆ * P₂ = (P₂ * x * P₂) * A₂₂ - A₂₂ * (P₂ * x * P₂)
  rw [Ring.lie_def, mul_sub P₂ (x * A₂₂) (A₂₂ * x),
    sub_mul (P₂ * (x * A₂₂)) (P₂ * (A₂₂ * x)) P₂]
  congr 1
  · calc
      P₂ * (x * A₂₂) * P₂ = P₂ * x * (A₂₂ * P₂) := by simp only [mul_assoc]
      _ = P₂ * x * A₂₂ := by rw [hAP]
      _ = P₂ * x * (P₂ * A₂₂) := by rw [hPA]
      _ = (P₂ * x * P₂) * (A₂₂ * P₂) := by
          rw [hAP]
          simp only [mul_assoc]
      _ = (P₂ * x * P₂) * A₂₂ := by rw [hAP]
  · calc
      P₂ * (A₂₂ * x) * P₂ = (P₂ * A₂₂) * x * P₂ := by simp only [mul_assoc]
      _ = A₂₂ * x * P₂ := by rw [hPA]
      _ = (A₂₂ * P₂) * x * P₂ := by rw [hAP]
      _ = A₂₂ * (P₂ * x * P₂) := by simp only [mul_assoc]

private lemma u22_mul_lie_idem_mul_u22 {U : Type*} [Ring U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) (y : U) :
    (1 - P₁) * ⁅P₁, y⁆ * (1 - P₁) = 0 := by
  let P₂ : U := 1 - P₁
  change P₂ * ⁅P₁, y⁆ * P₂ = 0
  rw [Ring.lie_def, mul_sub P₂ (P₁ * y) (y * P₁),
    sub_mul (P₂ * (P₁ * y)) (P₂ * (y * P₁)) P₂]
  have h1 : P₂ * (P₁ * y) * P₂ = 0 := by
    rw [← mul_assoc P₂ P₁ y, hP₁.one_sub_mul_self, zero_mul, zero_mul]
  have h2 : P₂ * (y * P₁) * P₂ = 0 := by
    rw [mul_assoc P₂ (y * P₁) P₂, mul_assoc y P₁ P₂, hP₁.mul_one_sub_self, mul_zero, mul_zero]
  rw [h1, h2, sub_zero]

private lemma u11_mul_lie_u22_mul_u22 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) {B₂₂ : U}
    (hB₂₂ : B₂₂ ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) (1 - P₁)) {x : U}
    (hx : P₁ * x * (1 - P₁) = 0) :
    P₁ * ⁅x, B₂₂⁆ * (1 - P₁) = 0 := by
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hPB : P₂ * B₂₂ = B₂₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂ hB₂₂
  have hP₁B : P₁ * B₂₂ = 0 := by
    rw [← hPB, ← mul_assoc, hP₁.mul_one_sub_self, zero_mul]
  change P₁ * ⁅x, B₂₂⁆ * P₂ = 0
  rw [Ring.lie_def, mul_sub P₁ (x * B₂₂) (B₂₂ * x),
    sub_mul (P₁ * (x * B₂₂)) (P₁ * (B₂₂ * x)) P₂]
  have hterm1 : P₁ * (x * B₂₂) * P₂ = 0 := by
    calc
      P₁ * (x * B₂₂) * P₂ = P₁ * (x * (P₂ * B₂₂)) * P₂ := by rw [hPB]
      _ = (P₁ * x * P₂) * B₂₂ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hx, zero_mul, zero_mul]
  have hterm2 : P₁ * (B₂₂ * x) * P₂ = 0 := by
    rw [← mul_assoc P₁ B₂₂ x, hP₁B, zero_mul, zero_mul]
  rw [hterm1, hterm2, sub_zero]

private lemma u11_mul_lie_u12_mul_u22 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) {A₁₂ : U}
    (hA₁₂ : A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ (1 - P₁)) {y : U} {β₁ : ℂ}
    (hy : P₁ * y * P₁ = β₁ • P₁) :
    P₁ * ⁅A₁₂, y⁆ * (1 - P₁) = A₁₂ * ((1 - P₁) * y * (1 - P₁) - β₁ • (1 - P₁)) := by
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hPA : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
  have hAP : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
  change P₁ * ⁅A₁₂, y⁆ * P₂ = A₁₂ * (P₂ * y * P₂ - β₁ • P₂)
  rw [Ring.lie_def, mul_sub P₁ (A₁₂ * y) (y * A₁₂),
    sub_mul (P₁ * (A₁₂ * y)) (P₁ * (y * A₁₂)) P₂,
    mul_sub A₁₂ (P₂ * y * P₂) (β₁ • P₂)]
  congr 1
  · calc
      P₁ * (A₁₂ * y) * P₂ = (P₁ * A₁₂) * y * P₂ := by simp only [mul_assoc]
      _ = A₁₂ * y * P₂ := by rw [hPA]
      _ = (A₁₂ * P₂) * y * P₂ := by rw [hAP]
      _ = A₁₂ * (P₂ * y * P₂) := by simp only [mul_assoc]
  · calc
      P₁ * (y * A₁₂) * P₂ = P₁ * y * (P₁ * A₁₂) * P₂ := by
          rw [hPA]
          simp only [mul_assoc]
      _ = (P₁ * y * P₁) * (A₁₂ * P₂) := by simp only [mul_assoc]
      _ = (β₁ • P₁) * A₁₂ := by rw [hy, hAP]
      _ = β₁ • (P₁ * A₁₂) := Algebra.smul_mul_assoc β₁ P₁ A₁₂
      _ = β₁ • A₁₂ := by rw [hPA]
      _ = β₁ • (A₁₂ * P₂) := by rw [hAP]
      _ = A₁₂ * (β₁ • P₂) := (Algebra.mul_smul_comm β₁ A₁₂ P₂).symm

private lemma lie_smul_add_smul_u12 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) {A₁₂ : U}
    (hA₁₂ : A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ (1 - P₁)) (γ₁ γ₂ : ℂ) :
    ⁅γ₁ • P₁ + γ₂ • (1 - P₁), A₁₂⁆ = (γ₁ - γ₂) • A₁₂ := by
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hPA : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
  have hAP : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
  have hAP₁ : A₁₂ * P₁ = 0 := by
    rw [← hAP, mul_assoc, hP₁.one_sub_mul_self, mul_zero]
  have hP₂A : P₂ * A₁₂ = 0 := by
    rw [← hPA, ← mul_assoc, hP₁.one_sub_mul_self, zero_mul]
  have h1 : ⁅P₁, A₁₂⁆ = A₁₂ := by rw [Ring.lie_def, hPA, hAP₁, sub_zero]
  have h2 : ⁅P₂, A₁₂⁆ = -A₁₂ := by rw [Ring.lie_def, hP₂A, hAP, zero_sub]
  change ⁅γ₁ • P₁ + γ₂ • P₂, A₁₂⁆ = (γ₁ - γ₂) • A₁₂
  have hsplit : ⁅γ₁ • P₁ + γ₂ • P₂, A₁₂⁆ = γ₁ • ⁅P₁, A₁₂⁆ + γ₂ • ⁅P₂, A₁₂⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_sub]
    abel
  rw [hsplit, h1, h2, smul_neg, ← sub_eq_add_neg, sub_smul]

private lemma lie_smul_add_smul_u21 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ : U}
    (hP₁ : IsIdempotentElem P₁) {A₂₁ : U}
    (hA₂₁ : A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁) (γ₁ γ₂ : ℂ) :
    ⁅γ₁ • P₁ + γ₂ • (1 - P₁), A₂₁⁆ = (γ₂ - γ₁) • A₂₁ := by
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hPA : P₂ * A₂₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂ hA₂₁
  have hAP : A₂₁ * P₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁
  have hP₁A : P₁ * A₂₁ = 0 := by
    rw [← hPA, ← mul_assoc, hP₁.mul_one_sub_self, zero_mul]
  have hAP₂ : A₂₁ * P₂ = 0 := by
    rw [← hAP, mul_assoc, hP₁.mul_one_sub_self, mul_zero]
  have h1 : ⁅P₁, A₂₁⁆ = -A₂₁ := by rw [Ring.lie_def, hP₁A, hAP, zero_sub]
  have h2 : ⁅P₂, A₂₁⁆ = A₂₁ := by rw [Ring.lie_def, hPA, hAP₂, sub_zero]
  change ⁅γ₁ • P₁ + γ₂ • P₂, A₂₁⁆ = (γ₂ - γ₁) • A₂₁
  have hsplit : ⁅γ₁ • P₁ + γ₂ • P₂, A₂₁⁆ = γ₁ • ⁅P₁, A₂₁⁆ + γ₂ • ⁅P₂, A₂₁⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_sub]
    abel
  rw [hsplit, h1, h2, smul_neg, add_comm, ← sub_eq_add_neg, sub_smul]

/-! ### Brešar's additive commuting map theorem on `X →L[ℂ] X` -/

/-- Every additive commuting map `φ` on the algebra `X →L[ℂ] X` of bounded linear operators on a
complex normed space `X` admits a decomposition `φ A = c • A + μ A`, where `c : ℂ` and `μ` is an
additive map valued in the scalar multiples of the identity operator. -/
theorem exists_scalar_add_central_of_isCommutingFun
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsCommutingFun φ) :
    ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
      ∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X) := by
  rcases forall_mem_span_one_or_exists_dual_smulRight_ne (X := X) with
    hspan | ⟨x₀, f₀, hf₀, hP₂_ne⟩
  · let μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
      { toFun := fun A ↦ ⟨φ A, hspan (φ A)⟩
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun A B ↦ Subtype.ext (map_add φ A B) }
    exact ⟨0, μ, fun A ↦ by simp [μ]⟩
  · let P₁ : X →L[ℂ] X := f₀.smulRight x₀
    let P₂ : X →L[ℂ] X := 1 - P₁
    have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
    have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
    have hcomm_P₁ : Commute P₁ (φ P₁) := (isCommutingFun_iff_mul_eq.mp hφ P₁).symm
    have hφP₁_12 : P₁ * φ P₁ * P₂ = 0 := mul_mul_one_sub_eq_zero_of_commute hP₁ hcomm_P₁
    have hφP₁_21 : P₂ * φ P₁ * P₁ = 0 := one_sub_mul_mul_eq_zero_of_commute hP₁ hcomm_P₁
    have hφP₁_11 : P₁ * φ P₁ * P₁ = f₀ (φ P₁ x₀) • P₁ := smulRight_mul_mul_smulRight (φ P₁)
    let α₁ : ℂ := f₀ (φ P₁ x₀)
    have hC₂₂_mem : P₂ * φ P₁ * P₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
      TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ (φ P₁)
    have hC₂₂_comm :
        ∀ A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂,
          A₂₂ * (P₂ * φ P₁ * P₂) = (P₂ * φ P₁ * P₂) * A₂₂ := by
      intro A₂₂ hA₂₂
      have hlie := hφ.lie_left_eq_right P₁ A₂₂
      have hmul := congrArg (fun T ↦ P₂ * T * P₂) hlie
      rw [u22_mul_lie_mul_u22 hP₁ hA₂₂ (φ P₁), u22_mul_lie_idem_mul_u22 hP₁ (φ A₂₂)] at hmul
      exact (sub_eq_zero.mp hmul).symm
    obtain ⟨α₂, hC₂₂_eq⟩ := exists_eq_smul_of_mem_u22_commute hf₀ hP₂_ne hC₂₂_mem hC₂₂_comm
    have hφP₁_sum : φ P₁ = α₁ • P₁ + α₂ • P₂ := by
      conv_lhs => rw [peirce_four_sum P₁ (φ P₁)]
      rw [hφP₁_12, hφP₁_21, hφP₁_11, hC₂₂_eq]
      abel
    let c : ℂ := α₁ - α₂
    let ψ : (X →L[ℂ] X) →+ (X →L[ℂ] X) :=
      { toFun := fun A ↦ φ A - c • A
        map_zero' := by simp
        map_add' := fun A B ↦ by
          simp only [map_add, smul_add]
          abel }
    have hψ_comm : IsCommutingFun ψ := by
      rw [isCommutingFun_iff]
      intro A
      have hA : ⁅φ A, A⁆ = 0 := isCommutingFun_iff.mp hφ A
      change ⁅φ A - c • A, A⁆ = 0
      simp only [Ring.lie_def, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [show φ A * A - c • (A * A) - (A * φ A - c • (A * A)) = ⁅φ A, A⁆ by
        rw [Ring.lie_def]
        abel]
      exact hA
    have hψP₁ : ψ P₁ = α₂ • (1 : X →L[ℂ] X) := by
      change φ P₁ - c • P₁ = α₂ • (1 : X →L[ℂ] X)
      rw [hφP₁_sum]
      have hP12 : P₁ + P₂ = (1 : X →L[ℂ] X) := by
        dsimp [P₂]
        abel
      calc
        α₁ • P₁ + α₂ • P₂ - (α₁ - α₂) • P₁
          = α₂ • P₁ + α₂ • P₂ := by
              rw [sub_smul]
              abel
        _ = α₂ • (P₁ + P₂) := (smul_add α₂ P₁ P₂).symm
        _ = α₂ • (1 : X →L[ℂ] X) := by rw [hP12]
    have hψP₁_span : ψ P₁ ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
      Submodule.mem_span_singleton.mpr ⟨α₂, hψP₁.symm⟩
    have hψ_comm_P₁ : ∀ A : X →L[ℂ] X, Commute P₁ (ψ A) := by
      intro A
      have hlie : ⁅P₁, ψ A⁆ = 0 := by
        rw [← hψ_comm.lie_left_eq_right P₁ A, lie_mem_span_singleton_one_left hψP₁_span A]
      exact sub_eq_zero.mp (Ring.lie_def P₁ (ψ A) ▸ hlie)
    have hψ_12 : ∀ A : X →L[ℂ] X, P₁ * ψ A * P₂ = 0 := fun A ↦
      mul_mul_one_sub_eq_zero_of_commute hP₁ (hψ_comm_P₁ A)
    have hψ_21 : ∀ A : X →L[ℂ] X, P₂ * ψ A * P₁ = 0 := fun A ↦
      one_sub_mul_mul_eq_zero_of_commute hP₁ (hψ_comm_P₁ A)
    have hψ_u22_span :
        ∀ B₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂,
          ψ B₂₂ ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro B₂₂ hB₂₂
      let β₁ : ℂ := f₀ (ψ B₂₂ x₀)
      have h11 : P₁ * ψ B₂₂ * P₁ = β₁ • P₁ := smulRight_mul_mul_smulRight (ψ B₂₂)
      let T : X →L[ℂ] X := P₂ * ψ B₂₂ * P₂ - β₁ • P₂
      have hT_mem : T ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
        Submodule.sub_mem _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ (ψ B₂₂))
          (Submodule.smul_mem _ β₁ (self_mem_cornerSubmodule hP₂))
      have hT_ann :
          ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂, A₁₂ * T = 0 := by
        intro A₁₂ hA₁₂
        have hlie := hψ_comm.lie_left_eq_right A₁₂ B₂₂
        have hmul := congrArg (fun Z ↦ P₁ * Z * P₂) hlie
        rw [u11_mul_lie_u22_mul_u22 hP₁ hB₂₂ (hψ_12 A₁₂),
          u11_mul_lie_u12_mul_u22 hP₁ hA₁₂ h11] at hmul
        exact hmul.symm
      have hT_zero : T = 0 := eq_zero_of_mem_u22_forall_u12_mul_eq_zero hf₀ hT_mem hT_ann
      have h22 : P₂ * ψ B₂₂ * P₂ = β₁ • P₂ := sub_eq_zero.mp hT_zero
      have hψB : ψ B₂₂ = β₁ • (1 : X →L[ℂ] X) := by
        calc
          ψ B₂₂ = P₁ * ψ B₂₂ * P₁ + P₁ * ψ B₂₂ * P₂ + P₂ * ψ B₂₂ * P₁ + P₂ * ψ B₂₂ * P₂ :=
            peirce_four_sum P₁ (ψ B₂₂)
          _ = β₁ • P₁ + 0 + 0 + β₁ • P₂ := by rw [h11, hψ_12 B₂₂, hψ_21 B₂₂, h22]
          _ = β₁ • (P₁ + P₂) := by
              rw [add_zero, add_zero, ← smul_add]
          _ = β₁ • (1 : X →L[ℂ] X) := by
              congr 1
              dsimp [P₂]
              abel
      exact Submodule.mem_span_singleton.mpr ⟨β₁, hψB.symm⟩
    have hψ_diag :
        ∀ Z : X →L[ℂ] X, ∃ γ₁ γ₂ : ℂ, ψ Z = γ₁ • P₁ + γ₂ • P₂ := by
      intro Z
      let γ₁ : ℂ := f₀ (ψ Z x₀)
      have h11 : P₁ * ψ Z * P₁ = γ₁ • P₁ := smulRight_mul_mul_smulRight (ψ Z)
      have hZ22_mem : P₂ * ψ Z * P₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
        TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ (ψ Z)
      have hZ22_comm :
          ∀ B₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂,
            B₂₂ * (P₂ * ψ Z * P₂) = (P₂ * ψ Z * P₂) * B₂₂ := by
        intro B₂₂ hB₂₂
        have hlie : ⁅ψ Z, B₂₂⁆ = 0 := by
          rw [hψ_comm.lie_left_eq_right Z B₂₂,
            lie_mem_span_singleton_one_right Z (hψ_u22_span B₂₂ hB₂₂)]
        have hmul := congrArg (fun W ↦ P₂ * W * P₂) hlie
        rw [u22_mul_lie_mul_u22 hP₁ hB₂₂ (ψ Z), mul_zero, zero_mul] at hmul
        exact (sub_eq_zero.mp hmul).symm
      obtain ⟨γ₂, h22⟩ := exists_eq_smul_of_mem_u22_commute hf₀ hP₂_ne hZ22_mem hZ22_comm
      refine ⟨γ₁, γ₂, ?_⟩
      calc
        ψ Z = P₁ * ψ Z * P₁ + P₁ * ψ Z * P₂ + P₂ * ψ Z * P₁ + P₂ * ψ Z * P₂ :=
          peirce_four_sum P₁ (ψ Z)
        _ = γ₁ • P₁ + 0 + 0 + γ₂ • P₂ := by rw [h11, hψ_12 Z, hψ_21 Z, h22]
        _ = γ₁ • P₁ + γ₂ • P₂ := by abel
    have hsmul_span :
        ∀ {Z : X →L[ℂ] X} {γ₁ γ₂ : ℂ},
          ψ Z = γ₁ • P₁ + γ₂ • P₂ → γ₁ = γ₂ → ψ Z ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro Z γ₁ γ₂ hZ hγ
      subst hγ
      refine Submodule.mem_span_singleton.mpr ⟨γ₁, ?_⟩
      calc
        γ₁ • (1 : X →L[ℂ] X) = γ₁ • (P₁ + P₂) := by
          congr 1
          dsimp [P₂]
          abel
        _ = γ₁ • P₁ + γ₁ • P₂ := smul_add γ₁ P₁ P₂
        _ = ψ Z := hZ.symm
    have hψ_u12_span :
        ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂,
          ψ A₁₂ ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro A₁₂ hA₁₂
      by_cases hA0 : A₁₂ = 0
      · subst hA0
        rw [map_zero]
        exact Submodule.zero_mem _
      · obtain ⟨γ₁, γ₂, hZ⟩ := hψ_diag A₁₂
        have hlie : (γ₁ - γ₂) • A₁₂ = 0 := by
          rw [← lie_smul_add_smul_u12 hP₁ hA₁₂ γ₁ γ₂, ← hZ]
          exact isCommutingFun_iff.mp hψ_comm A₁₂
        have hγ : γ₁ - γ₂ = 0 := by
          rw [← zero_smul ℂ A₁₂] at hlie
          exact (smul_right_inj_of_ne_zero hA0).mp hlie
        exact hsmul_span hZ (sub_eq_zero.mp hγ)
    have hψ_u21_span :
        ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁,
          ψ A₂₁ ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro A₂₁ hA₂₁
      by_cases hA0 : A₂₁ = 0
      · subst hA0
        rw [map_zero]
        exact Submodule.zero_mem _
      · obtain ⟨γ₁, γ₂, hZ⟩ := hψ_diag A₂₁
        have hlie : (γ₂ - γ₁) • A₂₁ = 0 := by
          rw [← lie_smul_add_smul_u21 hP₁ hA₂₁ γ₁ γ₂, ← hZ]
          exact isCommutingFun_iff.mp hψ_comm A₂₁
        have hγ : γ₂ - γ₁ = 0 := by
          rw [← zero_smul ℂ A₂₁] at hlie
          exact (smul_right_inj_of_ne_zero hA0).mp hlie
        exact hsmul_span hZ (sub_eq_zero.mp hγ).symm
    have hψ_u11_span :
        ∀ A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₁ P₁,
          ψ A₁₁ ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro A₁₁ hA₁₁
      obtain ⟨γ₁, γ₂, hZ⟩ := hψ_diag A₁₁
      have hann :
          ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂, A₁₂ * ((γ₁ - γ₂) • P₂) = 0 := by
        intro A₁₂ hA₁₂
        have hAP := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
        have hlie : ⁅ψ A₁₁, A₁₂⁆ = 0 := by
          rw [hψ_comm.lie_left_eq_right A₁₁ A₁₂,
            lie_mem_span_singleton_one_right A₁₁ (hψ_u12_span A₁₂ hA₁₂)]
        calc
          A₁₂ * ((γ₁ - γ₂) • P₂) = (γ₁ - γ₂) • (A₁₂ * P₂) := Algebra.mul_smul_comm _ A₁₂ P₂
          _ = (γ₁ - γ₂) • A₁₂ := by rw [hAP]
          _ = ⁅γ₁ • P₁ + γ₂ • P₂, A₁₂⁆ := (lie_smul_add_smul_u12 hP₁ hA₁₂ γ₁ γ₂).symm
          _ = ⁅ψ A₁₁, A₁₂⁆ := by rw [← hZ]
          _ = 0 := hlie
      have hP₂_smul : (γ₁ - γ₂) • P₂ = 0 :=
        eq_zero_of_mem_u22_forall_u12_mul_eq_zero hf₀
          (Submodule.smul_mem _ (γ₁ - γ₂) (self_mem_cornerSubmodule hP₂)) hann
      have hγ : γ₁ - γ₂ = 0 := by
        rw [← zero_smul ℂ P₂] at hP₂_smul
        exact (smul_right_inj_of_ne_zero hP₂_ne).mp hP₂_smul
      exact hsmul_span hZ (sub_eq_zero.mp hγ)
    have hψ_span : ∀ A : X →L[ℂ] X, ψ A ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
      intro A
      have hsum := peirce_four_sum P₁ A
      have h1 : ψ (P₁ * A * P₁) ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
        hψ_u11_span _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₁ A)
      have h2 : ψ (P₁ * A * P₂) ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
        hψ_u12_span _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₂ A)
      have h3 : ψ (P₂ * A * P₁) ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
        hψ_u21_span _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₁ A)
      have h4 : ψ (P₂ * A * P₂) ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
        hψ_u22_span _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ A)
      have hψ_eq : ψ A =
          ψ (P₁ * A * P₁) + ψ (P₁ * A * P₂) + ψ (P₂ * A * P₁) + ψ (P₂ * A * P₂) := by
        rw [← map_add, ← map_add, ← map_add, ← hsum]
      rw [hψ_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
    let μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
      { toFun := fun A ↦ ⟨ψ A, hψ_span A⟩
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun A B ↦ Subtype.ext (map_add ψ A B) }
    refine ⟨c, μ, fun A ↦ ?_⟩
    change φ A = c • A + (φ A - c • A)
    abel

/-! ### Nonzero scalar identity case (`ξ • 1` with `ξ ≠ 0`) -/

/-- Characterization of additive maps on `X →L[ℂ] X` (`X` a complex Banach space) that are Lie
centralizable at a nonzero scalar multiple `ξ • 1` of the identity operator (`ξ ≠ 0`). -/
theorem isLieCentralizableAt_smul_one_iff_of_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {ξ : ℂ} (hξ : ξ ≠ 0) (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt (ξ • (1 : X →L[ℂ] X)) φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = ξ • (1 : X →L[ℂ] X) → μ ⁅A, B⁆ = 0 := by
  constructor
  · intro hL
    have hw_center : ξ • (1 : X →L[ℂ] X) ∈ Subalgebra.center ℂ (X →L[ℂ] X) :=
      (center_continuousLinearMap_eq_bot _).mpr (Submodule.mem_span_singleton.mpr ⟨ξ, rfl⟩)
    have hw_unit : IsUnit (ξ • (1 : X →L[ℂ] X)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 ξ hξ).map (algebraMap ℂ (X →L[ℂ] X))
    have hcomm : IsCommutingFun φ :=
      isCommutingFun_of_isLieCentralizableAt_center_isUnit hw_center hw_unit hL
    obtain ⟨c, μ, hφ⟩ := exists_scalar_add_central_of_isCommutingFun hcomm
    refine ⟨c, μ, hφ, fun A B hab ↦ ?_⟩
    exact central_apply_lie_eq_zero_of_isLieCentralizableAt hL c μ hφ hab
  · rintro ⟨c, μ, hφ, hμ⟩
    exact isLieCentralizableAt_of_eq_smul_add_central c μ hφ hμ

/-! ### Finite-dimensional witness separating commuting maps and local centralizability from Lie
centralizers -/

/-- An explicit additive operator map on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` sending `A` to `(A (0, 1)).1 • 1`.
It always takes values in scalar multiples of the identity operator, so it is a commuting map and
Lie centralizable at `1`, yet it is not a Lie centralizer. -/
@[expose] noncomputable def offDiagScalarMap :
    ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) →+ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) where
  toFun A := (A (0, 1)).1 • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
  map_zero' := by simp
  map_add' A B := by simp [add_smul]

/-- Definitional unfolding of `offDiagScalarMap`. -/
theorem offDiagScalarMap_def (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    offDiagScalarMap A = (A (0, 1)).1 • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
  rfl

/-- Evaluation of `offDiagScalarMap`. -/
@[simp, grind =]
theorem offDiagScalarMap_apply (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    offDiagScalarMap A = (A (0, 1)).1 • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
  rfl

/-- Every value of `offDiagScalarMap` lies in the complex span of the identity operator, so
`offDiagScalarMap` is a commuting map on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`. -/
theorem isCommutingFun_offDiagScalarMap : IsCommutingFun offDiagScalarMap := by
  rw [isCommutingFun_iff]
  intro A
  have hmem : offDiagScalarMap A ∈ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} := by
    rw [offDiagScalarMap_apply]
    exact Submodule.mem_span_singleton.mpr ⟨(A (0, 1)).1, rfl⟩
  exact lie_mem_span_singleton_one_left hmem A

/-- `offDiagScalarMap` is not a Lie centralizer on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`, witnessing that a
commuting map need not be a Lie centralizer. -/
theorem not_isLieCentralizer_offDiagScalarMap : ¬ IsLieCentralizer offDiagScalarMap := by
  intro h
  let A₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let B₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hA₀_mem : offDiagScalarMap A₀ ∈ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} := by
    rw [offDiagScalarMap_apply]
    exact Submodule.mem_span_singleton.mpr ⟨(A₀ (0, 1)).1, rfl⟩
  have hAB := isLieCentralizer_iff.mp h A₀ B₀
  have hrhs : ⁅offDiagScalarMap A₀, B₀⁆ = 0 := lie_mem_span_singleton_one_left hA₀_mem B₀
  have hlhs_eval : (⁅A₀, B₀⁆ (0, 1)).1 = 1 := by
    simp [Ring.lie_def, A₀, B₀]
  have h1 : (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = 0 := by
    calc
      (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = (⁅A₀, B₀⁆ (0, 1)).1 • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
          rw [hlhs_eval, one_smul]
      _ = offDiagScalarMap ⁅A₀, B₀⁆ := (offDiagScalarMap_apply ⁅A₀, B₀⁆).symm
      _ = ⁅offDiagScalarMap A₀, B₀⁆ := hAB
      _ = 0 := hrhs
  have hev := DFunLike.congr_fun h1 (1, 0)
  simp at hev

private lemma clm_mul_eq_one_comm_prod {A B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hab : A * B = 1) : B * A = 1 := by
  have hlin : (A.toLinearMap : Module.End ℂ (ℂ × ℂ)) * B.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun hab x
  have hlin' : (B.toLinearMap : Module.End ℂ (ℂ × ℂ)) * A.toLinearMap = 1 :=
    mul_eq_one_comm.mp hlin
  exact ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hlin' x

/-- `offDiagScalarMap` is Lie centralizable at `1` on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` (since one-sided
inverses in finite dimension are two-sided, forcing `⁅A, B⁆ = 0` whenever `A * B = 1`), even
though it is not a global Lie centralizer. -/
theorem isLieCentralizableAt_one_offDiagScalarMap :
    IsLieCentralizableAt (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) offDiagScalarMap := by
  rw [isLieCentralizableAt_iff]
  intro A B hab
  have hba : B * A = 1 := clm_mul_eq_one_comm_prod hab
  have hlie0 : ⁅A, B⁆ = 0 := by
    rw [Ring.lie_def, hab, hba, sub_self]
  have hA_mem : offDiagScalarMap A ∈ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} := by
    rw [offDiagScalarMap_apply]
    exact Submodule.mem_span_singleton.mpr ⟨(A (0, 1)).1, rfl⟩
  have hB_mem : offDiagScalarMap B ∈ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} := by
    rw [offDiagScalarMap_apply]
    exact Submodule.mem_span_singleton.mpr ⟨(B (0, 1)).1, rfl⟩
  have hleft : ⁅offDiagScalarMap A, B⁆ = 0 := lie_mem_span_singleton_one_left hA_mem B
  have hright : ⁅A, offDiagScalarMap B⁆ = 0 := lie_mem_span_singleton_one_right A hB_mem
  refine ⟨?_, ?_⟩
  · rw [hlie0, map_zero, hleft]
  · rw [hleft, hright]

end Papers.arxiv_2502_01213

end
