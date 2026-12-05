module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messaoud Guesba, Ismail Lakehal, Sid Ahmed
   Ould Ahmed Mahmoud, "Structural properties of 2-C-normal operators", arXiv:2510.06883,
   https://arxiv.org/abs/2510.06883. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_06883/README.md.
-/

public import PaperLib.Analysis.OperatorTheory.CNormal.Basic
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.AntilinearAdjoint

/-!
# Foundations of $2$-$C$-Normal Operators

This module formalizes the basic definitions, algebraic characterizations, and normality properties
of $2$-$C$-normal and antilinearly $2$-normal bounded operators on complex Hilbert spaces from
`arXiv:2510.06883` (*Structural properties of $2$-$C$-normal operators*):

1. **Definitions and basic remarks**: `IsAntilinearTwoNormal`, `IsTwoCNormalWith`,
   `IsTwoCNormal`, implication from $C$-normality, expansion $(SC)^2(CS^*) = (CS^*)(SC)^2$, and
   scalar-multiple closure.
2. **Associated normal operator**: for a $2$-$C$-normal operator $S$ with respect to a conjugation
   $C$, the linear operator $(SC)^2$ is normal (`isStarNormal_sq_comp_of_isTwoCNormalWith`).
3. **Adjoint characterization (`TH1`) and self-adjoint commutation**: $S$ is $2$-$C$-normal if
   and only if $C S S^* C S^* = S^* C S^* S C$, and every self-adjoint $2$-$C$-normal operator
   commutes with $C S^2 C$.

## Main declarations

- `Papers.arxiv_2510_06883.IsAntilinearTwoNormal`,
  `Papers.arxiv_2510_06883.IsTwoCNormalWith`,
  `Papers.arxiv_2510_06883.IsTwoCNormal`.
- `Papers.arxiv_2510_06883.isTwoCNormalWith_of_isCNormal`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_smul`,
  `Papers.arxiv_2510_06883.isStarNormal_comp_self_of_isAntilinearTwoNormal`,
  `Papers.arxiv_2510_06883.isStarNormal_sq_comp_of_isTwoCNormalWith`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_iff_conjOp_mul_adjoint`,
  `Papers.arxiv_2510_06883.commute_conjOp_sq_of_isSelfAdjoint`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Definition 2.1 (L192): `IsTwoCNormalWith`, `IsTwoCNormal`.
  - Remark 2.2 (L199): `isTwoCNormalWith_of_isCNormal`, `isTwoCNormalWith_iff_comp_adjoint`,
    `isTwoCNormalWith_smul`, `isTwoCNormal_smul`.
  - Proposition 2.6 (L294): `isStarNormal_sq_comp_of_isTwoCNormalWith`,
    `isStarNormal_comp_self_of_isAntilinearTwoNormal`.
  - Definition 2.7 (L333) & Proposition 2.8 (L341): `IsAntilinearTwoNormal`,
    `isAntilinearTwoNormal_of_isAntilinearNormal`.
  - Theorem 2.9 (`\label{TH1}`, L358): `isTwoCNormalWith_iff_conjOp_mul_adjoint`,
    `isTwoCNormalWith_iff_adjoint_apply`.
  - Proposition 2.11 (L586): `commute_conjOp_sq_of_isSelfAdjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap

section BasicDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded conjugate-linear operator `X : H →L⋆[ℂ] H` is *antilinearly $2$-normal* if
$X^2 X^\# = X^\# X^2$. -/
@[expose] def IsAntilinearTwoNormal (X : H →L⋆[ℂ] H) : Prop :=
  (X.comp X).comp (antilinearAdjoint X) = (antilinearAdjoint X).comp (X.comp X)

/-- Definitional expansion of `IsAntilinearTwoNormal`. -/
theorem isAntilinearTwoNormal_def (X : H →L⋆[ℂ] H) :
    IsAntilinearTwoNormal X =
      ((X.comp X).comp (antilinearAdjoint X) = (antilinearAdjoint X).comp (X.comp X)) := rfl

/-- Pointwise characterization of `IsAntilinearTwoNormal`. -/
@[grind =]
theorem isAntilinearTwoNormal_iff {X : H →L⋆[ℂ] H} :
    IsAntilinearTwoNormal X ↔
      ∀ x : H, X (X (antilinearAdjoint X x)) = antilinearAdjoint X (X (X x)) :=
  ContinuousLinearMap.ext_iff

/-- Every antilinearly normal operator is antilinearly $2$-normal. -/
theorem isAntilinearTwoNormal_of_isAntilinearNormal {X : H →L⋆[ℂ] H}
    (hX : IsAntilinearNormal X) : IsAntilinearTwoNormal X := by
  rw [isAntilinearTwoNormal_iff]
  rw [isAntilinearNormal_iff] at hX
  intro x
  rw [hX (X x), hX x]

/-- A bounded linear operator `S : H →L[ℂ] H` is *$2$-$C$-normal* with respect to `C` if
$(SC)^2 (SC)^\# = (SC)^\# (SC)^2$. -/
@[expose] def IsTwoCNormalWith (C : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) : Prop :=
  IsAntilinearTwoNormal (S.comp (C : H →L⋆[ℂ] H))

/-- Definitional expansion of `IsTwoCNormalWith`. -/
theorem isTwoCNormalWith_def (C : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) :
    IsTwoCNormalWith C S = IsAntilinearTwoNormal (S.comp (C : H →L⋆[ℂ] H)) := rfl

/-- Pointwise characterization of `IsTwoCNormalWith`. -/
@[grind =]
theorem isTwoCNormalWith_iff {C : H ≃ₗᵢ⋆[ℂ] H} {S : H →L[ℂ] H} :
    IsTwoCNormalWith C S ↔
      ∀ x : H,
        S (C (S (C (antilinearAdjoint (S.comp (C : H →L⋆[ℂ] H)) x)))) =
          antilinearAdjoint (S.comp (C : H →L⋆[ℂ] H)) (S (C (S (C x)))) :=
  isAntilinearTwoNormal_iff

/-- A bounded linear operator `S : H →L[ℂ] H` is *$2$-$C$-normal* if there exists a conjugation `C`
on `H` such that `S` is $2$-$C$-normal with respect to `C`. -/
@[expose] def IsTwoCNormal (S : H →L[ℂ] H) : Prop :=
  ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsTwoCNormalWith C S

/-- Definitional expansion of `IsTwoCNormal`. -/
theorem isTwoCNormal_def (S : H →L[ℂ] H) :
    IsTwoCNormal S = ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsTwoCNormalWith C S := rfl

/-- Existential characterization of `IsTwoCNormal`. -/
@[grind =]
theorem isTwoCNormal_iff {S : H →L[ℂ] H} :
    IsTwoCNormal S ↔ ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsTwoCNormalWith C S := Iff.rfl

/-- Every $C$-normal operator (for a conjugation `C`) is $2$-$C$-normal with respect to `C`. -/
theorem isTwoCNormalWith_of_isCNormal {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsCNormal C S) : IsTwoCNormalWith C S :=
  isAntilinearTwoNormal_of_isAntilinearNormal
    ((isCNormal_iff_antilinearNormal hC S).mp hS)

/-- Every $C$-normal operator (for a conjugation `C`) is $2$-$C$-normal. -/
theorem isTwoCNormal_of_isCNormal {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsCNormal C S) : IsTwoCNormal S :=
  ⟨C, hC, isTwoCNormalWith_of_isCNormal hC hS⟩

/-- Explicit $(SC)^2 (C S^*) = (C S^*) (SC)^2$ formulation of $2$-$C$-normality for a conjugation
`C`. -/
theorem isTwoCNormalWith_iff_comp_adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (S : H →L[ℂ] H) :
    IsTwoCNormalWith C S ↔
      ((S.comp (C : H →L⋆[ℂ] H)).comp (S.comp (C : H →L⋆[ℂ] H))).comp
          ((C : H →L⋆[ℂ] H).comp S.adjoint) =
        ((C : H →L⋆[ℂ] H).comp S.adjoint).comp
          ((S.comp (C : H →L⋆[ℂ] H)).comp (S.comp (C : H →L⋆[ℂ] H))) := by
  rw [isTwoCNormalWith_def, isAntilinearTwoNormal_def, hC.antilinearAdjoint_comp_coe]

/-- Pointwise form of $(SC)^2 (C S^*) = (C S^*) (SC)^2$ for a conjugation `C`. -/
theorem isTwoCNormalWith_iff_comp_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (S : H →L[ℂ] H) :
    IsTwoCNormalWith C S ↔
      ∀ x : H, S (C (S (S.adjoint x))) = C (S.adjoint (S (C (S (C x))))) := by
  rw [isTwoCNormalWith_iff_comp_adjoint hC S, ContinuousLinearMap.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa [hC.apply_apply] using h x
  · simpa [hC.apply_apply] using h x

/-- `0` is $2$-$C$-normal with respect to every conjugation `C`. -/
@[simp]
theorem isTwoCNormalWith_zero (C : H ≃ₗᵢ⋆[ℂ] H) : IsTwoCNormalWith C (0 : H →L[ℂ] H) := by
  rw [isTwoCNormalWith_iff]
  intro x
  simp

/-- `1` is $2$-$C$-normal with respect to every conjugation `C`. -/
theorem isTwoCNormalWith_one {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    IsTwoCNormalWith C (1 : H →L[ℂ] H) :=
  isTwoCNormalWith_of_isCNormal hC hC.isCNormal_one

/-- Scalar multiples of a $2$-$C$-normal operator remain $2$-$C$-normal for the same conjugation
`C`. -/
theorem isTwoCNormalWith_smul {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsTwoCNormalWith C S) (α : ℂ) : IsTwoCNormalWith C (α • S) := by
  rw [isTwoCNormalWith_iff_comp_apply hC] at hS ⊢
  intro x
  simp only [smul_apply, ContinuousLinearMap.adjoint.map_smulₛₗ, map_smulₛₗ,
    RingHomCompTriple.comp_apply, RingHom.id_apply, smul_smul]
  rw [hS x]
  congr 1
  simp only [map_mul, Complex.conj_conj, mul_assoc]

/-- Scalar multiples preserve `IsTwoCNormal`. -/
theorem isTwoCNormal_smul {S : H →L[ℂ] H} (hS : IsTwoCNormal S) (α : ℂ) :
    IsTwoCNormal (α • S) := by
  obtain ⟨C, hC, hCS⟩ := hS
  exact ⟨C, hC, isTwoCNormalWith_smul hC hCS α⟩

/-- If `X` is antilinearly $2$-normal, then `X ^ 2` (`X.comp X`) is normal (`IsStarNormal`). -/
theorem isStarNormal_comp_self_of_isAntilinearTwoNormal {X : H →L⋆[ℂ] H}
    (hX : IsAntilinearTwoNormal X) : IsStarNormal (X.comp X) := by
  let L : H →L[ℂ] H := X.comp X
  have hcomm : L.adjoint.comp X = X.comp L.adjoint := by
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    calc ⟪L.adjoint (X x), y⟫_ℂ = ⟪X x, L y⟫_ℂ := adjoint_inner_left L y (X x)
      _ = starRingEnd ℂ ⟪x, antilinearAdjoint X (L y)⟫_ℂ :=
        inner_eq_conj_inner_antilinearAdjoint X x (L y)
      _ = starRingEnd ℂ ⟪x, L (antilinearAdjoint X y)⟫_ℂ := by
        have hX' : L.comp (antilinearAdjoint X) = (antilinearAdjoint X).comp L := hX
        rw [← comp_apply (antilinearAdjoint X) L y, ← hX', comp_apply]
      _ = starRingEnd ℂ ⟪L.adjoint x, antilinearAdjoint X y⟫_ℂ := by
        rw [← adjoint_inner_left L (antilinearAdjoint X y) x]
      _ = ⟪antilinearAdjoint X y, L.adjoint x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪X (L.adjoint x), y⟫_ℂ := antilinearAdjoint_inner_left X (L.adjoint x) y
  have hnorm : L.adjoint * L = L * L.adjoint := by
    rw [mul_def, mul_def]
    ext x
    calc (L.adjoint.comp L) x = (L.adjoint.comp X) (X x) := rfl
      _ = (X.comp L.adjoint) (X x) := by rw [hcomm]
      _ = X ((L.adjoint.comp X) x) := rfl
      _ = X ((X.comp L.adjoint) x) := by rw [hcomm]
      _ = (L.comp L.adjoint) x := rfl
  refine ⟨?_⟩
  rw [star_eq_adjoint]
  exact hnorm

/-- If `S` is $2$-$C$-normal with respect to `C`, then the bounded linear operator $(SC)^2$ is
normal (`IsStarNormal`). -/
theorem isStarNormal_sq_comp_of_isTwoCNormalWith {C : H ≃ₗᵢ⋆[ℂ] H}
    {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S) :
    IsStarNormal ((S.comp (C : H →L⋆[ℂ] H)).comp (S.comp (C : H →L⋆[ℂ] H))) :=
  isStarNormal_comp_self_of_isAntilinearTwoNormal hS

/-- Adjoint characterization of $2$-$C$-normality: for a conjugation `C`, `S` is $2$-$C$-normal if
and only if $C S S^* C S^* = S^* C S^* S C$. -/
theorem isTwoCNormalWith_iff_conjOp_mul_adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (S : H →L[ℂ] H) :
    IsTwoCNormalWith C S ↔
      conjOp C (S * S.adjoint) * S.adjoint = S.adjoint * conjOp C (S.adjoint * S) := by
  let X : H →L⋆[ℂ] H := S.comp (C : H →L⋆[ℂ] H)
  let Y : H →L⋆[ℂ] H := (C : H →L⋆[ℂ] H).comp S.adjoint
  let L : H →L[ℂ] H := X.comp X
  have hY : antilinearAdjoint Y = X := by
    dsimp [X, Y]
    rw [hC.antilinearAdjoint_coe_comp, adjoint_adjoint]
  have hX : antilinearAdjoint X = Y := hC.antilinearAdjoint_comp_coe S
  have hLadj : L.adjoint = Y.comp Y := by
    dsimp [L]
    rw [adjoint_comp_antilinear, hX]
  rw [isTwoCNormalWith_iff_comp_adjoint hC S]
  change L.comp Y = Y.comp L ↔ _
  constructor
  · intro h
    have hsharp := congrArg antilinearAdjoint h
    rw [antilinearAdjoint_linear_comp L Y, antilinearAdjoint_comp_linear Y L, hY] at hsharp
    rw [hLadj] at hsharp
    ext x
    have hx := congrArg (fun (f : H →L⋆[ℂ] H) ↦ C (f x)) hsharp
    simpa [X, Y, conjOp_apply, mul_apply, hC.apply_apply] using hx
  · intro h
    have h' : X.comp L.adjoint = L.adjoint.comp X := by
      rw [hLadj]
      ext x
      have hx := congrArg (fun (f : H →L[ℂ] H) ↦ C (f x)) h
      simpa [X, Y, conjOp_apply, mul_apply, hC.apply_apply] using hx
    have hsharp := congrArg antilinearAdjoint h'
    rw [antilinearAdjoint_comp_linear X L.adjoint, antilinearAdjoint_linear_comp L.adjoint X,
      hX, adjoint_adjoint] at hsharp
    exact hsharp

/-- Pointwise operator-composition form of `isTwoCNormalWith_iff_conjOp_mul_adjoint`. -/
theorem isTwoCNormalWith_iff_adjoint_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (S : H →L[ℂ] H) :
    IsTwoCNormalWith C S ↔
      ∀ x : H, C (S (S.adjoint (C (S.adjoint x)))) = S.adjoint (C (S.adjoint (S (C x)))) := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC S, ContinuousLinearMap.ext_iff]
  rfl

/-- Every self-adjoint $2$-$C$-normal operator `S` (for a conjugation `C`) commutes with
$C S^2 C$. -/
theorem commute_conjOp_sq_of_isSelfAdjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hSA : IsSelfAdjoint S) (hS : IsTwoCNormalWith C S) :
    Commute S (conjOp C (S ^ 2)) := by
  have h1 := (isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS
  rw [hSA.adjoint_eq] at h1
  rw [sq, commute_iff_eq]
  simpa [mul_def] using h1.symm

end BasicDefs

end Papers.arxiv_2510_06883
