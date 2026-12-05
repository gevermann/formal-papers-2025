module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2511_08171.HRDtN

/-!
# Probing Operators, HR-DtN Hilbert Adjoint, Multi-Dataset Aggregation, and Solve Complexity

Formalizes the probing operators and dual-function Gramian identities, the Hilbert-space adjoint
identity `Λ_{α,D}(𝒜)^* = Λ_{α,D}(𝒜^*)`, the multi-inclusion and multi-dataset operator-matrix
framework and adjoint aggregation, the zero-inclusion initialization state identity, and the exact
elliptic PDE solve complexity of the iterative direct sampling method in Jin, Wang, and Zou
(`arXiv:2511.08171v1`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.08171».probingOp`, `Papers.«arxiv-2511.08171».hrProbingOp`,
  `Papers.«arxiv-2511.08171».dualFunction_eq_gramianL2`,
  `Papers.«arxiv-2511.08171».probingOp_scatteringField_eq`,
  `Papers.«arxiv-2511.08171».hrAuxDual_eq_hrGramian`: full-data and HR-DtN probing operators and
  exact Gramian representations of the dual and auxiliary dual functions.
* `Papers.«arxiv-2511.08171».inner_hrdtnMap_right`,
  `Papers.«arxiv-2511.08171».hrdtnMap_adjoint_eq`,
  `Papers.«arxiv-2511.08171».isSelfAdjoint_hrdtnMap_of_symm`: Hilbert-space adjoint of `hrdtnMap`
  on `L²(∂Ω, σ_∂)` and self-adjointness for symmetric elliptic operators.
* `Papers.«arxiv-2511.08171».MultiParamSpace`, `Papers.«arxiv-2511.08171».MultiDataSpace`,
  `Papers.«arxiv-2511.08171».multiInclusionTransposeOp`,
  `Papers.«arxiv-2511.08171».IsMultiForwardSolution`, `Papers.«arxiv-2511.08171».multiForwardOp`,
  `Papers.«arxiv-2511.08171».multiScatteringField_eq_multiForwardOp`,
  `Papers.«arxiv-2511.08171».multiForwardAdjointComponent`,
  `Papers.«arxiv-2511.08171».multiHRAdjointLiftComponent`: multi-inclusion governing system,
  operator matrix `ℋ[u]`, and multi-dataset full-data and HR-DtN adjoint aggregation.
* `Papers.«arxiv-2511.08171».forwardSolution_zero_iff`,
  `Papers.«arxiv-2511.08171».forwardSolution_zero_eq_backgroundSolution`,
  `Papers.«arxiv-2511.08171».algTotalPDESolves`,
  `Papers.«arxiv-2511.08171».algTotalPDESolves_linear`,
  `Papers.«arxiv-2511.08171».algTotalPDESolves_nonlinear`: zero-inclusion background state
  coincidence and exact elliptic PDE solve counts `5 K - 1` (linear) and `6 K - 2` (nonlinear).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Sections 3, 4.3,
and 5 (`sec:MAT`, `subsec:sroc`, `sec:IMP`, `eqn7`, `eqn11`, `lemma2`, `alg1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Probing Operators, Dual Function Identities, and Hilbert Adjoint of HR-DtN -/

section ProbingAndHRDtNAdjoint

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Full-data probing operator `𝒦 = ℛ ∘ ℋ[u]^* : L²(∂Ω) →L[ℝ] L^∞(Ω)` induced by a resolver `ℛ`
and the `L²(∂Ω)` adjoint of a forward operator `H`. -/
def probingOp (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) :
    BoundaryL2 Ω →L[ℝ] LinftySpace Ω :=
  R.comp (forwardAdjointL2 H)

/-- Definitional unfolding of `probingOp`. -/
theorem probingOp_def (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) :
    probingOp R H = R.comp (forwardAdjointL2 H) := by rfl

/-- Evaluation of `probingOp` on a boundary field `ys ∈ L²(∂Ω)`. -/
@[simp, grind =]
theorem probingOp_apply (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    (H : LinftySpace Ω →L[ℝ] BoundaryL2 Ω) (ys : BoundaryL2 Ω) :
    probingOp R H ys = R (forwardAdjointL2 H ys) := by rfl

/-- Partial-data HR-DtN probing operator `𝒦_D = ℛ ∘ ℋ_D[u]^* : L²(∂Ω) →L[ℝ] L^∞(Ω)` induced by
the heterogeneously regularized lifting operator and a resolver `ℛ`. -/
def hrProbingOp (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) :
    BoundaryL2 Ω →L[ℝ] LinftySpace Ω :=
  R.comp (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y)

/-- Definitional unfolding of `hrProbingOp`. -/
theorem hrProbingOp_def (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) :
    hrProbingOp hd hΩ ΓD hΓD hαd hαn hA Bτ_y R =
      R.comp (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y) := by rfl

/-- Evaluation of `hrProbingOp` on a boundary field `ys ∈ L²(∂Ω)`. -/
@[simp, grind =]
theorem hrProbingOp_apply (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω) (ys : BoundaryL2 Ω) :
    hrProbingOp hd hΩ ΓD hΓD hαd hαn hA Bτ_y R ys =
      R (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y ys) := by rfl

/-- Compatibility between `fullDataIndexUpdate` and `probingOp` applied to the boundary
scattering difference `𝒯 y₀ - 𝒯 y_*`. -/
theorem fullDataIndexUpdate_eq_probingOp (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (y0 ystar : H1Space Ω) :
    fullDataIndexUpdate hd hΩ R hA Bτ_y y0 ystar =
      probingOp R (forwardOp hd hΩ hA Bτ_y) (traceOp hd hΩ y0 - traceOp hd hΩ ystar) := by
  rw [fullDataIndexUpdate_def, probingOp_apply]

/-- Partial-data HR-DtN index update `η^{k+1} = ℛ (ℋ_D[u^k]^* ỹ^s_d(u^k))` mapping measured
partial data `yd`, background state `y0 = y_∅(u^k)`, and current state `yk = y(u^k)` to the next
index function in `L^∞(Ω)`. -/
def partialDataIndexUpdate (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (yd : BoundaryL2 Ω) (y0 yk : H1Space Ω) : LinftySpace Ω :=
  hrProbingOp hd hΩ ΓD hΓD hαd hαn hA Bτ_y R (completedScattering hd hΩ ΓD hΓD yd y0 yk)

/-- Definitional unfolding of `partialDataIndexUpdate`. -/
theorem partialDataIndexUpdate_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (yd : BoundaryL2 Ω) (y0 yk : H1Space Ω) :
    partialDataIndexUpdate hd hΩ ΓD hΓD hαd hαn R hA Bτ_y yd y0 yk =
      hrProbingOp hd hΩ ΓD hΓD hαd hαn hA Bτ_y R
        (completedScattering hd hΩ ΓD hΓD yd y0 yk) := by rfl

/-- Explicit expansion `η^{k+1} = ℛ (ℋ_D[u^k]^* (𝒯 y₀ - y_d - 𝒯_N y_k))` of
`partialDataIndexUpdate`. -/
theorem partialDataIndexUpdate_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (yd : BoundaryL2 Ω) (y0 yk : H1Space Ω) :
    partialDataIndexUpdate hd hΩ ΓD hΓD hαd hαn R hA Bτ_y yd y0 yk =
      R (hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y
        (traceOp hd hΩ y0 - yd - traceN hd hΩ ΓD hΓD yk)) := by
  rw [partialDataIndexUpdate_def, hrProbingOp_apply, completedScattering_def, completedData_def,
    sub_add_eq_sub_sub]

/-- Full-data dual-function Gramian identity `ℋ[u]^* (𝒯 y_∅(u) - 𝒯 y(u)) = 𝒢[u] u`. -/
theorem dualFunction_eq_gramianL2 (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    forwardAdjointL2 (forwardOp hd hΩ hA (Bτ y))
        (traceOp hd hΩ (backgroundSolution hA f) - traceOp hd hΩ y) =
      gramianL2 (forwardOp hd hΩ hA (Bτ y)) u := by
  ext v
  rw [scatteringField_eq_forwardOp hd hΩ hy hA, forwardAdjointL2_apply, gramianL2_apply]

/-- Full-data probing reconstruction identity `𝒦 y^s(u) = ℛ (𝒢[u] u)`. -/
theorem probingOp_scatteringField_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    probingOp R (forwardOp hd hΩ hA (Bτ y))
        (traceOp hd hΩ (backgroundSolution hA f) - traceOp hd hΩ y) =
      R (gramianL2 (forwardOp hd hΩ hA (Bτ y)) u) := by
  rw [probingOp_apply, dualFunction_eq_gramianL2 hd hΩ hy hA]

/-- Auxiliary HR-DtN dual-function Gramian identity `ℋ_D[u]^* (𝒯 y_∅(u) - 𝒯 y(u)) = 𝒢_D[u] u`. -/
theorem hrAuxDual_eq_hrGramian (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    hrAdjointLift hd hΩ ΓD hΓD hαd hαn hA (Bτ y)
        (traceOp hd hΩ (backgroundSolution hA f) - traceOp hd hΩ y) =
      hrGramian hd hΩ ΓD hΓD hαd hαn hA (Bτ y) u := by
  ext q
  rw [scatteringField_eq_forwardOp hd hΩ hy hA, hrAdjointLift_apply, hrGramian_apply]

/-- Auxiliary HR-DtN probing reconstruction identity `𝒦_D y^s(u) = ℛ (𝒢_D[u] u)`. -/
theorem hrProbingOp_scatteringField_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    (R : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω)
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {u : LinftySpace Ω} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f u y) (hA : IsCoercive (𝒜 y)) :
    hrProbingOp hd hΩ ΓD hΓD hαd hαn hA (Bτ y) R
        (traceOp hd hΩ (backgroundSolution hA f) - traceOp hd hΩ y) =
      R (hrGramian hd hΩ ΓD hΓD hαd hαn hA (Bτ y) u) := by
  rw [hrProbingOp_apply, hrAuxDual_eq_hrGramian hd hΩ ΓD hΓD hαd hαn hy hA]

/-- Explicit adjoint-state factorization `ℋ[u]^* ys = ℬ_τ[y]^* (𝒜_y^{-*} (𝒯^* ys))` of the
full-data `L²(∂Ω)` adjoint via the Lax–Milgram solver of the transposed elliptic operator. -/
theorem forwardAdjointL2_forwardOp_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜_y)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) (ys : BoundaryL2 Ω) :
    forwardAdjointL2 (forwardOp hd hΩ hA Bτ_y) ys =
      adjointTransposeOp Bτ_y
        ((isCoercive_flip hA).solutionOfFunctional (boundarySourceFunctional hd hΩ ys)) := by
  ext q
  let w := hA.solutionOfFunctional (Bτ_y q)
  let z := (isCoercive_flip hA).solutionOfFunctional (boundarySourceFunctional hd hΩ ys)
  calc forwardAdjointL2 (forwardOp hd hΩ hA Bτ_y) ys q
      = ⟪ys, forwardOp hd hΩ hA Bτ_y q⟫_ℝ :=
        forwardAdjointL2_apply (forwardOp hd hΩ hA Bτ_y) ys q
    _ = ⟪ys, traceOp hd hΩ w⟫_ℝ :=
        congrArg (inner ℝ ys) (forwardOp_apply hd hΩ hA Bτ_y q)
    _ = boundarySourceFunctional hd hΩ ys w :=
        (boundarySourceFunctional_apply hd hΩ ys w).symm
    _ = 𝒜_y.flip z w :=
        ((isCoercive_flip hA).apply_solutionOfFunctional_eq
          (boundarySourceFunctional hd hΩ ys) w).symm
    _ = 𝒜_y w z := ContinuousLinearMap.flip_apply 𝒜_y w z
    _ = Bτ_y q z := hA.apply_solutionOfFunctional_eq (Bτ_y q) z
    _ = adjointTransposeOp Bτ_y z q := (adjointTransposeOp_apply Bτ_y z q).symm

/-- Injectivity of the HR-DtN map `Λ_{α,D}(𝒜)` on `L²(∂Ω, σ_∂)` for any coercive elliptic
operator `𝒜` and positive regularization parameters `α_d, α_n > 0`. -/
theorem hrdtnMap_injective (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    Function.Injective (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) := by
  intro v₁ v₂ hv₁₂
  set v := v₁ - v₂
  have hv : hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v = 0 := by
    rw [map_sub, hv₁₂, sub_self]
  obtain ⟨h1, h2⟩ := isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v
  set w := hrdtnState hd hΩ ΓD hΓD hαd hαn hA v
  have hAw : 𝒜 w w = 0 := by
    have h1w := h1 w
    rw [hv, inner_zero_left, sub_zero] at h1w
    exact h1w
  obtain ⟨m, hm, hcoer⟩ := hA
  have hw0 : w = 0 := by
    by_contra hne
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    exact not_lt_of_ge ((hcoer w).trans_eq hAw) (mul_pos (mul_pos hm hwpos) hwpos)
  have hv_inner : ⟪v, v⟫_ℝ = 0 := by
    have h2v := h2 v
    rw [hw0, hv, map_zero, map_zero, inner_zero_left, add_zero] at h2v
    exact h2v.symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv_inner)

/-- Right inner-product adjoint identity `⟪p₁, Λ_{α,D}(𝒜) v⟫ = ⟪Λ_{α,D}(𝒜^*) p₁, v⟫` on
`L²(∂Ω, σ_∂)`. -/
theorem inner_hrdtnMap_right (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (p₁ v : BoundaryL2 Ω) :
    ⟪p₁, hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v⟫_ℝ =
      ⟪hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁, v⟫_ℝ :=
  inner_hrdtnMap_eq_of_isHRDtNAdjointSolution hd hΩ ΓD hΓD hαd hαn hA
    (isHRDtNAdjointSolution_hrdtnAdjointState_hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁) v

/-- Left inner-product adjoint identity `⟪Λ_{α,D}(𝒜) v, p₁⟫ = ⟪v, Λ_{α,D}(𝒜^*) p₁⟫` on
`L²(∂Ω, σ_∂)`. -/
theorem inner_hrdtnMap_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (v p₁ : BoundaryL2 Ω) :
    ⟪hrdtnMap hd hΩ ΓD hΓD hαd hαn hA v, p₁⟫_ℝ =
      ⟪v, hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA p₁⟫_ℝ := by
  rw [real_inner_comm, inner_hrdtnMap_right, real_inner_comm]

/-- Hilbert-space adjoint identification `Λ_{α,D}(𝒜)^* = Λ_{α,D}(𝒜^*)` on `L²(∂Ω, σ_∂)`. -/
theorem hrdtnMap_adjoint_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜) :
    ContinuousLinearMap.adjoint (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) =
      hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro p₁ v
  exact (inner_hrdtnMap_right hd hΩ ΓD hΓD hαd hαn hA p₁ v).symm

/-- When the elliptic bilinear form `𝒜` is symmetric, `hrdtnAdjointDual` coincides with
`hrdtnMap`. -/
theorem hrdtnAdjointDual_eq_hrdtnMap_of_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (hsym : ∀ w z : H1Space Ω, 𝒜 w z = 𝒜 z w) :
    hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn hA = hrdtnMap hd hΩ ΓD hΓD hαd hαn hA := by
  ext v : 1
  rw [hrdtnAdjointDual_apply]
  have hsol_flip :=
    isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) v
  have hsol : IsHRDtNSolution hd hΩ ΓD hΓD αd αn 𝒜 v
      (hrdtnState hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) v)
      (hrdtnMap hd hΩ ΓD hΓD hαd hαn (isCoercive_flip hA) v) := by
    rw [isHRDtNSolution_iff] at hsol_flip ⊢
    refine ⟨fun z ↦ ?_, hsol_flip.2⟩
    have hz := hsol_flip.1 z
    rwa [ContinuousLinearMap.flip_apply, ← hsym _ z] at hz
  exact eq_hrdtnMap_of_isHRDtNSolution hd hΩ ΓD hΓD hαd hαn hA hsol

/-- When `𝒜` is symmetric, `hrdtnMap` equals its own Hilbert-space adjoint on `L²(∂Ω, σ_∂)`. -/
theorem hrdtnMap_adjoint_eq_self_of_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (hsym : ∀ w z : H1Space Ω, 𝒜 w z = 𝒜 z w) :
    ContinuousLinearMap.adjoint (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) =
      hrdtnMap hd hΩ ΓD hΓD hαd hαn hA := by
  rw [hrdtnMap_adjoint_eq, hrdtnAdjointDual_eq_hrdtnMap_of_symm hd hΩ ΓD hΓD hαd hαn hA hsym]

/-- Self-adjointness of `hrdtnMap` in the `⋆`-algebra `BoundaryL2 Ω →L[ℝ] BoundaryL2 Ω` whenever
`𝒜` is symmetric. -/
theorem isSelfAdjoint_hrdtnMap_of_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (hsym : ∀ w z : H1Space Ω, 𝒜 w z = 𝒜 z w) :
    IsSelfAdjoint (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) :=
  hrdtnMap_adjoint_eq_self_of_symm hd hΩ ΓD hΓD hαd hαn hA hsym

end ProbingAndHRDtNAdjoint

/-! ### Section 2: Multi-Inclusion, Multi-Dataset Operator Matrix and Adjoint Aggregation -/

section MultiDataset

/-- Product parameter space `(L^∞(Ω))^L` for `L` distinct physical inclusion types. -/
abbrev MultiParamSpace {d : ℕ} (Ω : Opens (Euclid d)) (L : ℕ) :=
  Fin L → LinftySpace Ω

/-- Multi-dataset boundary measurement Hilbert space `(L²(∂Ω, σ_∂))^I` equipped with the `ℓ²`
direct-sum inner product `⟪ys, zs⟫_ℝ = ∑ i, ⟪ys i, zs i⟫_ℝ`. -/
abbrev MultiDataSpace {d : ℕ} (Ω : Opens (Euclid d)) (I : ℕ) :=
  PiLp 2 (fun _ : Fin I ↦ BoundaryL2 Ω)

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Combined multi-inclusion transpose perturbation operator `u ↦ ∑ ℓ, ℬ_τ^ℓ[y] u_ℓ` mapping
`(L^∞(Ω))^L` continuously into `(H¹(Ω))'`. -/
def multiInclusionTransposeOp {L : ℕ}
    (Bτ_y : Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    MultiParamSpace Ω L →L[ℝ] StrongDual ℝ (H1Space Ω) :=
  ∑ ℓ : Fin L, (Bτ_y ℓ).comp (ContinuousLinearMap.proj ℓ)

/-- Definitional unfolding of `multiInclusionTransposeOp`. -/
theorem multiInclusionTransposeOp_def {L : ℕ}
    (Bτ_y : Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    multiInclusionTransposeOp Bτ_y =
      ∑ ℓ : Fin L, (Bτ_y ℓ).comp (ContinuousLinearMap.proj ℓ) := by rfl

/-- Evaluation of `multiInclusionTransposeOp` as the finite sum `∑ ℓ, ℬ_τ^ℓ[y] (u ℓ)`. -/
@[simp, grind =]
theorem multiInclusionTransposeOp_apply {L : ℕ}
    (Bτ_y : Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) :
    multiInclusionTransposeOp Bτ_y u = ∑ ℓ : Fin L, Bτ_y ℓ (u ℓ) := by
  simp [multiInclusionTransposeOp_def]

/-- Coupled multi-inclusion, multi-dataset weak variational forward system
`𝒜[y_i] y_i + ∑ ℓ, ℬ_τ^ℓ[y_i] u_ℓ = f_i` in `(H¹(Ω))'` across datasets `i : Fin I`. -/
def IsMultiForwardSolution {L I : ℕ}
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : Fin I → StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) (y : Fin I → H1Space Ω) : Prop :=
  ∀ i : Fin I, 𝒜 (y i) (y i) + ∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ) = f i

/-- Definitional unfolding of `IsMultiForwardSolution`. -/
theorem isMultiForwardSolution_def {L I : ℕ}
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : Fin I → StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) (y : Fin I → H1Space Ω) :
    IsMultiForwardSolution 𝒜 Bτ f u y ↔
      ∀ i : Fin I, 𝒜 (y i) (y i) + ∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ) = f i := by rfl

/-- Componentwise characterization of `IsMultiForwardSolution` via `multiInclusionTransposeOp`. -/
@[simp, grind =]
theorem isMultiForwardSolution_iff {L I : ℕ}
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : Fin I → StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) (y : Fin I → H1Space Ω) :
    IsMultiForwardSolution 𝒜 Bτ f u y ↔
      ∀ i : Fin I,
        𝒜 (y i) (y i) + multiInclusionTransposeOp (fun ℓ ↦ Bτ ℓ (y i)) u = f i := by
  simp only [isMultiForwardSolution_def, multiInclusionTransposeOp_apply]

/-- Weak test-function characterization of `IsMultiForwardSolution` against all `v ∈ H¹(Ω)`. -/
theorem isMultiForwardSolution_iff_forall {L I : ℕ}
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : Fin I → StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) (y : Fin I → H1Space Ω) :
    IsMultiForwardSolution 𝒜 Bτ f u y ↔
      ∀ (i : Fin I) (v : H1Space Ω),
        𝒜 (y i) (y i) v + ∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ) v = f i v := by
  rw [isMultiForwardSolution_def]
  refine forall_congr' fun i ↦ ?_
  rw [ContinuousLinearMap.ext_iff]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply]

/-- Single-inclusion, single-dataset specialization of `IsMultiForwardSolution` (`L = 1, I = 1`)
recovers `IsForwardSolution`. -/
theorem isMultiForwardSolution_fin_one_iff
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : Fin 1 → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : Fin 1 → StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω 1) (y : Fin 1 → H1Space Ω) :
    IsMultiForwardSolution 𝒜 Bτ f u y ↔
      IsForwardSolution 𝒜 (Bτ 0) (f 0) (u 0) (y 0) := by
  rw [isMultiForwardSolution_iff_forall, isForwardSolution_iff_forall]
  constructor
  · intro h v
    simpa only [Fin.sum_univ_one] using h 0 v
  · intro h i v
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa only [Fin.sum_univ_one] using h v

/-- Block forward operator matrix `ℋ[u] : (L^∞(Ω))^L →L[ℝ] (L²(∂Ω))^I` with `(i, ℓ)` block
`𝒯 ∘ (𝒜[y_i])⁻¹ ∘ ℬ_τ^ℓ[y_i]`. -/
def multiForwardOp {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    MultiParamSpace Ω L →L[ℝ] MultiDataSpace Ω I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin I ↦ BoundaryL2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin I ↦
      ∑ ℓ : Fin L, (forwardOp hd hΩ (hA i) (Bτ_y i ℓ)).comp (ContinuousLinearMap.proj ℓ))

/-- Definitional unfolding of `multiForwardOp`. -/
theorem multiForwardOp_def {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    multiForwardOp hd hΩ hA Bτ_y =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin I ↦ BoundaryL2 Ω)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin I ↦
          ∑ ℓ : Fin L, (forwardOp hd hΩ (hA i) (Bτ_y i ℓ)).comp (ContinuousLinearMap.proj ℓ)) := by
  rfl

/-- Componentwise evaluation `(ℋ[u] u)_i = ∑ ℓ, ℋ_{i,ℓ} u_ℓ` in `L²(∂Ω)`. -/
@[simp, grind =]
theorem multiForwardOp_apply {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (u : MultiParamSpace Ω L) (i : Fin I) :
    multiForwardOp hd hΩ hA Bτ_y u i =
      ∑ ℓ : Fin L, forwardOp hd hΩ (hA i) (Bτ_y i ℓ) (u ℓ) := by
  simp [multiForwardOp_def]

/-- Multi-dataset scattering vector identity: for any solution `y` of `IsMultiForwardSolution`,
each dataset scattering field `𝒯 y_{∅,i} - 𝒯 y_i` equals the `i`-th component of `ℋ[u] u`. -/
theorem multiScatteringField_eq_multiForwardOp {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : Fin I → StrongDual ℝ (H1Space Ω)}
    {u : MultiParamSpace Ω L} {y : Fin I → H1Space Ω}
    (hy : IsMultiForwardSolution 𝒜 Bτ f u y)
    (hA : ∀ i, IsCoercive (𝒜 (y i))) (i : Fin I) :
    traceOp hd hΩ (backgroundSolution (hA i) (f i)) - traceOp hd hΩ (y i) =
      multiForwardOp hd hΩ hA (fun i ℓ ↦ Bτ ℓ (y i)) u i := by
  have hyi : ∀ v : H1Space Ω,
      𝒜 (y i) (y i) v + (∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ)) v = f i v := by
    intro v
    simpa only [FunLike.coe_sum, Finset.sum_apply] using
      (isMultiForwardSolution_iff_forall 𝒜 Bτ f u y).mp hy i v
  have hdiff :
      backgroundSolution (hA i) (f i) - y i =
        (hA i).solutionOfFunctional (∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ)) := by
    rw [backgroundSolution_def]
    exact solutionOfFunctional_sub_eq (hA i) hyi
  calc traceOp hd hΩ (backgroundSolution (hA i) (f i)) - traceOp hd hΩ (y i)
      = traceOp hd hΩ (backgroundSolution (hA i) (f i) - y i) :=
        ((traceOp hd hΩ).map_sub _ _).symm
    _ = traceOp hd hΩ ((hA i).solutionOfFunctional (∑ ℓ : Fin L, Bτ ℓ (y i) (u ℓ))) :=
        congrArg (traceOp hd hΩ) hdiff
    _ = traceOp hd hΩ (∑ ℓ : Fin L, (hA i).solutionOfFunctional (Bτ ℓ (y i) (u ℓ))) :=
        congrArg (traceOp hd hΩ) (map_sum ((hA i).solutionOfFunctional) _ _)
    _ = ∑ ℓ : Fin L, traceOp hd hΩ ((hA i).solutionOfFunctional (Bτ ℓ (y i) (u ℓ))) :=
        map_sum (traceOp hd hΩ) _ _
    _ = multiForwardOp hd hΩ hA (fun i ℓ ↦ Bτ ℓ (y i)) u i :=
        (multiForwardOp_apply hd hΩ hA (fun i ℓ ↦ Bτ ℓ (y i)) u i).symm

/-- Full-data multi-dataset `L²` adjoint component for the `ℓ`-th inclusion type, mapping
`ys ∈ (L²(∂Ω))^I` continuously to `∑ i, ℋ_{i,ℓ}^* ys_i ∈ (L^∞(Ω))'`. -/
def multiForwardAdjointComponent {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) :
    MultiDataSpace Ω I →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  ∑ i : Fin I,
    (forwardAdjointL2 (forwardOp hd hΩ (hA i) (Bτ_y i ℓ))).comp
      ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin I ↦ BoundaryL2 Ω)).toContinuousLinearMap)

/-- Definitional unfolding of `multiForwardAdjointComponent`. -/
theorem multiForwardAdjointComponent_def {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) :
    multiForwardAdjointComponent hd hΩ hA Bτ_y ℓ =
      ∑ i : Fin I,
        (forwardAdjointL2 (forwardOp hd hΩ (hA i) (Bτ_y i ℓ))).comp
          ((ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℝ
              (fun _ : Fin I ↦ BoundaryL2 Ω)).toContinuousLinearMap) := by rfl

/-- Evaluation of `multiForwardAdjointComponent` on a multi-dataset boundary vector `ys`. -/
@[simp, grind =]
theorem multiForwardAdjointComponent_apply {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) (ys : MultiDataSpace Ω I) :
    multiForwardAdjointComponent hd hΩ hA Bτ_y ℓ ys =
      ∑ i : Fin I, forwardAdjointL2 (forwardOp hd hΩ (hA i) (Bτ_y i ℓ)) (ys i) := by
  simp [multiForwardAdjointComponent_def]

/-- Bundled multi-dataset full-data adjoint operator `ℋ[u]^* : (L²(∂Ω))^I →L[ℝ] ((L^∞(Ω))')^L`. -/
def multiForwardAdjoint {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    MultiDataSpace Ω I →L[ℝ] Fin L → StrongDual ℝ (LinftySpace Ω) :=
  ContinuousLinearMap.pi (multiForwardAdjointComponent hd hΩ hA Bτ_y)

/-- Definitional unfolding of `multiForwardAdjoint`. -/
theorem multiForwardAdjoint_def {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    multiForwardAdjoint hd hΩ hA Bτ_y =
      ContinuousLinearMap.pi (multiForwardAdjointComponent hd hΩ hA Bτ_y) := by rfl

/-- Component evaluation of `multiForwardAdjoint`. -/
@[simp, grind =]
theorem multiForwardAdjoint_apply {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ys : MultiDataSpace Ω I) (ℓ : Fin L) :
    multiForwardAdjoint hd hΩ hA Bτ_y ys ℓ =
      multiForwardAdjointComponent hd hΩ hA Bτ_y ℓ ys := by rfl

/-- Duality characterization `∑ ℓ, ⟨(ℋ[u]^* ys)_ℓ, u_ℓ⟩ = ⟪ys, ℋ[u] u⟫` between the aggregated
multi-dataset adjoint components and the block forward operator `multiForwardOp`. -/
theorem multiForwardAdjointComponent_duality {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ys : MultiDataSpace Ω I) (u : MultiParamSpace Ω L) :
    ∑ ℓ : Fin L, multiForwardAdjointComponent hd hΩ hA Bτ_y ℓ ys (u ℓ) =
      ⟪ys, multiForwardOp hd hΩ hA Bτ_y u⟫_ℝ := by
  simp only [multiForwardAdjointComponent_apply, FunLike.coe_sum, Finset.sum_apply,
    forwardAdjointL2_apply, PiLp.inner_apply, multiForwardOp_apply, inner_sum]
  exact Finset.sum_comm

/-- Explicit operator-matrix aggregation formula
`ζ_ℓ = ∑ i, ℬ_τ^ℓ[y_i]^* (𝒜[y_i]^{-*} (𝒯^* ys_i))` across all `I` datasets. -/
theorem multiForwardAdjointComponent_eq_sum_adjointTransposeOp {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) (ys : MultiDataSpace Ω I) :
    multiForwardAdjointComponent hd hΩ hA Bτ_y ℓ ys =
      ∑ i : Fin I, adjointTransposeOp (Bτ_y i ℓ)
        ((isCoercive_flip (hA i)).solutionOfFunctional
          (boundarySourceFunctional hd hΩ (ys i))) := by
  rw [multiForwardAdjointComponent_apply]
  exact Finset.sum_congr rfl fun i _ ↦ forwardAdjointL2_forwardOp_eq hd hΩ (hA i) (Bτ_y i ℓ) (ys i)

/-- Partial-data HR-DtN multi-dataset adjoint component for the `ℓ`-th inclusion type, mapping
`ys ∈ (L²(∂Ω))^I` continuously to `∑ i, ℋ_{D,i,ℓ}^* ys_i ∈ (L^∞(Ω))'`. -/
def multiHRAdjointLiftComponent {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) :
    MultiDataSpace Ω I →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  ∑ i : Fin I,
    (hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA i) (Bτ_y i ℓ)).comp
      ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin I ↦ BoundaryL2 Ω)).toContinuousLinearMap)

/-- Definitional unfolding of `multiHRAdjointLiftComponent`. -/
theorem multiHRAdjointLiftComponent_def {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) :
    multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ =
      ∑ i : Fin I,
        (hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA i) (Bτ_y i ℓ)).comp
          ((ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℝ
              (fun _ : Fin I ↦ BoundaryL2 Ω)).toContinuousLinearMap) := by rfl

/-- Evaluation of `multiHRAdjointLiftComponent` on a multi-dataset boundary vector `ys`. -/
@[simp, grind =]
theorem multiHRAdjointLiftComponent_apply {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) (ys : MultiDataSpace Ω I) :
    multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ ys =
      ∑ i : Fin I, hrAdjointLift hd hΩ ΓD hΓD hαd hαn (hA i) (Bτ_y i ℓ) (ys i) := by
  simp [multiHRAdjointLiftComponent_def]

/-- Bundled multi-dataset HR-DtN lifting operator `ℋ_D[u]^* : (L²(∂Ω))^I →L[ℝ] ((L^∞(Ω))')^L`. -/
def multiHRAdjointLift {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    MultiDataSpace Ω I →L[ℝ] Fin L → StrongDual ℝ (LinftySpace Ω) :=
  ContinuousLinearMap.pi (multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y)

/-- Definitional unfolding of `multiHRAdjointLift`. -/
theorem multiHRAdjointLift_def {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)) :
    multiHRAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y =
      ContinuousLinearMap.pi (multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y) := by rfl

/-- Component evaluation of `multiHRAdjointLift`. -/
@[simp, grind =]
theorem multiHRAdjointLift_apply {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ys : MultiDataSpace Ω I) (ℓ : Fin L) :
    multiHRAdjointLift hd hΩ ΓD hΓD hαd hαn hA Bτ_y ys ℓ =
      multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ ys := by rfl

/-- Weighted HR-DtN duality identity across `L` inclusions and `I` datasets:
`∑ ℓ, ⟨(ℋ_D[u]^* ys)_ℓ, u_ℓ⟩ = ∑ i, ⟪Λ_{α,D}(𝒜_i) ys_i, Λ_{α,D}(𝒜_i) (ℋ[u] u)_i⟫`. -/
theorem multiHRAdjointLiftComponent_duality {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ys : MultiDataSpace Ω I) (u : MultiParamSpace Ω L) :
    ∑ ℓ : Fin L, multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ ys (u ℓ) =
      ∑ i : Fin I,
        ⟪hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA i) (ys i),
          hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA i) (multiForwardOp hd hΩ hA Bτ_y u i)⟫_ℝ := by
  simp only [multiHRAdjointLiftComponent_apply, FunLike.coe_sum, Finset.sum_apply,
    hrAdjointLift_apply, multiForwardOp_apply, map_sum, inner_sum]
  exact Finset.sum_comm

/-- Two-problem realization of `multiHRAdjointLiftComponent`: if for each dataset `i`,
`(w₁ i, p₁ i)` solves the primal HR-DtN system for `ys i` and `(w₂ i, p₂ i)` solves the adjoint
HR-DtN system for `p₁ i`, then every inclusion-type component `ℓ` equals
`- ∑ i, ℬ_τ^ℓ[y_i]^* w₂_i`. -/
theorem multiHRAdjointLiftComponent_eq_neg_sum {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    {ys : MultiDataSpace Ω I}
    {w₁ : Fin I → H1Space Ω} {p₁ : Fin I → BoundaryL2 Ω}
    {w₂ : Fin I → H1Space Ω} {p₂ : Fin I → BoundaryL2 Ω}
    (h1 : ∀ i, IsHRDtNSolution hd hΩ ΓD hΓD αd αn (𝒜_y i) (ys i) (w₁ i) (p₁ i))
    (h2 : ∀ i, IsHRDtNAdjointSolution hd hΩ ΓD hΓD αd αn (𝒜_y i) (p₁ i) (w₂ i) (p₂ i))
    (ℓ : Fin L) :
    multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ ys =
      - ∑ i : Fin I, adjointTransposeOp (Bτ_y i ℓ) (w₂ i) := by
  rw [multiHRAdjointLiftComponent_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    lemma2 hd hΩ ΓD hΓD hαd hαn (hA i) (Bτ_y i ℓ) (h1 i) (h2 i)

/-- Canonical solver formula for `multiHRAdjointLiftComponent` via `hrdtnAdjointState` and
`hrdtnMap`. -/
theorem multiHRAdjointLiftComponent_eq_neg_sum_adjointTransposeOp {L I : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜_y : Fin I → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    (hA : ∀ i, IsCoercive (𝒜_y i))
    (Bτ_y : Fin I → Fin L → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (ℓ : Fin L) (ys : MultiDataSpace Ω I) :
    multiHRAdjointLiftComponent hd hΩ ΓD hΓD hαd hαn hA Bτ_y ℓ ys =
      - ∑ i : Fin I, adjointTransposeOp (Bτ_y i ℓ)
        (hrdtnAdjointState hd hΩ ΓD hΓD hαd hαn (hA i)
          (hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA i) (ys i))) :=
  multiHRAdjointLiftComponent_eq_neg_sum hd hΩ ΓD hΓD hαd hαn hA Bτ_y
    (fun i ↦ isHRDtNSolution_hrdtnState_hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA i) (ys i))
    (fun i ↦ isHRDtNAdjointSolution_hrdtnAdjointState_hrdtnAdjointDual hd hΩ ΓD hΓD hαd hαn (hA i)
      (hrdtnMap hd hΩ ΓD hΓD hαd hαn (hA i) (ys i))) ℓ

end MultiDataset

/-! ### Section 3: Zero-Inclusion Initialization Identity and Elliptic PDE Solve Complexity -/

section InitializationAndComplexity

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- At zero inclusion contrast `u = 0`, the weak forward equation reduces to `𝒜[y] y = f`. -/
@[simp, grind =]
theorem forwardSolution_zero_iff
    (𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) (y : H1Space Ω) :
    IsForwardSolution 𝒜 Bτ f 0 y ↔ 𝒜 y y = f := by
  rw [isForwardSolution_def, map_zero, add_zero]

/-- Any forward state `y` at zero inclusion contrast `u⁰ = 0` coincides with the background
solution `backgroundSolution hA f = (𝒜[y])⁻¹ f`, so initialization requires a single PDE solve. -/
theorem forwardSolution_zero_eq_backgroundSolution
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : StrongDual ℝ (H1Space Ω)} {y : H1Space Ω}
    (hy : IsForwardSolution 𝒜 Bτ f 0 y) (hA : IsCoercive (𝒜 y)) :
    y = backgroundSolution hA f := by
  have hy0 : 𝒜 y y = f := (forwardSolution_zero_iff 𝒜 Bτ f y).mp hy
  rw [backgroundSolution_def]
  exact hA.eq_solutionOfFunctional fun v ↦ DFunLike.congr_fun hy0 v

/-- For a state-independent (linear) background operator `𝒜 = const A₀`, `backgroundSolution hA f`
solves the forward equation at zero inclusion contrast `u⁰ = 0`. -/
theorem isForwardSolution_zero_backgroundSolution
    {A₀ : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive A₀)
    (Bτ : H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (f : StrongDual ℝ (H1Space Ω)) :
    IsForwardSolution (fun _ ↦ A₀) Bτ f 0 (backgroundSolution hA f) := by
  rw [forwardSolution_zero_iff]
  ext v
  exact apply_backgroundSolution hA f v

/-- Multi-inclusion, multi-dataset zero-contrast initialization identity: at `u = 0`, every
dataset state `y i` equals `backgroundSolution (hA i) (f i)`. -/
theorem multiForwardSolution_zero_eq_backgroundSolution {L I : ℕ}
    {𝒜 : H1Space Ω → H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {Bτ : Fin L → H1Space Ω → LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω)}
    {f : Fin I → StrongDual ℝ (H1Space Ω)} {y : Fin I → H1Space Ω}
    (hy : IsMultiForwardSolution 𝒜 Bτ f 0 y) (hA : ∀ i, IsCoercive (𝒜 (y i)))
    (i : Fin I) :
    y i = backgroundSolution (hA i) (f i) := by
  have hyi : 𝒜 (y i) (y i) = f i := by
    have h := (isMultiForwardSolution_def 𝒜 Bτ f 0 y).mp hy i
    simpa only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] using h
  rw [backgroundSolution_def]
  exact (hA i).eq_solutionOfFunctional fun v ↦ DFunLike.congr_fun hyi v

/-- Number of elliptic PDE solves in the main parameter-update stage of each iteration: `1`
forward solve for `y(u^{k+1})` plus `2` HR-DtN solves (primal and adjoint) for `ℋ_D[u^k]^*`. -/
def algStepMainSolves : ℕ := 3

/-- Definitional unfolding of `algStepMainSolves`. -/
theorem algStepMainSolves_def : algStepMainSolves = 3 := by rfl

/-- Number of elliptic PDE solves in the auxiliary stage (`k ≠ K - 1`) of each iteration: `2`
HR-DtN solves for `ℋ_D[u^{k+1}]^*`, plus `1` background solve for `y_∅(u^{k+1})` when `𝒜` is
nonlinear (`isNonlinearA = true`). -/
def algStepAuxSolves (isNonlinearA : Bool) : ℕ :=
  if isNonlinearA then 3 else 2

/-- Definitional unfolding of `algStepAuxSolves`. -/
theorem algStepAuxSolves_def (isNonlinearA : Bool) :
    algStepAuxSolves isNonlinearA = if isNonlinearA then 3 else 2 := by rfl

/-- Auxiliary PDE solve count per non-final iteration for linear `𝒜`. -/
@[simp, grind =]
theorem algStepAuxSolves_false : algStepAuxSolves false = 2 := by rfl

/-- Auxiliary PDE solve count per non-final iteration for nonlinear `𝒜`. -/
@[simp, grind =]
theorem algStepAuxSolves_true : algStepAuxSolves true = 3 := by rfl

/-- Total number of elliptic PDE solves across initialization and `K` iterations (`k = 0, …, K-1`)
with one Cauchy dataset: `1` initialization solve plus `algStepMainSolves` at every step and
`algStepAuxSolves isNonlinearA` at every non-final step `k ≠ K - 1`. -/
def algTotalPDESolves (isNonlinearA : Bool) (K : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range K,
    (algStepMainSolves + if k ≠ K - 1 then algStepAuxSolves isNonlinearA else 0)

/-- Definitional unfolding of `algTotalPDESolves`. -/
theorem algTotalPDESolves_def (isNonlinearA : Bool) (K : ℕ) :
    algTotalPDESolves isNonlinearA K =
      1 + ∑ k ∈ Finset.range K,
        (algStepMainSolves + if k ≠ K - 1 then algStepAuxSolves isNonlinearA else 0) := by rfl

/-- Closed-form decomposition of `algTotalPDESolves` for `1 ≤ K` into `1` initialization solve,
`K` main-stage blocks, and `K - 1` auxiliary-stage blocks. -/
theorem algTotalPDESolves_eq {isNonlinearA : Bool} {K : ℕ} (hK : 1 ≤ K) :
    algTotalPDESolves isNonlinearA K =
      1 + K * algStepMainSolves + (K - 1) * algStepAuxSolves isNonlinearA := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
  rw [algTotalPDESolves_def, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hsum :
      ∑ k ∈ Finset.range m,
          (algStepMainSolves + if k ≠ m then algStepAuxSolves isNonlinearA else 0) =
        ∑ _k ∈ Finset.range m, (algStepMainSolves + algStepAuxSolves isNonlinearA) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ m := (Finset.mem_range.mp hk).ne
    split_ifs
    rfl
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  split_ifs with hmm
  · exact absurd rfl hmm
  · ring

/-- Exact elliptic PDE solve count `5 K - 1` after `K ≥ 1` iterations for a linear elliptic
operator `𝒜` (`isNonlinearA = false`). -/
theorem algTotalPDESolves_linear {K : ℕ} (hK : 1 ≤ K) :
    algTotalPDESolves false K = 5 * K - 1 := by
  rw [algTotalPDESolves_eq hK, algStepMainSolves_def, algStepAuxSolves_false]
  omega

/-- Exact elliptic PDE solve count `6 K - 2` after `K ≥ 1` iterations for a nonlinear elliptic
operator `𝒜` (`isNonlinearA = true`). -/
theorem algTotalPDESolves_nonlinear {K : ℕ} (hK : 1 ≤ K) :
    algTotalPDESolves true K = 6 * K - 2 := by
  rw [algTotalPDESolves_eq hK, algStepMainSolves_def, algStepAuxSolves_true]
  omega

end InitializationAndComplexity

end Papers.arxiv_2511_08171
